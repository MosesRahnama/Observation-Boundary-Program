/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.TwoRulePolynomials
import ObservationBoundary.Meta.MatrixTermination.StringFieldPolynomial
import ObservationBoundary.Meta.MatrixTermination.StringExponentialReduction
import ObservationBoundary.Meta.MatrixTermination.StringTransferReduction

set_option autoImplicit false

/-!
# Three string rules

One more rule beside the two rules of a list of equations gives three further classes. The rule `a n -> n n a`
excludes the leading coefficient one, so the degrees of polynomials over an ordered field solve the equations.
The rule `p q -> q w p` with a word `w` of all letters forces polynomials inside an exponential
interpretation. The rule `o w -> empty` forces positive leading coefficients, so the transfer to matrices of a
fixed dimension applies.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial

/-! ## Polynomials over an ordered field -/

section Field

/-- The two rules of the equations and the rule `a n -> n n a` for the free letter `n`. -/
def fieldSys (E : Eqs) : List (List ℕ × List ℕ) := ([0, 4], [4, 4, 0]) :: twoSys E

variable {E : Eqs}

/-- The leading coefficient of a word splits into the powers of the two letters and the unknown letters. -/
theorem leadW_split {K : Type*} [NormedField K] {l : ℕ → K} {d : ℕ → ℕ} (h0 : d 0 = 1) (h1 : d 1 = 1) (w : List ℕ) :
    leadW l d w = l 0 ^ pre d 0 w * l 1 ^ pre d 1 w * leadW l d (unk w) := by
  induction w with
  | nil =>
    show (1 : K) = l 0 ^ 0 * l 1 ^ 0 * 1
    rw [pow_zero, pow_zero, one_mul, one_mul]
  | cons a w ih =>
    show l a * leadW l d w ^ d a = _
    rw [ih, pre_cons, pre_cons]
    match a with
    | 0 =>
      rw [if_pos rfl, if_neg (by omega), show unk (0 :: w) = unk w from rfl, h0, one_mul, one_mul, pow_one,
        pow_succ, add_zero]
      ring
    | 1 =>
      rw [if_pos rfl, if_neg (by omega), show unk (1 :: w) = unk w from rfl, h1, one_mul, one_mul, pow_one,
        pow_succ, add_zero]
      ring
    | a + 2 =>
      rw [if_neg (by omega), if_neg (by omega), unk_two]
      show _ = _ * _ * (l (a + 2) * leadW l d (unk w) ^ d (a + 2))
      rw [add_zero, add_zero, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (pre d 0 w), mul_comm (pre d 1 w)]
      ring

variable {K : Type*} [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K]

/-- Polynomials over an ordered field that orient the three rules give a solution of the equations. -/
theorem solves_of_fieldSys (h : SysKPoly K (fieldSys E)) : ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := by
  obtain ⟨δ, hδ, p, hp, h⟩ := h
  have hd : ∀ a, 1 ≤ (p a).natDegree := fun a => (kmono_facts hδ (hp a)).1
  have hl : ∀ a, 0 < (p a).leadingCoeff := fun a => (kmono_facts hδ (hp a)).2
  have hE := toE_pure E
  have R3 := h ([0, 4], [4, 4, 0]) List.mem_cons_self
  obtain ⟨d1, l1⟩ := deg_lead_of_drop hδ hp (h (rule1 (toE E)) (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨d2, l2⟩ := deg_lead_of_drop hδ hp
    (h (rule2 (toE E)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨e0, e1⟩ := ones_of_prod (m := fun a => (p a).natDegree) hd hE (toE_plus E) d1 d2
  by_cases hs : SolvesE (fun a => (p a).natDegree) (toE E)
  · exact solves_toE.1 ⟨_, hd, hs⟩
  exfalso
  have e4 : (p 4).natDegree = 1 := by
    have h3 := (deg_lead_of_drop hδ hp R3).1
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h3
    rw [e0, mul_one, one_mul] at h3
    have := hd 4
    nlinarith
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := unk_rules hE
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := rule_prod (m := fun a => (p a).natDegree) hE e0 e1
  obtain ⟨α1, f0⟩ := klinear_of_degree_one hδ (hp 0) e0
  obtain ⟨β1, _⟩ := klinear_of_degree_one hδ (hp 1) e1
  obtain ⟨ν1, f4⟩ := klinear_of_degree_one hδ (hp 4) e4
  have cancel : ∀ {l r : List ℕ}, unk l = unk r →
      leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) r ≤
        leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) l →
      (p 0).leadingCoeff ^ pre (fun a => (p a).natDegree) 0 r * (p 1).leadingCoeff ^ pre (fun a => (p a).natDegree) 1 r ≤
        (p 0).leadingCoeff ^ pre (fun a => (p a).natDegree) 0 l *
          (p 1).leadingCoeff ^ pre (fun a => (p a).natDegree) 1 l := fun {l r} hu hle => by
    rw [leadW_split (d := fun a => (p a).natDegree) e0 e1 r, leadW_split (d := fun a => (p a).natDegree) e0 e1 l,
      hu] at hle
    exact le_of_mul_le_mul_right hle (leadW_pos hl _ _)
  have g := (gap (m := fun a => (p a).natDegree) hd e0 e1 hE (List.cons_ne_nil _ _) hs α1 β1
    (cancel (u1.trans u2.symm) (l1 (t2.trans t1.symm))) (cancel (u3.trans u4.symm) (l2 (t4.trans t3.symm)))).1
  -- the letter `0` adds a constant, and the third rule raises the value at zero
  have c0 : 0 ≤ (p 0).eval 0 := (hp 0).1 0 le_rfl
  have c4 : 0 ≤ (p 4).eval 0 := (hp 4).1 0 le_rfl
  have r3 : (p 4).eval ((p 4).eval ((p 0).eval 0)) + δ ≤ (p 0).eval ((p 4).eval 0) := R3 0 le_rfl
  rw [f4 ((p 4).eval ((p 0).eval 0)), f4 ((p 0).eval 0), f0 ((p 4).eval 0), g, one_mul] at r3
  generalize (p 0).eval 0 = x at *
  generalize (p 4).eval 0 = e at *
  generalize (p 4).leadingCoeff = ν at *
  have k1 : x ≤ ν * x := le_mul_of_one_le_left c0 ν1
  have k2 : ν * x + e ≤ ν * (ν * x + e) :=
    le_mul_of_one_le_left (add_nonneg (mul_nonneg (zero_le_one.trans ν1) c0) c4) ν1
  linarith

end Field

section FieldModel

/-- The functions of a solution: powers for the unknown letters, multiples for the two inserted letters and
the successor for the free letter. -/
def monF {R : Type*} [Semiring R] (μ : ℕ → ℕ) (A B a : ℕ) (x : R) : R :=
  if a = 0 then 2 ^ A * x else if a = 1 then 2 ^ B * x else if a = 4 then x + 1 else x ^ μ a

/-- The value of a word for the functions of a solution. -/
def monV {R : Type*} [Semiring R] (μ : ℕ → ℕ) (A B : ℕ) : List ℕ → R → R
  | [], x => x
  | a :: w, x => monF μ A B a (monV μ A B w x)

variable {μ : ℕ → ℕ} {A B : ℕ}

theorem monV_eq {R : Type*} [CommSemiring R] (h0 : μ 0 = 1) (h1 : μ 1 = 1) {w : List ℕ} (hw : ∀ x ∈ w, x ≠ 4) (x : R) :
    monV μ A B w x = 2 ^ (A * pre μ 0 w + B * pre μ 1 w) * x ^ (w.map μ).prod := by
  induction w with
  | nil =>
    show x = 2 ^ 0 * x ^ 1
    rw [pow_zero, one_mul, pow_one]
  | cons a w ih =>
    show monF μ A B a (monV μ A B w x) = _
    rw [ih fun b hb => hw b (List.mem_cons_of_mem _ hb), pre_cons, pre_cons, List.map_cons, List.prod_cons]
    by_cases ha : a = 0
    · subst ha
      rw [monF, if_pos rfl, if_pos rfl, if_neg (by omega), h0]
      ring
    by_cases hb : a = 1
    · subst hb
      rw [monF, if_neg (by omega), if_pos rfl, if_pos rfl, if_neg (by omega), h1]
      ring
    · rw [monF, if_neg ha, if_neg hb, if_neg (hw a List.mem_cons_self), if_neg ha, if_neg hb, mul_pow, ← pow_mul,
        ← pow_mul]
      ring

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

theorem monF_facts (hμ : ∀ k, 1 ≤ μ k) (a : ℕ) : (∀ x : R, 1 ≤ x → 1 ≤ monF μ A B a x) ∧
    ∀ x y : R, 1 ≤ x → x + 1 ≤ y → monF μ A B a x + 1 ≤ monF μ A B a y := by
  have two : (1 : R) ≤ 2 := one_le_two
  have mul : ∀ n : ℕ, ∀ x y : R, x + 1 ≤ y → 2 ^ n * x + 1 ≤ 2 ^ n * y := fun n x y h => by
    have hn : (1 : R) ≤ 2 ^ n := one_le_pow₀ two
    calc 2 ^ n * x + 1 ≤ 2 ^ n * x + 2 ^ n := by gcongr
      _ = 2 ^ n * (x + 1) := by ring
      _ ≤ 2 ^ n * y := mul_le_mul_of_nonneg_left h (zero_le_one.trans hn)
  have pow : ∀ n : ℕ, 1 ≤ n → ∀ x y : R, 1 ≤ x → x + 1 ≤ y → x ^ n + 1 ≤ y ^ n := fun n hn x y hx h => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hk : (1 : R) ≤ x ^ k := one_le_pow₀ hx
    have h0 : (0 : R) ≤ x := zero_le_one.trans hx
    calc x ^ (k + 1) + 1 ≤ x ^ k * x + x ^ k := by rw [pow_succ]; gcongr
      _ = x ^ k * (x + 1) := by ring
      _ ≤ y ^ k * y := mul_le_mul (pow_le_pow_left₀ h0 ((le_add_of_nonneg_right zero_le_one).trans h) k) h
          (add_nonneg h0 zero_le_one) (pow_nonneg (h0.trans ((le_add_of_nonneg_right zero_le_one).trans h)) k)
      _ = y ^ (k + 1) := (pow_succ _ _).symm
  constructor
  · intro x hx
    unfold monF
    split_ifs
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ two) hx
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ two) hx
    · exact hx.trans (le_add_of_nonneg_right zero_le_one)
    · exact one_le_pow₀ hx
  · intro x y hx h
    unfold monF
    split_ifs
    · exact mul A x y h
    · exact mul B x y h
    · exact add_le_add_right h 1
    · exact pow _ (hμ a) x y hx h

/-- The three rules go down by at least one for the functions of a solution. -/
theorem monV_drop {E : List Eqn} (hE : Pure E) (h0 : μ 0 = 1) (h1 : μ 1 = 1) (hA : 2 ≤ A)
    (w1 : A * pre μ 0 (rule1 E).2 + B * pre μ 1 (rule1 E).2 < A * pre μ 0 (rule1 E).1 + B * pre μ 1 (rule1 E).1)
    (w2 : A * pre μ 0 (rule2 E).2 + B * pre μ 1 (rule2 E).2 < A * pre μ 0 (rule2 E).1 + B * pre μ 1 (rule2 E).1)
    {ρ : List ℕ × List ℕ} (hρ : ρ ∈ ([0, 4], [4, 4, 0]) :: [rule1 E, rule2 E]) {x : R} (hx : 1 ≤ x) :
    monV μ A B ρ.2 x + 1 ≤ monV μ A B ρ.1 x := by
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := rule_prod (m := μ) hE h0 h1
  have two : (1 : R) ≤ 2 := one_le_two
  have key : ∀ {l r : List ℕ}, (∀ x ∈ l, x ≠ 4) → (∀ x ∈ r, x ≠ 4) → (r.map μ).prod = (l.map μ).prod →
      A * pre μ 0 r + B * pre μ 1 r < A * pre μ 0 l + B * pre μ 1 l →
      monV μ A B r x + 1 ≤ monV μ A B l x := fun {l r} hl hr hp hlt => by
    rw [monV_eq h0 h1 hl, monV_eq h0 h1 hr, hp]
    generalize A * pre μ 0 r + B * pre μ 1 r = s at *
    generalize A * pre μ 0 l + B * pre μ 1 l = t at *
    have k1 : (1 : R) ≤ 2 ^ s * x ^ (l.map μ).prod :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ two) (one_le_pow₀ hx)
    calc 2 ^ s * x ^ (l.map μ).prod + 1 ≤ 2 ^ s * x ^ (l.map μ).prod + 2 ^ s * x ^ (l.map μ).prod := by gcongr
      _ = 2 ^ (s + 1) * x ^ (l.map μ).prod := by ring
      _ ≤ 2 ^ t * x ^ (l.map μ).prod := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ two hlt)
          (pow_nonneg (zero_le_one.trans hx) _)
  rcases List.mem_cons.1 hρ with rfl | hρ
  · show 2 ^ A * x + 1 + 1 + 1 ≤ 2 ^ A * (x + 1)
    have k1 : (4 : R) ≤ 2 ^ A := by
      calc (4 : R) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ A := pow_le_pow_right₀ two hA
    calc 2 ^ A * x + 1 + 1 + 1 ≤ 2 ^ A * x + 4 := by
          rw [add_assoc, add_assoc]
          gcongr
          norm_num
      _ ≤ 2 ^ A * x + 2 ^ A := by gcongr
      _ = 2 ^ A * (x + 1) := by ring
  rcases List.mem_cons.1 hρ with rfl | hρ
  · exact key (fun _ hx => rule_letters hE (Or.inl (Or.inl hx))) (fun _ hx => rule_letters hE (Or.inl (Or.inr hx)))
      (t2.trans t1.symm) w1
  · rw [List.mem_singleton.1 hρ]
    exact key (fun _ hx => rule_letters hE (Or.inr (Or.inl hx))) (fun _ hx => rule_letters hE (Or.inr (Or.inr hx)))
      (t4.trans t3.symm) w2

end FieldModel

section FieldBack

variable {μ : ℕ → ℕ} {A B : ℕ} {K : Type*} [Field K]

/-- The polynomials of a solution, after a shift by one. -/
noncomputable def monP (μ : ℕ → ℕ) (A B a : ℕ) : K[X] := monF μ A B a (X + C 1) - C 1

theorem monP_eval (a : ℕ) (x : K) : (monP μ A B a : K[X]).eval x = monF μ A B a (x + 1) - 1 := by
  have h2 : ((2 : K[X])).eval x = 2 := by
    have : (2 : K[X]) = C 2 := rfl
    rw [this, eval_C]
  unfold monP monF
  rw [eval_sub, eval_C]
  split_ifs <;> simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, h2]

theorem monP_kval (w : List ℕ) (x : K) :
    kval (fun a y => (monP μ A B a : K[X]).eval y) w x + 1 = monV μ A B w (x + 1) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show (monP μ A B a : K[X]).eval (kval (fun a y => (monP μ A B a : K[X]).eval y) w x) + 1 =
      monF μ A B a (monV μ A B w (x + 1))
    rw [monP_eval, ih, sub_add_cancel]

/-- A solution of the equations gives polynomials over the field that orient the three rules. -/
theorem fieldSys_of_solves [LinearOrder K] [IsStrictOrderedRing K] {E : Eqs}
    (h : ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) : SysKPoly K (fieldSys E) := by
  obtain ⟨m, hm, hs⟩ := solves_toE.2 h
  obtain ⟨μ, hμ, h0, h1, hs'⟩ := solves_norm (toE_pure E) hm hs
  obtain ⟨x, y, hx, w1, w2⟩ := weights_of_solves hμ h0 h1 (toE_pure E) (List.cons_ne_nil _ _) hs'
  have dbl : ∀ {a b c d : ℕ}, x * a + y * b < x * c + y * d → 2 * x * a + 2 * y * b < 2 * x * c + 2 * y * d :=
    fun {a b c d} h => by
      have e1 : 2 * x * a + 2 * y * b = 2 * (x * a + y * b) := by ring
      have e2 : 2 * x * c + 2 * y * d = 2 * (x * c + y * d) := by ring
      omega
  refine ⟨1, one_pos, monP μ (2 * x) (2 * y), fun a => ⟨fun t ht => ?_, fun t u ht htu => ?_⟩, fun ρ hρ t ht => ?_⟩
  · show 0 ≤ (monP μ (2 * x) (2 * y) a : K[X]).eval t
    rw [monP_eval]
    have := (monF_facts (R := K) (A := 2 * x) (B := 2 * y) hμ a).1 (t + 1) (by linarith)
    linarith
  · show (monP μ (2 * x) (2 * y) a : K[X]).eval t + 1 ≤ (monP μ (2 * x) (2 * y) a : K[X]).eval u
    rw [monP_eval, monP_eval]
    have := (monF_facts (R := K) (A := 2 * x) (B := 2 * y) hμ a).2 (t + 1) (u + 1) (by linarith) (by linarith)
    linarith
  · have e1 := monP_kval (μ := μ) (A := 2 * x) (B := 2 * y) ρ.1 t
    have e2 := monP_kval (μ := μ) (A := 2 * x) (B := 2 * y) ρ.2 t
    have h3 := monV_drop (R := K) (toE_pure E) h0 h1 (by omega) (dbl w1) (dbl w2) hρ (x := t + 1) (by linarith)
    linarith

/-- The three rules terminate for each list of equations. -/
theorem fieldSys_terminates (E : Eqs) : StrTerminates (fieldSys E) := by
  obtain ⟨N, k, h⟩ := two_weight E
  let m : ℕ → ℕ := fun a => if a = 0 then 3 else 1
  let c : ℕ → ℕ := fun a => if a = 4 then 1 else 0
  have hm : ∀ a, 1 ≤ m a := fun a => by
    show 1 ≤ if a = 0 then 3 else 1
    split_ifs <;> omega
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
    fun w : List ℕ => (potT N k 3 2 [] w, linVal m c w 0)) ?_
    (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  rintro v u ⟨x, y, ρ, hρ, rfl, rfl⟩
  rcases List.mem_cons.1 hρ with rfl | hρ
  · show Prod.Lex (· < ·) (· < ·) (potT N k 3 2 [] (x ++ ([4, 4, 0] ++ y)), linVal m c (x ++ ([4, 4, 0] ++ y)) 0)
      (potT N k 3 2 [] (x ++ ([0, 4] ++ y)), linVal m c (x ++ ([0, 4] ++ y)) 0)
    have h1 : potT N k 3 2 [] (x ++ ([4, 4, 0] ++ y)) = potT N k 3 2 [] (x ++ ([0, 4] ++ y)) := by
      rw [potT_append x, potT_append x, potT_append [4, 4, 0], potT_append [0, 4]]
      rfl
    rw [h1]
    refine Prod.Lex.right _ ?_
    rw [linVal_append, linVal_append, linVal_append _ _ x, linVal_append _ _ [0, 4]]
    refine linVal_lt_ctx hm ?_ x
    show 1 * (1 * (3 * linVal m c y 0 + 0) + 1) + 1 < 3 * (1 * linVal m c y 0 + 1) + 0
    omega
  · exact Prod.Lex.left _ _ (h ρ hρ x y)

theorem fieldSys_primrec : Primrec fieldSys := Primrec.list_cons.comp (Primrec.const _) twoSys_primrec

/-- The hypothesis is Matiyasevich's theorem. For the rational and the real numbers, and for each
ordered field with an order topology that is given by a norm: no computable function decides, for three string
rules that terminate together, if polynomials that are strictly monotone on the nonnegative numbers of the
field orient the three rules. -/
theorem not_computable_three_field (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) (K : Type*)
    [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ ρ₁ ρ₂ ρ₃, StrTerminates [ρ₁, ρ₂, ρ₃] → (f [ρ₁, ρ₂, ρ₃] = true ↔ SysKPoly K [ρ₁, ρ₂, ρ₃]) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (fieldSys (chainE p)),
    hf.comp (fieldSys_primrec.comp chainE_primrec).to_comp, ?_⟩)
  funext p
  have h3 : SysKPoly K (fieldSys (chainE p)) ↔ SolvablePos ℕ p :=
    ⟨fun hx => (chainE_solvable p).1 (solves_of_fieldSys hx),
      fun hp => fieldSys_of_solves ((chainE_solvable p).2 hp)⟩
  exact propext ((h _ _ _ (fieldSys_terminates (chainE p))).trans h3).symm

end FieldBack

/-! ## Exponential interpretations -/

section Exponential

variable {rs : List (List ℕ × List ℕ)}

/-- The system with two new letters `p = 0`, `q = 1` and one more rule `p q -> q w p`, with the word `w` of all
letters of the rules. -/
def heightSys (rs : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  ([0, 1], 1 :: (up (ruleLetters rs) ++ [0])) :: rs.map fun ρ => (up ρ.1, up ρ.2)

theorem isExp_comp {f g : ℕ → ℕ} (hf : IsExp f) (hg : IsExp g) : IsExp fun n => f (g n) := by
  induction hf with
  | id => exact hg
  | const c => exact IsExp.const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | pow _ _ h1 h2 => exact h1.pow h2

theorem isExp_wval {f : ℕ → ℕ → ℕ} (hf : ∀ a, IsExp (f a)) (w : List ℕ) : IsExp (wval f w) := by
  induction w with
  | nil => exact IsExp.id
  | cons a w ih => exact isExp_comp (f := f a) (g := wval f w) (hf a) ih

/-- Each letter of a word is at most the word. -/
theorem le_wval_of_mem {f : ℕ → ℕ → ℕ} (hf : ∀ a, StrictMono (f a)) {a : ℕ} {w : List ℕ} (ha : a ∈ w) (n : ℕ) :
    f a n ≤ wval f w n := by
  induction w with
  | nil => exact absurd ha List.not_mem_nil
  | cons b w ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (hf a).monotone (le_wval hf w n)
    · exact (ih ha).trans (le_wval hf [b] _)

/-- A function below a function of height zero has height zero. -/
theorem height_zero_of_le {g F : ℕ → ℕ} {k : ℕ} (hg : Hgt k g) (hF : Hgt 0 F) (h : ∀ n, g n ≤ F n) : k = 0 := by
  by_contra hk
  obtain ⟨N1, h1⟩ := hg.1
  obtain ⟨c, N2, _, h2⟩ := hF.2.1
  obtain ⟨n, hn, h3⟩ := exists_pow_le_two_pow (c + 1) (2 + N1 + N2)
  have h4 : 2 ^ n ≤ n ^ c := by
    calc 2 ^ n = tower 1 n := rfl
      _ ≤ tower k n := tower_le (Nat.one_le_iff_ne_zero.2 hk) n
      _ ≤ g n := h1 n (by omega)
      _ ≤ F n := h n
      _ ≤ n ^ c := h2 n (by omega)
  have h5 : n ^ c * n ≤ n ^ c * 1 := by
    rw [mul_one, ← pow_succ]
    exact h3.trans h4
  have h6 := Nat.le_of_mul_le_mul_left h5 (Nat.pow_pos (by omega))
  omega

/-- An exponential interpretation of the system with the new rule gives a polynomial interpretation. -/
theorem poly_of_heightSys (h : ExpOriented (heightSys rs)) : PolyOriented rs := by
  obtain ⟨f, h1, h2⟩ := h
  have hf := fun a => (h1 a).1
  choose k hk using fun a => height_of_strictMono (h1 a).2 (h1 a).1
  obtain ⟨j, hj⟩ := height_of_strictMono (isExp_wval (fun a => (h1 a).2) (up (ruleLetters rs)))
    (wval_strictMono hf _)
  have h3 : ∀ n, f 1 (wval f (up (ruleLetters rs)) (f 0 n)) < f 0 (f 1 n) := fun n => by
    have := h2 _ List.mem_cons_self n
    simp only at this
    rwa [← List.singleton_append, wval_append, wval_append] at this
  have h4 := height_zero (hk 0) (hk 1) hj (hf 0) (hf 1) h3
  subst h4
  refine poly_of_pol hf (fun a ha => ?_) fun ρ hρ => h2 (up ρ.1, up ρ.2)
    (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun ρ => (up ρ.1, up ρ.2)) hρ))
  exact (hk (a + 2)).2.2 (height_zero_of_le (hk (a + 2)) hj
    (le_wval_of_mem hf (List.mem_map_of_mem (f := fun a => a + 2) ha)))

/-- The polynomial with natural coefficients of a word. -/
noncomputable def npoly (p : ℕ → ℕ[X]) : List ℕ → ℕ[X]
  | [] => X
  | a :: w => (p a).comp (npoly p w)

theorem npoly_eval (p : ℕ → ℕ[X]) (w : List ℕ) (n : ℕ) :
    wval (fun a n => (p a).eval n) w n = (npoly p w).eval n := by
  induction w with
  | nil => exact eval_X.symm
  | cons a w ih =>
    show (p a).eval (wval (fun a n => (p a).eval n) w n) = ((p a).comp (npoly p w)).eval n
    rw [ih, eval_comp]

/-- A polynomial interpretation with natural coefficients gives an exponential interpretation of the system
with the new rule. -/
theorem heightSys_of_poly (h : NatPolyOriented rs) : BasicExpOriented (heightSys rs) := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨P, hP⟩ : ∃ P, P = npoly p (ruleLetters rs) := ⟨_, rfl⟩
  let K := 2 * P.eval 1 + P.natDegree + 4
  let f : ℕ → ℕ → ℕ := fun
    | 0, n => 2 ^ n
    | 1, n => (n + K) ^ 2
    | y + 2, n => (p y).eval n
  refine ⟨f, fun a => ?_, fun ρ hρ x => ?_⟩
  · match a with
    | 0 => exact ⟨fun x y hxy => Nat.pow_lt_pow_right (by norm_num) hxy, Or.inl rfl⟩
    | 1 =>
      refine ⟨fun x y hxy => Nat.pow_lt_pow_left (Nat.add_lt_add_right hxy K) (by norm_num),
        Or.inr ⟨(X + C K) ^ 2, funext fun n => ?_⟩⟩
      show (n + K) ^ 2 = ((X + C K) ^ 2 : ℕ[X]).eval n
      rw [eval_pow, eval_add, eval_X, eval_C]
    | y + 2 => exact ⟨hp y, Or.inr ⟨p y, rfl⟩⟩
  · rcases List.mem_cons.1 hρ with rfl | h1
    · have e1 : wval f (1 :: (up (ruleLetters rs) ++ [0])) x = (P.eval (2 ^ x) + K) ^ 2 := by
        show (wval f (up (ruleLetters rs) ++ [0]) x + K) ^ 2 = _
        rw [wval_append, wval_up, hP, ← npoly_eval]
        rfl
      show wval f (1 :: (up (ruleLetters rs) ++ [0])) x < 2 ^ (x + K) ^ 2
      rw [e1]
      refine exp_estimate P ?_ le_rfl x
      rw [hP, ← npoly_eval]
      exact (le_wval (f := fun a n => (p a).eval n) hp _ 1)
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h1
      show wval f (up σ.2) x < wval f (up σ.1) x
      rw [wval_up, wval_up]
      exact h σ hσ x

/-- The system with the new rule terminates if `rs` terminates. -/
theorem heightSys_terminates (h : StrTerminates rs) : StrTerminates (heightSys rs) := by
  let μ : List ℕ → ℕ × List ℕ := fun w => (invs (wt 0) (wt 1) w, w.map fun a => a - 2)
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) fun v u => StrStep rs u v) μ) ?_
    (InvImage.wf μ (WellFounded.prod_lex Nat.lt_wfRel.wf h))
  rintro t s ⟨x, y, ρ, hρ, rfl, rfl⟩
  show Prod.Lex _ _ (μ (x ++ (ρ.2 ++ y))) (μ (x ++ (ρ.1 ++ y)))
  rcases List.mem_cons.1 hρ with rfl | h1
  · refine Prod.Lex.left _ _ ?_
    show invs (wt 0) (wt 1) (x ++ (([1] ++ (up (ruleLetters rs) ++ [0])) ++ y)) <
      invs (wt 0) (wt 1) (x ++ ([0, 1] ++ y))
    have e0 : invs (wt 0) (wt 1) [1] = 0 := by simp [invs, cnt, wt]
    have e1 : invs (wt 0) (wt 1) [0] = 0 := by simp [invs, cnt, wt]
    have e2 : invs (wt 0) (wt 1) [0, 1] = 1 := by simp [invs, cnt, wt]
    have e3 : cnt (wt 0) [1] = 0 := by simp [cnt, wt]
    have e4 : cnt (wt 1) [1] = 1 := by simp [cnt, wt]
    have e5 : cnt (wt 0) [0] = 1 := by simp [cnt, wt]
    have e6 : cnt (wt 1) [0] = 0 := by simp [cnt, wt]
    have e7 : cnt (wt 0) [0, 1] = 1 := by simp [cnt, wt]
    have e8 : cnt (wt 1) [0, 1] = 1 := by simp [cnt, wt]
    simp only [invs_append, cnt_append, invs_up, cnt_up (Nat.zero_lt_succ 1), cnt_up (Nat.lt_succ_self 1), e0, e1,
      e2, e3, e4, e5, e6, e7, e8, Nat.mul_add, Nat.mul_one, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
      Nat.zero_add]
    omega
  · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h1
    have h2 : invs (wt 0) (wt 1) (x ++ (up σ.2 ++ y)) = invs (wt 0) (wt 1) (x ++ (up σ.1 ++ y)) := by
      simp only [invs_append, cnt_append, invs_up, cnt_up (Nat.zero_lt_succ 1), cnt_up (Nat.lt_succ_self 1)]
    show Prod.Lex _ _ (invs (wt 0) (wt 1) (x ++ (up σ.2 ++ y)), _) (invs (wt 0) (wt 1) (x ++ (up σ.1 ++ y)), _)
    rw [h2]
    refine Prod.Lex.right _ ⟨x.map fun a => a - 2, y.map fun a => a - 2, σ, hσ, ?_, ?_⟩
    · rw [List.map_append, List.map_append, down_up]
    · rw [List.map_append, List.map_append, down_up]

theorem heightSys_primrec : Primrec heightSys := by
  have h1 : Primrec fun rs : List (List ℕ × List ℕ) => 1 :: (up (ruleLetters rs) ++ [0]) :=
    Primrec.list_cons.comp (Primrec.const 1) (Primrec.list_append.comp (up_primrec.comp ruleLetters_primrec)
      (Primrec.const [0]))
  have h2 : Primrec fun ρ : List ℕ × List ℕ => (up ρ.1, up ρ.2) :=
    Primrec.pair (up_primrec.comp Primrec.fst) (up_primrec.comp Primrec.snd)
  exact Primrec.list_cons.comp (Primrec.pair (Primrec.const [0, 1]) h1)
    (Primrec.list_map Primrec.id (h2.comp Primrec.snd).to₂)

/-- The hypothesis is Matiyasevich's theorem. The class `X` of the orientable systems is arbitrary
between the function `2 ^ n` with polynomials on one side, and all functions that are defined by addition,
multiplication and exponentiation on the other side. No computable function decides, for three string rules
that terminate together, if the three rules belong to `X`. -/
theorem not_computable_three_exp (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    {X : List (List ℕ × List ℕ) → Prop} (h1 : ∀ rs, BasicExpOriented rs → X rs)
    (h2 : ∀ rs, X rs → ExpOriented rs) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ ρ₁ ρ₂ ρ₃, StrTerminates [ρ₁, ρ₂, ρ₃] → (f [ρ₁, ρ₂, ρ₃] = true ↔ X [ρ₁, ρ₂, ρ₃]) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (heightSys (twoSys (chainE p))),
    hf.comp (heightSys_primrec.comp (twoSys_primrec.comp chainE_primrec)).to_comp, ?_⟩)
  funext p
  have h3 : X (heightSys (twoSys (chainE p))) ↔ SolvablePos ℕ p :=
    ⟨fun hx => (chainE_solvable p).1 ((two_poly_iff _).1.1 (poly_of_heightSys (h2 _ hx))),
      fun hp => h1 _ (heightSys_of_poly (natPoly_of_linear ((two_linear_iff _).1.2 ((chainE_solvable p).2 hp))))⟩
  exact propext ((h _ _ _ (heightSys_terminates (two_terminates (chainE p)))).trans h3).symm

end Exponential

/-! ## Matrices of a fixed dimension -/

section Dimension

variable {E : Eqs}

/-- The two rules of the equations and the rule `o w -> empty` for the free letter `o` and the word `w` of all
letters of the two rules. -/
def posSys (E : Eqs) : List (List ℕ × List ℕ) := (4 :: ruleLetters (twoSys E), []) :: twoSys E

theorem free_letter {ρ : List ℕ × List ℕ} (hρ : ρ ∈ twoSys E) : (∀ x ∈ ρ.1, x ≠ 4) ∧ ∀ x ∈ ρ.2, x ≠ 4 := by
  rcases List.mem_cons.1 hρ with rfl | hρ
  · exact ⟨fun _ hx => rule_letters (toE_pure E) (Or.inl (Or.inl hx)),
      fun _ hx => rule_letters (toE_pure E) (Or.inl (Or.inr hx))⟩
  · rw [List.mem_singleton.1 hρ]
    exact ⟨fun _ hx => rule_letters (toE_pure E) (Or.inr (Or.inl hx)),
      fun _ hx => rule_letters (toE_pure E) (Or.inr (Or.inr hx))⟩

theorem free_ruleLetters {x : ℕ} (hx : x ∈ ruleLetters (twoSys E)) : x ≠ 4 := by
  obtain ⟨ρ, hρ, h⟩ := List.mem_flatMap.1 hx
  rcases List.mem_append.1 h with h | h
  · exact (free_letter hρ).1 x h
  · exact (free_letter hρ).2 x h

theorem linVal_congr {m c m' c' : ℕ → ℕ} {w : List ℕ} (h : ∀ a ∈ w, m a = m' a ∧ c a = c' a) (x : ℕ) :
    linVal m c w x = linVal m' c' w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show m a * linVal m c w x + c a = m' a * linVal m' c' w x + c' a
    rw [ih fun b hb => h b (List.mem_cons_of_mem _ hb), (h a List.mem_cons_self).1, (h a List.mem_cons_self).2]

/-- Linear functions that orient the three rules, with arbitrary natural numbers as leading coefficients, give
a solution of the equations. -/
theorem solves_of_posSys {m c : ℕ → ℕ} (h : ∀ ρ ∈ posSys E, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x) :
    ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := by
  have h1 := (slope_const (h _ List.mem_cons_self)).1
  have h2 : ∀ a ∈ ruleLetters (twoSys E), 1 ≤ m a := fun a ha => by
    by_contra h3
    have h4 : m a = 0 := by omega
    have h5 : ((4 :: ruleLetters (twoSys E)).map m).prod = 0 :=
      List.prod_eq_zero (h4 ▸ List.mem_map_of_mem (List.mem_cons_of_mem _ ha))
    rw [h5] at h1
    exact absurd (show (1 : ℕ) ≤ 0 from h1) (by decide)
  refine (two_linear_iff E).1.1 ⟨fun a => max 1 (m a), c, fun a => le_max_left _ _, fun ρ hρ x => ?_⟩
  have h3 : ∀ w : List ℕ, (∀ a ∈ w, a ∈ ruleLetters (twoSys E)) →
      linVal (fun a => max 1 (m a)) c w x = linVal m c w x := fun w hw =>
    linVal_congr (fun a ha => ⟨max_eq_right (h2 a (hw a ha)), rfl⟩) x
  rw [h3 _ (mem_ruleLetters hρ).1, h3 _ (mem_ruleLetters hρ).2]
  exact h ρ (List.mem_cons_of_mem _ hρ) x

/-- A solution of the equations gives linear functions with positive leading coefficients that orient the
three rules. -/
theorem posSys_of_solves (h : ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) : LinOriented (posSys E) := by
  obtain ⟨m, c, hm, h1⟩ := (two_linear_iff E).1.2 h
  refine ⟨fun a => if a = 4 then 1 else m a, fun a => if a = 4 then 1 else c a, fun a => ?_, fun ρ hρ x => ?_⟩
  · show 1 ≤ if a = 4 then 1 else m a
    split_ifs
    · exact le_rfl
    · exact hm a
  have h3 : ∀ w : List ℕ, (∀ a ∈ w, a ≠ 4) → ∀ x,
      linVal (fun a => if a = 4 then 1 else m a) (fun a => if a = 4 then 1 else c a) w x = linVal m c w x :=
    fun w hw x => linVal_congr (fun a ha => ⟨if_neg (hw a ha), if_neg (hw a ha)⟩) x
  rcases List.mem_cons.1 hρ with rfl | hρ
  · show x < 1 * linVal _ _ (ruleLetters (twoSys E)) x + 1
    rw [h3 _ fun a ha => free_ruleLetters ha, linVal_eq]
    have h4 := prod_pos_map hm (ruleLetters (twoSys E))
    have h5 : x ≤ ((ruleLetters (twoSys E)).map m).prod * x := Nat.le_mul_of_pos_left _ h4
    omega
  · rw [h3 _ (free_letter hρ).1, h3 _ (free_letter hρ).2]
    exact h1 ρ hρ x

theorem posSys_terminates (E : Eqs) : StrTerminates (posSys E) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) fun v u => StrStep (twoSys E) u v)
    fun w : List ℕ => (cnt (wt 4) w, w)) ?_
    (InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf (two_terminates E)))
  rintro v u ⟨x, y, ρ, hρ, rfl, rfl⟩
  show Prod.Lex _ _ (cnt (wt 4) (x ++ (ρ.2 ++ y)), _) (cnt (wt 4) (x ++ (ρ.1 ++ y)), _)
  rcases List.mem_cons.1 hρ with rfl | hρ
  · refine Prod.Lex.left _ _ ?_
    show cnt (wt 4) (x ++ ([] ++ y)) < cnt (wt 4) (x ++ ((4 :: ruleLetters (twoSys E)) ++ y))
    rw [cnt_append, cnt_append, cnt_append, cnt_append, cnt_cons]
    show cnt (wt 4) x + (0 + cnt (wt 4) y) < cnt (wt 4) x + (1 + cnt (wt 4) (ruleLetters (twoSys E)) + cnt (wt 4) y)
    omega
  · have h1 : ∀ w : List ℕ, (∀ a ∈ w, a ≠ 4) → cnt (wt 4) w = 0 := fun w hw => cnt_zero fun a ha => if_neg (hw a ha)
    have h2 : cnt (wt 4) (x ++ (ρ.2 ++ y)) = cnt (wt 4) (x ++ (ρ.1 ++ y)) := by
      rw [cnt_append, cnt_append, cnt_append, cnt_append, h1 _ (free_letter hρ).1, h1 _ (free_letter hρ).2]
    rw [h2]
    exact Prod.Lex.right _ ⟨x, y, ρ, hρ, rfl, rfl⟩

theorem posSys_primrec : Primrec posSys :=
  Primrec.list_cons.comp (Primrec.pair (Primrec.list_cons.comp (Primrec.const 4)
    (ruleLetters_primrec.comp twoSys_primrec)) (Primrec.const [])) twoSys_primrec

/-- The transfer to the dimension `d + 1` adds `8 d + 6` rules. -/
theorem liftSys_length (d : ℕ) (rs : List (List ℕ × List ℕ)) : (liftSys d rs).length = 8 * d + 6 + rs.length := by
  have h1 : ∀ i, (chR d i).length = 8 := fun i => rfl
  have h2 : ∀ L : List ℕ, (L.flatMap fun i => chR d (i + 1)).length = 8 * L.length := fun L => by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.flatMap_cons, List.length_append, h1, ih, List.length_cons]
      omega
  rw [liftSys, List.length_append, List.length_append, h2, List.length_range, List.length_map]
  show 6 + _ = _
  omega

/-- The hypothesis is Matiyasevich's theorem. Let `d + 1` be a dimension and `J` a nonempty set of
coordinates, and let `X` be a property of string rewriting systems between the monotone orientation for `J` with
the step one and the orientation for some set of strict coordinates and some step. No computable function
gives the right answer for `X` on each terminating system with at most `8 (d + 1) + 1` rules. -/
theorem not_computable_rules_dim (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) (d : ℕ)
    {J : Set (Fin (d + 1))} (hJ : J.Nonempty) {X : List (List ℕ × List ℕ) → Prop}
    (h1 : ∀ rs, (∃ I : Interpretation ℕ strSig (d + 1), I.IsMonotone J ∧
      ∀ ρ ∈ rs, I.Orients J 1 (strT ρ.1) (strT ρ.2)) → X rs)
    (h2 : ∀ rs, X rs → ∃ (J : Set (Fin (d + 1))) (δ : ℕ), 0 < δ ∧
      ∃ I : Interpretation ℕ strSig (d + 1), ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, rs.length ≤ 8 * (d + 1) + 1 → StrTerminates rs → (f rs = true ↔ X rs) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (liftSys d (posSys (chainE p))),
    hf.comp ((liftSys_primrec d).comp (posSys_primrec.comp chainE_primrec)).to_comp, ?_⟩)
  funext p
  have h3 := h (liftSys d (posSys (chainE p)))
    (by rw [liftSys_length]; show 8 * d + 6 + 3 ≤ _; omega) (lift_terminates d (posSys_terminates _))
  refine propext ⟨fun hs => h3.2 (h1 _ (lift_of_linear (posSys_of_solves ((chainE_solvable p).2 hs)) hJ)),
    fun hf' => ?_⟩
  obtain ⟨J', δ, hδ, I, ho⟩ := h2 _ (h3.1 hf')
  obtain ⟨m, c, hmc⟩ := linear_of_lift hδ ho
  exact (chainE_solvable p).1 (solves_of_posSys hmc)

end Dimension

end ObservationBoundary.Meta.MatrixTermination
