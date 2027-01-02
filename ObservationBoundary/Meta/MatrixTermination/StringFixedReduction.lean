/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StringFixedDimension
import ObservationBoundary.Meta.MatrixTermination.StringRewritingReduction

set_option autoImplicit false

/-!
# No algorithm for matrix interpretations of a fixed dimension of string rewriting systems

A polynomial equation with coefficients in the natural numbers becomes a list of equations `y = 1 + w` and
`u = w` between products of unknowns. The string rewriting system of these equations terminates, and it is
a primitive recursive function of the polynomial equation. Matiyasevich's theorem then excludes an
algorithm that decides, for a finite terminating string rewriting system, if a matrix interpretation of
dimension `D` over the natural numbers orients it. This holds for each `D` of at least one. For `D = 1`
the interpretations are the linear functions `m x + c` with `m` of at least one.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Weights of words -/

section Weights

variable {A B : Type*}

/-- The sum of a weight over the letters of a word. -/
def cnt (f : A → ℕ) (w : List A) : ℕ := (w.map f).sum

/-- The weighted number of pairs of places with the first letter in front of the second letter. -/
def invs (f g : A → ℕ) : List A → ℕ
  | [] => 0
  | x :: w => f x * cnt g w + invs f g w

theorem cnt_append (f : A → ℕ) (u w : List A) : cnt f (u ++ w) = cnt f u + cnt f w := by
  unfold cnt
  rw [List.map_append, List.sum_append]

theorem cnt_cons (f : A → ℕ) (x : A) (w : List A) : cnt f (x :: w) = f x + cnt f w := by
  unfold cnt
  rw [List.map_cons, List.sum_cons]

theorem cnt_nil (f : A → ℕ) : cnt f [] = 0 := rfl

theorem invs_cons (f g : A → ℕ) (x : A) (w : List A) :
    invs f g (x :: w) = f x * cnt g w + invs f g w := rfl

theorem invs_nil (f g : A → ℕ) : invs f g [] = 0 := rfl

theorem invs_append (f g : A → ℕ) (u w : List A) :
    invs f g (u ++ w) = invs f g u + cnt f u * cnt g w + invs f g w := by
  induction u with
  | nil =>
    rw [List.nil_append, invs_nil, cnt_nil]
    ring
  | cons x u ih =>
    rw [List.cons_append, invs_cons, invs_cons, cnt_cons, cnt_append, ih]
    ring

theorem cnt_map (f : B → ℕ) (h : A → B) (w : List A) : cnt f (w.map h) = cnt (fun x => f (h x)) w := by
  unfold cnt
  rw [List.map_map]
  rfl

theorem invs_map (f g : B → ℕ) (h : A → B) (w : List A) :
    invs f g (w.map h) = invs (fun x => f (h x)) (fun x => g (h x)) w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [List.map_cons, invs_cons, invs_cons, ih, cnt_map]

theorem cnt_zero {f : A → ℕ} {w : List A} (h : ∀ x ∈ w, f x = 0) : cnt f w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [cnt_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem invs_zero {f g : A → ℕ} {w : List A} (h : ∀ x ∈ w, f x = 0) : invs f g w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [invs_cons, h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy), zero_mul]

/-- The weight of the letter with the number `k`. -/
def wt (k n : ℕ) : ℕ := if n = k then 1 else 0

/-- The number of letters `e` and the number of pairs with `a` in front of `c`. -/
def pot (w : List ℕ) : ℕ := cnt (wt 4) w + invs (wt 5) (wt 6) w

theorem pot_split (x y r : List ℕ) : pot (x ++ (r ++ y)) =
    pot x + pot y + cnt (wt 5) x * cnt (wt 6) y + pot r + cnt (wt 5) x * cnt (wt 6) r +
      cnt (wt 5) r * cnt (wt 6) y := by
  unfold pot
  simp only [cnt_append, invs_append]
  ring

/-- A rule that lowers neither the number of letters nor the number of pairs does so in each context. -/
theorem pot_ctx {l r : List ℕ} (hA : cnt (wt 5) r ≤ cnt (wt 5) l) (hC : cnt (wt 6) r ≤ cnt (wt 6) l)
    (x y : List ℕ) : (pot r ≤ pot l → pot (x ++ (r ++ y)) ≤ pot (x ++ (l ++ y))) ∧
      (pot r < pot l → pot (x ++ (r ++ y)) < pot (x ++ (l ++ y))) := by
  rw [pot_split, pot_split]
  have h1 : cnt (wt 5) x * cnt (wt 6) r ≤ cnt (wt 5) x * cnt (wt 6) l := Nat.mul_le_mul_left _ hC
  have h2 : cnt (wt 5) r * cnt (wt 6) y ≤ cnt (wt 5) l * cnt (wt 6) y := Nat.mul_le_mul_right _ hA
  exact ⟨fun h => by omega, fun h => by omega⟩

end Weights

/-! ## Termination of the system -/

section Termination

variable {D : ℕ}

/-- The weights in letters. -/
def lw (k : ℕ) : Lt D → ℕ
  | .e => if k = 4 then 1 else 0
  | .a => if k = 5 then 1 else 0
  | .c => if k = 6 then 1 else 0
  | _ => 0

theorem wt_cd {k : ℕ} (hk : k = 4 ∨ k = 5 ∨ k = 6) (x : Lt D) : wt k (cd x) = lw k x := by
  rcases hk with rfl | rfl | rfl <;> cases x <;> simp only [wt, lw, cd] <;>
    first | rfl | exact if_neg (by omega)

theorem cnt_cd {k : ℕ} (hk : k = 4 ∨ k = 5 ∨ k = 6) (w : List (Lt D)) :
    cnt (wt k) (w.map cd) = cnt (lw k) w := by
  rw [cnt_map]
  exact congrArg (fun f => cnt f w) (funext fun x => wt_cd hk x)

theorem invs_cd (w : List (Lt D)) :
    invs (wt 5) (wt 6) (w.map cd) = invs (lw 5) (lw 6) w := by
  rw [invs_map]
  exact congrArg₂ (fun f g => invs f g w) (funext fun x => wt_cd (Or.inr (Or.inl rfl)) x)
    (funext fun x => wt_cd (Or.inr (Or.inr rfl)) x)

/-- The rule does not raise the weights. -/
def Flat (r : Rl D) : Prop :=
  cnt (lw 5) r.2 ≤ cnt (lw 5) r.1 ∧ cnt (lw 6) r.2 ≤ cnt (lw 6) r.1 ∧
    cnt (lw 4) r.2 + invs (lw 5) (lw 6) r.2 ≤ cnt (lw 4) r.1 + invs (lw 5) (lw 6) r.1

theorem vars_zero (k : ℕ) (w : List ℕ) : cnt (lw k) (w.map (Lt.v (D := D))) = 0 :=
  cnt_zero fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    rfl

theorem vars_invs (w : List ℕ) : invs (lw 5) (lw 6) (w.map (Lt.v (D := D))) = 0 :=
  invs_zero fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
    rfl

theorem flat_t {b : Lt D} (hb : ∀ k, lw k b = 0) : ∀ r ∈ tRules b, Flat r := by
  intro r hr
  have h0 : ∀ k, lw k (.t : Lt D) = 0 := fun _ => rfl
  have h1 : ∀ k, lw k (.t1 : Lt D) = 0 := fun _ => rfl
  have h2 : ∀ k, lw k (.t2 : Lt D) = 0 := fun _ => rfl
  simp only [tRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [cnt_cons, cnt_nil, invs_cons, invs_nil, hb, h0, h1, h2]

theorem flat_base : ∀ r ∈ baseRules D, Flat r := by
  refine forall_base (flat_t fun _ => rfl) (fun σ => flat_t fun _ => rfl) ?_ ?_ ?_
  · intro r hr
    simp only [fewRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
      simp [cnt_cons, cnt_nil, invs_cons, invs_nil, lw]
  · intro σ τ r hr
    simp only [prodRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
      simp [cnt_cons, cnt_nil, invs_cons, invs_nil, lw]
  · intro σ _
    refine ⟨?_, ?_, ?_⟩ <;> simp [cnt_cons, cnt_nil, invs_cons, invs_nil, lw]

theorem flat_sc (x : Lt D) : ∀ r ∈ scRules x, Flat r := by
  refine forall_scRules ?_ (fun σ => ?_) fun σ => ?_ <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [cnt_cons, cnt_nil, invs_cons, invs_nil, lw]

theorem flat_plus (q : ℕ × List ℕ) : ∀ r ∈ plusRules (D := D) q, Flat r := by
  intro r hr
  simp only [plusRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [cnt_cons, cnt_nil, cnt_append, invs_cons, invs_nil, invs_append, vars_zero, vars_invs, lw]

theorem mono_strict (q : List ℕ × List ℕ) : ∀ r ∈ monoRules (D := D) q,
    cnt (lw 5) r.2 ≤ cnt (lw 5) r.1 ∧ cnt (lw 6) r.2 ≤ cnt (lw 6) r.1 ∧
      cnt (lw 4) r.2 + invs (lw 5) (lw 6) r.2 < cnt (lw 4) r.1 + invs (lw 5) (lw 6) r.1 := by
  intro r hr
  simp only [monoRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [cnt_cons, invs_cons, vars_zero, vars_invs, lw]

theorem eval_strT_append (I : Interpretation ℕ strSig D) (α : Unit → Fin D → ℕ) (u w : List ℕ) :
    I.eval α (strT (u ++ w)) = I.eval (fun _ => I.eval α (strT w)) (strT u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show I.eval α (strT (a :: (u ++ w))) = _
    rw [eval_strT_cons, eval_strT_cons, ih]

/-- A drop in every coordinate stays in every context, if every matrix has a positive entry in every
row. -/
theorem eval_lt_ctx {I : Interpretation ℕ strSig D} (hrow : ∀ a i, ∃ j, 1 ≤ lmat I a i j)
    {l r : List ℕ} (h : ∀ α i, I.eval α (strT r) i < I.eval α (strT l) i)
    (α : Unit → Fin D → ℕ) (x y : List ℕ) :
    ∀ i, I.eval α (strT (x ++ (r ++ y))) i < I.eval α (strT (x ++ (l ++ y))) i := by
  induction x with
  | nil =>
    intro i
    show I.eval α (strT (r ++ y)) i < I.eval α (strT (l ++ y)) i
    rw [eval_strT_append, eval_strT_append]
    exact h _ i
  | cons a x ih =>
    intro i
    show I.eval α (strT (a :: (x ++ (r ++ y)))) i < I.eval α (strT (a :: (x ++ (l ++ y)))) i
    rw [eval_strT_cons, eval_strT_cons]
    obtain ⟨j, hj⟩ := hrow a i
    show ∑ k, lmat I a i k * I.eval α (strT (x ++ (r ++ y))) k + lvec I a i <
      ∑ k, lmat I a i k * I.eval α (strT (x ++ (l ++ y))) k + lvec I a i
    exact Nat.add_lt_add_right (Finset.sum_lt_sum (fun k _ => Nat.mul_le_mul_left _ (ih k).le)
      ⟨j, Finset.mem_univ j, Nat.mul_lt_mul_of_pos_left (ih j) hj⟩) _

/-- The string system terminates if the equations `y = 1 + w` alone have a solution in positive
numbers. The equations `u = w` play no part here: each of their rules uses up one letter `e`, and the
system makes only as many letters `e` as there are pairs of `a` in front of `c`. -/
theorem fixSys_terminates (d : ℕ) {E : Eqs} {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k)
    (h : ∀ r ∈ E.1, m r.1 = 1 + (r.2.map m).prod) : StrTerminates (fixSys (d + 1) E) := by
  let I : Interpretation ℕ strSig (d + 1) := fI m (bnd m E)
  have hrow : ∀ a i, ∃ j, 1 ≤ lmat I a i j := fun a i => (fI_entries (γ := bnd m E) hm a i).1
  have hγ : 2 ≤ bnd m E := Nat.le_add_right _ _
  have hpot : ∀ w : List (Lt (d + 1)), pot (w.map cd) = cnt (lw 4) w + invs (lw 5) (lw 6) w := by
    intro w
    unfold pot
    rw [cnt_cd (Or.inl rfl), invs_cd]
  have hflat : ∀ r : Rl (d + 1), r ∈ baseRules (d + 1) ∨ r ∈ allSc (d + 1) E ∨
      r ∈ E.1.flatMap plusRules → Flat r := by
    rintro r (hr | hr | hr)
    · exact flat_base r hr
    · exact forall_sc (E := E) (fun x _ => flat_sc x) r hr
    · obtain ⟨q, _, hr⟩ := List.mem_flatMap.1 hr
      exact flat_plus q r hr
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
    fun w : List ℕ => (pot w, I.eval 0 (strT w) 0)) ?_
    (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  intro v u hvu
  obtain ⟨x, y, ρ, hρ, rfl, rfl⟩ := hvu
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hρ
  show Prod.Lex (· < ·) (· < ·) (pot (x ++ (r.2.map cd ++ y)), _) (pot (x ++ (r.1.map cd ++ y)), _)
  rw [Prod.lex_def]
  have split : (r ∈ baseRules (d + 1) ∨ r ∈ allSc (d + 1) E ∨ r ∈ E.1.flatMap plusRules) ∨
      r ∈ E.2.flatMap monoRules := by
    rcases List.mem_append.1 hr with hr | hr
    · exact Or.inl (Or.inl hr)
    rcases List.mem_append.1 hr with hr | hr
    · exact Or.inl (Or.inr (Or.inl hr))
    rcases List.mem_append.1 hr with hr | hr
    · exact Or.inl (Or.inr (Or.inr hr))
    · exact Or.inr hr
  rcases split with hr | hr
  · obtain ⟨h1, h2, h3⟩ := hflat r hr
    have h4 := (pot_ctx (l := r.1.map cd) (r := r.2.map cd)
      (by rwa [cnt_cd (Or.inr (Or.inl rfl)), cnt_cd (Or.inr (Or.inl rfl))])
      (by rwa [cnt_cd (Or.inr (Or.inr rfl)), cnt_cd (Or.inr (Or.inr rfl))]) x y).1
      (by rwa [hpot, hpot])
    have h5 := eval_lt_ctx hrow (fun α i => low_eval
      (low_of_plus hγ hm (fun k hk => le_bnd hk) h hr) α i) 0 x y 0
    rcases Nat.lt_or_eq_of_le h4 with h6 | h6
    · exact Or.inl h6
    · exact Or.inr ⟨h6, h5⟩
  · obtain ⟨q, _, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨h1, h2, h3⟩ := mono_strict q r hr
    exact Or.inl ((pot_ctx (l := r.1.map cd) (r := r.2.map cd)
      (by rwa [cnt_cd (Or.inr (Or.inl rfl)), cnt_cd (Or.inr (Or.inl rfl))])
      (by rwa [cnt_cd (Or.inr (Or.inr rfl)), cnt_cd (Or.inr (Or.inr rfl))]) x y).2
      (by rwa [hpot, hpot]))

end Termination

/-! ## A polynomial equation as a list of equations -/

section Polynomials

/-- The number of an unknown of the polynomial equation. -/
def nv (k : ℕ) : ℕ := Nat.pair 0 k

/-- The numbers of the new unknowns for a list of monomials: the value plus one for `i = 0`, and four
auxiliary products. -/
def nS (i : ℕ) (L : List (List ℕ)) : ℕ := Nat.pair (i + 1) (Encodable.encode L)

/-- The equations `y = 1 + w`. With `s`, `z`, `x` for the value plus one of the tail, the value plus one of
the list and the value of the first monomial they are `a = 1 + sz`, `b = 1 + xz`, `c = 1 + sx`,
`d = 1 + zzc`. -/
def plusL : List (List ℕ) → List (ℕ × List ℕ)
  | [] => []
  | X :: L =>
    (nS 1 (X :: L), [nS 0 L, nS 0 (X :: L)]) ::
    (nS 2 (X :: L), X.map nv ++ [nS 0 (X :: L)]) ::
    (nS 3 (X :: L), nS 0 L :: X.map nv) ::
    (nS 4 (X :: L), [nS 0 (X :: L), nS 0 (X :: L), nS 3 (X :: L)]) :: plusL L

/-- The equations `u = w`: the value plus one of the empty list is one, and `ab = d`. -/
def monoL : List (List ℕ) → List (List ℕ × List ℕ)
  | [] => [([nS 0 [], nS 0 []], [nS 0 []])]
  | X :: L => ([nS 1 (X :: L), nS 2 (X :: L)], [nS 4 (X :: L)]) :: monoL L

/-- The equations of a polynomial equation. -/
def chainE (p : List (List ℕ) × List (List ℕ)) : Eqs :=
  (plusL p.1 ++ plusL p.2, ([nS 0 p.1], [nS 0 p.2]) :: (monoL p.1 ++ monoL p.2))

/-- The identity behind the equations: `(1 + sz)(1 + xz) = 1 + zz(1 + sx)` holds for a positive `z` if and
only if `z = s + x`. -/
theorem sum_of_products {s x z : ℕ} (hz : 1 ≤ z)
    (h : (1 + s * z) * (1 + x * z) = 1 + z * (z * (1 + s * x))) : z = s + x := by
  have e1 : (1 + s * z) * (1 + x * z) = 1 + z * (s + x) + s * x * (z * z) := by ring
  have e2 : 1 + z * (z * (1 + s * x)) = 1 + z * z + s * x * (z * z) := by ring
  rw [e1, e2] at h
  exact (Nat.eq_of_mul_eq_mul_left hz (by omega : z * (s + x) = z * z)).symm

theorem value_of_solves {μ : ℕ → ℕ} (hμ : ∀ k, 1 ≤ μ k) (L : List (List ℕ))
    (h1 : ∀ r ∈ plusL L, μ r.1 = 1 + (r.2.map μ).prod)
    (h2 : ∀ r ∈ monoL L, (r.1.map μ).prod = (r.2.map μ).prod) :
    μ (nS 0 L) = 1 + value (fun k => μ (nv k)) L := by
  induction L with
  | nil =>
    have h3 : μ (nS 0 []) * (μ (nS 0 []) * 1) = μ (nS 0 []) * 1 := h2 _ List.mem_cons_self
    have h4 := Nat.eq_of_mul_eq_mul_left (hμ (nS 0 [])) h3
    show μ (nS 0 []) = 1 + 0
    omega
  | cons X L ih =>
    have hs := ih (fun r hr => h1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))) fun r hr => h2 r (List.mem_cons_of_mem _ hr)
    have ha : μ (nS 1 (X :: L)) = 1 + μ (nS 0 L) * (μ (nS 0 (X :: L)) * 1) := h1 _ List.mem_cons_self
    have hb := h1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc := h1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hd : μ (nS 4 (X :: L)) = 1 + μ (nS 0 (X :: L)) * (μ (nS 0 (X :: L)) * (μ (nS 3 (X :: L)) * 1)) :=
      h1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have he : μ (nS 1 (X :: L)) * (μ (nS 2 (X :: L)) * 1) = μ (nS 4 (X :: L)) * 1 :=
      h2 _ List.mem_cons_self
    have hx : ((X.map nv).map μ).prod = (X.map fun k => μ (nv k)).prod := by
      rw [List.map_map]
      rfl
    have hb' : μ (nS 2 (X :: L)) = 1 + (X.map fun k => μ (nv k)).prod * μ (nS 0 (X :: L)) := by
      rw [← hx]
      refine hb.trans ?_
      rw [List.map_append, List.prod_append]
      show 1 + _ * (μ (nS 0 (X :: L)) * 1) = _
      rw [mul_one]
    have hc' : μ (nS 3 (X :: L)) = 1 + μ (nS 0 L) * (X.map fun k => μ (nv k)).prod := by
      rw [← hx]
      exact hc
    simp only [mul_one] at ha hd he
    rw [ha, hb', hd, hc'] at he
    have h3 := sum_of_products (hμ (nS 0 (X :: L))) he
    rw [h3, hs]
    show 1 + value _ L + _ = 1 + ((X.map fun k => μ (nv k)).prod + value _ L)
    omega

/-- The values of the new unknowns. -/
def auxV (m : ℕ → ℕ) (i : ℕ) : List (List ℕ) → ℕ
  | [] => 1
  | X :: L =>
    let s := 1 + value m L
    let x := (X.map m).prod
    match i with
    | 0 => s + x
    | 1 => 1 + s * (s + x)
    | 2 => 1 + x * (s + x)
    | 3 => 1 + s * x
    | _ => 1 + (s + x) * ((s + x) * (1 + s * x))

/-- The assignment of all unknowns that belongs to an assignment of the unknowns of the polynomials. -/
def allV (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  match (Nat.unpair n).1 with
  | 0 => m (Nat.unpair n).2
  | i + 1 => ((Encodable.decode (α := List (List ℕ)) (Nat.unpair n).2).map (auxV m i)).getD 1

theorem allV_nv (m : ℕ → ℕ) (k : ℕ) : allV m (nv k) = m k := by
  unfold allV nv
  rw [Nat.unpair_pair]

theorem allV_nS (m : ℕ → ℕ) (i : ℕ) (L : List (List ℕ)) : allV m (nS i L) = auxV m i L := by
  unfold allV nS
  rw [Nat.unpair_pair]
  show ((Encodable.decode (Encodable.encode L)).map (auxV m i)).getD 1 = _
  rw [Encodable.encodek]
  rfl

theorem auxV_zero (m : ℕ → ℕ) (L : List (List ℕ)) : auxV m 0 L = 1 + value m L := by
  cases L with
  | nil => rfl
  | cons X L =>
    show 1 + value m L + (X.map m).prod = 1 + ((X.map m).prod + value m L)
    omega

theorem auxV_pos (m : ℕ → ℕ) (i : ℕ) (L : List (List ℕ)) : 1 ≤ auxV m i L := by
  cases L with
  | nil => exact le_rfl
  | cons X L =>
    rcases i with _ | _ | _ | _ | i
    · show 1 ≤ 1 + value m L + (X.map m).prod
      omega
    · exact Nat.le_add_right 1 _
    · exact Nat.le_add_right 1 _
    · exact Nat.le_add_right 1 _
    · exact Nat.le_add_right 1 _

theorem allV_pos {m : ℕ → ℕ} (hm : ∀ k, 1 ≤ m k) (n : ℕ) : 1 ≤ allV m n := by
  unfold allV
  split
  · exact hm _
  · rename_i i _
    cases Encodable.decode (α := List (List ℕ)) (Nat.unpair n).2 with
    | none => exact le_rfl
    | some L => exact auxV_pos m i L

theorem map_allV (m : ℕ → ℕ) (X : List ℕ) : ((X.map nv).map (allV m)).prod = (X.map m).prod := by
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left fun k _ => allV_nv m k)

theorem plusL_allV (m : ℕ → ℕ) (L : List (List ℕ)) :
    ∀ r ∈ plusL L, allV m r.1 = 1 + (r.2.map (allV m)).prod := by
  induction L with
  | nil => exact fun r hr => absurd hr List.not_mem_nil
  | cons X L ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · show allV m (nS 1 (X :: L)) = 1 + allV m (nS 0 L) * (allV m (nS 0 (X :: L)) * 1)
      rw [allV_nS, allV_nS, allV_nS, mul_one, auxV_zero m L]
      rfl
    rcases List.mem_cons.1 hr with rfl | hr
    · show allV m (nS 2 (X :: L)) = 1 + ((X.map nv ++ [nS 0 (X :: L)]).map (allV m)).prod
      rw [List.map_append, List.prod_append, map_allV, allV_nS]
      show _ = 1 + _ * (allV m (nS 0 (X :: L)) * 1)
      rw [allV_nS, mul_one]
      rfl
    rcases List.mem_cons.1 hr with rfl | hr
    · show allV m (nS 3 (X :: L)) = 1 + allV m (nS 0 L) * ((X.map nv).map (allV m)).prod
      rw [map_allV, allV_nS, allV_nS, auxV_zero m L]
      rfl
    rcases List.mem_cons.1 hr with rfl | hr
    · show allV m (nS 4 (X :: L)) =
        1 + allV m (nS 0 (X :: L)) * (allV m (nS 0 (X :: L)) * (allV m (nS 3 (X :: L)) * 1))
      rw [allV_nS, allV_nS, allV_nS, mul_one]
      rfl
    · exact ih r hr

theorem monoL_allV (m : ℕ → ℕ) (L : List (List ℕ)) :
    ∀ r ∈ monoL L, (r.1.map (allV m)).prod = (r.2.map (allV m)).prod := by
  induction L with
  | nil =>
    intro r hr
    rw [monoL, List.mem_singleton] at hr
    subst hr
    show allV m (nS 0 []) * (allV m (nS 0 []) * 1) = allV m (nS 0 []) * 1
    rw [allV_nS]
    rfl
  | cons X L ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · show allV m (nS 1 (X :: L)) * (allV m (nS 2 (X :: L)) * 1) = allV m (nS 4 (X :: L)) * 1
      rw [allV_nS, allV_nS, allV_nS, mul_one, mul_one]
      show (1 + (1 + value m L) * (1 + value m L + (X.map m).prod)) *
          (1 + (X.map m).prod * (1 + value m L + (X.map m).prod)) =
        1 + (1 + value m L + (X.map m).prod) * ((1 + value m L + (X.map m).prod) *
          (1 + (1 + value m L) * (X.map m).prod))
      ring
    · exact ih r hr

/-- The equations `y = 1 + w` of a polynomial equation have a solution in positive numbers. -/
theorem chainE_plus (p : List (List ℕ) × List (List ℕ)) :
    ∀ r ∈ (chainE p).1, allV (fun _ => 1) r.1 = 1 + (r.2.map (allV fun _ => 1)).prod := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact plusL_allV _ _ r hr
  · exact plusL_allV _ _ r hr

/-- The list of equations has a solution in positive numbers if and only if the polynomial
equation has one. -/
theorem chainE_solvable (p : List (List ℕ) × List (List ℕ)) :
    (∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ (chainE p)) ↔ SolvablePos ℕ p := by
  constructor
  · rintro ⟨μ, hμ, h1, h2⟩
    refine ⟨fun k => μ (nv k), fun k => hμ _, ?_⟩
    have e1 := value_of_solves hμ p.1 (fun r hr => h1 r (List.mem_append_left _ hr))
      fun r hr => h2 r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
    have e2 := value_of_solves hμ p.2 (fun r hr => h1 r (List.mem_append_right _ hr))
      fun r hr => h2 r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
    have e3 : μ (nS 0 p.1) * 1 = μ (nS 0 p.2) * 1 := h2 _ List.mem_cons_self
    omega
  · rintro ⟨m, hm, h⟩
    refine ⟨allV m, allV_pos hm, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact plusL_allV m _ r hr
      · exact plusL_allV m _ r hr
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · show allV m (nS 0 p.1) * 1 = allV m (nS 0 p.2) * 1
        rw [allV_nS, allV_nS, auxV_zero, auxV_zero, h]
      rcases List.mem_append.1 hr with hr | hr
      · exact monoL_allV m _ r hr
      · exact monoL_allV m _ r hr

end Polynomials

/-! ## The map from polynomial equations to string systems -/

section Computability

/-- The numbers of the letters of all permutations. -/
noncomputable def permN (D : ℕ) : List ℕ := (perms D).map fun σ => cd (.g σ)

/-- The rules of a letter that commutes with all permutations, in numbers. -/
noncomputable def scN (D a : ℕ) : List (List ℕ × List ℕ) :=
  ([3, a], []) :: (permN D).flatMap fun g => [([3, a, g], [g, a]), ([3, g, a], [a, g])]

/-- The number of the letter of an unknown. -/
def vN (D k : ℕ) : ℕ := 7 + 3 * nP D + k

/-- The rules of an equation `u = w`, in numbers. -/
def monoN (D : ℕ) (r : List ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  [(4 :: r.1.map (vN D), r.2.map (vN D)), (4 :: r.2.map (vN D), r.1.map (vN D))]

/-- The rules of an equation `y = 1 + w`, in numbers. -/
def plusN (D : ℕ) (r : ℕ × List ℕ) : List (List ℕ × List ℕ) :=
  [(3 :: (r.2.map (vN D) ++ [vN D r.1]), vN D r.1 :: r.2.map (vN D)),
   (3 :: vN D r.1 :: r.2.map (vN D), r.2.map (vN D) ++ [vN D r.1]),
   ([3, 3, 3, 3] ++ (r.2.map (vN D) ++ [3, 3, 3, vN D r.1]), vN D r.1 :: ([3, 3, 3] ++ r.2.map (vN D))),
   (3 :: vN D r.1 :: ([3, 3, 3] ++ r.2.map (vN D)), [3, 3, 3] ++ (r.2.map (vN D) ++ [3, 3, 3, vN D r.1]))]

variable {D : ℕ}

/-- A rule in numbers. -/
noncomputable def rn (r : Rl D) : List ℕ × List ℕ := (r.1.map cd, r.2.map cd)

theorem map_vN (w : List ℕ) : (w.map (Lt.v (D := D))).map cd = w.map (vN D) := by
  rw [List.map_map]
  rfl

theorem scRules_rn (x : Lt D) : (scRules x).map rn = scN D (cd x) := by
  unfold scRules scN permN
  rw [List.map_cons, List.map_flatMap, List.flatMap_map]
  rfl

theorem monoRules_rn (r : List ℕ × List ℕ) : (monoRules (D := D) r).map rn = monoN D r := by
  simp only [monoRules, monoN, rn, List.map_cons, List.map_nil, map_vN, cd]

theorem plusRules_rn (r : ℕ × List ℕ) : (plusRules (D := D) r).map rn = plusN D r := by
  simp only [plusRules, plusN, rn, List.map_cons, List.map_nil, List.map_append, map_vN, cd, vN]

theorem fixSys_eq (E : Eqs) : fixSys D E = (baseRules D).map rn ++
    ((scN D 5 ++ (scN D 6 ++ (vars E).flatMap fun k => scN D (vN D k))) ++
      (E.1.flatMap (plusN D) ++ E.2.flatMap (monoN D))) := by
  show (lRules D E).map rn = _
  unfold lRules allSc
  rw [List.map_append, List.map_append, List.map_append, List.map_append, List.map_append,
    List.map_flatMap, List.map_flatMap, List.map_flatMap, scRules_rn, scRules_rn]
  simp only [scRules_rn, monoRules_rn, plusRules_rn]
  rfl

theorem vN_primrec (D : ℕ) : Primrec (vN D) := Primrec.nat_add.comp (Primrec.const _) Primrec.id

theorem map_vN_primrec (D : ℕ) : Primrec fun w : List ℕ => w.map (vN D) :=
  Primrec.list_map Primrec.id ((vN_primrec D).comp Primrec.snd).to₂

theorem scN_primrec (D : ℕ) : Primrec (scN D) := by
  have h3 : ∀ {f g : ℕ × ℕ → ℕ}, Primrec f → Primrec g →
      Primrec fun a : ℕ × ℕ => ([3, f a, g a] : List ℕ) := fun hf hg =>
    Primrec.list_cons.comp (Primrec.const 3) (Primrec.list_cons.comp hf
      (Primrec.list_cons.comp hg (Primrec.const [])))
  have h2 : ∀ {f g : ℕ × ℕ → ℕ}, Primrec f → Primrec g →
      Primrec fun a : ℕ × ℕ => ([f a, g a] : List ℕ) := fun hf hg =>
    Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.const []))
  have h1 : Primrec fun a : ℕ × ℕ =>
      ([([3, a.1, a.2], [a.2, a.1]), ([3, a.2, a.1], [a.1, a.2])] : List (List ℕ × List ℕ)) :=
    Primrec.list_cons.comp (Primrec.pair (h3 Primrec.fst Primrec.snd) (h2 Primrec.snd Primrec.fst))
      (Primrec.list_cons.comp (Primrec.pair (h3 Primrec.snd Primrec.fst)
        (h2 Primrec.fst Primrec.snd)) (Primrec.const []))
  exact Primrec.list_cons.comp
    (Primrec.pair (Primrec.list_cons.comp (Primrec.const 3)
      (Primrec.list_cons.comp Primrec.id (Primrec.const []))) (Primrec.const []))
    (Primrec.list_flatMap (Primrec.const _) h1.to₂)

theorem monoN_primrec (D : ℕ) : Primrec (monoN D) := by
  have h1 := (map_vN_primrec D).comp (Primrec.fst (α := List ℕ) (β := List ℕ))
  have h2 := (map_vN_primrec D).comp (Primrec.snd (α := List ℕ) (β := List ℕ))
  exact Primrec.list_cons.comp (Primrec.pair (Primrec.list_cons.comp (Primrec.const 4) h1) h2)
    (Primrec.list_cons.comp (Primrec.pair (Primrec.list_cons.comp (Primrec.const 4) h2) h1)
      (Primrec.const []))

theorem plusN_primrec (D : ℕ) : Primrec (plusN D) := by
  have hy : Primrec fun r : ℕ × List ℕ => vN D r.1 := (vN_primrec D).comp Primrec.fst
  have hw : Primrec fun r : ℕ × List ℕ => r.2.map (vN D) := (map_vN_primrec D).comp Primrec.snd
  have c : ∀ (n : ℕ) {f : ℕ × List ℕ → List ℕ}, Primrec f → Primrec fun r => n :: f r :=
    fun n _ hf => Primrec.list_cons.comp (Primrec.const n) hf
  have hy1 : Primrec fun r : ℕ × List ℕ => [vN D r.1] := Primrec.list_cons.comp hy (Primrec.const [])
  have h1 := Primrec.pair (c 3 (Primrec.list_append.comp hw hy1)) (Primrec.list_cons.comp hy hw)
  have h2 := Primrec.pair (c 3 (Primrec.list_cons.comp hy hw)) (Primrec.list_append.comp hw hy1)
  have hw3 := Primrec.list_append.comp hw (c 3 (c 3 (c 3 hy1)))
  have ow := c 3 (c 3 (c 3 hw))
  have h3 := Primrec.pair (c 3 (c 3 (c 3 (c 3 hw3)))) (Primrec.list_cons.comp hy ow)
  have h4 := Primrec.pair (c 3 (Primrec.list_cons.comp hy ow)) (c 3 (c 3 (c 3 hw3)))
  exact Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2 (Primrec.list_cons.comp h3
    (Primrec.list_cons.comp h4 (Primrec.const []))))

theorem vars_primrec : Primrec vars := by
  have h1 : Primrec fun r : ℕ × List ℕ => r.1 :: r.2 := Primrec.list_cons.comp Primrec.fst Primrec.snd
  have h2 : Primrec fun r : List ℕ × List ℕ => r.1 ++ r.2 :=
    Primrec.list_append.comp Primrec.fst Primrec.snd
  exact Primrec.list_append.comp (Primrec.list_flatMap Primrec.fst (h1.comp Primrec.snd).to₂)
    (Primrec.list_flatMap Primrec.snd (h2.comp Primrec.snd).to₂)

theorem fixSys_primrec (D : ℕ) : Primrec (fixSys D) := by
  refine Primrec.of_eq (Primrec.list_append.comp (Primrec.const ((baseRules D).map rn))
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const (scN D 5))
        (Primrec.list_append.comp (Primrec.const (scN D 6))
          (Primrec.list_flatMap vars_primrec
            (((scN_primrec D).comp (vN_primrec D)).comp Primrec.snd).to₂)))
      (Primrec.list_append.comp
        (Primrec.list_flatMap Primrec.fst ((plusN_primrec D).comp Primrec.snd).to₂)
        (Primrec.list_flatMap Primrec.snd ((monoN_primrec D).comp Primrec.snd).to₂)))) fun E => ?_
  exact (fixSys_eq E).symm

theorem nv_primrec : Primrec nv := Primrec₂.natPair.comp (Primrec.const 0) Primrec.id

theorem nS_primrec (i : ℕ) : Primrec (nS i) := Primrec₂.natPair.comp (Primrec.const (i + 1)) Primrec.encode

theorem plusL_primrec : Primrec plusL := by
  have hX : Primrec fun a : List (List ℕ) × (List ℕ × List (List ℕ) × List (ℕ × List ℕ)) => a.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hL : Primrec fun a : List (List ℕ) × (List ℕ × List (List ℕ) × List (ℕ × List ℕ)) => a.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hI : Primrec fun a : List (List ℕ) × (List ℕ × List (List ℕ) × List (ℕ × List ℕ)) => a.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hXL := Primrec.list_cons.comp hX hL
  have hS := fun i => (nS_primrec i).comp hXL
  have hs := (nS_primrec 0).comp hL
  have hx := Primrec.list_map hX (nv_primrec.comp Primrec.snd).to₂
  have e := Primrec.const (α := List (List ℕ) × (List ℕ × List (List ℕ) × List (ℕ × List ℕ)))
    ([] : List ℕ)
  have h1 := Primrec.pair (hS 1) (Primrec.list_cons.comp hs (Primrec.list_cons.comp (hS 0) e))
  have h2 := Primrec.pair (hS 2) (Primrec.list_append.comp hx (Primrec.list_cons.comp (hS 0) e))
  have h3 := Primrec.pair (hS 3) (Primrec.list_cons.comp hs hx)
  have h4 := Primrec.pair (hS 4) (Primrec.list_cons.comp (hS 0) (Primrec.list_cons.comp (hS 0)
    (Primrec.list_cons.comp (hS 3) e)))
  have hh := Primrec.list_cons.comp h1 (Primrec.list_cons.comp h2 (Primrec.list_cons.comp h3
    (Primrec.list_cons.comp h4 hI)))
  refine Primrec.of_eq (Primrec.list_rec Primrec.id (Primrec.const []) hh.to₂) fun L => ?_
  induction L with
  | nil => rfl
  | cons X L ih => exact congrArg (fun l => _ :: _ :: _ :: _ :: l) ih

theorem monoL_primrec : Primrec monoL := by
  have hX : Primrec fun a : List (List ℕ) × (List ℕ × List (List ℕ) × List (List ℕ × List ℕ)) =>
    a.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun a : List (List ℕ) × (List ℕ × List (List ℕ) × List (List ℕ × List ℕ)) =>
    a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hI : Primrec fun a : List (List ℕ) × (List ℕ × List (List ℕ) × List (List ℕ × List ℕ)) =>
    a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hXL := Primrec.list_cons.comp hX hL
  have hS := fun i => (nS_primrec i).comp hXL
  have e := Primrec.const (α := List (List ℕ) × (List ℕ × List (List ℕ) × List (List ℕ × List ℕ)))
    ([] : List ℕ)
  have hh := Primrec.list_cons.comp (Primrec.pair
    (Primrec.list_cons.comp (hS 1) (Primrec.list_cons.comp (hS 2) e))
    (Primrec.list_cons.comp (hS 4) e)) hI
  refine Primrec.of_eq (Primrec.list_rec Primrec.id
    (Primrec.const [([nS 0 [], nS 0 []], [nS 0 []])]) hh.to₂) fun L => ?_
  induction L with
  | nil => rfl
  | cons X L ih => exact congrArg (fun l => _ :: l) ih

theorem chainE_primrec : Primrec chainE := by
  have h1 := Primrec.fst (α := List (List ℕ)) (β := List (List ℕ))
  have h2 := Primrec.snd (α := List (List ℕ)) (β := List (List ℕ))
  have e := Primrec.const (α := List (List ℕ) × List (List ℕ)) ([] : List ℕ)
  exact Primrec.pair
    (Primrec.list_append.comp (plusL_primrec.comp h1) (plusL_primrec.comp h2))
    (Primrec.list_cons.comp (Primrec.pair
      (Primrec.list_cons.comp ((nS_primrec 0).comp h1) e)
      (Primrec.list_cons.comp ((nS_primrec 0).comp h2) e))
      (Primrec.list_append.comp (monoL_primrec.comp h1) (monoL_primrec.comp h2)))

end Computability

/-! ## The theorems -/

/-- The hypothesis is Matiyasevich's theorem. For each dimension `d + 1` and each class `X` of
string rewriting systems between the systems that a monotone interpretation of this dimension over the
natural numbers orients and the systems that some interpretation of this dimension over the natural numbers
orients, no computable function decides `X` on the terminating systems. -/
theorem not_computable_strings_fixed (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) (d : ℕ)
    {X : List (List ℕ × List ℕ) → Prop}
    (h1 : ∀ rs, (∃ I : Interpretation ℕ strSig (d + 1), I.IsMonotone Set.univ ∧
      ∀ J : Set (Fin (d + 1)), J.Nonempty → ∀ ρ ∈ rs, I.Orients J 1 (strT ρ.1) (strT ρ.2)) → X rs)
    (h2 : ∀ rs, X rs → ∃ (J : Set (Fin (d + 1))) (δ : ℕ), 0 < δ ∧
      ∃ I : Interpretation ℕ strSig (d + 1), ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ X rs) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2
    ⟨fun p => f (fixSys (d + 1) (chainE p)),
      hf.comp ((fixSys_primrec (d + 1)).comp chainE_primrec).to_comp, ?_⟩)
  funext p
  obtain ⟨hA, hB⟩ := fixSys_iff d (chainE p)
  have hp := h _ (fixSys_terminates d (allV_pos fun _ => le_rfl) (chainE_plus p))
  exact propext ⟨fun hs => hp.2 (h1 _ (hB.2 ((chainE_solvable p).2 hs))),
    fun hf' => (chainE_solvable p).1 (hA.1 (h2 _ (hp.1 hf')))⟩

/-- The value of a word for the linear functions `m a * x + c a`. -/
def linVal (m c : ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], x => x
  | a :: w, x => m a * linVal m c w x + c a

/-- Linear functions with positive leading coefficients lower the value of the left side of every rule. -/
def LinOriented (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ m c : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ ∀ ρ ∈ rs, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x

theorem eval_dim_one (I : Interpretation ℕ strSig 1) (α : Unit → Fin 1 → ℕ) (w : List ℕ) :
    I.eval α (strT w) 0 = linVal (fun a => lmat I a 0 0) (fun a => lvec I a 0) w (α () 0) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [eval_strT_cons]
    show ∑ j : Fin 1, lmat I a 0 j * I.eval α (strT w) j + lvec I a 0 = _
    rw [Fin.sum_univ_one, ih]
    rfl

/-- Linear functions. The hypothesis is Matiyasevich's theorem. No computable function decides, for
the finite terminating string rewriting systems, if linear functions over the natural numbers orient all
rules. -/
theorem not_computable_linear (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ LinOriented rs) := by
  have h0 : ∀ i : Fin (0 + 1), i = 0 := fun i => Subsingleton.elim (α := Fin 1) i 0
  refine not_computable_strings_fixed matiyasevich 0 ?_ ?_
  · rintro rs ⟨I, hI, h⟩
    refine ⟨fun a => lmat I a 0 0, fun a => lvec I a 0, fun a => ?_, fun ρ hρ x => ?_⟩
    · obtain ⟨j, _, hj⟩ := hI a (0 : Fin 1) 0 (Set.mem_univ _)
      rwa [h0 j] at hj
    · obtain ⟨i, _, hi⟩ := (h Set.univ ⟨0, Set.mem_univ 0⟩ ρ hρ fun _ _ => x).2
      rw [h0 i, eval_dim_one, eval_dim_one] at hi
      exact hi
  · rintro rs ⟨m, c, _, h⟩
    let I : Interpretation ℕ strSig 1 := ⟨fun a _ => Matrix.of fun _ _ => m a, fun a _ => c a⟩
    refine ⟨Set.univ, 1, one_pos, I, fun ρ hρ α => ?_⟩
    have h3 : I.eval α (strT ρ.2) 0 < I.eval α (strT ρ.1) 0 := by
      rw [eval_dim_one, eval_dim_one]
      exact h ρ hρ _
    exact ⟨fun i => by rw [h0 i]; exact h3.le, 0, Set.mem_univ 0, h3⟩

end ObservationBoundary.Meta.MatrixTermination
