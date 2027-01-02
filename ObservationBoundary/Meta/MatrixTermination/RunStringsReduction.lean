/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunStrings

set_option autoImplicit false

/-!
# No algorithm for matrix interpretations of terminating string rewriting systems

If the two sides of the input rule are convertible, then the system of `RunStrings.lean` has a word of length `m + c`
for each `m` that reaches a word with a block of at least `2 ^ 2 ^ m` letters of fuel. A rule burns one letter of this
block at the start of the word. So no matrix interpretation over an ordered semiring orients all rules, and the length
of the reached words has no exponential bound. With the interpretation of `RunStrings.lean` this gives the theorem for
systems that terminate. The theorem has no hypothesis about another undecidable problem.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Sequences of steps -/

/-- The words `u` and `v` are connected by steps. -/
abbrev StrSteps (R : List (List ℕ × List ℕ)) : List ℕ → List ℕ → Prop := Relation.ReflTransGen (StrStep R)

theorem StrSteps.context {R : List (List ℕ × List ℕ)} {u v : List ℕ} (h : StrSteps R u v) (x y : List ℕ) :
    StrSteps R (x ++ (u ++ y)) (x ++ (v ++ y)) :=
  Relation.ReflTransGen.lift (fun w => x ++ (w ++ y)) (fun _ _ h => StrStep.context h x y) h

theorem StrSteps.front {R : List (List ℕ × List ℕ)} {u v : List ℕ} (h : StrSteps R u v) (x : List ℕ) :
    StrSteps R (x ++ u) (x ++ v) := by
  have h1 := StrSteps.context h x []
  rwa [List.append_nil, List.append_nil] at h1

theorem StrSteps.back {R : List (List ℕ × List ℕ)} {u v : List ℕ} (h : StrSteps R u v) (y : List ℕ) :
    StrSteps R (u ++ y) (v ++ y) := StrSteps.context h [] y

theorem StrSteps.rule {R : List (List ℕ × List ℕ)} {τ : List ℕ × List ℕ} (h : τ ∈ R) (y : List ℕ) :
    StrSteps R (τ.1 ++ y) (τ.2 ++ y) := .single ⟨[], y, τ, h, rfl, rfl⟩

section Long

variable {rs : List (List ℕ × List ℕ)} {Γ : List ℕ} {B : ℕ} {ρ : List ℕ × List ℕ}

/-- A letter of fuel moves to the front of a word over `Γ`. -/
theorem fuel_move {y : List ℕ} (hy : ∀ x ∈ y, x ∈ Γ) : StrSteps (fuelSys rs Γ B ρ) (y ++ [B]) (B :: y) := by
  induction y with
  | nil => exact .refl
  | cons x y ih =>
    have h1 := StrSteps.front (ih fun z hz => hy z (List.mem_cons_of_mem _ hz)) [x]
    have h2 : StrSteps (fuelSys rs Γ B ρ) ([x, B] ++ y) ([B, x] ++ y) :=
      StrSteps.rule (mem_fuelSys.2 (.move (hy x List.mem_cons_self))) y
    exact h1.trans h2

/-- One exchange uses one letter of fuel. -/
theorem fuel_exchange (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x ∈ Γ) {u v : List ℕ} (h : StrStep rs u v)
    (hu : ∀ x ∈ u, x ∈ Γ) :
    StrSteps (fuelSys rs Γ B ρ) (u ++ [B]) v ∧ ∀ x ∈ v, x ∈ Γ := by
  obtain ⟨x, y, τ, hτ, rfl, rfl⟩ := h
  have hy : ∀ z ∈ y, z ∈ Γ := fun z hz =>
    hu z (List.mem_append_right _ (List.mem_append_right _ hz))
  refine ⟨?_, fun z hz => ?_⟩
  · have h1 := StrSteps.front (StrSteps.front (fuel_move (rs := rs) (B := B) (ρ := ρ) hy) τ.1) x
    have h2 := StrSteps.front (StrSteps.rule (mem_fuelSys.2 (FuelRule.use (Γ := Γ) (B := B) (ρ := ρ) hτ)) y) x
    dsimp only at h2
    rw [List.append_assoc τ.1] at h2
    have e : x ++ (τ.1 ++ y) ++ [B] = x ++ (τ.1 ++ (y ++ [B])) := by simp only [List.append_assoc]
    rw [e]
    exact h1.trans h2
  · rcases List.mem_append.1 hz with h | h
    · exact hu z (List.mem_append_left _ h)
    rcases List.mem_append.1 h with h | h
    · exact hrs τ hτ z (List.mem_append_right _ h)
    · exact hy z h

/-- A sequence of exchanges uses a fixed number of letters of fuel. -/
theorem fuel_steps (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x ∈ Γ) {u v : List ℕ} (h : StrSteps rs u v)
    (hu : ∀ x ∈ u, x ∈ Γ) :
    ∃ N, (∀ n, StrSteps (fuelSys rs Γ B ρ) (u ++ List.replicate (n + N) B) (v ++ List.replicate n B)) ∧
      ∀ x ∈ v, x ∈ Γ := by
  induction h with
  | refl => exact ⟨0, fun n => .refl, hu⟩
  | tail _ h ih =>
    obtain ⟨N, h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := fuel_exchange (B := B) (ρ := ρ) hrs h h2
    refine ⟨N + 1, fun n => ?_, h4⟩
    have h5 := h1 (n + 1)
    have h6 := StrSteps.back h3 (List.replicate n B)
    rw [List.append_assoc] at h6
    rw [show n + (N + 1) = n + 1 + N by omega]
    exact h5.trans h6

/-- The letter `B + 1` doubles the fuel. -/
theorem fuel_double (n : ℕ) : StrSteps (fuelSys rs Γ B ρ) ((B + 1) :: List.replicate n B)
    (List.replicate (2 * n) B ++ [B + 1]) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have h1 := StrSteps.rule (mem_fuelSys.2 (FuelRule.double (rs := rs) (Γ := Γ) (B := B) (ρ := ρ)))
      (List.replicate n B)
    have h2 := StrSteps.front ih [B, B]
    have e : List.replicate (2 * (n + 1)) B ++ [B + 1] =
        [B, B] ++ (List.replicate (2 * n) B ++ [B + 1]) := by
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      rfl
    rw [e]
    exact h1.trans h2

/-- The loops. Each letter `B + 3` doubles the part of the fuel above `N`. -/
theorem fuel_loops {N : ℕ} (hN : ∀ n, StrSteps (fuelSys rs Γ B ρ) (ρ.2 ++ List.replicate (n + N) B)
    (ρ.1 ++ List.replicate n B)) (K j : ℕ) (t : List ℕ) :
    ∃ t', StrSteps (fuelSys rs Γ B ρ)
      (List.replicate K (B + 3) ++ (ρ.1 ++ (List.replicate (N + j) B ++ t)))
      (ρ.1 ++ (List.replicate (N + 2 ^ K * j) B ++ t')) := by
  induction K generalizing j t with
  | zero =>
    refine ⟨t, ?_⟩
    rw [pow_zero, one_mul]
    exact .refl
  | succ K ih =>
    obtain ⟨t', h⟩ := ih (2 * j) ((B + 1) :: t)
    refine ⟨t', ?_⟩
    have h1 : StrSteps (fuelSys rs Γ B ρ) ((B + 3) :: (ρ.1 ++ (List.replicate (N + j) B ++ t)))
        (ρ.1 ++ (List.replicate (N + 2 * j) B ++ ((B + 1) :: t))) := by
      have a1 := StrSteps.rule (mem_fuelSys.2 (FuelRule.loop (rs := rs) (Γ := Γ) (B := B) (ρ := ρ)))
        (List.replicate (N + j) B ++ t)
      have a2 := StrSteps.front (StrSteps.back (fuel_double (rs := rs) (Γ := Γ) (B := B) (ρ := ρ) (N + j)) t) ρ.2
      have a3 := StrSteps.back (hN (N + 2 * j)) ((B + 1) :: t)
      dsimp only at a1
      rw [List.append_assoc ρ.2] at a1
      rw [List.append_assoc, show 2 * (N + j) = N + 2 * j + N by ring] at a2
      rw [List.append_assoc, List.append_assoc] at a3
      exact (a1.trans a2).trans a3
    have h2 := StrSteps.front h1 (List.replicate K (B + 3))
    have e : List.replicate (K + 1) (B + 3) ++ (ρ.1 ++ (List.replicate (N + j) B ++ t)) =
        List.replicate K (B + 3) ++ ((B + 3) :: (ρ.1 ++ (List.replicate (N + j) B ++ t))) := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [e, pow_succ, mul_assoc]
    exact h2.trans h

/-- The letters `B + 2` double the letters `B + 3`. -/
theorem fuel_copy (m a : ℕ) : StrSteps (fuelSys rs Γ B ρ)
    (List.replicate a (B + 3) ++ List.replicate m (B + 2))
    (List.replicate m (B + 2) ++ List.replicate (2 ^ m * a) (B + 3)) := by
  have one : ∀ a, StrSteps (fuelSys rs Γ B ρ) (List.replicate a (B + 3) ++ [B + 2])
      ((B + 2) :: List.replicate (2 * a) (B + 3)) := by
    intro a
    induction a with
    | zero => exact .refl
    | succ a ih =>
      have h1 := StrSteps.front ih [B + 3]
      have h2 := StrSteps.rule (mem_fuelSys.2 (FuelRule.copy (rs := rs) (Γ := Γ) (B := B) (ρ := ρ)))
        (List.replicate (2 * a) (B + 3))
      have e : (B + 2) :: List.replicate (2 * (a + 1)) (B + 3) =
          [B + 2, B + 3, B + 3] ++ List.replicate (2 * a) (B + 3) := by
        rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring]
        rfl
      rw [e]
      exact h1.trans h2
  induction m generalizing a with
  | zero =>
    rw [pow_zero, one_mul, List.replicate_zero, List.append_nil]
    exact .refl
  | succ m ih =>
    have h1 := StrSteps.back (one a) (List.replicate m (B + 2))
    rw [List.append_assoc] at h1
    have h2 := StrSteps.front (ih (2 * a)) [B + 2]
    rw [pow_succ, mul_assoc]
    exact h1.trans h2

/-- The letters `B + 2` can disappear. -/
theorem fuel_drop (m : ℕ) (w : List ℕ) :
    StrSteps (fuelSys rs Γ B ρ) (List.replicate m (B + 2) ++ w) w := by
  induction m with
  | zero => exact .refl
  | succ m ih =>
    exact (StrSteps.rule (mem_fuelSys.2 (FuelRule.drop (rs := rs) (Γ := Γ) (B := B) (ρ := ρ)))
      (List.replicate m (B + 2) ++ w)).trans ih

/-- A word of length `m + c` reaches a block of `N + 2 ^ 2 ^ m` letters of fuel. -/
theorem long_steps {N : ℕ} (hN : ∀ n, StrSteps (fuelSys rs Γ B ρ) (ρ.2 ++ List.replicate (n + N) B)
    (ρ.1 ++ List.replicate n B)) (m : ℕ) :
    ∃ t', StrSteps (fuelSys rs Γ B ρ)
      ((B + 3) :: (List.replicate m (B + 2) ++ (ρ.1 ++ List.replicate (N + 1) B)))
      (ρ.1 ++ (List.replicate (N + 2 ^ 2 ^ m) B ++ t')) := by
  have h1 := StrSteps.back (fuel_copy (rs := rs) (Γ := Γ) (B := B) (ρ := ρ) m 1)
    (ρ.1 ++ List.replicate (N + 1) B)
  rw [List.append_assoc, List.append_assoc, mul_one] at h1
  obtain ⟨t', h2⟩ := fuel_loops hN (2 ^ m) 1 []
  rw [List.append_nil, mul_one] at h2
  exact ⟨t', (h1.trans (fuel_drop m _)).trans h2⟩

end Long

/-! ## Growth -/

/-- A rule removes one letter `f` behind a word `l`, and for each `m` a word of length `m + c` over a finite list of
letters reaches a word that starts with `l` and a block of at least `2 ^ 2 ^ m` letters `f`. -/
def Explodes (R : List (List ℕ × List ℕ)) : Prop :=
  ∃ (Δ : List ℕ) (c f : ℕ) (l : List ℕ), (l ++ [f], l) ∈ R ∧ ∀ m, ∃ u t n, (∀ x ∈ u, x ∈ Δ) ∧
    u.length = m + c ∧ 2 ^ 2 ^ m ≤ n ∧ StrSteps R u (l ++ (List.replicate n f ++ t))

/-- The loops. If the two sides of `ρ` are convertible, then the system explodes. -/
theorem explodes_of_conv {rs : List (List ℕ × List ℕ)} {Γ : List ℕ} (B : ℕ) {ρ : List ℕ × List ℕ}
    (hs : ∀ τ ∈ rs, τ.swap ∈ rs) (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x ∈ Γ)
    (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x ∈ Γ) (h : StrConv rs ρ.1 ρ.2) : Explodes (fuelSys rs Γ B ρ) := by
  obtain ⟨N, hN, _⟩ := fuel_steps (B := B) (ρ := ρ) hrs (StrConv.steps hs h.symm)
    fun x hx => hρ x (List.mem_append_right _ hx)
  refine ⟨[B, B + 2, B + 3] ++ Γ, ρ.1.length + N + 2, B, ρ.1, mem_fuelSys.2 .burn, fun m => ?_⟩
  obtain ⟨t', h1⟩ := long_steps hN m
  refine ⟨_, t', N + 2 ^ 2 ^ m, fun x hx => ?_, ?_, Nat.le_add_left _ _, h1⟩
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_append_left _ (by simp)
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.eq_of_mem_replicate hx]
      exact List.mem_append_left _ (by simp)
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_right _ (hρ x (List.mem_append_left _ hx))
    · rw [List.eq_of_mem_replicate hx]
      exact List.mem_append_left _ (by simp)
  · rw [List.length_cons, List.length_append, List.length_append, List.length_replicate, List.length_replicate]
    omega

/-- An exponential function is smaller than `2 ^ 2 ^ m` for some `m`. -/
theorem exists_double_exp (C c : ℕ) : ∃ m, C ^ (m + c) < 2 ^ 2 ^ m := by
  have h1 : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  have h2 : 2 * C + c + 1 ≤ 2 ^ (2 * C + c) := Nat.lt_two_pow_self
  refine ⟨2 * (2 * C + c), ?_⟩
  have h3 : C * (2 * (2 * C + c) + c) < 2 ^ (2 * (2 * C + c)) := by
    rw [two_mul (2 * C + c), pow_add]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul h2 h2)
    nlinarith
  calc C ^ (2 * (2 * C + c) + c) ≤ (2 ^ C) ^ (2 * (2 * C + c) + c) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ (C * (2 * (2 * C + c) + c)) := (pow_mul 2 C _).symm
    _ < 2 ^ 2 ^ (2 * (2 * C + c)) := Nat.pow_lt_pow_right (by omega) h3

/-- Over each finite list of letters, the words that a word of length `n` reaches have a length of at most
`C ^ (n + 1)`. -/
def ExpBounded (R : List (List ℕ × List ℕ)) : Prop :=
  ∀ Δ : List ℕ, ∃ C : ℕ, ∀ u v, (∀ x ∈ u, x ∈ Δ) → StrSteps R u v → v.length ≤ C ^ (u.length + 1)

theorem Explodes.not_expBounded {R : List (List ℕ × List ℕ)} (h : Explodes R) : ¬ ExpBounded R := by
  intro hb
  obtain ⟨Δ, c, f, l, _, h⟩ := h
  obtain ⟨C, hC⟩ := hb Δ
  obtain ⟨m, hm⟩ := exists_double_exp C (c + 1)
  obtain ⟨u, t, n, h1, h2, h3, h4⟩ := h m
  have h5 := hC u _ h1 h4
  rw [List.length_append, List.length_append, List.length_replicate, h2, add_assoc] at h5
  omega

/-! ## Matrix interpretations -/

section Matrices

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] {D : ℕ}

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
/-- The value of a word behind another word. -/
theorem eval_behind (I : Interpretation R strSig D) (x w : List ℕ) :
    I.eval 0 (strT (x ++ w)) = I.eval (fun _ => I.eval 0 (strT w)) (strT x) := eval_append_str I 0 x w

theorem eval_mono_word (I : Interpretation R strSig D) (x : List ℕ) {y y' : Fin D → R} (h : ∀ i, y i ≤ y' i) (i : Fin D) :
    I.eval (fun _ => y) (strT x) i ≤ I.eval (fun _ => y') (strT x) i := by
  induction x generalizing i with
  | nil => exact h i
  | cons a x ih =>
    rw [eval_strT_cons, eval_strT_cons]
    show ∑ j, lmat I a i j * I.eval (fun _ => y) (strT x) j + lvec I a i ≤
      ∑ j, lmat I a i j * I.eval (fun _ => y') (strT x) j + lvec I a i
    exact add_le_add_right (Finset.sum_le_sum fun j _ => mul_le_mul_left' (ih j) _) _

theorem eval_steps {Rl : List (List ℕ × List ℕ)} {I : Interpretation R strSig D}
    (hw : ∀ τ ∈ Rl, I.Weak (strT τ.1) (strT τ.2)) {u v : List ℕ} (h : StrSteps Rl u v) (i : Fin D) :
    I.eval 0 (strT v) i ≤ I.eval 0 (strT u) i := by
  induction h generalizing i with
  | refl => exact le_rfl
  | tail _ h ih =>
    refine le_trans ?_ (ih i)
    obtain ⟨x, y, τ, hτ, rfl, rfl⟩ := h
    rw [eval_behind, eval_behind I x, eval_behind, eval_behind I τ.1]
    exact eval_mono_word I x (fun j => hw τ hτ _ j) i

/-- The sum of the entries of the value of a word. -/
def vsum (I : Interpretation R strSig D) (w : List ℕ) : R := ∑ i, I.eval 0 (strT w) i

theorem vsum_cons_le (I : Interpretation R strSig D) (a : ℕ) (w : List ℕ) :
    vsum I (a :: w) ≤ msum (lmat I a) * vsum I w + ∑ i, lvec I a i := by
  unfold vsum
  rw [eval_strT_cons]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  refine add_le_add_right ?_ _
  unfold msum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  show ∑ j, lmat I a i j * I.eval 0 (strT w) j ≤ _
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_left'
    (Finset.single_le_sum (f := fun j => I.eval 0 (strT w) j) (fun _ _ => zero_le _) (Finset.mem_univ j)) _

omit [CanonicallyOrderedAdd R] in
theorem exists_letter_growth [Archimedean R] (I : Interpretation R strSig D) (Δ : List ℕ) :
    ∃ C : ℕ, ∀ a ∈ Δ, msum (lmat I a) ≤ C ∧ (∑ i, lvec I a i) + 1 ≤ C := by
  induction Δ with
  | nil => exact ⟨0, fun a h => absurd h List.not_mem_nil⟩
  | cons b Δ ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C₁, h1⟩ := exists_nat_ge (msum (lmat I b))
    obtain ⟨C₂, h2⟩ := exists_nat_ge ((∑ i, lvec I b i) + 1)
    have m1 : C ≤ C + C₁ + C₂ := by omega
    have m2 : C₁ ≤ C + C₁ + C₂ := by omega
    have m3 : C₂ ≤ C + C₁ + C₂ := by omega
    refine ⟨C + C₁ + C₂, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h1.trans (Nat.cast_le.2 m2), h2.trans (Nat.cast_le.2 m3)⟩
    · exact ⟨(hC a ha).1.trans (Nat.cast_le.2 m1), (hC a ha).2.trans (Nat.cast_le.2 m1)⟩

theorem vsum_le_pow {I : Interpretation R strSig D} {Δ : List ℕ} {C : ℕ}
    (hC : ∀ a ∈ Δ, msum (lmat I a) ≤ C ∧ (∑ i, lvec I a i) + 1 ≤ C) {u : List ℕ} (hu : ∀ x ∈ u, x ∈ Δ) :
    vsum I u + 1 ≤ (C : R) ^ u.length := by
  induction u with
  | nil =>
    rw [List.length_nil, pow_zero]
    have h1 : vsum I [] = 0 := Finset.sum_eq_zero fun i _ => rfl
    rw [h1, zero_add]
  | cons a u ih =>
    obtain ⟨h1, h2⟩ := hC a (hu a List.mem_cons_self)
    have h3 := ih fun x hx => hu x (List.mem_cons_of_mem _ hx)
    calc vsum I (a :: u) + 1 ≤ msum (lmat I a) * vsum I u + ∑ i, lvec I a i + 1 := add_le_add_right (vsum_cons_le I a u) _
      _ = msum (lmat I a) * vsum I u + ((∑ i, lvec I a i) + 1) := add_assoc _ _ _
      _ ≤ C * vsum I u + C := add_le_add (mul_le_mul_right' h1 _) h2
      _ = C * (vsum I u + 1) := by rw [mul_add, mul_one]
      _ ≤ C * (C : R) ^ u.length := mul_le_mul_left' h3 _
      _ = (C : R) ^ (a :: u).length := by rw [List.length_cons, pow_succ']

/-- Matrices. No matrix interpretation over the ordered semiring orients all rules of a system that
explodes. The interpretation can have any dimension, any strict coordinates and any positive step, and it need not
be monotone. -/
theorem Explodes.not_orients [Archimedean R] {Rl : List (List ℕ × List ℕ)} (h : Explodes Rl)
    {J : Set (Fin D)} {δ : R} (hδ : 0 < δ) {I : Interpretation R strSig D}
    (ho : ∀ τ ∈ Rl, I.Orients J δ (strT τ.1) (strT τ.2)) : False := by
  obtain ⟨Δ, c, f, l, hf, h⟩ := h
  -- each letter of the block adds at least one step
  have block : ∀ (n : ℕ) (t : List ℕ), (n : R) * δ ≤ vsum I (l ++ (List.replicate n f ++ t)) := by
    intro n t
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact zero_le _
    | succ n ih =>
      obtain ⟨h1, i, _, h2⟩ := ho _ hf fun _ => I.eval 0 (strT (List.replicate n f ++ t))
      dsimp only at h1 h2
      rw [← eval_behind, ← eval_behind] at h2
      have h1' : ∀ j, I.eval 0 (strT (l ++ (List.replicate n f ++ t))) j ≤
          I.eval 0 (strT (l ++ [f] ++ (List.replicate n f ++ t))) j := fun j => by
        rw [eval_behind I l, eval_behind I (l ++ [f])]
        exact h1 j
      have e : l ++ (List.replicate (n + 1) f ++ t) = l ++ [f] ++ (List.replicate n f ++ t) := by
        rw [List.append_assoc]
        rfl
      rw [e, Nat.cast_succ, add_mul, one_mul]
      refine (add_le_add_right ih δ).trans ?_
      unfold vsum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (f := fun j => I.eval 0 (strT (l ++ [f] ++ (List.replicate n f ++ t))) j) _
          (Finset.mem_univ i), add_right_comm]
      exact add_le_add h2 (Finset.sum_le_sum fun j _ => h1' j)
  obtain ⟨C, hC⟩ := exists_letter_growth I Δ
  obtain ⟨E, hE⟩ := Archimedean.arch (1 : R) hδ
  rw [nsmul_eq_mul] at hE
  obtain ⟨m, hm⟩ := exists_double_exp (E + C) (c + 1)
  obtain ⟨u, t, n, h1, h2, h3, h4⟩ := h m
  have h5 : (n : R) * δ ≤ (C : R) ^ u.length :=
    ((block n t).trans (Finset.sum_le_sum fun i _ => eval_steps (fun τ hτ => (ho τ hτ).weak) h4 i)).trans
      ((le_add_of_nonneg_right (zero_le _)).trans (vsum_le_pow hC h1))
  have h6 : (n : R) ≤ ((E * C ^ u.length : ℕ) : R) := by
    calc (n : R) = n * 1 := (mul_one _).symm
      _ ≤ n * (E * δ) := mul_le_mul_left' hE _
      _ = E * (n * δ) := by ring
      _ ≤ E * (C : R) ^ u.length := mul_le_mul_left' h5 _
      _ = ((E * C ^ u.length : ℕ) : R) := by rw [Nat.cast_mul, Nat.cast_pow]
  have h7 : n ≤ E * C ^ u.length := Nat.cast_le.1 h6
  have h8 : E * C ^ u.length ≤ (E + C) ^ (m + (c + 1)) := by
    rw [h2, ← add_assoc m c 1, pow_succ']
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
  omega

end Matrices

/-! ## The theorems -/

/-- One monotone matrix interpretation over the natural numbers of some dimension orients every rule. -/
def MonoOriented (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧
    ∀ ρ ∈ rs, I.Orients {0} 1 (strT ρ.1) (strT ρ.2)

/-- A monotone interpretation keeps the decrease of the first coordinate behind a word. -/
theorem eval_gap_word {d : ℕ} {I : Interpretation ℕ strSig (d + 1)} (hm : I.IsMonotone {0}) (x : List ℕ)
    {y y' : Fin (d + 1) → ℕ} (h : ∀ i, y i ≤ y' i) (h0 : y 0 + 1 ≤ y' 0) :
    I.eval (fun _ => y) (strT x) 0 + 1 ≤ I.eval (fun _ => y') (strT x) 0 := by
  induction x with
  | nil => exact h0
  | cons b x ih =>
    have h1 : 1 ≤ lmat I b 0 0 := by
      obtain ⟨q, hq, hq1⟩ := hm b (0 : Fin 1) 0 rfl
      rw [Set.mem_singleton_iff.1 hq] at hq1
      exact hq1
    have h2 : lmat I b 0 0 * I.eval (fun _ => y) (strT x) 0 + 1 ≤
        lmat I b 0 0 * I.eval (fun _ => y') (strT x) 0 :=
      calc lmat I b 0 0 * I.eval (fun _ => y) (strT x) 0 + 1
          ≤ lmat I b 0 0 * I.eval (fun _ => y) (strT x) 0 + lmat I b 0 0 := Nat.add_le_add_left h1 _
        _ = lmat I b 0 0 * (I.eval (fun _ => y) (strT x) 0 + 1) := (Nat.mul_succ _ _).symm
        _ ≤ lmat I b 0 0 * I.eval (fun _ => y') (strT x) 0 := Nat.mul_le_mul_left _ ih
    have h3 : ∑ j ∈ Finset.univ.erase 0, lmat I b 0 j * I.eval (fun _ => y) (strT x) j ≤
        ∑ j ∈ Finset.univ.erase 0, lmat I b 0 j * I.eval (fun _ => y') (strT x) j :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (eval_mono_word I x h j)
    rw [eval_strT_cons, eval_strT_cons]
    show ∑ j, lmat I b 0 j * I.eval (fun _ => y) (strT x) j + lvec I b 0 + 1 ≤
      ∑ j, lmat I b 0 j * I.eval (fun _ => y') (strT x) j + lvec I b 0
    rw [← Finset.add_sum_erase _ (fun j => lmat I b 0 j * I.eval (fun _ => y) (strT x) j) (Finset.mem_univ 0),
      ← Finset.add_sum_erase _ (fun j => lmat I b 0 j * I.eval (fun _ => y') (strT x) j) (Finset.mem_univ 0)]
    omega

/-- The bound. If a monotone matrix interpretation over the natural numbers orients every rule, then the
length of the reached words has an exponential bound. -/
theorem MonoOriented.expBounded {rs : List (List ℕ × List ℕ)} (h : MonoOriented rs) : ExpBounded rs := by
  obtain ⟨d, I, hm, ho⟩ := h
  obtain ⟨a, ha⟩ := exists_length_bound rs
  -- each step lowers the first coordinate and adds at most `a` letters
  have key : ∀ {u v : List ℕ}, StrSteps rs u v →
      v.length + a * I.eval 0 (strT v) 0 ≤ u.length + a * I.eval 0 (strT u) 0 := by
    intro u v h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih =>
      refine le_trans ?_ ih
      obtain ⟨x, y, τ, hτ, rfl, rfl⟩ := h
      obtain ⟨h1, i, hi, h2⟩ := ho τ hτ fun _ => I.eval 0 (strT y)
      rw [Set.mem_singleton_iff.1 hi] at h2
      have h3 : I.eval 0 (strT (x ++ (τ.2 ++ y))) 0 + 1 ≤ I.eval 0 (strT (x ++ (τ.1 ++ y))) 0 := by
        rw [eval_behind I x, eval_behind I x (τ.1 ++ y), eval_behind I τ.2, eval_behind I τ.1]
        exact eval_gap_word hm x h1 h2
      have h4 := Nat.mul_le_mul_left a h3
      have h5 := ha τ hτ
      rw [Nat.mul_succ] at h4
      simp only [List.length_append]
      omega
  intro Δ
  obtain ⟨C, hC⟩ := exists_letter_growth I Δ
  refine ⟨a + C + 2, fun u v hu h => ?_⟩
  have h1 : I.eval 0 (strT u) 0 ≤ C ^ u.length := by
    have h2 : vsum I u + 1 ≤ C ^ u.length := by exact_mod_cast vsum_le_pow hC hu
    have h3 : I.eval 0 (strT u) 0 ≤ vsum I u :=
      Finset.single_le_sum (f := fun j => I.eval 0 (strT u) j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
    omega
  have h2 : C ^ u.length ≤ (a + C + 2) ^ u.length := Nat.pow_le_pow_left (by omega) _
  have h3 : u.length ≤ (a + C + 2) ^ u.length :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)
  have h4 := key h
  calc v.length ≤ u.length + a * I.eval 0 (strT u) 0 := (Nat.le_add_right _ _).trans h4
    _ ≤ (a + C + 2) ^ u.length + a * (a + C + 2) ^ u.length :=
      Nat.add_le_add h3 (Nat.mul_le_mul_left _ (h1.trans h2))
    _ = (a + C + 2) ^ u.length * (a + 1) := by ring
    _ ≤ (a + C + 2) ^ u.length * (a + C + 2) := Nat.mul_le_mul_left _ (by omega)
    _ = (a + C + 2) ^ (u.length + 1) := (pow_succ _ _).symm

/-- One fixed system and two rules. There are a finite string rewriting system `R₀` and a letter `B` with
the following property. The input is a rule `ρ`, and two rules of the system depend on it. Let `X` hold for each
system with a monotone matrix interpretation over the natural numbers, and let `X` exclude the growth of
`Explodes`. No computable function gives the right answer for `X` on all inputs with a terminating system. -/
theorem exists_string_family : ∃ (R₀ : List (List ℕ × List ℕ)) (B : ℕ),
    ∀ X : List (List ℕ × List ℕ) → Prop, (∀ rs, MonoOriented rs → X rs) → (∀ rs, X rs → ¬ Explodes rs) →
      ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
        ∀ ρ, StrTerminates (withRule R₀ B ρ) → (f ρ = true ↔ X (withRule R₀ B ρ)) := by
  obtain ⟨rs, pr, Γ, h1, h2, _, ⟨h3, h4⟩, h5⟩ := exists_separating_system
  obtain ⟨B, hB⟩ := exists_letter_bound Γ
  refine ⟨fuelBase rs Γ B, B, fun X hlow hup => ?_⟩
  rintro ⟨f, hf, h⟩
  have hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B := fun τ hτ x hx => hB x (h3 τ hτ x hx)
  have hpr : ∀ n, ∀ x ∈ (pr n).1 ++ (pr n).2, x < B := fun n x hx => hB x (h4 n x hx)
  have ht : ∀ n, StrTerminates (withRule (fuelBase rs Γ B) B (pr n)) := fun n =>
    fuelSys_terminates hrs hB (hpr n)
  refine h5 ⟨fun n => !f (pr n), Primrec.not.to_comp.comp (hf.comp h2.to_comp), fun n => ⟨?_, fun hc => ?_⟩⟩
  · rintro ⟨S, hS, hsep⟩
    have h6 : f (pr n) = true := (h _ (ht n)).2 (hlow _ (fuel_orients_of_cells hS hsep hrs hB (hpr n)))
    show (!f (pr n)) = false
    rw [h6]
    rfl
  · have h6 : f (pr n) = false := Bool.eq_false_iff.2 fun h6 =>
      hup _ ((h _ (ht n)).1 h6) (explodes_of_conv B (fun τ hτ => (h1 τ hτ).2.2) h3 (h4 n) hc)
    show (!f (pr n)) = true
    rw [h6]
    rfl

/-- Terminating systems. Let `X` be a property of finite string rewriting systems that holds if a monotone
matrix interpretation over the natural numbers of some dimension orients every rule, and that excludes the growth of
`Explodes`. No computable function gives the right answer for `X` on every terminating system. -/
theorem no_algorithm_strings {X : List (List ℕ × List ℕ) → Prop} (h1 : ∀ rs, MonoOriented rs → X rs)
    (h2 : ∀ rs, X rs → ¬ Explodes rs) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ X rs) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨R₀, B, h3⟩ := exists_string_family
  exact h3 X h1 h2 ⟨fun ρ => f (withRule R₀ B ρ), hf.comp (withRule_primrec R₀ B).to_comp, fun ρ hρ => h _ hρ⟩

/-- Matrix interpretations. Let `X` hold if a monotone matrix interpretation over the natural numbers of
some dimension orients every rule, and let `X` imply an orientation of every rule by one matrix interpretation over
the ordered semiring `R` of some dimension. No computable function gives the right answer for `X` on every
terminating system. The theorem has no hypothesis about another undecidable problem. -/
theorem no_algorithm_strings_matrix {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [Archimedean R] {X : List (List ℕ × List ℕ) → Prop}
    (h1 : ∀ rs, MonoOriented rs → X rs)
    (h2 : ∀ rs, X rs → ∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧
      ∃ I : Interpretation R strSig D, ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ X rs) :=
  no_algorithm_strings h1 fun rs hX he => by
    obtain ⟨D, J, δ, hδ, I, hI⟩ := h2 rs hX
    exact he.not_orients hδ hI

/-- Exponential growth. Let `X` hold if a monotone matrix interpretation over the natural numbers of some
dimension orients every rule, and let `X` imply that the length of the reached words has an exponential bound. No
computable function gives the right answer for `X` on every terminating system. -/
theorem no_algorithm_strings_growth {X : List (List ℕ × List ℕ) → Prop} (h1 : ∀ rs, MonoOriented rs → X rs)
    (h2 : ∀ rs, X rs → ExpBounded rs) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ X rs) :=
  no_algorithm_strings h1 fun rs hX he => he.not_expBounded (h2 rs hX)

/-- Exponential growth as a decision problem. No computable function decides, for a terminating string
rewriting system, if the length of the words that a word of length `n` reaches has a bound of the form
`C ^ (n + 1)`. The theorem has no hypothesis about another undecidable problem. -/
theorem no_algorithm_exponential_length :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ ExpBounded rs) :=
  no_algorithm_strings_growth (fun _ h => h.expBounded) fun _ h => h

end ObservationBoundary.Meta.MatrixTermination
