/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunTriangular

set_option autoImplicit false

/-!
# Triangular interpretations bound the number of steps by a polynomial

The entries of the value of a word under a triangular interpretation have a polynomial bound in the length of the word.
A monotone interpretation that orients all rules lowers the sum of the entries with each step. So the number of steps has a
polynomial bound. The same holds for all interpretations with polynomial bounds for the values. A system with lengths that
grow exponentially has no such bound.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Sequences of steps -/

/-- The words `s 0`, ..., `s n` form a sequence of `n` steps. -/
def IsDerivation (R : List (List ℕ × List ℕ)) (n : ℕ) (s : ℕ → List ℕ) : Prop :=
  ∀ i < n, StrStep R (s i) (s (i + 1))

theorem exists_derivation {R : List (List ℕ × List ℕ)} {u v : List ℕ} (h : StrSteps R u v) :
    ∃ n s, IsDerivation R n s ∧ s 0 = u ∧ s n = v := by
  induction h with
  | refl => exact ⟨0, fun _ => u, fun i hi => absurd hi (Nat.not_lt_zero i), rfl, rfl⟩
  | @tail b c _ h ih =>
    obtain ⟨n, s, h1, h2, h3⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then s i else c, fun i hi => ?_, ?_, ?_⟩
    · show StrStep R (if i ≤ n then s i else c) (if i + 1 ≤ n then s (i + 1) else c)
      by_cases h4 : i + 1 ≤ n
      · rw [if_pos h4, if_pos (by omega)]
        exact h1 i h4
      · have h5 : i = n := by omega
        rw [if_neg h4, if_pos (by omega), h5, h3]
        exact h
    · show (if 0 ≤ n then s 0 else c) = _
      rw [if_pos (Nat.zero_le n), h2]
    · show (if n + 1 ≤ n then s (n + 1) else c) = _
      rw [if_neg (by omega)]

theorem derivation_length {R : List (List ℕ × List ℕ)} {a : ℕ} (ha : ∀ τ ∈ R, τ.2.length + 1 ≤ a) {n : ℕ}
    {s : ℕ → List ℕ} (h : IsDerivation R n s) : (s n).length ≤ (s 0).length + a * n := by
  induction n with
  | zero => exact Nat.le_add_right _ _
  | succ n ih =>
    have h1 := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨x, y, τ, hτ, h2, h3⟩ := h n (Nat.lt_succ_self n)
    have h4 := ha τ hτ
    rw [h2] at h1
    rw [h3, Nat.mul_succ]
    simp only [List.length_append] at h1 ⊢
    omega

/-- Over each finite list of letters, the number of steps from a word of length `k` is at most `C * (k + 1) ^ d`. -/
def StepBound (R : List (List ℕ × List ℕ)) (d : ℕ) : Prop :=
  ∀ Δ : List ℕ, ∃ C, ∀ n s, (∀ x ∈ s 0, x ∈ Δ) → IsDerivation R n s → n ≤ C * ((s 0).length + 1) ^ d

theorem StepBound.mono {R : List (List ℕ × List ℕ)} {d d' : ℕ} (h : StepBound R d) (hd : d ≤ d') : StepBound R d' := by
  intro Δ
  obtain ⟨C, hC⟩ := h Δ
  exact ⟨C, fun n s h1 h2 => (hC n s h1 h2).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hd))⟩

/-- Each sequence of steps from a word of length `n` has at most `5 * n` steps. -/
def LinearSteps (R : List (List ℕ × List ℕ)) : Prop := ∀ n s, IsDerivation R n s → n ≤ 5 * (s 0).length

theorem LinearSteps.stepBound {R : List (List ℕ × List ℕ)} (h : LinearSteps R) : StepBound R 1 := fun _ =>
  ⟨5, fun n s _ hs => (h n s hs).trans (by rw [pow_one]; omega)⟩

/-- A power of two is larger than a polynomial. -/
theorem exists_exp_gt (A c d : ℕ) : ∃ m, A * (m + c + 1) ^ d < 2 ^ m := by
  obtain ⟨j, hj⟩ := exists_double_exp ((A + 1) * 2 ^ d) (c + 1)
  refine ⟨2 ^ j, lt_of_le_of_lt ?_ hj⟩
  have h1 : 2 ^ j + c + 1 ≤ 2 ^ (j + (c + 1)) := by
    have h2 : c + 1 + 1 ≤ 2 ^ (c + 1) := Nat.lt_two_pow_self
    have h3 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h4 := Nat.mul_le_mul_left (2 ^ j) h2
    have h5 := Nat.mul_le_mul_right (c + 1) h3
    rw [pow_add]
    rw [Nat.mul_succ] at h4
    omega
  have h2 : A ≤ (A + 1) ^ (j + (c + 1)) :=
    (Nat.le_succ A).trans (Nat.le_self_pow (by omega) (A + 1))
  calc A * (2 ^ j + c + 1) ^ d ≤ (A + 1) ^ (j + (c + 1)) * (2 ^ (j + (c + 1))) ^ d :=
      Nat.mul_le_mul h2 (Nat.pow_le_pow_left h1 d)
    _ = ((A + 1) * 2 ^ d) ^ (j + (c + 1)) := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d]

/-- Lengths that grow exponentially exclude a polynomial bound for the number of steps. -/
theorem StepBound.not_doubles {R : List (List ℕ × List ℕ)} {d : ℕ} (hb : StepBound R d) : ¬ Doubles R := by
  rintro ⟨Δ, c, h⟩
  obtain ⟨C, hC⟩ := hb Δ
  obtain ⟨a, ha⟩ := exists_length_bound R
  obtain ⟨m, hm⟩ := exists_exp_gt (1 + a * C) c (d + 1)
  obtain ⟨u, v, h1, h2, h3, h4⟩ := h m
  obtain ⟨n, s, h5, h6, h7⟩ := exists_derivation h4
  have h8 := hC n s (by rw [h6]; exact h1) h5
  have h9 := derivation_length ha h5
  rw [h6, h2] at h8
  rw [h7, h6, h2] at h9
  have b1 : m + c ≤ (m + c + 1) ^ (d + 1) :=
    (Nat.le_succ _).trans (Nat.le_self_pow (Nat.succ_ne_zero d) (m + c + 1))
  have b2 : (m + c + 1) ^ d ≤ (m + c + 1) ^ (d + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
  have b3 : a * n ≤ a * C * (m + c + 1) ^ (d + 1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left a (h8.trans (Nat.mul_le_mul_left C b2))
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

/-! ## Interpretations over an ordered semiring -/

section Growth

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] {D : ℕ}

/-- A monotone interpretation keeps a decrease at a strict coordinate behind a word. -/
theorem eval_gap_over {I : Interpretation R strSig D} {J : Set (Fin D)} (hm : I.IsMonotone J) {δ : R} (x : List ℕ)
    {y y' : Fin D → R} (h : ∀ i, y i ≤ y' i) (h0 : ∃ j ∈ J, y j + δ ≤ y' j) :
    ∃ j ∈ J, I.eval (fun _ => y) (strT x) j + δ ≤ I.eval (fun _ => y') (strT x) j := by
  induction x with
  | nil => exact h0
  | cons b x ih =>
    obtain ⟨j, hj, ih⟩ := ih
    obtain ⟨q, hq, h1⟩ := hm b (0 : Fin 1) j hj
    change 1 ≤ lmat I b q j at h1
    refine ⟨q, hq, ?_⟩
    have h2 : lmat I b q j * I.eval (fun _ => y) (strT x) j + δ ≤ lmat I b q j * I.eval (fun _ => y') (strT x) j :=
      calc lmat I b q j * I.eval (fun _ => y) (strT x) j + δ
          ≤ lmat I b q j * I.eval (fun _ => y) (strT x) j + lmat I b q j * δ :=
            add_le_add_left (le_mul_of_one_le_left (zero_le _) h1) _
        _ = lmat I b q j * (I.eval (fun _ => y) (strT x) j + δ) := (mul_add _ _ _).symm
        _ ≤ lmat I b q j * I.eval (fun _ => y') (strT x) j := mul_le_mul_left' ih _
    have h3 : ∑ k ∈ Finset.univ.erase j, lmat I b q k * I.eval (fun _ => y) (strT x) k ≤
        ∑ k ∈ Finset.univ.erase j, lmat I b q k * I.eval (fun _ => y') (strT x) k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_left' (eval_mono_word I x h k) _
    rw [eval_strT_cons, eval_strT_cons]
    show ∑ k, lmat I b q k * I.eval (fun _ => y) (strT x) k + lvec I b q + δ ≤
      ∑ k, lmat I b q k * I.eval (fun _ => y') (strT x) k + lvec I b q
    rw [← Finset.add_sum_erase _ (fun k => lmat I b q k * I.eval (fun _ => y) (strT x) k) (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun k => lmat I b q k * I.eval (fun _ => y') (strT x) k) (Finset.mem_univ j),
      add_right_comm]
    refine add_le_add_right ?_ _
    rw [add_right_comm]
    exact add_le_add h2 h3

/-- A step raises no entry of the value and lowers an entry at a strict coordinate. -/
theorem eval_step_gap {rs : List (List ℕ × List ℕ)} {I : Interpretation R strSig D} {J : Set (Fin D)}
    (hm : I.IsMonotone J) {δ : R} (ho : ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) {u v : List ℕ}
    (h : StrStep rs u v) : (∀ i, I.eval 0 (strT v) i ≤ I.eval 0 (strT u) i) ∧
      ∃ j ∈ J, I.eval 0 (strT v) j + δ ≤ I.eval 0 (strT u) j := by
  obtain ⟨x, y, τ, hτ, rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := ho τ hτ fun _ => I.eval 0 (strT y)
  rw [eval_behind I x, eval_behind I x (τ.1 ++ y), eval_behind I τ.2, eval_behind I τ.1]
  exact ⟨eval_mono_word I x h1, eval_gap_over hm x h1 h2⟩

/-- A step lowers the sum of the entries of the value. -/
theorem eval_step_sum {rs : List (List ℕ × List ℕ)} {I : Interpretation R strSig D} {J : Set (Fin D)}
    (hm : I.IsMonotone J) {δ : R} (ho : ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) {u v : List ℕ}
    (h : StrStep rs u v) : ∑ i, I.eval 0 (strT v) i + δ ≤ ∑ i, I.eval 0 (strT u) i := by
  obtain ⟨h1, j, _, h2⟩ := eval_step_gap hm ho h
  rw [← Finset.add_sum_erase _ (fun i => I.eval 0 (strT v) i) (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => I.eval 0 (strT u) i) (Finset.mem_univ j), add_right_comm]
  exact add_le_add h2 (Finset.sum_le_sum fun i _ => h1 i)

/-- With one strict coordinate, a step lowers the first entry of the value. -/
theorem eval_step_lt {rs : List (List ℕ × List ℕ)} {I : Interpretation R strSig (D + 1)} (hm : I.IsMonotone {0})
    {δ : R} (ho : ∀ ρ ∈ rs, I.Orients {0} δ (strT ρ.1) (strT ρ.2)) {u v : List ℕ} (h : StrStep rs u v) :
    I.eval 0 (strT v) 0 + δ ≤ I.eval 0 (strT u) 0 := by
  obtain ⟨_, j, hj, h1⟩ := eval_step_gap hm ho h
  rwa [Set.mem_singleton_iff.1 hj] at h1

variable (R) in
/-- One interpretation over the ordered semiring `R` orients every rule. It is monotone for some set of strict
coordinates with some positive step, and over each finite list of letters the entries of the values of the words have a
polynomial bound in the length. -/
def PolyBoundOriented (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ ∃ I : Interpretation R strSig D, I.IsMonotone J ∧
    (∃ d, ∀ Δ : List ℕ, ∃ C : ℕ, ∀ w, (∀ x ∈ w, x ∈ Δ) → ∀ i,
      I.eval 0 (strT w) i ≤ ((C * (w.length + 1) ^ d : ℕ) : R)) ∧
        ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)

/-- The number of steps. Values with a polynomial bound give a polynomial bound of the same degree for the
number of steps. -/
theorem PolyBoundOriented.stepBound [Archimedean R] {rs : List (List ℕ × List ℕ)} (h : PolyBoundOriented R rs) :
    ∃ d, StepBound rs d := by
  obtain ⟨D, J, δ, hδ, I, hm, ⟨d, hb⟩, ho⟩ := h
  refine ⟨d, fun Δ => ?_⟩
  obtain ⟨C, hC⟩ := hb Δ
  obtain ⟨E, hE⟩ := Archimedean.arch (1 : R) hδ
  rw [nsmul_eq_mul] at hE
  refine ⟨E * (D * C), fun n s hs h => ?_⟩
  have key : ∀ k ≤ n, (k : R) * δ + ∑ i, I.eval 0 (strT (s k)) i ≤ ∑ i, I.eval 0 (strT (s 0)) i := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.cast_zero, zero_mul, zero_add]
    | succ k ih =>
      intro hk
      refine le_trans ?_ (ih (by omega))
      rw [Nat.cast_succ, add_mul, one_mul, add_assoc, add_comm δ]
      exact add_le_add_left (eval_step_sum hm ho (h k hk)) _
  have h0 : ∑ i, I.eval 0 (strT (s 0)) i ≤ ((D * (C * ((s 0).length + 1) ^ d) : ℕ) : R) := by
    refine (Finset.sum_le_sum fun i _ => hC _ hs i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul D]
  have h1 : (n : R) * δ ≤ ((D * (C * ((s 0).length + 1) ^ d) : ℕ) : R) :=
    ((le_add_of_nonneg_right (zero_le _)).trans (key n le_rfl)).trans h0
  have h2 : (n : R) ≤ ((E * (D * (C * ((s 0).length + 1) ^ d)) : ℕ) : R) := by
    calc (n : R) = n * 1 := (mul_one _).symm
      _ ≤ n * (E * δ) := mul_le_mul_left' hE _
      _ = E * (n * δ) := by ring
      _ ≤ E * ((D * (C * ((s 0).length + 1) ^ d) : ℕ) : R) := mul_le_mul_left' h1 _
      _ = ((E * (D * (C * ((s 0).length + 1) ^ d)) : ℕ) : R) := by rw [Nat.cast_mul E]
  rw [Nat.mul_assoc, Nat.mul_assoc]
  exact Nat.cast_le.1 h2

/-- The growth. Let the entries of the letters in `Δ` be at most `m`. Under a triangular interpretation the
entry `i` of the value of a word of length `n` is at most `(T * (n + 1)) ^ (D - i)` for `T = (D + 1) * m + 1`. -/
theorem tri_eval_le {I : Interpretation R strSig D} (ht : I.IsTriangular) {Δ : List ℕ} {m : ℕ}
    (hm : ∀ a ∈ Δ, (∀ i j, lmat I a i j ≤ m) ∧ ∀ i, lvec I a i ≤ m) {w : List ℕ} (hw : ∀ x ∈ w, x ∈ Δ) (i : Fin D) :
    I.eval 0 (strT w) i ≤ (((((D + 1) * m + 1) * (w.length + 1)) ^ (D - i.1) : ℕ) : R) := by
  induction w generalizing i with
  | nil => exact zero_le _
  | cons a w ih =>
    obtain ⟨h1, h2⟩ := hm a (hw a List.mem_cons_self)
    have ih' := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    generalize hT : (D + 1) * m + 1 = T at ih' ⊢
    rw [List.length_cons]
    generalize w.length = n at ih' ⊢
    have hi := i.2
    obtain ⟨k, hk⟩ : ∃ k, D - i.1 = k + 1 := ⟨D - i.1 - 1, by omega⟩
    have hb : 1 ≤ T * (n + 1) := Nat.mul_pos (by omega) (Nat.succ_pos n)
    -- the terms of the sum
    have term : ∀ j, lmat I a i j * I.eval 0 (strT w) j ≤
        (if j = i then (((T * (n + 1)) ^ (k + 1) : ℕ) : R) else 0) + ((m * (T * (n + 1)) ^ k : ℕ) : R) := by
      intro j
      rcases lt_trichotomy j i with hj | hj | hj
      · have h3 : lmat I a i j = 0 := (ht a (0 : Fin 1) i).1 j hj
        rw [h3, zero_mul]
        exact zero_le _
      · subst hj
        rw [if_pos rfl]
        have h3 : lmat I a j j ≤ 1 := (ht a (0 : Fin 1) j).2
        have h4 := ih' j
        rw [hk] at h4
        exact ((mul_le_mul_right' h3 _).trans ((one_mul _).le.trans h4)).trans (le_add_of_nonneg_right (zero_le _))
      · rw [if_neg (ne_of_gt hj), zero_add, Nat.cast_mul]
        refine mul_le_mul' (h1 i j) ((ih' j).trans (Nat.cast_le.2 (Nat.pow_le_pow_right hb ?_)))
        have hj' : i.1 < j.1 := hj
        omega
    have total : I.eval 0 (strT (a :: w)) i ≤
        (((T * (n + 1)) ^ (k + 1) + D * (m * (T * (n + 1)) ^ k) + m : ℕ) : R) := by
      rw [eval_strT_cons]
      show ∑ j, lmat I a i j * I.eval 0 (strT w) j + lvec I a i ≤ _
      rw [Nat.cast_add, Nat.cast_add]
      refine add_le_add ((Finset.sum_le_sum fun j _ => term j).trans ?_) (h2 i)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul D]
    refine total.trans (Nat.cast_le.2 ?_)
    rw [hk]
    have c1 : (T * (n + 1)) ^ k ≤ (T * (n + 1 + 1)) ^ k :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left T (Nat.le_succ _)) k
    have c2 : 1 ≤ (T * (n + 1)) ^ k := Nat.one_le_pow _ _ hb
    have c3 : (T * (n + 1 + 1)) ^ (k + 1) = (T * (n + 1 + 1)) ^ k * (T * (n + 1)) + (T * (n + 1 + 1)) ^ k * T := by
      rw [pow_succ]
      ring
    have c4 : (T * (n + 1)) ^ (k + 1) = (T * (n + 1)) ^ k * (T * (n + 1)) := pow_succ _ _
    have c5 := Nat.mul_le_mul_right (T * (n + 1)) c1
    have c6 := Nat.mul_le_mul_right T c1
    have c7 : D * (m * (T * (n + 1)) ^ k) + m ≤ (T * (n + 1)) ^ k * T := by
      have c8 := Nat.mul_le_mul_left m c2
      rw [← hT]
      have c9 : (T * (n + 1)) ^ k * ((D + 1) * m + 1) =
          D * (m * (T * (n + 1)) ^ k) + m * (T * (n + 1)) ^ k + (T * (n + 1)) ^ k := by ring
      rw [hT] at c9 ⊢
      omega
    omega

theorem exists_interp_bound [Archimedean R] (I : Interpretation R strSig D) (Δ : List ℕ) :
    ∃ m : ℕ, ∀ a ∈ Δ, (∀ i j, lmat I a i j ≤ m) ∧ ∀ i, lvec I a i ≤ m := by
  obtain ⟨C, hC⟩ := exists_letter_growth I Δ
  refine ⟨C, fun a ha => ⟨fun i j => ?_, fun i => ?_⟩⟩
  · refine le_trans ?_ (hC a ha).1
    have h1 : lmat I a i j ≤ ∑ j, lmat I a i j :=
      Finset.single_le_sum (f := fun j => lmat I a i j) (fun _ _ => zero_le _) (Finset.mem_univ j)
    exact h1.trans (Finset.single_le_sum (f := fun i => ∑ j, lmat I a i j) (fun _ _ => zero_le _) (Finset.mem_univ i))
  · refine le_trans ?_ (hC a ha).2
    exact (Finset.single_le_sum (f := fun i => lvec I a i) (fun _ _ => zero_le _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)

variable (R) in
/-- One interpretation over the ordered semiring `R` with triangular matrices orients every rule. It is monotone for some
set of strict coordinates with some positive step. -/
def TriOrientedOver (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ ∃ I : Interpretation R strSig D, I.IsMonotone J ∧ I.IsTriangular ∧
    ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)

/-- Triangular interpretations. The values of the words of length `n` under a triangular interpretation of
dimension `D` are at most `C * (n + 1) ^ D`. -/
theorem TriOrientedOver.poly [Archimedean R] {rs : List (List ℕ × List ℕ)} (h : TriOrientedOver R rs) :
    PolyBoundOriented R rs := by
  obtain ⟨D, J, δ, hδ, I, hm, ht, ho⟩ := h
  refine ⟨D, J, δ, hδ, I, hm, ⟨D, fun Δ => ?_⟩, ho⟩
  obtain ⟨m, h1⟩ := exists_interp_bound I Δ
  refine ⟨((D + 1) * m + 1) ^ D, fun w hw i => (tri_eval_le ht h1 hw i).trans (Nat.cast_le.2 ?_)⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_right (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.sub_le _ _)

/-- Values with a polynomial bound exclude lengths that grow exponentially. -/
theorem PolyBoundOriented.not_doubles [Archimedean R] {rs : List (List ℕ × List ℕ)} (h : PolyBoundOriented R rs) :
    ¬ Doubles rs := by
  obtain ⟨d, hd⟩ := h.stepBound
  exact hd.not_doubles

end Growth

/-- A linear bound for the first entry of the values is a bound for the number of steps. -/
theorem linearSteps_of_value {rs : List (List ℕ × List ℕ)} {D : ℕ} {I : Interpretation ℕ strSig (D + 1)}
    (hm : I.IsMonotone {0}) (ho : ∀ ρ ∈ rs, I.Orients {0} 1 (strT ρ.1) (strT ρ.2))
    (hb : ∀ w, I.eval 0 (strT w) 0 ≤ 5 * w.length) : LinearSteps rs := by
  intro n s h
  have key : ∀ k ≤ n, k + I.eval 0 (strT (s k)) 0 ≤ I.eval 0 (strT (s 0)) 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.zero_add]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := eval_step_lt hm ho (h k hk)
      omega
  have h1 := key n le_rfl
  have h2 := hb (s 0)
  omega

/-- A small triangular interpretation is a triangular interpretation over the natural numbers. -/
theorem SmallTriangular.over {rs : List (List ℕ × List ℕ)} (h : SmallTriangular rs) : TriOrientedOver ℕ rs := by
  obtain ⟨D, I, h1, h2, _, h3⟩ := h
  exact ⟨D + 1, {0}, 1, one_pos, I, h1, h2, h3⟩

end ObservationBoundary.Meta.MatrixTermination
