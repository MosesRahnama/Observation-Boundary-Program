/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RationalSystem
import ObservationBoundary.Meta.MatrixTermination.StringFixedReduction
import ObservationBoundary.Meta.MatrixTermination.StringTransferReduction
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false

/-!
# The interpretation from a solution

A solution of the equations in positive numbers of a field gives an interpretation of dimension `d + 2` over
the nonnegative numbers of the field that orients the system. In each matrix of a letter each column has an
entry of at least one in the first row or on the diagonal. So the interpretation is monotone for each set of
coordinates that contains the first one, and a permutation of the coordinates serves all other nonempty sets.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Matrices of maps and of the first two places -/

section Blocks

variable {R : Type*} [CommSemiring R] {d : ℕ}

theorem zero_ne_one_fin : (0 : Fin (d + 2)) ≠ 1 := fun h => by
  have h1 := congrArg Fin.val h
  simp at h1

/-- The matrix of a map of the places: column `j` has its one in row `f j`. -/
def mapK (R : Type*) [CommSemiring R] {n : ℕ} (f : Fin n → Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun k j => if k = f j then 1 else 0

theorem mapK_apply {n : ℕ} (f : Fin n → Fin n) (k j : Fin n) : mapK R f k j = if k = f j then 1 else 0 := rfl

theorem mul_mapK {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (f : Fin n → Fin n) (k j : Fin n) :
    (A * mapK R f) k j = A k (f j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f j)]
  · rw [mapK_apply, if_pos rfl, mul_one]
  · intro l _ hl
    rw [mapK_apply, if_neg hl, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem mapK_mul {n : ℕ} (f g : Fin n → Fin n) : mapK R f * mapK R g = mapK R (f ∘ g) := by
  ext k j
  rw [mul_mapK]
  rfl

/-- The map of the projection with the number `i`: places below `i` stay, all others go to the first
place. -/
def pj (d i : ℕ) (j : Fin (d + 2)) : Fin (d + 2) := if (j : ℕ) < i then j else 0

theorem pj_lt {i : ℕ} {j : Fin (d + 2)} (h : (j : ℕ) < i) : pj d i j = j := if_pos h

theorem pj_ge {i : ℕ} {j : Fin (d + 2)} (h : ¬ (j : ℕ) < i) : pj d i j = 0 := if_neg h

theorem pj_zero (i : ℕ) : pj d i 0 = 0 := by
  unfold pj
  split_ifs <;> rfl

theorem pj_one {i : ℕ} (h : 2 ≤ i) : pj d i 1 = 1 := pj_lt (by simpa using h)

theorem pj_comp_left {i i' : ℕ} (h : i ≤ i') : pj d i ∘ pj d i' = pj d i := by
  funext j
  show pj d i (pj d i' j) = pj d i j
  by_cases h1 : (j : ℕ) < i'
  · rw [pj_lt h1]
  · rw [pj_ge h1, pj_zero, pj_ge fun h2 => h1 (lt_of_lt_of_le h2 h)]

theorem pj_comp_right {i i' : ℕ} (h : i ≤ i') : pj d i' ∘ pj d i = pj d i := by
  funext j
  show pj d i' (pj d i j) = pj d i j
  by_cases h1 : (j : ℕ) < i
  · rw [pj_lt h1, pj_lt (lt_of_lt_of_le h1 h)]
  · rw [pj_ge h1, pj_zero]

theorem mapK_top : mapK R (pj d (d + 2)) = 1 := by
  ext k j
  rw [mapK_apply, pj_lt j.isLt, Matrix.one_apply]

/-- The column of a place in the matrices for two places. -/
def cl (j : Fin (d + 2)) : Fin 2 := if j = 1 then 1 else 0

theorem cl_one : cl (1 : Fin (d + 2)) = 1 := if_pos rfl

theorem cl_ne {j : Fin (d + 2)} (h : j ≠ 1) : cl j = 0 := if_neg h

theorem cl_zero : cl (0 : Fin (d + 2)) = 0 := cl_ne zero_ne_one_fin

/-- The matrix for two places, after the projection with the number two. -/
def bkm (Z : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (d + 2)) (Fin (d + 2)) R :=
  Matrix.of fun r j => if r = 0 then Z 0 (cl j) else if r = 1 then Z 1 (cl j) else 0

theorem bkm_zero (Z : Matrix (Fin 2) (Fin 2) R) (j : Fin (d + 2)) : bkm Z 0 j = Z 0 (cl j) := by
  show (if (0 : Fin (d + 2)) = 0 then Z 0 (cl j) else if (0 : Fin (d + 2)) = 1 then Z 1 (cl j) else 0) = _
  rw [if_pos rfl]

theorem bkm_one' (Z : Matrix (Fin 2) (Fin 2) R) (j : Fin (d + 2)) : bkm Z 1 j = Z 1 (cl j) := by
  show (if (1 : Fin (d + 2)) = 0 then Z 0 (cl j) else if (1 : Fin (d + 2)) = 1 then Z 1 (cl j) else 0) = _
  rw [if_neg zero_ne_one_fin.symm, if_pos rfl]

theorem bkm_rest (Z : Matrix (Fin 2) (Fin 2) R) {r : Fin (d + 2)} (h0 : r ≠ 0) (h1 : r ≠ 1)
    (j : Fin (d + 2)) : bkm Z r j = 0 := by
  show (if r = 0 then Z 0 (cl j) else if r = 1 then Z 1 (cl j) else 0) = 0
  rw [if_neg h0, if_neg h1]

theorem sum_low (f : Fin (d + 2) → R) (h : ∀ k, k ≠ 0 → k ≠ 1 → f k = 0) : ∑ k, f k = f 0 + f 1 := by
  rw [← Finset.sum_pair zero_ne_one_fin]
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).symm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact h k hk.1 hk.2

theorem bkm_mul (Z W : Matrix (Fin 2) (Fin 2) R) :
    (bkm Z * bkm W : Matrix (Fin (d + 2)) (Fin (d + 2)) R) = bkm (Z * W) := by
  ext r j
  rw [Matrix.mul_apply, sum_low _ fun k h0 h1 => by rw [bkm_rest W h0 h1, mul_zero], bkm_zero W, bkm_one' W]
  by_cases h0 : r = 0
  · subst h0
    rw [bkm_zero, bkm_zero, bkm_zero, cl_zero, cl_one, Matrix.mul_apply, Fin.sum_univ_two]
  · by_cases h1 : r = 1
    · subst h1
      rw [bkm_one', bkm_one', bkm_one', cl_zero, cl_one, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [bkm_rest _ h0 h1, bkm_rest _ h0 h1, bkm_rest _ h0 h1, zero_mul, zero_mul, add_zero]

theorem pj_two {j : Fin (d + 2)} (h : j ≠ 1) : pj d 2 j = 0 := by
  by_cases h1 : (j : ℕ) < 2
  · rw [pj_lt h1]
    refine Fin.ext ?_
    have h2 : (j : ℕ) ≠ 1 := fun h2 => h (Fin.ext (by simpa using h2))
    show (j : ℕ) = 0
    omega
  · exact pj_ge h1

theorem bkm_one : (bkm 1 : Matrix (Fin (d + 2)) (Fin (d + 2)) R) = mapK R (pj d 2) := by
  ext r j
  rw [mapK_apply]
  by_cases hj : j = 1
  · subst hj
    rw [pj_one le_rfl]
    by_cases h0 : r = 0
    · subst h0
      rw [bkm_zero, cl_one, Matrix.one_apply_ne (by decide), if_neg zero_ne_one_fin]
    · by_cases h1 : r = 1
      · subst h1
        rw [bkm_one', cl_one, Matrix.one_apply_eq, if_pos rfl]
      · rw [bkm_rest _ h0 h1, if_neg h1]
  · rw [pj_two hj]
    by_cases h0 : r = 0
    · subst h0
      rw [bkm_zero, cl_ne hj, Matrix.one_apply_eq, if_pos rfl]
    · rw [if_neg h0]
      by_cases h1 : r = 1
      · subst h1
        rw [bkm_one', cl_ne hj, Matrix.one_apply_ne (by decide)]
      · rw [bkm_rest _ h0 h1]

theorem bkm_pj (Z : Matrix (Fin 2) (Fin 2) R) {i : ℕ} (h : 2 ≤ i) :
    (bkm Z * mapK R (pj d i) : Matrix (Fin (d + 2)) (Fin (d + 2)) R) = bkm Z := by
  have e : ∀ j : Fin (d + 2), cl (pj d i j) = cl j := fun j => by
    by_cases h1 : (j : ℕ) < i
    · rw [pj_lt h1]
    · have h2 : j ≠ 1 := fun h2 => h1 (by
        rw [h2]
        simpa using h)
      rw [pj_ge h1, cl_zero, cl_ne h2]
  ext r j
  rw [mul_mapK]
  show (if r = 0 then Z 0 (cl (pj d i j)) else if r = 1 then Z 1 (cl (pj d i j)) else 0) = _
  rw [e]
  rfl

theorem pj_blk (Z : Matrix (Fin 2) (Fin 2) R) {i : ℕ} (h : 2 ≤ i) :
    (mapK R (pj d i) * bkm Z : Matrix (Fin (d + 2)) (Fin (d + 2)) R) = bkm Z := by
  ext r j
  rw [Matrix.mul_apply, sum_low _ fun k h0 h1 => by rw [bkm_rest Z h0 h1, mul_zero], mapK_apply, mapK_apply,
    pj_zero, pj_one h, bkm_zero, bkm_one']
  by_cases h0 : r = 0
  · subst h0
    rw [if_pos rfl, if_neg zero_ne_one_fin, one_mul, zero_mul, add_zero, bkm_zero]
  · by_cases h1 : r = 1
    · subst h1
      rw [if_neg h0, if_pos rfl, one_mul, zero_mul, zero_add, bkm_one']
    · rw [if_neg h0, if_neg h1, zero_mul, zero_mul, add_zero, bkm_rest _ h0 h1]

end Blocks

/-! ## The interpretation -/

section Model

variable {R : Type*} [CommSemiring R] (d : ℕ) (Zc : ℕ → Matrix (Fin 2) (Fin 2) R) (b : R)

/-- The matrix of the letter `s`. -/
def sK (R : Type*) [CommSemiring R] (d : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) R :=
  Matrix.of fun k j => if k = j then 1 else if k = 0 then 2 else 0

/-- The matrices of the letters. -/
def rM (a : ℕ) : Matrix (Fin (d + 2)) (Fin (d + 2)) R :=
  if a = 0 then Matrix.of fun _ _ => b else if a = 1 then 1 else if a = 2 then 1 else if a = 3 then 1 else
    if a = 4 then sK R d else if a = 5 then 1 else if 12 ≤ a ∧ a ≤ d + 11 then mapK R (pj d (a - 10)) else
      bkm (Zc a)

/-- The vectors of the letters. -/
def rC (R : Type*) [CommSemiring R] (d a : ℕ) : Fin (d + 2) → R :=
  if a = 0 then Pi.single 0 2 else if a = 1 then Pi.single 0 1 else if a = 2 then Pi.single 0 3 else
    if a = 3 then (fun j => if j = 0 then 3 else if j = 1 then 2 else 0) else
      if a = 5 then (fun j => if j = 0 then 0 else if j = 1 then 0 else 1) else 0

/-- The interpretation of dimension `d + 2`. -/
def rI : Interpretation R strSig (d + 2) := ⟨fun a _ => rM d Zc b a, fun a => rC R d a⟩

variable {d Zc b}

theorem lmat_rI : lmat (rI d Zc b) = rM d Zc b := rfl

theorem lvec_rI : lvec (rI d Zc b) = rC R d := rfl

/-- The letters of the core. -/
def IsC (d z : ℕ) : Prop := (6 ≤ z ∧ z ≤ 8) ∨ d + 12 ≤ z

theorem isC_core {E : Eqs} {z : ℕ} (h : z ∈ coreL d E) : IsC d z := by
  rcases List.mem_append.1 h with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact Or.inl (by omega)
  · obtain ⟨k, _, h⟩ := List.mem_flatMap.1 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    unfold xl yl at h
    exact Or.inr (by omega)

theorem rM_core {z : ℕ} (h : IsC d z) : rM d Zc b z = bkm (Zc z) := by
  unfold IsC at h
  unfold rM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

theorem rC_core {z : ℕ} (h : 6 ≤ z) : rC R d z = 0 := by
  unfold rC
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem matW_pl {i : ℕ} (h1 : 2 ≤ i) (h2 : i ≤ d + 2) : matW (rM d Zc b) (pl d i) = mapK R (pj d i) := by
  unfold pl
  by_cases h : i ≤ d + 1
  · rw [if_pos h, matW_single]
    unfold rM
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg h, matW_nil, show i = d + 2 by omega, mapK_top]

theorem pl_ge {i a : ℕ} (h1 : 2 ≤ i) (ha : a ∈ pl d i) : 12 ≤ a := by
  unfold pl at ha
  split_ifs at ha
  · rw [List.mem_singleton.1 ha]
    omega
  · exact absurd ha List.not_mem_nil

theorem wvec_quiet {w : List ℕ} (h : ∀ a ∈ w, 6 ≤ a) : wvec (rI d Zc b) w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show lmat (rI d Zc b) a *ᵥ wvec (rI d Zc b) w + lvec (rI d Zc b) a = 0
    rw [ih fun x hx => h x (List.mem_cons_of_mem _ hx), Matrix.mulVec_zero, zero_add, lvec_rI,
      rC_core (h a List.mem_cons_self)]

theorem wvec_letter (I : Interpretation R strSig (d + 2)) (a : ℕ) : wvec I [a] = lvec I a := by
  show lmat I a *ᵥ 0 + lvec I a = _
  rw [Matrix.mulVec_zero, zero_add]

theorem mulVec_first (A : Matrix (Fin (d + 2)) (Fin (d + 2)) R) (t : R) (i : Fin (d + 2)) :
    (A *ᵥ (Pi.single 0 t : Fin (d + 2) → R)) i = A i 0 * t := by
  show ∑ j, A i j * (Pi.single 0 t : Fin (d + 2) → R) j = _
  rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
    fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]

/-- A word of the core below the projection with the number two. -/
theorem core_blk (w : List ℕ) (hw : ∀ a ∈ w, IsC d a) :
    mapK R (pj d 2) * matW (rM d Zc b) w = bkm (matW Zc w) := by
  induction w with
  | nil => rw [matW_nil, matW_nil, mul_one, bkm_one]
  | cons a w ih =>
    rw [matW_cons, matW_cons, rM_core (hw a List.mem_cons_self), ← bkm_mul,
      ← ih fun x hx => hw x (List.mem_cons_of_mem _ hx), ← mul_assoc, pj_blk _ le_rfl, ← mul_assoc,
      bkm_pj _ le_rfl]

theorem core_blk_cons (a : ℕ) (w : List ℕ) (hw : ∀ x ∈ a :: w, IsC d x) :
    matW (rM d Zc b) (a :: w) = bkm (matW Zc (a :: w)) := by
  rw [matW_cons, matW_cons, rM_core (hw a List.mem_cons_self), ← bkm_mul,
    ← core_blk (b := b) w fun x hx => hw x (List.mem_cons_of_mem _ hx), ← mul_assoc, bkm_pj _ le_rfl]

theorem core_blk_ne {w : List ℕ} (h : w ≠ []) (hw : ∀ x ∈ w, IsC d x) :
    matW (rM d Zc b) w = bkm (matW Zc w) := by
  cases w with
  | nil => exact absurd rfl h
  | cons a w => exact core_blk_cons a w hw

variable [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- The conditions on the matrices and the vectors of the two sides of a rule. -/
def DnK (I : Interpretation R strSig (d + 2)) (l r : List ℕ) : Prop :=
  EntryLe (matW (lmat I) r) (matW (lmat I) l) ∧ (∀ i, wvec I r i ≤ wvec I l i) ∧ wvec I r 0 + 1 ≤ wvec I l 0

theorem DnK.orients {I : Interpretation R strSig (d + 2)} {l r : List ℕ} (h : DnK I l r)
    {J : Set (Fin (d + 2))} (h0 : 0 ∈ J) : I.Orients J 1 (strT l) (strT r) := fun α => by
  rw [eval_strT, eval_strT]
  refine ⟨fun i => add_le_add (mulVec_le h.1 (fun _ => le_rfl) i) (h.2.1 i), 0, h0, ?_⟩
  show (matW (lmat I) r *ᵥ α ()) 0 + wvec I r 0 + 1 ≤ (matW (lmat I) l *ᵥ α ()) 0 + wvec I l 0
  rw [add_assoc]
  exact add_le_add (mulVec_le h.1 (fun _ => le_rfl) 0) h.2.2

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem corner_pos (hb : 1 ≤ b) (hZ : ∀ a, 1 ≤ Zc a 0 0) (a : ℕ) : 1 ≤ rM d Zc b a 0 0 := by
  have one : (1 : R) ≤ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) R) 0 0 := by rw [Matrix.one_apply_eq]
  unfold rM
  split_ifs
  · exact hb
  · exact one
  · exact one
  · exact one
  · show (1 : R) ≤ if (0 : Fin (d + 2)) = 0 then 1 else if (0 : Fin (d + 2)) = 0 then 2 else 0
    rw [if_pos rfl]
  · exact one
  · rw [mapK_apply, pj_zero, if_pos rfl]
  · rw [bkm_zero, cl_zero]
    exact hZ a

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
/-- The interpretation is monotone for each set of coordinates that contains the first one. -/
theorem rI_monotone (hb : 1 ≤ b) (hZ : ∀ a, 1 ≤ Zc a 0 0 ∧ 1 ≤ Zc a 1 1) {J : Set (Fin (d + 2))} (h0 : 0 ∈ J) :
    (rI d Zc b).IsMonotone J := fun (a : ℕ) _ i hi => by
  have one : (1 : R) ≤ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) R) i i := by rw [Matrix.one_apply_eq]
  show ∃ j ∈ J, 1 ≤ rM d Zc b a j i
  unfold rM
  split_ifs
  · exact ⟨0, h0, hb⟩
  · exact ⟨i, hi, one⟩
  · exact ⟨i, hi, one⟩
  · exact ⟨i, hi, one⟩
  · refine ⟨i, hi, ?_⟩
    show (1 : R) ≤ if i = i then 1 else if i = 0 then 2 else 0
    rw [if_pos rfl]
  · exact ⟨i, hi, one⟩
  · refine ⟨pj d (a - 10) i, ?_, ?_⟩
    · unfold pj
      split_ifs
      · exact hi
      · exact h0
    · rw [mapK_apply, if_pos rfl]
  · by_cases h1 : i = 1
    · refine ⟨1, h1 ▸ hi, ?_⟩
      rw [bkm_one', h1, cl_one]
      exact (hZ a).2
    · refine ⟨0, h0, ?_⟩
      rw [bkm_zero, cl_ne h1]
      exact (hZ a).1

theorem corner_word_pos (hb : 1 ≤ b) (hZ : ∀ a, 1 ≤ Zc a 0 0) (w : List ℕ) :
    1 ≤ matW (rM d Zc b) w 0 0 := by
  induction w with
  | nil => rw [matW_nil, Matrix.one_apply_eq]
  | cons a w ih =>
    rw [matW_cons]
    exact (one_le_mul_of_one_le_of_one_le (corner_pos hb hZ a) ih).trans (mul_le_mul_entry _ _ 0 0 0)

theorem dnK_eqE (hb : 1 ≤ b) (hZ : ∀ a, 1 ≤ Zc a 0 0) {u v : List ℕ}
    (h : matW (rM d Zc b) u = matW (rM d Zc b) v) (hu : ∀ a ∈ u, 6 ≤ a) (hv : ∀ a ∈ v, 6 ≤ a) :
    ∀ ρ ∈ eqE u v, DnK (rI d Zc b) ρ.1 ρ.2 := by
  have key : ∀ x y : List ℕ, matW (rM d Zc b) x = matW (rM d Zc b) y → (∀ a ∈ x, 6 ≤ a) → (∀ a ∈ y, 6 ≤ a) →
      DnK (rI d Zc b) (x ++ [1]) y := by
    intro x y hxy hx hy
    have h1 : ∀ i, wvec (rI d Zc b) (x ++ [1]) i = matW (rM d Zc b) x i 0 := fun i => by
      rw [wvec_append, wvec_quiet hx, add_zero, wvec_letter]
      show (matW (rM d Zc b) x *ᵥ (Pi.single 0 1 : Fin (d + 2) → R)) i = _
      rw [mulVec_first, mul_one]
    refine ⟨?_, fun i => ?_, ?_⟩
    · show EntryLe (matW (rM d Zc b) y) (matW (rM d Zc b) (x ++ [1]))
      rw [matW_append, matW_single, ← hxy]
      show EntryLe _ (_ * 1)
      rw [mul_one]
      exact EntryLe.refl _
    · rw [wvec_quiet hy]
      exact zero_le _
    · rw [wvec_quiet hy, h1, Pi.zero_apply, zero_add]
      exact corner_word_pos hb hZ x
  intro ρ hρ
  simp only [eqE, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl
  · exact key u v h hu hv
  · exact key v u h.symm hv hu

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem bkm_mono {Z W : Matrix (Fin 2) (Fin 2) R} (h : EntryLe Z W) :
    EntryLe (bkm Z : Matrix (Fin (d + 2)) (Fin (d + 2)) R) (bkm W) := fun r j => by
  by_cases h0 : r = 0
  · subst h0
    rw [bkm_zero, bkm_zero]
    exact h _ _
  · by_cases h1 : r = 1
    · subst h1
      rw [bkm_one', bkm_one']
      exact h _ _
    · rw [bkm_rest _ h0 h1, bkm_rest _ h0 h1]

/-- The rules that do not lower the number of letters `e` and `q`. -/
theorem dnK_still (h6 : Zc 6 = !![1, 1; 0, 1]) (h7 : Zc 7 = !![1, 0; 1, 1]) :
    DnK (rI d Zc b) [2] [] ∧ DnK (rI d Zc b) [3] [] ∧ DnK (rI d Zc b) [6, 7, 3] [3, 3, 6, 7] ∧
      ∀ i, i < d → DnK (rI d Zc b) (sepR d i).1 (sepR d i).2 := by
  have two : (2 : R) = 1 + 1 := one_add_one_eq_two.symm
  refine ⟨⟨?_, fun i => zero_le _, ?_⟩, ⟨?_, fun i => zero_le _, ?_⟩, ⟨?_, ?_⟩, fun i hi => ?_⟩
  · show EntryLe (matW (rM d Zc b) []) (matW (rM d Zc b) [2])
    rw [matW_single]
    exact EntryLe.refl 1
  · rw [wvec_letter]
    show (0 : R) + 1 ≤ (Pi.single 0 3 : Fin (d + 2) → R) 0
    rw [Pi.single_eq_same, zero_add]
    norm_num
  · show EntryLe (matW (rM d Zc b) []) (matW (rM d Zc b) [3])
    rw [matW_single]
    exact EntryLe.refl 1
  · rw [wvec_letter]
    show (0 : R) + 1 ≤ if (0 : Fin (d + 2)) = 0 then 3 else if (0 : Fin (d + 2)) = 1 then 2 else 0
    rw [if_pos rfl, zero_add]
    norm_num
  · show EntryLe (matW (rM d Zc b) [3, 3, 6, 7]) (matW (rM d Zc b) [6, 7, 3])
    have e3 : rM d Zc b 3 = 1 := rfl
    simp only [matW_cons, matW_nil, e3, one_mul, mul_one]
    exact EntryLe.refl _
  · -- the doubled vector
    obtain ⟨c, hc⟩ : ∃ c, c = rC R d 3 := ⟨_, rfl⟩
    have c0 : c 0 = 3 := by
      rw [hc]
      show (if (0 : Fin (d + 2)) = 0 then (3 : R) else if (0 : Fin (d + 2)) = 1 then 2 else 0) = 3
      rw [if_pos rfl]
    have c1 : c 1 = 2 := by
      rw [hc]
      show (if (1 : Fin (d + 2)) = 0 then (3 : R) else if (1 : Fin (d + 2)) = 1 then 2 else 0) = 2
      rw [if_neg zero_ne_one_fin.symm, if_pos rfl]
    have cr : ∀ j, j ≠ 0 → j ≠ 1 → c j = 0 := fun j h0 h1 => by
      rw [hc]
      show (if j = 0 then (3 : R) else if j = 1 then 2 else 0) = 0
      rw [if_neg h0, if_neg h1]
    have q : wvec (rI d Zc b) [6, 7] = 0 := wvec_quiet fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      omega
    have wl : wvec (rI d Zc b) [6, 7, 3] = bkm (Zc 6 * Zc 7) *ᵥ c := by
      show wvec (rI d Zc b) ([6, 7] ++ [3]) = _
      rw [wvec_append, q, add_zero, wvec_letter, lvec_rI, ← hc, lmat_rI,
        core_blk_cons 6 [7] (fun x hx => Or.inl (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          omega)), matW_cons, matW_single]
    have wr : ∀ i, wvec (rI d Zc b) [3, 3, 6, 7] i = c i + c i := fun i => by
      show (lmat (rI d Zc b) 3 *ᵥ (lmat (rI d Zc b) 3 *ᵥ wvec (rI d Zc b) [6, 7] + lvec (rI d Zc b) 3) +
        lvec (rI d Zc b) 3) i = _
      rw [q, Matrix.mulVec_zero, zero_add, lvec_rI, ← hc]
      show ((1 : Matrix (Fin (d + 2)) (Fin (d + 2)) R) *ᵥ c + c) i = _
      rw [Matrix.one_mulVec, Pi.add_apply]
    have ev : ∀ i, (bkm (Zc 6 * Zc 7) *ᵥ c) i = bkm (Zc 6 * Zc 7) i 0 * 3 + bkm (Zc 6 * Zc 7) i 1 * 2 :=
      fun i => by
        show ∑ j, bkm (Zc 6 * Zc 7) i j * c j = _
        rw [sum_low _ fun k h0 h1 => by rw [cr k h0 h1, mul_zero], c0, c1]
    have p00 : (Zc 6 * Zc 7) 0 0 = 2 ∧ (Zc 6 * Zc 7) 0 1 = 1 ∧ (Zc 6 * Zc 7) 1 0 = 1 ∧
        (Zc 6 * Zc 7) 1 1 = 1 := by
      rw [h6, h7]
      simp [Matrix.mul_apply, Fin.sum_univ_two, two]
    obtain ⟨p1, p2, p3, p4⟩ := p00
    have v0 : (bkm (Zc 6 * Zc 7) *ᵥ c) 0 = 8 := by
      rw [ev, bkm_zero, bkm_zero, cl_zero, cl_one, p1, p2]
      norm_num
    have v1 : (bkm (Zc 6 * Zc 7) *ᵥ c) 1 = 5 := by
      rw [ev, bkm_one', bkm_one', cl_zero, cl_one, p3, p4]
      norm_num
    refine ⟨fun i => ?_, ?_⟩
    · rw [wr, wl]
      by_cases h0 : i = 0
      · subst h0
        rw [v0, c0]
        norm_num
      · by_cases h1 : i = 1
        · subst h1
          rw [v1, c1]
          norm_num
        · rw [cr i h0 h1, add_zero]
          exact zero_le _
    · rw [wr, wl, v0, c0]
      norm_num
  · -- two neighbours of the chain
    obtain ⟨a, ha⟩ : ∃ a, a = rep (pl d (i + 3)) (d + 2) := ⟨_, rfl⟩
    have g2 : ∀ x ∈ pl d (i + 2), 6 ≤ x := fun x hx => le_trans (by norm_num) (pl_ge (by omega) hx)
    have ga : ∀ x ∈ a, 6 ≤ x := by
      rw [ha]
      have : ∀ n, ∀ x ∈ rep (pl d (i + 3)) n, 6 ≤ x := fun n => by
        induction n with
        | zero => exact fun x hx => absurd hx List.not_mem_nil
        | succ n ih =>
          intro x hx
          rcases List.mem_append.1 (show x ∈ rep (pl d (i + 3)) n ++ pl d (i + 3) from hx) with hx | hx
          · exact ih x hx
          · exact le_trans (by norm_num) (pl_ge (by omega) hx)
      exact this _
    have ma : matW (rM d Zc b) a = mapK R (pj d (i + 3)) := by
      rw [ha, matW_rep, matW_pl (by omega) (by omega)]
      refine IsIdempotentElem.pow_succ_eq (d + 1) (?_ : mapK R (pj d (i + 3)) * mapK R (pj d (i + 3)) = _)
      rw [mapK_mul, pj_comp_left le_rfl]
    have m2 : matW (rM d Zc b) (pl d (i + 2)) = mapK R (pj d (i + 2)) := matW_pl (by omega) (by omega)
    have mm : matW (rM d Zc b) (a ++ (pl d (i + 2) ++ a)) = mapK R (pj d (i + 2)) := by
      rw [matW_append, matW_append, ma, m2, mapK_mul, mapK_mul, pj_comp_left (by omega), pj_comp_right (by omega)]
    show DnK (rI d Zc b) (4 :: (rep (pl d (i + 3)) (d + 2) ++ [5]))
      (4 :: (rep (pl d (i + 3)) (d + 2) ++ (pl d (i + 2) ++ (rep (pl d (i + 3)) (d + 2) ++ [5]))))
    rw [← ha, show a ++ (pl d (i + 2) ++ (a ++ [5])) = (a ++ (pl d (i + 2) ++ a)) ++ [5] by
      simp only [List.append_assoc]]
    have qq : ∀ x ∈ a ++ (pl d (i + 2) ++ a), 6 ≤ x := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact ga x hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact g2 x hx
        · exact ga x hx
    obtain ⟨t, ht⟩ : ∃ t, t = rC R d 5 := ⟨_, rfl⟩
    have val : ∀ (w : List ℕ) (k : ℕ), (∀ x ∈ w, 6 ≤ x) → matW (rM d Zc b) w = mapK R (pj d k) →
        (matW (rM d Zc b) (4 :: (w ++ [5])) = sK R d * mapK R (pj d k)) ∧
        ∀ r, wvec (rI d Zc b) (4 :: (w ++ [5])) r = ∑ j, sK R d r (pj d k j) * t j := by
      intro w k hw hm
      constructor
      · rw [matW_cons, matW_append, matW_single, hm]
        show sK R d * (mapK R (pj d k) * 1) = _
        rw [mul_one]
      · intro r
        show (lmat (rI d Zc b) 4 *ᵥ wvec (rI d Zc b) (w ++ [5]) + lvec (rI d Zc b) 4) r = _
        have e4 : lvec (rI d Zc b) 4 = 0 := rfl
        rw [e4, add_zero, wvec_append, wvec_quiet hw, add_zero, wvec_letter, lvec_rI, ← ht, lmat_rI, hm,
          Matrix.mulVec_mulVec]
        show ∑ j, (sK R d * mapK R (pj d k)) r j * t j = _
        exact Finset.sum_congr rfl fun j _ => by rw [mul_mapK]
    obtain ⟨l1, l2⟩ := val a (i + 3) ga ma
    obtain ⟨r1, r2⟩ := val _ (i + 2) qq mm
    -- the entries of the two products
    have cmp : ∀ r j, sK R d r (pj d (i + 2) j) ≤ sK R d r (pj d (i + 3) j) := fun r j => by
      by_cases h1 : (j : ℕ) < i + 2
      · rw [pj_lt h1, pj_lt (by omega)]
      · rw [pj_ge h1]
        by_cases h2 : (j : ℕ) < i + 3
        · rw [pj_lt h2]
          show (if r = 0 then (1 : R) else if r = 0 then 2 else 0) ≤ if r = j then 1 else if r = 0 then 2 else 0
          by_cases h3 : r = 0
          · have h4 : ¬ r = j := fun h5 => by
              have h6 := congrArg Fin.val (h3.symm.trans h5)
              simp at h6
              omega
            rw [if_pos h3, if_neg h4, if_pos h3]
            norm_num
          · rw [if_neg h3, if_neg h3]
            exact zero_le _
        · rw [pj_ge h2]
    refine ⟨?_, fun r => ?_, ?_⟩
    · show EntryLe (matW (rM d Zc b) (4 :: ((a ++ (pl d (i + 2) ++ a)) ++ [5]))) (matW (rM d Zc b) (4 :: (a ++ [5])))
      rw [l1, r1]
      intro r j
      rw [mul_mapK, mul_mapK]
      exact cmp r j
    · rw [l2, r2]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (cmp r j) (zero_le _)
    · rw [l2, r2]
      let j₀ : Fin (d + 2) := ⟨i + 2, by omega⟩
      have hj0 : j₀ ≠ 0 := fun h => by
        have := congrArg Fin.val h
        simp [j₀] at this
      have hj1 : j₀ ≠ 1 := fun h => by
        have := congrArg Fin.val h
        simp [j₀] at this
      have t0 : t j₀ = 1 := by
        rw [ht]
        show (if j₀ = 0 then (0 : R) else if j₀ = 1 then 0 else 1) = 1
        rw [if_neg hj0, if_neg hj1]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀), ← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
        add_assoc]
      refine add_le_add (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (cmp 0 j) (zero_le _)) ?_
      rw [t0, mul_one, mul_one, pj_ge (show ¬ ((j₀ : Fin (d + 2)) : ℕ) < i + 2 from Nat.lt_irrefl _),
        pj_lt (show ((j₀ : Fin (d + 2)) : ℕ) < i + 3 from Nat.lt_succ_self _)]
      show (if (0 : Fin (d + 2)) = 0 then (1 : R) else if (0 : Fin (d + 2)) = 0 then 2 else 0) + 1 ≤ if (0 : Fin (d + 2)) = j₀ then 1 else
        if (0 : Fin (d + 2)) = 0 then 2 else 0
      rw [if_pos rfl, if_neg hj0.symm, if_pos rfl, two]

/-- The rules. Matrices of the core letters that satisfy the equations give an interpretation that
orients the system. -/
theorem dnK_ratSys {E : Eqs} (hb : 2 ≤ b) (hZb : ∀ z ∈ coreL d E, ∀ i j, Zc z i j ≤ b)
    (hZ1 : ∀ z ∈ coreL d E, EntryLe 1 (Zc z))
    (hZ : ∀ a, 1 ≤ Zc a 0 0) (h6 : Zc 6 = !![1, 1; 0, 1]) (h7 : Zc 7 = !![1, 0; 1, 1])
    (e3 : Zc 8 * Zc 6 = Zc 6 * (Zc 6 * Zc 8)) (e4 : Zc 7 * Zc 8 = Zc 8 * (Zc 7 * Zc 7))
    (hx : ∀ k ∈ vars E, Zc (xl d k) * Zc 6 = Zc (yl d k) * Zc (xl d k))
    (hp : ∀ r ∈ E.1, Zc (yl d r.1) * matW Zc (r.2.map (xl d)) = Zc 6 * (matW Zc (r.2.map (xl d)) * Zc 6))
    (hm : ∀ r ∈ E.2, matW Zc (r.1.map (xl d)) * matW Zc (r.2.map (xl d)) =
        matW Zc (r.2.map (xl d)) * matW Zc (r.1.map (xl d)) ∧
      matW Zc (r.1.map (xl d)) * (Zc 6 * matW Zc (r.2.map (xl d))) =
        matW Zc (r.2.map (xl d)) * (Zc 6 * matW Zc (r.1.map (xl d)))) :
    ∀ ρ ∈ ratSys d E, DnK (rI d Zc b) ρ.1 ρ.2 := by
  have h1b : 1 ≤ b := one_le_two.trans hb
  obtain ⟨s1, s2, s3, s4⟩ := dnK_still (d := d) (b := b) h6 h7
  have qe : rM d Zc b 0 = Matrix.of fun _ _ => b := rfl
  have q_dn : ∀ w : List ℕ, EntryLe (matW (rM d Zc b) w) (Matrix.of fun _ _ => b) →
      (∀ i, wvec (rI d Zc b) w i ≤ (Pi.single 0 1 : Fin (d + 2) → R) i) → DnK (rI d Zc b) [0] w := by
    intro w hw hv
    have h0 : ∀ i, wvec (rI d Zc b) [0] i = (Pi.single 0 2 : Fin (d + 2) → R) i := fun i => by
      rw [wvec_letter]
      rfl
    refine ⟨?_, fun i => ?_, ?_⟩
    · show EntryLe (matW (rM d Zc b) w) (matW (rM d Zc b) [0])
      rw [matW_single, qe]
      exact hw
    · rw [h0]
      refine (hv i).trans ?_
      by_cases hi : i = 0
      · subst hi
        rw [Pi.single_eq_same, Pi.single_eq_same]
        exact one_le_two
      · rw [Pi.single_eq_of_ne hi]
        exact zero_le _
    · rw [h0, Pi.single_eq_same]
      have := hv 0
      rw [Pi.single_eq_same] at this
      calc wvec (rI d Zc b) w 0 + 1 ≤ 1 + 1 := add_le_add this le_rfl
        _ = 2 := one_add_one_eq_two
  have oneb : EntryLe (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) R) (Matrix.of fun _ _ => b) := fun i j => by
    show (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) R) i j ≤ b
    rw [Matrix.one_apply]
    split_ifs
    · exact h1b
    · exact zero_le _
  have quietv : ∀ {w : List ℕ}, (∀ a ∈ w, 6 ≤ a) → ∀ i, wvec (rI d Zc b) w i ≤ (Pi.single 0 1 : Fin (d + 2) → R) i :=
    fun hw i => by
      rw [wvec_quiet hw]
      exact zero_le _
  have p2 : matW (rM d Zc b) (pl d 2) = mapK R (pj d 2) := matW_pl le_rfl (by omega)
  have g2 : ∀ a ∈ pl d 2, 6 ≤ a := fun a ha => le_trans (by norm_num) (pl_ge le_rfl ha)
  have cge : ∀ {z : ℕ}, IsC d z → 6 ≤ z := fun h => by
    unfold IsC at h
    omega
  have c6 : IsC d 6 := Or.inl (by omega)
  have c7 : IsC d 7 := Or.inl (by omega)
  have c8 : IsC d 8 := Or.inl (by omega)
  intro ρ hρ
  rcases List.mem_append.1 hρ with hρ | hρ
  · simp only [baseR, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact q_dn [] (by rw [matW_nil]; exact oneb) fun i => zero_le _
    · refine q_dn [1] ?_ fun i => ?_
      · rw [matW_single]
        exact oneb
      · rw [wvec_letter]
        exact le_rfl
    · refine ⟨?_, fun i => zero_le _, ?_⟩
      · show EntryLe (matW (rM d Zc b) []) (matW (rM d Zc b) [1])
        rw [matW_single]
        exact EntryLe.refl 1
      · rw [wvec_letter]
        show (0 : R) + 1 ≤ (Pi.single 0 1 : Fin (d + 2) → R) 0
        rw [Pi.single_eq_same, zero_add]
    · exact s1
    · exact s2
    · -- the rule that compares two traces
      obtain ⟨W, hW⟩ : ∃ W, W = rep [0] (d + 2) := ⟨_, rfl⟩
      obtain ⟨A, hA⟩ : ∃ A, A = matW (rM d Zc b) W := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ : ∃ z, z = wvec (rI d Zc b) W := ⟨_, rfl⟩
      have hA0 : 2 ≤ A 0 0 := by
        have h1 : ∀ n, 1 ≤ ((Matrix.of fun _ _ => b : Matrix (Fin (d + 2)) (Fin (d + 2)) R) ^ n) 0 0 := fun n => by
          induction n with
          | zero => rw [pow_zero, Matrix.one_apply_eq]
          | succ n ih =>
            rw [pow_succ]
            refine le_trans (one_le_mul_of_one_le_of_one_le ih h1b) ?_
            exact mul_le_mul_entry ((Matrix.of fun _ _ => b : Matrix (Fin (d + 2)) (Fin (d + 2)) R) ^ n)
              (Matrix.of fun _ _ => b) 0 0 0
        rw [hA, hW, matW_rep, matW_single, qe, pow_succ]
        refine le_trans ?_ (mul_le_mul_entry ((Matrix.of fun _ _ => b : Matrix (Fin (d + 2)) (Fin (d + 2)) R) ^ (d + 1))
          (Matrix.of fun _ _ => b) 0 0 0)
        show (2 : R) ≤ ((Matrix.of fun _ _ => b : Matrix (Fin (d + 2)) (Fin (d + 2)) R) ^ (d + 1)) 0 0 * b
        calc (2 : R) ≤ 1 * b := by rwa [one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (h1 (d + 1)) (zero_le _)
      have hl : ∀ i, wvec (rI d Zc b) (W ++ [2]) i = A i 0 * 3 + z i := fun i => by
        rw [wvec_append, wvec_letter, ← hz, Pi.add_apply]
        show (matW (rM d Zc b) W *ᵥ (Pi.single 0 3 : Fin (d + 2) → R)) i + z i = _
        rw [mulVec_first, hA]
      have hr : ∀ i, wvec (rI d Zc b) (2 :: (W ++ [1])) i =
          A i 0 * 1 + z i + (Pi.single 0 3 : Fin (d + 2) → R) i := fun i => by
        show ((1 : Matrix (Fin (d + 2)) (Fin (d + 2)) R) *ᵥ wvec (rI d Zc b) (W ++ [1])) i +
          (Pi.single 0 3 : Fin (d + 2) → R) i = _
        rw [Matrix.one_mulVec, wvec_append, wvec_letter, ← hz, Pi.add_apply]
        refine congrArg (fun n => n + z i + _) ?_
        show (matW (rM d Zc b) W *ᵥ (Pi.single 0 1 : Fin (d + 2) → R)) i = _
        rw [mulVec_first, hA]
      show DnK (rI d Zc b) (rep [0] (d + 2) ++ [2]) (2 :: (rep [0] (d + 2) ++ [1]))
      rw [← hW]
      have big : A 0 0 * 1 + z 0 + 3 + 1 ≤ A 0 0 * 3 + z 0 := by
        calc A 0 0 * 1 + z 0 + 3 + 1 = A 0 0 + 2 * 2 + z 0 := by ring
          _ ≤ A 0 0 + A 0 0 * 2 + z 0 :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hA0 (zero_le _))) le_rfl
          _ = A 0 0 * 3 + z 0 := by ring
      refine ⟨?_, fun i => ?_, ?_⟩
      · show EntryLe (matW (rM d Zc b) (2 :: (W ++ [1]))) (matW (rM d Zc b) (W ++ [2]))
        rw [matW_cons, matW_append, matW_single, matW_append, matW_single]
        show EntryLe (1 * (matW (rM d Zc b) W * 1)) (matW (rM d Zc b) W * 1)
        rw [one_mul]
        exact EntryLe.refl _
      · rw [hl, hr]
        by_cases hi : i = 0
        · subst hi
          rw [Pi.single_eq_same]
          exact (le_add_of_nonneg_right (zero_le _)).trans big
        · rw [Pi.single_eq_of_ne hi, add_zero]
          exact add_le_add (mul_le_mul_of_nonneg_left (by norm_num) (zero_le _)) le_rfl
      · rw [hl, hr, Pi.single_eq_same]
        exact big
    · exact s3
  rcases List.mem_append.1 hρ with hρ | hρ
  · obtain ⟨z, hz, hρ⟩ := List.mem_flatMap.1 hρ
    have hzc := isC_core hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    swap
    · -- each letter of the core is at least the projection
      refine ⟨?_, fun i => ?_, ?_⟩
      · show EntryLe (matW (rM d Zc b) (pl d 2)) (matW (rM d Zc b) [z, 1])
        rw [p2, ← bkm_one, matW_cons, matW_single, rM_core hzc]
        show EntryLe _ (bkm (Zc z) * 1)
        rw [mul_one]
        exact bkm_mono (hZ1 z hz)
      · rw [wvec_quiet g2]
        exact zero_le _
      · rw [wvec_quiet g2, Pi.zero_apply, zero_add]
        show 1 ≤ wvec (rI d Zc b) ([z] ++ [1]) 0
        rw [wvec_append, wvec_quiet (w := [z]) (fun a ha => by
          rw [List.mem_singleton.1 ha]
          exact cge hzc), add_zero, wvec_letter]
        show 1 ≤ (matW (rM d Zc b) [z] *ᵥ (Pi.single 0 1 : Fin (d + 2) → R)) 0
        rw [mulVec_first, mul_one]
        exact corner_word_pos h1b hZ [z]
    refine q_dn [z] ?_ (quietv fun a ha => by
      rw [List.mem_singleton.1 ha]
      exact cge hzc)
    rw [matW_single, rM_core hzc]
    intro r j
    show bkm (Zc z) r j ≤ b
    by_cases h0 : r = 0
    · subst h0
      rw [bkm_zero]
      exact hZb z hz _ _
    · by_cases h1 : r = 1
      · subst h1
        rw [bkm_one']
        exact hZb z hz _ _
      · rw [bkm_rest _ h0 h1]
        exact zero_le _
  rcases List.mem_append.1 hρ with hρ | hρ
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hρ
    have hi := List.mem_range.1 hi
    refine q_dn (pl d (i + 2)) ?_ (quietv fun a ha => le_trans (by norm_num) (pl_ge (by omega) ha))
    rw [matW_pl (by omega) (by omega)]
    intro r j
    show (if r = pj d (i + 2) j then (1 : R) else 0) ≤ b
    split_ifs
    · exact h1b
    · exact zero_le _
  rcases List.mem_append.1 hρ with hρ | hρ
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hρ
    exact s4 i (List.mem_range.1 hi)
  -- the equations
  obtain ⟨⟨u, v⟩, huv, hρ⟩ := List.mem_flatMap.1 hρ
  have fin : matW (rM d Zc b) u = matW (rM d Zc b) v → (∀ a ∈ u, 6 ≤ a) → (∀ a ∈ v, 6 ≤ a) →
      DnK (rI d Zc b) ρ.1 ρ.2 := fun h hu hv => dnK_eqE h1b hZ h hu hv ρ hρ
  have cw : ∀ {a : ℕ} {w : List ℕ}, IsC d a → (∀ x ∈ w, IsC d x) → ∀ x ∈ a :: w, IsC d x := fun ha hw x hx =>
    (List.mem_cons.1 hx).elim (fun e => e ▸ ha) (hw x)
  have cn : ∀ x ∈ ([] : List ℕ), IsC d x := fun x hx => absurd hx List.not_mem_nil
  have ge6 : ∀ {w : List ℕ}, (∀ x ∈ w, IsC d x) → ∀ x ∈ w, 6 ≤ x := fun hw x hx => cge (hw x hx)
  have ca : ∀ {x y : List ℕ}, (∀ a ∈ x, IsC d a) → (∀ a ∈ y, IsC d a) → ∀ a ∈ x ++ y, IsC d a := fun hx hy a ha =>
    (List.mem_append.1 ha).elim (hx a) (hy a)
  have wc : ∀ {w : List ℕ}, (∀ k ∈ w, k ∈ vars E) → ∀ x ∈ w.map (xl d), IsC d x := fun hw x hx =>
    isC_core (core_words (d := d) hw x hx)
  -- an equation between two words of the core
  have cor : ∀ {u v : List ℕ}, u ≠ [] → v ≠ [] → (∀ x ∈ u, IsC d x) → (∀ x ∈ v, IsC d x) →
      matW Zc u = matW Zc v → ρ ∈ eqE u v → DnK (rI d Zc b) ρ.1 ρ.2 := fun hu0 hv0 hu hv h hr =>
    dnK_eqE h1b hZ (by rw [core_blk_ne hu0 hu, core_blk_ne hv0 hv, h]) (ge6 hu) (ge6 hv) ρ hr
  rcases List.mem_append.1 huv with huv | huv
  · obtain ⟨i, hi, huv⟩ := List.mem_flatMap.1 huv
    have hi := List.mem_range.1 hi
    have a1 : ∀ a ∈ pl d (i + 2), 6 ≤ a := fun a ha => le_trans (by norm_num) (pl_ge (by omega) ha)
    have a2 : ∀ a ∈ pl d (i + 3), 6 ≤ a := fun a ha => le_trans (by norm_num) (pl_ge (by omega) ha)
    have m1 : matW (rM d Zc b) (pl d (i + 2)) = mapK R (pj d (i + 2)) := matW_pl (by omega) (by omega)
    have m2 : matW (rM d Zc b) (pl d (i + 3)) = mapK R (pj d (i + 3)) := matW_pl (by omega) (by omega)
    have ap : ∀ {x y : List ℕ}, (∀ a ∈ x, 6 ≤ a) → (∀ a ∈ y, 6 ≤ a) → ∀ a ∈ x ++ y, 6 ≤ a := fun hx hy a ha =>
      (List.mem_append.1 ha).elim (hx a) (hy a)
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fin (by rw [matW_append, m1, mapK_mul, pj_comp_left le_rfl]) (ap a1 a1) a1
    · exact fin (by rw [matW_append, m1, m2, mapK_mul, pj_comp_left (by omega)]) (ap a1 a2) a1
    · exact fin (by rw [matW_append, m1, m2, mapK_mul, pj_comp_right (by omega)]) (ap a2 a1) a1
  rcases List.mem_append.1 huv with huv | huv
  · obtain ⟨z, hz, huv⟩ := List.mem_flatMap.1 huv
    have hzc := isC_core hz
    have gz : ∀ a ∈ [z], 6 ≤ a := fun a ha => by
      rw [List.mem_singleton.1 ha]
      exact cge hzc
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine fin ?_ (fun a ha => (List.mem_cons.1 ha).elim (fun e => e ▸ cge hzc) (g2 a)) gz
      rw [matW_cons, matW_single, p2, rM_core hzc, bkm_pj _ le_rfl]
    · refine fin ?_ (fun a ha => (List.mem_append.1 ha).elim (g2 a) (gz a)) gz
      rw [matW_append, matW_single, p2, rM_core hzc, pj_blk _ le_rfl]
  rcases List.mem_append.1 huv with huv | huv
  · simp only [pairsD, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine cor (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (cw c8 (cw c6 cn)) (cw c6 (cw c6 (cw c8 cn))) ?_ hρ
      simp only [matW_cons, matW_nil, mul_one]
      exact e3
    · refine cor (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (cw c7 (cw c8 cn)) (cw c8 (cw c7 (cw c7 cn))) ?_ hρ
      simp only [matW_cons, matW_nil, mul_one]
      exact e4
  rcases List.mem_append.1 huv with huv | huv
  · obtain ⟨k, hk, huv⟩ := List.mem_map.1 huv
    rw [Prod.mk.injEq] at huv
    obtain ⟨rfl, rfl⟩ := huv
    have a1 := isC_core (core_xl (d := d) hk)
    have a2 := isC_core (core_yl (d := d) hk)
    refine cor (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (cw a1 (cw c6 cn)) (cw a2 (cw a1 cn)) ?_ hρ
    simp only [matW_cons, matW_nil, mul_one]
    exact hx k hk
  rcases List.mem_append.1 huv with huv | huv
  · obtain ⟨r, hr, huv⟩ := List.mem_map.1 huv
    rw [Prod.mk.injEq] at huv
    obtain ⟨rfl, rfl⟩ := huv
    obtain ⟨b1, b2⟩ := vars_plus hr
    refine cor (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (cw (isC_core (core_yl (d := d) b1)) (wc b2))
      (cw c6 (ca (wc b2) (cw c6 cn))) ?_ hρ
    rw [matW_cons, matW_cons, matW_append, matW_single]
    exact hp r hr
  · obtain ⟨r, hr, huv⟩ := List.mem_flatMap.1 huv
    obtain ⟨b1, b2⟩ := vars_mono hr
    obtain ⟨m1, m2⟩ := hm r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases h0 : r.1.map (xl d) ++ r.2.map (xl d) = []
      · obtain ⟨z1, z2⟩ := List.append_eq_nil_iff.1 h0
        refine fin (by rw [z1, z2]) (ge6 (ca (wc b1) (wc b2))) (ge6 (ca (wc b2) (wc b1)))
      · have h1 : r.2.map (xl d) ++ r.1.map (xl d) ≠ [] := fun h => by
          obtain ⟨z1, z2⟩ := List.append_eq_nil_iff.1 h
          exact h0 (by rw [z1, z2]; rfl)
        refine cor h0 h1 (ca (wc b1) (wc b2)) (ca (wc b2) (wc b1)) ?_ hρ
        rw [matW_append, matW_append]
        exact m1
    · refine cor (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) (ca (wc b1) (cw c6 (wc b2)))
        (ca (wc b2) (cw c6 (wc b1))) ?_ hρ
      rw [matW_append, matW_append, matW_cons, matW_cons]
      exact m2

end Model

/-! ## The matrices of a solution -/

section Solution

variable {𝕂 : Type*} [Semifield 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂]
  {d : ℕ} {E : Eqs}

/-- A diagonal matrix. -/
def dg (s t : 𝕂) : Matrix (Fin 2) (Fin 2) 𝕂 := !![s, 0; 0, t]

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem dg_mul (s t s' t' : 𝕂) : dg s t * dg s' t' = dg (s * s') (t * t') := by
  unfold dg
  rw [Matrix.mul_fin_two]
  simp

/-- The matrices of the core letters for an assignment. The diagonal entries of the first letter of an unknown
have the value of the unknown as their ratio. -/
noncomputable def solZ (d : ℕ) (μ : ℕ → 𝕂) (a : ℕ) : Matrix (Fin 2) (Fin 2) 𝕂 :=
  if a = 6 then !![1, 1; 0, 1] else if a = 7 then !![1, 0; 1, 1] else if a = 8 then dg 2 1 else
    if (a - (d + 12)) % 2 = 0 then dg (1 + μ ((a - (d + 12)) / 2)) (1 + (μ ((a - (d + 12)) / 2))⁻¹) else
      !![1, μ ((a - (d + 12)) / 2); 0, 1]

variable {μ : ℕ → 𝕂}

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem solZ_xl (k : ℕ) : solZ d μ (xl d k) = dg (1 + μ k) (1 + (μ k)⁻¹) := by
  unfold solZ xl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (d + 12 + 2 * k - (d + 12)) / 2 = k by omega]

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem solZ_yl (k : ℕ) : solZ d μ (yl d k) = !![1, μ k; 0, 1] := by
  unfold solZ yl
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    show (d + 13 + 2 * k - (d + 12)) / 2 = k by omega]

theorem solZ_ge (a : ℕ) : EntryLe 1 (solZ d μ a) := by
  have h1 : ∀ t : 𝕂, 1 ≤ 1 + t := fun t => le_add_of_nonneg_right (zero_le t)
  have key : ∀ s t v w : 𝕂, 1 ≤ s → 1 ≤ t → EntryLe 1 !![s, v; w, t] := fun s t v w hs ht i j => by
    fin_cases i <;> fin_cases j
    · exact hs
    · exact zero_le _
    · exact zero_le _
    · exact ht
  unfold solZ dg
  split_ifs
  · exact key _ _ _ _ le_rfl le_rfl
  · exact key _ _ _ _ le_rfl le_rfl
  · exact key _ _ _ _ one_le_two le_rfl
  · exact key _ _ _ _ (h1 _) (h1 _)
  · exact key _ _ _ _ le_rfl le_rfl

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
/-- The matrix of a word of unknowns is diagonal, and the ratio of its entries is the product. -/
theorem solZ_words (hμ : ∀ k, μ k ≠ 0) (w : List ℕ) :
    ∃ c, matW (solZ d μ) (w.map (xl d)) = dg ((w.map μ).prod * c) c := by
  induction w with
  | nil =>
    refine ⟨1, ?_⟩
    show (1 : Matrix (Fin 2) (Fin 2) 𝕂) = dg ((1 : 𝕂) * 1) 1
    rw [mul_one]
    exact Matrix.one_fin_two
  | cons k w ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨(1 + (μ k)⁻¹) * c, ?_⟩
    rw [List.map_cons, matW_cons, hc, solZ_xl, dg_mul, List.map_cons, List.prod_cons]
    have e : 1 + μ k = μ k * (1 + (μ k)⁻¹) := by rw [mul_add, mul_one, mul_inv_cancel₀ (hμ k), add_comm]
    rw [e, show μ k * (1 + (μ k)⁻¹) * ((w.map μ).prod * c) = μ k * (w.map μ).prod * ((1 + (μ k)⁻¹) * c) by ring]

theorem exists_entry_bound (f : ℕ → Matrix (Fin 2) (Fin 2) 𝕂) (l : List ℕ) :
    ∃ b : 𝕂, 2 ≤ b ∧ ∀ z ∈ l, ∀ i j, f z i j ≤ b := by
  induction l with
  | nil => exact ⟨2, le_rfl, fun z hz => absurd hz List.not_mem_nil⟩
  | cons z l ih =>
    obtain ⟨b, h1, h2⟩ := ih
    refine ⟨b + ∑ i, ∑ j, f z i j, h1.trans (le_add_of_nonneg_right (zero_le _)), fun x hx i j => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · refine le_trans ?_ (le_add_of_nonneg_left (zero_le _))
      exact (Finset.single_le_sum (f := fun j => f x i j) (fun _ _ => zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, f x i j) (fun _ _ => zero_le _) (Finset.mem_univ i))
    · exact (h2 x hx i j).trans (le_add_of_nonneg_right (zero_le _))

/-- Let `J` be a nonempty set of coordinates. A solution of the equations in positive numbers of the
field gives an interpretation of dimension `d + 2` over the nonnegative numbers of the field that is monotone
for `J` and orients the system for `J` with the step one. -/
theorem rational_of_solves {J : Set (Fin (d + 2))} (hJ : J.Nonempty) (hμ : ∀ k, 0 < μ k) (h : SolvesK μ E) :
    ∃ I : Interpretation 𝕂 strSig (d + 2), I.IsMonotone J ∧
      ∀ ρ ∈ ratSys d E, I.Orients J 1 (strT ρ.1) (strT ρ.2) := by
  obtain ⟨b, hb, hZb⟩ := exists_entry_bound (solZ d μ) (coreL d E)
  have z6 : solZ d μ 6 = !![1, 1; 0, 1] := rfl
  have z7 : solZ d μ 7 = !![1, 0; 1, 1] := rfl
  have z8 : solZ d μ 8 = !![2, 0; 0, 1] := rfl
  have hZ : ∀ a, 1 ≤ solZ d μ a 0 0 ∧ 1 ≤ solZ d μ a 1 1 := fun a => by
    have h0 := solZ_ge (d := d) (μ := μ) a 0 0
    have h1 := solZ_ge (d := d) (μ := μ) a 1 1
    rw [Matrix.one_apply_eq] at h0 h1
    exact ⟨h0, h1⟩
  have w := solZ_words (d := d) fun k => (hμ k).ne'
  have dn := dnK_ratSys (d := d) (E := E) hb hZb (fun z _ => solZ_ge z) (fun a => (hZ a).1) z6 z7
    (by
      rw [z8, z6, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
      simp [one_add_one_eq_two])
    (by
      rw [z8, z7, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
      simp [one_add_one_eq_two])
    (fun k _ => by
      have e : μ k * (1 + (μ k)⁻¹) = 1 + μ k := by
        rw [mul_add, mul_one, mul_inv_cancel₀ (hμ k).ne', add_comm]
      rw [solZ_xl, solZ_yl, z6]
      unfold dg
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      simp [e])
    (fun r hr => by
      obtain ⟨c, hc⟩ := w r.2
      rw [hc, solZ_yl, z6, h.1 r hr]
      unfold dg
      rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
      have e : (1 + (r.2.map μ).prod) * c = (r.2.map μ).prod * c + c := by ring
      simp [e])
    fun r hr => by
      obtain ⟨c, hc⟩ := w r.1
      obtain ⟨c', hc'⟩ := w r.2
      rw [hc, hc', z6, h.2 r hr]
      unfold dg
      simp only [Matrix.mul_fin_two]
      constructor
      · congr 1
        simp only [mul_zero, zero_mul, add_zero, zero_add]
        ring_nf
      · congr 1
        simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]
        ring_nf
  obtain ⟨j, hj⟩ := hJ
  have h0 : (0 : Fin (d + 2)) ∈ {i | (Equiv.swap 0 j).symm i ∈ J} := by
    show (Equiv.swap 0 j).symm 0 ∈ J
    rwa [Equiv.symm_swap, Equiv.swap_apply_left]
  exact ⟨(rI d (solZ d μ) b).reidx (Equiv.swap 0 j), monotone_reidx (rI_monotone (one_le_two.trans hb) hZ h0),
    fun ρ hρ => orients_reidx ((dn ρ hρ).orients h0)⟩

end Solution

end ObservationBoundary.Meta.MatrixTermination
