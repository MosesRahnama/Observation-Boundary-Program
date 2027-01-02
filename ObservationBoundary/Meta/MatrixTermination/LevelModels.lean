/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelRules
import ObservationBoundary.Meta.MatrixTermination.WeightedAutomata

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Two automata

A solution of the equation of `p` gives an automaton with `D + 2` states that is compatible with the system `sys D p` and
strict for all rules (`exists_of_solution`). For each equation some automaton with `D + 3` states and natural weights has this
property (`exists_universal`).

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
  {D : ℕ} {p : List (List ℕ) × List (List ℕ)}

namespace Automaton

/-! ## Words over a finite set of states -/

section Words

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of a word over an arbitrary finite set of states. -/
def wm (A : ℕ → Matrix ι ι R) (w : List ℕ) : Matrix ι ι R := (w.map A).prod

/-- The matrix of the empty word is the identity. -/
theorem wm_nil (A : ℕ → Matrix ι ι R) : wm A [] = 1 := rfl

/-- The matrix of a word with a first letter is the product of two matrices. -/
theorem wm_cons (A : ℕ → Matrix ι ι R) (a : ℕ) (w : List ℕ) : wm A (a :: w) = A a * wm A w := by
  unfold wm
  rw [List.map_cons, List.prod_cons]

/-- The matrix of a concatenation is the product of the matrices. -/
theorem wm_append (A : ℕ → Matrix ι ι R) (u v : List ℕ) : wm A (u ++ v) = wm A u * wm A v := by
  unfold wm
  rw [List.map_append, List.prod_append]

/-- The matrix of a power of a letter is the power of its matrix. -/
theorem wm_replicate (A : ℕ → Matrix ι ι R) (a n : ℕ) : wm A (List.replicate n a) = A a ^ n := by
  unfold wm
  rw [List.map_replicate, List.prod_replicate]

/-- A state with a loop for each letter has a loop for each word. -/
theorem wm_loop {A : ℕ → Matrix ι ι R} {z : ι} (hz : ∀ a, 1 ≤ A a z z) (w : List ℕ) : 1 ≤ wm A w z z := by
  induction w with
  | nil => rw [wm_nil, Matrix.one_apply_eq]
  | cons a w ih =>
    rw [wm_cons, Matrix.mul_apply]
    exact (one_le_mul (hz a) ih).trans
      (Finset.single_le_sum (f := fun k => A a z k * wm A w k z) (fun _ _ => zero_le _) (Finset.mem_univ z))

/-- A bijection of the states carries the matrix of each word. -/
theorem wm_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (A : ℕ → Matrix ι ι R) (w : List ℕ) :
    wm (fun y => (A y).submatrix e e) w = (wm A w).submatrix e e := by
  induction w with
  | nil => rw [wm_nil, wm_nil, Matrix.submatrix_one_equiv]
  | cons a w ih => rw [wm_cons, wm_cons, ih, Matrix.submatrix_mul_equiv]

/-- A row vector passes through a word one letter after another. -/
theorem vec_wm_cons (A : ℕ → Matrix ι ι R) (r : ι → R) (a : ℕ) (w : List ℕ) :
    r ᵥ* wm A (a :: w) = (r ᵥ* A a) ᵥ* wm A w := by
  rw [wm_cons, Matrix.vecMul_vecMul]

/-- A row vector is unchanged by the empty word. -/
theorem vec_wm_nil (A : ℕ → Matrix ι ι R) (r : ι → R) : r ᵥ* wm A [] = r := by
  rw [wm_nil, Matrix.vecMul_one]

/-- The unit row vector of a state picks the row of that state. -/
theorem row_eq (M : Matrix ι ι R) (x : ι) : Pi.single x (1 : R) ᵥ* M = M x := by
  funext y
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- A rule with the left matrix `L` and the right matrix `M`: no entry increases, and the entry at `(i, f)` decreases
strictly. -/
def Falls (i f : ι) (L M : Matrix ι ι R) : Prop := (∀ x y, M x y ≤ L x y) ∧ M i f < L i f

/-- The two inequalities of a rule may be checked on the row vectors of the states. -/
theorem falls_of_rows {i f : ι} {L M : Matrix ι ι R}
    (h : ∀ x y, (Pi.single x (1 : R) ᵥ* M) y ≤ (Pi.single x (1 : R) ᵥ* L) y)
    (hs : (Pi.single i (1 : R) ᵥ* M) f < (Pi.single i (1 : R) ᵥ* L) f) : Falls i f L M := by
  simp only [row_eq] at h hs
  exact ⟨h, hs⟩

end Words

/-! ## The states and the matrix units -/

/-- The states: the states `some q` with the rows of the initial state, the final state `none`, and one state for each
gadget. -/
abbrev St (c D : ℕ) : Type := Option (Fin c) ⊕ Fin D

section Units

variable {c : ℕ}

/-- The final state. -/
abbrev fs : St c D := .inl none

/-- The state `some q`, with a row of the initial state. -/
abbrev qs (q : Fin c) : St c D := .inl (some q)

/-- The state of a gadget. -/
abbrev gs (j : Fin D) : St c D := .inr j

/-- The matrix unit at `(a, b)`. -/
def un (a b : St c D) : Matrix (St c D) (St c D) R := Matrix.single a b 1

/-- The entries of a matrix unit. -/
theorem un_apply (a b x y : St c D) : (un a b : Matrix (St c D) (St c D) R) x y = if a = x ∧ b = y then 1 else 0 :=
  rfl

/-- Two matrix units with a common inner state multiply to a matrix unit. -/
theorem un_mul_same (a b d : St c D) : (un a b : Matrix (St c D) (St c D) R) * un b d = un a d := by
  unfold un
  rw [Matrix.single_mul_single_same, one_mul]

/-- Two matrix units with different inner states multiply to zero. -/
theorem un_mul_ne {a b b' d : St c D} (h : b ≠ b') : (un a b : Matrix (St c D) (St c D) R) * un b' d = 0 := by
  unfold un
  rw [Matrix.single_mul_single_of_ne _ _ _ _ h]

/-- The sum of the matrix units from the states `some q` to the final state. -/
def xM : Matrix (St c D) (St c D) R := ∑ q, un (qs q) fs

/-- The sum of the matrix units from the states `some q` to the state of the gadget `j`. -/
def sM (j : Fin D) : Matrix (St c D) (St c D) R := ∑ q, un (qs q) (gs j)

/-- The matrix unit at the final state. -/
def fM : Matrix (St c D) (St c D) R := un fs fs

/-- The idempotent of the gadget `j`: the loop at its state and the weight five to the final state. -/
def nM (j : Fin D) : Matrix (St c D) (St c D) R := un (gs j) (gs j) + 5 • un (gs j) fs

/-- The identity on the states that are not states of gadgets. -/
def kM : Matrix (St c D) (St c D) R := Matrix.diagonal (Sum.elim (fun _ => 1) (fun _ => 0))

/-! ### Products of the matrices -/

/-- The final entries times a unit in a row other than the final row are zero. -/
theorem x_mul_un {a b : St c D} (h : a ≠ fs) : (xM : Matrix (St c D) (St c D) R) * un a b = 0 := by
  unfold xM
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun q _ => un_mul_ne h.symm

/-- The final entries times a unit in the final row. -/
theorem x_mul_unf (b : St c D) : (xM : Matrix (St c D) (St c D) R) * un fs b = ∑ q, un (qs q) b := by
  unfold xM
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => un_mul_same _ _ _

/-- A unit with a column outside the initial rows vanishes against the final entries. -/
theorem un_mul_x {a b : St c D} (h : ∀ q, b ≠ qs q) : (un a b : Matrix (St c D) (St c D) R) * xM = 0 := by
  unfold xM
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun q _ => un_mul_ne (h q)

/-- The final entries are nilpotent. -/
theorem x_x : (xM : Matrix (St c D) (St c D) R) * xM = 0 := by
  show xM * ∑ q, un (qs q) fs = 0
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun q _ => x_mul_un (by simp [qs, fs])

/-- The final entries are unchanged by the final loop on the right. -/
theorem x_f : (xM : Matrix (St c D) (St c D) R) * fM = xM := by
  unfold fM
  rw [x_mul_unf]
  rfl

/-- The final loop on the left kills the final entries. -/
theorem f_x : (fM : Matrix (St c D) (St c D) R) * xM = 0 := un_mul_x fun q => by simp [qs, fs]

/-- The gadget column times the final entries is zero. -/
theorem s_x (j : Fin D) : (sM j : Matrix (St c D) (St c D) R) * xM = 0 := by
  unfold sM
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun q _ => un_mul_x fun q' => by simp [qs, gs]

/-- The final entries times the gadget column are zero. -/
theorem x_s (j : Fin D) : (xM : Matrix (St c D) (St c D) R) * sM j = 0 := by
  unfold sM
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun q _ => x_mul_un (by simp [qs, fs])

/-- The gadget column is nilpotent. -/
theorem s_s (j : Fin D) : (sM j : Matrix (St c D) (St c D) R) * sM j = 0 := by
  unfold sM
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun q' _ => un_mul_ne (by simp [qs, gs])

/-- The matrix of the gadget state is idempotent. -/
theorem n_n (j : Fin D) : (nM j : Matrix (St c D) (St c D) R) * nM j = nM j := by
  have h : (fs : St c D) ≠ gs j := by simp [fs, gs]
  simp only [nM, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, un_mul_same, un_mul_ne h, smul_zero, add_zero]

/-- The idempotent of a gadget times the final entries is zero. -/
theorem n_x (j : Fin D) : (nM j : Matrix (St c D) (St c D) R) * xM = 0 := by
  have h1 : (un (gs j) (gs j) : Matrix (St c D) (St c D) R) * xM = 0 := un_mul_x fun q => by simp [qs, gs]
  have h2 : (un (gs j) fs : Matrix (St c D) (St c D) R) * xM = 0 := un_mul_x fun q => by simp [qs, fs]
  simp only [nM, add_mul, smul_mul_assoc, h1, h2, smul_zero, add_zero]

/-- The final entries times the idempotent of a gadget are zero. -/
theorem x_n (j : Fin D) : (xM : Matrix (St c D) (St c D) R) * nM j = 0 := by
  have h : (gs j : St c D) ≠ fs := by simp [fs, gs]
  simp only [nM, mul_add, mul_smul_comm, x_mul_un h, smul_zero, add_zero]

/-- The idempotent of a gadget times its column is zero. -/
theorem n_s (j : Fin D) : (nM j : Matrix (St c D) (St c D) R) * sM j = 0 := by
  unfold sM
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun q _ => ?_
  have h1 : (gs j : St c D) ≠ qs q := by simp [qs, gs]
  have h2 : (fs : St c D) ≠ qs q := by simp [qs, fs]
  simp only [nM, add_mul, smul_mul_assoc, un_mul_ne h1, un_mul_ne h2, smul_zero, add_zero]

/-- The column of a gadget times its idempotent is the column plus five final entries. -/
theorem s_n (j : Fin D) : (sM j : Matrix (St c D) (St c D) R) * nM j = sM j + 5 • xM := by
  unfold sM xM
  rw [Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [nM, mul_add, mul_smul_comm, un_mul_same]

/-- The identity on the other states fixes a unit in one of their rows. -/
theorem k_mul_un (a : Option (Fin c)) (b : St c D) :
    (kM : Matrix (St c D) (St c D) R) * un (.inl a) b = un (.inl a) b := by
  ext x y
  rw [kM, Matrix.diagonal_mul, un_apply]
  by_cases h : (Sum.inl a : St c D) = x
  · subst h
    rw [Sum.elim_inl, one_mul]
  · rw [if_neg (fun h' => h h'.1), mul_zero]

/-- The identity on the other states fixes a unit in one of their columns. -/
theorem un_mul_k (a : St c D) (b : Option (Fin c)) :
    (un a (.inl b) : Matrix (St c D) (St c D) R) * kM = un a (.inl b) := by
  ext x y
  rw [kM, Matrix.mul_diagonal, un_apply]
  by_cases h : (Sum.inl b : St c D) = y
  · subst h
    rw [Sum.elim_inl, mul_one]
  · rw [if_neg (fun h' => h h'.2), zero_mul]

/-- The identity on the other states fixes the final entries from the left. -/
theorem k_x : (kM : Matrix (St c D) (St c D) R) * xM = xM := by
  unfold xM
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => k_mul_un _ _

/-- The identity on the other states fixes the final entries from the right. -/
theorem x_k : (xM : Matrix (St c D) (St c D) R) * kM = xM := by
  unfold xM
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ => un_mul_k _ _

/-- The identity on the other states is idempotent. -/
theorem k_k : (kM : Matrix (St c D) (St c D) R) * kM = kM := by
  unfold kM
  rw [Matrix.diagonal_mul_diagonal]
  refine congrArg Matrix.diagonal (funext fun x => ?_)
  rcases x with a | a
  · exact mul_one 1
  · exact mul_zero 0

end Units

end Automaton

namespace Automaton

/-! ## The rules that depend on `D` alone -/

section Rules

variable {c D : ℕ}

/-- The matrix of the letter `o`. -/
def oM : Matrix (St c D) (St c D) R := 1 + 3 • xM

/-- The matrix of the letter `g`. -/
def gM : Matrix (St c D) (St c D) R := 1 + 2 • fM

/-- The matrix of the letter `a_j`. -/
def aM (j : Fin D) : Matrix (St c D) (St c D) R := 1 + sM j + xM

/-- The matrix of the letter `v_j`. -/
def vM (j : Fin D) : Matrix (St c D) (St c D) R := 1 + nM j + xM

/-- The final entry of each row of an initial state gains this number with each word `pump D j`. -/
def gain (D : ℕ) : ℕ := D + 2 + 5 * (2 ^ (D + 1) - 1)

/-- A power of the letter `o` adds three final entries for each letter. -/
theorem o_pow (n : ℕ) : (oM : Matrix (St c D) (St c D) R) ^ n = 1 + (3 * n) • xM := by
  induction n with
  | zero => rw [pow_zero, mul_zero, zero_smul, add_zero]
  | succ n ih =>
    rw [pow_succ, ih, oM]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, x_x, smul_zero, add_zero]
    rw [add_smul, add_assoc]

/-- The power `v_j ^ t` has the weight `2 ^ t - 1` on the idempotent of the gadget. -/
theorem v_pow (j : Fin D) (t : ℕ) :
    (vM j : Matrix (St c D) (St c D) R) ^ t = 1 + (2 ^ t - 1) • nM j + t • xM := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨s, hs⟩ : ∃ s, 2 ^ t = s + 1 := ⟨2 ^ t - 1, by have := Nat.one_le_two_pow (n := t); omega⟩
    have hs' : 2 ^ (t + 1) - 1 = 2 * s + 1 := by rw [pow_succ, hs]; omega
    rw [pow_succ, ih, hs', hs, Nat.add_sub_cancel, vM]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, n_n, n_x, x_n, x_x, smul_zero, add_zero]
    module

/-- The word `a_j v_j ^ t`. -/
theorem a_v_pow (j : Fin D) (t : ℕ) : (aM j : Matrix (St c D) (St c D) R) * vM j ^ t =
    1 + (2 ^ t - 1) • nM j + (2 ^ t) • sM j + (t + 1 + 5 * (2 ^ t - 1)) • xM := by
  obtain ⟨s, hs⟩ : ∃ s, 2 ^ t = s + 1 := ⟨2 ^ t - 1, by have := Nat.one_le_two_pow (n := t); omega⟩
  rw [v_pow, hs, Nat.add_sub_cancel, aM]
  simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, s_n, s_x, x_n, x_x, add_zero]
  module

variable {M : ℕ → Matrix (St c D) (St c D) R}

/-- The matrix of the word `pump D j`. -/
def zM (j : Fin D) : Matrix (St c D) (St c D) R :=
  1 + (2 ^ (D + 1) - 1) • nM j + (2 ^ (D + 1)) • sM j + gain D • xM

/-- The word `pump D j` has the matrix `zM j` if the letters `a_j` and `v_j` have their matrices. -/
theorem wm_pump (ha : ∀ j : Fin D, M (aS j) = aM j) (hv : ∀ j : Fin D, M (vS j) = vM j) (j : Fin D) :
    wm M (pump D j) = zM j := by
  have e : D + 1 + 1 + 5 * (2 ^ (D + 1) - 1) = gain D := by unfold gain; omega
  rw [pump, wm_cons, wm_replicate, ha, hv, a_v_pow, zM, e]

/-! ### Entries of products -/

/-- A product with a matrix unit moves one column of the left factor to the column of the unit. -/
theorem mul_un (P : Matrix (St c D) (St c D) R) (a b x y : St c D) :
    (P * (un a b : Matrix (St c D) (St c D) R)) x y = if b = y then P x a else 0 := by
  unfold un
  split_ifs with h
  · subst h
    rw [Matrix.mul_single_apply_same, mul_one]
  · rw [Matrix.mul_single_apply_of_ne]
    exact Ne.symm h

/-- The product with the final entries sums the initial columns of the left factor in the final column. -/
theorem mul_x (P : Matrix (St c D) (St c D) R) (x y : St c D) :
    (P * (xM : Matrix (St c D) (St c D) R)) x y = if y = fs then ∑ q, P x (qs q) else 0 := by
  unfold xM
  rw [Finset.mul_sum, Matrix.sum_apply]
  by_cases h : y = fs
  · rw [if_pos h]
    exact Finset.sum_congr rfl fun q _ => by rw [mul_un, if_pos h.symm]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun q _ => by rw [mul_un, if_neg (Ne.symm h)]

/-- The product with the column of a gadget sums the initial columns of the left factor in that column. -/
theorem mul_s (P : Matrix (St c D) (St c D) R) (j : Fin D) (x y : St c D) :
    (P * (sM j : Matrix (St c D) (St c D) R)) x y = if y = gs j then ∑ q, P x (qs q) else 0 := by
  unfold sM
  rw [Finset.mul_sum, Matrix.sum_apply]
  by_cases h : y = gs j
  · rw [if_pos h]
    exact Finset.sum_congr rfl fun q _ => by rw [mul_un, if_pos h.symm]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun q _ => by rw [mul_un, if_neg (Ne.symm h)]

/-- The product with the idempotent of a gadget keeps the gadget column and copies five times that column to the
final state. -/
theorem mul_n (P : Matrix (St c D) (St c D) R) (j : Fin D) (x y : St c D) :
    (P * (nM j : Matrix (St c D) (St c D) R)) x y
      = (if y = gs j then P x (gs j) else 0) + 5 • (if y = fs then P x (gs j) else 0) := by
  unfold nM
  rw [mul_add, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, mul_un, mul_un]
  congr 1
  · exact if_congr eq_comm rfl rfl
  · exact congrArg (fun z => 5 • z) (if_congr eq_comm rfl rfl)

/-- A row of an initial state of the final entries is the unit row of the final state. -/
theorem x_apply_q (p : Fin c) (y : St c D) : (xM : Matrix (St c D) (St c D) R) (qs p) y = if y = fs then 1 else 0 := by
  unfold xM
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single p]
  · rw [un_apply]
    exact if_congr (by simp [eq_comm]) rfl rfl
  · intro q _ hq
    rw [un_apply, if_neg]
    rintro ⟨h, -⟩
    exact hq (Option.some.inj (Sum.inl.inj h))
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The other rows of the final entries are zero. -/
theorem x_apply_other (x y : St c D) (h : ∀ q, x ≠ qs q) : (xM : Matrix (St c D) (St c D) R) x y = 0 := by
  unfold xM
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [un_apply, if_neg]
  rintro ⟨h', -⟩
  exact h q h'.symm

/-- The rows of the initial states of a product with the final entries on the left are the final row. -/
theorem x_mul_q (P : Matrix (St c D) (St c D) R) (p : Fin c) (y : St c D) :
    ((xM : Matrix (St c D) (St c D) R) * P) (qs p) y = P fs y := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single fs]
  · rw [x_apply_q, if_pos rfl, one_mul]
  · intro z _ hz
    rw [x_apply_q, if_neg hz, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The rows outside the initial states of a product with the final entries on the left are zero. -/
theorem x_mul_other (P : Matrix (St c D) (St c D) R) (x y : St c D) (h : ∀ q, x ≠ qs q) :
    ((xM : Matrix (St c D) (St c D) R) * P) x y = 0 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun z _ => by rw [x_apply_other x z h, zero_mul]

/-! ### Products of the words `pump D j` -/

/-- The rows of the initial states and of the final state of a product of the words `pump D h` with distinct `h`: the
block of the states that are not states of gadgets is the identity up to the final entries, the final entry counts the
words, and the column of a gadget has the weight `2 ^ (D + 1)` for the words in the product. -/
structure Inv (l : List ℕ) (P : Matrix (St c D) (St c D) R) : Prop where
  fin : ∀ y, P fs y = if y = fs then 1 else 0
  ini : ∀ q q', P (qs q) (qs q') = if q = q' then 1 else 0
  top : ∀ q, P (qs q) fs = ((gain D * l.length : ℕ) : R)
  gad : ∀ q (j : Fin D), P (qs q) (gs j) = if (j : ℕ) ∈ l then ((2 ^ (D + 1) : ℕ) : R) else 0

/-- The empty product has the block form of `Inv`. -/
theorem inv_one : Inv [] (1 : Matrix (St c D) (St c D) R) where
  fin y := by
    rw [Matrix.one_apply]
    exact if_congr eq_comm rfl rfl
  ini q q' := by
    rw [Matrix.one_apply]
    exact if_congr (by simp) rfl rfl
  top q := by simp
  gad q j := by simp

/-- In a row of an initial state, the entries at the initial states sum to one. -/
theorem sum_ini {l : List ℕ} {P : Matrix (St c D) (St c D) R} (h : Inv l P) (p : Fin c) :
    ∑ q, P (qs p) (qs q) = 1 := by
  simp only [h.ini, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- In the row of the final state, the entries at the initial states are zero. -/
theorem sum_fin {l : List ℕ} {P : Matrix (St c D) (St c D) R} (h : Inv l P) : ∑ q, P fs (qs q) = 0 :=
  Finset.sum_eq_zero fun q _ => by rw [h.fin, if_neg (by simp [fs, qs])]

/-- One more word `pump D j` with a new number `j` keeps the block form of `Inv`. -/
theorem inv_step {l : List ℕ} {P : Matrix (St c D) (St c D) R} (h : Inv l P) {j : Fin D} (hj : (j : ℕ) ∉ l) :
    Inv (l ++ [(j : ℕ)]) (P * (zM j : Matrix (St c D) (St c D) R)) := by
  have entry : ∀ x y, (P * (zM j : Matrix (St c D) (St c D) R)) x y = P x y
      + (2 ^ (D + 1) - 1) • ((if y = gs j then P x (gs j) else 0) + 5 • (if y = fs then P x (gs j) else 0))
      + (2 ^ (D + 1)) • (if y = gs j then ∑ q, P x (qs q) else 0)
      + gain D • (if y = fs then ∑ q, P x (qs q) else 0) := fun x y => by
    unfold zM
    simp only [mul_add, mul_one, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply, mul_n, mul_s, mul_x]
  have f0 : P fs (gs j) = 0 := by rw [h.fin, if_neg (by simp [fs, gs])]
  have q0 : ∀ p, P (qs p) (gs j) = 0 := fun p => by rw [h.gad, if_neg hj]
  refine ⟨fun y => ?_, fun p q => ?_, fun p => ?_, fun p i => ?_⟩
  · rw [entry, f0, sum_fin h, h.fin]
    simp
  · have h1 : (qs q : St c D) ≠ gs j := by simp [qs, gs]
    have h2 : (qs q : St c D) ≠ fs := by simp [qs, fs]
    rw [entry, if_neg h1, if_neg h2, if_neg h1, if_neg h2, h.ini]
    simp
  · have h1 : (fs : St c D) ≠ gs j := by simp [fs, gs]
    rw [entry, if_neg h1, if_neg h1, if_pos rfl, if_pos rfl, q0, sum_ini h, h.top]
    simp only [smul_zero, add_zero, List.length_append, List.length_singleton, nsmul_eq_mul, mul_one]
    push_cast
    ring
  · have h1 : (gs i : St c D) ≠ fs := by simp [fs, gs]
    rw [entry, if_neg h1, if_neg h1, h.gad, q0, sum_ini h]
    by_cases hij : i = j
    · subst hij
      have h2 : (i : ℕ) ∈ l ++ [(i : ℕ)] := by simp
      rw [if_neg hj, if_pos h2, if_pos rfl, if_pos rfl]
      simp
    · have h2 : (gs i : St c D) ≠ gs j := by simpa [gs] using hij
      have h3 : ((i : ℕ) ∈ l ++ [(j : ℕ)]) ↔ (i : ℕ) ∈ l := by
        rw [List.mem_append, List.mem_singleton]
        exact ⟨fun h' => h'.resolve_right fun h'' => hij (Fin.ext h''), Or.inl⟩
      rw [if_neg h2, if_neg h2]
      simp only [smul_zero, add_zero]
      exact if_congr h3.symm rfl rfl

/-- The product of the words `pump D h` over a list of distinct numbers below `D`. -/
theorem inv_pumps (ha : ∀ j : Fin D, M (aS j) = aM j) (hv : ∀ j : Fin D, M (vS j) = vM j) (l : List ℕ)
    (hl : ∀ h ∈ l, h < D) (hn : l.Nodup) : Inv l (wm M (l.flatMap (pump D))) := by
  induction l using List.reverseRecOn with
  | nil => exact inv_one
  | append_singleton l a ih =>
    have ha' : a < D := hl a (by simp)
    have hn' := List.nodup_append.1 hn
    have hal : a ∉ l := fun h => hn'.2.2 a h a (by simp) rfl
    have ih' := ih (fun h hh => hl h (List.mem_append_left _ hh)) hn'.1
    have e : wm M ((l ++ [a]).flatMap (pump D))
        = wm M (l.flatMap (pump D)) * (zM (⟨a, ha'⟩ : Fin D) : Matrix (St c D) (St c D) R) := by
      rw [List.flatMap_append, wm_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ← wm_pump ha hv ⟨a, ha'⟩]
    rw [e]
    exact inv_step ih' (j := ⟨a, ha'⟩) hal

end Rules

end Automaton

namespace Automaton

section Rules

variable {c D : ℕ} {M : ℕ → Matrix (St c D) (St c D) R}

/-- A left matrix that is the right matrix plus some final entries and a rest gives a falling rule. -/
theorem falls_of_x (q0 : Fin c) {L K Z : Matrix (St c D) (St c D) R} (n : ℕ) (hn : 0 < n)
    (h : L = K + (n • xM + Z)) : Falls (qs q0) fs L K := by
  subst h
  refine ⟨fun x y => ?_, ?_⟩
  · rw [Matrix.add_apply]
    exact le_self_add
  · rw [Matrix.add_apply]
    refine lt_add_of_pos_right _ ?_
    rw [Matrix.add_apply, Matrix.smul_apply, x_apply_q, if_pos rfl, nsmul_eq_mul, mul_one]
    exact lt_of_lt_of_le (Nat.cast_pos.2 hn) le_self_add

/-- The entries of the identity on the states that are not states of gadgets. -/
theorem k_apply (x y : St c D) : (kM : Matrix (St c D) (St c D) R) x y
    = if x = y then Sum.elim (fun _ => (1 : R)) (fun _ => 0) x else 0 := by
  unfold kM
  rw [Matrix.diagonal_apply]

/-- The entries of a product with the identity on the states that are not states of gadgets on both sides. -/
theorem k_mul_k (P : Matrix (St c D) (St c D) R) (x y : St c D) : ((kM * P * kM : Matrix (St c D) (St c D) R)) x y
    = Sum.elim (fun _ => (1 : R)) (fun _ => 0) x * P x y * Sum.elim (fun _ => (1 : R)) (fun _ => 0) y := by
  unfold kM
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The product of all words `pump D h` between two letters `k`. -/
theorem k_pumps_k {P : Matrix (St c D) (St c D) R} (h : Inv (List.range D) P) :
    (kM * P * kM : Matrix (St c D) (St c D) R) = kM + (gain D * D) • xM := by
  ext x y
  rw [k_mul_k, Matrix.add_apply, Matrix.smul_apply, k_apply]
  rcases x with (_ | p) | i
  · rcases y with (_ | q) | j
    · rw [h.fin, if_pos rfl, if_pos rfl, x_apply_other fs fs (fun q => by simp [fs, qs])]
      simp
    · rw [h.fin, if_neg (by simp), if_neg (by simp),
        x_apply_other fs _ (fun q => by simp [fs, qs])]
      simp
    · rw [if_neg (by simp), x_apply_other fs _ (fun q => by simp [fs, qs])]
      simp
  · rcases y with (_ | q) | j
    · have e : P (qs p) fs = ((gain D * D : ℕ) : R) := by rw [h.top, List.length_range]
      change Sum.elim _ _ (qs p) * P (qs p) fs * Sum.elim _ _ fs = (if qs p = fs then _ else 0) + _ • xM (qs p) fs
      rw [e, if_neg (by simp [fs, qs]), x_apply_q, if_pos rfl]
      simp
    · change Sum.elim _ _ (qs p) * P (qs p) (qs q) * Sum.elim _ _ (qs q)
        = (if qs p = qs q then Sum.elim _ _ (qs p) else 0) + _ • xM (qs p) (qs q)
      rw [h.ini, x_apply_q, if_neg (show (qs q : St c D) ≠ fs by simp [fs, qs])]
      simp [qs]
    · change Sum.elim _ _ (qs p) * P (qs p) (gs j) * Sum.elim _ _ (gs j)
        = (if qs p = gs j then _ else 0) + _ • xM (qs p) (gs j)
      rw [if_neg (by simp [qs, gs]), x_apply_q, if_neg (show (gs j : St c D) ≠ fs by simp [fs, gs])]
      simp [gs]
  · rw [x_apply_other _ _ (fun q => by simp [qs])]
    rcases y with b | j
    · simp
    · by_cases hij : (Sum.inr i : St c D) = Sum.inr j
      · rw [if_pos hij]
        simp
      · rw [if_neg hij]
        simp

/-- The number of letters `o` in the bound for the words `pumps D` is large enough. -/
theorem gain_lt (D : ℕ) : gain D * D < 3 * budget D := by
  have h1 : D < 2 ^ (D + 1) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right two_pos (Nat.le_succ D))
  have h2 : 2 ^ (D + 3) = 2 ^ (D + 1) * 4 := by rw [show D + 3 = (D + 1) + 2 by omega, pow_add]; norm_num
  unfold gain budget
  rw [h2]
  generalize ht : 2 ^ (D + 1) = t at h1
  have ht1 : 1 ≤ t := by omega
  have h3 : D + 2 + 5 * (t - 1) ≤ 6 * t := by omega
  calc (D + 2 + 5 * (t - 1)) * D ≤ 6 * t * D := Nat.mul_le_mul_right D h3
    _ < 3 * ((D + 1) * (t * 4)) := by
      have h4 : 0 < t * (6 * D + 12) := Nat.mul_pos (by omega) (by omega)
      nlinarith

/-- The word `o k o o` before a matrix. -/
theorem o_k_o_o : (oM : Matrix (St c D) (St c D) R) * kM * oM * oM = kM + 9 • xM := by
  have e1 : (oM : Matrix (St c D) (St c D) R) * kM = kM + 3 • xM := by
    simp only [oM, add_mul, one_mul, smul_mul_assoc, x_k]
  have e2 : (kM + 3 • xM : Matrix (St c D) (St c D) R) * oM = kM + 6 • xM := by
    simp only [oM, add_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, k_x, x_x, smul_zero, add_zero]
    module
  have e3 : (kM + 6 • xM : Matrix (St c D) (St c D) R) * oM = kM + 9 • xM := by
    simp only [oM, add_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, k_x, x_x, smul_zero, add_zero]
    module
  rw [e1, e2, e3]

/-- The rule of the gadget `j` for the word `fence D j`. -/
theorem falls_fence (q0 : Fin c) (h0 : M 0 = oM) (h2 : M 2 = kM) (ha : ∀ j : Fin D, M (aS j) = aM j)
    (hv : ∀ j : Fin D, M (vS j) = vM j) (j : Fin D) :
    Falls (qs q0) fs (wm M (0 :: fence D j)) (wm M (fence D j ++ [vS j, vS j])) := by
  set l := (List.range D).filter (· ≠ (j : ℕ)) with hl
  set P := wm M (l.flatMap (pump D)) with hP
  have hinv : Inv l P := inv_pumps ha hv l (fun h hh => List.mem_range.1 (List.mem_filter.1 hh).1)
    (List.nodup_range.filter _)
  have hjl : (j : ℕ) ∉ l := fun h => by simpa using (List.mem_filter.1 h).2
  set G := wm M (fence D j) with hG
  have eG : G = (kM + 9 • xM) * P := by
    rw [hG, fence, wm_cons, wm_cons, wm_cons, wm_cons, h0, h2, ← o_k_o_o, ← hl, ← hP]
    simp only [mul_assoc]
  have gv : ∀ x y, G x y = ((kM : Matrix (St c D) (St c D) R) * P) x y
      + 9 • ((xM : Matrix (St c D) (St c D) R) * P) x y := fun x y => by
    rw [eG, add_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply]
  have kP : ∀ x y, ((kM : Matrix (St c D) (St c D) R) * P) x y
      = Sum.elim (fun _ => (1 : R)) (fun _ => 0) x * P x y := fun x y => by
    unfold kM
    rw [Matrix.diagonal_mul]
  have Gfs : ∀ y, G fs y = if y = fs then 1 else 0 := fun y => by
    rw [gv, kP, x_mul_other _ _ _ (fun q => by simp [fs, qs]), hinv.fin]
    simp [fs]
  have Gq : ∀ p y, G (qs p) y = P (qs p) y + 9 • P fs y := fun p y => by
    rw [gv, kP, x_mul_q]
    simp [qs]
  have Gg : ∀ i y, G (gs i) y = 0 := fun i y => by
    rw [gv, kP, x_mul_other _ _ _ (fun q => by simp [qs])]
    simp [gs]
  have Gcol : ∀ x, G x (gs j) = 0 := fun x => by
    rcases x with (_ | p) | i
    · exact (Gfs _).trans (if_neg (by simp [fs, gs]))
    · change G (qs p) (gs j) = 0
      rw [Gq, hinv.gad, if_neg hjl, hinv.fin, if_neg (by simp [fs, gs]), smul_zero, add_zero]
    · exact Gg _ _
  have GN : G * nM j = 0 := by
    ext x y
    rw [mul_n, Gcol]
    simp
  have Gini : ∀ x, (∑ q, G x (qs q)) = if h : ∃ p, x = qs p then 1 else 0 := fun x => by
    rcases x with (_ | p) | i
    · rw [dif_neg (by simp [qs])]
      exact Finset.sum_eq_zero fun q _ => (Gfs _).trans (if_neg (by simp [fs, qs]))
    · rw [dif_pos ⟨p, rfl⟩]
      have e : ∀ q, G (qs p) (qs q) = P (qs p) (qs q) := fun q => by
        rw [Gq, hinv.fin, if_neg (by simp [fs, qs]), smul_zero, add_zero]
      exact (Finset.sum_congr rfl fun q _ => e q).trans (sum_ini hinv p)
    · rw [dif_neg (by simp [qs])]
      exact Finset.sum_eq_zero fun q _ => Gg _ _
  have GX : G * xM = xM := by
    ext x y
    rw [mul_x, Gini]
    by_cases hx : ∃ p, x = qs p
    · obtain ⟨p, rfl⟩ := hx
      rw [dif_pos ⟨p, rfl⟩, x_apply_q]
    · rw [dif_neg hx, x_apply_other _ _ (fun q h => hx ⟨q, h⟩), ite_self]
  have XG : xM * G = xM := by
    ext x y
    by_cases hx : ∃ p, x = qs p
    · obtain ⟨p, rfl⟩ := hx
      rw [x_mul_q, Gfs, x_apply_q]
    · rw [x_mul_other _ _ _ (fun q h => hx ⟨q, h⟩), x_apply_other _ _ (fun q h => hx ⟨q, h⟩)]
  have vv : (vM j : Matrix (St c D) (St c D) R) * vM j = 1 + 3 • nM j + 2 • xM := by
    have e := v_pow (R := R) (c := c) j 2
    rw [pow_two] at e
    rw [e]
    norm_num
  have e1 : wm M (0 :: fence D j) = G + 3 • xM := by
    rw [wm_cons, ← hG, h0, oM, add_mul, one_mul, smul_mul_assoc, XG]
  have e2 : wm M (fence D j ++ [vS j, vS j]) = G + 2 • xM := by
    rw [wm_append, ← hG, wm_cons, wm_cons, wm_nil, mul_one, hv, vv]
    simp only [mul_add, mul_one, mul_smul_comm, GN, GX, smul_zero, add_zero]
  refine falls_of_x q0 1 one_pos (Z := 0) ?_
  rw [e1, e2, one_smul, add_zero, add_assoc, ← succ_nsmul]

/-- The rules of `stS D` fall for all automata of the common form. -/
theorem falls_stS (q0 : Fin c) (h0 : M 0 = oM) (h1 : M 1 = gM) (h2 : M 2 = kM) (ha : ∀ j : Fin D, M (aS j) = aM j)
    (hv : ∀ j : Fin D, M (vS j) = vM j) : ∀ ρ ∈ stS D, Falls (qs q0) fs (wm M ρ.1) (wm M ρ.2) := by
  intro ρ hρ
  have oo : (oM : Matrix (St c D) (St c D) R) * oM = 1 + 6 • xM := by
    have e := o_pow (R := R) (c := c) (D := D) 2
    rwa [pow_two] at e
  rcases List.mem_cons.1 hρ with rfl | hρ
  · refine falls_of_x q0 3 (by norm_num) (Z := 0) ?_
    rw [wm_cons, wm_nil, mul_one, h0, oM, add_zero]
  rcases List.mem_cons.1 hρ with rfl | hρ
  · refine falls_of_x q0 3 (by norm_num) (Z := 0) ?_
    have e1 : (oM : Matrix (St c D) (St c D) R) * gM = gM + 9 • xM := by
      simp only [oM, gM, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, x_f]
      module
    have e2 : (gM : Matrix (St c D) (St c D) R) * (oM * oM) = gM + 6 • xM := by
      rw [oo]
      simp only [gM, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, f_x, smul_zero, add_zero]
    simp only [wm_cons, wm_nil, mul_one, h0, h1]
    rw [e1, e2, add_zero]
    module
  rcases List.mem_cons.1 hρ with rfl | hρ
  · refine falls_of_x q0 3 (by norm_num) (Z := 0) ?_
    have e1 : (oM : Matrix (St c D) (St c D) R) * (oM * kM) = kM + 6 • xM := by
      rw [← mul_assoc, oo]
      simp only [add_mul, one_mul, smul_mul_assoc, x_k]
    have e2 : (kM : Matrix (St c D) (St c D) R) * oM = kM + 3 • xM := by
      simp only [oM, mul_add, mul_one, mul_smul_comm, k_x]
    simp only [wm_cons, wm_nil, mul_one, h0, h2]
    rw [e1, e2, add_zero]
    module
  rcases List.mem_cons.1 hρ with rfl | hρ
  · have hb := gain_lt D
    refine falls_of_x q0 (3 * budget D - gain D * D) (by omega) (Z := 0) ?_
    have e1 : wm M (2 :: List.replicate (budget D) 0) = kM + (3 * budget D) • xM := by
      rw [wm_cons, wm_replicate, h0, h2, o_pow]
      simp only [mul_add, mul_one, mul_smul_comm, k_x]
    have e2 : wm M (2 :: (pumps D ++ [2])) = kM + (gain D * D) • xM := by
      rw [wm_cons, wm_append, wm_cons, wm_nil, mul_one, h2, ← mul_assoc, pumps]
      exact k_pumps_k (inv_pumps ha hv _ (fun _ h => List.mem_range.1 h) List.nodup_range)
    change wm M (2 :: List.replicate (budget D) 0) = wm M (2 :: (pumps D ++ [2])) + _
    rw [e1, e2, add_zero, add_assoc, ← add_smul]
    congr 2
    omega
  · obtain ⟨j, hj, h⟩ := List.mem_flatMap.1 hρ
    obtain ⟨j, rfl⟩ : ∃ j' : Fin D, (j' : ℕ) = j := ⟨⟨j, List.mem_range.1 hj⟩, rfl⟩
    unfold gadS at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · refine falls_of_x q0 1 one_pos (Z := sM j) ?_
      rw [wm_cons, wm_nil, mul_one, ha, aM, one_smul]
      abel
    · refine falls_of_x q0 1 one_pos (Z := nM j) ?_
      rw [wm_cons, wm_nil, mul_one, hv, vM, one_smul]
      abel
    · refine falls_of_x q0 1 one_pos (Z := 0) ?_
      have e1 : (aM j : Matrix (St c D) (St c D) R) * vM j = 1 + nM j + 2 • sM j + 7 • xM := by
        have e := a_v_pow (R := R) (c := c) j 1
        rw [pow_one] at e
        rw [e]
        norm_num
      have e2 : (aM j : Matrix (St c D) (St c D) R) * aM j = 1 + 2 • sM j + 2 • xM := by
        simp only [aM, add_mul, mul_add, one_mul, mul_one, s_s, s_x, x_s, x_x, add_zero]
        module
      have e3 : (vM j : Matrix (St c D) (St c D) R) * (1 + 2 • sM j + 2 • xM) = 1 + nM j + 2 • sM j + 3 • xM := by
        simp only [vM, add_mul, mul_add, one_mul, mul_one, mul_smul_comm, n_s, n_x, x_s, x_x, add_zero]
        module
      have e4 : (oM : Matrix (St c D) (St c D) R) * (1 + nM j + 2 • sM j + 3 • xM)
          = 1 + nM j + 2 • sM j + 6 • xM := by
        simp only [oM, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, x_n, x_s, x_x, smul_zero,
          add_zero]
        module
      simp only [wm_cons, wm_nil, mul_one, ha, hv, h0]
      rw [e1, e2, e3, e4, add_zero]
      module
    · exact falls_fence q0 h0 h2 ha hv j

end Rules

end Automaton

namespace Automaton

/-! ## The letters of the two automata -/

section Letters

variable {c D : ℕ}

/-- The matrices of all letters, for given matrices `B` and `E` of the letters `b` and `e`, `Mx x` of the letter `m_x`
and `Uw w` of the letter `u_w`. -/
def letters (B E : Matrix (St c D) (St c D) R) (Mx : ℕ → Matrix (St c D) (St c D) R)
    (Uw : List ℕ → Matrix (St c D) (St c D) R) (y : ℕ) : Matrix (St c D) (St c D) R :=
  if y = 0 then oM else if y = 1 then gM else if y = 2 then kM else if y = 3 then B else if y = 4 then E
  else if h : (y - 5) / 2 < D then if (y - 5) % 2 = 0 then aM ⟨(y - 5) / 2, h⟩ else vM ⟨(y - 5) / 2, h⟩
  else if (y - 5) % 2 = 0 then Mx ((y - 5 - 2 * D) / 2)
  else Uw ((Encodable.decode (α := List ℕ) ((y - 6 - 2 * D) / 2)).getD [])

variable {B E : Matrix (St c D) (St c D) R} {Mx : ℕ → Matrix (St c D) (St c D) R}
  {Uw : List ℕ → Matrix (St c D) (St c D) R}

/-- The letter `o`. -/
theorem letters_o : letters B E Mx Uw 0 = oM := rfl

/-- The letter `g`. -/
theorem letters_g : letters B E Mx Uw 1 = gM := rfl

/-- The letter `k`. -/
theorem letters_k : letters B E Mx Uw 2 = kM := rfl

/-- The letter `b`. -/
theorem letters_b : letters B E Mx Uw 3 = B := rfl

/-- The letter `e`. -/
theorem letters_e : letters B E Mx Uw 4 = E := rfl

/-- The letter `a_j` of a gadget `j < D`. -/
theorem letters_a (j : Fin D) : letters B E Mx Uw (aS j) = aM j := by
  have e : (aS j - 5) / 2 = (j : ℕ) := by unfold aS; omega
  unfold letters
  rw [if_neg (by unfold aS; omega), if_neg (by unfold aS; omega), if_neg (by unfold aS; omega),
    if_neg (by unfold aS; omega), if_neg (by unfold aS; omega), dif_pos (show (aS j - 5) / 2 < D by omega),
    if_pos (by unfold aS; omega)]
  exact congrArg aM (Fin.ext e)

/-- The letter `v_j` of a gadget `j < D`. -/
theorem letters_v (j : Fin D) : letters B E Mx Uw (vS j) = vM j := by
  have e : (vS j - 5) / 2 = (j : ℕ) := by unfold vS; omega
  unfold letters
  rw [if_neg (by unfold vS; omega), if_neg (by unfold vS; omega), if_neg (by unfold vS; omega),
    if_neg (by unfold vS; omega), if_neg (by unfold vS; omega), dif_pos (show (vS j - 5) / 2 < D by omega),
    if_neg (by unfold vS; omega)]
  exact congrArg vM (Fin.ext e)

/-- The letter `m_x` of an unknown. -/
theorem letters_m (x : ℕ) : letters B E Mx Uw (mL D x) = Mx x := by
  unfold letters
  rw [if_neg (by unfold mL; omega), if_neg (by unfold mL; omega), if_neg (by unfold mL; omega),
    if_neg (by unfold mL; omega), if_neg (by unfold mL; omega),
    dif_neg (show ¬ (mL D x - 5) / 2 < D by unfold mL; omega),
    if_pos (show (mL D x - 5) % 2 = 0 by unfold mL; omega)]
  exact congrArg Mx (by unfold mL; omega)

/-- The letter `u_w` of a word of unknowns. -/
theorem letters_u (w : List ℕ) : letters B E Mx Uw (uL D w) = Uw w := by
  have e : (uL D w - 6 - 2 * D) / 2 = Encodable.encode w := by unfold uL; omega
  unfold letters
  rw [if_neg (by unfold uL; omega), if_neg (by unfold uL; omega), if_neg (by unfold uL; omega),
    if_neg (by unfold uL; omega), if_neg (by unfold uL; omega),
    dif_neg (show ¬ (uL D w - 5) / 2 < D by unfold uL; omega),
    if_neg (show ¬ (uL D w - 5) % 2 = 0 by unfold uL; omega), e, Encodable.encodek]
  rfl

/-- Each letter has a loop at the initial state and at the final state if the four free matrices have one. -/
theorem letters_loop (z : Option (Fin c)) (hB : 1 ≤ B (.inl z) (.inl z)) (hE : 1 ≤ E (.inl z) (.inl z))
    (hM : ∀ x, 1 ≤ Mx x (.inl z) (.inl z)) (hU : ∀ w, 1 ≤ Uw w (.inl z) (.inl z)) (y : ℕ) :
    1 ≤ letters B E Mx Uw y (.inl z) (.inl z) := by
  have one : ∀ N : Matrix (St c D) (St c D) R, 1 ≤ (1 + N) (.inl z) (.inl z) := fun N => by
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    exact le_self_add
  unfold letters
  split_ifs
  · exact one _
  · exact one _
  · rw [k_apply, if_pos rfl, Sum.elim_inl]
  · exact hB
  · exact hE
  · rw [aM, add_assoc]
    exact one _
  · rw [vM, add_assoc]
    exact one _
  · exact hM _
  · exact hU _

/-! ## The action of the letters on row vectors -/

/-- A scalar factor of a matrix passes to the row vector product. -/
theorem vec_smul {S : Type*} [Monoid S] [DistribMulAction S R] [SMulCommClass S R R] (r : St c D → R) (b : S)
    (N : Matrix (St c D) (St c D) R) : r ᵥ* (b • N) = b • (r ᵥ* N) := by
  funext y
  change ∑ x, r x * (b • N x y) = b • ∑ x, r x * N x y
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_smul_comm _ _ _

/-- A row vector times a matrix unit moves one weight to the column of the unit. -/
theorem vec_un (r : St c D → R) (a b : St c D) :
    r ᵥ* (un a b : Matrix (St c D) (St c D) R) = r a • (Pi.single b 1 : St c D → R) := by
  funext y
  change ∑ x, r x * (un a b : Matrix (St c D) (St c D) R) x y = r a * (Pi.single b (1 : R) : St c D → R) y
  rw [Finset.sum_eq_single a]
  · rw [un_apply, Pi.single_apply]
    exact congrArg (r a * ·) (if_congr (by simp [eq_comm]) rfl rfl)
  · intro x _ hx
    rw [un_apply, if_neg (fun h => hx h.1.symm), mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A row vector times the final entries collects the initial weights at the final state. -/
theorem vec_xM (r : St c D → R) :
    r ᵥ* (xM : Matrix (St c D) (St c D) R) = (∑ q, r (qs q)) • (Pi.single fs 1 : St c D → R) := by
  have h : ∀ s : Finset (Fin c), r ᵥ* (∑ q ∈ s, (un (qs q) fs : Matrix (St c D) (St c D) R))
      = (∑ q ∈ s, r (qs q)) • (Pi.single fs 1 : St c D → R) := fun s => by
    induction s using Finset.induction with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, Matrix.vecMul_zero, zero_smul]
    | insert q s hq ih => rw [Finset.sum_insert hq, Finset.sum_insert hq, Matrix.vecMul_add, ih, vec_un, add_smul]
  exact h Finset.univ

/-- The letter `o` adds three times the initial weights at the final state. -/
theorem vec_oM (r : St c D → R) :
    r ᵥ* (oM : Matrix (St c D) (St c D) R) = r + (3 * ∑ q, r (qs q)) • (Pi.single fs 1 : St c D → R) := by
  rw [oM, Matrix.vecMul_add, Matrix.vecMul_one, vec_smul, vec_xM]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

/-- The letter `g` multiplies the weight at the final state by three. -/
theorem vec_gM (r : St c D → R) :
    r ᵥ* (gM : Matrix (St c D) (St c D) R) = r + (2 * r fs) • (Pi.single fs 1 : St c D → R) := by
  rw [gM, fM, Matrix.vecMul_add, Matrix.vecMul_one, vec_smul, vec_un]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]

/-- The letter `k` fixes each row vector with zero weights at the states of the gadgets. -/
theorem vec_kM (r : St c D → R) (h : ∀ j, r (gs j) = 0) : r ᵥ* (kM : Matrix (St c D) (St c D) R) = r := by
  funext y
  unfold kM
  rw [Matrix.vecMul_diagonal]
  rcases y with a | j
  · rw [Sum.elim_inl, mul_one]
  · rw [Sum.elim_inr, mul_zero, h j]

/-- The row vector of the state of a gadget is fixed by `o`. -/
theorem gad_oM (j : Fin D) : (Pi.single (gs j) 1 : St c D → R) ᵥ* (oM : Matrix (St c D) (St c D) R)
    = Pi.single (gs j) 1 := by
  rw [vec_oM]
  have h : ∑ q : Fin c, (Pi.single (gs j) 1 : St c D → R) (qs q) = 0 :=
    Finset.sum_eq_zero fun q _ => Pi.single_eq_of_ne (by simp [qs, gs]) _
  rw [h, mul_zero, zero_smul, add_zero]

end Letters

/-! ## The automaton for a solution -/

section Solution

variable {D : ℕ}

/-- The row vector with the weight `s` at the initial state and `t` at the final state. -/
def rv (s t : R) : St 1 D → R := s • (Pi.single (qs 0) 1 : St 1 D → R) + t • (Pi.single fs 1 : St 1 D → R)

/-- The weight of `rv s t` at the initial state. -/
theorem rv_q (s t : R) : (rv s t : St 1 D → R) (qs 0) = s := by
  simp [rv, qs, fs]

/-- The weight of `rv s t` at the final state. -/
theorem rv_f (s t : R) : (rv s t : St 1 D → R) fs = t := by
  simp [rv, qs, fs]

/-- The weight of `rv s t` at the state of a gadget. -/
theorem rv_g (s t : R) (j : Fin D) : (rv s t : St 1 D → R) (gs j) = 0 := by
  simp [rv, qs, fs, gs]

/-- The row vector `rv s t` is monotone in both weights. -/
theorem rv_mono {s s' t t' : R} (hs : s ≤ s') (ht : t ≤ t') (y : St 1 D) :
    (rv s t : St 1 D → R) y ≤ (rv s' t' : St 1 D → R) y := by
  rcases y with (_ | q) | j
  · change (rv s t : St 1 D → R) fs ≤ (rv s' t' : St 1 D → R) fs
    rw [rv_f, rv_f]
    exact ht
  · obtain rfl : q = 0 := Subsingleton.elim _ _
    change (rv s t : St 1 D → R) (qs 0) ≤ (rv s' t' : St 1 D → R) (qs 0)
    rw [rv_q, rv_q]
    exact hs
  · change (rv s t : St 1 D → R) (gs j) ≤ (rv s' t' : St 1 D → R) (gs j)
    rw [rv_g, rv_g]

/-- The unit row vector of the initial state. -/
theorem single_q : (Pi.single (qs 0) 1 : St 1 D → R) = rv 1 0 := by
  rw [rv, one_smul, zero_smul, add_zero]

/-- The unit row vector of the final state. -/
theorem single_f : (Pi.single fs 1 : St 1 D → R) = rv 0 1 := by
  rw [rv, one_smul, zero_smul, zero_add]

/-- The matrix of the letter `b`. -/
def bS : Matrix (St 1 D) (St 1 D) R := un (qs 0) (qs 0) + un fs (qs 0) + 3 • un fs fs

/-- The matrix of the letter `e`, with the initial state `some q`. -/
def eM {c : ℕ} (q : Fin c) : Matrix (St c D) (St c D) R := un (qs q) (qs q) + un fs fs

/-- The matrix of the letter `m_x`. -/
def mS (m : ℕ → R) (x : ℕ) : Matrix (St 1 D) (St 1 D) R := un (qs 0) (qs 0) + (1 + m x) • un fs fs

/-- The matrix of the letter `u_w`. -/
def uS (m : ℕ → R) (w : List ℕ) : Matrix (St 1 D) (St 1 D) R :=
  un (qs 0) (qs 0) + un fs fs + (3 * (w.map m).prod) • un (qs 0) fs

/-- The matrices of the automaton for a solution. -/
def solM (m : ℕ → R) : ℕ → Matrix (St 1 D) (St 1 D) R := letters bS (eM 0) (mS m) (uS m)

variable {m : ℕ → R}

/-- The letter `o` adds `3 s` at the final state. -/
theorem sol_o (s t : R) : (rv s t : St 1 D → R) ᵥ* solM m 0 = rv s (t + 3 * s) := by
  rw [show (solM m 0 : Matrix (St 1 D) (St 1 D) R) = oM from rfl, vec_oM, Fin.sum_univ_one, rv_q]
  unfold rv
  rw [add_smul, add_assoc]

/-- The letter `g` multiplies the final weight by three. -/
theorem sol_g (s t : R) : (rv s t : St 1 D → R) ᵥ* solM m 1 = rv s (3 * t) := by
  rw [show (solM m 1 : Matrix (St 1 D) (St 1 D) R) = gM from rfl, vec_gM, rv_f]
  funext y
  simp only [rv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The letter `k` fixes the row vector. -/
theorem sol_k (s t : R) : (rv s t : St 1 D → R) ᵥ* solM m 2 = rv s t := by
  rw [show (solM m 2 : Matrix (St 1 D) (St 1 D) R) = kM from rfl, vec_kM _ (fun j => rv_g s t j)]

/-- The letter `b` adds the final weight to the initial one and multiplies the final weight by three. -/
theorem sol_b (s t : R) : (rv s t : St 1 D → R) ᵥ* solM m 3 = rv (s + t) (3 * t) := by
  rw [show (solM m 3 : Matrix (St 1 D) (St 1 D) R) = bS from rfl, bS, Matrix.vecMul_add, Matrix.vecMul_add,
    vec_smul, vec_un, vec_un, vec_un, rv_q, rv_f]
  funext y
  simp only [rv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The letter `e` fixes the row vector. -/
theorem sol_e (s t : R) : (rv s t : St 1 D → R) ᵥ* solM m 4 = rv s t := by
  rw [show (solM m 4 : Matrix (St 1 D) (St 1 D) R) = eM 0 from rfl, eM, Matrix.vecMul_add, vec_un, vec_un, rv_q,
    rv_f]
  rfl

/-- The letter `m_x` multiplies the final weight by `1 + m x`. -/
theorem sol_m (s t : R) (x : ℕ) : (rv s t : St 1 D → R) ᵥ* solM m (mL D x) = rv s ((1 + m x) * t) := by
  rw [solM, letters_m, mS, Matrix.vecMul_add, vec_smul, vec_un, vec_un, rv_q, rv_f, smul_smul]
  rfl

/-- The letter `u_w` adds three times the value of `w` times the initial weight at the final state. -/
theorem sol_u (s t : R) (w : List ℕ) :
    (rv s t : St 1 D → R) ᵥ* solM m (uL D w) = rv s (t + s * (3 * (w.map m).prod)) := by
  rw [solM, letters_u, uS, Matrix.vecMul_add, Matrix.vecMul_add, vec_smul, vec_un, vec_un, vec_un, rv_q,
    rv_f]
  funext y
  simp only [rv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The row of the state of a gadget is zero after the letter `b`. -/
theorem sol_gad_b (j : Fin D) : (Pi.single (gs j) 1 : St 1 D → R) ᵥ* solM m 3 = 0 := by
  have h1 : (Pi.single (gs j) 1 : St 1 D → R) (qs 0) = 0 := Pi.single_eq_of_ne (by simp [qs, gs]) _
  have h2 : (Pi.single (gs j) 1 : St 1 D → R) fs = 0 := Pi.single_eq_of_ne (by simp [fs, gs]) _
  rw [show (solM m 3 : Matrix (St 1 D) (St 1 D) R) = bS from rfl, bS, Matrix.vecMul_add, Matrix.vecMul_add,
    vec_smul, vec_un, vec_un, vec_un, h1, h2]
  simp only [zero_smul, smul_zero, add_zero]

/-- The row of the state of a gadget is zero after the letter `m_x`. -/
theorem sol_gad_m (j : Fin D) (x : ℕ) : (Pi.single (gs j) 1 : St 1 D → R) ᵥ* solM m (mL D x) = 0 := by
  have h1 : (Pi.single (gs j) 1 : St 1 D → R) (qs 0) = 0 := Pi.single_eq_of_ne (by simp [qs, gs]) _
  have h2 : (Pi.single (gs j) 1 : St 1 D → R) fs = 0 := Pi.single_eq_of_ne (by simp [fs, gs]) _
  rw [solM, letters_m, mS, Matrix.vecMul_add, vec_smul, vec_un, vec_un, h1, h2]
  simp only [zero_smul, smul_zero, add_zero]

/-- The states other than the states of gadgets carry loops. -/
theorem sol_loop_q (y : ℕ) : 1 ≤ (solM m y : Matrix (St 1 D) (St 1 D) R) (qs 0) (qs 0) := by
  have h : (fs : St 1 D) ≠ qs 0 := by simp [fs, qs]
  have e : (un (qs 0) (qs 0) : Matrix (St 1 D) (St 1 D) R) (qs 0) (qs 0) = 1 := by rw [un_apply, if_pos ⟨rfl, rfl⟩]
  refine letters_loop (some 0) ?_ ?_ (fun x => ?_) (fun w => ?_) y
  · unfold bS
    rw [Matrix.add_apply, Matrix.add_apply, e]
    exact le_trans le_self_add le_self_add
  · unfold eM
    rw [Matrix.add_apply, e]
    exact le_self_add
  · unfold mS
    rw [Matrix.add_apply, e]
    exact le_self_add
  · unfold uS
    rw [Matrix.add_apply, Matrix.add_apply, e]
    exact le_trans le_self_add le_self_add

/-- The final state carries a loop for each letter. -/
theorem sol_loop_f (y : ℕ) : 1 ≤ (solM m y : Matrix (St 1 D) (St 1 D) R) fs fs := by
  have e : (un fs fs : Matrix (St 1 D) (St 1 D) R) fs fs = 1 := by rw [un_apply, if_pos ⟨rfl, rfl⟩]
  refine letters_loop none ?_ ?_ (fun x => ?_) (fun w => ?_) y
  · unfold bS
    rw [Matrix.add_apply, Matrix.smul_apply, e]
    refine le_trans ?_ le_add_self
    rw [nsmul_eq_mul, mul_one, Nat.cast_ofNat]
    exact le_of_lt (lt_trans one_lt_two (by norm_num))
  · unfold eM
    rw [Matrix.add_apply, e]
    exact le_add_self
  · unfold mS
    rw [Matrix.add_apply, Matrix.smul_apply, e, smul_eq_mul, mul_one]
    exact le_trans le_self_add le_add_self
  · unfold uS
    rw [Matrix.add_apply, Matrix.add_apply, e]
    exact le_trans le_add_self le_self_add

/-! ### The rules of the pairs -/

/-- The letters `y` and `k` for all letters `y` of a list. -/
def tl (ys : List ℕ) : List ℕ := ys.flatMap fun y => [y, 2]

/-- The empty list. -/
theorem tl_nil : tl [] = [] := rfl

/-- The list with a first letter. -/
theorem tl_cons (y : ℕ) (ys : List ℕ) : tl (y :: ys) = y :: 2 :: tl ys := rfl

/-- The word `br ys` is the word `b k e k` followed by `tl ys`. -/
theorem br_eq_tl (ys : List ℕ) : br ys = 3 :: 2 :: 4 :: 2 :: tl ys := rfl

/-- The letters `k e k` after `b` fix the row vector of the final state. -/
theorem sol_br (ys : List ℕ) : (rv 1 3 : St 1 D → R) ᵥ* wm (solM m) (2 :: 4 :: 2 :: tl ys)
    = (rv 1 3 : St 1 D → R) ᵥ* wm (solM m) (tl ys) := by
  simp only [vec_wm_cons, sol_k, sol_e]

/-- The letters of the monomials add their values to the weight at the final state. -/
theorem sol_side (P : List (List ℕ)) (t : R) : (rv 1 t : St 1 D → R) ᵥ* wm (solM m) (tl (P.map (uL D)))
    = rv 1 (t + 3 * value m P) := by
  induction P generalizing t with
  | nil => simp [tl, vec_wm_nil, value]
  | cons w P ih =>
    rw [List.map_cons, tl_cons, vec_wm_cons, vec_wm_cons, sol_u, sol_k, ih]
    refine congrArg (rv 1) ?_
    have e : value m (w :: P) = (w.map m).prod + value m P := by
      unfold value
      rw [List.map_cons, List.sum_cons]
    rw [e]
    ring

/-- A rule `o A -> B` for two words `A` and `B` that start with `b` and give equal rows at the final state. -/
theorem falls_o {c : ℕ} (q0 : Fin c) {M : ℕ → Matrix (St c D) (St c D) R} (h0 : M 0 = oM) (A B : List ℕ)
    (hf : ∀ y, wm M B fs y = wm M A fs y)
    (hq : ∀ q y, wm M B (qs q) y ≤ wm M A (qs q) y + 3 • wm M A fs y)
    (hg : ∀ (j : Fin D) y, wm M B (gs j) y ≤ wm M A (gs j) y)
    (hs : wm M B (qs q0) fs < wm M A (qs q0) fs + 3 • wm M A fs fs) :
    Falls (qs q0) fs (wm M (0 :: A)) (wm M B) := by
  have e : ∀ x y, wm M (0 :: A) x y = wm M A x y + 3 • ((xM : Matrix (St c D) (St c D) R) * wm M A) x y :=
    fun x y => by rw [wm_cons, h0, oM, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply]
  have other : ∀ x y, (∀ q, x ≠ qs q) → wm M (0 :: A) x y = wm M A x y := fun x y hx => by
    rw [e, x_mul_other _ _ _ hx, smul_zero, add_zero]
  have init : ∀ q y, wm M (0 :: A) (qs q) y = wm M A (qs q) y + 3 • wm M A fs y := fun q y => by
    rw [e, x_mul_q]
  refine ⟨fun x y => ?_, ?_⟩
  · rcases x with (_ | q) | j
    · rw [other _ _ (fun q => by simp [qs])]
      exact le_of_eq (hf y)
    · rw [init]
      exact hq q y
    · rw [other _ _ (fun q => by simp [qs])]
      exact hg j y
  · rw [init]
    exact hs

/-- The pairs of words for the automaton for a solution. -/
theorem sol_pair (A B : List ℕ)
    (h : (rv 1 3 : St 1 D → R) ᵥ* wm (solM m) B = (rv 1 3 : St 1 D → R) ᵥ* wm (solM m) A) :
    Falls (qs 0) fs (wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) (0 :: 3 :: A)) (wm (solM m) (3 :: B)) := by
  have rowf : ∀ W y, wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) (3 :: W) fs y
      = ((rv 1 3 : St 1 D → R) ᵥ* wm (solM m) W) y := fun W y => by
    rw [← row_eq (wm (solM m) (3 :: W)) fs, vec_wm_cons, single_f, sol_b, zero_add, mul_one]
  have rowi : ∀ W y, wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) (3 :: W) (qs 0) y
      = ((rv 1 0 : St 1 D → R) ᵥ* wm (solM m) W) y := fun W y => by
    rw [← row_eq (wm (solM m) (3 :: W)) (qs 0), vec_wm_cons, single_q, sol_b, add_zero, mul_zero]
  have rowg : ∀ W (j : Fin D) y, wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) (3 :: W) (gs j) y = 0 :=
    fun W j y => by
    rw [← row_eq (wm (solM m) (3 :: W)) (gs j), vec_wm_cons, sol_gad_b, Matrix.zero_vecMul, Pi.zero_apply]
  have split : ∀ W y, wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) (3 :: W) fs y
      = wm (solM m) (3 :: W) (qs 0) y + 3 • wm (solM m) W fs y := fun W y => by
    have e : (rv 1 3 : St 1 D → R) = rv 1 0 + (3 : ℕ) • (Pi.single fs 1 : St 1 D → R) := by
      rw [rv, rv, zero_smul, add_zero, ← Nat.cast_smul_eq_nsmul R, Nat.cast_ofNat]
    rw [rowf, rowi, e, Matrix.add_vecMul, Matrix.vecMul_smul, row_eq, Pi.add_apply, Pi.smul_apply]
  have eq : ∀ y, wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) (3 :: B) fs y = wm (solM m) (3 :: A) fs y :=
    fun y => by rw [rowf, rowf, h]
  have le : ∀ y, wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) (3 :: B) (qs 0) y ≤ wm (solM m) (3 :: B) fs y :=
    fun y => by
    rw [split B y]
    exact le_self_add
  refine falls_o 0 rfl (3 :: A) (3 :: B) eq (fun q y => ?_) (fun j y => ?_) ?_
  · obtain rfl : q = 0 := Subsingleton.elim _ _
    refine (le y).trans ?_
    rw [eq, succ_nsmul (wm (solM m) (3 :: A) fs y) 2]
    exact le_trans le_add_self le_add_self
  · rw [rowg, rowg]
  · have pos : 1 ≤ wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) B fs fs := wm_loop (fun a => sol_loop_f a) B
    have h3 : 0 < (3 : ℕ) • wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) B fs fs := by
      rw [nsmul_eq_mul, Nat.cast_ofNat]
      exact mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one pos)
    have h1 : wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) (3 :: B) (qs 0) fs
        < wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) (3 :: A) fs fs := by
      rw [← eq, split B fs]
      exact lt_add_of_pos_right _ h3
    refine lt_of_lt_of_le h1 (le_trans ?_ le_add_self)
    rw [succ_nsmul (wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) (3 :: A) fs fs) 2]
    exact le_add_self

/-- The words of each pair give equal rows at the final state, for a solution of the equation. -/
theorem sol_pairs {p : List (List ℕ) × List (List ℕ)} (h : value m p.1 = value m p.2) {r : List ℕ × List ℕ}
    (hr : r ∈ pairsS D p) : ∃ A B, r = (3 :: A, 3 :: B) ∧
      (rv 1 3 : St 1 D → R) ᵥ* wm (solM m) A = (rv 1 3 : St 1 D → R) ᵥ* wm (solM m) B := by
  have brs : ∀ ys zs : List ℕ, (rv 1 3 : St 1 D → R) ᵥ* wm (solM m) (tl ys)
      = (rv 1 3 : St 1 D → R) ᵥ* wm (solM m) (tl zs) → ∃ A B, (br ys, br zs) = (3 :: A, 3 :: B) ∧
        (rv 1 3 : St 1 D → R) ᵥ* wm (solM m) A = (rv 1 3 : St 1 D → R) ᵥ* wm (solM m) B := fun ys zs e =>
    ⟨2 :: 4 :: 2 :: tl ys, 2 :: 4 :: 2 :: tl zs, rfl, by rw [sol_br, sol_br, e]⟩
  have o1 : ∀ s t : R, (rv s t : St 1 D → R) ᵥ* solM m 0 = rv s (t + 3 * s) := sol_o
  rcases pairs_cases hr with rfl | rfl | rfl | ⟨w, _, rfl⟩ | ⟨x, w, _, rfl | rfl⟩
  · refine ⟨[2, 1, 2], [2, 0, 2, 0, 2], rfl, ?_⟩
    simp only [vec_wm_cons, vec_wm_nil, sol_o, sol_g, sol_k]
    exact congrArg (rv 1) (by ring)
  · refine brs _ _ ?_
    simp only [tl_cons, tl_nil, vec_wm_cons, vec_wm_nil, sol_o, sol_k, sol_u, List.map_nil, List.prod_nil]
    exact congrArg (rv 1) (by ring)
  · refine brs _ _ ?_
    rw [sol_side, sol_side, h]
  · refine brs _ _ ?_
    simp only [tl_cons, tl_nil, vec_wm_cons, vec_wm_nil, sol_o, sol_k, sol_u]
    exact congrArg (rv 1) (by ring)
  · refine brs _ _ ?_
    simp only [tl_cons, tl_nil, vec_wm_cons, vec_wm_nil, sol_k, sol_u, sol_m, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    exact congrArg (rv 1) (by ring)
  · refine brs _ _ ?_
    simp only [tl_cons, tl_nil, vec_wm_cons, vec_wm_nil, sol_k, sol_u, sol_m, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    exact congrArg (rv 1) (by ring)

/-! ### The rule of an unknown -/

/-- The rule `o o m_x k -> m_x k o`: the rows of the initial state differ by `6 (1 + m x)` against `3` at the final
state, and the other rows are equal or zero. -/
theorem sol_shift (x : ℕ) : Falls (qs 0) fs (wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) [0, 0, mL D x, 2])
    (wm (solM m) [mL D x, 2, 0]) := by
  have iL : (rv 1 0 : St 1 D → R) ᵥ* wm (solM m) [0, 0, mL D x, 2] = rv 1 (6 * (1 + m x)) := by
    simp only [vec_wm_cons, vec_wm_nil, sol_o, sol_k, sol_m]
    exact congrArg (rv 1) (by ring)
  have iR : (rv 1 0 : St 1 D → R) ᵥ* wm (solM m) [mL D x, 2, 0] = rv 1 3 := by
    simp only [vec_wm_cons, vec_wm_nil, sol_o, sol_k, sol_m]
    exact congrArg (rv 1) (by ring)
  have fL : (rv 0 1 : St 1 D → R) ᵥ* wm (solM m) [0, 0, mL D x, 2] = rv 0 (1 + m x) := by
    simp only [vec_wm_cons, vec_wm_nil, sol_o, sol_k, sol_m]
    exact congrArg (rv 0) (by ring)
  have fR : (rv 0 1 : St 1 D → R) ᵥ* wm (solM m) [mL D x, 2, 0] = rv 0 (1 + m x) := by
    simp only [vec_wm_cons, vec_wm_nil, sol_o, sol_k, sol_m]
    exact congrArg (rv 0) (by ring)
  have lt : (3 : R) < 6 * (1 + m x) :=
    lt_of_lt_of_le (by norm_num : (3 : R) < 6) (le_mul_of_one_le_right' le_self_add)
  refine falls_of_rows (fun z y => ?_) ?_
  · rcases z with (_ | q) | j
    · change (((Pi.single fs 1 : St 1 D → R) ᵥ* wm (solM m) [mL D x, 2, 0]) y
        ≤ ((Pi.single fs 1 : St 1 D → R) ᵥ* wm (solM m) [0, 0, mL D x, 2]) y)
      rw [single_f, fL, fR]
    · obtain rfl : q = 0 := Subsingleton.elim _ _
      change (((Pi.single (qs 0) 1 : St 1 D → R) ᵥ* wm (solM m) [mL D x, 2, 0]) y
        ≤ ((Pi.single (qs 0) 1 : St 1 D → R) ᵥ* wm (solM m) [0, 0, mL D x, 2]) y)
      rw [single_q, iL, iR]
      exact rv_mono le_rfl lt.le y
    · change (((Pi.single (gs j) 1 : St 1 D → R) ᵥ* wm (solM m) [mL D x, 2, 0]) y
        ≤ ((Pi.single (gs j) 1 : St 1 D → R) ᵥ* wm (solM m) [0, 0, mL D x, 2]) y)
      have e : (Pi.single (gs j) 1 : St 1 D → R) ᵥ* wm (solM m) [mL D x, 2, 0] = 0 := by
        rw [vec_wm_cons, sol_gad_m, Matrix.zero_vecMul]
      rw [e]
      exact zero_le _
  · rw [single_q, iL, iR, rv_f, rv_f]
    exact lt

end Solution

end Automaton

namespace Automaton

/-! ## The rule `o k k -> k` and numbered states -/

section Numbered

variable {c D : ℕ} {M : ℕ → Matrix (St c D) (St c D) R}

/-- The rule `o k k -> k` falls for all automata of the common form. -/
theorem falls_idem (q0 : Fin c) (h0 : M 0 = oM) (h2 : M 2 = kM) :
    Falls (qs q0) fs (wm M [0, 2, 2]) (wm M [2]) := by
  refine falls_of_x q0 3 (by norm_num) (Z := 0) ?_
  have e : (oM : Matrix (St c D) (St c D) R) * kM = kM + 3 • xM := by
    simp only [oM, add_mul, one_mul, smul_mul_assoc, x_k]
  simp only [wm_cons, wm_nil, mul_one]
  rw [h0, h2, k_k, e, add_zero]

/-- The number of the states `St c D`. -/
theorem card_St (c D : ℕ) : Fintype.card (St c D) = c + 1 + D := by
  simp [St]

/-- An automaton on the states `St c D` gives an automaton on numbered states. -/
theorem numbered {n : ℕ} (hn : Fintype.card (St c D) = n) (q0 : Fin c) {rs : List (List ℕ × List ℕ)}
    (hi : ∀ a, 1 ≤ M a (qs q0) (qs q0)) (hf : ∀ a, 1 ≤ M a fs fs)
    (h : ∀ ρ ∈ rs, Falls (qs q0) fs (wm M ρ.1) (wm M ρ.2)) :
    ∃ (A : ℕ → Matrix (Fin n) (Fin n) R) (i f : Fin n), i ≠ f ∧ Compatible A i f rs := by
  let e : Fin n ≃ St c D := (Fintype.equivFinOfCardEq hn).symm
  have key : ∀ w, matW (fun y => (M y).submatrix e e) w = (wm M w).submatrix e e := fun w => wm_reindex e M w
  refine ⟨fun y => (M y).submatrix e e, e.symm (qs q0), e.symm fs, fun h' => ?_,
    ⟨fun a => ?_, fun a => ?_, fun ρ hρ a b => ?_, fun ρ hρ => ?_⟩⟩
  · have h'' := e.symm.injective h'
    simp [qs, fs] at h''
  · rw [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact hi a
  · rw [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact hf a
  · rw [key, key]
    exact (h ρ hρ).1 _ _
  · rw [key, key, Matrix.submatrix_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (h ρ hρ).2

end Numbered

/-! ## The automaton for each pair of polynomials -/

section Universal

variable {D : ℕ}

/-- The row vector with the weight `a` at the first initial row, `b` at the second one and `t` at the final state. -/
def ru (a b t : R) : St 2 D → R := a • (Pi.single (qs 0) 1 : St 2 D → R) + b • (Pi.single (qs 1) 1 : St 2 D → R)
  + t • (Pi.single fs 1 : St 2 D → R)

/-- The weight of `ru a b t` at the first initial row. -/
theorem ru_zero (a b t : R) : (ru a b t : St 2 D → R) (qs 0) = a := by
  simp [ru, qs, fs]

/-- The weight of `ru a b t` at the second initial row. -/
theorem ru_one (a b t : R) : (ru a b t : St 2 D → R) (qs 1) = b := by
  simp [ru, qs, fs]

/-- The weight of `ru a b t` at the final state. -/
theorem ru_f (a b t : R) : (ru a b t : St 2 D → R) fs = t := by
  simp [ru, qs, fs]

/-- The weight of `ru a b t` at the state of a gadget. -/
theorem ru_g (a b t : R) (j : Fin D) : (ru a b t : St 2 D → R) (gs j) = 0 := by
  simp [ru, qs, fs, gs]

/-- The row vector without weights is zero. -/
theorem ru_nil : (ru 0 0 0 : St 2 D → R) = 0 := by
  simp only [ru, zero_smul, add_zero]

/-- The row vector `ru a b t` is monotone in the weights `b` and `t`. -/
theorem ru_mono {b b' t t' : R} (a : R) (hb : b ≤ b') (ht : t ≤ t') (y : St 2 D) :
    (ru a b t : St 2 D → R) y ≤ (ru a b' t' : St 2 D → R) y := by
  rcases y with (_ | q) | j
  · change (ru a b t : St 2 D → R) fs ≤ (ru a b' t' : St 2 D → R) fs
    rw [ru_f, ru_f]
    exact ht
  · rcases Fin.exists_fin_two.1 ⟨q, rfl⟩ with rfl | rfl
    · change (ru a b t : St 2 D → R) (qs 0) ≤ (ru a b' t' : St 2 D → R) (qs 0)
      rw [ru_zero, ru_zero]
    · change (ru a b t : St 2 D → R) (qs 1) ≤ (ru a b' t' : St 2 D → R) (qs 1)
      rw [ru_one, ru_one]
      exact hb
  · change (ru a b t : St 2 D → R) (gs j) ≤ (ru a b' t' : St 2 D → R) (gs j)
    rw [ru_g, ru_g]

/-- The unit row vector of the first initial row. -/
theorem single_zero : (Pi.single (qs 0) 1 : St 2 D → R) = ru 1 0 0 := by
  simp only [ru, one_smul, zero_smul, add_zero]

/-- The unit row vector of the second initial row. -/
theorem single_one : (Pi.single (qs 1) 1 : St 2 D → R) = ru 0 1 0 := by
  simp only [ru, one_smul, zero_smul, add_zero, zero_add]

/-- The unit row vector of the final state. -/
theorem single_fin : (Pi.single fs 1 : St 2 D → R) = ru 0 0 1 := by
  simp only [ru, one_smul, zero_smul, zero_add]

/-- The matrix of the letter `b`. -/
def bU : Matrix (St 2 D) (St 2 D) R := un (qs 0) (qs 0) + un fs (qs 1) + 3 • un fs fs

/-- The matrices of the automaton for each pair of polynomials. The letters `e`, `m_x` and `u_w` have one matrix. -/
def uniM : ℕ → Matrix (St 2 D) (St 2 D) R := letters bU (eM 0) (fun _ => eM 0) (fun _ => eM 0)

/-- The letter `o` adds three times the sum of the initial weights at the final state. -/
theorem uni_o (a b t : R) : (ru a b t : St 2 D → R) ᵥ* uniM 0 = ru a b (t + 3 * (a + b)) := by
  rw [show (uniM 0 : Matrix (St 2 D) (St 2 D) R) = oM from rfl, vec_oM, Fin.sum_univ_two, ru_zero, ru_one]
  funext y
  simp only [ru, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The letter `g` multiplies the final weight by three. -/
theorem uni_g (a b t : R) : (ru a b t : St 2 D → R) ᵥ* uniM 1 = ru a b (3 * t) := by
  rw [show (uniM 1 : Matrix (St 2 D) (St 2 D) R) = gM from rfl, vec_gM, ru_f]
  funext y
  simp only [ru, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The letter `k` fixes the row vector. -/
theorem uni_k (a b t : R) : (ru a b t : St 2 D → R) ᵥ* uniM 2 = ru a b t := by
  rw [show (uniM 2 : Matrix (St 2 D) (St 2 D) R) = kM from rfl, vec_kM _ (fun j => ru_g a b t j)]

/-- The letter `b` moves the final weight to the second initial row and multiplies the final weight by three. -/
theorem uni_b (a b t : R) : (ru a b t : St 2 D → R) ᵥ* uniM 3 = ru a t (3 * t) := by
  rw [show (uniM 3 : Matrix (St 2 D) (St 2 D) R) = bU from rfl, bU, Matrix.vecMul_add, Matrix.vecMul_add,
    vec_smul, vec_un, vec_un, vec_un, ru_zero, ru_f]
  funext y
  simp only [ru, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- The letters `e`, `m_x` and `u_w` remove the weight at the second initial row. -/
theorem uni_eM (a b t : R) : (ru a b t : St 2 D → R) ᵥ* (eM 0 : Matrix (St 2 D) (St 2 D) R) = ru a 0 t := by
  rw [eM, Matrix.vecMul_add, vec_un, vec_un, ru_zero, ru_f]
  simp only [ru, zero_smul, add_zero]

/-- The action of the letter `e`. -/
theorem uni_e (a b t : R) : (ru a b t : St 2 D → R) ᵥ* uniM 4 = ru a 0 t := uni_eM a b t

/-- The matrix of the letter `m_x`. -/
theorem uni_mat_m (x : ℕ) : (uniM (mL D x) : Matrix (St 2 D) (St 2 D) R) = eM 0 := by
  rw [uniM, letters_m]

/-- The matrix of the letter `u_w`. -/
theorem uni_mat_u (w : List ℕ) : (uniM (uL D w) : Matrix (St 2 D) (St 2 D) R) = eM 0 := by
  rw [uniM, letters_u]

/-- The row of the state of a gadget is zero after a letter `e`, `m_x` or `u_w`. -/
theorem uni_gad_eM (j : Fin D) : (Pi.single (gs j) 1 : St 2 D → R) ᵥ* (eM 0 : Matrix (St 2 D) (St 2 D) R) = 0 := by
  have h1 : (Pi.single (gs j) 1 : St 2 D → R) (qs 0) = 0 := Pi.single_eq_of_ne (by simp [qs, gs]) _
  have h2 : (Pi.single (gs j) 1 : St 2 D → R) fs = 0 := Pi.single_eq_of_ne (by simp [fs, gs]) _
  rw [eM, Matrix.vecMul_add, vec_un, vec_un, h1, h2]
  simp only [zero_smul, add_zero]

/-- The row of the state of a gadget is zero after the letter `b`. -/
theorem uni_gad_b (j : Fin D) : (Pi.single (gs j) 1 : St 2 D → R) ᵥ* uniM 3 = 0 := by
  have h1 : (Pi.single (gs j) 1 : St 2 D → R) (qs 0) = 0 := Pi.single_eq_of_ne (by simp [qs, gs]) _
  have h2 : (Pi.single (gs j) 1 : St 2 D → R) fs = 0 := Pi.single_eq_of_ne (by simp [fs, gs]) _
  rw [show (uniM 3 : Matrix (St 2 D) (St 2 D) R) = bU from rfl, bU, Matrix.vecMul_add, Matrix.vecMul_add,
    vec_smul, vec_un, vec_un, vec_un, h1, h2]
  simp only [zero_smul, smul_zero, add_zero]

/-- The first initial state carries a loop for each letter. -/
theorem uni_loop_q (y : ℕ) : 1 ≤ (uniM y : Matrix (St 2 D) (St 2 D) R) (qs 0) (qs 0) := by
  have e : (un (qs 0) (qs 0) : Matrix (St 2 D) (St 2 D) R) (qs 0) (qs 0) = 1 := by rw [un_apply, if_pos ⟨rfl, rfl⟩]
  have he : 1 ≤ (eM 0 : Matrix (St 2 D) (St 2 D) R) (qs 0) (qs 0) := by
    unfold eM
    rw [Matrix.add_apply, e]
    exact le_self_add
  refine letters_loop (some 0) ?_ he (fun _ => he) (fun _ => he) y
  unfold bU
  rw [Matrix.add_apply, Matrix.add_apply, e]
  exact le_trans le_self_add le_self_add

/-- The final state carries a loop for each letter. -/
theorem uni_loop_f (y : ℕ) : 1 ≤ (uniM y : Matrix (St 2 D) (St 2 D) R) fs fs := by
  have e : (un fs fs : Matrix (St 2 D) (St 2 D) R) fs fs = 1 := by rw [un_apply, if_pos ⟨rfl, rfl⟩]
  have he : 1 ≤ (eM 0 : Matrix (St 2 D) (St 2 D) R) fs fs := by
    unfold eM
    rw [Matrix.add_apply, e]
    exact le_add_self
  refine letters_loop none ?_ he (fun _ => he) (fun _ => he) y
  unfold bU
  rw [Matrix.add_apply, Matrix.smul_apply, e]
  refine le_trans ?_ le_add_self
  rw [nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  exact le_of_lt (lt_trans one_lt_two (by norm_num))

/-! ### The rules of the pairs -/

/-- The rows of a word of a pair after its first letter `b`: the row of the initial state has a weight of at most six at
the final state, and the row of the final state has a weight of at least three there. -/
def uside (D : ℕ) (R : Type*) [CommSemiring R] [LinearOrder R] (A : List ℕ) : Prop :=
  ∃ a : R, a ≤ 6 ∧ (ru 1 0 0 : St 2 D → R) ᵥ* wm (uniM : ℕ → Matrix (St 2 D) (St 2 D) R) A = ru 1 0 a ∧
    3 ≤ ((ru 0 1 3 : St 2 D → R) ᵥ* wm (uniM : ℕ → Matrix (St 2 D) (St 2 D) R) A) fs

/-- A rule `o A -> B` for two words of a pair. -/
theorem uni_pair (A B : List ℕ) (sA : uside D R A) (sB : uside D R B)
    (hf : (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM B = (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM A) :
    Falls (qs 0) fs (wm (uniM : ℕ → Matrix (St 2 D) (St 2 D) R) (0 :: 3 :: A)) (wm uniM (3 :: B)) := by
  obtain ⟨a, _, hA, h3⟩ := sA
  obtain ⟨b, hb, hB, _⟩ := sB
  have rowf : ∀ W y, wm (uniM : ℕ → Matrix (St 2 D) (St 2 D) R) (3 :: W) fs y
      = ((ru 0 1 3 : St 2 D → R) ᵥ* wm uniM W) y := fun W y => by
    rw [← row_eq (wm uniM (3 :: W)) fs, vec_wm_cons, single_fin, uni_b, mul_one]
  have row0 : ∀ W y, wm (uniM : ℕ → Matrix (St 2 D) (St 2 D) R) (3 :: W) (qs 0) y
      = ((ru 1 0 0 : St 2 D → R) ᵥ* wm uniM W) y := fun W y => by
    rw [← row_eq (wm uniM (3 :: W)) (qs 0), vec_wm_cons, single_zero, uni_b, mul_zero]
  have row1 : ∀ W y, wm (uniM : ℕ → Matrix (St 2 D) (St 2 D) R) (3 :: W) (qs 1) y = 0 := fun W y => by
    rw [← row_eq (wm uniM (3 :: W)) (qs 1), vec_wm_cons, single_one, uni_b, mul_zero, ru_nil, Matrix.zero_vecMul,
      Pi.zero_apply]
  have rowg : ∀ W (j : Fin D) y, wm (uniM : ℕ → Matrix (St 2 D) (St 2 D) R) (3 :: W) (gs j) y = 0 :=
    fun W j y => by
    rw [← row_eq (wm uniM (3 :: W)) (gs j), vec_wm_cons, uni_gad_b, Matrix.zero_vecMul, Pi.zero_apply]
  have nine : (6 : R) < 3 • wm (uniM : ℕ → Matrix (St 2 D) (St 2 D) R) (3 :: A) fs fs := by
    rw [rowf, nsmul_eq_mul, Nat.cast_ofNat]
    exact lt_of_lt_of_le (by norm_num : (6 : R) < 3 * 3) (mul_le_mul_left' h3 3)
  refine falls_o 0 rfl (3 :: A) (3 :: B) (fun y => ?_) (fun q y => ?_) (fun j y => ?_) ?_
  · rw [rowf, rowf, hf]
  · rcases Fin.exists_fin_two.1 ⟨q, rfl⟩ with rfl | rfl
    · rw [row0, row0, hA, hB]
      by_cases hy : y = fs
      · subst hy
        rw [ru_f, ru_f]
        exact hb.trans (nine.le.trans le_add_self)
      · have e : (ru 1 0 b : St 2 D → R) y = (ru 1 0 a : St 2 D → R) y := by
          simp only [ru, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hy, smul_zero]
        rw [e]
        exact le_self_add
    · rw [row1]
      exact zero_le _
  · rw [rowg, rowg]
  · rw [row0, row0, hA, hB, ru_f, ru_f]
    exact lt_of_le_of_lt hb (lt_of_lt_of_le nine le_add_self)

/-- The letters `k e k` after `b` remove the weight of the final row at the second initial row. -/
theorem uni_br_f (ys : List ℕ) : (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM (2 :: 4 :: 2 :: tl ys)
    = (ru 0 0 3 : St 2 D → R) ᵥ* wm uniM (tl ys) := by
  simp only [vec_wm_cons, uni_k, uni_e]

/-- The letters `k e k` after `b` fix the row of the first initial state. -/
theorem uni_br_i (ys : List ℕ) : (ru 1 0 0 : St 2 D → R) ᵥ* wm uniM (2 :: 4 :: 2 :: tl ys)
    = (ru 1 0 0 : St 2 D → R) ᵥ* wm uniM (tl ys) := by
  simp only [vec_wm_cons, uni_k, uni_e]

/-- Each letter `o` of a list adds three times the initial weight at the final state. -/
theorem uni_tl (ys : List ℕ)
    (h : ∀ y ∈ ys, y = 0 ∨ (uniM y : Matrix (St 2 D) (St 2 D) R) = eM 0) (a t : R) :
    (ru a 0 t : St 2 D → R) ᵥ* wm uniM (tl ys) = ru a 0 (t + 3 * a * (ys.count 0 : R)) := by
  induction ys generalizing t with
  | nil => rw [tl_nil, vec_wm_nil, List.count_nil, Nat.cast_zero, mul_zero, add_zero]
  | cons y ys ih =>
    have ih' := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [tl_cons, vec_wm_cons, vec_wm_cons]
    by_cases hy : y = 0
    · subst hy
      rw [uni_o, uni_k, ih', List.count_cons_self]
      refine congrArg (ru a 0) ?_
      push_cast
      ring
    · rw [(h y List.mem_cons_self).resolve_left hy, uni_eM, uni_k, ih', List.count_cons_of_ne hy]

/-- A word `b k e k y_1 k ... y_t k` with letters `o`, `u_w` and `m_x` and at most two letters `o`. -/
theorem uni_word (ys : List ℕ) (h : ∀ y ∈ ys, y = 0 ∨ (∃ w, y = uL D w) ∨ ∃ x, y = mL D x) (hc : ys.count 0 ≤ 2) :
    uside D R (2 :: 4 :: 2 :: tl ys) ∧
      (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM (2 :: 4 :: 2 :: tl ys) = ru 0 0 3 := by
  have h' : ∀ y ∈ ys, y = 0 ∨ (uniM y : Matrix (St 2 D) (St 2 D) R) = eM 0 := fun y hy => by
    rcases h y hy with h0 | ⟨w, rfl⟩ | ⟨x, rfl⟩
    · exact Or.inl h0
    · exact Or.inr (uni_mat_u w)
    · exact Or.inr (uni_mat_m x)
  have row : (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM (2 :: 4 :: 2 :: tl ys) = ru 0 0 3 := by
    rw [uni_br_f, uni_tl ys h', mul_zero, zero_mul, add_zero]
  refine ⟨⟨3 * (ys.count 0 : R), ?_, ?_, ?_⟩, row⟩
  · have e : (6 : R) = 3 * 2 := by norm_num
    rw [e]
    exact mul_le_mul_left' (by exact_mod_cast hc) 3
  · rw [uni_br_i, uni_tl ys h', zero_add, mul_one]
  · rw [row, ru_f]

/-- The words of each pair satisfy the conditions of the rule of a pair. -/
theorem uni_pairs {p : List (List ℕ) × List (List ℕ)} {r : List ℕ × List ℕ} (hr : r ∈ pairsS D p) :
    ∃ A B, r = (3 :: A, 3 :: B) ∧ uside D R A ∧ uside D R B ∧
      (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM A = (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM B := by
  have brs : ∀ ys zs : List ℕ, (∀ y ∈ ys, y = 0 ∨ (∃ w, y = uL D w) ∨ ∃ x, y = mL D x) → ys.count 0 ≤ 2 →
      (∀ y ∈ zs, y = 0 ∨ (∃ w, y = uL D w) ∨ ∃ x, y = mL D x) → zs.count 0 ≤ 2 →
      ∃ A B, (br ys, br zs) = (3 :: A, 3 :: B) ∧ uside D R A ∧ uside D R B ∧
        (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM A = (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM B := fun ys zs a b c d => by
    obtain ⟨s1, r1⟩ := uni_word (R := R) ys a b
    obtain ⟨s2, r2⟩ := uni_word (R := R) zs c d
    exact ⟨_, _, rfl, s1, s2, r1.trans r2.symm⟩
  have o0 : ∀ y : ℕ, y = 0 → y = 0 ∨ (∃ w, y = uL D w) ∨ ∃ x, y = mL D x := fun _ h => Or.inl h
  have ou : ∀ w, uL D w = 0 ∨ (∃ w', uL D w = uL D w') ∨ ∃ x, uL D w = mL D x := fun w =>
    Or.inr (Or.inl ⟨w, rfl⟩)
  have om : ∀ x, mL D x = 0 ∨ (∃ w', mL D x = uL D w') ∨ ∃ x', mL D x = mL D x' := fun x =>
    Or.inr (Or.inr ⟨x, rfl⟩)
  have zero : ∀ l : List ℕ, (∀ y ∈ l, y ≠ 0) → l.count 0 ≤ 2 := fun l h => by
    rw [List.count_eq_zero.2 (fun h0 => h 0 h0 rfl)]
    exact Nat.zero_le _
  have short : ∀ l : List ℕ, l.length ≤ 2 → l.count 0 ≤ 2 := fun l h => List.count_le_length.trans h
  have une : ∀ w, uL D w ≠ 0 := fun w => by unfold uL; omega
  have side : ∀ P : List (List ℕ), (∀ y ∈ P.map (uL D), y = 0 ∨ (∃ w, y = uL D w) ∨ ∃ x, y = mL D x) ∧
      (P.map (uL D)).count 0 ≤ 2 := fun P => by
    refine ⟨fun y hy => ?_, zero _ fun y hy => ?_⟩
    · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hy
      exact ou w
    · obtain ⟨w, _, rfl⟩ := List.mem_map.1 hy
      exact une w
  rcases pairs_cases hr with rfl | rfl | rfl | ⟨w, _, rfl⟩ | ⟨x, w, _, rfl | rfl⟩
  · have r1 : (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM [2, 1, 2] = ru 0 1 9 := by
      simp only [vec_wm_cons, vec_wm_nil, uni_k, uni_g]
      exact congrArg (ru 0 1) (by norm_num)
    have r2 : (ru 0 1 3 : St 2 D → R) ᵥ* wm uniM [2, 0, 2, 0, 2] = ru 0 1 9 := by
      simp only [vec_wm_cons, vec_wm_nil, uni_k, uni_o]
      exact congrArg (ru 0 1) (by norm_num)
    have i1 : (ru 1 0 0 : St 2 D → R) ᵥ* wm uniM [2, 1, 2] = ru 1 0 0 := by
      simp only [vec_wm_cons, vec_wm_nil, uni_k, uni_g, mul_zero]
    have i2 : (ru 1 0 0 : St 2 D → R) ᵥ* wm uniM [2, 0, 2, 0, 2] = ru 1 0 6 := by
      simp only [vec_wm_cons, vec_wm_nil, uni_k, uni_o]
      exact congrArg (ru 1 0) (by norm_num)
    have big : (3 : R) ≤ 9 := by
      have e : (9 : R) = 3 + 6 := by norm_num
      rw [e]
      exact le_self_add
    refine ⟨[2, 1, 2], [2, 0, 2, 0, 2], rfl, ⟨0, zero_le _, i1, ?_⟩, ⟨6, le_rfl, i2, ?_⟩, r1.trans r2.symm⟩
    · rw [r1, ru_f]
      exact big
    · rw [r2, ru_f]
      exact big
  · refine brs _ _ (fun y hy => ?_) (short _ (by simp)) (fun y hy => ?_) (short _ (by simp))
    · rw [List.mem_singleton.1 hy]
      exact ou _
    · exact o0 _ (List.mem_singleton.1 hy)
  · exact brs _ _ (side p.1).1 (side p.1).2 (side p.2).1 (side p.2).2
  · refine brs _ _ (fun y hy => ?_) (short _ (by simp)) (fun y hy => ?_) (short _ (by simp))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ou _
      · exact o0 _ rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact o0 _ rfl
      · exact ou _
  · refine brs _ _ (fun y hy => ?_) (short _ (by simp)) (fun y hy => ?_) (short _ (by simp))
    · rw [List.mem_singleton.1 hy]
      exact om _
    · rw [List.mem_singleton.1 hy]
      exact ou _
  · have h3 : ∀ y ∈ [uL D [x], uL D w, uL D (x :: w)], y ≠ 0 := fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact une _
    refine brs _ _ (fun y hy => ?_) (short _ (by simp)) (fun y hy => ?_) (zero _ h3)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ou _
      · exact om _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> exact ou _

/-! ### The rule of an unknown -/

/-- The rule `o o m_x k -> m_x k o` for the automaton for each pair of polynomials. -/
theorem uni_shift (x : ℕ) : Falls (qs 0) fs (wm (uniM : ℕ → Matrix (St 2 D) (St 2 D) R) [0, 0, mL D x, 2])
    (wm uniM [mL D x, 2, 0]) := by
  have iL : (ru 1 0 0 : St 2 D → R) ᵥ* wm uniM [0, 0, mL D x, 2] = ru 1 0 6 := by
    simp only [vec_wm_cons, vec_wm_nil, uni_o, uni_k, uni_mat_m, uni_eM]
    exact congrArg (ru 1 0) (by norm_num)
  have iR : (ru 1 0 0 : St 2 D → R) ᵥ* wm uniM [mL D x, 2, 0] = ru 1 0 3 := by
    simp only [vec_wm_cons, vec_wm_nil, uni_o, uni_k, uni_mat_m, uni_eM]
    exact congrArg (ru 1 0) (by norm_num)
  have zL : (ru 0 1 0 : St 2 D → R) ᵥ* wm uniM [0, 0, mL D x, 2] = ru 0 0 6 := by
    simp only [vec_wm_cons, vec_wm_nil, uni_o, uni_k, uni_mat_m, uni_eM]
    exact congrArg (ru 0 0) (by norm_num)
  have zR : (ru 0 1 0 : St 2 D → R) ᵥ* wm uniM [mL D x, 2, 0] = ru 0 0 0 := by
    simp only [vec_wm_cons, vec_wm_nil, uni_o, uni_k, uni_mat_m, uni_eM]
    exact congrArg (ru 0 0) (by norm_num)
  have fL : (ru 0 0 1 : St 2 D → R) ᵥ* wm uniM [0, 0, mL D x, 2] = ru 0 0 1 := by
    simp only [vec_wm_cons, vec_wm_nil, uni_o, uni_k, uni_mat_m, uni_eM]
    exact congrArg (ru 0 0) (by norm_num)
  have fR : (ru 0 0 1 : St 2 D → R) ᵥ* wm uniM [mL D x, 2, 0] = ru 0 0 1 := by
    simp only [vec_wm_cons, vec_wm_nil, uni_o, uni_k, uni_mat_m, uni_eM]
    exact congrArg (ru 0 0) (by norm_num)
  have lt : (3 : R) < 6 := by norm_num
  refine falls_of_rows (fun z y => ?_) ?_
  · rcases z with (_ | q) | j
    · change (((Pi.single fs 1 : St 2 D → R) ᵥ* wm uniM [mL D x, 2, 0]) y
        ≤ ((Pi.single fs 1 : St 2 D → R) ᵥ* wm uniM [0, 0, mL D x, 2]) y)
      rw [single_fin, fL, fR]
    · rcases Fin.exists_fin_two.1 ⟨q, rfl⟩ with rfl | rfl
      · change (((Pi.single (qs 0) 1 : St 2 D → R) ᵥ* wm uniM [mL D x, 2, 0]) y
          ≤ ((Pi.single (qs 0) 1 : St 2 D → R) ᵥ* wm uniM [0, 0, mL D x, 2]) y)
        rw [single_zero, iL, iR]
        exact ru_mono 1 le_rfl lt.le y
      · change (((Pi.single (qs 1) 1 : St 2 D → R) ᵥ* wm uniM [mL D x, 2, 0]) y
          ≤ ((Pi.single (qs 1) 1 : St 2 D → R) ᵥ* wm uniM [0, 0, mL D x, 2]) y)
        rw [single_one, zL, zR]
        exact ru_mono 0 le_rfl (zero_le _) y
    · change (((Pi.single (gs j) 1 : St 2 D → R) ᵥ* wm uniM [mL D x, 2, 0]) y
        ≤ ((Pi.single (gs j) 1 : St 2 D → R) ᵥ* wm uniM [0, 0, mL D x, 2]) y)
      have e : (Pi.single (gs j) 1 : St 2 D → R) ᵥ* wm uniM [mL D x, 2, 0] = 0 := by
        rw [vec_wm_cons, uni_mat_m, uni_gad_eM, Matrix.zero_vecMul]
      rw [e]
      exact zero_le _
  · rw [single_zero, iL, iR, ru_f, ru_f]
    exact lt

/-- All rules of the system fall for the automaton for each pair of polynomials. -/
theorem uni_falls (p : List (List ℕ) × List (List ℕ)) : ∀ ρ ∈ sys D p,
    Falls (qs 0) fs (wm (uniM : ℕ → Matrix (St 2 D) (St 2 D) R) ρ.1) (wm uniM ρ.2) := by
  intro ρ hρ
  rcases sys_cases hρ with h | rfl | ⟨x, w, _, rfl⟩ | ⟨r, hr, h⟩
  · exact falls_stS (c := 2) 0 rfl rfl rfl (fun j => letters_a j) (fun j => letters_v j) ρ h
  · exact falls_idem 0 rfl rfl
  · exact uni_shift x
  · obtain ⟨A, B, rfl, sA, sB, e⟩ := uni_pairs (R := R) hr
    rcases h with rfl | rfl
    · exact uni_pair A B sA sB e.symm
    · exact uni_pair B A sB sA e

end Universal

/-! ## All rules for the automaton for a solution -/

section SolutionRules

variable {D : ℕ} {m : ℕ → R}

/-- All rules of the system fall for the automaton for a solution. -/
theorem sol_falls {p : List (List ℕ) × List (List ℕ)} (hm : value m p.1 = value m p.2) : ∀ ρ ∈ sys D p,
    Falls (qs 0) fs (wm (solM m : ℕ → Matrix (St 1 D) (St 1 D) R) ρ.1) (wm (solM m) ρ.2) := by
  intro ρ hρ
  rcases sys_cases hρ with h | rfl | ⟨x, w, _, rfl⟩ | ⟨r, hr, h⟩
  · exact falls_stS (c := 1) 0 rfl rfl rfl (fun j => letters_a j) (fun j => letters_v j) ρ h
  · exact falls_idem 0 rfl rfl
  · exact sol_shift x
  · obtain ⟨A, B, rfl, e⟩ := sol_pairs hm hr
    rcases h with rfl | rfl
    · exact sol_pair A B e.symm
    · exact sol_pair B A e

end SolutionRules

end Automaton

/-- **`D + 2` states.** A solution of the equation gives an automaton with `D + 2` states and two different end states that
is compatible with the system and strict for all rules. -/
theorem exists_of_solution {m : ℕ → R} (h : value m p.1 = value m p.2) :
    ∃ (A : ℕ → Matrix (Fin (D + 2)) (Fin (D + 2)) R) (i f : Fin (D + 2)), i ≠ f ∧ Compatible A i f (sys D p) := by
  exact Automaton.numbered (by rw [Automaton.card_St]; omega) 0 (fun a => Automaton.sol_loop_q a)
    (fun a => Automaton.sol_loop_f a) (Automaton.sol_falls h)

/-- **`D + 3` states.** For each equation some automaton with `D + 3` states and natural weights is compatible with the
system and strict for all rules. -/
theorem exists_universal (D : ℕ) (p : List (List ℕ) × List (List ℕ)) :
    ∃ (A : ℕ → Matrix (Fin (D + 3)) (Fin (D + 3)) ℕ) (i f : Fin (D + 3)), Compatible A i f (sys D p) := by
  obtain ⟨A, i, f, _, h⟩ := Automaton.numbered (n := D + 3) (by rw [Automaton.card_St]; omega) 0
    (fun a => Automaton.uni_loop_q (R := ℕ) (D := D) a) (fun a => Automaton.uni_loop_f a) (Automaton.uni_falls p)
  exact ⟨A, i, f, h⟩

/-- The automaton for the system `stS D` with `D + 2` states and natural weights. -/
theorem stS_model (D : ℕ) : ∃ (A : ℕ → Matrix (Fin (D + 2)) (Fin (D + 2)) ℕ) (i f : Fin (D + 2)), i ≠ f ∧
    (∀ a, 1 ≤ A a i i) ∧ (∀ a, 1 ≤ A a f f) ∧
    ∀ ρ ∈ stS D, EntryLe (matW A ρ.2) (matW A ρ.1) ∧ matW A ρ.2 i f < matW A ρ.1 i f := by
  obtain ⟨A, i, f, h0, h⟩ := exists_of_solution (R := ℕ) (D := D) (p := ([], [])) (m := fun _ => 0) rfl
  exact ⟨A, i, f, h0, h.initial, h.final, fun ρ hρ => ⟨h.weak ρ (stS_subset hρ), h.strict ρ (stS_subset hρ)⟩⟩

end ObservationBoundary.Meta.MatrixTermination.Levels
