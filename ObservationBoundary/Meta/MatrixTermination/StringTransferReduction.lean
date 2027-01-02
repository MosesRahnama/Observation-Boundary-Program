/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StringTransfer
import ObservationBoundary.Meta.MatrixTermination.StringLinearSystem

set_option autoImplicit false

/-!
# From linear functions to dimension `D` for string rewriting

Linear functions with positive leading coefficients that orient a finite string rewriting system `R` give one
matrix interpretation of dimension `D` that orients the larger system of `StringTransfer`. It is monotone for
each set `J` of strict coordinates that contains the first one. The larger system terminates if `R`
terminates, and it is computed from `R`. With the undecidability for linear functions, no algorithm decides
for a fixed dimension `D` and a fixed nonempty set `J` if a monotone interpretation orients a finite
terminating system.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Matrices of maps -/

section Maps

variable {n : ℕ}

/-- The matrix of a map of the places: column `j` has its one in row `f j`. -/
def mapMat (f : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun k j => if k = f j then 1 else 0

theorem mul_mapMat (A : Matrix (Fin n) (Fin n) ℕ) (f : Fin n → Fin n) (k j : Fin n) :
    (A * mapMat f) k j = A k (f j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f j)]
  · show A k (f j) * (if f j = f j then 1 else 0) = _
    rw [if_pos rfl, mul_one]
  · intro l _ hl
    show A k l * (if l = f j then 1 else 0) = 0
    rw [if_neg hl, mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem mapMat_mul (f g : Fin n → Fin n) : mapMat f * mapMat g = mapMat (f ∘ g) := by
  ext k j
  rw [mul_mapMat]
  rfl

theorem mapMat_id : mapMat (id : Fin n → Fin n) = 1 := by
  ext k j
  show (if k = j then 1 else 0) = _
  rw [Matrix.one_apply]

variable {d : ℕ}

/-- The map of the projection with the number `i`: places below `i` stay, all others go to the first
place. -/
def prj (d i : ℕ) (j : Fin (d + 1)) : Fin (d + 1) := if (j : ℕ) < i then j else 0

theorem prj_lt {i : ℕ} {j : Fin (d + 1)} (h : (j : ℕ) < i) : prj d i j = j := if_pos h

theorem prj_ge {i : ℕ} {j : Fin (d + 1)} (h : ¬ (j : ℕ) < i) : prj d i j = 0 := if_neg h

theorem prj_zero (i : ℕ) : prj d i 0 = 0 := by
  unfold prj
  split_ifs <;> rfl

theorem prj_comp_left {i i' : ℕ} (h : i ≤ i') : prj d i ∘ prj d i' = prj d i := by
  funext j
  show prj d i (prj d i' j) = prj d i j
  by_cases h1 : (j : ℕ) < i'
  · rw [prj_lt h1]
  · rw [prj_ge h1, prj_zero, prj_ge fun h2 => h1 (lt_of_lt_of_le h2 h)]

theorem prj_comp_right {i i' : ℕ} (h : i ≤ i') : prj d i' ∘ prj d i = prj d i := by
  funext j
  show prj d i' (prj d i j) = prj d i j
  by_cases h1 : (j : ℕ) < i
  · rw [prj_lt h1, prj_lt (lt_of_lt_of_le h1 h)]
  · rw [prj_ge h1, prj_zero]

theorem prj_top : prj d (d + 1) = id := by
  funext j
  exact prj_lt j.isLt

end Maps

/-! ## The interpretation -/

section Model

variable (d : ℕ) (m c : ℕ → ℕ)

/-- The matrix of the letter `s`. -/
def sM : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ := Matrix.of fun k j => if k = j then 1 else if k = 0 then 2 else 0

/-- The matrix of the letter `q`. -/
def qM : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ := Matrix.of fun k j => if k = j then 1 else if k = 0 then 1 else 0

/-- The matrices: `e`, `a`, `c`, `s`, `t`, `q`, the projections, the letters of the small system. -/
def tM (a : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ :=
  if a = 0 then 1 else if a = 1 then 2 • 1 else if a = 2 then 1 else if a = 3 then sM d else
    if a = 4 then 1 else if a = 5 then qM d else if a ≤ d + 5 then mapMat (prj d (a - 5)) else
      m (a - (d + 6)) • 1

/-- The vectors. -/
def tC (a : ℕ) : Fin (d + 1) → ℕ :=
  if a = 0 then Pi.single 0 1 else if a = 1 then Pi.single 0 1 else if a = 2 then Pi.single 0 3 else
    if a = 3 then 0 else if a = 4 then fun j => if j = 0 then 0 else 1 else if a = 5 then Pi.single 0 2 else
      if a ≤ d + 5 then 0 else Pi.single 0 (c (a - (d + 6)))

/-- The interpretation of dimension `d + 1`. -/
def tI : Interpretation ℕ strSig (d + 1) := ⟨fun a _ => tM d m a, fun a => tC d c a⟩

variable {d m c}

theorem lmat_tI : lmat (tI d m c) = tM d m := rfl

theorem lvec_tI : lvec (tI d m c) = tC d c := rfl

theorem tM_x (x : ℕ) : tM d m (cX d x) = m x • 1 := by
  unfold tM cX
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem tC_x (x : ℕ) : tC d c (cX d x) = Pi.single 0 (c x) := by
  unfold tC cX
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem tM_p {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ d) : tM d m (5 + i) = mapMat (prj d i) := by
  unfold tM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem tC_p {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ d) : tC d c (5 + i) = 0 := by
  unfold tC
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]

theorem wvec_one (I : Interpretation ℕ strSig (d + 1)) (a : ℕ) : wvec I [a] = lvec I a := by
  show lmat I a *ᵥ 0 + lvec I a = _
  rw [Matrix.mulVec_zero, zero_add]

theorem matW_pw {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ d + 1) : matW (tM d m) (pw d i) = mapMat (prj d i) := by
  unfold pw
  by_cases h : i ≤ d
  · rw [if_pos h, matW_single, tM_p h1 h]
  · rw [if_neg h, matW_nil, show i = d + 1 by omega, prj_top, mapMat_id]

theorem wvec_pw {i : ℕ} (h1 : 1 ≤ i) : wvec (tI d m c) (pw d i) = 0 := by
  unfold pw
  by_cases h : i ≤ d
  · rw [if_pos h, wvec_one, lvec_tI, tC_p h1 h]
  · rw [if_neg h]
    rfl

theorem prj_idem (i : ℕ) : mapMat (prj d i) * mapMat (prj d i) = mapMat (prj d i) := by
  rw [mapMat_mul, prj_comp_left le_rfl]

theorem matW_rep_pw {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ d + 1) (n : ℕ) :
    matW (tM d m) (rep (pw d i) (n + 1)) = mapMat (prj d i) := by
  rw [matW_rep, matW_pw h1 h2]
  exact IsIdempotentElem.pow_succ_eq n (prj_idem i)

theorem wvec_rep {w : List ℕ} (h : wvec (tI d m c) w = 0) (n : ℕ) : wvec (tI d m c) (rep w n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show wvec (tI d m c) (rep w n ++ w) = 0
    rw [wvec_append, h, ih, Matrix.mulVec_zero, add_zero]

/-- The conditions on the matrices and the vectors of the two sides of a rule. -/
def Dn (I : Interpretation ℕ strSig (d + 1)) (l r : List ℕ) : Prop :=
  EntryLe (matW (lmat I) r) (matW (lmat I) l) ∧ (∀ i, wvec I r i ≤ wvec I l i) ∧ wvec I r 0 < wvec I l 0

theorem Dn.eval {I : Interpretation ℕ strSig (d + 1)} {l r : List ℕ} (h : Dn I l r)
    (α : Unit → Fin (d + 1) → ℕ) :
    (∀ i, I.eval α (strT r) i ≤ I.eval α (strT l) i) ∧ I.eval α (strT r) 0 < I.eval α (strT l) 0 := by
  rw [eval_strT, eval_strT]
  exact ⟨fun i => Nat.add_le_add (mulVec_le h.1 (fun _ => le_rfl) i) (h.2.1 i),
    Nat.add_lt_add_of_le_of_lt (mulVec_le h.1 (fun _ => le_rfl) 0) h.2.2⟩

theorem mulVec_single_zero (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) (n : ℕ) (i : Fin (d + 1)) :
    (A *ᵥ (Pi.single 0 n : Fin (d + 1) → ℕ)) i = A i 0 * n := by
  show ∑ j, A i j * (Pi.single 0 n : Fin (d + 1) → ℕ) j = _
  rw [Finset.sum_eq_single 0 (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
    fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]

theorem qM_pow_col (n : ℕ) (i : Fin (d + 1)) : (qM d ^ n) i 0 = if i = 0 then 1 else 0 := by
  induction n generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [ih, if_pos rfl, mul_one]
      show (if i = 0 then 1 else if i = 0 then 1 else 0) = _
      split_ifs <;> rfl
    · intro j _ hj
      rw [ih, if_neg hj, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h

theorem one_le_qM : EntryLe 1 (qM d) := fun i j => by
  rw [Matrix.one_apply]
  show (if i = j then 1 else 0) ≤ if i = j then 1 else if i = 0 then 1 else 0
  split_ifs <;> omega

theorem map_le_qM (i : ℕ) : EntryLe (mapMat (prj d i)) (qM d) := fun k j => by
  show (if k = prj d i j then 1 else 0) ≤ if k = j then 1 else if k = 0 then 1 else 0
  by_cases h : (j : ℕ) < i
  · rw [prj_lt h]
    split_ifs <;> omega
  · rw [prj_ge h]
    split_ifs <;> omega

theorem matW_q (n : ℕ) : matW (tM d m) (rep [5] n) = qM d ^ n := by
  rw [matW_rep, matW_single]
  rfl

/-- The fixed rules. -/
theorem dn_fixR : ∀ ρ ∈ fixR d, Dn (tI d m c) ρ.1 ρ.2 := by
  have one : ∀ {n : ℕ} (i : Fin (d + 1)), (0 : Fin (d + 1) → ℕ) i ≤ (Pi.single 0 n : Fin (d + 1) → ℕ) i :=
    fun _ => Nat.zero_le _
  have pos : ∀ {n : ℕ}, 0 < n → (0 : Fin (d + 1) → ℕ) 0 < (Pi.single 0 n : Fin (d + 1) → ℕ) 0 := fun h => by
    rw [Pi.single_eq_same]
    exact h
  intro ρ hρ
  simp only [fixR, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · show EntryLe (matW (tM d m) []) (matW (tM d m) [5])
      rw [matW_nil, matW_single]
      exact one_le_qM
    · rw [wvec_one]
      exact one
    · rw [wvec_one]
      exact pos two_pos
  · refine ⟨?_, ?_, ?_⟩
    · show EntryLe (matW (tM d m) [0]) (matW (tM d m) [5])
      rw [matW_single, matW_single]
      exact one_le_qM
    · rw [wvec_one, wvec_one]
      intro i
      show (Pi.single 0 1 : Fin (d + 1) → ℕ) i ≤ (Pi.single 0 2 : Fin (d + 1) → ℕ) i
      by_cases hi : i = 0
      · subst hi
        rw [Pi.single_eq_same, Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hi]
        exact Nat.zero_le _
    · rw [wvec_one, wvec_one]
      show (Pi.single 0 1 : Fin (d + 1) → ℕ) 0 < (Pi.single 0 2 : Fin (d + 1) → ℕ) 0
      rw [Pi.single_eq_same, Pi.single_eq_same]
      omega
  · refine ⟨?_, ?_, ?_⟩
    · show EntryLe (matW (tM d m) []) (matW (tM d m) [0])
      rw [matW_nil, matW_single]
      exact EntryLe.refl 1
    · rw [wvec_one]
      exact one
    · rw [wvec_one]
      exact pos one_pos
  · refine ⟨?_, ?_, ?_⟩
    · show EntryLe (matW (tM d m) []) (matW (tM d m) [1])
      rw [matW_nil, matW_single]
      intro i j
      show (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i j ≤ 2 • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i j
      rw [smul_eq_mul]
      omega
    · rw [wvec_one]
      exact one
    · rw [wvec_one]
      exact pos one_pos
  · refine ⟨?_, ?_, ?_⟩
    · show EntryLe (matW (tM d m) []) (matW (tM d m) [2])
      rw [matW_nil, matW_single]
      exact EntryLe.refl 1
    · rw [wvec_one]
      exact one
    · rw [wvec_one]
      exact pos three_pos
  · -- the rule that compares two traces
    obtain ⟨W, hW⟩ : ∃ W, W = rep [5] (d + 1) := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = wvec (tI d m c) W := ⟨_, rfl⟩
    have hcol : ∀ i, matW (tM d m) W i 0 = if i = 0 then 1 else 0 := fun i => by
      rw [hW, matW_q, qM_pow_col]
    show Dn (tI d m c) (1 :: (rep [5] (d + 1) ++ [2])) (2 :: 1 :: (rep [5] (d + 1) ++ [0]))
    rw [← hW]
    have hl : ∀ i, wvec (tI d m c) (1 :: (W ++ [2])) i =
        2 * (matW (tM d m) W i 0 * 3 + z i) + (Pi.single 0 1 : Fin (d + 1) → ℕ) i := fun i => by
      show ((2 • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) *ᵥ wvec (tI d m c) (W ++ [2])) i +
        (Pi.single 0 1 : Fin (d + 1) → ℕ) i = _
      rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec, wvec_append, wvec_one, ← hz]
      show 2 * ((matW (tM d m) W *ᵥ (Pi.single 0 3 : Fin (d + 1) → ℕ)) i + z i) + _ = _
      rw [mulVec_single_zero]
    have hr : ∀ i, wvec (tI d m c) (2 :: 1 :: (W ++ [0])) i =
        2 * (matW (tM d m) W i 0 * 1 + z i) + (Pi.single 0 1 : Fin (d + 1) → ℕ) i +
          (Pi.single 0 3 : Fin (d + 1) → ℕ) i := fun i => by
      show ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) *ᵥ wvec (tI d m c) (1 :: (W ++ [0]))) i +
        (Pi.single 0 3 : Fin (d + 1) → ℕ) i = _
      rw [Matrix.one_mulVec]
      refine congrArg (fun n => n + _) ?_
      show ((2 • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ)) *ᵥ wvec (tI d m c) (W ++ [0])) i +
        (Pi.single 0 1 : Fin (d + 1) → ℕ) i = _
      rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec, wvec_append, wvec_one, ← hz]
      show 2 * ((matW (tM d m) W *ᵥ (Pi.single 0 1 : Fin (d + 1) → ℕ)) i + z i) + _ = _
      rw [mulVec_single_zero]
    refine ⟨?_, fun i => ?_, ?_⟩
    · show EntryLe (matW (tM d m) (2 :: 1 :: (W ++ [0]))) (matW (tM d m) (1 :: (W ++ [2])))
      rw [matW_cons, matW_cons, matW_append, matW_single, matW_cons, matW_append, matW_single]
      show EntryLe (1 * (2 • 1 * (matW (tM d m) W * 1))) (2 • 1 * (matW (tM d m) W * 1))
      rw [one_mul]
      exact EntryLe.refl _
    · show wvec (tI d m c) (2 :: 1 :: (W ++ [0])) i ≤ wvec (tI d m c) (1 :: (W ++ [2])) i
      rw [hl, hr, hcol]
      by_cases hi : i = 0
      · subst hi
        rw [Pi.single_eq_same, Pi.single_eq_same, if_pos rfl]
        omega
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, if_neg hi]
        omega
    · show wvec (tI d m c) (2 :: 1 :: (W ++ [0])) 0 < wvec (tI d m c) (1 :: (W ++ [2])) 0
      rw [hl, hr, hcol, Pi.single_eq_same, Pi.single_eq_same, if_pos rfl]
      omega

theorem dn_eqR {u v : List ℕ} (h : matW (tM d m) u = matW (tM d m) v) (hu : wvec (tI d m c) u = 0)
    (hv : wvec (tI d m c) v = 0) (h0 : matW (tM d m) u 0 0 = 1) : ∀ ρ ∈ eqR u v, Dn (tI d m c) ρ.1 ρ.2 := by
  have key : ∀ x y : List ℕ, matW (tM d m) x = matW (tM d m) y → wvec (tI d m c) x = 0 →
      wvec (tI d m c) y = 0 → matW (tM d m) x 0 0 = 1 → Dn (tI d m c) (x ++ [0]) y := by
    intro x y hxy hx hy h1
    have h2 : ∀ i, wvec (tI d m c) (x ++ [0]) i = matW (tM d m) x i 0 * 1 := fun i => by
      rw [wvec_append, hx, add_zero, wvec_one]
      exact mulVec_single_zero _ 1 i
    refine ⟨?_, fun i => ?_, ?_⟩
    · show EntryLe (matW (tM d m) y) (matW (tM d m) (x ++ [0]))
      rw [matW_append, matW_single, ← hxy]
      show EntryLe _ (matW (tM d m) x * 1)
      rw [mul_one]
      exact EntryLe.refl _
    · rw [hy]
      exact Nat.zero_le _
    · rw [hy, h2, h1]
      exact one_pos
  intro ρ hρ
  simp only [eqR, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl
  · exact key u v h hu hv h0
  · exact key v u h.symm hv hu (by rw [← h, h0])

/-- The rules of the projections. -/
theorem dn_chR {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ d) : ∀ ρ ∈ chR d i, Dn (tI d m c) ρ.1 ρ.2 := by
  have p1 := matW_pw (d := d) (m := m) h1 (by omega)
  have p2 := matW_pw (d := d) (m := m) (i := i + 1) (by omega) (by omega)
  have w1 := wvec_pw (d := d) (m := m) (c := c) h1
  have w2 := wvec_pw (d := d) (m := m) (c := c) (i := i + 1) (by omega)
  have hz : mapMat (prj d i) 0 0 = 1 := by
    show (if (0 : Fin (d + 1)) = prj d i 0 then 1 else 0) = 1
    rw [prj_zero, if_pos rfl]
  have app : ∀ {x y : List ℕ}, wvec (tI d m c) x = 0 → wvec (tI d m c) y = 0 → wvec (tI d m c) (x ++ y) = 0 :=
    fun hx hy => by rw [wvec_append, hx, hy, Matrix.mulVec_zero, add_zero]
  intro ρ hρ
  rcases List.mem_cons.1 hρ with rfl | hρ
  · refine ⟨?_, ?_, ?_⟩
    · show EntryLe (matW (tM d m) (pw d i)) (matW (tM d m) [5])
      rw [p1, matW_single]
      exact map_le_qM i
    · intro k
      rw [w1]
      exact Nat.zero_le _
    · rw [w1, wvec_one]
      show 0 < (Pi.single 0 2 : Fin (d + 1) → ℕ) 0
      rw [Pi.single_eq_same]
      exact two_pos
  rcases List.mem_cons.1 hρ with rfl | hρ
  · -- the rule for the step from `i + 1` to `i`
    obtain ⟨a, ha⟩ : ∃ a, a = rep (pw d (i + 1)) (d + 1) := ⟨_, rfl⟩
    obtain ⟨tv, htv⟩ : ∃ tv : Fin (d + 1) → ℕ, tv = fun j => if j = 0 then 0 else 1 := ⟨_, rfl⟩
    have a1 : matW (tM d m) a = mapMat (prj d (i + 1)) := by
      rw [ha]
      exact matW_rep_pw (by omega) (by omega) d
    have a2 : wvec (tI d m c) a = 0 := by
      rw [ha]
      exact wvec_rep w2 _
    have t2 : wvec (tI d m c) [4] = tv := by
      rw [wvec_one, htv]
      rfl
    have e1 : mapMat (prj d (i + 1)) * (mapMat (prj d i) * mapMat (prj d (i + 1))) = mapMat (prj d i) := by
      rw [mapMat_mul, mapMat_mul, prj_comp_left (Nat.le_succ i), prj_comp_right (Nat.le_succ i)]
    have hl : wvec (tI d m c) (3 :: (a ++ [4])) = (sM d * mapMat (prj d (i + 1))) *ᵥ tv := by
      show sM d *ᵥ wvec (tI d m c) (a ++ [4]) + 0 = _
      rw [add_zero, wvec_append, a2, add_zero, t2, Matrix.mulVec_mulVec, lmat_tI, a1]
    have hr : wvec (tI d m c) (3 :: (a ++ (pw d i ++ (a ++ [4])))) = (sM d * mapMat (prj d i)) *ᵥ tv := by
      show sM d *ᵥ wvec (tI d m c) (a ++ (pw d i ++ (a ++ [4]))) + 0 = _
      rw [add_zero, wvec_append _ a, wvec_append _ (pw d i), wvec_append _ a, a2, w1, add_zero, add_zero, add_zero,
        t2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, lmat_tI, a1, p1, mul_assoc,
        mul_assoc, e1]
    have hent : ∀ k j, (sM d * mapMat (prj d i)) k j ≤ (sM d * mapMat (prj d (i + 1))) k j := fun k j => by
      rw [mul_mapMat, mul_mapMat]
      by_cases h3 : (j : ℕ) < i
      · rw [prj_lt h3, prj_lt (by omega)]
      · rw [prj_ge h3]
        by_cases h4 : (j : ℕ) < i + 1
        · rw [prj_lt h4]
          show (if k = 0 then 1 else if k = 0 then 2 else 0) ≤ if k = j then 1 else if k = 0 then 2 else 0
          split_ifs <;> omega
        · rw [prj_ge h4]
    show Dn (tI d m c) (3 :: (rep (pw d (i + 1)) (d + 1) ++ [4]))
      (3 :: (rep (pw d (i + 1)) (d + 1) ++ (pw d i ++ (rep (pw d (i + 1)) (d + 1) ++ [4]))))
    rw [← ha]
    refine ⟨?_, fun k => ?_, ?_⟩
    · show EntryLe (matW (tM d m) (3 :: (a ++ (pw d i ++ (a ++ [4]))))) (matW (tM d m) (3 :: (a ++ [4])))
      rw [matW_cons, matW_append, matW_append, matW_append, matW_single, matW_cons, matW_append, matW_single, a1,
        p1]
      show EntryLe (sM d * (mapMat (prj d (i + 1)) * (mapMat (prj d i) * (mapMat (prj d (i + 1)) * 1))))
        (sM d * (mapMat (prj d (i + 1)) * 1))
      rw [mul_one, e1]
      exact hent
    · rw [hl, hr]
      exact mulVec_le hent (fun _ => le_rfl) k
    · rw [hl, hr]
      have hi : i < d + 1 := by omega
      refine Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_right _ (hent 0 j))
        ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
      have h3 : (⟨i, hi⟩ : Fin (d + 1)) ≠ 0 := fun h => by
        have h4 := congrArg Fin.val h
        simp only [Fin.val_zero] at h4
        omega
      rw [mul_mapMat, mul_mapMat, prj_ge (lt_irrefl i), prj_lt (Nat.lt_succ_self i), htv]
      show (if (0 : Fin (d + 1)) = 0 then 1 else if (0 : Fin (d + 1)) = 0 then 2 else 0) *
        (if (⟨i, hi⟩ : Fin (d + 1)) = 0 then 0 else 1) <
        (if (0 : Fin (d + 1)) = ⟨i, hi⟩ then 1 else if (0 : Fin (d + 1)) = 0 then 2 else 0) *
          (if (⟨i, hi⟩ : Fin (d + 1)) = 0 then 0 else 1)
      rw [if_pos rfl, if_neg h3, if_neg h3.symm, if_pos rfl]
      omega
  rcases List.mem_append.1 hρ with hρ | hρ
  · refine dn_eqR ?_ (app w1 w1) w1 ?_ ρ hρ
    · rw [matW_append, p1, prj_idem]
    · rw [matW_append, p1, prj_idem, hz]
  rcases List.mem_append.1 hρ with hρ | hρ
  · refine dn_eqR ?_ (app w1 w2) w1 ?_ ρ hρ
    · rw [matW_append, p1, p2, mapMat_mul, prj_comp_left (Nat.le_succ i)]
    · rw [matW_append, p1, p2, mapMat_mul, prj_comp_left (Nat.le_succ i), hz]
  · refine dn_eqR ?_ (app w2 w1) w1 ?_ ρ hρ
    · rw [matW_append, p1, p2, mapMat_mul, prj_comp_right (Nat.le_succ i)]
    · rw [matW_append, p1, p2, mapMat_mul, prj_comp_right (Nat.le_succ i), hz]

/-- The values of the words with the projection in front of each letter. -/
theorem eval_thr_model (W : List ℕ) (α : Unit → Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    (tI d m c).eval α (strT (thr (piW d) (cX d) W)) i = if i = 0 then linVal m c W (∑ j, α () j) else 0 := by
  have hπ : ∀ i j, matW (lmat (tI d m c)) (piW d) i j =
      (Pi.single 0 1 : Fin (d + 1) → ℕ) i * (fun _ => 1 : Fin (d + 1) → ℕ) j := fun i j => by
    rw [lmat_tI, piW, show 2 * (d + 1) = (2 * d + 1) + 1 by ring, matW_rep_pw le_rfl (by omega), mul_one]
    show (if i = prj d 1 j then 1 else 0) = _
    have h1 : prj d 1 j = 0 := by
      by_cases h : (j : ℕ) < 1
      · rw [prj_lt h]
        exact Fin.ext (by
          show (j : ℕ) = 0
          omega)
      · exact prj_ge h
    rw [h1]
    by_cases hi : i = 0
    · rw [if_pos hi, hi, Pi.single_eq_same]
    · rw [if_neg hi, Pi.single_eq_of_ne hi]
  have hw : wvec (tI d m c) (piW d) = 0 := wvec_rep (wvec_pw le_rfl) _
  have hm : (fun x => ∑ j, (fun _ => 1 : Fin (d + 1) → ℕ) j *
      (lmat (tI d m c) (cX d x) *ᵥ (Pi.single 0 1 : Fin (d + 1) → ℕ)) j) = m := by
    funext x
    rw [lmat_tI, tM_x, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      Finset.sum_eq_single 0 (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h]
    · rw [one_mul, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [one_mul, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
  have hc : (fun x => ∑ j, (fun _ => 1 : Fin (d + 1) → ℕ) j *
      ((lmat (tI d m c) (cX d x) *ᵥ wvec (tI d m c) (piW d)) j + lvec (tI d m c) (cX d x) j)) = c := by
    funext x
    rw [hw, Matrix.mulVec_zero, lvec_tI, tC_x,
      Finset.sum_eq_single 0 (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ _) h]
    · rw [one_mul, Pi.zero_apply, zero_add, Pi.single_eq_same]
    · rw [one_mul, Pi.zero_apply, zero_add, Pi.single_eq_of_ne hj]
  have h1 := eval_thr hπ (cX d) W α i
  rw [hm, hc, hw, Pi.zero_apply, add_zero] at h1
  rw [h1]
  have h2 : ∑ j, (fun _ => 1 : Fin (d + 1) → ℕ) j * α () j = ∑ j, α () j :=
    Finset.sum_congr rfl fun j _ => one_mul _
  rw [h2]
  by_cases hi : i = 0
  · rw [if_pos hi, hi, Pi.single_eq_same, one_mul]
  · rw [if_neg hi, Pi.single_eq_of_ne hi, zero_mul]

theorem dn_of_mem {rs : List (List ℕ × List ℕ)} {ρ : List ℕ × List ℕ} (h : ρ ∈ liftSys d rs) :
    Dn (tI d m c) ρ.1 ρ.2 ∨ ∃ r ∈ rs, ρ = (thr (piW d) (cX d) r.1, thr (piW d) (cX d) r.2) := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl (dn_fixR ρ h)
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, hi, h⟩ := List.mem_flatMap.1 h
    have h1 := List.mem_range.1 hi
    exact Or.inl (dn_chR (by omega) (by omega) ρ h)
  · obtain ⟨r, hr, h⟩ := List.mem_map.1 h
    exact Or.inr ⟨r, hr, h.symm⟩

/-- Linear functions that orient the small system give an interpretation of dimension `d + 1` that
orients the larger system for each set `J` that contains the first coordinate. -/
theorem lift_orients {rs : List (List ℕ × List ℕ)}
    (h : ∀ ρ ∈ rs, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x) {J : Set (Fin (d + 1))}
    (hJ : (0 : Fin (d + 1)) ∈ J) : ∀ ρ ∈ liftSys d rs, (tI d m c).Orients J 1 (strT ρ.1) (strT ρ.2) := by
  intro ρ hρ α
  have key : (∀ i, (tI d m c).eval α (strT ρ.2) i ≤ (tI d m c).eval α (strT ρ.1) i) ∧
      (tI d m c).eval α (strT ρ.2) 0 < (tI d m c).eval α (strT ρ.1) 0 := by
    rcases dn_of_mem (m := m) (c := c) hρ with h1 | ⟨r, hr, rfl⟩
    · exact h1.eval α
    · have h2 := h r hr (∑ j, α () j)
      refine ⟨fun i => ?_, ?_⟩
      · rw [eval_thr_model, eval_thr_model]
        split_ifs
        · exact h2.le
        · exact le_rfl
      · rw [eval_thr_model, eval_thr_model, if_pos rfl, if_pos rfl]
        exact h2
  exact ⟨key.1, 0, hJ, key.2⟩

/-- Monotone. -/
theorem lift_monotone (hm : ∀ x, 1 ≤ m x) {J : Set (Fin (d + 1))} (hJ : (0 : Fin (d + 1)) ∈ J) :
    (tI d m c).IsMonotone J := by
  have key : ∀ a (i : Fin (d + 1)), 1 ≤ tM d m a i i ∨ 1 ≤ tM d m a 0 i := by
    intro a i
    have one : 1 ≤ (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i i := by rw [Matrix.one_apply_eq]
    unfold tM
    split_ifs with h1 h2 h3 h4 h5 h6 h7
    · exact Or.inl one
    · refine Or.inl ?_
      show 1 ≤ 2 • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i i
      rw [Matrix.one_apply_eq, smul_eq_mul]
      omega
    · exact Or.inl one
    · refine Or.inl ?_
      show 1 ≤ if i = i then 1 else if i = 0 then 2 else 0
      rw [if_pos rfl]
    · exact Or.inl one
    · refine Or.inl ?_
      show 1 ≤ if i = i then 1 else if i = 0 then 1 else 0
      rw [if_pos rfl]
    · by_cases h : (i : ℕ) < a - 5
      · refine Or.inl ?_
        show 1 ≤ if i = prj d (a - 5) i then 1 else 0
        rw [prj_lt h, if_pos rfl]
      · refine Or.inr ?_
        show 1 ≤ if 0 = prj d (a - 5) i then 1 else 0
        rw [prj_ge h, if_pos rfl]
    · refine Or.inl ?_
      show 1 ≤ m (a - (d + 6)) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i i
      rw [Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact hm _
  intro a p i hi
  rcases key a i with h | h
  · exact ⟨i, hi, h⟩
  · exact ⟨0, hJ, h⟩

end Model

/-! ## A permutation of the coordinates -/

section Reindex

variable {R : Type*} [CommSemiring R] {D : ℕ}

/-- The same interpretation with the coordinates in another order. -/
def Interpretation.reidx (I : Interpretation R strSig D) (σ : Equiv.Perm (Fin D)) : Interpretation R strSig D :=
  ⟨fun a p => (I.mat a p).submatrix σ σ, fun a => I.const a ∘ σ⟩

theorem eval_reidx (I : Interpretation R strSig D) (σ : Equiv.Perm (Fin D)) (α : Unit → Fin D → R)
    (w : List ℕ) : (I.reidx σ).eval α (strT w) = I.eval (fun u => α u ∘ σ.symm) (strT w) ∘ σ := by
  induction w with
  | nil =>
    show α () = (α () ∘ σ.symm) ∘ σ
    funext i
    show α () i = α () (σ.symm (σ i))
    rw [Equiv.symm_apply_apply]
  | cons a w ih =>
    rw [eval_strT_cons, eval_strT_cons, ih]
    show ((lmat I a).submatrix σ σ) *ᵥ _ + lvec I a ∘ σ = _
    rw [Matrix.submatrix_mulVec_equiv]
    funext i
    show (lmat I a *ᵥ ((I.eval (fun u => α u ∘ σ.symm) (strT w) ∘ σ) ∘ σ.symm)) (σ i) + lvec I a (σ i) = _
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    rfl

theorem orients_reidx [LE R] {I : Interpretation R strSig D} {σ : Equiv.Perm (Fin D)} {J : Set (Fin D)}
    {δ : R}
    {l r : List ℕ} (h : I.Orients {i | σ.symm i ∈ J} δ (strT l) (strT r)) :
    (I.reidx σ).Orients J δ (strT l) (strT r) := fun α => by
  rw [eval_reidx, eval_reidx]
  obtain ⟨h1, i, hi, h2⟩ := h fun u => α u ∘ σ.symm
  refine ⟨fun i => h1 (σ i), σ.symm i, hi, ?_⟩
  show I.eval _ (strT r) (σ (σ.symm i)) + δ ≤ I.eval _ (strT l) (σ (σ.symm i))
  rw [Equiv.apply_symm_apply]
  exact h2

theorem monotone_reidx [LE R] {I : Interpretation R strSig D} {σ : Equiv.Perm (Fin D)} {J : Set (Fin D)}
    (h : I.IsMonotone {i | σ.symm i ∈ J}) : (I.reidx σ).IsMonotone J := fun a p i hi => by
  obtain ⟨j, hj, h1⟩ := h a p (σ i) (by
    show σ.symm (σ i) ∈ J
    rwa [Equiv.symm_apply_apply])
  refine ⟨σ.symm j, hj, ?_⟩
  show 1 ≤ I.mat a p (σ (σ.symm j)) (σ i)
  rw [Equiv.apply_symm_apply]
  exact h1

/-- For each nonempty set `J` of coordinates, linear functions with positive leading coefficients
that orient the small system give a monotone interpretation of dimension `d + 1` that orients the larger
system. -/
theorem lift_of_linear {d : ℕ} {rs : List (List ℕ × List ℕ)} (h : LinOriented rs) {J : Set (Fin (d + 1))}
    (hJ : J.Nonempty) : ∃ I : Interpretation ℕ strSig (d + 1), I.IsMonotone J ∧
      ∀ ρ ∈ liftSys d rs, I.Orients J 1 (strT ρ.1) (strT ρ.2) := by
  obtain ⟨m, c, hm, h⟩ := h
  obtain ⟨j, hj⟩ := hJ
  have h0 : (0 : Fin (d + 1)) ∈ {i | (Equiv.swap 0 j).symm i ∈ J} := by
    show (Equiv.swap 0 j).symm 0 ∈ J
    rwa [Equiv.symm_swap, Equiv.swap_apply_left]
  exact ⟨(tI d m c).reidx (Equiv.swap 0 j), monotone_reidx (lift_monotone hm h0),
    fun ρ hρ => orients_reidx (lift_orients h h0 ρ hρ)⟩

end Reindex

/-! ## Termination -/

section Terminates

variable {d : ℕ}

/-- The word of the letters of the small system. -/
def erase (d : ℕ) (w : List ℕ) : List ℕ := w.flatMap fun a => if d + 6 ≤ a then [a - (d + 6)] else []

theorem erase_append (u v : List ℕ) : erase d (u ++ v) = erase d u ++ erase d v := List.flatMap_append

theorem erase_small {w : List ℕ} (h : ∀ a ∈ w, a < d + 6) : erase d w = [] := by
  unfold erase
  rw [List.flatMap_eq_nil_iff]
  intro a ha
  rw [if_neg (not_le.2 (h a ha))]

theorem erase_thr (W : List ℕ) : erase d (thr (piW d) (cX d) W) = W := by
  have hπ : erase d (piW d) = [] := erase_small fun a ha => by
    have h1 := mem_rep ha
    unfold pw at h1
    split_ifs at h1 with h2
    · rw [List.mem_singleton.1 h1]
      omega
    · exact absurd h1 List.not_mem_nil
  induction W with
  | nil => rw [thr_nil, hπ]
  | cons x W ih =>
    rw [thr_cons, erase_append, hπ, List.nil_append]
    show (if d + 6 ≤ cX d x then [cX d x - (d + 6)] else []) ++ erase d (thr (piW d) (cX d) W) = x :: W
    rw [ih, if_pos (by unfold cX; omega), cX, Nat.add_sub_cancel_left]
    rfl

theorem pw_small {i : ℕ} : ∀ a ∈ pw d i, a < d + 6 := fun a ha => by
  unfold pw at ha
  split_ifs at ha with h
  · rw [List.mem_singleton.1 ha]
    omega
  · exact absurd ha List.not_mem_nil

theorem small_nil : ∀ a ∈ ([] : List ℕ), a < d + 6 := fun _ ha => absurd ha List.not_mem_nil

theorem small_cons {b : ℕ} {w : List ℕ} (hb : b < d + 6) (h : ∀ a ∈ w, a < d + 6) :
    ∀ a ∈ b :: w, a < d + 6 := fun a ha => by
  rcases List.mem_cons.1 ha with rfl | ha
  · exact hb
  · exact h a ha

theorem small_append {u w : List ℕ} (hu : ∀ a ∈ u, a < d + 6) (hw : ∀ a ∈ w, a < d + 6) :
    ∀ a ∈ u ++ w, a < d + 6 := fun a ha => (List.mem_append.1 ha).elim (hu a) (hw a)

theorem erase_fixed {ρ : List ℕ × List ℕ}
    (h : ρ ∈ fixR d ∨ ρ ∈ (List.range d).flatMap fun i => chR d (i + 1)) :
    erase d ρ.1 = [] ∧ erase d ρ.2 = [] := by
  have rp : ∀ (i n : ℕ), ∀ a ∈ rep (pw d i) n, a < d + 6 := fun i n a ha => pw_small a (mem_rep ha)
  have r5 : ∀ n, ∀ a ∈ rep [5] n, a < d + 6 := fun n a ha => by
    rw [List.mem_singleton.1 (mem_rep ha)]
    omega
  have small : (∀ a ∈ ρ.1, a < d + 6) ∧ ∀ a ∈ ρ.2, a < d + 6 := by
    rcases h with h | h
    · simp only [fixR, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨small_cons (by omega) small_nil, small_nil⟩
      · exact ⟨small_cons (by omega) small_nil, small_cons (by omega) small_nil⟩
      · exact ⟨small_cons (by omega) small_nil, small_nil⟩
      · exact ⟨small_cons (by omega) small_nil, small_nil⟩
      · exact ⟨small_cons (by omega) small_nil, small_nil⟩
      · exact ⟨small_cons (by omega) (small_append (r5 _) (small_cons (by omega) small_nil)),
          small_cons (by omega) (small_cons (by omega) (small_append (r5 _) (small_cons (by omega) small_nil)))⟩
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.1 h
      have s4 : ∀ a ∈ rep (pw d (i + 1 + 1)) (d + 1) ++ [4], a < d + 6 :=
        small_append (rp _ _) (small_cons (by omega) small_nil)
      have e1 : ∀ {u v : List ℕ}, (∀ a ∈ u, a < d + 6) → (∀ a ∈ v, a < d + 6) → ∀ ρ ∈ eqR u v,
          (∀ a ∈ ρ.1, a < d + 6) ∧ ∀ a ∈ ρ.2, a < d + 6 := fun hu hv ρ hρ => by
        rcases List.mem_cons.1 hρ with rfl | hρ
        · exact ⟨small_append hu (small_cons (by omega) small_nil), hv⟩
        · rw [List.mem_singleton.1 hρ]
          exact ⟨small_append hv (small_cons (by omega) small_nil), hu⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨small_cons (by omega) small_nil, pw_small⟩
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨small_cons (by omega) s4, small_cons (by omega) (small_append (rp _ _) (small_append pw_small s4))⟩
      rcases List.mem_append.1 h with h | h
      · exact e1 (small_append pw_small pw_small) pw_small _ h
      rcases List.mem_append.1 h with h | h
      · exact e1 (small_append pw_small pw_small) pw_small _ h
      · exact e1 (small_append pw_small pw_small) pw_small _ h
  exact ⟨erase_small small.1, erase_small small.2⟩

/-- A drop at the first coordinate stays in each context. -/
theorem drop_ctx {I : Interpretation ℕ strSig (d + 1)} (h0 : ∀ a, 1 ≤ lmat I a 0 0) {y y' : Fin (d + 1) → ℕ}
    (h1 : ∀ i, y' i ≤ y i) (h2 : y' 0 < y 0) (x : List ℕ) :
    (∀ i, I.eval (fun _ => y') (strT x) i ≤ I.eval (fun _ => y) (strT x) i) ∧
      I.eval (fun _ => y') (strT x) 0 < I.eval (fun _ => y) (strT x) 0 := by
  induction x with
  | nil => exact ⟨h1, h2⟩
  | cons a x ih =>
    rw [eval_strT_cons, eval_strT_cons]
    exact ⟨fun i => Nat.add_le_add_right (mulVec_le (EntryLe.refl _) ih.1 i) _,
      Nat.add_lt_add_right (Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (ih.1 j))
        ⟨0, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left ih.2 (h0 a)⟩) _⟩

theorem linVal_one_zero (W : List ℕ) (x : ℕ) : linVal (fun _ => 1) (fun _ => 0) W x = x := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    show 1 * linVal (fun _ => 1) (fun _ => 0) W x + 0 = x
    rw [ih, one_mul, add_zero]

/-- The larger system terminates if the small system terminates. -/
theorem lift_terminates (d : ℕ) {rs : List (List ℕ × List ℕ)} (h : StrTerminates rs) :
    StrTerminates (liftSys d rs) := by
  obtain ⟨I, hI⟩ : ∃ I, I = tI d (fun _ => 1) fun _ => 0 := ⟨_, rfl⟩
  have h0 : ∀ a, 1 ≤ lmat I a 0 0 := fun a => by
    obtain ⟨j, hj, h1⟩ := lift_monotone (d := d) (m := fun _ => 1) (c := fun _ => 0) (fun _ => le_rfl)
      (Set.mem_singleton (0 : Fin (d + 1))) a (0 : Fin 1) 0 (Set.mem_singleton 0)
    rw [Set.mem_singleton_iff.1 hj] at h1
    rw [hI]
    exact h1
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) fun v u => StrStep rs u v)
    fun w : List ℕ => (I.eval 0 (strT w) 0, erase d w)) ?_ (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt h))
  intro v u hvu
  obtain ⟨x, y, ρ, hρ, rfl, rfl⟩ := hvu
  show Prod.Lex (· < ·) (fun v u => StrStep rs u v) (I.eval 0 (strT (x ++ (ρ.2 ++ y))) 0, erase d (x ++ (ρ.2 ++ y)))
    (I.eval 0 (strT (x ++ (ρ.1 ++ y))) 0, erase d (x ++ (ρ.1 ++ y)))
  rw [Prod.lex_def]
  rcases dn_of_mem (m := fun _ => 1) (c := fun _ => 0) hρ with h1 | ⟨r, hr, rfl⟩
  · refine Or.inl ?_
    rw [eval_strT_append, eval_strT_append _ _ x, eval_strT_append _ _ ρ.2, eval_strT_append _ _ ρ.1]
    rw [← hI] at h1
    obtain ⟨h2, h3⟩ := h1.eval fun _ => I.eval 0 (strT y)
    exact (drop_ctx h0 h2 h3 x).2
  · refine Or.inr ⟨?_, ?_⟩
    · show I.eval 0 (strT (x ++ (thr (piW d) (cX d) r.2 ++ y))) 0 =
        I.eval 0 (strT (x ++ (thr (piW d) (cX d) r.1 ++ y))) 0
      rw [eval_strT_append, eval_strT_append _ _ x, eval_strT_append _ _ (thr (piW d) (cX d) r.2),
        eval_strT_append _ _ (thr (piW d) (cX d) r.1)]
      have h2 : ∀ α, I.eval α (strT (thr (piW d) (cX d) r.2)) = I.eval α (strT (thr (piW d) (cX d) r.1)) :=
        fun α => by
        funext i
        rw [hI, eval_thr_model, eval_thr_model, linVal_one_zero, linVal_one_zero]
      rw [h2]
    · show StrStep rs (erase d (x ++ (thr (piW d) (cX d) r.1 ++ y))) (erase d (x ++ (thr (piW d) (cX d) r.2 ++ y)))
      refine ⟨erase d x, erase d y, r, hr, ?_, ?_⟩
      · rw [erase_append, erase_append, erase_thr]
      · rw [erase_append, erase_append, erase_thr]

end Terminates

/-! ## The theorem -/

section Theorem

theorem thr_primrec (d : ℕ) : Primrec (thr (piW d) (cX d)) := by
  have h1 : Primrec (cX d) := Primrec.nat_add.comp (Primrec.const (d + 6)) Primrec.id
  have h2 : Primrec fun x : ℕ => piW d ++ [cX d x] :=
    Primrec.list_append.comp (Primrec.const (piW d)) (Primrec.list_cons.comp h1 (Primrec.const []))
  exact Primrec.list_append.comp (Primrec.list_flatMap Primrec.id (h2.comp Primrec.snd).to₂)
    (Primrec.const (piW d))

/-- The map from the small system to the larger system is primitive recursive. -/
theorem liftSys_primrec (d : ℕ) : Primrec (liftSys d) := by
  have h1 : Primrec fun r : List ℕ × List ℕ => (thr (piW d) (cX d) r.1, thr (piW d) (cX d) r.2) :=
    Primrec.pair ((thr_primrec d).comp Primrec.fst) ((thr_primrec d).comp Primrec.snd)
  exact Primrec.list_append.comp (Primrec.const (fixR d))
    (Primrec.list_append.comp (Primrec.const ((List.range d).flatMap fun i => chR d (i + 1)))
      (Primrec.list_map Primrec.id (h1.comp Primrec.snd).to₂))

/-- String rewriting in a fixed dimension. The hypothesis is Matiyasevich's theorem. Let `d + 1` be a
dimension and `J` a nonempty set of coordinates. Let `X` be a property of finite string rewriting systems that
holds if a monotone interpretation for `J` over the natural numbers orients all rules with the step one, and
that implies an orientation of all rules by some interpretation of the dimension, for some set of strict
coordinates and some step. No computable function gives the right answer for `X` on every terminating
system. -/
theorem not_computable_strings_dim (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) (d : ℕ)
    {J : Set (Fin (d + 1))} (hJ : J.Nonempty) {X : List (List ℕ × List ℕ) → Prop}
    (h1 : ∀ rs, (∃ I : Interpretation ℕ strSig (d + 1), I.IsMonotone J ∧
      ∀ ρ ∈ rs, I.Orients J 1 (strT ρ.1) (strT ρ.2)) → X rs)
    (h2 : ∀ rs, X rs → ∃ (J : Set (Fin (d + 1))) (δ : ℕ), 0 < δ ∧
      ∃ I : Interpretation ℕ strSig (d + 1), ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ X rs) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (liftSys d (linSys (chainE p))),
    hf.comp ((liftSys_primrec d).comp (linSys_primrec.comp chainE_primrec)).to_comp, ?_⟩)
  funext p
  have ht := lift_terminates d (linSys_terminates (allV_pos fun _ => le_rfl) (chainE_plus p))
  refine propext ⟨fun hs => (h _ ht).2 (h1 _ (lift_of_linear ((linSys_iff _).2.2 ((chainE_solvable p).2 hs)) hJ)),
    fun hf' => ?_⟩
  obtain ⟨J', δ, hδ, I, ho⟩ := h2 _ ((h _ ht).1 hf')
  exact (chainE_solvable p).1 ((linSys_iff _).1.1 (linear_of_lift hδ ho))

end Theorem

end ObservationBoundary.Meta.MatrixTermination
