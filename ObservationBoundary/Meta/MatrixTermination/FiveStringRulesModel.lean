/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.FiveStringRules
import ObservationBoundary.Meta.MatrixTermination.ThreeStringRules

set_option autoImplicit false

/-!
# Five string rules for the matrices of each dimension

The converse of `FiveStringRules.lean`: linear functions with positive slopes that orient a given system give a
monotone interpretation of the dimension `d + 1` for the system with three more rules. The letter `t` has the
upper triangular matrix with all entries one, and the letter `e` adds one at the first and at the last
coordinate. The difference of the vectors of the words `A` and `B` loses its last coordinate with each step, so
after `d` steps it is a positive multiple of the first unit vector.

With the word of all letters in front of the first rule, linear functions with the slope zero orient nothing.
So for each nonempty system with `r` rules there is a system with `r + 3` rules that has a matrix interpretation
of the dimension `d + 1` if and only if linear functions with positive slopes orient the given system. The two
rules of a list of equations give five rules.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Idempotent iterates -/

section Idempotent

theorem exists_idem_iterate {α : Type*} [Finite α] (f : α → α) :
    ∃ n, 1 ≤ n ∧ ∀ i, f^[n] (f^[n] i) = f^[n] i := by
  obtain ⟨a, b, hab, h⟩ : ∃ a b, a < b ∧ f^[a] = f^[b] := by
    obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n]
    rcases lt_or_gt_of_ne hab with h1 | h1
    · exact ⟨a, b, h1, h⟩
    · exact ⟨b, a, h1, h.symm⟩
  obtain ⟨p, rfl⟩ : ∃ p, b = a + p := ⟨b - a, by omega⟩
  have h1 : ∀ k, f^[a + k + p] = f^[a + k] := fun k => by
    rw [show a + k + p = k + (a + p) by ring, Function.iterate_add, ← h, ← Function.iterate_add, add_comm k a]
  have h2 : ∀ l k, f^[a + k + l * p] = f^[a + k] := by
    intro l
    induction l with
    | zero =>
      intro k
      rw [Nat.zero_mul, Nat.add_zero]
    | succ l ih =>
      intro k
      rw [show a + k + (l + 1) * p = a + (k + l * p) + p by ring, h1, ← Nat.add_assoc, ih]
  have h3 : a ≤ (a + 1) * p := by
    have h4 : (a + 1) * 1 ≤ (a + 1) * p := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨k, hk⟩ : ∃ k, (a + 1) * p = a + k := ⟨(a + 1) * p - a, by omega⟩
  refine ⟨(a + 1) * p, Nat.mul_pos (Nat.succ_pos a) (by omega), fun i => ?_⟩
  rw [← Function.iterate_add_apply]
  have h4 := h2 (a + 1) k
  rw [← hk] at h4
  rw [h4]

theorem iterate_idem {α : Type*} {g : α → α} (h : ∀ i, g (g i) = g i) : ∀ k i, g^[k + 1] i = g i := by
  intro k
  induction k with
  | zero => exact fun i => rfl
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply, ih, h]

/-- One number for all functions on a finite set. -/
theorem exists_idem_all (α : Type*) [Fintype α] [DecidableEq α] :
    ∃ m, 1 ≤ m ∧ ∀ (f : α → α) i, f^[m] (f^[m] i) = f^[m] i := by
  choose n hn h using fun f : α → α => exists_idem_iterate f
  refine ⟨∏ f, n f, Nat.succ_le_of_lt (Finset.prod_pos fun f _ => hn f), fun f i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ f)
  have h0 : 0 < ∏ f, n f := Finset.prod_pos fun f _ => hn f
  rw [hk] at h0 ⊢
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by
    have := Nat.pos_of_mul_pos_left h0
    omega⟩
  rw [Function.iterate_mul, iterate_idem (h f), iterate_idem (h f), h f]

end Idempotent

/-! ## Upper triangular matrices -/

section Triangular

variable {d : ℕ}

/-- Ones on the diagonal, zeros below the diagonal and positive entries above the diagonal. -/
structure Upper (N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) : Prop where
  diag : ∀ i, N i i = 1
  low : ∀ i j, j < i → N i j = 0
  up : ∀ i j, i < j → 1 ≤ N i j

/-- The matrix of the letter `t`. -/
def upT (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ := Matrix.of fun i j => if i ≤ j then 1 else 0

theorem upper_upT : Upper (upT d) := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · show (if i ≤ i then 1 else 0) = 1
    rw [if_pos le_rfl]
  · show (if i ≤ j then 1 else 0) = 0
    rw [if_neg (not_le.2 h)]
  · show 1 ≤ if i ≤ j then 1 else 0
    rw [if_pos h.le]

theorem Upper.mul {N N' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ} (h : Upper N) (h' : Upper N') : Upper (N * N') := by
  have single : ∀ i j, N i i * N' i j ≤ (N * N') i j := fun i j => by
    rw [Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun k => N i k * N' k j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · rw [Matrix.mul_apply, Finset.sum_eq_single i (fun k _ hk => ?_) fun h1 => absurd (Finset.mem_univ i) h1,
      h.diag, h'.diag]
    rcases lt_or_gt_of_ne hk with h1 | h1
    · rw [h.low i k h1, zero_mul]
    · rw [h'.low k i h1, mul_zero]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : k < i
    · rw [h.low i k h1, zero_mul]
    · rw [h'.low k j (lt_of_lt_of_le hij (not_lt.1 h1)), mul_zero]
  · refine le_trans ?_ (single i j)
    rw [h.diag, one_mul]
    exact h'.up i j hij

theorem Upper.pow {N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ} (h : Upper N) (n : ℕ) : Upper (N ^ (n + 1)) := by
  induction n with
  | zero =>
    rw [zero_add, pow_one]
    exact h
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul h

theorem Upper.pow_ge {N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ} (h : Upper N) {i j : Fin (d + 1)} (hij : i < j)
    (n : ℕ) : n ≤ (N ^ n) i j := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 : (N ^ n) i i = 1 := by
      cases n with
      | zero => rw [pow_zero, Matrix.one_apply_eq]
      | succ n => exact (h.pow n).diag i
    rw [pow_succ, Matrix.mul_apply]
    have h2 : ∑ k ∈ ({i, j} : Finset (Fin (d + 1))), (N ^ n) i k * N k j ≤ ∑ k, (N ^ n) i k * N k j :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hij.ne, h1, h.diag, one_mul, mul_one] at h2
    have h3 := h.up i j hij
    omega

theorem Upper.single {N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ} (h : Upper N) (s : ℕ) :
    N *ᵥ (Pi.single 0 s : Fin (d + 1) → ℕ) = Pi.single 0 s := by
  funext i
  rw [mulVec_single_zero]
  by_cases hi : i = 0
  · rw [hi, h.diag, one_mul, Pi.single_eq_same]
  · rw [h.low i 0 (Fin.pos_of_ne_zero hi), zero_mul, Pi.single_eq_of_ne hi]

theorem Upper.ge {N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ} (h : Upper N) (v : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    v i ≤ (N *ᵥ v) i := by
  have h1 := entry_mul_le N v i i
  rwa [h.diag, one_mul] at h1

end Triangular

/-! ## The interpretation -/

section Model

variable (d b : ℕ) (m c : ℕ → ℕ)

/-- The vector of the letter `e`: one at the first and at the last coordinate. -/
def zV : Fin (d + 1) → ℕ := fun i => if i = 0 ∨ i = Fin.last d then 1 else 0

/-- The matrices of the letters `e`, `t`, `a`, `p` and of the letters of the given system. -/
def vM (a : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ :=
  if a = 0 then 1 else if a = 1 then upT d else if a = 2 then Matrix.diagonal fun i => b ^ (d + 1 - (i : ℕ)) else
    if a = 3 then Matrix.of fun i _ => if i = 0 then 1 else 0 else m (a - 4) • 1

/-- The vectors of the letters. -/
def vC (a : ℕ) : Fin (d + 1) → ℕ :=
  if a = 0 then zV d else if a = 1 then 0 else if a = 2 then 0 else if a = 3 then 0 else Pi.single 0 (c (a - 4))

/-- The interpretation of the dimension `d + 1`. -/
def vI : Interpretation ℕ strSig (d + 1) := ⟨fun a _ => vM d b m a, fun a => vC d c a⟩

variable {d b m c}

theorem vM_x (x : ℕ) : vM d b m (cx4 x) = m x • 1 := by
  unfold vM cx4
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

theorem vC_x (x : ℕ) : vC d c (cx4 x) = Pi.single 0 (c x) := by
  unfold vC cx4
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

theorem ev_e (v : Fin (d + 1) → ℕ) : evW (vI d b m c) [0] v = v + zV d := by
  unfold evW
  rw [matW_single, wvec_one]
  show (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) *ᵥ v + zV d = _
  rw [Matrix.one_mulVec]

theorem ev_t (v : Fin (d + 1) → ℕ) : evW (vI d b m c) [1] v = upT d *ᵥ v := by
  unfold evW
  rw [matW_single, wvec_one]
  exact add_zero _

theorem ev_a (v : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    evW (vI d b m c) [2] v i = b ^ (d + 1 - (i : ℕ)) * v i := by
  unfold evW
  rw [matW_single, wvec_one]
  show ((Matrix.diagonal fun i : Fin (d + 1) => b ^ (d + 1 - (i : ℕ))) *ᵥ v) i + 0 = _
  rw [add_zero, Matrix.mulVec_diagonal]

theorem ev_p (v : Fin (d + 1) → ℕ) : evW (vI d b m c) [3] v = Pi.single 0 (∑ i, v i) := by
  unfold evW
  rw [matW_single, wvec_one]
  funext i
  show ∑ j, (if i = 0 then 1 else 0) * v j + 0 = _
  rw [add_zero, ← Finset.mul_sum]
  by_cases hi : i = 0
  · rw [hi, if_pos rfl, one_mul, Pi.single_eq_same]
  · rw [if_neg hi, zero_mul, Pi.single_eq_of_ne hi]

theorem ev_e_pow (n : ℕ) : ∀ v, evW (vI d b m c) (rep [0] n) v = v + n • zV d := by
  induction n with
  | zero =>
    intro v
    rw [zero_smul, add_zero]
    exact evW_nil _ v
  | succ n ih =>
    intro v
    show evW (vI d b m c) (rep [0] n ++ [0]) v = _
    rw [evW_append, ev_e, ih, succ_nsmul', add_assoc]

theorem ev_t_pow (n : ℕ) : ∀ v, evW (vI d b m c) (rep [1] n) v = upT d ^ n *ᵥ v := by
  induction n with
  | zero =>
    intro v
    rw [pow_zero, Matrix.one_mulVec]
    exact evW_nil _ v
  | succ n ih =>
    intro v
    show evW (vI d b m c) (rep [1] n ++ [1]) v = _
    rw [evW_append, ev_t, ih, Matrix.mulVec_mulVec, ← pow_succ]

/-- The function of the word `W`. -/
theorem ev_w (n : ℕ) : ∀ v, evW (vI d b m c) (wW n) v =
    (upT d ^ n * upT d ^ n) *ᵥ v + (upT d ^ n *ᵥ (n • zV d) + n • zV d) := by
  intro v
  show evW (vI d b m c) (([] ++ (rep [0] n ++ rep [1] n)) ++ (rep [0] n ++ rep [1] n)) v = _
  rw [List.nil_append, evW_append, evW_append, evW_append, ev_t_pow, ev_e_pow, ev_t_pow, ev_e_pow, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, add_assoc]

theorem ev_split (w : List ℕ) {N : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ} {n : Fin (d + 1) → ℕ}
    (h : ∀ v, evW (vI d b m c) w v = N *ᵥ v + n) (k : ℕ) :
    ∃ q, ∀ v, (evW (vI d b m c) w)^[k] v = N ^ k *ᵥ v + q := by
  induction k with
  | zero =>
    refine ⟨0, fun v => ?_⟩
    rw [pow_zero, Matrix.one_mulVec, add_zero]
    rfl
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨N *ᵥ q + n, fun v => ?_⟩
    rw [Function.iterate_succ_apply', hq, h, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', add_assoc]

/-- A rule lowers the first coordinate and raises no coordinate. -/
def Lowers (I : Interpretation ℕ strSig (d + 1)) (l r : List ℕ) : Prop :=
  ∀ v, (∀ i, evW I r v i ≤ evW I l v i) ∧ evW I r v 0 < evW I l v 0

/-- The difference of the vectors of the words `A` and `B` after `j` steps, for the matrix `M` of `W`. -/
def dl (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) (n : ℕ) : ℕ → Fin (d + 1) → ℕ
  | 0 => n • zV d
  | j + 1 => fun i => (M ^ 2 ^ j *ᵥ dl M n j) i - dl M n j i

theorem dl_facts {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ} (hM : ∀ k, 1 ≤ k → Upper (M ^ k)) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) : (∀ i : Fin (d + 1), d < (i : ℕ) + j → dl M n j i = 0 ∨ j = 0) ∧
      ∀ i : Fin (d + 1), (i : ℕ) + j = d → 1 ≤ dl M n j i := by
  induction j with
  | zero =>
    refine ⟨fun i _ => Or.inr rfl, fun i hi => ?_⟩
    have h1 : i = Fin.last d := Fin.ext (by rw [Fin.val_last]; omega)
    show 1 ≤ n * zV d i
    rw [zV, if_pos (Or.inr h1), mul_one]
    exact hn
  | succ j ih =>
    have hU := hM (2 ^ j) Nat.one_le_two_pow
    refine ⟨fun i hi => Or.inl ?_, fun i hi => ?_⟩
    · show (∑ l, (M ^ 2 ^ j) i l * dl M n j l) - dl M n j i = 0
      have h1 : ∑ l, (M ^ 2 ^ j) i l * dl M n j l = dl M n j i := by
        rw [Finset.sum_eq_single i (fun l _ hl => ?_) fun h => absurd (Finset.mem_univ i) h, hU.diag, one_mul]
        rcases lt_or_gt_of_ne hl with h2 | h2
        · rw [hU.low i l h2, zero_mul]
        · have h3 : (i : ℕ) < l := h2
          rcases ih.1 l (by omega) with h4 | h4
          · rw [h4, mul_zero]
          · have h5 := l.isLt
            omega
      rw [h1, Nat.sub_self]
    · have h1 : (i : ℕ) + 1 < d + 1 := by omega
      obtain ⟨l, hl⟩ : ∃ l : Fin (d + 1), (l : ℕ) = i + 1 := ⟨⟨i + 1, h1⟩, rfl⟩
      have h2 : i < l := by
        show (i : ℕ) < l
        omega
      have h3 := ih.2 l (by omega)
      have h4 : ∑ k ∈ ({i, l} : Finset (Fin (d + 1))), (M ^ 2 ^ j) i k * dl M n j k ≤
          ∑ k, (M ^ 2 ^ j) i k * dl M n j k := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rw [Finset.sum_pair h2.ne, hU.diag, one_mul] at h4
      have h5 := Nat.mul_le_mul (hU.up i l h2) h3
      show 1 ≤ (∑ k, (M ^ 2 ^ j) i k * dl M n j k) - dl M n j i
      omega

/-- The functions of the words `A` and `B` after `j` steps. -/
theorem ev_ab {M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ} (hM : ∀ k, 1 ≤ k → Upper (M ^ k)) {n : ℕ}
    {u : Fin (d + 1) → ℕ} (hW : ∀ v, evW (vI d b m c) (wW n) v = M *ᵥ v + u) (j : ℕ) :
    ∃ β, (∀ v, evW (vI d b m c) (abW n j).2 v = M ^ 2 ^ j *ᵥ v + β) ∧
      ∀ v, evW (vI d b m c) (abW n j).1 v = M ^ 2 ^ j *ᵥ v + β + dl M n j := by
  induction j with
  | zero =>
    refine ⟨u, fun v => ?_, fun v => ?_⟩
    · rw [pow_zero, pow_one]
      exact hW v
    · show evW (vI d b m c) (gW n ++ wW n) v = M ^ 2 ^ 0 *ᵥ v + u + n • zV d
      rw [evW_append, hW, gW, ev_e_pow, pow_zero, pow_one]
  | succ j ih =>
    obtain ⟨β, h1, h2⟩ := ih
    have hU := hM (2 ^ j) Nat.one_le_two_pow
    have e1 : M ^ 2 ^ (j + 1) = M ^ 2 ^ j * M ^ 2 ^ j := by rw [← pow_add, pow_succ]; congr 1; ring
    have e2 : M ^ 2 ^ j *ᵥ dl M n j = dl M n j + dl M n (j + 1) := by
      funext i
      show _ = dl M n j i + ((M ^ 2 ^ j *ᵥ dl M n j) i - dl M n j i)
      have h3 := hU.ge (dl M n j) i
      omega
    refine ⟨M ^ 2 ^ j *ᵥ β + β + dl M n j, fun v => ?_, fun v => ?_⟩
    · show evW (vI d b m c) ((abW n j).1 ++ (abW n j).2) v = _
      rw [evW_append, h1, h2, e1, Matrix.mulVec_add, Matrix.mulVec_mulVec]
      simp only [add_assoc]
    · show evW (vI d b m c) ((abW n j).2 ++ (abW n j).1) v = _
      rw [evW_append, h2, h1, e1, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec, e2]
      simp only [add_assoc]
      congr 2
      rw [← add_assoc (dl M n j), ← add_assoc β, add_comm _ β, add_assoc β]

end Model

/-! ## The three rules in the interpretation -/

section Fixed

variable {d : ℕ}

/-- The three rules. For each `n >= 1` there are numbers `K` and `b` for which the interpretation lowers
the first coordinate at each of the three rules, for all functions of the other letters. -/
theorem lowers_fix (d : ℕ) {n : ℕ} (hn : 1 ≤ n) : ∃ K b, 1 ≤ b ∧ ∀ (m c : ℕ → ℕ),
    ∀ ρ ∈ fiveFix d n K, Lowers (vI d b m c) ρ.1 ρ.2 := by
  obtain ⟨T, hT⟩ : ∃ T, T = upT d ^ n := ⟨_, rfl⟩
  have uT : Upper T := by
    rw [hT, show n = (n - 1) + 1 by omega]
    exact upper_upT.pow _
  obtain ⟨M, hMT⟩ : ∃ M, M = T * T := ⟨_, rfl⟩
  have uM : Upper M := by
    rw [hMT]
    exact uT.mul uT
  have hM : ∀ k, 1 ≤ k → Upper (M ^ k) := fun k hk => by
    rw [show k = (k - 1) + 1 by omega]
    exact uM.pow _
  obtain ⟨u, hu⟩ : ∃ u, u = T *ᵥ (n • zV d) + n • zV d := ⟨_, rfl⟩
  have u1 : ∀ i, 1 ≤ u i := fun i => by
    have h1 : 1 ≤ T i (Fin.last d) := by
      rcases lt_or_eq_of_le (Fin.le_last i) with h | h
      · exact uT.up i _ h
      · rw [h, uT.diag]
    have h2 := entry_mul_le T (n • zV d) i (Fin.last d)
    have h3 : 1 ≤ (n • zV d) (Fin.last d) := by
      show 1 ≤ n * zV d (Fin.last d)
      rw [zV, if_pos (Or.inr rfl), mul_one]
      exact hn
    have h4 := Nat.mul_le_mul h1 h3
    rw [hu]
    show 1 ≤ (T *ᵥ (n • zV d)) i + (n • zV d) i
    omega
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = dl M n d 0 := ⟨_, rfl⟩
  have κ1 : 1 ≤ κ := by
    rw [hκ]
    exact (dl_facts hM hn d).2 0 (by rw [Fin.val_zero, Nat.zero_add])
  have hdl : dl M n d = Pi.single 0 κ := by
    funext i
    by_cases hi : i = 0
    · rw [hi, Pi.single_eq_same, hκ]
    · rw [Pi.single_eq_of_ne hi]
      have h1 : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
      rcases (dl_facts hM hn d).1 i (by omega) with h2 | h2
      · exact h2
      · exact absurd (Fin.ext (by have := i.isLt; rw [Fin.val_zero]; omega)) hi
  -- the numbers `b` and `K`
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ i, ∑ j, (M * M) i j + ∑ i, (M *ᵥ u + u) i + 1 := ⟨_, rfl⟩
  have b1 : 1 ≤ b := by omega
  have bM : ∀ i j, (M * M) i j ≤ b := fun i j => by
    have h1 : (M * M) i j ≤ ∑ j, (M * M) i j :=
      Finset.single_le_sum (f := fun j => (M * M) i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j, (M * M) i j ≤ ∑ i, ∑ j, (M * M) i j :=
      Finset.single_le_sum (f := fun i => ∑ j, (M * M) i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have bu : ∀ i, (M *ᵥ u + u) i < b := fun i => by
    have h1 : (M *ᵥ u + u) i ≤ ∑ i, (M *ᵥ u + u) i :=
      Finset.single_le_sum (f := fun i => (M *ᵥ u + u) i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hWall : ∀ (m c : ℕ → ℕ) v, evW (vI d b m c) (wW n) v = M *ᵥ v + u := fun m c v => by
    rw [ev_w, ← hT, ← hMT, ← hu]
  obtain ⟨q, hq⟩ := ev_split (b := b) (m := fun _ => 0) (c := fun _ => 0) (wW n) (hWall _ _) (d + 2)
  -- the vector of the power of `W` is the same for all functions of the other letters
  have hqall : ∀ (m c : ℕ → ℕ) v, (evW (vI d b m c) (wW n))^[d + 2] v = M ^ (d + 2) *ᵥ v + q := fun m c v => by
    have h1 : evW (vI d b m c) (wW n) = evW (vI d b (fun _ => 0) fun _ => 0) (wW n) :=
      funext fun v => by rw [hWall, hWall]
    rw [h1, hq]
  obtain ⟨P, hP⟩ : ∃ P, P = M ^ (d + 2) := ⟨_, rfl⟩
  have uP : Upper P := by
    rw [hP]
    exact hM _ (by omega)
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ j, ∑ i, P i j + ∑ i, q i + 1 := ⟨_, rfl⟩
  refine ⟨K, b, b1, fun m c ρ hρ => ?_⟩
  have hW := hWall m c
  simp only [fiveFix, List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl
  · -- the rule `e t -> empty`
    intro v
    have h1 : ∀ i, evW (vI d b m c) [0, 1] v i = (upT d *ᵥ v) i + zV d i := fun i => by
      show evW (vI d b m c) ([0] ++ [1]) v i = _
      rw [evW_append, ev_t, ev_e]
      rfl
    refine ⟨fun i => ?_, ?_⟩
    · rw [h1, evW_nil]
      exact (upper_upT.ge v i).trans (Nat.le_add_right _ _)
    · rw [h1, evW_nil, zV, if_pos (Or.inl rfl)]
      exact Nat.lt_succ_of_le (upper_upT.ge v 0)
  · -- the rule `a W -> W W a`
    intro v
    have hl : ∀ i, evW (vI d b m c) ([2] ++ wW n) v i =
        ∑ j, b ^ (d + 1 - (i : ℕ)) * M i j * v j + b ^ (d + 1 - (i : ℕ)) * u i := fun i => by
      rw [evW_append, ev_a, hW]
      show _ * (∑ j, M i j * v j + u i) = _
      rw [Nat.mul_add, Finset.mul_sum]
      refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
      rw [mul_assoc]
    have hr : ∀ i, evW (vI d b m c) (wW n ++ (wW n ++ [2])) v i =
        ∑ j, (M * M) i j * b ^ (d + 1 - (j : ℕ)) * v j + (M *ᵥ u + u) i := fun i => by
      rw [evW_append, evW_append, hW, hW, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
      show ∑ j, (M * M) i j * evW (vI d b m c) [2] v j + (M *ᵥ u + u) i = _
      refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
      rw [ev_a, mul_assoc]
    have hent : ∀ i j, (M * M) i j * b ^ (d + 1 - (j : ℕ)) ≤ b ^ (d + 1 - (i : ℕ)) * M i j := fun i j => by
      rcases lt_trichotomy i j with h | h | h
      · have h0 : (i : ℕ) < j := h
        have hj := j.isLt
        calc (M * M) i j * b ^ (d + 1 - (j : ℕ)) ≤ b * b ^ (d + 1 - (j : ℕ)) := Nat.mul_le_mul_right _ (bM i j)
          _ = b ^ (d + 1 - (j : ℕ) + 1) := (pow_succ' _ _).symm
          _ ≤ b ^ (d + 1 - (i : ℕ)) := Nat.pow_le_pow_right b1 (by omega)
          _ = b ^ (d + 1 - (i : ℕ)) * 1 := (mul_one _).symm
          _ ≤ _ := Nat.mul_le_mul_left _ (uM.up i j h)
      · subst h
        rw [(uM.mul uM).diag, uM.diag, one_mul, mul_one]
      · rw [(uM.mul uM).low i j h, zero_mul]
        exact Nat.zero_le _
    have hvec : ∀ i, (M *ᵥ u + u) i < b ^ (d + 1 - (i : ℕ)) * u i := fun i => by
      have hi := i.isLt
      calc (M *ᵥ u + u) i < b := bu i
        _ ≤ b ^ (d + 1 - (i : ℕ)) := Nat.le_self_pow (by omega) b
        _ ≤ _ := Nat.le_mul_of_pos_right _ (u1 i)
    have hsum : ∀ i, ∑ j, (M * M) i j * b ^ (d + 1 - (j : ℕ)) * v j ≤ ∑ j, b ^ (d + 1 - (i : ℕ)) * M i j * v j :=
      fun i => Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hent i j)
    refine ⟨fun i => ?_, ?_⟩
    · rw [hl, hr]
      exact Nat.add_le_add (hsum i) (hvec i).le
    · rw [hl, hr]
      exact Nat.add_lt_add_of_le_of_lt (hsum 0) (hvec 0)
  · -- the rule for the letter `p`
    obtain ⟨β, hB, hA⟩ := ev_ab (b := b) (m := m) (c := c) hM hW d
    obtain ⟨N, hN⟩ : ∃ N, N = M ^ 2 ^ d := ⟨_, rfl⟩
    have uN : Upper N := by
      rw [hN]
      exact hM _ Nat.one_le_two_pow
    rw [← hN] at hB hA
    rw [hdl] at hA
    have shift : ∀ k v s, (evW (vI d b m c) (abW n d).2)^[k] (v + Pi.single 0 s) =
        (evW (vI d b m c) (abW n d).2)^[k] v + Pi.single 0 s := by
      intro k
      induction k with
      | zero => exact fun v s => rfl
      | succ k ih =>
        intro v s
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih, hB, hB, Matrix.mulVec_add, uN.single,
          add_right_comm]
    have hAB : ∀ k v, (evW (vI d b m c) (abW n d).1)^[k] v =
        (evW (vI d b m c) (abW n d).2)^[k] v + Pi.single 0 (k * κ) := by
      intro k
      induction k with
      | zero =>
        intro v
        rw [Nat.zero_mul, Pi.single_zero, add_zero]
        rfl
      | succ k ih =>
        intro v
        have h1 : ∀ v, evW (vI d b m c) (abW n d).1 v = evW (vI d b m c) (abW n d).2 v + Pi.single 0 κ :=
          fun v => by rw [hA, hB]
        rw [Function.iterate_succ_apply, ih, h1, shift, ← Function.iterate_succ_apply, add_assoc, ← Pi.single_add,
          show κ + k * κ = (k + 1) * κ by ring]
    obtain ⟨β', hB'⟩ := ev_split (abW n d).2 hB K
    intro v
    obtain ⟨s, hs⟩ : ∃ s, s = ∑ i, (P *ᵥ v + q) i := ⟨_, rfl⟩
    have hl : evW (vI d b m c) (rep (abW n d).1 K) v = N ^ K *ᵥ v + β' + Pi.single 0 (K * κ) := by
      rw [evW_rep, hAB, hB']
    have hr : evW (vI d b m c) (rep (abW n d).2 K ++ ([3] ++ rep (wW n) (d + 2))) v = β' + Pi.single 0 s := by
      rw [evW_append, evW_append, evW_rep, evW_rep, hqall, ← hP, ev_p, ← hs]
      have h1 := shift K 0 s
      rw [zero_add] at h1
      rw [h1, hB', Matrix.mulVec_zero, zero_add]
    have hs1 : s < (N ^ K *ᵥ v) 0 + K * κ := by
      have h1 : ∑ i, (P *ᵥ v) i = ∑ j, (∑ i, P i j) * v j := by
        show ∑ i, ∑ j, P i j * v j = _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      have h2 : ∀ j, ∑ i, P i j ≤ (N ^ K) 0 j := fun j => by
        have K1 : 1 ≤ K := by omega
        have uNK : Upper (N ^ K) := by
          rw [show K = (K - 1) + 1 by omega]
          exact uN.pow _
        by_cases hj : j = 0
        · rw [hj, uNK.diag, Finset.sum_eq_single 0 (fun i _ hi => uP.low i 0 (Fin.pos_of_ne_zero hi))
            fun h => absurd (Finset.mem_univ _) h, uP.diag]
        · refine le_trans ?_ (uN.pow_ge (Fin.pos_of_ne_zero hj) K)
          have h3 : ∑ i, P i j ≤ ∑ j, ∑ i, P i j :=
            Finset.single_le_sum (f := fun j => ∑ i, P i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
      have h3 : ∑ j, (∑ i, P i j) * v j ≤ (N ^ K *ᵥ v) 0 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (h2 j)
      have h4 : s = ∑ i, (P *ᵥ v) i + ∑ i, q i := by
        rw [hs]
        exact Finset.sum_add_distrib
      have h5 : K ≤ K * κ := Nat.le_mul_of_pos_right K κ1
      omega
    refine ⟨fun i => ?_, ?_⟩
    · show evW (vI d b m c) (rep (abW n d).2 K ++ ([3] ++ rep (wW n) (d + 2))) v i ≤
        evW (vI d b m c) (rep (abW n d).1 K) v i
      rw [hl, hr]
      show β' i + (Pi.single 0 s : Fin (d + 1) → ℕ) i ≤
        (N ^ K *ᵥ v) i + β' i + (Pi.single 0 (K * κ) : Fin (d + 1) → ℕ) i
      by_cases hi : i = 0
      · rw [hi, Pi.single_eq_same, Pi.single_eq_same]
        omega
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
        omega
    · show evW (vI d b m c) (rep (abW n d).2 K ++ ([3] ++ rep (wW n) (d + 2))) v 0 <
        evW (vI d b m c) (rep (abW n d).1 K) v 0
      rw [hl, hr]
      show β' 0 + (Pi.single 0 s : Fin (d + 1) → ℕ) 0 <
        (N ^ K *ᵥ v) 0 + β' 0 + (Pi.single 0 (K * κ) : Fin (d + 1) → ℕ) 0
      rw [Pi.single_eq_same, Pi.single_eq_same]
      omega

end Fixed

/-! ## The given rules in the interpretation -/

section Given

variable {d b : ℕ} {m c : ℕ → ℕ}

theorem eval_evW (I : Interpretation ℕ strSig (d + 1)) (α : Unit → Fin (d + 1) → ℕ) (w : List ℕ) :
    I.eval α (strT w) = evW I w (α ()) := eval_strT I α w

/-- The values of the words with the letter `p` in front of each letter. -/
theorem ev_thr (W : List ℕ) (v : Fin (d + 1) → ℕ) :
    evW (vI d b m c) (thr [3] cx4 W) v = Pi.single 0 (linVal m c W (∑ j, v j)) := by
  have key : ∀ W : List ℕ, evW (vI d b m c) (thr [3] cx4 W) v = Pi.single 0 (linVal m c W (∑ j, v j)) := by
    intro W
    induction W with
    | nil =>
      rw [thr_nil, ev_p]
      rfl
    | cons x W ih =>
      rw [thr_cons]
      show evW (vI d b m c) ([3] ++ ([cx4 x] ++ thr [3] cx4 W)) v = _
      have h1 : ∀ s : ℕ, evW (vI d b m c) [cx4 x] (Pi.single 0 s) = Pi.single 0 (m x * s + c x) := fun s => by
        unfold evW
        rw [matW_single, wvec_one]
        show vM d b m (cx4 x) *ᵥ (Pi.single 0 s : Fin (d + 1) → ℕ) + vC d c (cx4 x) = _
        rw [vM_x, vC_x, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Pi.single_add]
        congr 1
        funext i
        by_cases hi : i = 0
        · rw [hi, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_same, smul_eq_mul]
        · rw [Pi.smul_apply, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, smul_zero]
      rw [evW_append, evW_append, ih, h1, ev_p,
        Finset.sum_eq_single 0 (fun i _ hi => Pi.single_eq_of_ne hi _) fun h => absurd (Finset.mem_univ _) h,
        Pi.single_eq_same]
      rfl
  exact key W

theorem five_mem {n K : ℕ} {rs : List (List ℕ × List ℕ)} {ρ : List ℕ × List ℕ} (h : ρ ∈ fiveSys d n K rs) :
    ρ ∈ fiveFix d n K ∨ ∃ r ∈ rs, ρ = (thr [3] cx4 r.1, thr [3] cx4 r.2) := by
  rcases List.mem_append.1 h with h | h
  · exact Or.inl h
  · obtain ⟨r, hr, h⟩ := List.mem_map.1 h
    exact Or.inr ⟨r, hr, h.symm⟩

theorem five_orients {n K : ℕ} {rs : List (List ℕ × List ℕ)}
    (hf : ∀ ρ ∈ fiveFix d n K, Lowers (vI d b m c) ρ.1 ρ.2)
    (h : ∀ ρ ∈ rs, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x) {J : Set (Fin (d + 1))}
    (hJ : (0 : Fin (d + 1)) ∈ J) : ∀ ρ ∈ fiveSys d n K rs, (vI d b m c).Orients J 1 (strT ρ.1) (strT ρ.2) := by
  intro ρ hρ α
  have key : (∀ i, evW (vI d b m c) ρ.2 (α ()) i ≤ evW (vI d b m c) ρ.1 (α ()) i) ∧
      evW (vI d b m c) ρ.2 (α ()) 0 < evW (vI d b m c) ρ.1 (α ()) 0 := by
    rcases five_mem hρ with h1 | ⟨r, hr, rfl⟩
    · exact hf ρ h1 (α ())
    · have h2 := h r hr (∑ j, α () j)
      refine ⟨fun i => ?_, ?_⟩
      · show evW (vI d b m c) (thr [3] cx4 r.2) (α ()) i ≤ evW (vI d b m c) (thr [3] cx4 r.1) (α ()) i
        rw [ev_thr, ev_thr]
        by_cases hi : i = 0
        · rw [hi, Pi.single_eq_same, Pi.single_eq_same]
          exact h2.le
        · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
      · show evW (vI d b m c) (thr [3] cx4 r.2) (α ()) 0 < evW (vI d b m c) (thr [3] cx4 r.1) (α ()) 0
        rw [ev_thr, ev_thr, Pi.single_eq_same, Pi.single_eq_same]
        exact h2
  rw [eval_evW, eval_evW]
  exact ⟨key.1, 0, hJ, key.2⟩

theorem five_monotone (hb : 1 ≤ b) (hm : ∀ x, 1 ≤ m x) {J : Set (Fin (d + 1))} (hJ : (0 : Fin (d + 1)) ∈ J) :
    (vI d b m c).IsMonotone J := by
  have key : ∀ a (i : Fin (d + 1)), 1 ≤ vM d b m a i i ∨ 1 ≤ vM d b m a 0 i := by
    intro a i
    unfold vM
    split_ifs with h1 h2 h3 h4
    · exact Or.inl (Matrix.one_apply_eq i).ge
    · exact Or.inl (upper_upT.diag i).ge
    · refine Or.inl ?_
      rw [Matrix.diagonal_apply_eq]
      exact Nat.one_le_pow _ _ hb
    · refine Or.inr ?_
      show 1 ≤ if (0 : Fin (d + 1)) = 0 then 1 else 0
      rw [if_pos rfl]
    · refine Or.inl ?_
      show 1 ≤ m (a - 4) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i i
      rw [Matrix.one_apply_eq, smul_eq_mul, mul_one]
      exact hm _
  intro a p i hi
  rcases key a i with h | h
  · exact ⟨i, hi, h⟩
  · exact ⟨0, hJ, h⟩

/-- The word of the letters of the given system. -/
def erase4 (w : List ℕ) : List ℕ := w.flatMap fun a => if 4 ≤ a then [a - 4] else []

theorem erase4_append (u v : List ℕ) : erase4 (u ++ v) = erase4 u ++ erase4 v := List.flatMap_append

theorem erase4_thr (W : List ℕ) : erase4 (thr [3] cx4 W) = W := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    rw [thr_cons, erase4_append]
    show [] ++ ((if 4 ≤ cx4 x then [cx4 x - 4] else []) ++ erase4 (thr [3] cx4 W)) = x :: W
    rw [ih, if_pos (by unfold cx4; omega), cx4, Nat.add_sub_cancel]
    rfl

/-- Termination. The larger system terminates if the given system terminates. -/
theorem five_terminates {n K : ℕ} {rs : List (List ℕ × List ℕ)} (hb : 1 ≤ b)
    (hf : ∀ ρ ∈ fiveFix d n K, Lowers (vI d b (fun _ => 1) fun _ => 0) ρ.1 ρ.2) (h : StrTerminates rs) :
    StrTerminates (fiveSys d n K rs) := by
  obtain ⟨I, hI⟩ : ∃ I, I = vI d b (fun _ => 1) fun _ => 0 := ⟨_, rfl⟩
  have h0 : ∀ a, 1 ≤ lmat I a 0 0 := fun a => by
    obtain ⟨j, hj, h1⟩ := five_monotone (d := d) (m := fun _ => 1) (c := fun _ => 0) hb (fun _ => le_rfl)
      (Set.mem_singleton (0 : Fin (d + 1))) a (0 : Fin 1) 0 (Set.mem_singleton 0)
    rw [Set.mem_singleton_iff.1 hj] at h1
    rw [hI]
    exact h1
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) fun v u => StrStep rs u v)
    fun w : List ℕ => (I.eval 0 (strT w) 0, erase4 w)) ?_ (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt h))
  intro v u hvu
  obtain ⟨x, y, ρ, hρ, rfl, rfl⟩ := hvu
  show Prod.Lex (· < ·) (fun v u => StrStep rs u v) (I.eval 0 (strT (x ++ (ρ.2 ++ y))) 0, erase4 (x ++ (ρ.2 ++ y)))
    (I.eval 0 (strT (x ++ (ρ.1 ++ y))) 0, erase4 (x ++ (ρ.1 ++ y)))
  rw [Prod.lex_def]
  rcases five_mem hρ with h1 | ⟨r, hr, rfl⟩
  · refine Or.inl ?_
    rw [eval_strT_append, eval_strT_append _ _ x, eval_strT_append _ _ ρ.2, eval_strT_append _ _ ρ.1]
    have h2 := hf ρ h1 (I.eval 0 (strT y))
    rw [← hI] at h2
    have h3 : ∀ w, I.eval (fun _ => I.eval 0 (strT y)) (strT w) = evW I w (I.eval 0 (strT y)) :=
      fun w => eval_evW I _ w
    rw [← h3, ← h3] at h2
    exact (drop_ctx h0 h2.1 h2.2 x).2
  · refine Or.inr ⟨?_, ?_⟩
    · show I.eval 0 (strT (x ++ (thr [3] cx4 r.2 ++ y))) 0 = I.eval 0 (strT (x ++ (thr [3] cx4 r.1 ++ y))) 0
      rw [eval_strT_append, eval_strT_append _ _ x, eval_strT_append _ _ (thr [3] cx4 r.2),
        eval_strT_append _ _ (thr [3] cx4 r.1)]
      have h2 : ∀ α, I.eval α (strT (thr [3] cx4 r.2)) = I.eval α (strT (thr [3] cx4 r.1)) := fun α => by
        rw [eval_evW, eval_evW, hI, ev_thr, ev_thr, linVal_one_zero, linVal_one_zero]
      rw [h2]
    · show StrStep rs (erase4 (x ++ (thr [3] cx4 r.1 ++ y))) (erase4 (x ++ (thr [3] cx4 r.2 ++ y)))
      refine ⟨erase4 x, erase4 y, r, hr, ?_, ?_⟩
      · rw [erase4_append, erase4_append, erase4_thr]
      · rw [erase4_append, erase4_append, erase4_thr]

end Given

/-! ## The word of all letters in front of the first rule -/

section Head

/-- The word of all letters in front of both sides of the first rule. -/
def headSys : List (List ℕ × List ℕ) → List (List ℕ × List ℕ)
  | [] => []
  | ρ :: rs => (ruleLetters (ρ :: rs) ++ ρ.1, ruleLetters (ρ :: rs) ++ ρ.2) :: rs

theorem headSys_length (rs : List (List ℕ × List ℕ)) : (headSys rs).length = rs.length := by
  cases rs <;> rfl

/-- Linear functions with arbitrary natural numbers as slopes that orient the changed system: all slopes
at letters of the system are positive, so linear functions with positive slopes orient the given system. -/
theorem lin_of_head {rs : List (List ℕ × List ℕ)} (hne : rs ≠ []) {m c : ℕ → ℕ}
    (h : ∀ ρ ∈ headSys rs, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x) : LinOriented rs := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons ρ rs =>
    obtain ⟨w, hw⟩ : ∃ w, w = ruleLetters (ρ :: rs) := ⟨_, rfl⟩
    have h0 : ∀ x, linVal m c (w ++ ρ.2) x < linVal m c (w ++ ρ.1) x := fun x => by
      rw [hw]
      exact h (ruleLetters (ρ :: rs) ++ ρ.1, ruleLetters (ρ :: rs) ++ ρ.2) List.mem_cons_self x
    have h1 : ∀ x, (w.map m).prod * linVal m c ρ.2 x < (w.map m).prod * linVal m c ρ.1 x := fun x => by
      have h2 := h0 x
      rw [linVal_append, linVal_append, linVal_eq m c w (linVal m c ρ.2 x), linVal_eq m c w (linVal m c ρ.1 x)] at h2
      omega
    have h2 : ∀ a ∈ w, 1 ≤ m a := fun a ha => by
      by_contra h3
      have h4 : m a = 0 := by omega
      have h5 := h1 0
      rw [List.prod_eq_zero (h4 ▸ List.mem_map_of_mem ha), zero_mul, zero_mul] at h5
      exact lt_irrefl 0 h5
    refine ⟨fun a => max 1 (m a), c, fun a => le_max_left _ _, fun σ hσ x => ?_⟩
    have h3 : ∀ u : List ℕ, (∀ a ∈ u, a ∈ w) → linVal (fun a => max 1 (m a)) c u x = linVal m c u x := fun u hu =>
      linVal_congr (fun a ha => ⟨max_eq_right (h2 a (hu a ha)), rfl⟩) x
    have h4 := mem_ruleLetters hσ
    rw [← hw] at h4
    rw [h3 _ h4.1, h3 _ h4.2]
    rcases List.mem_cons.1 hσ with rfl | hσ
    · exact Nat.lt_of_mul_lt_mul_left (h1 x)
    · exact h σ (List.mem_cons_of_mem _ hσ) x

theorem head_of_lin {rs : List (List ℕ × List ℕ)} (h : LinOriented rs) : LinOriented (headSys rs) := by
  cases rs with
  | nil => exact h
  | cons ρ rs =>
    obtain ⟨m, c, hm, h⟩ := h
    refine ⟨m, c, hm, fun σ hσ x => ?_⟩
    rcases List.mem_cons.1 hσ with rfl | hσ
    · show linVal m c (ruleLetters (ρ :: rs) ++ ρ.2) x < linVal m c (ruleLetters (ρ :: rs) ++ ρ.1) x
      rw [linVal_append, linVal_append, linVal_eq m c _ (linVal m c ρ.2 x), linVal_eq m c _ (linVal m c ρ.1 x)]
      exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (h ρ List.mem_cons_self x) (prod_pos_map hm _)) _
    · exact h σ (List.mem_cons_of_mem _ hσ) x

theorem head_terminates {rs : List (List ℕ × List ℕ)} (h : StrTerminates rs) : StrTerminates (headSys rs) := by
  refine Subrelation.wf (r := fun v u => StrStep rs u v) ?_ h
  rintro v u ⟨x, y, σ, hσ, rfl, rfl⟩
  cases rs with
  | nil => exact absurd hσ List.not_mem_nil
  | cons ρ rs =>
    rcases List.mem_cons.1 hσ with rfl | hσ
    · refine ⟨x ++ ruleLetters (ρ :: rs), y, ρ, List.mem_cons_self, ?_, ?_⟩
      · show x ++ ((ruleLetters (ρ :: rs) ++ ρ.1) ++ y) = _
        rw [List.append_assoc, List.append_assoc]
      · show x ++ ((ruleLetters (ρ :: rs) ++ ρ.2) ++ y) = _
        rw [List.append_assoc, List.append_assoc]
    · exact ⟨x, y, σ, List.mem_cons_of_mem _ hσ, rfl, rfl⟩

theorem headSys_primrec : Primrec headSys := by
  have h : Primrec fun rs : List (List ℕ × List ℕ) =>
      List.casesOn (motive := fun _ => List (List ℕ × List ℕ)) rs []
        fun ρ rs' => (ruleLetters rs ++ ρ.1, ruleLetters rs ++ ρ.2) :: rs' :=
    Primrec.list_casesOn Primrec.id (Primrec.const [])
      (Primrec.list_cons.comp
        (Primrec.pair
          (Primrec.list_append.comp (ruleLetters_primrec.comp Primrec.fst)
            (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.list_append.comp (ruleLetters_primrec.comp Primrec.fst)
            (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))))
        (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq fun rs => by cases rs <;> rfl

theorem fiveSys_primrec (d n K : ℕ) : Primrec (fiveSys d n K) := by
  have h2 : Primrec fun x : ℕ => [3] ++ [cx4 x] :=
    Primrec.list_append.comp (Primrec.const [3])
      (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 4)) (Primrec.const []))
  have h3 : Primrec (thr [3] cx4) :=
    Primrec.list_append.comp (Primrec.list_flatMap Primrec.id (h2.comp Primrec.snd).to₂) (Primrec.const [3])
  have h1 : Primrec fun r : List ℕ × List ℕ => (thr [3] cx4 r.1, thr [3] cx4 r.2) :=
    Primrec.pair (h3.comp Primrec.fst) (h3.comp Primrec.snd)
  exact Primrec.list_append.comp (Primrec.const (fiveFix d n K))
    (Primrec.list_map Primrec.id (h1.comp Primrec.snd).to₂)

end Head

/-! ## The theorems -/

section Theorem

/-- The transfer. For each dimension `d + 1` there is a primitive recursive map that adds three
rules to each nonempty system and keeps termination. The larger system has a matrix interpretation of the
dimension `d + 1` over the natural numbers, for some set of strict coordinates and some step, if and only if linear
functions with positive slopes orient the given system. In this case it has a monotone interpretation with
the step one for each nonempty set of coordinates. -/
theorem five_transfer (d : ℕ) : ∃ F : List (List ℕ × List ℕ) → List (List ℕ × List ℕ), Primrec F ∧
    (∀ rs, (F rs).length = rs.length + 3) ∧ (∀ rs, StrTerminates rs → StrTerminates (F rs)) ∧
    (∀ rs, LinOriented rs → ∀ J : Set (Fin (d + 1)), J.Nonempty → ∃ I : Interpretation ℕ strSig (d + 1),
      I.IsMonotone J ∧ ∀ ρ ∈ F rs, I.Orients J 1 (strT ρ.1) (strT ρ.2)) ∧
    ∀ rs, rs ≠ [] → ∀ (J : Set (Fin (d + 1))) (δ : ℕ), 0 < δ → ∀ I : Interpretation ℕ strSig (d + 1),
      (∀ ρ ∈ F rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) → LinOriented rs := by
  obtain ⟨n, hn, hidem⟩ := exists_idem_all (Fin (d + 1))
  obtain ⟨K, b, hb, hf⟩ := lowers_fix d hn
  refine ⟨fun rs => fiveSys d n K (headSys rs), (fiveSys_primrec d n K).comp headSys_primrec, fun rs => ?_,
    fun rs h => five_terminates hb (hf _ _) (head_terminates h), fun rs h J hJ => ?_,
    fun rs hne J δ hδ I h => ?_⟩
  · show (fiveFix d n K ++ (headSys rs).map _).length = _
    rw [List.length_append, List.length_map, headSys_length]
    show 3 + rs.length = _
    omega
  · obtain ⟨m, c, hm, h⟩ := head_of_lin h
    obtain ⟨j, hj⟩ := hJ
    have h0 : (0 : Fin (d + 1)) ∈ {i | (Equiv.swap 0 j).symm i ∈ J} := by
      show (Equiv.swap 0 j).symm 0 ∈ J
      rwa [Equiv.symm_swap, Equiv.swap_apply_left]
    exact ⟨(vI d b m c).reidx (Equiv.swap 0 j), monotone_reidx (five_monotone hb hm h0),
      fun ρ hρ => orients_reidx (five_orients (hf m c) h h0 ρ hρ)⟩
  · obtain ⟨m, c, h1⟩ := linear_of_five hidem hδ h
    exact lin_of_head hne h1

/-- The hypothesis is Matiyasevich's theorem. Let `d + 1` be a dimension and `J` a nonempty set of
coordinates, and let `X` be a property of string rewriting systems between the monotone orientation for `J` with
the step one and the orientation for some set of strict coordinates and some step. No computable function
gives the right answer for `X` on each terminating system with five rules. -/
theorem not_computable_five (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) (d : ℕ)
    {J : Set (Fin (d + 1))} (hJ : J.Nonempty) {X : List (List ℕ × List ℕ) → Prop}
    (h1 : ∀ rs, (∃ I : Interpretation ℕ strSig (d + 1), I.IsMonotone J ∧
      ∀ ρ ∈ rs, I.Orients J 1 (strT ρ.1) (strT ρ.2)) → X rs)
    (h2 : ∀ rs, X rs → ∃ (J : Set (Fin (d + 1))) (δ : ℕ), 0 < δ ∧
      ∃ I : Interpretation ℕ strSig (d + 1), ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, rs.length = 5 → StrTerminates rs → (f rs = true ↔ X rs) := by
  obtain ⟨F, pF, lF, tF, mF, oF⟩ := five_transfer d
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (F (twoSys (chainE p))),
    hf.comp (pF.comp (twoSys_primrec.comp chainE_primrec)).to_comp, ?_⟩)
  funext p
  have h3 := h (F (twoSys (chainE p))) (lF _) (tF _ (two_terminates _))
  refine propext ⟨fun hs => h3.2 (h1 _ (mF _ ((two_linear_iff _).1.2 ((chainE_solvable p).2 hs)) J hJ)),
    fun hf' => ?_⟩
  obtain ⟨J', δ, hδ, I, ho⟩ := h2 _ (h3.1 hf')
  exact (chainE_solvable p).1 ((two_linear_iff _).1.1 (oF _ (List.cons_ne_nil _ _) J' δ hδ I ho))

end Theorem

end ObservationBoundary.Meta.MatrixTermination
