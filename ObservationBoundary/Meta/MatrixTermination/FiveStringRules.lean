/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StringTransferReduction
import ObservationBoundary.Meta.MatrixTermination.StringExponentialReduction

set_option autoImplicit false

/-!
# Three rules that reduce matrices of each dimension to linear functions

The letters are `e = 0`, `t = 1`, `a = 2`, `p = 3`, and the letter `x` of a given system has the number `x + 4`.
Let `D = d + 1` be the dimension, let `m` be a number for which every `m`-th iterate of a function on the `D`
coordinates is idempotent, and let `W = (e^m t^m)^2`. The three rules are

* `e t -> empty`,
* `a W -> W W a`,
* `A^K -> B^K p W^(D + 1)`,

where `A` and `B` arise from the words `e^m W` and `W` by the step from `A, B` to `B A, A B`, repeated `d` times.

The first rule gives `W` a matrix of at least one. The second rule excludes exponential growth of the powers of
`W`. So the coordinates that these powers reach from the zero vector carry no cycle, and `e^m` and `W` have
matrices with ones on the diagonal there. On fewer than `D` coordinates the words `A` and `B` have the same
function. So the third rule makes all coordinates reachable, and the words differ in one coordinate only. The
third rule then bounds the function of `p` by a vector with one coordinate, and the matrix of `p` has rank one.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## The function of a word -/

section WordFunction

variable {D : ℕ} (I : Interpretation ℕ strSig D)

/-- The function of a word on vectors of natural numbers. -/
def evW (w : List ℕ) (v : Fin D → ℕ) : Fin D → ℕ := matW (lmat I) w *ᵥ v + wvec I w

theorem evW_append (u w : List ℕ) (v : Fin D → ℕ) : evW I (u ++ w) v = evW I u (evW I w v) := by
  unfold evW
  rw [matW_append, wvec_append, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

theorem evW_nil (v : Fin D → ℕ) : evW I [] v = v := by
  show (1 : Matrix (Fin D) (Fin D) ℕ) *ᵥ v + 0 = v
  rw [Matrix.one_mulVec, add_zero]

theorem evW_zero (w : List ℕ) : evW I w 0 = wvec I w := by
  unfold evW
  rw [Matrix.mulVec_zero, zero_add]

theorem evW_mono (w : List ℕ) : Monotone (evW I w) := fun _ _ h i =>
  Nat.add_le_add_right (mulVec_le (EntryLe.refl _) h i) _

theorem evW_rep (w : List ℕ) (n : ℕ) : ∀ v, evW I (rep w n) v = (evW I w)^[n] v := by
  induction n with
  | zero => exact fun v => evW_nil I v
  | succ n ih =>
    intro v
    show evW I (rep w n ++ w) v = _
    rw [evW_append, ih, Function.iterate_succ_apply]

theorem wvec_rep_iter (w : List ℕ) (n : ℕ) : wvec I (rep w n) = (evW I w)^[n] 0 := by
  rw [← evW_zero, evW_rep]

theorem evW_le_of_weak {l r : List ℕ} (h : I.Weak (strT l) (strT r)) (v : Fin D → ℕ) :
    evW I r v ≤ evW I l v := fun i => by
  have h1 := h (fun _ => v) i
  rw [eval_strT, eval_strT] at h1
  exact h1

omit I in
theorem entry_mul_le (A : Matrix (Fin D) (Fin D) ℕ) (v : Fin D → ℕ) (i j : Fin D) :
    A i j * v j ≤ (A *ᵥ v) i :=
  Finset.single_le_sum (f := fun j => A i j * v j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

omit I in
theorem two_terms (A B : Matrix (Fin D) (Fin D) ℕ) {i j : Fin D} (h : i ≠ j) :
    A i i * B i i + A i j * B j i ≤ (A * B) i i := by
  rw [Matrix.mul_apply, ← Finset.sum_pair (f := fun k => A i k * B k i) h]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem iter_ge (w : List ℕ) (n : ℕ) (v : Fin D → ℕ) :
    ∀ i, (matW (lmat I) w ^ n *ᵥ v) i ≤ (evW I w)^[n] v i := by
  induction n with
  | zero =>
    intro i
    rw [pow_zero, Matrix.one_mulVec]
    exact le_rfl
  | succ n ih =>
    intro i
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
    exact (mulVec_le (EntryLe.refl _) ih i).trans (Nat.le_add_right _ _)

end WordFunction

/-! ## A bound for the growth -/

section Growth

theorem exists_le_two_pow (a b : ℕ) : ∃ n, a + b * (n + 1) ≤ 2 ^ n := by
  obtain ⟨n, h1, h2⟩ := exists_pow_le_two_pow 2 (a + 2 * b + 1)
  refine ⟨n, le_trans ?_ h2⟩
  rw [sq]
  have h4 : 0 < n := by omega
  have h3 : (a + 2 * b) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  have h5 : a ≤ a * n := Nat.le_mul_of_pos_right a h4
  have h6 : b ≤ b * n := Nat.le_mul_of_pos_right b h4
  have h7 : (a + 2 * b) * n = a * n + 2 * (b * n) := by ring
  have h8 : b * (n + 1) = b * n + b := by ring
  omega

/-- A monotone sequence with `f (2 k) + 1 <= C (f k + 1)` has no exponential growth. -/
theorem no_double {f : ℕ → ℕ} (hf : Monotone f) {C : ℕ} (hC : ∀ k, f (2 * k) + 1 ≤ C * (f k + 1)) {n0 L : ℕ}
    (h : ∀ q, 2 ^ q ≤ f (n0 + L * q)) : False := by
  have h1 : ∀ j, f (2 ^ j) + 1 ≤ C ^ j * (f 1 + 1) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, pow_zero, one_mul]
    | succ j ih =>
      rw [pow_succ', pow_succ', mul_assoc]
      exact (hC _).trans (Nat.mul_le_mul_left C ih)
  obtain ⟨c, hc⟩ : ∃ c, c = C + (f 1 + 1) := ⟨_, rfl⟩
  have h0 : c < 2 ^ c := Nat.lt_two_pow_self
  have h2 : C ≤ 2 ^ c := by omega
  have h3 : f 1 + 1 ≤ 2 ^ c := by omega
  obtain ⟨j, hj⟩ := exists_le_two_pow n0 (L * c)
  have h4 := h (c * (j + 1))
  have h5 : f (n0 + L * (c * (j + 1))) ≤ f (2 ^ j) := hf (by rw [← mul_assoc]; exact hj)
  have h6 : C ^ j * (f 1 + 1) ≤ 2 ^ (c * (j + 1)) := by
    rw [show c * (j + 1) = c * j + c by ring, pow_add, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h2 j) h3
  have h7 := h1 j
  omega

end Growth

/-! ## The coordinates that the powers of a word reach -/

section Reached

variable {D : ℕ} (I : Interpretation ℕ strSig D) (w : List ℕ)

/-- A coordinate that is positive in some power of the word `w` for the argument zero. -/
def Alive (i : Fin D) : Prop := ∃ n, 0 < (evW I w)^[n] 0 i

variable {w}

theorem iter_two {z : List ℕ} (hb : ∀ v, evW I w (evW I w (evW I z v)) ≤ evW I z (evW I w v)) (k : ℕ) :
    ∀ v, (evW I w)^[2 * k] (evW I z v) ≤ evW I z ((evW I w)^[k] v) := by
  induction k with
  | zero => exact fun v => le_rfl
  | succ k ih =>
    intro v
    have e1 : (evW I w)^[2 * (k + 1)] (evW I z v) = evW I w (evW I w ((evW I w)^[2 * k] (evW I z v))) := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [e1, Function.iterate_succ_apply']
    exact (evW_mono I w (evW_mono I w (ih v))).trans (hb _)

/-- Let the word `z` satisfy `w (w (z v)) <= z (w v)` for all vectors `v`. A coordinate that the powers
of `w` reach from zero lies on no cycle with a second loop. -/
theorem not_cycle {z : List ℕ} (hb : ∀ v, evW I w (evW I w (evW I z v)) ≤ evW I z (evW I w v)) {i : Fin D}
    (hi : Alive I w i) {L : ℕ} : ¬ 2 ≤ (matW (lmat I) w ^ L) i i := fun h2 => by
  obtain ⟨n0, h0⟩ := hi
  have hmono : Monotone (evW I w) := evW_mono I w
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ, f = fun n => ∑ i, (evW I w)^[n] 0 i := ⟨_, rfl⟩
  have fm : Monotone f := monotone_nat_of_le_succ fun n => by
    rw [hf]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Function.iterate_succ_apply]
    exact hmono.iterate n (fun _ => Nat.zero_le _) j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ∑ j, matW (lmat I) z i j := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = ∑ i, wvec I z i := ⟨_, rfl⟩
  refine no_double fm (C := S + r + 1) (fun k => ?_) (n0 := n0) (L := L) fun q => ?_
  · have h3 : f (2 * k) ≤ ∑ i, evW I z ((evW I w)^[k] 0) i := by
      rw [hf]
      refine Finset.sum_le_sum fun j _ => ?_
      exact (hmono.iterate (2 * k) (fun _ => Nat.zero_le _) j).trans (iter_two I hb k 0 j)
    have h4 : ∑ i, evW I z ((evW I w)^[k] 0) i ≤ S * f k + r := by
      show ∑ i, ((matW (lmat I) z *ᵥ (evW I w)^[k] 0) i + wvec I z i) ≤ _
      rw [Finset.sum_add_distrib, hr, hS, Finset.sum_mul]
      refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
      show ∑ j, matW (lmat I) z i j * (evW I w)^[k] 0 j ≤ _
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
      rw [hf]
      exact Finset.single_le_sum (f := fun j => (evW I w)^[k] 0 j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h5 : (S + r + 1) * (f k + 1) = S * f k + S + r * f k + r + f k + 1 := by ring
    rw [h5]
    omega
  · have h5 : ∀ q, 2 ^ q ≤ (evW I w)^[n0 + L * q] 0 i := by
      intro q
      induction q with
      | zero =>
        rw [pow_zero, Nat.mul_zero, Nat.add_zero]
        exact h0
      | succ q ih =>
        rw [show n0 + L * (q + 1) = L + (n0 + L * q) by ring, Function.iterate_add_apply, pow_succ']
        exact (Nat.mul_le_mul h2 ih).trans ((entry_mul_le _ _ i i).trans (iter_ge I w L _ i))
    refine (h5 q).trans ?_
    rw [hf]
    exact Finset.single_le_sum (f := fun i => (evW I w)^[n0 + L * q] 0 i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)

/-- A coordinate that some power reaches is reached by the power `D + 1`. -/
theorem alive_bound (hM : ∀ i, 1 ≤ matW (lmat I) w i i) {i : Fin D} (hi : Alive I w i) :
    0 < (evW I w)^[D + 1] 0 i := by
  have h1 : ∀ n i, 0 < (evW I w)^[n] 0 i → ∃ l k, 0 < (matW (lmat I) w ^ l) i k ∧ 0 < wvec I w k := by
    intro n
    induction n with
    | zero => exact fun i h => absurd h (lt_irrefl 0)
    | succ n ih =>
      intro i h
      rw [Function.iterate_succ_apply'] at h
      by_cases h2 : 0 < wvec I w i
      · refine ⟨0, i, ?_, h2⟩
        rw [pow_zero, Matrix.one_apply_eq]
        exact Nat.zero_lt_one
      · have h3 : 0 < (matW (lmat I) w *ᵥ (evW I w)^[n] 0) i := by
          have h4 : (matW (lmat I) w *ᵥ (evW I w)^[n] 0) i + wvec I w i = evW I w ((evW I w)^[n] 0) i := rfl
          omega
        obtain ⟨j, hj⟩ : ∃ j, matW (lmat I) w i j * (evW I w)^[n] 0 j ≠ 0 := by
          by_contra hno
          push_neg at hno
          refine h3.ne' ?_
          show ∑ j, matW (lmat I) w i j * (evW I w)^[n] 0 j = 0
          exact Finset.sum_eq_zero fun j _ => hno j
        obtain ⟨l, k, h5, h6⟩ := ih j (Nat.pos_of_ne_zero fun h0 => hj (by rw [h0, mul_zero]))
        refine ⟨l + 1, k, ?_, h6⟩
        rw [pow_succ']
        exact mul_pos_entry.2 ⟨j, Nat.pos_of_ne_zero fun h0 => hj (by rw [h0, zero_mul]), h5⟩
  obtain ⟨n, hn⟩ := hi
  obtain ⟨l, k, h2, h3⟩ := h1 n i hn
  have h4 := pow_pos_bound hM h2
  rw [Function.iterate_succ_apply, evW_zero]
  exact lt_of_lt_of_le (Nat.mul_pos h4 h3) ((entry_mul_le _ _ i k).trans (iter_ge I w D _ i))

variable (w)

open Classical in
/-- The number of the reached coordinates that a coordinate leads to. -/
noncomputable def lev (i : Fin D) : ℕ :=
  (Finset.univ.filter fun j => Alive I w j ∧ Rch (matW (lmat I) w) i j).card

variable {w}

open Classical in
theorem lev_pos (hM : ∀ i, 1 ≤ matW (lmat I) w i i) {i : Fin D} (hi : Alive I w i) : 1 ≤ lev I w i := by
  unfold lev
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi, Rch.refl hM i⟩⟩

open Classical in
theorem lev_le (i : Fin D) : lev I w i ≤ D := by
  unfold lev
  exact (Finset.card_le_univ _).trans (Fintype.card_fin D).le

open Classical in
theorem lev_lt (hM : ∀ i, 1 ≤ matW (lmat I) w i i)
    (hcyc : ∀ i, Alive I w i → ∀ L, ¬ 2 ≤ (matW (lmat I) w ^ L) i i) {i j : Fin D} (hi : Alive I w i)
    (hij : Rch (matW (lmat I) w) i j) (hne : i ≠ j) : lev I w j < lev I w i := by
  unfold lev
  refine Finset.card_lt_card ⟨fun k hk => ?_, fun hsub => ?_⟩
  · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨Finset.mem_univ k, h1, Rch.trans hM hij h2⟩
  · have h1 := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi, Rch.refl hM i⟩)
    have h2 : Rch (matW (lmat I) w) j i := (Finset.mem_filter.1 h1).2.2
    refine hcyc i hi (D + D) ?_
    rw [pow_add]
    have h3 := two_terms (matW (lmat I) w ^ D) (matW (lmat I) w ^ D) hne
    have h4 : 0 < (matW (lmat I) w ^ D) i i := Rch.refl hM i
    have h5 := Nat.mul_pos h4 h4
    have h6 := Nat.mul_pos hij h2
    omega

theorem lev_full {i : Fin D} (h : D ≤ lev I w i) (j : Fin D) : Alive I w j ∧ Rch (matW (lmat I) w) i j := by
  classical
  have h1 : (Finset.univ.filter fun j => Alive I w j ∧ Rch (matW (lmat I) w) i j) = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    rw [Fintype.card_fin]
    refine h.trans (le_of_eq ?_)
    unfold lev
    congr
  have h2 := Finset.mem_univ j
  rw [← h1] at h2
  exact (Finset.mem_filter.1 h2).2

end Reached

/-! ## Functions with ones on the diagonal of the reached coordinates -/

section Unipotent

variable {D : ℕ} (I : Interpretation ℕ strSig D) (w : List ℕ)

/-- A function that keeps the coordinates outside of the reached set at zero, with ones on the diagonal of the
reached set and with positive entries towards smaller levels only. -/
structure Tidy (N : Matrix (Fin D) (Fin D) ℕ) (n : Fin D → ℕ) : Prop where
  vec : ∀ i, ¬ Alive I w i → n i = 0
  row : ∀ i j, ¬ Alive I w i → Alive I w j → N i j = 0
  diag : ∀ i, Alive I w i → N i i = 1
  lt : ∀ i j, Alive I w i → Alive I w j → i ≠ j → 0 < N i j → lev I w j < lev I w i

variable {I w}

theorem Tidy.one : Tidy I w 1 0 := by
  refine ⟨fun _ _ => rfl, fun i j hi hj => ?_, fun i _ => Matrix.one_apply_eq i, fun i j _ _ hij h => ?_⟩
  · refine Matrix.one_apply_ne ?_
    rintro rfl
    exact hi hj
  · rw [Matrix.one_apply_ne hij] at h
    exact absurd h (lt_irrefl 0)

theorem Tidy.comp {N N' : Matrix (Fin D) (Fin D) ℕ} {n n' : Fin D → ℕ} (h : Tidy I w N n) (h' : Tidy I w N' n') :
    Tidy I w (N * N') (N *ᵥ n' + n) := by
  refine ⟨fun i hi => ?_, fun i j hi hj => ?_, fun i hi => ?_, fun i j hi hj hij h0 => ?_⟩
  · show ∑ k, N i k * n' k + n i = 0
    rw [h.vec i hi, add_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : Alive I w k
    · rw [h.row i k hi hk, zero_mul]
    · rw [h'.vec k hk, mul_zero]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : Alive I w k
    · rw [h.row i k hi hk, zero_mul]
    · rw [h'.row k j hk hj, mul_zero]
  · have e : (N * N') i i = N i i * N' i i := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single i (fun k _ hki => ?_) fun h1 => absurd (Finset.mem_univ i) h1
      by_contra h1
      have h2 : 0 < N i k := Nat.pos_of_ne_zero fun h3 => h1 (by rw [h3, zero_mul])
      have h3 : 0 < N' k i := Nat.pos_of_ne_zero fun h4 => h1 (by rw [h4, mul_zero])
      have hk : Alive I w k := by
        by_contra hk
        rw [h'.row k i hk hi] at h3
        exact lt_irrefl 0 h3
      exact absurd (h.lt i k hi hk (Ne.symm hki) h2) (not_lt.2 (h'.lt k i hk hi hki h3).le)
    rw [e, h.diag i hi, h'.diag i hi, mul_one]
  · obtain ⟨k, h1, h2⟩ := mul_pos_entry.1 h0
    have hk : Alive I w k := by
      by_contra hk
      rw [h'.row k j hk hj] at h2
      exact lt_irrefl 0 h2
    by_cases h3 : k = i
    · subst h3
      exact h'.lt k j hi hj hij h2
    by_cases h4 : k = j
    · subst h4
      exact h.lt i k hi hj hij h1
    · exact (h'.lt k j hk hj h4 h2).trans (h.lt i k hi hk (Ne.symm h3) h1)

theorem Tidy.append {u v : List ℕ} (hu : Tidy I w (matW (lmat I) u) (wvec I u))
    (hv : Tidy I w (matW (lmat I) v) (wvec I v)) : Tidy I w (matW (lmat I) (u ++ v)) (wvec I (u ++ v)) := by
  rw [matW_append, wvec_append]
  exact hu.comp hv

theorem Tidy.rep {u : List ℕ} (hu : Tidy I w (matW (lmat I) u) (wvec I u)) (n : ℕ) :
    Tidy I w (matW (lmat I) (rep u n)) (wvec I (rep u n)) := by
  induction n with
  | zero => exact Tidy.one
  | succ n ih => exact ih.append hu

/-- Two functions with the same matrix entries unless the level drops by more than `j`, and with the same vector
entries unless the level is above `j`. -/
structure Near (I : Interpretation ℕ strSig D) (w : List ℕ) (j : ℕ) (A : Matrix (Fin D) (Fin D) ℕ) (a : Fin D → ℕ)
    (B : Matrix (Fin D) (Fin D) ℕ) (b : Fin D → ℕ) : Prop where
  mat : ∀ i k, Alive I w i → Alive I w k → A i k ≠ B i k → lev I w k + j + 1 ≤ lev I w i
  vec : ∀ i, Alive I w i → a i ≠ b i → j + 1 ≤ lev I w i

/-- The step. The products in the two orders are nearer to each other than the factors. -/
theorem Near.step (hM : ∀ i, 1 ≤ matW (lmat I) w i i) {j : ℕ} {A B : Matrix (Fin D) (Fin D) ℕ} {a b : Fin D → ℕ}
    (hA : Tidy I w A a) (hB : Tidy I w B b) (h : Near I w j A a B b) :
    Near I w (j + 1) (B * A) (B *ᵥ a + b) (A * B) (A *ᵥ b + a) := by
  -- the matrix of `B` minus one meets the difference of the two functions
  have left : ∀ {i l : Fin D} {y : ℤ} {s : ℕ}, Alive I w i → Alive I w l → (y ≠ 0 → s ≤ lev I w l) →
      lev I w i < s + 1 → ((B i l : ℤ) - if i = l then 1 else 0) * y = 0 := by
    intro i l y s hi hl hy hs
    by_cases hil : i = l
    · subst hil
      rw [if_pos rfl, hB.diag i hi, Nat.cast_one, sub_self, zero_mul]
    · rw [if_neg hil]
      by_cases h2 : y = 0
      · rw [h2, mul_zero]
      · have h3 := hy h2
        have h4 : B i l = 0 := by
          by_contra h5
          have h6 := hB.lt i l hi hl hil (Nat.pos_of_ne_zero h5)
          omega
        rw [h4, Nat.cast_zero, sub_zero, zero_mul]
  constructor
  · intro i k hi hk hne
    by_contra hlt
    refine hne ?_
    have e : ((B * A) i k : ℤ) - ((A * B) i k : ℤ) =
        ∑ l, (((B i l : ℤ) - if i = l then 1 else 0) * ((A l k : ℤ) - B l k) -
          ((A i l : ℤ) - B i l) * ((B l k : ℤ) - if l = k then 1 else 0)) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      push_cast
      simp only [sub_mul, mul_sub, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have h0 : ((B * A) i k : ℤ) - ((A * B) i k : ℤ) = 0 := by
      rw [e]
      refine Finset.sum_eq_zero fun l _ => ?_
      have h1 : ((B i l : ℤ) - if i = l then 1 else 0) * ((A l k : ℤ) - B l k) = 0 := by
        by_cases hl : Alive I w l
        · refine left (s := lev I w k + j + 1) hi hl (fun h2 => h.mat l k hl hk fun h3 => h2 ?_) (by omega)
          rw [h3, sub_self]
        · rw [hA.row l k hl hk, hB.row l k hl hk, sub_self, mul_zero]
      have h2 : ((A i l : ℤ) - B i l) * ((B l k : ℤ) - if l = k then 1 else 0) = 0 := by
        by_cases hlk : l = k
        · subst hlk
          rw [if_pos rfl, hB.diag l hk, Nat.cast_one, sub_self, mul_zero]
        rw [if_neg hlk]
        by_cases hl : Alive I w l
        · by_cases h3 : A i l = B i l
          · rw [h3, sub_self, zero_mul]
          · have h4 := h.mat i l hi hl h3
            have h5 : B l k = 0 := by
              by_contra h6
              have h7 := hB.lt l k hl hk hlk (Nat.pos_of_ne_zero h6)
              omega
            rw [h5, Nat.cast_zero, sub_zero, mul_zero]
        · rw [hB.row l k hl hk, Nat.cast_zero, sub_zero, mul_zero]
      rw [h1, h2, sub_zero]
    exact_mod_cast sub_eq_zero.1 h0
  · intro i hi hne
    by_contra hlt
    refine hne ?_
    have e : (((B *ᵥ a + b) i : ℕ) : ℤ) - (((A *ᵥ b + a) i : ℕ) : ℤ) =
        ∑ l, (((B i l : ℤ) - if i = l then 1 else 0) * ((a l : ℤ) - b l) - ((A i l : ℤ) - B i l) * (b l : ℤ)) := by
      show ((∑ l, B i l * a l + b i : ℕ) : ℤ) - ((∑ l, A i l * b l + a i : ℕ) : ℤ) = _
      push_cast
      simp only [sub_mul, mul_sub, ite_mul, one_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    have h0 : (((B *ᵥ a + b) i : ℕ) : ℤ) - (((A *ᵥ b + a) i : ℕ) : ℤ) = 0 := by
      rw [e]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : Alive I w l
      · have h1 : ((B i l : ℤ) - if i = l then 1 else 0) * ((a l : ℤ) - b l) = 0 := by
          refine left (s := j + 1) hi hl (fun h2 => h.vec l hl fun h3 => h2 ?_) (by omega)
          rw [h3, sub_self]
        have h2 : ((A i l : ℤ) - B i l) * (b l : ℤ) = 0 := by
          by_cases h3 : A i l = B i l
          · rw [h3, sub_self, zero_mul]
          · have h4 := h.mat i l hi hl h3
            have h5 := lev_pos I hM hl
            omega
        rw [h1, h2, sub_zero]
      · rw [hA.vec l hl, hB.vec l hl, Nat.cast_zero, sub_zero, mul_zero, mul_zero, sub_zero]
    exact_mod_cast sub_eq_zero.1 h0

/-- The powers. Two words with the same matrix on the reached coordinates, and with vectors that differ
at the highest level only: the same holds for the vectors of their powers. -/
theorem rep_near {x y : List ℕ} (gx : Tidy I w (matW (lmat I) x) (wvec I x))
    (gy : Tidy I w (matW (lmat I) y) (wvec I y))
    (hm : ∀ i k, Alive I w i → Alive I w k → matW (lmat I) x i k = matW (lmat I) y i k)
    (hv : ∀ i, Alive I w i → wvec I x i ≠ wvec I y i → D ≤ lev I w i) (K : ℕ) :
    ∀ i, Alive I w i → (evW I x)^[K] 0 i ≠ (evW I y)^[K] 0 i → D ≤ lev I w i := by
  induction K with
  | zero => exact fun i _ h => absurd rfl h
  | succ K ih =>
    intro i hi hne
    by_contra hlt
    refine hne ?_
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have h1 : wvec I x i = wvec I y i := by
      by_contra h2
      exact hlt (hv i hi h2)
    show ∑ l, matW (lmat I) x i l * (evW I x)^[K] 0 l + wvec I x i =
      ∑ l, matW (lmat I) y i l * (evW I y)^[K] 0 l + wvec I y i
    rw [h1]
    refine congrArg (· + wvec I y i) (Finset.sum_congr rfl fun l _ => ?_)
    by_cases hl : Alive I w l
    · rw [hm i l hi hl]
      by_cases h2 : (evW I x)^[K] 0 l = (evW I y)^[K] 0 l
      · rw [h2]
      · have h3 := ih l hl h2
        have h4 : matW (lmat I) y i l = 0 := by
          by_contra h5
          by_cases h6 : i = l
          · exact hlt (h6 ▸ h3)
          · have h7 := gy.lt i l hi hl h6 (Nat.pos_of_ne_zero h5)
            omega
        rw [h4, zero_mul, zero_mul]
    · have h2 := (gx.rep K).vec l hl
      have h3 := (gy.rep K).vec l hl
      rw [wvec_rep_iter] at h2 h3
      rw [h2, h3, mul_zero, mul_zero]

end Unipotent

/-! ## The system -/

section System

/-- The word `e^m`. -/
def gW (m : ℕ) : List ℕ := rep [0] m

/-- The word `(e^m t^m)^2`. -/
def wW (m : ℕ) : List ℕ := rep (rep [0] m ++ rep [1] m) 2

/-- The words `A` and `B` after `j` steps. -/
def abW (m : ℕ) : ℕ → List ℕ × List ℕ
  | 0 => (gW m ++ wW m, wW m)
  | j + 1 => ((abW m j).2 ++ (abW m j).1, (abW m j).1 ++ (abW m j).2)

/-- The letter of the new system for the letter `x` of the given system. -/
def cx4 (x : ℕ) : ℕ := x + 4

/-- The three rules for the dimension `d + 1`. -/
def fiveFix (d m K : ℕ) : List (List ℕ × List ℕ) :=
  [([0, 1], []), ([2] ++ wW m, wW m ++ (wW m ++ [2])),
    (rep (abW m d).1 K, rep (abW m d).2 K ++ ([3] ++ rep (wW m) (d + 2)))]

/-- The three rules and the given rules with the letter `p` in front of each letter and at the end. -/
def fiveSys (d m K : ℕ) (rs : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) :=
  fiveFix d m K ++ rs.map fun r => (thr [3] cx4 r.1, thr [3] cx4 r.2)

/-- An interpretation of the dimension `d + 1` over the natural numbers that orients the system gives
linear functions with natural coefficients that orient the given rules. -/
theorem linear_of_five {d m K : ℕ} (hm : ∀ (f : Fin (d + 1) → Fin (d + 1)) i, f^[m] (f^[m] i) = f^[m] i)
    {rs : List (List ℕ × List ℕ)} {J : Set (Fin (d + 1))} {δ : ℕ} (hδ : 0 < δ)
    {I : Interpretation ℕ strSig (d + 1)}
    (h : ∀ ρ ∈ fiveSys d m K rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ∃ m c : ℕ → ℕ, ∀ ρ ∈ rs, ∀ x, linVal m c ρ.2 x < linVal m c ρ.1 x := by
  have o1 := h ([0, 1], []) (List.mem_append_left _ List.mem_cons_self)
  have o2 := h ([2] ++ wW m, wW m ++ (wW m ++ [2]))
    (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have o3 := h (rep (abW m d).1 K, rep (abW m d).2 K ++ ([3] ++ rep (wW m) (d + 2)))
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨X, hX⟩ : ∃ X, X = lmat I 0 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = lmat I 1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = wW m := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M, M = matW (lmat I) w := ⟨_, rfl⟩
  -- the first rule gives a function on the coordinates
  have hXY : EntryLe 1 (X * Y) := by
    have h1 := matW_le_of_weak o1.weak
    rw [matW_cons, matW_single, matW_nil, ← hX, ← hY] at h1
    exact h1
  have hk : ∀ i, ∃ k, 1 ≤ X i k ∧ 1 ≤ Y k i := fun i => by
    have h1 := hXY i i
    rw [Matrix.one_apply_eq] at h1
    obtain ⟨k, h2, h3⟩ := mul_pos_entry.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
    exact ⟨k, h2, h3⟩
  choose k hkX hkY using hk
  have powX : ∀ n i, 0 < (X ^ n) i (k^[n] i) := by
    intro n
    induction n with
    | zero =>
      intro i
      rw [pow_zero]
      show 0 < (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i i
      rw [Matrix.one_apply_eq]
      exact Nat.zero_lt_one
    | succ n ih =>
      intro i
      rw [pow_succ', Function.iterate_succ_apply]
      exact mul_pos_entry.2 ⟨k i, hkX i, ih (k i)⟩
  have powY : ∀ n i, 0 < (Y ^ n) (k^[n] i) i := by
    intro n
    induction n with
    | zero =>
      intro i
      rw [pow_zero]
      show 0 < (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℕ) i i
      rw [Matrix.one_apply_eq]
      exact Nat.zero_lt_one
    | succ n ih =>
      intro i
      rw [pow_succ, Function.iterate_succ_apply]
      exact mul_pos_entry.2 ⟨k i, ih (k i), hkY i⟩
  obtain ⟨N, hN⟩ : ∃ N, N = X ^ m * Y ^ m := ⟨_, rfl⟩
  have nest : ∀ n, EntryLe 1 (X ^ n * Y ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, mul_one]
      exact EntryLe.refl 1
    | succ n ih =>
      have h1 : X ^ (n + 1) * Y ^ (n + 1) = X ^ n * (X * Y) * Y ^ n := by
        rw [pow_succ, pow_succ' Y]
        simp only [mul_assoc]
      rw [h1]
      refine ih.trans ?_
      have h2 := ((EntryLe.refl (X ^ n)).mul hXY).mul (EntryLe.refl (Y ^ n))
      rwa [mul_one] at h2
  have hN1 : EntryLe 1 N := by
    rw [hN]
    exact nest m
  have hMN : M = N * N := by
    rw [hMd, hw, wW, matW_rep, matW_append, matW_rep, matW_rep, matW_single, matW_single, ← hX, ← hY, ← hN, sq]
  have hNM : EntryLe N M := by
    rw [hMN]
    have h1 := hN1.mul (EntryLe.refl N)
    rwa [one_mul] at h1
  have hM1 : ∀ i, 1 ≤ matW (lmat I) w i i := fun i => by
    have h1 := (hN1.trans hNM) i i
    rwa [Matrix.one_apply_eq, hMd] at h1
  -- the second rule excludes cycles on the reached coordinates
  have hb : ∀ v, evW I w (evW I w (evW I [2] v)) ≤ evW I [2] (evW I w v) := fun v => by
    have h1 := evW_le_of_weak I o2.weak v
    rw [evW_append, evW_append, evW_append, ← hw] at h1
    exact h1
  have hcyc : ∀ i, Alive I w i → ∀ L, ¬ 2 ≤ (matW (lmat I) w ^ L) i i := fun i hi L => not_cycle I hb hi
  have hfix : ∀ i, Alive I w i → k^[m] i = i := fun i hi => by
    by_contra hne
    have h1 : 0 < N i (k^[m] i) := by
      have h2 := powY m (k^[m] i)
      rw [hm k i] at h2
      rw [hN]
      exact mul_pos_entry.2 ⟨k^[m] i, powX m i, h2⟩
    have h3 : 0 < N (k^[m] i) i := by
      have h2 := powX m (k^[m] i)
      rw [hm k i] at h2
      rw [hN]
      exact mul_pos_entry.2 ⟨k^[m] i, h2, powY m i⟩
    refine hcyc i hi 1 ?_
    rw [pow_one, ← hMd, hMN]
    have h4 := two_terms N N (Ne.symm hne)
    have h5 := hN1 i i
    rw [Matrix.one_apply_eq] at h5
    have h6 := Nat.mul_pos h5 h5
    have h7 := Nat.mul_pos h1 h3
    omega
  -- the words `W` and `e^m` on the reached coordinates
  have deadV : ∀ i, ¬ Alive I w i → wvec I w i = 0 := fun i hi => by
    by_contra h1
    refine hi ⟨1, ?_⟩
    rw [Function.iterate_one, evW_zero]
    exact Nat.pos_of_ne_zero h1
  have deadR : ∀ i j, ¬ Alive I w i → Alive I w j → M i j = 0 := fun i j hi hj => by
    by_contra h1
    obtain ⟨n, hn⟩ := hj
    refine hi ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    have h2 : M i j * (evW I w)^[n] 0 j ≤ evW I w ((evW I w)^[n] 0) i := by
      rw [hMd]
      exact (entry_mul_le _ _ i j).trans (Nat.le_add_right _ _)
    exact lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero h1) hn) h2
  have diagM : ∀ i, Alive I w i → M i i = 1 := fun i hi => by
    have h1 := hcyc i hi 1
    have h2 := hM1 i
    rw [pow_one] at h1
    rw [hMd]
    omega
  have ltM : ∀ i j, Alive I w i → Alive I w j → i ≠ j → 0 < M i j → lev I w j < lev I w i := fun i j hi _ hij h1 =>
    lev_lt I hM1 hcyc hi (pow_pos_bound hM1 (n := 1) (by rwa [pow_one, ← hMd])) hij
  have goodW : Tidy I w (matW (lmat I) w) (wvec I w) := by
    rw [← hMd]
    exact ⟨deadV, deadR, diagM, ltM⟩
  have eg : matW (lmat I) (gW m) = X ^ m := by rw [gW, matW_rep, matW_single, hX]
  have gle : ∀ i, wvec I (gW m) i ≤ wvec I w i := fun i => by
    have h1 : wvec I w = evW I (gW m) (evW I (rep [1] m) (evW I (rep [0] m ++ rep [1] m) 0)) := by
      rw [hw, ← evW_zero]
      show evW I (([] ++ (rep [0] m ++ rep [1] m)) ++ (rep [0] m ++ rep [1] m)) 0 = _
      rw [List.nil_append, evW_append, evW_append]
      rfl
    rw [h1]
    exact Nat.le_add_left _ _
  have leX : ∀ i j, Alive I w j → (X ^ m) i j ≤ M i j := fun i j hj => by
    have h1 : 0 < (Y ^ m) j j := by
      have h2 := powY m j
      rwa [hfix j hj] at h2
    refine (Nat.le_mul_of_pos_right _ h1).trans (le_trans ?_ (hNM i j))
    rw [hN, Matrix.mul_apply]
    exact Finset.single_le_sum (f := fun l => (X ^ m) i l * (Y ^ m) l j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have goodG : Tidy I w (matW (lmat I) (gW m)) (wvec I (gW m)) := by
    rw [eg]
    refine ⟨fun i hi => ?_, fun i j hi hj => ?_, fun i hi => ?_, fun i j hi hj hij h1 => ?_⟩
    · exact Nat.eq_zero_of_le_zero ((gle i).trans (deadV i hi).le)
    · exact Nat.eq_zero_of_le_zero ((leX i j hj).trans (deadR i j hi hj).le)
    · have h1 := leX i i hi
      have h2 := powX m i
      rw [hfix i hi] at h2
      rw [diagM i hi] at h1
      omega
    · exact ltM i j hi hj hij (lt_of_lt_of_le h1 (leX i j hj))
  have goodAB : ∀ j, Tidy I w (matW (lmat I) (abW m j).1) (wvec I (abW m j).1) ∧
      Tidy I w (matW (lmat I) (abW m j).2) (wvec I (abW m j).2) := by
    intro j
    induction j with
    | zero =>
      show Tidy I w (matW (lmat I) (gW m ++ wW m)) (wvec I (gW m ++ wW m)) ∧
        Tidy I w (matW (lmat I) (wW m)) (wvec I (wW m))
      rw [← hw]
      exact ⟨goodG.append goodW, goodW⟩
    | succ j ih => exact ⟨ih.2.append ih.1, ih.1.append ih.2⟩
  have nearAB : ∀ j, Near I w j (matW (lmat I) (abW m j).1) (wvec I (abW m j).1)
      (matW (lmat I) (abW m j).2) (wvec I (abW m j).2) := by
    intro j
    induction j with
    | zero =>
      obtain ⟨g1, g2⟩ := goodAB 0
      refine ⟨fun i k hi hk hne => ?_, fun i hi _ => ?_⟩
      · rw [Nat.add_zero]
        by_cases hik : i = k
        · subst hik
          exact absurd ((g1.diag i hi).trans (g2.diag i hi).symm) hne
        · rcases Nat.eq_zero_or_pos (matW (lmat I) (abW m 0).1 i k) with h1 | h1
          · refine g2.lt i k hi hk hik (Nat.pos_of_ne_zero fun h2 => hne ?_)
            rw [h1, h2]
          · exact g1.lt i k hi hk hik h1
      · rw [Nat.zero_add]
        exact lev_pos I hM1 hi
    | succ j ih =>
      have h1 := Near.step hM1 (goodAB j).1 (goodAB j).2 ih
      show Near I w (j + 1) (matW (lmat I) ((abW m j).2 ++ (abW m j).1)) (wvec I ((abW m j).2 ++ (abW m j).1))
        (matW (lmat I) ((abW m j).1 ++ (abW m j).2)) (wvec I ((abW m j).1 ++ (abW m j).2))
      rw [matW_append, matW_append, wvec_append, wvec_append]
      exact h1
  obtain ⟨A, hA⟩ : ∃ A, A = (abW m d).1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (abW m d).2 := ⟨_, rfl⟩
  have nd := nearAB d
  obtain ⟨gA, gB⟩ := goodAB d
  rw [← hA, ← hB] at nd o3
  rw [← hA] at gA
  rw [← hB] at gB
  have eqM : ∀ i k, Alive I w i → Alive I w k → matW (lmat I) A i k = matW (lmat I) B i k := fun i k hi hk => by
    by_contra h1
    have h2 := nd.mat i k hi hk h1
    have h3 := lev_le I (w := w) i
    have h4 := lev_pos I hM1 hk
    omega
  have pw := rep_near gA gB eqM (fun i hi h1 => nd.vec i hi h1) K
  -- the third rule
  obtain ⟨x, hx⟩ : ∃ x, x = evW I [3] (wvec I (rep w (d + 2))) := ⟨_, rfl⟩
  have hr : wvec I (rep B K ++ ([3] ++ rep (wW m) (d + 2))) = evW I (rep B K) x := by
    rw [← evW_zero, evW_append, evW_append, evW_zero, ← hw, hx]
  have weak : ∀ i, evW I (rep B K) x i ≤ (evW I A)^[K] 0 i := fun i => by
    have h1 := evW_le_of_weak I o3.weak 0 i
    rw [evW_zero, evW_zero, hr, wvec_rep_iter] at h1
    exact h1
  obtain ⟨j, hj⟩ : ∃ j, evW I (rep B K) x j < (evW I A)^[K] 0 j := by
    obtain ⟨j, _, hj⟩ := (o3 0).2
    rw [eval_strT, eval_strT] at hj
    simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add] at hj
    rw [hr, wvec_rep_iter] at hj
    exact ⟨j, by omega⟩
  have split : ∀ i, evW I (rep B K) x i = (matW (lmat I) (rep B K) *ᵥ x) i + (evW I B)^[K] 0 i := fun i => by
    rw [← wvec_rep_iter]
    rfl
  have hjA : Alive I w j := by
    by_contra h1
    have h2 := (gA.rep K).vec j h1
    rw [wvec_rep_iter] at h2
    omega
  have hjD : d + 1 ≤ lev I w j := pw j hjA (by
    have h1 := split j
    omega)
  have full := lev_full I hjD
  have hx0 : ∀ i, i ≠ j → x i = 0 := fun i hij => by
    have h1 := lev_lt I hM1 hcyc hjA (full i).2 (Ne.symm hij)
    have h2 : (evW I A)^[K] 0 i = (evW I B)^[K] 0 i := by
      by_contra h3
      have h4 := pw i (full i).1 h3
      have h5 := lev_le I (w := w) j
      omega
    have h3 := weak i
    rw [split i, h2] at h3
    have h4 := entry_mul_le (matW (lmat I) (rep B K)) x i i
    rw [(gB.rep K).diag i (full i).1, one_mul] at h4
    omega
  have hπ : ∀ i k, matW (lmat I) [3] i k = (if i = j then 1 else 0) * matW (lmat I) [3] j k := fun i k => by
    by_cases hij : i = j
    · rw [if_pos hij, one_mul, hij]
    · rw [if_neg hij, zero_mul]
      have h1 := hx0 i hij
      have h2 : matW (lmat I) [3] i k * wvec I (rep w (d + 2)) k ≤ x i := by
        rw [hx]
        exact (entry_mul_le _ _ i k).trans (Nat.le_add_right _ _)
      have h3 : 0 < wvec I (rep w (d + 2)) k := by
        rw [wvec_rep_iter]
        exact alive_bound I hM1 (full k).1
      by_contra h4
      have h5 := Nat.mul_pos (Nat.pos_of_ne_zero h4) h3
      omega
  exact linear_of_rank_one hπ cx4 hδ fun ρ hρ => h _ (List.mem_append_right _ (List.mem_map.2 ⟨ρ, hρ, rfl⟩))

end System

end ObservationBoundary.Meta.MatrixTermination
