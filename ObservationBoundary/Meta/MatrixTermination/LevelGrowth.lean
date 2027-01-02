/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StringTransfer
import ObservationBoundary.Meta.MatrixTermination.RunStringsReduction

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Growth of the powers of matrices with nonnegative weights

The weights are the elements of an archimedean ordered semiring in which each element is at least zero, such as the
natural numbers, the nonnegative rational numbers and the nonnegative real numbers.

The rows of the powers of a matrix grow slowly if `g * T * T` is at most `T * g`. An inequality `U * Y * Y ≤ T * U` then
excludes each loop of a power of `Y` with a weight above one at a state that `U` reaches. In the other direction, if all
loops of the powers of `V` at the states of a closed set have a weight of at most one, the rows of the powers have a
polynomial bound. The inequality `V * a * a + E ≤ a * V` gives an exponential lower bound for `a * V ^ n`.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

section Growth

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] {d : ℕ}

/-! ## Row sums -/

/-- The sum of a row. -/
def rowS (A : Matrix (Fin d) (Fin d) R) (z : Fin d) : R := ∑ q, A z q

theorem rowS_le {A B : Matrix (Fin d) (Fin d) R} (h : EntryLe A B) (z : Fin d) : rowS A z ≤ rowS B z :=
  Finset.sum_le_sum fun q _ => h z q

theorem entry_le_rowS (A : Matrix (Fin d) (Fin d) R) (z q : Fin d) : A z q ≤ rowS A z :=
  Finset.single_le_sum (f := fun q => A z q) (fun _ _ => zero_le _) (Finset.mem_univ q)

theorem rowS_le_msum (A : Matrix (Fin d) (Fin d) R) (z : Fin d) : rowS A z ≤ msum A :=
  Finset.single_le_sum (f := fun z => ∑ q, A z q) (fun _ _ => zero_le _) (Finset.mem_univ z)

theorem rowS_mul (A B : Matrix (Fin d) (Fin d) R) (z : Fin d) : rowS (A * B) z = ∑ k, A z k * rowS B k := by
  unfold rowS
  simp only [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem rowS_mul_le (A B : Matrix (Fin d) (Fin d) R) (z : Fin d) : rowS (A * B) z ≤ rowS A z * msum B := by
  rw [rowS_mul]
  unfold rowS
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_left' (rowS_le_msum B k) _

theorem rowS_add (A B : Matrix (Fin d) (Fin d) R) (z : Fin d) : rowS (A + B) z = rowS A z + rowS B z :=
  Finset.sum_add_distrib

theorem rowS_sum {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin d) (Fin d) R) (z : Fin d) :
    rowS (∑ k ∈ s, F k) z = ∑ k ∈ s, rowS (F k) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rowS]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, rowS_add, ih]

theorem entryLe_add {A B A' B' : Matrix (Fin d) (Fin d) R} (h : EntryLe A B) (h' : EntryLe A' B') :
    EntryLe (A + A') (B + B') := fun p q => add_le_add (h p q) (h' p q)

theorem entryLe_nsmul {A B : Matrix (Fin d) (Fin d) R} (h : EntryLe A B) (m : ℕ) : EntryLe (m • A) (m • B) :=
  fun p q => by
    rw [Matrix.smul_apply, Matrix.smul_apply]
    exact nsmul_le_nsmul_right (h p q) m

/-! ## Slow functions -/

/-- A monotone function with `F (2 ^ m)` at most `C ^ (m + e)` for a natural number `C`. -/
def Slow (F : ℕ → R) : Prop := Monotone F ∧ ∃ C e : ℕ, ∀ m, F (2 ^ m) ≤ (C : R) ^ (m + e)

theorem Slow.not_exp [Archimedean R] {F : ℕ → R} (h : Slow F) {u : R} (hu : 0 < u) (K : R) (c : ℕ) :
    ¬ ∀ n, u * 2 ^ n ≤ K * F (c * n) := by
  obtain ⟨hm, C, e, hF⟩ := h
  obtain ⟨k, hk⟩ := exists_nat_ge K
  obtain ⟨j, hj⟩ := Archimedean.arch 1 hu
  intro h
  obtain ⟨m, h1⟩ := exists_double_exp (C + j * k + 1) (c + e + 1)
  have h2 : F (c * 2 ^ m) ≤ (C : R) ^ (m + c + e) := by
    refine (hm ?_).trans (hF (m + c))
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have h3 : (j : R) * (K * F (c * 2 ^ m)) ≤ ((C + j * k + 1 : ℕ) : R) ^ (m + (c + e + 1)) := by
    calc (j : R) * (K * F (c * 2 ^ m)) = (j * K) * F (c * 2 ^ m) := (mul_assoc _ _ _).symm
      _ ≤ ((C + j * k + 1 : ℕ) : R) * ((C + j * k + 1 : ℕ) : R) ^ (m + c + e) := by
          refine mul_le_mul' ((mul_le_mul_left' hk _).trans ?_)
            (h2.trans (pow_le_pow_left' (Nat.cast_le.2 (by omega)) _))
          rw [← Nat.cast_mul]
          exact Nat.cast_le.2 (by omega)
      _ = ((C + j * k + 1 : ℕ) : R) ^ (m + (c + e + 1)) := by
          rw [← pow_succ']
          congr 1
          omega
  have h4 : (2 : R) ^ 2 ^ m ≤ ((C + j * k + 1 : ℕ) : R) ^ (m + (c + e + 1)) := by
    calc (2 : R) ^ 2 ^ m ≤ (j • u) * 2 ^ 2 ^ m := le_mul_of_one_le_left' hj
      _ = (j : R) * (u * 2 ^ 2 ^ m) := by rw [nsmul_eq_mul, mul_assoc]
      _ ≤ (j : R) * (K * F (c * 2 ^ m)) := mul_le_mul_left' (h _) _
      _ ≤ _ := h3
  have h5 : 2 ^ 2 ^ m ≤ (C + j * k + 1) ^ (m + (c + e + 1)) := by exact_mod_cast h4
  exact absurd h5 (not_le.2 h1)

theorem slow_of_double [Archimedean R] {F : ℕ → R} (hm : Monotone F) (C : R) (h : ∀ n, F (2 * n) ≤ C * F n) :
    Slow F := by
  obtain ⟨c, hc⟩ := exists_nat_ge C
  obtain ⟨k, hk⟩ := exists_nat_ge (F 1)
  have h1 : ∀ m, F (2 ^ m) ≤ (c : R) ^ m * F 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', mul_assoc]
      exact (h _).trans (mul_le_mul' hc ih)
  refine ⟨hm, c + k + 1, 1, fun m => (h1 m).trans ?_⟩
  rw [pow_succ]
  exact mul_le_mul' (pow_le_pow_left' (Nat.cast_le.2 (by omega)) _) (hk.trans (Nat.cast_le.2 (by omega)))

theorem slow_poly [Archimedean R] (C : R) (e : ℕ) : Slow fun n : ℕ => C * ((n + 1 : ℕ) : R) ^ e := by
  obtain ⟨c, hc⟩ := exists_nat_ge C
  refine ⟨fun a b h => mul_le_mul_left' (pow_le_pow_left' (Nat.cast_le.2 (by omega)) _) _, c + 2 ^ e, 2, fun m => ?_⟩
  have h1 : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    have := Nat.one_le_two_pow (n := m)
    rw [pow_succ]
    omega
  have h0 : c * (2 ^ m + 1) ^ e ≤ (c + 2 ^ e) ^ (m + 2) := by
    calc c * (2 ^ m + 1) ^ e ≤ c * (2 ^ (m + 1)) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = c * (2 ^ e) ^ (m + 1) := by rw [← pow_mul, ← pow_mul, mul_comm (m + 1)]
      _ ≤ (c + 2 ^ e) * (c + 2 ^ e) ^ (m + 1) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)
      _ = (c + 2 ^ e) ^ (m + 2) := (pow_succ' _ _).symm
  calc C * ((2 ^ m + 1 : ℕ) : R) ^ e ≤ (c : R) * ((2 ^ m + 1 : ℕ) : R) ^ e := mul_le_mul_right' hc _
    _ = ((c * (2 ^ m + 1) ^ e : ℕ) : R) := by push_cast; rfl
    _ ≤ (((c + 2 ^ e) ^ (m + 2) : ℕ) : R) := Nat.cast_le.2 h0
    _ = ((c + 2 ^ e : ℕ) : R) ^ (m + 2) := by push_cast; rfl

/-- A slow function has a polynomial bound. -/
theorem Slow.poly {F : ℕ → R} (h : Slow F) : ∃ (C : R) (e : ℕ), ∀ n : ℕ, F n ≤ C * ((n + 1 : ℕ) : R) ^ e := by
  obtain ⟨hm, c, e, hF⟩ := h
  refine ⟨((2 ^ (c * (e + 1)) : ℕ) : R), c, fun n => ?_⟩
  have h1 : n ≤ 2 ^ (Nat.log 2 (n + 1) + 1) := (Nat.le_succ n).trans (Nat.lt_pow_succ_log_self one_lt_two _).le
  have h2 : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
  have h3 : c ^ (Nat.log 2 (n + 1) + 1 + e) ≤ 2 ^ (c * (e + 1)) * (n + 1) ^ c := by
    generalize Nat.log 2 (n + 1) + 1 = m at h2
    calc c ^ (m + e) ≤ (2 ^ c) ^ (m + e) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = (2 ^ m) ^ c * 2 ^ (c * e) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (2 * (n + 1)) ^ c * 2 ^ (c * e) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 _)
      _ = 2 ^ (c * (e + 1)) * (n + 1) ^ c := by rw [mul_pow, mul_add, mul_one, pow_add]; ring
  refine (hm h1).trans ((hF _).trans ?_)
  exact_mod_cast (Nat.cast_le (α := R)).2 h3

/-! ## Loops -/

theorem loop_pow_le (Y : Matrix (Fin d) (Fin d) R) (s : Fin d) (n : ℕ) : Y s s ^ n ≤ (Y ^ n) s s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (mul_le_mul_right' ih _).trans (mul_le_mul_entry (Y ^ n) Y s s s)

theorem one_le_loop {Y : Matrix (Fin d) (Fin d) R} {s : Fin d} (h : 1 ≤ Y s s) (n : ℕ) : 1 ≤ (Y ^ n) s s :=
  (one_le_pow_of_one_le' h n).trans (loop_pow_le Y s n)

/-- A loop above one gives a loop of at least two. -/
theorem two_of_large [Archimedean R] {Y : Matrix (Fin d) (Fin d) R} {s : Fin d} (h : ∃ p, 1 < (Y ^ p) s s) :
    ∃ p, 2 ≤ (Y ^ p) s s := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨e, he⟩ := exists_add_of_le hp.le
  have he0 : 0 < e := by
    refine pos_iff_ne_zero.2 fun h0 => ?_
    rw [he, h0, add_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨n, hn⟩ := add_one_pow_unbounded_of_pos (2 : R) he0
  refine ⟨p * n, ?_⟩
  rw [pow_mul]
  refine le_trans ?_ (loop_pow_le (Y ^ p) s n)
  rw [he, add_comm]
  exact hn.le

theorem loop_exp {Y : Matrix (Fin d) (Fin d) R} {s : Fin d} {p : ℕ} (h : 2 ≤ (Y ^ p) s s) (n : ℕ) :
    2 ^ n ≤ (Y ^ (p * n)) s s := by
  rw [pow_mul]
  exact (pow_le_pow_left' h n).trans (loop_pow_le (Y ^ p) s n)

/-- **The growth of a row.** If `g * T * T` is at most `T * g` and the loops of `T` and `g` at `z` have a weight of at
least one, the sum of the row `z` of `T ^ n` is a slow function of `n`. -/
theorem row_slow [Archimedean R] {T g : Matrix (Fin d) (Fin d) R} {z : Fin d} (hT : 1 ≤ T z z) (hg : 1 ≤ g z z)
    (h : EntryLe (g * (T * T)) (T * g)) : Slow fun n => rowS (T ^ n) z := by
  have key : ∀ n, EntryLe (g * T ^ (2 * n)) (T ^ n * g) := by
    intro n
    induction n with
    | zero => simpa using EntryLe.refl g
    | succ n ih =>
      have e1 : g * T ^ (2 * (n + 1)) = g * (T * T) * T ^ (2 * n) := by
        rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add, pow_two, ← mul_assoc]
      have e2 : T ^ (n + 1) * g = T * (T ^ n * g) := by rw [pow_succ', mul_assoc]
      rw [e1, e2]
      refine (EntryLe.mul h (EntryLe.refl _)).trans ?_
      rw [mul_assoc]
      exact EntryLe.mul (EntryLe.refl _) ih
  have up : ∀ (A X : Matrix (Fin d) (Fin d) R), 1 ≤ A z z → rowS X z ≤ rowS (A * X) z := fun A X hA =>
    Finset.sum_le_sum fun q _ => (le_mul_of_one_le_left' hA).trans (mul_le_mul_entry A X z z q)
  refine slow_of_double (monotone_nat_of_le_succ fun n => ?_) (msum g) fun n => ?_
  · rw [pow_succ']
    exact up T _ hT
  · calc rowS (T ^ (2 * n)) z ≤ rowS (g * T ^ (2 * n)) z := up g _ hg
      _ ≤ rowS (T ^ n * g) z := rowS_le (key n) z
      _ ≤ rowS (T ^ n) z * msum g := rowS_mul_le _ _ _
      _ = msum g * rowS (T ^ n) z := mul_comm _ _

/-- **A slow matrix has no large loop.** -/
theorem Slow.loop_le [Archimedean R] {T : Matrix (Fin d) (Fin d) R} {z : Fin d}
    (h : Slow fun n => rowS (T ^ n) z) (p : ℕ) : (T ^ p) z z ≤ 1 := by
  by_contra hp
  obtain ⟨p', hp'⟩ := two_of_large ⟨p, not_le.1 hp⟩
  refine h.not_exp zero_lt_one 1 p' fun n => ?_
  rw [one_mul, one_mul]
  exact (loop_exp hp' n).trans (entry_le_rowS _ z z)

/-- **Slow growth.** Under these assumptions the row `z` of the powers of `T` has a polynomial bound, and each loop of a
power of `T` at `z` has a weight of at most one. -/
theorem row_poly [Archimedean R] {T g : Matrix (Fin d) (Fin d) R} {z : Fin d} (hT : 1 ≤ T z z) (hg : 1 ≤ g z z)
    (h : EntryLe (g * (T * T)) (T * g)) :
    (∃ (C : R) (e : ℕ), ∀ n : ℕ, rowS (T ^ n) z ≤ C * ((n + 1 : ℕ) : R) ^ e) ∧ ∀ n, (T ^ n) z z ≤ 1 :=
  ⟨(row_slow hT hg h).poly, (row_slow hT hg h).loop_le⟩

/-- **The states behind a word.** Let the row `z` of the powers of `T` grow slowly, and let `U * Y * Y` be at most
`T * U`. At each state that `U` reaches from `z`, the loops of the powers of `Y` have a weight of at most one. -/
theorem prefix_loops [Archimedean R] {T U Y : Matrix (Fin d) (Fin d) R} {z s : Fin d}
    (hs : Slow fun n => rowS (T ^ n) z) (h : EntryLe (U * (Y * Y)) (T * U)) (hu : 0 < U z s) (p : ℕ) :
    (Y ^ p) s s ≤ 1 := by
  have key : ∀ n, EntryLe (U * Y ^ (2 * n)) (T ^ n * U) := by
    intro n
    induction n with
    | zero => simpa using EntryLe.refl U
    | succ n ih =>
      have e1 : U * Y ^ (2 * (n + 1)) = U * (Y * Y) * Y ^ (2 * n) := by
        rw [show 2 * (n + 1) = 2 + 2 * n by ring, pow_add, pow_two, ← mul_assoc]
      have e2 : T ^ (n + 1) * U = T * (T ^ n * U) := by rw [pow_succ', mul_assoc]
      rw [e1, e2]
      refine (EntryLe.mul h (EntryLe.refl _)).trans ?_
      rw [mul_assoc]
      exact EntryLe.mul (EntryLe.refl _) ih
  by_contra hp
  obtain ⟨p', hp'⟩ := two_of_large ⟨p, not_le.1 hp⟩
  refine hs.not_exp hu (msum U) p' fun n => ?_
  calc U z s * 2 ^ n ≤ U z s * 2 ^ (2 * n) :=
        mul_le_mul_left' (pow_le_pow_right₀ one_le_two (by omega)) _
    _ ≤ U z s * (Y ^ (p' * (2 * n))) s s := mul_le_mul_left' (loop_exp hp' (2 * n)) _
    _ ≤ (U * Y ^ (2 * (p' * n))) z s := by
        rw [show 2 * (p' * n) = p' * (2 * n) by ring]
        exact mul_le_mul_entry U _ z s s
    _ ≤ (T ^ (p' * n) * U) z s := key (p' * n) z s
    _ ≤ rowS (T ^ (p' * n) * U) z := entry_le_rowS _ _ _
    _ ≤ rowS (T ^ (p' * n)) z * msum U := rowS_mul_le _ _ _
    _ = msum U * rowS (T ^ (p' * n)) z := mul_comm _ _

/-! ## The exponential lower bound -/

/-- The matrix with the entry `α` at `(i, f)` and zeros elsewhere. -/
def cornerE (α : R) (i f : Fin d) : Matrix (Fin d) (Fin d) R := Matrix.of fun p q => if p = i ∧ q = f then α else 0

theorem cornerE_same (α : R) (i f : Fin d) : cornerE α i f i f = α := by simp [cornerE]

theorem cornerE_le_left {α : R} {A : Matrix (Fin d) (Fin d) R} {i f : Fin d} (h : 1 ≤ A i i) :
    EntryLe (cornerE α i f) (A * cornerE α i f) := by
  intro p q
  by_cases hpq : p = i ∧ q = f
  · obtain ⟨rfl, rfl⟩ := hpq
    refine le_trans ?_ (mul_le_mul_entry A (cornerE α p q) p p q)
    rw [cornerE_same]
    exact le_mul_of_one_le_left' h
  · simp [cornerE, hpq]

theorem cornerE_le_right {α : R} {A : Matrix (Fin d) (Fin d) R} {i f : Fin d} (h : 1 ≤ A f f) :
    EntryLe (cornerE α i f) (cornerE α i f * A) := by
  intro p q
  by_cases hpq : p = i ∧ q = f
  · obtain ⟨rfl, rfl⟩ := hpq
    refine le_trans ?_ (mul_le_mul_entry (cornerE α p q) A p q q)
    rw [cornerE_same]
    exact le_mul_of_one_le_right' h
  · simp [cornerE, hpq]

/-- The positive contribution at a distinguished entry survives each doubling.
The entire residual matrix is kept in the lower bound. -/
theorem double_lower_full {α : R} {a V : Matrix (Fin d) (Fin d) R} {i f : Fin d} (hai : 1 ≤ a i i) (haf : 1 ≤ a f f)
    (hVi : 1 ≤ V i i) (hVf : 1 ≤ V f f) (h : EntryLe (V * (a * a) + cornerE α i f) (a * V)) (n : ℕ) :
    EntryLe (V ^ n * a ^ (2 ^ n) + (2 ^ n - 1) • cornerE α i f) (a * V ^ n) := by
  have haa : 1 ≤ (a * a) f f := (one_le_mul haf haf).trans (mul_le_mul_entry a a f f f)
  -- one letter `V` moves over `m` letters `a`
  have c1 : ∀ m : ℕ, EntryLe (V * a ^ (2 * m) + m • cornerE α i f) (a ^ m * V) := by
    intro m
    induction m with
    | zero => simpa using EntryLe.refl V
    | succ m ih =>
      have e1 : a ^ (m + 1) * V = a ^ m * (a * V) := by rw [pow_succ, mul_assoc]
      have e2 : a ^ m * (V * (a * a) + cornerE α i f) = a ^ m * V * (a * a) + a ^ m * cornerE α i f := by
        rw [mul_add, mul_assoc]
      have e3 : (V * a ^ (2 * m) + m • cornerE α i f) * (a * a) =
          V * a ^ (2 * (m + 1)) + m • (cornerE α i f * (a * a)) := by
        rw [add_mul, mul_assoc, ← pow_two, ← pow_add, smul_mul_assoc]
        rfl
      rw [e1]
      refine EntryLe.trans ?_ (EntryLe.mul (EntryLe.refl (a ^ m)) h)
      rw [e2]
      refine EntryLe.trans ?_ (entryLe_add (EntryLe.mul ih (EntryLe.refl (a * a)))
        (cornerE_le_left (f := f) (one_le_loop hai m)))
      rw [e3, succ_nsmul, ← add_assoc]
      exact entryLe_add (entryLe_add (EntryLe.refl _) (entryLe_nsmul (cornerE_le_right haa) m)) (EntryLe.refl _)
  -- `n` letters `V` move over `m` letters `a`
  have c2 : ∀ n m : ℕ, EntryLe (V ^ n * a ^ (m * 2 ^ n) + (m * (2 ^ n - 1)) • cornerE α i f) (a ^ m * V ^ n) := by
    intro n
    induction n with
    | zero =>
      intro m
      simpa using EntryLe.refl (a ^ m)
    | succ n ih =>
      intro m
      have e1 : a ^ m * V ^ (n + 1) = a ^ m * V * V ^ n := by rw [pow_succ', mul_assoc]
      have e2 : (V * a ^ (2 * m) + m • cornerE α i f) * V ^ n =
          V * (a ^ (2 * m) * V ^ n) + m • (cornerE α i f * V ^ n) := by
        rw [add_mul, mul_assoc, smul_mul_assoc]
      have e3 : V * (V ^ n * a ^ (2 * m * 2 ^ n) + (2 * m * (2 ^ n - 1)) • cornerE α i f) =
          V ^ (n + 1) * a ^ (m * 2 ^ (n + 1)) + (2 * m * (2 ^ n - 1)) • (V * cornerE α i f) := by
        rw [mul_add, ← mul_assoc, ← pow_succ', mul_smul_comm]
        congr 3
        ring
      have e4 : m * (2 ^ (n + 1) - 1) = 2 * m * (2 ^ n - 1) + m := by
        have h1 := Nat.one_le_two_pow (n := n)
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h1
        rw [pow_succ, ht, show (1 + t) * 2 - 1 = 2 * t + 1 by omega, show 1 + t - 1 = t by omega]
        ring
      rw [e1]
      refine EntryLe.trans ?_ (EntryLe.mul (c1 m) (EntryLe.refl (V ^ n)))
      rw [e2]
      refine EntryLe.trans ?_ (entryLe_add (EntryLe.mul (EntryLe.refl V) (ih (2 * m))) (EntryLe.refl _))
      rw [e3, e4, add_smul, ← add_assoc]
      exact entryLe_add (entryLe_add (EntryLe.refl _) (entryLe_nsmul (cornerE_le_left hVi) _))
        (entryLe_nsmul (cornerE_le_right (one_le_loop hVf n)) m)
  simpa only [one_mul, pow_one] using c2 n 1

/-- If `V * a * a + E` is at most `a * V` for the matrix `E` with the entry `α` at `(i, f)`, then the entry of
`a * V ^ n` at `(i, f)` is at least `(2 ^ n - 1) * α`. -/
theorem double_lower {α : R} {a V : Matrix (Fin d) (Fin d) R} {i f : Fin d} (hai : 1 ≤ a i i) (haf : 1 ≤ a f f)
    (hVi : 1 ≤ V i i) (hVf : 1 ≤ V f f) (h : EntryLe (V * (a * a) + cornerE α i f) (a * V)) (n : ℕ) :
    (2 ^ n - 1) • α ≤ (a * V ^ n) i f := by
  have h1 := double_lower_full hai haf hVi hVf h n i f
  rw [Matrix.add_apply, Matrix.smul_apply, cornerE_same] at h1
  exact le_add_self.trans h1

/-! ## Polynomial growth without large loops -/

/-- The matrix with the columns of `K` and zeros elsewhere. -/
def keep (K : Finset (Fin d)) (V : Matrix (Fin d) (Fin d) R) : Matrix (Fin d) (Fin d) R :=
  Matrix.of fun p q => if q ∈ K then V p q else 0

theorem keep_le (K : Finset (Fin d)) (V : Matrix (Fin d) (Fin d) R) : EntryLe (keep K V) V := fun p q => by
  show (if q ∈ K then V p q else 0) ≤ V p q
  split_ifs
  · exact le_rfl
  · exact zero_le _

/-- The powers of a sum, split at the last summand `N`. -/
theorem pow_split_last (Y N : Matrix (Fin d) (Fin d) R) (n : ℕ) :
    (Y + N) ^ n = Y ^ n + ∑ k ∈ Finset.range n, (Y + N) ^ k * N * Y ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (Y + N) ^ (n + 1) = (Y + N) ^ n * Y + (Y + N) ^ n * N := by rw [pow_succ, mul_add]
    have h2 : (Y + N) ^ n * Y = Y ^ (n + 1) + ∑ k ∈ Finset.range n, (Y + N) ^ k * N * Y ^ (n + 1 - 1 - k) := by
      conv_lhs => rw [ih]
      rw [add_mul, Finset.sum_mul, pow_succ]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_assoc, ← pow_succ]
      congr 2
      have := Finset.mem_range.1 hk
      omega
    rw [h1, h2, Finset.sum_range_succ, add_assoc]
    congr 2
    rw [show n + 1 - 1 - n = 0 by omega, pow_zero, mul_one]

/-- The powers of a sum, split at the first summand `N`. -/
theorem pow_split_first (Y N : Matrix (Fin d) (Fin d) R) (n : ℕ) :
    (Y + N) ^ n = Y ^ n + ∑ k ∈ Finset.range n, Y ^ k * N * (Y + N) ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (Y + N) ^ (n + 1) = Y * (Y + N) ^ n + N * (Y + N) ^ n := by rw [pow_succ', add_mul]
    have h2 : Y * (Y + N) ^ n =
        Y ^ (n + 1) + ∑ k ∈ Finset.range n, Y ^ (k + 1) * N * (Y + N) ^ (n + 1 - 1 - (k + 1)) := by
      conv_lhs => rw [ih]
      rw [mul_add, Finset.mul_sum, ← pow_succ']
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, ← mul_assoc, ← pow_succ']
      congr 2
      omega
    rw [h1, h2, Finset.sum_range_succ', add_assoc]
    congr 2
    rw [pow_zero, one_mul]
    congr 1

/-- For a matrix `A` with one nonzero column `z`, the row sums of `A * B` come from the row `z` of `B`. -/
theorem rowS_col {A : Matrix (Fin d) (Fin d) R} {z : Fin d} (h : ∀ p q, q ≠ z → A p q = 0)
    (B : Matrix (Fin d) (Fin d) R) (s : Fin d) : rowS (A * B) s = A s z * rowS B z := by
  rw [rowS_mul, Finset.sum_eq_single z (fun k _ hk => by rw [h s k hk, zero_mul])
    fun hz => absurd (Finset.mem_univ _) hz]

/-- The polynomial bound with a larger number. -/
theorem poly_mono (C : R) (e : ℕ) {k n : ℕ} (h : k ≤ n) :
    C * ((k + 1 : ℕ) : R) ^ e ≤ C * ((n + 1 : ℕ) : R) ^ e :=
  mul_le_mul_left' (pow_le_pow_left' (Nat.cast_le.2 (by omega)) _) _

/-- **The bound for a set of columns.** -/
theorem keep_poly (V : Matrix (Fin d) (Fin d) R) (K : Finset (Fin d)) (hl : ∀ s ∈ K, ∀ p, (V ^ p) s s ≤ 1) :
    ∃ (C : R) (e : ℕ), ∀ (n : ℕ) (s : Fin d), rowS (keep K V ^ n) s ≤ C * ((n + 1 : ℕ) : R) ^ e := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨1, 0, fun n s => ?_⟩
    have h0 : keep ∅ V = 0 := by
      ext p q
      simp [keep]
    rw [h0, pow_zero, mul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero]
      unfold rowS
      simp [Matrix.one_apply]
    · rw [zero_pow (by omega)]
      simp [rowS]
  | insert z K hz ih =>
    obtain ⟨C, e, hY⟩ := ih fun s hs => hl s (Finset.mem_insert_of_mem hs)
    set Y := keep K V with hYd
    set N : Matrix (Fin d) (Fin d) R := Matrix.of fun p q => if q = z then V p q else 0 with hN
    have hX : keep (insert z K) V = Y + N := by
      ext p q
      show (if q ∈ insert z K then V p q else 0) = (if q ∈ K then V p q else 0) + if q = z then V p q else 0
      by_cases h1 : q = z
      · subst h1
        simp [hz]
      · simp [h1]
    have hNz : ∀ (A : Matrix (Fin d) (Fin d) R) p q, q ≠ z → (A * N) p q = 0 := fun A p q hq => by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      show A p k * (if q = z then V k q else 0) = 0
      rw [if_neg hq, mul_zero]
    have hXV : EntryLe (Y + N) V := hX ▸ keep_le (insert z K) V
    have hNX : EntryLe N (Y + N) := fun p q => le_add_self
    have hNV : EntryLe N V := hNX.trans hXV
    set B := msum V with hB
    -- the row of `z`
    have hz1 : ∀ n : ℕ, rowS ((Y + N) ^ n) z ≤ C * ((n + 1 : ℕ) : R) ^ (e + 1) := fun n => by
      rw [pow_split_last, rowS_add, rowS_sum]
      have h2 : ∑ k ∈ Finset.range n, rowS ((Y + N) ^ k * N * Y ^ (n - 1 - k)) z ≤
          ∑ _k ∈ Finset.range n, C * ((n + 1 : ℕ) : R) ^ e := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [rowS_col (hNz _)]
        have h3 : ((Y + N) ^ k * N) z z ≤ 1 := by
          refine le_trans ?_ (hl z (Finset.mem_insert_self _ _) (k + 1))
          rw [pow_succ]
          exact EntryLe.mul (hXV.pow k) hNV z z
        exact (mul_le_of_le_one_left' h3).trans ((hY _ _).trans (poly_mono C e (by omega)))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      refine (add_le_add (hY n z) h2).trans (le_of_eq ?_)
      push_cast
      ring
    refine ⟨C + C * B * C, e + (e + 1) + 1, fun n s => ?_⟩
    rw [hX, pow_split_first, rowS_add, rowS_sum]
    have h2 : ∑ k ∈ Finset.range n, rowS (Y ^ k * N * (Y + N) ^ (n - 1 - k)) s ≤
        ∑ _k ∈ Finset.range n, C * B * C * ((n + 1 : ℕ) : R) ^ (e + (e + 1)) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.1 hk
      rw [rowS_col (hNz _)]
      have h3 : (Y ^ k * N) s z ≤ C * ((n + 1 : ℕ) : R) ^ e * B := by
        refine (entry_le_rowS _ s z).trans ((rowS_mul_le _ _ _).trans (mul_le_mul' ?_ ?_))
        · exact (hY k s).trans (poly_mono C e (by omega))
        · exact msum_mono hNV
      calc (Y ^ k * N) s z * rowS ((Y + N) ^ (n - 1 - k)) z
          ≤ C * ((n + 1 : ℕ) : R) ^ e * B * (C * ((n + 1 : ℕ) : R) ^ (e + 1)) := mul_le_mul' h3
            ((hz1 _).trans (poly_mono C (e + 1) (by omega)))
        _ = C * B * C * ((n + 1 : ℕ) : R) ^ (e + (e + 1)) := by rw [pow_add _ e (e + 1)]; ring
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have h1 : (1 : R) ≤ ((n + 1 : ℕ) : R) := by
      rw [← Nat.cast_one]
      exact Nat.cast_le.2 (by omega)
    have h4 : C * ((n + 1 : ℕ) : R) ^ e ≤ C * ((n + 1 : ℕ) : R) ^ (e + (e + 1) + 1) :=
      mul_le_mul_left' (pow_le_pow_right₀ h1 (by omega)) _
    have h5 : (n : R) * (C * B * C * ((n + 1 : ℕ) : R) ^ (e + (e + 1))) ≤
        C * B * C * ((n + 1 : ℕ) : R) ^ (e + (e + 1) + 1) := by
      rw [pow_succ _ (e + (e + 1)), ← mul_assoc, mul_comm (n : R), mul_assoc]
      refine mul_le_mul_left' ?_ _
      rw [mul_comm]
      exact mul_le_mul_left' (Nat.cast_le.2 (by omega)) _
    calc rowS (Y ^ n) s + _ ≤ C * ((n + 1 : ℕ) : R) ^ (e + (e + 1) + 1) +
          C * B * C * ((n + 1 : ℕ) : R) ^ (e + (e + 1) + 1) := add_le_add ((hY n s).trans h4) (h2.trans h5)
      _ = (C + C * B * C) * ((n + 1 : ℕ) : R) ^ (e + (e + 1) + 1) := by ring

/-- **Polynomial growth.** Let `K` be a set of states that the transitions of `V` do not leave, and let all loops of
the powers of `V` at the states of `K` have a weight of at most one. The rows of `V ^ n` for the states of `K` have a
polynomial bound. -/
theorem poly_of_loops (V : Matrix (Fin d) (Fin d) R) (K : Finset (Fin d)) (hc : ∀ s ∈ K, ∀ r, 0 < V s r → r ∈ K)
    (hl : ∀ s ∈ K, ∀ p, (V ^ p) s s ≤ 1) :
    ∃ (C : R) (e : ℕ), ∀ n : ℕ, ∀ s ∈ K, rowS (V ^ n) s ≤ C * ((n + 1 : ℕ) : R) ^ e := by
  obtain ⟨C, e, h⟩ := keep_poly V K hl
  refine ⟨C, e, fun n s hs => ?_⟩
  have key : ∀ n : ℕ, ∀ s ∈ K, ∀ q, (V ^ n) s q = (keep K V ^ n) s q := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro s hs q
      rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      show V s r * (V ^ n) r q = (if r ∈ K then V s r else 0) * (keep K V ^ n) r q
      by_cases hr : r ∈ K
      · rw [if_pos hr, ih r hr q]
      · rw [if_neg hr, not_not.1 fun h0 => hr (hc s hs r (pos_iff_ne_zero.2 h0)), zero_mul, zero_mul]
  have h1 : rowS (V ^ n) s = rowS (keep K V ^ n) s := Finset.sum_congr rfl fun q _ => key n s hs q
  rw [h1]
  exact h n s

/-! ## Reached states -/

/-- **The length of a path.** Let `U` reach some state from `z`. A state that `U * V ^ n` reaches from `z` for some
`n` is reached for some `n` below the number of states. -/
theorem reach_bound (U V : Matrix (Fin d) (Fin d) R) (z s : Fin d) (h0 : ∃ q, 0 < U z q)
    (h : ∃ n : ℕ, 0 < (U * V ^ n) z s) : ∃ n < d, 0 < (U * V ^ n) z s := by
  classical
  let B : ℕ → Finset (Fin d) := fun n => Finset.univ.filter fun q => ∃ k ≤ n, 0 < (U * V ^ k) z q
  have mB : ∀ n q, q ∈ B n ↔ ∃ k ≤ n, 0 < (U * V ^ k) z q := fun n q => by simp [B]
  have step : ∀ (k : ℕ) q, 0 < (U * V ^ (k + 1)) z q ↔ ∃ r, 0 < (U * V ^ k) z r ∧ 0 < V r q := fun k q => by
    rw [pow_succ, ← mul_assoc, Matrix.mul_apply]
    constructor
    · intro h
      obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
      exact ⟨r, pos_iff_ne_zero.2 (left_ne_zero_of_mul hr), pos_iff_ne_zero.2 (right_ne_zero_of_mul hr)⟩
    · rintro ⟨r, h1, h2⟩
      exact (mul_pos h1 h2).trans_le (Finset.single_le_sum
        (f := fun r => (U * V ^ k) z r * V r q) (fun _ _ => zero_le _) (Finset.mem_univ r))
  have hmono : ∀ n, B n ⊆ B (n + 1) := fun n q hq => by
    obtain ⟨k, hk, h1⟩ := (mB n q).1 hq
    exact (mB _ q).2 ⟨k, by omega, h1⟩
  have hnext : ∀ n, B (n + 1) = B n → B (n + 2) = B (n + 1) := fun n hn => by
    refine (Finset.Subset.antisymm (hmono (n + 1)) fun q hq => ?_).symm
    obtain ⟨k, hk, h1⟩ := (mB _ q).1 hq
    rcases Nat.lt_or_ge k (n + 2) with hk2 | hk2
    · exact (mB _ q).2 ⟨k, by omega, h1⟩
    · obtain rfl : k = n + 1 + 1 := by omega
      obtain ⟨r, h2, h3⟩ := (step _ q).1 h1
      have h4 : r ∈ B n := hn ▸ (mB _ r).2 ⟨n + 1, le_rfl, h2⟩
      obtain ⟨k', hk', h5⟩ := (mB n r).1 h4
      exact (mB _ q).2 ⟨k' + 1, by omega, (step _ q).2 ⟨r, h5, h3⟩⟩
  obtain ⟨n, hn, hst⟩ : ∃ n < d, B (n + 1) = B n := by
    by_contra hno
    push_neg at hno
    have hc : ∀ n ≤ d, n + 1 ≤ (B n).card := by
      intro n
      induction n with
      | zero =>
        intro _
        obtain ⟨q, hq⟩ := h0
        exact Finset.card_pos.2 ⟨q, (mB 0 q).2 ⟨0, le_rfl, by rwa [pow_zero, mul_one]⟩⟩
      | succ n ih =>
        intro hn
        have h1 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hmono n, (hno n (by omega)).symm⟩)
        have h2 := ih (by omega)
        omega
    have h1 := hc d le_rfl
    have h2 := Finset.card_le_univ (B d)
    rw [Fintype.card_fin] at h2
    omega
  have hall : ∀ m, B (n + m) = B n := by
    have h1 : ∀ m, B (n + m + 1) = B (n + m) := by
      intro m
      induction m with
      | zero => exact hst
      | succ m ih => exact hnext (n + m) ih
    intro m
    induction m with
    | zero => rfl
    | succ m ih => exact (h1 m).trans ih
  obtain ⟨m, hm⟩ := h
  have h1 : s ∈ B n := by
    rw [← hall m]
    exact (mB _ s).2 ⟨m, by omega, hm⟩
  obtain ⟨k, hk, h2⟩ := (mB n s).1 h1
  exact ⟨k, by omega, h2⟩

/-- **A state with a large loop.** Let the entry of `a * V ^ n` at `(i, f)` grow at least like `2 ^ n`. Some state is
reached from `i` by a word `a * V ^ n` with `n` below the number of states, and a power of `V` has a loop with a weight
above one there. -/
theorem large_loop_of_exp [Archimedean R] {α β : R} (hα : 0 < α) {a V : Matrix (Fin d) (Fin d) R} {i f : Fin d}
    (h0 : ∃ q, 0 < a i q) (h : ∀ n : ℕ, α * 2 ^ n ≤ β + (a * V ^ n) i f) :
    ∃ s, (∃ n < d, 0 < (a * V ^ n) i s) ∧ ∃ p, 1 < (V ^ p) s s := by
  classical
  by_contra hno
  push_neg at hno
  let K : Finset (Fin d) := Finset.univ.filter fun s => ∃ n : ℕ, 0 < (a * V ^ n) i s
  have mK : ∀ s, s ∈ K ↔ ∃ n : ℕ, 0 < (a * V ^ n) i s := fun s => by simp [K]
  obtain ⟨C, e, hP⟩ := poly_of_loops V K (fun s hs r hr => by
      obtain ⟨n, hn⟩ := (mK s).1 hs
      refine (mK r).2 ⟨n + 1, ?_⟩
      rw [pow_succ, ← mul_assoc]
      exact (mul_pos hn hr).trans_le (mul_le_mul_entry (a * V ^ n) V i s r)) (fun s hs p =>
      hno s (reach_bound a V i s h0 ((mK s).1 hs)) p)
  refine (slow_poly (β + msum a * C) e).not_exp hα 1 1 fun n => ?_
  have h2 : rowS (a * V ^ n) i ≤ msum a * (C * ((n + 1 : ℕ) : R) ^ e) := by
    rw [rowS_mul]
    calc ∑ k, a i k * rowS (V ^ n) k ≤ ∑ k, a i k * (C * ((n + 1 : ℕ) : R) ^ e) := Finset.sum_le_sum fun k _ => by
          rcases eq_or_ne (a i k) 0 with h0 | h0
          · rw [h0, zero_mul, zero_mul]
          · refine mul_le_mul_left' (hP n k ((mK k).2 ⟨0, ?_⟩)) _
            rw [pow_zero, mul_one]
            exact pos_iff_ne_zero.2 h0
      _ = rowS a i * (C * ((n + 1 : ℕ) : R) ^ e) := by
          rw [← Finset.sum_mul]
          rfl
      _ ≤ _ := mul_le_mul_right' (rowS_le_msum a i) _
  have h3 := (h n).trans (add_le_add_left ((entry_le_rowS (a * V ^ n) i f).trans h2) β)
  have h4 : (1 : R) ≤ ((n + 1 : ℕ) : R) ^ e := by
    refine one_le_pow_of_one_le' ?_ e
    rw [← Nat.cast_one]
    exact Nat.cast_le.2 (by omega)
  show α * 2 ^ n ≤ 1 * ((β + msum a * C) * ((1 * n + 1 : ℕ) : R) ^ e)
  rw [one_mul, one_mul, add_mul, mul_assoc]
  exact h3.trans (add_le_add (le_mul_of_one_le_right' h4) le_rfl)

/-- The first case. Let `V * a * a + E` be at most `a * V` for the matrix `E` with the entry `α > 0` at `(i, f)`. -/
theorem exists_large_loop [Archimedean R] {α : R} (hα : 0 < α) {a V : Matrix (Fin d) (Fin d) R} {i f : Fin d}
    (hai : 1 ≤ a i i) (haf : 1 ≤ a f f) (hVi : 1 ≤ V i i) (hVf : 1 ≤ V f f)
    (h : EntryLe (V * (a * a) + cornerE α i f) (a * V)) :
    ∃ s, (∃ n < d, 0 < (a * V ^ n) i s) ∧ ∃ p, 1 < (V ^ p) s s := by
  refine large_loop_of_exp (β := α) (f := f) hα ⟨i, zero_lt_one.trans_le hai⟩ fun n => ?_
  have h5 : α * 2 ^ n = α + (2 ^ n - 1) • α := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.one_le_two_pow (n := n))
    have h6 : (2 : R) ^ n = ((1 + t : ℕ) : R) := by
      rw [← ht]
      push_cast
      rfl
    rw [ht, h6, show 1 + t - 1 = t by omega, nsmul_eq_mul]
    push_cast
    ring
  rw [h5]
  exact add_le_add_left (double_lower hai haf hVi hVf h n) α

/-- The second case. Let `V * a * a` be at most `a * V`, and let `a` have a transition from `i` to another state `f`. -/
theorem exists_large_loop_entry [Archimedean R] {a V : Matrix (Fin d) (Fin d) R} {i f : Fin d} (hne : i ≠ f)
    (hai : 1 ≤ a i i) (haf : 1 ≤ a f f) (hVi : 1 ≤ V i i) (ha : 0 < a i f) (h : EntryLe (V * (a * a)) (a * V)) :
    ∃ s, (∃ n < d, 0 < (a * V ^ n) i s) ∧ ∃ p, 1 < (V ^ p) s s := by
  have h1 : ∀ n : ℕ, EntryLe (V ^ n * a ^ 2 ^ n) (a * V ^ n) := by
    intro n
    induction n with
    | zero => simpa using EntryLe.refl a
    | succ n ih =>
      have e1 : V ^ (n + 1) * a ^ 2 ^ (n + 1) = V * (V ^ n * a ^ 2 ^ n) * a ^ 2 ^ n := by
        rw [pow_succ' V, pow_succ 2, mul_two, pow_add]
        simp only [mul_assoc]
      have e2 : V * (a * V ^ n) * a ^ 2 ^ n = V * a * (V ^ n * a ^ 2 ^ n) := by simp only [mul_assoc]
      have e3 : V * a * (a * V ^ n) = V * (a * a) * V ^ n := by simp only [mul_assoc]
      have e4 : a * V ^ (n + 1) = a * V * V ^ n := by rw [pow_succ', mul_assoc]
      rw [e1, e4]
      refine (EntryLe.mul (EntryLe.mul (EntryLe.refl V) ih) (EntryLe.refl _)).trans ?_
      rw [e2]
      refine (EntryLe.mul (EntryLe.refl _) ih).trans ?_
      rw [e3]
      exact EntryLe.mul h (EntryLe.refl _)
  have h2 : ∀ m : ℕ, m • a i f ≤ (a ^ m) i f := by
    intro m
    induction m with
    | zero =>
      rw [zero_smul]
      exact zero_le _
    | succ m ih =>
      rw [succ_nsmul, pow_succ, Matrix.mul_apply]
      calc m • a i f + a i f ≤ (a ^ m) i f * a f f + (a ^ m) i i * a i f :=
            add_le_add (ih.trans (le_mul_of_one_le_right' haf)) (le_mul_of_one_le_left' (one_le_loop hai m))
        _ = ∑ k ∈ ({f, i} : Finset (Fin d)), (a ^ m) i k * a k f := (Finset.sum_pair (f := fun k => (a ^ m) i k * a k f) hne.symm).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  refine large_loop_of_exp (β := 0) (f := f) ha ⟨f, ha⟩ fun n => ?_
  rw [zero_add]
  calc a i f * 2 ^ n = (2 ^ n : ℕ) • a i f := by
        rw [nsmul_eq_mul, mul_comm]
        push_cast
        rfl
    _ ≤ (a ^ 2 ^ n) i f := h2 _
    _ ≤ (V ^ n * a ^ 2 ^ n) i f :=
        (le_mul_of_one_le_left' (one_le_loop hVi n)).trans (mul_le_mul_entry (V ^ n) _ i i f)
    _ ≤ _ := h1 n i f

end Growth

end ObservationBoundary.Meta.MatrixTermination.Levels
