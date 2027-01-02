/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunEquations
import ObservationBoundary.Meta.OperationalInexpressibility.FiniteObserverRecurrence

set_option autoImplicit false

/-!
# A finite observer of an infinite run

Let the equations of a machine and an input hold behind a matrix `F` with nonnegative entries. The matrices
of the letters for the later cells and for the earlier cells read the future and the past of a cell. Their sum
with `F` passes through the start, so the start is not zero. Then the powers of the step letter behind the
start are the records of the run. The set of their nonzero entries is a finite observer of the run, and it is
compatible with the step. A finite observer of an infinite run repeats a record
(`finite_observer_orbit_has_recurrence` in `FiniteObserverRecurrence.lean`). The way back to the start gives
different values at the two steps, so the run ends.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

section Positive

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {D : ℕ}

/-- All entries are at least zero. -/
def Nonneg (P : Matrix (Fin D) (Fin D) K) : Prop := ∀ i j, 0 ≤ P i j

theorem Nonneg.mul {P P' : Matrix (Fin D) (Fin D) K} (h : Nonneg P) (h' : Nonneg P') :
    Nonneg (P * P') := fun i j => by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (h i k) (h' k j)

theorem Nonneg.add {P P' : Matrix (Fin D) (Fin D) K} (h : Nonneg P) (h' : Nonneg P') :
    Nonneg (P + P') := fun i j => add_nonneg (h i j) (h' i j)

theorem Nonneg.pow {P : Matrix (Fin D) (Fin D) K} (h : Nonneg P) (n : ℕ) : Nonneg (P ^ n) := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul h

/-- Matrices with nonnegative entries and the sum zero are zero. -/
theorem Nonneg.eq_zero {P P' : Matrix (Fin D) (Fin D) K} (h : Nonneg P) (h' : Nonneg P')
    (hs : P + P' = 0) : P = 0 := by
  ext i j
  have h1 := congrFun (congrFun hs i) j
  rw [Matrix.add_apply, Matrix.zero_apply] at h1
  rw [Matrix.zero_apply]
  exact le_antisymm (by linarith [h' i j]) (h i j)

/-- Idempotents. Let `c c = c`, let `F` be a unit for `c`, and let `F` and `F + c` have nonnegative
entries. Then `c` has nonnegative entries. -/
theorem idem_nonneg [Archimedean K] {F c : Matrix (Fin D) (Fin D) K} (hF : F * F = F) (hc : c * c = c)
    (h1 : F * c = c) (h2 : c * F = c) (hF0 : Nonneg F) (h : Nonneg (F + c)) : Nonneg c := by
  have key : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ Nonneg (F + (k : K) • c) := by
    intro n
    induction n with
    | zero =>
      refine ⟨0, le_rfl, ?_⟩
      rw [Nat.cast_zero, zero_smul, add_zero]
      exact hF0
    | succ n ih =>
      obtain ⟨k, hk, h3⟩ := ih
      refine ⟨k + k + 1, by omega, ?_⟩
      have e : F + ((k + k + 1 : ℕ) : K) • c = (F + (k : K) • c) * (F + c) := by
        rw [add_mul, mul_add, mul_add, hF, h1, Matrix.smul_mul, Matrix.smul_mul, h2, hc, Nat.cast_add,
          Nat.cast_add, Nat.cast_one, add_smul, add_smul, one_smul]
        abel
      rw [e]
      exact h3.mul h
  intro i j
  by_contra hneg
  have h3 : 0 < -c i j := by linarith [not_le.1 hneg]
  obtain ⟨n, hn⟩ := exists_nat_gt (F i j / -c i j)
  obtain ⟨k, hk, h4⟩ := key n
  have h5 : 0 ≤ F i j + (k : K) * c i j := h4 i j
  have h6 : F i j < n * -c i j := (div_lt_iff₀ h3).1 hn
  have h7 : (n : K) * -c i j ≤ k * -c i j := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) h3.le
  linarith

/-- The set of the nonzero entries, a record with finitely many values. -/
def supp (P : Matrix (Fin D) (Fin D) K) : Set (Fin D × Fin D) := {p | P p.1 p.2 ≠ 0}

/-- For matrices with nonnegative entries the nonzero entries of a product depend only on the nonzero entries
of the factors. -/
theorem supp_mul {P P' N : Matrix (Fin D) (Fin D) K} (h : Nonneg P) (h' : Nonneg P') (hN : Nonneg N)
    (hs : supp P = supp P') : supp (P * N) = supp (P' * N) := by
  have key : ∀ {P P' : Matrix (Fin D) (Fin D) K}, Nonneg P → Nonneg P' → supp P = supp P' →
      supp (P * N) ⊆ supp (P' * N) := by
    intro P P' h h' hs p hp
    have hp' : (P * N) p.1 p.2 ≠ 0 := hp
    show (P' * N) p.1 p.2 ≠ 0
    rw [Matrix.mul_apply] at hp' ⊢
    intro h0
    refine hp' (Finset.sum_eq_zero fun k hk => ?_)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (h' p.1 k) (hN k p.2)).1 h0 k hk
    rcases mul_eq_zero.1 h1 with h2 | h2
    · have h3 : (p.1, k) ∉ supp P := by
        rw [hs]
        exact fun h4 => h4 h2
      rw [not_not.1 h3, zero_mul]
    · rw [h2, mul_zero]
  exact Set.Subset.antisymm (key h h' hs) (key h' h hs.symm)

end Positive

section Observer

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] {D : ℕ}

/-- The start. Let `F` be a nonzero matrix with nonnegative entries and `F F = F`. The matrices `x`
for the next cell, `y` for the cell before, `d` for the start, `f` for the later cells, `p` for the earlier
cells and `c₀`, `c₁` for two colours satisfy the equations of the cells with `F` as the unit. The sums of `F`
with these matrices have nonnegative entries. Then `x`, `y` and `d` have nonnegative entries, and `d` is not
zero. -/
theorem start_ne_zero {F x y d f p c₀ c₁ : Matrix (Fin D) (Fin D) K} (hF : F * F = F) (hF0 : Nonneg F)
    (hFne : F ≠ 0) (ux : F * x = x ∧ x * F = x) (uy : F * y = y ∧ y * F = y)
    (ud : F * d = d ∧ d * F = d) (uf : F * f = f ∧ f * F = f) (up : F * p = p ∧ p * F = p)
    (u₀ : F * c₀ = c₀ ∧ c₀ * F = c₀) (u₁ : F * c₁ = c₁ ∧ c₁ * F = c₁)
    (px : Nonneg (F + x)) (py : Nonneg (F + y)) (pd : Nonneg (F + d)) (pf : Nonneg (F + f))
    (pp : Nonneg (F + p)) (p₀ : Nonneg (F + c₀)) (p₁ : Nonneg (F + c₁))
    (e1 : y * x + d = F) (e2 : d * y = 0) (e3 : c₀ + c₁ = F) (e4 : c₀ * c₀ = c₀)
    (e5 : c₀ * x * c₀ = 0) (e6 : c₁ * x * c₁ = 0) (e7 : c₀ * y * c₀ = 0) (e8 : c₁ * y * c₁ = 0)
    (e9 : f = x + x * f) (e10 : p = y + p * y) : Nonneg x ∧ Nonneg y ∧ Nonneg d ∧ d ≠ 0 := by
  have h1 : c₁ = F - c₀ := by rw [← e3, add_sub_cancel_left]
  have c01 : c₀ * c₁ = 0 := by rw [h1, mul_sub, u₀.2, e4, sub_self]
  have c10 : c₁ * c₀ = 0 := by rw [h1, sub_mul, u₀.1, e4, sub_self]
  have c11 : c₁ * c₁ = c₁ := by
    have h2 : c₁ * c₁ = c₁ * F - c₁ * c₀ := by rw [← mul_sub, ← h1]
    rw [h2, u₁.2, c10, sub_zero]
  have n₀ : Nonneg c₀ := idem_nonneg hF e4 u₀.1 u₀.2 hF0 p₀
  have n₁ : Nonneg c₁ := idem_nonneg hF c11 u₁.1 u₁.2 hF0 p₁
  -- a matrix that changes the colour has nonnegative entries
  have change : ∀ z : Matrix (Fin D) (Fin D) K, F * z = z → z * F = z → Nonneg (F + z) →
      c₀ * z * c₀ = 0 → c₁ * z * c₁ = 0 → Nonneg z := by
    intro z hz1 hz2 pz h0 h1
    have h2 : z = c₀ * (F + z) * c₁ + c₁ * (F + z) * c₀ := by
      have h3 : c₀ * (F + z) * c₁ = c₀ * z * c₁ := by rw [mul_add, u₀.2, add_mul, c01, zero_add]
      have h4 : c₁ * (F + z) * c₀ = c₁ * z * c₀ := by rw [mul_add, u₁.2, add_mul, c10, zero_add]
      rw [h3, h4]
      calc z = F * z * F := by rw [hz1, hz2]
        _ = (c₀ + c₁) * z * (c₀ + c₁) := by rw [e3]
        _ = c₀ * z * c₀ + c₀ * z * c₁ + (c₁ * z * c₀ + c₁ * z * c₁) := by
          rw [add_mul, add_mul, mul_add, mul_add]
        _ = c₀ * z * c₁ + c₁ * z * c₀ := by rw [h0, h1, zero_add, add_zero]
    rw [h2]
    exact ((n₀.mul pz).mul n₁).add ((n₁.mul pz).mul n₀)
  have nx : Nonneg x := change x ux.1 ux.2 px e5 e6
  have ny : Nonneg y := change y uy.1 uy.2 py e7 e8
  have dd : d * d = d := by
    have h2 : d = F - y * x := by rw [← e1, add_sub_cancel_left]
    calc d * d = d * (F - y * x) := by rw [← h2]
      _ = d := by rw [mul_sub, ud.2, ← mul_assoc, e2, zero_mul, sub_zero]
  have nd : Nonneg d := idem_nonneg hF dd ud.1 ud.2 hF0 pd
  refine ⟨nx, ny, nd, fun hd => hFne ?_⟩
  -- the readings of the future and of the past
  have hf : x * (F + f) = f := by rw [mul_add, ux.2, ← e9]
  have hp : (F + p) * y = p := by rw [add_mul, uy.1, ← e10]
  have nf : Nonneg f := by
    rw [← hf]
    exact nx.mul pf
  have np : Nonneg p := by
    rw [← hp]
    exact pp.mul ny
  have e11 : (F + p) * d * (F + f) = F + p + f := by
    have h2 : d = F - y * x := by rw [← e1, add_sub_cancel_left]
    calc (F + p) * d * (F + f) = (F + p) * F * (F + f) - (F + p) * y * (x * (F + f)) := by
          rw [h2, mul_sub, sub_mul]
          simp only [mul_assoc]
      _ = (F + p) * (F + f) - p * f := by rw [hp, hf, add_mul F p F, hF, up.2]
      _ = F + p + f := by
          rw [add_mul, mul_add, mul_add, hF, uf.1, up.2]
          abel
  rw [hd, mul_zero, zero_mul] at e11
  have h3 : F + (p + f) = 0 := by rw [← add_assoc, ← e11]
  exact hF0.eq_zero (np.add nf) h3

omit [Archimedean K] in
open ObservationBoundary.Meta.OperationalInexpressibility.FiniteObserverRecurrence in
/-- Let `x`, `y` and `d` have nonnegative entries, let `d` be the start, and let every power of `x`
behind `d` go one cell further. Then `d = 0`. The proof reads the nonzero entries of the records `d x ^ i`. This is
a finite observer of the orbit, so it repeats a record, and the way back to the start separates the two
steps. -/
theorem run_ends {x y d e : Matrix (Fin D) (Fin D) K} (nx : Nonneg x) (ny : Nonneg y) (nd : Nonneg d)
    {F : Matrix (Fin D) (Fin D) K} (hx : x * F = x) (hd : d * F = d) (e1 : x * y + e = F) (e2 : d * y = 0)
    (he : ∀ i, d * x ^ i * e = 0) : d = 0 := by
  classical
  -- one step forward and one step back
  have back : ∀ i, d * x ^ (i + 1) * y = d * x ^ i := by
    intro i
    have h1 : x * y = F - e := by rw [← e1, add_sub_cancel_right]
    have h2 : d * x ^ i * F = d * x ^ i := by
      cases i with
      | zero => rw [pow_zero, mul_one, hd]
      | succ i => rw [pow_succ, ← mul_assoc, mul_assoc, hx]
    rw [pow_succ, ← mul_assoc, mul_assoc, h1, mul_sub, h2, he, sub_zero]
  have home : ∀ i, d * x ^ i * y ^ i = d := by
    intro i
    induction i with
    | zero => rw [pow_zero, pow_zero, mul_one, mul_one]
    | succ i ih => rw [pow_succ' y, ← mul_assoc, back, ih]
  -- the orbit of the start and its finite observer
  let step : Matrix (Fin D) (Fin D) K → Matrix (Fin D) (Fin D) K := fun N => N * x
  have orbit : ∀ i, step^[i] d = d * x ^ i := by
    intro i
    induction i with
    | zero => rw [pow_zero, mul_one]; rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ, ← mul_assoc]
  obtain ⟨i, j, hij, _, hs⟩ := finite_observer_orbit_has_recurrence step (supp (K := K) (D := D)) d
  rw [orbit, orbit] at hs
  have ni : ∀ i, Nonneg (d * x ^ i) := fun i => nd.mul (nx.pow i)
  have h1 := supp_mul (ni i) (ni j) (ny.pow j) hs
  have h2 : d * x ^ i * y ^ j = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, j = i + (k + 1) := ⟨j - i - 1, by omega⟩
    rw [pow_add, ← mul_assoc, home, pow_succ', ← mul_assoc, e2, zero_mul]
  rw [h2, home] at h1
  ext r s
  by_contra h3
  have h4 : (r, s) ∈ supp (0 : Matrix (Fin D) (Fin D) K) := by
    rw [h1]
    exact h3
  exact h4 rfl

variable {Q A : Type} {M : QueueMachine Q A} {nq : Q → ℕ} {nm : A → ℕ}

/-- The machine. Let the equations of a machine and a start word hold behind a nonzero matrix `F` with
nonnegative entries and `F F = F`. The letters have nonnegative entries and keep the row space of `F`. Then the
machine reaches the state `z₀`. -/
theorem reaches_of_front {F : Matrix (Fin D) (Fin D) K} {a : ℕ → Matrix (Fin D) (Fin D) K}
    (hF : F * F = F) (hF0 : Nonneg F) (hFne : F ≠ 0) (ha : ∀ s, Nonneg (a s)) {z₀ q₀ : Q}
    {Ql : List Q} {Al : List A} (hQ : ∀ q, q ∈ Ql) (hA : ∀ b, b ∈ Al) {w : List A}
    (hne : ∀ i, (M.run (q₀, w) i).2 ≠ [])
    (hc : ∀ s ∈ runNames nq nm Ql Al, F * a s * F = F * a s)
    (he : ∀ e ∈ runEqs M nq nm z₀ q₀ Ql Al (w.map nm), F * sumW a e.1 = F * sumW a e.2) :
    M.Reaches (q₀, w) z₀ := by
  classical
  by_contra hno
  have hz : ∀ i, (M.run (q₀, w) i).1 ≠ z₀ := fun i hi => hno ⟨i, hi⟩
  let b : ℕ → Matrix (Fin D) (Fin D) K := behind F a
  -- the names are closed
  have m9 : ∀ s, s < 9 → s ∈ runNames nq nm Ql Al := fun s hs => by
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    interval_cases s <;> decide
  have mS : ∀ q, stateN (nq q) ∈ runNames nq nm Ql Al := fun q =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hQ q, rfl⟩))
  have mA : ∀ c, letterN (nm c) ∈ runNames nq nm Ql Al := fun c =>
    List.mem_append_right _ (List.mem_map.2 ⟨c, hA c, rfl⟩)
  have m0 : ∀ n, ∀ s ∈ List.replicate n 0, s ∈ runNames nq nm Ql Al := fun n s hs => by
    rw [List.eq_of_mem_replicate hs]
    exact m9 0 (by omega)
  have unit : ∀ s ∈ runNames nq nm Ql Al, F * b s = b s ∧ b s * F = b s := fun s hs =>
    ⟨front_behind hF s, behind_front hF (hc s hs)⟩
  have pos : ∀ s, Nonneg (F + b s) := fun s => by
    have h1 : F + b s = F * a s := by
      show F + (F * a s - F) = _
      abel
    rw [h1]
    exact hF0.mul (ha s)
  -- an equation with one word on each side
  have word : ∀ s v, s ∈ runNames nq nm Ql Al → F * matW b (s :: v) = matW b (s :: v) := by
    intro s v hs
    show F * (b s * matW b v) = b s * matW b v
    rw [← mul_assoc, (unit s hs).1]
  have two : ∀ {s v s' v'}, relE [s :: v] [s' :: v'] ∈ runEqs M nq nm z₀ q₀ Ql Al (w.map nm) →
      (∀ m ∈ s :: v, m ∈ runNames nq nm Ql Al) → (∀ m ∈ s' :: v', m ∈ runNames nq nm Ql Al) →
        matW b (s :: v) = matW b (s' :: v') := by
    intro s v s' v' hm h1 h2
    have h3 := sum_of_relE hF (B := [s :: v]) (C := [s' :: v'])
      (fun u hu m hmu => by
        rw [List.mem_singleton.1 hu] at hmu
        exact hc m (h1 m hmu))
      (fun u hu m hmu => by
        rw [List.mem_singleton.1 hu] at hmu
        exact hc m (h2 m hmu)) (he _ hm)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    rwa [word s v (h1 s List.mem_cons_self), word s' v' (h2 s' List.mem_cons_self)] at h3
  have zero : ∀ {s v}, relE [s :: v] [] ∈ runEqs M nq nm z₀ q₀ Ql Al (w.map nm) →
      (∀ m ∈ s :: v, m ∈ runNames nq nm Ql Al) → matW b (s :: v) = 0 := by
    intro s v hm h1
    have h3 := sum_of_relE hF (B := [s :: v]) (C := [])
      (fun u hu m hmu => by
        rw [List.mem_singleton.1 hu] at hmu
        exact hc m (h1 m hmu)) (fun u hu => absurd hu List.not_mem_nil) (he _ hm)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h3
    rwa [word s v (h1 s List.mem_cons_self)] at h3
  have cell : ∀ e ∈ shiftEqs, e ∈ runEqs M nq nm z₀ q₀ Ql Al (w.map nm) := fun e h =>
    List.mem_append_left _ (List.mem_append_left _ h)
  have small : ∀ v : List ℕ, (∀ m ∈ v, m < 9) → ∀ m ∈ v, m ∈ runNames nq nm Ql Al :=
    fun v hv m hm => m9 m (hv m hm)
  have nine : ∀ v : List ℕ, (∀ m ∈ v, m < 9) → v ≠ [] → F * matW b v = matW b v := by
    intro v hv hn
    cases v with
    | nil => exact absurd rfl hn
    | cons s v => exact word s v (m9 s (hv s List.mem_cons_self))
  -- the equations of the cells
  have sums : ∀ {B C : List (List ℕ)}, relE B C ∈ shiftEqs → (∀ u ∈ B, ∀ m ∈ u, m < 9) →
      (∀ u ∈ C, ∀ m ∈ u, m < 9) →
        (B.map fun u => F * matW b u).sum = (C.map fun u => F * matW b u).sum := fun h h1 h2 =>
    sum_of_relE hF (fun u hu m hm => hc m (m9 m (h1 u hu m hm)))
      (fun u hu m hm => hc m (m9 m (h2 u hu m hm))) (he _ (cell _ h))
  have q1 : b 0 * b 1 + b 3 = F := by
    have h := sums (B := [[0, 1], [3]]) (C := [[]]) (by simp [shiftEqs]) (by decide) (by decide)
    simpa [matW, ← mul_assoc, (unit 0 (m9 0 (by omega))).1, (unit 3 (m9 3 (by omega))).1] using h
  have q2 : b 1 * b 0 + b 2 = F := by
    have h := sums (B := [[1, 0], [2]]) (C := [[]]) (by simp [shiftEqs]) (by decide) (by decide)
    simpa [matW, ← mul_assoc, (unit 1 (m9 1 (by omega))).1, (unit 2 (m9 2 (by omega))).1] using h
  have q3 : b 2 * b 1 = 0 := by
    have h := zero (s := 2) (v := [1]) (cell _ (by simp [shiftEqs])) (small _ (by decide))
    simpa [matW] using h
  have q5 : b 6 + b 7 = F := by
    have h := sums (B := [[6], [7]]) (C := [[]]) (by simp [shiftEqs]) (by decide) (by decide)
    simpa [matW, (unit 6 (m9 6 (by omega))).1, (unit 7 (m9 7 (by omega))).1] using h
  have q6 : b 6 * b 6 = b 6 := by
    have h := two (s := 6) (v := [6]) (s' := 6) (v' := []) (cell _ (by simp [shiftEqs])) (small _ (by decide))
      (small _ (by decide))
    simpa [matW] using h
  have q7 : ∀ s t, relE [[s, t, s]] [] ∈ shiftEqs → s < 9 → t < 9 → b s * b t * b s = 0 := by
    intro s t hm hs ht
    have h := zero (s := s) (v := [t, s]) (cell _ hm) (small _ fun m hm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> assumption)
    simpa [matW, ← mul_assoc] using h
  have q8 : b 4 = b 0 + b 0 * b 4 := by
    have h := sums (B := [[4]]) (C := [[0], [0, 4]]) (by simp [shiftEqs]) (by decide) (by decide)
    simpa [matW, ← mul_assoc, (unit 0 (m9 0 (by omega))).1, (unit 4 (m9 4 (by omega))).1] using h
  have q9 : b 5 = b 1 + b 5 * b 1 := by
    have h := sums (B := [[5]]) (C := [[1], [5, 1]]) (by simp [shiftEqs]) (by decide) (by decide)
    simpa [matW, ← mul_assoc, (unit 1 (m9 1 (by omega))).1, (unit 5 (m9 5 (by omega))).1] using h
  obtain ⟨nx, ny, nd, hd⟩ := start_ne_zero hF hF0 hFne (unit 0 (m9 0 (by omega))) (unit 1 (m9 1 (by omega)))
    (unit 2 (m9 2 (by omega))) (unit 4 (m9 4 (by omega))) (unit 5 (m9 5 (by omega)))
    (unit 6 (m9 6 (by omega))) (unit 7 (m9 7 (by omega))) (pos 0) (pos 1) (pos 2) (pos 4) (pos 5) (pos 6)
    (pos 7) q2 q3 q5 q6 (q7 6 0 (by simp [shiftEqs]) (by omega) (by omega))
    (q7 7 0 (by simp [shiftEqs]) (by omega) (by omega)) (q7 6 1 (by simp [shiftEqs]) (by omega) (by omega))
    (q7 7 1 (by simp [shiftEqs]) (by omega) (by omega)) q8 q9
  -- the equations of the machine
  have rep : ∀ n, matW b (List.replicate n 0) = b 0 ^ n := by
    intro n
    unfold matW
    rw [List.map_replicate, List.prod_replicate]
  have mach : ∀ q, q ≠ z₀ → ∀ e, (e ∈ relE [[stateN (nq q), 3]] [] :: Al.flatMap fun c => moveEqs M nq nm q c) →
      e ∈ runEqs M nq nm z₀ q₀ Ql Al (w.map nm) := by
    intro q hq e h
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hQ q, ?_⟩))
    rw [if_neg hq]
    exact h
  have move : ∀ q, q ≠ z₀ → ∀ c, ∀ e ∈ moveEqs M nq nm q c,
      e ∈ runEqs M nq nm z₀ q₀ Ql Al (w.map nm) := fun q hq c e h =>
    mach q hq e (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c, hA c, h⟩))
  have r1 : ∀ q c, q ≠ z₀ → b (stateN (nq q)) * b (letterN (nm c)) * b 0 * b (stateN (nq (M.next q c))) =
      b (stateN (nq q)) * b (letterN (nm c)) * b 0 := by
    intro q c hq
    have h := two (s := stateN (nq q)) (v := [letterN (nm c), 0, stateN (nq (M.next q c))]) (s' := stateN (nq q))
      (v' := [letterN (nm c), 0]) (move q hq c _ List.mem_cons_self)
      (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        exacts [mS q, mA c, m9 0 (by omega), mS _])
      (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        exacts [mS q, mA c, m9 0 (by omega)])
    simpa [matW, ← mul_assoc] using h
  have r2 : ∀ q c, q ≠ z₀ → b (stateN (nq q)) * b (letterN (nm c)) * b 0 * b 8 =
      b (stateN (nq q)) * b (letterN (nm c)) * b 8 * b 0 ^ (M.out q c).length := by
    intro q c hq
    have h := two (s := stateN (nq q)) (v := [letterN (nm c), 0, 8]) (s' := stateN (nq q))
      (v' := letterN (nm c) :: 8 :: List.replicate (M.out q c).length 0)
      (move q hq c _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl
        exacts [mS q, mA c, m9 0 (by omega), m9 8 (by omega)])
      (fun m hm => by
        rcases List.mem_cons.1 hm with rfl | hm
        · exact mS q
        · rcases List.mem_cons.1 hm with rfl | hm
          · exact mA c
          · rcases List.mem_cons.1 hm with rfl | hm
            · exact m9 8 (by omega)
            · exact m0 _ m hm)
    have h1 : matW b (stateN (nq q) :: letterN (nm c) :: 8 :: List.replicate (M.out q c).length 0) =
        b (stateN (nq q)) * (b (letterN (nm c)) * (b 8 * matW b (List.replicate (M.out q c).length 0))) := rfl
    rw [h1, rep] at h
    simpa [matW, ← mul_assoc] using h
  have write : ∀ (s : ℕ) (u v : List ℕ), (∀ m ∈ s :: u, m ∈ runNames nq nm Ql Al) →
      (∀ e ∈ writeEqs (s :: u) v, e ∈ runEqs M nq nm z₀ q₀ Ql Al (w.map nm)) → ∀ r (c : A),
        v[r]? = some (nm c) →
          matW b (s :: u) * b 0 ^ r * b (letterN (nm c)) = matW b (s :: u) * b 0 ^ r := by
    intro s u v hu hv r c hr
    have hlt : r < v.length := (List.getElem?_eq_some_iff.1 hr).1
    have hget : v.getD r 0 = nm c := by
      rw [List.getD_eq_getElem?_getD, hr]
      rfl
    have h := two (s := s) (v := u ++ (List.replicate r 0 ++ [letterN (nm c)])) (s' := s)
      (v' := u ++ List.replicate r 0)
      (hv _ (List.mem_map.2 ⟨r, List.mem_range.2 hlt, by rw [hget]; rfl⟩))
      (fun m hm => by
        have hm' : m ∈ (s :: u) ++ (List.replicate r 0 ++ [letterN (nm c)]) := hm
        rcases List.mem_append.1 hm' with hm | hm
        · exact hu m hm
        · rcases List.mem_append.1 hm with hm | hm
          · exact m0 _ m hm
          · rw [List.mem_singleton.1 hm]
            exact mA c)
      (fun m hm => by
        have hm' : m ∈ (s :: u) ++ List.replicate r 0 := hm
        rcases List.mem_append.1 hm' with hm | hm
        · exact hu m hm
        · exact m0 _ m hm)
    have e1 : matW b (s :: (u ++ (List.replicate r 0 ++ [letterN (nm c)]))) =
        matW b (s :: u) * b 0 ^ r * b (letterN (nm c)) := by
      rw [show s :: (u ++ (List.replicate r 0 ++ [letterN (nm c)])) =
        (s :: u) ++ (List.replicate r 0 ++ [letterN (nm c)]) from rfl, matW_append, matW_append, rep, matW_single,
          mul_assoc]
    have e2 : matW b (s :: (u ++ List.replicate r 0)) = matW b (s :: u) * b 0 ^ r := by
      rw [show s :: (u ++ List.replicate r 0) = (s :: u) ++ List.replicate r 0 from rfl, matW_append, rep]
    rw [e1, e2] at h
    exact h
  have r3 : ∀ q c, q ≠ z₀ → ∀ r c', (M.out q c)[r]? = some c' →
      b (stateN (nq q)) * b (letterN (nm c)) * b 8 * b 0 ^ r * b (letterN (nm c')) =
        b (stateN (nq q)) * b (letterN (nm c)) * b 8 * b 0 ^ r := by
    intro q c hq r c' hr
    have h := write (stateN (nq q)) [letterN (nm c), 8] ((M.out q c).map nm)
      (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        exacts [mS q, mA c, m9 8 (by omega)])
      (fun e h => move q hq c e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) r c'
      (by rw [List.getElem?_map, hr]; rfl)
    have h1 : matW b [stateN (nq q), letterN (nm c), 8] = b (stateN (nq q)) * b (letterN (nm c)) * b 8 := by
      simp [matW, ← mul_assoc]
    rwa [h1] at h
  have start : ∀ e ∈ startEqs (nq q₀) (w.map nm), e ∈ runEqs M nq nm z₀ q₀ Ql Al (w.map nm) :=
    fun e h => List.mem_append_right _ h
  have s1 : b 2 * b (stateN (nq q₀)) = b 2 := by
    have h := two (s := 2) (v := [stateN (nq q₀)]) (s' := 2) (v' := []) (start _ List.mem_cons_self)
      (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        exacts [m9 2 (by omega), mS q₀])
      (small _ (by decide))
    simpa [matW] using h
  have s2 : b 2 * b 8 = b 2 * b 0 ^ w.length := by
    have h := two (s := 2) (v := [8]) (s' := 2) (v' := List.replicate (w.map nm).length 0)
      (start _ (List.mem_cons_of_mem _ List.mem_cons_self)) (small _ (by decide)) (fun m hm => by
        rcases List.mem_cons.1 hm with rfl | hm
        · exact m9 2 (by omega)
        · exact m0 _ m hm)
    have h1 : matW b (2 :: List.replicate (w.map nm).length 0) =
        b 2 * matW b (List.replicate (w.map nm).length 0) := rfl
    rw [h1, rep, List.length_map] at h
    simpa [matW] using h
  have s3 : ∀ r c, w[r]? = some c → b 2 * b 0 ^ r * b (letterN (nm c)) = b 2 * b 0 ^ r := by
    intro r c hr
    have h := write 2 [] (w.map nm) (small _ (by decide))
      (fun e h => start e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) r c
      (by rw [List.getElem?_map, hr]; rfl)
    rwa [matW_single] at h
  have run := fun i => run_in_monoid M z₀ (t := fun q => b (stateN (nq q))) (s := fun c => b (letterN (nm c)))
    (x := b 0) (u := b 8) (d := b 2) r1 r2 r3 s1 s2 s3 hne i fun j _ => hz j
  refine hd (run_ends nx ny nd (unit 0 (m9 0 (by omega))).2 (unit 2 (m9 2 (by omega))).2 q1 q3 fun i => ?_)
  have h1 := (run i).1
  have h2 : b (stateN (nq (M.run (q₀, w) i).1)) * b 3 = 0 := by
    have h := zero (s := stateN (nq (M.run (q₀, w) i).1)) (v := [3]) (mach _ (hz i) _ List.mem_cons_self)
      (fun m hm => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        exacts [mS _, m9 3 (by omega)])
    simpa [matW] using h
  have h3 : b 2 * b 0 ^ i * b (stateN (nq (M.run (q₀, w) i).1)) = b 2 * b 0 ^ i := h1
  rw [← h3, mul_assoc, h2, mul_zero]

end Observer

end ObservationBoundary.Meta.MatrixTermination
