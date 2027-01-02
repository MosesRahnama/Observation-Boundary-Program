/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.TwoExponentialRules

set_option autoImplicit false

/-!
# Three lemmas in the form of the paper

The modules `TwoStringRules.lean` and `TwoExponentialRules.lean` prove three lemmas in the form that their
theorems use. This module gives the same lemmas in the form of the paper.

* `sums_bounds`: the bounds for the sums of the first pair of rules.
* `gap_real`: the two inequalities for real numbers.
* `Hgt.le_of_frequently`, `Hgt.unique`: the comparison of heights for arbitrarily large arguments.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Filter

section Sums

variable {m : ℕ → ℕ} {E : List Eqn}

/-- The sums of the two inserted letters are below the bound of the rules, and so is the product of
the first two. The first two sums are positive. -/
theorem sums_bounds (hm : ∀ a, 1 ≤ m a) (hne : E ≠ []) :
    (1 ≤ sumS (gP m) (lam m) E ∧ 1 ≤ sumS (gQ m) (lam m) E) ∧
    sumS (gP m) (lam m) E < tot m E * tot m E * cop E ∧
    sumS (gQ m) (lam m) E < tot m E * tot m E * cop E ∧
    sumS (gR m) (lam m) E < tot m E * tot m E * cop E ∧
    sumS (gP m) (lam m) E * sumS (gQ m) (lam m) E < tot m E * tot m E * cop E := by
  obtain ⟨p1, p2⟩ := sumS_le (fun e => (g_bounds hm e).1) (lam_pos hm) E
  obtain ⟨q1, _⟩ := sumS_le (fun e => (g_bounds hm e).2.1) (lam_pos hm) E
  obtain ⟨b1, _⟩ := sumS_le (fun e => (g_bounds hm e).2.2) (lam_pos hm) E
  have pos : 1 ≤ sumS (gP m) (lam m) E ∧ 1 ≤ sumS (gQ m) (lam m) E := by
    cases E with
    | nil => exact absurd rfl hne
    | cons e E =>
      have hX : 1 ≤ (e.2.1.map m).prod := prod_pos_map hm _
      have hW : 1 ≤ (e.2.2.map m).prod := prod_pos_map hm _
      have hV : 1 ≤ rhs m e := hW.trans (Nat.le_add_left _ _)
      have h1 : 1 ≤ gP m e := Nat.mul_pos hX hX
      have h2 : 1 ≤ gQ m e := Nat.mul_pos hV hV
      exact ⟨h1.trans (Nat.le_add_right _ _), h2.trans (Nat.le_add_right _ _)⟩
  have hJ : 1 ≤ E.length := List.length_pos_iff.2 hne
  refine ⟨pos, ?_⟩
  change sumS (gP m) (lam m) E ≤ 1 * (E.length * tot m E) at p1
  change sumS (gQ m) (lam m) E ≤ 4 * (E.length * tot m E) at q1
  change sumS (gR m) (lam m) E ≤ 4 * (E.length * tot m E) at b1
  change 1 ≤ tot m E at p2
  have hC : cop E = 4 * (E.length * E.length) + 1 := rfl
  clear pos
  generalize sumS (gP m) (lam m) E = P at *
  generalize sumS (gQ m) (lam m) E = Q at *
  generalize sumS (gR m) (lam m) E = R at *
  generalize tot m E = L at *
  generalize cop E = C at *
  generalize E.length = J at *
  have hLL : 1 ≤ L * L := Nat.mul_pos p2 p2
  have hJL : 1 ≤ J * L := Nat.mul_pos hJ p2
  have n2 : J * L ≤ J * L * (J * L) := Nat.le_mul_of_pos_right _ hJL
  have n3 : L * L * C = 4 * (J * L * (J * L)) + L * L := by
    rw [hC]
    ring
  refine ⟨by omega, by omega, by omega, ?_⟩
  calc P * Q ≤ 1 * (J * L) * (4 * (J * L)) := Nat.mul_le_mul p1 q1
    _ = 4 * (J * L * (J * L)) := by ring
    _ < L * L * C := by omega

/-- Let the positive numbers `m` with `m 0 = m 1 = 1` not solve the equations. Two real numbers of at
least zero that satisfy both inequalities between the sums of the rules are zero. -/
theorem gap_real (hm : ∀ a, 1 ≤ m a) (h0 : m 0 = 1) (h1 : m 1 = 1) (hE : Pure E) (hne : E ≠ [])
    (hs : ¬ SolvesE m E) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (r1 : x * (pre m 0 (rule1 E).2 : ℝ) + y * (pre m 1 (rule1 E).2 : ℝ) ≤
      x * (pre m 0 (rule1 E).1 : ℝ) + y * (pre m 1 (rule1 E).1 : ℝ))
    (r2 : x * (pre m 0 (rule2 E).2 : ℝ) + y * (pre m 1 (rule2 E).2 : ℝ) ≤
      x * (pre m 0 (rule2 E).1 : ℝ) + y * (pre m 1 (rule2 E).1 : ℝ)) : x = 0 ∧ y = 0 := by
  have key : ∀ {a b c d : ℕ}, x * (a : ℝ) + y * (b : ℝ) ≤ x * (c : ℝ) + y * (d : ℝ) →
      Real.exp x ^ a * Real.exp y ^ b ≤ Real.exp x ^ c * Real.exp y ^ d := fun {a b c d} h => by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
      ← Real.exp_add, Real.exp_le_exp]
    linarith
  obtain ⟨g1, g2⟩ := gap hm h0 h1 hE hne hs (Real.one_le_exp hx) (Real.one_le_exp hy) (key r1) (key r2)
  exact ⟨(Real.exp_eq_one_iff x).1 g1, (Real.exp_eq_one_iff y).1 g2⟩

end Sums

/-- A power with a fixed exponent is below the power of two for large arguments. -/
theorem pow_lt_two_pow_large (c : ℕ) : ∀ᶠ n : ℕ in atTop, n ^ c < 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt c (one_lt_two : (1 : ℝ) < 2)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h3 := (div_lt_one h2).1 hn
  exact_mod_cast h3

/-- A function that is at most another one at arbitrarily large arguments has at most its height. -/
theorem Hgt.le_of_frequently {F G : ℕ → ℕ} {i j : ℕ} (hF : Hgt i F) (hG : Hgt j G)
    (h : ∃ᶠ n in atTop, F n ≤ G n) : i ≤ j := by
  by_contra hij
  obtain ⟨⟨N1, h1⟩, _, _⟩ := hF
  obtain ⟨_, ⟨c, N2, _, h2⟩, _⟩ := hG
  obtain ⟨n, h3, h4, h5, h6⟩ := (h.and_eventually ((pow_lt_two_pow_large c).and
    ((eventually_ge_atTop N1).and (eventually_ge_atTop N2)))).exists
  have h7 : tower j (2 ^ n) ≤ tower j (n ^ c) := by
    calc tower j (2 ^ n) = tower (j + 1) n := tower_add j 1 n
      _ ≤ tower i n := tower_le (by omega) n
      _ ≤ F n := h1 n h5
      _ ≤ G n := h3
      _ ≤ tower j (n ^ c) := h2 n h6
  exact absurd ((tower_strictMono j).le_iff_le.1 h7) (not_le.2 h4)

/-- The height of a function is unique. -/
theorem Hgt.unique {F : ℕ → ℕ} {i j : ℕ} (hi : Hgt i F) (hj : Hgt j F) : i = j :=
  le_antisymm (hi.le hj fun _ => le_rfl) (hj.le hi fun _ => le_rfl)

end ObservationBoundary.Meta.MatrixTermination
