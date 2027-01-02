/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.OneRulePolynomial
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

/-!
# One string rewriting rule and linear functions over an ordered field

Linear functions `m a * x + c a` with `m a` of at least one and nonnegative `c a` in a linearly ordered field
orient one string rule under the same condition as over the natural numbers, with numbers `m` in the field.
One rule is oriented by linear functions over the rational numbers and by no strictly monotone polynomials
over the natural numbers. The rational and the real numbers orient the same rules.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

section Fractions

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The value of a word for linear functions over the field. -/
def qVal (m c : ℕ → K) : List ℕ → K → K
  | [], x => x
  | a :: w, x => m a * qVal m c w x + c a

/-- The sum over the places of `a` of the products of the numbers in front of the place. -/
def qPre (m : ℕ → K) (a : ℕ) : List ℕ → K
  | [] => 0
  | x :: w => m x * qPre m a w + if x = a then 1 else 0

/-- Linear functions over the field lower the value of `u` to the value of `v` by at least one positive
number, for all nonnegative arguments. -/
def FieldOriented (K : Type*) [Field K] [LinearOrder K] (u v : List ℕ) : Prop :=
  ∃ m c : ℕ → K, (∀ a, 1 ≤ m a ∧ 0 ≤ c a) ∧ ∃ δ : K, 0 < δ ∧ ∀ x, 0 ≤ x → qVal m c v x + δ ≤ qVal m c u x

variable {m c : ℕ → K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem qVal_eq (m c : ℕ → K) (w : List ℕ) (x : K) :
    qVal m c w x = (w.map m).prod * x + qVal m c w 0 := by
  induction w with
  | nil =>
    show x = (List.map m []).prod * x + 0
    rw [List.map_nil, List.prod_nil, one_mul, add_zero]
  | cons a w ih =>
    show m a * qVal m c w x + c a = _ * x + (m a * qVal m c w 0 + c a)
    rw [ih, List.map_cons, List.prod_cons]
    ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem qVal_zero (m c : ℕ → K) (w : List ℕ) {L : Finset ℕ} (hL : ∀ x ∈ w, x ∈ L) :
    qVal m c w 0 = ∑ a ∈ L, c a * qPre m a w := by
  induction w with
  | nil => exact (Finset.sum_eq_zero fun a _ => mul_zero _).symm
  | cons b w ih =>
    show m b * qVal m c w 0 + c b = ∑ a ∈ L, c a * (m b * qPre m a w + if b = a then 1 else 0)
    rw [ih fun x hx => hL x (List.mem_cons_of_mem _ hx), Finset.mul_sum]
    have h : ∀ a ∈ L, c a * (m b * qPre m a w + if b = a then 1 else 0) =
        m b * (c a * qPre m a w) + if b = a then c a else 0 := fun a _ => by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (hL b List.mem_cons_self)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem qPre_eq_zero (m : ℕ → K) {a : ℕ} {w : List ℕ} (h : a ∉ w) : qPre m a w = 0 := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    show m x * qPre m a w + (if x = a then 1 else 0) = 0
    rw [ih fun h1 => h (List.mem_cons_of_mem _ h1),
      if_neg (show ¬ x = a from fun h1 => h (h1 ▸ List.mem_cons_self)), mul_zero, add_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem qPre_one (a : ℕ) (w : List ℕ) : qPre (fun _ => (1 : K)) a w = w.count a := by
  induction w with
  | nil => exact Nat.cast_zero.symm
  | cons x w ih =>
    show 1 * qPre (fun _ => (1 : K)) a w + (if x = a then 1 else 0) = _
    rw [ih, one_mul, List.count_cons]
    by_cases h : x = a
    · rw [if_pos h, if_pos (by simpa using h), Nat.cast_add, Nat.cast_one]
    · rw [if_neg h, if_neg (by simpa using h), Nat.add_zero, add_zero]

theorem one_le_prod_map (hm : ∀ a, 1 ≤ m a) (w : List ℕ) : 1 ≤ (w.map m).prod := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hm a) ih

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem prod_diff_field (m : ℕ → K) {u v : List ℕ} (h : ∀ x, u.count x ≤ v.count x) :
    (v.map m).prod = (u.map m).prod * ((v.diff u).map m).prod := by
  rw [← List.prod_append, ← List.map_append]
  exact ((List.subperm_append_diff_self_of_count_le fun x _ => h x).map m).prod_eq.symm

/-- Linear functions over the field orient the rule `u -> v` if and only if some letter occurs more
often in `u` than in `v`, or for some numbers `m` of at least one, equal to one for the letters that occur
more often in `v`, some letter has a larger sum of prefix products in `u` than in `v`. -/
theorem fieldOriented_iff (u v : List ℕ) : FieldOriented K u v ↔
    (∃ a, v.count a < u.count a) ∨ ∃ m : ℕ → K, (∀ x, 1 ≤ m x) ∧
      (∀ x, u.count x < v.count x → m x = 1) ∧ ∃ a, qPre m a v < qPre m a u := by
  have hLu : ∀ x ∈ u, x ∈ (u ++ v).toFinset := fun x hx => List.mem_toFinset.2 (List.mem_append_left _ hx)
  have hLv : ∀ x ∈ v, x ∈ (u ++ v).toFinset := fun x hx => List.mem_toFinset.2 (List.mem_append_right _ hx)
  -- a larger sum for one letter and a product that does not grow give an orientation
  have key : ∀ m : ℕ → K, (∀ x, 1 ≤ m x) → (v.map m).prod ≤ (u.map m).prod → ∀ a,
      qPre m a v < qPre m a u → FieldOriented K u v := by
    intro m hm hp a ha
    refine ⟨m, fun x => if x = a then 1 else 0, fun x => ⟨hm x, by
      show (0 : K) ≤ if x = a then 1 else 0
      split_ifs
      · exact zero_le_one
      · exact le_rfl⟩, qPre m a u - qPre m a v, sub_pos.2 ha, fun x hx => ?_⟩
    have h1 : ∀ w : List ℕ, (∀ x ∈ w, x ∈ insert a (u ++ v).toFinset) →
        qVal m (fun x => if x = a then 1 else 0) w 0 = qPre m a w := fun w hw => by
      rw [qVal_zero m _ w hw, Finset.sum_eq_single a (fun b _ hb => by rw [if_neg hb, zero_mul])
        fun h => absurd (Finset.mem_insert_self _ _) h, if_pos rfl, one_mul]
    rw [qVal_eq m _ v, qVal_eq m _ u, h1 v fun x hx => Finset.mem_insert_of_mem (hLv x hx),
      h1 u fun x hx => Finset.mem_insert_of_mem (hLu x hx)]
    have h2 := mul_le_mul_of_nonneg_right hp hx
    linarith
  constructor
  · rintro ⟨m, c, hmc, δ, hδ, h⟩
    have hm := fun a => (hmc a).1
    by_cases hc : ∃ a, v.count a < u.count a
    · exact Or.inl hc
    push_neg at hc
    refine Or.inr ⟨m, hm, ?_, ?_⟩
    · -- the product of `v` is at most the product of `u`
      have h1 : (v.map m).prod ≤ (u.map m).prod := by
        by_contra h2
        have h3 : 0 < (v.map m).prod - (u.map m).prod := sub_pos.2 (not_le.1 h2)
        let x := (|qVal m c u 0| + |qVal m c v 0|) / ((v.map m).prod - (u.map m).prod)
        have hx : 0 ≤ x := div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) h3.le
        have h4 := h x hx
        rw [qVal_eq m c v, qVal_eq m c u] at h4
        have h5 : ((v.map m).prod - (u.map m).prod) * x = |qVal m c u 0| + |qVal m c v 0| :=
          mul_div_cancel₀ _ h3.ne'
        have h6 := le_abs_self (qVal m c u 0)
        have h7 := neg_abs_le (qVal m c v 0)
        nlinarith
      rw [prod_diff_field m hc] at h1
      have hpu : 0 < (u.map m).prod := lt_of_lt_of_le one_pos (one_le_prod_map hm u)
      have h3 : ((v.diff u).map m).prod ≤ 1 := by
        by_contra h4
        have := mul_lt_mul_of_pos_left (not_le.1 h4) hpu
        rw [mul_one] at this
        exact absurd h1 (not_le.2 this)
      intro x hx
      have h4 : x ∈ v.diff u := List.count_pos_iff.1 (by rw [List.count_diff]; omega)
      have h5 : ((v.diff u).map m).prod = m x * (((v.diff u).erase x).map m).prod := by
        rw [← List.prod_cons, ← List.map_cons]
        exact ((List.perm_cons_erase h4).map m).prod_eq
      have h6 := one_le_prod_map hm ((v.diff u).erase x)
      have h7 := hm x
      rw [h5] at h3
      refine le_antisymm ?_ h7
      calc m x = m x * 1 := (mul_one _).symm
        _ ≤ m x * (((v.diff u).erase x).map m).prod := mul_le_mul_of_nonneg_left h6 (zero_le_one.trans h7)
        _ ≤ 1 := h3
    · by_contra h1
      push_neg at h1
      have h2 := h 0 le_rfl
      rw [qVal_zero m c v hLv, qVal_zero m c u hLu] at h2
      have h3 : ∑ a ∈ (u ++ v).toFinset, c a * qPre m a u ≤ ∑ a ∈ (u ++ v).toFinset, c a * qPre m a v :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h1 a) (hmc a).2
      linarith
  · rintro (⟨a, ha⟩ | ⟨m, hm, hmA, a, ha⟩)
    · refine key (fun _ => 1) (fun _ => le_rfl) ?_ a ?_
      · rw [List.map_const', List.map_const', List.prod_replicate, List.prod_replicate, one_pow, one_pow]
      · rw [qPre_one, qPre_one]
        exact Nat.cast_lt.2 ha
    · by_cases hc : ∃ b, v.count b < u.count b
      · obtain ⟨b, hb⟩ := hc
        refine key (fun _ => 1) (fun _ => le_rfl) ?_ b ?_
        · rw [List.map_const', List.map_const', List.prod_replicate, List.prod_replicate, one_pow, one_pow]
        · rw [qPre_one, qPre_one]
          exact Nat.cast_lt.2 hb
      push_neg at hc
      refine key m hm ?_ a ha
      have h2 : ((v.diff u).map m).prod = 1 := by
        refine List.prod_eq_one fun y hy => ?_
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        have h3 := List.count_pos_iff.2 hz
        rw [List.count_diff] at h3
        exact hmA z (by omega)
      rw [prod_diff_field m hc, h2, mul_one]

/-- The rule `z z z z a a z -> a a z z z z z a` with `a = 0` and `z = 1` is oriented by linear
functions over the rational numbers and by no strictly monotone polynomials over the natural numbers. -/
theorem fractions_not_polynomial :
    FieldOriented ℚ [1, 1, 1, 1, 0, 0, 1] [0, 0, 1, 1, 1, 1, 1, 0] ∧
      ¬ PolyOriented [([1, 1, 1, 1, 0, 0, 1], [0, 0, 1, 1, 1, 1, 1, 0])] := by
  have hA : ([1, 1, 1, 1, 0, 0, 1] : List ℕ).count 0 < ([0, 0, 1, 1, 1, 1, 1, 0] : List ℕ).count 0 := by decide
  constructor
  · refine (fieldOriented_iff _ _).2 (Or.inr ⟨fun x => if x = 1 then 3 / 2 else 1, fun x => ?_,
      fun x hx => ?_, 0, ?_⟩)
    · show (1 : ℚ) ≤ if x = 1 then 3 / 2 else 1
      split_ifs <;> norm_num
    · show (if x = 1 then (3 / 2 : ℚ) else 1) = 1
      refine if_neg ?_
      rintro rfl
      revert hx
      decide
    · norm_num [qPre]
  · intro h
    -- the sums for the two letters
    have key : ∀ m : ℕ → ℕ, m 0 = 1 →
        pre m 0 [1, 1, 1, 1, 0, 0, 1] < pre m 0 [0, 0, 1, 1, 1, 1, 1, 0] := fun m h0 => by
      have e1 : pre m 0 [1, 1, 1, 1, 0, 0, 1] = 2 * m 1 ^ 4 := by
        simp only [pre, h0]
        norm_num
        ring
      have e2 : pre m 0 [0, 0, 1, 1, 1, 1, 1, 0] = m 1 ^ 5 + 2 := by
        simp only [pre, h0]
        norm_num
        ring
      rw [e1, e2]
      rcases Nat.lt_or_ge (m 1) 2 with h1 | h1
      · interval_cases m 1 <;> norm_num
      · calc 2 * m 1 ^ 4 ≤ m 1 * m 1 ^ 4 := Nat.mul_le_mul_right _ h1
          _ = m 1 ^ 5 := by ring
          _ < m 1 ^ 5 + 2 := by omega
    have other : ∀ m : ℕ → ℕ, m 0 = 1 → ∀ l, l ≠ 0 →
        pre m l [1, 1, 1, 1, 0, 0, 1] = pre m l [0, 0, 1, 1, 1, 1, 1, 0] := fun m h0 l hl => by
      have hl' : ¬ 0 = l := fun h => hl h.symm
      simp only [pre, h0, if_neg hl']
      ring
    have hle : ∀ m : ℕ → ℕ, m 0 = 1 → ∀ l,
        pre m l [1, 1, 1, 1, 0, 0, 1] ≤ pre m l [0, 0, 1, 1, 1, 1, 1, 0] := fun m h0 l => by
      by_cases hl : l = 0
      · subst hl
        exact (key m h0).le
      · exact (other m h0 l hl).le
    have hc : ∀ x, ([1, 1, 1, 1, 0, 0, 1] : List ℕ).count x ≤ ([0, 0, 1, 1, 1, 1, 1, 0] : List ℕ).count x :=
      fun x => by
        have := hle (fun _ => 1) rfl x
        rwa [pre_one, pre_one] at this
    rcases (onePoly_iff _ polyOriented_of_nat id).1 h with h1 | ⟨m, _, hmA, a, ha, h1⟩
    · rcases (oneRule_iff _).1 h1 with ⟨a, _, h2⟩ | ⟨m, _, hmA, a, _, h2⟩
      · exact absurd h2 (not_lt.2 (hc a))
      · exact absurd h2 (not_lt.2 (hle m (hmA 0 hA) a))
    · have h0 : m 0 = 1 := hmA 0 hA
      by_cases ha0 : a = 0
      · subst ha0
        exact absurd h1 (key m h0).ne
      · have h2 := other (fun _ => 1) rfl a ha0
        rw [pre_one, pre_one] at h2
        exact absurd h2 ha.ne

/-- The rational numbers inside the field. -/
theorem qPre_cast (r : ℕ → ℚ) (a : ℕ) (w : List ℕ) :
    qPre (fun x => (r x : K)) a w = ((qPre r a w : ℚ) : K) := by
  induction w with
  | nil => exact Rat.cast_zero.symm
  | cons x w ih =>
    show (r x : K) * qPre (fun x => (r x : K)) a w + (if x = a then 1 else 0) =
      ((r x * qPre r a w + if x = a then 1 else 0 : ℚ) : K)
    rw [ih]
    split_ifs <;> push_cast <;> ring

theorem continuous_qPre (a : ℕ) (w : List ℕ) : Continuous fun m : ℕ → ℝ => qPre m a w := by
  induction w with
  | nil => exact continuous_const
  | cons x w ih => exact ((continuous_apply x).mul ih).add continuous_const

/-- Linear functions over the rational numbers orient a string rule if and only if linear functions
over the real numbers do. -/
theorem fieldOriented_rat_iff_real (u v : List ℕ) : FieldOriented ℚ u v ↔ FieldOriented ℝ u v := by
  rw [fieldOriented_iff, fieldOriented_iff]
  constructor
  · rintro (h | ⟨m, hm, hmA, a, ha⟩)
    · exact Or.inl h
    · refine Or.inr ⟨fun x => (m x : ℝ), fun x => ?_, fun x hx => ?_, a, ?_⟩
      · show (1 : ℝ) ≤ (m x : ℝ)
        exact_mod_cast hm x
      · show ((m x : ℚ) : ℝ) = 1
        rw [hmA x hx, Rat.cast_one]
      rw [qPre_cast, qPre_cast]
      exact_mod_cast ha
  · rintro (h | ⟨m, hm, hmA, a, ha⟩)
    · exact Or.inl h
    -- rational numbers above `m x` that tend to `m x`, and the number one for `m x = 1`
    have hr : ∀ x, ∃ r : ℕ → ℚ, (∀ n, 1 ≤ r n) ∧ (m x = 1 → ∀ n, r n = 1) ∧
        Filter.Tendsto (fun n => (r n : ℝ)) Filter.atTop (nhds (m x)) := fun x => by
      by_cases h1 : m x = 1
      · refine ⟨fun _ => 1, fun _ => le_rfl, fun _ _ => rfl, ?_⟩
        rw [h1]
        show Filter.Tendsto (fun _ : ℕ => ((1 : ℚ) : ℝ)) Filter.atTop (nhds 1)
        rw [Rat.cast_one]
        exact tendsto_const_nhds
      · have h2 : ∀ n : ℕ, ∃ q : ℚ, m x < q ∧ (q : ℝ) < m x + 1 / ((n : ℝ) + 1) := fun n =>
          exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
        choose r h3 h4 using h2
        refine ⟨r, fun n => ?_, fun h => absurd h h1, ?_⟩
        · have := (hm x).trans (h3 n).le
          exact_mod_cast this
        · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (h3 n).le)
            fun n => (h4 n).le
          have := (tendsto_const_nhds (x := m x)).add (tendsto_one_div_add_atTop_nhds_zero_nat : Filter.Tendsto
            (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0))
          rwa [add_zero] at this
    choose r h1 h2 h3 using hr
    have h4 : Filter.Tendsto (fun n : ℕ => fun x => (r x n : ℝ)) Filter.atTop (nhds m) := tendsto_pi_nhds.2 h3
    have h5 := ((continuous_qPre a v).tendsto m).comp h4
    have h6 := ((continuous_qPre a u).tendsto m).comp h4
    obtain ⟨n, hn⟩ := (h5.eventually_lt h6 ha).exists
    refine Or.inr ⟨fun x => r x n, fun x => h1 x n, fun x hx => h2 x (hmA x hx) n, a, ?_⟩
    have h7 : qPre (fun x => (r x n : ℝ)) a v < qPre (fun x => (r x n : ℝ)) a u := hn
    rw [qPre_cast (fun x => r x n), qPre_cast (fun x => r x n)] at h7
    exact_mod_cast h7

end Fractions

end ObservationBoundary.Meta.MatrixTermination
