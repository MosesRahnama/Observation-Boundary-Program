/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.OneRuleFractions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# Finite string rewriting systems and linear functions over the rational and the real numbers

Linear functions `m a * x + c a` with `m a` of at least one and nonnegative `c a` over the rational numbers
orient the same finite string rewriting systems as such functions over the real numbers. The leading
coefficients generate a free abelian group of finite rank under multiplication. Rational numbers near a basis
keep all equations between products of the coefficients.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

section FieldSystems

/-- Linear functions over the field that lower the value of the left side of each rule by at least one
positive number, for all nonnegative arguments. -/
def SysField (K : Type*) [Field K] [LinearOrder K] (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ m c : ℕ → K, (∀ a, 1 ≤ m a ∧ 0 ≤ c a) ∧ ∃ δ : K, 0 < δ ∧
    ∀ ρ ∈ rs, ∀ x, 0 ≤ x → qVal m c ρ.2 x + δ ≤ qVal m c ρ.1 x

theorem qVal_drop_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m c : ℕ → K} {δ : K}
    (hδ : 0 < δ) (u v : List ℕ) : (∀ x, 0 ≤ x → qVal m c v x + δ ≤ qVal m c u x) ↔
      (v.map m).prod ≤ (u.map m).prod ∧ qVal m c v 0 + δ ≤ qVal m c u 0 := by
  constructor
  · intro h
    have h0 := h 0 le_rfl
    refine ⟨?_, h0⟩
    by_contra h1
    have h2 : 0 < (v.map m).prod - (u.map m).prod := sub_pos.2 (not_le.1 h1)
    obtain ⟨X, hX⟩ : ∃ X, X = (qVal m c u 0 - qVal m c v 0) / ((v.map m).prod - (u.map m).prod) := ⟨_, rfl⟩
    have h3 : 0 ≤ X := by
      rw [hX]
      exact div_nonneg (by linarith) h2.le
    have h4 := h X h3
    rw [qVal_eq m c v X, qVal_eq m c u X] at h4
    have h6 : ((v.map m).prod - (u.map m).prod) * X = qVal m c u 0 - qVal m c v 0 := by
      rw [hX]
      exact mul_div_cancel₀ _ h2.ne'
    rw [sub_mul] at h6
    linarith
  · rintro ⟨h1, h2⟩ x hx
    rw [qVal_eq m c v x, qVal_eq m c u x]
    have := mul_le_mul_of_nonneg_right h1 hx
    linarith

theorem qVal_cast (m c : ℕ → ℚ) (w : List ℕ) (x : ℚ) :
    qVal (fun a => (m a : ℝ)) (fun a => (c a : ℝ)) w (x : ℝ) = ((qVal m c w x : ℚ) : ℝ) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show (m a : ℝ) * qVal (fun a => (m a : ℝ)) (fun a => (c a : ℝ)) w x + (c a : ℝ) =
      ((m a * qVal m c w x + c a : ℚ) : ℝ)
    rw [ih]
    push_cast
    rfl

theorem prod_map_cast (m : ℕ → ℚ) (w : List ℕ) :
    (w.map fun a => (m a : ℝ)).prod = (((w.map m).prod : ℚ) : ℝ) := by
  induction w with
  | nil => exact Rat.cast_one.symm
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, Rat.cast_mul]

theorem tendsto_prod_map {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (h : ∀ a, Filter.Tendsto (fun n => f n a) Filter.atTop (nhds (g a))) (w : List ℕ) :
    Filter.Tendsto (fun n => (w.map (f n)).prod) Filter.atTop (nhds (w.map g).prod) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h a).mul ih

theorem tendsto_qVal {f k : ℕ → ℕ → ℝ} {g c : ℕ → ℝ}
    (h : ∀ a, Filter.Tendsto (fun n => f n a) Filter.atTop (nhds (g a)))
    (h' : ∀ a, Filter.Tendsto (fun n => k n a) Filter.atTop (nhds (c a))) (w : List ℕ) :
    Filter.Tendsto (fun n => qVal (f n) (k n) w 0) Filter.atTop (nhds (qVal g c w 0)) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons a w ih => exact ((h a).mul ih).add (h' a)

/-- Rational numbers above a real number that tend to it. -/
theorem exists_rat_above (y : ℝ) : ∃ r : ℕ → ℚ, (∀ n, y < r n) ∧
    Filter.Tendsto (fun n => (r n : ℝ)) Filter.atTop (nhds y) := by
  have h2 : ∀ n : ℕ, ∃ q : ℚ, y < q ∧ (q : ℝ) < y + 1 / ((n : ℝ) + 1) := fun n =>
    exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose r h3 h4 using h2
  refine ⟨r, h3, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (h3 n).le)
    fun n => (h4 n).le⟩
  have := (tendsto_const_nhds (x := y)).add (tendsto_one_div_add_atTop_nhds_zero_nat : Filter.Tendsto
    (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0))
  rwa [add_zero] at this

section Group

variable {V : Submodule ℤ ℝ} {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ V)

/-- The product of powers with the coordinates of an element as the exponents. -/
noncomputable def powCoord (t : ι → ℝ) (v : V) : ℝ := ∏ j, t j ^ (b.repr v j)

theorem powCoord_zero (t : ι → ℝ) : powCoord b t 0 = 1 := by
  unfold powCoord
  refine Finset.prod_eq_one fun j _ => ?_
  rw [map_zero, Finsupp.zero_apply, zpow_zero]

theorem powCoord_add {t : ι → ℝ} (ht : ∀ j, 0 < t j) (v w : V) :
    powCoord b t (v + w) = powCoord b t v * powCoord b t w := by
  unfold powCoord
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_add, Finsupp.add_apply, zpow_add₀ (ht j).ne']

theorem powCoord_exp (v : V) : powCoord b (fun j => Real.exp (b j : ℝ)) v = Real.exp (v : ℝ) := by
  unfold powCoord
  have h1 : (v : ℝ) = ∑ j, ((b.repr v j : ℤ) : ℝ) * (b j : ℝ) := by
    have h2 := congrArg (fun x : V => (x : ℝ)) (b.sum_repr v)
    simp only [Submodule.coe_sum, Submodule.coe_smul, zsmul_eq_mul] at h2
    exact h2.symm
  rw [h1, Real.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_comm, Real.exp_mul, Real.rpow_intCast]

theorem powCoord_word {t : ι → ℝ} (ht : ∀ j, 0 < t j) (x : ℕ → V) (w : List ℕ) :
    (w.map fun a => powCoord b t (x a)).prod = powCoord b t (w.map x).sum := by
  induction w with
  | nil => exact (powCoord_zero b t).symm
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, powCoord_add b ht]

theorem tendsto_powCoord {t : ℕ → ι → ℝ} {s : ι → ℝ} (hs : ∀ j, 0 < s j)
    (h : ∀ j, Filter.Tendsto (fun n => t n j) Filter.atTop (nhds (s j))) (v : V) :
    Filter.Tendsto (fun n => powCoord b (t n) v) Filter.atTop (nhds (powCoord b s v)) :=
  tendsto_finset_prod _ fun j _ => (h j).zpow₀ _ (Or.inl (hs j).ne')

end Group

/-- Linear functions over the rational numbers and linear functions over the real numbers orient the
same finite string rewriting systems. -/
theorem sysField_rat_iff_real (rs : List (List ℕ × List ℕ)) : SysField ℚ rs ↔ SysField ℝ rs := by
  constructor
  · rintro ⟨m, c, h, δ, hδ, ho⟩
    have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    refine ⟨fun a => (m a : ℝ), fun a => (c a : ℝ), fun a => ⟨?_, ?_⟩, (δ : ℝ), hδ', fun ρ hρ => ?_⟩
    · show (1 : ℝ) ≤ (m a : ℝ)
      exact_mod_cast (h a).1
    · show (0 : ℝ) ≤ (c a : ℝ)
      exact_mod_cast (h a).2
    obtain ⟨h1, h2⟩ := (qVal_drop_iff hδ ρ.1 ρ.2).1 (ho ρ hρ)
    refine (qVal_drop_iff hδ' ρ.1 ρ.2).2 ⟨?_, ?_⟩
    · rw [prod_map_cast, prod_map_cast]
      exact_mod_cast h1
    · have e : ∀ w, qVal (fun a => (m a : ℝ)) (fun a => (c a : ℝ)) w 0 = ((qVal m c w 0 : ℚ) : ℝ) := fun w => by
        have := qVal_cast m c w 0
        rwa [Rat.cast_zero] at this
      rw [e, e]
      exact_mod_cast h2
  · rintro ⟨m₀, c, h, δ, hδ, ho⟩
    classical
    -- the letters of the rules, and the coefficient one for all other letters
    obtain ⟨L, hL⟩ : ∃ L : Finset ℕ, ∀ ρ ∈ rs, (∀ a ∈ ρ.1, a ∈ L) ∧ ∀ a ∈ ρ.2, a ∈ L :=
      ⟨(rs.flatMap fun ρ => ρ.1 ++ ρ.2).toFinset, fun ρ hρ => ⟨fun a ha => List.mem_toFinset.2
        (List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_left _ ha⟩), fun a ha => List.mem_toFinset.2
        (List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_right _ ha⟩)⟩⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ, m = fun a => if a ∈ L then m₀ a else 1 := ⟨_, rfl⟩
    have hm1 : ∀ a, 1 ≤ m a := fun a => by
      rw [hm]
      show 1 ≤ if a ∈ L then m₀ a else 1
      split_ifs
      · exact (h a).1
      · exact le_rfl
    have hmL : ∀ w : List ℕ, (∀ a ∈ w, a ∈ L) → w.map m = w.map m₀ ∧ qVal m c w 0 = qVal m₀ c w 0 := by
      intro w hw
      induction w with
      | nil => exact ⟨rfl, rfl⟩
      | cons a w ih =>
        obtain ⟨i1, i2⟩ := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
        have e : m a = m₀ a := by
          rw [hm]
          exact if_pos (hw a List.mem_cons_self)
        refine ⟨by rw [List.map_cons, List.map_cons, i1, e], ?_⟩
        show m a * qVal m c w 0 + c a = m₀ a * qVal m₀ c w 0 + c a
        rw [i2, e]
    -- the group of the leading coefficients
    obtain ⟨V, hV⟩ : ∃ V : Submodule ℤ ℝ, V = Submodule.span ℤ (Set.range fun a => Real.log (m a)) :=
      ⟨_, rfl⟩
    have hfin : (Set.range fun a => Real.log (m a)).Finite := by
      refine ((L.finite_toSet.image fun a => Real.log (m a)).union (Set.finite_singleton 0)).subset ?_
      rintro _ ⟨a, rfl⟩
      by_cases ha : a ∈ L
      · exact Or.inl ⟨a, ha, rfl⟩
      · refine Or.inr ?_
        show Real.log (m a) = 0
        rw [hm]
        show Real.log (if a ∈ L then m₀ a else 1) = 0
        rw [if_neg ha, Real.log_one]
    haveI : Module.Finite ℤ V := Module.Finite.iff_fg.2 (by rw [hV]; exact Submodule.fg_span hfin)
    let b := Module.Free.chooseBasis ℤ V
    let x : ℕ → V := fun a => ⟨Real.log (m a), by rw [hV]; exact Submodule.subset_span ⟨a, rfl⟩⟩
    have hx : ∀ a, powCoord b (fun j => Real.exp (b j : ℝ)) (x a) = m a := fun a => by
      rw [powCoord_exp]
      exact Real.exp_log (lt_of_lt_of_le one_pos (hm1 a))
    -- rational numbers near the basis and near the constants
    choose r hr1 hr2 using fun j => exists_rat_above (Real.exp (b j : ℝ))
    choose s hs1 hs2 using fun a => exists_rat_above (c a)
    let M : ℕ → ℕ → ℚ := fun n a => ∏ j, r j n ^ (b.repr (x a) j)
    have hrpos : ∀ n j, (0 : ℝ) < (r j n : ℝ) := fun n j => (Real.exp_pos _).trans (hr1 j n)
    have hM : ∀ n a, (M n a : ℝ) = powCoord b (fun j => (r j n : ℝ)) (x a) := fun n a => by
      show ((∏ j, r j n ^ (b.repr (x a) j) : ℚ) : ℝ) = ∏ j, (r j n : ℝ) ^ (b.repr (x a) j)
      rw [Rat.cast_prod]
      exact Finset.prod_congr rfl fun j _ => Rat.cast_zpow _ _
    have hMt : ∀ a, Filter.Tendsto (fun n => (M n a : ℝ)) Filter.atTop (nhds (m a)) := fun a => by
      simp only [hM]
      have := tendsto_powCoord b (t := fun n j => (r j n : ℝ)) (fun j => Real.exp_pos (b j : ℝ)) hr2 (x a)
      rwa [hx] at this
    have hprod : ∀ (n : ℕ) (w : List ℕ), ((w.map fun a => (M n a : ℝ)).prod) =
        powCoord b (fun j => (r j n : ℝ)) (w.map x).sum := fun n w => by
      simp only [hM]
      exact powCoord_word b (hrpos n) x w
    have hone : ∀ n a, m a = 1 → (M n a : ℝ) = 1 := fun n a ha => by
      have h0 : x a = 0 := Subtype.ext (show Real.log (m a) = 0 by rw [ha, Real.log_one])
      rw [hM, h0, powCoord_zero]
    -- all conditions hold from some index on
    have c1 : ∀ᶠ n in Filter.atTop, ∀ a ∈ L, (1 : ℝ) ≤ (M n a : ℝ) := by
      refine (Filter.eventually_all_finset L).2 fun a _ => ?_
      rcases (hm1 a).eq_or_lt with h1 | h1
      · exact Filter.Eventually.of_forall fun n => (hone n a h1.symm).ge
      · exact ((hMt a).eventually (lt_mem_nhds h1)).mono fun n hn => hn.le
    have c2 : ∀ ρ ∈ rs, ∀ᶠ n in Filter.atTop,
        (ρ.2.map fun a => (M n a : ℝ)).prod ≤ (ρ.1.map fun a => (M n a : ℝ)).prod := fun ρ hρ => by
      have h1 := ((qVal_drop_iff hδ ρ.1 ρ.2).1 (ho ρ hρ)).1
      rw [← (hmL _ (hL ρ hρ).1).1, ← (hmL _ (hL ρ hρ).2).1] at h1
      rcases h1.eq_or_lt with h2 | h2
      · have h3 : (ρ.2.map x).sum = (ρ.1.map x).sum := by
          have e : ∀ w : List ℕ, (w.map m).prod = Real.exp (((w.map x).sum : V) : ℝ) := fun w => by
            rw [← powCoord_exp b, ← powCoord_word b (fun j => Real.exp_pos _)]
            simp only [hx]
          rw [e, e] at h2
          exact Subtype.ext (Real.exp_injective h2)
        refine Filter.Eventually.of_forall fun n => ?_
        rw [hprod, hprod, h3]
      · exact ((tendsto_prod_map hMt ρ.2).eventually_lt (tendsto_prod_map hMt ρ.1) h2).mono fun n hn => hn.le
    have c3 : ∀ ρ ∈ rs, ∀ᶠ n in Filter.atTop,
        qVal (fun a => (M n a : ℝ)) (fun a => (s a n : ℝ)) ρ.2 0 + δ / 2 ≤
          qVal (fun a => (M n a : ℝ)) (fun a => (s a n : ℝ)) ρ.1 0 := fun ρ hρ => by
      have h1 := ((qVal_drop_iff hδ ρ.1 ρ.2).1 (ho ρ hρ)).2
      rw [← (hmL _ (hL ρ hρ).1).2, ← (hmL _ (hL ρ hρ).2).2] at h1
      have t2 := (tendsto_qVal hMt hs2 ρ.2).add_const (δ / 2)
      exact (t2.eventually_lt (tendsto_qVal hMt hs2 ρ.1) (by linarith)).mono fun n hn => hn.le
    have c23 : ∀ᶠ n in Filter.atTop, ∀ ρ ∈ rs,
        (ρ.2.map fun a => (M n a : ℝ)).prod ≤ (ρ.1.map fun a => (M n a : ℝ)).prod ∧
        qVal (fun a => (M n a : ℝ)) (fun a => (s a n : ℝ)) ρ.2 0 + δ / 2 ≤
          qVal (fun a => (M n a : ℝ)) (fun a => (s a n : ℝ)) ρ.1 0 := by
      have h1 := (Filter.eventually_all_finite (List.finite_toSet rs)).2
        fun ρ hρ => (c2 ρ hρ).and (c3 ρ hρ)
      exact h1
    obtain ⟨n, h1, h2⟩ := (c1.and c23).exists
    obtain ⟨ε, he1, he2⟩ := exists_rat_btwn (half_pos hδ)
    have he1' : 0 < ε := by exact_mod_cast he1
    refine ⟨M n, fun a => s a n, fun a => ⟨?_, ?_⟩, ε, he1', fun ρ hρ => (qVal_drop_iff he1' ρ.1 ρ.2).2 ⟨?_, ?_⟩⟩
    · by_cases ha : a ∈ L
      · have := h1 a ha
        exact_mod_cast this
      · have h3 : m a = 1 := by
          rw [hm]
          exact if_neg ha
        have := (hone n a h3).ge
        exact_mod_cast this
    · have := (h a).2.trans (hs1 a n).le
      show 0 ≤ s a n
      exact_mod_cast this
    · have h3 := (h2 ρ hρ).1
      rw [prod_map_cast, prod_map_cast] at h3
      exact_mod_cast h3
    · have h3 := (h2 ρ hρ).2
      have e : ∀ w, qVal (fun a => (M n a : ℝ)) (fun a => (s a n : ℝ)) w 0 =
          ((qVal (M n) (fun a => s a n) w 0 : ℚ) : ℝ) := fun w => by
        have := qVal_cast (M n) (fun a => s a n) w 0
        rwa [Rat.cast_zero] at this
      rw [e, e] at h3
      have h4 : ((qVal (M n) (fun a => s a n) ρ.2 0 : ℚ) : ℝ) + (ε : ℝ) ≤
          ((qVal (M n) (fun a => s a n) ρ.1 0 : ℚ) : ℝ) := by linarith
      exact_mod_cast h4

end FieldSystems

end ObservationBoundary.Meta.MatrixTermination
