/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.ObservationLimit

set_option autoImplicit false

/-!
# The conditional product for a random finite report

For a positive and a negative instance with equal prior
probability, the expected product of the two posterior probabilities is the
least squared loss. The obstruction at one record applies to every decoder.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

noncomputable section

variable {ι : Type} [Fintype ι]

/-- The mass of one report times the product of the posterior probabilities.
At zero mass the contribution is zero. -/
def reportTerm (x y : ℝ) : ℝ :=
  (x+y)/2 * ((x/(x+y)) * (y/(x+y)))

def reportResidual (p q : ι → ℝ) := ∑ i, reportTerm (p i) (q i)
def reportVariation (p q : ι → ℝ) := (∑ i, |p i - q i|) / 2
def reportSquared (p q t : ι → ℝ) :=
  ∑ i, (p i * (1 - t i)^2 + q i * t i ^ 2) / 2
def reportError (p q t : ι → ℝ) :=
  ∑ i, (p i * (1-t i) + q i * t i) / 2

theorem reportTerm_deficit (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)/8 - reportTerm x y = (x-y)^2/(8*(x+y)) := by
  by_cases h : x+y = 0
  · have ex : x = 0 := by linarith
    have ey : y = 0 := by linarith
    simp [ex,ey,reportTerm]
  unfold reportTerm
  field_simp
  ring

theorem reportTerm_square (x y t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x*(1-t)^2 + y*t^2)/2 = reportTerm x y + (x+y)/2 * (t - x/(x+y))^2 := by
  by_cases h : x+y = 0
  · have ex : x = 0 := by linarith
    have ey : y = 0 := by linarith
    simp [ex,ey,reportTerm]
  unfold reportTerm
  field_simp
  ring

theorem reportTerm_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2/(8*(x+y)) ≤ |x-y|/8 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · rw [← h]
    simp
    positivity
  have hab : |x-y| ≤ x+y := abs_le.mpr (by constructor <;> linarith)
  have hs := mul_le_mul_of_nonneg_left hab (abs_nonneg (x-y))
  rw [← sq, sq_abs] at hs
  rw [div_le_iff₀ (by positivity : 0 < 8*(x+y))]
  linarith

theorem report_deficit {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    1/4 - reportResidual p q = ∑ i, (p i - q i)^2 / (8 * (p i + q i)) := by
  have h : ∑ i, (p i + q i)/8 = 1/4 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hp.2, hq.2]
    norm_num
  rw [← h,reportResidual,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => reportTerm_deficit _ _ (hp.1 i) (hq.1 i)

theorem report_bounds {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    (1 - reportVariation p q)/4 ≤ reportResidual p q ∧ reportResidual p q ≤ 1/4 := by
  have h := report_deficit hp hq
  have ll := Finset.sum_nonneg (s := Finset.univ) (f := fun i =>
    (p i-q i)^2/(8*(p i+q i))) fun i _ =>
      div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (add_nonneg (hp.1 i) (hq.1 i)))
  have hh : ∑ i, (p i-q i)^2/(8*(p i+q i)) ≤ ∑ i, |p i-q i|/8 :=
    Finset.sum_le_sum fun i _ => reportTerm_bound _ _ (hp.1 i) (hq.1 i)
  rw [← Finset.sum_div] at hh
  unfold reportVariation
  constructor <;> linarith

theorem report_optimum {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    reportSquared p q (fun i => p i / (p i+q i)) = reportResidual p q ∧
      ∀ t, reportResidual p q ≤ reportSquared p q t := by
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    rw [reportTerm_square _ _ _ (hp.1 i) (hq.1 i)]
    simp
  · intro t
    apply Finset.sum_le_sum
    intro i _
    rw [reportTerm_square _ _ _ (hp.1 i) (hq.1 i)]
    exact le_add_of_nonneg_right (mul_nonneg
      (div_nonneg (add_nonneg (hp.1 i) (hq.1 i)) (by norm_num)) (sq_nonneg _))

theorem report_error_lower {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) :
    (1 - reportVariation p q)/2 ≤ reportError p q t := by
  have e : ∑ i, ((p i + q i) - |p i - q i|)/4 = (1 - reportVariation p q)/2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2, hq.2]
    unfold reportVariation
    ring
  rw [← e]
  apply Finset.sum_le_sum
  intro i _
  rcases le_total (p i) (q i) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [(ht i).1]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [(ht i).2]

theorem fair_report {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    reportSquared p q (fun _ => 1/2) = 1/4 ∧ reportError p q (fun _ => 1/2) = 1/2 := by
  have h (i : ι) :
      (p i*(1-1/2)^2+q i*(1/2)^2)/2 = (p i+q i)/8 := by ring
  have h' (i : ι) :
      (p i*(1-1/2)+q i*(1/2))/2 = (p i+q i)/4 := by ring
  constructor
  · unfold reportSquared
    simp only [h,← Finset.sum_div, Finset.sum_add_distrib, hp.2, hq.2]
    norm_num
  · unfold reportError
    simp only [h',← Finset.sum_div, Finset.sum_add_distrib, hp.2, hq.2]
    norm_num

theorem report_close {ε : ℝ} (he : 0 < ε) {p q : ι → ℝ}
    (h : ∀ i, |p i - q i| < ε/((Fintype.card ι:ℝ)+1)) :
    reportVariation p q < ε := by
  let a : ℝ := ε / ((Fintype.card ι : ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have e : ((Fintype.card ι:ℝ)+1)*a = ε := by
    unfold a
    field_simp
  have h1 : (∑ i, |p i-q i|) ≤ ∑ _i : ι, a := Finset.sum_le_sum fun i _ => (h i).le
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  unfold reportVariation
  linarith

/-- One pair defeats all decoders of a given report at the requested accuracy. -/
theorem hard_pair {Y : Type} {A : List ℕ} {q : Rules → Y} {y : Y} (hy : CloseLaws A q y)
    (p : Rules → ι → ℝ) (hp : FinitePrecision p (Promised A)) (hl : ∀ r, Promised A r → IsLaw (p r))
    (F : List Rules) (ε : ℝ) (he : 0 < ε) :
    ∃ u v, AtRecord A q y F u ∧ AtRecord A q y F v ∧ ExpOriented u ∧ ¬ ExpOriented v ∧
      reportVariation (p u) (p v) < ε ∧
      (1 - ε)/4 < reportResidual (p u) (p v) ∧ reportResidual (p u) (p v) ≤ 1/4 ∧
      (∀ t, (1 - ε)/4 < reportSquared (p u) (p v) t) ∧
      ∀ t, (∀ i, 0 ≤ t i ∧ t i ≤ 1) → (1 - ε)/2 < reportError (p u) (p v) t := by
  obtain ⟨u,v,hu,hv,hyu,hyv,hd⟩ :=
    hy ι p hp hl (ε/((Fintype.card ι:ℝ)+1)) (by positivity) F
  have ht := report_close he hd
  have h1 := hl u hu.1
  have h2 := hl v hv.1
  have hb := report_bounds h1 h2
  have h3 : (1 - ε)/4 < reportResidual (p u) (p v) := by linarith [hb.1]
  refine ⟨u,v,hu,hv,hyu,hyv,ht,h3,hb.2,
    fun t => lt_of_lt_of_le h3 ((report_optimum h1 h2).2 t),fun t h => ?_⟩
  exact lt_of_lt_of_le (by linarith) (report_error_lower h1 h2 t h)

theorem report_max_iff {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    reportResidual p q = 1/4 ↔ p = q := by
  have h := report_deficit hp hq
  constructor
  · intro he
    rw [he,sub_self] at h
    funext i
    have h0 : (p i - q i)^2/(8*(p i+q i)) = 0 := by
      apply le_antisymm
      · rw [h]
        exact Finset.single_le_sum (f := fun j => (p j-q j)^2/(8*(p j+q j)))
          (fun j _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
            (add_nonneg (hp.1 j) (hq.1 j)))) (Finset.mem_univ i)
      · exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
          (add_nonneg (hp.1 i) (hq.1 i)))
    by_cases hsum : p i + q i = 0
    · linarith [hp.1 i,hq.1 i]
    · have ht := (div_eq_iff (mul_ne_zero (by norm_num : (8 : ℝ) ≠ 0) hsum)).mp h0
      by_contra hne
      have hpos : 0 < (p i - q i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      linarith
  · rintro rfl
    have h0 : ∑ i, (p i-p i)^2 / (8*(p i+p i)) = 0 := by simp
    rw [h0] at h
    linarith

/-- A deterministic report gives the original conditional product on two states. -/
theorem deterministic_report [DecidableEq ι] (q : Rules → ι) (u v : Rules) :
    reportResidual (fun i => if q u = i then 1 else 0)
      (fun i => if q v = i then 1 else 0) = conditionalProduct q u v (1/2) := by
  classical
  rw [product_eq,reportResidual,Finset.sum_eq_single (q u)]
  · by_cases he : q u = q v
    · rw [he]
      norm_num [reportTerm]
    · norm_num [reportTerm,he,Ne.symm he]
  · intro i _ hi
    simp [Ne.symm hi,reportTerm]
  · simp

/-- The alphabet and the hard record precede the random report and its decoder. -/
theorem rta28_report :
    ∃ A : List ℕ, ∀ (Y : Type) [Primcodable Y] [Finite Y] (q : Rules → Y), Computable q →
      ∃ y, ∀ (ι : Type) [Fintype ι] (p : Rules → ι → ℝ), FinitePrecision p (Promised A) →
        (∀ r, Promised A r → IsLaw (p r)) → ∀ F : List Rules, ∀ ε : ℝ, 0 < ε →
          ∃ u v, AtRecord A q y F u ∧ AtRecord A q y F v ∧ ExpOriented u ∧ ¬ ExpOriented v ∧
            reportVariation (p u) (p v) < ε ∧
            (1 - ε)/4 < reportResidual (p u) (p v) ∧ reportResidual (p u) (p v) ≤ 1/4 ∧
            (∀ t, (1 - ε)/4 < reportSquared (p u) (p v) t) ∧
            ∀ t, (∀ i, 0 ≤ t i ∧ t i ≤ 1) → (1 - ε)/2 < reportError (p u) (p v) t := by
  obtain ⟨A,hA⟩ := rta28_close
  refine ⟨A,?_⟩
  intro Y _ _ q hq
  obtain ⟨y,hy⟩ := hA Y q hq
  refine ⟨y,?_⟩
  intro ι _ p hp hl F ε he
  exact hard_pair hy p hp hl F ε he

end

end ObservationBoundary.Meta.MatrixTermination.Problem28
