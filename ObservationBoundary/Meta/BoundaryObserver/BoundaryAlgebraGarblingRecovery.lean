import ObservationBoundary.Meta.BoundaryObserver.ObservationAlgebraReviewExtensions

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace ObservationBoundary.Meta.BoundaryObserver.DiscriminationGarbling

open ObservationBoundary.Meta.BoundaryObserver.BoundarySingularity
open ObservationBoundary.Meta.BoundaryObserver.ProtocolResolution

/-- The signed score of a pair, with value zero for a zero denominator. -/
def pairScore (a b : ℝ) : ℝ := (a - b) / (a + b)

private theorem mass_mul_score (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * pairScore a b = a - b := by
  by_cases h : a + b = 0
  · have e : a = 0 := by linarith
    have f : b = 0 := by linarith
    simp [e, f]
  · unfold pairScore
    field_simp [h]

private theorem mass_mul_score_sq (a b : ℝ) :
    (a + b) * pairScore a b ^ 2 = (a - b) ^ 2 / (a + b) := by
  by_cases h : a + b = 0
  · simp [pairScore, h]
  · unfold pairScore
    field_simp [h]
    ring

/-- Centering a finite weighted second moment subtracts its squared mean term.
The explicit moment equation also covers zero total weight. -/
theorem centered_pair_moment {Y : Type} [Fintype Y] (w u : Y → ℝ) (v : ℝ)
    (hm : ∑ y, w y * u y = (∑ y, w y) * v) :
    ∑ y, w y * (u y - v) ^ 2 =
      (∑ y, w y * u y ^ 2) - (∑ y, w y) * v ^ 2 := by
  calc
    _ = ∑ y, ((w y * u y ^ 2 - (w y * u y) * (2 * v)) + w y * v ^ 2) := by
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, hm]
      ring

private theorem garble_nonneg_mass {Y Z : Type} [Fintype Y]
    (K : Y → Z → ℝ) (P : Y → ℝ) (hP : ∀ y, 0 ≤ P y)
    (hK : ∀ y z, 0 ≤ K y z) (z : Z) : 0 ≤ garble K P z :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hP y) (hK y z)

private theorem sum_edge_mass {Y Z : Type} [Fintype Y]
    (K : Y → Z → ℝ) (P Q : Y → ℝ) (z : Z) :
    ∑ y, (P y + Q y) * K y z = garble K P z + garble K Q z := by
  simp only [add_mul, Finset.sum_add_distrib, garble]

private theorem edge_first_moment {Y Z : Type} [Fintype Y]
    (K : Y → Z → ℝ) (P Q : Y → ℝ) (hp : ∀ y, 0 ≤ P y)
    (hq : ∀ y, 0 ≤ Q y) (hk : ∀ y z, 0 ≤ K y z) (z : Z) :
    ∑ y, ((P y + Q y) * K y z) * pairScore (P y) (Q y) =
      (∑ y, (P y + Q y) * K y z) * pairScore (garble K P z) (garble K Q z) := by
  rw [sum_edge_mass, mass_mul_score _ _ (garble_nonneg_mass K P hp hk z)
    (garble_nonneg_mass K Q hq hk z)]
  calc
    _ = ∑ y, (P y - Q y) * K y z := by
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_right_comm, mass_mul_score _ _ (hp y) (hq y)]
    _ = _ := by simp only [sub_mul, Finset.sum_sub_distrib, garble]

/-- The full triangular discrimination loss is a sum of squared edge-score
differences. The input masses need only be nonnegative. -/
theorem discrimination_garbling_defect {Y Z : Type} [Fintype Y] [Fintype Z]
    (K : Y → Z → ℝ) (P Q : Y → ℝ) (hp : ∀ y, 0 ≤ P y)
    (hq : ∀ y, 0 ≤ Q y) (hk : ∀ y z, 0 ≤ K y z) (ht : ∀ y, ∑ z, K y z = 1) :
    discrimination P Q - discrimination (garble K P) (garble K Q) =
      ∑ z, ∑ y, ((P y + Q y) * K y z) *
        (pairScore (P y) (Q y) - pairScore (garble K P z) (garble K Q z)) ^ 2 := by
  have col (z : Z) := centered_pair_moment (fun y => (P y + Q y) * K y z)
    (fun y => pairScore (P y) (Q y)) (pairScore (garble K P z) (garble K Q z))
    (edge_first_moment K P Q hp hq hk z)
  have row : (∑ z, ∑ y, ((P y + Q y) * K y z) * pairScore (P y) (Q y) ^ 2) =
      discrimination P Q := by
    rw [Finset.sum_comm]
    unfold discrimination
    apply Finset.sum_congr rfl
    intro y _
    calc
      _ = ∑ z, ((P y + Q y) * pairScore (P y) (Q y) ^ 2) * K y z := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = _ := by rw [← Finset.mul_sum, ht, mul_one, mass_mul_score_sq]
  symm
  calc
    _ = ∑ z, ((∑ y, ((P y + Q y) * K y z) * pairScore (P y) (Q y) ^ 2) -
        (garble K P z - garble K Q z) ^ 2 / (garble K P z + garble K Q z)) := by
      apply Finset.sum_congr rfl
      intro z _
      simpa only [sum_edge_mass, mass_mul_score_sq] using col z
    _ = _ := by rw [Finset.sum_sub_distrib, row]; rfl

/-- Equality is equivalent to agreement of the signed scores on every edge
carrying strictly positive combined mass. -/
theorem discrimination_garbling_eq_iff_scores {Y Z : Type} [Fintype Y] [Fintype Z]
    (K : Y → Z → ℝ) (P Q : Y → ℝ) (hp : ∀ y, 0 ≤ P y)
    (hq : ∀ y, 0 ≤ Q y) (hk : ∀ y z, 0 ≤ K y z) (ht : ∀ y, ∑ z, K y z = 1) :
    discrimination (garble K P) (garble K Q) = discrimination P Q ↔
      ∀ y z, 0 < (P y + Q y) * K y z →
        pairScore (P y) (Q y) = pairScore (garble K P z) (garble K Q z) := by
  let w := fun y z => (P y + Q y) * K y z
  let diff := fun y z => pairScore (P y) (Q y) - pairScore (garble K P z) (garble K Q z)
  have hw (y : Y) (z : Z) : 0 ≤ w y z := mul_nonneg (add_nonneg (hp y) (hq y)) (hk y z)
  have hn (y : Y) (z : Z) : 0 ≤ w y z * diff y z ^ 2 := mul_nonneg (hw y z) (sq_nonneg _)
  have hd : discrimination P Q - discrimination (garble K P) (garble K Q) =
      ∑ z, ∑ y, w y z * diff y z ^ 2 := discrimination_garbling_defect K P Q hp hq hk ht
  constructor
  · intro he y z hy
    rw [he, sub_self] at hd
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => Finset.sum_nonneg (fun y _ => hn y z))).mp hd.symm z (Finset.mem_univ z)
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hn y z)).mp hz y (Finset.mem_univ y)
    have hs : diff y z ^ 2 = 0 := (mul_eq_zero.mp h).resolve_left (ne_of_gt hy)
    exact sub_eq_zero.mp (show diff y z = 0 by nlinarith [hs])
  · intro he
    have hzero : (∑ z, ∑ y, w y z * diff y z ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      apply Finset.sum_eq_zero
      intro y _
      by_cases h : 0 < w y z
      · simp [diff, he y z h]
      · rw [le_antisymm (le_of_not_gt h) (hw y z), zero_mul]
    linarith [hd, hzero]

/-- The Bayesian reverse of the summed pair. A caller-supplied probability row
fills every unused output. -/
def bayesPairReverse {Y Z : Type} [Fintype Y] (K : Y → Z → ℝ)
    (P Q : Y → ℝ) (fallback : FiniteLaw Y) (z : Z) (y : Y) : ℝ :=
  if garble K P z + garble K Q z = 0 then fallback.mass y
  else ((P y + Q y) * K y z) / (garble K P z + garble K Q z)

theorem bayesPairReverse_stochastic {Y Z : Type} [Fintype Y]
    (K : Y → Z → ℝ) (P Q : Y → ℝ) (fallback : FiniteLaw Y)
    (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y) (hk : ∀ y z, 0 ≤ K y z) :
    (∀ z y, 0 ≤ bayesPairReverse K P Q fallback z y) ∧
      (∀ z, ∑ y, bayesPairReverse K P Q fallback z y = 1) := by
  constructor
  · intro z y
    unfold bayesPairReverse
    split
    · exact fallback.nonnegative y
    · exact div_nonneg (mul_nonneg (add_nonneg (hp y) (hq y)) (hk y z))
        (add_nonneg (garble_nonneg_mass K P hp hk z) (garble_nonneg_mass K Q hq hk z))
  · intro z
    by_cases h : garble K P z + garble K Q z = 0
    · simpa only [bayesPairReverse, if_pos h] using fallback.total
    · simp only [bayesPairReverse, if_neg h, ← Finset.sum_div, sum_edge_mass, div_self h]

private theorem recovery_edge_parts (a b c d k r : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hcap : (a + b) * k ≤ c + d)
    (hs : 0 < (a + b) * k → pairScore a b = pairScore c d) :
    let l := if c + d = 0 then r else ((a + b) * k) / (c + d)
    c * l = a * k ∧ d * l = b * k := by
  dsimp only
  by_cases h : (a + b) * k = 0
  · have h1 : a * k = 0 := by nlinarith only [h, mul_nonneg ha hk, mul_nonneg hb hk]
    have h2 : b * k = 0 := by nlinarith only [h, mul_nonneg ha hk, mul_nonneg hb hk]
    by_cases ht : c + d = 0
    · have hc0 : c = 0 := by linarith
      have hd0 : d = 0 := by linarith
      simp only [hc0, hd0, zero_mul, h1, h2, and_self]
    · simp [ht, h, h1, h2]
  · have hw : 0 < (a + b) * k := lt_of_le_of_ne (mul_nonneg (add_nonneg ha hb) hk) (Ne.symm h)
    have ht : c + d ≠ 0 := ne_of_gt (lt_of_lt_of_le hw hcap)
    have bal : (a - b) * k * (c + d) = (a + b) * k * (c - d) := by
      calc
        _ = ((a + b) * pairScore a b) * k * (c + d) := by rw [mass_mul_score a b ha hb]
        _ = (a + b) * k * ((c + d) * pairScore c d) := by rw [hs hw]; ring
        _ = _ := by rw [mass_mul_score c d hc hd]
    rw [if_neg ht]
    constructor <;> field_simp [ht] <;> nlinarith only [bal]

/-- Every fixed fallback row gives simultaneous Bayesian recovery under
discrimination equality, even for unnormalized finite nonnegative input masses. -/
theorem bayesPairReverse_recovers_of_eq {Y Z : Type} [Fintype Y] [Fintype Z]
    (K : Y → Z → ℝ) (P Q : Y → ℝ) (fallback : FiniteLaw Y)
    (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y) (hk : ∀ y z, 0 ≤ K y z)
    (ht : ∀ y, ∑ z, K y z = 1)
    (he : discrimination (garble K P) (garble K Q) = discrimination P Q) :
    garble (bayesPairReverse K P Q fallback) (garble K P) = P ∧
      garble (bayesPairReverse K P Q fallback) (garble K Q) = Q := by
  have hs := (discrimination_garbling_eq_iff_scores K P Q hp hq hk ht).mp he
  have edge (y : Y) (z : Z) :
      garble K P z * bayesPairReverse K P Q fallback z y = P y * K y z ∧
      garble K Q z * bayesPairReverse K P Q fallback z y = Q y * K y z := by
    have cap : (P y + Q y) * K y z ≤ garble K P z + garble K Q z := by
      rw [← sum_edge_mass K P Q z]
      exact Finset.single_le_sum
        (fun i _ => mul_nonneg (add_nonneg (hp i) (hq i)) (hk i z)) (Finset.mem_univ y)
    exact recovery_edge_parts _ _ _ _ _ (fallback.mass y) (hp y) (hq y)
      (garble_nonneg_mass K P hp hk z) (garble_nonneg_mass K Q hq hk z)
      (hk y z) cap (hs y z)
  constructor
  · funext y
    change ∑ z, garble K P z * bayesPairReverse K P Q fallback z y = P y
    calc
      _ = ∑ z, P y * K y z := Finset.sum_congr rfl (fun z _ => (edge y z).1)
      _ = P y := by rw [← Finset.mul_sum, ht, mul_one]
  · funext y
    change ∑ z, garble K Q z * bayesPairReverse K P Q fallback z y = Q y
    calc
      _ = ∑ z, Q y * K y z := Finset.sum_congr rfl (fun z _ => (edge y z).2)
      _ = Q y := by rw [← Finset.mul_sum, ht, mul_one]

/-- For two finite probability laws, equality under a finite stochastic kernel
is equivalent to the existence of one stochastic channel recovering both laws. -/
theorem discrimination_garbling_eq_iff_recovery {Y Z : Type} [Fintype Y] [Fintype Z]
    (K : Y → Z → ℝ) (P Q : FiniteLaw Y)
    (hk : ∀ y z, 0 ≤ K y z) (ht : ∀ y, ∑ z, K y z = 1) :
    discrimination (garble K P.mass) (garble K Q.mass) = discrimination P.mass Q.mass ↔
      ∃ L : Z → Y → ℝ, (∀ z y, 0 ≤ L z y) ∧ (∀ z, ∑ y, L z y = 1) ∧
        garble L (garble K P.mass) = P.mass ∧ garble L (garble K Q.mass) = Q.mass := by
  constructor
  · intro he
    have hl := bayesPairReverse_stochastic K P.mass Q.mass P P.nonnegative Q.nonnegative hk
    exact ⟨bayesPairReverse K P.mass Q.mass P, hl.1, hl.2,
      bayesPairReverse_recovers_of_eq K P.mass Q.mass P P.nonnegative Q.nonnegative hk ht he⟩
  · rintro ⟨L, hl, hlt, hrp, hrq⟩
    exact discrimination_garbling_eq_of_recovery K L P.mass Q.mass P.nonnegative Q.nonnegative
      hk ht hl hlt hrp hrq


end ObservationBoundary.Meta.BoundaryObserver.DiscriminationGarbling
