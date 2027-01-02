import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal prediction from a binary label's record
The joint law is given by its positive-label and negative-label masses at each
record. Zero-mass records are allowed. The identities also hold without normalization.
-/

set_option autoImplicit false

namespace ObservationBoundary.Meta.BoundaryObserver.RecordPrediction

open scoped BigOperators

/-- Conditional mean of the signed label. At a zero-mass record its value is immaterial. -/
noncomputable def mean (a b : ℝ) : ℝ := (a - b) / (a + b)

/-- Squared prediction error contributed by one record of joint masses a and b. -/
noncomputable def loss (a b f : ℝ) : ℝ := a * (1 - f)^2 + b * (-1 - f)^2

/-- The conditional-mean prediction minimizes error, with an exact excess term. -/
theorem loss_split (a b f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    loss a b f = 4 * a * b / (a + b) + (a + b) * (f - mean a b)^2 := by
  by_cases hab : a + b = 0
  · have hzeroA : a = 0 := by linarith
    have hzeroB : b = 0 := by linarith
    simp [hzeroA, hzeroB, loss]
  · unfold mean loss
    field_simp [hab]
    ring

/-- A finite record contributes its irreducible error plus the predictor's excess. -/
theorem risk_split {Y : Type*} [Fintype Y] (a b f : Y → ℝ)
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    (∑ y, loss (a y) (b y) (f y)) =
      (∑ y, 4 * a y * b y / (a y + b y)) +
        ∑ y, (a y + b y) * (f y - mean (a y) (b y))^2 := by
  calc
    _ = ∑ y, (4 * a y * b y / (a y + b y) +
        (a y + b y) * (f y - mean (a y) (b y))^2) :=
      Finset.sum_congr rfl (fun y _ => loss_split (a y) (b y) (f y) (ha y) (hb y))
    _ = _ := Finset.sum_add_distrib

/-- The minimum is attained by the conditional mean on every observed record. -/
theorem minimum_risk {Y : Type*} [Fintype Y] (a b : Y → ℝ)
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) :
    (∑ y, loss (a y) (b y) (mean (a y) (b y))) =
        (∑ y, 4 * a y * b y / (a y + b y)) ∧
      ∀ f : Y → ℝ, (∑ y, 4 * a y * b y / (a y + b y)) ≤
        ∑ y, loss (a y) (b y) (f y) := by
  constructor
  · rw [risk_split a b (fun y => mean (a y) (b y)) ha hb]
    simp
  · intro f
    rw [risk_split a b f ha hb]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ =>
      mul_nonneg (add_nonneg (ha y) (hb y)) (sq_nonneg _))

/-- A single merged record of total mass one leaves four times the product of its weights. -/
theorem merged_record_risk (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a + b = 1) :
    loss a b (mean a b) = 4 * a * b := by
  rw [loss_split a b _ ha hb, hn]
  simp

/-- Resolving the label gives zero optimal error even for zero-probability records. -/
theorem separating_record_risk {Y : Type*} [Fintype Y] (a b : Y → ℝ)
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) (resolved : ∀ y, a y * b y = 0) :
    (∑ y, loss (a y) (b y) (mean (a y) (b y))) = 0 := by
  rw [(minimum_risk a b ha hb).1]
  apply Finset.sum_eq_zero
  intro y _
  rw [mul_assoc, resolved, mul_zero, zero_div]

/-- The unexplained signed-label variance on one record equals its minimum error. -/
theorem mass_sub_mean_sq (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) - (a + b) * (mean a b)^2 = 4 * a * b / (a + b) := by
  by_cases hab : a + b = 0
  · have hzeroA : a = 0 := by linarith
    have hzeroB : b = 0 := by linarith
    simp [hzeroA, hzeroB]
  · unfold mean
    field_simp [hab]
    ring

/-- Under a probability law the optimal error is one minus the mean square
of the signed label's conditional mean, computed in the original record. -/
theorem risk_complement {Y : Type*} [Fintype Y] (a b : Y → ℝ)
    (ha : ∀ y, 0 ≤ a y) (hb : ∀ y, 0 ≤ b y) (total : ∑ y, (a y + b y) = 1) :
    (∑ y, loss (a y) (b y) (mean (a y) (b y))) =
      1 - ∑ y, (a y + b y) * (mean (a y) (b y))^2 := by
  rw [(minimum_risk a b ha hb).1, ← total, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun y _ => (mass_sub_mean_sq (a y) (b y) (ha y) (hb y)).symm)

end ObservationBoundary.Meta.BoundaryObserver.RecordPrediction
