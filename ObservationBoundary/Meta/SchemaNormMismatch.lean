import ObservationBoundary.Meta.SchemaOffsetAndWrapper
import ObservationBoundary.Meta.SchemaConfessionDominance
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-!
# Norm Mismatch, Gauge Entropy, and Inefficiency Coefficient

## Formal Scope

ell0NormOnDiagonal is a seed-rank coordinate, while diagonalSupportCount is the support count. Entropy and inefficiency functions are stipulated numerical models; the file proves arithmetic bounds and asymptotic comparisons, not Shannon uniqueness or a Tendsto statement.
-/

namespace ObservationBoundary.StepDuplicating

namespace StepDuplicatingSchema

namespace BaseDuplicatingSystem

/-! ## Prop 3.15 norm mismatch on the diagonal -/

/-- `ℓ¹` norm of the constant-payload wrapper stack with payload size `p`:
`i · p`. -/
def ell1NormOnDiagonal (p : Nat) (i : Nat) : Nat := i * p

/-- `ℓ^∞` norm (= max) of the constant-payload wrapper stack with payload
size `p`: `p` for `i ≥ 1`, `0` for `i = 0`. We express it compactly as
`p` whenever the stack is nonempty. -/
def ellInfNormOnDiagonal (p : Nat) (i : Nat) : Nat :=
  if i = 0 then 0 else p

/-- Diagonal seed rank: one shared payload generator for every nonempty stack.
This is a rank coordinate, rather than the standard support-count `ell0`. -/
def ell0NormOnDiagonal (i : Nat) : Nat :=
  if i = 0 then 0 else 1

/-- Corrected public name for the rank coordinate formerly described as an
`ell0` norm. -/
def diagonalSeedRank (i : Nat) : Nat := ell0NormOnDiagonal i

/-- Standard support count of an `i`-cell constant tuple with payload weight
`p`: every cell contributes when `p` is positive. -/
def diagonalSupportCount (p i : Nat) : Nat := if p = 0 then 0 else i

theorem diagonalSupportCount_of_pos (p i : Nat) (hp : 0 < p) :
    diagonalSupportCount p i = i := by simp [diagonalSupportCount, Nat.ne_of_gt hp]

theorem diagonalSeedRank_eq_one (i : Nat) (hi : 0 < i) :
    diagonalSeedRank i = 1 := by
  simp [diagonalSeedRank, ell0NormOnDiagonal, Nat.ne_of_gt hi]

@[simp] theorem ell1NormOnDiagonal_eq (p i : Nat) :
    ell1NormOnDiagonal p i = i * p := rfl

@[simp] theorem ellInfNormOnDiagonal_pos (p : Nat) (i : Nat) (hi : 1 ≤ i) :
    ellInfNormOnDiagonal p i = p := by
  unfold ellInfNormOnDiagonal
  have : i ≠ 0 := Nat.one_le_iff_ne_zero.mp hi
  simp [this]

@[simp] theorem ell0NormOnDiagonal_pos (i : Nat) (hi : 1 ≤ i) :
    ell0NormOnDiagonal i = 1 := by
  unfold ell0NormOnDiagonal
  have : i ≠ 0 := Nat.one_le_iff_ne_zero.mp hi
  simp [this]

/-- Values of the seed-rank, maximum, and additive coordinates on a nonempty
diagonal wrapper stack. -/
theorem diagonal_norm_values (p i : Nat) (hi : 1 ≤ i) :
    ell0NormOnDiagonal i = 1
      ∧ ellInfNormOnDiagonal p i = p
      ∧ ell1NormOnDiagonal p i = i * p := by
  exact ⟨ell0NormOnDiagonal_pos i hi, ellInfNormOnDiagonal_pos p i hi, rfl⟩

/-- For `i ≥ 2` and `p ≥ 2`, the seed-rank coordinate, maximum coordinate,
and additive coordinate are strictly ordered. The first coordinate is not the
standard support-count `ell0`. -/
theorem norm_mismatch_pairwise
    (p i : Nat) (hi : 2 ≤ i) (hp : 2 ≤ p) :
    ell0NormOnDiagonal i < ellInfNormOnDiagonal p i
      ∧ ellInfNormOnDiagonal p i < ell1NormOnDiagonal p i := by
  have hi1 : 1 ≤ i := by omega
  rw [ell0NormOnDiagonal_pos i hi1, ellInfNormOnDiagonal_pos p i hi1]
  constructor
  · -- 1 < p
    omega
  · -- p < i * p
    unfold ell1NormOnDiagonal
    -- i * p ≥ 2 * p > p since p ≥ 1
    nlinarith

/-- The maximum coordinate is at most the additive coordinate on every diagonal.
The seed-rank comparison with the maximum requires a positive payload size. -/
theorem normInf_le_norm1 (p i : Nat) :
    ellInfNormOnDiagonal p i ≤ ell1NormOnDiagonal p i := by
  unfold ellInfNormOnDiagonal ell1NormOnDiagonal
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]
    have : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
    nlinarith

/-- The seed rank is at most the maximum whenever the seed has positive size. -/
theorem norm0_le_normInf_of_posSize (p i : Nat) (hp : 1 ≤ p) :
    ell0NormOnDiagonal i ≤ ellInfNormOnDiagonal p i := by
  unfold ell0NormOnDiagonal ellInfNormOnDiagonal
  by_cases hi : i = 0
  · simp [hi]
  · simp [hi]; omega


/-- The seed-rank coordinate counts distinct payloads in the constant tuple. -/
theorem diagonalSeedRank_eq_card_image {B : Type*} [DecidableEq B]
    (b : B) (i : Nat) :
    diagonalSeedRank i = (Finset.univ.image (fun _ : Fin i => b)).card := by
  cases i with
  | zero => simp [diagonalSeedRank, ell0NormOnDiagonal]
  | succ i =>
    have image_eq :
        Finset.univ.image (fun _ : Fin (i + 1) => b) = {b} := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx
        exact Finset.mem_singleton.mpr h.symm
      · intro hx
        have h : x = b := Finset.mem_singleton.mp hx
        exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩
    simp [diagonalSeedRank, ell0NormOnDiagonal, image_eq]

/-- The support coordinate counts nonzero entries of the real size vector. -/
theorem diagonalSupportCount_eq_card_support (p i : Nat) :
    diagonalSupportCount p i =
      (Finset.univ.filter (fun _ : Fin i => (p : Real) ≠ 0)).card := by
  by_cases hp : p = 0
  · simp [diagonalSupportCount, hp]
  · simp [diagonalSupportCount, hp]

/-- Exact distinctness criterion for seed count, support, maximum and sum. -/
theorem diagonalCoordinates_pairwise_iff
    (p i : Nat) (hi : 1 ≤ i) (hp : 1 ≤ p) :
    (diagonalSeedRank i ≠ diagonalSupportCount p i
      ∧ diagonalSeedRank i ≠ ellInfNormOnDiagonal p i
      ∧ diagonalSeedRank i ≠ ell1NormOnDiagonal p i
      ∧ diagonalSupportCount p i ≠ ellInfNormOnDiagonal p i
      ∧ diagonalSupportCount p i ≠ ell1NormOnDiagonal p i
      ∧ ellInfNormOnDiagonal p i ≠ ell1NormOnDiagonal p i)
      ↔ 2 ≤ i ∧ 2 ≤ p ∧ i ≠ p := by
  have hi0 : i ≠ 0 := by omega
  have hp0 : p ≠ 0 := by omega
  simp only [diagonalSeedRank, ell0NormOnDiagonal, diagonalSupportCount,
    ellInfNormOnDiagonal, ell1NormOnDiagonal, if_neg hi0, if_neg hp0]
  constructor
  · rintro ⟨hri, hrp, _, hip, _, _⟩
    exact ⟨by omega, by omega, hip⟩
  · rintro ⟨hi2, hp2, hip⟩
    refine ⟨by omega, by omega, ?_, hip, ?_, ?_⟩
    · nlinarith [Nat.mul_le_mul hi2 hp2]
    · nlinarith [Nat.mul_le_mul_left i hp2]
    · nlinarith [Nat.mul_le_mul_right p hi2]

/-- Support is at most the maximum exactly when there are at most p entries. -/
theorem diagonalSupportCount_le_max_iff
    (p i : Nat) (hp : 1 ≤ p) :
    diagonalSupportCount p i ≤ ellInfNormOnDiagonal p i ↔ i ≤ p := by
  have hp0 : p ≠ 0 := by omega
  by_cases hi : i = 0
  · simp [diagonalSupportCount, ellInfNormOnDiagonal, hi]
  · simp [diagonalSupportCount, ellInfNormOnDiagonal, hp0, hi]

/-- The additive coordinate is the sum of absolute real component sizes. -/
theorem ell1NormOnDiagonal_eq_sum_abs (p i : Nat) :
    (ell1NormOnDiagonal p i : Real) = ∑ _ : Fin i, |(p : Real)| := by
  simp [ell1NormOnDiagonal, nsmul_eq_mul]

/-- The maximum coordinate is the supremum of the natural component sizes. -/
theorem ellInfNormOnDiagonal_eq_sup (p i : Nat) :
    ellInfNormOnDiagonal p i = Finset.univ.sup (fun _ : Fin i => p) := by
  cases i with
  | zero => simp [ellInfNormOnDiagonal]
  | succ i =>
    simp only [ellInfNormOnDiagonal, Nat.succ_ne_zero, ↓reduceIte]
    apply le_antisymm
    · exact Finset.le_sup (f := fun _ : Fin (i + 1) => p)
        (Finset.mem_univ (0 : Fin (i + 1)))
    · exact Finset.sup_le (fun _ _ => le_rfl)

/-! ## Stipulated Entropy and Inefficiency Models

These are real-valued quantities; we use `Real` via Mathlib here. The
inefficiency-coefficient divergence proposition is a limit statement, so
this module is the one place where we leave the pure-`Nat` setting. -/

open Asymptotics Filter
open scoped Real

/-- Stipulated logarithmic model for `i + 1` uniformly weighted active-locus
positions. No probability distribution is formalized by this definition. -/
noncomputable def gaugeEntropy (i : Nat) : ℝ :=
  Real.logb 2 (i + 1 : ℝ)

/-- Alias for the stipulated pointed-active-locus logarithmic model. -/
noncomputable def pointedActiveLocusEntropy (i : Nat) : ℝ := gaugeEntropy i

/-- The unpointed permutation orbit of a constant tuple is a singleton, hence
its Hartley entropy vanishes. -/
noncomputable def unpointedConstantTupleOrbitEntropy (_i : Nat) : ℝ := 0

theorem unpointedConstantTupleOrbitEntropy_eq_zero (i : Nat) :
    unpointedConstantTupleOrbitEntropy i = 0 := rfl

/-- Stipulated ratio of the displayed quadratic mass expression to
`2 * log (k + 1)`. Links to syntax mass or coding semantics require separate
theorems. -/
noncomputable def inefficiencyCoefficient (k w : Nat) : ℝ :=
  ((k + 1) * (k + 2) * w : ℝ) / (2 * Real.log (k + 1))

@[simp] theorem gaugeEntropy_def (i : Nat) :
    gaugeEntropy i = Real.logb 2 (i + 1 : ℝ) := rfl

@[simp] theorem inefficiencyCoefficient_def (k w : Nat) :
    inefficiencyCoefficient k w
      = ((k + 1) * (k + 2) * w : ℝ) / (2 * Real.log (k + 1)) := rfl

/-- Numerator-side growth statement: for fixed
`w ≥ 1`, the doubled confessed burden grows at least quadratically in `k`.
This is an arithmetic lower bound rather than a real-analysis limit theorem. -/
theorem inefficiency_doubled_burden_lower_bound
    (k w : Nat) (hw : 1 ≤ w) :
    k * k ≤ confessedBurdenDoubled k w := by
  unfold confessedBurdenDoubled
  nlinarith [hw, Nat.zero_le k]

/-- A linear lower bound on the inefficiency coefficient once the trace length
is nontrivial. This is the key estimate behind the unboundedness theorem. -/
theorem inefficiencyCoefficient_lower_linear
    (k w : Nat) (hk : 1 ≤ k) (hw : 1 ≤ w) :
    ((k + 1 : ℝ) * w / 2) ≤ inefficiencyCoefficient k w := by
  have hlog_pos : 0 < Real.log (k + 1) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < k + 1 by omega)
  have hlog_le : Real.log (k + 1) ≤ k := by
    have hkpos : 0 < (k + 1 : ℝ) := by positivity
    simpa using Real.log_le_sub_one_of_pos hkpos
  unfold inefficiencyCoefficient
  have hden_pos : 0 < 2 * Real.log (k + 1) := by nlinarith
  apply (le_div_iff₀ hden_pos).2
  calc
    ((k + 1 : ℝ) * w / 2) * (2 * Real.log (k + 1))
        = ((k + 1 : ℝ) * w) * Real.log (k + 1) := by ring
    _ ≤ ((k + 1 : ℝ) * w) * k := by
      have hmul_nonneg : 0 ≤ ((k + 1 : ℝ) * w) := by positivity
      exact mul_le_mul_of_nonneg_left hlog_le hmul_nonneg
    _ ≤ ((k + 1 : ℝ) * (k + 2) * w) := by
      nlinarith

/-- For every target bound `N`, the stipulated coefficient reaches at least
`N` at the displayed odd index `k = 2N + 1`. This proves cofinal
unboundedness, not convergence to infinity. -/
theorem inefficiencyCoefficient_unbounded
    (w : Nat) (hw : 1 ≤ w) (N : Nat) :
    (N : ℝ) ≤ inefficiencyCoefficient (2 * N + 1) w := by
  have hk : 1 ≤ 2 * N + 1 := by omega
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hhalf :
      (N : ℝ) ≤ (((((2 * N + 1) + 1 : Nat) : ℝ)) / 2) := by
    have hrewrite : (((((2 * N + 1) + 1 : Nat) : ℝ)) / 2) = (N : ℝ) + 1 := by
      norm_num [Nat.cast_add, Nat.cast_mul]
      ring
    rw [hrewrite]
    nlinarith
  have hscale :
      (((((2 * N + 1) + 1 : Nat) : ℝ)) / 2)
        ≤ ((((2 * N + 1) + 1 : Nat) : ℝ) * w / 2) := by
    nlinarith
  calc
    (N : ℝ) ≤ (((((2 * N + 1) + 1 : Nat) : ℝ)) / 2) := hhalf
    _ ≤ ((((2 * N + 1) + 1 : Nat) : ℝ) * w / 2) := hscale
    _ ≤ inefficiencyCoefficient (2 * N + 1) w := by
      simpa using inefficiencyCoefficient_lower_linear (2 * N + 1) w hk hw

/-- Unboundedness packaged in existential form. -/
theorem inefficiencyCoefficient_unbounded_atTop
    (w : Nat) (hw : 1 ≤ w) :
    ∀ N : Nat, ∃ k : Nat, (N : ℝ) ≤ inefficiencyCoefficient k w := by
  intro N
  exact ⟨2 * N + 1, inefficiencyCoefficient_unbounded w hw N⟩

/-! ## Asymptotic Comparison Rates -/

/-- Quadratic comparison model for the direct-carrier inefficiency coefficient. -/
noncomputable def inefficiencyQuadraticComparison (k w : Nat) : ℝ :=
  ((k : ℝ) ^ 2 * w) / (2 * Real.log (k + 1))

/-- Linear comparison model for the per-residual inefficiency rate. -/
noncomputable def inefficiencyLinearComparison (k w : Nat) : ℝ :=
  ((k : ℝ) * w) / (2 * Real.log (k + 1))

theorem log_succ_pos (k : Nat) (hk : 1 ≤ k) : 0 < Real.log (k + 1) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < k + 1 by omega)

theorem log_two_succ_pos (k : Nat) : 0 < Real.log (k + 2) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < k + 2 by omega)

theorem inefficiencyQuadraticComparison_nonneg (k w : Nat) :
    0 ≤ inefficiencyQuadraticComparison k w := by
  by_cases hk : k = 0
  · simp [inefficiencyQuadraticComparison, hk]
  · have hk1 : 1 ≤ k := by omega
    unfold inefficiencyQuadraticComparison
    have hlog_pos : 0 < Real.log (k + 1) := log_succ_pos k hk1
    have hnum_nonneg : 0 ≤ ((k : ℝ) ^ 2 * w) := by positivity
    have hden_nonneg : 0 ≤ 2 * Real.log (k + 1) := by positivity
    exact div_nonneg hnum_nonneg hden_nonneg

theorem inefficiencyLinearComparison_nonneg (k w : Nat) :
    0 ≤ inefficiencyLinearComparison k w := by
  by_cases hk : k = 0
  · simp [inefficiencyLinearComparison, hk]
  · have hk1 : 1 ≤ k := by omega
    unfold inefficiencyLinearComparison
    have hlog_pos : 0 < Real.log (k + 1) := log_succ_pos k hk1
    have hnum_nonneg : 0 ≤ ((k : ℝ) * w) := by positivity
    have hden_nonneg : 0 ≤ 2 * Real.log (k + 1) := by positivity
    exact div_nonneg hnum_nonneg hden_nonneg

theorem inefficiencyCoefficient_nonneg (k w : Nat) :
    0 ≤ inefficiencyCoefficient k w := by
  by_cases hk : k = 0
  · simp [inefficiencyCoefficient, hk]
  · have hk1 : 1 ≤ k := by omega
    unfold inefficiencyCoefficient
    have hlog_pos : 0 < Real.log (k + 1) := log_succ_pos k hk1
    have hnum_nonneg : 0 ≤ ((k + 1 : ℝ) * (k + 2) * w) := by positivity
    have hden_nonneg : 0 ≤ 2 * Real.log (k + 1) := by positivity
    exact div_nonneg hnum_nonneg hden_nonneg

theorem inefficiencyQuadraticComparison_le_inefficiencyCoefficient
    (k w : Nat) (hk : 1 ≤ k) :
    inefficiencyQuadraticComparison k w ≤ inefficiencyCoefficient k w := by
  have hlog_pos : 0 < Real.log (k + 1) := log_succ_pos k hk
  have hden_nonneg : 0 ≤ 2 * Real.log (k + 1) := by positivity
  unfold inefficiencyQuadraticComparison inefficiencyCoefficient
  apply div_le_div_of_nonneg_right
  · nlinarith
  · exact hden_nonneg

theorem inefficiencyCoefficient_le_six_mul_quadraticComparison
    (k w : Nat) (hk : 1 ≤ k) :
    inefficiencyCoefficient k w ≤ 6 * inefficiencyQuadraticComparison k w := by
  by_cases hw0 : w = 0
  · simp [inefficiencyCoefficient, inefficiencyQuadraticComparison, hw0]
  have hlog_pos : 0 < Real.log (k + 1) := log_succ_pos k hk
  have hden_nonneg : 0 ≤ 2 * Real.log (k + 1) := by positivity
  have hrewrite :
      6 * inefficiencyQuadraticComparison k w
        = (6 * ((k : ℝ) ^ 2 * w)) / (2 * Real.log (k + 1)) := by
    unfold inefficiencyQuadraticComparison
    ring
  rw [hrewrite]
  unfold inefficiencyCoefficient
  apply div_le_div_of_nonneg_right
  · have hw_pos : 0 < (w : ℝ) := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mpr hw0)
    have hpoly : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 6 * (k : ℝ) ^ 2 := by
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    nlinarith
  · exact hden_nonneg

/-- The stipulated coefficient has `Theta(k^2 w / log(k+1))` growth. -/
theorem inefficiencyCoefficient_isTheta_quadraticLog
    (w : Nat) (_hw : 1 ≤ w) :
    (fun k : Nat => inefficiencyCoefficient k w)
      =Θ[atTop] (fun k : Nat => ((k : ℝ) ^ 2 * w) / Real.log (k + 1)) := by
  let cmp : Nat → ℝ := fun k => inefficiencyQuadraticComparison k w
  have hcmp :
      (fun k : Nat => inefficiencyCoefficient k w) =Θ[atTop] cmp := by
    refine ⟨Asymptotics.IsBigO.of_bound 6 ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
    · filter_upwards [eventually_atTop.2 ⟨1, fun k hk => hk⟩] with k hk
      have h := inefficiencyCoefficient_le_six_mul_quadraticComparison k w hk
      rw [Real.norm_of_nonneg (inefficiencyCoefficient_nonneg k w),
        Real.norm_of_nonneg (inefficiencyQuadraticComparison_nonneg k w)]
      simpa [cmp] using h
    · filter_upwards [eventually_atTop.2 ⟨1, fun k hk => hk⟩] with k hk
      have h := inefficiencyQuadraticComparison_le_inefficiencyCoefficient k w hk
      rw [Real.norm_of_nonneg (inefficiencyQuadraticComparison_nonneg k w),
        Real.norm_of_nonneg (inefficiencyCoefficient_nonneg k w)]
      simpa [cmp] using h
  have hconst :
      cmp =Θ[atTop] (fun k : Nat => ((k : ℝ) ^ 2 * w) / Real.log (k + 1)) := by
    have hEq :
        cmp =ᶠ[atTop] (fun k : Nat => (1 / 2 : ℝ) * (((k : ℝ) ^ 2 * w) / Real.log (k + 1))) :=
      Filter.Eventually.of_forall (fun k => by
        simp [cmp, inefficiencyQuadraticComparison]
        ring)
    have hTheta :
        (fun k : Nat => (1 / 2 : ℝ) * (((k : ℝ) ^ 2 * w) / Real.log (k + 1)))
          =Θ[atTop] (fun k : Nat => ((k : ℝ) ^ 2 * w) / Real.log (k + 1)) :=
      (Asymptotics.isTheta_rfl
          (f := fun k : Nat => ((k : ℝ) ^ 2 * w) / Real.log (k + 1))
          (l := atTop)).const_mul_left (by norm_num)
    exact hEq.trans_isTheta hTheta
  exact hcmp.trans hconst

theorem inefficiencyQuadraticComparison_div_eq_linearComparison
    (k w : Nat) :
    inefficiencyQuadraticComparison k w / k = inefficiencyLinearComparison k w := by
  by_cases hk : k = 0
  · simp [inefficiencyQuadraticComparison, inefficiencyLinearComparison, hk]
  · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hk1 : 1 ≤ k := by omega
    have hlog_ne : Real.log (k + 1) ≠ 0 := ne_of_gt (log_succ_pos k hk1)
    unfold inefficiencyQuadraticComparison inefficiencyLinearComparison
    field_simp [hkR, hlog_ne]
    ring

/-- The per-residual ratio has `Theta(k w / log(k+1))` growth. -/
theorem inefficiencyCoefficient_perResidual_isTheta_linearLog
    (w : Nat) (hw : 1 ≤ w) :
    (fun k : Nat => inefficiencyCoefficient k w / k)
      =Θ[atTop] (fun k : Nat => ((k : ℝ) * w) / Real.log (k + 1)) := by
  have hdiv :
      (fun k : Nat => inefficiencyCoefficient k w / k)
        =Θ[atTop] (fun k : Nat => (((k : ℝ) ^ 2 * w) / Real.log (k + 1)) / k) :=
    (inefficiencyCoefficient_isTheta_quadraticLog w hw).div Asymptotics.isTheta_rfl
  have hEq :
      (fun k : Nat => (((k : ℝ) ^ 2 * w) / Real.log (k + 1)) / k)
        =ᶠ[atTop] (fun k : Nat => ((k : ℝ) * w) / Real.log (k + 1)) :=
    Filter.Eventually.of_forall (fun k => by
      by_cases hk : k = 0
      · simp [hk]
      · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
        have hk1 : 1 ≤ k := by omega
        have hlog_ne : Real.log (k + 1) ≠ 0 := ne_of_gt (log_succ_pos k hk1)
        field_simp [hkR, hlog_ne]
        ring)
  exact hdiv.trans_eventuallyEq hEq

/-- The per-step ratio has `Theta(k w / log(k+1))` growth when
normalized by the `k + 1` canonical trace stages. -/
theorem inefficiencyCoefficient_perStep_isTheta_linearLog
    (w : Nat) (hw : 1 ≤ w) :
    (fun k : Nat => inefficiencyCoefficient k w / (k + 1))
      =Θ[atTop] (fun k : Nat => ((k : ℝ) * w) / Real.log (k + 1)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 2 ?_, Asymptotics.IsBigO.of_bound 2 ?_⟩
  · filter_upwards [eventually_atTop.2 ⟨1, fun k hk => hk⟩] with k hk
    have hlog_pos : 0 < Real.log (k + 1) := log_succ_pos k hk
    have hlog_nonneg : 0 ≤ Real.log (k + 1) := le_of_lt hlog_pos
    have hlog_ne : Real.log (k + 1) ≠ 0 := ne_of_gt hlog_pos
    have hcoef_nonneg : 0 ≤ inefficiencyCoefficient k w := inefficiencyCoefficient_nonneg k w
    have hsource_nonneg : 0 ≤ inefficiencyCoefficient k w / (k + 1) := by
      exact div_nonneg hcoef_nonneg (by positivity)
    have htarget_nonneg : 0 ≤ ((k : ℝ) * w) / Real.log (k + 1) := by
      exact div_nonneg (by positivity) hlog_nonneg
    rw [Real.norm_of_nonneg hsource_nonneg, Real.norm_of_nonneg htarget_nonneg]
    have hsource_eq :
        inefficiencyCoefficient k w / (k + 1)
          = (((k + 2 : Nat) : ℝ) * w) / (2 * Real.log (k + 1)) := by
      unfold inefficiencyCoefficient
      have hk1_ne : (((k + 1 : Nat) : ℝ)) ≠ 0 := by positivity
      field_simp [hk1_ne, hlog_ne]
      ring
    rw [hsource_eq]
    calc
      (((k + 2 : Nat) : ℝ) * w) / (2 * Real.log (k + 1))
          ≤ (4 * (k : ℝ) * w) / (2 * Real.log (k + 1)) := by
            apply div_le_div_of_nonneg_right
            · have hk_bound : (((k + 2 : Nat) : ℝ)) ≤ 4 * (k : ℝ) := by
                have hk_bound_nat : k + 2 ≤ 4 * k := by omega
                exact_mod_cast hk_bound_nat
              have hw_nonneg : 0 ≤ (w : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_right hk_bound hw_nonneg
            · positivity
      _ = 2 * (((k : ℝ) * w) / Real.log (k + 1)) := by
            field_simp [hlog_ne]
            ring
  · filter_upwards [eventually_atTop.2 ⟨1, fun k hk => hk⟩] with k hk
    have hlog_pos : 0 < Real.log (k + 1) := log_succ_pos k hk
    have hlog_nonneg : 0 ≤ Real.log (k + 1) := le_of_lt hlog_pos
    have hlog_ne : Real.log (k + 1) ≠ 0 := ne_of_gt hlog_pos
    have hcoef_nonneg : 0 ≤ inefficiencyCoefficient k w := inefficiencyCoefficient_nonneg k w
    have hsource_nonneg : 0 ≤ inefficiencyCoefficient k w / (k + 1) := by
      exact div_nonneg hcoef_nonneg (by positivity)
    have htarget_nonneg : 0 ≤ ((k : ℝ) * w) / Real.log (k + 1) := by
      exact div_nonneg (by positivity) hlog_nonneg
    rw [Real.norm_of_nonneg htarget_nonneg, Real.norm_of_nonneg hsource_nonneg]
    have hsource_eq :
        inefficiencyCoefficient k w / (k + 1)
          = (((k + 2 : Nat) : ℝ) * w) / (2 * Real.log (k + 1)) := by
      unfold inefficiencyCoefficient
      have hk1_ne : (((k + 1 : Nat) : ℝ)) ≠ 0 := by positivity
      field_simp [hk1_ne, hlog_ne]
      ring
    rw [hsource_eq]
    calc
      ((k : ℝ) * w) / Real.log (k + 1)
          ≤ (((k + 2 : Nat) : ℝ) * w) / Real.log (k + 1) := by
            apply div_le_div_of_nonneg_right
            · have hk_bound : (k : ℝ) ≤ (((k + 2 : Nat) : ℝ)) := by
                have hk_bound_nat : k ≤ k + 2 := by omega
                exact_mod_cast hk_bound_nat
              have hw_nonneg : 0 ≤ (w : ℝ) := by positivity
              exact mul_le_mul_of_nonneg_right hk_bound hw_nonneg
            · exact hlog_nonneg
      _ = 2 * ((((k + 2 : Nat) : ℝ) * w) / (2 * Real.log (k + 1))) := by
            field_simp [hlog_ne]
            ring

/-- A coarse repeated-carrier envelope for the duplicated payload component of
the canonical trace: one wrapper-cell budget per payload-bearing position. -/
def repeatedCarrierMass (wrapSize paySize i : Nat) : Nat :=
  (i + 1) * (wrapSize + paySize)

/-- An explicit description-length model for the canonical trace stage:
one seed description, one wrapper-symbol description, a binary-size code for
the step index, and constant glue overhead. -/
def explicitDescriptionLength
    (wrapSize paySize glue i : Nat) : Nat :=
  wrapSize + paySize + Nat.size (i + 1) + glue

@[simp] theorem repeatedCarrierMass_def (wrapSize paySize i : Nat) :
    repeatedCarrierMass wrapSize paySize i = (i + 1) * (wrapSize + paySize) := rfl

@[simp] theorem explicitDescriptionLength_def
    (wrapSize paySize glue i : Nat) :
    explicitDescriptionLength wrapSize paySize glue i
      = wrapSize + paySize + Nat.size (i + 1) + glue := rfl

/-- The explicit description length grows by only logarithmic index overhead
on top of one seed description and one wrapper-symbol description. -/
theorem explicitDescriptionLength_upper_bound
    (wrapSize paySize glue i : Nat) :
    explicitDescriptionLength wrapSize paySize glue i
      ≤ wrapSize + paySize + (i + 1) + glue := by
  unfold explicitDescriptionLength
  have hsize : Nat.size (i + 1) ≤ i + 1 := by
    apply Nat.not_lt.mp
    intro hlt
    have hpow : 2 ^ (i + 1) ≤ i + 1 := (Nat.lt_size).1 hlt
    exact ((i + 1).lt_two_pow_self).not_ge hpow
  omega

/-- The repeated carrier mass and explicit description length differ by an
specified linear term plus the logarithmic index code. -/
theorem repeatedCarrierMass_description_balance
    (wrapSize paySize glue i : Nat) :
    i * (wrapSize + paySize) + explicitDescriptionLength wrapSize paySize glue i
      = repeatedCarrierMass wrapSize paySize i + Nat.size (i + 1) + glue := by
  unfold repeatedCarrierMass explicitDescriptionLength
  ring

/-- Arithmetic rearrangement of the repeated-carrier and description-length
definitions. It is not a coding-uniqueness theorem. -/
theorem explicitDescription_linear_gap
    (wrapSize paySize glue i : Nat) :
    i * (wrapSize + paySize)
      = repeatedCarrierMass wrapSize paySize i + Nat.size (i + 1) + glue
          - explicitDescriptionLength wrapSize paySize glue i := by
  have h :=
    repeatedCarrierMass_description_balance wrapSize paySize glue i
  omega

end BaseDuplicatingSystem

end StepDuplicatingSchema

end ObservationBoundary.StepDuplicating
