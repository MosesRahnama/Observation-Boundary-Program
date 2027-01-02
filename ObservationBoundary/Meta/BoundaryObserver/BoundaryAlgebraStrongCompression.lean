import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical
open Filter Topology

namespace ObservationBoundary.Meta.BoundaryObserver.BoundaryAlgebraStrongCompression

abbrev State (X : Type*) := lp (fun _ : X => ℂ) 2

/-- The partial sum of the coordinate expansion on a finite set. -/
def cut {X : Type*} (F : Finset X) (v : State X) : State X :=
  ∑ i ∈ F, lp.single 2 i (v i)

theorem cut_tendsto {X : Type*} (v : State X) :
    Tendsto (fun F : Finset X => cut F v) atTop (𝓝 v) :=
  lp.hasSum_single (by norm_num) v

theorem cut_norm_le {X : Type*} (F : Finset X) (v : State X) : ‖cut F v‖ ≤ ‖v‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  have h₁ := lp.norm_sum_single (p := 2) hp (fun i : X => v i) F
  have h₂ := lp.norm_compl_sum_single (p := 2) hp v F
  change ‖cut F v‖ ^ (2 : ENNReal).toReal = _ at h₁
  change ‖v - cut F v‖ ^ (2 : ENNReal).toReal = _ at h₂
  norm_num at h₁ h₂
  nlinarith [sq_nonneg ‖v - cut F v‖, norm_nonneg v, norm_nonneg (cut F v)]

theorem cut_sub {X : Type*} (F : Finset X) (x y : State X) :
    cut F (x - y) = cut F x - cut F y := by
  simp only [cut, lp.coeFn_sub, Pi.sub_apply, lp.single_sub, Finset.sum_sub_distrib]

theorem cut_dist_le {X : Type*} (F : Finset X) (x y : State X) :
    dist (cut F x) (cut F y) ≤ dist x y := by
  simpa only [dist_eq_norm, cut_sub] using cut_norm_le F (x - y)

/-- Finite coordinate compressions converge strongly for an arbitrary, even
uncountable, discrete basis. The same directed finite set is used on both sides. -/
theorem compression_tendsto {X : Type*} (T : State X →L[ℂ] State X) (v : State X) :
    Tendsto (fun F : Finset X => cut F (T (cut F v))) atTop (𝓝 (T v)) := by
  have h₁ := (T.continuous.tendsto v).comp (cut_tendsto v)
  have h₂ := cut_tendsto (T v)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp h₁ (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp h₂ (ε / 2) (half_pos hε)] with F hF hF'
  change dist (T (cut F v)) (T v) < ε / 2 at hF
  calc
    dist (cut F (T (cut F v))) (T v) ≤
      dist (cut F (T (cut F v))) (cut F (T v)) + dist (cut F (T v)) (T v) :=
        dist_triangle _ _ _
    _ ≤ dist (T (cut F v)) (T v) + dist (cut F (T v)) (T v) :=
        add_le_add_right (cut_dist_le F _ _) _
    _ < ε := by linarith


/-- An entry of a bounded operator on the discrete coordinate Hilbert space. -/
def entry {X : Type*} (T : State X →L[ℂ] State X) (i j : X) : ℂ :=
  T (lp.single 2 j (1 : ℂ)) i

/-- A finite sum of row and column coordinate terms with prescribed coefficients. -/
def finiteMatrix {X : Type*} (F : Finset X) (a : X → X → ℂ) (v : State X) : State X :=
  ∑ i ∈ F, lp.single 2 i (∑ j ∈ F, v j * a i j)

theorem finiteMatrix_entry {X : Type*} (T : State X →L[ℂ] State X)
    (F : Finset X) (v : State X) :
    finiteMatrix F (entry T) v = cut F (T (cut F v)) := by
  have h : cut F v = ∑ j ∈ F, v j • lp.single 2 j (1 : ℂ) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← lp.single_smul]
    simp
  rw [h, map_sum]
  unfold finiteMatrix cut
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp [entry, lp.coeFn_smul]

theorem finiteMatrix_tendsto {X : Type*} (T : State X →L[ℂ] State X) (v : State X) :
    Tendsto (fun F : Finset X => finiteMatrix F (entry T) v) atTop (𝓝 (T v)) := by
  simpa only [finiteMatrix_entry] using compression_tendsto T v

/-- Coordinate evaluation is bounded by one, including on an uncountable basis. -/
def coordinate {X : Type*} (i : X) : State X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun v => v i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      State X →ₗ[ℂ] ℂ)
    1 (fun v => by simpa using lp.norm_apply_le_norm (p := 2) (by norm_num) v i)

theorem finiteMatrix_cross {X Q : Type*} (q : X → Q) (F : Finset X) (a : X → X → ℂ)
    (ha : ∀ i j, q i ≠ q j → a i j = 0) {i j : X} (hij : q i ≠ q j) :
    finiteMatrix F a (lp.single 2 j (1 : ℂ)) i = 0 := by
  classical
  have h : (∑ k ∈ F, (lp.single 2 j (1 : ℂ) : State X) k * a i k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = j
    · subst k
      simp [ha i j hij]
    · simp [lp.single_apply, hk]
  simp only [lp.coeFn_single] at h
  simp [finiteMatrix, lp.coeFn_single, Finset.sum_apply,
    Finset.sum_pi_single, h]

/-- Exact strong approximation criterion: a bounded operator has no cross-fiber
matrix entries if and only if it is a pointwise norm limit of finite
within-fiber matrix expansions. -/
theorem block_iff_strong_finite {X Q : Type*} (q : X → Q) (T : State X →L[ℂ] State X) :
    (∀ i j, q i ≠ q j → entry T i j = 0) ↔
    ∃ a : Finset X → X → X → ℂ,
      (∀ F i j, q i ≠ q j → a F i j = 0) ∧
      ∀ v, Tendsto (fun F : Finset X => finiteMatrix F (a F) v) atTop (𝓝 (T v)) := by
  constructor
  · intro h
    exact ⟨fun _ => entry T, fun _ => h, finiteMatrix_tendsto T⟩
  · rintro ⟨a, ha, hlim⟩ i j hij
    let v : State X := lp.single 2 j (1 : ℂ)
    have h := ((coordinate i).continuous.tendsto (T v)).comp (hlim v)
    change Tendsto (fun F : Finset X => finiteMatrix F (a F) v i) atTop (𝓝 (entry T i j)) at h
    have hz : (fun F : Finset X => finiteMatrix F (a F) v i) = fun _ => 0 := by
      funext F
      exact finiteMatrix_cross q F (a F) (ha F) hij
    rw [hz] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

end ObservationBoundary.Meta.BoundaryObserver.BoundaryAlgebraStrongCompression


noncomputable section
open scoped BigOperators Classical
open Filter Topology
namespace ObservationBoundary.Meta.BoundaryObserver.BoundaryAlgebraStrongCompression

/-- The bounded matrix unit sending the j-th coordinate to the i-th. -/
def matrixUnit {X : Type*} (i j : X) : State X →L[ℂ] State X :=
  (coordinate j).smulRight (lp.single 2 i (1 : ℂ))

theorem matrixUnit_apply {X : Type*} (i j : X) (v : State X) :
    matrixUnit i j v = lp.single 2 i (v j) := by
  change (v j : ℂ) • (lp.single 2 i (1 : ℂ) : State X) = _
  rw [← lp.single_smul]
  simp

/-- A finite coefficient expansion regarded as a bounded linear operator. -/
def finiteOperator {X : Type*} (F : Finset X) (a : X → X → ℂ) : State X →L[ℂ] State X :=
  ∑ i ∈ F, ∑ j ∈ F, (a i j) • matrixUnit i j

theorem finiteOperator_apply {X : Type*} (F : Finset X) (a : X → X → ℂ) (v : State X) :
    finiteOperator F a v = finiteMatrix F a v := by
  classical
  unfold finiteOperator finiteMatrix
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, matrixUnit_apply]
  apply Finset.sum_congr rfl
  intro i hi
  clear hi
  simp only [← lp.single_smul, smul_eq_mul, mul_comm (a i _)]
  induction F using Finset.induction_on with
  | empty => simp
  | @insert j F hj ih => simp [Finset.sum_insert, hj, ih, lp.single_add]

theorem matrixUnit_comp {X : Type*} (i j k l : X) :
    (matrixUnit i j).comp (matrixUnit k l) = if j = k then matrixUnit i l else 0 := by
  classical
  ext v : 1
  by_cases h : j = k
  · subst k; simp [matrixUnit_apply,lp.single_apply]
  · simp [h,matrixUnit_apply,lp.single_apply]

/-- The compression net consists of bounded finite sums and converges strongly. -/
theorem finiteOperator_tendsto {X : Type*} (T : State X →L[ℂ] State X) (v : State X) :
    Tendsto (fun F : Finset X => finiteOperator F (entry T) v) atTop (𝓝 (T v)) := by
  simpa only [finiteOperator_apply] using finiteMatrix_tendsto T v

theorem eq_of_entry_eq {X : Type*} {S T : State X →L[ℂ] State X}
    (h : ∀ i j, entry S i j = entry T i j) : S = T := by
  ext v : 1
  have eq : entry S = entry T := funext (fun i => funext (h i))
  exact tendsto_nhds_unique (finiteMatrix_tendsto S v) (eq ▸ finiteMatrix_tendsto T v)

/-- Every intermediate operator algebra containing all within-fiber units and
having zero cross-fiber entries has exactly the block operators as its strong closure. -/
theorem block_iff_strong_subalgebra {X Q : Type*} (q : X → Q)
    (A : Subalgebra ℂ (State X →L[ℂ] State X))
    (hunit : ∀ i j, q i = q j → matrixUnit i j ∈ A)
    (hblock : ∀ S ∈ A, ∀ i j, q i ≠ q j → entry S i j = 0)
    (T : State X →L[ℂ] State X) :
    (∀ i j, q i ≠ q j → entry T i j = 0) ↔
    ∃ S : Finset X → (State X →L[ℂ] State X), (∀ F, S F ∈ A) ∧
      ∀ v, Tendsto (fun F => S F v) atTop (𝓝 (T v)) := by
  classical
  constructor
  · intro h
    refine ⟨fun F => finiteOperator F (entry T), ?_, finiteOperator_tendsto T⟩
    intro F
    unfold finiteOperator
    apply A.sum_mem
    intro i _
    apply A.sum_mem
    intro j _
    by_cases hq : q i = q j
    · exact A.smul_mem (hunit i j hq) _
    · simp [h i j hq]
  · rintro ⟨S,hS,hlim⟩ i j hij
    let v : State X := lp.single 2 j (1 : ℂ)
    have h := ((coordinate i).continuous.tendsto (T v)).comp (hlim v)
    change Tendsto (fun F => entry (S F) i j) atTop (𝓝 (entry T i j)) at h
    have hz : (fun F => entry (S F) i j) = fun _ => 0 := by
      funext F
      exact hblock (S F) (hS F) i j hij
    rw [hz] at h
    exact tendsto_nhds_unique h tendsto_const_nhds

/-- A central operator in any algebra containing all the within-fiber units
is diagonal and its diagonal entries are constant on each fiber. -/
theorem commuting_units_diagonal {X Q : Type*} (q : X → Q)
    (T : State X →L[ℂ] State X)
    (h : ∀ i j, q i = q j → T.comp (matrixUnit i j) = (matrixUnit i j).comp T) :
    (∀ i j, i ≠ j → entry T i j = 0) ∧
    ∀ i j, q i = q j → entry T i i = entry T j j := by
  classical
  constructor
  · intro i j hij
    have c := congrArg (fun S : State X →L[ℂ] State X => S (lp.single 2 j (1 : ℂ)) i)
      (h j j rfl)
    simpa [entry,matrixUnit_apply,lp.single_apply,hij] using c
  · intro i j hij
    have c := congrArg (fun S : State X →L[ℂ] State X => S (lp.single 2 j (1 : ℂ)) i)
      (h i j hij)
    simpa [entry,matrixUnit_apply,lp.single_apply] using c

end ObservationBoundary.Meta.BoundaryObserver.BoundaryAlgebraStrongCompression
