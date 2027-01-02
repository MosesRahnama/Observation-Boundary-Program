import ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting

set_option autoImplicit false

namespace ObservationBoundary.Test.PersistentGroundNestingReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth
open ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting

theorem complete_test (m n : Nat) :
    NonOmegaOverlapping system ∧ Legal system ∧
    Support system (rows m n) ∧ conv (rows m n) lhs rhs ∧
    (rows m n).toFinset.card = 3 ∧ Nested (rows m n) ∧
    (∀ G, Support system G → conv G lhs rhs → 3 ≤ G.toFinset.card) ∧
    view 2 (red m).lhs ≠ view 2 (blue n).lhs ∧
    (∀ x y, conv (rows m n) x y ↔ conv (rows (m+1) (n+1)) x y) :=
  ⟨eligible,legal,support_rows m n,connects m n,exact_size m n,persistent m n,
    fun _ h p => minimum_size h p,early_clash m n,invariant m n _ _⟩

theorem still_nested (m n : Nat) :
    Step (rows m n) (tower m) (tower (m+1)) ∧
    (tower m).size < (tower (m+1)).size ∧ Nested (rows (m+1) n) :=
  ⟨tower_next (by simp [rows]) _,growing m,persistent _ _⟩

theorem endpoint_control :
    NormalForm system lhs ∧ ¬ NormalForm system rhs ∧
    ¬ conv system (atom 0) (atom 1) := ⟨normal_lhs,reducible_rhs,constants_separate⟩

theorem never_accepted (ts : List T) : accepts system ts = false := by
  cases e : accepts system ts with
  | false => rfl
  | true =>
    have p := ((accepts_iff ..).mp e).2.2.2.2.1
    exact (constants_separate (MinimalRootConversion.path_iff.mpr ⟨_,p⟩)).elim

end ObservationBoundary.Test.PersistentGroundNestingReach

#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.F
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.D
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.J
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.Q
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.X
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.c
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.diag
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.off
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.gen
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.system
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.legal
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.apart
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.child
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.positions
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.eligible
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.base
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.red
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.blue
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.rows
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.lhs
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.rhs
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.atom_ground
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower_ground
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.used_base
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.used_red
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.used_blue
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.support_rows
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower_next
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower_eq
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.connects
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.model
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.separates
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.needs
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tag
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.classify
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.minimum_size
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.exact_size
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.full_model
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.constants_separate
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.normal_lhs
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.reducible_rhs
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.buried
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.persistent
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.early_clash
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.growing
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.copy_on_rows
#check @ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.invariant
#check @ObservationBoundary.Test.PersistentGroundNestingReach.complete_test
#check @ObservationBoundary.Test.PersistentGroundNestingReach.still_nested
#check @ObservationBoundary.Test.PersistentGroundNestingReach.endpoint_control
#check @ObservationBoundary.Test.PersistentGroundNestingReach.never_accepted

#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.F
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.D
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.J
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.Q
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.X
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.c
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.diag
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.off
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.gen
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.system
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.apart
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.child
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.positions
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.eligible
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.base
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.red
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.blue
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.rows
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.lhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.rhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.atom_ground
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower_ground
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.used_base
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.used_red
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.used_blue
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.support_rows
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower_next
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.connects
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.model
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.separates
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.needs
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tag
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.classify
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.minimum_size
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.exact_size
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.full_model
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.constants_separate
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.normal_lhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.reducible_rhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.buried
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.persistent
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.early_clash
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.growing
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.copy_on_rows
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.invariant
#print axioms ObservationBoundary.Test.PersistentGroundNestingReach.complete_test
#print axioms ObservationBoundary.Test.PersistentGroundNestingReach.still_nested
#print axioms ObservationBoundary.Test.PersistentGroundNestingReach.endpoint_control
#print axioms ObservationBoundary.Test.PersistentGroundNestingReach.never_accepted
