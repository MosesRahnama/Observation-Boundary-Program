import ObservationBoundary.Meta.UniqueNormalization.RigidConsistentProjection

/-!
# Tests of the module on rigid conflicts

The statements of `RigidConsistentProjection` are used through the public import. The axioms are at most
`propext`, `Classical.choice` and `Quot.sound`.
-/

set_option autoImplicit false

namespace ObservationBoundary.Test.RigidConsistentProjectionReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open GroundWitnessCheck GroundTraceNesting GroundSupportShift
open RigidObservations FiniteGroundStages SubtermCongruenceClosure

/-- A consistent support is not accepted, also for rules with a variable as the right side. -/
theorem reject_consistent {R G : Rules}
    (ok : Consistent R G (stage G (bank G).length)) : acceptSupport R G = false := by
  cases e : acceptSupport R G with
  | false => rfl
  | true =>
      obtain ⟨x, y, hx, hy, _, eq, ne⟩ := RigidConsistentProjection.obstruction_clash_only e
      exact (ne (ok x y hx hy (eq _ (saturated G)))).elim

/-- The conversion of the support decides the conflict. -/
theorem conflict_of_same_conversion {R G₁ G₂ : Rules}
    (h : ∀ s t, conv G₁ s t ↔ conv G₂ s t)
    (c : RigidConsistentProjection.GlobalClash R G₁) : RigidConsistentProjection.GlobalClash R G₂ :=
  (RigidConsistentProjection.globalClash_congr h).mp c

#print axioms reject_consistent
#print axioms conflict_of_same_conversion
#print axioms RigidConsistentProjection.gpar_relConfluent
#print axioms RigidConsistentProjection.consistent_terminal_obs_eq
#print axioms RigidConsistentProjection.obstruction_clash_only
#print axioms RigidConsistentProjection.allUnique_of_no_clash
#print axioms RigidConsistentProjection.inconsistent_iff_globalClash
#print axioms RigidConsistentProjection.inconsistent_nested
#print axioms RigidConsistentProjection.optimalInconsistent_nested_noncollapsing
#print axioms RigidConsistentProjection.reject_of_subterm_reducing
#print axioms RigidConsistentProjection.obs_divides_clean_forces_same_rule

end ObservationBoundary.Test.RigidConsistentProjectionReach
