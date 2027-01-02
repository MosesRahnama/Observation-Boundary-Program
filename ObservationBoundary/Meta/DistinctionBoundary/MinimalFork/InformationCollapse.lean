import ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.Quantitative
import ObservationBoundary.Meta.DistinctionBoundary.MinimalForkQuantitativeKO7Transport
import ObservationBoundary.Meta.DistinctionBoundary.MinimalForkHartleyExact

/-!
# Structural information-collapse surface

All results here concern terminal-support multiplicity/Hartley information.
-/

set_option autoImplicit false

namespace ObservationBoundary.Meta.DistinctionBoundary.MinimalFork

open ObservationBoundary.Meta.DistinctionBoundary.Quantitative

/-- The licensed repair removes exactly one terminal alternative. -/
theorem minimalFork_support_two_to_one :
    terminalMultiplicity Fork3Step .source = 2 ∧
      terminalMultiplicity Fork3LicensedStep .source = 1 :=
  ⟨fork3_raw_terminalMultiplicity_eq_two,
    fork3_licensed_terminalMultiplicity_eq_one⟩

/-- The corresponding structural Hartley collapse is exactly one bit. -/
theorem minimalFork_one_bit_structural_collapse :
    structuralHartleyCollapse Fork3Step Fork3LicensedStep .source = 1 :=
  fork3_structuralHartleyCollapse_eq_one

/-- one-bit structural-collapse name. -/
theorem fork3_structuralCollapse_eq_one :
    structuralHartleyCollapse Fork3Step Fork3LicensedStep .source = 1 :=
  fork3_structuralHartleyCollapse_eq_one

/-- The raw KO7 terminal-support finset is exactly the image of canonical
`Fork3` support under the proved carrier/relation equivalence. -/
theorem ko7_terminalSupport_transport :
    (terminalSupport Fork3Step Fork3.source).map
        ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.KO7LocalConeBridge.fork3EquivKO7Node.toEmbedding =
      terminalSupport
        ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.LocalRaw
        ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.EqWBreakerNode.source := by
  classical
  ext y
  constructor
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, hxy⟩
    subst y
    exact
      (ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.KO7LocalConeBridge.fork3LocalRawIso.mem_terminalSupport_iff
        (source := Fork3.source) (x := x)).mp hx
  · intro hy
    let x :=
      ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.KO7LocalConeBridge.fork3EquivKO7Node.symm y
    have hxy :
        ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.KO7LocalConeBridge.fork3LocalRawIso.toEquiv x = y := by
      change
        ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.KO7LocalConeBridge.fork3EquivKO7Node x = y
      simp [x]
    have hsource :
        ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.KO7LocalConeBridge.fork3LocalRawIso.toEquiv Fork3.source =
          ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.EqWBreakerNode.source := rfl
    have hy' :
        ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.KO7LocalConeBridge.fork3LocalRawIso.toEquiv x ∈
          terminalSupport
            ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.LocalRaw
            (ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.KO7LocalConeBridge.fork3LocalRawIso.toEquiv Fork3.source) := by
      rw [hxy, hsource]
      exact hy
    have hx : x ∈ terminalSupport Fork3Step Fork3.source :=
      (ObservationBoundary.Meta.DistinctionBoundary.MinimalFork.KO7LocalConeBridge.fork3LocalRawIso.mem_terminalSupport_iff
        (source := Fork3.source) (x := x)).mpr hy'
    exact Finset.mem_map.mpr ⟨x, hx, by simp [x]⟩

/-- Same 2→1 local support profile transported to the existing KO7 local cone. -/
theorem ko7_local_support_two_to_one_by_isomorphism :
    terminalMultiplicity
        ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.LocalRaw
        ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.EqWBreakerNode.source = 2 ∧
      terminalMultiplicity
        ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.LocalLicensed
        ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.EqWBreakerNode.source = 1 :=
  ko7_terminalMultiplicity_two_to_one_by_transport

/-- KO7 and canonical structural collapses agree by transported terminal
multiplicities, not by an unrelated numeral computation. -/
theorem ko7_structuralCollapse_eq_fork3 :
    structuralHartleyCollapse
        ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.LocalRaw
        ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.LocalLicensed
        ObservationBoundary.Meta.DistinctionBoundary.Quantitative.KO7LocalCone.EqWBreakerNode.source =
      structuralHartleyCollapse Fork3Step Fork3LicensedStep Fork3.source := by
  simp only [structuralHartleyCollapse,
    ko7_raw_terminalMultiplicity_transport,
    ko7_licensed_terminalMultiplicity_transport,
    fork3_raw_terminalMultiplicity_eq_two,
    fork3_licensed_terminalMultiplicity_eq_one]

end ObservationBoundary.Meta.DistinctionBoundary.MinimalFork
