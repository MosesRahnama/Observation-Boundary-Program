import ObservationBoundary.Meta.RecordEmissionNecessity

namespace ObservationBoundary.StepDuplicating
namespace StepDuplicatingSchema
namespace RecordTerm

example (n : RecordCounter) :
    emitsNewRecordFrame (primitiveDuplicatorRhs n) := by
  simpa using primitiveDuplicatorRhs_emitsNewRecordFrame n

example (n : RecordCounter) :
    preservesRecursiveGenerator (primitiveDuplicatorRhs n) := by
  simpa using primitiveDuplicatorRhs_preservesRecursiveGenerator n

example (n : RecordCounter) :
    ∃ p q,
      p ≠ q ∧
      p ∈ generatorPositions (primitiveDuplicatorRhs n) ∧
      q ∈ generatorPositions (primitiveDuplicatorRhs n) := by
  simpa using primitiveDuplicatorRhs_witnesses_duplication n

end RecordTerm
end StepDuplicatingSchema
end ObservationBoundary.StepDuplicating

-- Axiom reports of the declarations exercised above
#print axioms ObservationBoundary.StepDuplicating.StepDuplicatingSchema.RecordTerm.primitiveDuplicatorRhs_emitsNewRecordFrame
#print axioms ObservationBoundary.StepDuplicating.StepDuplicatingSchema.RecordTerm.primitiveDuplicatorRhs_preservesRecursiveGenerator
#print axioms ObservationBoundary.StepDuplicating.StepDuplicatingSchema.RecordTerm.primitiveDuplicatorRhs_witnesses_duplication
