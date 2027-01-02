import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsKBO
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsPathOrders
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsInterpretations
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsDependencyPairs
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsUsableFormative
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsSubstrate
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsLabelingBounds
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsSortedConstrained
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsConditionalConstrained
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsTypedCalculi
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsTypingDisciplines
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsGraphCalculi
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsProcessCalculi
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsSemanticFrameworks
import ObservationBoundary.Meta.Methods.OrientationClosure.MethodRowsOtherCalculi
import ObservationBoundary.Meta.RDRSTerminationMethodUniverse

/-!
# Method row-contract closure

Every one of the 76 catalogue rows has data, laws, and a proved row result on the free recursor
(`method_universe_closure`). Thirteen formerly unresolved named-method rows also carry exact
source-level method-identity theorems in `namedMethodIdentity`. The covered list is built from the
certificates and equals `allMethodFamilies` (`coveredRows_eq`); removing one certificate breaks the
equality (`coverage_mutation`). Every row carries its soundness or universal theorem (`methodSound`)
and its mutation control (`methodMutation`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000

namespace ObservationBoundary.Methods.OrientationClosure.MethodUniverseClosure

open ObservationBoundary.RDRSTerminationMethodUniverse

/-- Verdict of a row on the free recursor. -/
inductive MethodVerdict where
  | barrier
  | escape
  | fragmentBarrier
  | fragmentEscape
  deriving DecidableEq, Repr

/-- Native data of each row. -/
def MethodData : RDRSMethodFamily → Type 2
  | .standardKBO => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBOData
  | .kboWithStatus => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatusData
  | .generalizedKBO => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBOData
  | .subtermCoefficientKBO => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBOData
  | .acKBO => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBOData
  | .transfiniteKBO => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBOData
  | .lambdaFreeKBO => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBOData
  | .acRPO => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPOData
  | .rpoModuloPermutation => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutationData
  | .popStarFamily => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamilyData
  | .simpleTerminationOrderType => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderTypeData
  | .cichonSlowGrowing => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowingData
  | .linearPolyQ => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQData
  | .linearPolyR => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyRData
  | .negativeCoefficientPolynomial => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomialData
  | .maxPolynomial => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomialData
  | .nonlinearHigherDegreePolynomial => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomialData
  | .multilinearInterpretation => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretationData
  | .matrixNScalarProjection => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjectionData
  | .matrixQRScalarProjection => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjectionData
  | .arcticScalarProjection => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjectionData
  | .tropicalScalarProjection => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjectionData
  | .triangularMatrix => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrixData
  | .tupleInterpretationStrictS => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictSData
  | .higherOrderTupleInterpretation => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretationData
  | .polynomialKBO => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBOData
  | .strictMonotoneAlgebraArchimedean => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedeanData
  | .extendedMonotoneAlgebra => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebraData
  | .semanticLabeling => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabelingData
  | .predictiveLabeling => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabelingData
  | .rootLabeling => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabelingData
  | .selfLabelingEquational => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquationalData
  | .finiteModelTermination => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTerminationData
  | .categoricalToposTermination => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTerminationData
  | .forwardClosures => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosuresData
  | .matchBounds => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBoundsData
  | .raiseConsistencyMatchBounds => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBoundsData
  | .quasiDecreasingness => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingnessData
  | .dpProcessorClassification => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassificationData
  | .dpSubtermCriterion => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterionData
  | .dpArgumentFiltering => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFilteringData
  | .dpReductionPairProcessor => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessorData
  | .dpNeutralProcessors => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessorsData
  | .dpReductionTriples => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriplesData
  | .usableRulesMinimality => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimalityData
  | .formativeRules => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRulesData
  | .typeIntroduction => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroductionData
  | .manySortedPersistence => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistenceData
  | .orderSortedDP => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDPData
  | .contextSensitiveDP => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDPData
  | .twoDDPForCTRS => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRSData
  | .operationalTerminationCTRS => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRSData
  | .integerTermRewriting => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewritingData
  | .lctrs => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrsData
  | .higherOrderLCTRS => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRSData
  | .horpoAdmittance => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittanceData
  | .cpoAdmittance => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittanceData
  | .generalSchemaAdmittance => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittanceData
  | .sizedTypesAdmittance => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittanceData
  | .coqGuardAdmittance => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittanceData
  | .bellantoniCookSplit => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplitData
  | .linearLogicTypingBarrier => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrierData
  | .ramifiedRecursionTypingBarrier => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrierData
  | .sharingNonConservativity => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativityData
  | .weightedTypeGraphEscape => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscapeData
  | .generalizedWeightedTypeGraphs => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphsData
  | .equationalQuotientNonConservativity => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativityData
  | .cycleRewritingInapplicability => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicabilityData
  | .stringRewritingInapplicability => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicabilityData
  | .leftLinearMatchBounds => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBoundsData
  | .sizeChangeTerminationEscape => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscapeData
  | .infinitaryRewritingTermination => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTerminationData
  | .piCalculusTerminationTranslation => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslationData
  | .lambdaMuSNViaCPS => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPSData
  | .abstractInterpretationAdmittance => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittanceData
  | .quasiInterpretationsSharingAware => ULift.{2} ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAwareData

/-- Laws of each row. -/
def MethodLaws : (f : RDRSMethodFamily) → MethodData f → Prop
  | .standardKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBOLaws M.down
  | .kboWithStatus => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatusLaws M.down
  | .generalizedKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBOLaws M.down
  | .subtermCoefficientKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBOLaws M.down
  | .acKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBOLaws M.down
  | .transfiniteKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBOLaws M.down
  | .lambdaFreeKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBOLaws M.down
  | .acRPO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPOLaws M.down
  | .rpoModuloPermutation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutationLaws M.down
  | .popStarFamily => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamilyLaws M.down
  | .simpleTerminationOrderType => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderTypeLaws M.down
  | .cichonSlowGrowing => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowingLaws M.down
  | .linearPolyQ => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQLaws M.down
  | .linearPolyR => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyRLaws M.down
  | .negativeCoefficientPolynomial => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomialLaws M.down
  | .maxPolynomial => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomialLaws M.down
  | .nonlinearHigherDegreePolynomial => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomialLaws M.down
  | .multilinearInterpretation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretationLaws M.down
  | .matrixNScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjectionLaws M.down
  | .matrixQRScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjectionLaws M.down
  | .arcticScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjectionLaws M.down
  | .tropicalScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjectionLaws M.down
  | .triangularMatrix => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrixLaws M.down
  | .tupleInterpretationStrictS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictSLaws M.down
  | .higherOrderTupleInterpretation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretationLaws M.down
  | .polynomialKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBOLaws M.down
  | .strictMonotoneAlgebraArchimedean => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedeanLaws M.down
  | .extendedMonotoneAlgebra => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebraLaws M.down
  | .semanticLabeling => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabelingLaws M.down
  | .predictiveLabeling => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabelingLaws M.down
  | .rootLabeling => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabelingLaws M.down
  | .selfLabelingEquational => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquationalLaws M.down
  | .finiteModelTermination => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTerminationLaws M.down
  | .categoricalToposTermination => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTerminationLaws M.down
  | .forwardClosures => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosuresLaws M.down
  | .matchBounds => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBoundsLaws M.down
  | .raiseConsistencyMatchBounds => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBoundsLaws M.down
  | .quasiDecreasingness => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingnessLaws M.down
  | .dpProcessorClassification => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassificationLaws M.down
  | .dpSubtermCriterion => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterionLaws M.down
  | .dpArgumentFiltering => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFilteringLaws M.down
  | .dpReductionPairProcessor => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessorLaws M.down
  | .dpNeutralProcessors => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessorsLaws M.down
  | .dpReductionTriples => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriplesLaws M.down
  | .usableRulesMinimality => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimalityLaws M.down
  | .formativeRules => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRulesLaws M.down
  | .typeIntroduction => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroductionLaws M.down
  | .manySortedPersistence => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistenceLaws M.down
  | .orderSortedDP => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDPLaws M.down
  | .contextSensitiveDP => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDPLaws M.down
  | .twoDDPForCTRS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRSLaws M.down
  | .operationalTerminationCTRS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRSLaws M.down
  | .integerTermRewriting => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewritingLaws M.down
  | .lctrs => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrsLaws M.down
  | .higherOrderLCTRS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRSLaws M.down
  | .horpoAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittanceLaws M.down
  | .cpoAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittanceLaws M.down
  | .generalSchemaAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittanceLaws M.down
  | .sizedTypesAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittanceLaws M.down
  | .coqGuardAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittanceLaws M.down
  | .bellantoniCookSplit => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplitLaws M.down
  | .linearLogicTypingBarrier => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrierLaws M.down
  | .ramifiedRecursionTypingBarrier => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrierLaws M.down
  | .sharingNonConservativity => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativityLaws M.down
  | .weightedTypeGraphEscape => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscapeLaws M.down
  | .generalizedWeightedTypeGraphs => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphsLaws M.down
  | .equationalQuotientNonConservativity => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativityLaws M.down
  | .cycleRewritingInapplicability => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicabilityLaws M.down
  | .stringRewritingInapplicability => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicabilityLaws M.down
  | .leftLinearMatchBounds => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBoundsLaws M.down
  | .sizeChangeTerminationEscape => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscapeLaws M.down
  | .infinitaryRewritingTermination => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTerminationLaws M.down
  | .piCalculusTerminationTranslation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslationLaws M.down
  | .lambdaMuSNViaCPS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPSLaws M.down
  | .abstractInterpretationAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittanceLaws M.down
  | .quasiInterpretationsSharingAware => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAwareLaws M.down

/-- Acceptance of the free duplicating rule by each row. -/
def MethodAccepts : (f : RDRSMethodFamily) → MethodData f → Prop
  | .standardKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBOAccepts M.down
  | .kboWithStatus => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatusAccepts M.down
  | .generalizedKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBOAccepts M.down
  | .subtermCoefficientKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBOAccepts M.down
  | .acKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBOAccepts M.down
  | .transfiniteKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBOAccepts M.down
  | .lambdaFreeKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBOAccepts M.down
  | .acRPO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPOAccepts M.down
  | .rpoModuloPermutation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutationAccepts M.down
  | .popStarFamily => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamilyAccepts M.down
  | .simpleTerminationOrderType => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderTypeAccepts M.down
  | .cichonSlowGrowing => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowingAccepts M.down
  | .linearPolyQ => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQAccepts M.down
  | .linearPolyR => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyRAccepts M.down
  | .negativeCoefficientPolynomial => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomialAccepts M.down
  | .maxPolynomial => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomialAccepts M.down
  | .nonlinearHigherDegreePolynomial => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomialAccepts M.down
  | .multilinearInterpretation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretationAccepts M.down
  | .matrixNScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjectionAccepts M.down
  | .matrixQRScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjectionAccepts M.down
  | .arcticScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjectionAccepts M.down
  | .tropicalScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjectionAccepts M.down
  | .triangularMatrix => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrixAccepts M.down
  | .tupleInterpretationStrictS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictSAccepts M.down
  | .higherOrderTupleInterpretation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretationAccepts M.down
  | .polynomialKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBOAccepts M.down
  | .strictMonotoneAlgebraArchimedean => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedeanAccepts M.down
  | .extendedMonotoneAlgebra => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebraAccepts M.down
  | .semanticLabeling => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabelingAccepts M.down
  | .predictiveLabeling => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabelingAccepts M.down
  | .rootLabeling => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabelingAccepts M.down
  | .selfLabelingEquational => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquationalAccepts M.down
  | .finiteModelTermination => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTerminationAccepts M.down
  | .categoricalToposTermination => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTerminationAccepts M.down
  | .forwardClosures => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosuresAccepts M.down
  | .matchBounds => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBoundsAccepts M.down
  | .raiseConsistencyMatchBounds => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBoundsAccepts M.down
  | .quasiDecreasingness => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingnessAccepts M.down
  | .dpProcessorClassification => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassificationAccepts M.down
  | .dpSubtermCriterion => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterionAccepts M.down
  | .dpArgumentFiltering => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFilteringAccepts M.down
  | .dpReductionPairProcessor => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessorAccepts M.down
  | .dpNeutralProcessors => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessorsAccepts M.down
  | .dpReductionTriples => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriplesAccepts M.down
  | .usableRulesMinimality => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimalityAccepts M.down
  | .formativeRules => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRulesAccepts M.down
  | .typeIntroduction => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroductionAccepts M.down
  | .manySortedPersistence => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistenceAccepts M.down
  | .orderSortedDP => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDPAccepts M.down
  | .contextSensitiveDP => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDPAccepts M.down
  | .twoDDPForCTRS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRSAccepts M.down
  | .operationalTerminationCTRS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRSAccepts M.down
  | .integerTermRewriting => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewritingAccepts M.down
  | .lctrs => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrsAccepts M.down
  | .higherOrderLCTRS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRSAccepts M.down
  | .horpoAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittanceAccepts M.down
  | .cpoAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittanceAccepts M.down
  | .generalSchemaAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittanceAccepts M.down
  | .sizedTypesAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittanceAccepts M.down
  | .coqGuardAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittanceAccepts M.down
  | .bellantoniCookSplit => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplitAccepts M.down
  | .linearLogicTypingBarrier => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrierAccepts M.down
  | .ramifiedRecursionTypingBarrier => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrierAccepts M.down
  | .sharingNonConservativity => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativityAccepts M.down
  | .weightedTypeGraphEscape => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscapeAccepts M.down
  | .generalizedWeightedTypeGraphs => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphsAccepts M.down
  | .equationalQuotientNonConservativity => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativityAccepts M.down
  | .cycleRewritingInapplicability => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicabilityAccepts M.down
  | .stringRewritingInapplicability => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicabilityAccepts M.down
  | .leftLinearMatchBounds => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBoundsAccepts M.down
  | .sizeChangeTerminationEscape => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscapeAccepts M.down
  | .infinitaryRewritingTermination => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTerminationAccepts M.down
  | .piCalculusTerminationTranslation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslationAccepts M.down
  | .lambdaMuSNViaCPS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPSAccepts M.down
  | .abstractInterpretationAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittanceAccepts M.down
  | .quasiInterpretationsSharingAware => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAwareAccepts M.down

/-- Result of each row on the free recursor. -/
def MethodResult : (f : RDRSMethodFamily) → MethodData f → Prop
  | .standardKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBOResult M.down
  | .kboWithStatus => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatusResult M.down
  | .generalizedKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBOResult M.down
  | .subtermCoefficientKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBOResult M.down
  | .acKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBOResult M.down
  | .transfiniteKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBOResult M.down
  | .lambdaFreeKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBOResult M.down
  | .acRPO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPOResult M.down
  | .rpoModuloPermutation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutationResult M.down
  | .popStarFamily => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamilyResult M.down
  | .simpleTerminationOrderType => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderTypeResult M.down
  | .cichonSlowGrowing => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowingResult M.down
  | .linearPolyQ => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQResult M.down
  | .linearPolyR => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyRResult M.down
  | .negativeCoefficientPolynomial => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomialResult M.down
  | .maxPolynomial => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomialResult M.down
  | .nonlinearHigherDegreePolynomial => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomialResult M.down
  | .multilinearInterpretation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretationResult M.down
  | .matrixNScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjectionResult M.down
  | .matrixQRScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjectionResult M.down
  | .arcticScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjectionResult M.down
  | .tropicalScalarProjection => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjectionResult M.down
  | .triangularMatrix => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrixResult M.down
  | .tupleInterpretationStrictS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictSResult M.down
  | .higherOrderTupleInterpretation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretationResult M.down
  | .polynomialKBO => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBOResult M.down
  | .strictMonotoneAlgebraArchimedean => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedeanResult M.down
  | .extendedMonotoneAlgebra => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebraResult M.down
  | .semanticLabeling => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabelingResult M.down
  | .predictiveLabeling => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabelingResult M.down
  | .rootLabeling => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabelingResult M.down
  | .selfLabelingEquational => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquationalResult M.down
  | .finiteModelTermination => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTerminationResult M.down
  | .categoricalToposTermination => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTerminationResult M.down
  | .forwardClosures => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosuresResult M.down
  | .matchBounds => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBoundsResult M.down
  | .raiseConsistencyMatchBounds => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBoundsResult M.down
  | .quasiDecreasingness => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingnessResult M.down
  | .dpProcessorClassification => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassificationResult M.down
  | .dpSubtermCriterion => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterionResult M.down
  | .dpArgumentFiltering => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFilteringResult M.down
  | .dpReductionPairProcessor => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessorResult M.down
  | .dpNeutralProcessors => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessorsResult M.down
  | .dpReductionTriples => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriplesResult M.down
  | .usableRulesMinimality => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimalityResult M.down
  | .formativeRules => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRulesResult M.down
  | .typeIntroduction => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroductionResult M.down
  | .manySortedPersistence => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistenceResult M.down
  | .orderSortedDP => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDPResult M.down
  | .contextSensitiveDP => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDPResult M.down
  | .twoDDPForCTRS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRSResult M.down
  | .operationalTerminationCTRS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRSResult M.down
  | .integerTermRewriting => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewritingResult M.down
  | .lctrs => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrsResult M.down
  | .higherOrderLCTRS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRSResult M.down
  | .horpoAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittanceResult M.down
  | .cpoAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittanceResult M.down
  | .generalSchemaAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittanceResult M.down
  | .sizedTypesAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittanceResult M.down
  | .coqGuardAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittanceResult M.down
  | .bellantoniCookSplit => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplitResult M.down
  | .linearLogicTypingBarrier => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrierResult M.down
  | .ramifiedRecursionTypingBarrier => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrierResult M.down
  | .sharingNonConservativity => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativityResult M.down
  | .weightedTypeGraphEscape => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscapeResult M.down
  | .generalizedWeightedTypeGraphs => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphsResult M.down
  | .equationalQuotientNonConservativity => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativityResult M.down
  | .cycleRewritingInapplicability => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicabilityResult M.down
  | .stringRewritingInapplicability => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicabilityResult M.down
  | .leftLinearMatchBounds => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBoundsResult M.down
  | .sizeChangeTerminationEscape => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscapeResult M.down
  | .infinitaryRewritingTermination => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTerminationResult M.down
  | .piCalculusTerminationTranslation => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslationResult M.down
  | .lambdaMuSNViaCPS => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPSResult M.down
  | .abstractInterpretationAdmittance => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittanceResult M.down
  | .quasiInterpretationsSharingAware => fun M => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAwareResult M.down

/-- Verdict of each row. -/
def methodVerdict : RDRSMethodFamily → MethodVerdict
  | .standardKBO => .barrier
  | .kboWithStatus => .barrier
  | .generalizedKBO => .escape
  | .subtermCoefficientKBO => .barrier
  | .acKBO => .barrier
  | .transfiniteKBO => .barrier
  | .lambdaFreeKBO => .barrier
  | .acRPO => .escape
  | .rpoModuloPermutation => .escape
  | .popStarFamily => .escape
  | .simpleTerminationOrderType => .escape
  | .cichonSlowGrowing => .escape
  | .linearPolyQ => .barrier
  | .linearPolyR => .barrier
  | .negativeCoefficientPolynomial => .escape
  | .maxPolynomial => .escape
  | .nonlinearHigherDegreePolynomial => .escape
  | .multilinearInterpretation => .escape
  | .matrixNScalarProjection => .barrier
  | .matrixQRScalarProjection => .barrier
  | .arcticScalarProjection => .barrier
  | .tropicalScalarProjection => .barrier
  | .triangularMatrix => .barrier
  | .tupleInterpretationStrictS => .escape
  | .higherOrderTupleInterpretation => .escape
  | .polynomialKBO => .escape
  | .strictMonotoneAlgebraArchimedean => .escape
  | .extendedMonotoneAlgebra => .escape
  | .semanticLabeling => .escape
  | .predictiveLabeling => .escape
  | .rootLabeling => .escape
  | .selfLabelingEquational => .escape
  | .finiteModelTermination => .barrier
  | .categoricalToposTermination => .escape
  | .forwardClosures => .barrier
  | .matchBounds => .barrier
  | .raiseConsistencyMatchBounds => .escape
  | .quasiDecreasingness => .escape
  | .dpProcessorClassification => .escape
  | .dpSubtermCriterion => .escape
  | .dpArgumentFiltering => .escape
  | .dpReductionPairProcessor => .escape
  | .dpNeutralProcessors => .escape
  | .dpReductionTriples => .escape
  | .usableRulesMinimality => .fragmentEscape
  | .formativeRules => .escape
  | .typeIntroduction => .barrier
  | .manySortedPersistence => .escape
  | .orderSortedDP => .escape
  | .contextSensitiveDP => .escape
  | .twoDDPForCTRS => .escape
  | .operationalTerminationCTRS => .escape
  | .integerTermRewriting => .escape
  | .lctrs => .escape
  | .higherOrderLCTRS => .escape
  | .horpoAdmittance => .fragmentEscape
  | .cpoAdmittance => .fragmentEscape
  | .generalSchemaAdmittance => .fragmentEscape
  | .sizedTypesAdmittance => .fragmentEscape
  | .coqGuardAdmittance => .fragmentEscape
  | .bellantoniCookSplit => .fragmentEscape
  | .linearLogicTypingBarrier => .fragmentBarrier
  | .ramifiedRecursionTypingBarrier => .fragmentEscape
  | .sharingNonConservativity => .escape
  | .weightedTypeGraphEscape => .escape
  | .generalizedWeightedTypeGraphs => .escape
  | .equationalQuotientNonConservativity => .escape
  | .cycleRewritingInapplicability => .barrier
  | .stringRewritingInapplicability => .barrier
  | .leftLinearMatchBounds => .barrier
  | .sizeChangeTerminationEscape => .escape
  | .infinitaryRewritingTermination => .fragmentEscape
  | .piCalculusTerminationTranslation => .escape
  | .lambdaMuSNViaCPS => .escape
  | .abstractInterpretationAdmittance => .escape
  | .quasiInterpretationsSharingAware => .escape

/-- Witness data of each row. -/
noncomputable def methodWitness : (f : RDRSMethodFamily) → MethodData f
  | .standardKBO => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBOWitness
  | .kboWithStatus => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatusWitness
  | .generalizedKBO => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBOWitness
  | .subtermCoefficientKBO => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBOWitness
  | .acKBO => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBOWitness
  | .transfiniteKBO => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBOWitness
  | .lambdaFreeKBO => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBOWitness
  | .acRPO => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPOWitness
  | .rpoModuloPermutation => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutationWitness
  | .popStarFamily => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamilyWitness
  | .simpleTerminationOrderType => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderTypeWitness
  | .cichonSlowGrowing => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowingWitness
  | .linearPolyQ => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQWitness
  | .linearPolyR => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyRWitness
  | .negativeCoefficientPolynomial => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomialWitness
  | .maxPolynomial => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomialWitness
  | .nonlinearHigherDegreePolynomial => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomialWitness
  | .multilinearInterpretation => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretationWitness
  | .matrixNScalarProjection => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjectionWitness
  | .matrixQRScalarProjection => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjectionWitness
  | .arcticScalarProjection => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjectionWitness
  | .tropicalScalarProjection => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjectionWitness
  | .triangularMatrix => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrixWitness
  | .tupleInterpretationStrictS => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictSWitness
  | .higherOrderTupleInterpretation => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretationWitness
  | .polynomialKBO => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBOWitness
  | .strictMonotoneAlgebraArchimedean => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedeanWitness
  | .extendedMonotoneAlgebra => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebraWitness
  | .semanticLabeling => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabelingWitness
  | .predictiveLabeling => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabelingWitness
  | .rootLabeling => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabelingWitness
  | .selfLabelingEquational => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquationalWitness
  | .finiteModelTermination => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTerminationWitness
  | .categoricalToposTermination => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTerminationWitness
  | .forwardClosures => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosuresWitness
  | .matchBounds => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBoundsWitness
  | .raiseConsistencyMatchBounds => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBoundsWitness
  | .quasiDecreasingness => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingnessWitness
  | .dpProcessorClassification => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassificationWitness
  | .dpSubtermCriterion => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterionWitness
  | .dpArgumentFiltering => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFilteringWitness
  | .dpReductionPairProcessor => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessorWitness
  | .dpNeutralProcessors => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessorsWitness
  | .dpReductionTriples => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriplesWitness
  | .usableRulesMinimality => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimalityWitness
  | .formativeRules => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRulesWitness
  | .typeIntroduction => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroductionWitness
  | .manySortedPersistence => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistenceWitness
  | .orderSortedDP => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDPWitness
  | .contextSensitiveDP => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDPWitness
  | .twoDDPForCTRS => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRSWitness
  | .operationalTerminationCTRS => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRSWitness
  | .integerTermRewriting => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewritingWitness
  | .lctrs => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrsWitness
  | .higherOrderLCTRS => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRSWitness
  | .horpoAdmittance => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittanceWitness
  | .cpoAdmittance => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittanceWitness
  | .generalSchemaAdmittance => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittanceWitness
  | .sizedTypesAdmittance => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittanceWitness
  | .coqGuardAdmittance => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittanceWitness
  | .bellantoniCookSplit => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplitWitness
  | .linearLogicTypingBarrier => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrierWitness
  | .ramifiedRecursionTypingBarrier => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrierWitness
  | .sharingNonConservativity => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativityWitness
  | .weightedTypeGraphEscape => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscapeWitness
  | .generalizedWeightedTypeGraphs => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphsWitness
  | .equationalQuotientNonConservativity => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativityWitness
  | .cycleRewritingInapplicability => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicabilityWitness
  | .stringRewritingInapplicability => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicabilityWitness
  | .leftLinearMatchBounds => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBoundsWitness
  | .sizeChangeTerminationEscape => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscapeWitness
  | .infinitaryRewritingTermination => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTerminationWitness
  | .piCalculusTerminationTranslation => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslationWitness
  | .lambdaMuSNViaCPS => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPSWitness
  | .abstractInterpretationAdmittance => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittanceWitness
  | .quasiInterpretationsSharingAware => ULift.up ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAwareWitness

theorem methodWitness_laws : ∀ f, MethodLaws f (methodWitness f)
  | .standardKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBOWitness_laws
  | .kboWithStatus => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatusWitness_laws
  | .generalizedKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBOWitness_laws
  | .subtermCoefficientKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBOWitness_laws
  | .acKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBOWitness_laws
  | .transfiniteKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBOWitness_laws
  | .lambdaFreeKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBOWitness_laws
  | .acRPO => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPOWitness_laws
  | .rpoModuloPermutation => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutationWitness_laws
  | .popStarFamily => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamilyWitness_laws
  | .simpleTerminationOrderType => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderTypeWitness_laws
  | .cichonSlowGrowing => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowingWitness_laws
  | .linearPolyQ => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQWitness_laws
  | .linearPolyR => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyRWitness_laws
  | .negativeCoefficientPolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomialWitness_laws
  | .maxPolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomialWitness_laws
  | .nonlinearHigherDegreePolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomialWitness_laws
  | .multilinearInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretationWitness_laws
  | .matrixNScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjectionWitness_laws
  | .matrixQRScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjectionWitness_laws
  | .arcticScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjectionWitness_laws
  | .tropicalScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjectionWitness_laws
  | .triangularMatrix => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrixWitness_laws
  | .tupleInterpretationStrictS => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictSWitness_laws
  | .higherOrderTupleInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretationWitness_laws
  | .polynomialKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBOWitness_laws
  | .strictMonotoneAlgebraArchimedean => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedeanWitness_laws
  | .extendedMonotoneAlgebra => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebraWitness_laws
  | .semanticLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabelingWitness_laws
  | .predictiveLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabelingWitness_laws
  | .rootLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabelingWitness_laws
  | .selfLabelingEquational => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquationalWitness_laws
  | .finiteModelTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTerminationWitness_laws
  | .categoricalToposTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTerminationWitness_laws
  | .forwardClosures => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosuresWitness_laws
  | .matchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBoundsWitness_laws
  | .raiseConsistencyMatchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBoundsWitness_laws
  | .quasiDecreasingness => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingnessWitness_laws
  | .dpProcessorClassification => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassificationWitness_laws
  | .dpSubtermCriterion => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterionWitness_laws
  | .dpArgumentFiltering => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFilteringWitness_laws
  | .dpReductionPairProcessor => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessorWitness_laws
  | .dpNeutralProcessors => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessorsWitness_laws
  | .dpReductionTriples => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriplesWitness_laws
  | .usableRulesMinimality => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimalityWitness_laws
  | .formativeRules => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRulesWitness_laws
  | .typeIntroduction => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroductionWitness_laws
  | .manySortedPersistence => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistenceWitness_laws
  | .orderSortedDP => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDPWitness_laws
  | .contextSensitiveDP => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDPWitness_laws
  | .twoDDPForCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRSWitness_laws
  | .operationalTerminationCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRSWitness_laws
  | .integerTermRewriting => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewritingWitness_laws
  | .lctrs => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrsWitness_laws
  | .higherOrderLCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRSWitness_laws
  | .horpoAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittanceWitness_laws
  | .cpoAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittanceWitness_laws
  | .generalSchemaAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittanceWitness_laws
  | .sizedTypesAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittanceWitness_laws
  | .coqGuardAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittanceWitness_laws
  | .bellantoniCookSplit => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplitWitness_laws
  | .linearLogicTypingBarrier => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrierWitness_laws
  | .ramifiedRecursionTypingBarrier => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrierWitness_laws
  | .sharingNonConservativity => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativityWitness_laws
  | .weightedTypeGraphEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscapeWitness_laws
  | .generalizedWeightedTypeGraphs => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphsWitness_laws
  | .equationalQuotientNonConservativity => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativityWitness_laws
  | .cycleRewritingInapplicability => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicabilityWitness_laws
  | .stringRewritingInapplicability => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicabilityWitness_laws
  | .leftLinearMatchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBoundsWitness_laws
  | .sizeChangeTerminationEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscapeWitness_laws
  | .infinitaryRewritingTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTerminationWitness_laws
  | .piCalculusTerminationTranslation => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslationWitness_laws
  | .lambdaMuSNViaCPS => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPSWitness_laws
  | .abstractInterpretationAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittanceWitness_laws
  | .quasiInterpretationsSharingAware => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAwareWitness_laws

theorem methodWitness_result : ∀ f, MethodResult f (methodWitness f)
  | .standardKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBOWitness_result
  | .kboWithStatus => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatusWitness_result
  | .generalizedKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBOWitness_result
  | .subtermCoefficientKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBOWitness_result
  | .acKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBOWitness_result
  | .transfiniteKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBOWitness_result
  | .lambdaFreeKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBOWitness_result
  | .acRPO => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPOWitness_result
  | .rpoModuloPermutation => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutationWitness_result
  | .popStarFamily => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamilyWitness_result
  | .simpleTerminationOrderType => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderTypeWitness_result
  | .cichonSlowGrowing => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowingWitness_result
  | .linearPolyQ => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQWitness_result
  | .linearPolyR => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyRWitness_result
  | .negativeCoefficientPolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomialWitness_result
  | .maxPolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomialWitness_result
  | .nonlinearHigherDegreePolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomialWitness_result
  | .multilinearInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretationWitness_result
  | .matrixNScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjectionWitness_result
  | .matrixQRScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjectionWitness_result
  | .arcticScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjectionWitness_result
  | .tropicalScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjectionWitness_result
  | .triangularMatrix => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrixWitness_result
  | .tupleInterpretationStrictS => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictSWitness_result
  | .higherOrderTupleInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretationWitness_result
  | .polynomialKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBOWitness_result
  | .strictMonotoneAlgebraArchimedean => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedeanWitness_result
  | .extendedMonotoneAlgebra => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebraWitness_result
  | .semanticLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabelingWitness_result
  | .predictiveLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabelingWitness_result
  | .rootLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabelingWitness_result
  | .selfLabelingEquational => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquationalWitness_result
  | .finiteModelTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTerminationWitness_result
  | .categoricalToposTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTerminationWitness_result
  | .forwardClosures => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosuresWitness_result
  | .matchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBoundsWitness_result
  | .raiseConsistencyMatchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBoundsWitness_result
  | .quasiDecreasingness => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingnessWitness_result
  | .dpProcessorClassification => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassificationWitness_result
  | .dpSubtermCriterion => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterionWitness_result
  | .dpArgumentFiltering => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFilteringWitness_result
  | .dpReductionPairProcessor => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessorWitness_result
  | .dpNeutralProcessors => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessorsWitness_result
  | .dpReductionTriples => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriplesWitness_result
  | .usableRulesMinimality => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimalityWitness_result
  | .formativeRules => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRulesWitness_result
  | .typeIntroduction => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroductionWitness_result
  | .manySortedPersistence => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistenceWitness_result
  | .orderSortedDP => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDPWitness_result
  | .contextSensitiveDP => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDPWitness_result
  | .twoDDPForCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRSWitness_result
  | .operationalTerminationCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRSWitness_result
  | .integerTermRewriting => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewritingWitness_result
  | .lctrs => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrsWitness_result
  | .higherOrderLCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRSWitness_result
  | .horpoAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittanceWitness_result
  | .cpoAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittanceWitness_result
  | .generalSchemaAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittanceWitness_result
  | .sizedTypesAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittanceWitness_result
  | .coqGuardAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittanceWitness_result
  | .bellantoniCookSplit => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplitWitness_result
  | .linearLogicTypingBarrier => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrierWitness_result
  | .ramifiedRecursionTypingBarrier => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrierWitness_result
  | .sharingNonConservativity => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativityWitness_result
  | .weightedTypeGraphEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscapeWitness_result
  | .generalizedWeightedTypeGraphs => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphsWitness_result
  | .equationalQuotientNonConservativity => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativityWitness_result
  | .cycleRewritingInapplicability => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicabilityWitness_result
  | .stringRewritingInapplicability => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicabilityWitness_result
  | .leftLinearMatchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBoundsWitness_result
  | .sizeChangeTerminationEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscapeWitness_result
  | .infinitaryRewritingTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTerminationWitness_result
  | .piCalculusTerminationTranslation => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslationWitness_result
  | .lambdaMuSNViaCPS => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPSWitness_result
  | .abstractInterpretationAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittanceWitness_result
  | .quasiInterpretationsSharingAware => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAwareWitness_result

/-- The universal or soundness theorem of each row, as stated in its module. -/
def MethodSound : RDRSMethodFamily → Prop
  | .standardKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBO_universal
  | .kboWithStatus => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatus_universal
  | .generalizedKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBO_sound
  | .subtermCoefficientKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBO_universal
  | .acKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBO_universal
  | .transfiniteKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBO_universal
  | .lambdaFreeKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBO_universal
  | .acRPO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPO_sound
  | .rpoModuloPermutation => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutation_sound
  | .popStarFamily => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamily_sound
  | .simpleTerminationOrderType => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderType_sound
  | .cichonSlowGrowing => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowing_sound
  | .linearPolyQ => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQ_universal
  | .linearPolyR => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyR_universal
  | .negativeCoefficientPolynomial => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomial_sound
  | .maxPolynomial => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomial_sound
  | .nonlinearHigherDegreePolynomial => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomial_sound
  | .multilinearInterpretation => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretation_sound
  | .matrixNScalarProjection => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjection_universal
  | .matrixQRScalarProjection => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjection_universal
  | .arcticScalarProjection => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjection_universal
  | .tropicalScalarProjection => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjection_universal
  | .triangularMatrix => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrix_universal
  | .tupleInterpretationStrictS => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictS_sound
  | .higherOrderTupleInterpretation => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretation_sound
  | .polynomialKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBO_sound
  | .strictMonotoneAlgebraArchimedean => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedean_sound
  | .extendedMonotoneAlgebra => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebra_sound
  | .semanticLabeling => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabeling_sound
  | .predictiveLabeling => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabeling_sound
  | .rootLabeling => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabeling_sound
  | .selfLabelingEquational => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquational_sound
  | .finiteModelTermination => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTermination_universal
  | .categoricalToposTermination => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTermination_sound
  | .forwardClosures => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosures_universal
  | .matchBounds => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBounds_universal
  | .raiseConsistencyMatchBounds => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBounds_sound
  | .quasiDecreasingness => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingness_sound
  | .dpProcessorClassification => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassification_sound
  | .dpSubtermCriterion => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterion_sound
  | .dpArgumentFiltering => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFiltering_sound
  | .dpReductionPairProcessor => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessor_sound
  | .dpNeutralProcessors => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessors_sound
  | .dpReductionTriples => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriples_sound
  | .usableRulesMinimality => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimality_sound
  | .formativeRules => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRules_sound
  | .typeIntroduction => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroduction_universal
  | .manySortedPersistence => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistence_sound
  | .orderSortedDP => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDP_sound
  | .contextSensitiveDP => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDP_sound
  | .twoDDPForCTRS => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRS_sound
  | .operationalTerminationCTRS => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRS_sound
  | .integerTermRewriting => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewriting_sound
  | .lctrs => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrs_sound
  | .higherOrderLCTRS => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRS_sound
  | .horpoAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittance_sound
  | .cpoAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittance_sound
  | .generalSchemaAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittance_sound
  | .sizedTypesAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittance_sound
  | .coqGuardAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittance_sound
  | .bellantoniCookSplit => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplit_sound
  | .linearLogicTypingBarrier => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrier_universal
  | .ramifiedRecursionTypingBarrier => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrier_sound
  | .sharingNonConservativity => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativity_universal
  | .weightedTypeGraphEscape => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscape_sound
  | .generalizedWeightedTypeGraphs => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphs_sound
  | .equationalQuotientNonConservativity => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativity_sound
  | .cycleRewritingInapplicability => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicability_universal
  | .stringRewritingInapplicability => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicability_universal
  | .leftLinearMatchBounds => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBounds_universal
  | .sizeChangeTerminationEscape => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscape_sound
  | .infinitaryRewritingTermination => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTermination_sound
  | .piCalculusTerminationTranslation => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslation_sound
  | .lambdaMuSNViaCPS => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPS_sound
  | .abstractInterpretationAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittance_sound
  | .quasiInterpretationsSharingAware => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAware_sound

theorem methodSound : ∀ f, MethodSound f
  | .standardKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBO_universal
  | .kboWithStatus => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatus_universal
  | .generalizedKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBO_sound
  | .subtermCoefficientKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBO_universal
  | .acKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBO_universal
  | .transfiniteKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBO_universal
  | .lambdaFreeKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBO_universal
  | .acRPO => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPO_sound
  | .rpoModuloPermutation => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutation_sound
  | .popStarFamily => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamily_sound
  | .simpleTerminationOrderType => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderType_sound
  | .cichonSlowGrowing => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowing_sound
  | .linearPolyQ => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQ_universal
  | .linearPolyR => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyR_universal
  | .negativeCoefficientPolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomial_sound
  | .maxPolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomial_sound
  | .nonlinearHigherDegreePolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomial_sound
  | .multilinearInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretation_sound
  | .matrixNScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjection_universal
  | .matrixQRScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjection_universal
  | .arcticScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjection_universal
  | .tropicalScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjection_universal
  | .triangularMatrix => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrix_universal
  | .tupleInterpretationStrictS => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictS_sound
  | .higherOrderTupleInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretation_sound
  | .polynomialKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBO_sound
  | .strictMonotoneAlgebraArchimedean => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedean_sound
  | .extendedMonotoneAlgebra => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebra_sound
  | .semanticLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabeling_sound
  | .predictiveLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabeling_sound
  | .rootLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabeling_sound
  | .selfLabelingEquational => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquational_sound
  | .finiteModelTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTermination_universal
  | .categoricalToposTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTermination_sound
  | .forwardClosures => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosures_universal
  | .matchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBounds_universal
  | .raiseConsistencyMatchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBounds_sound
  | .quasiDecreasingness => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingness_sound
  | .dpProcessorClassification => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassification_sound
  | .dpSubtermCriterion => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterion_sound
  | .dpArgumentFiltering => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFiltering_sound
  | .dpReductionPairProcessor => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessor_sound
  | .dpNeutralProcessors => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessors_sound
  | .dpReductionTriples => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriples_sound
  | .usableRulesMinimality => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimality_sound
  | .formativeRules => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRules_sound
  | .typeIntroduction => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroduction_universal
  | .manySortedPersistence => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistence_sound
  | .orderSortedDP => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDP_sound
  | .contextSensitiveDP => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDP_sound
  | .twoDDPForCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRS_sound
  | .operationalTerminationCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRS_sound
  | .integerTermRewriting => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewriting_sound
  | .lctrs => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrs_sound
  | .higherOrderLCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRS_sound
  | .horpoAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittance_sound
  | .cpoAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittance_sound
  | .generalSchemaAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittance_sound
  | .sizedTypesAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittance_sound
  | .coqGuardAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittance_sound
  | .bellantoniCookSplit => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplit_sound
  | .linearLogicTypingBarrier => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrier_universal
  | .ramifiedRecursionTypingBarrier => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrier_sound
  | .sharingNonConservativity => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativity_universal
  | .weightedTypeGraphEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscape_sound
  | .generalizedWeightedTypeGraphs => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphs_sound
  | .equationalQuotientNonConservativity => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativity_sound
  | .cycleRewritingInapplicability => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicability_universal
  | .stringRewritingInapplicability => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicability_universal
  | .leftLinearMatchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBounds_universal
  | .sizeChangeTerminationEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscape_sound
  | .infinitaryRewritingTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTermination_sound
  | .piCalculusTerminationTranslation => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslation_sound
  | .lambdaMuSNViaCPS => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPS_sound
  | .abstractInterpretationAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittance_sound
  | .quasiInterpretationsSharingAware => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAware_sound

/-- The defining-feature theorem of each row; the transfinite KBO feature is stated with
`Ordinal.{0}` and `NatOrdinal.{0}`. -/
def MethodFeature : RDRSMethodFamily → Prop
  | .standardKBO => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBOWitness_feature
  | .kboWithStatus => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatusWitness_feature
  | .generalizedKBO => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBOWitness_feature
  | .subtermCoefficientKBO => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBOWitness_feature
  | .acKBO => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBOWitness_feature
  | .transfiniteKBO => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBOWitness_feature.{0, 0}
  | .lambdaFreeKBO => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBOWitness_feature
  | .acRPO => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPOWitness_feature
  | .rpoModuloPermutation => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutationWitness_feature
  | .popStarFamily => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamilyWitness_feature
  | .simpleTerminationOrderType => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderTypeWitness_feature
  | .cichonSlowGrowing => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowingWitness_feature
  | .linearPolyQ => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQWitness_feature
  | .linearPolyR => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyRWitness_feature
  | .negativeCoefficientPolynomial => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomialWitness_feature
  | .maxPolynomial => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomialWitness_feature
  | .nonlinearHigherDegreePolynomial => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomialWitness_feature
  | .multilinearInterpretation => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretationWitness_feature
  | .matrixNScalarProjection => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjectionWitness_feature
  | .matrixQRScalarProjection => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjectionWitness_feature
  | .arcticScalarProjection => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjectionWitness_feature
  | .tropicalScalarProjection => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjectionWitness_feature
  | .triangularMatrix => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrixWitness_feature
  | .tupleInterpretationStrictS => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictSWitness_feature
  | .higherOrderTupleInterpretation => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretationWitness_feature
  | .polynomialKBO => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBOWitness_feature
  | .strictMonotoneAlgebraArchimedean => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedeanWitness_feature
  | .extendedMonotoneAlgebra => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebraWitness_feature
  | .semanticLabeling => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabelingWitness_feature
  | .predictiveLabeling => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabelingWitness_feature
  | .rootLabeling => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabelingWitness_feature
  | .selfLabelingEquational => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquationalWitness_feature
  | .finiteModelTermination => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTerminationWitness_feature
  | .categoricalToposTermination => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTerminationWitness_feature
  | .forwardClosures => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosuresWitness_feature
  | .matchBounds => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBoundsWitness_feature
  | .raiseConsistencyMatchBounds => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBoundsWitness_feature
  | .quasiDecreasingness => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingnessWitness_feature
  | .dpProcessorClassification => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassificationWitness_feature
  | .dpSubtermCriterion => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterionWitness_feature
  | .dpArgumentFiltering => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFilteringWitness_feature
  | .dpReductionPairProcessor => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessorWitness_feature
  | .dpNeutralProcessors => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessorsWitness_feature
  | .dpReductionTriples => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriplesWitness_feature
  | .usableRulesMinimality => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimalityWitness_feature
  | .formativeRules => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRulesWitness_feature
  | .typeIntroduction => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroductionWitness_feature
  | .manySortedPersistence => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistenceWitness_feature
  | .orderSortedDP => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDPWitness_feature
  | .contextSensitiveDP => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDPWitness_feature
  | .twoDDPForCTRS => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRSWitness_feature
  | .operationalTerminationCTRS => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRSWitness_feature
  | .integerTermRewriting => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewritingWitness_feature
  | .lctrs => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrsWitness_feature
  | .higherOrderLCTRS => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRSWitness_feature
  | .horpoAdmittance => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittanceWitness_feature
  | .cpoAdmittance => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittanceWitness_feature
  | .generalSchemaAdmittance => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittanceWitness_feature
  | .sizedTypesAdmittance => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittanceWitness_feature
  | .coqGuardAdmittance => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittanceWitness_feature
  | .bellantoniCookSplit => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplitWitness_feature
  | .linearLogicTypingBarrier => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrierWitness_feature
  | .ramifiedRecursionTypingBarrier => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrierWitness_feature
  | .sharingNonConservativity => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativityWitness_feature
  | .weightedTypeGraphEscape => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscapeWitness_feature
  | .generalizedWeightedTypeGraphs => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphsWitness_feature
  | .equationalQuotientNonConservativity => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativityWitness_feature
  | .cycleRewritingInapplicability => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicabilityWitness_feature
  | .stringRewritingInapplicability => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicabilityWitness_feature
  | .leftLinearMatchBounds => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBoundsWitness_feature
  | .sizeChangeTerminationEscape => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscapeWitness_feature
  | .infinitaryRewritingTermination => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTerminationWitness_feature
  | .piCalculusTerminationTranslation => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslationWitness_feature
  | .lambdaMuSNViaCPS => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPSWitness_feature
  | .abstractInterpretationAdmittance => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittanceWitness_feature
  | .quasiInterpretationsSharingAware => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAwareWitness_feature

theorem methodFeature : ∀ f, MethodFeature f
  | .standardKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBOWitness_feature
  | .kboWithStatus => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatusWitness_feature
  | .generalizedKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBOWitness_feature
  | .subtermCoefficientKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBOWitness_feature
  | .acKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBOWitness_feature
  | .transfiniteKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBOWitness_feature.{0, 0}
  | .lambdaFreeKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBOWitness_feature
  | .acRPO => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPOWitness_feature
  | .rpoModuloPermutation => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutationWitness_feature
  | .popStarFamily => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamilyWitness_feature
  | .simpleTerminationOrderType => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderTypeWitness_feature
  | .cichonSlowGrowing => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowingWitness_feature
  | .linearPolyQ => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQWitness_feature
  | .linearPolyR => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyRWitness_feature
  | .negativeCoefficientPolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomialWitness_feature
  | .maxPolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomialWitness_feature
  | .nonlinearHigherDegreePolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomialWitness_feature
  | .multilinearInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretationWitness_feature
  | .matrixNScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjectionWitness_feature
  | .matrixQRScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjectionWitness_feature
  | .arcticScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjectionWitness_feature
  | .tropicalScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjectionWitness_feature
  | .triangularMatrix => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrixWitness_feature
  | .tupleInterpretationStrictS => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictSWitness_feature
  | .higherOrderTupleInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretationWitness_feature
  | .polynomialKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBOWitness_feature
  | .strictMonotoneAlgebraArchimedean => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedeanWitness_feature
  | .extendedMonotoneAlgebra => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebraWitness_feature
  | .semanticLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabelingWitness_feature
  | .predictiveLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabelingWitness_feature
  | .rootLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabelingWitness_feature
  | .selfLabelingEquational => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquationalWitness_feature
  | .finiteModelTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTerminationWitness_feature
  | .categoricalToposTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTerminationWitness_feature
  | .forwardClosures => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosuresWitness_feature
  | .matchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBoundsWitness_feature
  | .raiseConsistencyMatchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBoundsWitness_feature
  | .quasiDecreasingness => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingnessWitness_feature
  | .dpProcessorClassification => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassificationWitness_feature
  | .dpSubtermCriterion => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterionWitness_feature
  | .dpArgumentFiltering => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFilteringWitness_feature
  | .dpReductionPairProcessor => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessorWitness_feature
  | .dpNeutralProcessors => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessorsWitness_feature
  | .dpReductionTriples => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriplesWitness_feature
  | .usableRulesMinimality => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimalityWitness_feature
  | .formativeRules => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRulesWitness_feature
  | .typeIntroduction => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroductionWitness_feature
  | .manySortedPersistence => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistenceWitness_feature
  | .orderSortedDP => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDPWitness_feature
  | .contextSensitiveDP => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDPWitness_feature
  | .twoDDPForCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRSWitness_feature
  | .operationalTerminationCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRSWitness_feature
  | .integerTermRewriting => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewritingWitness_feature
  | .lctrs => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrsWitness_feature
  | .higherOrderLCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRSWitness_feature
  | .horpoAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittanceWitness_feature
  | .cpoAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittanceWitness_feature
  | .generalSchemaAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittanceWitness_feature
  | .sizedTypesAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittanceWitness_feature
  | .coqGuardAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittanceWitness_feature
  | .bellantoniCookSplit => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplitWitness_feature
  | .linearLogicTypingBarrier => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrierWitness_feature
  | .ramifiedRecursionTypingBarrier => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrierWitness_feature
  | .sharingNonConservativity => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativityWitness_feature
  | .weightedTypeGraphEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscapeWitness_feature
  | .generalizedWeightedTypeGraphs => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphsWitness_feature
  | .equationalQuotientNonConservativity => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativityWitness_feature
  | .cycleRewritingInapplicability => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicabilityWitness_feature
  | .stringRewritingInapplicability => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicabilityWitness_feature
  | .leftLinearMatchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBoundsWitness_feature
  | .sizeChangeTerminationEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscapeWitness_feature
  | .infinitaryRewritingTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTerminationWitness_feature
  | .piCalculusTerminationTranslation => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslationWitness_feature
  | .lambdaMuSNViaCPS => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPSWitness_feature
  | .abstractInterpretationAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittanceWitness_feature
  | .quasiInterpretationsSharingAware => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAwareWitness_feature

/-- The mutation control of each row. -/
def MethodMutation : RDRSMethodFamily → Prop
  | .standardKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBO_mutation
  | .kboWithStatus => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatus_mutation
  | .generalizedKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBO_mutation
  | .subtermCoefficientKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBO_mutation
  | .acKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBO_mutation
  | .transfiniteKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBO_mutation
  | .lambdaFreeKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBO_mutation
  | .acRPO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPO_mutation
  | .rpoModuloPermutation => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutation_mutation
  | .popStarFamily => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamily_mutation
  | .simpleTerminationOrderType => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderType_mutation
  | .cichonSlowGrowing => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowing_mutation
  | .linearPolyQ => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQ_mutation
  | .linearPolyR => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyR_mutation
  | .negativeCoefficientPolynomial => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomial_mutation
  | .maxPolynomial => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomial_mutation
  | .nonlinearHigherDegreePolynomial => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomial_mutation
  | .multilinearInterpretation => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretation_mutation
  | .matrixNScalarProjection => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjection_mutation
  | .matrixQRScalarProjection => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjection_mutation
  | .arcticScalarProjection => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjection_mutation
  | .tropicalScalarProjection => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjection_mutation
  | .triangularMatrix => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrix_mutation
  | .tupleInterpretationStrictS => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictS_mutation
  | .higherOrderTupleInterpretation => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretation_mutation
  | .polynomialKBO => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBO_mutation
  | .strictMonotoneAlgebraArchimedean => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedean_mutation
  | .extendedMonotoneAlgebra => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebra_mutation
  | .semanticLabeling => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabeling_mutation
  | .predictiveLabeling => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabeling_mutation
  | .rootLabeling => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabeling_mutation
  | .selfLabelingEquational => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquational_mutation
  | .finiteModelTermination => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTermination_mutation
  | .categoricalToposTermination => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTermination_mutation
  | .forwardClosures => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosures_mutation
  | .matchBounds => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBounds_mutation
  | .raiseConsistencyMatchBounds => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBounds_mutation
  | .quasiDecreasingness => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingness_mutation
  | .dpProcessorClassification => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassification_mutation
  | .dpSubtermCriterion => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterion_mutation
  | .dpArgumentFiltering => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFiltering_mutation
  | .dpReductionPairProcessor => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessor_mutation
  | .dpNeutralProcessors => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessors_mutation
  | .dpReductionTriples => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriples_mutation
  | .usableRulesMinimality => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimality_mutation
  | .formativeRules => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRules_mutation
  | .typeIntroduction => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroduction_mutation
  | .manySortedPersistence => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistence_mutation
  | .orderSortedDP => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDP_mutation
  | .contextSensitiveDP => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDP_mutation
  | .twoDDPForCTRS => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRS_mutation
  | .operationalTerminationCTRS => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRS_mutation
  | .integerTermRewriting => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewriting_mutation
  | .lctrs => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrs_mutation
  | .higherOrderLCTRS => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRS_mutation
  | .horpoAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittance_mutation
  | .cpoAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittance_mutation
  | .generalSchemaAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittance_mutation
  | .sizedTypesAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittance_mutation
  | .coqGuardAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittance_mutation
  | .bellantoniCookSplit => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplit_mutation
  | .linearLogicTypingBarrier => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrier_mutation
  | .ramifiedRecursionTypingBarrier => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrier_mutation
  | .sharingNonConservativity => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativity_mutation
  | .weightedTypeGraphEscape => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscape_mutation
  | .generalizedWeightedTypeGraphs => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphs_mutation
  | .equationalQuotientNonConservativity => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativity_mutation
  | .cycleRewritingInapplicability => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicability_mutation
  | .stringRewritingInapplicability => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicability_mutation
  | .leftLinearMatchBounds => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBounds_mutation
  | .sizeChangeTerminationEscape => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscape_mutation
  | .infinitaryRewritingTermination => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTermination_mutation
  | .piCalculusTerminationTranslation => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslation_mutation
  | .lambdaMuSNViaCPS => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPS_mutation
  | .abstractInterpretationAdmittance => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittance_mutation
  | .quasiInterpretationsSharingAware => type_of% ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAware_mutation

theorem methodMutation : ∀ f, MethodMutation f
  | .standardKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.standardKBO_mutation
  | .kboWithStatus => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.kboWithStatus_mutation
  | .generalizedKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBO_mutation
  | .subtermCoefficientKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.subtermCoefficientKBO_mutation
  | .acKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBO_mutation
  | .transfiniteKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.transfiniteKBO_mutation
  | .lambdaFreeKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.lambdaFreeKBO_mutation
  | .acRPO => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.acRPO_mutation
  | .rpoModuloPermutation => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.rpoModuloPermutation_mutation
  | .popStarFamily => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.popStarFamily_mutation
  | .simpleTerminationOrderType => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderType_mutation
  | .cichonSlowGrowing => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.cichonSlowGrowing_mutation
  | .linearPolyQ => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyQ_mutation
  | .linearPolyR => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.linearPolyR_mutation
  | .negativeCoefficientPolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.negativeCoefficientPolynomial_mutation
  | .maxPolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.maxPolynomial_mutation
  | .nonlinearHigherDegreePolynomial => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.nonlinearHigherDegreePolynomial_mutation
  | .multilinearInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.multilinearInterpretation_mutation
  | .matrixNScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixNScalarProjection_mutation
  | .matrixQRScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.matrixQRScalarProjection_mutation
  | .arcticScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.arcticScalarProjection_mutation
  | .tropicalScalarProjection => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tropicalScalarProjection_mutation
  | .triangularMatrix => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.triangularMatrix_mutation
  | .tupleInterpretationStrictS => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.tupleInterpretationStrictS_mutation
  | .higherOrderTupleInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretation_mutation
  | .polynomialKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.polynomialKBO_mutation
  | .strictMonotoneAlgebraArchimedean => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.strictMonotoneAlgebraArchimedean_mutation
  | .extendedMonotoneAlgebra => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.extendedMonotoneAlgebra_mutation
  | .semanticLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.semanticLabeling_mutation
  | .predictiveLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.predictiveLabeling_mutation
  | .rootLabeling => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.rootLabeling_mutation
  | .selfLabelingEquational => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.selfLabelingEquational_mutation
  | .finiteModelTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsInterpretations.finiteModelTermination_mutation
  | .categoricalToposTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTermination_mutation
  | .forwardClosures => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.forwardClosures_mutation
  | .matchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.matchBounds_mutation
  | .raiseConsistencyMatchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.raiseConsistencyMatchBounds_mutation
  | .quasiDecreasingness => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.quasiDecreasingness_mutation
  | .dpProcessorClassification => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpProcessorClassification_mutation
  | .dpSubtermCriterion => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpSubtermCriterion_mutation
  | .dpArgumentFiltering => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpArgumentFiltering_mutation
  | .dpReductionPairProcessor => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionPairProcessor_mutation
  | .dpNeutralProcessors => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpNeutralProcessors_mutation
  | .dpReductionTriples => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.dpReductionTriples_mutation
  | .usableRulesMinimality => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.usableRulesMinimality_mutation
  | .formativeRules => ObservationBoundary.Methods.OrientationClosure.MethodRowsUsableFormative.formativeRules_mutation
  | .typeIntroduction => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.typeIntroduction_mutation
  | .manySortedPersistence => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.manySortedPersistence_mutation
  | .orderSortedDP => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.orderSortedDP_mutation
  | .contextSensitiveDP => ObservationBoundary.Methods.OrientationClosure.MethodRowsSortedConstrained.contextSensitiveDP_mutation
  | .twoDDPForCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.twoDDPForCTRS_mutation
  | .operationalTerminationCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.operationalTerminationCTRS_mutation
  | .integerTermRewriting => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.integerTermRewriting_mutation
  | .lctrs => ObservationBoundary.Methods.OrientationClosure.MethodRowsConditionalConstrained.lctrs_mutation
  | .higherOrderLCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRS_mutation
  | .horpoAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.horpoAdmittance_mutation
  | .cpoAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.cpoAdmittance_mutation
  | .generalSchemaAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.generalSchemaAdmittance_mutation
  | .sizedTypesAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypedCalculi.sizedTypesAdmittance_mutation
  | .coqGuardAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.coqGuardAdmittance_mutation
  | .bellantoniCookSplit => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.bellantoniCookSplit_mutation
  | .linearLogicTypingBarrier => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.linearLogicTypingBarrier_mutation
  | .ramifiedRecursionTypingBarrier => ObservationBoundary.Methods.OrientationClosure.MethodRowsTypingDisciplines.ramifiedRecursionTypingBarrier_mutation
  | .sharingNonConservativity => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.sharingNonConservativity_mutation
  | .weightedTypeGraphEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscape_mutation
  | .generalizedWeightedTypeGraphs => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphs_mutation
  | .equationalQuotientNonConservativity => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.equationalQuotientNonConservativity_mutation
  | .cycleRewritingInapplicability => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.cycleRewritingInapplicability_mutation
  | .stringRewritingInapplicability => ObservationBoundary.Methods.OrientationClosure.MethodRowsSubstrate.stringRewritingInapplicability_mutation
  | .leftLinearMatchBounds => ObservationBoundary.Methods.OrientationClosure.MethodRowsLabelingBounds.leftLinearMatchBounds_mutation
  | .sizeChangeTerminationEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsDependencyPairs.sizeChangeTerminationEscape_mutation
  | .infinitaryRewritingTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTermination_mutation
  | .piCalculusTerminationTranslation => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslation_mutation
  | .lambdaMuSNViaCPS => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPS_mutation
  | .abstractInterpretationAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittance_mutation
  | .quasiInterpretationsSharingAware => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAware_mutation

/-- Rows whose exact named-method semantics were repaired in this closure. -/
inductive NamedMethodIdentityRow where
  | generalizedKBO
  | acKBO
  | simpleTerminationOrderType
  | higherOrderTupleInterpretation
  | infinitaryRewritingTermination
  | weightedTypeGraphEscape
  | generalizedWeightedTypeGraphs
  | quasiInterpretationsSharingAware
  | piCalculusTerminationTranslation
  | lambdaMuSNViaCPS
  | abstractInterpretationAdmittance
  | categoricalToposTermination
  | higherOrderLCTRS
  deriving DecidableEq, Repr

/-- Catalogue family represented by each repaired identity row. -/
def namedMethodFamily : NamedMethodIdentityRow → RDRSMethodFamily
  | .generalizedKBO => .generalizedKBO
  | .acKBO => .acKBO
  | .simpleTerminationOrderType => .simpleTerminationOrderType
  | .higherOrderTupleInterpretation => .higherOrderTupleInterpretation
  | .infinitaryRewritingTermination => .infinitaryRewritingTermination
  | .weightedTypeGraphEscape => .weightedTypeGraphEscape
  | .generalizedWeightedTypeGraphs => .generalizedWeightedTypeGraphs
  | .quasiInterpretationsSharingAware => .quasiInterpretationsSharingAware
  | .piCalculusTerminationTranslation => .piCalculusTerminationTranslation
  | .lambdaMuSNViaCPS => .lambdaMuSNViaCPS
  | .abstractInterpretationAdmittance => .abstractInterpretationAdmittance
  | .categoricalToposTermination => .categoricalToposTermination
  | .higherOrderLCTRS => .higherOrderLCTRS

/-- Exact source theorem type for each repaired named method. -/
def NamedMethodIdentity : NamedMethodIdentityRow → Prop
  | .generalizedKBO => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBO_methodIdentity
  | .acKBO => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBO_methodIdentity
  | .simpleTerminationOrderType => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderType_methodIdentity
  | .higherOrderTupleInterpretation => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretation_methodIdentity
  | .infinitaryRewritingTermination => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTermination_methodIdentity
  | .weightedTypeGraphEscape => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscape_methodIdentity
  | .generalizedWeightedTypeGraphs => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphs_methodIdentity
  | .quasiInterpretationsSharingAware => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAware_methodIdentity
  | .piCalculusTerminationTranslation => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslation_methodIdentity
  | .lambdaMuSNViaCPS => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPS_methodIdentity
  | .abstractInterpretationAdmittance => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittance_methodIdentity
  | .categoricalToposTermination => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTermination_methodIdentity
  | .higherOrderLCTRS => type_of% @ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRS_methodIdentity

/-- Every formerly unresolved row now carries its exact named-method theorem. -/
theorem namedMethodIdentity : ∀ r, NamedMethodIdentity r
  | .generalizedKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.generalizedKBO_methodIdentity
  | .acKBO => ObservationBoundary.Methods.OrientationClosure.MethodRowsKBO.acKBO_methodIdentity
  | .simpleTerminationOrderType => ObservationBoundary.Methods.OrientationClosure.MethodRowsPathOrders.simpleTerminationOrderType_methodIdentity
  | .higherOrderTupleInterpretation => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.higherOrderTupleInterpretation_methodIdentity
  | .infinitaryRewritingTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsOtherCalculi.infinitaryRewritingTermination_methodIdentity
  | .weightedTypeGraphEscape => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.weightedTypeGraphEscape_methodIdentity
  | .generalizedWeightedTypeGraphs => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.generalizedWeightedTypeGraphs_methodIdentity
  | .quasiInterpretationsSharingAware => ObservationBoundary.Methods.OrientationClosure.MethodRowsGraphCalculi.quasiInterpretationsSharingAware_methodIdentity
  | .piCalculusTerminationTranslation => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.piCalculusTerminationTranslation_methodIdentity
  | .lambdaMuSNViaCPS => ObservationBoundary.Methods.OrientationClosure.MethodRowsProcessCalculi.lambdaMuSNViaCPS_methodIdentity
  | .abstractInterpretationAdmittance => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.abstractInterpretationAdmittance_methodIdentity
  | .categoricalToposTermination => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.categoricalToposTermination_methodIdentity
  | .higherOrderLCTRS => ObservationBoundary.Methods.OrientationClosure.MethodRowsSemanticFrameworks.higherOrderLCTRS_methodIdentity

/-- Catalogue families covered by the exact named-method repair. -/
def namedMethodIdentityRows : List RDRSMethodFamily :=
  [.generalizedKBO, .acKBO, .simpleTerminationOrderType, .higherOrderTupleInterpretation, .infinitaryRewritingTermination, .weightedTypeGraphEscape, .generalizedWeightedTypeGraphs, .quasiInterpretationsSharingAware, .piCalculusTerminationTranslation, .lambdaMuSNViaCPS, .abstractInterpretationAdmittance, .categoricalToposTermination, .higherOrderLCTRS]

theorem namedMethodIdentityRows_length : namedMethodIdentityRows.length = 13 := rfl

theorem namedMethodIdentityRows_nodup : namedMethodIdentityRows.Nodup := by decide

/-- The capstone: every method family has data satisfying its laws and its result. -/
theorem method_universe_closure :
    ∀ f : RDRSMethodFamily, ∃ M : MethodData f, MethodLaws f M ∧ MethodResult f M :=
  fun f => ⟨methodWitness f, methodWitness_laws f, methodWitness_result f⟩

/-- A certificate: a family, its data, and proofs of its laws and result. -/
structure RowCertificate where
  family : RDRSMethodFamily
  data : MethodData family
  laws : MethodLaws family data
  result : MethodResult family data

/-- The certificate of a family from its witness. -/
noncomputable def rowCertificate (f : RDRSMethodFamily) : RowCertificate :=
  ⟨f, methodWitness f, methodWitness_laws f, methodWitness_result f⟩

/-- The certificates, row by row. -/
noncomputable def certificates : List RowCertificate :=
  [rowCertificate .standardKBO,
    rowCertificate .kboWithStatus,
    rowCertificate .generalizedKBO,
    rowCertificate .subtermCoefficientKBO,
    rowCertificate .acKBO,
    rowCertificate .transfiniteKBO,
    rowCertificate .lambdaFreeKBO,
    rowCertificate .acRPO,
    rowCertificate .rpoModuloPermutation,
    rowCertificate .popStarFamily,
    rowCertificate .simpleTerminationOrderType,
    rowCertificate .cichonSlowGrowing,
    rowCertificate .linearPolyQ,
    rowCertificate .linearPolyR,
    rowCertificate .negativeCoefficientPolynomial,
    rowCertificate .maxPolynomial,
    rowCertificate .nonlinearHigherDegreePolynomial,
    rowCertificate .multilinearInterpretation,
    rowCertificate .matrixNScalarProjection,
    rowCertificate .matrixQRScalarProjection,
    rowCertificate .arcticScalarProjection,
    rowCertificate .tropicalScalarProjection,
    rowCertificate .triangularMatrix,
    rowCertificate .tupleInterpretationStrictS,
    rowCertificate .higherOrderTupleInterpretation,
    rowCertificate .polynomialKBO,
    rowCertificate .strictMonotoneAlgebraArchimedean,
    rowCertificate .extendedMonotoneAlgebra,
    rowCertificate .semanticLabeling,
    rowCertificate .predictiveLabeling,
    rowCertificate .rootLabeling,
    rowCertificate .selfLabelingEquational,
    rowCertificate .finiteModelTermination,
    rowCertificate .categoricalToposTermination,
    rowCertificate .forwardClosures,
    rowCertificate .matchBounds,
    rowCertificate .raiseConsistencyMatchBounds,
    rowCertificate .quasiDecreasingness,
    rowCertificate .dpProcessorClassification,
    rowCertificate .dpSubtermCriterion,
    rowCertificate .dpArgumentFiltering,
    rowCertificate .dpReductionPairProcessor,
    rowCertificate .dpNeutralProcessors,
    rowCertificate .dpReductionTriples,
    rowCertificate .usableRulesMinimality,
    rowCertificate .formativeRules,
    rowCertificate .typeIntroduction,
    rowCertificate .manySortedPersistence,
    rowCertificate .orderSortedDP,
    rowCertificate .contextSensitiveDP,
    rowCertificate .twoDDPForCTRS,
    rowCertificate .operationalTerminationCTRS,
    rowCertificate .integerTermRewriting,
    rowCertificate .lctrs,
    rowCertificate .higherOrderLCTRS,
    rowCertificate .horpoAdmittance,
    rowCertificate .cpoAdmittance,
    rowCertificate .generalSchemaAdmittance,
    rowCertificate .sizedTypesAdmittance,
    rowCertificate .coqGuardAdmittance,
    rowCertificate .bellantoniCookSplit,
    rowCertificate .linearLogicTypingBarrier,
    rowCertificate .ramifiedRecursionTypingBarrier,
    rowCertificate .sharingNonConservativity,
    rowCertificate .weightedTypeGraphEscape,
    rowCertificate .generalizedWeightedTypeGraphs,
    rowCertificate .equationalQuotientNonConservativity,
    rowCertificate .cycleRewritingInapplicability,
    rowCertificate .stringRewritingInapplicability,
    rowCertificate .leftLinearMatchBounds,
    rowCertificate .sizeChangeTerminationEscape,
    rowCertificate .infinitaryRewritingTermination,
    rowCertificate .piCalculusTerminationTranslation,
    rowCertificate .lambdaMuSNViaCPS,
    rowCertificate .abstractInterpretationAdmittance,
    rowCertificate .quasiInterpretationsSharingAware]

/-- The rows covered by the certificates. -/
noncomputable def coveredRows : List RDRSMethodFamily := certificates.map RowCertificate.family

/-- The covered rows are exactly the 76 families, in order. -/
theorem coveredRows_eq : coveredRows = allMethodFamilies := rfl

theorem coveredRows_length : coveredRows.length = 76 := by
  rw [coveredRows_eq]
  exact allMethodFamilies_length

/-- Control C26: removing any one certificate breaks the coverage equality. -/
theorem coverage_mutation (i : Nat) (hi : i < certificates.length) :
    (certificates.eraseIdx i).map RowCertificate.family ≠ allMethodFamilies := by
  intro h
  have hlen := congrArg List.length h
  rw [List.length_map, List.length_eraseIdx_of_lt hi, allMethodFamilies_length] at hlen
  have h76 : certificates.length = 76 := by
    have := coveredRows_length
    rwa [coveredRows, List.length_map] at this
  omega

end ObservationBoundary.Methods.OrientationClosure.MethodUniverseClosure
