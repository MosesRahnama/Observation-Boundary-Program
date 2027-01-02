import ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel

set_option autoImplicit false

namespace ObservationBoundary.Test.ExecutableResolvingChannelReach

/-! Current public source surface, including generated structure projections and inductive constructors. -/

#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration.mk
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration.items
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration.nodup
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration.complete
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration.toFintype
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.orderedFiberValues
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.orderedFiberValues_nodup
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.target_mem_orderedFiberValues
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.localRank
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.localRank_lt_fiberLength
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.toFin?
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.toFin?_some_iff
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.orderedFiberValues_toFinset
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.orderedFiberValues_length
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.alphabetSize
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.localRank_lt_alphabetSize
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode?
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode?_isSome
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.decode?
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.decode_localRank
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.decode_encode
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode_resolving
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode_licensed
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode_alphabet_optimal
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.no_smaller_fin_channel
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.optimal_fixedLength_bits
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.alphabetSize_enumeration_independent
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.fixedBitWidth
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.codeToBits
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.bitsToCode?
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.bitsToCode?_codeToBits
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encodeBits?
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.decodeBits?
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.decodeBits_encodeBits
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.fixedBitWidth_eq_fiberCodeDeficit
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.fixed_channel_stabilizes_at_image_bound
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.stabilizationStage
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.stabilizationStage_eq_image_bound
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.stabilizedEncoder
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.stabilizedEncoder_licensed
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.stabilizedEncoder_permanent
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.permanent_channel_capacity_at_stabilization
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.threeValueEnumeration
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.three_values_require_three_symbols
#check @ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.three_values_require_two_bits

#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration.mk
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration.items
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration.nodup
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration.complete
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.Enumeration.toFintype
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.orderedFiberValues
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.orderedFiberValues_nodup
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.target_mem_orderedFiberValues
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.localRank
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.localRank_lt_fiberLength
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.toFin?
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.toFin?_some_iff
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.orderedFiberValues_toFinset
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.orderedFiberValues_length
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.alphabetSize
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.localRank_lt_alphabetSize
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode?
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode?_isSome
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.decode?
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.decode_localRank
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.decode_encode
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode_resolving
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode_licensed
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encode_alphabet_optimal
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.no_smaller_fin_channel
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.optimal_fixedLength_bits
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.alphabetSize_enumeration_independent
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.fixedBitWidth
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.codeToBits
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.bitsToCode?
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.bitsToCode?_codeToBits
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.encodeBits?
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.decodeBits?
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.decodeBits_encodeBits
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.fixedBitWidth_eq_fiberCodeDeficit
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.fixed_channel_stabilizes_at_image_bound
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.stabilizationStage
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.stabilizationStage_eq_image_bound
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.stabilizedEncoder
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.stabilizedEncoder_licensed
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.stabilizedEncoder_permanent
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.permanent_channel_capacity_at_stabilization
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.threeValueEnumeration
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.three_values_require_three_symbols
#print axioms ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel.three_values_require_two_bits
open ObservationBoundary.Meta.OperationalInexpressibility.ExecutableResolvingChannel

example :
    encode? threeValueEnumeration (fun _ : Fin 3 => ()) (fun x => x) 2 =
      some ⟨2, by decide⟩ := by decide

example :
    decode? threeValueEnumeration (fun _ : Fin 3 => ()) (fun x => x)
      () ⟨2, by decide⟩ = some 2 := by decide

example :
    decode? threeValueEnumeration (fun _ : Fin 3 => false) (fun x => x)
      true ⟨0, by decide⟩ = none := by decide

example :
    decode? threeValueEnumeration (fun x : Fin 3 => decide (x = 0)) (fun x => x)
      true ⟨1, by decide⟩ = none := by decide

example :
    let E : Enumeration Empty :=
      { items := [], nodup := by simp, complete := by intro x; exact nomatch x }
    letI := E.toFintype
    alphabetSize E (fun _ : Empty => ()) (fun _ : Empty => ()) = 0 := by decide

example :
    Nat.clog 2 (alphabetSize threeValueEnumeration
      (fun _ : Fin 3 => ()) (fun x => x)) = 2 := by
  exact three_values_require_two_bits

example : stabilizationStage threeValueEnumeration (fun x : Fin 3 => x) = 2 := by
  decide

example : stabilizationStage threeValueEnumeration (fun _ : Fin 3 => ()) = 0 := by
  decide

example :
    (stabilizedEncoder threeValueEnumeration id (fun _ : Fin 3 => ()) id 2).val = 2 := by
  decide

example :
    bitsToCode? threeValueEnumeration (fun _ : Fin 3 => ()) id
      (BitVec.ofNat _ 3) = none := by
  change toFin? 3 (3 % 2 ^ Nat.clog 2 3) = none
  rw [show Nat.clog 2 3 = 2 from three_values_require_two_bits]
  decide

example :
    decodeBits? threeValueEnumeration (fun _ : Fin 3 => ()) id ()
      (codeToBits threeValueEnumeration (fun _ : Fin 3 => ()) id ⟨2, by decide⟩) = some 2 := by
  decide

end ObservationBoundary.Test.ExecutableResolvingChannelReach
