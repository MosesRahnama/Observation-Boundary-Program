import ObservationBoundary.Test.MinimalRootConversionReach
import ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction

set_option autoImplicit false

namespace ObservationBoundary.Test.GroundConstantReductionReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.VariableReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion

theorem unbounded {σ : Type} {ν : Type} {P : RuleFamily σ ν}
    (hn : RuleFamily.NonOmegaOverlapping P) (hv : LegalFamily P) (bad : ¬ RuleFamily.UNconv P) :
    ∃ R : TRS Nat Nat, ∃ ts : List (Term Nat Nat),
      NonOmegaOverlapping R ∧ DistinguishingExtension.Legal R ∧
      NormalForm R (.app 0 []) ∧ NormalForm R (.app 1 []) ∧
      Path R (.app 0 []) ts (.app 1 []) ∧ ∀ t ∈ ts, Ground t :=
  GroundConstantReduction.reduce hn hv bad

theorem arbitrary_type {σ : Type 1} {ν : Type 2} (ex : Exclusion)
    (P : RuleFamily σ ν) (hn : RuleFamily.NonOmegaOverlapping P)
    (hv : LegalFamily P) : RuleFamily.UNconv P := arbitrary ex hn hv

theorem impossible_empty (ts) : ¬ Witness [] ts := by
  intro w
  apply refutes w
  intro x y _ _ h
  have no : ∀ a b, ¬ Step ([] : TRS Nat Nat) a b := by
    intro a b s
    induction s with
    | root e => obtain ⟨_,m,_⟩ := e; cases m
    | arg _ _ _ _ ih => exact ih
  induction h with
  | refl => rfl
  | tail _ step _ => exact (step.elim (no _ _) (no _ _)).elim

theorem trivial_fork :
    let R := MinimalRootConversionReach.rules
    NormalForm R (atom 0) ∧ NormalForm R (atom 1) ∧
    Path R (atom 0) [atom 2,atom 1] (atom 1) ∧
    (∀ t ∈ [atom 2,atom 1], Ground t) ∧ ¬ NonOmegaOverlapping R := by
  dsimp only
  refine ⟨MinimalRootConversionReach.normal (by decide : (0 : Nat) ≠ 2),
    MinimalRootConversionReach.normal (by decide : (1 : Nat) ≠ 2),
    MinimalRootConversionReach.fork,?_,?_⟩
  · intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> intro x hx <;> cases hx with | arg he _ => simp at he
  · intro h
    have diff := h (MinimalRootConversionReach.emit false) (by simp [MinimalRootConversionReach.rules])
      (MinimalRootConversionReach.emit true) (by simp [MinimalRootConversionReach.rules])
      _ (.refl _) rfl (OmegaUnifiable.of_unifiable ⟨Term.var,Term.var,rfl⟩)
    have bad := congrArg Rule.rhs diff.1
    cases bad

end ObservationBoundary.Test.GroundConstantReductionReach

#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.symbols
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.CoversSymbols
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.Supported
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.code
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.sub_cover
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.down_cover
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.roundtrip
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.rules_back
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.keep_overlap
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.keep_vars
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.atom
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.keep_normal
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.closeVar
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.closed
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.close_path
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.Witness
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.Exclusion
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.numbered
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.reduce
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.arbitrary
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.refutes
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.fixed_iff
#check @ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.both
#check @ObservationBoundary.Test.GroundConstantReductionReach.unbounded
#check @ObservationBoundary.Test.GroundConstantReductionReach.arbitrary_type
#check @ObservationBoundary.Test.GroundConstantReductionReach.impossible_empty
#check @ObservationBoundary.Test.GroundConstantReductionReach.trivial_fork

#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.symbols
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.CoversSymbols
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.Supported
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.code
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.sub_cover
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.down_cover
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.roundtrip
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.rules_back
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.keep_overlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.keep_vars
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.atom
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.keep_normal
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.closeVar
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.closed
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.close_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.Witness
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.Exclusion
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.numbered
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.reduce
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.arbitrary
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.refutes
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.fixed_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.both
#print axioms ObservationBoundary.Test.GroundConstantReductionReach.unbounded
#print axioms ObservationBoundary.Test.GroundConstantReductionReach.arbitrary_type
#print axioms ObservationBoundary.Test.GroundConstantReductionReach.impossible_empty
#print axioms ObservationBoundary.Test.GroundConstantReductionReach.trivial_fork
