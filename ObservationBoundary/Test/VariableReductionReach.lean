import ObservationBoundary.Meta.UniqueNormalization.VariableReduction

set_option autoImplicit false

namespace ObservationBoundary.Test.VariableReductionReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.VariableReduction
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension

theorem no_variables (R : TRS Nat Empty) (x y : Term Nat Empty) :
    ∃ (e : Empty → Nat) (δ : Nat → Term Nat Empty), Respects δ e R ∧
      readTerm δ (Term.mapVar e x) = x ∧ readTerm δ (Term.mapVar e y) = y := by
  obtain ⟨e,δ,hr,hx,hy⟩ := finite_code R x y
  exact ⟨e,δ,hr,decode _ _ hx,decode _ _ hy⟩

theorem collapse_names (R : TRS Nat Nat) (h : NonOmegaOverlapping R) :
    NonOmegaOverlapping (change (fun _ => 0) R) := nonoverlap _ h

theorem bad_code_loses_distinction :
    ∃ x y : Term Nat Nat, x ≠ y ∧ Term.mapVar (fun _ => 0 : Nat → Nat) x =
      Term.mapVar (fun _ => 0 : Nat → Nat) y :=
  ⟨.var 0,.var 1,(by intro e; cases e),rfl⟩

universe u v

theorem all_sizes {α : Type u} {β : Type v}
    (test : Separate (Alphabet α) Nat) (P : RuleFamily α β)
    (hn : RuleFamily.NonOmegaOverlapping P) (hv : LegalFamily P) :
    RuleFamily.UNconv P := family_of_separation test hn hv

theorem negative {α : Type u} {β : Type v} {P : RuleFamily α β}
    (hn : RuleFamily.NonOmegaOverlapping P) (hv : LegalFamily P) (bad : ¬ RuleFamily.UNconv P) :
    ∃ R : TRS (Alphabet α) Nat, NonOmegaOverlapping R ∧ Legal R ∧ DistinctConstants R :=
  reduce_failure hn hv bad

end ObservationBoundary.Test.VariableReductionReach

#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.renamed
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.change
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.collect
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.recover
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.legal
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.unmap_subterm
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.apply_copy
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.reflect_omega
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.nonoverlap
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.readTerm
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.read_instance
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.pull_step
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.Covers
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.decode
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.Respects
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_instance
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_step
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_conv
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_normal
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.finite_code
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.lift_unique
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.LegalFamily
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.family_of_finite
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.family_of_separation
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.family_iff
#check @ObservationBoundary.Meta.UniqueNormalization.VariableReduction.reduce_failure
#check @ObservationBoundary.Test.VariableReductionReach.no_variables
#check @ObservationBoundary.Test.VariableReductionReach.collapse_names
#check @ObservationBoundary.Test.VariableReductionReach.bad_code_loses_distinction
#check @ObservationBoundary.Test.VariableReductionReach.all_sizes
#check @ObservationBoundary.Test.VariableReductionReach.negative

#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.renamed
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.change
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.collect
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.recover
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.unmap_subterm
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.apply_copy
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.reflect_omega
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.nonoverlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.readTerm
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.read_instance
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.pull_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.Covers
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.decode
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.Respects
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_instance
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_conv
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_normal
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.finite_code
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.lift_unique
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.LegalFamily
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.family_of_finite
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.family_of_separation
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.family_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.reduce_failure
#print axioms ObservationBoundary.Test.VariableReductionReach.no_variables
#print axioms ObservationBoundary.Test.VariableReductionReach.collapse_names
#print axioms ObservationBoundary.Test.VariableReductionReach.bad_code_loses_distinction
#print axioms ObservationBoundary.Test.VariableReductionReach.all_sizes
#print axioms ObservationBoundary.Test.VariableReductionReach.negative
