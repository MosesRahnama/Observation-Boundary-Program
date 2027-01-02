import ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension

set_option autoImplicit false

namespace ObservationBoundary.Test.DistinguishingExtensionReach
open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension

def both (b : Bool) : List (Term Nat Nat) := [.app (if b then 1 else 0) []]

theorem clean : NonOmegaOverlapping (extend [] both) := by
  refine no_overlap ?_ 2 both ?_ ?_
  · intro r hr; cases hr
  · intro i a ha q hq app s hs; cases hs
  · intro i j hij
    have hh := omegaUnifiable_mapSym (fun n : Nat => (Sum.inl n : ExtSym Nat Nat)) hij
    cases i <;> cases j
    · rfl
    · have e := root_eq_of_omegaUnifiable (omegaUnifiable_head
        (xs := []) (ys := []) (a := .app (.inl 0) []) (b := .app (.inl 1) []) hh)
      cases e
    · have e := root_eq_of_omegaUnifiable (omegaUnifiable_head
        (xs := []) (ys := []) (a := .app (.inl 1) []) (b := .app (.inl 0) []) hh)
      cases e
    · rfl

def same (_ : Bool) : List (Term Nat Nat) := []

theorem bad_constants : DistinctConstants (extend [] same) :=
  ⟨_,_,(by intro eq; cases eq),output_normal _ _ false,output_normal _ _ true,
    output_conversion same Term.var Term.var .nil⟩

theorem fails_overlap : ¬ NonOmegaOverlapping (extend [] same) := by
  intro h
  have e := h (probeRule same false) (by simp [extend])
    (probeRule same true) (by simp [extend]) _ (.refl _) rfl
    (OmegaUnifiable.of_unifiable ⟨Term.var,Term.var,rfl⟩)
  have eq := congrArg Rule.rhs e.1
  cases eq

theorem both_forms (h : ∀ α : Type, Separate α Nat)
    {σ : Type} (R : TRS σ Nat) (hr : NonOmegaOverlapping R) (hv : Legal R) :
    UNconv R ∧ UNred R := separate_gives_both (h _) R hr hv

end ObservationBoundary.Test.DistinguishingExtensionReach

#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Alphabet
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.old
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.headSym
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.mark
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.entry
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.probeRule
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.extend
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Legal
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Protected
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Apart
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.member
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.legal
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.forget
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.forget_old
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.forget_entry
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.old_left
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.sub_entry
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.no_overlap
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.output_normal
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.probe_step
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.lifted_args
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.output_conversion
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.protected_of_lhs
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.DistinctConstants
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.promote
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.AllUnique
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Separate
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.AllNoE
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.unique_separates
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.separate_excludes
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.excludes_unique
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.separate_gives_both
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.class_equivalence
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.overlap_equivalence
#check @ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.counterexample_transfer
#check @ObservationBoundary.Test.DistinguishingExtensionReach.both
#check @ObservationBoundary.Test.DistinguishingExtensionReach.clean
#check @ObservationBoundary.Test.DistinguishingExtensionReach.same
#check @ObservationBoundary.Test.DistinguishingExtensionReach.bad_constants
#check @ObservationBoundary.Test.DistinguishingExtensionReach.fails_overlap
#check @ObservationBoundary.Test.DistinguishingExtensionReach.both_forms

#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Alphabet
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.old
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.headSym
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.mark
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.entry
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.probeRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.extend
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Protected
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Apart
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.member
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.forget
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.forget_old
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.forget_entry
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.old_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.sub_entry
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.no_overlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.output_normal
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.probe_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.lifted_args
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.output_conversion
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.protected_of_lhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.DistinctConstants
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.promote
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.AllUnique
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.Separate
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.AllNoE
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.unique_separates
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.separate_excludes
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.excludes_unique
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.separate_gives_both
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.class_equivalence
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.overlap_equivalence
#print axioms ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension.counterexample_transfer
#print axioms ObservationBoundary.Test.DistinguishingExtensionReach.both
#print axioms ObservationBoundary.Test.DistinguishingExtensionReach.clean
#print axioms ObservationBoundary.Test.DistinguishingExtensionReach.same
#print axioms ObservationBoundary.Test.DistinguishingExtensionReach.bad_constants
#print axioms ObservationBoundary.Test.DistinguishingExtensionReach.fails_overlap
#print axioms ObservationBoundary.Test.DistinguishingExtensionReach.both_forms
