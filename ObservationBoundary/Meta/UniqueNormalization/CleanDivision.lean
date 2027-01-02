/-
Copyright (c) 2027 Moses Rahnama. All rights reserved.
Source-available. The repository license governs use.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.UniqueNormalization.RigidConsistentProjection

/-!
# A clean division needs both of its entries

In a least support of least weight with a conflict of rigid positions, let two entries of one rule divide the
walks to an observation, with children free of conflicts. Then the variable values of the two entries convert
neither in the support without the first entry nor in the support without the second entry.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/
set_option autoImplicit false
namespace ObservationBoundary.Meta.UniqueNormalization.RigidConsistentProjection
open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift
open ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport
open ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure
open ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages
open ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork
open ObservationBoundary.Meta.UniqueNormalization.RigidObservations
open scoped Classical

/-- Two entries of one rule in a least support with a conflict: the values of the variables do not all convert
without the first entry. -/
theorem leastInconsistent_separates {R G : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (min : LeastInconsistent R G)
    {a b r : Entry} (hr : r ∈ R) {σ τ : Subst Nat Nat} (ha : a ∈ G) (hb : b ∈ G) (hab : a ≠ b)
    (hal : a.lhs = Subst.apply σ r.lhs) (har : a.rhs = Subst.apply σ r.rhs)
    (hbl : b.lhs = Subst.apply τ r.lhs) (hbr : b.rhs = Subst.apply τ r.rhs) :
    ∃ z, VarOccurs z r.lhs ∧ ¬ conv (G.erase a) (σ z) (τ z) := by
  by_contra h
  push_neg at h
  have hb' : b ∈ G.erase a := survives a hb (Ne.symm hab)
  have closed : ∀ z, VarOccurs z r.lhs → Ground (τ z) := by
    intro z o
    have g := (min.1.1 _ hb).1
    rw [hbl] at g
    exact g.subterm (o.subterm_apply τ)
  have hs := leastInconsistent_shift hno hv min hr ha hal har closed h
  have hinst : instanceOf r τ = b := by
    cases b
    simp only at hbl hbr
    subst hbl hbr
    rfl
  rw [hinst] at hs
  have hinc : Inconsistent R (G.erase a) :=
    inconsistent_of_same_conv hno hv hs.1 (cut min.1.1 a) (fun s t =>
      ⟨conv_mono_of_subset (fun e he => by
          rcases List.mem_cons.mp he with rfl | m
          · exact hb'
          · exact m),
        conv_mono_of_subset (fun e he => List.mem_cons_of_mem _ he)⟩)
  have hle := min.2 _ hinc
  have hlen := List.length_erase_of_mem ha
  have hpos := List.length_pos_of_mem ha
  omega

/-- A clean division in a least support of least weight belongs to one rule, and it needs both entries. -/
theorem obs_divides_clean_needs_both_entries {R G : Rules}
    (hopt : OptimalInconsistent R G) (hno : NonOmegaOverlapping R) (hv : Legal R)
    {x : T} {a b r₁ r₂ : Entry} {σ τ : Subst Nat Nat}
    (hdiv : Divides G (obs G) (obs G x) a b)
    (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hal : a.lhs = Subst.apply σ r₁.lhs) (har : a.rhs = Subst.apply σ r₁.rhs)
    (hbl : b.lhs = Subst.apply τ r₂.lhs) (hbr : b.rhs = Subst.apply τ r₂.rhs)
    (hc₁ : CleanChildren R G (stage G (bank G).length) σ r₁.lhs)
    (hc₂ : CleanChildren R G (stage G (bank G).length) τ r₂.lhs) :
    r₁ = r₂ ∧
    (∃ z, VarOccurs z r₁.lhs ∧ ¬ conv (G.erase a) (σ z) (τ z)) ∧
    (∃ z, VarOccurs z r₁.lhs ∧ ¬ conv (G.erase b) (σ z) (τ z)) := by
  obtain ⟨rfl, -, -, -⟩ :=
    obs_divides_clean_forces_same_rule hopt hno hv hdiv hr₁ hr₂ hal har hbl hbr hc₁ hc₂
  have hab : a ≠ b := (ObservedGroundFork.inside hdiv).2
  refine ⟨rfl, leastInconsistent_separates hno hv hopt.1 hr₁ hdiv.1 hdiv.2.1 hab hal har hbl hbr, ?_⟩
  obtain ⟨z, hz, hne⟩ :=
    leastInconsistent_separates hno hv hopt.1 hr₁ hdiv.2.1 hdiv.1 (Ne.symm hab) hbl hbr hal har
  exact ⟨z, hz, fun h => hne (conv.symm h)⟩

end ObservationBoundary.Meta.UniqueNormalization.RigidConsistentProjection
