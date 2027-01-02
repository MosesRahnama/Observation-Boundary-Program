import ObservationBoundary.Test.SubtermCongruenceClosureReach
import ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting
import ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages

set_option autoImplicit false

namespace ObservationBoundary.Test.FiniteGroundStagesReach

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure
open ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages
open ObservationBoundary.Test.SubtermCongruenceClosureReach

def h (x : T) : T := .app 5 [x]
def midL : Entry := ⟨h (atom 0),g (atom 6),rfl⟩
def midR : Entry := ⟨h (atom 1),g (atom 7),rfl⟩
def inner : Entry := ⟨atom 6, atom 7, rfl⟩
def via : Rules := [midL,midR,inner]

theorem any_support_test (R G : Rules) :
    presentsB R G = true ↔ GroundTraceNesting.Support R G ∧ conv G (atom 0) (atom 1) :=
  presents_iff

theorem any_bad_support (R G : Rules) (h : acceptSupport R G = true) : ¬ UNconv R :=
  FiniteGroundStages.contradiction h

theorem complete_on_ground (G : Rules) (cl : ClosedRules G) :
    same G (atom 0) (atom 1) = true ↔ conv G (atom 0) (atom 1) :=
  same_conv cl (first _) (second _)

theorem shifted_equation : same shifted (atom 0) (atom 1) = true := same_iff.mpr inside

theorem no_missing_step (G : Rules) :
    stage G ((bank G).length + 1) = stage G (bank G).length := stable _

theorem mediated_merge : stage via 1 midL.lhs = stage via 1 midR.lhs := by
  have l := root_equal via 1 (r := midL) (by simp [via])
  have r := root_equal via 1 (r := midR) (by simp [via])
  have eq := root_equal via 0 (r := inner) (by simp [via])
  have base : stage via 0 (atom 6) = stage via 0 (atom 7) := eq
  have ml := (sides (G := via) (r := midL) (by simp [via])).2
  have mr := (sides (G := via) (r := midR) (by simp [via])).2
  have m := link_equal via 0 (f := 3) (xs := [atom 6]) (ys := [atom 7])
    ml mr (by simp [base])
  exact l.trans (m.trans r.symm)

def collapse : SymbolInterp Nat Bool where
  op
    | 1,[] => true
    | _,_ => false

theorem valid : collapse.RulesHold via := by
  intro r hr ρ
  simp only [via,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> rfl

theorem ground : ClosedRules via := by
  intro r hr
  simp only [via,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;>
    simp [midL,midR,inner,g,h,atom,Ground,varOccurs_iff_mem_varOccurrences,Term.varOccurrences]

theorem forever_apart (n : Nat) : stage via n (atom 0) ≠ stage via n (atom 1) := by
  intro eq
  have p := sound ground (stage_sound via n _ _ eq)
  have bad := SymbolInterp.eval_eq_of_conv valid p (fun _ => false)
  cases bad

theorem starts_apart : stage via 0 midL.lhs ≠ stage via 0 midR.lhs := by
  decide

theorem legitimate : NonOmegaOverlapping via ∧ DistinguishingExtension.Legal via := by
  constructor
  · intro a ma b mb q sub _ un
    have eq := eq_of_ground_omegaUnifiable ((ground _ ma).1.subterm sub) (ground _ mb).1 un
    subst q
    have m := (mem_subterms_iff _).mpr sub
    simp only [via,List.mem_cons,List.not_mem_nil,or_false] at ma mb
    rcases ma with rfl|rfl|rfl <;> rcases mb with rfl|rfl|rfl <;>
      simp [midL,midR,inner,h,atom] at m ⊢
  · exact fun r hr x h => ((ground r hr).2 _ h).elim

end ObservationBoundary.Test.FiniteGroundStagesReach

#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Key
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Pairs
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.classesOf
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse_eq
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merge
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Sound
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Good
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.tail_good
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse_sound
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merged_sound
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.retains
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.identifies
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse_subset
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merge_subset
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merge_progress
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.roots
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.good_roots
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.enabled
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.links
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.link_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.args_eq
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.good_links
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stage
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stage_sound
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.root_equal
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.link_equal
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.decreases
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stays
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stationary
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stable
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.lists_match
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.saturated
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Table
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.combine
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.combine_eq
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.batch
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.batch_eq
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.computed
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.computed_eq
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.same
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.same_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.same_conv
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.supportedBy
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.supported_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.presentsB
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.presents_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.acceptSupport
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.acceptance
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.contradiction
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.support_of_path
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.class_iff
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.countAt
#check @ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.equalAt
#check @ObservationBoundary.Test.FiniteGroundStagesReach.h
#check @ObservationBoundary.Test.FiniteGroundStagesReach.midL
#check @ObservationBoundary.Test.FiniteGroundStagesReach.midR
#check @ObservationBoundary.Test.FiniteGroundStagesReach.inner
#check @ObservationBoundary.Test.FiniteGroundStagesReach.via
#check @ObservationBoundary.Test.FiniteGroundStagesReach.any_support_test
#check @ObservationBoundary.Test.FiniteGroundStagesReach.any_bad_support
#check @ObservationBoundary.Test.FiniteGroundStagesReach.complete_on_ground
#check @ObservationBoundary.Test.FiniteGroundStagesReach.shifted_equation
#check @ObservationBoundary.Test.FiniteGroundStagesReach.no_missing_step
#check @ObservationBoundary.Test.FiniteGroundStagesReach.mediated_merge
#check @ObservationBoundary.Test.FiniteGroundStagesReach.collapse
#check @ObservationBoundary.Test.FiniteGroundStagesReach.valid
#check @ObservationBoundary.Test.FiniteGroundStagesReach.ground
#check @ObservationBoundary.Test.FiniteGroundStagesReach.forever_apart
#check @ObservationBoundary.Test.FiniteGroundStagesReach.starts_apart
#check @ObservationBoundary.Test.FiniteGroundStagesReach.legitimate

#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Key
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Pairs
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.classesOf
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merge
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Good
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.tail_good
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse_sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merged_sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.retains
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.identifies
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.fuse_subset
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merge_subset
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.merge_progress
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.roots
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.good_roots
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.enabled
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.links
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.link_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.args_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.good_links
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stage
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stage_sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.root_equal
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.link_equal
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.decreases
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stays
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stationary
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.stable
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.lists_match
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.saturated
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.Table
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.combine
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.combine_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.batch
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.batch_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.computed
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.computed_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.same
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.same_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.same_conv
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.supportedBy
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.supported_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.presentsB
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.presents_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.acceptSupport
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.acceptance
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.contradiction
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.support_of_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.class_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.countAt
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages.equalAt
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.h
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.midL
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.midR
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.inner
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.via
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.any_support_test
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.any_bad_support
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.complete_on_ground
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.shifted_equation
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.no_missing_step
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.mediated_merge
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.collapse
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.valid
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.ground
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.forever_apart
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.starts_apart
#print axioms ObservationBoundary.Test.FiniteGroundStagesReach.legitimate
