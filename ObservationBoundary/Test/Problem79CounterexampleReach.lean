/-
Copyright (c) 2027 Moses Rahnama. All rights reserved.
Source-available. The repository license governs use.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.UniqueNormalization.Problem79Ranked
import ObservationBoundary.Meta.UniqueNormalization.Problem79Support

set_option autoImplicit false

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.Problem79
open DistinguishingExtension

example : ¬ AllUnique Nat Nat := problem79

example : ∀ r ∈ system, ∀ s ∈ system, ∀ q, Subterm q r.lhs → q.isApp = true →
    InfiniteOmegaUnifiable q s.lhs → r = s ∧ q = r.lhs := infinite_nonoverlap

example : NonOmegaOverlapping system ∧ Legal system ∧ ¬ UNconv system ∧ ¬ UNred system :=
  failure

example : StepStar system (swap seed seed) zero ∧ StepStar system (swap seed seed) one :=
  fork

example : NormalForm system zero ∧ NormalForm system one ∧ zero ≠ one ∧ conv system zero one :=
  ⟨normal_zero,normal_one,distinct,endpoints⟩

example : ∀ r ∈ system, Term.ArityCorrect arity r.lhs ∧ Term.ArityCorrect arity r.rhs := ranked

example : BinaryChoice.rules.length = 2 := rfl

example : ∀ s t, StepStar BinaryChoice.rules (BinaryChoice.chooser s t) s ∧
    StepStar BinaryChoice.rules (BinaryChoice.chooser s t) t := BinaryChoice.arbitrary_pair

example : NonOmegaOverlapping BinaryChoice.rules ∧ Legal BinaryChoice.rules ∧
    ¬ UNconv BinaryChoice.rules ∧ ¬ UNred BinaryChoice.rules := BinaryChoice.failure

example : ∀ r ∈ BinaryChoice.rules, ∀ s ∈ BinaryChoice.rules, ∀ q,
    Subterm q r.lhs → q.isApp = true → InfiniteOmegaUnifiable q s.lhs →
    r = s ∧ q = r.lhs := BinaryChoice.infinite_nonoverlap

example : ¬ Consistent BinaryChoice.rules := BinaryChoice.inconsistent

example : ∀ r ∈ BinaryChoice.rules, Term.ArityCorrect BinaryChoice.arity r.lhs ∧
    Term.ArityCorrect BinaryChoice.arity r.rhs := BinaryChoice.ranked

example : five.length = 5 := rfl

example : FiniteGroundStages.acceptSupport system five = true := check_five

example : GroundSupportShift.Least system five := least_five

example : ∀ {G}, GroundSupportShift.Presents system G → 5 ≤ G.length := min_length

example {α β : Type*} {R : TRS α β} {h : α → Nat → Nat} :
    NonOmegaOverlapping R → Legal R → ObserverFusion.Ordered h R → UNconv R ∧ UNred R :=
  ObserverFusion.unique

example {R G} :
    FiniteGroundStages.acceptSupport R G = true → ObserverFusion.InternalCycle R :=
  ObserverFusion.cycle_of_accepted

example : BinarySignature.rules.length = 2 := rfl

example : NonOmegaOverlapping BinarySignature.rules ∧ Legal BinarySignature.rules ∧
    ¬ UNconv BinarySignature.rules ∧ ¬ UNred BinarySignature.rules :=
  BinarySignature.failure

example : ∀ r ∈ BinarySignature.rules, ∀ s ∈ BinarySignature.rules, ∀ q,
    Subterm q r.lhs → q.isApp = true → InfiniteOmegaUnifiable q s.lhs →
    r = s ∧ q = r.lhs := BinarySignature.infinite_nonoverlap

example : ∀ s t, StepStar BinarySignature.rules (BinarySignature.chooser s t) s ∧
    StepStar BinarySignature.rules (BinarySignature.chooser s t) t :=
  BinarySignature.arbitrary_pair

example : NormalForm BinarySignature.rules zero ∧
    NormalForm BinarySignature.rules BinarySignature.unitTree ∧ zero ≠ BinarySignature.unitTree :=
  ⟨BinarySignature.normal_zero,BinarySignature.normal_one,BinarySignature.distinct⟩

example : ¬ Consistent BinarySignature.rules := BinarySignature.inconsistent

example : ∀ r ∈ BinarySignature.rules, Term.ArityCorrect BinarySignature.arity r.lhs ∧
    Term.ArityCorrect BinarySignature.arity r.rhs := BinarySignature.ranked

example : Ranked.basicGround (swap seed seed) ∧
    Relation.ReflTransGen (Ranked.Inside system Ranked.basicGround) (swap seed seed) zero ∧
    Relation.ReflTransGen (Ranked.Inside system Ranked.basicGround) (swap seed seed) one :=
  ⟨Ranked.basic_reduct (.refl _ _), Ranked.inside_path fork.1 (fun _ => Ranked.basic_reduct),
    Ranked.inside_path fork.2 (fun _ => Ranked.basic_reduct)⟩

example : Ranked.PathN system 11 (swap seed seed) zero ∧ Ranked.PathN system 9 (swap seed seed) one :=
  Ranked.basic_lengths

example : ∀ s t, Ranked.PathN BinaryChoice.rules 39 (BinaryChoice.chooser s t) s ∧
    Ranked.PathN BinaryChoice.rules 33 (BinaryChoice.chooser s t) t := Ranked.six_lengths

example : ∀ s t, Ranked.PathN BinarySignature.rules 39 (BinarySignature.chooser s t) s ∧
    Ranked.PathN BinarySignature.rules 33 (BinarySignature.chooser s t) t := Ranked.binary_lengths

example {α β : Type*} {P : RuleFamily α β} :
    (∀ S, RuleFamily.FinitePart P S → ∃ h, ObserverFusion.Ordered h S) ↔
    ¬ ObserverFusion.RecurringCall P := ObserverFusion.levels_iff

example {α β : Type*} {P : RuleFamily α β} :
    RuleFamily.NonOmegaOverlapping P → VariableReduction.LegalFamily P →
    ¬ RuleFamily.UNconv P → ObserverFusion.RecurringCall P := ObserverFusion.cycle_of_failure

example {α β : Type*} {P : RuleFamily α β} :
    RuleFamily.NonOmegaOverlapping P → VariableReduction.LegalFamily P →
    (∀ S, RuleFamily.FinitePart P S → ∃ h, ObserverFusion.Ordered h S) →
      RuleFamily.UNconv P ∧ ObserverFusion.FamilyUNred P := ObserverFusion.family_both

#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Entry
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.one
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.seed
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.test
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.swap
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.diagRule
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.offRule
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.swapRule
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.seedRule
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.system
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.diagonal_clash
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.same_symbol
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.no_constant_root
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.proper_constant
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.root_unique
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.nonoverlap
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.infinite_nonoverlap
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.legal
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.normal_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.normal_one
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.distinct
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.arity
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.ranked
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.bind
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.diagonal
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.off_diagonal
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.exchange
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.unfold_seed
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.to_one
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.to_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.seed_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.fork
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.endpoints
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.not_unred
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.not_unconv
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.failure
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.problem79
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.op
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.eqTest
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.aux
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.call
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.initial
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.body
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.firstRule
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.secondRule
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.rules
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.legal
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.arity
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.ranked
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.nonoverlap
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.infinite_nonoverlap
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.assign
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.left
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.right
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.take_second
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.expand_aux
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.diag
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.off
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.expand_initial
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.expand_call
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.to_one
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.to_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.initial_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.switch
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.fork
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.normal_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.normal_one
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.chooser
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.arbitrary_pair
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.all_convert
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.inconsistent
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.failure
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Routes
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.shift
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.old_key
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.old_shape
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.redirect
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.start
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Valid
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Valid.consistent
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.first_valid
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Minimal
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.smallest
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.same_shape_local
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.rigid_stop
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.merge_destination
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Split
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Split.symm
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.not_destination
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Sample
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.LostTest
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.lost_iff_split
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.loss
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.exit_of_split
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.top
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.top_shape
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.top_instance
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Exit
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.common_rule
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.both_needed
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.subterm_split
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Vertex
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.defect
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.cost
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Call
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.step
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Call.info
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Moves
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.vertices
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.forward
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.self_mem
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.forward_sub
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.min_vertex
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.recurring
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Arc
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.InternalCycle
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.moves_arc
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.moves_star
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.cycle_of_inconsistent
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.cycle_of_accepted
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.level
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.OrderedRule
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Ordered
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.level_nat
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.arc_decrease
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.no_cycle
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.rename_symbols
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.occurs_above
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.extend_order
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.number_order
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.variable_order
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.no_constants
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.unique_nat
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.unique
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.family
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.p
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.q
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.leftCall
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.rightCall
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.sameTest
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.five
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.ground_atom
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.ground_pair
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.supported
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.seed_p
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.equations
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.q_one
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.p_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.seed_equiv
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.flip_equiv
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.five_equiv
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.check_five
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.observer_failure
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.reversal_loss
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.tableD
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.tableF
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.interp
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.table_laws
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.needs_seed
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.repeated_swap
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.min_length
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.least_five
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.node
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.unitTree
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.pair
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.op
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.eqTest
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.aux
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.call
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.initial
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.body
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.firstRule
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.secondRule
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.rules
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.legal
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.arity
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.node_ranked
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.ranked
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.children
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.clash
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.Away
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.away_var
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.away_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.away_node
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.away_left
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.away_pair
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.shape_of_rule
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.nonoverlap
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.infinite_nonoverlap
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.assign
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.left
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.right
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.take_second
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.expand_aux
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.diag
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.off
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.expand_initial
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.expand_call
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.node_first
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.node_second
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.pair_first
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.pair_second
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.slot₁
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.slot₂
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.slot₄
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.slot₅
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.to_one
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.to_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.initial_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.switch
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.fork
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.normal_zero
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.normal_one
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.distinct
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.chooser
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.arbitrary_pair
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.all_convert
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.inconsistent
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.failure
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Within
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.anyVar
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.closed
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.var_iff
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.app_iff
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Within.ranked
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Within.ground
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Within.of_subterm
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.instantiate
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.RightSides
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.preserve_step
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.preserve_path
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.closed_reduct
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basic
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.right_basic
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basic_term
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basic_reduct
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.right_six
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_term
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_reduct
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_choice
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.right_binary
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary_term
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary_reduct
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary_choice
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.PathN
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.PathN.once
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.PathN.erase
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.PathN.join
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.PathN.arg
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basic_lengths
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.SixOp
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.diagonalTerm
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.control
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.runCall
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.baseTerm
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.switchTerm
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.chooseTerm
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.selectBody
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Simulation
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Simulation.lengths
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_simulation
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_lengths
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.left_pair
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.right_pair
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary_simulation
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary_lengths
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.ConstructorPatterns
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basic_patterns
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_patterns
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.collapse
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Inside
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.inside_path
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basicGround
#check @ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.ground_failure
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.symbolArity
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.FamilyEdge
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.RecurringCall
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.reached
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.height
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.level_height
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.monotone_back
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.height_ordered
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.family_path_mono
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.finite_levels
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.readLevel
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.read_level
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.path_part
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.levels_iff
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.cycle_of_failure
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.FamilyUNred
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.family_red
#check @ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.family_both

#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Entry
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.one
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.seed
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.test
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.swap
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.diagRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.offRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.swapRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.seedRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.system
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.diagonal_clash
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.same_symbol
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.no_constant_root
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.proper_constant
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.root_unique
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.nonoverlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.infinite_nonoverlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.normal_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.normal_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.distinct
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.arity
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.ranked
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.bind
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.diagonal
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.off_diagonal
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.exchange
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.unfold_seed
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.to_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.to_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.seed_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.fork
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.endpoints
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.not_unred
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.not_unconv
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.failure
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.problem79
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.op
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.eqTest
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.aux
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.call
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.initial
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.body
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.firstRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.secondRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.rules
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.arity
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.ranked
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.nonoverlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.infinite_nonoverlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.assign
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.left
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.right
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.take_second
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.expand_aux
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.diag
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.off
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.expand_initial
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.expand_call
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.to_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.to_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.initial_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.switch
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.fork
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.normal_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.normal_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.chooser
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.arbitrary_pair
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.all_convert
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.inconsistent
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice.failure
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Routes
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.shift
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.old_key
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.old_shape
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.redirect
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.start
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Valid
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Valid.consistent
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.first_valid
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Minimal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.smallest
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.same_shape_local
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.rigid_stop
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.merge_destination
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Split
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Split.symm
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.not_destination
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Sample
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.LostTest
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.lost_iff_split
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.loss
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.exit_of_split
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.top
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.top_shape
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.top_instance
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Exit
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.common_rule
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.both_needed
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.subterm_split
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Vertex
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.defect
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.cost
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Call
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.step
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Call.info
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Moves
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.vertices
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.forward
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.self_mem
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.forward_sub
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.min_vertex
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.recurring
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Arc
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.InternalCycle
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.moves_arc
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.moves_star
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.cycle_of_inconsistent
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.cycle_of_accepted
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.level
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.OrderedRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.Ordered
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.level_nat
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.arc_decrease
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.no_cycle
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.rename_symbols
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.occurs_above
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.extend_order
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.number_order
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.variable_order
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.no_constants
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.unique_nat
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.unique
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.family
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.p
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.q
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.leftCall
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.rightCall
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.sameTest
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.five
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.ground_atom
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.ground_pair
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.supported
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.seed_p
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.equations
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.q_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.p_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.seed_equiv
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.flip_equiv
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.five_equiv
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.check_five
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.observer_failure
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.reversal_loss
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.tableD
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.tableF
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.interp
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.table_laws
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.needs_seed
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.repeated_swap
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.min_length
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.least_five
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.node
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.unitTree
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.pair
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.op
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.eqTest
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.aux
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.call
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.initial
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.body
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.firstRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.secondRule
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.rules
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.arity
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.node_ranked
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.ranked
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.children
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.clash
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.Away
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.away_var
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.away_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.away_node
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.away_left
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.away_pair
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.shape_of_rule
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.nonoverlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.infinite_nonoverlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.assign
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.left
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.right
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.take_second
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.expand_aux
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.diag
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.off
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.expand_initial
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.expand_call
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.node_first
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.node_second
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.pair_first
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.pair_second
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.slot₁
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.slot₂
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.slot₄
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.slot₅
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.to_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.to_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.initial_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.switch
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.fork
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.normal_zero
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.normal_one
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.distinct
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.chooser
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.arbitrary_pair
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.all_convert
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.inconsistent
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature.failure
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Within
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.anyVar
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.closed
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.var_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.app_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Within.ranked
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Within.ground
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Within.of_subterm
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.instantiate
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.RightSides
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.preserve_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.preserve_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.closed_reduct
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basic
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.right_basic
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basic_term
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basic_reduct
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.right_six
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_term
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_reduct
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_choice
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.right_binary
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary_term
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary_reduct
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary_choice
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.PathN
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.PathN.once
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.PathN.erase
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.PathN.join
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.PathN.arg
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basic_lengths
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.SixOp
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.diagonalTerm
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.control
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.runCall
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.baseTerm
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.switchTerm
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.chooseTerm
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.selectBody
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Simulation
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Simulation.lengths
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_simulation
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_lengths
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.left_pair
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.right_pair
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary_simulation
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.binary_lengths
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.ConstructorPatterns
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basic_patterns
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.six_patterns
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.collapse
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.Inside
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.inside_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.basicGround
#print axioms ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked.ground_failure
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.symbolArity
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.FamilyEdge
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.RecurringCall
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.reached
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.height
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.level_height
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.monotone_back
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.height_ordered
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.family_path_mono
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.finite_levels
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.readLevel
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.read_level
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.path_part
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.levels_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.cycle_of_failure
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.FamilyUNred
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.family_red
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObserverFusion.family_both
