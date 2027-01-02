import ObservationBoundary.Meta.Methods.OrientationClosure.OrientationBoundaryObject

set_option autoImplicit false

/-!
# From successor orientation to termination of all contextual steps

The counter observation can increase between extracted calls. A second
counter on the counter argument counts successors through inner base
calls as well. It ignores the first input of the wrapper. Every classified
expression supplies its own increasing recoding of this counter.
The accessibility proof uses only the two rules and the recoded measure.
-/
namespace ObservationBoundary.Methods.OrientationClosure.LinearCallComparison
open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.AttainedPairs
open ObservationBoundary.Methods.OrientationClosure.OrientationBoundaryObject
open ObservationBoundary.Meta.BoundaryGeneral.DirectMeasureGrammarClosure

variable {ν : Type} {e : MeasureExpr}

/-- The linear interpretation on terms. Its use in the rank is confined
to the counter argument of a marked call. -/
def linear : FreeTerm ν → Nat
  | .var _ => 0
  | .zero => 0
  | .succ t => linear t + 1
  | .wrap _ r => linear r
  | .recur b _ n => linear b + linear n

theorem linear_root {t u : FreeTerm ν} (h : RootStep t u) : linear u ≤ linear t := by
  cases h with
  | recurZero b s => exact Nat.le_refl _
  | recurSucc b s n => exact Nat.le_succ (linear b + linear n)

theorem linear_plug {t u : FreeTerm ν} (h : linear u ≤ linear t) (C : FreeContext ν) :
    linear (C.plug u) ≤ linear (C.plug t) := by
  induction C with
  | hole => exact h
  | succ C ih => exact Nat.succ_le_succ ih
  | wrapLeft => exact Nat.le_refl _
  | wrapRight _ _ ih => exact ih
  | recurBase _ _ n ih => exact Nat.add_le_add_right ih (linear n)
  | recurStep => exact Nat.le_refl _
  | recurCounter b _ _ ih => exact Nat.add_le_add_left ih (linear b)

theorem linear_context {t u : FreeTerm ν} (h : ContextStep t u) : linear u ≤ linear t := by
  cases h with
  | lift C h => exact linear_plug (linear_root h) C

/-- The original reading strictly compares the two marked calls. -/
theorem extracted_call (he : e ∈ orienters ν) (b s n : FreeTerm ν) :
    profileMeasure e.eval (.recur b s n) < profileMeasure e.eval (.recur b s (.succ n)) := by
  rw [orientationBoundary_eq] at he
  change PayloadBlind e.eval ∧ CounterStrict e.eval at he
  simp only [profileMeasure, counterObservation, payloadObservation, succPrefix]
  rw [Nat.add_right_comm (succPrefix n) 1 (counterObservation b)]
  exact he.2 _ _

/-- The original profile does not control the intermediate rewrites. -/
theorem inner_stop_rises :
    ∃ t u : FreeTerm Empty, ContextStep t u ∧
      counterObservation t = 0 ∧ counterObservation u = 1 ∧ linear t = linear u :=
  ⟨.recur .zero .zero (.recur (.succ .zero) .zero .zero),
   .recur .zero .zero (.succ .zero),
   ContextStep.lift (.recurCounter .zero .zero .hole) (.recurZero (.succ .zero) .zero),
   rfl, rfl, rfl⟩

def marked (e : MeasureExpr) (n : FreeTerm ν) : Nat := e.eval (linear n) 0

theorem decoder_strict (he : e ∈ orienters ν) : StrictMono (fun k => e.eval k 0) := by
  rw [orientationBoundary_eq] at he
  change PayloadBlind e.eval ∧ CounterStrict e.eval at he
  exact strictMono_nat_of_lt_succ (fun k => he.2 k 0)

theorem marked_weak (he : e ∈ orienters ν) {t u : FreeTerm ν} (h : ContextStep t u) :
    marked e u ≤ marked e t :=
  (decoder_strict he).monotone (linear_context h)

theorem marked_strict (he : e ∈ orienters ν) (n : FreeTerm ν) :
    marked e n < marked e (.succ n) :=
  decoder_strict he (Nat.lt_succ_self (linear n))

theorem linked_calls (he : e ∈ orienters ν) {n n' : FreeTerm ν}
    (h : Relation.ReflTransGen ContextStep n n') : marked e n' < marked e (.succ n) := by
  induction h with
  | refl => exact marked_strict he n
  | tail _ step ih => exact lt_of_le_of_lt (marked_weak he step) ih

private theorem realizes (ν : Type) (k : Nat) : ∃ t : FreeTerm ν, linear t = k := by
  induction k with
  | zero => exact ⟨.zero, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨.succ t, congrArg Nat.succ ht⟩

/-- The same class is characterized by comparison across every linked
call with arbitrary values in the payload coordinate at both ends.
The reverse implication only needs a zero-length link. -/
theorem orientation_iff_linked (ν : Type) (e : MeasureExpr) :
    e ∈ orienters ν ↔
      ∀ n n' : FreeTerm ν, Relation.ReflTransGen ContextStep n n' →
        ∀ p q : Nat, e.eval (linear n') q < e.eval (linear (.succ n)) p := by
  constructor
  · intro he n n' link p q
    have h := linked_calls he link
    rw [orientationBoundary_eq] at he
    change PayloadBlind e.eval ∧ CounterStrict e.eval at he
    rw [he.1 _ q 0, he.1 _ p 0]
    exact h
  · intro h b s n
    obtain ⟨t, ht⟩ := realizes ν (counterObservation (.wrap s (.recur b s n)))
    have d := h t t .refl (payloadObservation (.recur b s (.succ n)))
      (payloadObservation (.wrap s (.recur b s n)))
    change e.eval (linear t) _ < e.eval (linear t + 1) _ at d
    rw [ht, ← (successor_profile b s n).1] at d
    exact d

private inductive View : FreeTerm ν → FreeTerm ν → Prop
  | root {t u} : RootStep t u → View t u
  | succ {t u} : ContextStep t u → View (.succ t) (.succ u)
  | left {t u} (r) : ContextStep t u → View (.wrap t r) (.wrap u r)
  | right {t u} (s) : ContextStep t u → View (.wrap s t) (.wrap s u)
  | base {t u} (s n) : ContextStep t u → View (.recur t s n) (.recur u s n)
  | step {t u} (b n) : ContextStep t u → View (.recur b t n) (.recur b u n)
  | counter {t u} (b s) : ContextStep t u → View (.recur b s t) (.recur b s u)

private theorem view {t u : FreeTerm ν} (h : ContextStep t u) : View t u := by
  cases h with
  | lift C h =>
    cases C with
    | hole => exact .root h
    | succ c => exact .succ (.lift c h)
    | wrapLeft c r => exact .left r (.lift c h)
    | wrapRight s c => exact .right s (.lift c h)
    | recurBase c s n => exact .base s n (.lift c h)
    | recurStep b c n => exact .step b n (.lift c h)
    | recurCounter b s c => exact .counter b s (.lift c h)

private abbrev Safe (t : FreeTerm ν) := Acc (fun u v => ContextStep v u) t

private theorem safe_succ {t : FreeTerm ν} (h : Safe t) : Safe (.succ t) := by
  induction h with
  | intro t _ ih =>
    constructor
    intro u hu
    cases view hu with
    | root hr => cases hr
    | succ hs => exact ih _ hs

private theorem safe_wrap {s r : FreeTerm ν} (hs : Safe s) (hr : Safe r) :
    Safe (.wrap s r) := by
  induction hs generalizing r with
  | intro s _ si =>
    induction hr with
    | intro r rr ri =>
      constructor
      intro u hu
      cases view hu with
      | root h => cases h
      | left _ h => exact si _ h (.intro _ rr)
      | right _ h => exact ri _ h

private theorem safe_below_succ {n : FreeTerm ν} (hn : Safe (.succ n)) : Safe n := by
  generalize h : FreeTerm.succ n = t at hn
  induction hn generalizing n with
  | intro t _ ih =>
    subst t
    constructor
    intro m hm
    exact ih _ (ContextStep.outer hm (.succ .hole)) rfl

/-- Weak descent under arbitrary contexts and strict descent at the
marked pair suffice for closure of accessibility under the recursor. -/
private theorem safe_call (r : FreeTerm ν → Nat)
    (weak : ∀ {t u}, ContextStep t u → r u ≤ r t)
    (strict : ∀ n, r n < r (.succ n)) {b s n : FreeTerm ν}
    (hb : Safe b) (hs : Safe s) (hn : Safe n) : Safe (.recur b s n) := by
  suffices aux : ∀ k, ∀ b s n : FreeTerm ν, Safe b → Safe s → Safe n → r n = k →
      Safe (.recur b s n) from aux _ _ _ _ hb hs hn rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k lower =>
    intro b s n ab as' an eq
    induction ab generalizing s n with
    | intro b bnext bi =>
      induction as' generalizing n with
      | intro s snext si =>
        induction an with
        | intro n nnext ni =>
          constructor
          intro u hu
          cases view hu with
          | root h =>
            cases h with
            | recurZero => exact .intro _ bnext
            | recurSucc b s n =>
              exact safe_wrap (.intro _ snext)
                (lower (r n) (eq ▸ strict n) b s n (.intro _ bnext)
                  (.intro _ snext) (safe_below_succ (.intro _ nnext)) rfl)
          | base _ _ h => exact bi _ h s n (.intro _ snext) (.intro _ nnext) eq
          | step _ _ h => exact si _ h n (.intro _ nnext) eq
          | counter _ _ h =>
            have le := weak h
            rw [eq] at le
            rcases le.eq_or_lt with same | lt
            · exact ni _ h same
            · exact lower _ lt _ _ _ (.intro _ bnext) (.intro _ snext) (nnext _ h) rfl

/-- The term relation includes every one-hole context, including both
copies of s. The proof depends on the supplied weak and strict laws. -/
theorem termination_of_marked_rank (r : FreeTerm ν → Nat)
    (weak : ∀ {t u}, ContextStep t u → r u ≤ r t)
    (strict : ∀ n, r n < r (.succ n)) :
    WellFounded (fun u t : FreeTerm ν => ContextStep t u) := by
  constructor
  intro t
  induction t with
  | var x => constructor; intro u h; cases view h with | root a => cases a
  | zero => constructor; intro u h; cases view h with | root a => cases a
  | succ t ih => exact safe_succ ih
  | wrap s t a b => exact safe_wrap a b
  | recur b s n a d c => exact safe_call r weak strict a d c

theorem termination_from_orientation (he : e ∈ orienters ν) :
    WellFounded (fun u t : FreeTerm ν => ContextStep t u) :=
  termination_of_marked_rank (marked e) (marked_weak he) (marked_strict he)

theorem termination_from_counter (ν : Type) :
    WellFounded (fun u t : FreeTerm ν => ContextStep t u) :=
  termination_from_orientation (counter_mem_orienters ν)

end ObservationBoundary.Methods.OrientationClosure.LinearCallComparison
