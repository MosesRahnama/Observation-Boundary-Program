import ObservationBoundary.Meta.Methods.OrientationClosure.LinearCallComparison
import ObservationBoundary.Meta.Methods.OrientationClosure.StoppingStepBoundary

set_option autoImplicit false

/-!
# A new-call criterion for every rule relation headed by the recursor

The root relation is arbitrary, including infinite and nondeterministic
relations. A link first rewrites the arguments, contracts the head once,
and selects a call in the result. Calls already present inside an
argument immediately before contraction need no separate comparison.
-/

namespace ObservationBoundary.Methods.OrientationClosure.NewCallCriterion
open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open Relation

abbrev Rules (ν : Type) := FreeTerm ν → FreeTerm ν → FreeTerm ν → FreeTerm ν → Prop

variable {ν : Type} {R : Rules ν}

inductive Step (R : Rules ν) : FreeTerm ν → FreeTerm ν → Prop where
  | head {a b c t} : R a b c t → Step R (.recur a b c) t
  | succ {t u} : Step R t u → Step R (.succ t) (.succ u)
  | left {t u} (s) : Step R t u → Step R (.wrap t s) (.wrap u s)
  | right {t u} (s) : Step R t u → Step R (.wrap s t) (.wrap s u)
  | first {t u} (b c) : Step R t u → Step R (.recur t b c) (.recur u b c)
  | second {t u} (a c) : Step R t u → Step R (.recur a t c) (.recur a u c)
  | third {t u} (a b) : Step R t u → Step R (.recur a b t) (.recur a b u)

def Below (u t : FreeTerm ν) : Prop := ∃ C : FreeContext ν, C.plug u = t

theorem Below.refl (t : FreeTerm ν) : Below t t := ⟨.hole, rfl⟩

theorem Below.trans {u t s : FreeTerm ν} (h : Below u t) (k : Below t s) : Below u s := by
  obtain ⟨C,rfl⟩ := h
  obtain ⟨D,rfl⟩ := k
  exact ⟨D.comp C, D.plug_comp C u⟩

theorem Step.outer {t u : FreeTerm ν} (h : Step R t u) (C : FreeContext ν) :
    Step R (C.plug t) (C.plug u) := by
  induction C with
  | hole => exact h
  | succ _ ih => exact .succ ih
  | wrapLeft _ s ih => exact .left s ih
  | wrapRight s _ ih => exact .right s ih
  | recurBase _ b c ih => exact .first b c ih
  | recurStep a _ c ih => exact .second a c ih
  | recurCounter a b _ ih => exact .third a b ih

abbrev Path (R : Rules ν) := ReflTransGen (Step R)

def Inherited (a b c t : FreeTerm ν) := Below t a ∨ Below t b ∨ Below t c

inductive Link (R : Rules ν) : FreeTerm ν → FreeTerm ν → Prop where
  | make {a b c a' b' c' t x y z} (pa : Path R a a') (pb : Path R b b') (pc : Path R c c')
      (rule : R a' b' c' t) (occurs : Below (.recur x y z) t)
      (fresh : ¬ Inherited a' b' c' (.recur x y z)) :
      Link R (.recur a b c) (.recur x y z)

abbrev Back (S : FreeTerm ν → FreeTerm ν → Prop) := fun u t => S t u
abbrev Safe (R : Rules ν) := Acc (Back (Step R))

theorem lift_path {a b : FreeTerm ν} (h : Path R a b) (C : FreeContext ν) :
    Path R (C.plug a) (C.plug b) := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact .tail ih (st.outer C)

theorem descend {a b t : FreeTerm ν} (h : Path R a b) (last : Step R b t) :
    TransGen (Back (Step R)) t a := by
  induction h generalizing t with
  | refl => exact .single last
  | tail _ st ih => exact .head last (ih st)

theorem simulate {t u v : FreeTerm ν} (h : Link R t u) (inc : Below t v) :
    ∃ w, TransGen (Back (Step R)) w v ∧ Below u w := by
  obtain ⟨C,rfl⟩ := inc
  cases h with
  | @make a b c a' b' c' out x y z pa pb pc rule occurs _ =>
    have pre : Path R (.recur a b c) (.recur a' b' c') :=
      (lift_path pa (.recurBase .hole b c)).trans
        ((lift_path pb (.recurStep a' .hole c)).trans
          (lift_path pc (.recurCounter a' b' .hole)))
    exact ⟨C.plug out, descend (lift_path pre C) ((Step.head rule).outer C),
      occurs.trans ⟨C, rfl⟩⟩

theorem links_of_termination (h : WellFounded (Back (Step R))) :
    WellFounded (Back (Link R)) := by
  have aux : ∀ t : FreeTerm ν, ∀ u, Below u t → Acc (Back (Link R)) u := by
    intro t
    induction t using h.transGen.induction with
    | h t ih =>
      intro u inc
      constructor
      intro v link
      obtain ⟨w,hw,hwv⟩ := simulate link inc
      exact ih w hw v hwv
  exact ⟨fun t => aux t t (Below.refl _)⟩

theorem safe_below {t u : FreeTerm ν} (h : Safe R t) (inc : Below u t) : Safe R u := by
  induction h generalizing u with
  | intro t _ ih =>
    obtain ⟨C,rfl⟩ := inc
    constructor
    intro v hv
    exact ih _ (Step.outer hv C) ⟨C, rfl⟩

private theorem safe_succ {t : FreeTerm ν} (h : Safe R t) : Safe R (.succ t) := by
  induction h with
  | intro t _ ih =>
    constructor
    intro u hu
    cases hu with
    | succ hs => exact ih _ hs

private theorem safe_wrap {s t : FreeTerm ν} (hs : Safe R s) (ht : Safe R t) :
    Safe R (.wrap s t) := by
  induction hs generalizing t with
  | intro s _ si =>
    induction ht with
    | intro t tn ti =>
      constructor
      intro u hu
      cases hu with
      | left _ h => exact si _ h (.intro _ tn)
      | right _ h => exact ti _ h

def Protected (R : Rules ν) (t : FreeTerm ν) := ∀ a b c, t = .recur a b c →
  Safe R a → Safe R b → Safe R c → Safe R t

theorem assemble (t : FreeTerm ν) (h : ∀ u, Below u t → Protected R u) : Safe R t := by
  induction t with
  | var => constructor; intro u hu; cases hu
  | zero => constructor; intro u hu; cases hu
  | succ s ih =>
    exact safe_succ (ih fun u inc => h u (inc.trans ⟨.succ .hole, rfl⟩))
  | wrap s t ih it =>
    exact safe_wrap (ih fun u inc => h u (inc.trans ⟨.wrapLeft .hole t, rfl⟩))
      (it fun u inc => h u (inc.trans ⟨.wrapRight s .hole, rfl⟩))
  | recur a b c ia ib ic =>
    exact h _ (Below.refl _) a b c rfl
      (ia fun u inc => h u (inc.trans ⟨.recurBase .hole b c, rfl⟩))
      (ib fun u inc => h u (inc.trans ⟨.recurStep a .hole c, rfl⟩))
      (ic fun u inc => h u (inc.trans ⟨.recurCounter a b .hole, rfl⟩))

theorem safe_call {a b c : FreeTerm ν} (ha : Safe R a) (hb : Safe R b) (hc : Safe R c)
    (ih : ∀ t, Link R (.recur a b c) t → Protected R t) : Safe R (.recur a b c) := by
  induction ha generalizing b c with
  | intro a an ai =>
    induction hb generalizing c with
    | intro b bn bi =>
      induction hc with
      | intro c cn ci =>
        constructor
        intro t h
        cases h with
        | head rule =>
          apply assemble
          intro u hu x y z eq
          subst u
          by_cases old : Inherited a b c (.recur x y z)
          · intro _ _ _
            rcases old with h | h | h
            · exact safe_below (.intro _ an) h
            · exact safe_below (.intro _ bn) h
            · exact safe_below (.intro _ cn) h
          · exact ih _ (.make .refl .refl .refl rule hu old) x y z rfl
        | first _ _ step =>
          apply ai _ step (.intro _ bn) (.intro _ cn)
          intro u link
          apply ih
          cases link with
          | make pa pb pc rule occ fresh =>
            exact .make (.head step pa) pb pc rule occ fresh
        | second _ _ step =>
          apply bi _ step (.intro _ cn)
          intro u link
          apply ih
          cases link with
          | make pa pb pc rule occ fresh =>
            exact .make pa (.head step pb) pc rule occ fresh
        | third _ _ step =>
          apply ci _ step
          intro u link
          apply ih
          cases link with
          | make pa pb pc rule occ fresh =>
            exact .make pa pb (.head step pc) rule occ fresh

theorem termination_of_links (h : WellFounded (Back (Link R))) :
    WellFounded (Back (Step R)) := by
  have p : ∀ t, Protected R t := by
    intro t
    induction t using h.induction with
    | h t ih =>
      intro a b c eq ha hb hc
      subst t
      exact safe_call ha hb hc ih
  exact ⟨fun t => assemble t (fun u _ => p u)⟩

theorem termination_iff_new_calls (R : Rules ν) :
    WellFounded (Back (Step R)) ↔ WellFounded (Back (Link R)) :=
  ⟨links_of_termination, termination_of_links⟩

/-- The head may produce itself. Inheritance tests only the arguments. -/
def repeatHead (ν : Type) : Rules ν := fun a b c t => t = .wrap b (.recur a b c)

theorem empty_has_no_call (ν : Type) :
    ¬ Below (.recur .zero .zero .zero) (.zero : FreeTerm ν) := by
  rintro ⟨C,h⟩
  cases C <;> cases h

theorem repeat_fails (ν : Type) : ¬ WellFounded (Back (Step (repeatHead ν))) := by
  intro h
  have bad : Link (repeatHead ν) (.recur .zero .zero .zero) (.recur .zero .zero .zero) :=
    .make .refl .refl .refl rfl ⟨.wrapRight .zero .hole, rfl⟩
      (fun h => h.elim (empty_has_no_call ν)
        (fun k => k.elim (empty_has_no_call ν) (empty_has_no_call ν)))
  have aux : ∀ t : FreeTerm ν, ¬ Link (repeatHead ν) t t := by
    intro t
    induction t using (links_of_termination h).induction with
    | h t ih => exact fun self => ih t self self
  exact aux _ bad

def original (ν : Type) : Rules ν := fun a b c t => RootStep (.recur a b c) t

theorem original_step {t u : FreeTerm ν} :
    Step (original ν) t u ↔ ContextStep t u := by
  constructor
  · intro st
    induction st with
    | head rule => exact rootStep_contextStep rule
    | succ _ ih => exact ih.outer (.succ .hole)
    | left s _ ih => exact ih.outer (.wrapLeft .hole s)
    | right s _ ih => exact ih.outer (.wrapRight s .hole)
    | first b c _ ih => exact ih.outer (.recurBase .hole b c)
    | second a c _ ih => exact ih.outer (.recurStep a .hole c)
    | third a b _ ih => exact ih.outer (.recurCounter a b .hole)
  · rintro ⟨C,h⟩
    apply Step.outer _ C
    cases h with
    | recurZero => exact .head (RootStep.recurZero _ _)
    | recurSucc => exact .head (RootStep.recurSucc _ _ _)

theorem original_iff (ν : Type) :
    WellFounded (Back (ContextStep (ν := ν))) ↔ WellFounded (Back (Link (original ν))) := by
  have eq : Step (original ν) = ContextStep := by
    funext t u
    exact propext original_step
  rw [← eq]
  exact termination_iff_new_calls _

theorem original_shape {a b c x y z : FreeTerm ν}
    (h : Link (original ν) (.recur a b c) (.recur x y z)) :
    ReflTransGen ContextStep a x ∧ ReflTransGen ContextStep b y ∧
    ReflTransGen ContextStep c (.succ z) := by
  have castPath {m n : FreeTerm ν} (p : Path (original ν) m n) :
      ReflTransGen ContextStep m n := by
    induction p with
    | refl => exact .refl
    | tail _ s ih => exact .tail ih (original_step.mp s)
  cases h with
  | @make _ _ _ a' b' c' out _ _ _ pa pb pc rule occurs fresh =>
    unfold original at rule
    cases rule with
    | recurZero => exact False.elim (fresh (.inl occurs))
    | recurSucc _ _ n =>
      obtain ⟨C,eq⟩ := occurs
      cases C with
      | wrapLeft D t =>
        have eq' := (FreeTerm.wrap.inj eq).1
        exact False.elim (fresh (.inr (.inl ⟨D,eq'⟩)))
      | wrapRight s D =>
        have e := (FreeTerm.wrap.inj eq).2
        cases D with
        | hole =>
          change FreeTerm.recur x y z = FreeTerm.recur a' b' n at e
          cases e
          exact ⟨castPath pa,castPath pb,castPath pc⟩
        | recurBase E _ _ =>
          exact False.elim (fresh (.inl ⟨E,(FreeTerm.recur.inj e).1⟩))
        | recurStep _ E _ =>
          exact False.elim (fresh (.inr (.inl ⟨E,(FreeTerm.recur.inj e).2.1⟩)))
        | recurCounter _ _ E =>
          exact False.elim (fresh (.inr (.inr ⟨.succ E, congrArg FreeTerm.succ
            (FreeTerm.recur.inj e).2.2⟩)))
        | _ => cases e
      | _ => cases eq

/-- A context cannot decrease the size of its argument. -/
theorem below_size {x t : FreeTerm ν} (h : Below x t) :
    StoppingStepBoundary.termSize x ≤ StoppingStepBoundary.termSize t := by
  obtain ⟨C,rfl⟩ := h
  induction C <;> simp only [FreeContext.plug, StoppingStepBoundary.termSize] <;> omega

theorem original_link {a b c x y z : FreeTerm ν}
    (pa : ReflTransGen ContextStep a x) (pb : ReflTransGen ContextStep b y)
    (pc : ReflTransGen ContextStep c (.succ z)) :
    Link (original ν) (.recur a b c) (.recur x y z) := by
  have castPath {m n : FreeTerm ν} (p : ReflTransGen ContextStep m n) :
      Path (original ν) m n := by
    induction p with
    | refl => exact .refl
    | tail _ s ih => exact .tail ih (original_step.mpr s)
  refine .make (castPath pa) (castPath pb) (castPath pc)
    (RootStep.recurSucc x y z) ⟨.wrapRight y .hole, rfl⟩ ?_
  have pos (t : FreeTerm ν) : 0 < StoppingStepBoundary.termSize t := by
    cases t <;> simp only [StoppingStepBoundary.termSize] <;> omega
  have hx := pos x
  rintro (h|h|h) <;> have hle := below_size h <;>
    simp only [StoppingStepBoundary.termSize] at hle <;> omega

theorem exact_links (a b c x y z : FreeTerm ν) :
    Link (original ν) (.recur a b c) (.recur x y z) ↔
      ReflTransGen ContextStep a x ∧ ReflTransGen ContextStep b y ∧
      ReflTransGen ContextStep c (.succ z) :=
  ⟨original_shape, fun h => original_link h.1 h.2.1 h.2.2⟩

end ObservationBoundary.Methods.OrientationClosure.NewCallCriterion

#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Rules
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Step
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Below
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Below.refl
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Below.trans
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Step.outer
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Path
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Inherited
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Link
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Back
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Safe
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.lift_path
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.descend
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.simulate
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.links_of_termination
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.safe_below
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.Protected
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.assemble
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.safe_call
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.termination_of_links
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.termination_iff_new_calls
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.repeatHead
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.empty_has_no_call
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.repeat_fails
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.original
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.original_step
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.original_iff
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.original_shape
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.below_size
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.original_link
#print axioms ObservationBoundary.Methods.OrientationClosure.NewCallCriterion.exact_links
