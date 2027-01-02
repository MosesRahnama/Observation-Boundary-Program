import ObservationBoundary.Meta.UniqueNormalization.ConfluencePolicies
import ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap
import ObservationBoundary.Meta.Methods.OrientationClosure.StoppingStepBoundary
import ObservationBoundary.Meta.Methods.OrientationClosure.LinearCallComparison

set_option autoImplicit false

/-!
# Two properties of the same position requests on different signatures

The guarded relation has eleven slots. The projected relation uses just
the six slots present on the free recursor. A mask still has eleven bits.
-/
namespace ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement
open ObservationBoundary.Meta.DistinctionBoundary.FullReplacementMap (Slot)
open ObservationBoundary.Methods.OrientationClosure.SchemaCore
open ObservationBoundary.Methods.OrientationClosure.AttainedPairs
open ObservationBoundary.Methods.OrientationClosure.StoppingStepBoundary
open ObservationBoundary.Methods.OrientationClosure.LinearCallComparison
open Relation (ReflTransGen)
variable {ν : Type} {P : Slot → Prop}

inductive Red (P : Slot → Prop) : FreeTerm ν → FreeTerm ν → Prop where
  | root {x y} : RootStep x y → Red P x y
  | succ {x y} : P .delta → Red P x y → Red P (.succ x) (.succ y)
  | left {x y} (b) : P .appL → Red P x y → Red P (.wrap x b) (.wrap y b)
  | right {x y} (a) : P .appR → Red P x y → Red P (.wrap a x) (.wrap a y)
  | base {x y} (s n) : P .recB → Red P x y → Red P (.recur x s n) (.recur y s n)
  | step {x y} (b n) : P .recS → Red P x y → Red P (.recur b x n) (.recur b y n)
  | clock {x y} (b s) : P .recN → Red P x y → Red P (.recur b s x) (.recur b s y)

abbrev Many (P : Slot → Prop) := ReflTransGen (Red (ν := ν) P)

def Joins (P : Slot → Prop) (u v : FreeTerm ν) : Prop :=
  ∃ w, Many P u w ∧ Many P v w

def FreeConfluent (ν : Type) (P : Slot → Prop) : Prop :=
  ∀ x y z : FreeTerm ν, Many P x y → Many P x z → Joins P y z

def Weight (t : FreeTerm ν) := counterObservation t + stopCount t

def Falls (ν : Type) (P : Slot → Prop) : Prop :=
  ∀ ⦃x y : FreeTerm ν⦄, Red P x y → Weight y < Weight x

def SpineOnly (P : Slot → Prop) : Prop :=
  ¬ P .delta ∧ ¬ P .appL ∧ ¬ P .recS ∧ ¬ P .recN

def Propagates (P : Slot → Prop) : Prop :=
  (P .recB → P .appR) ∧ (P .recS → P .appL) ∧
  (P .recS → P .appR) ∧ (P .recN → P .delta → P .appR)

theorem to_context {x y : FreeTerm ν} (h : Red P x y) : ContextStep x y := by
  induction h with
  | root h => exact rootStep_contextStep h
  | succ _ _ ih => exact ih.outer (.succ .hole)
  | left b _ _ ih => exact ih.outer (.wrapLeft .hole b)
  | right a _ _ ih => exact ih.outer (.wrapRight a .hole)
  | base s n _ _ ih => exact ih.outer (.recurBase .hole s n)
  | step b n _ _ ih => exact ih.outer (.recurStep b .hole n)
  | clock b s _ _ ih => exact ih.outer (.recurCounter b s .hole)

theorem termination (ν : Type) (P : Slot → Prop) :
    WellFounded (fun y x : FreeTerm ν => Red P x y) :=
  Subrelation.wf (fun {_ _} h => to_context h) (termination_from_counter ν)

theorem to_spine (ok : SpineOnly P) {x y : FreeTerm ν} (h : Red P x y) : SpineStep x y := by
  induction h with
  | root h => exact .root h
  | succ d _ _ => exact (ok.1 d).elim
  | left _ l _ _ => exact (ok.2.1 l).elim
  | right a _ _ ih => exact .wrapRight a ih
  | base s n _ _ ih => exact .recurBase s n ih
  | step _ _ t _ _ => exact (ok.2.2.1 t).elim
  | clock _ _ n _ _ => exact (ok.2.2.2 n).elim

def inner (ν : Type) : FreeTerm ν := .recur .zero .zero .zero

theorem inner_stop (P : Slot → Prop) (ν : Type) : Red P (inner ν) .zero :=
  .root (.recurZero _ _)

theorem falls_iff (ν : Type) (P : Slot → Prop) : Falls ν P ↔ SpineOnly P := by
  constructor
  · intro h
    have st := inner_stop P ν
    refine ⟨fun d => ?_, fun l => ?_, fun t => ?_, fun n => ?_⟩
    · exact Nat.lt_irrefl 0 (h (.succ d st))
    · exact Nat.lt_irrefl 0 (h (.left .zero l st))
    · exact Nat.lt_irrefl 1 (h (.step .zero .zero t st))
    · exact Nat.lt_irrefl 1 (h (.clock .zero .zero n st))
  · intro ok x y red
    exact Nat.lt_of_succ_le (counter_add_stopCount_spine (to_spine ok red)).le

theorem unit_iff (ν : Type) (P : Slot → Prop) :
    (∀ x y : FreeTerm ν, Red P x y → Weight y + 1 = Weight x) ↔ SpineOnly P := by
  refine ⟨fun h => (falls_iff ν P).mp ?_, fun ok _ _ r => counter_add_stopCount_spine (to_spine ok r)⟩
  exact fun _ _ r => Nat.lt_of_succ_le (h _ _ r).le

theorem root_peak (ok : Propagates P) {a b c : FreeTerm ν}
    (h : RootStep a b) (k : Red P a c) : Joins P b c := by
  cases h with
  | recurZero b s =>
    cases k with
    | root h => cases h; exact ⟨_,.refl,.refl⟩
    | base _ _ _ h => exact ⟨_,.single h,.single (.root (.recurZero _ _))⟩
    | step => exact ⟨_,.refl,.single (.root (.recurZero _ _))⟩
    | clock _ _ _ h => cases h with | root hr => cases hr
  | recurSucc b s n =>
    cases k with
    | root h => cases h; exact ⟨_,.refl,.refl⟩
    | base _ _ hb h =>
      exact ⟨_,.single (.right _ (ok.1 hb) (.base _ _ hb h)),.single (.root (.recurSucc _ _ _))⟩
    | step _ _ hs h =>
      exact ⟨_,.head (.left _ (ok.2.1 hs) h) (.single (.right _ (ok.2.2.1 hs)
        (.step _ _ hs h))),.single (.root (.recurSucc _ _ _))⟩
    | clock _ _ hn h =>
      cases h with
      | root hr => cases hr
      | succ hd r =>
        exact ⟨_,.single (.right _ (ok.2.2.2 hn hd) (.clock _ _ hn r)),
          .single (.root (.recurSucc _ _ _))⟩

theorem Joins.symm {a b : FreeTerm ν} (h : Joins P a b) : Joins P b a :=
  let ⟨w,a',b'⟩ := h; ⟨w,b',a'⟩

theorem Joins.map {a b : FreeTerm ν} (h : Joins P a b) (f : FreeTerm ν → FreeTerm ν)
    (lift : ∀ t u, Red P t u → Red P (f t) (f u)) : Joins P (f a) (f b) := by
  obtain ⟨w,p,q⟩ := h
  exact ⟨f w, p.lift f lift, q.lift f lift⟩

theorem local_peak (ok : Propagates P) {a b : FreeTerm ν} (h : Red P a b) :
    ∀ c, Red P a c → Joins P b c := by
  induction h with
  | root h => exact fun _ k => root_peak ok h k
  | succ d u ih =>
    intro c k
    cases k with
    | root hr => cases hr
    | succ _ v => exact (ih _ v).map .succ (fun _ _ r => .succ d r)
  | left b l u ih =>
    intro c k
    cases k with
    | root hr => cases hr
    | left _ _ v => exact (ih _ v).map (fun t => .wrap t b) (fun _ _ r => .left _ l r)
    | right _ z v => exact ⟨_,.single (.right _ z v),.single (.left _ l u)⟩
  | right a z u ih =>
    intro c k
    cases k with
    | root hr => cases hr
    | right _ _ v => exact (ih _ v).map (.wrap a) (fun _ _ r => .right _ z r)
    | left _ l v => exact ⟨_,.single (.left _ l v),.single (.right _ z u)⟩
  | base s n b u ih =>
    intro c k
    cases k with
    | root hr => exact (root_peak ok hr (.base _ _ b u)).symm
    | base _ _ _ v => exact (ih _ v).map (fun t => .recur t s n) (fun _ _ r => .base _ _ b r)
    | step _ _ l v => exact ⟨_,.single (.step _ _ l v),.single (.base _ _ b u)⟩
    | clock _ _ l v => exact ⟨_,.single (.clock _ _ l v),.single (.base _ _ b u)⟩
  | step b n l u ih =>
    intro c k
    cases k with
    | root hr => exact (root_peak ok hr (.step _ _ l u)).symm
    | step _ _ _ v => exact (ih _ v).map (fun t => .recur b t n) (fun _ _ r => .step _ _ l r)
    | base _ _ m v => exact ⟨_,.single (.base _ _ m v),.single (.step _ _ l u)⟩
    | clock _ _ m v => exact ⟨_,.single (.clock _ _ m v),.single (.step _ _ l u)⟩
  | clock b s l u ih =>
    intro c k
    cases k with
    | root hr => exact (root_peak ok hr (.clock _ _ l u)).symm
    | clock _ _ _ v => exact (ih _ v).map (.recur b s) (fun _ _ r => .clock _ _ l r)
    | base _ _ m v => exact ⟨_,.single (.base _ _ m v),.single (.clock _ _ l u)⟩
    | step _ _ m v => exact ⟨_,.single (.step _ _ m v),.single (.clock _ _ l u)⟩

theorem reaches_wrap {a b u : FreeTerm ν} (h : Many P (.wrap a b) u) :
    ∃ x y, u = .wrap x y ∧ (¬ P .appL → x = a) ∧ (¬ P .appR → y = b) := by
  induction h with
  | refl => exact ⟨_,_,rfl,fun _ => rfl,fun _ => rfl⟩
  | tail _ step ih =>
    obtain ⟨x,y,rfl,l,r⟩ := ih
    cases step with
    | root h => cases h
    | left _ hl _ => exact ⟨_,_,rfl,fun h => (h hl).elim,r⟩
    | right _ hr _ => exact ⟨_,_,rfl,l,fun h => (h hr).elim⟩

theorem forced {a b c d : FreeTerm ν} (h : Joins P (.wrap a b) (.wrap c d)) :
    (a ≠ c → P .appL) ∧ (b ≠ d → P .appR) := by
  obtain ⟨w,p,q⟩ := h
  obtain ⟨x,y,eq,l,r⟩ := reaches_wrap p
  obtain ⟨x',y',eq',l',r'⟩ := reaches_wrap q
  obtain ⟨lx,ry⟩ := FreeTerm.wrap.inj (eq.symm.trans eq')
  exact ⟨fun ne => Classical.byContradiction fun hn =>
      ne ((l hn).symm.trans (lx.trans (l' hn))),
    fun ne => Classical.byContradiction fun hn =>
      ne ((r hn).symm.trans (ry.trans (r' hn)))⟩

theorem propagate_of_confluent (hc : FreeConfluent ν P) : Propagates P := by
  have w := inner_stop P ν
  have fork {a b c x y z : FreeTerm ν}
      (step : Red P (.recur a b (.succ c)) (.recur x y (.succ z))) :=
    forced (hc _ _ _ (.single (.root (.recurSucc a b c)))
      (.head step (.single (.root (.recurSucc x y z)))))
  refine ⟨fun hb => ?_,fun hs => ?_,fun hs => ?_,fun hn hd => ?_⟩
  · exact (fork (.base .zero (.succ .zero) hb w)).2 (by intro he; cases he)
  · exact (fork (.step .zero (.succ .zero) hs w)).1 (by intro he; cases he)
  · exact (fork (.step .zero (.succ .zero) hs w)).2 (by intro he; cases he)
  · exact (fork (.clock .zero .zero hn (.succ hd w))).2 (by intro he; cases he)

theorem free_iff (ν : Type) (P : Slot → Prop) :
    FreeConfluent ν P ↔ Propagates P := by
  refine ⟨propagate_of_confluent, ?_⟩
  intro h
  have cr := ObservationBoundary.Meta.UniqueNormalization.Policies.local_iff (termination ν P)
  exact fun _ _ _ p q => cr.mp (fun _ _ _ xy xz => local_peak h xy _ xz) p q

theorem full_iff (ν : Type) (P : Slot → Prop) :
    FullReplacementMap.Confluent P ↔
      FreeConfluent ν P ∧ ¬ P .eqWL ∧ ¬ P .eqWR ∧ (P .mergeL ↔ P .mergeR) := by
  rw [FullReplacementMap.confluent_iff, free_iff]
  exact ⟨fun h => ⟨⟨h.base,h.left,h.right,h.clock⟩,h.freezeL,h.freezeR,h.paired⟩,
    fun ⟨⟨b,l,r,c⟩,e,f,m⟩ => ⟨e,f,m,b,l,r,c⟩⟩

theorem common_iff (ν : Type) (P : Slot → Prop) :
    FullReplacementMap.Confluent P ∧ Falls ν P ↔
    SpineOnly P ∧ ¬ P .eqWL ∧ ¬ P .eqWR ∧ (P .mergeL ↔ P .mergeR) ∧ (P .recB → P .appR) := by
  rw [full_iff ν P,free_iff,falls_iff]
  exact ⟨fun ⟨⟨p,e,f,m⟩,s⟩ => ⟨s,e,f,m,p.1⟩,
    fun ⟨s,e,f,m,b⟩ => ⟨⟨⟨b,fun h => (s.2.2.1 h).elim,fun h => (s.2.2.1 h).elim,
      fun h => (s.2.2.2 h).elim⟩,e,f,m⟩,s⟩⟩

end ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement

#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Red
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Many
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Joins
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.FreeConfluent
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Weight
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Falls
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.SpineOnly
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Propagates
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.to_context
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.termination
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.to_spine
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.inner
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.inner_stop
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.falls_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.unit_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.root_peak
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Joins.symm
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.Joins.map
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.local_peak
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.reaches_wrap
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.forced
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.propagate_of_confluent
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.free_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.full_iff
#print axioms ObservationBoundary.Meta.DistinctionBoundary.SpineReplacement.common_iff
