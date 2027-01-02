import ObservationBoundary.Meta.UniqueNormalization.Section7FinalInterface
import ObservationBoundary.Meta.UniqueNormalization.Section7SimultaneousClosure
import ObservationBoundary.Meta.UniqueNormalization.Section7Joinability
import ObservationBoundary.Meta.UniqueNormalization.FiniteDownClosure

set_option autoImplicit false
namespace ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation
open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ClassSink

universe u v
variable {σ : Type u} {ν : Type v}

variable {A : List (Term (σ ⊕ σ) ν)} {R : TRS (σ ⊕ σ) ν}

/-- Restricted transitivity, with carrier membership supplied by the derivations. -/
def Composes (A : List (Term (σ ⊕ σ) ν)) (R : TRS (σ ⊕ σ) ν) : Prop :=
  ∀ x y z : (Term (σ ⊕ σ) ν), DownOn A R x y → DownOn A R y z → DownOn A R x z

/-- Route edges only use the previously defined invariant. A constructor
edge between the two ends of a valley is permitted in either direction. -/
def Route (A : List (Term (σ ⊕ σ) ν)) (R : TRS (σ ⊕ σ) ν) : CRel σ ν :=
  fun x y => JoinStepOn A R x y ∨ (x ∈ A ∧ y ∈ A ∧ hatRel (DownOn A R) x y)

theorem route_down {x y : (Term (σ ⊕ σ) ν)} (h : Route A R x y) : DownOn A R x y := by
  rcases h with j | ⟨hx,hy,hat⟩
  · exact DownOn.of_joinStepOn_reach (.single j) (DownOn.refl j.2.1)
  · exact DownOn.of_eq_or_hatRel hx hy (.inr hat)

theorem route_tight {x y : (Term (σ ⊕ σ) ν)} (h : Route A R x y) :
    TightEdge R (DownOn A R) x y := by
  rcases h with ⟨_,_,root | bar⟩ | ⟨_,_,hat⟩
  · exact .inl root
  · exact .inr (.inl bar)
  · exact .inr (.inr (.inr hat))

theorem join_path {x y : (Term (σ ⊕ σ) ν)} (h : Relation.ReflTransGen (JoinStepOn A R) x y) :
    Path (Route A R) x y := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact ih.trans (.single (.inl st))

/-- Pairwise directedness is unconditional. Transitivity enters only when
adjoining a third term to a jointly routed set. -/
theorem common_destination {x y : (Term (σ ⊕ σ) ν)} (h : DownOn A R x y) :
    ∃ s, DownOn A R x s ∧ Path (Route A R) x s ∧ Path (Route A R) y s := by
  obtain ⟨_,_,u,v,hu,hv,xu,yv,e⟩ := downOn_iff_join.mp h
  refine ⟨v, DownOn.of_joinStepOn_reach xu (DownOn.of_eq_or_hatRel hu hv e), ?_, join_path yv⟩
  rcases e with rfl | hit
  · exact join_path xu
  · exact (join_path xu).trans (.single (.inr ⟨hu,hv,hit⟩))

theorem finite_fan (h : Composes A R) {x : (Term (σ ⊕ σ) ν)} (hx : x ∈ A) (xs : List (Term (σ ⊕ σ) ν)) :
    ∃ s, DownOn A R x s ∧ ∀ y ∈ xs, DownOn A R x y → Path (Route A R) y s := by
  induction xs with
  | nil => exact ⟨x,DownOn.refl hx,by simp⟩
  | cons y ys ih =>
    obtain ⟨t,ht,all⟩ := ih
    by_cases hy : DownOn A R x y
    · obtain ⟨s,hs,ts,ys'⟩ := common_destination (h _ _ _ ht.symm hy)
      refine ⟨s,h _ _ _ ht hs, ?_⟩
      intro z hz xz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ys'
      · exact (all _ hz' xz).trans ts
    · refine ⟨t,ht,?_⟩
      intro z hz xz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact (hy xz).elim
      · exact all _ hz' xz

def Destination (A : List (Term (σ ⊕ σ) ν)) (R : TRS (σ ⊕ σ) ν) (x s : (Term (σ ⊕ σ) ν)) : Prop :=
  ∀ y, DownOn A R x y → Path (Route A R) y s

theorem destinations (h : Composes A R) :
    ∃ f : (Term (σ ⊕ σ) ν) → (Term (σ ⊕ σ) ν), (∀ ⦃x y⦄, DownOn A R x y → f x = f y) ∧
      ∀ x ∈ A, Path (Route A R) x (f x) := by
  classical
  let f : (Term (σ ⊕ σ) ν) → (Term (σ ⊕ σ) ν) := fun x => @Classical.epsilon (Term (σ ⊕ σ) ν) ⟨x⟩ (Destination A R x)
  refine ⟨f, ?_, ?_⟩
  · intro x y xy
    have eq : Destination A R x = Destination A R y := by
      funext s
      exact propext ⟨fun g z yz => g z (h _ _ _ xy yz), fun g z xz => g z (h _ _ _ xy.symm xz)⟩
    unfold f
    rw [eq]
  · intro x hx
    obtain ⟨s,_,all⟩ := finite_fan h hx A
    have hex : ∃ t, Destination A R x t := ⟨s, fun y xy => all y xy.mem.2 xy⟩
    haveI : Nonempty (Term (σ ⊕ σ) ν) := ⟨x⟩
    exact (Classical.epsilon_spec hex) x (DownOn.refl hx)

/-- The chosen parent only uses strict progress towards the class destination.
The equality of its valleys with DownOn is proved before constructing the graph. -/
theorem tight_representation (h : Composes A R) :
    ∃ g : PGraph A R, g.Tight ∧ g.Universal := by
  obtain ⟨f,hf,hpath⟩ := destinations h
  obtain ⟨p,wf,edges,_,hp⟩ := ClassSink.exists_parent (fun x => x ∈ A)
    (DownOn A R) (Route A R) (fun h => h.mem) (fun _ hx => DownOn.refl hx)
    (fun _ _ h => h.symm) h (fun h => route_down h) f (fun h => hf h) hpath
  have eq : ∀ x y, EqvOn A p x y ↔ DownOn A R x y := by
    intro x y
    constructor
    · rintro ⟨hx,hy,t,xt,yt⟩
      exact (hp x y).mpr ⟨hx,hy,t,xt.toParentPath,yt.toParentPath⟩
    · intro hit
      obtain ⟨hx,hy,t,xt,yt⟩ := (hp x y).mp hit
      exact ⟨hx,hy,t,xt.toReach,yt.toReach⟩
  have tight : ∀ ⦃x y⦄, p x = some y → TightEdge R (EqvOn A p) x y :=
    fun _ _ st => (route_tight (edges st)).mono (fun _ _ hu => (eq _ _).mpr hu)
  let g : PGraph A R :=
    { par := p
      mem_edge := fun h => (route_down (edges h)).mem
      term := wf
      sub := fun h => (eq _ _).mp h
      grey := by
        intro x y st
        rcases edges st with ⟨_,_,root | bar⟩ | ⟨_,_,hat⟩
        · exact .inl root
        · exact .inr (.inl bar)
        · exact .inr (.inr (.inr (tildeOn_mono (fun _ _ hu => (eq _ _).mpr hu) hat))) }
  exact ⟨g,tight,eq⟩

theorem universal_composes {g : PGraph A R} (h : g.Universal) : Composes A R :=
  fun x y z xy yz => (h x z).mp (EqvOn.trans ((h x y).mpr xy) ((h y z).mpr yz))

theorem graph_iff (A : List (Term (σ ⊕ σ) ν)) (R : TRS (σ ⊕ σ) ν) :
    (∃ g : PGraph A R, g.Universal) ↔ Composes A R := by
  refine ⟨fun ⟨_,h⟩ => universal_composes h, ?_⟩
  intro h
  obtain ⟨g,_,hg⟩ := tight_representation h
  exact ⟨g,hg⟩

theorem tight_iff (A : List (Term (σ ⊕ σ) ν)) (R : TRS (σ ⊕ σ) ν) :
    (∃ g : PGraph A R, g.Tight ∧ g.Universal) ↔ Composes A R :=
  ⟨fun ⟨_,_,h⟩ => universal_composes h, tight_representation⟩

theorem maximal_iff {g : PGraph A R} (hm : g.EqualityComplete) :
    g.Universal ↔ Composes A R :=
  ⟨universal_composes, fun h => hm.universal_of_exists_universal ((graph_iff _ _).mpr h)⟩

def Model (A : List (Term (σ ⊕ σ) ν)) (R : TRS (σ ⊕ σ) ν) : Prop :=
  ∃ g : TermTargetedPGraph A R, g.graph.Complete ∧ RootStepsRepresented A R g.graph

theorem targeted_iff (hA : Coalgebra A) (hR : ConstructorRules R) :
    Model A R ↔ Composes A R := by
  constructor
  · rintro ⟨g,hc,hr⟩
    exact universal_composes (g.graph.universal_of_rootStepsRepresented
      (g.sigmaClosedOn_of_complete hA hR hc) hr)
  · intro h
    obtain ⟨g,hm,hc,_,_⟩ := exists_equalityComplete_contextAbsorbing_targeted hA hR
    exact ⟨g,hc,((maximal_iff hm).mpr h).rootStepsRepresented⟩

theorem class_iff (σ : Type u) (ν : Type v) :
    Section7FiniteTargetedModels σ ν ↔ Section7TranslationDownOnTrans σ ν := by
  refine ⟨Section7TranslationDownOnTrans.of_finiteTargetedModels, ?_⟩
  intro h S hno hv A hA
  exact (targeted_iff hA (constructorRules_constructorTranslation S)).mpr (h S hno hv A hA)

/-- A failing composition certificate has two positive entries and one missing entry. -/
def Broken (A : List (Term (σ ⊕ σ) ν)) (R : TRS (σ ⊕ σ) ν) (p : (Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν)) : Prop :=
  DownOn A R p.1 p.2.1 ∧ DownOn A R p.2.1 p.2.2 ∧ ¬ DownOn A R p.1 p.2.2

section
variable [DecidableEq σ] [DecidableEq ν]

def bad (tab : Finset ((Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν))) (p : (Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν)) : Bool :=
  decide ((p.1, p.2.1) ∈ tab ∧ (p.2.1, p.2.2) ∈ tab ∧ (p.1, p.2.2) ∉ tab)

def failure (A : List (Term (σ ⊕ σ) ν)) (R : TRS (σ ⊕ σ) ν) : Option ((Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν)) :=
  let tab := FiniteDown.computeTRS A R
  (A.product (A.product A)).find? (bad tab)

theorem bad_iff (p : (Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν)) :
    bad (FiniteDown.computeTRS A R) p = true ↔ Broken A R p := by
  simp only [bad, decide_eq_true_eq, FiniteDown.mem_computeTRS_iff, Broken]

theorem failure_sound {p : (Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν) × (Term (σ ⊕ σ) ν)} (hit : failure A R = some p) : Broken A R p :=
  (bad_iff p).mp (List.find?_some hit)

theorem failure_iff (A : List (Term (σ ⊕ σ) ν)) (R : TRS (σ ⊕ σ) ν) :
    failure A R = none ↔ Composes A R := by
  constructor
  · intro ok x y z xy yz
    by_contra missing
    have mem : (x,y,z) ∈ A.product (A.product A) :=
      List.mem_product.mpr ⟨xy.mem.1,List.mem_product.mpr yz.mem⟩
    exact List.find?_eq_none.mp ok _ mem ((bad_iff _).mpr ⟨xy,yz,missing⟩)
  · intro h
    cases hit : failure A R with
    | none => rfl
    | some p =>
      obtain ⟨a,b,c⟩ := failure_sound hit
      exact (c (h _ _ _ a b)).elim

theorem failure_none_iff_model (hA : Coalgebra A) (hR : ConstructorRules R) :
    failure A R = none ↔ Model A R :=
  (failure_iff A R).trans (targeted_iff hA hR).symm

theorem failure_some_iff_no_model (hA : Coalgebra A) (hR : ConstructorRules R) :
    (∃ p, failure A R = some p ∧ Broken A R p) ↔ ¬ Model A R := by
  rw [← failure_none_iff_model hA hR]
  constructor
  · rintro ⟨p,hit,_⟩ ok
    rw [ok] at hit
    cases hit
  · intro h
    cases hit : failure A R with
    | none => exact (h hit).elim
    | some p => exact ⟨p,rfl,failure_sound hit⟩

def decideModel (hA : Coalgebra A) (hR : ConstructorRules R) : Decidable (Model A R) :=
  decidable_of_iff (failure A R = none) (failure_none_iff_model hA hR)

end

end ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation

#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Composes
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Route
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.route_down
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.route_tight
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.join_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.common_destination
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.finite_fan
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Destination
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.destinations
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.tight_representation
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.universal_composes
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.graph_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.tight_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.maximal_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Model
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.targeted_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.class_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.Broken
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.bad
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.bad_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_none_iff_model
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.failure_some_iff_no_model
#print axioms ObservationBoundary.Meta.UniqueNormalization.FiniteRepresentation.decideModel
