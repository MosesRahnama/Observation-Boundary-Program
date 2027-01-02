import ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages
import ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport

set_option autoImplicit false

/-!
# Directed reachability on observed rule instances

Only actual rule entries give directed edges. Final child classes
absorb each congruence link. A pair of unequal terminal observations
in one class forces two entries with opposite reachability of the
first terminal observation. No assumption of termination enters.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift
open ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure
open ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages

variable {G R : Rules} {x y : T} {k : Key} {ps : Pairs} {a b : Entry}

def Edge (G : Rules) (k : Key) (x y : T) : Prop :=
  ∃ r ∈ G, k r.lhs = x ∧ k r.rhs = y

def Terminal (G : Rules) (k : Key) (x : T) : Prop :=
  ∀ r ∈ G, k r.lhs ≠ x

def Reaches (G : Rules) (k : Key) (z : T) (t : T) : Prop :=
  Relation.ReflTransGen (Edge G k) t z

theorem stop (hx : Terminal G k x) (h : Reaches G k y x) : x = y := by
  rcases Relation.ReflTransGen.cases_head h with e|⟨_,⟨r,m,f,_⟩,_⟩
  · exact e
  · exact (hx r m f).elim

theorem prepend (m : a ∈ G) (h : Reaches G k x (k a.rhs)) :
    Reaches G k x (k a.lhs) :=
  Relation.ReflTransGen.head ⟨a,m,rfl,rfl⟩ h

theorem split_exit (term : Terminal G k x) (m : a ∈ G)
    (h : Reaches G k x (k a.lhs)) :
    ∃ b ∈ G, k b.lhs = k a.lhs ∧ Reaches G k x (k b.rhs) := by
  rcases Relation.ReflTransGen.cases_head h with e|⟨_,⟨b,n,eq,rfl⟩,tail⟩
  · exact (term a m e).elim
  · exact ⟨b,n,eq,tail⟩

theorem preserve (p : T → Prop) (hp : ∀ a b, k a = k b → (p a ↔ p b))
    (hs : ∀ z ∈ ps, p z.1 ↔ p z.2) :
    ∀ a b, merge ps k a = merge ps k b → (p a ↔ p b) := by
  induction ps generalizing k with
  | nil => exact hp
  | cons z ps ih =>
    apply ih _ (fun t m => hs t (List.mem_cons_of_mem _ m))
    have h := hs z (List.mem_cons_self ..)
    intro a b e
    simp only [fuse_eq] at e
    split at e <;> split at e
    · rename_i u v
      exact hp _ _ (u.trans v.symm)
    · rename_i u _
      exact (hp _ _ u).trans (h.symm.trans (hp _ _ e))
    · rename_i _ v
      exact (hp _ _ e).trans (h.trans (hp _ _ v.symm))
    · exact hp _ _ e

theorem zero_unique (sup : Support R G) (no : NonOmegaOverlapping R) (hv : Legal R)
    (hx : Terminal G id x) (hy : Terminal G id y) (e : stage G 0 x = stage G 0 y) :
    x = y := by
  have base : ∀ t ∈ roots G, Reaches G id x t.1 ↔ Reaches G id x t.2 := by
    intro t m
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    refine ⟨fun p => ?_,prepend hr⟩
    obtain ⟨b,hb,eb,path⟩ := split_exit hx hr p
    have hs := (sup b hb).2.2
    change b.lhs = r.lhs at eb
    rw [eb] at hs
    have eq := deterministic no hv _ _ _ hs (sup r hr).2.2
    change Reaches G id x b.rhs at path
    rw [eq] at path
    exact path
  have h := preserve (k := id) (Reaches G id x) (fun _ _ eq => iff_of_eq (congrArg _ eq))
    base x y e
  exact (stop hy (h.mp .refl)).symm

theorem protected_sink (sup : Support R G) (no : NonOmegaOverlapping R)
    (ha : a ∈ R) {q : T} (sub : Subterm q a.lhs) (ne : q ≠ a.lhs)
    (ap : q.isApp = true) (σ : Subst Nat Nat) :
    Terminal G id (Subst.apply σ q) := by
  intro b hb eq
  obtain ⟨r,hr,τ,e,_⟩ := (sup b hb).2.2
  exact ne (no a ha r hr q sub ap (OmegaUnifiable.of_unifiable
    ⟨σ,τ,eq.symm.trans e⟩)).2

def obs (G : Rules) : Key
  | .var v => .var v
  | .app f xs => .app f (xs.map (stage G (bank G).length))

theorem app_eq {f : Nat} {xs ys : List T} (h : List.Forall₂ (Local G) xs ys) :
    obs G (.app f xs) = obs G (.app f ys) := by
  have m := lists_match (k := stage G (bank G).length)
    (h.imp (fun _ _ p => p _ (saturated G)))
  simp only [obs,m]

theorem link_obs {n : Nat} (m : (x,y) ∈ links G (stage G n)) : obs G x = obs G y := by
  have e := (link_iff.mp m).2.2
  cases x with
  | var => cases e
  | app f xs =>
    cases y with
    | var => cases e
    | app g ys =>
      simp only [enabled,decide_eq_true_eq] at e
      obtain ⟨rfl,eq⟩ := e
      exact app_eq (args_eq (stage_sound G n) eq)

theorem atom_terminal {i : Nat} (sup : Support R G) (n : NormalForm R (atom i)) :
    Terminal G (obs G) (atom i) := by
  intro r m eq
  have e : r.lhs = atom i := by
    cases h : r.lhs with
    | var => simp [h,obs,atom] at eq
    | app f xs =>
      cases xs <;> simp [h,obs,atom] at eq
      exact congrArg (fun k => Term.app k []) eq
  have rt := (sup r m).2.2
  rw [e] at rt
  exact n _ (.root rt)

def Divides (G : Rules) (k : Key) (v : T) (a b : Entry) : Prop :=
  a ∈ G ∧ b ∈ G ∧ k a.lhs = k b.lhs ∧ Reaches G k v (k a.rhs) ∧
    ¬ Reaches G k v (k b.rhs)

theorem different (h : Divides G k x a b) : k a.rhs ≠ k b.rhs := by
  intro e
  exact h.2.2.2.2 (e ▸ h.2.2.2.1)

theorem fork (e : Local G x y) (ne : obs G x ≠ obs G y)
    (hx : Terminal G (obs G) (obs G x)) (hy : Terminal G (obs G) (obs G y)) :
    ∃ a b, Divides G (obs G) (obs G x) a b := by
  by_contra absent
  let p := fun t => Reaches G (obs G) (obs G x) (obs G t)
  have ok : Admissible G (fun a b => Local G a b ∧ (p a ↔ p b)) := by
    refine ⟨⟨fun a => ⟨(local_closed G).equiv.refl a,Iff.rfl⟩,
      fun h => ⟨(local_closed G).equiv.symm h.1,h.2.symm⟩,
      fun h j => ⟨(local_closed G).equiv.trans h.1 j.1,h.2.trans j.2⟩⟩,?_,?_⟩
    · intro b m
      refine ⟨(local_closed G).root _ m,fun h => ?_,prepend m⟩
      obtain ⟨a,ha,d,r⟩ := split_exit hx m h
      by_contra q
      exact absent ⟨a,b,ha,m,d,r,q⟩
    · intro f xs ys mx my h
      have w := h.imp (fun _ _ v => v.1)
      refine ⟨(local_closed G).app _ _ _ mx my w,?_⟩
      unfold p
      rw [app_eq (f := f) w]
  exact ne (stop hy ((e _ ok).2.mp .refl)).symm

theorem required (h : acceptSupport R G = true) :
    ∃ a b, Divides G (obs G) (atom 0) a b := by
  obtain ⟨_,_,n,m,sup,c⟩ := acceptance.mp h
  have eq := (exact_on_bank (closed_of_support sup) (first G) (second G)).mp c
  exact fork eq (by simp [obs,atom]) (atom_terminal sup n) (atom_terminal sup m)

theorem barrier (n : Nat) (P : T → Prop) (m : (x,y) ∈ links G (stage G n)) :
    P (obs G x) ↔ P (obs G y) := by rw [link_obs m]

theorem observed_equal (mx : x ∈ bank G) (my : y ∈ bank G)
    (h : obs G x = obs G y) : Local G x y := by
  cases x with
  | var v =>
    cases y with
    | var w =>
      simp only [obs,Term.var.injEq] at h
      subst w
      exact (local_closed G).equiv.refl _
    | app => cases h
  | app f xs =>
    cases y with
    | var => cases h
    | app g ys =>
      simp only [obs,Term.app.injEq] at h
      obtain ⟨rfl,e⟩ := h
      exact (local_closed G).app _ _ _ mx my (args_eq (stage_sound G _) e)

theorem inside (h : Divides G (obs G) x a b) :
    Local G a.rhs b.rhs ∧ a ≠ b := by
  have e := (local_closed G).equiv
  have sameIn := observed_equal (sides h.1).1 (sides h.2.1).1 h.2.2.1
  refine ⟨e.trans (e.symm ((local_closed G).root _ h.1))
    (e.trans sameIn ((local_closed G).root _ h.2.1)),?_⟩
  rintro rfl
  exact different h rfl

theorem pattern_output (closed : ClosedRules G) {σ τ : Subst Nat Nat} {f : Nat} {ts : List T}
    (mx : Subst.apply σ (Term.app f ts) ∈ bank G)
    (my : Subst.apply τ (Term.app f ts) ∈ bank G)
    (moves : ∀ i, VarOccurs i (.app f ts) → Local G (σ i) (τ i)) :
    obs G (Subst.apply σ (.app f ts)) = obs G (Subst.apply τ (.app f ts)) := by
  simp only [Subst.apply_app,Subst.applyList_eq_map] at mx my ⊢
  simp only [obs,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t m
  have w := (exact_on_bank closed (child mx (List.mem_map_of_mem (f := Subst.apply σ) m))
    (child my (List.mem_map_of_mem (f := Subst.apply τ) m))).mp
    (conv_apply_pointwise t (fun i hi => sound closed (moves i (.arg m hi))))
  exact w _ (saturated G)

theorem same_rule (sup : Support R G) (hv : Legal R)
    (h : Divides G (obs G) x a b) {r : Entry} (hr : r ∈ R)
    {σ τ : Subst Nat Nat} (p : a.rhs = Subst.apply σ r.rhs) (q : b.rhs = Subst.apply τ r.rhs)
    (moves : ∀ i, VarOccurs i r.lhs → Local G (σ i) (τ i)) :
    ∃ i, r.rhs = .var i ∧ VarOccurs i r.lhs ∧ Local G (σ i) (τ i) ∧
      Reaches G (obs G) x (obs G (σ i)) ∧ ¬ Reaches G (obs G) x (obs G (τ i)) := by
  cases e : r.rhs with
  | var i =>
    have hi := hv r hr i (e.symm ▸ (show VarOccurs i (.var i : T) from .here))
    rw [e] at p q
    refine ⟨i,rfl,hi,moves i hi,?_,?_⟩
    · rw [show σ i = a.rhs from p.symm]; exact h.2.2.2.1
    · rw [show τ i = b.rhs from q.symm]; exact h.2.2.2.2
  | app f ts =>
    exfalso
    apply different h
    have m := (sides h.1).2
    have n := (sides h.2.1).2
    rw [p,e] at m ⊢
    rw [q,e] at n ⊢
    exact pattern_output (closed_of_support sup) m n
      (fun i hi => moves i (hv _ hr i (e.symm ▸ hi)))

theorem minimal_dependency (min : Least R G) (hv : Legal R) (hn : NonOmegaOverlapping R)
    (h : Divides G (obs G) x a b) {r : Entry} (hr : r ∈ R)
    {σ τ : Subst Nat Nat} (l : a.lhs = Subst.apply σ r.lhs)
    (p : a.rhs = Subst.apply σ r.rhs) (j : b.lhs = Subst.apply τ r.lhs)
    (gt : ∀ i, VarOccurs i r.lhs → Ground (τ i)) :
    ∃ i, VarOccurs i r.lhs ∧ ¬ conv (G.erase a) (σ i) (τ i) := by
  by_contra! all
  have hb := survives a h.2.1 (Ne.symm (inside h).2)
  exact collision_free min hv hn hr h.1 l p gt all hb j.symm

end ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork

#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Edge
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Terminal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Reaches
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.stop
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.prepend
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.split_exit
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.preserve
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.zero_unique
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.protected_sink
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.obs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.app_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.link_obs
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.atom_terminal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.Divides
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.different
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.fork
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.required
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.barrier
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.observed_equal
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.inside
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.pattern_output
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.same_rule
#print axioms ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork.minimal_dependency
