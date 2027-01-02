import ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork
import ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth

set_option autoImplicit false

namespace ObservationBoundary.Meta.UniqueNormalization.RigidObservations

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift
open ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure
open ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages
open ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth
open ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork

variable {G R : Rules} {a b : Entry} {x y : T} {k d : Key} {σ τ : Subst Nat Nat}

/-- An occurrence in a proper, non-variable part of a source pattern. -/
def Rigid (R G : Rules) (x : T) : Prop :=
  ∃ r ∈ R, ∃ (σ : Subst Nat Nat) (a : Entry), a ∈ G ∧ a.lhs = Subst.apply σ r.lhs ∧
    ∃ q, ProperSubterm q r.lhs ∧ q.isApp = true ∧ x = Subst.apply σ q

def shape (k : Key) : Key
  | .var v => .var v
  | .app f xs => .app f (xs.map k)

def Consistent (R G : Rules) (k : Key) : Prop :=
  ∀ x y, Rigid R G x → Rigid R G y → k x = k y → shape k x = shape k y

theorem decoder (h : Consistent R G k) :
    ∃ d : Key, ∀ x, Rigid R G x → d (k x) = shape k x := by
  classical
  let p := fun t x => Rigid R G x ∧ k x = t
  let d := fun t => if e : ∃ x, p t x then shape k (Classical.choose e) else atom 0
  refine ⟨d,fun x hx => ?_⟩
  have ex : ∃ y, p (k x) y := ⟨x,hx,rfl⟩
  simp only [d,dif_pos ex]
  exact h _ _ (Classical.choose_spec ex).1 hx (Classical.choose_spec ex).2

def expand (d : Key) : Nat → Key
  | 0,_ => atom 0
  | n+1,t => shape (expand d n) (d t)

def Records (k d : Key) (σ : Subst Nat Nat) (t : T) : Prop :=
  ∀ q, Subterm q t → q.isApp = true →
    d (k (Subst.apply σ q)) = shape k (Subst.apply σ q)

theorem below {t q : T} (p : Records k d σ t) (s : Subterm q t) : Records k d σ q :=
  fun r m => p r (m.trans s)

theorem depth (d : Key) (n m : Nat) (le : n ≤ m) (x : T) :
    view n (expand d m x) = view n (expand d n x) := by
  induction n generalizing m x with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [expand]
      cases h : d x with
      | var => rfl
      | app f xs =>
        simp only [shape,view,List.map_map]
        congr 1
        exact List.map_congr_left (fun v _ => ih m (by omega) v)

theorem expands {t : T} (ok : Records k d σ t) (n m : Nat) (le : n ≤ m) :
    view n (Subst.apply (fun i => expand d m (k (σ i))) t) =
    view n (expand d n (k (Subst.apply σ t))) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | var v => exact depth d _ m le (k (σ v))
    | app f xs =>
      rw [expand,ok _ (.refl _) rfl]
      simp only [Subst.apply_app,Subst.applyList_eq_map,shape,view,List.map_map]
      congr 1
      exact List.map_congr_left (fun v mv => ih (below ok (.arg mv (.refl _))) (by omega))

def Children (k d : Key) (σ : Subst Nat Nat) (t : T) : Prop :=
  ∀ q, ProperSubterm q t → q.isApp = true →
    d (k (Subst.apply σ q)) = shape k (Subst.apply σ q)

theorem component {f : Nat} {ts : List T} (ok : Children k d σ (.app f ts))
    {t : T} (m : t ∈ ts) : Records k d σ t :=
  fun _ sub => ok _ ⟨_,_,_,rfl,m,sub⟩

theorem exposed {t : T} (ap : t.isApp = true) (ok : Children k d σ t) (n : Nat) :
    view (n+1) (Subst.apply (fun i => expand d n (k (σ i))) t) =
      view (n+1) (shape (expand d n) (shape k (Subst.apply σ t))) := by
  cases t with
  | var => cases ap
  | app f xs =>
    simp only [Subst.apply_app,Subst.applyList_eq_map,shape,view,List.map_map]
    congr 1
    exact List.map_congr_left (fun v mv => expands (component ok mv) n n le_rfl)

theorem overlap {p q : T} (ap : p.isApp = true) (aq : q.isApp = true)
    (cp : Children k d σ p) (cq : Children k d τ q)
    (eq : shape k (Subst.apply σ p) = shape k (Subst.apply τ q)) :
    OmegaUnifiable p q := by
  let n := bound p q
  apply unifies_of_agreement p q (fun i => expand d n (k (σ i))) (fun i => expand d n (k (τ i)))
  apply forget (m := n+1) (Nat.le_succ n)
  rw [exposed ap cp n,exposed aq cq n,eq]

theorem known (ok : ∀ x, Rigid R G x → d (k x) = shape k x)
    (ha : a ∈ R) (hb : b ∈ G) (e : b.lhs = Subst.apply σ a.lhs) :
    Children k d σ a.lhs :=
  fun q m ap => ok _ ⟨a,ha,σ,b,hb,e,q,m,ap,rfl⟩

theorem read_variable {p : T} {i : Nat} (h : VarOccurs i p)
    (l : Children k d σ p) (r : Children k d τ p)
    (eq : shape k (Subst.apply σ p) = shape k (Subst.apply τ p)) (ap : p.isApp = true) :
    k (σ i) = k (τ i) := by
  induction h with
  | here => cases ap
  | @arg f ts t m occ ih =>
    simp only [Subst.apply_app,Subst.applyList_eq_map,shape,Term.app.injEq,true_and,
      List.map_map] at eq
    have e : k (Subst.apply σ t) = k (Subst.apply τ t) := List.map_inj_left.mp eq t m
    have cl := component l m
    have cr := component r m
    cases t with
    | var x =>
      cases occ
      exact e
    | app j xs =>
      apply ih (fun _ sub => cl _ (Subterm.of_properSubterm sub))
        (fun _ sub => cr _ (Subterm.of_properSubterm sub)) _ rfl
      exact (cl _ (.refl _) rfl).symm.trans ((congrArg d e).trans (cr _ (.refl _) rfl))

theorem recover (ok : Consistent R G k) (no : NonOmegaOverlapping R)
    {p q : Entry} (hp : p ∈ R) (hq : q ∈ R)
    (ha : a ∈ G) (hb : b ∈ G)
    (l : a.lhs = Subst.apply σ p.lhs) (r : b.lhs = Subst.apply τ q.lhs)
    (e : shape k a.lhs = shape k b.lhs) :
    p = q ∧ ∀ i, VarOccurs i p.lhs → k (σ i) = k (τ i) := by
  obtain ⟨d,hd⟩ := decoder ok
  have pl := known hd hp ha l
  have qr := known hd hq hb r
  rw [l,r] at e
  have un := overlap p.lhs_isApp q.lhs_isApp pl qr e
  obtain ⟨rfl,_⟩ := no p hp q hq _ (.refl _) p.lhs_isApp un
  exact ⟨rfl,fun _ occ => read_variable occ pl qr e p.lhs_isApp⟩

theorem initial (sup : Support R G) (no : NonOmegaOverlapping R) (hv : Legal R) :
    Consistent R G (stage G 0) := by
  have done (x) (h : Rigid R G x) : Terminal G id x := by
    obtain ⟨a,ha,σ,_,_,_,q,sub,ap,rfl⟩ := h
    exact protected_sink sup no ha (Subterm.of_properSubterm sub)
      (fun eq => (Nat.ne_of_lt sub.size_lt) (congrArg Term.size eq)) ap σ
  intro x y hx hy eq
  exact congrArg _ (zero_unique sup no hv (done _ hx) (done _ hy) eq)

theorem proper_exclusion (ok : Consistent R G k) (no : NonOmegaOverlapping R)
    {p q : Entry} (hp : p ∈ R) (hq : q ∈ R)
    (ha : a ∈ G) (hb : b ∈ G)
    (l : a.lhs = Subst.apply σ p.lhs) (r : b.lhs = Subst.apply τ q.lhs)
    {t : T} (m : ProperSubterm t p.lhs) (ap : t.isApp = true) :
    shape k (Subst.apply σ t) ≠ shape k b.lhs := by
  intro e
  obtain ⟨d,hd⟩ := decoder ok
  have sub := Subterm.of_properSubterm m
  have cp : Children k d σ t := by
    intro u mu
    apply known hd hp ha l u
    obtain ⟨f,ts,v,e',h,s⟩ := m
    exact ⟨f,ts,v,e',h,(Subterm.of_properSubterm mu).trans s⟩
  rw [r] at e
  have un := overlap ap q.lhs_isApp cp (known hd hq hb r) e
  have ne := (no p hp q hq t sub ap un).2
  exact (Nat.ne_of_lt m.size_lt) (congrArg Term.size ne)

def Projection (R G : Rules) (a b : Entry) : Prop :=
  ∃ r ∈ R, ∃ (σ τ : Subst Nat Nat) (i : Nat),
    a.lhs = Subst.apply σ r.lhs ∧ b.lhs = Subst.apply τ r.lhs ∧
    r.rhs = .var i ∧ VarOccurs i r.lhs ∧
    a.rhs = σ i ∧ b.rhs = τ i ∧ ∀ j, VarOccurs j r.lhs → Local G (σ j) (τ j)

theorem projection (ok : Consistent R G (stage G (bank G).length))
    (sup : Support R G) (no : NonOmegaOverlapping R) (hv : Legal R)
    (f : Divides G (obs G) x a b) : Projection R G a b := by
  obtain ⟨p,hp,σ,l,r⟩ := (sup a f.1).2.2
  obtain ⟨q,hq,τ,j,t⟩ := (sup b f.2.1).2.2
  obtain ⟨rfl,agree⟩ := recover ok no hp hq f.1 f.2.1 l j f.2.2.1
  have localEq : ∀ i, VarOccurs i p.lhs → Local G (σ i) (τ i) :=
    fun i m => stage_sound G _ _ _ (agree i m)
  obtain ⟨i,v,m,_⟩ := same_rule sup hv f hp r t localEq
  rw [v] at r t
  exact ⟨p,hp,σ,τ,i,l,j,v,m,r,t,localEq⟩

def Clash (R G : Rules) : Prop :=
  ∃ x y, Rigid R G x ∧ Rigid R G y ∧ stage G 0 x ≠ stage G 0 y ∧
    Local G x y ∧ obs G x ≠ obs G y

theorem obstruction (hit : acceptSupport R G = true) :
    Clash R G ∨ ∃ a b, Divides G (obs G) (atom 0) a b ∧ Projection R G a b := by
  obtain ⟨no,hv,_,_,sup,_⟩ := acceptance.mp hit
  by_cases ok : Consistent R G (stage G (bank G).length)
  · obtain ⟨a,b,f⟩ := ObservedGroundFork.required hit
    exact .inr ⟨a,b,f,projection ok sup no hv f⟩
  · unfold Consistent at ok
    have witness : ∃ x y, Rigid R G x ∧ Rigid R G y ∧
        stage G (bank G).length x = stage G (bank G).length y ∧
        shape (stage G (bank G).length) x ≠ shape (stage G (bank G).length) y := by
      by_contra! h
      exact ok h
    obtain ⟨x,y,hx,hy,e,ne⟩ := witness
    left
    have done (t) (h : Rigid R G t) : Terminal G id t := by
      obtain ⟨r,hr,σ,_,_,_,q,sub,ap,rfl⟩ := h
      exact protected_sink sup no hr (Subterm.of_properSubterm sub)
        (fun eq => (Nat.ne_of_lt sub.size_lt) (congrArg Term.size eq)) ap σ
    refine ⟨x,y,hx,hy,?_,stage_sound G _ _ _ e,ne⟩
    intro a
    exact ne (congrArg _ (zero_unique sup no hv (done _ hx) (done _ hy) a))

theorem noncollapsing (hit : acceptSupport R G = true)
    (app : ∀ r ∈ R, r.rhs.isApp = true) : Clash R G := by
  rcases obstruction hit with h | ⟨a,b,_,r,hr,_,_,_,_,_,e,_⟩
  · exact h
  · have eq := app r hr
    rw [e] at eq
    cases eq

theorem needs_entry (min : Least R G) (hv : Legal R) (hn : NonOmegaOverlapping R)
    (f : Divides G (obs G) x a b) (p : Projection R G a b) :
    ∃ r ∈ R, ∃ σ τ : Subst Nat Nat,
      a.lhs = Subst.apply σ r.lhs ∧ b.lhs = Subst.apply τ r.lhs ∧
      (∀ i, VarOccurs i r.lhs → Local G (σ i) (τ i)) ∧
      (∃ i, VarOccurs i r.lhs ∧ ¬ conv (G.erase a) (σ i) (τ i)) ∧
      (∃ i, VarOccurs i r.lhs ∧ ¬ conv (G.erase b) (σ i) (τ i)) := by
  obtain ⟨r,hr,σ,τ,i,l,j,v,_,ra,rb,eq⟩ := p
  have sup := min.1.1
  have ga := (sup a f.1).1
  have gb := (sup b f.2.1).1
  rw [l] at ga
  rw [j] at gb
  have paa : a.rhs = Subst.apply σ r.rhs := by rw [v]; exact ra
  have pbb : b.rhs = Subst.apply τ r.rhs := by rw [v]; exact rb
  refine ⟨r,hr,σ,τ,l,j,eq,minimal_dependency min hv hn f hr l paa j
    (fun _ occ => gb.subterm (occ.subterm_apply τ)),?_⟩
  by_contra! all
  have keep := survives b f.1 (inside f).2
  exact collision_free min hv hn hr f.2.1 j pbb
    (fun _ occ => ga.subterm (occ.subterm_apply σ))
    (fun _ occ => (all _ occ).symm) keep l.symm

end ObservationBoundary.Meta.UniqueNormalization.RigidObservations

#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Rigid
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.shape
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Consistent
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.decoder
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.expand
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Records
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.below
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.depth
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.expands
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Children
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.component
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.exposed
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.overlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.known
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.read_variable
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.recover
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.initial
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.proper_exclusion
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Projection
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.projection
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.Clash
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.obstruction
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.noncollapsing
#print axioms ObservationBoundary.Meta.UniqueNormalization.RigidObservations.needs_entry
