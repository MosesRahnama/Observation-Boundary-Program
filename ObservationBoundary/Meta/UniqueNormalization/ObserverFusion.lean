/-
Copyright (c) 2027 Moses Rahnama. All rights reserved.
Source-available. The repository license governs use.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.UniqueNormalization.CleanDivision
import ObservationBoundary.Meta.BoundaryObserver.ObserverFoundations

set_option autoImplicit false

namespace ObservationBoundary.Meta.UniqueNormalization.ObserverFusion

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.BoundaryObserver.ObserverFoundations
open DistinguishingExtension GroundConstantReduction GroundWitnessCheck GroundTraceNesting
open GroundSupportShift SubtermCongruenceClosure FiniteGroundStages ObservedGroundFork
open RigidObservations

variable {R G : Rules} {k d v : Key} {n : T → Nat} {x y : T}

/-!
# Class representatives for finite ground equations

The key selects a representative. Within a class, each observation either
agrees with the representative or has an entry leading to a lower rank.
The rank bounds a chosen path. Other paths can be infinite.
-/

def Routes (G : Rules) (k v : Key) (n : T → Nat) : Prop :=
  ∀ t, v t = v (k t) ∨
    ∃ a ∈ G, k t = k a.lhs ∧ k t = k a.rhs ∧ v t = v a.lhs ∧ n a.rhs < n t

def shift (k : Key) (x y : T) (n : T → Nat) (t : T) : Nat :=
  if k t = k x then n t + n y + 1 else n t

theorem old_key {t u : T} (e : k t = k u) :
    fuse k y x t = fuse k y x u := by
  simp only [fuse_eq, e]

theorem old_shape {k l : Key} (inc : ∀ a b, k a = k b → l a = l b)
    {t u : T} (e : shape k t = shape k u) : shape l t = shape l u := by
  classical
  let h := fun z => if hz : ∃ a, k a = z then l (Classical.choose hz) else z
  have he (a : T) : h (k a) = l a := by
    have hx : ∃ b, k b = k a := ⟨_, rfl⟩
    simp only [h, dif_pos hx]
    exact inc _ _ (Classical.choose_spec hx)
  have hm (a : T) : shape h (shape k a) = shape l a := by
    cases a with
    | var => rfl
    | app f xs =>
      simp only [shape,List.map_map]
      exact congrArg (Term.app f) (List.map_congr_left (fun b _ => he b))
  exact (hm t).symm.trans ((congrArg (shape h) e).trans (hm u))

/-- A path may continue through the other representative or through a new root edge. -/
theorem redirect {H : Rules} (rt : Routes H k v n) (inc : ∀ e ∈ H, e ∈ G)
    (ne : k x ≠ k y)
    (next : v (k x) = v y ∨ ∃ e ∈ G, e.lhs = x ∧ e.rhs = y ∧ v (k x) = v x) :
    Routes G (fuse k y x) v (shift k x y n) := by
  intro t
  have out (p : T) (hp : k p = k y) : fuse k y x p = k y := by
    simp only [fuse_eq, hp, if_neg (Ne.symm ne)]
  have small (p : T) (hp : k p = k y) : shift k x y n p = n p :=
    if_neg (fun e => ne (e.symm.trans hp))
  rcases rt t with done | ⟨a, m, el, er, ev, lt⟩
  · by_cases ht : k t = k x
    · have e : fuse k y x t = k y := by rw [fuse_eq, if_pos ht]
      rw [ht] at done
      have more : n y < shift k x y n t := by rw [shift, if_pos ht]; omega
      rcases next with q | ⟨a,m,l,r,w⟩
      · rcases rt y with stop | ⟨a,m,el,er,ev,lt⟩
        · exact .inl (by rw [e]; exact done.trans (q.trans stop))
        · refine .inr ⟨a,inc _ m,e.trans (out _ el.symm).symm,
            e.trans (out _ er.symm).symm,done.trans (q.trans ev),?_⟩
          rw [small _ er.symm]
          exact lt.trans more
      · refine .inr ⟨a,m,?_,?_,?_,?_⟩
        · rw [l]; exact old_key ht
        · rw [r]; exact e.trans (out _ rfl).symm
        · rw [l]; exact done.trans w
        · rw [r,small _ rfl]; exact more
    · exact .inl (by rw [fuse_eq, if_neg ht]; exact done)
  · refine .inr ⟨a,inc _ m,old_key el,old_key er,ev,?_⟩
    simp only [shift,← er]
    split <;> omega

theorem start (G : Rules) (det : ∀ a ∈ G, ∀ b ∈ G, a.lhs = b.lhs → a.rhs = b.rhs) :
    ∀ (H : Rules), (∀ a ∈ H, a ∈ G) → ∃ (k : Key) (n : T → Nat), Sound G k ∧
      (∀ a ∈ H, k a.lhs = k a.rhs) ∧ Routes H k id n := by
  intro H
  induction H with
  | nil =>
    intro _
    exact ⟨id,fun _ => 0,fun _ _ e => by
      simp only [id_eq] at e; subst e; exact (local_closed G).equiv.refl _,
      (fun _ m => by cases m),fun _ => .inl rfl⟩
  | cons a H ih =>
    intro sub
    have inc : ∀ b ∈ H, b ∈ a :: H := fun _ m => List.mem_cons_of_mem _ m
    obtain ⟨k,n,s,roots,rt⟩ := ih (fun b m => sub _ (inc b m))
    have sa : a ∈ a :: H := List.mem_cons_self ..
    by_cases eq : k a.lhs = k a.rhs
    · refine ⟨k,n,s,?_,?_⟩
      · intro b mb
        rcases List.mem_cons.mp mb with rfl|m
        · exact eq
        · exact roots _ m
      · intro t
        rcases rt t with h|⟨b,mb,v⟩
        · exact .inl h
        · exact .inr ⟨b,inc _ mb,v⟩
    · have st : a.lhs = k a.lhs := by
        rcases rt a.lhs with h|⟨b,mb,_,_,e,_⟩
        · exact h
        · have h' := det a (sub _ sa) b (sub _ (inc b mb)) e
          exact (eq ((congrArg k e).trans ((roots _ mb).trans (congrArg k h').symm))).elim
      refine ⟨fuse k a.rhs a.lhs,shift k a.lhs a.rhs n,
        fuse_sound s ((local_closed _).equiv.symm ((local_closed _).root a (sub _ sa))),?_,
        redirect rt inc eq (.inr ⟨a,sa,rfl,rfl,st.symm⟩)⟩
      intro b mb
      rcases List.mem_cons.mp mb with rfl|m
      · simp [fuse_eq,Ne.symm eq]
      · exact old_key (roots _ m)

structure Valid (R G : Rules) (k : Key) (n : T → Nat) : Prop where
  sound : Sound G k
  roots : ∀ a ∈ G, k a.lhs = k a.rhs
  routes : Routes G k (shape k) n
  reads : ∀ t, Rigid R G t → shape k t = shape k (k t)

theorem Valid.consistent (h : Valid R G k n) : RigidObservations.Consistent R G k := by
  intro a b u w e
  exact (h.reads _ u).trans ((congrArg (fun t => shape k t) e).trans (h.reads _ w).symm)

theorem first_valid (sup : Support R G) (no : NonOmegaOverlapping R) (hv : Legal R) :
    ∃ k n, Valid R G k n := by
  have det : ∀ a ∈ G, ∀ b ∈ G, a.lhs = b.lhs → a.rhs = b.rhs := by
    intro a ha b hb e
    have st := (sup _ ha).2.2
    rw [e] at st
    exact deterministic no hv _ _ _ st (sup _ hb).2.2
  obtain ⟨k,n,hs,hr,rt⟩ := start G det G (fun _ m => m)
  refine ⟨k,n,hs,hr,?_,?_⟩
  · intro t
    rcases rt t with e|⟨a,ha,el,er,es,lt⟩
    · exact .inl (congrArg (shape k) e)
    · exact .inr ⟨a,ha,el,er,congrArg (shape k) es,lt⟩
  · intro t rig
    rcases rt t with e|⟨b,m,_,_,e,_⟩
    · exact congrArg (shape k) e
    · obtain ⟨a,ha,σ,_,_,_,q,hq,ap,rfl⟩ := rig
      exact (protected_sink sup no ha (Subterm.of_properSubterm hq)
        (fun eq => (Nat.ne_of_lt hq.size_lt) (congrArg Term.size eq)) ap σ b m e.symm).elim

def Minimal (R G : Rules) (k : Key) (n : T → Nat) : Prop :=
  Valid R G k n ∧ ∀ l m, Valid R G l m → (classesOf G k).card ≤ (classesOf G l).card

theorem smallest (sup : Support R G) (no : NonOmegaOverlapping R) (hv : Legal R) :
    ∃ k n, Minimal R G k n := by
  classical
  obtain ⟨k,n,h⟩ := first_valid sup no hv
  have ex : ∃ j, ∃ u m, Valid R G u m ∧ (classesOf G u).card = j := ⟨_,k,n,h,rfl⟩
  obtain ⟨u,m,p,e⟩ := Nat.find_spec ex
  exact ⟨u,m,p,fun l i q => e ▸ Nat.find_min' ex ⟨l,i,q,rfl⟩⟩

theorem same_shape_local (h : Sound G k) (mx : x ∈ bank G) (my : y ∈ bank G)
    (e : shape k x = shape k y) : Local G x y := by
  cases x with
  | var i =>
    cases y with
    | var j =>
      simp only [shape,Term.var.injEq] at e
      subst j
      exact (local_closed _).equiv.refl _
    | app => cases e
  | app f xs =>
    cases y with
    | var => cases e
    | app g ys =>
      simp only [shape,Term.app.injEq] at e
      obtain ⟨rfl,eq⟩ := e
      exact (local_closed _).app _ _ _ mx my (args_eq h eq)

theorem rigid_stop (sup : Support R G) (no : NonOmegaOverlapping R)
    (p : Valid R G k n) (rig : Rigid R G x) (eq : shape k x = shape k y) :
    shape k y = shape k (k y) := by
  rcases p.routes y with e|⟨b,m,_,_,hs,_⟩
  · exact e
  · obtain ⟨q,hq,τ,bl,-⟩ := (sup _ m).2.2
    obtain ⟨a,ha,σ,e,he,el,t,ht,ap,rfl⟩ := rig
    exact (proper_exclusion p.consistent no ha hq he m el bl ht ap (eq.trans hs)).elim

theorem merge_destination (sup : Support R G) (no : NonOmegaOverlapping R)
    (p : Valid R G k n) (mx : x ∈ bank G) (my : y ∈ bank G)
    (eq : shape k x = shape k y) (ne : k x ≠ k y) (ready : shape k x = shape k (k x)) :
    Valid R G (fuse k y x) (shift k x y n) := by
  have inc : ∀ a b, k a = k b → fuse k y x a = fuse k y x b := fun _ _ e => old_key e
  refine ⟨fuse_sound p.sound (same_shape_local p.sound my mx eq.symm),
    fun _ m => inc _ _ (p.roots _ m),?_,?_⟩
  · intro t
    have rt := redirect (G := G) p.routes (fun _ m => m) ne (.inl (ready.symm.trans eq))
    rcases rt t with e|⟨a,ha,el,er,es,lt⟩
    · exact .inl (old_shape inc e)
    · exact .inr ⟨a,ha,el,er,old_shape inc es,lt⟩
  · intro t rig
    apply old_shape inc
    rw [fuse_eq]
    split
    · rename_i et
      have ey := (p.reads _ rig).trans ((congrArg (shape k) et).trans (ready.symm.trans eq))
      exact ey.trans (rigid_stop sup no p rig ey)
    · exact p.reads _ rig

def Split (G : Rules) (k : Key) (x y : T) : Prop :=
  x ∈ bank G ∧ y ∈ bank G ∧ shape k x = shape k y ∧ k x ≠ k y

theorem Split.symm (s : Split G k x y) : Split G k y x :=
  ⟨s.2.1,s.1,s.2.2.1.symm,Ne.symm s.2.2.2⟩

theorem not_destination (sup : Support R G) (no : NonOmegaOverlapping R)
    (p : Minimal R G k n) (s : Split G k x y) :
    shape k x ≠ shape k (k x) := by
  intro ready
  have h := merge_destination sup no p.1 s.1 s.2.1 s.2.2.1 s.2.2.2 ready
  have ok : Good G [(y,x)] := by
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨s.2.1,s.1,same_shape_local p.1.sound s.2.1 s.1 s.2.2.1.symm⟩
  rcases merge_progress k ok with e|lt
  · have eq := identifies k (List.mem_singleton_self (y,x))
    rw [e] at eq
    exact s.2.2.2 eq.symm
  · exact (Nat.not_lt_of_ge (p.2 _ _ h)) lt

abbrev Sample (G : Rules) := {t : T // t ∈ bank G}

/-- A class test that the symbol and its child records fail to determine. -/
def LostTest (G : Rules) (k : Key) : Prop :=
  ∃ f : Sample G → Bool, DeterminesTarget (fun z => k z.val) f ∧
    ¬ DeterminesTarget (fun z => shape k z.val) f

theorem lost_iff_split : LostTest G k ↔ ∃ x y, Split G k x y := by
  classical
  have eq := kernel_le_iff_tests (fun z : Sample G => shape k z.val) (fun z => k z.val)
  constructor
  · rintro ⟨f,h,u⟩
    by_contra none
    exact u (eq.mp (fun x y e => by
      by_contra ne
      exact none ⟨x.val,y.val,x.property,y.property,e,ne⟩) f h)
  · rintro ⟨x,y,m,w,e,ne⟩
    by_contra none
    apply ne
    exact eq.mpr (fun f h => by
      by_contra lost
      exact none ⟨f,h,lost⟩) ⟨_,m⟩ ⟨_,w⟩ e

theorem loss (p : Valid R G k n)
    (bad : ¬ RigidObservations.Consistent R G (stage G (bank G).length)) :
    LostTest G k := by
  classical
  by_contra no
  have incl := (kernel_le_iff_tests (fun z : Sample G => shape k z.val) (fun z => k z.val)).mpr
    (fun f h => by by_contra neg; exact no ⟨f,h,neg⟩)
  have ok : Admissible G (fun a b => k a = k b) := by
    refine ⟨⟨fun _ => rfl,fun e => e.symm,fun e h => e.trans h⟩,p.roots,?_⟩
    intro f xs ys mx my h
    exact incl ⟨_,mx⟩ ⟨_,my⟩ (by simp only [shape,lists_match h])
  apply bad
  intro a b ra rb e
  have inc : ∀ s t, k s = k t → stage G (bank G).length s = stage G (bank G).length t :=
    fun s t eq => p.sound _ _ eq _ (saturated G)
  exact old_shape inc (p.consistent _ _ ra rb (stage_sound G _ _ _ e _ ok))

theorem exit_of_split (sup : Support R G) (no : NonOmegaOverlapping R)
    (p : Minimal R G k n) (s : Split G k x y) :
    ∃ a ∈ G, k x = k a.lhs ∧ k x = k a.rhs ∧ shape k x = shape k a.lhs ∧ n a.rhs < n x :=
  (p.1.routes x).resolve_left (not_destination sup no p s)

end ObservationBoundary.Meta.UniqueNormalization.ObserverFusion
