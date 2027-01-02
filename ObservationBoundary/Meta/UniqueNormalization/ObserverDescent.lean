/-
Copyright (c) 2027 Moses Rahnama. All rights reserved.
Source-available. The repository license governs use.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.UniqueNormalization.ObserverFusion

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
# A pair of rule instances behind a lost test

The sources of the two exits need not be the original two terms.
The two instances use the same rule. Disagreement must appear again at
a nonconstant application of the right side.
-/

variable {σ τ : Subst Nat Nat} {r a b : Entry} {s t : T}

def top : T → Nat × Nat
  | .var _ => (0,0)
  | .app f xs => (f,xs.length)

theorem top_shape (k : Key) (s : T) : top (shape k s) = top s := by
  cases s <;> simp [shape,top]

theorem top_instance (σ : Subst Nat Nat) (h : t.isApp = true) :
    top (Subst.apply σ t) = top t := by
  cases t with
  | var => cases h
  | app f ts => simp [Subst.apply_app,Subst.applyList_eq_map,top]

/-- Each exit starts in the observed class and has a lower rank at the target. -/
def Exit (G : Rules) (k : Key) (n : T → Nat) (x : T) (a : Entry) : Prop :=
  a ∈ G ∧ k x = k a.lhs ∧ k x = k a.rhs ∧ shape k x = shape k a.lhs ∧ n a.rhs < n x

theorem common_rule (sup : Support R G) (no : NonOmegaOverlapping R)
    (p : Minimal R G k n) (h : Split G k x y) :
    ∃ (a b r : Entry) (σ τ : Subst Nat Nat),
      Exit G k n x a ∧ Exit G k n y b ∧ a ≠ b ∧ r ∈ R ∧
      a.lhs = Subst.apply σ r.lhs ∧ a.rhs = Subst.apply σ r.rhs ∧
      b.lhs = Subst.apply τ r.lhs ∧ b.rhs = Subst.apply τ r.rhs ∧
      ∀ i, VarOccurs i r.lhs → k (σ i) = k (τ i) := by
  obtain ⟨a,ha,al,ar,ax,an⟩ := exit_of_split sup no p h
  obtain ⟨b,hb,bl,br,bx,bn⟩ := exit_of_split sup no p h.symm
  have ne : a ≠ b := fun e => h.2.2.2 (al.trans ((congrArg (fun v : Entry => k v.lhs) e).trans bl.symm))
  obtain ⟨r,hr,σ,a₁,a₂⟩ := (sup a ha).2.2
  obtain ⟨r',hr',τ,b₁,b₂⟩ := (sup b hb).2.2
  have obsEq := ax.symm.trans (h.2.2.1.trans bx)
  obtain ⟨rfl,hv⟩ := recover p.1.consistent no hr hr' ha hb a₁ b₁ obsEq
  exact ⟨a,b,r,σ,τ,⟨ha,al,ar,ax,an⟩,⟨hb,bl,br,bx,bn⟩,ne,hr,a₁,a₂,b₁,b₂,hv⟩

/-- In a least inconsistent support both exits are indispensable for agreement. -/
theorem both_needed (no : NonOmegaOverlapping R) (hv : Legal R)
    (min : RigidConsistentProjection.LeastInconsistent R G) (p : Minimal R G k n)
    (h : Split G k x y) :
    ∃ a ∈ G, ∃ b ∈ G, ∃ r ∈ R, ∃ σ τ : Subst Nat Nat,
      a.lhs = Subst.apply σ r.lhs ∧ b.lhs = Subst.apply τ r.lhs ∧
      (∀ i, VarOccurs i r.lhs → conv G (σ i) (τ i)) ∧
      (∃ i, VarOccurs i r.lhs ∧ ¬ conv (G.erase a) (σ i) (τ i)) ∧
      (∃ i, VarOccurs i r.lhs ∧ ¬ conv (G.erase b) (σ i) (τ i)) := by
  obtain ⟨a,b,r,σ,τ,ax,bx,ne,hr,al,ar,bl,br,eq⟩ := common_rule min.1.1 no p h
  have one := RigidConsistentProjection.leastInconsistent_separates no hv min hr ax.1 bx.1 ne al ar bl br
  obtain ⟨i,u,v⟩ := RigidConsistentProjection.leastInconsistent_separates no hv min hr bx.1 ax.1
    (Ne.symm ne) bl br al ar
  exact ⟨a,ax.1,b,bx.1,r,hr,σ,τ,al,bl,
    fun j w => sound (closed_of_support min.1.1) (p.1.sound _ _ (eq j w)),one,
    i,u,fun m => v (conv.symm m)⟩

theorem subterm_split (t : T) (l : Subst.apply σ t ∈ bank G)
    (r : Subst.apply τ t ∈ bank G) (agree : ∀ i, VarOccurs i t → k (σ i) = k (τ i))
    (ne : k (Subst.apply σ t) ≠ k (Subst.apply τ t)) :
    ∃ q, Subterm q t ∧ q.isApp = true ∧ ¬ Ground q ∧
      Split G k (Subst.apply σ q) (Subst.apply τ q) := by
  classical
  induction t using Term.rec' with
  | hvar i => exact (ne (agree i .here)).elim
  | happ f ts ih =>
    by_cases eq : shape k (Subst.apply σ (.app f ts)) = shape k (Subst.apply τ (.app f ts))
    · refine ⟨.app f ts,.refl _,rfl,?_,l,r,eq,ne⟩
      intro ground
      exact ne (by rw [fixed _ _ ground,fixed _ _ ground])
    have bad : ∃ a ∈ ts, k (Subst.apply σ a) ≠ k (Subst.apply τ a) := by
      by_contra! same
      apply eq
      simp only [Subst.apply_app, Subst.applyList_eq_map,shape,List.map_map]
      exact congrArg (Term.app f) (List.map_congr_left (fun a ha => same a ha))
    obtain ⟨a,m,neq⟩ := bad
    simp only [Subst.apply_app,Subst.applyList_eq_map] at l r
    obtain ⟨q,u,ap,ng,sp⟩ := ih a m
      (child l (List.mem_map_of_mem (f := Subst.apply σ) m))
      (child r (List.mem_map_of_mem (f := Subst.apply τ) m))
      (fun i occ => agree _ (.arg m occ)) neq
    exact ⟨q,.arg m u,ap,ng,sp⟩

abbrev Vertex := T × T

def defect (G : Rules) (k : Key) (z : Vertex) : Prop := Split G k z.1 z.2

def cost (n : T → Nat) (z : Vertex) : Nat := n z.1 + n z.2

/-- A call records a single pair of exits and the same position pattern on both sides. -/
def Call (R G : Rules) (k : Key) (n : T → Nat) (z w : Vertex) (q : T) (r : Entry) : Prop :=
  ∃ (a b : Entry) (σ τ : Subst Nat Nat),
    Exit G k n z.1 a ∧ Exit G k n z.2 b ∧ a ≠ b ∧ r ∈ R ∧
    a.lhs = Subst.apply σ r.lhs ∧ a.rhs = Subst.apply σ r.rhs ∧
    b.lhs = Subst.apply τ r.lhs ∧ b.rhs = Subst.apply τ r.rhs ∧
    (∀ i, VarOccurs i r.lhs → k (σ i) = k (τ i)) ∧
    Subterm q r.rhs ∧ q.isApp = true ∧ ¬ Ground q ∧
    w = (Subst.apply σ q, Subst.apply τ q)

variable {z w : Vertex} {q : T}

theorem step (sup : Support R G) (no : NonOmegaOverlapping R) (hv : Legal R)
    (p : Minimal R G k n) (h : defect G k z) :
    ∃ w q r, defect G k w ∧ Call R G k n z w q r := by
  obtain ⟨a,b,r,σ,τ,ax,bx,ne,hr,al,ar,bl,br,eq⟩ := common_rule sup no p h
  have dif : k (Subst.apply σ r.rhs) ≠ k (Subst.apply τ r.rhs) := by
    rw [← ar,← br,← ax.2.2.1,← bx.2.2.1]
    exact h.2.2.2
  have l := (sides ax.1).2
  have s := (sides bx.1).2
  rw [ar] at l
  rw [br] at s
  obtain ⟨q,sub,ap,ng,sp⟩ := subterm_split r.rhs l s (fun i o => eq i (hv _ hr i o)) dif
  exact ⟨(Subst.apply σ q,Subst.apply τ q),q,r,sp,a,b,σ,τ,ax,bx,ne,hr,al,ar,bl,br,eq,sub,ap,ng,rfl⟩

theorem Call.info (c : Call R G k n z w q r) :
    r ∈ R ∧ top z.1 = top r.lhs ∧ top w.1 = top q ∧ q.isApp = true ∧ ¬ Ground q ∧
    Subterm q r.rhs ∧ (q = r.rhs → cost n w < cost n z) := by
  obtain ⟨a,b,σ,τ,ax,bx,_,hr,al,ar,_,br,_,sub,ap,ng,rfl⟩ := c
  have et : top z.1 = top a.lhs := (top_shape k _).symm.trans
    ((congrArg top ax.2.2.2.1).trans (top_shape k _))
  refine ⟨hr,et.trans ((congrArg top al).trans (top_instance σ r.lhs_isApp)),
    top_instance σ ap,ap,ng,sub,?_⟩
  intro e
  simp only [cost,e,← ar,← br]
  exact Nat.add_lt_add ax.2.2.2.2 bx.2.2.2.2

end ObservationBoundary.Meta.UniqueNormalization.ObserverFusion
