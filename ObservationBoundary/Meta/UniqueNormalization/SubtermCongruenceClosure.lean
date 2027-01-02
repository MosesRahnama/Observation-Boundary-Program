import ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport
import ObservationBoundary.Meta.UniqueNormalization.ModelInfeasibility

set_option autoImplicit false

/-!
# Ground congruence closure on finitely many subterms

The local relation uses every head, including defined symbols. Missing
applications receive an existing class. Thus a separating model needs
at most the number of classes, with no extra value for undefined calls.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift

variable {G : Rules} {x y : T}

def seeds (G : Rules) : List T :=
  atom 0 :: atom 1 :: G.flatMap (fun r => [r.lhs,r.rhs])

def bank (G : Rules) : List T := ((seeds G).flatMap subterms).dedup

def ClosedRules (G : Rules) : Prop := ∀ r ∈ G, Ground r.lhs ∧ Ground r.rhs

theorem closed_of_support {R : Rules} (h : Support R G) : ClosedRules G :=
  fun r hr => ⟨(h r hr).1,(h r hr).2.1⟩

theorem bank_spec : x ∈ bank G ↔ ∃ a ∈ seeds G, Subterm x a := by
  simp only [bank,List.mem_dedup,List.mem_flatMap,mem_subterms_iff]

theorem seed_mem (h : x ∈ seeds G) : x ∈ bank G :=
  bank_spec.mpr ⟨x,h,.refl _⟩

theorem first (G : Rules) : atom 0 ∈ bank G := seed_mem (by simp [seeds])
theorem second (G : Rules) : atom 1 ∈ bank G := seed_mem (by simp [seeds])

theorem sides {r : Entry} (hr : r ∈ G) : r.lhs ∈ bank G ∧ r.rhs ∈ bank G := by
  constructor <;> apply seed_mem <;> unfold seeds <;>
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,hr,?_⟩)) <;>
    simp

theorem child {f : Nat} {ts : List T} (h : Term.app f ts ∈ bank G)
    (m : x ∈ ts) : x ∈ bank G := by
  obtain ⟨a,ma,u⟩ := bank_spec.mp h
  exact bank_spec.mpr ⟨a,ma,(Subterm.arg m (.refl _)).trans u⟩

theorem ground_mem (hg : ClosedRules G) (hx : x ∈ bank G) : Ground x := by
  obtain ⟨a,ma,s⟩ := bank_spec.mp hx
  have g : Ground a := by
    simp only [seeds,List.mem_cons,List.mem_flatMap,List.not_mem_nil,or_false] at ma
    rcases ma with rfl | rfl | ⟨r,hr,e|e⟩
    · intro x h;cases h with | arg m _ => simp at m
    · intro x h;cases h with | arg m _ => simp at m
    · rw [e];exact (hg _ hr).1
    · rw [e];exact (hg _ hr).2
  exact g.subterm s

structure Admissible (G : Rules) (E : T → T → Prop) : Prop where
  equiv : Equivalence E
  root : ∀ r ∈ G, E r.lhs r.rhs
  app : ∀ f xs ys, Term.app f xs ∈ bank G → Term.app f ys ∈ bank G →
    List.Forall₂ E xs ys → E (.app f xs) (.app f ys)

def Local (G : Rules) (x y : T) : Prop :=
  ∀ E : T → T → Prop, Admissible G E → E x y

theorem local_closed (G : Rules) : Admissible G (Local G) where
  equiv := ⟨fun x _ h => h.equiv.refl x,fun e E h => h.equiv.symm (e E h),
    fun p q E h => h.equiv.trans (p E h) (q E h)⟩
  root := fun r hr _ h => h.root r hr
  app := fun f xs ys mx my e E h => h.app f xs ys mx my (e.imp (fun _ _ p => p E h))

theorem sound (hg : ClosedRules G) (h : Local G x y) : conv G x y :=
  h (conv G) ⟨⟨conv.refl _,fun e => e.symm,fun p q => p.trans q⟩,
    fun _ m => mem_eq m (hg _ m).1 (hg _ m).2,fun f _ _ _ _ p => conv.args f p⟩

def classes (G : Rules) : Setoid {t : T // t ∈ bank G} where
  r a b := Local G a.val b.val
  iseqv := ⟨fun a => (local_closed G).equiv.refl a.val,
    fun h => (local_closed G).equiv.symm h,fun h e => (local_closed G).equiv.trans h e⟩

abbrev Q (G : Rules) := Quotient (classes G)

def fallback (G : Rules) : Q G := Quotient.mk (classes G) ⟨atom 0,first G⟩
def label (G : Rules) (x : T) : Q G :=
  if m : x ∈ bank G then Quotient.mk (classes G) ⟨x,m⟩ else fallback G

theorem label_iff (mx : x ∈ bank G) (my : y ∈ bank G) :
    label G x = label G y ↔ Local G x y := by
  rw [label,label,dif_pos mx,dif_pos my]
  exact ⟨fun e => Quotient.exact e,fun e => @Quotient.sound _ (classes G) ⟨x,mx⟩ ⟨y,my⟩ e⟩

theorem list_rel {xs ys : List T} (mx : ∀ x ∈ xs, x ∈ bank G)
    (my : ∀ y ∈ ys, y ∈ bank G) (e : xs.map (label G) = ys.map (label G)) :
    List.Forall₂ (Local G) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons => simp at e
  | cons a as ih =>
    cases ys with
    | nil => simp at e
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq] at e
      exact .cons ((label_iff (mx _ (List.mem_cons_self ..))
        (my _ (List.mem_cons_self ..))).mp e.1)
        (ih (fun _ m => mx _ (List.mem_cons_of_mem _ m))
          (fun _ m => my _ (List.mem_cons_of_mem _ m)) e.2)

def Defined (G : Rules) (f : Nat) (ms : List (Q G)) (xs : List T) : Prop :=
  Term.app f xs ∈ bank G ∧ xs.map (label G) = ms

theorem unique_value {f : Nat} {ms : List (Q G)} {xs ys}
    (p : Defined G f ms xs) (q : Defined G f ms ys) :
    label G (.app f xs) = label G (.app f ys) := by
  apply (label_iff p.1 q.1).mpr
  exact (local_closed G).app _ _ _ p.1 q.1
    (list_rel (fun _ m => child p.1 m) (fun _ m => child q.1 m) (p.2.trans q.2.symm))

open scoped Classical in
noncomputable def completion (G : Rules) (d : Q G) : SymbolInterp Nat (Q G) where
  op f ms := if h : ∃ xs, Defined G f ms xs then
    label G (.app f (Classical.choose h)) else d

theorem completion_value (d : Q G) (f : Nat) (xs : List T)
    (m : Term.app f xs ∈ bank G) :
    (completion G d).op f (xs.map (label G)) = label G (.app f xs) := by
  have ok : Defined G f (xs.map (label G)) xs := ⟨m,rfl⟩
  have h : ∃ ys, Defined G f (xs.map (label G)) ys := ⟨_,ok⟩
  simp only [completion,dif_pos h]
  exact unique_value (Classical.choose_spec h) ok

theorem evaluate (hg : ClosedRules G) (d : Q G) (ρ : Nat → Q G) (m : x ∈ bank G) :
    (completion G d).eval ρ x = label G x := by
  induction x using Term.rec' with
  | hvar z => exact (ground_mem hg m z .here).elim
  | happ f xs ih =>
    rw [SymbolInterp.eval_app,SymbolInterp.evalList_eq_map]
    have e := List.map_congr_left (f := (completion G d).eval ρ)
      (g := label G) (l := xs) (fun a ma => ih a ma (child m ma))
    rw [e]
    exact completion_value d f xs m

theorem valid (hg : ClosedRules G) (d : Q G) : (completion G d).RulesHold G := by
  intro r mr ρ
  obtain ⟨l,t⟩ := sides mr
  rw [evaluate hg d ρ l,evaluate hg d ρ t]
  exact (label_iff l t).mpr ((local_closed G).root r mr)

theorem exact_on_bank (hg : ClosedRules G) (mx : x ∈ bank G) (my : y ∈ bank G) :
    conv G x y ↔ Local G x y := by
  refine ⟨fun p => ?_,sound hg⟩
  have e := SymbolInterp.eval_eq_of_conv (valid hg (fallback G)) p (fun _ => fallback G)
  rw [evaluate hg _ _ mx,evaluate hg _ _ my] at e
  exact (label_iff mx my).mp e

theorem finite_bound (G : Rules) :
    ∃ inst : Fintype (Q G), @Fintype.card _ inst ≤ (bank G).length := by
  classical
  letI : Fintype {t : T // t ∈ bank G} := Fintype.ofFinset (bank G).toFinset
    (fun x => List.mem_toFinset)
  letI : Fintype (Q G) := Fintype.ofSurjective (Quotient.mk (classes G)) Quotient.mk_surjective
  refine ⟨inferInstance,?_⟩
  have le := Fintype.card_le_of_surjective (Quotient.mk (classes G)) Quotient.mk_surjective
  have size : Fintype.card {t : T // t ∈ bank G} ≤ (bank G).length := by
    have e : {t : T // t ∈ bank G} ≃ ↥(bank G).toFinset :=
      Equiv.subtypeEquivRight (fun t => List.mem_toFinset.symm)
    rw [Fintype.card_congr e,Fintype.card_coe]
    exact List.toFinset_card_le _
  exact le.trans size

theorem finite_separation (hg : ClosedRules G) (mx : x ∈ bank G) (my : y ∈ bank G)
    (sep : ¬ conv G x y) :
    ∃ (M : Type) (_ : Fintype M) (I : SymbolInterp Nat M),
      Fintype.card M ≤ (bank G).length ∧ I.RulesHold G ∧
      ∀ ρ, I.eval ρ x ≠ I.eval ρ y := by
  obtain ⟨inst,bound⟩ := finite_bound G
  refine ⟨Q G,inst,completion G (fallback G),bound,valid hg _,?_⟩
  intro ρ e
  rw [evaluate hg _ _ mx,evaluate hg _ _ my] at e
  exact sep (sound hg ((label_iff mx my).mp e))

theorem endpoint_iff {R : Rules} (s : Support R G)
    (n0 : NormalForm R (atom 0)) (n1 : NormalForm R (atom 1)) :
    Local G (atom 0) (atom 1) ↔
    ∃ a ∈ G, ∃ b ∈ G, a.rhs = atom 0 ∧ b.rhs = atom 1 ∧ Local G a.lhs b.lhs := by
  have k := local_closed G
  constructor
  · intro eq
    have p := sound (closed_of_support s) eq
    have ne : atom 0 ≠ atom 1 := by intro e;cases e
    obtain ⟨a,ha,ea⟩ := LeastGroundSupport.endpoint s 0 n0 ne p
    obtain ⟨b,hb,eb⟩ := LeastGroundSupport.endpoint s 1 n1 (Ne.symm ne) p.symm
    refine ⟨a,ha,b,hb,ea,eb,k.equiv.trans (k.root _ ha) (k.equiv.trans ?_ (k.equiv.symm (k.root _ hb)))⟩
    rwa [ea,eb]
  · rintro ⟨a,ha,b,hb,ea,eb,eq⟩
    rw [← ea,← eb]
    exact k.equiv.trans (k.equiv.symm (k.root _ ha)) (k.equiv.trans eq (k.root _ hb))

end ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure

#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.seeds
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.bank
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.ClosedRules
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.closed_of_support
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.bank_spec
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.seed_mem
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.first
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.second
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.sides
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.child
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.ground_mem
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Admissible
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Local
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.local_closed
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.sound
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.classes
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Q
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.fallback
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.label
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.label_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.list_rel
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.Defined
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.unique_value
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.completion_value
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.evaluate
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.valid
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.exact_on_bank
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.finite_bound
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.finite_separation
#print axioms ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure.endpoint_iff
