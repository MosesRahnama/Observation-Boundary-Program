/-
Copyright (c) 2027 Moses Rahnama. All rights reserved.
Source-available. The repository license governs use.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.UniqueNormalization.ObserverDescent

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
# Recurring pairs of rule calls

A class collision forces a finite closed walk of pairs. Some transition
in this walk reads a proper application below the right root. Each such
application contains a variable.
-/

open scoped Classical

def Moves (R G : Rules) (k : Key) (n : T → Nat) (z w : Vertex) : Prop :=
  defect G k z ∧ defect G k w ∧ ∃ q r, Call R G k n z w q r

def vertices (G : Rules) : Finset Vertex :=
  (bank G).toFinset ×ˢ (bank G).toFinset

noncomputable def forward (R G : Rules) (k : Key) (n : T → Nat) (z : Vertex) : Finset Vertex :=
  (vertices G).filter (Relation.ReflTransGen (Moves R G k n) z)

variable {z w : Vertex}

theorem self_mem (R : Rules) (n : T → Nat) (h : defect G k z) :
    z ∈ forward R G k n z :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr h.1,List.mem_toFinset.mpr h.2.1⟩, .refl⟩

theorem forward_sub (e : Moves R G k n z w) :
    forward R G k n w ⊆ forward R G k n z := by
  intro t ht
  obtain ⟨m,h⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨m,.head e h⟩

theorem min_vertex {D : Vertex → Prop} (h : ∃ z, D z) (c : Vertex → Nat) :
    ∃ z, D z ∧ ∀ w, D w → c z ≤ c w := by
  obtain ⟨z,m⟩ := h
  have h' : ∃ i, ∃ w, D w ∧ c w = i := ⟨_,z,m,rfl⟩
  obtain ⟨w,d,e⟩ := Nat.find_spec h'
  exact ⟨w,d,fun v u => e ▸ Nat.find_min' h' ⟨v,u,rfl⟩⟩

theorem recurring (sup : Support R G) (no : NonOmegaOverlapping R) (hv : Legal R)
    (p : Minimal R G k n) (lost : LostTest G k) :
    ∃ z w q r, defect G k z ∧ defect G k w ∧ Call R G k n z w q r ∧
      ProperSubterm q r.rhs ∧ Relation.ReflTransGen (Moves R G k n) w z := by
  obtain ⟨a,b,h⟩ := lost_iff_split.mp lost
  let f := fun u => (forward R G k n u).card
  obtain ⟨u,hu,lo⟩ := min_vertex (D := defect G k) ⟨(a,b),h⟩ f
  obtain ⟨z,⟨hz,he⟩,least⟩ := min_vertex (D := fun t => defect G k t ∧ f t = f u)
    ⟨u,hu,rfl⟩ (cost n)
  obtain ⟨w,q,r,hw,c⟩ := step sup no hv p hz
  have e : Moves R G k n z w := ⟨hz,hw,q,r,c⟩
  have same : forward R G k n w = forward R G k n z :=
    Finset.eq_of_subset_of_card_le (forward_sub e) (show f z ≤ f w from he ▸ lo w hw)
  have wf : f w = f u := (congrArg Finset.card same).trans he
  have next := least w ⟨hw,wf⟩
  have back : z ∈ forward R G k n w := same.symm ▸ self_mem R n hz
  refine ⟨z,w,q,r,hz,hw,c,?_,(Finset.mem_filter.mp back).2⟩
  obtain ⟨_,_,_,_,_,sub,lt⟩ := c.info
  exact sub.eq_or_properSubterm.resolve_left (fun eq => (Nat.not_lt_of_ge next) (lt eq))

def Arc (R : Rules) (i j : Nat × Nat) : Prop :=
  ∃ r ∈ R, ∃ q, Subterm q r.rhs ∧ q.isApp = true ∧ ¬ Ground q ∧ top r.lhs = i ∧ top q = j

def InternalCycle (R : Rules) : Prop :=
  ∃ r ∈ R, ∃ q, ProperSubterm q r.rhs ∧ q.isApp = true ∧ ¬ Ground q ∧
    Relation.ReflTransGen (Arc R) (top q) (top r.lhs)

theorem moves_arc (e : Moves R G k n z w) : Arc R (top z.1) (top w.1) := by
  obtain ⟨_,_,q,r,c⟩ := e
  obtain ⟨hr,l,h,ap,ng,sub,_⟩ := c.info
  exact ⟨r,hr,q,sub,ap,ng,l.symm,h.symm⟩

theorem moves_star (e : Relation.ReflTransGen (Moves R G k n) w z) :
    Relation.ReflTransGen (Arc R) (top w.1) (top z.1) := by
  induction e with
  | refl => exact .refl
  | tail _ a ih => exact .tail ih (moves_arc a)

theorem cycle_of_inconsistent (no : NonOmegaOverlapping R) (hv : Legal R)
    (h : RigidConsistentProjection.Inconsistent R G) : InternalCycle R := by
  obtain ⟨k,n,p⟩ := smallest h.1 no hv
  obtain ⟨z,w,q,r,_,_,tr,proper,back⟩ := recurring h.1 no hv p (loss p.1 h.2)
  obtain ⟨hr,e,f,ap,ng,_⟩ := tr.info
  refine ⟨r,hr,q,proper,ap,ng,?_⟩
  rw [← f,← e]
  exact moves_star back

theorem cycle_of_accepted (h : acceptSupport R G = true) : InternalCycle R := by
  obtain ⟨no,hv,_,_,sup,_⟩ := acceptance.mp h
  obtain ⟨x,y,hx,hy,_,loc,ne⟩ := RigidConsistentProjection.obstruction_clash_only h
  apply cycle_of_inconsistent no hv (G := G)
  refine ⟨sup,fun c => ne ?_⟩
  rw [RigidConsistentProjection.obs_eq_shape,RigidConsistentProjection.obs_eq_shape]
  exact c _ _ hx hy (loc _ (saturated G))

/-! ## Orders on symbols and arities -/

universe u v' w'
variable {α : Type u} {β : Type v'} {γ : Type w'}

def level (h : α → Nat → Nat) : Term α β → Nat
  | .var _ => 0
  | .app f xs => h f xs.length

/-- The comparison applies only to applications that contain a variable. -/
def OrderedRule (h : α → Nat → Nat) (r : Rule α β) : Prop :=
  ∀ q, Subterm q r.rhs → q.isApp = true → (∃ i, VarOccurs i q) →
    level h q ≤ level h r.lhs ∧ (q ≠ r.rhs → level h q < level h r.lhs)

def Ordered (h : α → Nat → Nat) (S : TRS α β) : Prop :=
  ∀ r ∈ S, OrderedRule h r

theorem level_nat (h : Nat → Nat → Nat) (t : T) (e : t.isApp = true) :
    level h t = h (top t).1 (top t).2 := by
  cases t with
  | var => cases e
  | app => rfl

theorem arc_decrease {h : Nat → Nat → Nat} (ho : Ordered h R)
    {a b : Nat × Nat} (e : Arc R a b) : h b.1 b.2 ≤ h a.1 a.2 := by
  obtain ⟨r,hr,q,sub,ap,ng,rfl,rfl⟩ := e
  unfold Ground at ng
  push_neg at ng
  have le := (ho r hr q sub ap ng).1
  rwa [level_nat h _ ap,level_nat h _ r.lhs_isApp] at le

theorem no_cycle {h : Nat → Nat → Nat} (ho : Ordered h R) : ¬ InternalCycle R := by
  rintro ⟨r,hr,q,prop,ap,ng,back⟩
  unfold Ground at ng
  push_neg at ng
  have lt := (ho r hr q (Subterm.of_properSubterm prop) ap ng).2
    (fun e => (Nat.ne_of_lt prop.size_lt) (congrArg Term.size e))
  rw [level_nat h _ ap,level_nat h _ r.lhs_isApp] at lt
  apply (Nat.not_le_of_lt lt)
  suffices ∀ a b, Relation.ReflTransGen (Arc R) a b → h b.1 b.2 ≤ h a.1 a.2 from
    this _ _ back
  intro a b t
  induction t with
  | refl => exact le_rfl
  | tail _ e ih => exact (arc_decrease ho e).trans ih

theorem rename_symbols {h : α → Nat → Nat} {g : γ → Nat → Nat} (f : α → γ)
    {r : Rule α β} (ord : OrderedRule h r)
    (left : level g (Term.mapSym f r.lhs) = level h r.lhs)
    (right : ∀ q, Subterm q r.rhs → level g (Term.mapSym f q) = level h q) :
    OrderedRule g (Rule.mapSym f r) := by
  intro p ht ap ex
  change Subterm p (Term.mapSym f r.rhs) at ht
  obtain ⟨q,sub,rfl⟩ := subterm_of_mapSym ht
  rw [Term.isApp_mapSym] at ap
  obtain ⟨i,occ⟩ := ex
  obtain ⟨le,lt⟩ := ord _ sub ap ⟨i,VarOccurs.of_mapSym f occ⟩
  change level g (Term.mapSym f q) ≤ level g (Term.mapSym f r.lhs) ∧
    (Term.mapSym f q ≠ Term.mapSym f r.rhs → level g (Term.mapSym f q) < level g (Term.mapSym f r.lhs))
  rw [right _ sub,left]
  exact ⟨le,fun e => lt (fun he => e (congrArg (Term.mapSym f) he))⟩

theorem occurs_above {p t : Term α β} {i : β} (sub : Subterm p t)
    (occ : VarOccurs i p) : VarOccurs i t := by
  induction sub with
  | refl => exact occ
  | arg m _ ih => exact .arg m ih

theorem extend_order {h : α → Nat → Nat} {S : TRS α β} (ord : Ordered h S)
    (L : Bool → List (Term α β)) :
    Ordered (Sum.elim h (fun _ _ => 0)) (extend S L) := by
  intro t m
  rcases member m with ⟨r,hr,rfl⟩|⟨i,rfl⟩
  · have back (s : Term α β) :
        level (Sum.elim h (fun _ _ => 0)) (Term.mapSym old s) = level h s := by
      cases s <;> simp [Term.mapSym_app,Term.mapSymList_eq_map,level,old]
    exact rename_symbols old (ord _ hr) (back _) (fun _ _ => back _)
  · rintro p sub _ ⟨j,hj⟩
    have v : VarOccurs j (mark i : Term (Alphabet α) β) := occurs_above sub hj
    cases v with | arg m _ => simp at m

theorem number_order {h : α → Nat → Nat} {S : TRS α Nat}
    (ord : Ordered h S) {e : α → Nat} {d : Nat → α} (cov : Supported e d S) :
    Ordered (fun j => h (d j)) (S.map (Rule.mapSym e)) := by
  have back (s : Term α Nat) (hs : CoversSymbols e d s) :
      level (fun j => h (d j)) (Term.mapSym e s) = level h s := by
    cases s with
    | var => rfl
    | app f ts =>
      have eq := hs f (by simp [symbols])
      simp [Term.mapSym_app,Term.mapSymList_eq_map,level,eq]
  intro u hu
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  exact rename_symbols e (ord _ hr) (back _ (cov _ hr).1)
    (fun _ sub => back _ (down_cover sub (cov _ hr).2))

theorem variable_order {h : α → Nat → Nat} {S : TRS α β} (ord : Ordered h S)
    (e : β → Nat) : Ordered h (VariableReduction.change e S) := by
  have back (s : Term α β) : level h (Term.mapVar e s) = level h s := by
    cases s <;> simp [level,Term.mapVar_app,Term.mapVarList_eq_map]
  intro u hu p sub ap ex
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  change Subterm p (Term.mapVar e r.rhs) at sub
  obtain ⟨q,m,rfl⟩ := VariableReduction.unmap_subterm _ _ sub
  have aq : q.isApp = true := by
    cases q with
    | var => cases ap
    | app => rfl
  obtain ⟨i,o⟩ := ex
  obtain ⟨j,oj,_⟩ := VariableReduction.recover e i q o
  obtain ⟨le,lt⟩ := ord _ hr q m aq ⟨j,oj⟩
  change level h (Term.mapVar e q) ≤ level h (Term.mapVar e r.lhs) ∧
    (Term.mapVar e q ≠ Term.mapVar e r.rhs → level h (Term.mapVar e q) < level h (Term.mapVar e r.lhs))
  rw [back,back]
  exact ⟨le,fun ne => lt (fun he => ne (congrArg (Term.mapVar e) he))⟩

theorem no_constants {h : α → Nat → Nat} {S : TRS α Nat}
    (hn : NonOmegaOverlapping S) (hv : Legal S) (ord : Ordered h S) :
    ¬ DistinctConstants S := by
  rintro ⟨a,b,ne,na,nb,c⟩
  obtain ⟨e,d,ea,eb,da,db,supp⟩ := code S a b ne
  have ch := conv.mapSym e c
  simp only [Term.mapSym_app,Term.mapSymList_nil,ea,eb] at ch
  obtain ⟨ts,st,cg⟩ := close_path ch
  have m : Witness (S.map (Rule.mapSym e)) ts :=
    ⟨keep_overlap supp hn, keep_vars e hv, keep_normal supp (by rwa [da]),
      keep_normal supp (by rwa [db]),st,cg⟩
  obtain ⟨K,ok⟩ := support_of_path ((accepts_iff ..).mpr m)
  exact no_cycle (number_order ord supp) (cycle_of_accepted ok)

theorem unique_nat {h : α → Nat → Nat} {S : TRS α Nat}
    (hn : NonOmegaOverlapping S) (hv : Legal S) (ord : Ordered h S) :
    UNconv S := by
  by_contra bad
  obtain ⟨L,hl,v,c⟩ := counterexample_transfer hn hv bad
  exact no_constants hl v (extend_order ord L) c

theorem unique {h : α → Nat → Nat} {S : TRS α β}
    (hn : NonOmegaOverlapping S) (hv : Legal S) (ord : Ordered h S) :
    UNconv S ∧ UNred S := by
  have result : UNconv S := by
    intro x y nx ny xy
    obtain ⟨e,δ,hr,hx,hy⟩ := VariableReduction.finite_code S x y
    have eq := unique_nat (VariableReduction.nonoverlap e hn) (VariableReduction.legal e hv)
      (variable_order ord e) _ _ (VariableReduction.push_normal hx nx)
      (VariableReduction.push_normal hy ny) (VariableReduction.push_conv hr xy)
    have q := congrArg (VariableReduction.readTerm δ) eq
    rwa [VariableReduction.decode _ _ hx,VariableReduction.decode _ _ hy] at q
  exact ⟨result,UNred_of_UNconv result⟩

theorem family {P : RuleFamily α β} (hn : RuleFamily.NonOmegaOverlapping P)
    (hv : VariableReduction.LegalFamily P)
    (ord : ∀ S, RuleFamily.FinitePart P S → ∃ h, Ordered h S) :
    RuleFamily.UNconv P := by
  apply RuleFamily.un_of_finite_parts
  intro S hs
  obtain ⟨h,ok⟩ := ord S hs
  exact (unique (RuleFamily.nonOmega_finite hn hs) (fun r hr => hv _ (hs r hr)) ok).1

/-! ## Cycles in arbitrary rule families -/

def symbolArity : Term α β → Option (α × Nat)
  | .var _ => none
  | .app f xs => some (f,xs.length)

def FamilyEdge (P : RuleFamily α β) (i j : Option (α × Nat)) : Prop :=
  ∃ r, P r ∧ ∃ q, Subterm q r.rhs ∧ q.isApp = true ∧ (∃ x, VarOccurs x q) ∧
    symbolArity r.lhs = i ∧ symbolArity q = j

def RecurringCall (P : RuleFamily α β) : Prop :=
  ∃ r, P r ∧ ∃ q, ProperSubterm q r.rhs ∧ q.isApp = true ∧ (∃ x, VarOccurs x q) ∧
    Relation.ReflTransGen (FamilyEdge P) (symbolArity q) (symbolArity r.lhs)

variable {P : RuleFamily α β} {S : TRS α β} {i j : Option (α × Nat)}

/-- Counts only heads occurring on the left of a rule in the chosen finite part. -/
noncomputable def reached (S : TRS α β) (i : Option (α × Nat)) : Finset (Option (α × Nat)) :=
  (S.map (fun r => symbolArity r.lhs)).toFinset.filter
    (Relation.ReflTransGen (FamilyEdge (RuleFamily.ofList S)) i)

noncomputable def height (S : TRS α β) (f : α) (n : Nat) : Nat :=
  (reached S (some (f,n))).card

theorem level_height (S : TRS α β) (q : Term α β) (a : q.isApp = true) :
    level (height S) q = (reached S (symbolArity q)).card := by
  cases q with
  | var => cases a
  | app => rfl

theorem monotone_back (e : FamilyEdge (RuleFamily.ofList S) i j) :
    reached S j ⊆ reached S i := by
  intro f hf
  obtain ⟨m,p⟩ := Finset.mem_filter.mp hf
  exact Finset.mem_filter.mpr ⟨m,.head e p⟩

theorem height_ordered (h : ¬ RecurringCall (RuleFamily.ofList S)) :
    Ordered (height S) S := by
  intro r m q sub ap occ
  have e : FamilyEdge (RuleFamily.ofList S) (symbolArity r.lhs) (symbolArity q) :=
    ⟨r,m,q,sub,ap,occ,rfl,rfl⟩
  have incl := monotone_back e
  rw [level_height S _ ap,level_height S _ r.lhs_isApp]
  refine ⟨Finset.card_le_card incl,fun ne => ?_⟩
  have mem : symbolArity r.lhs ∈ reached S (symbolArity r.lhs) :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,m,rfl⟩),.refl⟩
  refine Finset.card_lt_card ⟨incl,fun rev => h ?_⟩
  exact ⟨r,m,q,sub.eq_or_properSubterm.resolve_left ne,ap,occ,(Finset.mem_filter.mp (rev mem)).2⟩

theorem family_path_mono {Q : RuleFamily α β} (sub : ∀ r, P r → Q r)
    (p : Relation.ReflTransGen (FamilyEdge P) i j) :
    Relation.ReflTransGen (FamilyEdge Q) i j := by
  induction p with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨r,m,b⟩ := e
    exact .tail ih ⟨r,sub _ m,b⟩

theorem finite_levels (h : ¬ RecurringCall P) (sub : RuleFamily.FinitePart P S) :
    Ordered (height S) S := by
  apply height_ordered
  rintro ⟨r,m,q,t,a,v,back⟩
  exact h ⟨r,sub r m,q,t,a,v,family_path_mono (P := RuleFamily.ofList S) sub back⟩

def readLevel (h : α → Nat → Nat) : Option (α × Nat) → Nat
  | none => 0
  | some (f,n) => h f n

theorem read_level (h : α → Nat → Nat) (t : Term α β) :
    readLevel h (symbolArity t) = level h t := by cases t <;> rfl

/-- A return path uses finitely many rules, even in an infinite family. -/
theorem path_part (p : Relation.ReflTransGen (FamilyEdge P) i j) :
    ∃ S, RuleFamily.FinitePart P S ∧
      ∀ h, Ordered h S → readLevel h j ≤ readLevel h i := by
  induction p with
  | refl => exact ⟨[],(fun _ m => by cases m),fun _ _ => le_rfl⟩
  | tail _ e ih =>
    obtain ⟨r,m,q,b,a,x,rfl,rfl⟩ := e
    obtain ⟨S,mem,lower⟩ := ih
    refine ⟨r :: S,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|t
      · exact m
      · exact mem u t
    · intro h ord
      have l := lower h (fun u hu => ord u (List.mem_cons_of_mem r hu))
      rw [read_level] at l
      rw [read_level]
      exact (ord r (List.mem_cons_self ..) q b a x).1.trans l

theorem levels_iff :
    (∀ S, RuleFamily.FinitePart P S → ∃ h, Ordered h S) ↔ ¬ RecurringCall P := by
  constructor
  · rintro lev ⟨r,m,q,proper,ap,occ,back⟩
    obtain ⟨S,mem,lower⟩ := path_part back
    have hp : RuleFamily.FinitePart P (r :: S) := by
      intro u hu
      rcases List.mem_cons.mp hu with rfl|t
      · exact m
      · exact mem u t
    obtain ⟨h,ord⟩ := lev _ hp
    have l := lower h (fun u hu => ord u (List.mem_cons_of_mem r hu))
    rw [read_level,read_level] at l
    have lt := (ord r (List.mem_cons_self ..) q (Subterm.of_properSubterm proper) ap occ).2
      (fun eq => (Nat.ne_of_lt proper.size_lt) (congrArg Term.size eq))
    exact (Nat.not_le_of_lt lt) l
  · exact fun h S sub => ⟨height S,finite_levels h sub⟩

theorem cycle_of_failure (hn : RuleFamily.NonOmegaOverlapping P)
    (hv : VariableReduction.LegalFamily P) (bad : ¬ RuleFamily.UNconv P) :
    RecurringCall P := by
  by_contra no
  exact bad (family hn hv (levels_iff.mpr no))

def FamilyUNred (P : RuleFamily α β) : Prop :=
  ∀ s t u, RuleFamily.NormalForm P t → RuleFamily.NormalForm P u →
    Relation.ReflTransGen (RuleFamily.Step P) s t →
    Relation.ReflTransGen (RuleFamily.Step P) s u → t = u

theorem family_red (un : RuleFamily.UNconv P) : FamilyUNred P := by
  intro s t u nt nu a b
  apply un t u nt nu
  have pre : RuleFamily.Conv P t s := by
    clear b nt nu
    induction a with
    | refl => exact .refl
    | tail _ e ih => exact .head (.inr e) ih
  clear a nt nu
  induction b with
  | refl => exact pre
  | tail _ e ih => exact .tail ih (.inl e)

theorem family_both (hn : RuleFamily.NonOmegaOverlapping P)
    (hv : VariableReduction.LegalFamily P)
    (ord : ∀ S, RuleFamily.FinitePart P S → ∃ h, Ordered h S) :
    RuleFamily.UNconv P ∧ FamilyUNred P :=
  ⟨family hn hv ord,family_red (family hn hv ord)⟩

end ObservationBoundary.Meta.UniqueNormalization.ObserverFusion
