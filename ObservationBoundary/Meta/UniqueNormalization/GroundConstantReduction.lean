import ObservationBoundary.Meta.UniqueNormalization.VariableReduction
import ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion

set_option autoImplicit false

/-!
# One numbered signature and closed terms throughout a witness

The symbols zero and one are nullary term constructors at the endpoints.
They carry no arithmetic. A ground path uses the original rewrite rules
with substitutions. Only the terms on the path are required to be ground.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion
open ObservationBoundary.Meta.UniqueNormalization.VariableReduction

universe u v
variable {σ : Type u} {ν : Type v}

def symbols : Term σ Nat → List σ
  | .var _ => []
  | .app f xs => f :: xs.flatMap symbols

def CoversSymbols (e : σ → Nat) (d : Nat → σ) (t : Term σ Nat) : Prop :=
  ∀ f ∈ symbols t, d (e f) = f

def Supported (e : σ → Nat) (d : Nat → σ) (R : TRS σ Nat) : Prop :=
  ∀ r ∈ R, CoversSymbols e d r.lhs ∧ CoversSymbols e d r.rhs

theorem code (R : TRS σ Nat) (a b : σ) (ne : a ≠ b) :
    ∃ (e : σ → Nat) (d : Nat → σ), e a = 0 ∧ e b = 1 ∧ d 0 = a ∧ d 1 = b ∧
      Supported e d R := by
  classical
  let names := R.flatMap (fun r => symbols r.lhs ++ symbols r.rhs)
  let e := fun x => if x = a then 0 else if x = b then 1 else names.idxOf x + 2
  let d : Nat → σ := fun k => if k = 0 then a else if k = 1 then b else
    if h : k - 2 < names.length then names[k - 2] else a
  have back : ∀ x ∈ names, d (e x) = x := by
    intro x hx
    by_cases ea : x = a
    · subst x; simp [e,d]
    by_cases eb : x = b
    · subst x; simp [e,d,ea]
    have h : names.idxOf x < names.length := List.idxOf_lt_length_iff.mpr hx
    simp [e,d,ea,eb,h,List.getElem_idxOf h]
  refine ⟨e,d,by simp [e],by simp [e,Ne.symm ne],by simp [d],by simp [d],?_⟩
  intro r hr
  exact ⟨fun f hf => back f (List.mem_flatMap.mpr ⟨r,hr,List.mem_append_left _ hf⟩),
    fun f hf => back f (List.mem_flatMap.mpr ⟨r,hr,List.mem_append_right _ hf⟩)⟩

theorem sub_cover {e : σ → Nat} {d : Nat → σ} {f : σ} {xs : List (Term σ Nat)}
    (h : CoversSymbols e d (.app f xs)) {a} (ha : a ∈ xs) : CoversSymbols e d a :=
  fun x hx => h x (by rw [symbols]; exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,ha,hx⟩))

theorem down_cover {e : σ → Nat} {d : Nat → σ} {x y}
    (h : Subterm x y) (c : CoversSymbols e d y) : CoversSymbols e d x := by
  induction h with
  | refl => exact c
  | arg ha _ ih => exact ih (sub_cover c ha)

theorem roundtrip {e : σ → Nat} {d : Nat → σ} {x} (h : CoversSymbols e d x) :
    Term.mapSym d (Term.mapSym e x) = x := by
  induction x using Term.rec' with
  | hvar => rfl
  | happ f xs ih =>
    have idf := h f (by simp [symbols])
    simp only [Term.mapSym_app,Term.mapSymList_eq_map,List.map_map,idf]
    congr 1
    exact (List.map_congr_left (g := id) (fun a ha => ih a ha (sub_cover h ha))).trans
      (List.map_id _)

theorem rules_back {e : σ → Nat} {d : Nat → σ} {R : TRS σ Nat}
    (h : Supported e d R) : (R.map (Rule.mapSym e)).map (Rule.mapSym d) = R := by
  rw [List.map_map]
  have aux : ∀ r ∈ R, Rule.mapSym d (Rule.mapSym e r) = r := by
    intro r hr
    obtain ⟨l,u⟩ := h _ hr
    cases r
    simp only [Rule.mapSym,roundtrip l,roundtrip u]
  exact (List.map_congr_left (g := id) aux).trans (List.map_id _)

theorem keep_overlap {e : σ → Nat} {d : Nat → σ} {R : TRS σ Nat}
    (h : Supported e d R) (orig : NonOmegaOverlapping R) :
    NonOmegaOverlapping (R.map (Rule.mapSym e)) := by
  intro r hr s hs q sub app omega
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
  obtain ⟨t,ht,rfl⟩ := subterm_of_mapSym (g := e) sub
  rw [Term.isApp_mapSym] at app
  have old := omegaUnifiable_mapSym d omega
  change OmegaUnifiable _ (Term.mapSym d (Term.mapSym e b.lhs)) at old
  rw [roundtrip (down_cover ht (h _ ha).1),roundtrip (h _ hb).1] at old
  obtain ⟨rfl,eq⟩ := orig a ha b hb t ht app old
  exact ⟨rfl,congrArg (Term.mapSym e) eq⟩

theorem keep_vars (e : σ → Nat) {R : TRS σ Nat} (orig : Legal R) :
    Legal (R.map (Rule.mapSym e)) := by
  intro r hr x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  exact VarOccurs.mapSym e (orig _ ha x (VarOccurs.of_mapSym e hx))

def atom (i : Nat) : Term Nat Nat := .app i []

theorem keep_normal {e : σ → Nat} {d : Nat → σ} {R : TRS σ Nat}
    (h : Supported e d R) {i : Nat} (n : NormalForm R (.app (d i) [])) :
    NormalForm (R.map (Rule.mapSym e)) (atom i) := by
  intro y st
  have s := Step.mapSym d st
  rw [rules_back h] at s
  exact n _ s

def closeVar : Subst Nat Nat := fun _ => atom 0

theorem closed (x : Term Nat Nat) : Ground (Subst.apply closeVar x) := by
  intro a ha
  obtain ⟨y,_,hy⟩ := VarOccurs.of_apply ha
  change VarOccurs a (.app 0 []) at hy
  cases hy with | arg he _ => simp at he

theorem close_path {R : TRS Nat Nat} {x y} (h : conv R x y) :
    ∃ ts, Path R (Subst.apply closeVar x) ts (Subst.apply closeVar y) ∧
      ∀ t ∈ ts, Ground t := by
  induction h with
  | refl => exact ⟨[],.nil,by simp⟩
  | @tail t u _ st ih =>
    obtain ⟨ts,p,all⟩ := ih
    have e := st.imp (Step.subst closeVar) (Step.subst closeVar)
    refine ⟨_,p.snoc e,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact all a h
    · obtain rfl := List.mem_singleton.mp h
      exact closed _

def Witness (R : TRS Nat Nat) (ts : List (Term Nat Nat)) : Prop :=
  NonOmegaOverlapping R ∧ Legal R ∧ NormalForm R (atom 0) ∧ NormalForm R (atom 1) ∧
    Path R (atom 0) ts (atom 1) ∧ ∀ t ∈ ts, Ground t

def Exclusion : Prop := ∀ R ts, ¬ Witness R ts

theorem numbered {R : TRS σ Nat} (hn : NonOmegaOverlapping R) (hv : Legal R)
    (bad : DistinctConstants R) : ∃ T ts, Witness T ts := by
  obtain ⟨a,b,ne,na,nb,c⟩ := bad
  obtain ⟨e,d,ea,eb,da,db,supp⟩ := code R a b ne
  have ch := conv.mapSym e c
  simp only [Term.mapSym_app,Term.mapSymList_nil,ea,eb] at ch
  obtain ⟨ts,p,g⟩ := close_path ch
  exact ⟨_,ts,keep_overlap supp hn,keep_vars e hv,keep_normal supp (by rwa [da]),
    keep_normal supp (by rwa [db]),p,g⟩

theorem reduce {P : RuleFamily σ ν} (hn : RuleFamily.NonOmegaOverlapping P)
    (hv : LegalFamily P) (bad : ¬ RuleFamily.UNconv P) : ∃ T ts, Witness T ts := by
  obtain ⟨R,hv1,hv2,d⟩ := reduce_failure hn hv bad
  exact numbered hv1 hv2 d

theorem arbitrary (ex : Exclusion) {P : RuleFamily σ ν}
    (hn : RuleFamily.NonOmegaOverlapping P) (hv : LegalFamily P) :
    RuleFamily.UNconv P := by
  by_contra bad
  obtain ⟨T,ts,w⟩ := reduce hn hv bad
  exact ex T ts w

theorem refutes {T ts} (w : Witness T ts) : ¬ UNconv T := by
  intro hu
  have eq := hu _ _ w.2.2.1 w.2.2.2.1 (path_iff.mpr ⟨_,w.2.2.2.2.1⟩)
  cases eq

theorem fixed_iff : Exclusion ↔ AllUnique Nat Nat := by
  constructor
  · intro ex R hn hv
    exact RuleFamily.un_ofList_iff.mp
      (arbitrary ex (P := RuleFamily.ofList R) (RuleFamily.nonOmega_ofList_iff.mpr hn) hv)
  · intro h R ts w
    exact refutes w (h R w.1 w.2.1)

theorem both (ex : Exclusion) {R : TRS σ ν}
    (hn : NonOmegaOverlapping R) (hv : Legal R) : UNconv R ∧ UNred R := by
  have h : UNconv R := RuleFamily.un_ofList_iff.mp
    (arbitrary ex (P := RuleFamily.ofList R) (RuleFamily.nonOmega_ofList_iff.mpr hn) hv)
  exact ⟨h,UNred_of_UNconv h⟩

end ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction

#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.symbols
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.CoversSymbols
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.Supported
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.code
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.sub_cover
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.down_cover
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.roundtrip
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.rules_back
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.keep_overlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.keep_vars
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.atom
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.keep_normal
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.closeVar
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.closed
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.close_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.Witness
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.Exclusion
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.numbered
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.reduce
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.arbitrary
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.refutes
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.fixed_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction.both
