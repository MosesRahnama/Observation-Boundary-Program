import ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension

set_option autoImplicit false

/-!
# Finite variable support of a counterexample

The encoding needs a left inverse only for variables of the rules and of
the two normal endpoints. An intermediate term can use arbitrary variables.
Decoding takes values in terms, so the empty variable type is included.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.VariableReduction

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension

universe u v w
variable {σ : Type u} {ν : Type v} {μ : Type w}

def renamed (e : ν → Nat) (r : Rule σ ν) : Rule σ Nat where
  lhs := Term.mapVar e r.lhs
  rhs := Term.mapVar e r.rhs
  lhs_isApp := by
    obtain ⟨_,_,eq⟩ := Rule.lhs_app r
    rw [eq]
    rfl

def change (e : ν → Nat) (R : TRS σ ν) : TRS σ Nat := R.map (renamed e)

theorem collect (e : ν → μ) (x : ν) (t : Term σ ν) :
    VarOccurs x t → VarOccurs (e x) (Term.mapVar e t) := by
  intro h
  induction h with
  | here => exact .here
  | arg m _ ih =>
    rw [Term.mapVar_app,Term.mapVarList_eq_map]
    exact .arg (List.mem_map_of_mem m) ih

theorem recover (e : ν → μ) (x : μ) (t : Term σ ν)
    (h : VarOccurs x (Term.mapVar e t)) : ∃ y, VarOccurs y t ∧ e y = x := by
  induction t using Term.rec' with
  | hvar y =>
    rw [Term.mapVar_var] at h
    cases h
    exact ⟨_,.here,rfl⟩
  | happ f xs ih =>
    rw [Term.mapVar_app,Term.mapVarList_eq_map] at h
    obtain ⟨a,m,o⟩ := VarOccurs.app_inv h
    obtain ⟨b,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,hy,eq⟩ := ih b n o
    exact ⟨y,.arg n hy,eq⟩

theorem legal (e : ν → Nat) {R : TRS σ ν} (hv : Legal R) : Legal (change e R) := by
  intro r hr x hx
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp hr
  obtain ⟨y,hy,rfl⟩ := recover e x s.rhs hx
  exact collect e y s.lhs (hv _ m _ hy)

theorem unmap_subterm (e : ν → μ) (t : Term σ ν) {u : Term σ μ}
    (h : Subterm u (Term.mapVar e t)) : ∃ s, Subterm s t ∧ u = Term.mapVar e s := by
  induction t using Term.rec' generalizing u with
  | hvar x =>
    rw [Term.mapVar_var] at h
    exact ⟨_,.refl _,h.eq_of_var⟩
  | happ f xs ih =>
    rw [Term.mapVar_app,Term.mapVarList_eq_map] at h
    cases h with
    | refl => exact ⟨_,.refl _,by rw [Term.mapVar_app,Term.mapVarList_eq_map]⟩
    | arg mem st =>
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
      obtain ⟨q,hq,eq⟩ := ih a m st
      exact ⟨q,.arg m hq,eq⟩

theorem apply_copy (e : ν → Nat) (f : ν → ν ⊕ ν) (g : Nat → Nat ⊕ Nat)
    (side : ∀ x, Sum.map e e (f x) = g (e x))
    (θ : InfSubst σ (Nat ⊕ Nat) Unit) (t : Term σ ν) :
    InfApply (fun v => θ (Sum.map e e v)) (Term.mapVar f t) =
      InfApply θ (Term.mapVar g (Term.mapVar e t)) := by
  induction t using Term.rec' with
  | hvar x => simp [InfApply,side]
  | happ f xs ih =>
    simp only [Term.mapVar_app,Term.mapVarList_eq_map,InfApply,List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => ih a ha)

theorem reflect_omega (e : ν → Nat) {x y : Term σ ν}
    (h : OmegaUnifiable (Term.mapVar e x) (Term.mapVar e y)) : OmegaUnifiable x y := by
  obtain ⟨θ,eq⟩ := (omegaUnifiable_iff_infinite _ _).mp h
  apply omegaUnifiable_of_infinite
  refine ⟨fun v => θ (Sum.map e e v),?_⟩
  unfold leftCopy rightCopy
  rw [apply_copy e Sum.inl Sum.inl (fun _ => rfl),apply_copy e Sum.inr Sum.inr (fun _ => rfl)]
  exact eq

theorem nonoverlap (e : ν → Nat) {R : TRS σ ν}
    (h : NonOmegaOverlapping R) : NonOmegaOverlapping (change e R) := by
  intro r hr s hs u sub app uni
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp hr
  obtain ⟨b,n,rfl⟩ := List.mem_map.mp hs
  obtain ⟨q,hq,rfl⟩ := unmap_subterm e a.lhs sub
  have aq : q.isApp = true := by cases q <;> exact app
  obtain ⟨rfl,eq⟩ := h a m b n q hq aq (reflect_omega e uni)
  exact ⟨rfl,congrArg (Term.mapVar e) eq⟩

def readTerm (δ : Nat → Term σ ν) : Term σ Nat → Term σ ν
  | .var x => δ x
  | .app f xs => .app f (xs.map (readTerm δ))

theorem read_instance (δ : Nat → Term σ ν) (e : ν → Nat)
    (s : Subst σ Nat) (t : Term σ ν) :
    readTerm δ (Subst.apply s (Term.mapVar e t)) =
      Subst.apply (fun x => readTerm δ (s (e x))) t := by
  induction t using Term.rec' with
  | hvar x => rfl
  | happ f xs ih =>
    simp only [Term.mapVar_app,Term.mapVarList_eq_map,Subst.apply_app,
      Subst.applyList_eq_map,readTerm,List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => ih a ha)

theorem pull_step (δ : Nat → Term σ ν) (e : ν → Nat)
    {R : TRS σ ν} {x y : Term σ Nat} (h : Step (change e R) x y) :
    Step R (readTerm δ x) (readTerm δ y) := by
  induction h with
  | root root =>
    obtain ⟨r,hr,s,rfl,rfl⟩ := root
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp hr
    exact .root ⟨a,m,_,read_instance δ e s _,read_instance δ e s _⟩
  | arg f pre post _ ih =>
    simp only [readTerm,List.map_append,List.map_cons]
    exact .arg f _ _ ih

def Covers (δ : Nat → Term σ ν) (e : ν → Nat) (t : Term σ ν) : Prop :=
  ∀ x, VarOccurs x t → δ (e x) = .var x

theorem decode (δ : Nat → Term σ ν) (e : ν → Nat) {t : Term σ ν}
    (h : Covers δ e t) : readTerm δ (Term.mapVar e t) = t := by
  induction t using Term.rec' with
  | hvar x => simpa only [Term.mapVar_var,readTerm] using h x .here
  | happ f xs ih =>
    simp only [Term.mapVar_app,Term.mapVarList_eq_map,readTerm,List.map_map]
    congr 1
    exact (List.map_congr_left (g := id) (fun a ha => ih a ha (fun x hx => h x (.arg ha hx)))).trans (List.map_id _)

def Respects (δ : Nat → Term σ ν) (e : ν → Nat) (R : TRS σ ν) : Prop :=
  ∀ r ∈ R, Covers δ e r.lhs ∧ Covers δ e r.rhs

theorem push_instance (δ : Nat → Term σ ν) (e : ν → Nat) (s : Subst σ ν)
    (t : Term σ ν) (cover : Covers δ e t) :
    Term.mapVar e (Subst.apply s t) =
      Subst.apply (fun n => Term.mapVar e (Subst.apply s (δ n))) (Term.mapVar e t) := by
  induction t using Term.rec' with
  | hvar x =>
    simp only [Term.mapVar_var,Subst.apply_var,cover x .here]
  | happ f xs ih =>
    simp only [Term.mapVar_app,Term.mapVarList_eq_map,Subst.apply_app,
      Subst.applyList_eq_map,List.map_map]
    congr 1
    exact List.map_congr_left (fun a ha => ih a ha (fun x hx => cover x (.arg ha hx)))

theorem push_step {δ : Nat → Term σ ν} {e : ν → Nat}
    {R : TRS σ ν} (cov : Respects δ e R) {x y : Term σ ν} (h : Step R x y) :
    Step (change e R) (Term.mapVar e x) (Term.mapVar e y) := by
  induction h with
  | root root =>
    obtain ⟨r,hr,s,rfl,rfl⟩ := root
    exact .root ⟨renamed e r,List.mem_map_of_mem hr,_,
      push_instance δ e s _ (cov r hr).1,push_instance δ e s _ (cov r hr).2⟩
  | arg f pre post _ ih =>
    simp only [Term.mapVar_app,Term.mapVarList_eq_map,List.map_append,List.map_cons]
    exact .arg f _ _ ih

theorem push_conv {δ : Nat → Term σ ν} {e : ν → Nat}
    {R : TRS σ ν} (cov : Respects δ e R) {x y : Term σ ν} (h : conv R x y) :
    conv (change e R) (Term.mapVar e x) (Term.mapVar e y) := by
  induction h with
  | refl => exact conv.refl _ _
  | tail _ st ih =>
    refine ih.trans (conv.single ?_)
    exact st.imp (push_step cov) (push_step cov)

theorem push_normal {δ : Nat → Term σ ν} {e : ν → Nat}
    {R : TRS σ ν} {x : Term σ ν} (hx : Covers δ e x) (n : NormalForm R x) :
    NormalForm (change e R) (Term.mapVar e x) := by
  intro y st
  have h := pull_step δ e st
  rw [decode δ e hx] at h
  exact n _ h

theorem finite_code (R : TRS σ ν) (x y : Term σ ν) :
    ∃ (e : ν → Nat) (δ : Nat → Term σ ν), Respects δ e R ∧ Covers δ e x ∧ Covers δ e y := by
  classical
  let support := Term.varOccurrences x ++ Term.varOccurrences y ++
    R.flatMap (fun r => Term.varOccurrences r.lhs ++ Term.varOccurrences r.rhs)
  let e := fun a => support.idxOf a
  let δ : Nat → Term σ ν := fun n =>
    if h : n < support.length then .var support[n] else x
  have readback : ∀ a ∈ support, δ (e a) = .var a := by
    intro a ha
    have lt : support.idxOf a < support.length := List.idxOf_lt_length_iff.mpr ha
    simp only [δ,e,dif_pos lt,List.getElem_idxOf lt]
  have cv (t : Term σ ν) (inc : ∀ a ∈ Term.varOccurrences t, a ∈ support) :
      Covers δ e t := by
    intro a ha
    exact readback a (inc a ((varOccurs_iff_mem_varOccurrences _).mp ha))
  refine ⟨e,δ,?_,cv _ ?_,cv _ ?_⟩
  · intro r hr
    constructor
    · apply cv
      intro a ha
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_append_left _ ha⟩)
    · apply cv
      intro a ha
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,hr,List.mem_append_right _ ha⟩)
  · exact fun _ ha => List.mem_append_left _ (List.mem_append_left _ ha)
  · exact fun _ ha => List.mem_append_left _ (List.mem_append_right _ ha)

theorem lift_unique (h : AllUnique σ Nat) : AllUnique σ ν := by
  intro R hR hv x y nx ny xy
  obtain ⟨e,δ,hr,hx,hy⟩ := finite_code R x y
  have eq := h _ (nonoverlap e hR) (legal e hv) _ _
    (push_normal hx nx) (push_normal hy ny) (push_conv hr xy)
  have q := congrArg (readTerm δ) eq
  rwa [decode _ _ hx,decode _ _ hy] at q

def LegalFamily (P : RuleFamily σ ν) : Prop :=
  ∀ r, P r → ∀ x, VarOccurs x r.rhs → VarOccurs x r.lhs

theorem family_of_finite (h : AllUnique σ Nat) {P : RuleFamily σ ν}
    (hn : RuleFamily.NonOmegaOverlapping P) (hv : LegalFamily P) :
    RuleFamily.UNconv P := by
  apply RuleFamily.un_of_finite_parts
  intro R hR
  exact lift_unique h R (RuleFamily.nonOmega_finite hn hR) (fun r hr => hv _ (hR r hr))

theorem family_of_separation (h : Separate (Alphabet σ) Nat) {P : RuleFamily σ ν}
    (hn : RuleFamily.NonOmegaOverlapping P) (hv : LegalFamily P) :
    RuleFamily.UNconv P :=
  family_of_finite (excludes_unique (separate_excludes h)) hn hv

theorem family_iff :
    (∀ σ : Type u, Separate σ Nat) ↔
      ∀ (σ : Type u) (P : RuleFamily σ Nat), RuleFamily.NonOmegaOverlapping P →
        LegalFamily P → RuleFamily.UNconv P := by
  constructor
  · exact fun h _ _ hno hv => family_of_separation (h _) hno hv
  · intro h σ
    apply unique_separates
    intro R hn hv
    exact RuleFamily.un_ofList_iff.mp (h σ (RuleFamily.ofList R)
      (RuleFamily.nonOmega_ofList_iff.mpr hn) hv)

theorem reduce_failure {P : RuleFamily σ ν} (hn : RuleFamily.NonOmegaOverlapping P)
    (hv : LegalFamily P) (bad : ¬ RuleFamily.UNconv P) :
    ∃ R : TRS (Alphabet σ) Nat, NonOmegaOverlapping R ∧ Legal R ∧ DistinctConstants R := by
  by_contra none
  apply bad
  exact family_of_separation (fun R nr lv ds => none ⟨R,nr,lv,ds⟩) hn hv

end ObservationBoundary.Meta.UniqueNormalization.VariableReduction

#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.renamed
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.change
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.collect
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.recover
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.unmap_subterm
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.apply_copy
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.reflect_omega
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.nonoverlap
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.readTerm
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.read_instance
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.pull_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.Covers
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.decode
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.Respects
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_instance
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_step
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_conv
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.push_normal
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.finite_code
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.lift_unique
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.LegalFamily
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.family_of_finite
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.family_of_separation
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.family_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.VariableReduction.reduce_failure
