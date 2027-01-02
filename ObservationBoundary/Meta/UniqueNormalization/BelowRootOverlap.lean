import ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap

set_option autoImplicit false

/-! An E-overlap uses two independent substitutions and conversion in
corresponding arguments. The two original rules are identified by their
source rules, with no condition on their chosen substitutions. -/
namespace ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap
open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap

universe u v
variable {σ : Type u} {ν : Type v} {R : TRS σ ν} {C : CTRS σ ν}

def NoE (R : TRS σ ν) :=
  ∀ r ∈ R, ∀ s ∈ R, ∀ q, Subterm q r.lhs → q.isApp = true →
    ∀ a b : Subst σ ν, Below (conv R) (Subst.apply a q) (Subst.apply b s.lhs) →
      r = s ∧ q = r.lhs

theorem up {t q : Term σ ν} (sub : Subterm q t) {x : ν} (h : VarOccurs x q) :
    VarOccurs x t := by
  induction sub with
  | refl => exact h
  | arg ha _ ih => exact .arg ha ih

theorem renames {t q : Term σ ν} (sub : Subterm q t) (ρ : ν → ν) :
    Subterm (Term.mapVar ρ q) (Term.mapVar ρ t) := by
  induction sub with
  | refl => exact .refl _
  | arg ha _ ih =>
    rw [Term.mapVar_app,Term.mapVarList_eq_map]
    exact .arg (List.mem_map_of_mem ha) ih

theorem lift_sub (ρ : ν → ν) {t q : Term σ ν} (sub : Subterm q (Term.mapVar ρ t)) :
    ∃ p, Subterm p t ∧ Term.mapVar ρ p = q := by
  induction t using Term.rec' generalizing q with
  | hvar x =>
    rw [Term.mapVar_var] at sub
    cases sub with | refl => exact ⟨_,.refl _,rfl⟩
  | happ f xs ih =>
    rw [Term.mapVar_app,Term.mapVarList_eq_map] at sub
    cases sub with
    | refl => exact ⟨_,.refl _,by rw [Term.mapVar_app,Term.mapVarList_eq_map]⟩
    | arg mem inc =>
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      obtain ⟨p,hp,eq⟩ := ih a ha inc
      exact ⟨p,.arg ha hp,eq⟩

theorem root_reflect (ρ : ν → ν) {t q : Term σ ν} (sub : Subterm q t)
    (eq : Term.mapVar ρ q = Term.mapVar ρ t) : q = t := by
  cases sub with
  | refl => rfl
  | @arg a f args ha sub =>
    have le := (renames sub ρ).size_le
    have hlt : (Term.mapVar ρ a).size < (Term.mapVar ρ (.app f args)).size := by
      rw [Term.mapVar_app, Term.mapVarList_eq_map]
      exact Term.size_lt_of_mem (List.mem_map_of_mem ha)
    rw [eq] at le
    exact (Nat.not_lt_of_ge le hlt).elim

theorem app_iff (ρ : ν → ν) (t : Term σ ν) :
    (Term.mapVar ρ t).isApp = t.isApp := by cases t <;> rfl

theorem rename_agree {ρ τ : ν → ν} (t : Term σ ν)
    (eq : ∀ x, VarOccurs x t → ρ x = τ x) : Term.mapVar ρ t = Term.mapVar τ t := by
  induction t using Term.rec' with
  | hvar x => exact congrArg Term.var (eq _ .here)
  | happ f args ih =>
    simp only [Term.mapVar_app,Term.mapVarList_eq_map]
    exact congrArg (Term.app f) (List.map_congr_left
      (fun a ha => ih a ha fun x hx => eq x (.arg ha hx)))

theorem original_determined {a b : Rule σ ν} {c : CRule σ ν}
    (ha : LinearizesRule a c) (hb : LinearizesRule b c) : a = b := by
  obtain ⟨ra,ρ,ea,ca,va,_⟩ := ha
  obtain ⟨rb,τ,eb,cb,vb,_⟩ := hb
  have fixed (x : ν) (hx : VarOccurs x c.lhs) : ρ x = τ x := by
    rcases va x hx with ax|ax
    · rcases vb x hx with bx|bx
      · exact ax.trans bx.symm
      · obtain ⟨l,r,h,_,hr,_,_⟩ := ca _ bx
        simp only [Prod.mk.injEq,Term.var.injEq] at h
        exact ((congrArg ρ h.2).trans hr).trans h.1.symm
    · obtain ⟨l,r,h,_,hr,_,_⟩ := cb _ ax
      simp only [Prod.mk.injEq,Term.var.injEq] at h
      exact h.1.trans (hr.symm.trans (congrArg τ h.2.symm))
  have lhs := ea.symm.trans ((rename_agree c.lhs fixed).trans eb)
  have rhs := ra.symm.trans rb
  cases a; cases b; simp_all

theorem below_symm {x y : Term σ ν} (h : Below (conv R) x y) : Below (conv R) y x := by
  obtain ⟨f,xs,ys,rfl,rfl,p⟩ := h
  refine ⟨f,_,_,rfl,rfl,?_⟩
  induction p with
  | nil => exact .nil
  | cons h _ ih => exact .cons (conv.symm h) ih

theorem below_trans {x y z : Term σ ν} (p : Below (conv R) x y)
    (q : Below (conv R) y z) : Below (conv R) x z := by
  obtain ⟨f,xs,ys,rfl,rfl,h⟩ := p
  obtain ⟨g,ys',zs,eq,rfl,k⟩ := q
  obtain ⟨rfl,rfl⟩ := Term.app.inj eq
  refine ⟨f,_,_,rfl,rfl,?_⟩
  induction h generalizing zs with
  | nil => cases k; exact .nil
  | cons xy _ ih =>
    cases k with
    | cons yz rest => exact .cons (conv.trans xy yz) (ih _ rest rfl)

inductive Inside (R : TRS σ ν) : Term σ ν → Term σ ν → Prop where
  | arg (f : σ) (pre post : List (Term σ ν)) {a b} (h : convStep R a b) :
      Inside R (.app f (pre ++ a :: post)) (.app f (pre ++ b :: post))

theorem below_of_inside {x y} (st : Inside R x y) : Below (conv R) x y := by
  have all (xs : List (Term σ ν)) : List.Forall₂ (conv R) xs xs := by
    induction xs with
    | nil => exact .nil
    | cons _ _ ih => exact .cons (conv.refl _ _) ih
  cases st with
  | arg f pre post h =>
    refine ⟨f,_,_,rfl,rfl,?_⟩
    induction pre with
    | nil => exact .cons (conv.single h) (all post)
    | cons _ _ ih => exact .cons (conv.refl _ _) ih

theorem path_args (f : σ) :
    ∀ pre {xs ys : List (Term σ ν)}, List.Forall₂ (conv R) xs ys →
      Relation.ReflTransGen (Inside R) (.app f (pre ++ xs)) (.app f (pre ++ ys)) := by
  intro pre xs
  induction xs generalizing pre with
  | nil =>
    intro ys h
    cases h
    exact .refl
  | cons a as ih =>
    intro ys h
    cases h with
    | @cons _ b _ _ ab tail =>
      have first : Relation.ReflTransGen (Inside R)
          (.app f (pre ++ a :: as)) (.app f (pre ++ b :: as)) :=
        Relation.ReflTransGen.lift (fun t => Term.app f (pre ++ t :: as))
          (fun _ _ r => Inside.arg f pre as r) ab
      exact first.trans (by simpa using ih (pre ++ [b]) tail)

theorem below_iff_path {x y} :
    Below (conv R) x y ↔ x.isApp = true ∧ Relation.ReflTransGen (Inside R) x y := by
  constructor
  · rintro ⟨f,xs,ys,rfl,rfl,h⟩
    exact ⟨rfl,by simpa using path_args f [] h⟩
  · rintro ⟨app,p⟩
    induction p with
    | refl =>
      cases x with
      | var => cases app
      | app f xs =>
        refine ⟨f,_,_,rfl,rfl,?_⟩
        clear app
        induction xs with
        | nil => exact .nil
        | cons _ _ ih => exact .cons (conv.refl _ _) ih
    | tail _ st ih => exact below_trans ih (below_of_inside st)

theorem under_iff (lin : IsLinearization R C) (x y : Term σ ν) :
    Below (cconv C) x y ↔ Below (conv R) x y := by
  have eq : cconv C = conv R := by
    funext a b
    exact propext (cconv_iff_conv lin a b)
  rw [eq]

theorem collapse_below (lin : IsLinearization R C) {r : CRule σ ν}
    (ρ : ν → ν) (vars : ∀ v, VarOccurs v r.lhs →
      ρ v = v ∨ (Term.var (ρ v), Term.var v) ∈ r.conds)
    {p : Term σ ν} (sub : Subterm p r.lhs) (app : p.isApp = true)
    {s : Subst σ ν} (en : Enabled C r s) :
    Below (conv R) (Subst.apply s p) (Subst.apply s (Term.mapVar ρ p)) := by
  rw [apply_mapVar]
  cases p with
  | var => cases app
  | app f xs =>
    rw [Subst.apply_app,Subst.apply_app,Subst.applyList_eq_map,Subst.applyList_eq_map]
    refine ⟨f,_,_,rfl,rfl,forall₂_map_map ?_⟩
    intro a ha
    apply conv_apply_pointwise
    intro x hx
    rcases vars x (up sub (.arg ha hx)) with eq|m
    · rw [eq]
    · exact conv.symm ((cconv_iff_conv lin _ _).mp (en _ m))

theorem conditions {r : CRule σ ν} (ρ : ν → ν)
    (cs : ∀ p ∈ r.conds, ∃ x y, p = (Term.var x,Term.var y) ∧ ρ x = x ∧ ρ y = x ∧
      VarOccurs x r.lhs ∧ VarOccurs y r.lhs) (s : Subst σ ν) :
    Enabled C r (fun z => s (ρ z)) := by
  intro p hp
  obtain ⟨x,y,rfl,hx,hy,_,_⟩ := cs p hp
  simp only [Subst.apply_var,hx,hy]
  exact relConv.refl _

/-- Rule-by-rule transfer for any splitting function meeting the linearization
contract. Each original rule has a single selected split rule. -/
theorem source_iff (f : Rule σ ν → CRule σ ν)
    (spec : ∀ a ∈ R, MethodLinearizesRule a (f a))
    (vc : ∀ r ∈ R, ∀ x, VarOccurs x r.rhs → VarOccurs x r.lhs) :
    NoE R ↔ NoFeasibleOverlap (R.map f) (cconv (R.map f)) := by
  have ml : IsMethodLinearization R (R.map f) := by
    constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      exact ⟨b,hb,spec b hb⟩
    · exact fun a ha => ⟨_, List.mem_map_of_mem ha,spec _ ha⟩
  have lin := ml.toIsLinearization
  rw [← separated_iff (cLeftLinear_of_isMethodLinearization ml)
    (cVarCondition_of_isLinearization lin vc)]
  constructor
  · intro h i hi j hj p sub app x y hx hy down
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    obtain ⟨_,ρ,ea,_,va,_⟩ := (spec _ ha).transfer
    obtain ⟨_,τ,eb,_,vb,_⟩ := (spec _ hb).transfer
    obtain ⟨s,rfl,en⟩ := hx
    obtain ⟨t,rfl,et⟩ := hy
    have left := collapse_below lin ρ va sub app en
    have right := collapse_below lin τ vb (Subterm.refl _) (f b).lhs_isApp et
    rw [eb] at right
    have inner := below_trans (below_symm left)
      (below_trans ((under_iff lin _ _).mp down) right)
    have inc := renames sub ρ
    rw [ea] at inc
    obtain ⟨ab,eq⟩ := h a ha b hb _ inc (by rw [app_iff,app]) s t inner
    exact ⟨congrArg f ab,root_reflect ρ sub (eq.trans ea.symm)⟩
  · intro h a ha b hb q sub app s t under
    have one := (spec _ ha).transfer
    have two := (spec _ hb).transfer
    obtain ⟨_,ρ,ea,ca,_,_⟩ := one
    obtain ⟨_,τ,eb,cb,_,_⟩ := two
    rw [← ea] at sub
    obtain ⟨p,inc,rfl⟩ := lift_sub ρ sub
    rw [app_iff] at app
    have hx : Matches (R.map f) (f a) p (Subst.apply s (Term.mapVar ρ p)) :=
      ⟨_,apply_mapVar _ _ _,conditions ρ ca s⟩
    have hy : Matches (R.map f) (f b) (f b).lhs (Subst.apply t b.lhs) :=
      ⟨_,by rw [← eb,apply_mapVar],conditions τ cb t⟩
    obtain ⟨ab,pe⟩ := h (f a) (List.mem_map_of_mem ha) (f b) (List.mem_map_of_mem hb)
      _ inc app _ _ hx hy ((under_iff lin _ _).mpr under)
    have la := (spec _ ha).transfer
    rw [ab] at la
    exact ⟨original_determined la (spec _ hb).transfer, (congrArg (Term.mapVar ρ) pe).trans ea⟩

theorem hub_iff {R : TRS σ Nat}
    (vc : ∀ r ∈ R, ∀ x, VarOccurs x r.rhs → VarOccurs x r.lhs) :
    NoE R ↔ NoFeasibleOverlap (linHub R) (cconv (linHub R)) :=
  source_iff hubCRule (fun a _ => hubCRule_methodLinearizesRule a) vc

theorem unique_both {R : TRS σ Nat}
    (vc : ∀ r ∈ R, ∀ x, VarOccurs x r.rhs → VarOccurs x r.lhs) (h : NoE R) :
    UNconv R ∧ UNred R := by
  have hu := UNconv_of_linHub_noFeasibleOverlap vc ((hub_iff vc).mp h)
  exact ⟨hu,UNred_of_UNconv hu⟩

end ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap

#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.NoE
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.up
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.renames
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.lift_sub
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.root_reflect
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.app_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.rename_agree
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.original_determined
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_symm
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_trans
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.Inside
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_of_inside
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.path_args
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.below_iff_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.under_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.collapse_below
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.conditions
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.source_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.hub_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap.unique_both
