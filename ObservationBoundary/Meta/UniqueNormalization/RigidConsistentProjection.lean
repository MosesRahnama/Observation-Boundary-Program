import ObservationBoundary.Meta.UniqueNormalization.RigidObservations

/-!
# A conflict of rigid positions is the only obstruction

The module `RigidObservations` proves that an accepted ground support has a conflict of rigid positions or
a fork of one rule with a variable as its right side. Here the second case is removed. The proof uses
parallel steps of the support with linear left sides. They are confluent if the observations of the rigid
positions are consistent, and this also covers rules with a variable as the right side.

* `gpar_relConfluent`: the parallel steps are confluent if the rigid positions are consistent.
* `consistent_terminal_obs_eq`: then two convertible terminal terms of the support have the same observation.
* `obstruction_clash_only`: an accepted support has a conflict of rigid positions.
* `allUnique_of_no_clash`: if no support has such a conflict, then every system without overlaps of infinite
  terms has unique normal forms.
* `inconsistent_iff_globalClash`, `globalClash_congr`: the conflict depends on the conversion of the support
  only.
* `inconsistent_nested`: a support with a conflict has two entries with nested left sides.
* `optimalInconsistent_nested_noncollapsing`: in a least support of least weight a nested entry does not
  lower the weight, and its rule has no variable as the right side.
* `reject_of_subterm_reducing`: a system has no accepted support if each right side is a proper subterm of
  its left side.
* `obs_divides_clean_forces_same_rule`: two root exits with children free of conflicts belong to one rule
  with a variable as its right side.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/
set_option autoImplicit false
namespace ObservationBoundary.Meta.UniqueNormalization.RigidConsistentProjection
open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift
open ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport
open ObservationBoundary.Meta.UniqueNormalization.SubtermCongruenceClosure
open ObservationBoundary.Meta.UniqueNormalization.FiniteGroundStages
open ObservationBoundary.Meta.UniqueNormalization.ObservedGroundFork
open ObservationBoundary.Meta.UniqueNormalization.RigidObservations
open scoped Classical

theorem hubCRule_collapse (r : Entry) :
    Term.mapVar (hubCollapse (ruleFreshBase r)) (hubCRule r).lhs = r.lhs := by
  rw [hubCRule_lhs]; exact hubSplitRuleLhs_collapse r

theorem subterm_mapVar (rho : Nat → Nat) {q t : T} (h : Subterm q t) :
    Subterm (Term.mapVar rho q) (Term.mapVar rho t) := by
  induction h with
  | refl => exact Subterm.refl _
  | @arg _ f args ha _ ih =>
      rw [Term.mapVar_app, Term.mapVarList_eq_map]
      exact Subterm.arg (List.mem_map_of_mem ha) ih

theorem properSubterm_mapVar (rho : Nat → Nat) {q t : T} (h : ProperSubterm q t) :
    ProperSubterm (Term.mapVar rho q) (Term.mapVar rho t) := by
  obtain ⟨f, args, a, rfl, ha, hqa⟩ := h
  refine ⟨f, args.map (Term.mapVar rho), Term.mapVar rho a, ?_, List.mem_map_of_mem ha,
    subterm_mapVar rho hqa⟩
  rw [Term.mapVar_app, Term.mapVarList_eq_map]

theorem isApp_mapVar (rho : Nat → Nat) (q : T) : (Term.mapVar rho q).isApp = q.isApp := by
  cases q <;> rfl

theorem isApp_apply (τ : Subst Nat Nat) {q : T} (h : q.isApp = true) :
    (Subst.apply τ q).isApp = true := by
  cases q with | var _ => simp at h | app _ _ => rfl

theorem varOccurs_of_subterm {q t : T} (h : Subterm q t) {x : Nat}
    (hx : VarOccurs x q) : VarOccurs x t := by
  induction h with | refl => exact hx | arg ha _ ih => exact .arg ha ih

theorem subterm_apply_of_subterm (τ : Subst Nat Nat) {q t : T} (h : Subterm q t) :
    Subterm (Subst.apply τ q) (Subst.apply τ t) := by
  induction h with
  | refl => exact Subterm.refl _
  | @arg _ f args ha _ ih =>
      rw [Subst.apply_app, Subst.applyList_eq_map]
      exact Subterm.arg (List.mem_map_of_mem ha) ih

theorem properSubterm_apply_of_properSubterm (τ : Subst Nat Nat) {q t : T}
    (h : ProperSubterm q t) : ProperSubterm (Subst.apply τ q) (Subst.apply τ t) := by
  obtain ⟨f, args, a, rfl, ha, hqa⟩ := h
  refine ⟨f, args.map (Subst.apply τ), Subst.apply τ a, ?_, List.mem_map_of_mem ha,
    subterm_apply_of_subterm τ hqa⟩
  rw [Subst.apply_app, Subst.applyList_eq_map]

theorem properSubterm_of_subterm_of_properSubterm {u q t : T}
    (huq : Subterm u q) (hqt : ProperSubterm q t) : ProperSubterm u t := by
  obtain ⟨f, ts, v, rfl, hv, hqv⟩ := hqt
  exact ⟨f, ts, v, rfl, hv, huq.trans hqv⟩

theorem properSubterm_trans {u q t : T} (huq : ProperSubterm u q) (hqt : ProperSubterm q t) :
    ProperSubterm u t :=
  properSubterm_of_subterm_of_properSubterm (Subterm.of_properSubterm huq) hqt

theorem forall₂_refl_of {α : Type*} {P : α → α → Prop} (hr : ∀ x, P x x) :
    ∀ xs : List α, List.Forall₂ P xs xs
  | [] => .nil
  | x :: xs => .cons (hr x) (forall₂_refl_of hr xs)

theorem forall₂_symm_of {α : Type*} {P : α → α → Prop}
    (hsym : ∀ {x y}, P x y → P y x) {xs ys : List α}
    (h : List.Forall₂ P xs ys) : List.Forall₂ P ys xs := by
  induction h with | nil => exact .nil | cons hxy _ ih => exact .cons (hsym hxy) ih

theorem forall₂_trans_of {α : Type*} {P : α → α → Prop}
    (htr : ∀ {x y z}, P x y → P y z → P x z) {xs ys zs : List α}
    (h₁ : List.Forall₂ P xs ys) (h₂ : List.Forall₂ P ys zs) : List.Forall₂ P xs zs := by
  induction h₁ generalizing zs with
  | nil => cases h₂; exact .nil
  | cons hxy _ ih => cases h₂ with | cons hyz hr => exact .cons (htr hxy hyz) (ih hr)

def GSupportedMatch (R G : Rules) (r : Entry) (σ : Subst Nat Nat) : Prop :=
  r ∈ R ∧ ∃ a ∈ G, ∃ τ : Subst Nat Nat,
    a.lhs = Subst.apply τ r.lhs ∧ a.rhs = Subst.apply τ r.rhs ∧
    ∀ x, VarOccurs x (hubCRule r).lhs →
      conv G (σ x) (τ (hubCollapse (ruleFreshBase r) x))

def IsGRedex (R G : Rules) (s : T) : Prop :=
  ∃ r : Entry, ∃ σ : Subst Nat Nat,
    s = Subst.apply σ (hubCRule r).lhs ∧ GSupportedMatch R G r σ

mutual
inductive GPar (R G : Rules) : T → T → Prop
  | var (x : Nat) : GPar R G (.var x) (.var x)
  | app (f : Nat) {args args' : List T} :
      GParList R G args args' → GPar R G (.app f args) (.app f args')
  | root {r : Entry} (σ σ' : Subst Nat Nat) :
      GSupportedMatch R G r σ → (∀ x, GPar R G (σ x) (σ' x)) →
      GPar R G (Subst.apply σ (hubCRule r).lhs) (Subst.apply σ' (hubCRule r).rhs)

inductive GParList (R G : Rules) : List T → List T → Prop
  | nil : GParList R G [] []
  | cons {a a' : T} {as as' : List T} :
      GPar R G a a' → GParList R G as as' → GParList R G (a :: as) (a' :: as')
end

mutual
theorem GPar.refl (R G : Rules) : ∀ t : T, GPar R G t t
  | .var x => GPar.var x
  | .app f args => GPar.app f (GParList.refl R G args)

theorem GParList.refl (R G : Rules) : ∀ args : List T, GParList R G args args
  | [] => GParList.nil
  | a :: as => GParList.cons (GPar.refl R G a) (GParList.refl R G as)
end

theorem GParList.of_slot {R G : Rules} (pre post : List T) {a b : T}
    (h : GPar R G a b) : GParList R G (pre ++ a :: post) (pre ++ b :: post) := by
  induction pre with
  | nil => exact GParList.cons h (GParList.refl R G post)
  | cons c _ ih => exact GParList.cons (GPar.refl R G c) ih

theorem GParList.of_map {R G : Rules} {F₁ F₂ : T → T} :
    ∀ {xs : List T}, (∀ a ∈ xs, GPar R G (F₁ a) (F₂ a)) →
      GParList R G (xs.map F₁) (xs.map F₂)
  | [], _ => GParList.nil
  | a :: _, h => GParList.cons (h a (List.mem_cons_self ..))
      (GParList.of_map (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem GPar.apply_pointwise {R G : Rules} {σ₁ σ₂ : Subst Nat Nat} :
    ∀ (t : T), (∀ x, VarOccurs x t → GPar R G (σ₁ x) (σ₂ x)) →
      GPar R G (Subst.apply σ₁ t) (Subst.apply σ₂ t) := by
  intro t; induction t using Term.rec' with
  | hvar x => intro h; simpa using h x VarOccurs.here
  | happ f args ih =>
      intro h; simp only [Subst.apply_app, Subst.applyList_eq_map]
      exact GPar.app f (GParList.of_map (fun a ha =>
        ih a ha (fun x hx => h x (VarOccurs.arg ha hx))))

theorem GPar.var_inv {R G : Rules} {x : Nat} {u : T} (h : GPar R G (.var x) u) :
    u = .var x := by
  refine GPar.rec (motive_1 := fun t u _ => ∀ y : Nat, t = .var y → u = .var y)
    (motive_2 := fun _ _ _ => True) (fun _ _ hy => hy)
    (fun _ {_ _} _ _ _ hy => absurd hy (by simp))
    (fun {r} σ _ _ _ _ _ hy => by
      have happ := (hubCRule r).lhs_isApp
      cases hl : (hubCRule r).lhs with
      | var _ => rw [hl] at happ; simp at happ
      | app _ _ => rw [hl, Subst.apply_app] at hy; simp at hy)
    trivial (fun {_ _ _ _} _ _ _ _ => trivial) h x rfl

theorem GPar.app_inv {R G : Rules} {f : Nat} {args : List T} {u : T}
    (h : GPar R G (.app f args) u) :
    (∃ args', u = .app f args' ∧ GParList R G args args') ∨
      (∃ r : Entry, ∃ σ σ' : Subst Nat Nat,
        Term.app f args = Subst.apply σ (hubCRule r).lhs ∧
        u = Subst.apply σ' (hubCRule r).rhs ∧
        GSupportedMatch R G r σ ∧ ∀ x, GPar R G (σ x) (σ' x)) := by
  refine GPar.rec
    (motive_1 := fun t u _ => ∀ (g : Nat) (as : List T), t = .app g as →
      (∃ as', u = .app g as' ∧ GParList R G as as') ∨
        (∃ r : Entry, ∃ σ σ' : Subst Nat Nat,
          Term.app g as = Subst.apply σ (hubCRule r).lhs ∧
          u = Subst.apply σ' (hubCRule r).rhs ∧
          GSupportedMatch R G r σ ∧ ∀ x, GPar R G (σ x) (σ' x)))
    (motive_2 := fun _ _ _ => True) (fun _ _ _ hx => absurd hx (by simp))
    (fun _ {_ args'} hlist _ _ _ has => by
      obtain ⟨rfl, rfl⟩ := Term.app.inj has; exact Or.inl ⟨args', rfl, hlist⟩)
    (fun {r} σ σ' hmatch hpt _ _ _ has => Or.inr ⟨r, σ, σ', has.symm, rfl, hmatch, hpt⟩)
    trivial (fun {_ _ _ _} _ _ _ _ => trivial) h f args rfl

theorem GParList.nil_inv {R G : Rules} {us : List T} (h : GParList R G [] us) : us = [] := by
  cases h; rfl

theorem GParList.cons_inv {R G : Rules} {a : T} {as us : List T}
    (h : GParList R G (a :: as) us) :
    ∃ u us', us = u :: us' ∧ GPar R G a u ∧ GParList R G as us' := by
  cases h with | cons ha has => exact ⟨_, _, rfl, ha, has⟩

theorem GPar.to_conv {R G : Rules} (hv : Legal R) (sup : Support R G)
    {s t : T} (h : GPar R G s t) : conv G s t := by
  have hcvar : CVarCondition (linHub R) :=
    cVarCondition_of_isLinearization (isLinearization_linHub R) hv
  refine GPar.rec (motive_1 := fun a b _ => conv G a b)
    (motive_2 := fun as bs _ => List.Forall₂ (conv G) as bs)
    (fun x => conv.refl G (.var x)) (fun f {_ _} _ ih => conv.args f ih)
    (fun {r} σ σ' hmatch _ ih => by
      obtain ⟨hr, a, ha, τ, hal, har, hconv⟩ := hmatch
      let rho := hubCollapse (ruleFreshBase r)
      have h₁ : conv G (Subst.apply σ (hubCRule r).lhs) a.lhs := by
        have hstep := conv_apply_pointwise (R := G) (s := σ)
          (s' := fun v => τ (rho v)) (hubCRule r).lhs (fun x hx => hconv x hx)
        have heq : Subst.apply (fun v => τ (rho v)) (hubCRule r).lhs = a.lhs := by
          rw [← apply_mapVar, hubCRule_collapse r, hal]
        rwa [heq] at hstep
      have h₂ : conv G a.lhs a.rhs := mem_eq ha (sup a ha).1 (sup a ha).2.1
      have h₃ : conv G a.rhs (Subst.apply σ' (hubCRule r).rhs) := by
        rw [har, hubCRule_rhs]; refine conv_apply_pointwise r.rhs (fun x hx => ?_)
        have hxl : VarOccurs x (hubCRule r).lhs :=
          hcvar (hubCRule r) (List.mem_map_of_mem hr) x (by simpa using hx)
        have hfix : rho x = x := hubCollapse_rhs_occ hx.mem_varOccurrences
        have h0 := hconv x hxl; change conv G (σ x) (τ (rho x)) at h0; rw [hfix] at h0
        exact conv.trans (conv.symm h0) (ih x)
      exact conv.trans (conv.trans h₁ h₂) h₃)
    List.Forall₂.nil (fun {_ _ _ _} _ _ ih₁ ih₂ => List.Forall₂.cons ih₁ ih₂) h

theorem GParList.to_conv {R G : Rules} (hv : Legal R) (sup : Support R G) :
    ∀ {ss ts : List T}, GParList R G ss ts → List.Forall₂ (conv G) ss ts
  | _, _, .nil => .nil
  | _, _, .cons ha has => .cons (ha.to_conv hv sup) (has.to_conv hv sup)

theorem gpar_of_mem_G {R G : Rules} (sup : Support R G) {a : Entry} (ha : a ∈ G) :
    GPar R G a.lhs a.rhs := by
  obtain ⟨r, hr, τ, hal, har⟩ := (sup a ha).2.2
  have hl : a.lhs = Subst.apply (fun v => τ (hubCollapse (ruleFreshBase r) v)) (hubCRule r).lhs := by
    rw [hal, ← hubCRule_collapse r, apply_mapVar]
  have hrhs : a.rhs = Subst.apply (fun v => τ (hubCollapse (ruleFreshBase r) v)) (hubCRule r).rhs := by
    rw [har, hubCRule_rhs]; refine apply_eq_of_occurs_agree r.rhs (fun x hx => ?_)
    rw [hubCollapse_rhs_occ hx.mem_varOccurrences]
  rw [hl, hrhs]
  exact GPar.root _ _ ⟨hr, a, ha, τ, hal, har, fun _ _ => conv.refl G _⟩ (fun _ => GPar.refl R G _)

theorem gpar_of_step_G {R G : Rules} (sup : Support R G) {s t : T} (h : Step G s t) :
    GPar R G s t := by
  induction h with
  | root hr =>
      obtain ⟨a, ha, sb, rfl, rfl⟩ := hr
      rw [fixed sb a.lhs (sup a ha).1, fixed sb a.rhs (sup a ha).2.1]
      exact gpar_of_mem_G sup ha
  | arg f pre post _ ih => exact GPar.app f (GParList.of_slot pre post ih)

theorem relConv_gpar_of_conv {R G : Rules} (sup : Support R G) {s t : T}
    (h : conv G s t) : relConv (GPar R G) s t := by
  induction h with
  | refl => exact relConv.refl _
  | tail _ hlast ih =>
      rcases hlast with hs | hs
      · exact relConv.trans ih (relConv.single (gpar_of_step_G sup hs))
      · exact relConv.trans ih (relConv.symm (relConv.single (gpar_of_step_G sup hs)))

theorem forall₂_local_of_conv_bank {G : Rules} (hcl : ClosedRules G)
    {us ws : List T} (hus : ∀ u ∈ us, u ∈ bank G) (hws : ∀ w ∈ ws, w ∈ bank G)
    (h : List.Forall₂ (conv G) us ws) : List.Forall₂ (Local G) us ws := by
  induction h with
  | nil => exact .nil
  | @cons a c _ _ hac _ ih =>
      exact .cons ((exact_on_bank hcl (hus a (List.mem_cons_self ..))
        (hws c (List.mem_cons_self ..))).mp hac)
        (ih (fun x hx => hus x (List.mem_cons_of_mem _ hx))
            (fun y hy => hws y (List.mem_cons_of_mem _ hy)))

theorem shape_eq_of_match_eq {R G : Rules} (sup : Support R G)
    {r₁ r₂ : Entry} {σ₁ σ₂ : Subst Nat Nat} {q : T}
    (hq : Subterm q (hubCRule r₁).lhs) (happ : q.isApp = true)
    (hm₁ : GSupportedMatch R G r₁ σ₁) (hm₂ : GSupportedMatch R G r₂ σ₂)
    (heq : Subst.apply σ₁ q = Subst.apply σ₂ (hubCRule r₂).lhs) :
    ∃ a₁ ∈ G, ∃ a₂ ∈ G, ∃ τ₁ τ₂ : Subst Nat Nat,
      a₁.lhs = Subst.apply τ₁ r₁.lhs ∧ a₂.lhs = Subst.apply τ₂ r₂.lhs ∧
      shape (stage G (bank G).length)
        (Subst.apply τ₁ (Term.mapVar (hubCollapse (ruleFreshBase r₁)) q)) =
      shape (stage G (bank G).length) a₂.lhs := by
  obtain ⟨_, a₁, ha₁, τ₁, hal₁, _, hconv₁⟩ := hm₁
  obtain ⟨_, a₂, ha₂, τ₂, hal₂, _, hconv₂⟩ := hm₂
  refine ⟨a₁, ha₁, a₂, ha₂, τ₁, τ₂, hal₁, hal₂, ?_⟩
  let rho₁ := hubCollapse (ruleFreshBase r₁)
  let rho₂ := hubCollapse (ruleFreshBase r₂)
  cases q with
  | var _ => simp at happ
  | app f qs =>
      have happ₂ := (hubCRule r₂).lhs_isApp
      cases hl₂ : (hubCRule r₂).lhs with
      | var _ => rw [hl₂] at happ₂; simp at happ₂
      | app g ps =>
          rw [hl₂] at heq
          simp only [Subst.apply_app, Subst.applyList_eq_map, Term.app.injEq] at heq
          obtain ⟨rfl, hlists⟩ := heq
          have hr₂_lhs : r₂.lhs = .app f (ps.map (Term.mapVar rho₂)) := by
            have hcol₂ := hubCRule_collapse r₂
            rw [hl₂, Term.mapVar_app, Term.mapVarList_eq_map] at hcol₂; exact hcol₂.symm
          have ha₂_eq : a₂.lhs = .app f ((ps.map (Term.mapVar rho₂)).map (Subst.apply τ₂)) := by
            rw [hal₂, hr₂_lhs, Subst.apply_app, Subst.applyList_eq_map]
          have hq₀_eq : Subst.apply τ₁ (Term.mapVar rho₁ (.app f qs)) =
              .app f ((qs.map (Term.mapVar rho₁)).map (Subst.apply τ₁)) := by
            rw [Term.mapVar_app, Term.mapVarList_eq_map, Subst.apply_app, Subst.applyList_eq_map]
          have hq₀_mem : Subst.apply τ₁ (Term.mapVar rho₁ (.app f qs)) ∈ bank G := by
            have hsub₀ : Subterm (Term.mapVar rho₁ (.app f qs)) r₁.lhs := by
              rw [← hubCRule_collapse r₁]; exact subterm_mapVar rho₁ hq
            have hsub_bank : Subterm (Subst.apply τ₁ (Term.mapVar rho₁ (.app f qs))) a₁.lhs := by
              rw [hal₁]; exact subterm_apply_of_subterm τ₁ hsub₀
            obtain ⟨seed, hseed, hst⟩ := bank_spec.mp (sides ha₁).1
            exact bank_spec.mpr ⟨seed, hseed, hsub_bank.trans hst⟩
          have ha₂_mem : Term.app f ((ps.map (Term.mapVar rho₂)).map (Subst.apply τ₂)) ∈ bank G := by
            rw [← ha₂_eq]; exact (sides ha₂).1
          rw [hq₀_eq] at hq₀_mem ⊢; rw [ha₂_eq]; simp only [shape]; congr 1; apply lists_match
          have hleft : List.Forall₂ (conv G)
              ((qs.map (Term.mapVar rho₁)).map (Subst.apply τ₁)) (qs.map (Subst.apply σ₁)) := by
            rw [List.map_map]; refine forall₂_map_map (fun p hp => ?_)
            rw [Function.comp_apply, apply_mapVar]
            exact conv.symm (conv_apply_pointwise p (fun x hx =>
              hconv₁ x (varOccurs_of_subterm hq (VarOccurs.arg hp hx))))
          have hright : List.Forall₂ (conv G)
              (ps.map (Subst.apply σ₂)) ((ps.map (Term.mapVar rho₂)).map (Subst.apply τ₂)) := by
            rw [List.map_map]; refine forall₂_map_map (fun p hp => ?_)
            rw [Function.comp_apply, apply_mapVar]
            exact conv_apply_pointwise p (fun x hx => hconv₂ x (hl₂ ▸ VarOccurs.arg hp hx))
          rw [hlists] at hleft
          exact (forall₂_local_of_conv_bank (closed_of_support sup)
            (fun u hu => child hq₀_mem hu) (fun w hw => child ha₂_mem hw)
            (forall₂_trans_of (@conv.trans _ _ _) hleft hright)).imp (fun _ _ h => h _ (saturated G))

theorem gpar_no_overlap {R G : Rules} (hno : NonOmegaOverlapping R) (sup : Support R G)
    (hcons : RigidObservations.Consistent R G (stage G (bank G).length))
    {r₁ r₂ : Entry} {σ₁ σ₂ : Subst Nat Nat} {q : T}
    (hq : Subterm q (hubCRule r₁).lhs) (happ : q.isApp = true)
    (hm₁ : GSupportedMatch R G r₁ σ₁) (hm₂ : GSupportedMatch R G r₂ σ₂)
    (heq : Subst.apply σ₁ q = Subst.apply σ₂ (hubCRule r₂).lhs) :
    r₁ = r₂ ∧ q = (hubCRule r₁).lhs := by
  obtain ⟨a₁, ha₁, a₂, ha₂, τ₁, τ₂, hal₁, hal₂, hshape⟩ :=
    shape_eq_of_match_eq sup hq happ hm₁ hm₂ heq
  rcases hq.eq_or_properSubterm with rfl | hprop
  · rw [hubCRule_collapse r₁, ← hal₁] at hshape
    exact ⟨(RigidObservations.recover hcons hno hm₁.1 hm₂.1 ha₁ ha₂ hal₁ hal₂ hshape).1, rfl⟩
  · exfalso
    have hprop₀ : ProperSubterm (Term.mapVar (hubCollapse (ruleFreshBase r₁)) q) r₁.lhs := by
      rw [← hubCRule_collapse r₁]; exact properSubterm_mapVar _ hprop
    exact RigidObservations.proper_exclusion hcons hno hm₁.1 hm₂.1 ha₁ ha₂ hal₁ hal₂
      hprop₀ (by rw [isApp_mapVar]; exact happ) hshape

theorem gparList_pattern_decompose {R G : Rules} (σ : Subst Nat Nat) :
    ∀ (ps : List T),
      (∀ p ∈ ps, (ObservationBoundary.Meta.UniqueNormalization.Term.varOccurrences p).Nodup →
        (∀ q, Subterm q p → q.isApp = true → ¬ IsGRedex R G (Subst.apply σ q)) →
        ∀ u, GPar R G (Subst.apply σ p) u →
          ∃ σ' : Subst Nat Nat, u = Subst.apply σ' p ∧
            (∀ x, VarOccurs x p → GPar R G (σ x) (σ' x)) ∧
            (∀ x, ¬ VarOccurs x p → σ' x = σ x)) →
      (ps.flatMap ObservationBoundary.Meta.UniqueNormalization.Term.varOccurrences).Nodup →
      (∀ p ∈ ps, ∀ q, Subterm q p → q.isApp = true → ¬ IsGRedex R G (Subst.apply σ q)) →
      ∀ us, GParList R G (Subst.applyList σ ps) us →
        ∃ σ' : Subst Nat Nat, us = Subst.applyList σ' ps ∧
          (∀ x, (∃ p ∈ ps, VarOccurs x p) → GPar R G (σ x) (σ' x)) ∧
          (∀ x, (¬ ∃ p ∈ ps, VarOccurs x p) → σ' x = σ x) := by
  intro ps; induction ps with
  | nil =>
      intro _ _ _ us hlist; rw [Subst.applyList_nil] at hlist
      refine ⟨σ, by rw [GParList.nil_inv hlist, Subst.applyList_nil], ?_, fun _ _ => rfl⟩
      rintro x ⟨p, hp, -⟩; cases hp
  | cons p ps ih =>
      intro hterm hnd hno us hlist; rw [Subst.applyList_cons] at hlist
      obtain ⟨u, us', rfl, hu, hlist'⟩ := GParList.cons_inv hlist
      rw [List.flatMap_cons, List.nodup_append] at hnd; obtain ⟨hndp, hndps, hdisj⟩ := hnd
      obtain ⟨σp, hup, hptp, _⟩ :=
        hterm p (List.mem_cons_self ..) hndp (hno p (List.mem_cons_self ..)) u hu
      obtain ⟨σs, husp, hpts, hfixs⟩ :=
        ih (fun q hq => hterm q (List.mem_cons_of_mem _ hq)) hndps
          (fun q hq => hno q (List.mem_cons_of_mem _ hq)) us' hlist'
      have hsep : ∀ x, VarOccurs x p → ¬ ∃ q ∈ ps, VarOccurs x q := by
        rintro x hxp ⟨q, hq, hxq⟩
        exact hdisj x ((varOccurs_iff_mem_varOccurrences p).1 hxp) x
          (List.mem_flatMap.2 ⟨q, hq, (varOccurs_iff_mem_varOccurrences q).1 hxq⟩) rfl
      refine ⟨fun z => if VarOccurs z p then σp z else σs z, ?_, ?_, ?_⟩
      · rw [Subst.applyList_cons]; congr 1
        · rw [hup]; exact apply_eq_of_occurs_agree p (fun x hx => by simp [hx])
        · rw [husp, Subst.applyList_eq_map, Subst.applyList_eq_map]
          apply List.map_congr_left; intro q hq
          exact apply_eq_of_occurs_agree q (fun x hx => by
            have hxp : ¬ VarOccurs x p := fun h => hsep x h ⟨q, hq, hx⟩; simp [hxp])
      · rintro x ⟨q, hq, hxq⟩
        by_cases hxp : VarOccurs x p
        · simp only [if_pos hxp]; exact hptp x hxp
        · simp only [if_neg hxp]
          rcases List.mem_cons.1 hq with rfl | hq'
          · exact absurd hxq hxp
          · exact hpts x ⟨q, hq', hxq⟩
      · intro x hx
        have hxp : ¬ VarOccurs x p := fun h => hx ⟨p, List.mem_cons_self .., h⟩
        simp only [if_neg hxp]
        exact hfixs x (fun ⟨q, hq, hxq⟩ => hx ⟨q, List.mem_cons_of_mem _ hq, hxq⟩)

theorem gpar_pattern_decompose {R G : Rules} (σ : Subst Nat Nat) :
    ∀ (p : T),
      (ObservationBoundary.Meta.UniqueNormalization.Term.varOccurrences p).Nodup →
      (∀ q, Subterm q p → q.isApp = true → ¬ IsGRedex R G (Subst.apply σ q)) →
      ∀ u, GPar R G (Subst.apply σ p) u →
        ∃ σ' : Subst Nat Nat, u = Subst.apply σ' p ∧
          (∀ x, VarOccurs x p → GPar R G (σ x) (σ' x)) ∧
          (∀ x, ¬ VarOccurs x p → σ' x = σ x) := by
  intro p; induction p using Term.rec' with
  | hvar y =>
      intro _ _ u hu; refine ⟨fun z => if z = y then u else σ z, by simp, ?_, ?_⟩
      · intro x hx; cases hx; simpa using hu
      · intro x hx; have hxy : x ≠ y := fun h => hx (by subst h; exact VarOccurs.here); simp [hxy]
  | happ f ps ih =>
      intro hnd hno u hu; rw [Subst.apply_app] at hu
      rcases GPar.app_inv hu with ⟨us, rfl, hlist⟩ | ⟨r₂, τ, _, hsrc, -, hm₂, -⟩
      · have hnd' : (ps.flatMap ObservationBoundary.Meta.UniqueNormalization.Term.varOccurrences).Nodup := by
          rw [← varOccurrences_app_eq f ps]; exact hnd
        obtain ⟨σ', hus, hpt, hfix⟩ := gparList_pattern_decompose σ ps ih hnd'
          (fun q hq r hr happ => hno r (Subterm.arg hq hr) happ) us hlist
        refine ⟨σ', by rw [Subst.apply_app, hus], ?_, ?_⟩
        · intro x hx; obtain ⟨q, hq, hxq⟩ := hx.app_inv; exact hpt x ⟨q, hq, hxq⟩
        · intro x hx; exact hfix x (fun ⟨q, hq, hxq⟩ => hx (VarOccurs.arg hq hxq))
      · exact (hno _ (Subterm.refl _) rfl ⟨r₂, τ, hsrc, hm₂⟩).elim

theorem gparList_exists_target {R G : Rules} :
    ∀ {args : List T},
      (∀ a ∈ args, ∃ a' : T, ∀ u, GPar R G a u → GPar R G u a') →
      ∃ args' : List T, ∀ us, GParList R G args us → GParList R G us args' := by
  intro args; induction args with
  | nil => intro _; exact ⟨[], fun us h => by rw [GParList.nil_inv h]; exact GParList.nil⟩
  | cons a as ih =>
      intro h; obtain ⟨a', ha'⟩ := h a (List.mem_cons_self ..)
      obtain ⟨as', has'⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      refine ⟨a' :: as', fun us hus => ?_⟩
      obtain ⟨u, us', rfl, hu, hus'⟩ := GParList.cons_inv hus
      exact GParList.cons (ha' u hu) (has' us' hus')

theorem gpar_exists_target {R G : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R G)
    (hcons : RigidObservations.Consistent R G (stage G (bank G).length)) :
    ∀ t : T, ∃ t' : T, ∀ u, GPar R G t u → GPar R G u t' := by
  have hcvar : CVarCondition (linHub R) :=
    cVarCondition_of_isLinearization (isLinearization_linHub R) hv
  intro t; induction hn : Term.size t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    subst hn; by_cases hred : IsGRedex R G t
    · obtain ⟨r, σ, hsrc, hmatch⟩ := hred
      obtain ⟨g, ps, hl⟩ : ∃ g ps, (hubCRule r).lhs = Term.app g ps := by
        have happ := (hubCRule r).lhs_isApp
        cases hcl : (hubCRule r).lhs with
        | var _ => rw [hcl] at happ; simp at happ | app g ps => exact ⟨g, ps, rfl⟩
      have himg : ∀ x, VarOccurs x (hubCRule r).lhs →
          ∃ w : T, ∀ u, GPar R G (σ x) u → GPar R G u w := fun x hx =>
        ih _ (by rw [hsrc]; exact hx.size_apply_lt_of_isApp (hubCRule r).lhs_isApp σ) (σ x) rfl
      let σs : Subst Nat Nat :=
        fun x => if hx : VarOccurs x (hubCRule r).lhs then Classical.choose (himg x hx) else σ x
      have hσs_in : ∀ x, VarOccurs x (hubCRule r).lhs → ∀ u, GPar R G (σ x) u → GPar R G u (σs x) :=
        fun x hx w hw => by simp only [σs, dif_pos hx]; exact Classical.choose_spec (himg x hx) w hw
      have hσs_out : ∀ x, ¬ VarOccurs x (hubCRule r).lhs → σs x = σ x :=
        fun x hx => by simp only [σs, dif_neg hx]
      refine ⟨Subst.apply σs (hubCRule r).rhs, fun u hu => ?_⟩
      have hu' : GPar R G (Term.app g (Subst.applyList σ ps)) u := by
        rw [hsrc, hl, Subst.apply_app] at hu; exact hu
      rcases GPar.app_inv hu' with ⟨us, rfl, hlist⟩ | ⟨r₂, τ, τ', hsrc₂, rfl, hmatch₂, hpt₂⟩
      · have hnd : (ps.flatMap ObservationBoundary.Meta.UniqueNormalization.Term.varOccurrences).Nodup := by
          have h0 : ObservationBoundary.Meta.UniqueNormalization.Term.LeftLinear (hubCRule r).lhs :=
            hubSplitRuleLhs_leftLinear r
          unfold ObservationBoundary.Meta.UniqueNormalization.Term.LeftLinear at h0
          rw [hl, varOccurrences_app_eq] at h0; exact h0
        have hinner : ∀ p ∈ ps, ∀ q, Subterm q p → q.isApp = true →
            ¬ IsGRedex R G (Subst.apply σ q) := by
          intro p hp q hq happ ⟨r₃, τ₃, heq₃, hmatch₃⟩
          obtain ⟨-, hqeq⟩ := gpar_no_overlap hno sup hcons (by rw [hl]; exact Subterm.arg hp hq)
            happ hmatch hmatch₃ heq₃
          have hle : q.size ≤ p.size := hq.size_le
          have hlt : p.size < (Term.app g ps).size := Term.size_lt_of_mem hp
          rw [hqeq, hl] at hle; omega
        obtain ⟨σ', hus, hpt, hfix⟩ := gparList_pattern_decompose σ ps
          (fun p _ => gpar_pattern_decompose σ p) hnd hinner us hlist
        have hocc : ∀ x, VarOccurs x (hubCRule r).lhs ↔ ∃ p ∈ ps, VarOccurs x p := fun x => by
          rw [hl]; exact ⟨fun h => h.app_inv, fun ⟨p, hp, hxp⟩ => VarOccurs.arg hp hxp⟩
        have hall : ∀ x, GPar R G (σ x) (σ' x) := fun x => by
          by_cases hx : VarOccurs x (hubCRule r).lhs
          · exact hpt x ((hocc x).1 hx)
          · rw [hfix x (fun h => hx ((hocc x).2 h))]; exact GPar.refl R G (σ x)
        have hsrc' : Term.app g us = Subst.apply σ' (hubCRule r).lhs := by
          rw [hl, Subst.apply_app, hus]
        rw [hsrc']; obtain ⟨hr, a, ha, τ₀, hal₀, har₀, hconv₀⟩ := hmatch
        refine GPar.root σ' σs ⟨hr, a, ha, τ₀, hal₀, har₀, fun x hx =>
          conv.trans (conv.symm ((hall x).to_conv hv sup)) (hconv₀ x hx)⟩ (fun x => ?_)
        by_cases hx : VarOccurs x (hubCRule r).lhs
        · exact hσs_in x hx (σ' x) (hall x)
        · rw [hfix x (fun h => hx ((hocc x).2 h)), hσs_out x hx]; exact GPar.refl R G (σ x)
      · have heq : Subst.apply σ (hubCRule r).lhs = Subst.apply τ (hubCRule r₂).lhs := by
          rw [hl, Subst.apply_app]; exact hsrc₂
        obtain ⟨hrr, -⟩ :=
          gpar_no_overlap hno sup hcons (Subterm.refl _) (hubCRule r).lhs_isApp hmatch hmatch₂ heq
        subst hrr; have hag := agree_on_occurs_of_apply_eq (hubCRule r).lhs heq
        refine GPar.apply_pointwise (hubCRule r).rhs (fun x hx => ?_)
        have hxl := hcvar (hubCRule r) (List.mem_map_of_mem hmatch.1) x hx
        exact hσs_in x hxl (τ' x) (by rw [hag x hxl]; exact hpt₂ x)
    · cases t with
      | var x => refine ⟨.var x, fun u hu => by rw [GPar.var_inv hu]; exact GPar.var x⟩
      | app f args =>
          obtain ⟨targs, htargs⟩ := gparList_exists_target
            (fun a ha => ih _ (Term.size_lt_of_mem ha) a rfl)
          refine ⟨.app f targs, fun u hu => ?_⟩
          rcases GPar.app_inv hu with ⟨us, rfl, hlist⟩ | ⟨r₂, τ, _, hsrc, -, hm₂, -⟩
          · exact GPar.app f (htargs us hlist)
          · exact (hred ⟨r₂, τ, hsrc, hm₂⟩).elim

theorem gpar_relConfluent {R G : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R G)
    (hcons : RigidObservations.Consistent R G (stage G (bank G).length)) :
    relConfluent (GPar R G) := fun _ _ _ hab hac =>
  Relation.church_rosser (fun x y z hxy hxz => by
    obtain ⟨w, hw⟩ := gpar_exists_target hno hv sup hcons x
    exact ⟨w, Relation.ReflGen.single (hw y hxy), Relation.ReflTransGen.single (hw z hxz)⟩) hab hac

def ConvTerminal (H : Rules) (t : T) : Prop :=
  ∀ a ∈ H, ∀ {f : Nat} {us ws : List T}, t = .app f us → a.lhs = .app f ws →
    ¬ List.Forall₂ (conv H) us ws

theorem convTerminal_preserves_head {R H : Rules}
    (hv : Legal R) (sup : Support R H) {f : Nat} {us : List T}
    (hterm : ConvTerminal H (.app f us))
    {z : T} (hstar : relStar (GPar R H) (.app f us) z) :
    ∃ zs, z = .app f zs ∧ List.Forall₂ (conv H) us zs := by
  induction hstar with
  | refl => exact ⟨us, rfl, forall₂_refl_of (conv.refl H) us⟩
  | tail _ hlast ih =>
      obtain ⟨cs, rfl, hus_cs⟩ := ih
      rcases GPar.app_inv hlast with ⟨zs, rfl, hcs_zs⟩ | ⟨r, σ, _, hsrc, -, hmatch, -⟩
      · exact ⟨zs, rfl, forall₂_trans_of (@conv.trans _ _ _) hus_cs (hcs_zs.to_conv hv sup)⟩
      · exfalso
        obtain ⟨_, a, ha, τ, hal, _, hconv⟩ := hmatch
        let rho := hubCollapse (ruleFreshBase r)
        have happ_r := (hubCRule r).lhs_isApp
        cases hlr : (hubCRule r).lhs with
        | var _ => rw [hlr] at happ_r; simp at happ_r
        | app g ps =>
            rw [hlr] at hsrc
            simp only [Subst.apply_app, Subst.applyList_eq_map, Term.app.injEq] at hsrc
            obtain ⟨rfl, hcs_eq⟩ := hsrc
            have hr_lhs : r.lhs = .app f (ps.map (Term.mapVar rho)) := by
              have hcol := hubCRule_collapse r
              rw [hlr, Term.mapVar_app, Term.mapVarList_eq_map] at hcol; exact hcol.symm
            have ha_eq : a.lhs = .app f ((ps.map (Term.mapVar rho)).map (Subst.apply τ)) := by
              rw [hal, hr_lhs, Subst.apply_app, Subst.applyList_eq_map]
            have hcs_a : List.Forall₂ (conv H)
                (ps.map (Subst.apply σ)) ((ps.map (Term.mapVar rho)).map (Subst.apply τ)) := by
              rw [List.map_map]; refine forall₂_map_map (fun p hp => ?_)
              rw [Function.comp_apply, apply_mapVar]
              exact conv_apply_pointwise p (fun x hx => hconv x (hlr ▸ VarOccurs.arg hp hx))
            rw [hcs_eq] at hus_cs
            exact hterm a ha rfl ha_eq (forall₂_trans_of (@conv.trans _ _ _) hus_cs hcs_a)

theorem consistent_convTerminal_app_eq {R H : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R H)
    (hcons : RigidObservations.Consistent R H (stage H (bank H).length))
    {f g : Nat} {us ws : List T}
    (htu : ConvTerminal H (.app f us)) (htw : ConvTerminal H (.app g ws))
    (hconv : conv H (.app f us) (.app g ws)) :
    f = g ∧ List.Forall₂ (conv H) us ws := by
  obtain ⟨z, huz, hwz⟩ := relJoinable_of_relConv (gpar_relConfluent hno hv sup hcons)
    (relConv_gpar_of_conv sup hconv)
  obtain ⟨zs₁, hz₁, hus_z⟩ := convTerminal_preserves_head hv sup htu huz
  obtain ⟨zs₂, hz₂, hws_z⟩ := convTerminal_preserves_head hv sup htw hwz
  obtain ⟨rfl, rfl⟩ := Term.app.inj (hz₁.symm.trans hz₂)
  exact ⟨rfl, forall₂_trans_of (@conv.trans _ _ _) hus_z
    (forall₂_symm_of (@conv.symm _ _ _) hws_z)⟩

theorem convTerminal_of_bank_terminal {G : Rules} (hcl : ClosedRules G)
    {u : T} (hu : u ∈ bank G) (hterm : Terminal G (obs G) (obs G u)) : ConvTerminal G u := by
  intro a ha f us ws hu_eq ha_eq hfor
  rw [hu_eq] at hu
  have ha_mem : Term.app f ws ∈ bank G := by rw [← ha_eq]; exact (sides ha).1
  have hloc := forall₂_local_of_conv_bank hcl
    (fun x hx => child hu hx) (fun y hy => child ha_mem hy) hfor
  exact hterm a ha (by rw [hu_eq, ha_eq]; exact (ObservedGroundFork.app_eq hloc).symm)

theorem consistent_terminal_obs_eq {R G : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R G)
    (hcons : RigidObservations.Consistent R G (stage G (bank G).length))
    {u w : T} (hu : u ∈ bank G) (hw : w ∈ bank G)
    (htu : Terminal G (obs G) (obs G u)) (htw : Terminal G (obs G) (obs G w))
    (heq : Local G u w) : obs G u = obs G w := by
  have hcl := closed_of_support sup
  have hcu := convTerminal_of_bank_terminal hcl hu htu
  have hcw := convTerminal_of_bank_terminal hcl hw htw
  cases u with
  | var x => exact (ground_mem hcl hu x VarOccurs.here).elim
  | app f us =>
      cases w with
      | var y => exact (ground_mem hcl hw y VarOccurs.here).elim
      | app g ws =>
          obtain ⟨rfl, hfor⟩ := consistent_convTerminal_app_eq hno hv sup hcons
            hcu hcw (sound hcl heq)
          exact ObservedGroundFork.app_eq (forall₂_local_of_conv_bank hcl
            (fun a ha => child hu ha) (fun c hc => child hw hc) hfor)

theorem obstruction_clash_only {R G : Rules} (hit : acceptSupport R G = true) : Clash R G := by
  obtain ⟨no, hv, n0, n1, sup, hconv01⟩ := acceptance.mp hit
  by_cases ok : RigidObservations.Consistent R G (stage G (bank G).length)
  · exfalso
    have hloc01 : Local G (atom 0) (atom 1) :=
      (exact_on_bank (closed_of_support sup) (first G) (second G)).mp hconv01
    have ht0 : Terminal G (obs G) (obs G (atom 0)) := by simpa [obs, atom] using atom_terminal sup n0
    have ht1 : Terminal G (obs G) (obs G (atom 1)) := by simpa [obs, atom] using atom_terminal sup n1
    have heq := consistent_terminal_obs_eq no hv sup ok (first G) (second G) ht0 ht1 hloc01
    simp [obs, atom] at heq
  · unfold RigidObservations.Consistent at ok
    have witness : ∃ x y, Rigid R G x ∧ Rigid R G y ∧
        stage G (bank G).length x = stage G (bank G).length y ∧
        shape (stage G (bank G).length) x ≠ shape (stage G (bank G).length) y := by
      by_contra! h; exact ok h
    obtain ⟨x, y, hx, hy, e, ne⟩ := witness
    have done (t) (h : Rigid R G t) : Terminal G id t := by
      obtain ⟨r, hr, σ, _, _, _, q, sub, ap, rfl⟩ := h
      exact protected_sink sup no hr (Subterm.of_properSubterm sub)
        (fun eq => (Nat.ne_of_lt sub.size_lt) (congrArg Term.size eq)) ap σ
    refine ⟨x, y, hx, hy, ?_, stage_sound G _ _ _ e, ne⟩
    exact fun a => ne (congrArg _ (zero_unique sup no hv (done _ hx) (done _ hy) a))

theorem reject_of_no_rigid {R G : Rules} (hno_rig : ∀ x, ¬ Rigid R G x) :
    acceptSupport R G = false := by
  cases h : acceptSupport R G with
  | false => rfl
  | true => obtain ⟨x, _, hx, -⟩ := obstruction_clash_only h; exact (hno_rig x hx).elim

def convClass (H : Rules) (t : T) : T → Prop := fun w => conv H t w

theorem convClass_eq_iff {H : Rules} {s t : T} : convClass H s = convClass H t ↔ conv H s t := by
  refine ⟨fun h => ?_, fun h => funext fun w => propext ⟨conv.trans (conv.symm h), conv.trans h⟩⟩
  have hst : convClass H s t := by rw [h]; exact conv.refl H t
  exact hst

noncomputable def pickRep (H : Rules) (C : T → Prop) : T :=
  if h : ∃ u : T, convClass H u = C then Classical.choose h else atom 0

noncomputable def repConv (H : Rules) : Key := fun t => pickRep H (convClass H t)

theorem conv_repConv_self (H : Rules) (t : T) : conv H (repConv H t) t := by
  have hex : ∃ u : T, convClass H u = convClass H t := ⟨t, rfl⟩
  have hspec : convClass H (repConv H t) = convClass H t := by
    simp only [repConv, pickRep, dif_pos hex]; exact Classical.choose_spec hex
  exact convClass_eq_iff.mp hspec

theorem repConv_eq_iff {H : Rules} {s t : T} : repConv H s = repConv H t ↔ conv H s t := by
  refine ⟨fun h => ?_, fun h => by simp only [repConv, convClass_eq_iff.mpr h]⟩
  have hs := conv.symm (conv_repConv_self H s); rw [h] at hs
  exact conv.trans hs (conv_repConv_self H t)

theorem map_repConv_eq_iff_forall₂ {H : Rules} :
    ∀ {us ws : List T}, us.map (repConv H) = ws.map (repConv H) ↔ List.Forall₂ (conv H) us ws
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | _ :: _, _ :: _ => by
      simp only [List.map_cons, List.cons.injEq, List.forall₂_cons, repConv_eq_iff]
      exact and_congr_right (fun _ => map_repConv_eq_iff_forall₂)

theorem shape_repConv_eq_iff {H : Rules} {f g : Nat} {us ws : List T} :
    shape (repConv H) (.app f us) = shape (repConv H) (.app g ws) ↔
      f = g ∧ List.Forall₂ (conv H) us ws := by
  simp only [shape, Term.app.injEq, map_repConv_eq_iff_forall₂]

noncomputable def termDecoder (H : Rules) : Key := fun c =>
  if h : ∃ u : T, u.isApp = true ∧ ConvTerminal H u ∧ repConv H u = c then
    shape (repConv H) (Classical.choose h)
  else atom 0

theorem termDecoder_spec {R H : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R H)
    (hcons : RigidObservations.Consistent R H (stage H (bank H).length))
    {u : T} (happ : u.isApp = true) (htu : ConvTerminal H u) :
    termDecoder H (repConv H u) = shape (repConv H) u := by
  have hex : ∃ w : T, w.isApp = true ∧ ConvTerminal H w ∧ repConv H w = repConv H u :=
    ⟨u, happ, htu, rfl⟩
  simp only [termDecoder, dif_pos hex]
  obtain ⟨hw_app, htw, hrep⟩ := Classical.choose_spec hex
  cases hw : Classical.choose hex with
  | var _ => rw [hw] at hw_app; simp at hw_app
  | app g ws =>
      rw [hw] at htw hrep
      cases u with
      | var _ => simp at happ
      | app f us =>
          exact shape_repConv_eq_iff.mpr
            (consistent_convTerminal_app_eq hno hv sup hcons htw htu (repConv_eq_iff.mp hrep))

theorem rigid_mem_bank {R H : Rules} {z : T} (hz : Rigid R H z) : z ∈ bank H := by
  obtain ⟨_, _, σ, b, hb, hbl, q, hsub, _, rfl⟩ := hz
  have hsub_b : Subterm (Subst.apply σ q) b.lhs := by
    rw [hbl]; exact subterm_apply_of_subterm σ (Subterm.of_properSubterm hsub)
  obtain ⟨seed, hseed, hst⟩ := bank_spec.mp (sides hb).1
  exact bank_spec.mpr ⟨seed, hseed, hsub_b.trans hst⟩

theorem rigid_H_convTerminal {R H : Rules}
    (hno : NonOmegaOverlapping R) (sup : Support R H)
    (hcons : RigidObservations.Consistent R H (stage H (bank H).length))
    {z : T} (hz : Rigid R H z) : ConvTerminal H z := by
  apply convTerminal_of_bank_terminal (closed_of_support sup) (rigid_mem_bank hz)
  intro a ha heq
  obtain ⟨r₁, hr₁, σ, b, hb, hbl, q, hsub, hap, rfl⟩ := hz
  obtain ⟨r₂, hr₂, τ, hal, _⟩ := (sup a ha).2.2
  exact RigidObservations.proper_exclusion hcons hno hr₁ hr₂ hb ha hbl hal hsub hap heq.symm

theorem children_repConv_of_mem_H {R H : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R H)
    (hcons : RigidObservations.Consistent R H (stage H (bank H).length))
    {r : Entry} (hr : r ∈ R) {c : Entry} (hc : c ∈ H) {τ : Subst Nat Nat}
    (hcl : c.lhs = Subst.apply τ r.lhs) :
    Children (repConv H) (termDecoder H) τ r.lhs := fun q hq hap =>
  termDecoder_spec hno hv sup hcons (isApp_apply τ hap)
    (rigid_H_convTerminal hno sup hcons ⟨r, hr, τ, c, hc, hcl, q, hq, hap, rfl⟩)

theorem all_proper_lhs_convTerminal {R H : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R H)
    (hcons : RigidObservations.Consistent R H (stage H (bank H).length)) :
    ∀ {r₁ : Entry}, r₁ ∈ R → ∀ (σ : Subst Nat Nat) {q : T},
      ProperSubterm q r₁.lhs → q.isApp = true → ConvTerminal H (Subst.apply σ q) := by
  intro r₁ hr₁ σ q hprop hap
  induction hn : Term.size q using Nat.strong_induction_on generalizing r₁ σ q with
  | _ n ih =>
    subst hn
    have cp : Children (repConv H) (termDecoder H) σ q := fun u huq hap_u =>
      termDecoder_spec hno hv sup hcons (isApp_apply σ hap_u)
        (ih u.size huq.size_lt hr₁ σ (properSubterm_trans huq hprop) hap_u rfl)
    intro a ha f us ws hq_eq ha_eq hfor
    obtain ⟨r₂, hr₂, τ, hal, _⟩ := (sup a ha).2.2
    have cq := children_repConv_of_mem_H hno hv sup hcons hr₂ ha hal
    have hshape : shape (repConv H) (Subst.apply σ q) =
        shape (repConv H) (Subst.apply τ r₂.lhs) := by
      rw [hq_eq, ← hal, ha_eq]; exact shape_repConv_eq_iff.mpr ⟨rfl, hfor⟩
    have un := RigidObservations.overlap hap r₂.lhs_isApp cp cq hshape
    have hq_lhs := (hno r₁ hr₁ r₂ hr₂ q (Subterm.of_properSubterm hprop) hap un).2
    exact Nat.ne_of_lt hprop.size_lt (congrArg Term.size hq_lhs)

theorem global_rigid_consistent {R H : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R H)
    (hcons : RigidObservations.Consistent R H (stage H (bank H).length))
    {r₁ r₂ : Entry} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (σ₁ σ₂ : Subst Nat Nat) {q₁ q₂ : T}
    (hq₁ : ProperSubterm q₁ r₁.lhs) (hap₁ : q₁.isApp = true)
    (hq₂ : ProperSubterm q₂ r₂.lhs) (hap₂ : q₂.isApp = true)
    (hconv : conv H (Subst.apply σ₁ q₁) (Subst.apply σ₂ q₂)) :
    shape (repConv H) (Subst.apply σ₁ q₁) = shape (repConv H) (Subst.apply σ₂ q₂) := by
  have ht₁ := all_proper_lhs_convTerminal hno hv sup hcons hr₁ σ₁ hq₁ hap₁
  have ht₂ := all_proper_lhs_convTerminal hno hv sup hcons hr₂ σ₂ hq₂ hap₂
  have ha₁ := isApp_apply σ₁ hap₁; have ha₂ := isApp_apply σ₂ hap₂
  cases hx : Subst.apply σ₁ q₁ with
  | var _ => rw [hx] at ha₁; simp at ha₁
  | app f us =>
      cases hy : Subst.apply σ₂ q₂ with
      | var _ => rw [hy] at ha₂; simp at ha₂
      | app g ws =>
          rw [hx] at ht₁ hconv; rw [hy] at ht₂ hconv
          exact shape_repConv_eq_iff.mpr
            (consistent_convTerminal_app_eq hno hv sup hcons ht₁ ht₂ hconv)

theorem step_mono_of_subset {H₁ H₂ : Rules} (hsub : ∀ a ∈ H₁, a ∈ H₂) {s t : T}
    (h : Step H₁ s t) : Step H₂ s t := by
  induction h with
  | root hr => obtain ⟨a, ha, sb, hl, hr'⟩ := hr; exact .root ⟨a, hsub a ha, sb, hl, hr'⟩
  | arg f pre post _ ih => exact .arg f pre post ih

theorem conv_mono_of_subset {H₁ H₂ : Rules} (hsub : ∀ a ∈ H₁, a ∈ H₂) {s t : T}
    (h : conv H₁ s t) : conv H₂ s t := by
  induction h with
  | refl => exact conv.refl H₂ _
  | tail _ hlast ih =>
      rcases hlast with hs | hs
      · exact conv.trans ih (conv.of_step (step_mono_of_subset hsub hs))
      · exact conv.trans ih (conv.symm (conv.of_step (step_mono_of_subset hsub hs)))

theorem obs_eq_shape (G : Rules) (t : T) : obs G t = shape (stage G (bank G).length) t := by
  cases t <;> rfl

def GlobalClash (R G : Rules) : Prop :=
  ∃ r₁ ∈ R, ∃ r₂ ∈ R, ∃ (σ₁ σ₂ : Subst Nat Nat) (q₁ q₂ : T),
    ProperSubterm q₁ r₁.lhs ∧ q₁.isApp = true ∧
    ProperSubterm q₂ r₂.lhs ∧ q₂.isApp = true ∧
    conv G (Subst.apply σ₁ q₁) (Subst.apply σ₂ q₂) ∧
    shape (repConv G) (Subst.apply σ₁ q₁) ≠ shape (repConv G) (Subst.apply σ₂ q₂)

theorem inconsistent_iff_globalClash {R G : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R G) :
    ¬ RigidObservations.Consistent R G (stage G (bank G).length) ↔ GlobalClash R G := by
  constructor
  · intro hnot
    unfold RigidObservations.Consistent at hnot
    have hwit : ∃ x y, Rigid R G x ∧ Rigid R G y ∧
        stage G (bank G).length x = stage G (bank G).length y ∧
        shape (stage G (bank G).length) x ≠ shape (stage G (bank G).length) y := by
      by_contra! h; exact hnot h
    obtain ⟨x, y, hx, hy, hst, hne⟩ := hwit
    have hconv : conv G x y := sound (closed_of_support sup) (stage_sound G _ _ _ hst)
    have hxB := rigid_mem_bank hx; have hyB := rigid_mem_bank hy
    obtain ⟨r₁, hr₁, σ₁, _, _, _, q₁, hq₁, hap₁, rfl⟩ := hx
    obtain ⟨r₂, hr₂, σ₂, _, _, _, q₂, hq₂, hap₂, rfl⟩ := hy
    refine ⟨r₁, hr₁, r₂, hr₂, σ₁, σ₂, q₁, q₂, hq₁, hap₁, hq₂, hap₂, hconv, ?_⟩
    intro hsh
    have ha₁ := isApp_apply σ₁ hap₁; have ha₂ := isApp_apply σ₂ hap₂
    cases h₁ : Subst.apply σ₁ q₁ with
    | var _ => rw [h₁] at ha₁; simp at ha₁
    | app f us =>
        cases h₂ : Subst.apply σ₂ q₂ with
        | var _ => rw [h₂] at ha₂; simp at ha₂
        | app g ws =>
            have hsh' : shape (repConv G) (.app f us) = shape (repConv G) (.app g ws) := by
              simpa [h₁, h₂] using hsh
            have hxB' : Term.app f us ∈ bank G := by simpa [h₁] using hxB
            have hyB' : Term.app g ws ∈ bank G := by simpa [h₂] using hyB
            have hne' : obs G (.app f us) ≠ obs G (.app g ws) := by
              simpa [h₁, h₂, obs, shape] using hne
            obtain ⟨rfl, hforG⟩ := shape_repConv_eq_iff.mp hsh'
            exact hne' (ObservedGroundFork.app_eq (forall₂_local_of_conv_bank
              (closed_of_support sup) (fun u hu => child hxB' hu) (fun w hw => child hyB' hw) hforG))
  · rintro ⟨r₁, hr₁, r₂, hr₂, σ₁, σ₂, q₁, q₂, hq₁, hap₁, hq₂, hap₂, hconv, hne⟩ hcons
    exact hne (global_rigid_consistent hno hv sup hcons hr₁ hr₂ σ₁ σ₂ hq₁ hap₁ hq₂ hap₂ hconv)

theorem shape_repConv_eq_congr {G₁ G₂ : Rules}
    (heqv : ∀ s t, conv G₁ s t ↔ conv G₂ s t) {u w : T}
    (hu : u.isApp = true) (hw : w.isApp = true) :
    shape (repConv G₁) u = shape (repConv G₁) w ↔
      shape (repConv G₂) u = shape (repConv G₂) w := by
  cases u with
  | var _ => simp at hu
  | app f us =>
      cases w with
      | var _ => simp at hw
      | app g ws =>
          rw [shape_repConv_eq_iff, shape_repConv_eq_iff]
          exact and_congr_right (fun _ =>
            ⟨fun h => h.imp (fun _ _ h₁ => (heqv _ _).mp h₁),
             fun h => h.imp (fun _ _ h₂ => (heqv _ _).mpr h₂)⟩)

theorem globalClash_congr {R G₁ G₂ : Rules}
    (heqv : ∀ s t, conv G₁ s t ↔ conv G₂ s t) :
    GlobalClash R G₁ ↔ GlobalClash R G₂ := by
  constructor
  · rintro ⟨r₁, hr₁, r₂, hr₂, σ₁, σ₂, q₁, q₂, hq₁, hap₁, hq₂, hap₂, hconv, hne⟩
    refine ⟨r₁, hr₁, r₂, hr₂, σ₁, σ₂, q₁, q₂, hq₁, hap₁, hq₂, hap₂, (heqv _ _).mp hconv, ?_⟩
    exact fun h => hne ((shape_repConv_eq_congr heqv (isApp_apply σ₁ hap₁)
      (isApp_apply σ₂ hap₂)).mpr h)
  · rintro ⟨r₁, hr₁, r₂, hr₂, σ₁, σ₂, q₁, q₂, hq₁, hap₁, hq₂, hap₂, hconv, hne⟩
    refine ⟨r₁, hr₁, r₂, hr₂, σ₁, σ₂, q₁, q₂, hq₁, hap₁, hq₂, hap₂, (heqv _ _).mpr hconv, ?_⟩
    exact fun h => hne ((shape_repConv_eq_congr heqv (isApp_apply σ₁ hap₁)
      (isApp_apply σ₂ hap₂)).mp h)

theorem subterm_of_step_G {R G : Rules} (sup : Support R G) {u w : T}
    (hs : Step G u w) : ∃ b ∈ G, Subterm b.lhs u := by
  induction hs with
  | root hr =>
      obtain ⟨b, hb, sb, rfl, _⟩ := hr
      rw [fixed sb b.lhs (sup b hb).1]
      exact ⟨b, hb, Subterm.refl _⟩
  | arg f pre post _ ih =>
      obtain ⟨b, hb, hsub⟩ := ih
      exact ⟨b, hb, Subterm.arg (by simp) hsub⟩

theorem inconsistent_nested {R G : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R) (sup : Support R G)
    (hinc : ¬ RigidObservations.Consistent R G (stage G (bank G).length)) :
    Nested G := by
  by_contra hfree
  unfold RigidObservations.Consistent at hinc
  have hwit : ∃ x y, Rigid R G x ∧ Rigid R G y ∧
      stage G (bank G).length x = stage G (bank G).length y ∧
      shape (stage G (bank G).length) x ≠ shape (stage G (bank G).length) y := by
    by_contra! h; exact hinc h
  obtain ⟨x, y, hx, hy, hst, hne⟩ := hwit
  have hnf : ∀ {z : T}, Rigid R G z → NormalForm G z := by
    intro z hz w hstep
    obtain ⟨_, _, σ, a, ha, hal, q, hq, _, rfl⟩ := hz
    obtain ⟨b, hb, hbz⟩ := subterm_of_step_G sup hstep
    have hza : ProperSubterm (Subst.apply σ q) a.lhs := by
      rw [hal]; exact properSubterm_apply_of_properSubterm σ hq
    exact hfree ⟨a, ha, b, hb, properSubterm_of_subterm_of_properSubterm hbz hza⟩
  have hconv : conv G x y := sound (closed_of_support sup) (stage_sound G _ _ _ hst)
  have hxy : x = y := antichain sup (deterministic hno hv) hfree x y (hnf hx) (hnf hy) hconv
  exact hne (congrArg _ hxy)

def Inconsistent (R G : Rules) : Prop :=
  Support R G ∧ ¬ RigidObservations.Consistent R G (stage G (bank G).length)

def LeastInconsistent (R G : Rules) : Prop :=
  Inconsistent R G ∧ ∀ H : Rules, Inconsistent R H → G.length ≤ H.length

def OptimalInconsistent (R G : Rules) : Prop :=
  LeastInconsistent R G ∧
    ∀ H : Rules, LeastInconsistent R H →
      LeastGroundSupport.total R G ≤ LeastGroundSupport.total R H

theorem exists_leastInconsistent {R : Rules} (h : ∃ G, Inconsistent R G) :
    ∃ G, LeastInconsistent R G := by
  obtain ⟨G, hG⟩ := h
  have w : ∃ k, ∃ H, Inconsistent R H ∧ H.length = k := ⟨_, G, hG, rfl⟩
  obtain ⟨H, q, e⟩ := Nat.find_spec w
  exact ⟨H, q, fun K t => e ▸ Nat.find_min' w ⟨K, t, rfl⟩⟩

theorem exists_optimalInconsistent {R : Rules} (h : ∃ G, Inconsistent R G) :
    ∃ G, OptimalInconsistent R G := by
  obtain ⟨G, hG⟩ := exists_leastInconsistent h
  have w : ∃ k, ∃ H, LeastInconsistent R H ∧ LeastGroundSupport.total R H = k := ⟨_, G, hG, rfl⟩
  obtain ⟨H, q, e⟩ := Nat.find_spec w
  exact ⟨H, q, fun K p => e ▸ Nat.find_min' w ⟨K, p, rfl⟩⟩

theorem inconsistent_of_same_conv {R G₁ G₂ : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R)
    (h₁ : Inconsistent R G₁) (sup₂ : Support R G₂)
    (heqv : ∀ s t, conv G₁ s t ↔ conv G₂ s t) : Inconsistent R G₂ :=
  ⟨sup₂, (inconsistent_iff_globalClash hno hv sup₂).mpr
    ((globalClash_congr heqv).mp ((inconsistent_iff_globalClash hno hv h₁.1).mp h₁.2))⟩

theorem leastInconsistent_exchange {R G : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R)
    (min : LeastInconsistent R G) {a b : Entry} (ha : a ∈ G) (sb : Used R b)
    (el : conv (G.erase a) a.lhs b.lhs) (er : conv (G.erase a) a.rhs b.rhs) :
    LeastInconsistent R (b :: G.erase a) := by
  have sup' : Support R (b :: G.erase a) := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | m
    · exact sb
    · exact cut min.1.1 a _ m
  have heqv : ∀ s t, conv G s t ↔ conv (b :: G.erase a) s t :=
    fun _ _ => same_conversion min.1.1 ha sb el er
  have e := (List.perm_cons_erase ha).length_eq
  refine ⟨inconsistent_of_same_conv hno hv min.1 sup' heqv, fun L p => ?_⟩
  rw [List.length_cons]
  simp only [List.length_cons] at e
  exact e ▸ min.2 L p

theorem leastInconsistent_shift {R G : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R)
    (min : LeastInconsistent R G) {a r : Entry} (hr : r ∈ R)
    {σ τ : Subst Nat Nat} (ha : a ∈ G)
    (l : a.lhs = Subst.apply σ r.lhs) (u : a.rhs = Subst.apply σ r.rhs)
    (closed : ∀ z, VarOccurs z r.lhs → Ground (τ z))
    (moves : ∀ z, VarOccurs z r.lhs → conv (G.erase a) (σ z) (τ z)) :
    LeastInconsistent R (instanceOf r τ :: G.erase a) := by
  have m := supported_instance hr hv τ closed
  have left : conv (G.erase a) a.lhs (instanceOf r τ).lhs := by
    rw [l]; exact conv_apply_pointwise r.lhs moves
  have right : conv (G.erase a) a.rhs (instanceOf r τ).rhs := by
    rw [u]; exact conv_apply_pointwise r.rhs (fun _ j => moves _ (hv _ hr _ j))
  exact leastInconsistent_exchange hno hv min ha m left right

theorem optimalInconsistent_local_minimum {R G : Rules}
    (h : OptimalInconsistent R G) (hno : NonOmegaOverlapping R) (hv : Legal R)
    {a r : Entry} (ha : a ∈ G) (hr : r ∈ R) {σ : Subst Nat Nat}
    (l : a.lhs = Subst.apply σ r.lhs) (u : a.rhs = Subst.apply σ r.rhs)
    {v : Nat} (occ : VarOccurs v r.lhs) {y : T} (gy : Ground y)
    (p : conv (G.erase a) (σ v) y) :
    LeastGroundSupport.weight R (σ v) ≤ LeastGroundSupport.weight R y := by
  by_contra! lt
  let τ : Subst Nat Nat := fun w => if w = v then y else σ w
  have diff : ∀ i, i ≠ v → τ i = σ i := fun i e => if_neg e
  have atv : τ v = y := if_pos rfl
  have all : ∀ i, VarOccurs i r.lhs → Ground (τ i) := by
    intro i o
    by_cases eq : i = v
    · rw [eq, atv]; exact gy
    · rw [diff _ eq]
      have g := (h.1.1.1 _ ha).1
      rw [l] at g
      exact g.subterm (o.subterm_apply σ)
  have moves : ∀ i, VarOccurs i r.lhs → conv (G.erase a) (σ i) (τ i) := by
    intro i _
    by_cases eq : i = v
    · rw [eq, atv]; exact p
    · rw [diff _ eq]
  have plus := leastInconsistent_shift hno hv h.1 hr ha l u all moves
  have cost := h.2 _ plus
  have perm := (List.perm_cons_erase ha).map (fun t => LeastGroundSupport.weight R t.lhs)
  unfold LeastGroundSupport.total at cost
  rw [perm.sum_eq] at cost
  simp only [List.map_cons, List.sum_cons, l, instanceOf] at cost
  have lower := (LeastGroundSupport.subst_drop (σ := σ) (τ := τ) (v := v) (R := R)
    (by rw [atv]; exact lt) diff _).1 occ
  exact (Nat.not_lt_of_ge cost) (Nat.add_lt_add_right lower _)

theorem optimalInconsistent_subterm_minimum {R G : Rules}
    (h : OptimalInconsistent R G) (hno : NonOmegaOverlapping R) (hv : Legal R)
    {a r : Entry} (ha : a ∈ G) (hr : r ∈ R) {σ : Subst Nat Nat}
    (l : a.lhs = Subst.apply σ r.lhs) (u : a.rhs = Subst.apply σ r.rhs)
    {v : Nat} (occ : VarOccurs v r.lhs) {x y : T} (sub : Subterm x (σ v))
    (gy : Ground y) (p : conv (G.erase a) x y) :
    LeastGroundSupport.weight R x ≤ LeastGroundSupport.weight R y := by
  by_contra! lt
  have g := (h.1.1.1 _ ha).1
  rw [l] at g
  obtain ⟨y', cl, e, low⟩ := LeastGroundSupport.drop_at_subterm sub
    (g.subterm (occ.subterm_apply σ)) gy p lt
  exact (Nat.not_lt_of_ge (optimalInconsistent_local_minimum h hno hv ha hr l u occ cl e)) low

/-! ## Step 4 (Line 6b): Non-collapsing nested law, subterm-reducing closure, obs-root dichotomy & cleanDecoder -/

theorem le_sum_of_mem_nat {a : Nat} : ∀ {xs : List Nat}, a ∈ xs → a ≤ xs.sum
  | [], h => by cases h
  | x :: xs, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | h'
      · omega
      · have ih := le_sum_of_mem_nat h'; omega

theorem weight_le_of_subterm {R : Rules} {u t : T} (h : Subterm u t) :
    LeastGroundSupport.weight R u ≤ LeastGroundSupport.weight R t := by
  induction h with
  | refl => exact Nat.le_refl _
  | @arg a f xs ha _ ih =>
      rw [LeastGroundSupport.weight]
      split
      · rename_i hnf
        have hna : NormalForm R a := MinimalRootConversion.child_normal hnf ha
        rw [LeastGroundSupport.zero_iff.mpr hna] at ih
        omega
      · have hle : LeastGroundSupport.weight R a ≤ (xs.map (LeastGroundSupport.weight R)).sum :=
          le_sum_of_mem_nat (List.mem_map_of_mem ha)
        omega

theorem weight_lt_of_properSubterm {R : Rules} {u t : T}
    (h : ProperSubterm u t) (hnf : ¬ NormalForm R t) :
    LeastGroundSupport.weight R u < LeastGroundSupport.weight R t := by
  obtain ⟨f, xs, a, rfl, ha, hua⟩ := h
  have h1 := weight_le_of_subterm (R := R) hua
  have h2 : LeastGroundSupport.weight R a ≤ (xs.map (LeastGroundSupport.weight R)).sum :=
    le_sum_of_mem_nat (List.mem_map_of_mem ha)
  simp only [LeastGroundSupport.weight, if_neg hnf]
  omega

theorem subterm_of_varOccurs {i : Nat} {t : T} (h : VarOccurs i t) : Subterm (.var i) t := by
  induction h with
  | here => exact Subterm.refl _
  | arg ha _ ih => exact Subterm.arg ha ih

theorem properSubterm_of_varOccurs_of_isApp {i : Nat} {t : T}
    (h : VarOccurs i t) (hap : t.isApp = true) : ProperSubterm (.var i) t := by
  cases t with
  | var _ => simp at hap
  | app f xs =>
      obtain ⟨a, ha, hia⟩ := h.app_inv
      exact ⟨f, xs, a, rfl, ha, subterm_of_varOccurs hia⟩

theorem optimalInconsistent_nested_noncollapsing {R G : Rules}
    (h : OptimalInconsistent R G) (hno : NonOmegaOverlapping R) (hv : Legal R)
    {a b : Entry} (ha : a ∈ G) (hb : b ∈ G) (sub : ProperSubterm b.lhs a.lhs) :
    (∀ y : T, Ground y → conv (G.erase a) b.lhs y →
      LeastGroundSupport.weight R b.lhs ≤ LeastGroundSupport.weight R y) ∧
    ¬ ProperSubterm b.rhs b.lhs ∧
    (∀ q ∈ R, ∀ δ : Subst Nat Nat, b.lhs = Subst.apply δ q.lhs →
      b.rhs = Subst.apply δ q.rhs → q.rhs.isApp = true) := by
  have hwt : ∀ y : T, Ground y → conv (G.erase a) b.lhs y →
      LeastGroundSupport.weight R b.lhs ≤ LeastGroundSupport.weight R y := by
    intro y gy p
    obtain ⟨r, hr, σ, l, u⟩ := (h.1.1.1 _ ha).2.2
    obtain ⟨q, hq, δ, t, _⟩ := (h.1.1.1 _ hb).2.2
    rw [l, t] at sub
    obtain ⟨v, occ, loc⟩ := variable_origin hno hr hq σ δ sub
    rw [← t] at loc
    exact optimalInconsistent_subterm_minimum h hno hv ha hr l u occ loc gy p
  have diff : b ≠ a := fun eq => Nat.lt_irrefl _ (eq ▸ sub.size_lt)
  have ub := h.1.1.1 b hb
  have hle_rhs : LeastGroundSupport.weight R b.lhs ≤ LeastGroundSupport.weight R b.rhs :=
    hwt b.rhs ub.2.1 (mem_eq (survives a hb diff) ub.1 ub.2.1)
  have hnot_nf : ¬ NormalForm R b.lhs := fun hnf => hnf b.rhs (.root ub.2.2)
  have hnot_sub : ¬ ProperSubterm b.rhs b.lhs := fun hps =>
    Nat.not_lt_of_ge hle_rhs (weight_lt_of_properSubterm hps hnot_nf)
  refine ⟨hwt, hnot_sub, fun q hq δ hl hrhs => ?_⟩
  cases hqr : q.rhs with
  | app _ _ => rfl
  | var i =>
      exfalso
      have hocc : VarOccurs i q.lhs :=
        hv q hq i (hqr.symm ▸ (show VarOccurs i (.var i : T) from .here))
      have hps : ProperSubterm (.var i) q.lhs :=
        properSubterm_of_varOccurs_of_isApp hocc q.lhs_isApp
      have hps' : ProperSubterm b.rhs b.lhs := by
        rw [hl, hrhs, hqr]
        exact properSubterm_apply_of_properSubterm δ hps
      exact hnot_sub hps'

theorem not_optimalInconsistent_of_subterm_reducing {R G : Rules}
    (hno : NonOmegaOverlapping R) (hv : Legal R)
    (hred : ∀ r ∈ R, ProperSubterm r.rhs r.lhs) :
    ¬ OptimalInconsistent R G := by
  intro hopt
  obtain ⟨a, ha, b, hb, hsub⟩ := inconsistent_nested hno hv hopt.1.1.1 hopt.1.1.2
  have hnot_sub := (optimalInconsistent_nested_noncollapsing hopt hno hv ha hb hsub).2.1
  obtain ⟨q, hq, δ, hl, hrhs⟩ := (hopt.1.1.1 b hb).2.2
  exact hnot_sub (by rw [hl, hrhs]; exact properSubterm_apply_of_properSubterm δ (hred q hq))

theorem reject_of_subterm_reducing {R G : Rules}
    (hred : ∀ r ∈ R, ProperSubterm r.rhs r.lhs) :
    acceptSupport R G = false := by
  cases h : acceptSupport R G with
  | false => rfl
  | true =>
      obtain ⟨hno, hv, _, _, sup, _⟩ := acceptance.mp h
      have hclash := obstruction_clash_only h
      have hinc : Inconsistent R G := by
        refine ⟨sup, fun hcons => ?_⟩
        obtain ⟨x, y, hx, hy, _, hloc, hne⟩ := hclash
        have hst : stage G (bank G).length x = stage G (bank G).length y := hloc _ (saturated G)
        have hsh := hcons x y hx hy hst
        rw [obs_eq_shape, obs_eq_shape] at hne
        exact hne hsh
      obtain ⟨H, hopt⟩ := exists_optimalInconsistent ⟨G, hinc⟩
      exact (not_optimalInconsistent_of_subterm_reducing hno hv hred hopt).elim

theorem inconsistent_obs_root_dichotomy {R G : Rules}
    (hinc : Inconsistent R G) :
    (∃ e ∈ G, ∃ z : T, Rigid R G z ∧ obs G e.lhs = obs G z) ∨
    (∃ x : T, ∃ a b : Entry, Rigid R G x ∧ Divides G (obs G) (obs G x) a b) := by
  have hnot := hinc.2
  unfold RigidObservations.Consistent at hnot
  have hwit : ∃ x y, Rigid R G x ∧ Rigid R G y ∧
      stage G (bank G).length x = stage G (bank G).length y ∧
      shape (stage G (bank G).length) x ≠ shape (stage G (bank G).length) y := by
    by_contra! h; exact hnot h
  obtain ⟨x, y, hx, hy, hst, hne⟩ := hwit
  have hloc : Local G x y := stage_sound G _ _ _ hst
  have hne_obs : obs G x ≠ obs G y := by rw [obs_eq_shape, obs_eq_shape]; exact hne
  by_cases htx : Terminal G (obs G) (obs G x)
  · by_cases hty : Terminal G (obs G) (obs G y)
    · obtain ⟨a, b, hdiv⟩ := ObservedGroundFork.fork hloc hne_obs htx hty
      exact Or.inr ⟨x, a, b, hx, hdiv⟩
    · have hex : ∃ e ∈ G, obs G e.lhs = obs G y := by by_contra! h; exact hty h
      obtain ⟨e, he, heq⟩ := hex
      exact Or.inl ⟨e, he, y, hy, heq⟩
  · have hex : ∃ e ∈ G, obs G e.lhs = obs G x := by by_contra! h; exact htx h
    obtain ⟨e, he, heq⟩ := hex
    exact Or.inl ⟨e, he, x, hx, heq⟩

theorem same_rule_obs_fork_outer_three {R G : Rules}
    (hopt : OptimalInconsistent R G) (hno : NonOmegaOverlapping R) (hv : Legal R)
    {x : T} {a b r : Entry} {σ τ : Subst Nat Nat}
    (hdiv : Divides G (obs G) (obs G x) a b) (hr : r ∈ R)
    (hal : a.lhs = Subst.apply σ r.lhs) (har : a.rhs = Subst.apply σ r.rhs)
    (hbl : b.lhs = Subst.apply τ r.lhs) (hbr : b.rhs = Subst.apply τ r.rhs)
    (hloc : ∀ i, VarOccurs i r.lhs → Local G (σ i) (τ i)) :
    (∀ c ∈ G, ¬ ProperSubterm a.lhs c.lhs ∧ ¬ ProperSubterm b.lhs c.lhs) ∧
    3 ≤ G.length := by
  obtain ⟨i, hrhs, -, -, -, -⟩ := ObservedGroundFork.same_rule hopt.1.1.1 hv hdiv hr har hbr hloc
  have houter : ∀ c ∈ G, ¬ ProperSubterm a.lhs c.lhs ∧ ¬ ProperSubterm b.lhs c.lhs := by
    intro c hc
    constructor
    · intro hsub
      have hap := (optimalInconsistent_nested_noncollapsing hopt hno hv hc hdiv.1 hsub).2.2
        r hr σ hal har
      rw [hrhs] at hap; simp at hap
    · intro hsub
      have hap := (optimalInconsistent_nested_noncollapsing hopt hno hv hc hdiv.2.1 hsub).2.2
        r hr τ hbl hbr
      rw [hrhs] at hap; simp at hap
  refine ⟨houter, ?_⟩
  obtain ⟨c, hc, d, hd, hsub⟩ := inconsistent_nested hno hv hopt.1.1.1 hopt.1.1.2
  have hab : a ≠ b := (ObservedGroundFork.inside hdiv).2
  have hda : d ≠ a := fun h => (houter c hc).1 (h ▸ hsub)
  have hdb : d ≠ b := fun h => (houter c hc).2 (h ▸ hsub)
  have inc : ({a, b, d} : Finset Entry) ⊆ G.toFinset := by
    intro u hu
    apply List.mem_toFinset.mpr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hdiv.1
    · exact hdiv.2.1
    · exact hd
  have three : ({a, b, d} : Finset Entry).card = 3 := by
    simp [hab, Ne.symm hda, Ne.symm hdb]
  rw [← three]
  exact (Finset.card_le_card inc).trans (List.toFinset_card_le G)

def ClashingClass (R G : Rules) (k : Key) (c : T) : Prop :=
  ∃ x y, Rigid R G x ∧ Rigid R G y ∧ k x = c ∧ k y = c ∧ shape k x ≠ shape k y

def CleanChildren (R G : Rules) (k : Key) (σ : Subst Nat Nat) (t : T) : Prop :=
  ∀ q, ProperSubterm q t → q.isApp = true → ¬ ClashingClass R G k (k (Subst.apply σ q))

noncomputable def cleanDecoder (R G : Rules) (k : Key) : Key := fun c =>
  if h : ∃ x, Rigid R G x ∧ k x = c then shape k (Classical.choose h) else atom 0

theorem cleanDecoder_spec {R G : Rules} {k : Key} {x : T}
    (hx : Rigid R G x) (hclean : ¬ ClashingClass R G k (k x)) :
    cleanDecoder R G k (k x) = shape k x := by
  have hex : ∃ y, Rigid R G y ∧ k y = k x := ⟨x, hx, rfl⟩
  simp only [cleanDecoder, dif_pos hex]
  obtain ⟨hy_rig, hy_eq⟩ := Classical.choose_spec hex
  by_contra hne
  exact hclean ⟨Classical.choose hex, x, hy_rig, hx, hy_eq, rfl, hne⟩

theorem children_cleanDecoder_of_entry {R G : Rules} {k : Key}
    {r : Entry} (hr : r ∈ R) {a : Entry} (ha : a ∈ G) {σ : Subst Nat Nat}
    (hal : a.lhs = Subst.apply σ r.lhs) (hclean : CleanChildren R G k σ r.lhs) :
    Children k (cleanDecoder R G k) σ r.lhs := fun q hq hap =>
  cleanDecoder_spec ⟨r, hr, σ, a, ha, hal, q, hq, hap, rfl⟩ (hclean q hq hap)

theorem children_cleanDecoder_of_rigid {R G : Rules} {k : Key}
    {r₂ : Entry} (hr₂ : r₂ ∈ R) {b : Entry} (hb : b ∈ G) {τ : Subst Nat Nat}
    (hbl : b.lhs = Subst.apply τ r₂.lhs) {q₂ : T} (hq₂ : ProperSubterm q₂ r₂.lhs)
    (hclean : CleanChildren R G k τ q₂) :
    Children k (cleanDecoder R G k) τ q₂ := fun u hu hap_u =>
  cleanDecoder_spec ⟨r₂, hr₂, τ, b, hb, hbl, u, properSubterm_trans hu hq₂, hap_u, rfl⟩
    (hclean u hu hap_u)

theorem obs_rigid_rule_collision_forces_dirty {R G : Rules}
    (hno : NonOmegaOverlapping R)
    {r₁ r₂ : Entry} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    {e b : Entry} (he : e ∈ G) (hb : b ∈ G) {σ τ : Subst Nat Nat}
    (hel : e.lhs = Subst.apply σ r₁.lhs) (hbl : b.lhs = Subst.apply τ r₂.lhs)
    {q₂ : T} (hq₂ : ProperSubterm q₂ r₂.lhs) (hap₂ : q₂.isApp = true)
    (hobs : obs G e.lhs = obs G (Subst.apply τ q₂)) :
    ¬ CleanChildren R G (stage G (bank G).length) σ r₁.lhs ∨
    ¬ CleanChildren R G (stage G (bank G).length) τ q₂ := by
  by_contra! hboth
  obtain ⟨hc₁, hc₂⟩ := hboth
  have cp₁ := children_cleanDecoder_of_entry hr₁ he hel hc₁
  have cp₂ := children_cleanDecoder_of_rigid hr₂ hb hbl hq₂ hc₂
  have hshape : shape (stage G (bank G).length) (Subst.apply τ q₂) =
      shape (stage G (bank G).length) (Subst.apply σ r₁.lhs) := by
    rw [← hel, ← obs_eq_shape, ← obs_eq_shape]; exact hobs.symm
  have un := RigidObservations.overlap hap₂ r₁.lhs_isApp cp₂ cp₁ hshape
  have hq_eq := (hno r₂ hr₂ r₁ hr₁ q₂ (Subterm.of_properSubterm hq₂) hap₂ un).2
  exact Nat.ne_of_lt hq₂.size_lt (congrArg Term.size hq_eq)

theorem obs_divides_clean_forces_same_rule {R G : Rules}
    (hopt : OptimalInconsistent R G) (hno : NonOmegaOverlapping R) (hv : Legal R)
    {x : T} {a b r₁ r₂ : Entry} {σ τ : Subst Nat Nat}
    (hdiv : Divides G (obs G) (obs G x) a b)
    (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hal : a.lhs = Subst.apply σ r₁.lhs) (har : a.rhs = Subst.apply σ r₁.rhs)
    (hbl : b.lhs = Subst.apply τ r₂.lhs) (hbr : b.rhs = Subst.apply τ r₂.rhs)
    (hc₁ : CleanChildren R G (stage G (bank G).length) σ r₁.lhs)
    (hc₂ : CleanChildren R G (stage G (bank G).length) τ r₂.lhs) :
    r₁ = r₂ ∧ (∃ i, r₁.rhs = .var i) ∧
    (∀ c ∈ G, ¬ ProperSubterm a.lhs c.lhs ∧ ¬ ProperSubterm b.lhs c.lhs) ∧
    3 ≤ G.length := by
  have cp₁ := children_cleanDecoder_of_entry hr₁ hdiv.1 hal hc₁
  have cp₂ := children_cleanDecoder_of_entry hr₂ hdiv.2.1 hbl hc₂
  have hshape : shape (stage G (bank G).length) (Subst.apply σ r₁.lhs) =
      shape (stage G (bank G).length) (Subst.apply τ r₂.lhs) := by
    rw [← hal, ← hbl, ← obs_eq_shape, ← obs_eq_shape]; exact hdiv.2.2.1
  have un := RigidObservations.overlap r₁.lhs_isApp r₂.lhs_isApp cp₁ cp₂ hshape
  obtain ⟨rfl, _⟩ := hno r₁ hr₁ r₂ hr₂ r₁.lhs (Subterm.refl _) r₁.lhs_isApp un
  have hvars : ∀ i, VarOccurs i r₁.lhs → Local G (σ i) (τ i) := fun i hi =>
    stage_sound G _ _ _ (RigidObservations.read_variable hi cp₁ cp₂ hshape r₁.lhs_isApp)
  obtain ⟨i, hrhs, -, -, -, -⟩ :=
    ObservedGroundFork.same_rule hopt.1.1.1 hv hdiv hr₁ har hbr hvars
  obtain ⟨houter, hlen⟩ :=
    same_rule_obs_fork_outer_three hopt hno hv hdiv hr₁ hal har hbl hbr hvars
  exact ⟨rfl, ⟨i, hrhs⟩, houter, hlen⟩

/-- The open problem reduces to one statement. If no support of a system without overlaps of infinite terms
has a conflict of rigid positions, then all these systems have unique normal forms. -/
theorem allUnique_of_no_clash
    (h : ∀ R G : Rules, NonOmegaOverlapping R → Legal R → Support R G → ¬ Clash R G) :
    AllUnique Nat Nat := by
  refine class_iff.mp (fun R G => ?_)
  cases hit : acceptSupport R G with
  | false => rfl
  | true =>
      obtain ⟨no, hv, _, _, sup, _⟩ := acceptance.mp hit
      exact (h R G no hv sup (obstruction_clash_only hit)).elim

end ObservationBoundary.Meta.UniqueNormalization.RigidConsistentProjection
