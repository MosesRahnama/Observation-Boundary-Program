import ObservationBoundary.Meta.UniqueNormalization.NormalizationCore

set_option autoImplicit false

/-!
# Relations selected by permissions

The theorem works on arbitrary carriers and arbitrary permission sets.
An edge has one or more enabling sets. For terminating systems a forbidden
interval is witnessed by the two first edges of a nonjoinable peak.
The reverse construction has paths of length at most two.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.Policies
open ObservationBoundary.Meta.UniqueNormalization.Normalization
universe u v
variable {I : Type u} {X : Type v}

abbrev Policy (I : Type u) := I → Prop

def Within (P Q : Policy I) : Prop := ∀ i, P i → Q i

def Local (R : X → X → Prop) : Prop :=
  ∀ ⦃x y z⦄, R x y → R x z → ∃ w, Star R y w ∧ Star R z w

theorem local_iff {R : X → X → Prop} (sn : SN R) : Local R ↔ CR R := by
  constructor
  · intro loc x
    induction x using sn.induction with
    | h x ih =>
      intro y z xy xz
      by_cases hx : x = y
      · subst y
        exact ⟨z,xz,.refl⟩
      by_cases hz : x = z
      · subst z
        exact ⟨y,.refl,xy⟩
      obtain ⟨a,xa,ay⟩ := star_first xy hx
      obtain ⟨b,xb,bz⟩ := star_first xz hz
      obtain ⟨p,ap,bp⟩ := loc xa xb
      obtain ⟨q,yq,pq⟩ := ih a xa ay ap
      obtain ⟨w,zw,qw⟩ := ih b xb bz (bp.trans pq)
      exact ⟨w,yq.trans qw,zw⟩
  · exact fun hc _ _ _ h k => hc (.single h) (.single k)

def Controlled (B : Policy I → Prop) (R : Policy I → X → X → Prop) : Prop :=
  (∀ ⦃P Q⦄, Within P Q → Subrel (R P) (R Q)) ∧
  ∀ ⦃P x y⦄, R P x y → ∃ S, B S ∧ Within S P ∧ R S x y

def Rejects (B F : Policy I → Prop) : Prop :=
  ∀ P, ¬ F P → ∃ S T, B S ∧ B T ∧ Within S P ∧ Within T P ∧
    ∀ Q, Within S Q → Within T Q → Within Q P → ¬ F Q

theorem rejection_law {B : Policy I → Prop} {R : Policy I → X → X → Prop}
    (hr : Controlled B R) (sn : ∀ P, SN (R P)) :
    Rejects B (fun P => CR (R P)) := by
  classical
  intro P bad
  have fail := mt (local_iff (sn P)).mp bad
  unfold Local at fail
  apply Classical.byContradiction
  intro hn
  apply fail
  intro x y z xy xz
  obtain ⟨S,bs,sp,ys⟩ := hr.2 xy
  obtain ⟨T,bt,tp,zt⟩ := hr.2 xz
  apply Classical.byContradiction
  intro nj
  refine hn ⟨S,T,bs,bt,sp,tp,?_⟩
  intro Q sq tq qp good
  obtain ⟨w,yw,zw⟩ := good (.single (hr.1 sq ys)) (.single (hr.1 tq zt))
  exact nj ⟨w,star_mono (hr.1 qp) yw,star_mono (hr.1 qp) zw⟩

/-- An interval forbids every subpolicy of top that contains both requirements. -/
structure Interval (B F : Policy I → Prop) where
  top : Policy I
  left : Policy I
  right : Policy I
  bl : B left
  br : B right
  lsub : Within left top
  rsub : Within right top
  excludes : ∀ Q, Within left Q → Within right Q → Within Q top → ¬ F Q

variable {B F : Policy I → Prop}

inductive Point (B F : Policy I → Prop) where
  | start (j : Interval B F)
  | l (j : Interval B F)
  | r (j : Interval B F)
  | stop (j : Interval B F)

def Outside (j : Interval B F) (P : Policy I) := ∃ i, P i ∧ ¬ j.top i

inductive Edge (P : Policy I) : Point B F → Point B F → Prop where
  | toL (j : Interval B F) : Within j.left P → Edge P (.start j) (.l j)
  | toR (j : Interval B F) : Within j.right P → Edge P (.start j) (.r j)
  | fromL (j) : Outside j P → Edge P (.l j) (.stop j)
  | fromR (j) : Outside j P → Edge P (.r j) (.stop j)

def height : Point B F → Nat
  | .start _ => 2
  | .l _ | .r _ => 1
  | .stop _ => 0

theorem height_bound (p : Point B F) : height p ≤ 2 := by cases p <;> simp [height]

theorem edge_unit {P : Policy I} {x y : Point B F} (h : Edge P x y) :
    height x = height y + 1 := by cases h <;> rfl

theorem edge_sn (B F : Policy I → Prop) (P : Policy I) : SN (Edge (B := B) (F := F) P) :=
  Subrelation.wf (fun {_ _} h => Nat.lt_of_succ_le (Nat.le_of_eq (edge_unit h).symm)) (measure height).wf

def Singletons (B : Policy I → Prop) := ∀ i, B (fun j => j = i)

theorem edge_controlled (hb : Singletons B) :
    Controlled B (fun P => Edge (B := B) (F := F) P) := by
  constructor
  · intro P Q incl x y e
    cases e with
    | toL j h => exact .toL j (fun i z => incl i (h i z))
    | toR j h => exact .toR j (fun i z => incl i (h i z))
    | fromL j h =>
      obtain ⟨i,hi,no⟩ := h
      exact .fromL j ⟨i,incl i hi,no⟩
    | fromR j h =>
      obtain ⟨i,hi,no⟩ := h
      exact .fromR j ⟨i,incl i hi,no⟩
  · intro P x y e
    cases e with
    | toL j h => exact ⟨_,j.bl,h,.toL j (fun _ hi => hi)⟩
    | toR j h => exact ⟨_,j.br,h,.toR j (fun _ hi => hi)⟩
    | fromL j h =>
      obtain ⟨i,hi,no⟩ := h
      exact ⟨_,hb i,fun _ eq => eq.symm ▸ hi,.fromL j ⟨i,rfl,no⟩⟩
    | fromR j h =>
      obtain ⟨i,hi,no⟩ := h
      exact ⟨_,hb i,fun _ eq => eq.symm ▸ hi,.fromR j ⟨i,rfl,no⟩⟩

theorem edge_cr (law : Rejects B F) (P : Policy I) :
    CR (Edge (B := B) (F := F) P) ↔ F P := by
  classical
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    obtain ⟨L,R,bl,br,lp,rp,ex⟩ := law P bad
    let j : Interval B F := ⟨P,L,R,bl,br,lp,rp,ex⟩
    have no : ¬ Outside j P := fun ⟨_,m,n⟩ => n m
    have left : NF (Edge P) (.l j) := by
      intro z e
      cases e with | fromL _ hit => exact no hit
    have right : NF (Edge P) (.r j) := by
      intro z e
      cases e with | fromR _ hit => exact no hit
    have eq := unr_of_unc (unc_of_cr h) left right (.single (.toL j lp)) (.single (.toR j rp))
    cases eq
  · intro yes
    have escape (j : Interval B F) (l : Within j.left P) (r : Within j.right P) :
        Outside j P := by
      apply Classical.byContradiction
      intro hn
      refine j.excludes P l r ?_ yes
      intro i hi
      apply Classical.byContradiction
      intro neg
      exact hn ⟨i,hi,neg⟩
    apply (local_iff (edge_sn B F P)).mp
    intro x y z xy xz
    cases xy with
    | toL j l =>
      cases xz with
      | toL => exact ⟨_,.refl,.refl⟩
      | toR _ r => exact ⟨_, .single (.fromL j (escape j l r)), .single (.fromR j (escape j l r))⟩
    | toR j r =>
      cases xz with
      | toR => exact ⟨_,.refl,.refl⟩
      | toL _ l => exact ⟨_, .single (.fromR j (escape j l r)), .single (.fromL j (escape j l r))⟩
    | fromL _ _ => cases xz; exact ⟨_,.refl,.refl⟩
    | fromR _ _ => cases xz; exact ⟨_,.refl,.refl⟩

theorem unique_iff {R : X → X → Prop} (h : SN R) :
    (CR R ↔ UNR R) ∧ (CR R ↔ UNC R) ∧ (CR R ↔ NFP R) := by
  refine ⟨cr_iff_unr_of_wn (wn_of_sn h), cr_iff_unc_of_wn (wn_of_sn h),
    nfp_of_cr, ?_⟩
  intro p
  apply (cr_iff_unc_of_wn (wn_of_sn h)).mpr
  intro x y hx hy conv
  exact (nf_star_eq hx (p hy conv)).symm

def Represented (B F : Policy I → Prop) : Prop :=
  ∃ (Y : Type u) (R : Policy I → Y → Y → Prop),
    Controlled B R ∧ (∀ P, SN (R P)) ∧ ∀ P, CR (R P) ↔ F P

theorem representation_iff (hb : Singletons B) :
    Represented B F ↔ Rejects B F := by
  constructor
  · rintro ⟨Y,R,ctl,sn,spec⟩
    have eq : (fun P => CR (R P)) = F := funext fun P => propext (spec P)
    rw [← eq]
    exact rejection_law ctl sn
  · intro law
    exact ⟨Point B F,_,edge_controlled hb,edge_sn B F,edge_cr law⟩

theorem realize_every_family (F : Policy I → Prop) :
    ∃ (Y : Type u) (R : Policy I → Y → Y → Prop) (w : Y → Nat),
      Controlled (fun _ => True) R ∧ (∀ x, w x ≤ 2) ∧
      (∀ P x y, R P x y → w x = w y + 1) ∧
      ∀ P, SN (R P) ∧ (CR (R P) ↔ F P) ∧ (UNR (R P) ↔ F P) ∧
        (UNC (R P) ↔ F P) ∧ (NFP (R P) ↔ F P) := by
  let B : Policy I → Prop := fun _ => True
  have law : Rejects B F := by
    intro P bad
    refine ⟨P,P,True.intro,True.intro,fun _ h => h,fun _ h => h,?_⟩
    intro Q pq _ qp
    have eq : P = Q := funext fun i => propext ⟨pq i, qp i⟩
    exact eq ▸ bad
  refine ⟨Point B F, fun P => Edge P, height, edge_controlled (fun _ => True.intro),
    height_bound, fun _ _ _ h => edge_unit h, ?_⟩
  intro P
  have hs := edge_sn B F P
  have hc := edge_cr law P
  obtain ⟨a,b,c⟩ := unique_iff hs
  exact ⟨hs,hc,a.symm.trans hc,b.symm.trans hc,c.symm.trans hc⟩

/-- An isolated failure forces the two supports to cover the entire failed policy. -/
theorem isolated (law : Rejects B F) (P : Policy I) (bad : ¬ F P)
    (only : ∀ Q, Within Q P → ¬ F Q → Q = P) :
    ∃ S T, B S ∧ B T ∧ ∀ i, P i ↔ S i ∨ T i := by
  obtain ⟨S,T,bs,bt,sp,tp,blocked⟩ := law P bad
  let Q : Policy I := fun i => S i ∨ T i
  have inc : Within Q P := fun i h => h.elim (sp i) (tp i)
  have eq := only Q inc (blocked Q (fun _ h => Or.inl h) (fun _ h => Or.inr h) inc)
  exact ⟨S,T,bs,bt,fun i => Iff.of_eq (congrFun eq.symm i)⟩

end ObservationBoundary.Meta.UniqueNormalization.Policies

#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Policy
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Within
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Local
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.local_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Controlled
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Rejects
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.rejection_law
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Interval
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Point
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Outside
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Edge
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.height
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.height_bound
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.edge_unit
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.edge_sn
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Singletons
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.edge_controlled
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.edge_cr
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.unique_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.Represented
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.representation_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.realize_every_family
#print axioms ObservationBoundary.Meta.UniqueNormalization.Policies.isolated
