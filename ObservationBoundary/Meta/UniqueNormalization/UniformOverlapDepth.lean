import ObservationBoundary.Meta.UniqueNormalization.FiniteRationalUnification

set_option autoImplicit false

/-!
# A uniform depth for rejection under infinite-tree unification

The view at depth zero is one blank. Each further level displays one
symbol and the ordered list of its child views. Variable leaves keep
their identities. Refining a finite partition proves an explicit bound
without assumptions on the number of available symbols or variables.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.FiniteRationalUnification

universe u v w
variable {σ : Type u} {ν : Type v} {μ : Type w}

def view : Nat → Term σ ν → Term σ (Option ν)
  | 0,_ => .var none
  | _+1,.var x => .var (some x)
  | n+1,.app f xs => .app f (xs.map (view n))

def trim : Nat → Term σ (Option ν) → Term σ (Option ν)
  | 0,_ => .var none
  | _+1,.var x => .var x
  | n+1,.app f xs => .app f (xs.map (trim n))

theorem trim_view (n m : Nat) (le : n ≤ m) (x : Term σ ν) :
    trim n (view m x) = view n x := by
  induction n generalizing m x with
  | zero => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      cases x with
      | var => rfl
      | app f xs =>
        simp only [view,trim,List.map_map]
        congr 1
        exact List.map_congr_left (fun a _ => ih m (by omega) a)

theorem forget {x y : Term σ ν} {n m : Nat} (le : n ≤ m) (eq : view m x = view m y) :
    view n x = view n y := by
  rw [← trim_view n m le x,eq,trim_view n m le y]

theorem plateau {α : Type*} {β : Type*} (s : List α) (hs : ∃ a, a ∈ s)
    (d : Nat → α → β) (t : Nat → β → β) (law : ∀ n a, t n (d (n+1) a) = d n a) :
    ∃ n < s.length, ∀ x ∈ s, ∀ y ∈ s, d n x = d n y → d (n+1) x = d (n+1) y := by
  classical
  let a := s.toFinset
  let cells (n : Nat) := a.image (d n)
  have proj (n : Nat) : (cells (n+1)).image (t n) = cells n := by
    have eq : t n ∘ d (n+1) = d n := funext (law n)
    simp only [cells,Finset.image_image,eq]
  have pos : 0 < (cells 0).card := by
    obtain ⟨x,hx⟩ := hs
    exact Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem (d 0) (List.mem_toFinset.mpr hx)⟩
  have le : (cells s.length).card ≤ s.length :=
    Finset.card_image_le.trans (List.toFinset_card_le s)
  have hit : ∃ i < s.length, (cells (i+1)).card ≤ (cells i).card := by
    by_contra! h
    have grow : ∀ i ≤ s.length, i < (cells i).card := by
      intro i
      induction i with
      | zero => exact fun _ => pos
      | succ i ih =>
        intro hi
        exact Nat.lt_of_le_of_lt (ih (by omega)) (h i hi)
    exact Nat.not_lt_of_ge le (grow _ (le_refl _))
  obtain ⟨n,hn,l⟩ := hit
  have same : ((cells (n+1)).image (t n)).card = (cells (n+1)).card := by
    apply Nat.le_antisymm Finset.card_image_le
    rwa [proj]
  have inject := Finset.card_image_iff.mp same
  refine ⟨n,hn,?_⟩
  intro x hx y hy eq
  apply inject (Finset.mem_image_of_mem (d (n+1)) (List.mem_toFinset.mpr hx))
    (Finset.mem_image_of_mem (d (n+1)) (List.mem_toFinset.mpr hy))
  rw [law,law,eq]

def realize (a : μ → Term σ ν) : Term σ μ → Term σ ν
  | .var x => a x
  | .app f xs => .app f (xs.map (realize a))

theorem realize_rename (a : μ → Term σ ν) (e : ν → μ) (t : Term σ ν) :
    realize a (Term.mapVar e t) = Subst.apply (fun v => a (e v)) t := by
  induction t using Term.rec' with
  | hvar x => rw [Term.mapVar_var,realize,Subst.apply_var]
  | happ f xs ih =>
    simp only [Term.mapVar_app,Term.mapVarList_eq_map,realize,Subst.apply_app,
      Subst.applyList_eq_map,List.map_map]
    congr 1
    exact List.map_congr_left (fun x m => ih x m)

def restricted {α : Type*} {β : Type*} (s : List α) (d : α → β) (x y : α) : Prop :=
  x = y ∨ (x ∈ s ∧ y ∈ s ∧ d x = d y)

theorem arg_relation {α : Type*} {β : Type*} {d : α → β} {s xs ys : List α}
    (hx : ∀ x ∈ xs, x ∈ s) (hy : ∀ y ∈ ys, y ∈ s) (eq : xs.map d = ys.map d) :
    List.Forall₂ (restricted s d) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons => simp at eq
  | cons x xs ih =>
    cases ys with
    | nil => simp at eq
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at eq
      exact .cons (.inr ⟨hx _ (List.mem_cons_self ..),hy _ (List.mem_cons_self ..),eq.1⟩)
        (ih (fun z m => hx z (List.mem_cons_of_mem _ m))
          (fun z m => hy z (List.mem_cons_of_mem _ m)) eq.2)

theorem agree_unifies (p q : Term σ μ) (a : μ → Term σ ν)
    (h : view (support p q).length (realize a p) = view (support p q).length (realize a q)) :
    OmegaUnifiableShared p q := by
  let d (n : Nat) := view n ∘ realize a
  obtain ⟨n,hn,stable⟩ := plateau (support p q) ⟨_,left_mem_support p q⟩ d trim
    (fun k t => trim_view k (k+1) (by omega) (realize a t))
  refine ⟨restricted (support p q) (d n),?_,.inr ⟨left_mem_support p q,
    right_mem_support p q,forget hn.le h⟩⟩
  constructor
  · exact fun _ => .inl rfl
  · rintro x y (eq|⟨xs,ys,e⟩)
    · exact .inl eq.symm
    · exact .inr ⟨ys,xs,e.symm⟩
  · rintro x y z (rfl|⟨xs,ys,e⟩) h2
    · exact h2
    rcases h2 with rfl|⟨_,zs,f⟩
    · exact .inr ⟨xs,ys,e⟩
    · exact .inr ⟨xs,zs,e.trans f⟩
  · rintro f g xs ys (eq|⟨l,r,e⟩)
    · obtain ⟨rfl,rfl⟩ := Term.app.inj eq
      refine ⟨rfl,?_⟩
      clear eq
      induction xs with
      | nil => exact .nil
      | cons x xs ih => exact .cons (.inl rfl) ih
    · have deeper := stable _ l _ r e
      simp only [d,Function.comp_apply,realize,view,Term.app.injEq,List.map_map] at deeper
      exact ⟨deeper.1,arg_relation (fun _ m => arg_mem_support l m)
        (fun _ m => arg_mem_support r m) deeper.2⟩

def bound (p q : Term σ ν) : Nat := (support (leftCopy p) (rightCopy q)).length

theorem unifies_of_agreement (p q : Term σ ν) (a b : Subst σ ν)
    (eq : view (bound p q) (Subst.apply a p) = view (bound p q) (Subst.apply b q)) :
    OmegaUnifiable p q := by
  apply agree_unifies (leftCopy p) (rightCopy q) (Sum.elim a b)
  unfold leftCopy rightCopy
  rw [realize_rename,realize_rename]
  exact eq

def systemBound (R : TRS σ ν) : Nat :=
  (overlapCandidates R).foldr (fun candidate k =>
    max (bound candidate.2.2 candidate.2.1.lhs) k) 0

theorem dominated {R : TRS σ ν} {r s : Rule σ ν} {p : Term σ ν}
    (hr : r ∈ R) (hs : s ∈ R) (sub : Subterm p r.lhs) :
    bound p s.lhs ≤ systemBound R := by
  have mem := (mem_overlapCandidates_iff R (r,s,p)).mpr ⟨hr,hs,sub⟩
  unfold systemBound
  generalize overlapCandidates R = cs at *
  induction cs with
  | nil => cases mem
  | cons c cs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with eq|m
    · subst c
      exact le_max_left _ _
    · exact (ih m).trans (le_max_right _ _)

theorem uniform {R : TRS σ ν} (h : NonOmegaOverlapping R)
    {r s : Rule σ ν} (hr : r ∈ R) (hs : s ∈ R) {p : Term σ ν}
    (sub : Subterm p r.lhs) (app : p.isApp = true) (nt : ¬ (r = s ∧ p = r.lhs))
    (a b : Subst σ ν) :
    view (systemBound R) (Subst.apply a p) ≠ view (systemBound R) (Subst.apply b s.lhs) :=
  fun eq => nt (h r hr s hs p sub app
    (unifies_of_agreement _ _ a b (forget (dominated hr hs sub) eq)))

theorem changed_edge {α : Type*} {β : Type*} {E : α → α → Prop} (f : α → β)
    {a b : α} (path : Relation.ReflTransGen E a b) (diff : f a ≠ f b) :
    ∃ x y, Relation.ReflTransGen E a x ∧ E x y ∧ f x ≠ f y ∧ Relation.ReflTransGen E y b := by
  induction path with
  | refl => exact (diff rfl).elim
  | @tail x y pre e ih =>
    by_cases hy : f x = f y
    · obtain ⟨u,v,p,uv,neq,s⟩ := ih (fun h => diff (h.trans hy))
      exact ⟨u,v,p,uv,neq,.tail s e⟩
    · exact ⟨x,y,pre,e,hy,.refl⟩

theorem shallow_change {R : TRS σ ν} (h : NonOmegaOverlapping R)
    {r s : Rule σ ν} (hr : r ∈ R) (hs : s ∈ R) {p : Term σ ν}
    (sub : Subterm p r.lhs) (app : p.isApp = true) (nt : ¬ (r = s ∧ p = r.lhs))
    {a b : Subst σ ν} (path : conv R (Subst.apply a p) (Subst.apply b s.lhs)) :
    ∃ x y, conv R (Subst.apply a p) x ∧ convStep R x y ∧
      view (systemBound R) x ≠ view (systemBound R) y ∧ conv R y (Subst.apply b s.lhs) :=
  changed_edge _ path (uniform h hr hs sub app nt a b)

theorem no_hidden_path {R : TRS σ ν} (h : NonOmegaOverlapping R)
    {r s : Rule σ ν} (hr : r ∈ R) (hs : s ∈ R) {p : Term σ ν}
    (sub : Subterm p r.lhs) (app : p.isApp = true) (nt : ¬ (r = s ∧ p = r.lhs))
    (a b : Subst σ ν) :
    ¬ Relation.ReflTransGen (fun x y => convStep R x y ∧ view (systemBound R) x = view (systemBound R) y)
      (Subst.apply a p) (Subst.apply b s.lhs) := by
  intro path
  apply uniform h hr hs sub app nt a b
  generalize Subst.apply a p = x, Subst.apply b s.lhs = y at *
  induction path with
  | refl => rfl
  | tail _ st ih => exact ih.trans st.2

end ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth

#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.view
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.trim
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.trim_view
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.forget
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.plateau
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.realize
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.realize_rename
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.restricted
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.arg_relation
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.agree_unifies
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.bound
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.unifies_of_agreement
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.systemBound
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.dominated
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.uniform
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.changed_edge
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.shallow_change
#print axioms ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth.no_hidden_path
