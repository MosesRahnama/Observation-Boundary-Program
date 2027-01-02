import ObservationBoundary.Meta.MatrixReview.LocalAlgebra
import ObservationBoundary.Meta.Methods.OrientationClosure.ObserverRanks

/-!
# A finite observation of every position and the exact coefficient

An observation identifies all variables with one marker. Each mark at the
resulting tree occupies a tagged tuple of node positions. Every comparison
includes the image of one point in addition to all marks of the reduct.
-/

set_option autoImplicit false

namespace TupleMarks

open ObservationBoundary.Meta.MatrixTermination
open ObservationBoundary.Meta.MatrixReview.FirstOrder
open ObservationBoundary.Methods.OrientationClosure.ObserverRanks

variable {S : Signature} {X : Type} {R : TRS S X} {c d : ℕ}

def forget (z : X) (t : Term S X) : Term S X :=
  subst (fun _ => .var z) t

theorem subst_subst (ρ σ : X → Term S X) (t : Term S X) :
    subst ρ (subst σ t) = subst (fun i => subst ρ (σ i)) t := by
  induction t with
  | var => rfl
  | app f ts ih =>
    simp only [subst]
    exact congrArg (Term.app f) (funext ih)

theorem subst_update (ρ : X → Term S X) (f : S.Sym)
    (ts : Fin (S.arity f) → Term S X) (i : Fin (S.arity f)) (x : Term S X) :
    subst ρ (.app f (Function.update ts i x)) =
    .app f (Function.update (fun j => subst ρ (ts j)) i (subst ρ x)) := by
  simp only [subst]
  apply congrArg
  funext j
  by_cases e : j = i
  · subst j
    simp
  · simp [Function.update_of_ne e]

theorem step_subst (ρ : X → Term S X) {x y : Term S X} (h : Step R x y) :
    Step R (subst ρ x) (subst ρ y) := by
  induction h with
  | root h σ =>
    rw [subst_subst,subst_subst]
    exact .root h _
  | arg f ts i _ ih =>
    rw [subst_update,subst_update]
    exact .arg f _ i ih

theorem fixed (z : X) (t : Term S X) : forget z (forget z t) = forget z t := by
  unfold forget
  rw [subst_subst]
  rfl

theorem size_fixed (z : X) (t : Term S X) : nodes (forget z t) = nodes t := by
  induction t with
  | var => rfl
  | app f ts ih =>
    unfold forget at *
    simp only [subst,nodes,ih]

theorem observed_iff (z : X) (x y : Term S X) :
    ObservedStep (Step R) (forget z) x y ↔
      forget z x = x ∧ forget z y = y ∧ Step R x y := by
  constructor
  · rintro ⟨a,b,h,rfl,rfl⟩
    exact ⟨fixed z a,fixed z b,step_subst _ h⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨x,y,h,hx,hy⟩

theorem runs_observed (z : X) {x : Term S X} {n : ℕ} (h : Runs R x n) :
    ∃ y, Steps (ObservedStep (Step R) (forget z)) n (forget z x) y := by
  induction h with
  | nil => exact ⟨_,.refl _⟩
  | cons hs _ ih =>
    obtain ⟨y,hy⟩ := ih
    exact ⟨y,.cons ⟨_,_,hs,rfl,rfl⟩ hy⟩

theorem observed_runs {z : X} {x y : Term S X} {n : ℕ}
    (h : Steps (ObservedStep (Step R) (forget z)) n x y) : Runs R x n := by
  induction h with
  | refl => exact .nil _
  | cons hs _ ih => exact .cons ((observed_iff _ _ _).mp hs).2.2 ih

/-- Positions are numbered in preorder, with one number per tree node. -/
abbrev Slots (c d : ℕ) (t : Term S X) := Fin c × (Fin d → Fin (nodes t))

structure Marks (R : TRS S X) (z : X) (c d : ℕ) where
  mark : Term S X → Type
  [finite : ∀ t, Fintype (mark t)]
  slot : ∀ t, Nonempty (mark t ↪ Slots c d t)
  drop : ∀ u v, ObservedStep (Step R) (forget z) u v → Nonempty (Option (mark v) ↪ mark u)

attribute [instance] Marks.finite

theorem slots_card (t : Term S X) (c d : ℕ) :
    Fintype.card (Slots c d t) = c * nodes t ^ d := by
  simp only [Slots,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

variable {z : X}

def Marks.rank (M : Marks R z c d) : NatFactoredRank (Step R) (forget z) where
  rank t := Fintype.card (M.mark t)
  decreases {x y} h := by
    obtain ⟨e⟩ := M.drop x y h
    simpa only [Fintype.card_option,Nat.succ_le_iff] using Fintype.card_le_of_embedding e

theorem used_plus_left (M : Marks R z c d) {x y : Term S X} {n : ℕ}
    (h : Steps (ObservedStep (Step R) (forget z)) n x y) :
    Fintype.card (M.mark y) + n ≤ Fintype.card (M.mark x) :=
  natFactoredRank_bounds_observed_paths M.rank h

theorem source_bound (M : Marks R z c d) (x : Term S X) (n : ℕ) (h : Runs R x n) :
    n ≤ Fintype.card (M.mark (forget z x)) := by
  obtain ⟨_,hy⟩ := runs_observed z h
  exact le_trans (Nat.le_add_left _ _) (used_plus_left M hy)

theorem sound (M : Marks R z c d) (x : Term S X) (n : ℕ) (h : Runs R x n) :
    n ≤ c * nodes x ^ d := by
  obtain ⟨e⟩ := M.slot (forget z x)
  have hs := Fintype.card_le_of_embedding e
  rw [slots_card, size_fixed] at hs
  exact (source_bound M x n h).trans hs

theorem complete (z : X) (h : ∀ t n, Runs R t n → n ≤ c * nodes t ^ d) :
    Nonempty (Marks R z c d) := by
  obtain ⟨r,cap,lt⟩ := degree_rank h
  refine ⟨{
    mark := fun t => Fin (r t)
    slot := fun t => Function.Embedding.nonempty_of_card_le ?_
    drop := fun a b e => Function.Embedding.nonempty_of_card_le ?_
  }⟩
  · simpa only [Fintype.card_fin,slots_card] using cap t
  · simp only [Fintype.card_fin,Fintype.card_option,Nat.succ_le_iff]
    exact lt a b (.single ((observed_iff _ _ _).mp e).2.2)

theorem coefficient_iff (R : TRS S X) (z : X) (c d : ℕ) :
    (∀ t n, Runs R t n → n ≤ c * nodes t ^ d) ↔ Nonempty (Marks R z c d) :=
  ⟨complete z,fun ⟨m⟩ => sound m⟩

theorem marks_iff (R : TRS S X) (z : X) (d : ℕ) :
    Degree R d ↔ ∃ c, Nonempty (Marks R z c d) := by
  exact exists_congr fun c => coefficient_iff R z c d

theorem incidence_iff (R : TRS S X) (z : X) (d : ℕ) :
    (∃ B : Algebra S, B.Accepts R ∧ Nonempty (Incidence B X d)) ↔
    ∃ c, Nonempty (Marks R z c d) :=
  (degree_iff R d).symm.trans (marks_iff R z d)


/-- The least possible marking counts on observed trees are the attained
maxima of finite reduction lengths starting from those trees. -/
theorem least_marks (z : X) (h : ∀ t n, Runs R t n → n ≤ c * nodes t ^ d) :
    ∃ M : Marks R z c d, (∀ t, Runs R t (Fintype.card (M.mark t))) ∧
      ∀ {e k : ℕ} (W : Marks R z k e) (s : Term S X),
        Fintype.card (M.mark (forget z s)) ≤ Fintype.card (W.mark (forget z s)) := by
  let paths := fun t => {n | Runs R t n}
  have bd (t) : BddAbove (paths t) := ⟨c * nodes t ^ d,fun n hn => h t n hn⟩
  let r := fun t => sSup (paths t)
  have att (t) : Runs R t (r t) := Nat.sSup_mem (s := paths t) ⟨0,Runs.nil _⟩ (bd t)
  have drop (x y) (e : ObservedStep (Step R) (forget z) x y) : r y < r x := by
    have step := ((observed_iff z x y).mp e).2.2
    exact Nat.lt_of_succ_le (le_csSup (bd x) (show r y + 1 ∈ paths x from Runs.cons step (att y)))
  let M : Marks R z c d := {
    mark := fun t => Fin (r t)
    slot := fun t => Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,slots_card]
      exact h t _ (att t))
    drop := fun x y e => Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_option,Fintype.card_fin,Fintype.card_fin]
      exact Nat.succ_le_of_lt (drop x y e))
  }
  refine ⟨M,?_,?_⟩
  · intro t
    simpa only [M,Fintype.card_fin] using att t
  · intro e k W s
    have b := source_bound W (forget z s) _ (att (forget z s))
    rw [fixed] at b
    simpa only [M,Fintype.card_fin] using b


/-- The number of marked tags given by the bounded existence tests. -/
noncomputable def clipped (R : TRS S X) (c d : ℕ) (t : Term S X) : ℕ :=
  sSup {n | Runs R t n ∧ n ≤ c * nodes t ^ d}

theorem clip_spec (R : TRS S X) (c d : ℕ) (t : Term S X) :
    Runs R t (clipped R c d t) ∧ clipped R c d t ≤ c * nodes t ^ d := by
  have hb : BddAbove {n | Runs R t n ∧ n ≤ c * nodes t ^ d} :=
    ⟨_,fun _ h => h.2⟩
  exact Nat.sSup_mem (s := {n | Runs R t n ∧ n ≤ c * nodes t ^ d})
    ⟨0,Runs.nil _,Nat.zero_le _⟩ hb

theorem clip_ge {t : Term S X} {n : ℕ} (run : Runs R t n)
    (hn : n ≤ c * nodes t ^ d) : n ≤ clipped R c d t := by
  have hb : BddAbove {n | Runs R t n ∧ n ≤ c * nodes t ^ d} :=
    ⟨_,fun _ h => h.2⟩
  exact le_csSup hb (show n ∈ {n | Runs R t n ∧ n ≤ c * nodes t ^ d} from ⟨run,hn⟩)

theorem prefix_run {t : Term S X} {m n : ℕ} (r : Runs R t n) (le : m ≤ n) :
    Runs R t m := by
  induction r generalizing m with
  | nil => have : m = 0 := by omega
           subst m
           exact Runs.nil _
  | cons h _ ih =>
    cases m with
    | zero => exact .nil _
    | succ m => exact .cons h (ih (by omega))

theorem clip_failure {s t : Term S X} (step : Step R s t) :
    clipped R c d s ≤ clipped R c d t ↔
    c * nodes s ^ d ≤ c * nodes t ^ d ∧ Runs R t (c * nodes s ^ d) := by
  have h := clip_spec R c d s
  have g := clip_spec R c d t
  constructor
  · intro hd
    have sat : c * nodes s ^ d ≤ clipped R c d t := by
      by_contra! e
      have lt := clip_ge (Runs.cons step g.1) (Nat.succ_le_of_lt e)
      exact (Nat.not_succ_le_self _ (lt.trans hd)).elim
    exact ⟨sat.trans g.2,prefix_run g.1 sat⟩
  · rintro ⟨hs,hr⟩
    exact h.2.trans (clip_ge hr hs)

theorem clip_iff (R : TRS S X) (c d : ℕ) :
    (∀ s t, Step R s t → clipped R c d t < clipped R c d s) ↔
      ∀ t n, Runs R t n → n ≤ c * nodes t ^ d := by
  constructor
  · intro decrease t n run
    suffices n ≤ clipped R c d t from this.trans (clip_spec R c d t).2
    induction run with
    | nil => exact Nat.zero_le _
    | cons st _ ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (decrease _ _ st))
  · intro h s t step
    have ht := clip_spec R c d t
    exact Nat.lt_of_succ_le (clip_ge (Runs.cons step ht.1) (h _ _ (Runs.cons step ht.1)))

end TupleMarks
