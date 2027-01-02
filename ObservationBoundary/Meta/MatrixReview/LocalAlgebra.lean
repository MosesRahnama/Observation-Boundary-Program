import ObservationBoundary.Meta.MatrixTermination.FixedDimension
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Lattice

set_option autoImplicit false

/-!
# A finite incidence condition for first-order rewriting

The carrier and strict order can be infinite. Each element has two finite sets.
A symbol contributes at most one new place in addition to those of its arguments.
A mark has a color and a fixed number of places. A strict comparison gives an
injection from the smaller mark set with one extra point into the larger mark set.
The algebra conditions mention no reduction sequences or complexity functions.
-/

namespace ObservationBoundary.Meta.MatrixReview.FirstOrder

open ObservationBoundary.Meta.MatrixTermination

variable {S : Signature} {X : Type}
abbrev TRS (S : Signature) (X : Type) := Term S X → Term S X → Prop

def nodes : Term S X → ℕ
  | .var _ => 1
  | .app _ ts => (∑ i, nodes (ts i)) + 1

def subst (σ : X → Term S X) : Term S X → Term S X
  | .var x => σ x
  | .app f ts => .app f fun i => subst σ (ts i)

/-- Full rewriting, at the root under every substitution and at every argument position. -/
inductive Step (R : TRS S X) : TRS S X
  | root {l r} : R l r → ∀ σ, Step R (subst σ l) (subst σ r)
  | arg (f : S.Sym) (ts : Fin (S.arity f) → Term S X) (i : Fin (S.arity f)) {u v} :
      Step R u v → Step R (.app f (Function.update ts i u)) (.app f (Function.update ts i v))

inductive Runs (R : TRS S X) : Term S X → ℕ → Prop
  | nil (t) : Runs R t 0
  | cons {t u n} : Step R t u → Runs R u n → Runs R t (n+1)

/-- The coefficient is uniform in the starting term and the reduction strategy. -/
def Degree (R : TRS S X) (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ t n, Runs R t n → n ≤ C * nodes t ^ d

structure Algebra (S : Signature) where
  A : Type
  op : (f : S.Sym) → (Fin (S.arity f) → A) → A
  gt : A → A → Prop
  trans : ∀ {a b c}, gt a b → gt b c → gt a c
  mono : ∀ f ts i a b, gt a b →
    gt (op f (Function.update ts i a)) (op f (Function.update ts i b))

def Algebra.eval (B : Algebra S) (η : X → B.A) : Term S X → B.A
  | .var x => η x
  | .app f ts => B.op f fun i => B.eval η (ts i)

def Algebra.Accepts (B : Algebra S) (R : TRS S X) : Prop :=
  ∀ l r, R l r → ∀ ρ, B.gt (B.eval ρ l) (B.eval ρ r)

/-- All bounds here are injections of finite sets. No effective presentation is assumed. -/
structure Incidence (B : Algebra S) (X : Type) (d : ℕ) where
  color : Type
  place : B.A → Type
  mark : B.A → Type
  [colors : Fintype color]
  [places : ∀ a, Fintype (place a)]
  [marks : ∀ a, Fintype (mark a)]
  η : X → B.A
  leaf : ∀ x, Nonempty (place (η x) ↪ Unit)
  localOp : ∀ f ts, Nonempty (place (B.op f ts) ↪ Option (Σ i, place (ts i)))
  label : ∀ a, Nonempty (mark a ↪ color × (Fin d → place a))
  loss : ∀ a b, B.gt a b → Nonempty (Option (mark b) ↪ mark a)

attribute [instance] Incidence.colors Incidence.places Incidence.marks

variable {R : TRS S X} {d : ℕ} {B : Algebra S}

theorem eval_subst (B : Algebra S) (η : X → B.A) (σ : X → Term S X) (t : Term S X) :
    B.eval η (subst σ t) = B.eval (fun x => B.eval η (σ x)) t := by
  induction t with
  | var => rfl
  | app f ts ih =>
    simp only [subst,Algebra.eval]
    exact congrArg (B.op f) (funext ih)

theorem eval_update (B : Algebra S) (η : X → B.A) (f : S.Sym)
    (ts : Fin (S.arity f) → Term S X) (i : Fin (S.arity f)) (u : Term S X) :
    B.eval η (.app f (Function.update ts i u)) =
      B.op f (Function.update (fun j => B.eval η (ts j)) i (B.eval η u)) := by
  simp only [Algebra.eval]
  apply congrArg
  funext j
  by_cases e : j = i
  · subst j
    simp
  · simp [Function.update_of_ne e]

theorem eval_strict (h : B.Accepts R) (η : X → B.A) {a b} (r : Step R a b) :
    B.gt (B.eval η a) (B.eval η b) := by
  induction r with
  | root hr σ =>
    rw [eval_subst,eval_subst]
    exact h _ _ hr _
  | arg f ts i _ ih =>
    rw [eval_update,eval_update]
    exact B.mono f _ i _ _ ih

theorem Incidence.fewer (I : Incidence B X d) {a b} (h : B.gt a b) :
    Fintype.card (I.mark b) < Fintype.card (I.mark a) := by
  obtain ⟨e⟩ := I.loss a b h
  simpa only [Fintype.card_option,Nat.succ_le_iff] using Fintype.card_le_of_embedding e

theorem Incidence.wellFounded (I : Incidence B X d) : WellFounded (fun b a => B.gt a b) :=
  Subrelation.wf (r := InvImage (· < ·) (fun a => Fintype.card (I.mark a)))
    (fun h => I.fewer h) (InvImage.wf _ wellFounded_lt)

theorem Incidence.place_bound (I : Incidence B X d) (t : Term S X) :
    Fintype.card (I.place (B.eval I.η t)) ≤ nodes t := by
  induction t with
  | var x =>
    obtain ⟨e⟩ := I.leaf x
    simpa only [Algebra.eval,nodes,Fintype.card_unit] using Fintype.card_le_of_embedding e
  | app f ts ih =>
    obtain ⟨e⟩ := I.localOp f (fun i => B.eval I.η (ts i))
    have h := Fintype.card_le_of_embedding e
    rw [Fintype.card_option,Fintype.card_sigma] at h
    exact h.trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ih i) 1)

theorem Incidence.sound (I : Incidence B X d) (h : B.Accepts R) : Degree R d := by
  refine ⟨Fintype.card I.color, fun t n hn => ?_⟩
  have bound : n ≤ Fintype.card (I.mark (B.eval I.η t)) := by
    induction hn with
    | nil => exact Nat.zero_le _
    | cons hstep _ ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (I.fewer (eval_strict h I.η hstep)))
  obtain ⟨e⟩ := I.label (B.eval I.η t)
  have he := Fintype.card_le_of_embedding e
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at he
  exact bound.trans (he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (I.place_bound t) d)))

/-- The order on the term algebra includes all nonempty reductions. -/
def termAlgebra (R : TRS S X) : Algebra S where
  A := Term S X
  op := Term.app
  gt := Relation.TransGen (Step R)
  trans := Relation.TransGen.trans
  mono f ts i _ _ h :=
    Relation.TransGen.lift (fun u => Term.app f (Function.update ts i u))
      (fun _ _ h' => Step.arg f ts i h') h

theorem termAlgebra_eval (R : TRS S X) (σ : X → Term S X) (t : Term S X) :
    (termAlgebra R).eval σ t = subst σ t := by
  induction t with
  | var => rfl
  | app f ts ih =>
    simp only [Algebra.eval,subst]
    exact congrArg (Term.app f) (funext ih)

theorem termAlgebra_accepts (R : TRS S X) : (termAlgebra R).Accepts R := by
  intro l r h σ
  rw [termAlgebra_eval,termAlgebra_eval]
  exact Relation.TransGen.single (Step.root h σ)

/-- Bounded sets of natural lengths have a greatest element. No finiteness of branching is used. -/
theorem degree_rank {C : ℕ} (h : ∀ t n, Runs R t n → n ≤ C * nodes t ^ d) :
    ∃ r : Term S X → ℕ, (∀ t, r t ≤ C * nodes t ^ d) ∧
      ∀ a b, Relation.TransGen (Step R) a b → r b < r a := by
  let L := fun t => {n | Runs R t n}
  have bd (t) : BddAbove (L t) := ⟨C * nodes t ^ d, fun n hn => h t n hn⟩
  let r := fun t => sSup (L t)
  have attained (t) : Runs R t (r t) := Nat.sSup_mem (s := L t) ⟨0,Runs.nil _⟩ (bd t)
  have drop {a b} (e : Step R a b) : r b < r a :=
    Nat.lt_of_succ_le (le_csSup (bd a) (show r b + 1 ∈ L a from Runs.cons e (attained b)))
  refine ⟨r,fun t => h t _ (attained t),fun a b e => ?_⟩
  induction e with
  | single e => exact drop e
  | tail _ e ih => exact lt_trans (drop e) ih

theorem incidence_complete (h : Degree R d) : Nonempty (Incidence (termAlgebra R) X d) := by
  obtain ⟨C,h⟩ := h
  obtain ⟨r,hb,hl⟩ := degree_rank h
  refine ⟨{
    color := Fin C
    place := fun a => Fin (nodes a)
    mark := fun a => Fin (r a)
    η := Term.var
    leaf := fun x => Function.Embedding.nonempty_of_card_le ?_
    localOp := fun f ts => Function.Embedding.nonempty_of_card_le ?_
    label := fun a => Function.Embedding.nonempty_of_card_le ?_
    loss := fun a b h => Function.Embedding.nonempty_of_card_le ?_
  }⟩
  · simp [nodes]
  · change Fintype.card (Fin (nodes (.app f ts))) ≤
      Fintype.card (Option (Σ i, Fin (nodes (ts i))))
    simp [nodes,Fintype.card_sigma]
  · simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_fun] using hb a
  · simpa only [Fintype.card_fin,Fintype.card_option,Nat.succ_le_iff] using hl a b h

/-- Equality of the degree-bounded class and the semantic class at each fixed arity. -/
theorem degree_iff (R : TRS S X) (d : ℕ) :
    Degree R d ↔ ∃ B : Algebra S, B.Accepts R ∧ Nonempty (Incidence B X d) := by
  refine ⟨fun h => ⟨termAlgebra R,termAlgebra_accepts R,incidence_complete h⟩,?_⟩
  rintro ⟨B,h,⟨I⟩⟩
  exact I.sound h

/-- The usual length bound with a shifted input size is equivalent, including degree zero. -/
theorem shifted_iff (R : TRS S X) (d : ℕ) :
    (∃ C : ℕ, ∀ t n, Runs R t n → n ≤ C * (nodes t + 1)^d) ↔ Degree R d := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C * 2^d, fun t n hn => (h t n hn).trans ?_⟩
    rw [mul_assoc, ← mul_pow]
    have hpos : 1 ≤ nodes t := by cases t <;> simp [nodes]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
  · rintro ⟨C,h⟩
    exact ⟨C,fun t n hn => (h t n hn).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) d))⟩

theorem polynomial_iff (R : TRS S X) :
    (∃ d C : ℕ, ∀ t n, Runs R t n → n ≤ C * (nodes t + 1)^d) ↔
      ∃ (B : Algebra S) (d : ℕ), B.Accepts R ∧ Nonempty (Incidence B X d) := by
  simp only [shifted_iff,degree_iff]
  exact exists_comm

end ObservationBoundary.Meta.MatrixReview.FirstOrder
