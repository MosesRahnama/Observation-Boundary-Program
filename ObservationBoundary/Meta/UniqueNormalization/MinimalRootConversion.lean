import ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap
import ObservationBoundary.Meta.UniqueNormalization.GlobalUNFailure

set_option autoImplicit false

/-!
# Every conversion of a least pair of different normal forms meets the root

A path stores every visited term after its source. The occurrence of a
root contraction refers to consecutive terms of that very path. The
choice of endpoints minimizes total size over all pairs for the system.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.EnabledOverlap
open ObservationBoundary.Meta.UniqueNormalization.BelowRootOverlap
open ObservationBoundary.Meta.UniqueNormalization.GlobalFailure

universe u v
variable {σ : Type u} {ν : Type v} {R : TRS σ ν}
variable {x y z : Term σ ν}

def cost (w : GlobalUNFailure R) : Nat := w.left.size + w.right.size
def Least (w : GlobalUNFailure R) : Prop := ∀ v : GlobalUNFailure R, cost w ≤ cost v

theorem choose_least (bad : ¬ UNconv R) :
    ∃ w : GlobalUNFailure R, Least w := by
  classical
  obtain ⟨w⟩ := (not_UNconv_iff_nonempty_globalUNFailure R).mp bad
  have h : ∃ n, ∃ v : GlobalUNFailure R, cost v = n := ⟨_,w,rfl⟩
  obtain ⟨v,eq⟩ := Nat.find_spec h
  exact ⟨v,fun a => eq ▸ Nat.find_min' h ⟨a,rfl⟩⟩

theorem child_normal {f : σ} {xs : List (Term σ ν)}
    (n : NormalForm R (.app f xs)) (h : x ∈ xs) : NormalForm R x := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem h
  intro y st
  exact n _ (.arg f pre post st)

theorem smaller_equal {w : GlobalUNFailure R} (min : Least w)
    (nx : NormalForm R x) (ny : NormalForm R y) (eq : conv R x y)
    (sx : x.size < w.left.size) (sy : y.size < w.right.size) : x = y := by
  by_contra ne
  have le := min ⟨x,y,nx,ny,eq,ne⟩
  exact (Nat.not_lt_of_ge le) (Nat.add_lt_add sx sy)

theorem pointwise_eq {α : Type u} {P : α → α → Prop}
    {as bs : List α} (h : List.Forall₂ P as bs)
    (agree : ∀ a ∈ as, ∀ b ∈ bs, P a b → a = b) : as = bs := by
  induction h with
  | nil => rfl
  | cons rel _ ih =>
    rw [agree _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) rel,
      ih (fun a ha b hb => agree a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))]

theorem no_below {w : GlobalUNFailure R} (min : Least w) :
    ¬ Below (conv R) w.left w.right := by
  rintro ⟨f,xs,ys,l,r,e⟩
  apply w.distinct
  rw [l,r]
  apply congrArg (Term.app f)
  apply pointwise_eq e
  intro a ha b hb ab
  exact smaller_equal min (child_normal (l ▸ w.leftNormal) ha)
    (child_normal (r ▸ w.rightNormal) hb) ab
    (by rw [l]; exact Term.size_lt_of_mem ha)
    (by rw [r]; exact Term.size_lt_of_mem hb)

inductive Path (R : TRS σ ν) (x : Term σ ν) : List (Term σ ν) → Term σ ν → Prop where
  | nil : Path R x [] x
  | snoc {ts y z} (p : Path R x ts y) (h : convStep R y z) : Path R x (ts ++ [z]) z

def Root (R : TRS σ ν) (x y : Term σ ν) : Prop :=
  rootStep R x y ∨ rootStep R y x

def VisitsRoot (R : TRS σ ν) (x : Term σ ν) (ts : List (Term σ ν)) : Prop :=
  ∃ pre a b post, x :: ts = pre ++ a :: b :: post ∧ Root R a b

theorem path_iff : conv R x y ↔ ∃ ts, Path R x ts y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[],.nil⟩
    | tail _ st ih =>
      obtain ⟨ts,p⟩ := ih
      exact ⟨_,p.snoc st⟩
  · rintro ⟨ts,p⟩
    induction p with
    | nil => exact conv.refl _ _
    | snoc _ h ih => exact ih.trans (conv.single h)

theorem last_split {ts} (p : Path R x ts y) : ∃ pre, x :: ts = pre ++ [y] := by
  cases p with
  | nil => exact ⟨[],rfl⟩
  | snoc => exact ⟨_ :: _,rfl⟩

theorem alternatives (h : convStep R x y) : Root R x y ∨ Inside R x y := by
  rcases h with h|h
  · cases h with
    | root e => exact .inl (.inl e)
    | arg f a b e => exact .inr (.arg f a b (.inl e))
  · cases h with
    | root e => exact .inl (.inr e)
    | arg f a b e => exact .inr (.arg f a b (.inr e))

theorem split {ts} (p : Path R x ts y) :
    VisitsRoot R x ts ∨ Relation.ReflTransGen (Inside R) x y := by
  induction p with
  | nil => exact .inr .refl
  | @snoc ts y z p h ih =>
    rcases ih with ⟨pre,a,b,post,eq,r⟩|inside
    · left
      refine ⟨pre,a,b,post ++ [z],?_,r⟩
      rw [← List.cons_append,eq,List.append_assoc]
      rfl
    rcases alternatives h with r|under
    · obtain ⟨pre,eq⟩ := last_split p
      left
      refine ⟨pre,y,z,[],?_,r⟩
      rw [← List.cons_append,eq,List.append_assoc]
      rfl
    · exact .inr (.tail inside under)

theorem below_or_same (h : Relation.ReflTransGen (Inside R) x y) :
    x = y ∨ Below (conv R) x y := by
  induction h with
  | refl => exact .inl rfl
  | tail _ st ih =>
    right
    rcases ih with rfl|e
    · exact below_of_inside st
    · exact below_trans e (below_of_inside st)

theorem every_path {w : GlobalUNFailure R} (min : Least w) {ts}
    (p : Path R w.left ts w.right) : VisitsRoot R w.left ts := by
  rcases split p with h|h
  · exact h
  rcases below_or_same h with eq|e
  · exact (w.distinct eq).elim
  · exact (no_below min e).elim

theorem failure_iff :
    ¬ UNconv R ↔ ∃ w : GlobalUNFailure R, Least w ∧
      (∃ ts, Path R w.left ts w.right) ∧
      ∀ ts, Path R w.left ts w.right → VisitsRoot R w.left ts := by
  constructor
  · intro bad
    obtain ⟨w,min⟩ := choose_least bad
    exact ⟨w,min,path_iff.mp w.convertible,fun _ => every_path min⟩
  · rintro ⟨w,_⟩
    exact w.not_UNconv

end ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion

#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.cost
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.Least
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.choose_least
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.child_normal
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.smaller_equal
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.pointwise_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.no_below
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.Path
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.Root
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.VisitsRoot
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.path_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.last_split
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.alternatives
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.split
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.below_or_same
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.every_path
#print axioms ObservationBoundary.Meta.UniqueNormalization.MinimalRootConversion.failure_iff
