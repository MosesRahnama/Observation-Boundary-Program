import Std

/-!
# A first-order system with decreasing redexes and a cycle

Terms include all variables and all applications of the three symbols.
The two rules are b to a and F(a,b,x) to F(x,x,x).
The positions of a contractum are traced back through the substitution.
-/

set_option autoImplicit false

namespace DecreasingRedexes

inductive Term where
  | var : Nat → Term
  | a
  | b
  | f : Term → Term → Term → Term
  deriving DecidableEq, Repr

open Term

inductive Pos where
  | root
  | one : Pos → Pos
  | two : Pos → Pos
  | three : Pos → Pos
  deriving DecidableEq, Repr

open Pos

def grade : Term → Option Nat
  | b => some 1
  | f x y _ => if x = a ∧ y = b then some 0 else none
  | _ => none

def atPos : Term → Pos → Option Nat
  | u, root => grade u
  | f x _ _, one p => atPos x p
  | f _ y _, two p => atPos y p
  | f _ _ z, three p => atPos z p
  | _, _ => none

inductive Rule where
  | change
  | copy : Term → Rule

open Rule

def src : Rule → Term
  | change => b
  | copy x => f a b x

def dst : Rule → Term
  | change => a
  | copy x => f x x x

def degree : Rule → Nat
  | change => 1
  | copy _ => 0

theorem grade_src (r : Rule) : grade (src r) = some (degree r) := by
  cases r <;> simp [grade, src, degree]

theorem grade_iff (u : Term) (d : Nat) :
    grade u = some d ↔ ∃ r, u = src r ∧ d = degree r := by
  constructor
  · intro h
    cases u with
    | var _ | a => cases h
    | b => exact ⟨change, rfl, (Option.some.inj h).symm⟩
    | f x y z =>
      simp only [grade] at h
      split at h
      · rename_i he
        obtain ⟨rfl,rfl⟩ := he
        exact ⟨copy z, rfl, (Option.some.inj h).symm⟩
      · cases h
  · rintro ⟨r,rfl,rfl⟩
    exact grade_src r

inductive Ctx where
  | hole
  | left : Ctx → Term → Term → Ctx
  | mid : Term → Ctx → Term → Ctx
  | right : Term → Term → Ctx → Ctx

open Ctx

def fill : Ctx → Term → Term
  | hole, u => u
  | left c y z, u => f (fill c u) y z
  | mid x c z, u => f x (fill c u) z
  | right x y c, u => f x y (fill c u)

def place : Ctx → Pos
  | hole => root
  | left c _ _ => one (place c)
  | mid _ c _ => two (place c)
  | right _ _ c => three (place c)

def Step (s t : Term) : Prop := ∃ c r, s = fill c (src r) ∧ t = fill c (dst r)

theorem contracted (c : Ctx) (r : Rule) :
    atPos (fill c (src r)) (place c) = some (degree r) := by
  induction c <;> simp_all [fill, place, atPos, grade_src]

theorem atPos_iff (u : Term) (p : Pos) (d : Nat) :
    atPos u p = some d ↔ ∃ c r, u = fill c (src r) ∧ p = place c ∧ d = degree r := by
  constructor
  · induction p generalizing u with
    | root =>
      intro h
      rw [atPos] at h
      obtain ⟨r,hr,hd⟩ := (grade_iff u d).mp h
      exact ⟨hole,r,hr,rfl,hd⟩
    | one p ih =>
      intro h
      cases u with
      | f x y z =>
        obtain ⟨c,r,rfl,rfl,rfl⟩ := ih x h
        exact ⟨left c y z,r,rfl,rfl,rfl⟩
      | _ => cases h
    | two p ih =>
      intro h
      cases u with
      | f x y z =>
        obtain ⟨c,r,rfl,rfl,rfl⟩ := ih y h
        exact ⟨mid x c z,r,rfl,rfl,rfl⟩
      | _ => cases h
    | three p ih =>
      intro h
      cases u with
      | f x y z =>
        obtain ⟨c,r,rfl,rfl,rfl⟩ := ih z h
        exact ⟨right x y c,r,rfl,rfl,rfl⟩
      | _ => cases h
  · rintro ⟨c,r,rfl,rfl,rfl⟩
    exact contracted c r

/-- At the hole the contractum has no redex at its root. Below that root
all three children of the copy rule come from the third child of its source.
Other positions keep their addresses, including surviving ancestors. -/
def origin : Ctx → Pos → Pos
  | hole, one p | hole, two p | hole, three p => three p
  | left c _ _, one p => one (origin c p)
  | mid _ c _, two p => two (origin c p)
  | right _ _ c, three p => three (origin c p)
  | _, p => p

def Residual (c : Ctx) (r : Rule) (p q : Pos) : Prop :=
  origin c q = p ∧ (atPos (fill c (src r)) p).isSome ∧
    (atPos (fill c (dst r)) q).isSome

def Created (c : Ctx) (r : Rule) (q : Pos) : Prop :=
  (atPos (fill c (dst r)) q).isSome ∧ ¬ ∃ p, Residual c r p q

def Good (k : Nat) (before after : Option Nat) : Prop :=
  ∀ d, after = some d → before = some d ∨ (before = none ∧ d < k)

theorem same (k : Nat) (v : Option Nat) : Good k v v :=
  fun _ h => .inl h

theorem empty (k : Nat) (v : Option Nat) : Good k v none := by
  intro d h
  cases h

theorem root_change (x y z u v w : Term) :
    Good 1 (grade (f x y z)) (grade (f u v w)) := by
  simp only [grade]
  split <;> split
  · exact same _ _
  · exact empty _ _
  · rintro d h
    simp at h
    exact .inr ⟨rfl, by omega⟩
  · exact empty _ _

theorem copy_ne_a (c : Ctx) (u : Term) : fill c (dst (copy u)) ≠ a := by
  cases c <;> simp [fill, dst]

theorem copy_ne_b (c : Ctx) (u : Term) : fill c (dst (copy u)) ≠ b := by
  cases c <;> simp [fill, dst]

theorem no_root (r : Rule) : grade (dst r) = none := by
  cases r with
  | change => rfl
  | copy x =>
    simp only [dst, grade]
    exact if_neg (by rintro ⟨rfl,h⟩; cases h)

theorem transport (c : Ctx) (r : Rule) (q : Pos) :
    Good (degree r) (atPos (fill c (src r)) (origin c q)) (atPos (fill c (dst r)) q) := by
  induction c generalizing q with
  | hole =>
    cases q with
    | root => simp only [fill, atPos, no_root]; exact empty _ _
    | one p | two p | three p =>
      cases r with
      | change => exact empty _ _
      | copy _ => exact same _ _
  | left c y z ih =>
    cases q with
    | root =>
      cases r with
      | change => exact root_change _ _ _ _ _ _
      | copy u =>
        have h : grade (f (fill c (dst (copy u))) y z) = none := by
          simp [grade, copy_ne_a]
        simp only [fill, atPos, h]
        exact empty _ _
    | one p => exact ih p
    | two p | three p => exact same _ _
  | mid x c z ih =>
    cases q with
    | root =>
      cases r with
      | change => exact root_change _ _ _ _ _ _
      | copy u =>
        have h : grade (f x (fill c (dst (copy u))) z) = none := by
          simp [grade, copy_ne_b]
        simp only [fill, atPos, h]
        exact empty _ _
    | two p => exact ih p
    | one p | three p => exact same _ _
  | right x y c ih =>
    cases q with
    | root =>
      simp only [fill, atPos, grade, origin]
      exact same _ _
    | three p => exact ih p
    | one p | two p => exact same _ _

theorem residual_grade (c : Ctx) (r : Rule) (p q : Pos) (d e : Nat)
    (h : Residual c r p q) (h₀ : atPos (fill c (src r)) p = some d)
    (h₁ : atPos (fill c (dst r)) q = some e) : d = e := by
  rcases transport c r q e h₁ with he | ⟨he,_⟩
  · rw [h.1,h₀] at he
    exact Option.some.inj he
  · rw [h.1,h₀] at he
    cases he

theorem created_lt (c : Ctx) (r : Rule) (q : Pos) (e : Nat)
    (h : Created c r q) (h₁ : atPos (fill c (dst r)) q = some e) : e < degree r := by
  rcases transport c r q e h₁ with he | ⟨_,hlt⟩
  · exact (h.2 ⟨origin c q,rfl,by simp [he],h.1⟩).elim
  · exact hlt

def chain : Nat → Term
  | 0 => f a b b
  | n+1 => if chain n = f a b b then f b b b else f a b b

theorem infinite_run (n : Nat) : Step (chain n) (chain (n+1)) := by
  have cases_n : chain n = f a b b ∨ chain n = f b b b := by
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      rw [chain]
      split
      · exact .inr rfl
      · exact .inl rfl
  change Step (chain n) (if chain n = f a b b then f b b b else f a b b)
  rcases cases_n with h | h
  · rw [h, if_pos rfl]
    exact ⟨hole,copy b,rfl,rfl⟩
  · rw [h, if_neg (by simp)]
    exact ⟨left hole b b,change,rfl,rfl⟩

def DR : Prop :=
  (∀ c r p q d e, Residual c r p q → atPos (fill c (src r)) p = some d →
    atPos (fill c (dst r)) q = some e → e ≤ d) ∧
  (∀ c r q e, Created c r q → atPos (fill c (dst r)) q = some e → e < degree r)

theorem answer : DR ∧ ∃ t : Nat → Term, ∀ n, Step (t n) (t (n+1)) :=
  ⟨⟨fun c r p q d e h h₀ h₁ => Nat.le_of_eq (residual_grade c r p q d e h h₀ h₁).symm,
    created_lt⟩,chain,infinite_run⟩

end DecreasingRedexes
