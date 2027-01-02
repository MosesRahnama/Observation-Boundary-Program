/-
Copyright (c) 2027 Moses Rahnama. All rights reserved.
Source-available. The repository license governs use.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.UniqueNormalization.Problem79Counterexample

set_option autoImplicit false

namespace ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open DistinguishingExtension GroundConstantReduction GroundWitnessCheck

/-!
# Two left sides over one binary symbol and one constant

Only the two displayed rule templates are rewritten. All larger
operations are abbreviations for terms over the given signature.
-/

def node (x y : T) : T := .app 2 [x,y]
def unitTree : T := node zero zero
def pair (x y : T) : T := node (node x zero) y
def op (s t u v w k : T) : T := node zero (pair s (pair t (pair u (pair v (pair w k)))))

def eqTest (s t : T) : T := op s t unitTree zero zero zero
def aux (m s t : T) : T := op zero unitTree m s t unitTree
def call (s t : T) : T := aux unitTree s t
def initial : T := aux zero zero zero

def body (u v w : T) : T :=
  op zero u (call zero (aux zero v w)) (eqTest v (call w v)) zero zero

def firstRule : Entry :=
  ⟨op (.var 0) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4), .var 1, rfl⟩

def secondRule : Entry :=
  ⟨op zero unitTree (.var 1) (.var 2) (.var 3) (.var 4),
    op zero (.var 4) (.var 2) (body (.var 1) (.var 2) (.var 3)) zero zero,rfl⟩

def rules : Rules := [firstRule, secondRule]

theorem legal : Legal rules := by
  apply legal_iff.mp
  simp [legalB,rules,firstRule,secondRule,op,body,call,aux,eqTest,zero,unitTree,pair,node,
    atom,Term.varOccurrences]

def arity (i : Nat) : Nat := if i = 2 then 2 else 0

theorem node_ranked {s t : T} (hs : Term.ArityCorrect arity s) (ht : Term.ArityCorrect arity t) :
    Term.ArityCorrect arity (node s t) := by
  simp [node,Term.arityCorrect_app_iff,arity,hs,ht]

theorem ranked : ∀ r ∈ rules, Term.ArityCorrect arity r.lhs ∧ Term.ArityCorrect arity r.rhs := by
  intro r m
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;>
    simp [firstRule,secondRule,body,call,aux,eqTest,op,zero,unitTree,pair,node,atom,
      Term.arityCorrect_app_iff,arity]

theorem children {s t u v : T} {E : Term Nat (Nat ⊕ Nat) → Term Nat (Nat ⊕ Nat) → Prop}
    (h : UnifClosure E) (e : E (leftCopy (node s t)) (rightCopy (node u v))) :
    E (leftCopy s) (rightCopy u) ∧ E (leftCopy t) (rightCopy v) := by
  change E (.app 2 [leftCopy s,leftCopy t]) (.app 2 [rightCopy u,rightCopy v]) at e
  obtain ⟨a,b⟩ := List.forall₂_cons.mp (h.decomp e).2
  exact ⟨a,(List.forall₂_cons.mp b).1⟩

theorem clash : ¬ OmegaUnifiable firstRule.lhs secondRule.lhs := by
  rintro ⟨E,h,e⟩
  let tail := pair (.var 1) (pair (.var 2) (pair (.var 3) (.var 4)))
  change E (leftCopy (node zero (pair (.var 0) (pair (.var 0) tail))))
    (rightCopy (node zero (pair zero (pair unitTree tail)))) at e
  have a := (children h e).2
  have b := children h (s := node (.var 0) zero) (u := node zero zero)
    (t := pair (.var 0) tail) (v := pair unitTree tail) a
  have eq₁ := (children h b.1).1
  have c := children h (s := node (.var 0) zero) (u := node unitTree zero)
    (t := tail) (v := tail) b.2
  have eq₂ := (children h c.1).1
  have bad := h.trans' (h.symm' eq₁) eq₂
  change E (.app 0 []) (.app 2 [rightCopy zero,rightCopy zero]) at bad
  have z := (h.decomp bad).1
  cases z

def Away (t : T) : Prop :=
  ∀ q, Subterm q t → q.isApp = true → ∀ u v, ¬ OmegaUnifiable q (node zero (node u v))

theorem away_var (i : Nat) : Away (.var i) := by
  intro q s ap
  rw [s.eq_of_var] at ap
  cases ap

theorem away_zero : Away zero := by
  intro q sub _ u v e
  rcases sub.eq_or_properSubterm with rfl|⟨_,_,_,eq,m,_⟩
  · have he := same_symbol (f := 0) (g := 2) (xs := []) (ys := [zero,node u v]) e
    cases he
  · cases eq; cases m

theorem away_node {x y : T} (ax : Away x) (ay : Away y)
    (h : ∀ u v, ¬ OmegaUnifiable (node x y) (node zero (node u v))) : Away (node x y) := by
  intro q sub ap u v e
  rcases sub.eq_or_properSubterm with rfl|⟨_,_,_,eq,m,b⟩
  · exact h u v e
  · cases eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ax _ b ap u v e
    · exact ay _ b ap u v e

theorem away_left {x : T} (ax : Away x) : Away (node x zero) := by
  apply away_node ax away_zero
  rintro u v ⟨E,c,e⟩
  have m : OmegaUnifiable zero (node u v) :=
    ⟨E,c,(children (s := x) (t := zero) (u := zero) (v := node u v) c e).2⟩
  have bad := same_symbol (f := 0) (g := 2) (xs := []) (ys := [u,v]) m
  cases bad

theorem away_pair {x y : T} (ax : Away x) (ay : Away y) : Away (pair x y) := by
  apply away_node (away_left ax) ay
  rintro u v ⟨E,c,e⟩
  have m : OmegaUnifiable (node x zero) zero :=
    ⟨E,c,(children (s := node x zero) (t := y) (u := zero) (v := node u v) c e).1⟩
  have bad := same_symbol (f := 2) (g := 0) (xs := [x,zero]) (ys := []) m
  cases bad

theorem shape_of_rule {r : Entry} (m : r ∈ rules) :
    ∃ x y, r.lhs = node zero (node x y) ∧ Away (node x y) := by
  have tail : Away (pair (.var 1) (pair (.var 2) (pair (.var 3) (.var 4)))) :=
    away_pair (away_var 1) (away_pair (away_var 2) (away_pair (away_var 3) (away_var 4)))
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · exact ⟨_,_,rfl,away_pair (away_var 0) (away_pair (away_var 0) tail)⟩
  · exact ⟨_,_,rfl,away_pair away_zero (away_pair (away_left away_zero) tail)⟩

theorem nonoverlap : NonOmegaOverlapping rules := by
  intro r hr s hs q sub ap eq
  rcases sub.eq_or_properSubterm with rfl|⟨_,_,_,he,m,su⟩
  · simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr hs
    rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact (clash eq).elim
    · exact (clash eq.symm).elim
    · exact ⟨rfl,rfl⟩
  · obtain ⟨x,y,l,ay⟩ := shape_of_rule hr
    obtain ⟨u,v,b,-⟩ := shape_of_rule hs
    rw [b] at eq
    rw [l] at he
    cases he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact (away_zero _ su ap u v eq).elim
    · exact (ay _ su ap u v eq).elim

theorem infinite_nonoverlap :
    ∀ r ∈ rules, ∀ s ∈ rules, ∀ q, Subterm q r.lhs → q.isApp = true →
      InfiniteOmegaUnifiable q s.lhs → r = s ∧ q = r.lhs :=
  fun r hr s hs q sub ap e =>
    nonoverlap r hr s hs q sub ap ((omegaUnifiable_iff_infinite ..).mpr e)

def assign (t u v w k : T) : Subst Nat Nat
  | 0 => t
  | 1 => u
  | 2 => v
  | 3 => w
  | _ => k

theorem left (t u v w k : T) : Step rules (op t t u v w k) u :=
  .root ⟨firstRule,by simp [rules],assign t u v w k,rfl,rfl⟩

theorem right (u v w k : T) :
    Step rules (op zero unitTree u v w k) (op zero k v (body u v w) zero zero) :=
  .root ⟨secondRule,by simp [rules],assign zero u v w k,rfl,rfl⟩

theorem take_second (u v w : T) : StepStar rules (op zero unitTree u v w zero) v :=
  StepStar.head (right u v w zero)
    (StepStar.single (left zero v (body u v w) zero zero))

theorem expand_aux (m v w : T) : StepStar rules (aux m v w) (body m v w) :=
  StepStar.head (right m v w unitTree) (take_second v (body m v w) zero)

theorem diag (t : T) : StepStar rules (eqTest t t) unitTree :=
  StepStar.single (left t unitTree zero zero zero)

theorem off : StepStar rules (eqTest zero unitTree) zero :=
  take_second unitTree zero zero

theorem expand_initial : StepStar rules initial (call zero initial) :=
  StepStar.tail (expand_aux zero zero zero)
    (left zero (call zero initial) (eqTest zero (call zero zero)) zero zero)

theorem expand_call (s t : T) : StepStar rules (call s t) (eqTest s (call t s)) :=
  StepStar.trans (expand_aux unitTree s t)
    (take_second (call zero (aux zero s t)) (eqTest s (call t s)) zero)

theorem node_first {s t : T} (u : T) (h : StepStar rules s t) :
    StepStar rules (node s u) (node t u) :=
  StepStar.arg_congr rules 2 [] [u] h

theorem node_second {s t : T} (u : T) (h : StepStar rules s t) :
    StepStar rules (node u s) (node u t) :=
  StepStar.arg_congr rules 2 [u] [] h

theorem pair_first {s t : T} (u : T) (h : StepStar rules s t) :
    StepStar rules (pair s u) (pair t u) :=
  node_first u (node_first zero h)

theorem pair_second {s t : T} (u : T) (h : StepStar rules s t) :
    StepStar rules (pair u s) (pair u t) :=
  node_second (node u zero) h

theorem slot₁ {x y : T} (t u v w k : T) (h : StepStar rules x y) :
    StepStar rules (op x t u v w k) (op y t u v w k) :=
  node_second zero (pair_first (pair t (pair u (pair v (pair w k)))) h)

theorem slot₂ {x y : T} (s u v w k : T) (h : StepStar rules x y) :
    StepStar rules (op s x u v w k) (op s y u v w k) :=
  node_second zero (pair_second s (pair_first (pair u (pair v (pair w k))) h))

theorem slot₄ {x y : T} (s t u w k : T) (h : StepStar rules x y) :
    StepStar rules (op s t u x w k) (op s t u y w k) :=
  node_second zero (pair_second s (pair_second t (pair_second u (pair_first (pair w k) h))))

theorem slot₅ {x y : T} (s t u v k : T) (h : StepStar rules x y) :
    StepStar rules (op s t u v x k) (op s t u v y k) :=
  node_second zero (pair_second s (pair_second t (pair_second u (pair_second v (pair_first k h)))))

theorem to_one : StepStar rules (call initial zero) unitTree :=
  StepStar.trans (expand_call initial zero)
    (StepStar.trans (slot₁ (call zero initial) unitTree zero zero zero expand_initial) (diag (call zero initial)))

theorem to_zero : StepStar rules (call zero initial) zero :=
  StepStar.trans (expand_call zero initial)
    (StepStar.trans (slot₂ zero unitTree zero zero zero to_one) off)

theorem initial_zero : StepStar rules initial zero := StepStar.trans expand_initial to_zero

def switch : T := call initial initial

theorem fork : StepStar rules switch zero ∧ StepStar rules switch unitTree :=
  ⟨StepStar.trans (slot₄ zero unitTree unitTree initial unitTree initial_zero) to_zero,
   StepStar.trans (slot₅ zero unitTree unitTree initial unitTree initial_zero) to_one⟩

theorem normal_zero : NormalForm rules zero := (inert_iff 0).mp (by decide)
theorem normal_one : NormalForm rules unitTree := by
  intro t h
  rcases Step.app_inv h with ⟨r,m,σ,eq,-⟩ | ⟨pre,post,x,y,eq,-,st⟩
  · obtain ⟨u,v,l,-⟩ := shape_of_rule m
    rw [l] at eq
    change node zero zero = node zero (node (Subst.apply σ u) (Subst.apply σ v)) at eq
    cases eq
  · have hm : x ∈ [zero,zero] := by rw [eq]; simp
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hm
    subst x
    exact normal_zero y st

theorem distinct : zero ≠ unitTree := by intro e; cases e

def chooser (s t : T) := op zero switch s t zero zero

theorem arbitrary_pair (s t : T) :
    StepStar rules (chooser s t) s ∧ StepStar rules (chooser s t) t :=
  ⟨StepStar.tail (slot₂ zero s t zero zero fork.1)
     (left zero s t zero zero),
   StepStar.trans (slot₂ zero s t zero zero fork.2)
     (take_second s t zero)⟩

theorem all_convert (s t : T) : conv rules s t :=
  (conv.of_stepStar (arbitrary_pair s t).1).symm.trans (conv.of_stepStar (arbitrary_pair s t).2)

theorem inconsistent : ¬ Consistent rules :=
  fun h => Nat.zero_ne_one (h 0 1 (all_convert _ _))

theorem failure : NonOmegaOverlapping rules ∧ Legal rules ∧ ¬ UNconv rules ∧ ¬ UNred rules := by
  have fail : ¬ UNred rules := fun h => distinct (h _ _ _ normal_zero normal_one fork.1 fork.2)
  exact ⟨nonoverlap,legal,fun u => fail (UNred_of_UNconv u),fail⟩

end ObservationBoundary.Meta.UniqueNormalization.Problem79.BinarySignature
