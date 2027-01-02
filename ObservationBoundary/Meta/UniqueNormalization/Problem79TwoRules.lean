/-
Copyright (c) 2027 Moses Rahnama. All rights reserved.
Source-available. The repository license governs use.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.UniqueNormalization.Problem79Counterexample

set_option autoImplicit false

namespace ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open DistinguishingExtension GroundConstantReduction GroundWitnessCheck


/-!
# Two rules for arbitrary choice

The signature consists of two constants and a symbol of arity six.
Only the two elements of the list are rules. Every other operation
abbreviates a finite term. The last argument selects one of two actions.
-/

def op (s t u v w k : T) : T := .app 2 [s,t,u,v,w,k]

def eqTest (s t : T) : T := op s t one zero zero zero
def aux (m s t : T) : T := op zero one m s t one
def call (s t : T) : T := aux one s t
def initial : T := aux zero zero zero

def body (u v w : T) : T :=
  op zero u (call zero (aux zero v w)) (eqTest v (call w v)) zero zero

def firstRule : Entry :=
  ⟨op (.var 0) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4), .var 1, rfl⟩

def secondRule : Entry :=
  ⟨op zero one (.var 1) (.var 2) (.var 3) (.var 4),
    op zero (.var 4) (.var 2) (body (.var 1) (.var 2) (.var 3)) zero zero,rfl⟩

def rules : Rules := [firstRule, secondRule]

theorem legal : Legal rules := by
  apply legal_iff.mp
  simp [legalB,rules,firstRule,secondRule,op,body,call,aux,eqTest,zero,one,atom,
    Term.varOccurrences]

def arity (i : Nat) : Nat := if i = 2 then 6 else 0

theorem ranked : ∀ r ∈ rules, Term.ArityCorrect arity r.lhs ∧ Term.ArityCorrect arity r.rhs := by
  intro r m
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;>
    simp [firstRule,secondRule,body,call,aux,eqTest,op,zero,one,atom,
      Term.arityCorrect_app_iff,arity]

theorem nonoverlap : NonOmegaOverlapping rules := by
  intro r hr s hs q sub ap eq
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr hs
  rcases sub.eq_or_properSubterm with rfl|⟨f,ts,u,he,m,su⟩
  · rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
    · exact ⟨rfl,rfl⟩
    · exact (diagonal_clash (f := 2) (x := 0) (xs := [.var 1,.var 2,.var 3,.var 4])
        (ys := [.var 1,.var 2,.var 3,.var 4]) eq).elim
    · exact (diagonal_clash (f := 2) (x := 0) (xs := [.var 1,.var 2,.var 3,.var 4])
        (ys := [.var 1,.var 2,.var 3,.var 4]) eq.symm).elim
    · exact ⟨rfl,rfl⟩
  · have no : q ≠ zero ∧ q ≠ one := by
      constructor <;> intro e <;> subst q <;> rcases hs with rfl|rfl <;>
        simp only [firstRule,secondRule,op,zero,one,atom] at eq <;>
        have contra := same_symbol eq <;> cases contra
    rcases hr with rfl|rfl <;> simp only [firstRule,secondRule,op,Term.app.injEq] at he <;>
      obtain ⟨rfl,rfl⟩ := he <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    · rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [su.eq_of_var] at ap <;> cases ap
    · rcases m with rfl|rfl|rfl|rfl|rfl|rfl
      · rcases su.eq_or_properSubterm with e|⟨_,_,_,h,hu,_⟩
        · exact (no.1 e).elim
        · cases h; cases hu
      · rcases su.eq_or_properSubterm with e|⟨_,_,_,h,hu,_⟩
        · exact (no.2 e).elim
        · cases h; cases hu
      all_goals rw [su.eq_of_var] at ap; cases ap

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
    Step rules (op zero one u v w k) (op zero k v (body u v w) zero zero) :=
  .root ⟨secondRule,by simp [rules],assign zero u v w k,rfl,rfl⟩

theorem take_second (u v w : T) : StepStar rules (op zero one u v w zero) v :=
  StepStar.head (right u v w zero)
    (StepStar.single (left zero v (body u v w) zero zero))

theorem expand_aux (m v w : T) : StepStar rules (aux m v w) (body m v w) :=
  StepStar.head (right m v w one) (take_second v (body m v w) zero)

theorem diag (t : T) : StepStar rules (eqTest t t) one :=
  StepStar.single (left t one zero zero zero)

theorem off : StepStar rules (eqTest zero one) zero :=
  take_second one zero zero

theorem expand_initial : StepStar rules initial (call zero initial) :=
  StepStar.tail (expand_aux zero zero zero)
    (left zero (call zero initial) (eqTest zero (call zero zero)) zero zero)

theorem expand_call (s t : T) : StepStar rules (call s t) (eqTest s (call t s)) :=
  StepStar.trans (expand_aux one s t)
    (take_second (call zero (aux zero s t)) (eqTest s (call t s)) zero)

theorem to_one : StepStar rules (call initial zero) one :=
  StepStar.trans (expand_call initial zero)
    (StepStar.trans (StepStar.arg_congr rules 2 [] [call zero initial,one,zero,zero,zero]
      expand_initial) (diag (call zero initial)))

theorem to_zero : StepStar rules (call zero initial) zero :=
  StepStar.trans (expand_call zero initial)
    (StepStar.trans (StepStar.arg_congr rules 2 [zero] [one,zero,zero,zero] to_one) off)

theorem initial_zero : StepStar rules initial zero := StepStar.trans expand_initial to_zero

def switch : T := call initial initial

theorem fork : StepStar rules switch zero ∧ StepStar rules switch one :=
  ⟨StepStar.trans (StepStar.arg_congr rules 2 [zero,one,one] [initial,one] initial_zero) to_zero,
   StepStar.trans (StepStar.arg_congr rules 2 [zero,one,one,initial] [one] initial_zero) to_one⟩

theorem normal_zero : NormalForm rules zero := (inert_iff 0).mp (by decide)
theorem normal_one : NormalForm rules one := (inert_iff 1).mp (by decide)

def chooser (s t : T) := op zero switch s t zero zero

theorem arbitrary_pair (s t : T) :
    StepStar rules (chooser s t) s ∧ StepStar rules (chooser s t) t :=
  ⟨StepStar.tail (StepStar.arg_congr rules 2 [zero] [s,t,zero,zero] fork.1)
     (left zero s t zero zero),
   StepStar.trans (StepStar.arg_congr rules 2 [zero] [s,t,zero,zero] fork.2)
     (take_second s t zero)⟩

theorem all_convert (s t : T) : conv rules s t :=
  (conv.of_stepStar (arbitrary_pair s t).1).symm.trans (conv.of_stepStar (arbitrary_pair s t).2)

theorem inconsistent : ¬ Consistent rules :=
  fun h => Nat.zero_ne_one (h 0 1 (all_convert _ _))

theorem failure : NonOmegaOverlapping rules ∧ Legal rules ∧ ¬ UNconv rules ∧ ¬ UNred rules := by
  have fail : ¬ UNred rules := fun h => distinct (h _ _ _ normal_zero normal_one fork.1 fork.2)
  exact ⟨nonoverlap,legal,fun u => fail (UNred_of_UNconv u),fail⟩

end ObservationBoundary.Meta.UniqueNormalization.Problem79.BinaryChoice
