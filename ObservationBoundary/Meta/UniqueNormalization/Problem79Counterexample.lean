/-
Copyright (c) 2027 Moses Rahnama. All rights reserved.
Source-available. The repository license governs use.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck

set_option autoImplicit false

namespace ObservationBoundary.Meta.UniqueNormalization.Problem79

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open DistinguishingExtension GroundConstantReduction GroundWitnessCheck


/-!
# A finite counterexample to unique normal forms for non-omega-overlapping systems

Symbols 0, 1 and 4 are nullary. Symbols 2 and 3 are binary. The two
arguments of the first rule are literally the same variable. All steps
below are ordinary contextual steps of the original first-order system.
-/

abbrev Entry := Rule Nat Nat

def zero : T := atom 0
def one : T := atom 1
def seed : T := atom 4
def test (s t : T) : T := .app 2 [s,t]
def swap (s t : T) : T := .app 3 [s,t]

def diagRule : Entry := ⟨test (.var 0) (.var 0), one, rfl⟩
def offRule : Entry := ⟨test zero one, zero, rfl⟩
def swapRule : Entry :=
  ⟨swap (.var 0) (.var 1), test (.var 0) (swap (.var 1) (.var 0)), rfl⟩
def seedRule : Entry := ⟨seed, swap zero seed, rfl⟩
def system : Rules := [diagRule, offRule, swapRule, seedRule]

/-- Agreement of the first two children with the same variable forces
the constants at those positions to agree, even on infinite trees. -/
theorem diagonal_clash {f x : Nat} {xs ys : List T} :
    ¬ OmegaUnifiable (.app f (.var x :: .var x :: xs)) (.app f (zero :: one :: ys)) := by
  rintro ⟨E,h,e⟩
  change E (.app f (.var (.inl x) :: .var (.inl x) :: Term.mapVarList Sum.inl xs))
    (.app f (.app 0 [] :: .app 1 [] :: Term.mapVarList Sum.inr ys)) at e
  obtain ⟨left,rest⟩ := List.forall₂_cons.mp (h.decomp e).2
  have right := (List.forall₂_cons.mp rest).1
  have impossible := (h.decomp (h.trans' (h.symm' left) right)).1
  exact Nat.zero_ne_one impossible

theorem same_symbol {f g : Nat} {xs ys : List T}
    (e : OmegaUnifiable (.app f xs) (.app g ys)) : f = g := by
  obtain ⟨E,c,h⟩ := e
  change E (.app f (Term.mapVarList Sum.inl xs)) (.app g (Term.mapVarList Sum.inr ys)) at h
  exact (c.decomp h).1

theorem no_constant_root {i : Nat} (hi : i = 0 ∨ i = 1) {r : Entry} (m : r ∈ system) :
    ¬ OmegaUnifiable (atom i) r.lhs := by
  intro e
  obtain ⟨f,xs,eq⟩ := Rule.lhs_app r
  rw [eq] at e
  have h : i = f := same_symbol e
  subst f
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> rcases hi with rfl|rfl <;> cases eq

theorem proper_constant {q : T} {r : Entry} (m : r ∈ system)
    (h : ProperSubterm q r.lhs) (ap : q.isApp = true) :
    q = zero ∨ q = one := by
  obtain ⟨f,ts,u,e,mem,sub⟩ := h
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;>
    simp only [diagRule,offRule,swapRule,seedRule,test,swap,seed,atom,Term.app.injEq] at e <;>
    obtain ⟨rfl,rfl⟩ := e <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  · rcases mem with rfl|rfl <;> rw [sub.eq_of_var] at ap <;> cases ap
  · rcases mem with rfl|rfl
    · rcases sub.eq_or_properSubterm with eq|⟨_,_,_,he,m,_⟩
      · exact .inl eq
      · cases he; cases m
    · rcases sub.eq_or_properSubterm with eq|⟨_,_,_,he,m,_⟩
      · exact .inr eq
      · cases he; cases m
  · rcases mem with rfl|rfl <;> rw [sub.eq_of_var] at ap <;> cases ap

theorem root_unique {r s : Entry} (hr : r ∈ system) (hs : s ∈ system)
    (e : OmegaUnifiable r.lhs s.lhs) : r = s := by
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at hr hs
  rcases hr with rfl|rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl|rfl <;> try rfl
  all_goals
    simp only [diagRule,offRule,swapRule,seedRule,test,swap,seed,atom] at e
    first
    | exact (diagonal_clash e).elim
    | exact (diagonal_clash e.symm).elim
    | have eq := same_symbol e; cases eq

theorem nonoverlap : NonOmegaOverlapping system := by
  intro r hr s hs q sub ap e
  rcases sub.eq_or_properSubterm with rfl|strict
  · exact ⟨root_unique hr hs e,rfl⟩
  · rcases proper_constant hr strict ap with rfl|rfl
    · exact (no_constant_root (i := 0) (.inl rfl) hs e).elim
    · exact (no_constant_root (i := 1) (.inr rfl) hs e).elim

theorem infinite_nonoverlap :
    ∀ r ∈ system, ∀ s ∈ system, ∀ q, Subterm q r.lhs → q.isApp = true →
      InfiniteOmegaUnifiable q s.lhs → r = s ∧ q = r.lhs :=
  fun r hr s hs q sub ap e =>
    nonoverlap r hr s hs q sub ap ((omegaUnifiable_iff_infinite ..).mpr e)

theorem legal : Legal system := by
  apply legal_iff.mp
  simp [legalB,system,diagRule,offRule,swapRule,seedRule,zero,one,seed,atom,test,swap,
    Term.varOccurrences]
theorem normal_zero : NormalForm system zero := (inert_iff 0).mp (by decide)
theorem normal_one : NormalForm system one := (inert_iff 1).mp (by decide)
theorem distinct : zero ≠ one := by decide

def arity (i : Nat) : Nat := if i = 2 ∨ i = 3 then 2 else 0

theorem ranked : ∀ r ∈ system, Term.ArityCorrect arity r.lhs ∧ Term.ArityCorrect arity r.rhs := by
  intro r m
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;>
    simp [diagRule,offRule,swapRule,seedRule,zero,one,seed,atom,test,swap,
      Term.arityCorrect_app_iff,arity]

def bind (s t : T) : Subst Nat Nat := fun i => if i = 0 then s else t

theorem diagonal (t : T) : Step system (test t t) one :=
  .root ⟨diagRule,by simp [system],bind t t,rfl,rfl⟩

theorem off_diagonal : Step system (test zero one) zero :=
  .root ⟨offRule,by simp [system],Term.var,rfl,rfl⟩

theorem exchange (s t : T) : Step system (swap s t) (test s (swap t s)) :=
  .root ⟨swapRule,by simp [system],bind s t,rfl,rfl⟩

theorem unfold_seed : Step system seed (swap zero seed) :=
  .root ⟨seedRule,by simp [system],Term.var,rfl,rfl⟩

theorem to_one : StepStar system (swap seed zero) one :=
  StepStar.head (exchange seed zero)
    (StepStar.head (Step.arg 2 [] [swap zero seed] unfold_seed)
      (StepStar.single (diagonal (swap zero seed))))

theorem to_zero : StepStar system (swap zero seed) zero :=
  StepStar.head (exchange zero seed)
    (StepStar.tail (StepStar.arg_congr system 2 [zero] [] to_one) off_diagonal)

theorem seed_zero : StepStar system seed zero := StepStar.head unfold_seed to_zero

theorem fork :
    StepStar system (swap seed seed) zero ∧ StepStar system (swap seed seed) one :=
  ⟨StepStar.trans (StepStar.arg_congr system 3 [] [seed] seed_zero) to_zero,
   StepStar.trans (StepStar.arg_congr system 3 [seed] [] seed_zero) to_one⟩

theorem endpoints : conv system zero one :=
  (conv.of_stepStar fork.1).symm.trans (conv.of_stepStar fork.2)

theorem not_unred : ¬ UNred system :=
  fun h => distinct (h _ _ _ normal_zero normal_one fork.1 fork.2)

theorem not_unconv : ¬ UNconv system :=
  fun h => distinct (h _ _ normal_zero normal_one endpoints)

theorem failure : NonOmegaOverlapping system ∧ Legal system ∧ ¬ UNconv system ∧ ¬ UNred system :=
  ⟨nonoverlap,legal,not_unconv,not_unred⟩

theorem problem79 : ¬ AllUnique Nat Nat := fun h => not_unconv (h system nonoverlap legal)

end ObservationBoundary.Meta.UniqueNormalization.Problem79
