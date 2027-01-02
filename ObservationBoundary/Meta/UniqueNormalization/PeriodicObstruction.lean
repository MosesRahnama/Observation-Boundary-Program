import Mathlib.Data.Fintype.Pi
import ObservationBoundary.Meta.UniqueNormalization.NestedPreimage

set_option autoImplicit false

/-!
# An obstruction for each prescribed period on the image

The example depends on the period. A single three-element algebra
satisfies the entire family with a different unary operation.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.ThreeArgumentSeparation
open ObservationBoundary.Meta.UniqueNormalization.ForcedFixedPoint (z s f u)

def curve (t : T) : T := F (S t) (S Z) t
def times : Nat → T → T
  | 0,t => t
  | n+1,t => S (times n t)
def family (n : Nat) := S (F (curve X) X (times n (curve (S Z))))

variable {M : Type*} {n : Nat}

def Period (p : M → M) (n : Nat) := ∀ x, p^[n+1] (p x) = p x

theorem impossible {p : M → M} {o : M} {d : M → M → M → M}
    (per : Period p n) (diag : ∀ x, d x x x = o)
    (g : M → M) (defg : ∀ x, g x = d (p x) (p o) x)
    (law : ∀ y, g y = p (d (g y) y (p^[n] (g (p o))))) : p o = p (p o) := by
  let v := p^[n] (g (p o))
  have back (y : M) : p^[n+1] (g y) = g y := by
    rw [law y]
    exact per _
  have pv : p v = g (p o) := by
    unfold v
    rw [← Function.iterate_succ_apply' p n]
    exact back _
  have a : g (p o) = p (g v) := by
    have h := defg v
    rw [pv] at h
    exact (law (p o)).trans (congrArg p h.symm)
  have fixed : g v = v := by
    calc
      g v = p^[n+1] (g v) := (back v).symm
      _ = p^[n] (p (g v)) := Function.iterate_succ_apply _ _ _
      _ = v := congrArg (p^[n]) a.symm
  have e : g v = p (d (g v) v v) := law v
  rw [fixed,diag] at e
  rw [e] at fixed pv
  exact fixed.symm.trans pv.symm

theorem eval_times (I : SymbolInterp Nat M) (ρ : Nat → M) (n : Nat) (t : T) :
    I.eval ρ (times n t) = (s I)^[n] (I.eval ρ t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    rfl

theorem excludes {I : SymbolInterp Nat M} {ρ : Nat → M}
    (h : Separates I ρ Z (family n)) : ¬ Period (s I) n := by
  intro per
  have diag (x : M) : f I x x x = z I :=
    h.1 (left Z) (by simp [rules]) (fun _ => x)
  let g := fun x => f I (s I x) (u I) x
  have law (y) : g y = s I (f I (g y) y ((s I)^[n] (g (u I)))) := by
    have e := h.1 (right (family n)) (by simp [rules]) (fun _ => y)
    simp only [right,family,S,F,curve,SymbolInterp.eval,SymbolInterp.evalList,eval_times] at e
    exact e
  exact h.2 (impossible per diag g (fun _ => rfl) law)

theorem legal (n : Nat) : Legal (rules Z (family n)) := by
  have t (q : T) : Term.varOccurrences (times n q) = Term.varOccurrences q := by
    induction n with
    | zero => rfl
    | succ n ih => simp [times,S,Term.varOccurrences,ih]
  rw [← legal_iff]
  simp [legalB,rules,left,right,family,F,S,Z,X,GroundConstantReduction.atom,
    Term.varOccurrences,t,curve]

def tail (x : Fin 3) : Fin 3 := if x = 0 then 1 else 2
def table (x y w : Fin 3) : Fin 3 :=
  if x = tail w ∧ y = 1 then (if w = 1 then 2 else 1) else 0

def model : SymbolInterp Nat (Fin 3) where
  op
    | 2, [v] => tail v
    | 3, [x,y,w] => table x y w
    | _, _ => 0

theorem separates (n : Nat) : Separates model (fun _ => 0) Z (family n) := by
  have same : ∀ x, table x x x = 0 ∧ table (tail x) 1 x =
      tail (table (table (tail x) 1 x) x 2) := by decide
  constructor
  · intro r hr ρ
    simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact (same (ρ 0)).1
    · have e := (same (ρ 0)).2
      have last : model.eval ρ (times n (curve (S Z))) = 2 := by
        rw [eval_times]
        exact Function.iterate_fixed (f := tail) (x := 2) rfl n
      change table (tail (ρ 0)) 1 (ρ 0) =
        tail (table (table (tail (ρ 0)) 1 (ρ 0)) (ρ 0) (model.eval ρ (times n (curve (S Z)))))
      rw [last]
      exact e
  · exact (by decide : tail 0 ≠ tail (tail 0))

theorem result (n : Nat) : NonOmegaOverlapping (rules Z (family n)) ∧
    UNconv (rules Z (family n)) ∧ UNred (rules Z (family n)) :=
  ⟨no_omega _ _,by_model (separates n) (legal n)⟩

def four (x : Fin 4) : Fin 4 := if x = 0 then 1 else if x = 1 then 2 else if x = 2 then 0 else 3

theorem cycle_test : Period four 2 := by unfold Period; decide

def pick (a b c : Fin 3) (i : Fin 3) : Fin 3 :=
  if i = 0 then a else if i = 1 then b else c

theorem small_map :
    ∀ o a b c : Fin 3, let p := pick a b c
      ∀ v, p v ≠ p o → p (p v) ≠ p v → p o ≠ p (p o) → ∀ t, p^[6] (p t) = p t := by
  decide

theorem no_common (o : Fin 3) (p : Fin 3 → Fin 3) (h : NestedPreimage.AdmitsTwo o p)
    {I : SymbolInterp Nat (Fin 3)} {ρ : Nat → Fin 3} (ep : s I = p) :
    ¬ Separates I ρ Z (family 5) := by
  obtain ⟨neq,v,ne,moved⟩ := (NestedPreimage.image_iff o p).mp h
  have eq : pick (p 0) (p 1) (p 2) = p := by
    funext i
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl|rfl|rfl <;> rfl
  intro other
  apply excludes other
  rw [ep,← eq]
  apply small_map o _ _ _ v <;> rw [eq] <;> assumption

theorem finite_permutation [Finite M] {p : M → M} (hi : Function.Injective p) :
    ∃ n, Period p n := by
  classical
  letI := Fintype.ofFinite M
  have rep : ∃ i j : Nat, i < j ∧ p^[i] = p^[j] := by
    by_contra! distinct
    have inj : Function.Injective (fun i : Nat => p^[i]) := by
      intro i j e
      rcases lt_trichotomy i j with l|l|l
      · exact (distinct _ _ l e).elim
      · exact l
      · exact (distinct _ _ l e.symm).elim
    letI : Finite ℕ := Finite.of_injective _ inj
    exact not_finite ℕ
  obtain ⟨i,j,lt,eq⟩ := rep
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Nat.add_assoc] at eq
  refine ⟨n,fun x => (hi.iterate i) ?_⟩
  rw [← Function.iterate_add_apply,← eq]

end ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction

#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.curve
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.times
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.family
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.Period
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.impossible
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.eval_times
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.excludes
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.tail
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.table
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.model
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.separates
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.result
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.four
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.cycle_test
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.pick
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.small_map
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.no_common
#print axioms ObservationBoundary.Meta.UniqueNormalization.PeriodicObstruction.finite_permutation
