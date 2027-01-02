/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelSolutions
import ObservationBoundary.Meta.MatrixTermination.LevelModels
import ObservationBoundary.Meta.MatrixTermination.StringRewritingReduction

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The matrix termination hierarchy for string rewriting

Gebhardt and Waldmann (Acta Cybernetica 19, 2009) write `M(W, d)` for the pairs `(X, Y)` of finite string rewriting systems
with an automaton with `d` states and weights in `W` that is weakly compatible with `X` and strictly compatible with the
rules of `X` outside `Y`. A proof with `s` steps is a chain of `s` such pairs. A system `X` stands for the pair `(X, ∅)`. Their
two open questions ask for the inhabited levels and for the decidable levels.

The weights here are the elements of an archimedean ordered semiring in which each element is at least zero. For the system
`sys D p` of an equation, a proof with `D + 2` states and any number of steps exists if and only if the equation has a
solution in the weights (`steps_iff`), and one step is then enough. A proof with `D + 3` states and natural weights always
exists (`step_universal`).

So for each `d` from two on and each number of steps from one on, the solvability of polynomial equations in the weights is
many-one reducible to the level, for systems (`solvable_reduces_systems`) and for pairs (`solvable_reduces`). If no algorithm
decides the solvability of these equations, no algorithm separates the systems in `M(R, d)` from the systems in
`M(ℕ, d + 1)` without any proof with `d` states (`not_separable`), also for a fixed alphabet and a fixed number of rules
(`not_separable_fixed`). An algorithm is a partial recursive function here, and its values outside the given systems are of
no importance. The module `LevelTower` treats the number of proof steps, the module `LevelEquations` proves the reduction in
the other direction, and the module `LevelFamilies` proves the undecidability of the equations.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

/-! ## The classes -/

section Classes

variable (R : Type*) [CommSemiring R] [LinearOrder R]

/-- The class `M(R, d)`: an automaton with `d` states is weakly compatible with `X` and strictly compatible with the rules
of `X` outside `Y`. -/
def Step (d : ℕ) (X Y : List (List ℕ × List ℕ)) : Prop :=
  Y ⊆ X ∧ ∃ (A : ℕ → Matrix (Fin d) (Fin d) R) (i f : Fin d), (∀ a, 1 ≤ A a i i) ∧ (∀ a, 1 ≤ A a f f) ∧
    (∀ ρ ∈ X, EntryLe (matW A ρ.2) (matW A ρ.1)) ∧ ∀ ρ ∈ X, ρ ∉ Y → matW A ρ.2 i f < matW A ρ.1 i f

/-- The class `M(R, d) ^ s` of proofs with `s` steps. -/
def Steps (d : ℕ) : ℕ → List (List ℕ × List ℕ) → List (List ℕ × List ℕ) → Prop
  | 0, X, Y => X ⊆ Y ∧ Y ⊆ X
  | s + 1, X, Y => ∃ Z, Step R d X Z ∧ Steps d s Z Y

variable {R}

theorem Steps.sub {d : ℕ} : ∀ {s : ℕ} {X Y : List (List ℕ × List ℕ)}, Steps R d s X Y → Y ⊆ X
  | 0, _, _, h => h.2
  | _ + 1, _, _, ⟨_, h1, h2⟩ => List.Subset.trans h2.sub h1.1

variable [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- The trivial step. -/
theorem Step.refl {d : ℕ} (hd : 1 ≤ d) (X : List (List ℕ × List ℕ)) : Step R d X X := by
  refine ⟨List.Subset.refl X, fun _ => 1, ⟨0, hd⟩, ⟨0, hd⟩, fun _ => ?_, fun _ => ?_, fun ρ _ => ?_,
    fun ρ h1 h2 => absurd h1 h2⟩
  · exact (Matrix.one_apply_eq _).ge
  · exact (Matrix.one_apply_eq _).ge
  · have h : ∀ w : List ℕ, matW (fun _ => (1 : Matrix (Fin d) (Fin d) R)) w = 1 := by
      intro w
      induction w with
      | nil => exact matW_nil _
      | cons a w ih => rw [matW_cons, ih, mul_one]
    rw [h, h]
    exact EntryLe.refl 1

theorem Steps.refl {d : ℕ} (hd : 1 ≤ d) (X : List (List ℕ × List ℕ)) : ∀ s, Steps R d s X X
  | 0 => ⟨List.Subset.refl X, List.Subset.refl X⟩
  | s + 1 => ⟨X, Step.refl hd X, Steps.refl hd X s⟩

/-- A proof with one step is a proof with `s` steps for each `s` from one on. -/
theorem Step.steps {d s : ℕ} {X Y : List (List ℕ × List ℕ)} (h : Step R d X Y) (hs : 1 ≤ s) : Steps R d s X Y := by
  obtain ⟨_, i, _⟩ := h.2
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact ⟨Y, h, Steps.refl (Nat.one_le_iff_ne_zero.2 fun h0 => by subst h0; exact i.elim0) Y t⟩

/-- An automaton that is strictly compatible with all rules gives each class with the same rules. -/
theorem Step.weaken {d : ℕ} {X Y Z : List (List ℕ × List ℕ)} (h : Step R d X Y) (h1 : Y ⊆ Z) (h2 : Z ⊆ X) :
    Step R d X Z := by
  obtain ⟨_, A, i, f, a, b, c, e⟩ := h
  exact ⟨h2, A, i, f, a, b, c, fun ρ hρ hZ => e ρ hρ fun hY => hZ (h1 hY)⟩

theorem step_nil_iff {d : ℕ} {X : List (List ℕ × List ℕ)} :
    Step R d X [] ↔ ∃ (A : ℕ → Matrix (Fin d) (Fin d) R) (i f : Fin d), Compatible A i f X := by
  constructor
  · rintro ⟨_, A, i, f, a, b, c, e⟩
    exact ⟨A, i, f, a, b, c, fun ρ hρ => e ρ hρ List.not_mem_nil⟩
  · rintro ⟨A, i, f, h⟩
    exact ⟨List.nil_subset X, A, i, f, h.initial, h.final, h.weak, fun ρ hρ _ => h.strict ρ hρ⟩

/-- An automaton over the natural numbers is an automaton over each weights. -/
theorem Step.cast {d : ℕ} {X Y : List (List ℕ × List ℕ)} (h : Step ℕ d X Y) : Step R d X Y := by
  obtain ⟨h0, A, i, f, a, b, c, e⟩ := h
  have key : ∀ w, matW (fun y => (A y).map (Nat.cast : ℕ → R)) w = (matW A w).map (Nat.cast : ℕ → R) := by
    intro w
    induction w with
    | nil =>
      rw [matW_nil, matW_nil]
      ext p q
      rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
      split_ifs
      · exact Nat.cast_one.symm
      · exact Nat.cast_zero.symm
    | cons y w ih =>
      rw [matW_cons, matW_cons, ih]
      ext p q
      rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [Matrix.map_apply, Matrix.map_apply, Nat.cast_mul]
  refine ⟨h0, fun y => (A y).map (Nat.cast : ℕ → R), i, f, fun y => ?_, fun y => ?_, fun ρ hρ p q => ?_,
    fun ρ hρ hY => ?_⟩
  · show (1 : R) ≤ ((A y i i : ℕ) : R)
    rw [← Nat.cast_one]
    exact Nat.cast_le.2 (a y)
  · show (1 : R) ≤ ((A y f f : ℕ) : R)
    rw [← Nat.cast_one]
    exact Nat.cast_le.2 (b y)
  · rw [key, key, Matrix.map_apply, Matrix.map_apply]
    exact Nat.cast_le.2 (c ρ hρ p q)
  · rw [key, key, Matrix.map_apply, Matrix.map_apply]
    exact Nat.cast_lt.2 (e ρ hρ hY)

end Classes

/-- **Termination.** A system with a strictly compatible automaton over the natural numbers terminates. -/
theorem Step.terminates {d : ℕ} {X : List (List ℕ × List ℕ)} (h : Step ℕ d X []) : StrTerminates X := by
  obtain ⟨A, i, f, hc⟩ := step_nil_iff.1 h
  have key : ∀ u v, StrStep X u v → matW A v i f < matW A u i f := by
    rintro u v ⟨x, y, ρ, hρ, rfl, rfl⟩
    rw [matW_append, matW_append, matW_append, matW_append]
    have hx : 1 ≤ matW A x i i := word_loop hc.initial x
    have hy : 1 ≤ matW A y f f := word_loop hc.final y
    have h1 : ∀ p q, matW A ρ.2 p q ≤ matW A ρ.1 p q := hc.weak ρ hρ
    have h2 := hc.strict ρ hρ
    have h3 : (matW A ρ.2 * matW A y) i f < (matW A ρ.1 * matW A y) i f := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_lt_sum (fun k _ => Nat.mul_le_mul_right _ (h1 i k))
        ⟨f, Finset.mem_univ f, Nat.mul_lt_mul_of_pos_right h2 hy⟩
    have h4 : ∀ p, (matW A ρ.2 * matW A y) p f ≤ (matW A ρ.1 * matW A y) p f := fun p =>
      EntryLe.mul h1 (EntryLe.refl _) p f
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_lt_sum (fun k _ => Nat.mul_le_mul_left _ (h4 k))
      ⟨i, Finset.mem_univ i, Nat.mul_lt_mul_of_pos_left h3 hx⟩
  exact Subrelation.wf (fun {v u} h => key u v h) (measure fun w => matW A w i f).wf

/-- Let a proof end with the empty system, and let its first system contain the rules `B`. Some step has an automaton that
is compatible with all rules of `B` and strict for one of them. -/
theorem Steps.first {R : Type*} [CommSemiring R] [LinearOrder R] {d : ℕ} {B : List (List ℕ × List ℕ)} (hB : B ≠ []) :
    ∀ {t : ℕ} {X : List (List ℕ × List ℕ)}, Steps R d t X [] → B ⊆ X →
      ∃ (A : ℕ → Matrix (Fin d) (Fin d) R) (i f : Fin d), (∀ a, 1 ≤ A a i i) ∧ (∀ a, 1 ≤ A a f f) ∧
        (∀ ρ ∈ B, EntryLe (matW A ρ.2) (matW A ρ.1)) ∧ ∃ ρ ∈ B, matW A ρ.2 i f < matW A ρ.1 i f
  | 0, _, h, hX => absurd (List.subset_nil.1 (List.Subset.trans hX h.1)) hB
  | t + 1, X, ⟨Z, h1, h2⟩, hX => by
    by_cases hZ : B ⊆ Z
    · exact Steps.first hB h2 hZ
    · obtain ⟨_, A, i, f, a, b, c, e⟩ := h1
      obtain ⟨ρ, hρ, hn⟩ : ∃ ρ ∈ B, ρ ∉ Z := by
        by_contra h
        push_neg at h
        exact hZ h
      exact ⟨A, i, f, a, b, fun σ hσ => c σ (hX hσ), ρ, hρ, e ρ (hX hρ) hn⟩

/-! ## The system of an equation -/

section System

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
  {D : ℕ} {p : List (List ℕ) × List (List ℕ)}

theorem sys_ne_nil : sys D p ≠ [] := List.cons_ne_nil _ _

theorem step_of_solvable (h : Solvable R p) : Step R (D + 2) (sys D p) [] := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨A, i, f, _, hA⟩ := exists_of_solution (D := D) hm
  exact step_nil_iff.2 ⟨A, i, f, hA⟩

theorem step_universal (D : ℕ) (p : List (List ℕ) × List (List ℕ)) : Step ℕ (D + 3) (sys D p) [] :=
  step_nil_iff.2 (exists_universal D p)

variable [Archimedean R]

/-- Each proof for the system has automata with at least `D + 2` states. -/
theorem le_of_steps {d s : ℕ} (h : Steps R d s (sys D p) []) : D + 2 ≤ d := by
  obtain ⟨A, i, f, a, b, c, e⟩ := h.first sys_ne_nil (List.Subset.refl _)
  exact sys_states a b c e

/-- A proof with `D + 2` states and any number of steps gives a solution of the equation in the weights. -/
theorem solvable_of_steps {s : ℕ} (h : Steps R (D + 2) s (sys D p) []) : Solvable R p := by
  obtain ⟨A, i, f, a, b, c, e⟩ := h.first sys_ne_nil (List.Subset.refl _)
  exact solvable_of_states a b c e

/-- **The equivalence.** For each number of steps from one on, a proof with `D + 2` states exists if and only if the equation
has a solution in the weights. -/
theorem steps_iff {s : ℕ} (hs : 1 ≤ s) : Steps R (D + 2) s (sys D p) [] ↔ Solvable R p :=
  ⟨solvable_of_steps, fun h => (step_of_solvable h).steps hs⟩

theorem step_iff : Step R (D + 2) (sys D p) [] ↔ Solvable R p :=
  ⟨fun h => solvable_of_steps (h.steps le_rfl), step_of_solvable⟩

end System

/-! ## Inhabited levels -/

/-- **Each number of states is needed.** For each `d` from one on some terminating string rewriting system has a strictly
compatible automaton with `d` states and natural weights, and no proof with automata with fewer than `d` states and any
number of steps. This holds for all weights `R`, such as the nonnegative real numbers. -/
theorem exists_level (R : Type*) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    [Archimedean R] {d : ℕ} (hd : 1 ≤ d) : ∃ X : List (List ℕ × List ℕ), Step ℕ d X [] ∧ StrTerminates X ∧
      ∀ d' < d, ∀ s, ¬ Steps R d' s X [] := by
  rcases Nat.lt_or_ge d 2 with h | h
  · obtain rfl : d = 1 := by omega
    have h1 : Step ℕ 1 [([0, 0], [0])] [] := by
      refine step_nil_iff.2 ⟨fun _ => Matrix.of fun _ _ => 2, 0, 0, fun _ => ?_, fun _ => ?_, fun ρ hρ p q => ?_,
        fun ρ hρ => ?_⟩
      · decide
      · decide
      · rw [List.mem_singleton.1 hρ]
        fin_cases p
        fin_cases q
        decide
      · rw [List.mem_singleton.1 hρ]
        decide
    refine ⟨_, h1, h1.terminates, fun d' hd' s hs => ?_⟩
    obtain rfl : d' = 0 := by omega
    cases s with
    | zero => exact absurd (hs.1 List.mem_cons_self) List.not_mem_nil
    | succ s =>
      obtain ⟨_, ⟨_, _, i, _⟩, _⟩ := hs
      exact i.elim0
  · obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' h
    have h0 : Solvable ℕ (([], []) : List (List ℕ) × List (List ℕ)) := ⟨fun _ => 0, rfl⟩
    have h1 := step_of_solvable (D := D) h0
    refine ⟨sys D ([], []), h1, h1.terminates, fun d' hd' s hs => ?_⟩
    have := le_of_steps hs
    omega

/-! ## The rules are computable -/

section Computable

theorem uL_primrec (D : ℕ) : Primrec (uL D) :=
  Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.encode)

theorem mL_primrec (D : ℕ) : Primrec (mL D) :=
  Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

theorem sfx_primrec : Primrec sfx := by
  have hy : Primrec fun a : List ℕ × (ℕ × List ℕ × List (List ℕ)) => a.2.1 := Primrec.fst.comp Primrec.snd
  have hw : Primrec fun a : List ℕ × (ℕ × List ℕ × List (List ℕ)) => a.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hI : Primrec fun a : List ℕ × (ℕ × List ℕ × List (List ℕ)) => a.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_cons.comp (Primrec.list_cons.comp hy hw) hI
  refine Primrec.of_eq (Primrec.list_rec Primrec.id (Primrec.const []) h.to₂) fun w => ?_
  induction w with
  | nil => rfl
  | cons y w ih => exact congrArg (fun l => (y :: w) :: l) ih

/-- A front element in front of a list. -/
theorem cons_front {α β : Type*} [Primcodable α] [Primcodable β] (b : β) {f : α → List β} (hf : Primrec f) :
    Primrec fun a => b :: f a := Primrec.list_cons.comp (Primrec.const b) hf

/-- The word `w` is in the list `l`. -/
def memW (w : List ℕ) (l : List (List ℕ)) : Bool := l.foldr (fun v b => decide (v = w) || b) false

theorem memW_iff (w : List ℕ) (l : List (List ℕ)) : memW w l = true ↔ w ∈ l := by
  induction l with
  | nil => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h List.not_mem_nil⟩
  | cons v l ih =>
    show (decide (v = w) || memW w l) = true ↔ _
    rw [Bool.or_eq_true, decide_eq_true_iff, ih, List.mem_cons, eq_comm]

theorem once_primrec : Primrec once := by
  have h1 : Primrec₂ memW := by
    have h : Primrec₂ fun (a : List ℕ × List (List ℕ)) (b : List ℕ × Bool) => decide (b.1 = a.1) || b.2 :=
      Primrec.or.comp (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)
    exact Primrec.list_foldr Primrec.snd (Primrec.const false) h
  have w : Primrec fun a : List (List ℕ) × (List ℕ × List (List ℕ)) => a.2.1 := Primrec.fst.comp Primrec.snd
  have l : Primrec fun a : List (List ℕ) × (List ℕ × List (List ℕ)) => a.2.2 := Primrec.snd.comp Primrec.snd
  have h2 : PrimrecPred fun a : List (List ℕ) × (List ℕ × List (List ℕ)) => memW a.2.1 a.2.2 = true :=
    (h1.comp w l).of_eq fun a => by simp
  have h3 : Primrec₂ fun (_ : List (List ℕ)) (b : List ℕ × List (List ℕ)) =>
      if memW b.1 b.2 = true then b.2 else b.1 :: b.2 := Primrec.ite h2 l (Primrec.list_cons.comp w l)
  refine (Primrec.list_foldr Primrec.id (Primrec.const []) h3).of_eq fun l => ?_
  show l.foldr (fun w acc => if memW w acc = true then acc else w :: acc) [] = l.foldr (fun w acc => if w ∈ acc then acc else w :: acc) []
  congr 1
  funext w acc
  exact if_congr (memW_iff w acc) rfl rfl

theorem words_primrec : Primrec words := by
  have h1 : Primrec fun x : ℕ => ([x] : List ℕ) := Primrec.list_cons.comp Primrec.id (Primrec.const [])
  have h2 : Primrec fun w : List ℕ => sfx w ++ w.map fun x => [x] :=
    Primrec.list_append.comp sfx_primrec (Primrec.list_map Primrec.id (h1.comp Primrec.snd).to₂)
  exact cons_front [] (once_primrec.comp (Primrec.list_flatMap (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (h2.comp Primrec.snd).to₂))

theorem br_primrec : Primrec br := by
  have h : Primrec fun y : ℕ => ([y, 2] : List ℕ) := Primrec.list_cons.comp Primrec.id (Primrec.const [2])
  exact cons_front 3 (cons_front 2 (cons_front 4 (cons_front 2
    (Primrec.list_flatMap Primrec.id (h.comp Primrec.snd).to₂))))

theorem one_primrec {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) : Primrec fun a => ([f a] : List ℕ) :=
  Primrec.list_cons.comp hf (Primrec.const [])

theorem wordP_primrec (D : ℕ) : Primrec (wordP D) := by
  have hx : Primrec fun a : List ℕ × (ℕ × List ℕ) => a.2.1 := Primrec.fst.comp Primrec.snd
  have hw : Primrec fun a : List ℕ × (ℕ × List ℕ) => a.2.2 := Primrec.snd.comp Primrec.snd
  have m := (mL_primrec D).comp hx
  have u1 := (uL_primrec D).comp (one_primrec hx)
  have u2 := (uL_primrec D).comp hw
  have u3 := (uL_primrec D).comp (Primrec.list_cons.comp hx hw)
  have r1 := Primrec.pair (br_primrec.comp (one_primrec m)) (br_primrec.comp (one_primrec u1))
  have r2 := Primrec.pair (br_primrec.comp (Primrec.list_cons.comp u2 (one_primrec m)))
    (br_primrec.comp (Primrec.list_cons.comp u1 (Primrec.list_cons.comp u2 (one_primrec u3))))
  have h := Primrec.list_cons.comp r1 (Primrec.list_cons.comp r2 (Primrec.const []))
  refine Primrec.of_eq (Primrec.list_casesOn Primrec.id (Primrec.const []) h.to₂) fun w => ?_
  cases w <;> rfl

theorem shiftR_primrec (D : ℕ) : Primrec (shiftR D) := by
  have m : Primrec fun a : List ℕ × (ℕ × List ℕ) => mL D a.2.1 :=
    (mL_primrec D).comp (Primrec.fst.comp Primrec.snd)
  have h := Primrec.list_cons.comp (Primrec.pair
    (cons_front 0 (cons_front 0 (Primrec.list_cons.comp m (Primrec.const [2]))))
    (Primrec.list_cons.comp m (Primrec.const [2, 0]))) (Primrec.const [])
  refine Primrec.of_eq (Primrec.list_casesOn Primrec.id (Primrec.const []) h.to₂) fun w => ?_
  cases w <;> rfl

theorem pairsS_primrec (D : ℕ) : Primrec (pairsS D) := by
  have s : Primrec fun P : List (List ℕ) => br (P.map (uL D)) :=
    br_primrec.comp (Primrec.list_map Primrec.id ((uL_primrec D).comp Primrec.snd).to₂)
  have c : Primrec fun w : List ℕ => ((br [uL D w, 0], br [0, uL D w]) : List ℕ × List ℕ) :=
    Primrec.pair (br_primrec.comp (Primrec.list_cons.comp (uL_primrec D) (Primrec.const [0])))
      (br_primrec.comp (cons_front 0 (one_primrec (uL_primrec D))))
  exact cons_front _ (cons_front _ (Primrec.list_cons.comp
    (Primrec.pair (s.comp Primrec.fst) (s.comp Primrec.snd))
    (Primrec.list_flatMap words_primrec ((Primrec.list_cons.comp c (wordP_primrec D)).comp Primrec.snd).to₂)))

theorem pairR_primrec : Primrec pairR :=
  Primrec.list_cons.comp (Primrec.pair (cons_front 0 Primrec.fst) Primrec.snd)
    (Primrec.list_cons.comp (Primrec.pair (cons_front 0 Primrec.snd) Primrec.fst) (Primrec.const []))

/-- The map from two polynomials to the rules is primitive recursive. -/
theorem sys_primrec (D : ℕ) : Primrec (sys D) :=
  Primrec.list_append.comp (Primrec.const _) (cons_front _ (Primrec.list_append.comp
    (Primrec.list_flatMap words_primrec ((shiftR_primrec D).comp Primrec.snd).to₂)
    (Primrec.list_flatMap (pairsS_primrec D) (pairR_primrec.comp Primrec.snd).to₂)))

end Computable

/-! ## Decidable levels -/

section Decision

/-- **Partial algorithms.** A partial recursive function with the right answer on all values of a computable map gives an
algorithm for the arguments of the map. -/
theorem decide_of_promise {α β : Type*} [Primcodable α] [Primcodable β] {P : α → Prop} {u : α → β} (hu : Computable u)
    {f : β →. Bool} (hf : Partrec f) (h : ∀ a, ∃ b ∈ f (u a), (b = true ↔ P a)) : ComputablePred P := by
  choose g hg h2 using h
  exact ComputablePred.computable_iff.2 ⟨g, (hf.comp hu).of_eq_tot hg, funext fun a => propext (h2 a).symm⟩

/-- **Systems.** For each `d` from two on and each number `s` of steps from one on, the solvability of equations between two
polynomials with natural coefficients in the weights `R` is many-one reducible to the class of the systems with a proof with
`d` states and `s` steps over `R`. -/
theorem solvable_reduces_systems (R : Type*) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [Archimedean R] {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    Solvable R ≤₀ fun X : List (List ℕ × List ℕ) => Steps R d s X [] := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact ⟨sys D, (sys_primrec D).to_comp, fun p => (steps_iff hs).symm⟩

/-- **Pairs.** The same reduction to the class of the pairs of systems. -/
theorem solvable_reduces (R : Type*) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    [Archimedean R] {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) : Solvable R ≤₀
      fun q : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) => Steps R d s q.1 q.2 := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact ⟨fun p => (sys D p, []), (Primrec.pair (sys_primrec D) (Primrec.const [])).to_comp, fun p => (steps_iff hs).symm⟩

/-- An algorithm `f` separates the systems in `M(R, d)` with the property `P` from the systems in `M(ℕ, d + 1)` with the
property `P` that have no proof with `d` states and weights in `R`, for each number of steps. -/
def Separates (R : Type*) [CommSemiring R] [LinearOrder R] (d : ℕ) (P : List (List ℕ × List ℕ) → Prop)
    (f : List (List ℕ × List ℕ) →. Bool) : Prop :=
  ∀ X, P X → Step ℕ (d + 1) X [] → (Step R d X [] → true ∈ f X) ∧ ((∀ s, ¬ Steps R d s X []) → false ∈ f X)

/-- An algorithm that decides for each system in `M(ℕ, d + 1)` with the property `P` if it has a proof with `d` states and `s`
steps over `R` separates the two classes. -/
theorem not_decides {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    {d s : ℕ} (hs : 1 ≤ s) {P : List (List ℕ × List ℕ) → Prop}
    (h : ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧ Separates R d P f) :
    ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧
      ∀ X, P X → Step ℕ (d + 1) X [] → ∃ b ∈ f X, (b = true ↔ Steps R d s X []) := by
  rintro ⟨f, hf, h1⟩
  refine h ⟨f, hf, fun X hP hX => ?_⟩
  obtain ⟨b, hb, h2⟩ := h1 X hP hX
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · rwa [← h2.2 (h3.steps hs)]
  · have h4 : b = false := Bool.eq_false_iff.2 fun h5 => h3 s (h2.1 h5)
    rwa [← h4]

variable (R : Type*) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R]
  (undecidable : ¬ ComputablePred (Solvable R))

include undecidable

/-- **No level with `d ≥ 2` is decidable.** The hypothesis states that no algorithm decides if an equation between two
polynomials with natural coefficients has a solution in the weights. -/
theorem not_computable_level {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ¬ ComputablePred fun X : List (List ℕ × List ℕ) => Steps R d s X [] := fun h =>
  undecidable (ComputablePred.computable_of_manyOneReducible (solvable_reduces_systems R hd hs) h)

/-- **Neighboring levels.** For each `d` from two on, no algorithm separates the systems in `M(R, d)` from the systems in
`M(ℕ, d + 1)` without any proof with automata with `d` states and weights in `R`. All these systems terminate. -/
theorem not_separable {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧ Separates R d (fun _ => True) f := by
  rintro ⟨f, hf, h⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine undecidable (decide_of_promise (sys_primrec D).to_comp hf fun p => ?_)
  obtain ⟨h1, h2⟩ := h (sys D p) trivial (step_universal D p)
  by_cases hp : Solvable R p
  · exact ⟨true, h1 (step_of_solvable hp), iff_of_true rfl hp⟩
  · exact ⟨false, h2 fun s hs => hp (solvable_of_steps hs), iff_of_false Bool.false_ne_true hp⟩

end Decision

/-! ## A fixed number of rules -/

section Fixed

variable {D : ℕ} {p q : List (List ℕ) × List (List ℕ)}

/-- A natural number as a further summand adds no monomial with an unknown. -/
theorem words_add (n : ℕ) : words (p.1 ++ List.replicate n [], p.2) = words p := by
  have h : ∀ n, (List.replicate n ([] : List ℕ)).flatMap (fun w => sfx w ++ w.map fun x => [x]) = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.flatMap_cons, ih]; rfl
  unfold words
  rw [List.flatMap_append, List.flatMap_append, h, List.append_nil, ← List.flatMap_append]

theorem words_perm (h1 : ∀ w, w ∈ words q ↔ w ∈ words p) : (words q).Perm (words p) :=
  (List.perm_ext_iff_of_nodup words_nodup words_nodup).2 fun w => h1 w

/-- The number of rules depends on the set of the monomials and their suffixes alone. -/
theorem sys_length_eq (h1 : ∀ w, w ∈ words q ↔ w ∈ words p) : (sys D q).length = (sys D p).length := by
  have h2 : ∀ l : List (List ℕ × List ℕ), (l.flatMap pairR).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      show 2 + 2 * l.length = _
      omega
  have h3 : (pairsS D q).length = (pairsS D p).length := by
    have := ((words_perm h1).flatMap_right fun w => (br [uL D w, 0], br [0, uL D w]) :: wordP D w).length_eq
    unfold pairsS
    simp only [List.length_cons, this]
  have h4 := ((words_perm h1).flatMap_right (shiftR D)).length_eq
  unfold sys
  simp only [List.length_append, List.length_cons, h2, h3, h4]

/-- The letters of the systems of all equations with the same words. -/
def alph (D : ℕ) (p : List (List ℕ) × List (List ℕ)) : List ℕ :=
  ((stS D).flatMap fun ρ => ρ.1 ++ ρ.2) ++ ([0, 1, 2, 3, 4] ++ ((words p).map (uL D) ++ (words p).flatMap fun w => w.map (mL D)))

theorem sys_letters (h1 : ∀ w, w ∈ words q ↔ w ∈ words p) : ∀ ρ ∈ sys D q, ∀ a ∈ ρ.1 ++ ρ.2, a ∈ alph D p := by
  have small : ∀ a ∈ ([0, 1, 2, 3, 4] : List ℕ), a ∈ alph D p := fun a ha =>
    List.mem_append_right _ (List.mem_append_left _ ha)
  have up : ∀ w ∈ words q, uL D w ∈ alph D p := fun w hw =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem ((h1 w).1 hw))))
  have mm : ∀ x w, x :: w ∈ words q → mL D x ∈ alph D p := fun x w hw =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, (h1 _).1 hw, List.mem_map_of_mem List.mem_cons_self⟩)))
  have h0 : 0 ∈ alph D p := small 0 (by simp)
  have h2 : 2 ∈ alph D p := small 2 (by simp)
  have hbr : ∀ ys : List ℕ, (∀ y ∈ ys, y ∈ alph D p) → ∀ a ∈ br ys, a ∈ alph D p := by
    intro ys hys a ha
    simp only [br, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | ⟨y, hy, rfl | rfl⟩
    · exact small 3 (by simp)
    · exact h2
    · exact small 4 (by simp)
    · exact h2
    · exact hys _ hy
    · exact h2
  have side : ∀ P : List (List ℕ), (∀ w ∈ P, w ∈ words q) → ∀ a ∈ br (P.map (uL D)), a ∈ alph D p := fun P hP =>
    hbr _ fun y hy => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
      exact up w (hP w hw)
  have hpair : ∀ r ∈ pairsS D q, (∀ a ∈ r.1, a ∈ alph D p) ∧ ∀ a ∈ r.2, a ∈ alph D p := by
    intro r hr
    rcases pairs_cases hr with rfl | rfl | rfl | ⟨w, hw, rfl⟩ | ⟨x, w, hw, h⟩
    · constructor <;> intro a ha <;> refine small a ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha ⊢ <;>
        omega
    · refine ⟨hbr _ fun y hy => ?_, hbr _ fun y hy => ?_⟩
      · rw [List.mem_singleton.1 hy]
        exact up _ nil_mem_words
      · rw [List.mem_singleton.1 hy]
        exact h0
    · exact ⟨side _ fun w hw => mono_mem_words (List.mem_append_left _ hw),
        side _ fun w hw => mono_mem_words (List.mem_append_right _ hw)⟩
    · constructor <;> refine hbr _ fun y hy => ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;>
        rcases hy with rfl | rfl <;> first | exact h0 | exact up _ hw
    · obtain ⟨hx, hw'⟩ := cons_mem_words hw
      have m := mm x w hw
      rcases h with rfl | rfl
      · refine ⟨hbr _ fun y hy => ?_, hbr _ fun y hy => ?_⟩
        · rw [List.mem_singleton.1 hy]
          exact m
        · rw [List.mem_singleton.1 hy]
          exact up _ hx
      · constructor <;> refine hbr _ fun y hy => ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        · rcases hy with rfl | rfl
          · exact up _ hw'
          · exact m
        · rcases hy with rfl | rfl | rfl
          · exact up _ hx
          · exact up _ hw'
          · exact up _ hw
  intro ρ hρ a ha
  rcases sys_cases hρ with h | rfl | ⟨x, w, hw, rfl⟩ | ⟨r, hr, h⟩
  · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨ρ, h, ha⟩)
  · refine small a ?_
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
    omega
  · have m := mm x w hw
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h0 | exact h2 | exact m
  · obtain ⟨r1, r2⟩ := hpair r hr
    rcases h with rfl | rfl <;> simp only [List.cons_append, List.mem_cons, List.mem_append] at ha
    · rcases ha with rfl | ha | ha
      · exact h0
      · exact r1 a ha
      · exact r2 a ha
    · rcases ha with rfl | ha | ha
      · exact h0
      · exact r2 a ha
      · exact r1 a ha

/-- **A fixed number of rules and letters.** Let `P n` be a computable sequence of equations with the same monomials and
suffixes for all `n`, and assume that no algorithm decides for a number `n` if `P n` has a solution in the weights. For each
`d` from two on there are a number `K` and a finite alphabet `L` such that no algorithm separates neighboring levels for the
systems with at most `K` rules over `L`. -/
theorem not_separable_fixed (R : Type*) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [Archimedean R] (P : ℕ → List (List ℕ) × List (List ℕ)) (hP : Computable P)
    (hw : ∀ n w, w ∈ words (P n) ↔ w ∈ words (P 0)) (undecidable : ¬ ComputablePred fun n : ℕ => Solvable R (P n))
    {d : ℕ} (hd : 2 ≤ d) : ∃ (K : ℕ) (L : List ℕ), ¬ ∃ f : List (List ℕ × List ℕ) →. Bool, Partrec f ∧
      Separates R d (fun X => X.length ≤ K ∧ ∀ ρ ∈ X, ∀ a ∈ ρ.1 ++ ρ.2, a ∈ L) f := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le' hd
  refine ⟨(sys D (P 0)).length, alph D (P 0), ?_⟩
  rintro ⟨f, hf, h⟩
  refine undecidable (decide_of_promise ((sys_primrec D).to_comp.comp hP) hf fun n => ?_)
  obtain ⟨h1, h2⟩ := h (sys D (P n)) ⟨(sys_length_eq (hw n)).le, sys_letters (hw n)⟩ (step_universal D (P n))
  by_cases hp : Solvable R (P n)
  · exact ⟨true, h1 (step_of_solvable hp), iff_of_true rfl hp⟩
  · exact ⟨false, h2 fun s hs => hp (solvable_of_steps hs), iff_of_false Bool.false_ne_true hp⟩

theorem add_primrec (p : List (List ℕ) × List (List ℕ)) :
    Primrec fun n : ℕ => ((p.1 ++ List.replicate n [], p.2) : List (List ℕ) × List (List ℕ)) := by
  refine Primrec.pair (Primrec.list_append.comp (Primrec.const _) ?_) (Primrec.const _)
  refine (Primrec.list_map Primrec.list_range (Primrec.const ([] : List ℕ)).to₂).of_eq fun n => ?_
  rw [List.map_const', List.length_range]

end Fixed

end ObservationBoundary.Meta.MatrixTermination.Levels
