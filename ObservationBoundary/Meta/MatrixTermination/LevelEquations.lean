/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelHierarchy
import ObservationBoundary.Meta.MatrixTermination.CoefficientDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The levels of the hierarchy as equations between polynomials

`Red R p` states that a primitive recursive map reduces the predicate `p` to the solvability of an equation `P = Q`
between two polynomials with natural coefficients in the weights `R`. These predicates are closed under conjunction and
under a finite choice from a primitive recursive list. The existence of an automaton for one step is such a predicate, and
so is the existence of a proof with `s` steps (`steps_red`). With the reduction of `LevelHierarchy` each level with
`d ≥ 2` and `s ≥ 1` is many-one equivalent to the solvability of equations in the weights, for pairs (`steps_equiv`) and
for systems (`systems_equiv`).

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

/-! ## Equations -/

section Equations

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- An assignment solves an equation. -/
def Holds (m : ℕ → R) (e : List (List ℕ) × List (List ℕ)) : Prop := value m e.1 = value m e.2

/-- One equation for all equations of a list. -/
def allE (l : List (List (List ℕ) × List (List ℕ))) : List (List ℕ) × List (List ℕ) :=
  (l.flatMap fun e => mulP e.1 e.1 ++ mulP e.2 e.2, l.flatMap fun e => mulP e.1 e.2 ++ mulP e.1 e.2)

/-- One equation for a choice between two equations. -/
def orE (a b : List (List ℕ) × List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  (mulP a.1 b.1 ++ mulP a.2 b.2, mulP a.1 b.2 ++ mulP a.2 b.1)

/-- One equation for a choice from a list of equations. -/
def anyE (l : List (List (List ℕ) × List (List ℕ))) : List (List ℕ) × List (List ℕ) := l.foldr orE ([[]], [])

theorem holds_allE (m : ℕ → R) (l : List (List (List ℕ) × List (List ℕ))) : Holds m (allE l) ↔ ∀ e ∈ l, Holds m e := by
  have key : value m (allE l).2 ≤ value m (allE l).1 ∧ (Holds m (allE l) ↔ ∀ e ∈ l, Holds m e) := by
    induction l with
    | nil => exact ⟨le_rfl, fun _ e he => absurd he List.not_mem_nil, fun _ => rfl⟩
    | cons e l ih =>
      have e1 : value m (allE (e :: l)).1 =
          value m e.1 * value m e.1 + value m e.2 * value m e.2 + value m (allE l).1 := by
        show value m (mulP e.1 e.1 ++ mulP e.2 e.2 ++ (allE l).1) = _
        rw [value_append, value_append, value_mulP, value_mulP]
      have e2 : value m (allE (e :: l)).2 =
          value m e.1 * value m e.2 + value m e.1 * value m e.2 + value m (allE l).2 := by
        show value m (mulP e.1 e.2 ++ mulP e.1 e.2 ++ (allE l).2) = _
        rw [value_append, value_append, value_mulP]
      obtain ⟨h1, h2⟩ := two_mul_le (value m e.1) (value m e.2)
      refine ⟨by rw [e1, e2]; exact add_le_add h1 ih.1, ?_⟩
      unfold Holds
      rw [e1, e2]
      constructor
      · intro h
        obtain ⟨h3, h4⟩ := (add_eq_add_iff_eq_and_eq h1 ih.1).1 h.symm
        intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact h2 h3.symm
        · exact (ih.2.1 h4.symm) a ha
      · intro h
        have h3 : value m e.1 = value m e.2 := h e List.mem_cons_self
        have h4 : value m (allE l).1 = value m (allE l).2 := ih.2.2 fun a ha => h a (List.mem_cons_of_mem _ ha)
        rw [h4, h3]
  exact key.2

theorem holds_orE (m : ℕ → R) (a b : List (List ℕ) × List (List ℕ)) : Holds m (orE a b) ↔ Holds m a ∨ Holds m b := by
  unfold Holds orE
  rw [value_append, value_append, value_mulP, value_mulP, value_mulP, value_mulP]
  generalize value m a.1 = u
  generalize value m a.2 = v
  generalize value m b.1 = x
  generalize value m b.2 = y
  have key : ∀ {u w x y : R}, u * x + (u + w) * y = u * y + (u + w) * x → w = 0 ∨ x = y := by
    intro u w x y h
    rcases eq_or_ne w 0 with h0 | h0
    · exact Or.inl h0
    · refine Or.inr ?_
      have h1 : (u * x + u * y) + w * y = (u * x + u * y) + w * x := by
        calc (u * x + u * y) + w * y = u * x + (u + w) * y := by ring
          _ = u * y + (u + w) * x := h
          _ = (u * x + u * y) + w * x := by ring
      exact (mul_left_cancel₀ h0 (add_left_cancel h1)).symm
  constructor
  · intro h
    rcases le_total u v with h1 | h1
    · obtain ⟨w, rfl⟩ := exists_add_of_le h1
      rcases key h with h2 | h2
      · exact Or.inl (by rw [h2, add_zero])
      · exact Or.inr h2
    · obtain ⟨w, rfl⟩ := exists_add_of_le h1
      have h3 : v * y + (v + w) * x = v * x + (v + w) * y := by
        rw [add_comm (v * y), h, add_comm]
      rcases key h3 with h2 | h2
      · exact Or.inl (by rw [h2, add_zero])
      · exact Or.inr h2.symm
  · rintro (rfl | rfl)
    · exact add_comm _ _
    · rfl

theorem holds_anyE (m : ℕ → R) (l : List (List (List ℕ) × List (List ℕ))) : Holds m (anyE l) ↔ ∃ e ∈ l, Holds m e := by
  induction l with
  | nil =>
    refine ⟨fun h => ?_, fun ⟨e, he, _⟩ => absurd he List.not_mem_nil⟩
    have h1 : (1 : R) = 0 := by
      have h2 : value m [[]] = value m [] := h
      rwa [value_one] at h2
    exact absurd h1 one_ne_zero
  | cons e l ih =>
    show Holds m (orE e (anyE l)) ↔ _
    rw [holds_orE, ih, List.exists_mem_cons_iff]

end Equations

/-! ## Predicates that reduce to an equation -/

section Reducible

/-- A primitive recursive map reduces `p` to the solvability of equations in `R`. -/
def Red (R : Type*) [CommSemiring R] {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ F : α → List (List ℕ) × List (List ℕ), Primrec F ∧ ∀ a, p a ↔ ∃ m : ℕ → R, Holds m (F a)

variable {R : Type*} [CommSemiring R] {α β : Type*} [Primcodable α] [Primcodable β]

theorem mulP_primrec : Primrec₂ (mulP (κ := ℕ)) :=
  Primrec.list_flatMap Primrec.fst
    (Primrec.list_map (Primrec.snd.comp Primrec.fst) (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

theorem allE_primrec : Primrec allE := by
  have e1 : Primrec fun a : List (List (List ℕ) × List (List ℕ)) × (List (List ℕ) × List (List ℕ)) => a.2.1 :=
    Primrec.fst.comp Primrec.snd
  have e2 : Primrec fun a : List (List (List ℕ) × List (List ℕ)) × (List (List ℕ) × List (List ℕ)) => a.2.2 :=
    Primrec.snd.comp Primrec.snd
  exact Primrec.pair
    (Primrec.list_flatMap Primrec.id (Primrec.list_append.comp (mulP_primrec.comp e1 e1) (mulP_primrec.comp e2 e2)).to₂)
    (Primrec.list_flatMap Primrec.id (Primrec.list_append.comp (mulP_primrec.comp e1 e2) (mulP_primrec.comp e1 e2)).to₂)

theorem orE_primrec : Primrec₂ orE := by
  have a1 := Primrec.fst.comp (Primrec.fst (α := List (List ℕ) × List (List ℕ)) (β := List (List ℕ) × List (List ℕ)))
  have a2 := Primrec.snd.comp (Primrec.fst (α := List (List ℕ) × List (List ℕ)) (β := List (List ℕ) × List (List ℕ)))
  have b1 := Primrec.fst.comp (Primrec.snd (α := List (List ℕ) × List (List ℕ)) (β := List (List ℕ) × List (List ℕ)))
  have b2 := Primrec.snd.comp (Primrec.snd (α := List (List ℕ) × List (List ℕ)) (β := List (List ℕ) × List (List ℕ)))
  exact Primrec.pair (Primrec.list_append.comp (mulP_primrec.comp a1 b1) (mulP_primrec.comp a2 b2))
    (Primrec.list_append.comp (mulP_primrec.comp a1 b2) (mulP_primrec.comp a2 b1))

theorem anyE_primrec : Primrec anyE :=
  Primrec.list_foldr Primrec.id (Primrec.const _)
    (orE_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

theorem Red.manyOne [LinearOrder R] {p : α → Prop} (h : Red R p) : p ≤₀ Solvable R := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, h1.to_comp, h2⟩

theorem Red.comp {p : β → Prop} (h : Red R p) {g : α → β} (hg : Primrec g) : Red R fun a => p (g a) := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨fun a => F (g a), h1.comp hg, fun a => h2 (g a)⟩

theorem Red.of_iff {p q : α → Prop} (h : Red R p) (hq : ∀ a, q a ↔ p a) : Red R q := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, h1, fun a => (hq a).trans (h2 a)⟩

/-- **Decidable conditions.** -/
theorem Red.of_decidable [Nontrivial R] {p : α → Prop} [DecidablePred p] (h : PrimrecPred p) : Red R p := by
  refine ⟨fun a => if p a then ([], []) else ([[]], []), Primrec.ite h (Primrec.const _) (Primrec.const _), fun a => ?_⟩
  show p a ↔ ∃ m : ℕ → R, Holds m (if p a then ([], []) else ([[]], []))
  by_cases hp : p a
  · rw [if_pos hp]
    exact ⟨fun _ => ⟨fun _ => 0, rfl⟩, fun _ => hp⟩
  · rw [if_neg hp]
    refine ⟨fun h => absurd h hp, fun ⟨m, hm⟩ => ?_⟩
    have h2 : value m [[]] = value m [] := hm
    rw [value_one] at h2
    exact absurd h2 one_ne_zero

variable [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- **Conjunction.** The unknowns of both equations are renamed apart. -/
theorem Red.and {p q : α → Prop} (hp : Red R p) (hq : Red R q) : Red R fun a => p a ∧ q a := by
  obtain ⟨F, h1, h2⟩ := hp
  obtain ⟨G, h3, h4⟩ := hq
  let r : (ℕ → ℕ) → List (List ℕ) × List (List ℕ) → List (List ℕ) × List (List ℕ) := fun f e =>
    (e.1.map (List.map f), e.2.map (List.map f))
  have hr : ∀ {f : ℕ → ℕ}, Primrec f → Primrec (r f) := fun {f} hf => by
    have h5 : Primrec (List.map (List.map f)) :=
      Primrec.list_map Primrec.id ((Primrec.list_map Primrec.id (hf.comp Primrec.snd).to₂).comp Primrec.snd).to₂
    exact Primrec.pair (h5.comp Primrec.fst) (h5.comp Primrec.snd)
  have hh : ∀ (f : ℕ → ℕ) (m : ℕ → R) (e : List (List ℕ) × List (List ℕ)), Holds m (r f e) ↔ Holds (m ∘ f) e := by
    intro f m e
    show value m (e.1.map (List.map f)) = value m (e.2.map (List.map f)) ↔ _
    rw [value_rename, value_rename]
    exact Iff.rfl
  have p0 : Primrec fun n : ℕ => 2 * n := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have p1 : Primrec fun n : ℕ => 2 * n + 1 := Primrec.succ.comp p0
  refine ⟨fun a => allE [r (fun n => 2 * n) (F a), r (fun n => 2 * n + 1) (G a)],
    allE_primrec.comp (Primrec.list_cons.comp ((hr p0).comp h1)
      (Primrec.list_cons.comp ((hr p1).comp h3) (Primrec.const []))), fun a => ?_⟩
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨m1, hm1⟩ := (h2 a).1 ha
    obtain ⟨m2, hm2⟩ := (h4 a).1 hb
    refine ⟨fun n => if n % 2 = 0 then m1 (n / 2) else m2 (n / 2), (holds_allE _ _).2 fun e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · rw [hh]
      convert hm1 using 1
      funext n
      show (if 2 * n % 2 = 0 then m1 (2 * n / 2) else m2 (2 * n / 2)) = m1 n
      rw [if_pos (by omega), show 2 * n / 2 = n by omega]
    · rw [List.mem_singleton.1 he, hh]
      convert hm2 using 1
      funext n
      show (if (2 * n + 1) % 2 = 0 then m1 ((2 * n + 1) / 2) else m2 ((2 * n + 1) / 2)) = m2 n
      rw [if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
  · rintro ⟨m, hm⟩
    have h5 := (holds_allE _ _).1 hm
    exact ⟨(h2 a).2 ⟨_, (hh _ _ _).1 (h5 _ List.mem_cons_self)⟩,
      (h4 a).2 ⟨_, (hh _ _ _).1 (h5 _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩⟩

/-- **A choice from a list.** -/
theorem Red.exists_mem {L : α → List β} (hL : Primrec L) {p : α × β → Prop} (hp : Red R p) :
    Red R fun a => ∃ b ∈ L a, p (a, b) := by
  obtain ⟨F, h1, h2⟩ := hp
  refine ⟨fun a => anyE ((L a).map fun b => F (a, b)), anyE_primrec.comp (Primrec.list_map hL h1.to₂), fun a => ?_⟩
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨m, hm⟩ := (h2 (a, b)).1 h
    exact ⟨m, (holds_anyE _ _).2 ⟨_, List.mem_map_of_mem hb, hm⟩⟩
  · rintro ⟨m, hm⟩
    obtain ⟨e, he, h⟩ := (holds_anyE _ _).1 hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    exact ⟨b, hb, (h2 (a, b)).2 ⟨m, h⟩⟩

end Reducible

/-! ## Lists of rules -/

section Lists

/-- The rule `ρ` is in the list `Y`. -/
def memB (ρ : List ℕ × List ℕ) (Y : List (List ℕ × List ℕ)) : Bool := Y.foldr (fun σ b => decide (σ = ρ) || b) false

theorem memB_iff (ρ : List ℕ × List ℕ) (Y : List (List ℕ × List ℕ)) : memB ρ Y = true ↔ ρ ∈ Y := by
  induction Y with
  | nil => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd h List.not_mem_nil⟩
  | cons σ Y ih =>
    show (decide (σ = ρ) || memB ρ Y) = true ↔ _
    rw [Bool.or_eq_true, decide_eq_true_iff, ih, List.mem_cons, eq_comm]

/-- The rules of `X` are rules of `Y`. -/
def subB (X Y : List (List ℕ × List ℕ)) : Bool := X.foldr (fun ρ b => memB ρ Y && b) true

theorem subB_iff (X Y : List (List ℕ × List ℕ)) : subB X Y = true ↔ X ⊆ Y := by
  induction X with
  | nil => exact ⟨fun _ => List.nil_subset Y, fun _ => rfl⟩
  | cons ρ X ih =>
    show (memB ρ Y && subB X Y) = true ↔ _
    rw [Bool.and_eq_true, memB_iff, ih, List.cons_subset]

theorem memB_primrec : Primrec₂ memB := by
  have h : Primrec₂ fun (a : (List ℕ × List ℕ) × List (List ℕ × List ℕ)) (b : (List ℕ × List ℕ) × Bool) =>
      decide (b.1 = a.1) || b.2 :=
    Primrec.or.comp (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.snd (Primrec.const false) h

theorem subB_primrec : Primrec₂ subB := by
  have h : Primrec₂ fun (a : List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) (b : (List ℕ × List ℕ) × Bool) =>
      memB b.1 a.2 && b.2 :=
    Primrec.and.comp (memB_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
  exact Primrec.list_foldr Primrec.fst (Primrec.const true) h

theorem bool_pred {α : Type*} [Primcodable α] {f : α → Bool} (h : Primrec f) : PrimrecPred fun a => f a = true :=
  h.of_eq fun a => by simp

/-- The lists that arise from a list if some elements are deleted. -/
def subs : List (List ℕ × List ℕ) → List (List (List ℕ × List ℕ))
  | [] => [[]]
  | ρ :: X => subs X ++ (subs X).map fun Z => ρ :: Z

theorem subs_primrec : Primrec subs := by
  have h : Primrec₂ fun (_ : List (List ℕ × List ℕ))
      (b : (List ℕ × List ℕ) × List (List (List ℕ × List ℕ))) => b.2 ++ b.2.map fun Z => b.1 :: Z :=
    Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_map (Primrec.snd.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂)
  refine (Primrec.list_foldr Primrec.id (Primrec.const [[]]) h).of_eq fun X => ?_
  induction X with
  | nil => rfl
  | cons ρ X ih =>
    show List.foldr _ _ (ρ :: X) = subs X ++ (subs X).map fun Z => ρ :: Z
    rw [List.foldr_cons, ← ih]
    rfl

theorem filter_mem_subs (f : List ℕ × List ℕ → Bool) (X : List (List ℕ × List ℕ)) : X.filter f ∈ subs X := by
  induction X with
  | nil => exact List.mem_cons_self
  | cons ρ X ih =>
    rw [List.filter_cons]
    split_ifs
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    · exact List.mem_append_left _ ih

end Lists

/-! ## One step -/

section OneStep

/-- The number of an unknown. The tag `0` marks the entry of the matrix of a word, the tag `1` the difference of the entries
of both sides of a rule, the tags `2` and `3` the loops of a letter, and the tags `4` and `5` the strict entries. -/
def ix (t : ℕ) (r : List ℕ × List ℕ) (p q : ℕ) : ℕ := Encodable.encode (t, r, p, q)

/-- The nonempty ends of the sides of the rules. -/
def ends (X : List (List ℕ × List ℕ)) : List (List ℕ) := X.flatMap fun ρ => sfx ρ.1 ++ sfx ρ.2

/-- All pairs of states. -/
def cells (d : ℕ) : List (ℕ × ℕ) := (List.range d).flatMap fun p => (List.range d).map fun q => (p, q)

/-- The equations for the matrix of the empty word. -/
def eqNil (d : ℕ) : List (List (List ℕ) × List (List ℕ)) :=
  (cells d).map fun c => ([[ix 0 ([], []) c.1 c.2]], if c.1 = c.2 then [[]] else [])

/-- The equation for an entry of the matrix of a word. -/
def eqWord (d : ℕ) (u : List ℕ) (c : ℕ × ℕ) : List (List ℕ) × List (List ℕ) :=
  ([[ix 0 (u, []) c.1 c.2]], (List.range d).map fun r => [ix 0 ([u.headI], []) c.1 r, ix 0 (u.tail, []) r c.2])

/-- The equation for a loop of the first letter of a word. -/
def eqLoop (t i : ℕ) (u : List ℕ) : List (List ℕ) × List (List ℕ) :=
  ([[ix 0 ([u.headI], []) i i]], [[], [ix t ([u.headI], []) 0 0]])

/-- The equation for an entry of a rule. -/
def eqRule (ρ : List ℕ × List ℕ) (c : ℕ × ℕ) : List (List ℕ) × List (List ℕ) :=
  ([[ix 0 (ρ.1, []) c.1 c.2]], [[ix 0 (ρ.2, []) c.1 c.2], [ix 1 ρ c.1 c.2]])

/-- The equation for a strict entry. -/
def eqStrict (i f : ℕ) (ρ : List ℕ × List ℕ) : List (List ℕ) × List (List ℕ) :=
  ([[ix 1 ρ i f, ix 4 ρ 0 0]], [[], [ix 5 ρ 0 0]])

/-- The system of equations for one step with the end states `i` and `f`. -/
def eqns (d : ℕ) (X Y : List (List ℕ × List ℕ)) (i f : ℕ) : List (List (List ℕ) × List (List ℕ)) :=
  eqNil d ++ ((ends X).flatMap (fun u => (cells d).map (eqWord d u)) ++
    ((ends X).map (eqLoop 2 i) ++ ((ends X).map (eqLoop 3 f) ++
      (X.flatMap (fun ρ => (cells d).map (eqRule ρ)) ++
        X.flatMap fun ρ => if memB ρ Y = true then [] else [eqStrict i f ρ]))))

variable {d : ℕ}

theorem mem_cells {p q : ℕ} : (p, q) ∈ cells d ↔ p < d ∧ q < d := by
  simp [cells]

theorem head_mem_ends {X : List (List ℕ × List ℕ)} {ρ : List ℕ × List ℕ} (hρ : ρ ∈ X) {a : ℕ}
    (ha : a ∈ ρ.1 ++ ρ.2) : ∃ w, a :: w ∈ ends X := by
  have key : ∀ {u : List ℕ}, a ∈ u → ∃ w, a :: w ∈ sfx u := by
    intro u hu
    induction u with
    | nil => exact absurd hu List.not_mem_nil
    | cons x u ih =>
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ⟨u, List.mem_cons_self⟩
      · obtain ⟨w, hw⟩ := ih hu
        exact ⟨w, List.mem_cons_of_mem _ hw⟩
  rcases List.mem_append.1 ha with ha | ha
  · obtain ⟨w, hw⟩ := key ha
    exact ⟨w, List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_left _ hw⟩⟩
  · obtain ⟨w, hw⟩ := key ha
    exact ⟨w, List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_right _ hw⟩⟩

theorem tail_mem_ends {X : List (List ℕ × List ℕ)} {a : ℕ} {w : List ℕ} (h : a :: w ∈ ends X) : w = [] ∨ w ∈ ends X := by
  obtain ⟨ρ, hρ, h⟩ := List.mem_flatMap.1 h
  rcases List.mem_append.1 h with h | h
  · exact (sfx_cons h).2.imp_right fun h => List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_left _ h⟩
  · exact (sfx_cons h).2.imp_right fun h => List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_right _ h⟩

theorem ne_nil_of_mem_ends {X : List (List ℕ × List ℕ)} {u : List ℕ} (h : u ∈ ends X) : u ≠ [] := by
  have key : ∀ {v : List ℕ}, u ∈ sfx v → u ≠ [] := by
    intro v hv
    induction v with
    | nil => exact absurd hv List.not_mem_nil
    | cons x v ih =>
      rcases List.mem_cons.1 hv with rfl | hv
      · exact List.cons_ne_nil _ _
      · exact ih hv
  obtain ⟨ρ, _, h⟩ := List.mem_flatMap.1 h
  exact (List.mem_append.1 h).elim key key

variable {R : Type*} [CommSemiring R]

theorem value_range (m : ℕ → R) (x y : ℕ → ℕ) (d : ℕ) :
    value m ((List.range d).map fun r => [x r, y r]) = ∑ r : Fin d, m (x r) * m (y r) := by
  rw [Fin.sum_univ_eq_sum_range (fun r => m (x r) * m (y r)) d]
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.range_succ, List.map_append, value_append, ih, Finset.sum_range_succ]
    simp [value]

/-- The meaning of the system of equations. -/
theorem holds_eqns [LinearOrder R] (m : ℕ → R) (X Y : List (List ℕ × List ℕ)) (i f : ℕ) :
    (∀ e ∈ eqns d X Y i f, Holds m e) ↔
      (∀ c ∈ cells d, m (ix 0 ([], []) c.1 c.2) = if c.1 = c.2 then 1 else 0) ∧
      (∀ u ∈ ends X, ∀ c ∈ cells d, m (ix 0 (u, []) c.1 c.2) =
        ∑ r : Fin d, m (ix 0 ([u.headI], []) c.1 r) * m (ix 0 (u.tail, []) r c.2)) ∧
      (∀ u ∈ ends X, m (ix 0 ([u.headI], []) i i) = 1 + m (ix 2 ([u.headI], []) 0 0)) ∧
      (∀ u ∈ ends X, m (ix 0 ([u.headI], []) f f) = 1 + m (ix 3 ([u.headI], []) 0 0)) ∧
      (∀ ρ ∈ X, ∀ c ∈ cells d, m (ix 0 (ρ.1, []) c.1 c.2) = m (ix 0 (ρ.2, []) c.1 c.2) + m (ix 1 ρ c.1 c.2)) ∧
      ∀ ρ ∈ X, ρ ∉ Y → m (ix 1 ρ i f) * m (ix 4 ρ 0 0) = 1 + m (ix 5 ρ 0 0) := by
  have e1 : ∀ x : ℕ, value m [[], [x]] = 1 + m x := fun x => by simp [value]
  have e2 : ∀ x y : ℕ, value m [[x], [y]] = m x + m y := fun x y => by simp [value]
  have e3 : ∀ x y : ℕ, value m [[x, y]] = m x * m y := fun x y => by simp [value]
  have k0 : ∀ c : ℕ × ℕ, Holds m ([[ix 0 ([], []) c.1 c.2]], if c.1 = c.2 then [[]] else []) ↔
      m (ix 0 ([], []) c.1 c.2) = if c.1 = c.2 then 1 else 0 := fun c => by
    unfold Holds
    rw [value_unknown]
    split_ifs
    · rw [value_one]
    · exact Iff.rfl
  have k1 : ∀ u c, Holds m (eqWord d u c) ↔ m (ix 0 (u, []) c.1 c.2) =
      ∑ r : Fin d, m (ix 0 ([u.headI], []) c.1 r) * m (ix 0 (u.tail, []) r c.2) := fun u c => by
    unfold Holds eqWord
    rw [value_unknown, value_range m (fun r => ix 0 ([u.headI], []) c.1 r) (fun r => ix 0 (u.tail, []) r c.2)]
  have k2 : ∀ t j u, Holds m (eqLoop t j u) ↔ m (ix 0 ([u.headI], []) j j) = 1 + m (ix t ([u.headI], []) 0 0) :=
    fun t j u => by
      unfold Holds eqLoop
      rw [value_unknown, e1]
  have k3 : ∀ ρ c, Holds m (eqRule ρ c) ↔ m (ix 0 (ρ.1, []) c.1 c.2) = m (ix 0 (ρ.2, []) c.1 c.2) + m (ix 1 ρ c.1 c.2) :=
    fun ρ c => by
      unfold Holds eqRule
      rw [value_unknown, e2]
  have k4 : ∀ ρ, Holds m (eqStrict i f ρ) ↔ m (ix 1 ρ i f) * m (ix 4 ρ 0 0) = 1 + m (ix 5 ρ 0 0) := fun ρ => by
    unfold Holds eqStrict
    rw [e3, e1]
  unfold eqns
  constructor
  · intro h
    refine ⟨fun c hc => (k0 c).1 (h _ (List.mem_append_left _ (List.mem_map_of_mem hc))), fun u hu c hc =>
      (k1 u c).1 (h _ ?_), fun u hu => (k2 2 i u).1 (h _ ?_), fun u hu => (k2 3 f u).1 (h _ ?_), fun ρ hρ c hc =>
      (k3 ρ c).1 (h _ ?_), fun ρ hρ hY => (k4 ρ).1 (h _ ?_)⟩
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨u, hu, List.mem_map_of_mem hc⟩))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hu)))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem hu))))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_flatMap.2 ⟨ρ, hρ, List.mem_map_of_mem hc⟩)))))
    · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨ρ, hρ, ?_⟩)))))
      rw [if_neg (fun h' => hY ((memB_iff _ _).1 h'))]
      exact List.mem_singleton_self _
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      exact (k0 c).2 (h0 c hc)
    rcases List.mem_append.1 he with he | he
    · obtain ⟨u, hu, he⟩ := List.mem_flatMap.1 he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      exact (k1 u c).2 (h1 u hu c hc)
    rcases List.mem_append.1 he with he | he
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      exact (k2 2 i u).2 (h2 u hu)
    rcases List.mem_append.1 he with he | he
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 he
      exact (k2 3 f u).2 (h3 u hu)
    rcases List.mem_append.1 he with he | he
    · obtain ⟨ρ, hρ, he⟩ := List.mem_flatMap.1 he
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      exact (k3 ρ c).2 (h4 ρ hρ c hc)
    · obtain ⟨ρ, hρ, he⟩ := List.mem_flatMap.1 he
      split_ifs at he with hY
      · exact absurd he List.not_mem_nil
      · rw [List.mem_singleton.1 he]
        exact (k4 ρ).2 (h5 ρ hρ fun h => hY ((memB_iff _ _).2 h))

/-- An automaton for one step with the end states `i` and `f`. -/
def StepAt (R : Type*) [CommSemiring R] [LinearOrder R] (d : ℕ) (X Y : List (List ℕ × List ℕ)) (i f : ℕ) : Prop :=
  ∃ (A : ℕ → Matrix (Fin d) (Fin d) R) (hi : i < d) (hf : f < d), (∀ a, 1 ≤ A a ⟨i, hi⟩ ⟨i, hi⟩) ∧
    (∀ a, 1 ≤ A a ⟨f, hf⟩ ⟨f, hf⟩) ∧ (∀ ρ ∈ X, EntryLe (matW A ρ.2) (matW A ρ.1)) ∧
      ∀ ρ ∈ X, ρ ∉ Y → matW A ρ.2 ⟨i, hi⟩ ⟨f, hf⟩ < matW A ρ.1 ⟨i, hi⟩ ⟨f, hf⟩

variable [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- A solution of the system gives an automaton. -/
theorem stepAt_of_holds {X Y : List (List ℕ × List ℕ)} {i f : ℕ} (hi : i < d) (hf : f < d) {m : ℕ → R}
    (h : ∀ e ∈ eqns d X Y i f, Holds m e) : StepAt R d X Y i f := by
  classical
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (holds_eqns m X Y i f).1 h
  let A : ℕ → Matrix (Fin d) (Fin d) R := fun a =>
    if ∃ w, a :: w ∈ ends X then Matrix.of fun p q => m (ix 0 ([a], []) p q) else 1
  have hA : ∀ {a : ℕ} {w : List ℕ}, a :: w ∈ ends X → ∀ p q : Fin d, A a p q = m (ix 0 ([a], []) p q) :=
    fun {a w} haw p q => by
      show (if ∃ w, a :: w ∈ ends X then Matrix.of fun p q : Fin d => m (ix 0 ([a], []) p q) else 1) p q = _
      rw [if_pos ⟨w, haw⟩, Matrix.of_apply]
  have hw : ∀ w : List ℕ, w = [] ∨ w ∈ ends X → ∀ p q : Fin d, matW A w p q = m (ix 0 (w, []) p q) := by
    intro w
    induction w with
    | nil =>
      intro _ p q
      rw [matW_nil, Matrix.one_apply, h0 (p, q) (mem_cells.2 ⟨p.2, q.2⟩)]
      exact if_congr Fin.ext_iff rfl rfl
    | cons a w ih =>
      intro hw p q
      have hw : a :: w ∈ ends X := hw.resolve_left (List.cons_ne_nil _ _)
      rw [matW_cons, Matrix.mul_apply, h1 _ hw (p, q) (mem_cells.2 ⟨p.2, q.2⟩)]
      exact Finset.sum_congr rfl fun r _ => by rw [hA hw, ih (tail_mem_ends hw)]; rfl
  have side : ∀ ρ ∈ X, (ρ.1 = [] ∨ ρ.1 ∈ ends X) ∧ (ρ.2 = [] ∨ ρ.2 ∈ ends X) := fun ρ hρ =>
    ⟨(eq_or_ne ρ.1 []).imp_right fun h => List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_left _ (self_mem_sfx h)⟩,
      (eq_or_ne ρ.2 []).imp_right fun h => List.mem_flatMap.2 ⟨ρ, hρ, List.mem_append_right _ (self_mem_sfx h)⟩⟩
  have loop : ∀ {t j : ℕ} (hj : j < d), (∀ u ∈ ends X, m (ix 0 ([u.headI], []) j j) = 1 + m (ix t ([u.headI], []) 0 0)) →
      ∀ a, 1 ≤ A a ⟨j, hj⟩ ⟨j, hj⟩ := by
    intro t j hj hl a
    by_cases ha : ∃ w, a :: w ∈ ends X
    · obtain ⟨w, hw⟩ := ha
      rw [hA hw]
      show 1 ≤ m (ix 0 ([(a :: w).headI], []) j j)
      rw [hl _ hw]
      exact le_self_add
    · show 1 ≤ (if ∃ w, a :: w ∈ ends X then Matrix.of fun p q : Fin d => m (ix 0 ([a], []) p q) else 1) ⟨j, hj⟩ ⟨j, hj⟩
      rw [if_neg ha, Matrix.one_apply_eq]
  refine ⟨A, hi, hf, loop hi h2, loop hf h3, fun ρ hρ p q => ?_, fun ρ hρ hY => ?_⟩
  · rw [hw _ (side ρ hρ).1, hw _ (side ρ hρ).2, h4 ρ hρ (p, q) (mem_cells.2 ⟨p.2, q.2⟩)]
    exact le_self_add
  · rw [hw _ (side ρ hρ).1, hw _ (side ρ hρ).2]
    show m (ix 0 (ρ.2, []) i f) < m (ix 0 (ρ.1, []) i f)
    rw [h4 ρ hρ (i, f) (mem_cells.2 ⟨hi, hf⟩)]
    refine lt_add_of_pos_right _ (pos_iff_ne_zero.2 fun hz => ?_)
    have h6 := h5 ρ hρ hY
    rw [hz, zero_mul] at h6
    have h7 : (1 : R) ≤ 0 := h6 ▸ le_self_add
    exact absurd h7 (not_le.2 zero_lt_one)

/-- The difference of two weights. -/
noncomputable def df (a b : R) : R := by
  classical
  exact if h : b ≤ a then Classical.choose (exists_add_of_le h) else 0

theorem df_spec {a b : R} (h : b ≤ a) : a = b + df a b := by
  unfold df
  rw [dif_pos h]
  exact Classical.choose_spec (exists_add_of_le h)

/-- An automaton gives a solution of the system. -/
theorem holds_of_stepAt [Archimedean R] {X Y : List (List ℕ × List ℕ)} {i f : ℕ} (h : StepAt R d X Y i f) :
    ∃ m : ℕ → R, ∀ e ∈ eqns d X Y i f, Holds m e := by
  classical
  obtain ⟨A, hi, hf, a1, a2, a3, a4⟩ := h
  let en : List ℕ → ℕ → ℕ → R := fun w p q => if h : p < d ∧ q < d then matW A w ⟨p, h.1⟩ ⟨q, h.2⟩ else 0
  have hen : ∀ (w : List ℕ) {p q : ℕ} (hp : p < d) (hq : q < d), en w p q = matW A w ⟨p, hp⟩ ⟨q, hq⟩ := fun w p q hp hq =>
    dif_pos ⟨hp, hq⟩
  have hinv : ∀ z : R, ∃ y : R, 0 < z → 1 ≤ z * y := fun z => by
    by_cases hz : 0 < z
    · obtain ⟨n, hn⟩ := Archimedean.arch 1 hz
      exact ⟨(n : R), fun _ => by rwa [nsmul_eq_mul, mul_comm] at hn⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose iv hiv using hinv
  let G : ℕ × (List ℕ × List ℕ) × ℕ × ℕ → R := fun a =>
    if a.1 = 0 then en a.2.1.1 a.2.2.1 a.2.2.2
    else if a.1 = 1 then df (en a.2.1.1 a.2.2.1 a.2.2.2) (en a.2.1.2 a.2.2.1 a.2.2.2)
    else if a.1 = 2 then df (en a.2.1.1 i i) 1
    else if a.1 = 3 then df (en a.2.1.1 f f) 1
    else if a.1 = 4 then iv (df (en a.2.1.1 i f) (en a.2.1.2 i f))
    else df (df (en a.2.1.1 i f) (en a.2.1.2 i f) * iv (df (en a.2.1.1 i f) (en a.2.1.2 i f))) 1
  let m : ℕ → R := fun n => ((Encodable.decode n : Option (ℕ × (List ℕ × List ℕ) × ℕ × ℕ)).map G).getD 0
  have hm : ∀ t r p q, m (ix t r p q) = G (t, r, p, q) := fun t r p q => by
    show ((Encodable.decode (Encodable.encode (t, r, p, q)) : Option (ℕ × (List ℕ × List ℕ) × ℕ × ℕ)).map G).getD 0 = _
    rw [Encodable.encodek]
    rfl
  have m0 : ∀ r p q, m (ix 0 r p q) = en r.1 p q := fun r p q => (hm 0 r p q).trans (if_pos rfl)
  have m1 : ∀ r p q, m (ix 1 r p q) = df (en r.1 p q) (en r.2 p q) := fun r p q => hm 1 r p q
  have m2 : ∀ r, m (ix 2 r 0 0) = df (en r.1 i i) 1 := fun r => hm 2 r 0 0
  have m3 : ∀ r, m (ix 3 r 0 0) = df (en r.1 f f) 1 := fun r => hm 3 r 0 0
  have m4 : ∀ r, m (ix 4 r 0 0) = iv (df (en r.1 i f) (en r.2 i f)) := fun r => hm 4 r 0 0
  have m5 : ∀ r, m (ix 5 r 0 0) = df (df (en r.1 i f) (en r.2 i f) * iv (df (en r.1 i f) (en r.2 i f))) 1 := fun r =>
    hm 5 r 0 0
  refine ⟨m, (holds_eqns m X Y i f).2 ⟨fun c hc => ?_, fun u hu c hc => ?_, fun u _ => ?_, fun u _ => ?_,
    fun ρ hρ c hc => ?_, fun ρ hρ hY => ?_⟩⟩
  · obtain ⟨hp, hq⟩ := mem_cells.1 hc
    rw [m0, hen _ hp hq, matW_nil, Matrix.one_apply]
    exact if_congr Fin.mk_eq_mk rfl rfl
  · obtain ⟨hp, hq⟩ := mem_cells.1 hc
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil (ne_nil_of_mem_ends hu)
    rw [m0, hen _ hp hq, matW_cons, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [m0, m0]
    show _ = en [a] c.1 r * en w r c.2
    rw [hen _ hp r.2, hen _ r.2 hq, matW_single]
  · rw [m0, m2]
    refine df_spec ?_
    show 1 ≤ en [u.headI] i i
    rw [hen _ hi hi, matW_single]
    exact a1 _
  · rw [m0, m3]
    refine df_spec ?_
    show 1 ≤ en [u.headI] f f
    rw [hen _ hf hf, matW_single]
    exact a2 _
  · obtain ⟨hp, hq⟩ := mem_cells.1 hc
    rw [m0, m0, m1]
    refine df_spec ?_
    rw [hen _ hp hq, hen _ hp hq]
    exact a3 ρ hρ _ _
  · rw [m1, m4, m5]
    refine df_spec (hiv _ (pos_iff_ne_zero.2 fun hz => ?_))
    have h1 := a4 ρ hρ hY
    have h2 : en ρ.1 i f = en ρ.2 i f + df (en ρ.1 i f) (en ρ.2 i f) := df_spec (by
      rw [hen _ hi hf, hen _ hi hf]
      exact h1.le)
    rw [hz, add_zero, hen _ hi hf, hen _ hi hf] at h2
    exact absurd h2 h1.ne'

/-- **One step.** An automaton with fixed end states exists if and only if the system has a solution. -/
theorem step_eqns [Archimedean R] {X Y : List (List ℕ × List ℕ)} {i f : ℕ} (hi : i < d) (hf : f < d) :
    StepAt R d X Y i f ↔ ∃ m : ℕ → R, Holds m (allE (eqns d X Y i f)) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := holds_of_stepAt h
    exact ⟨m, (holds_allE _ _).2 hm⟩
  · rintro ⟨m, hm⟩
    exact stepAt_of_holds hi hf ((holds_allE _ _).1 hm)

end OneStep

/-! ## The map to the equations is primitive recursive -/

section Maps

variable {α : Type*} [Primcodable α]

theorem ix_primrec (t : ℕ) {r : α → List ℕ × List ℕ} {p q : α → ℕ} (hr : Primrec r) (hp : Primrec p) (hq : Primrec q) :
    Primrec fun a => ix t (r a) (p a) (q a) :=
  Primrec.encode.comp (Primrec.pair (Primrec.const t) (Primrec.pair hr (Primrec.pair hp hq)))

theorem mono_primrec {x : α → ℕ} (hx : Primrec x) : Primrec fun a => [x a] := Primrec.list_cons.comp hx (Primrec.const [])

theorem poly_primrec {w : α → List ℕ} (hw : Primrec w) : Primrec fun a => [w a] :=
  Primrec.list_cons.comp hw (Primrec.const [])

theorem poly2_primrec {w v : α → List ℕ} (hw : Primrec w) (hv : Primrec v) : Primrec fun a => [w a, v a] :=
  Primrec.list_cons.comp hw (poly_primrec hv)

theorem word_primrec {w : α → List ℕ} (hw : Primrec w) : Primrec fun a => ((w a, []) : List ℕ × List ℕ) :=
  Primrec.pair hw (Primrec.const [])

theorem ends_primrec : Primrec ends :=
  Primrec.list_flatMap Primrec.id (Primrec.list_append.comp (sfx_primrec.comp (Primrec.fst.comp Primrec.snd))
    (sfx_primrec.comp (Primrec.snd.comp Primrec.snd))).to₂

theorem eqWord_primrec (d : ℕ) : Primrec₂ (eqWord d) := by
  have u : Primrec fun a : List ℕ × ℕ × ℕ => a.1 := Primrec.fst
  have p : Primrec fun a : List ℕ × ℕ × ℕ => a.2.1 := Primrec.fst.comp Primrec.snd
  have q : Primrec fun a : List ℕ × ℕ × ℕ => a.2.2 := Primrec.snd.comp Primrec.snd
  have r : Primrec fun b : (List ℕ × ℕ × ℕ) × ℕ => b.2 := Primrec.snd
  have hd : Primrec fun b : (List ℕ × ℕ × ℕ) × ℕ => [b.1.1.headI] := mono_primrec (Primrec.list_headI.comp (u.comp Primrec.fst))
  have tl : Primrec fun b : (List ℕ × ℕ × ℕ) × ℕ => b.1.1.tail := Primrec.list_tail.comp (u.comp Primrec.fst)
  exact Primrec.pair (poly_primrec (mono_primrec (ix_primrec 0 (word_primrec u) p q)))
    (Primrec.list_map (Primrec.const (List.range d))
      (Primrec.list_cons.comp (ix_primrec 0 (word_primrec hd) (p.comp Primrec.fst) r)
        (mono_primrec (ix_primrec 0 (word_primrec tl) r (q.comp Primrec.fst)))).to₂)

theorem eqLoop_primrec (t : ℕ) : Primrec₂ (eqLoop t) := by
  have hd : Primrec fun a : ℕ × List ℕ => [a.2.headI] := mono_primrec (Primrec.list_headI.comp Primrec.snd)
  exact Primrec.pair (poly_primrec (mono_primrec (ix_primrec 0 (word_primrec hd) Primrec.fst Primrec.fst)))
    (poly2_primrec (Primrec.const []) (mono_primrec (ix_primrec t (word_primrec hd) (Primrec.const 0) (Primrec.const 0))))

theorem eqRule_primrec : Primrec₂ eqRule := by
  have r : Primrec fun a : (List ℕ × List ℕ) × ℕ × ℕ => a.1 := Primrec.fst
  have p : Primrec fun a : (List ℕ × List ℕ) × ℕ × ℕ => a.2.1 := Primrec.fst.comp Primrec.snd
  have q : Primrec fun a : (List ℕ × List ℕ) × ℕ × ℕ => a.2.2 := Primrec.snd.comp Primrec.snd
  exact Primrec.pair (poly_primrec (mono_primrec (ix_primrec 0 (word_primrec (Primrec.fst.comp r)) p q)))
    (poly2_primrec (mono_primrec (ix_primrec 0 (word_primrec (Primrec.snd.comp r)) p q))
      (mono_primrec (ix_primrec 1 r p q)))

theorem eqStrict_primrec : Primrec fun a : (ℕ × ℕ) × (List ℕ × List ℕ) => eqStrict a.1.1 a.1.2 a.2 := by
  have r : Primrec fun a : (ℕ × ℕ) × (List ℕ × List ℕ) => a.2 := Primrec.snd
  exact Primrec.pair (poly_primrec (Primrec.list_cons.comp
      (ix_primrec 1 r (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
      (mono_primrec (ix_primrec 4 r (Primrec.const 0) (Primrec.const 0)))))
    (poly2_primrec (Primrec.const []) (mono_primrec (ix_primrec 5 r (Primrec.const 0) (Primrec.const 0))))

theorem eqns_primrec (d : ℕ) : Primrec
    fun a : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ × ℕ => eqns d a.1.1 a.1.2 a.2.1 a.2.2 := by
  have x : Primrec fun a : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ × ℕ => a.1.1 :=
    Primrec.fst.comp Primrec.fst
  have y : Primrec fun a : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ × ℕ => a.1.2 :=
    Primrec.snd.comp Primrec.fst
  have i : Primrec fun a : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ × ℕ => a.2.1 :=
    Primrec.fst.comp Primrec.snd
  have f : Primrec fun a : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ × ℕ => a.2.2 :=
    Primrec.snd.comp Primrec.snd
  have en := ends_primrec.comp x
  refine Primrec.list_append.comp (Primrec.const (eqNil d)) (Primrec.list_append.comp
    (Primrec.list_flatMap en (Primrec.list_map (Primrec.const (cells d))
      ((eqWord_primrec d).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)
    (Primrec.list_append.comp (Primrec.list_map en ((eqLoop_primrec 2).comp (i.comp Primrec.fst) Primrec.snd).to₂)
      (Primrec.list_append.comp (Primrec.list_map en ((eqLoop_primrec 3).comp (f.comp Primrec.fst) Primrec.snd).to₂)
        (Primrec.list_append.comp (Primrec.list_flatMap x (Primrec.list_map (Primrec.const (cells d))
          (eqRule_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)
          (Primrec.list_flatMap x (Primrec.ite (bool_pred (memB_primrec.comp Primrec.snd (y.comp Primrec.fst))) (Primrec.const [])
            (Primrec.list_cons.comp (eqStrict_primrec.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
              (Primrec.const []))).to₂)))))

end Maps

/-! ## The levels -/

section Levels

variable {R : Type*} [CommSemiring R] [LinearOrder R]

theorem step_iff_at {d : ℕ} {X Y : List (List ℕ × List ℕ)} :
    Step R d X Y ↔ Y ⊆ X ∧ ∃ c ∈ cells d, StepAt R d X Y c.1 c.2 := by
  constructor
  · rintro ⟨h, A, i, f, a, b, c, e⟩
    exact ⟨h, (i, f), mem_cells.2 ⟨i.2, f.2⟩, A, i.2, f.2, a, b, c, e⟩
  · rintro ⟨h, c, _, A, hi, hf, a, b, c', e⟩
    exact ⟨h, A, ⟨c.1, hi⟩, ⟨c.2, hf⟩, a, b, c', e⟩

theorem Step.same_left {d : ℕ} {X X' Y : List (List ℕ × List ℕ)} (h : Step R d X Y) (h1 : X ⊆ X') (h2 : X' ⊆ X) :
    Step R d X' Y := by
  obtain ⟨h0, A, i, f, a, b, c, e⟩ := h
  exact ⟨List.Subset.trans h0 h1, A, i, f, a, b, fun ρ hρ => c ρ (h2 hρ), fun ρ hρ => e ρ (h2 hρ)⟩

theorem Steps.same_left {d s : ℕ} {X X' Y : List (List ℕ × List ℕ)} (h : Steps R d s X Y) (h1 : X ⊆ X') (h2 : X' ⊆ X) :
    Steps R d s X' Y := by
  cases s with
  | zero => exact ⟨List.Subset.trans h2 h.1, List.Subset.trans h.2 h1⟩
  | succ s =>
    obtain ⟨Z, h3, h4⟩ := h
    exact ⟨Z, h3.same_left h1 h2, h4⟩

/-- A proof that removes a single rule contains one step that removes this rule. -/
theorem Steps.single {d : ℕ} {ρ : List ℕ × List ℕ} {Y : List (List ℕ × List ℕ)} (h0 : ρ ∉ Y) : ∀ {s : ℕ}
    {X : List (List ℕ × List ℕ)}, ρ ∈ X → (∀ σ ∈ X, σ = ρ ∨ σ ∈ Y) → Steps R d s X Y → Step R d X Y
  | 0, _, h1, _, h => absurd (h.1 h1) h0
  | s + 1, X, h1, h2, ⟨Z, h3, h4⟩ => by
    by_cases hZ : ρ ∈ Z
    · refine (Steps.single h0 hZ (fun σ hσ => h2 σ (h3.1 hσ)) h4).same_left h3.1 fun σ hσ => ?_
      rcases h2 σ hσ with rfl | h
      · exact hZ
      · exact h4.sub h
    · obtain ⟨h5, A, i, f, a, b, c, e⟩ := h3
      refine ⟨List.Subset.trans h4.sub h5, A, i, f, a, b, c, fun σ hσ hY => ?_⟩
      rcases h2 σ hσ with rfl | h
      · exact e σ hσ hZ
      · exact absurd h hY

/-- The systems between two steps can be chosen from a finite list. -/
theorem steps_succ_iff {d s : ℕ} {X Y : List (List ℕ × List ℕ)} :
    Steps R d (s + 1) X Y ↔ ∃ Z ∈ subs X, Step R d X Z ∧ Steps R d s Z Y := by
  constructor
  · rintro ⟨Z, h1, h2⟩
    have m1 : ∀ ρ, ρ ∈ X.filter (fun ρ => decide (ρ ∈ Z)) ↔ ρ ∈ Z := fun ρ => by
      rw [List.mem_filter, decide_eq_true_iff]
      exact ⟨fun h => h.2, fun h => ⟨h1.1 h, h⟩⟩
    refine ⟨_, filter_mem_subs (fun ρ => decide (ρ ∈ Z)) X, ?_, h2.same_left (fun ρ h => (m1 ρ).2 h) fun ρ h => (m1 ρ).1 h⟩
    obtain ⟨h0, A, i, f, a, b, c, e⟩ := h1
    exact ⟨fun ρ h => h0 ((m1 ρ).1 h), A, i, f, a, b, c, fun ρ hρ h => e ρ hρ fun h' => h ((m1 ρ).2 h')⟩
  · rintro ⟨Z, _, h1, h2⟩
    exact ⟨Z, h1, h2⟩

variable [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

theorem sub_red {α : Type*} [Primcodable α] {f g : α → List (List ℕ × List ℕ)} (hf : Primrec f) (hg : Primrec g) :
    Red R fun a => f a ⊆ g a := by
  exact (Red.of_decidable (bool_pred (subB_primrec.comp hf hg))).of_iff fun a => (subB_iff _ _).symm

variable [Archimedean R]

/-- **One step.** -/
theorem step_red (d : ℕ) : Red R fun q : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) => Step R d q.1 q.2 := by
  have h1 : Red R fun a : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ × ℕ =>
      (a.2.1 < d ∧ a.2.2 < d) ∧ ∃ m : ℕ → R, Holds m (allE (eqns d a.1.1 a.1.2 a.2.1 a.2.2)) := by
    exact ((Red.of_decidable (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.const d))).and
      (Red.of_decidable (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) (Primrec.const d)))).and
        ⟨_, allE_primrec.comp (eqns_primrec d), fun _ => Iff.rfl⟩
  have h2 : Red R fun a : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × ℕ × ℕ =>
      StepAt R d a.1.1 a.1.2 a.2.1 a.2.2 := h1.of_iff fun a =>
    ⟨fun h => ⟨⟨h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩,
      (step_eqns h.choose_spec.choose h.choose_spec.choose_spec.choose).1 h⟩, fun h => (step_eqns h.1.1 h.1.2).2 h.2⟩
  exact ((sub_red Primrec.snd Primrec.fst).and (h2.exists_mem (Primrec.const (cells d)))).of_iff fun q => step_iff_at

/-- **The reduction.** Each level is reducible to the solvability of equations between two polynomials with natural
coefficients in the weights. -/
theorem steps_red (d : ℕ) : ∀ s, Red R fun q : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) => Steps R d s q.1 q.2
  | 0 => (sub_red Primrec.fst Primrec.snd).and (sub_red Primrec.snd Primrec.fst)
  | s + 1 => by
    have h1 : Red R fun a : (List (List ℕ × List ℕ) × List (List ℕ × List ℕ)) × List (List ℕ × List ℕ) =>
        Step R d a.1.1 a.2 ∧ Steps R d s a.2 a.1.2 :=
      ((step_red d).comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).and
        ((steps_red d s).comp (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))
    exact (h1.exists_mem (subs_primrec.comp Primrec.fst)).of_iff fun q => steps_succ_iff

/-- **The equivalence.** For `d ≥ 2` states and `s ≥ 1` steps the level over the weights `R` is many-one equivalent to
the solvability of equations between two polynomials with natural coefficients in `R`. -/
theorem steps_equiv {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) : ManyOneEquiv (Solvable R)
    fun q : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) => Steps R d s q.1 q.2 :=
  ⟨solvable_reduces R hd hs, (steps_red d s).manyOne⟩

/-- **Systems.** The class of the systems with a proof with `d ≥ 2` states and `s ≥ 1` steps over `R` is many-one equivalent
to the solvability of equations in `R`. -/
theorem systems_equiv {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) : ManyOneEquiv (Solvable R)
    fun X : List (List ℕ × List ℕ) => Steps R d s X [] :=
  ⟨solvable_reduces_systems R hd hs, ((steps_red d s).comp (Primrec.pair Primrec.id (Primrec.const []))).manyOne⟩

/-- All levels with at least two states and at least one step are many-one equivalent to each other. -/
theorem levels_equiv {d s d' s' : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) (hd' : 2 ≤ d') (hs' : 1 ≤ s') :
    ManyOneEquiv (fun q : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) => Steps R d s q.1 q.2)
      fun q : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) => Steps R d' s' q.1 q.2 :=
  (steps_equiv hd hs).symm.trans (steps_equiv hd' hs')

/-- A level with `d ≥ 2` and `s ≥ 1` is decidable if and only if the solvability of equations in the weights is. -/
theorem computable_level_iff {d s : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    ((ComputablePred fun q : List (List ℕ × List ℕ) × List (List ℕ × List ℕ) => Steps R d s q.1 q.2) ↔
      ComputablePred (Solvable R)) ∧
    ((ComputablePred fun X : List (List ℕ × List ℕ) => Steps R d s X []) ↔ ComputablePred (Solvable R)) :=
  ⟨⟨ComputablePred.computable_of_manyOneReducible (steps_equiv hd hs).1,
    ComputablePred.computable_of_manyOneReducible (steps_equiv hd hs).2⟩,
    ComputablePred.computable_of_manyOneReducible (systems_equiv hd hs).1,
    ComputablePred.computable_of_manyOneReducible (systems_equiv hd hs).2⟩

end Levels

end ObservationBoundary.Meta.MatrixTermination.Levels
