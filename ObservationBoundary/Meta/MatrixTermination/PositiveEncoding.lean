/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import Mathlib.NumberTheory.Dioph
import ObservationBoundary.Meta.MatrixTermination.GivenInterpretation

set_option autoImplicit false

/-!
# A fixed equation over positive variables

The first two indices hold the input
power and the number two. Every other index represents a natural witness plus one.
The finite support lemma also covers auxiliary types without a chosen numbering.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

abbrev EquationCode := List (List ℕ) × List (List ℕ)

/-- A polynomial mentions only finitely many auxiliary coordinates. -/
theorem finite_support {α : Type} (p : _root_.Poly α) :
    ∃ S : Finset α, ∀ x y : α → ℕ, (∀ a ∈ S, x a = y a) → p x = p y := by
  classical
  induction p using _root_.Poly.induction with
  | H1 i =>
    exact ⟨{i}, fun _ _ h => congrArg Nat.cast (h i (Finset.mem_singleton_self _))⟩
  | H2 n => exact ⟨∅, fun _ _ _ => rfl⟩
  | H3 f g hf hg =>
    obtain ⟨S,hS⟩ := hf
    obtain ⟨T,hT⟩ := hg
    refine ⟨S ∪ T, fun x y h => ?_⟩
    exact congrArg₂ (· - ·) (hS x y fun i hi => h i (Finset.mem_union_left _ hi))
      (hT x y fun i hi => h i (Finset.mem_union_right _ hi))
  | H4 f g hf hg =>
    obtain ⟨S,hS⟩ := hf
    obtain ⟨T,hT⟩ := hg
    refine ⟨S ∪ T, fun x y h => ?_⟩
    exact congrArg₂ (· * ·) (hS x y fun i hi => h i (Finset.mem_union_left _ hi))
      (hT x y fun i hi => h i (Finset.mem_union_right _ hi))

def decodeWitness {β : Type} (ι : β → ℕ) (m : ℕ → ℕ) : Unit ⊕ β → ℕ :=
  Sum.elim (fun _ => m 0) (fun i => m (ι i) - 1)

def difference (p : EquationCode) (m : ℕ → ℕ) : ℤ :=
  ((value m p.1 : ℕ) : ℤ) - ((value m p.2 : ℕ) : ℤ)

theorem constant_value (n : ℕ) (m : ℕ → ℕ) : value m (List.replicate n []) = n := by
  simp [value]

theorem signed_encoding {β : Type} (ι : β → ℕ) (p : _root_.Poly (Unit ⊕ β)) :
    ∃ q : EquationCode, ∀ m : ℕ → ℕ, (∀ k, 1 ≤ m k) →
      difference q m = p (decodeWitness ι m) := by
  induction p using _root_.Poly.induction with
  | H1 i =>
    cases i with
    | inl a =>
      refine ⟨([[0]], []), fun m _ => ?_⟩
      simp [difference, value, _root_.Poly.proj_apply, decodeWitness]
    | inr b =>
      refine ⟨([[ι b]], [[]]), fun m hm => ?_⟩
      simp [difference, value, _root_.Poly.proj_apply, decodeWitness, Nat.cast_sub (hm (ι b))]
  | H2 z =>
    refine ⟨(List.replicate z.toNat [], List.replicate (-z).toNat []), fun m _ => ?_⟩
    simp only [difference, constant_value, _root_.Poly.const_apply]
    omega
  | H3 f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨(a.1 ++ b.2, a.2 ++ b.1), fun m hm => ?_⟩
    rw [_root_.Poly.sub_apply, ← ha m hm, ← hb m hm]
    simp only [difference, value_append, Nat.cast_add]
    ring
  | H4 f g hf hg =>
    obtain ⟨a,ha⟩ := hf
    obtain ⟨b,hb⟩ := hg
    refine ⟨(mulP a.1 b.1 ++ mulP a.2 b.2, mulP a.1 b.2 ++ mulP a.2 b.1), fun m hm => ?_⟩
    rw [_root_.Poly.mul_apply, ← ha m hm, ← hb m hm]
    simp only [difference, value_append, value_mulP, Nat.cast_add, Nat.cast_mul]
    ring

/-- One equation suffices for all inputs of a given predicate. -/
def Represents (R : ℕ → Prop) (p : EquationCode) : Prop :=
  ∀ n, R n ↔ ∃ m : ℕ → ℕ, (∀ k, 1 ≤ m k) ∧ m 0 = 2^n ∧ m 1 = 2 ∧
    value m p.1 = value m p.2

theorem positive_equation {R : ℕ → Prop}
    (h : Dioph {v : Unit → ℕ | ∃ n, v () = 2^n ∧ R n}) :
    ∃ p, Represents R p := by
  classical
  obtain ⟨β,f,hf⟩ := h
  obtain ⟨S,hS⟩ := finite_support f
  let e := Fintype.equivFin (↥S)
  let ι (b : β) : ℕ := if h : Sum.inr b ∈ S then (e ⟨.inr b,h⟩).val + 2 else 2
  obtain ⟨p,hp⟩ := signed_encoding ι f
  refine ⟨p, fun n => ?_⟩
  have hiff : (∃ z, (2:ℕ)^n = 2^z ∧ R z) ↔ ∃ t, f (Sum.elim (fun _ => 2^n) t) = 0 :=
    hf (fun _ => 2^n)
  constructor
  · intro hR
    obtain ⟨t,ht⟩ := hiff.mp ⟨n,rfl,hR⟩
    let v : Unit ⊕ β → ℕ := Sum.elim (fun _ => 2^n) t
    let w (j : ℕ) : ℕ :=
      if hj : j < Fintype.card (↥S) then v (e.symm ⟨j,hj⟩).val + 1 else 1
    let m : ℕ → ℕ
      | 0 => 2^n
      | 1 => 2
      | j + 2 => w j
    have hm : ∀ k, 1 ≤ m k := by
      intro k
      rcases k with _|k
      · exact Nat.one_le_iff_ne_zero.mpr (by change (2:ℕ)^n ≠ 0; positivity)
      rcases k with _|j
      · exact one_le_two
      · change 1 ≤ w j
        unfold w
        split <;> omega
    have eq : f (decodeWitness ι m) = f v := by
      apply hS
      rintro (a|b) ha
      · rfl
      · change m (ι b) - 1 = v (.inr b)
        have e1 : ι b = (e ⟨.inr b,ha⟩).val + 2 := dif_pos ha
        rw [e1]
        change w (e ⟨.inr b,ha⟩).val - 1 = v (.inr b)
        unfold w
        rw [dif_pos (e ⟨.inr b,ha⟩).isLt]
        change v (e.symm (e ⟨.inr b,ha⟩)).val + 1 - 1 = _
        rw [e.symm_apply_apply]
        rfl
    refine ⟨m,hm,rfl,rfl,?_⟩
    have hz : difference p m = 0 := (hp m hm).trans (eq.trans ht)
    unfold difference at hz
    omega
  · rintro ⟨m,hm,h0,_,he⟩
    have hz : f (decodeWitness ι m) = 0 := by
      rw [← hp m hm, difference, he, sub_self]
    unfold decodeWitness at hz
    rw [h0] at hz
    obtain ⟨z,heq,hz⟩ := hiff.mpr ⟨_,hz⟩
    have enz : n = z := (pow_right_strictMono₀ (one_lt_two : (1:ℕ) < 2)).injective heq
    exact enz.symm ▸ hz

/-- A sum of two squared differences represents the conjunction of two equations. -/
def together (p q : EquationCode) : EquationCode :=
  (mulP p.1 p.1 ++ mulP p.2 p.2 ++ (mulP q.1 q.1 ++ mulP q.2 q.2),
   mulP p.1 p.2 ++ mulP p.1 p.2 ++ (mulP q.1 q.2 ++ mulP q.1 q.2))

theorem together_eq (p q : EquationCode) (m : ℕ → ℕ) :
    value m (together p q).1 = value m (together p q).2 ↔
    value m p.1 = value m p.2 ∧ value m q.1 = value m q.2 := by
  simp only [together, value_append, value_mulP]
  have key (x y : ℕ) : x*y + x*y ≤ x*x + y*y := by
    by_cases h : x = y
    · subst y
      exact le_rfl
    exact ((square_lt x y).mpr h).le
  constructor
  · intro h
    have hp := key (value m p.1) (value m p.2)
    have hq := key (value m q.1) (value m q.2)
    constructor
    · by_contra ne
      have := (square_lt _ _).mpr ne
      omega
    · by_contra ne
      have := (square_lt _ _).mpr ne
      omega
  · rintro ⟨hp,hq⟩
    rw [hp,hq]

theorem together_primrec : Primrec₂ together := by
  have A : Primrec fun t : EquationCode × EquationCode => t.1.1 := Primrec.fst.comp Primrec.fst
  have B : Primrec fun t : EquationCode × EquationCode => t.1.2 := Primrec.snd.comp Primrec.fst
  have C : Primrec fun t : EquationCode × EquationCode => t.2.1 := Primrec.fst.comp Primrec.snd
  have D : Primrec fun t : EquationCode × EquationCode => t.2.2 := Primrec.snd.comp Primrec.snd
  exact (Primrec.pair
    (Primrec.list_append.comp
      (Primrec.list_append.comp (mulP_flat_primrec.comp A A) (mulP_flat_primrec.comp B B))
      (Primrec.list_append.comp (mulP_flat_primrec.comp C C) (mulP_flat_primrec.comp D D)))
    (Primrec.list_append.comp
      (Primrec.list_append.comp (mulP_flat_primrec.comp A B) (mulP_flat_primrec.comp A B))
      (Primrec.list_append.comp (mulP_flat_primrec.comp C D) (mulP_flat_primrec.comp C D)))).to₂

def specialize (p : EquationCode) (n : ℕ) : EquationCode :=
  together p (together ([[0]], [List.replicate n 1]) ([[1]], [[],[]]))

theorem replicate_primrec (a : ℕ) : Primrec fun n => List.replicate n a :=
  (Primrec.list_map Primrec.list_range (Primrec.const a).to₂).of_eq fun n => by
    rw [List.map_const', List.length_range]

theorem specialize_primrec (p : EquationCode) : Primrec (specialize p) :=
  together_primrec.comp (Primrec.const p) (together_primrec.comp
    (Primrec.pair (Primrec.const [[0]]) (Primrec.list_cons.comp (replicate_primrec 1)
      (Primrec.const []))) (Primrec.const ([[1]], [[],[]])))

theorem represents_iff {R : ℕ → Prop} {p : EquationCode} (hp : Represents R p) (n : ℕ) :
    R n ↔ SolvablePos ℕ (specialize p n) := by
  rw [hp n]
  unfold SolvablePos specialize
  simp only [together_eq, value_unknown]
  have w : ∀ m : ℕ → ℕ, value m [List.replicate n 1] = m 1 ^ n := by
    intro m
    simp [value, List.map_replicate, List.prod_replicate]
  have t : ∀ m : ℕ → ℕ, value m [[],[]] = 2 := by intro m; simp [value]
  simp only [w,t]
  constructor
  · rintro ⟨m,hm,h0,h1,h⟩
    exact ⟨m,hm,h,by rw [h1,h0],h1⟩
  · rintro ⟨m,hm,h,h0,h1⟩
    exact ⟨m,hm,by rw [h0,h1],h1,h⟩

end ObservationBoundary.Meta.MatrixTermination.Problem28
