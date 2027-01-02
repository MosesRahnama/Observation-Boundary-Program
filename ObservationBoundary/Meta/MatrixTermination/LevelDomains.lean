/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelTower
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Data.NNReal.Basic
import Mathlib.RingTheory.Algebraic.Integral

set_option autoImplicit false

/-!
# The weight domains, and the levels of automata with one state

A strictly monotone homomorphism between two weight domains carries each proof to the larger domain (`Steps.map`). So the
inclusions between the levels of two weight domains depend on the numbers of states and steps alone
(`steps_subset_iff_of`). The nonnegative real algebraic numbers are such a domain (`algNN`), between the nonnegative
rational and the nonnegative real numbers, and they prove more than the rational numbers for each `d ≥ 2` (`alg_level`).

For automata with one state each proof with several steps gives a proof with one step (`one_state`). Hence the level with
`d ≥ 1` states and `s ≥ 1` steps is inhabited if and only if `d ≥ 2` or `s = 1` (`inhabited_iff`).

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix
open scoped NNReal

/-! ## A larger weight domain -/

section Map

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

theorem matW_map {d : ℕ} (φ : R →+* S) (A : ℕ → Matrix (Fin d) (Fin d) R) (w : List ℕ) :
    matW (fun y => (A y).map φ) w = (matW A w).map φ := by
  induction w with
  | nil => rw [matW_nil, matW_nil, Matrix.map_one φ (map_zero φ) (map_one φ)]
  | cons y w ih => rw [matW_cons, matW_cons, ih, Matrix.map_mul]

variable [LinearOrder R] [LinearOrder S]

/-- A strictly monotone homomorphism of the weights carries a step to the larger weights. -/
theorem Step.map (φ : R →+* S) (hφ : StrictMono φ) {d : ℕ} {X Y : List (List ℕ × List ℕ)} (h : Step R d X Y) :
    Step S d X Y := by
  obtain ⟨h0, A, i, f, a, b, c, e⟩ := h
  refine ⟨h0, fun y => (A y).map φ, i, f, fun y => ?_, fun y => ?_, fun ρ hρ p q => ?_, fun ρ hρ hY => ?_⟩
  · show 1 ≤ φ (A y i i)
    rw [← map_one φ]
    exact hφ.monotone (a y)
  · show 1 ≤ φ (A y f f)
    rw [← map_one φ]
    exact hφ.monotone (b y)
  · rw [matW_map, matW_map, Matrix.map_apply, Matrix.map_apply]
    exact hφ.monotone (c ρ hρ p q)
  · rw [matW_map, matW_map, Matrix.map_apply, Matrix.map_apply]
    exact hφ (e ρ hρ hY)

theorem Steps.map (φ : R →+* S) (hφ : StrictMono φ) {d : ℕ} : ∀ {s : ℕ} {X Y : List (List ℕ × List ℕ)},
    Steps R d s X Y → Steps S d s X Y
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨Z, h1, h2⟩ => ⟨Z, h1.map φ hφ, h2.map φ hφ⟩

end Map

/-- **The inclusions between the levels of two weight domains.** The weights `R` are a part of the weights `S`. -/
theorem steps_subset_iff_of {R S : Type} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [CommSemiring S] [LinearOrder S] [IsStrictOrderedRing S] [CanonicallyOrderedAdd S]
    [Archimedean S] (φ : R →+* S) (hφ : StrictMono φ) {d s d' s' : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s) :
    (∀ X Y : List (List ℕ × List ℕ), Steps R d s X Y → Steps S d' s' X Y) ↔ d ≤ d' ∧ s ≤ s' := by
  refine ⟨fun h => ?_, fun h X Y h1 => (h1.map φ hφ).mono (by omega) h.1 h.2⟩
  by_contra hn
  obtain ⟨X, h1, h2⟩ := steps_not_subset hd hs hn
  exact h2 S (h X [] h1.cast)

/-! ## The nonnegative real algebraic numbers -/

section Algebraic

/-- The nonnegative real algebraic numbers. -/
def algNN : Subsemiring ℝ≥0 where
  carrier := {x | IsAlgebraic ℚ (x : ℝ)}
  mul_mem' := fun {a b} ha hb => by
    show IsAlgebraic ℚ ((a * b : ℝ≥0) : ℝ)
    rw [NNReal.coe_mul]
    exact IsAlgebraic.mul ha hb
  one_mem' := by
    show IsAlgebraic ℚ ((1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_one]
    exact isAlgebraic_one
  add_mem' := fun {a b} ha hb => by
    show IsAlgebraic ℚ ((a + b : ℝ≥0) : ℝ)
    rw [NNReal.coe_add]
    exact IsAlgebraic.add ha hb
  zero_mem' := by
    show IsAlgebraic ℚ ((0 : ℝ≥0) : ℝ)
    rw [NNReal.coe_zero]
    exact isAlgebraic_zero

instance : CanonicallyOrderedAdd algNN where
  exists_add_of_le := fun {a b} h => ⟨⟨b.1 - a.1, by
    show IsAlgebraic ℚ ((b.1 - a.1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_sub h]
    exact IsAlgebraic.sub b.2 a.2⟩, Subtype.ext (add_tsub_cancel_of_le (show a.1 ≤ b.1 from h)).symm⟩
  le_self_add := fun a b => show a.1 ≤ a.1 + b.1 from le_self_add

instance : Archimedean algNN := ⟨fun x y hy => by
  obtain ⟨n, hn⟩ := Archimedean.arch x.1 (show (0 : ℝ≥0) < y.1 from hy)
  refine ⟨n, show x.1 ≤ (n • y).1 from ?_⟩
  rwa [AddSubmonoidClass.coe_nsmul]⟩

theorem subtype_strictMono : StrictMono algNN.subtype := fun _ _ h => h

/-- The nonnegative rational numbers as algebraic numbers. -/
noncomputable def ratAlg : ℚ≥0 →+* algNN := (algebraMap ℚ≥0 ℝ≥0).codRestrict algNN fun x => by
  show IsAlgebraic ℚ ((algebraMap ℚ≥0 ℝ≥0 x : ℝ≥0) : ℝ)
  have h : ((algebraMap ℚ≥0 ℝ≥0 x : ℝ≥0) : ℝ) = algebraMap ℚ ℝ (x : ℚ) := by
    simp only [eq_nnratCast, eq_ratCast, NNRat.cast_def]
    push_cast
    rfl
  rw [h]
  exact isAlgebraic_algebraMap _

theorem ratAlg_strictMono : StrictMono ratAlg := fun a b h => by
  show algebraMap ℚ≥0 ℝ≥0 a < algebraMap ℚ≥0 ℝ≥0 b
  simpa using h

/-- For each `d ≥ 2` some system has a strictly compatible automaton with `d` states and nonnegative real algebraic
weights, and no proof with `d` states and rational weights for any number of steps. -/
theorem alg_level {d : ℕ} (hd : 2 ≤ d) : ∃ X : List (List ℕ × List ℕ), Step algNN d X [] ∧
    ∀ s, ¬ Steps ℚ≥0 d s X [] := by
  have h2 : NNReal.sqrt 2 * NNReal.sqrt 2 = 2 := NNReal.mul_self_sqrt 2
  have h3 : IsAlgebraic ℚ ((NNReal.sqrt 2 : ℝ≥0) : ℝ) := by
    refine IsAlgebraic.of_pow (n := 2) two_pos ?_
    rw [pow_two, ← NNReal.coe_mul, h2]
    have h4 := isAlgebraic_algebraMap (R := ℚ) (A := ℝ) 2
    simpa using h4
  refine root_level (x := (⟨NNReal.sqrt 2, h3⟩ : algNN)) (Subtype.ext ?_) hd
  show NNReal.sqrt 2 * NNReal.sqrt 2 = 1 + 1
  rw [h2, one_add_one_eq_two]

end Algebraic

/-! ## Automata with one state -/

section OneState

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R]

/-- For `0 < a < b` the powers of `b` exceed each multiple of the powers of `a` from some exponent on. -/
theorem pow_gap {a b : R} (ha : 0 < a) (h : a < b) (K : R) : ∃ n : ℕ, ∀ m, n ≤ m → K * a ^ m < b ^ m := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h.le
  have hδ : 0 < δ := pos_iff_ne_zero.2 fun h0 => by
    rw [h0, add_zero] at h
    exact lt_irrefl _ h
  have hb : 0 < a + δ := ha.trans h
  obtain ⟨m, hm⟩ := Archimedean.arch a hδ
  have key : ∀ k : ℕ, a ^ k * (a + k • δ) ≤ (a + δ) ^ k * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a ^ (k + 1) * (a + (k + 1) • δ) ≤ (a + δ) * (a ^ k * (a + k • δ)) := by
            refine le_iff_exists_add.2 ⟨δ * a ^ k * (k • δ), ?_⟩
            simp only [nsmul_eq_mul]
            push_cast
            ring
        _ ≤ (a + δ) * ((a + δ) ^ k * a) := mul_le_mul_left' ih _
        _ = (a + δ) ^ (k + 1) * a := by ring
  have two : 2 * a ^ m ≤ (a + δ) ^ m := by
    refine le_of_mul_le_mul_right ?_ ha
    calc 2 * a ^ m * a = a ^ m * (a + a) := by ring
      _ ≤ a ^ m * (a + m • δ) := mul_le_mul_left' (add_le_add_left hm a) _
      _ ≤ (a + δ) ^ m * a := key m
  obtain ⟨k, hk⟩ := exists_nat_ge K
  have hK : K < 2 ^ k := hk.trans_lt (by exact_mod_cast Nat.lt_two_pow_self)
  have h1 : K * a ^ (m * k) < (a + δ) ^ (m * k) := by
    calc K * a ^ (m * k) < 2 ^ k * a ^ (m * k) := mul_lt_mul_of_pos_right hK (pow_pos ha _)
      _ = (2 * a ^ m) ^ k := by rw [mul_pow, pow_mul]
      _ ≤ ((a + δ) ^ m) ^ k := pow_le_pow_left' two k
      _ = (a + δ) ^ (m * k) := (pow_mul _ _ _).symm
  refine ⟨m * k, fun n hn => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  calc K * a ^ (m * k + t) = K * a ^ (m * k) * a ^ t := by rw [pow_add, mul_assoc]
    _ ≤ K * a ^ (m * k) * (a + δ) ^ t := mul_le_mul_left' (pow_le_pow_left' h.le t) _
    _ < (a + δ) ^ (m * k) * (a + δ) ^ t := mul_lt_mul_of_pos_right h1 (pow_pos hb _)
    _ = (a + δ) ^ (m * k + t) := (pow_add _ _ _).symm

/-- **Two steps with one state.** The weight `F ^ n * G` for a large number `n` joins both steps. -/
theorem one_state_two {X Z Y : List (List ℕ × List ℕ)} (h1 : Step R 1 X Z) (h2 : Step R 1 Z Y) : Step R 1 X Y := by
  obtain ⟨s1, A, i, f, a1, _, a3, a4⟩ := h1
  obtain ⟨s2, B, j, g, b1, _, b3, b4⟩ := h2
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : f = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain rfl : g = 0 := Subsingleton.elim _ _
  have e : ∀ (M : ℕ → Matrix (Fin 1) (Fin 1) R) (a : ℕ) (w : List ℕ), matW M (a :: w) 0 0 = M a 0 0 * matW M w 0 0 :=
    fun M a w => by rw [matW_cons, Matrix.mul_apply, Fin.sum_univ_one]
  have e0 : ∀ M : ℕ → Matrix (Fin 1) (Fin 1) R, matW M [] 0 0 = 1 := fun M => by rw [matW_nil, Matrix.one_apply_eq]
  let C : ℕ → ℕ → Matrix (Fin 1) (Fin 1) R := fun n a => Matrix.of fun _ _ => A a 0 0 ^ n * B a 0 0
  have hC : ∀ n w, matW (C n) w 0 0 = matW A w 0 0 ^ n * matW B w 0 0 := by
    intro n w
    induction w with
    | nil => rw [e0, e0, e0, one_pow, one_mul]
    | cons a w ih =>
      rw [e, e, e, ih]
      show A a 0 0 ^ n * B a 0 0 * (matW A w 0 0 ^ n * matW B w 0 0) = _
      rw [mul_pow]
      ring
  have la : ∀ w, 1 ≤ matW A w 0 0 := word_loop a1
  have lb : ∀ w, 1 ≤ matW B w 0 0 := word_loop b1
  have hN : ∀ L : List (List ℕ × List ℕ), L ⊆ X → ∃ n, ∀ m, n ≤ m → ∀ ρ ∈ L, ρ ∉ Z →
      matW B ρ.2 0 0 * matW A ρ.2 0 0 ^ m < matW A ρ.1 0 0 ^ m := by
    intro L
    induction L with
    | nil => exact fun _ => ⟨0, fun _ _ ρ hρ => absurd hρ List.not_mem_nil⟩
    | cons ρ L ih =>
      intro hL
      obtain ⟨n, hn⟩ := ih fun σ hσ => hL (List.mem_cons_of_mem _ hσ)
      by_cases hZ : ρ ∈ Z
      · refine ⟨n, fun m hm σ hσ hσZ => ?_⟩
        rcases List.mem_cons.1 hσ with rfl | hσ
        · exact absurd hZ hσZ
        · exact hn m hm σ hσ hσZ
      · obtain ⟨n', hn'⟩ := pow_gap (zero_lt_one.trans_le (la ρ.2)) (a4 ρ (hL List.mem_cons_self) hZ) (matW B ρ.2 0 0)
        refine ⟨max n n', fun m hm σ hσ hσZ => ?_⟩
        rcases List.mem_cons.1 hσ with rfl | hσ
        · exact hn' m ((le_max_right _ _).trans hm)
        · exact hn m ((le_max_left _ _).trans hm) σ hσ hσZ
  obtain ⟨n, hn⟩ := hN X (List.Subset.refl X)
  have hlt : ∀ ρ ∈ X, ρ ∉ Z → matW (C n) ρ.2 0 0 < matW (C n) ρ.1 0 0 := fun ρ hρ hZ => by
    rw [hC, hC, mul_comm]
    exact (hn n le_rfl ρ hρ hZ).trans_le (le_mul_of_one_le_right' (lb _))
  have hle : ∀ ρ ∈ X, matW (C n) ρ.2 0 0 ≤ matW (C n) ρ.1 0 0 := fun ρ hρ => by
    by_cases hZ : ρ ∈ Z
    · rw [hC, hC]
      exact mul_le_mul' (pow_le_pow_left' (a3 ρ hρ 0 0) n) (b3 ρ hZ 0 0)
    · exact (hlt ρ hρ hZ).le
  have hc : ∀ a, 1 ≤ C n a 0 0 := fun a => one_le_mul (one_le_pow_of_one_le' (a1 a) n) (b1 a)
  refine ⟨List.Subset.trans s2 s1, C n, 0, 0, hc, hc, fun ρ hρ p q => ?_, fun ρ hρ hY => ?_⟩
  · obtain rfl : p = 0 := Subsingleton.elim _ _
    obtain rfl : q = 0 := Subsingleton.elim _ _
    exact hle ρ hρ
  · by_cases hZ : ρ ∈ Z
    · rw [hC, hC]
      exact (mul_le_mul_right' (pow_le_pow_left' (a3 ρ hρ 0 0) n) _).trans_lt
        (mul_lt_mul_of_pos_left (b4 ρ hZ hY) (pow_pos (zero_lt_one.trans_le (la _)) n))
    · exact hlt ρ hρ hZ

/-- **One state.** For one state each proof with at least one step gives a proof with one step. -/
theorem one_state : ∀ {s : ℕ} {X Y : List (List ℕ × List ℕ)}, Steps R 1 (s + 1) X Y → Step R 1 X Y
  | 0, _, _, ⟨_, h1, h2, h3⟩ => h1.weaken h2 (List.Subset.trans h3 h1.1)
  | _ + 1, _, _, ⟨_, h1, h2⟩ => one_state_two h1 (one_state h2)

/-- **The classes for one state.** -/
theorem one_state_iff {s : ℕ} (hs : 1 ≤ s) {X Y : List (List ℕ × List ℕ)} : Steps R 1 s X Y ↔ Step R 1 X Y := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact ⟨one_state, fun h => h.steps hs⟩

end OneState

/-! ## The inhabited levels -/

/-- Some pair has a proof with `d` states and `s` steps, no proof with fewer states and any number of steps, and no proof
with fewer steps and any number of states. -/
def InhabitedLevel (R : Type*) [CommSemiring R] [LinearOrder R] (d s : ℕ) : Prop :=
  ∃ X Y : List (List ℕ × List ℕ), Steps R d s X Y ∧ (∀ d' < d, ∀ t, ¬ Steps R d' t X Y) ∧
    ∀ e, ∀ t < s, ¬ Steps R e t X Y

/-- **The inhabited levels.** For `d ≥ 1` states and `s ≥ 1` steps the level is inhabited if and only if `d ≥ 2` or
`s = 1`. -/
theorem inhabited_iff (R : Type) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
    [Archimedean R] {d s : ℕ} (hd : 1 ≤ d) (hs : 1 ≤ s) : InhabitedLevel R d s ↔ 2 ≤ d ∨ s = 1 := by
  constructor
  · rintro ⟨X, Y, h1, _, h3⟩
    by_contra hn
    push_neg at hn
    obtain rfl : d = 1 := by omega
    exact h3 1 1 (by omega) (((one_state_iff hs).1 h1).steps le_rfl)
  · intro h
    rcases Nat.lt_or_ge d 2 with h4 | h4
    · obtain rfl : d = 1 := by omega
      obtain rfl : s = 1 := h.resolve_left (by omega)
      obtain ⟨X, h1, _, h2⟩ := exists_level R (le_refl 1)
      refine ⟨X, [], h1.cast.steps le_rfl, h2, fun e t ht h3 => ?_⟩
      obtain rfl : t = 0 := by omega
      exact h2 0 zero_lt_one 0 h3
    · obtain ⟨X, _, _, h1, h2⟩ := exists_level_steps h4 hs
      exact ⟨X, [], h1.cast, h2 R⟩

end ObservationBoundary.Meta.MatrixTermination.Levels
