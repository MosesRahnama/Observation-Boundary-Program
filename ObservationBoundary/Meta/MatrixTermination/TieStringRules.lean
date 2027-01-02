/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.ThreeStringRules
import Mathlib.Data.Real.CompleteField
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

/-!
# Two string rules and polynomials over the rational and the real numbers

For a list of equations `u = 1 + w` and `u = w` between products of unknowns the file gives two string rules.
Strictly monotone polynomials over an Archimedean ordered field orient both rules if and only if the
equations have a solution in positive natural numbers. The same holds for the removal of one of the two rules.
A solution also gives polynomials with natural coefficients that orient both rules. The sums of prefix products
of the two inserted letters `a = 0` and `b = 1` agree on both sides for a solution, and they differ by a sum of
squares for all other numbers. The letter `n = 4` decides the case of equal sums: `b n n n` lies above
`n n n b` if `b` is the double and `n` is the successor.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial

/-! ## The two rules -/

section TieRules

/-- The first rule `R(a) P b n n n -> R P(bb) n n n b`. The words `P`, `Q` and `R` of the equations end with the words
of the equation `1 = 1`, which are `A`, `A` and `A A`. -/
def tie1 (E : List Eqn) : List ℕ × List ℕ :=
  (E.flatMap (pathR [0]) ++ ([0, 0] ++ (E.flatMap (pathP []) ++ [1, 4, 4, 4])),
    E.flatMap (pathR []) ++ (E.flatMap (pathP [1, 1]) ++ [1, 1, 4, 4, 4, 1]))

/-- The second rule `Q R(b) b n n n -> Q(aa) R n n n b`. -/
def tie2 (E : List Eqn) : List ℕ × List ℕ :=
  (E.flatMap (pathQ []) ++ (E.flatMap (pathR [1]) ++ [1, 1, 1, 4, 4, 4]),
    E.flatMap (pathQ [0, 0]) ++ ([0, 0] ++ (E.flatMap (pathR []) ++ [4, 4, 4, 1])))

/-- The equations, each one two times. -/
def twice (E : Eqs) : List Eqn := toE E ++ toE E

/-- The two rules of a list of equations. -/
def tieSys (E : Eqs) : List (List ℕ × List ℕ) := [tie1 (twice E), tie2 (twice E)]

theorem twice_pure (E : Eqs) : Pure (twice E) := fun e he => by
  rcases List.mem_append.1 he with h | h <;> exact toE_pure E e h

theorem twice_plus (E : Eqs) : ∃ e ∈ twice E, e.1 = true := ⟨_, List.mem_cons_self, rfl⟩

theorem solves_twice {m : ℕ → ℕ} {E : Eqs} : SolvesE m (twice E) ↔ SolvesE m (toE E) :=
  ⟨fun h e he => h e (List.mem_append_left _ he), fun h e he => by
    rcases List.mem_append.1 he with h1 | h1 <;> exact h e h1⟩

end TieRules

/-! ## Values of the words over an ordered field -/

section TieValues

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem qVal_append (m c : ℕ → K) (u v : List ℕ) (x : K) :
    qVal m c (u ++ v) x = qVal m c u (qVal m c v x) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show m a * qVal m c (u ++ v) x + c a = m a * qVal m c u (qVal m c v x) + c a
    rw [ih]

/-- The constants of the letters `0` and `1`, and zero for the other letters. -/
def low (c : ℕ → K) (a : ℕ) : K := if a < 2 then c a else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem qVal_low {m c : ℕ → K} {w : List ℕ} (h : ∀ a ∈ w, 2 ≤ a) (x : K) :
    qVal m (low c) w x = (w.map m).prod * x := by
  induction w with
  | nil =>
    show x = (List.map m []).prod * x
    rw [List.map_nil, List.prod_nil, one_mul]
  | cons a w ih =>
    show m a * qVal m (low c) w x + low c a = _
    rw [ih fun b hb => h b (List.mem_cons_of_mem _ hb), low, if_neg (not_lt.2 (h a List.mem_cons_self)), add_zero,
      List.map_cons, List.prod_cons, mul_assoc]

/-- The product of the left side of an equation. -/
def kX (m : ℕ → K) (e : Eqn) : K := (e.2.1.map m).prod

/-- The value of the right side of an equation. -/
def kV (m : ℕ → K) (e : Eqn) : K := (bif e.1 then 1 else 0) + (e.2.2.map m).prod

/-- The product of all letters of the word of one equation. -/
def kL (m : ℕ → K) (e : Eqn) : K := (e.2.1.map m).prod ^ 2 * (e.2.2.map m).prod ^ 2

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The values of the three words of an equation, for an inserted word that adds `t`. -/
theorem path_value {m c : ℕ → K} {A : List ℕ} {t : K} (hA : ∀ x, qVal m (low c) A x = x + t) {e : Eqn}
    (he : ∀ x ∈ e.2.1 ++ e.2.2, 2 ≤ x ∧ x ≠ 4) (x : K) :
    qVal m (low c) (pathP A e) x = kL m e * x + t * kX m e ^ 2 ∧
    qVal m (low c) (pathQ A e) x = kL m e * x + t * kV m e ^ 2 ∧
    qVal m (low c) (pathR A e) x = kL m e * x + t * (2 * kX m e * kV m e) := by
  obtain ⟨b, u, w⟩ := e
  have hu : ∀ y, qVal m (low c) u y = (u.map m).prod * y := fun y =>
    qVal_low (fun a ha => (he a (List.mem_append_left _ ha)).1) y
  have hw : ∀ y, qVal m (low c) w y = (w.map m).prod * y := fun y =>
    qVal_low (fun a ha => (he a (List.mem_append_right _ ha)).1) y
  have h0 : ∀ y, qVal m (low c) [] y = y := fun _ => rfl
  cases b <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [pathP, pathQ, pathR, ins, cond_true, cond_false, qVal_append, hA, hu, hw, h0, kX, kV, kL] <;> ring

/-- The sum of the values `h`, each one multiplied with the products of the equations in front. -/
def kS (h L : Eqn → K) : List Eqn → K
  | [] => 0
  | e :: E => h e + L e * kS h L E

/-- The product of all letters of the equations. -/
def kT (m : ℕ → K) (E : List Eqn) : K := (E.map (kL m)).prod

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem flat_value {m c : ℕ → K} {p : Eqn → List ℕ} {h : Eqn → K} {t : K} : ∀ {E : List Eqn},
    (∀ e ∈ E, ∀ x, qVal m (low c) (p e) x = kL m e * x + t * h e) →
    ∀ x, qVal m (low c) (E.flatMap p) x = kT m E * x + t * kS h (kL m) E
  | [], _, x => by
    show x = (List.map (kL m) []).prod * x + t * 0
    rw [List.map_nil, List.prod_nil, one_mul, mul_zero, add_zero]
  | e :: E, hE, x => by
    rw [List.flatMap_cons, qVal_append, flat_value (fun e' he' => hE e' (List.mem_cons_of_mem _ he')) x,
      hE e List.mem_cons_self]
    have h1 : kT m (e :: E) = kL m e * kT m E := by
      unfold kT
      rw [List.map_cons, List.prod_cons]
    show kL m e * (kT m E * x + t * kS h (kL m) E) + t * h e = kT m (e :: E) * x + t * (h e + kL m e * kS h (kL m) E)
    rw [h1]
    ring

theorem kL_pos {m : ℕ → K} (hm : ∀ a, 1 ≤ m a) (e : Eqn) : 0 < kL m e :=
  mul_pos (pow_pos (one_pos.trans_le (one_le_prod_map hm _)) 2) (pow_pos (one_pos.trans_le (one_le_prod_map hm _)) 2)

theorem kT_pos {m : ℕ → K} (hm : ∀ a, 1 ≤ m a) (E : List Eqn) : 0 < kT m E := by
  unfold kT
  induction E with
  | nil =>
    rw [List.map_nil, List.prod_nil]
    exact one_pos
  | cons e E ih =>
    rw [List.map_cons, List.prod_cons]
    exact mul_pos (kL_pos hm e) ih

/-- The combination of the three sums of the equations. -/
def gapS (m : ℕ → K) (s T : K) (E : List Eqn) : K :=
  T ^ 2 * kS (fun e => kX m e ^ 2) (kL m) E + s ^ 2 * kS (fun e => kV m e ^ 2) (kL m) E -
    s * T * kS (fun e => 2 * kX m e * kV m e) (kL m) E

/-- The combination is a sum of squares with positive factors. -/
theorem gapS_squares {m : ℕ → K} (hm : ∀ a, 1 ≤ m a) (s T : K) : ∀ E : List Eqn,
    0 ≤ gapS m s T E ∧ (gapS m s T E = 0 → ∀ e ∈ E, T * kX m e = s * kV m e)
  | [] => by
    have h0 : gapS m s T [] = 0 := by
      show T ^ 2 * 0 + s ^ 2 * 0 - s * T * 0 = 0
      ring
    exact ⟨h0.ge, fun _ e he => absurd he List.not_mem_nil⟩
  | e :: E => by
    obtain ⟨h1, h2⟩ := gapS_squares hm s T E
    have hL := kL_pos hm e
    have key : gapS m s T (e :: E) = (T * kX m e - s * kV m e) ^ 2 + kL m e * gapS m s T E := by
      show T ^ 2 * (kX m e ^ 2 + kL m e * kS (fun e => kX m e ^ 2) (kL m) E) +
          s ^ 2 * (kV m e ^ 2 + kL m e * kS (fun e => kV m e ^ 2) (kL m) E) -
          s * T * (2 * kX m e * kV m e + kL m e * kS (fun e => 2 * kX m e * kV m e) (kL m) E) =
        (T * kX m e - s * kV m e) ^ 2 + kL m e * (T ^ 2 * kS (fun e => kX m e ^ 2) (kL m) E +
          s ^ 2 * kS (fun e => kV m e ^ 2) (kL m) E - s * T * kS (fun e => 2 * kX m e * kV m e) (kL m) E)
      ring
    have h3 := mul_nonneg hL.le h1
    have h4 := sq_nonneg (T * kX m e - s * kV m e)
    rw [key]
    refine ⟨add_nonneg h4 h3, fun h => ?_⟩
    have h5 : (T * kX m e - s * kV m e) ^ 2 = 0 := by linarith
    have h6 : kL m e * gapS m s T E = 0 := by linarith
    have h7 : T * kX m e = s * kV m e := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5)
    have h8 := h2 ((mul_eq_zero.1 h6).resolve_left hL.ne')
    intro e' he'
    rcases List.mem_cons.1 he' with h9 | h9
    · rw [h9]
      exact h7
    · exact h8 e' h9

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The values of the four words of the rules at zero. -/
theorem tie_values {m c : ℕ → K} (h0 : m 0 = 1) (h1 : m 1 = 1) {E : List Eqn} (hE : Pure E) :
    (qVal m (low c) (tie1 E).1 0 = kT m E * (kT m E * c 1 + 2 * c 0) +
        c 0 * kS (fun e => 2 * kX m e * kV m e) (kL m) E ∧
      qVal m (low c) (tie1 E).2 0 = kT m E * (kT m E * (m 4 ^ 3 * c 1 + 2 * c 1) +
        2 * c 1 * kS (fun e => kX m e ^ 2) (kL m) E)) ∧
    (qVal m (low c) (tie2 E).1 0 = kT m E * (kT m E * (3 * c 1) +
        c 1 * kS (fun e => 2 * kX m e * kV m e) (kL m) E) ∧
      qVal m (low c) (tie2 E).2 0 = kT m E * (kT m E * (m 4 ^ 3 * c 1) + 2 * c 0) +
        2 * c 0 * kS (fun e => kV m e ^ 2) (kL m) E) := by
  have l0 : low c 0 = c 0 := rfl
  have l1 : low c 1 = c 1 := rfl
  have l4 : low c 4 = 0 := rfl
  have an : ∀ x, qVal m (low c) [] x = x + 0 := fun x => (add_zero x).symm
  have a0 : ∀ x, qVal m (low c) [0] x = x + c 0 := fun x => by
    show m 0 * x + low c 0 = _
    rw [h0, l0, one_mul]
  have a1 : ∀ x, qVal m (low c) [1] x = x + c 1 := fun x => by
    show m 1 * x + low c 1 = _
    rw [h1, l1, one_mul]
  have a00 : ∀ x, qVal m (low c) [0, 0] x = x + 2 * c 0 := fun x => by
    show m 0 * (m 0 * x + low c 0) + low c 0 = _
    rw [h0, l0]
    ring
  have a11 : ∀ x, qVal m (low c) [1, 1] x = x + 2 * c 1 := fun x => by
    show m 1 * (m 1 * x + low c 1) + low c 1 = _
    rw [h1, l1]
    ring
  have P0 := flat_value (m := m) (c := c) (E := E) fun e he x => (path_value an (hE e he) x).1
  have Q0 := flat_value (m := m) (c := c) (E := E) fun e he x => (path_value an (hE e he) x).2.1
  have R0 := flat_value (m := m) (c := c) (E := E) fun e he x => (path_value an (hE e he) x).2.2
  have Ra := flat_value (m := m) (c := c) (E := E) fun e he x => (path_value a0 (hE e he) x).2.2
  have Rb := flat_value (m := m) (c := c) (E := E) fun e he x => (path_value a1 (hE e he) x).2.2
  have Pb := flat_value (m := m) (c := c) (E := E) fun e he x => (path_value a11 (hE e he) x).1
  have Qa := flat_value (m := m) (c := c) (E := E) fun e he x => (path_value a00 (hE e he) x).2.1
  have t1 : qVal m (low c) [1, 4, 4, 4] 0 = c 1 := by
    show m 1 * (m 4 * (m 4 * (m 4 * 0 + low c 4) + low c 4) + low c 4) + low c 1 = _
    rw [h1, l1, l4]
    ring
  have t2 : qVal m (low c) [1, 1, 4, 4, 4, 1] 0 = m 4 ^ 3 * c 1 + 2 * c 1 := by
    show m 1 * (m 1 * (m 4 * (m 4 * (m 4 * (m 1 * 0 + low c 1) + low c 4) + low c 4) + low c 4) + low c 1) +
      low c 1 = _
    rw [h1, l1, l4]
    ring
  have t3 : qVal m (low c) [1, 1, 1, 4, 4, 4] 0 = 3 * c 1 := by
    show m 1 * (m 1 * (m 1 * (m 4 * (m 4 * (m 4 * 0 + low c 4) + low c 4) + low c 4) + low c 1) + low c 1) +
      low c 1 = _
    rw [h1, l1, l4]
    ring
  have t4 : qVal m (low c) [4, 4, 4, 1] 0 = m 4 ^ 3 * c 1 := by
    show m 4 * (m 4 * (m 4 * (m 1 * 0 + low c 1) + low c 4) + low c 4) + low c 4 = _
    rw [h1, l1, l4]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [tie1, qVal_append, qVal_append, qVal_append, t1, P0, a00, Ra]
    ring
  · rw [tie1, qVal_append, qVal_append, t2, Pb, R0]
    ring
  · rw [tie2, qVal_append, qVal_append, t3, Rb, Q0]
    ring
  · rw [tie2, qVal_append, qVal_append, qVal_append, t4, R0, a00, Qa]
    ring

/-- Let the numbers `m ≥ 1` give `1` to the letters `0` and `1`, and let the constants of these two
letters be nonnegative. If the values at zero go up for neither of the two rules, they stay equal for both
rules. In addition both constants are zero or the numbers `m` solve all equations. -/
theorem tie_core {m c : ℕ → K} (hm : ∀ a, 1 ≤ m a) (h0 : m 0 = 1) (h1 : m 1 = 1) (c0 : 0 ≤ c 0) (c1 : 0 ≤ c 1)
    {E : List Eqn} (hE : Pure E)
    (r1 : qVal m (low c) (tie1 E).2 0 ≤ qVal m (low c) (tie1 E).1 0)
    (r2 : qVal m (low c) (tie2 E).2 0 ≤ qVal m (low c) (tie2 E).1 0) :
    (qVal m (low c) (tie1 E).2 0 = qVal m (low c) (tie1 E).1 0 ∧
      qVal m (low c) (tie2 E).2 0 = qVal m (low c) (tie2 E).1 0) ∧
    ((c 0 = 0 ∧ c 1 = 0) ∨ ∀ e ∈ E, kX m e = kV m e) := by
  obtain ⟨⟨v1, v2⟩, v3, v4⟩ := tie_values (c := c) h0 h1 hE
  have hΛ := kT_pos hm E
  have hν : 1 ≤ m 4 ^ 3 := one_le_pow₀ (hm 4)
  obtain ⟨g1, g2⟩ := gapS_squares hm (c 0) (kT m E * c 1) E
  rw [v1, v2] at r1
  rw [v3, v4] at r2
  rw [v1, v2, v3, v4]
  have hg : gapS m (c 0) (kT m E * c 1) E = (kT m E * c 1) ^ 2 * kS (fun e => kX m e ^ 2) (kL m) E +
      c 0 ^ 2 * kS (fun e => kV m e ^ 2) (kL m) E -
      c 0 * (kT m E * c 1) * kS (fun e => 2 * kX m e * kV m e) (kL m) E := rfl
  generalize kS (fun e => kX m e ^ 2) (kL m) E = SP at *
  generalize kS (fun e => kV m e ^ 2) (kL m) E = SQ at *
  generalize kS (fun e => 2 * kX m e * kV m e) (kL m) E = SR at *
  generalize gapS m (c 0) (kT m E * c 1) E = G at *
  generalize kT m E = L at *
  generalize c 0 = s at *
  generalize c 1 = t at *
  generalize m 4 ^ 3 = ν at *
  have hT : 0 ≤ L * t := mul_nonneg hΛ.le c1
  have n1 := mul_nonneg hT (sub_nonneg.2 r1)
  have n2 := mul_nonneg c0 (sub_nonneg.2 r2)
  have n4 : 0 ≤ L * (ν - 1) * (L * t * (L * t + s)) :=
    mul_nonneg (mul_nonneg hΛ.le (sub_nonneg.2 hν)) (mul_nonneg hT (add_nonneg hT c0))
  have n5 : 0 ≤ 2 * L * (L * t - s) ^ 2 := mul_nonneg (mul_nonneg two_pos.le hΛ.le) (sq_nonneg _)
  have key : L * t * (L * (L * t + 2 * s) + s * SR - L * (L * (ν * t + 2 * t) + 2 * t * SP)) +
      s * (L * (L * (3 * t) + t * SR) - (L * (L * (ν * t) + 2 * s) + 2 * s * SQ)) =
      -(2 * G + L * (ν - 1) * (L * t * (L * t + s)) + 2 * L * (L * t - s) ^ 2) := by
    rw [hg]
    ring
  have e1 : G = 0 := by linarith
  have e5 : 2 * L * (L * t - s) ^ 2 = 0 := by linarith
  have z1 : L * t * (L * (L * t + 2 * s) + s * SR - L * (L * (ν * t + 2 * t) + 2 * t * SP)) = 0 := by linarith
  have z2 : s * (L * (L * (3 * t) + t * SR) - (L * (L * (ν * t) + 2 * s) + 2 * s * SQ)) = 0 := by linarith
  have hs : L * t = s := by
    have h2 := (mul_eq_zero.1 e5).resolve_left (mul_pos two_pos hΛ).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  rcases eq_or_lt_of_le c1 with ht | ht
  · have ht0 : t = 0 := ht.symm
    have hs0 : s = 0 := by rw [← hs, ht0, mul_zero]
    refine ⟨⟨?_, ?_⟩, Or.inl ⟨hs0, ht0⟩⟩
    · rw [hs0, ht0]
      ring
    · rw [hs0, ht0]
      ring
  · have hp : 0 < L * t := mul_pos hΛ ht
    have hsp : 0 < s := hs ▸ hp
    refine ⟨⟨?_, ?_⟩, Or.inr fun e he => ?_⟩
    · exact (sub_eq_zero.1 ((mul_eq_zero.1 z1).resolve_left hp.ne')).symm
    · exact (sub_eq_zero.1 ((mul_eq_zero.1 z2).resolve_left hsp.ne')).symm
    · have h3 := g2 e1 e he
      rw [hs] at h3
      exact mul_left_cancel₀ hsp.ne' h3

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The value at zero splits into the part of the letters `0` and `1` and the part of the other letters. -/
theorem qVal_split {m c : ℕ → K} (h0 : m 0 = 1) (h1 : m 1 = 1) (w : List ℕ) :
    qVal m c w 0 = qVal m (low c) w 0 + qVal m c (unk w) 0 := by
  induction w with
  | nil => exact (add_zero (0 : K)).symm
  | cons a w ih =>
    match a with
    | 0 =>
      show m 0 * qVal m c w 0 + c 0 = (m 0 * qVal m (low c) w 0 + c 0) + qVal m c (unk w) 0
      rw [ih, h0]
      ring
    | 1 =>
      show m 1 * qVal m c w 0 + c 1 = (m 1 * qVal m (low c) w 0 + c 1) + qVal m c (unk w) 0
      rw [ih, h1]
      ring
    | a + 2 =>
      rw [unk_two]
      show m (a + 2) * qVal m c w 0 + c (a + 2) =
        (m (a + 2) * qVal m (low c) w 0 + low c (a + 2)) + (m (a + 2) * qVal m c (unk w) 0 + c (a + 2))
      rw [ih, show low c (a + 2) = 0 from if_neg (by omega)]
      ring

/-- Both sides of each rule have the same word of the letters from two on. -/
theorem unk_ties {E : List Eqn} (hE : Pure E) :
    unk (tie1 E).1 = unk (tie1 E).2 ∧ unk (tie2 E).1 = unk (tie2 E).2 := by
  have hP : ∀ A : List ℕ, unk A = [] → unk (E.flatMap (pathP A)) = E.flatMap (pathP []) := fun A hA =>
    unk_flat fun e he => (unk_path hA (hE e he)).1
  have hQ : ∀ A : List ℕ, unk A = [] → unk (E.flatMap (pathQ A)) = E.flatMap (pathQ []) := fun A hA =>
    unk_flat fun e he => (unk_path hA (hE e he)).2.1
  have hR : ∀ A : List ℕ, unk A = [] → unk (E.flatMap (pathR A)) = E.flatMap (pathR []) := fun A hA =>
    unk_flat fun e he => (unk_path hA (hE e he)).2.2
  constructor
  · rw [tie1, unk_append, unk_append, unk_append, unk_append, unk_append, hR [0] rfl, hP [] rfl, hR [] rfl,
      hP [1, 1] rfl]
    rfl
  · rw [tie2, unk_append, unk_append, unk_append, unk_append, unk_append, hQ [] rfl, hR [1] rfl, hQ [0, 0] rfl,
      hR [] rfl]
    rfl

end TieValues

/-! ## Logarithms of degrees and of leading coefficients -/

section Logs

theorem log_prod {d : ℕ → ℕ} (hd : ∀ a, 1 ≤ d a) (w : List ℕ) :
    Real.log (((w.map d).prod : ℕ) : ℝ) = qVal (fun _ => (1 : ℝ)) (fun a => Real.log (d a)) w 0 := by
  induction w with
  | nil =>
    show Real.log (((List.map d []).prod : ℕ) : ℝ) = 0
    rw [List.map_nil, List.prod_nil, Nat.cast_one, Real.log_one]
  | cons a w ih =>
    have h1 : ((d a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (hd a))
    have h2 : (((w.map d).prod : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (prod_pos_map hd w).ne'
    show _ = 1 * qVal (fun _ => (1 : ℝ)) (fun a => Real.log (d a)) w 0 + Real.log (d a)
    rw [List.map_cons, List.prod_cons, Nat.cast_mul, Real.log_mul h1 h2, ih]
    ring

variable {K : Type*} [NormedField K]

theorem log_leadW (f : K →+* ℝ) {l : ℕ → K} (hl : ∀ a, 0 < f (l a)) (d : ℕ → ℕ) (w : List ℕ) :
    0 < f (leadW l d w) ∧
    Real.log (f (leadW l d w)) = qVal (fun a => (d a : ℝ)) (fun a => Real.log (f (l a))) w 0 := by
  induction w with
  | nil =>
    show 0 < f 1 ∧ Real.log (f 1) = 0
    rw [map_one]
    exact ⟨one_pos, Real.log_one⟩
  | cons a w ih =>
    have h1 : f (leadW l d (a :: w)) = f (l a) * f (leadW l d w) ^ d a := by
      show f (l a * leadW l d w ^ d a) = _
      rw [map_mul, map_pow]
    have h2 := pow_pos ih.1 (d a)
    rw [h1]
    refine ⟨mul_pos (hl a) h2, ?_⟩
    show _ = (d a : ℝ) * qVal (fun a => (d a : ℝ)) (fun a => Real.log (f (l a))) w 0 + Real.log (f (l a))
    rw [Real.log_mul (hl a).ne' h2.ne', Real.log_pow, ih.2]
    ring

theorem cast_prod_map (d : ℕ → ℕ) (w : List ℕ) :
    (w.map fun a => (d a : ℝ)).prod = (((w.map d).prod : ℕ) : ℝ) := by
  induction w with
  | nil =>
    rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, Nat.cast_one]
  | cons a w ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Nat.cast_mul, ih]

end Logs

/-! ## Polynomials give a solution -/

section TieSolve

variable {K : Type*} [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K]

/-- Strictly monotone polynomials over the field raise the value for no rule, and they lower it for one rule
and one nonnegative argument. -/
def KRemoves (K : Type*) [Field K] [LinearOrder K] (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ δ : K, 0 < δ ∧ ∃ p : ℕ → K[X], (∀ a, KMono δ fun x => (p a).eval x) ∧
    (∀ ρ ∈ rs, ∀ x, 0 ≤ x → kval (fun a y => (p a).eval y) ρ.2 x ≤ kval (fun a y => (p a).eval y) ρ.1 x) ∧
    ∃ ρ ∈ rs, ∃ x, 0 ≤ x ∧ kval (fun a y => (p a).eval y) ρ.2 x < kval (fun a y => (p a).eval y) ρ.1 x

omit [OrderTopology K] in
theorem kRemoves_of_sys {rs : List (List ℕ × List ℕ)} (hne : rs ≠ []) (h : SysKPoly K rs) : KRemoves K rs := by
  obtain ⟨δ, hδ, p, hp, h⟩ := h
  obtain ⟨ρ, hρ⟩ := List.exists_mem_of_ne_nil rs hne
  refine ⟨δ, hδ, p, hp, fun σ hσ x hx => ?_, ρ, hρ, 0, le_rfl, ?_⟩
  · have := h σ hσ x hx
    linarith
  · have := h ρ hρ 0 le_rfl
    linarith

theorem ev_lt_of_degree {P Q : K[X]} (hQ : 0 < Q.leadingCoeff) (h : P.natDegree < Q.natDegree) :
    ∃ Y, ∀ y, Y ≤ y → P.eval y < Q.eval y := by
  obtain ⟨Y, hY⟩ := klarge_of_lead (q := Q - P)
    (by rw [natDegree_sub_eq_left_of_natDegree_lt h]; omega)
    (by rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree h)]; exact hQ.le) 1
  refine ⟨Y, fun y hy => ?_⟩
  have h2 := hY y hy
  rw [eval_sub] at h2
  linarith

theorem ev_lt_of_lead {P Q : K[X]} (hd : P.natDegree = Q.natDegree) (h0 : 0 < Q.natDegree)
    (h : P.leadingCoeff < Q.leadingCoeff) : ∃ Y, ∀ y, Y ≤ y → P.eval y < Q.eval y := by
  have h1 : (Q - P).coeff Q.natDegree = Q.leadingCoeff - P.leadingCoeff := by
    rw [coeff_sub, leadingCoeff, leadingCoeff, hd]
  have h2 : (Q - P).natDegree = Q.natDegree := by
    refine le_antisymm ((natDegree_sub_le Q P).trans (max_le le_rfl hd.le)) (le_natDegree_of_ne_zero ?_)
    rw [h1]
    exact (sub_pos.2 h).ne'
  obtain ⟨Y, hY⟩ := klarge_of_lead (q := Q - P) (by rw [h2]; exact h0)
    (by rw [leadingCoeff, h2, h1]; linarith) 1
  refine ⟨Y, fun y hy => ?_⟩
  have h3 := hY y hy
  rw [eval_sub] at h3
  linarith

/-- The value of the right side is at most the value of the left side for arbitrarily large arguments. -/
def WeakK (p : ℕ → K[X]) (u v : List ℕ) : Prop :=
  ∀ X : K, ∃ x, X ≤ x ∧ 0 ≤ x ∧ kval (fun a y => (p a).eval y) v x ≤ kval (fun a y => (p a).eval y) u x

/-- A rule that does not raise the value for arbitrarily large arguments: the degree does not go up, and for
equal degrees the leading coefficient does not go up. -/
theorem deg_lead_weak {p : ℕ → K[X]} {δ : K} (hδ : 0 < δ) (hp : ∀ a, KMono δ fun x => (p a).eval x)
    {u v : List ℕ} (h : WeakK p u v) :
    (v.map fun a => (p a).natDegree).prod ≤ (u.map fun a => (p a).natDegree).prod ∧
    ((v.map fun a => (p a).natDegree).prod = (u.map fun a => (p a).natDegree).prod →
      leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) v ≤
        leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) u) := by
  have hd : ∀ a, 0 < (p a).natDegree := fun a => (kmono_facts hδ (hp a)).1
  have hl : ∀ a, 0 < (p a).leadingCoeff := fun a => (kmono_facts hδ (hp a)).2
  have hv : 0 < (kpoly p v).leadingCoeff := by
    rw [kpoly_leadW hd]
    exact leadW_pos hl _ v
  constructor
  · by_contra h1
    rw [← kpoly_natDegree, ← kpoly_natDegree] at h1
    obtain ⟨Y, hY⟩ := ev_lt_of_degree hv (not_le.1 h1)
    obtain ⟨x, hx, _, h3⟩ := h Y
    rw [kpoly_eval, kpoly_eval] at h3
    exact absurd h3 (not_le.2 (hY x hx))
  · intro he
    by_contra h1
    rw [← kpoly_leadW hd, ← kpoly_leadW hd] at h1
    rw [← kpoly_natDegree, ← kpoly_natDegree] at he
    obtain ⟨Y, hY⟩ := ev_lt_of_lead he.symm (by
      rw [kpoly_natDegree]
      exact prod_pos_map hd v) (not_le.1 h1)
    obtain ⟨x, hx, _, h3⟩ := h Y
    rw [kpoly_eval, kpoly_eval] at h3
    exact absurd h3 (not_le.2 (hY x hx))

/-- The slope of a letter: one for the letters `0` and `1`, the leading coefficient for degree one, and the
number `M` for a higher degree. -/
noncomputable def slopeK (p : ℕ → K[X]) (M : K) (z : ℕ) : K :=
  if z < 2 then 1 else if (p z).natDegree = 1 then (p z).leadingCoeff else M

variable [Archimedean K]

/-- Let the letters `0` and `1` add constants. A rule with the same other letters on both sides that does not
raise the value for arbitrarily large arguments does not raise the value of the linear functions with a large number `M` for each letter of a
higher degree. If the linear functions keep the value, the polynomials keep it. -/
theorem tie_large {p : ℕ → K[X]} {δ : K} (hδ : 0 < δ) (hp : ∀ a, KMono δ fun x => (p a).eval x)
    (h0 : ∀ y, (p 0).eval y = y + (p 0).eval 0) (h1 : ∀ y, (p 1).eval y = y + (p 1).eval 0) {u v : List ℕ}
    (hu : unk u = unk v) (hw : WeakK p u v) :
    ∃ M0 : K, ∀ M, M0 ≤ M →
      qVal (slopeK p M) (low fun a => (p a).eval 0) v 0 ≤ qVal (slopeK p M) (low fun a => (p a).eval 0) u 0 ∧
      (qVal (slopeK p M) (low fun a => (p a).eval 0) v 0 = qVal (slopeK p M) (low fun a => (p a).eval 0) u 0 →
        ∀ x, 0 ≤ x → kval (fun a y => (p a).eval y) v x = kval (fun a y => (p a).eval y) u x) := by
  have hfil : ∀ w : List ℕ, (w.filter fun x => decide (¬ x < 2)) = unk w := fun w =>
    List.filter_congr fun x _ => decide_eq_decide.2 not_lt
  have hal : Al (fun a => a < 2) u v := al_of_filter u v (by rw [hfil, hfil, hu])
  have hA : ∀ a, a < 2 → ∀ y, (p a).eval y = y + (p a).eval 0 := fun a ha => by
    match a with
    | 0 => exact h0
    | 1 => exact h1
    | a + 2 => omega
  have hz : ∀ z, ¬ z < 2 → (∃ c b, 1 ≤ c ∧ (∀ y, (p z).eval y = c * y + b) ∧ ∀ M, slopeK p M z = c) ∨
      ((∀ t, 0 < t → ∀ B, ∃ Y, ∀ y, Y ≤ y → (p z).eval y + B ≤ (p z).eval (y + t)) ∧ ∀ M, slopeK p M z = M) :=
    fun z hz2 => by
      obtain ⟨d1, d2⟩ := kmono_facts hδ (hp z)
      by_cases hd : (p z).natDegree = 1
      · obtain ⟨e1, e2⟩ := klinear_of_degree_one hδ (hp z) hd
        exact Or.inl ⟨_, _, e1, e2, fun M => by rw [slopeK, if_neg hz2, if_pos hd]⟩
      · exact Or.inr ⟨fun t ht B => big_of_degree (by omega) d2 ht B, fun M => by rw [slopeK, if_neg hz2, if_neg hd]⟩
  rcases kshift_states (f := fun a y => (p a).eval y) (A := fun a => a < 2) (k := slopeK p)
      (e := fun a => (p a).eval 0) (g := low fun a => (p a).eval 0) hδ hp hA (fun M a ha => if_pos ha) hz
      (fun a ha => if_pos ha) (fun z hz2 => if_neg hz2) hal with ⟨t, a1, a2⟩ | ⟨a1, _⟩ | ⟨_, a2⟩
  · obtain ⟨y, _, hy, h2⟩ := hw 0
    rw [a1 y hy] at h2
    refine ⟨0, fun M _ => ⟨by rw [a2 M]; linarith, fun h3 x hx => ?_⟩⟩
    rw [a2 M] at h3
    have h4 : t = 0 := by linarith
    rw [a1 x hx, h4, add_zero]
  · exfalso
    obtain ⟨X, hX⟩ := a1 1
    obtain ⟨y, hy, _, h3⟩ := hw X
    have h2 := hX y hy
    linarith
  · obtain ⟨X, hX⟩ := a2 1
    refine ⟨X, fun M hM => ?_⟩
    have h2 : qVal (slopeK p M) (low fun a => (p a).eval 0) v 0 + 1 ≤
      qVal (slopeK p M) (low fun a => (p a).eval 0) u 0 := hX M hM
    exact ⟨by linarith, fun h3 => by exfalso; linarith⟩

/-- Let strictly monotone polynomials over an Archimedean ordered field raise the value of neither rule
for arbitrarily large arguments, and let them lower it for one rule and one argument. Then the equations have
a solution in positive natural numbers. -/
theorem solves_of_tie {E : List Eqn} (hE : Pure E) (hplus : ∃ e ∈ E, e.1 = true) {p : ℕ → K[X]} {δ : K}
    (hδ : 0 < δ) (hp : ∀ a, KMono δ fun x => (p a).eval x) (hw : ∀ ρ ∈ [tie1 E, tie2 E], WeakK p ρ.1 ρ.2)
    (hs : ∃ ρ ∈ [tie1 E, tie2 E], ∃ x, 0 ≤ x ∧
      kval (fun a y => (p a).eval y) ρ.2 x < kval (fun a y => (p a).eval y) ρ.1 x) :
    ∃ m : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ SolvesE m E := by
  obtain ⟨σ, hσ, x, hx, hlt⟩ := hs
  have hd : ∀ a, 1 ≤ (p a).natDegree := fun a => (kmono_facts hδ (hp a)).1
  have hl : ∀ a, 0 < (p a).leadingCoeff := fun a => (kmono_facts hδ (hp a)).2
  have w1 := hw (tie1 E) List.mem_cons_self
  have w2 := hw (tie2 E) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d1, l1⟩ := deg_lead_weak hδ hp w1
  obtain ⟨d2, l2⟩ := deg_lead_weak hδ hp w2
  obtain ⟨u1, u2⟩ := unk_ties hE
  -- the degrees of the two inserted letters are one
  have A1 : ∀ {u v : List ℕ}, unk u = unk v →
      (v.map fun a => (p a).natDegree).prod ≤ (u.map fun a => (p a).natDegree).prod →
      qVal (fun _ => (1 : ℝ)) (low fun a => Real.log ((p a).natDegree : ℝ)) v 0 ≤
        qVal (fun _ => (1 : ℝ)) (low fun a => Real.log ((p a).natDegree : ℝ)) u 0 := fun {u v} hu hle => by
    have h1 := Real.log_le_log (Nat.cast_pos.2 (prod_pos_map hd v)) (Nat.cast_le (α := ℝ).2 hle)
    rw [log_prod hd, log_prod hd, qVal_split rfl rfl v, qVal_split rfl rfl u, hu] at h1
    linarith
  have D1 := (tie_core (m := fun _ => (1 : ℝ)) (c := fun a => Real.log ((p a).natDegree : ℝ)) (fun _ => le_rfl)
    rfl rfl (Real.log_nonneg (Nat.one_le_cast.2 (hd 0))) (Real.log_nonneg (Nat.one_le_cast.2 (hd 1))) hE
    (A1 u1 d1) (A1 u2 d2)).2
  have one_of_log : ∀ {n : ℕ}, 1 ≤ n → Real.log (n : ℝ) = 0 → n = 1 := fun {n} hn h1 => by
    by_contra h2
    have h3 : 1 < n := lt_of_le_of_ne hn (Ne.symm h2)
    exact absurd h1 (Real.log_pos (Nat.one_lt_cast.2 h3)).ne'
  obtain ⟨e0, e1⟩ : (p 0).natDegree = 1 ∧ (p 1).natDegree = 1 := by
    rcases D1 with ⟨h3, h4⟩ | h3
    · exact ⟨one_of_log (hd 0) h3, one_of_log (hd 1) h4⟩
    · exfalso
      obtain ⟨e, he, h5⟩ := hplus
      have h6 := h3 e he
      unfold kX kV at h6
      rw [h5, List.map_const', List.map_const', List.prod_replicate, List.prod_replicate, one_pow, one_pow,
        cond_true] at h6
      norm_num at h6
  by_cases hs : SolvesE (fun a => (p a).natDegree) E
  · exact ⟨_, hd, hs⟩
  exfalso
  obtain ⟨α1, f0⟩ := klinear_of_degree_one hδ (hp 0) e0
  obtain ⟨β1, f1⟩ := klinear_of_degree_one hδ (hp 1) e1
  -- the leading coefficients of the two inserted letters are one
  let F : K →+*o ℝ := LinearOrderedField.inducedOrderRingHom K ℝ
  let f : K →+* ℝ := F
  have fmono : StrictMono f := (OrderHomClass.mono F).strictMono_of_injective f.injective
  have fpos : ∀ a, 0 < f ((p a).leadingCoeff) := fun a => by
    have h1 := fmono (hl a)
    rwa [map_zero] at h1
  have fone : ∀ {y : K}, 1 ≤ y → 1 ≤ f y := fun {y} hy => by
    have h1 := fmono.monotone hy
    rwa [map_one] at h1
  have same : ∀ {u v : List ℕ}, unk u = unk v →
      (v.map fun a => (p a).natDegree).prod = (u.map fun a => (p a).natDegree).prod := fun {u v} hu => by
    rw [prod_split (fun a => (p a).natDegree) v, prod_split (fun a => (p a).natDegree) u, hu]
    simp only [e0, e1, one_pow]
  have k0 : ((p 0).natDegree : ℝ) = 1 := by rw [e0, Nat.cast_one]
  have k1 : ((p 1).natDegree : ℝ) = 1 := by rw [e1, Nat.cast_one]
  have A2 : ∀ {u v : List ℕ}, unk u = unk v →
      leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) v ≤
        leadW (fun a => (p a).leadingCoeff) (fun a => (p a).natDegree) u →
      qVal (fun a => ((p a).natDegree : ℝ)) (low fun a => Real.log (f ((p a).leadingCoeff))) v 0 ≤
        qVal (fun a => ((p a).natDegree : ℝ)) (low fun a => Real.log (f ((p a).leadingCoeff))) u 0 :=
    fun {u v} hu hle => by
      obtain ⟨g1, g2⟩ := log_leadW f fpos (fun a => (p a).natDegree) v
      have g3 := (log_leadW f fpos (fun a => (p a).natDegree) u).2
      have h1 := Real.log_le_log g1 (fmono.monotone hle)
      rw [g2, g3, qVal_split (m := fun a => ((p a).natDegree : ℝ)) k0 k1 v,
        qVal_split (m := fun a => ((p a).natDegree : ℝ)) k0 k1 u, hu] at h1
      linarith
  have D2 := (tie_core (m := fun a => ((p a).natDegree : ℝ)) (c := fun a => Real.log (f ((p a).leadingCoeff)))
    (fun a => Nat.one_le_cast.2 (hd a)) k0 k1
    (Real.log_nonneg (fone α1)) (Real.log_nonneg (fone β1)) hE (A2 u1 (l1 (same u1))) (A2 u2 (l2 (same u2)))).2
  have one_of_log' : ∀ {y : K}, 1 ≤ y → Real.log (f y) = 0 → y = 1 := fun {y} hy h1 => by
    by_contra h2
    have h3 : 1 < f y := by
      have h4 := fmono (lt_of_le_of_ne hy (Ne.symm h2))
      rwa [map_one] at h4
    exact absurd h1 (Real.log_pos h3).ne'
  obtain ⟨a0, a1⟩ : (p 0).leadingCoeff = 1 ∧ (p 1).leadingCoeff = 1 := by
    rcases D2 with ⟨h3, h4⟩ | h3
    · exact ⟨one_of_log' α1 h3, one_of_log' β1 h4⟩
    · refine absurd (fun e he => ?_) hs
      have h6 := h3 e he
      unfold kX kV at h6
      rw [cast_prod_map, cast_prod_map] at h6
      cases hb : e.1
      · rw [hb, cond_false, zero_add] at h6
        rw [cond_false, Nat.zero_add]
        exact_mod_cast h6
      · rw [hb, cond_true] at h6
        rw [cond_true]
        exact_mod_cast h6
  -- the two inserted letters add constants
  have t0 : ∀ y, (p 0).eval y = y + (p 0).eval 0 := fun y => by
    rw [f0 y, a0, one_mul]
  have t1 : ∀ y, (p 1).eval y = y + (p 1).eval 0 := fun y => by
    rw [f1 y, a1, one_mul]
  obtain ⟨M1, s1⟩ := tie_large hδ hp t0 t1 u1 w1
  obtain ⟨M2, s2⟩ := tie_large hδ hp t0 t1 u2 w2
  obtain ⟨M, m1, m2, m3⟩ : ∃ M : K, M1 ≤ M ∧ M2 ≤ M ∧ 1 ≤ M :=
    ⟨max (max M1 M2) 1, (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hm : ∀ a, 1 ≤ slopeK p M a := fun a => by
    unfold slopeK
    split_ifs with h1 h2
    · exact le_rfl
    · exact (klinear_of_degree_one hδ (hp a) h2).1
    · exact m3
  have D3 := (tie_core (m := slopeK p M) (c := fun a => (p a).eval 0) hm rfl rfl ((hp 0).1 0 le_rfl)
    ((hp 1).1 0 le_rfl) hE (s1 M m1).1 (s2 M m2).1).1
  rcases List.mem_cons.1 hσ with rfl | hσ
  · exact absurd ((s1 M m1).2 D3.1 x hx) hlt.ne
  · rw [List.mem_singleton.1 hσ] at hlt
    exact absurd ((s2 M m2).2 D3.2 x hx) hlt.ne

theorem solves_of_removal {E : List Eqn} (hE : Pure E) (hplus : ∃ e ∈ E, e.1 = true)
    (h : KRemoves K [tie1 E, tie2 E]) : ∃ m : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ SolvesE m E := by
  obtain ⟨δ, hδ, p, hp, hw, hs⟩ := h
  exact solves_of_tie hE hplus hδ hp (fun ρ hρ X => ⟨max X 0, le_max_left _ _, le_max_right _ _,
    hw ρ hρ _ (le_max_right _ _)⟩) hs

end TieSolve

/-! ## A solution gives polynomials -/

section TieModel

variable {μ : ℕ → ℕ}

/-- For a solution the three sums agree up to the factor two. -/
theorem sums_of_solves : ∀ {E : List Eqn}, SolvesE μ E →
    sumS (gQ μ) (lam μ) E = sumS (gP μ) (lam μ) E ∧ sumS (gR μ) (lam μ) E = 2 * sumS (gP μ) (lam μ) E
  | [], _ => ⟨rfl, rfl⟩
  | e :: E, h => by
    obtain ⟨h1, h2⟩ := sums_of_solves fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have h3 : (e.2.1.map μ).prod = rhs μ e := h e List.mem_cons_self
    constructor
    · show gQ μ e + lam μ e * sumS (gQ μ) (lam μ) E = gP μ e + lam μ e * sumS (gP μ) (lam μ) E
      rw [h1, gQ, gP, h3]
    · show gR μ e + lam μ e * sumS (gR μ) (lam μ) E = 2 * (gP μ e + lam μ e * sumS (gP μ) (lam μ) E)
      rw [h2, gR, gP, h3]
      ring

theorem monV_append {R : Type*} [Semiring R] {A B : ℕ} (u v : List ℕ) (x : R) :
    monV μ A B (u ++ v) x = monV μ A B u (monV μ A B v x) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show monF μ A B a (monV μ A B (u ++ v) x) = monF μ A B a (monV μ A B u (monV μ A B v x))
    rw [ih]

/-- The words of the equations consist of the inserted letters and of letters of the equations. -/
theorem flat_letters {E : List Eqn} (hE : Pure E) {A : List ℕ} {x : ℕ}
    (hx : x ∈ E.flatMap (pathP A) ∨ x ∈ E.flatMap (pathQ A) ∨ x ∈ E.flatMap (pathR A)) :
    x ∈ A ∨ (2 ≤ x ∧ x ≠ 4) := by
  have hi : ∀ e : Eqn, x ∈ ins A e → x ∈ A := fun e h => by
    unfold ins at h
    cases hb : e.1
    · rw [hb, cond_false] at h
      exact absurd h List.not_mem_nil
    · rw [hb, cond_true] at h
      exact h
  rcases hx with hx | hx | hx
  · obtain ⟨e, he, h1⟩ := List.mem_flatMap.1 hx
    have h2 := hE e he x
    simp only [pathP, List.mem_append] at h1 h2
    tauto
  · obtain ⟨e, he, h1⟩ := List.mem_flatMap.1 hx
    have h2 := hE e he x
    have h3 := hi e
    simp only [pathQ, List.mem_append] at h1 h2
    tauto
  · obtain ⟨e, he, h1⟩ := List.mem_flatMap.1 hx
    have h2 := hE e he x
    have h3 := hi e
    simp only [pathR, List.mem_append] at h1 h2
    tauto

/-- The values of the words of the equations for the functions of a solution. -/
theorem monV_flat {R : Type*} [CommSemiring R] {E : List Eqn} (hE : Pure E) (h0 : μ 0 = 1) (h1 : μ 1 = 1)
    (B : ℕ) {A : List ℕ} (hA : ∀ x ∈ A, x ≠ 4) (hA1 : (A.map μ).prod = 1) (y : R) :
    monV μ B 1 (E.flatMap (pathP A)) y =
      2 ^ ((B * pre μ 0 A + pre μ 1 A) * sumS (gP μ) (lam μ) E) * y ^ tot μ E ∧
    monV μ B 1 (E.flatMap (pathQ A)) y =
      2 ^ ((B * pre μ 0 A + pre μ 1 A) * sumS (gQ μ) (lam μ) E) * y ^ tot μ E ∧
    monV μ B 1 (E.flatMap (pathR A)) y =
      2 ^ ((B * pre μ 0 A + pre μ 1 A) * sumS (gR μ) (lam μ) E) * y ^ tot μ E := by
  have no : ∀ {x : ℕ}, (x ∈ E.flatMap (pathP A) ∨ x ∈ E.flatMap (pathQ A) ∨ x ∈ E.flatMap (pathR A)) → x ≠ 4 :=
    fun hx => by
      rcases flat_letters hE hx with h | h
      · exact hA _ h
      · exact h.2
  have z : (0 : ℕ) < 2 := by omega
  have o : (1 : ℕ) < 2 := by omega
  have P := fun (l : ℕ) (hl : l < 2) => pre_flat (m := μ) (l := l) (E := E) fun e he =>
    (path_facts hA1 (pre_letters hE hl he).1 (pre_letters hE hl he).2).1
  have Q := fun (l : ℕ) (hl : l < 2) => pre_flat (m := μ) (l := l) (E := E) fun e he =>
    (path_facts hA1 (pre_letters hE hl he).1 (pre_letters hE hl he).2).2.1
  have Rr := fun (l : ℕ) (hl : l < 2) => pre_flat (m := μ) (l := l) (E := E) fun e he =>
    (path_facts hA1 (pre_letters hE hl he).1 (pre_letters hE hl he).2).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [monV_eq h0 h1 fun x hx => no (Or.inl hx), (P 0 z).1, (P 1 o).1, (P 0 z).2]
    show _ = 2 ^ _ * y ^ (E.map (lam μ)).prod
    ring
  · rw [monV_eq h0 h1 fun x hx => no (Or.inr (Or.inl hx)), (Q 0 z).1, (Q 1 o).1, (Q 0 z).2]
    show _ = 2 ^ _ * y ^ (E.map (lam μ)).prod
    ring
  · rw [monV_eq h0 h1 fun x hx => no (Or.inr (Or.inr hx)), (Rr 0 z).1, (Rr 1 o).1, (Rr 0 z).2]
    show _ = 2 ^ _ * y ^ (E.map (lam μ)).prod
    ring

/-- For a solution each rule has the same factor and the same power on both sides, for the arguments
`2 (x + 3)` on the left and `2 x + 3` on the right. -/
theorem tie_model {R : Type*} [CommSemiring R] {E : List Eqn} (hE : Pure E) (h0 : μ 0 = 1) (h1 : μ 1 = 1)
    (hs : SolvesE μ E) {ρ : List ℕ × List ℕ} (hρ : ρ ∈ [tie1 E, tie2 E]) : ∃ s : ℕ, ∀ x : R,
      monV μ (tot μ E) 1 ρ.1 x = 2 ^ s * (2 * (x + 3)) ^ (tot μ E * tot μ E) ∧
      monV μ (tot μ E) 1 ρ.2 x = 2 ^ s * (2 * x + 3) ^ (tot μ E * tot μ E) := by
  obtain ⟨hQ, hR⟩ := sums_of_solves hs
  have pn : ((([] : List ℕ)).map μ).prod = 1 := rfl
  have p0 : (([0] : List ℕ).map μ).prod = 1 := by simp [h0]
  have p1 : (([1] : List ℕ).map μ).prod = 1 := by simp [h1]
  have p00 : (([0, 0] : List ℕ).map μ).prod = 1 := by simp [h0]
  have p11 : (([1, 1] : List ℕ).map μ).prod = 1 := by simp [h1]
  have qn : ∀ l, pre μ l [] = 0 := fun _ => rfl
  have q0 : pre μ 0 [0] = 1 ∧ pre μ 1 [0] = 0 := by simp [pre]
  have q1 : pre μ 0 [1] = 0 ∧ pre μ 1 [1] = 1 := by simp [pre]
  have q00 : pre μ 0 [0, 0] = 2 ∧ pre μ 1 [0, 0] = 0 := by simp [pre, h0]
  have q11 : pre μ 0 [1, 1] = 0 ∧ pre μ 1 [1, 1] = 2 := by simp [pre, h1]
  have fn := fun y : R => monV_flat hE h0 h1 (tot μ E) (A := []) (fun x hx => absurd hx List.not_mem_nil) pn y
  have f0 := fun y : R => monV_flat hE h0 h1 (tot μ E) (A := [0]) (by simp) p0 y
  have f1 := fun y : R => monV_flat hE h0 h1 (tot μ E) (A := [1]) (by simp) p1 y
  have f00 := fun y : R => monV_flat hE h0 h1 (tot μ E) (A := [0, 0]) (by simp) p00 y
  have f11 := fun y : R => monV_flat hE h0 h1 (tot μ E) (A := [1, 1]) (by simp) p11 y
  simp only [qn, mul_zero, add_zero, zero_mul, pow_zero, one_mul] at fn
  simp only [q0.1, q0.2, mul_one, add_zero] at f0
  simp only [q1.1, q1.2, mul_zero, zero_add, one_mul] at f1
  simp only [q00.1, q00.2, add_zero] at f00
  simp only [q11.1, q11.2, mul_zero, zero_add] at f11
  have b00 : ∀ y : R, monV μ (tot μ E) 1 [0, 0] y = 2 ^ (2 * tot μ E) * y := fun y => by
    show 2 ^ tot μ E * (2 ^ tot μ E * y) = _
    ring
  have b1 : ∀ x : R, monV μ (tot μ E) 1 [1, 4, 4, 4] x = 2 * (x + 3) := fun x => by
    show 2 ^ 1 * (x + 1 + 1 + 1) = _
    ring
  have b2 : ∀ x : R, monV μ (tot μ E) 1 [1, 1, 4, 4, 4, 1] x = 2 ^ 2 * (2 * x + 3) := fun x => by
    show 2 ^ 1 * (2 ^ 1 * (2 ^ 1 * x + 1 + 1 + 1)) = _
    ring
  have b3 : ∀ x : R, monV μ (tot μ E) 1 [1, 1, 1, 4, 4, 4] x = 2 ^ 2 * (2 * (x + 3)) := fun x => by
    show 2 ^ 1 * (2 ^ 1 * (2 ^ 1 * (x + 1 + 1 + 1))) = _
    ring
  have b4 : ∀ x : R, monV μ (tot μ E) 1 [4, 4, 4, 1] x = 2 * x + 3 := fun x => by
    show 2 ^ 1 * x + 1 + 1 + 1 = _
    ring
  rcases List.mem_cons.1 hρ with rfl | hρ
  · refine ⟨2 * (tot μ E * sumS (gP μ) (lam μ) E) + 2 * (tot μ E * tot μ E), fun x => ⟨?_, ?_⟩⟩
    · rw [tie1, monV_append, monV_append, monV_append, b1, (fn _).1, b00, (f0 _).2.2, hR]
      generalize 2 * (x + 3) = y
      generalize (2 : R) = w
      ring
    · rw [tie1, monV_append, monV_append, b2, (f11 _).1, (fn _).2.2]
      generalize 2 * x + 3 = y
      generalize (2 : R) = w
      ring
  · rw [List.mem_singleton.1 hρ]
    refine ⟨2 * (tot μ E * sumS (gP μ) (lam μ) E) + 2 * (tot μ E * tot μ E), fun x => ⟨?_, ?_⟩⟩
    · rw [tie2, monV_append, monV_append, b3, (f1 _).2.2, (fn _).2.1, hR]
      generalize 2 * (x + 3) = y
      generalize (2 : R) = w
      ring
    · rw [tie2, monV_append, monV_append, monV_append, b4, (fn _).2.2, b00, (f00 _).2.1, hQ]
      generalize 2 * x + 3 = y
      generalize (2 : R) = w
      ring

theorem tot_pos (hμ : ∀ k, 1 ≤ μ k) (E : List Eqn) : 1 ≤ tot μ E :=
  Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h => by
    obtain ⟨e, _, h1⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h)
    exact absurd h1 (Nat.pos_iff_ne_zero.1 (lam_pos hμ e)))

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A solution of the equations as a solution of the list with each equation two times, with the number one for
the two inserted letters. -/
theorem norm_twice {E : Eqs} (h : ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) :
    ∃ μ : ℕ → ℕ, (∀ a, 1 ≤ μ a) ∧ μ 0 = 1 ∧ μ 1 = 1 ∧ SolvesE μ (twice E) := by
  obtain ⟨m, hm, hs⟩ := solves_toE.2 h
  exact solves_norm (twice_pure E) hm (solves_twice.2 hs)

/-- A solution of the equations gives polynomials over each ordered field that orient both rules. -/
theorem tie_of_solves {E : Eqs} (h : ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) : SysKPoly K (tieSys E) := by
  obtain ⟨μ, hμ, h0, h1, hs⟩ := norm_twice h
  refine ⟨1, one_pos, monP μ (tot μ (twice E)) 1, fun a => ⟨fun t ht => ?_, fun t u ht htu => ?_⟩, fun ρ hρ t ht => ?_⟩
  · show 0 ≤ (monP μ (tot μ (twice E)) 1 a : K[X]).eval t
    rw [monP_eval]
    have := (monF_facts (R := K) (A := tot μ (twice E)) (B := 1) hμ a).1 (t + 1) (by linarith)
    linarith
  · show (monP μ (tot μ (twice E)) 1 a : K[X]).eval t + 1 ≤ (monP μ (tot μ (twice E)) 1 a : K[X]).eval u
    rw [monP_eval, monP_eval]
    have := (monF_facts (R := K) (A := tot μ (twice E)) (B := 1) hμ a).2 (t + 1) (u + 1) (by linarith) (by linarith)
    linarith
  · have e1 := monP_kval (μ := μ) (A := tot μ (twice E)) (B := 1) ρ.1 t
    have e2 := monP_kval (μ := μ) (A := tot μ (twice E)) (B := 1) ρ.2 t
    obtain ⟨s, h3⟩ := tie_model (R := K) (twice_pure E) h0 h1 hs hρ
    obtain ⟨k1, k2⟩ := h3 (t + 1)
    have hD : 1 ≤ tot μ (twice E) * tot μ (twice E) := Nat.mul_pos (tot_pos hμ _) (tot_pos hμ _)
    -- the power and the factor are strictly monotone
    let ν : ℕ → ℕ := fun _ => tot μ (twice E) * tot μ (twice E)
    have g1 := (monF_facts (R := K) (μ := ν) (A := s) (B := 1) (fun _ => hD) 5).2 (2 * (t + 1) + 3) (2 * (t + 1 + 3))
      (by linarith) (by linarith)
    have g2 := (monF_facts (R := K) (μ := ν) (A := s) (B := 1) (fun _ => hD) 0).2 _ _
      (one_le_pow₀ (by linarith : (1 : K) ≤ 2 * (t + 1) + 3) : (1 : K) ≤ (2 * (t + 1) + 3) ^ (ν 5)) g1
    have g3 : 2 ^ s * (2 * (t + 1) + 3) ^ (tot μ (twice E) * tot μ (twice E)) + 1 ≤
      2 ^ s * (2 * (t + 1 + 3)) ^ (tot μ (twice E) * tot μ (twice E)) := g2
    linarith

theorem monF_strictMono (hμ : ∀ k, 1 ≤ μ k) (A B a : ℕ) : StrictMono fun n : ℕ => monF μ A B a n := by
  intro x y hxy
  show monF μ A B a x < monF μ A B a y
  unfold monF
  split_ifs
  · exact Nat.mul_lt_mul_of_pos_left hxy (Nat.pow_pos two_pos)
  · exact Nat.mul_lt_mul_of_pos_left hxy (Nat.pow_pos two_pos)
  · exact Nat.add_lt_add_right hxy 1
  · exact Nat.pow_lt_pow_left hxy (Nat.one_le_iff_ne_zero.1 (hμ a))

theorem monN_eval (A B a n : ℕ) : (monF μ A B a (X : ℕ[X])).eval n = monF μ A B a n := by
  have h2 : ((2 : ℕ[X])).eval n = 2 := by
    have : (2 : ℕ[X]) = C 2 := rfl
    rw [this, eval_C]
  unfold monF
  split_ifs <;> simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, h2]

theorem monN_wval (A B : ℕ) (w : List ℕ) (n : ℕ) :
    wval (fun a n => (monF μ A B a (X : ℕ[X])).eval n) w n = monV μ A B w n := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show (monF μ A B a (X : ℕ[X])).eval (wval (fun a n => (monF μ A B a (X : ℕ[X])).eval n) w n) =
      monF μ A B a (monV μ A B w n)
    rw [ih, monN_eval]

/-- A solution of the equations gives polynomials with natural coefficients that orient both rules. -/
theorem natTie_of_solves {E : Eqs} (h : ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) :
    NatPolyOriented (tieSys E) := by
  obtain ⟨μ, hμ, h0, h1, hs⟩ := norm_twice h
  refine ⟨fun a => monF μ (tot μ (twice E)) 1 a X, fun a => ?_, fun ρ hρ n => ?_⟩
  · have h2 : (fun n => (monF μ (tot μ (twice E)) 1 a (X : ℕ[X])).eval n) = fun n : ℕ => monF μ (tot μ (twice E)) 1 a n :=
      funext fun n => monN_eval _ _ _ _
    show StrictMono fun n => (monF μ (tot μ (twice E)) 1 a (X : ℕ[X])).eval n
    rw [h2]
    exact monF_strictMono hμ _ _ _
  · obtain ⟨s, h3⟩ := tie_model (R := ℕ) (twice_pure E) h0 h1 hs hρ
    obtain ⟨k1, k2⟩ := h3 n
    have hD : 1 ≤ tot μ (twice E) * tot μ (twice E) := Nat.mul_pos (tot_pos hμ _) (tot_pos hμ _)
    show wval (fun a n => (monF μ (tot μ (twice E)) 1 a (X : ℕ[X])).eval n) ρ.2 n <
      wval (fun a n => (monF μ (tot μ (twice E)) 1 a (X : ℕ[X])).eval n) ρ.1 n
    rw [monN_wval, monN_wval, k1, k2]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (Nat.one_le_iff_ne_zero.1 hD))
      (Nat.pow_pos two_pos)

end TieModel

/-! ## Termination -/

section TieTerminates

/-- The weight of a word behind the letters `o`, with the last letter of `o` first, and behind `c` letters `0`
and `d` letters `1` since the last letter `4`. Each letter `4` counts the letters `0` or the letters `1` between
the letter `4` before it and itself. The letter `2 M` places before in the word of the letters from two on
decides between the two counts. Letters `4` further to the left have a larger factor. -/
def potN (M z s : ℕ) : List ℕ → ℕ → ℕ → List ℕ → ℕ
  | _, _, _, [] => 0
  | o, c, d, a :: w =>
    if a = 0 then potN M z s o (c + 1) d w
    else if a = 1 then potN M z s o c (d + 1) w
    else if a = 4 then
      (if o[2 * M - 1]? = some z then c else if o[2 * M - 1]? = some s then d else 0) * 2 ^ w.count 4 +
        potN M z s (a :: o) 0 0 w
    else potN M z s (a :: o) c d w

variable {M z s : ℕ}

theorem potN_free {w : List ℕ} (hw : ∀ x ∈ w, x ≠ 4) : ∀ (o : List ℕ) (c d : ℕ) (v : List ℕ),
    potN M z s o c d (w ++ v) = potN M z s ((unk w).reverse ++ o) (c + w.count 0) (d + w.count 1) v := by
  induction w with
  | nil => exact fun o c d v => rfl
  | cons a w ih =>
    intro o c d v
    have ih' := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
    match a, hw a List.mem_cons_self with
    | 0, _ =>
      show potN M z s o (c + 1) d (w ++ v) = _
      rw [ih', List.count_cons_self, List.count_cons_of_ne (by decide)]
      show _ = potN M z s ((unk w).reverse ++ o) _ _ v
      rw [Nat.add_right_comm, Nat.add_assoc c]
    | 1, _ =>
      show potN M z s o c (d + 1) (w ++ v) = _
      rw [ih', List.count_cons_self, List.count_cons_of_ne (by decide)]
      show _ = potN M z s ((unk w).reverse ++ o) _ _ v
      rw [Nat.add_right_comm d, Nat.add_assoc d]
    | a + 2, h4 =>
      have h1 : potN M z s o c d ((a + 2) :: (w ++ v)) = potN M z s ((a + 2) :: o) c d (w ++ v) := by
        rw [potN, if_neg (by omega), if_neg (by omega), if_neg h4]
      rw [List.cons_append, h1, ih', unk_two, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.count_cons_of_ne (by omega), List.count_cons_of_ne (by omega)]

/-- One more letter `1` in front of a word costs less than the factor of the next place. -/
theorem potN_one (w : List ℕ) : ∀ (o : List ℕ) (c d : ℕ),
    potN M z s o c (d + 1) w + 1 ≤ potN M z s o c d w + 2 ^ w.count 4 := by
  induction w with
  | nil => exact fun o c d => le_rfl
  | cons a w ih =>
    intro o c d
    rcases letter_cases a with rfl | rfl | rfl | h
    · rw [List.count_cons_of_ne (by decide)]
      exact ih o (c + 1) d
    · rw [List.count_cons_of_ne (by decide)]
      exact ih o c (d + 1)
    · rw [List.count_cons_self, pow_succ]
      show (if o[2 * M - 1]? = some z then c else if o[2 * M - 1]? = some s then d + 1 else 0) * 2 ^ w.count 4 +
          potN M z s (4 :: o) 0 0 w + 1 ≤
        (if o[2 * M - 1]? = some z then c else if o[2 * M - 1]? = some s then d else 0) * 2 ^ w.count 4 +
          potN M z s (4 :: o) 0 0 w + 2 ^ w.count 4 * 2
      have h1 : 1 ≤ 2 ^ w.count 4 := Nat.one_le_two_pow
      split_ifs
      · omega
      · rw [Nat.succ_mul]
        omega
      · omega
    · have h1 : ∀ d, potN M z s o c d (a :: w) = potN M z s (a :: o) c d w := fun d => by
        rw [potN, if_neg (by omega), if_neg (by omega), if_neg h.2]
      rw [h1, h1, List.count_cons_of_ne h.2]
      exact ih (a :: o) c d

/-- A smaller weight behind each beginning stays smaller behind one more word. -/
theorem potN_ctx {u v : List ℕ} (h : ∀ o c d, potN M z s o c d v < potN M z s o c d u)
    (h4 : v.count 4 = u.count 4) (x : List ℕ) : ∀ o c d,
    potN M z s o c d (x ++ v) < potN M z s o c d (x ++ u) := by
  induction x with
  | nil => exact h
  | cons a x ih =>
    intro o c d
    rcases letter_cases a with rfl | rfl | rfl | ha
    · exact ih o (c + 1) d
    · exact ih o c (d + 1)
    · have h1 : (x ++ v).count 4 = (x ++ u).count 4 := by rw [List.count_append, List.count_append, h4]
      show _ * 2 ^ (x ++ v).count 4 + potN M z s (4 :: o) 0 0 (x ++ v) <
        _ * 2 ^ (x ++ u).count 4 + potN M z s (4 :: o) 0 0 (x ++ u)
      rw [h1]
      exact Nat.add_lt_add_left (ih (4 :: o) 0 0) _
    · have h1 : ∀ w, potN M z s o c d (a :: w) = potN M z s (a :: o) c d w := fun w => by
        rw [potN, if_neg (by omega), if_neg (by omega), if_neg ha.2]
      rw [List.cons_append, List.cons_append, h1, h1]
      exact ih (a :: o) c d

theorem potN_four (o w : List ℕ) : potN M z s o 0 0 (4 :: w) = potN M z s (4 :: o) 0 0 w := by
  show (if o[2 * M - 1]? = some z then 0 else if o[2 * M - 1]? = some s then 0 else 0) * 2 ^ w.count 4 +
    potN M z s (4 :: o) 0 0 w = _
  rw [ite_self, ite_self, Nat.zero_mul, Nat.zero_add]

/-- One step at three letters `4`. The words in front of them have the same letters from two on. The left side
has more letters of the kind that counts, and the right side puts one letter `1` behind the letters `4`. -/
theorem potN_step {U V : List ℕ} (hU : ∀ x ∈ U, x ≠ 4) (hV : ∀ x ∈ V, x ≠ 4) (huv : unk U = unk V)
    (h : ∀ o : List ℕ,
      (((unk U).reverse ++ o)[2 * M - 1]? = some z ∧ V.count 0 < U.count 0) ∨
      (((unk U).reverse ++ o)[2 * M - 1]? = some s ∧ s ≠ z ∧ V.count 1 < U.count 1))
    (y o : List ℕ) (c d : ℕ) :
    potN M z s o c d (V ++ 4 :: 4 :: 4 :: 1 :: y) < potN M z s o c d (U ++ 4 :: 4 :: 4 :: y) := by
  rw [potN_free hU, potN_free hV, ← huv]
  have h1 := potN_one (M := M) (z := z) (s := s) y (4 :: 4 :: 4 :: ((unk U).reverse ++ o)) 0 0
  have h2 : (4 :: 4 :: 1 :: y).count 4 = y.count 4 + 2 := by
    rw [List.count_cons_self, List.count_cons_self, List.count_cons_of_ne (by decide)]
  have h3 : (4 :: 4 :: y).count 4 = y.count 4 + 2 := by
    rw [List.count_cons_self, List.count_cons_self]
  show (if ((unk U).reverse ++ o)[2 * M - 1]? = some z then c + V.count 0
      else if ((unk U).reverse ++ o)[2 * M - 1]? = some s then d + V.count 1 else 0) * 2 ^ (4 :: 4 :: 1 :: y).count 4 +
      potN M z s (4 :: ((unk U).reverse ++ o)) 0 0 (4 :: 4 :: 1 :: y) <
    (if ((unk U).reverse ++ o)[2 * M - 1]? = some z then c + U.count 0
      else if ((unk U).reverse ++ o)[2 * M - 1]? = some s then d + U.count 1 else 0) * 2 ^ (4 :: 4 :: y).count 4 +
      potN M z s (4 :: ((unk U).reverse ++ o)) 0 0 (4 :: 4 :: y)
  rw [h2, h3, potN_four, potN_four, potN_four, potN_four]
  have h4 : potN M z s (4 :: 4 :: 4 :: ((unk U).reverse ++ o)) 0 0 (1 :: y) =
      potN M z s (4 :: 4 :: 4 :: ((unk U).reverse ++ o)) 0 (0 + 1) y := rfl
  rw [h4]
  have h5 : 2 ^ (y.count 4 + 2) = 2 ^ y.count 4 * 4 := pow_add 2 _ 2
  have h6 : 1 ≤ 2 ^ y.count 4 := Nat.one_le_two_pow
  have key : ∀ {a b : ℕ}, a < b → a * 2 ^ (y.count 4 + 2) + 2 ^ (y.count 4 + 2) ≤ b * 2 ^ (y.count 4 + 2) :=
    fun {a b} hab => by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hab
  rcases h o with ⟨h7, h8⟩ | ⟨h7, h8, h9⟩
  · rw [if_pos h7, if_pos h7]
    have := key (Nat.add_lt_add_left h8 c)
    omega
  · have h10 : ((unk U).reverse ++ o)[2 * M - 1]? ≠ some z := by
      rw [h7]
      exact fun h11 => h8 (Option.some.inj h11)
    rw [if_neg h10, if_neg h10, if_pos h7, if_pos h7]
    have := key (Nat.add_lt_add_left h9 d)
    omega

/-- The weight of a word goes down with each step of the two rules, if the words of the first rule and the
words of the second rule start with different letters of the equations. -/
theorem tie_drop {E : List Eqn} (hE : Pure E) {t t' : List ℕ} (hz : E.flatMap (pathR []) = z :: t)
    (hs : E.flatMap (pathQ []) = s :: t') (hzs : s ≠ z) : ∃ M, ∀ ρ ∈ [tie1 E, tie2 E], ∀ x y,
      potN M z s [] 0 0 (x ++ (ρ.2 ++ y)) < potN M z s [] 0 0 (x ++ (ρ.1 ++ y)) := by
  let M := (E.flatMap (pathP [])).length
  have lR : t.length + 1 = M := by
    have h1 := congrArg List.length hz
    rw [flat_length (fun e => (path_length e).2), List.length_cons] at h1
    exact h1.symm
  have lQ : t'.length + 1 = M := by
    have h1 := congrArg List.length hs
    rw [flat_length (fun e => (path_length e).1), List.length_cons] at h1
    exact h1.symm
  have hP : ∀ A : List ℕ, unk A = [] → unk (E.flatMap (pathP A)) = E.flatMap (pathP []) := fun A hA =>
    unk_flat fun e he => (unk_path hA (hE e he)).1
  have hQ : ∀ A : List ℕ, unk A = [] → unk (E.flatMap (pathQ A)) = E.flatMap (pathQ []) := fun A hA =>
    unk_flat fun e he => (unk_path hA (hE e he)).2.1
  have hR : ∀ A : List ℕ, unk A = [] → unk (E.flatMap (pathR A)) = E.flatMap (pathR []) := fun A hA =>
    unk_flat fun e he => (unk_path hA (hE e he)).2.2
  have no : ∀ {A : List ℕ} (i : ℕ), i ∉ A → (i < 2 ∨ i = 4) → i ∉ E.flatMap (pathP A) ∧
      i ∉ E.flatMap (pathQ A) ∧ i ∉ E.flatMap (pathR A) := fun {A} i hi h2 => by
    have h3 : ∀ {x : ℕ}, x ∈ A ∨ (2 ≤ x ∧ x ≠ 4) → x ≠ i := fun {x} hx h4 => by
      rcases hx with hx | hx
      · exact hi (h4 ▸ hx)
      · omega
    exact ⟨fun h => h3 (flat_letters hE (Or.inl h)) rfl, fun h => h3 (flat_letters hE (Or.inr (Or.inl h))) rfl,
      fun h => h3 (flat_letters hE (Or.inr (Or.inr h))) rfl⟩
  have four : ∀ {w : List ℕ}, 4 ∉ w → ∀ x ∈ w, x ≠ 4 := fun h x hx h4 => h (h4 ▸ hx)
  -- the first rule
  let U1 := E.flatMap (pathR [0]) ++ ([0, 0] ++ (E.flatMap (pathP []) ++ [1]))
  let V1 := E.flatMap (pathR []) ++ (E.flatMap (pathP [1, 1]) ++ [1, 1])
  let U2 := E.flatMap (pathQ []) ++ (E.flatMap (pathR [1]) ++ [1, 1, 1])
  let V2 := E.flatMap (pathQ [0, 0]) ++ ([0, 0] ++ E.flatMap (pathR []))
  have n1 : ∀ x ∈ U1, x ≠ 4 := four fun h => by
    have a1 := (no (A := [0]) 4 (by decide) (Or.inr rfl)).2.2
    have a2 := (no (A := []) 4 (by decide) (Or.inr rfl)).1
    simp only [U1, List.mem_append] at h
    rcases h with h | h | h | h
    · exact a1 h
    · exact absurd h (by decide)
    · exact a2 h
    · exact absurd h (by decide)
  have n2 : ∀ x ∈ V1, x ≠ 4 := four fun h => by
    have a1 := (no (A := []) 4 (by decide) (Or.inr rfl)).2.2
    have a2 := (no (A := [1, 1]) 4 (by decide) (Or.inr rfl)).1
    simp only [V1, List.mem_append] at h
    rcases h with h | h | h
    · exact a1 h
    · exact a2 h
    · exact absurd h (by decide)
  have n3 : ∀ x ∈ U2, x ≠ 4 := four fun h => by
    have a1 := (no (A := []) 4 (by decide) (Or.inr rfl)).2.1
    have a2 := (no (A := [1]) 4 (by decide) (Or.inr rfl)).2.2
    simp only [U2, List.mem_append] at h
    rcases h with h | h | h
    · exact a1 h
    · exact a2 h
    · exact absurd h (by decide)
  have n4 : ∀ x ∈ V2, x ≠ 4 := four fun h => by
    have a1 := (no (A := [0, 0]) 4 (by decide) (Or.inr rfl)).2.1
    have a2 := (no (A := []) 4 (by decide) (Or.inr rfl)).2.2
    simp only [V2, List.mem_append] at h
    rcases h with h | h | h
    · exact a1 h
    · exact absurd h (by decide)
    · exact a2 h
  have k1 : V1.count 0 < U1.count 0 := by
    have a1 : V1.count 0 = 0 := List.count_eq_zero.2 fun h => by
      have a1 := (no (A := []) 0 (by decide) (Or.inl (by decide))).2.2
      have a2 := (no (A := [1, 1]) 0 (by decide) (Or.inl (by decide))).1
      simp only [V1, List.mem_append] at h
      rcases h with h | h | h
      · exact a1 h
      · exact a2 h
      · exact absurd h (by decide)
    rw [a1]
    refine List.count_pos_iff.2 ?_
    simp only [U1, List.mem_append]
    exact Or.inr (Or.inl (by decide))
  have k2 : V2.count 1 < U2.count 1 := by
    have a1 : V2.count 1 = 0 := List.count_eq_zero.2 fun h => by
      have a1 := (no (A := [0, 0]) 1 (by decide) (Or.inl (by decide))).2.1
      have a2 := (no (A := []) 1 (by decide) (Or.inl (by decide))).2.2
      simp only [V2, List.mem_append] at h
      rcases h with h | h | h
      · exact a1 h
      · exact absurd h (by decide)
      · exact a2 h
    rw [a1]
    refine List.count_pos_iff.2 ?_
    simp only [U2, List.mem_append]
    exact Or.inr (Or.inr (by decide))
  have v1 : unk U1 = E.flatMap (pathR []) ++ E.flatMap (pathP []) := by
    simp only [U1, unk_append, hR [0] rfl, hP [] rfl]
    show _ ++ ([] ++ (_ ++ [])) = _
    rw [List.append_nil, List.nil_append]
  have v2 : unk V1 = E.flatMap (pathR []) ++ E.flatMap (pathP []) := by
    simp only [V1, unk_append, hR [] rfl, hP [1, 1] rfl]
    show _ ++ (_ ++ []) = _
    rw [List.append_nil]
  have v3 : unk U2 = E.flatMap (pathQ []) ++ E.flatMap (pathR []) := by
    simp only [U2, unk_append, hQ [] rfl, hR [1] rfl]
    show _ ++ (_ ++ []) = _
    rw [List.append_nil]
  have v4 : unk V2 = E.flatMap (pathQ []) ++ E.flatMap (pathR []) := by
    simp only [V2, unk_append, hQ [0, 0] rfl, hR [] rfl]
    rfl
  have g1 : ∀ o : List ℕ, ((unk U1).reverse ++ o)[2 * M - 1]? = some z := fun o => by
    have h1 := first_letter (E.flatMap (pathP [])) t o z
    rw [v1, List.reverse_append, List.append_assoc, hz]
    rwa [show (E.flatMap (pathP [])).length + t.length = 2 * M - 1 by
      show M + t.length = _
      omega] at h1
  have g2 : ∀ o : List ℕ, ((unk U2).reverse ++ o)[2 * M - 1]? = some s := fun o => by
    have h1 := first_letter (E.flatMap (pathR [])) t' o s
    rw [v3, List.reverse_append, List.append_assoc, hs]
    rwa [show (E.flatMap (pathR [])).length + t'.length = 2 * M - 1 by
      rw [flat_length (fun e => (path_length e).2)]
      show M + t'.length = _
      omega] at h1
  have w1 : (tie1 E).1 = U1 ++ [4, 4, 4] ∧ (tie1 E).2 = V1 ++ [4, 4, 4, 1] := by
    constructor <;> simp only [tie1, U1, V1, List.append_assoc, List.cons_append, List.nil_append]
  have w2 : (tie2 E).1 = U2 ++ [4, 4, 4] ∧ (tie2 E).2 = V2 ++ [4, 4, 4, 1] := by
    constructor <;> simp only [tie2, U2, V2, List.append_assoc, List.cons_append, List.nil_append]
  have c4 : ∀ {U V : List ℕ}, (∀ x ∈ U, x ≠ 4) → (∀ x ∈ V, x ≠ 4) → ∀ y : List ℕ,
      (V ++ 4 :: 4 :: 4 :: 1 :: y).count 4 = (U ++ 4 :: 4 :: 4 :: y).count 4 := fun {U V} hU hV y => by
    rw [List.count_append, List.count_append, List.count_eq_zero.2 fun h => hU 4 h rfl,
      List.count_eq_zero.2 fun h => hV 4 h rfl]
    simp only [List.count_cons_self, List.count_cons_of_ne (show (1 : ℕ) ≠ 4 by decide)]
  refine ⟨M, fun ρ hρ x y => ?_⟩
  rcases List.mem_cons.1 hρ with rfl | hρ
  · rw [w1.1, w1.2, List.append_assoc V1 [4, 4, 4, 1] y, List.append_assoc U1 [4, 4, 4] y]
    exact potN_ctx (fun o c d => potN_step n1 n2 (v1.trans v2.symm) (fun o => Or.inl ⟨g1 o, k1⟩) y o c d)
      (c4 n1 n2 y) x [] 0 0
  · rw [List.mem_singleton.1 hρ, w2.1, w2.2, List.append_assoc V2 [4, 4, 4, 1] y, List.append_assoc U2 [4, 4, 4] y]
    exact potN_ctx (fun o c d => potN_step n3 n4 (v3.trans v4.symm) (fun o => Or.inr ⟨g2 o, hzs, k2⟩) y o c d)
      (c4 n3 n4 y) x [] 0 0

/-- Termination. The two rules terminate for each list of equations. -/
theorem tie_terminates (E : Eqs) : StrTerminates (tieSys E) := by
  obtain ⟨M, h⟩ := tie_drop (z := 3) (s := 2) (twice_pure E) rfl rfl (by decide)
  refine Subrelation.wf (r := InvImage (· < ·) (potN M 3 2 [] 0 0)) ?_ (InvImage.wf _ wellFounded_lt)
  rintro v u ⟨x, y, ρ, hρ, rfl, rfl⟩
  exact h ρ hρ x y

theorem tieSys_primrec : Primrec tieSys := by
  have ap : ∀ {f g : List Eqn → List ℕ}, Primrec f → Primrec g → Primrec fun E => f E ++ g E :=
    fun hf hg => Primrec.list_append.comp hf hg
  have fl : ∀ {p : Eqn → List ℕ}, Primrec p → Primrec fun E : List Eqn => E.flatMap p := fun h =>
    Primrec.list_flatMap Primrec.id (h.comp Primrec.snd).to₂
  have hP := fun A => fl (path_primrec A).1
  have hQ := fun A => fl (path_primrec A).2.1
  have hR := fun A => fl (path_primrec A).2.2
  have co : ∀ A : List ℕ, Primrec fun _ : List Eqn => A := fun A => Primrec.const A
  have r1 : Primrec tie1 := Primrec.pair (ap (hR [0]) (ap (co [0, 0]) (ap (hP []) (co [1, 4, 4, 4]))))
    (ap (hR []) (ap (hP [1, 1]) (co [1, 1, 4, 4, 4, 1])))
  have r2 : Primrec tie2 := Primrec.pair (ap (hQ []) (ap (hR [1]) (co [1, 1, 1, 4, 4, 4])))
    (ap (hQ [0, 0]) (ap (co [0, 0]) (ap (hR []) (co [4, 4, 4, 1]))))
  have tw : Primrec twice := Primrec.list_append.comp toE_primrec toE_primrec
  exact Primrec.list_cons.comp (r1.comp tw) (Primrec.list_cons.comp (r2.comp tw) (Primrec.const []))

end TieTerminates

/-! ## No algorithm for two rules -/

section TieUndecidable

variable {K : Type*} [NormedField K] [LinearOrder K] [IsStrictOrderedRing K] [OrderTopology K] [Archimedean K]

/-- Polynomials over the field orient the two rules of a list of equations if and only if the equations have a
solution in positive natural numbers. The same holds for the removal of one rule. -/
theorem tie_iff (E : Eqs) :
    (SysKPoly K (tieSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) ∧
    (KRemoves K (tieSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) := by
  have h1 : SysKPoly K (tieSys E) → KRemoves K (tieSys E) := kRemoves_of_sys (List.cons_ne_nil _ _)
  have h2 : KRemoves K (tieSys E) → ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := fun h =>
    solves_toE.1 (by
      obtain ⟨m, hm, h3⟩ := solves_of_removal (twice_pure E) (twice_plus E) h
      exact ⟨m, hm, solves_twice.1 h3⟩)
  exact ⟨⟨fun h => h2 (h1 h), tie_of_solves⟩, h2, fun h => h1 (tie_of_solves h)⟩

/-- The hypothesis is Matiyasevich's theorem. For the rational and the real numbers, and for each
Archimedean ordered field with an order topology that is given by a norm: the class `X` is arbitrary between the
systems that strictly monotone polynomials over the field orient and the systems with one rule that they remove.
No computable function decides, for two string rules that terminate together, if the two rules belong to `X`. -/
theorem not_computable_two_field (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    {X : List (List ℕ × List ℕ) → Prop} (h1 : ∀ ρ₁ ρ₂, SysKPoly K [ρ₁, ρ₂] → X [ρ₁, ρ₂])
    (h2 : ∀ ρ₁ ρ₂, X [ρ₁, ρ₂] → KRemoves K [ρ₁, ρ₂]) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ ρ₁ ρ₂, StrTerminates [ρ₁, ρ₂] → (f [ρ₁, ρ₂] = true ↔ X [ρ₁, ρ₂]) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (tieSys (chainE p)),
    hf.comp (tieSys_primrec.comp chainE_primrec).to_comp, ?_⟩)
  funext p
  have h3 : X (tieSys (chainE p)) ↔ SolvablePos ℕ p :=
    ⟨fun hx => (chainE_solvable p).1 ((tie_iff (K := K) _).2.1 (h2 _ _ hx)),
      fun hp => h1 _ _ ((tie_iff (K := K) _).1.2 ((chainE_solvable p).2 hp))⟩
  exact propext ((h _ _ (tie_terminates (chainE p))).trans h3).symm

/-- Polynomials over the rational numbers and over the real numbers: orientation of two rules, and removal of
one of two rules. -/
theorem not_computable_two_fields (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    {X : List (List ℕ × List ℕ) → Prop}
    (hX : X = SysKPoly ℚ ∨ X = SysKPoly ℝ ∨ X = KRemoves ℚ ∨ X = KRemoves ℝ) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ ρ₁ ρ₂, StrTerminates [ρ₁, ρ₂] → (f [ρ₁, ρ₂] = true ↔ X [ρ₁, ρ₂]) := by
  have ne : ∀ ρ₁ ρ₂ : List ℕ × List ℕ, [ρ₁, ρ₂] ≠ [] := fun _ _ => List.cons_ne_nil _ _
  rcases hX with rfl | rfl | rfl | rfl
  · exact not_computable_two_field (K := ℚ) matiyasevich (fun _ _ h => h) fun _ _ h => kRemoves_of_sys (ne _ _) h
  · exact not_computable_two_field (K := ℝ) matiyasevich (fun _ _ h => h) fun _ _ h => kRemoves_of_sys (ne _ _) h
  · exact not_computable_two_field (K := ℚ) matiyasevich (fun _ _ h => kRemoves_of_sys (ne _ _) h) fun _ _ h => h
  · exact not_computable_two_field (K := ℝ) matiyasevich (fun _ _ h => kRemoves_of_sys (ne _ _) h) fun _ _ h => h

end TieUndecidable

end ObservationBoundary.Meta.MatrixTermination
