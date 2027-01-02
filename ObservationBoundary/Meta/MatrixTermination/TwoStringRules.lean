/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.OneRulePolynomial
import ObservationBoundary.Meta.MatrixTermination.StringLinearSystem

set_option autoImplicit false

/-!
# Two string rules and linear functions

For a list of equations `u = 1 + w` and `u = w` between products of unknowns the file gives two string rules.
Linear functions over the natural numbers orient both rules if and only if the equations have a solution in
positive natural numbers. The same holds for linear functions that remove one of the two rules: both rules do
not raise the value, and one rule lowers it for some argument. The two rules terminate for each list of equations, and they are computed from the
equations. The letters `0` and `1` are inserted into words of unknown letters, and the word of the unknown
letters is the same on both sides of each rule. The letter `4` occurs in neither rule.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## The two rules -/

section Rules

/-- An equation between products of letters: `(true, u, w)` is `u = 1 + w`, and `(false, u, w)` is
`u = w`. -/
abbrev Eqn := Bool × List ℕ × List ℕ

/-- The word `A` for an equation `u = 1 + w`, and the empty word for an equation `u = w`. -/
def ins (A : List ℕ) (e : Eqn) : List ℕ := bif e.1 then A else []

/-- The word `u u A w w`. -/
def pathP (A : List ℕ) (e : Eqn) : List ℕ := e.2.1 ++ (e.2.1 ++ (A ++ (e.2.2 ++ e.2.2)))

/-- The word `A w A A w A u u` for `u = 1 + w`, and `w w A u u` for `u = w`. -/
def pathQ (A : List ℕ) (e : Eqn) : List ℕ :=
  ins A e ++ (e.2.2 ++ (ins A e ++ (ins A e ++ (e.2.2 ++ (A ++ (e.2.1 ++ e.2.1))))))

/-- The word `u A A w A A u w` for `u = 1 + w`, and `u w A A u w` for `u = w`. -/
def pathR (A : List ℕ) (e : Eqn) : List ℕ :=
  e.2.1 ++ (ins A e ++ (ins A e ++ (e.2.2 ++ (A ++ (A ++ (e.2.1 ++ e.2.2))))))

/-- The words of all equations with the inserted word `A`, and then the words `u u w w` of all equations. -/
def half (p : List ℕ → Eqn → List ℕ) (A : List ℕ) (E : List Eqn) : List ℕ :=
  E.flatMap (p A) ++ E.flatMap (pathP [])

/-- The number of copies of a letter. -/
def cop (E : List Eqn) : ℕ := 4 * (E.length * E.length) + 1

/-- The word of `n` letters `a`. -/
def cp (a n : ℕ) : List ℕ := (List.range n).map fun _ => a

/-- The first rule. -/
def rule1 (E : List Eqn) : List ℕ × List ℕ :=
  (half pathR [1] E ++ (half pathP [] E ++ cp 0 (cop E)), half pathR [] E ++ (cp 1 (cop E) ++ half pathP [0] E))

/-- The second rule. -/
def rule2 (E : List Eqn) : List ℕ × List ℕ :=
  (half pathQ [] E ++ (cp 1 (cop E) ++ half pathP [] E), half pathQ [1] E ++ (half pathP [] E ++ cp 0 (cop E)))

/-- The letters of the equations are at least two, and the letter `4` is free. -/
def Pure (E : List Eqn) : Prop := ∀ e ∈ E, ∀ x ∈ e.2.1 ++ e.2.2, 2 ≤ x ∧ x ≠ 4

/-- The numbers `m` solve all equations. -/
def SolvesE (m : ℕ → ℕ) (E : List Eqn) : Prop :=
  ∀ e ∈ E, (e.2.1.map m).prod = (bif e.1 then 1 else 0) + (e.2.2.map m).prod

end Rules

/-! ## Sums of prefix products -/

section Prefix

variable {m : ℕ → ℕ} {l : ℕ} {A : List ℕ} {e : Eqn} {E : List Eqn}

theorem pre_append (m : ℕ → ℕ) (l : ℕ) (u v : List ℕ) :
    pre m l (u ++ v) = pre m l u + (u.map m).prod * pre m l v := by
  induction u with
  | nil =>
    show pre m l v = 0 + 1 * pre m l v
    rw [one_mul, zero_add]
  | cons a u ih =>
    show m a * pre m l (u ++ v) + (if a = l then 1 else 0) =
      (m a * pre m l u + if a = l then 1 else 0) + (m a * (u.map m).prod) * pre m l v
    rw [ih]
    ring

theorem pre_pure (hl : l < 2) {w : List ℕ} (h : ∀ x ∈ w, 2 ≤ x) : pre m l w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h1 := h a List.mem_cons_self
    rw [pre_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx), if_neg (by omega), mul_zero]

theorem cp_eq (a n : ℕ) : cp a n = List.replicate n a := by
  rw [cp, List.map_const', List.length_range]

theorem pre_cp {a : ℕ} (ha : m a = 1) (l n : ℕ) :
    pre m l (cp a n) = (if a = l then n else 0) ∧ ((cp a n).map m).prod = 1 := by
  rw [cp_eq]
  refine ⟨?_, by rw [List.map_replicate, List.prod_replicate, ha, one_pow]⟩
  induction n with
  | zero => split_ifs <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, pre_cons, ha, one_mul, ih]
    split_ifs <;> rfl

/-- The product of all letters of the word of one equation. -/
def lam (m : ℕ → ℕ) (e : Eqn) : ℕ :=
  (e.2.1.map m).prod * (e.2.1.map m).prod * ((e.2.2.map m).prod * (e.2.2.map m).prod)

/-- The right side of the equation. -/
def rhs (m : ℕ → ℕ) (e : Eqn) : ℕ := (bif e.1 then 1 else 0) + (e.2.2.map m).prod

def gP (m : ℕ → ℕ) (e : Eqn) : ℕ := (e.2.1.map m).prod * (e.2.1.map m).prod
def gQ (m : ℕ → ℕ) (e : Eqn) : ℕ := rhs m e * rhs m e
def gR (m : ℕ → ℕ) (e : Eqn) : ℕ := 2 * ((e.2.1.map m).prod * rhs m e)

/-- The sum of the values `g`, each one multiplied with the products of the equations in front. -/
def sumS (g L : Eqn → ℕ) : List Eqn → ℕ
  | [] => 0
  | e :: E => g e + L e * sumS g L E

theorem path_facts (hA : (A.map m).prod = 1) (hu : pre m l e.2.1 = 0) (hw : pre m l e.2.2 = 0) :
    (pre m l (pathP A e) = pre m l A * gP m e ∧ ((pathP A e).map m).prod = lam m e) ∧
    (pre m l (pathQ A e) = pre m l A * gQ m e ∧ ((pathQ A e).map m).prod = lam m e) ∧
    (pre m l (pathR A e) = pre m l A * gR m e ∧ ((pathR A e).map m).prod = lam m e) := by
  obtain ⟨b, u, w⟩ := e
  have h0 : pre m l [] = 0 := rfl
  cases b <;>
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
  simp only [pathP, pathQ, pathR, ins, cond_true, cond_false, pre_append, List.map_append, List.prod_append,
    List.map_nil, List.prod_nil, h0, hA, hu, hw, gP, gQ, gR, rhs, lam] at * <;>
  ring

theorem pre_flat {p : Eqn → List ℕ} {g : Eqn → ℕ} {t : ℕ} : ∀ {E : List Eqn},
    (∀ e ∈ E, pre m l (p e) = t * g e ∧ ((p e).map m).prod = lam m e) →
    pre m l (E.flatMap p) = t * sumS g (lam m) E ∧ ((E.flatMap p).map m).prod = (E.map (lam m)).prod
  | [], _ => ⟨(mul_zero t).symm, rfl⟩
  | e :: E, h => by
    obtain ⟨h1, h2⟩ := h e List.mem_cons_self
    obtain ⟨h3, h4⟩ := pre_flat fun e' he' => h e' (List.mem_cons_of_mem _ he')
    constructor
    · rw [List.flatMap_cons, pre_append, h1, h2, h3]
      show t * g e + lam m e * (t * sumS g (lam m) E) = t * (g e + lam m e * sumS g (lam m) E)
      ring
    · rw [List.flatMap_cons, List.map_append, List.prod_append, h2, h4, List.map_cons, List.prod_cons]

/-- The product of all letters of the equations. -/
def tot (m : ℕ → ℕ) (E : List Eqn) : ℕ := (E.map (lam m)).prod

/-- The letters `0` and `1` do not occur in the equations. -/
theorem pre_letters (hE : Pure E) (hl : l < 2) (he : e ∈ E) : pre m l e.2.1 = 0 ∧ pre m l e.2.2 = 0 :=
  ⟨pre_pure hl fun x hx => (hE e he x (List.mem_append_left _ hx)).1,
    pre_pure hl fun x hx => (hE e he x (List.mem_append_right _ hx)).1⟩

theorem half_facts (hE : Pure E) (hl : l < 2) (hA : (A.map m).prod = 1) :
    (pre m l (half pathP A E) = pre m l A * sumS (gP m) (lam m) E ∧
      ((half pathP A E).map m).prod = tot m E * tot m E) ∧
    (pre m l (half pathQ A E) = pre m l A * sumS (gQ m) (lam m) E ∧
      ((half pathQ A E).map m).prod = tot m E * tot m E) ∧
    (pre m l (half pathR A E) = pre m l A * sumS (gR m) (lam m) E ∧
      ((half pathR A E).map m).prod = tot m E * tot m E) := by
  have h1 := fun e (he : e ∈ E) => pre_letters (m := m) hE hl he
  have h2 := fun e (he : e ∈ E) => path_facts (l := l) hA (h1 e he).1 (h1 e he).2
  obtain ⟨t1, t2⟩ := pre_flat (m := m) (l := l) (p := pathP []) (g := gP m) (t := 0) (E := E) fun e he => by
    have h3 := (path_facts (m := m) (A := []) rfl (h1 e he).1 (h1 e he).2).1
    exact ⟨h3.1, h3.2⟩
  have key : ∀ (p : List ℕ → Eqn → List ℕ) (g : Eqn → ℕ),
      (∀ e ∈ E, pre m l (p A e) = pre m l A * g e ∧ ((p A e).map m).prod = lam m e) →
      pre m l (half p A E) = pre m l A * sumS g (lam m) E ∧ ((half p A E).map m).prod = tot m E * tot m E :=
    fun p g h => by
      obtain ⟨h3, h4⟩ := pre_flat h
      constructor
      · rw [half, pre_append, h3, t1, zero_mul, mul_zero, add_zero]
      · rw [half, List.map_append, List.prod_append, h4, t2]
        rfl
  exact ⟨key _ _ fun e he => (h2 e he).1, key _ _ fun e he => (h2 e he).2.1, key _ _ fun e he => (h2 e he).2.2⟩

/-- The sums of prefix products of the two inserted letters in the four words. -/
theorem rule_pre (hE : Pure E) (h0 : m 0 = 1) (h1 : m 1 = 1) :
    (pre m 0 (rule1 E).1 = tot m E * tot m E * (tot m E * tot m E * cop E) ∧
      pre m 1 (rule1 E).1 = sumS (gR m) (lam m) E) ∧
    (pre m 0 (rule1 E).2 = tot m E * tot m E * sumS (gP m) (lam m) E ∧
      pre m 1 (rule1 E).2 = tot m E * tot m E * cop E) ∧
    (pre m 0 (rule2 E).1 = 0 ∧ pre m 1 (rule2 E).1 = tot m E * tot m E * cop E) ∧
    (pre m 0 (rule2 E).2 = tot m E * tot m E * (tot m E * tot m E * cop E) ∧
      pre m 1 (rule2 E).2 = sumS (gQ m) (lam m) E) := by
  have a0 : (([0] : List ℕ).map m).prod = 1 := by simp [h0]
  have a1 : (([1] : List ℕ).map m).prod = 1 := by simp [h1]
  have an : (([] : List ℕ).map m).prod = 1 := rfl
  have e00 : pre m 0 [0] = 1 := by simp [pre]
  have e01 : pre m 0 [1] = 0 := by simp [pre]
  have e10 : pre m 1 [0] = 0 := by simp [pre]
  have e11 : pre m 1 [1] = 1 := by simp [pre]
  have e0 : pre m 0 [] = 0 := rfl
  have e1 : pre m 1 [] = 0 := rfl
  have z : (0 : ℕ) < 2 := by omega
  have o : (1 : ℕ) < 2 := by omega
  obtain ⟨⟨p1, p2⟩, ⟨q1, q2⟩, r1, r2⟩ := half_facts (l := 0) hE z an
  obtain ⟨⟨p3, _⟩, ⟨q3, _⟩, r3, _⟩ := half_facts (l := 1) hE o an
  obtain ⟨⟨p4, p5⟩, _, _⟩ := half_facts (l := 0) hE z a0
  obtain ⟨⟨p6, _⟩, _, _⟩ := half_facts (l := 1) hE o a0
  obtain ⟨_, ⟨q4, q5⟩, r4, r5⟩ := half_facts (l := 0) hE z a1
  obtain ⟨_, ⟨q6, _⟩, r6, _⟩ := half_facts (l := 1) hE o a1
  obtain ⟨c1, c2⟩ := pre_cp h0 0 (cop E)
  obtain ⟨c3, _⟩ := pre_cp h0 1 (cop E)
  obtain ⟨c4, c5⟩ := pre_cp h1 0 (cop E)
  obtain ⟨c6, _⟩ := pre_cp h1 1 (cop E)
  rw [if_pos rfl] at c1 c6
  rw [if_neg (by omega)] at c3 c4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [rule1, pre_append, pre_append, r4, r5, p1, p2, c1, e01, e0]
    ring
  · rw [rule1, pre_append, pre_append, r6, r5, p3, p2, c3, e11, e1]
    ring
  · rw [rule1, pre_append, pre_append, r1, r2, c4, c5, p4, e00, e0]
    ring
  · rw [rule1, pre_append, pre_append, r3, r2, c6, c5, p6, e10, e1]
    ring
  · rw [rule2, pre_append, pre_append, q1, q2, c4, c5, p1, e0]
    ring
  · rw [rule2, pre_append, pre_append, q3, q2, c6, c5, p3, e1]
    ring
  · rw [rule2, pre_append, pre_append, q4, q5, p1, p2, c1, e01, e0]
    ring
  · rw [rule2, pre_append, pre_append, q6, q5, p3, p2, c3, e11, e1]
    ring

theorem sumS_le {g L : Eqn → ℕ} {k : ℕ} (h : ∀ e, g e ≤ k * L e) (h1 : ∀ e, 1 ≤ L e) : ∀ E : List Eqn,
    sumS g L E ≤ k * (E.length * (E.map L).prod) ∧ 1 ≤ (E.map L).prod
  | [] => ⟨Nat.zero_le _, le_rfl⟩
  | e :: E => by
    obtain ⟨h2, h3⟩ := sumS_le h h1 E
    refine ⟨?_, by rw [List.map_cons, List.prod_cons]; exact Nat.mul_pos (h1 e) h3⟩
    rw [List.map_cons, List.prod_cons, List.length_cons]
    calc g e + L e * sumS g L E ≤ k * L e * (E.map L).prod + L e * (k * (E.length * (E.map L).prod)) :=
          Nat.add_le_add ((h e).trans (Nat.le_mul_of_pos_right _ h3)) (Nat.mul_le_mul_left _ h2)
      _ = k * ((E.length + 1) * (L e * (E.map L).prod)) := by ring

theorem lam_pos (hm : ∀ a, 1 ≤ m a) (e : Eqn) : 1 ≤ lam m e :=
  Nat.mul_pos (Nat.mul_pos (prod_pos_map hm _) (prod_pos_map hm _))
    (Nat.mul_pos (prod_pos_map hm _) (prod_pos_map hm _))

theorem g_bounds (hm : ∀ a, 1 ≤ m a) (e : Eqn) :
    gP m e ≤ 1 * lam m e ∧ gQ m e ≤ 4 * lam m e ∧ gR m e ≤ 4 * lam m e := by
  have hX : 1 ≤ (e.2.1.map m).prod := prod_pos_map hm _
  have hW : 1 ≤ (e.2.2.map m).prod := prod_pos_map hm _
  have hV : rhs m e ≤ 2 * (e.2.2.map m).prod := by
    unfold rhs
    cases e.1 <;> simp only [cond_true, cond_false] <;> omega
  unfold gP gQ gR lam
  generalize (e.2.1.map m).prod = X at *
  generalize (e.2.2.map m).prod = W at *
  generalize rhs m e = V at *
  have hWW : 1 ≤ W * W := Nat.mul_pos hW hW
  have hXX : 1 ≤ X * X := Nat.mul_pos hX hX
  refine ⟨?_, ?_, ?_⟩
  · rw [one_mul]
    exact Nat.le_mul_of_pos_right _ hWW
  · calc V * V ≤ 2 * W * (2 * W) := Nat.mul_le_mul hV hV
      _ = 4 * (1 * (W * W)) := by ring
      _ ≤ 4 * (X * X * (W * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hXX)
  · calc 2 * (X * V) ≤ 2 * (X * (2 * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hV)
      _ = 4 * (X * W * 1) := by ring
      _ ≤ 4 * (X * W * (X * W)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_pos hX hW))
      _ = 4 * (X * X * (W * W)) := by ring

/-- The square of the difference: `2 X V ≤ X X + V V`, with equality for `X = V` alone. -/
theorem square_gap (X V : ℕ) : 2 * (X * V) ≤ X * X + V * V ∧ (2 * (X * V) = X * X + V * V ↔ X = V) := by
  rcases Nat.le_total X V with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : X * X + (X + k) * (X + k) = 2 * (X * (X + k)) + k * k := by ring
    refine ⟨by omega, ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
    · have h3 : k * k = 0 := by omega
      have h4 : k = 0 := by simpa using h3
      omega
    · have h4 : k = 0 := by omega
      subst h4
      ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : (V + k) * (V + k) + V * V = 2 * ((V + k) * V) + k * k := by ring
    refine ⟨by omega, ⟨fun h2 => ?_, fun h2 => ?_⟩⟩
    · have h3 : k * k = 0 := by omega
      have h4 : k = 0 := by simpa using h3
      omega
    · have h4 : k = 0 := by omega
      subst h4
      ring

/-- The difference of the sums is a sum of squares with positive factors. -/
theorem sums_gap (hm : ∀ a, 1 ≤ m a) : ∀ E : List Eqn,
    sumS (gR m) (lam m) E ≤ sumS (gP m) (lam m) E + sumS (gQ m) (lam m) E ∧
    (sumS (gR m) (lam m) E = sumS (gP m) (lam m) E + sumS (gQ m) (lam m) E ↔ SolvesE m E)
  | [] => ⟨le_rfl, ⟨fun _ e he => absurd he List.not_mem_nil, fun _ => rfl⟩⟩
  | e :: E => by
    obtain ⟨h1, h2⟩ := sums_gap hm E
    obtain ⟨h3, h4⟩ := square_gap (e.2.1.map m).prod (rhs m e)
    have hL := lam_pos hm e
    show gR m e + lam m e * sumS (gR m) (lam m) E ≤ (gP m e + lam m e * sumS (gP m) (lam m) E) +
        (gQ m e + lam m e * sumS (gQ m) (lam m) E) ∧
      (gR m e + lam m e * sumS (gR m) (lam m) E = (gP m e + lam m e * sumS (gP m) (lam m) E) +
        (gQ m e + lam m e * sumS (gQ m) (lam m) E) ↔ SolvesE m (e :: E))
    generalize sumS (gR m) (lam m) E = r at *
    generalize sumS (gP m) (lam m) E = p at *
    generalize sumS (gQ m) (lam m) E = q at *
    have h5 : lam m e * r ≤ lam m e * p + lam m e * q := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ h1
    have h6 : gR m e ≤ gP m e + gQ m e := h3
    refine ⟨by omega, ⟨fun h7 => ?_, fun h7 => ?_⟩⟩
    · have h8 : gR m e = gP m e + gQ m e := by omega
      have h9 : lam m e * r = lam m e * (p + q) := by
        rw [Nat.mul_add]
        omega
      have h10 := h2.1 (Nat.eq_of_mul_eq_mul_left hL h9)
      intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact h4.1 h8
      · exact h10 e' he'
    · have h8 : gR m e = gP m e + gQ m e := h4.2 (h7 e List.mem_cons_self)
      have h9 := h2.2 fun e' he' => h7 e' (List.mem_cons_of_mem _ he')
      rw [h8, h9, Nat.mul_add]
      omega

end Prefix

/-! ## The gap -/

section Gap

/-- The exponents of the two rules leave no pair of numbers apart from one and one, if `r < P + Q`. -/
theorem pow_core {S : Type*} [CommSemiring S] [LinearOrder S] [IsStrictOrderedRing S] {P Q r t θ : ℕ}
    (hθ : 1 ≤ θ) (hPQ : P * Q < t) (hP : P ≤ t) (hQ : Q ≤ t) (hr : r + 1 ≤ t) (hD : r + 1 ≤ P + Q) {α β : S}
    (hα : 1 ≤ α) (hβ : 1 ≤ β) (h1 : α ^ (θ * P) * β ^ t ≤ α ^ (θ * t) * β ^ r)
    (h2 : α ^ (θ * t) * β ^ Q ≤ α ^ 0 * β ^ t) : α = 1 ∧ β = 1 := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hP
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hQ
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le hr)
  have pα : ∀ n, 0 < α ^ n := fun n => pow_pos (one_pos.trans_le hα) n
  have pβ : ∀ n, 0 < β ^ n := fun n => pow_pos (one_pos.trans_le hβ) n
  have g1 : β ^ s ≤ α ^ (θ * p) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (pα (θ * P)) (pβ r))
    calc β ^ s * (α ^ (θ * P) * β ^ r) = α ^ (θ * P) * β ^ (r + s) := by
          rw [pow_add]
          ring
      _ = α ^ (θ * P) * β ^ t := by rw [← hs]
      _ ≤ α ^ (θ * t) * β ^ r := h1
      _ = α ^ (θ * P + θ * p) * β ^ r := by rw [← Nat.mul_add, ← hp]
      _ = α ^ (θ * p) * (α ^ (θ * P) * β ^ r) := by
          rw [pow_add]
          ring
  have g2 : α ^ (θ * t) ≤ β ^ q := by
    refine le_of_mul_le_mul_right ?_ (pβ Q)
    calc α ^ (θ * t) * β ^ Q ≤ α ^ 0 * β ^ t := h2
      _ = β ^ (Q + q) := by rw [pow_zero, one_mul, ← hq]
      _ = β ^ q * β ^ Q := by rw [pow_add, mul_comm]
  have g3 : α ^ (θ * t * s) ≤ α ^ (θ * p * q) := by
    calc α ^ (θ * t * s) = (α ^ (θ * t)) ^ s := pow_mul _ _ _
      _ ≤ (β ^ q) ^ s := pow_le_pow_left₀ (pα _).le g2 s
      _ = (β ^ s) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (α ^ (θ * p)) ^ q := pow_le_pow_left₀ (pβ _).le g1 q
      _ = α ^ (θ * p * q) := (pow_mul _ _ _).symm
  have g4 : p * q < t * s := by
    have e1 : (p : ℤ) = t - P := by omega
    have e2 : (q : ℤ) = t - Q := by omega
    have e3 : (s : ℤ) = t - r := by omega
    have e4 : (0 : ℤ) ≤ ((P : ℤ) + Q - r - 1) * t := mul_nonneg (by omega) (by omega)
    have e5 : (P : ℤ) * Q < t := by exact_mod_cast hPQ
    have e6 : (p : ℤ) * q < t * s := by
      rw [e1, e2, e3]
      nlinarith
    exact_mod_cast e6
  have hα1 : α = 1 := by
    by_contra hne
    have h3 := (pow_le_pow_iff_right₀ (lt_of_le_of_ne hα (Ne.symm hne))).1 g3
    rw [mul_assoc, mul_assoc] at h3
    exact absurd h3 (not_le.2 (Nat.mul_lt_mul_of_pos_left g4 hθ))
  refine ⟨hα1, ?_⟩
  by_contra hne
  rw [hα1, one_pow] at g1
  exact absurd (one_lt_pow₀ (lt_of_le_of_ne hβ (Ne.symm hne)) (by omega : s ≠ 0)) (not_lt.2 g1)

variable {m : ℕ → ℕ} {E : List Eqn}

/-- Let the positive numbers `m` with `m 0 = m 1 = 1` not solve the equations. Then two numbers
`α, β ≥ 1` that satisfy both inequalities between the powers of the rules are equal to one. -/
theorem gap {S : Type*} [CommSemiring S] [LinearOrder S] [IsStrictOrderedRing S] (hm : ∀ a, 1 ≤ m a)
    (h0 : m 0 = 1) (h1 : m 1 = 1) (hE : Pure E) (hne : E ≠ []) (hs : ¬ SolvesE m E) {α β : S}
    (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (r1 : α ^ pre m 0 (rule1 E).2 * β ^ pre m 1 (rule1 E).2 ≤
      α ^ pre m 0 (rule1 E).1 * β ^ pre m 1 (rule1 E).1)
    (r2 : α ^ pre m 0 (rule2 E).2 * β ^ pre m 1 (rule2 E).2 ≤
      α ^ pre m 0 (rule2 E).1 * β ^ pre m 1 (rule2 E).1) : α = 1 ∧ β = 1 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := rule_pre hE h0 h1
  obtain ⟨p1, p2⟩ := sumS_le (fun e => (g_bounds hm e).1) (lam_pos hm) E
  obtain ⟨q1, _⟩ := sumS_le (fun e => (g_bounds hm e).2.1) (lam_pos hm) E
  obtain ⟨b1, _⟩ := sumS_le (fun e => (g_bounds hm e).2.2) (lam_pos hm) E
  obtain ⟨d1, d2⟩ := sums_gap hm E
  have hD : sumS (gR m) (lam m) E + 1 ≤ sumS (gP m) (lam m) E + sumS (gQ m) (lam m) E :=
    Nat.succ_le_of_lt (lt_of_le_of_ne d1 fun h => hs (d2.1 h))
  rw [a1, a2, a3, a4] at r1
  rw [a5, a6, a7, a8] at r2
  have hJ : 1 ≤ E.length := List.length_pos_iff.2 hne
  change sumS (gP m) (lam m) E ≤ 1 * (E.length * tot m E) at p1
  change sumS (gQ m) (lam m) E ≤ 4 * (E.length * tot m E) at q1
  change sumS (gR m) (lam m) E ≤ 4 * (E.length * tot m E) at b1
  change 1 ≤ tot m E at p2
  have hC : cop E = 4 * (E.length * E.length) + 1 := rfl
  generalize sumS (gP m) (lam m) E = P at *
  generalize sumS (gQ m) (lam m) E = Q at *
  generalize sumS (gR m) (lam m) E = R at *
  generalize tot m E = L at *
  generalize cop E = C at *
  generalize E.length = J at *
  have hLL : 1 ≤ L * L := Nat.mul_pos p2 p2
  have hJL : 1 ≤ J * L := Nat.mul_pos hJ p2
  have n2 : J * L ≤ J * L * (J * L) := Nat.le_mul_of_pos_right _ hJL
  have n3 : L * L * C = 4 * (J * L * (J * L)) + L * L := by
    rw [hC]
    ring
  have n1 : P * Q < L * L * C := by
    calc P * Q ≤ 1 * (J * L) * (4 * (J * L)) := Nat.mul_le_mul p1 q1
      _ = 4 * (J * L * (J * L)) := by ring
      _ < L * L * C := by omega
  exact pow_core hLL n1 (by omega) (by omega) (by omega) hD hα hβ r1 r2

/-- The same for two natural numbers with the sums of prefix products as coefficients. -/
theorem gap_add (hm : ∀ a, 1 ≤ m a) (h0 : m 0 = 1) (h1 : m 1 = 1) (hE : Pure E) (hne : E ≠ [])
    (hs : ¬ SolvesE m E) {x y : ℕ}
    (r1 : x * pre m 0 (rule1 E).2 + y * pre m 1 (rule1 E).2 ≤ x * pre m 0 (rule1 E).1 + y * pre m 1 (rule1 E).1)
    (r2 : x * pre m 0 (rule2 E).2 + y * pre m 1 (rule2 E).2 ≤ x * pre m 0 (rule2 E).1 + y * pre m 1 (rule2 E).1) :
    x = 0 ∧ y = 0 := by
  have key : ∀ {a b c d : ℕ}, x * a + y * b ≤ x * c + y * d →
      (2 ^ x) ^ a * (2 ^ y) ^ b ≤ (2 ^ x) ^ c * (2 ^ y) ^ d := fun h => by
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by omega) h
  have h2 : ∀ {n : ℕ}, 2 ^ n = 1 → n = 0 := fun {n} h => by
    have := Nat.lt_two_pow_self (n := n)
    omega
  obtain ⟨g1, g2⟩ := gap hm h0 h1 hE hne hs (Nat.one_le_two_pow (n := x)) (Nat.one_le_two_pow (n := y))
    (key r1) (key r2)
  exact ⟨h2 g1, h2 g2⟩

end Gap

/-! ## The unknown letters -/

section Unknown

variable {m : ℕ → ℕ} {E : List Eqn}

/-- The word of the letters that are at least two. -/
def unk (w : List ℕ) : List ℕ := w.filter fun a => decide (2 ≤ a)

theorem unk_append (u v : List ℕ) : unk (u ++ v) = unk u ++ unk v := List.filter_append _ _

theorem unk_two (a : ℕ) (w : List ℕ) : unk ((a + 2) :: w) = (a + 2) :: unk w :=
  List.filter_cons_of_pos (decide_eq_true (Nat.le_add_left 2 a))

theorem unk_pure {w : List ℕ} (h : ∀ x ∈ w, 2 ≤ x) : unk w = w :=
  List.filter_eq_self.2 fun a ha => decide_eq_true (h a ha)

theorem unk_cp {a : ℕ} (ha : a < 2) (n : ℕ) : unk (cp a n) = [] :=
  List.filter_eq_nil_iff.2 fun b hb => by
    rw [cp_eq] at hb
    rw [List.eq_of_mem_replicate hb, decide_eq_true_eq]
    omega

theorem unk_flat {p q : Eqn → List ℕ} : ∀ {E : List Eqn}, (∀ e ∈ E, unk (p e) = q e) →
    unk (E.flatMap p) = E.flatMap q
  | [], _ => rfl
  | e :: E, h => by
    rw [List.flatMap_cons, List.flatMap_cons, unk_append, h e List.mem_cons_self,
      unk_flat fun e' he' => h e' (List.mem_cons_of_mem _ he')]

theorem unk_path {A : List ℕ} (hA : unk A = []) {e : Eqn} (h : ∀ x ∈ e.2.1 ++ e.2.2, 2 ≤ x ∧ x ≠ 4) :
    unk (pathP A e) = pathP [] e ∧ unk (pathQ A e) = pathQ [] e ∧ unk (pathR A e) = pathR [] e := by
  have hu : unk e.2.1 = e.2.1 := unk_pure fun x hx => (h x (List.mem_append_left _ hx)).1
  have hw : unk e.2.2 = e.2.2 := unk_pure fun x hx => (h x (List.mem_append_right _ hx)).1
  have hi : unk (ins A e) = ins [] e := by
    unfold ins
    cases e.1
    · rfl
    · exact hA
  refine ⟨?_, ?_, ?_⟩
  · simp only [pathP, unk_append, hA, hu, hw]
  · simp only [pathQ, unk_append, hA, hu, hw, hi]
  · simp only [pathR, unk_append, hA, hu, hw, hi]

theorem unk_half {A : List ℕ} (hA : unk A = []) (hE : Pure E) :
    unk (half pathP A E) = half pathP [] E ∧ unk (half pathQ A E) = half pathQ [] E ∧
      unk (half pathR A E) = half pathR [] E := by
  have h1 := fun e (he : e ∈ E) => unk_path hA (hE e he)
  have h2 : unk (E.flatMap (pathP [])) = E.flatMap (pathP []) :=
    unk_flat fun e he => (unk_path (A := []) rfl (hE e he)).1
  refine ⟨?_, ?_, ?_⟩
  · rw [half, unk_append, h2, unk_flat fun e he => (h1 e he).1]
    rfl
  · rw [half, unk_append, h2, unk_flat fun e he => (h1 e he).2.1]
    rfl
  · rw [half, unk_append, h2, unk_flat fun e he => (h1 e he).2.2]
    rfl

/-- Both sides of each rule have the same word of unknown letters. -/
theorem unk_rules (hE : Pure E) :
    (unk (rule1 E).1 = half pathR [] E ++ half pathP [] E ∧ unk (rule1 E).2 = half pathR [] E ++ half pathP [] E) ∧
    (unk (rule2 E).1 = half pathQ [] E ++ half pathP [] E ∧
      unk (rule2 E).2 = half pathQ [] E ++ half pathP [] E) := by
  obtain ⟨p0, q0, r0⟩ := unk_half (E := E) (A := []) rfl hE
  obtain ⟨p1, _, _⟩ := unk_half (E := E) (A := [0]) rfl hE
  obtain ⟨_, q2, r2⟩ := unk_half (E := E) (A := [1]) rfl hE
  have c0 := unk_cp (a := 0) (by omega) (cop E)
  have c1 := unk_cp (a := 1) (by omega) (cop E)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [rule1, unk_append, unk_append, r2, p0, c0, List.append_nil]
  · rw [rule1, unk_append, unk_append, r0, p1, c1, List.nil_append]
  · rw [rule2, unk_append, unk_append, q0, p0, c1, List.nil_append]
  · rw [rule2, unk_append, unk_append, q2, p0, c0, List.append_nil]

/-- The product of a word splits into the powers of the two letters and the unknown letters. -/
theorem prod_split (m : ℕ → ℕ) (w : List ℕ) : (w.map m).prod =
    m 0 ^ pre (fun _ => 1) 0 w * m 1 ^ pre (fun _ => 1) 1 w * ((unk w).map m).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ih, pre_cons, pre_cons, one_mul, one_mul]
    match a with
    | 0 =>
      rw [if_pos rfl, if_neg (by omega), show unk (0 :: w) = unk w from rfl, pow_succ, add_zero]
      ring
    | 1 =>
      rw [if_pos rfl, if_neg (by omega), show unk (1 :: w) = unk w from rfl, pow_succ, add_zero]
      ring
    | a + 2 =>
      rw [if_neg (by omega), if_neg (by omega), unk_two, List.map_cons, List.prod_cons, add_zero, add_zero]
      ring

/-- The constant of a word splits into the constants of the two letters and the unknown letters. -/
theorem const_split {m : ℕ → ℕ} (h0 : m 0 = 1) (h1 : m 1 = 1) (c : ℕ → ℕ) (w : List ℕ) :
    linVal m c w 0 = c 0 * pre m 0 w + c 1 * pre m 1 w + linVal m c (unk w) 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show m a * linVal m c w 0 + c a = _
    rw [ih, pre_cons, pre_cons]
    match a with
    | 0 =>
      rw [if_pos rfl, if_neg (by omega), show unk (0 :: w) = unk w from rfl, h0]
      ring
    | 1 =>
      rw [if_pos rfl, if_neg (by omega), show unk (1 :: w) = unk w from rfl, h1]
      ring
    | a + 2 =>
      rw [if_neg (by omega), if_neg (by omega), unk_two]
      show _ = c 0 * (m (a + 2) * pre m 0 w + 0) + c 1 * (m (a + 2) * pre m 1 w + 0) +
        (m (a + 2) * linVal m c (unk w) 0 + c (a + 2))
      ring

/-- Products that do not grow from the left to the right side give the number one for both inserted
letters. -/
theorem ones_of_prod (hm : ∀ a, 1 ≤ m a) (hE : Pure E) (hplus : ∃ e ∈ E, e.1 = true)
    (r1 : ((rule1 E).2.map m).prod ≤ ((rule1 E).1.map m).prod)
    (r2 : ((rule2 E).2.map m).prod ≤ ((rule2 E).1.map m).prod) : m 0 = 1 ∧ m 1 = 1 := by
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := unk_rules hE
  have hs : ¬ SolvesE (fun _ => 1) E := fun h => by
    obtain ⟨e, he, h1⟩ := hplus
    have h2 := h e he
    rw [h1, List.map_const', List.map_const', List.prod_replicate, List.prod_replicate, one_pow, one_pow] at h2
    exact absurd h2 (by decide)
  have hne : E ≠ [] := by
    rintro rfl
    obtain ⟨e, he, _⟩ := hplus
    exact List.not_mem_nil he
  have cancel : ∀ {l r : List ℕ}, unk l = unk r → (r.map m).prod ≤ (l.map m).prod →
      m 0 ^ pre (fun _ => 1) 0 r * m 1 ^ pre (fun _ => 1) 1 r ≤
        m 0 ^ pre (fun _ => 1) 0 l * m 1 ^ pre (fun _ => 1) 1 l := fun {l r} h hle => by
    rw [prod_split m r, prod_split m l, h] at hle
    exact Nat.le_of_mul_le_mul_right hle (prod_pos_map hm (unk r))
  exact gap (m := fun _ => 1) (fun _ => le_rfl) rfl rfl hE hne hs (hm 0) (hm 1)
    (cancel (u1.trans u2.symm) r1) (cancel (u3.trans u4.symm) r2)

/-- A rule that does not raise the value raises neither the product nor the constant. -/
theorem slope_const_weak {m c : ℕ → ℕ} {l r : List ℕ} (h : ∀ x, linVal m c r x ≤ linVal m c l x) :
    (r.map m).prod ≤ (l.map m).prod ∧ linVal m c r 0 ≤ linVal m c l 0 := by
  refine ⟨?_, h 0⟩
  by_contra h1
  have h2 := h (linVal m c l 0 + 1)
  rw [linVal_eq m c r, linVal_eq m c l (linVal m c l 0 + 1)] at h2
  have h3 := Nat.mul_le_mul_right (linVal m c l 0 + 1) (Nat.succ_le_of_lt (not_le.1 h1))
  rw [Nat.succ_mul] at h3
  omega

/-- Linear functions with positive leading coefficients raise the value for no rule, and they lower it for
one rule and one argument. -/
def LinRemoves (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ m c : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ (∀ ρ ∈ rs, ∀ x, linVal m c ρ.2 x ≤ linVal m c ρ.1 x) ∧
    ∃ ρ ∈ rs, ∃ x, linVal m c ρ.2 x < linVal m c ρ.1 x

theorem linRemoves_of_lin {rs : List (List ℕ × List ℕ)} (hne : rs ≠ []) (h : LinOriented rs) :
    LinRemoves rs := by
  obtain ⟨m, c, hm, h⟩ := h
  obtain ⟨ρ, hρ⟩ := List.exists_mem_of_ne_nil rs hne
  exact ⟨m, c, hm, fun σ hσ x => (h σ hσ x).le, ρ, hρ, 0, h ρ hρ 0⟩

/-- Linear functions that orient both rules, or that remove one of them, give a solution of the
equations. -/
theorem solves_of_lin (hE : Pure E) (hplus : ∃ e ∈ E, e.1 = true) (h : LinRemoves [rule1 E, rule2 E]) :
    ∃ m : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ SolvesE m E := by
  obtain ⟨m, c, hm, h, σ, hσ, x, hx⟩ := h
  have s1 := slope_const_weak (h (rule1 E) List.mem_cons_self)
  have s2 := slope_const_weak (h (rule2 E) (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨h0, h1⟩ := ones_of_prod hm hE hplus s1.1 s2.1
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := unk_rules hE
  refine ⟨m, hm, ?_⟩
  by_contra hs
  have hne : E ≠ [] := by
    rintro rfl
    obtain ⟨e, he, _⟩ := hplus
    exact List.not_mem_nil he
  have t1 := s1.2
  have t2 := s2.2
  rw [const_split h0 h1 c, const_split h0 h1 c (rule1 E).1, u1, u2] at t1
  rw [const_split h0 h1 c, const_split h0 h1 c (rule2 E).1, u3, u4] at t2
  obtain ⟨g1, g2⟩ := gap_add hm h0 h1 hE hne hs (Nat.le_of_add_le_add_right t1) (Nat.le_of_add_le_add_right t2)
  -- the two letters add nothing, so both rules keep the value
  have key : ∀ {l r : List ℕ}, unk l = unk r → linVal m c r x = linVal m c l x := fun {l r} hu => by
    have k : ∀ w : List ℕ, (w.map m).prod = ((unk w).map m).prod := fun w => by
      rw [prod_split m w, h0, h1, one_pow, one_pow, one_mul, one_mul]
    rw [linVal_eq m c r, linVal_eq m c l, k r, k l, hu, const_split h0 h1 c r, const_split h0 h1 c l, hu, g1, g2]
    simp only [zero_mul]
  rcases List.mem_cons.1 hσ with rfl | hσ
  · exact absurd (key (u1.trans u2.symm)) hx.ne
  · rw [List.mem_singleton.1 hσ] at hx
    exact absurd (key (u3.trans u4.symm)) hx.ne

end Unknown

/-! ## A solution gives linear functions -/

section Model

variable {m : ℕ → ℕ} {E : List Eqn}

theorem sums_pos (hm : ∀ a, 1 ≤ m a) (hne : E ≠ []) :
    1 ≤ sumS (gP m) (lam m) E ∧ 1 ≤ sumS (gQ m) (lam m) E := by
  obtain ⟨e, E, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hX : 1 ≤ (e.2.1.map m).prod := prod_pos_map hm _
  have hV : 1 ≤ rhs m e := (prod_pos_map hm e.2.2).trans_le (Nat.le_add_left _ _)
  exact ⟨(Nat.mul_pos hX hX).trans_le (Nat.le_add_right _ _), (Nat.mul_pos hV hV).trans_le (Nat.le_add_right _ _)⟩

/-- A solution of the equations with the number one for the two inserted letters. -/
theorem solves_norm (hE : Pure E) (hm : ∀ a, 1 ≤ m a) (hs : SolvesE m E) :
    ∃ μ : ℕ → ℕ, (∀ a, 1 ≤ μ a) ∧ μ 0 = 1 ∧ μ 1 = 1 ∧ SolvesE μ E := by
  refine ⟨fun a => if a < 2 then 1 else m a, fun a => ?_, rfl, rfl, fun e he => ?_⟩
  · show 1 ≤ if a < 2 then 1 else m a
    split_ifs
    · exact le_rfl
    · exact hm a
  have h : ∀ w : List ℕ, (∀ x ∈ w, 2 ≤ x) → w.map (fun a => if a < 2 then 1 else m a) = w.map m := fun w hw =>
    List.map_congr_left fun x hx => if_neg (not_lt.2 (hw x hx))
  rw [h _ fun x hx => (hE e he x (List.mem_append_left _ hx)).1,
    h _ fun x hx => (hE e he x (List.mem_append_right _ hx)).1]
  exact hs e he

/-- A solution of the equations gives numbers for the two inserted letters that satisfy both strict
inequalities. -/
theorem weights_of_solves (hm : ∀ a, 1 ≤ m a) (h0 : m 0 = 1) (h1 : m 1 = 1) (hE : Pure E) (hne : E ≠ [])
    (hs : SolvesE m E) : ∃ x y : ℕ, 1 ≤ x ∧
    x * pre m 0 (rule1 E).2 + y * pre m 1 (rule1 E).2 < x * pre m 0 (rule1 E).1 + y * pre m 1 (rule1 E).1 ∧
    x * pre m 0 (rule2 E).2 + y * pre m 1 (rule2 E).2 < x * pre m 0 (rule2 E).1 + y * pre m 1 (rule2 E).1 := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩, a7, a8⟩ := rule_pre hE h0 h1
  obtain ⟨p1, p2⟩ := sumS_le (fun e => (g_bounds hm e).1) (lam_pos hm) E
  obtain ⟨q1, _⟩ := sumS_le (fun e => (g_bounds hm e).2.1) (lam_pos hm) E
  have hR := (sums_gap hm E).2.2 hs
  obtain ⟨hP, hQ⟩ := sums_pos hm hne
  have hJ : 1 ≤ E.length := List.length_pos_iff.2 hne
  rw [hR] at a2
  rw [a1, a2, a3, a4, a5, a6, a7, a8]
  change sumS (gP m) (lam m) E ≤ 1 * (E.length * tot m E) at p1
  change sumS (gQ m) (lam m) E ≤ 4 * (E.length * tot m E) at q1
  change 1 ≤ tot m E at p2
  have hC : cop E = 4 * (E.length * E.length) + 1 := rfl
  generalize sumS (gP m) (lam m) E = P at *
  generalize sumS (gQ m) (lam m) E = Q at *
  generalize tot m E = L at *
  generalize cop E = C at *
  generalize E.length = J at *
  obtain ⟨s, hsum⟩ : ∃ s, L * L * C = P + Q + s := by
    refine Nat.exists_eq_add_of_le ?_
    have k1 : 5 * J ≤ 4 * (J * J) + 1 := by nlinarith
    calc P + Q ≤ 1 * (J * L) + 4 * (J * L) := Nat.add_le_add p1 q1
      _ = 5 * J * L := by ring
      _ ≤ (4 * (J * J) + 1) * L := Nat.mul_le_mul_right _ k1
      _ ≤ (4 * (J * J) + 1) * L * L := Nat.le_mul_of_pos_right _ p2
      _ = L * L * C := by rw [hC]; ring
  have hPQ : 1 ≤ L * L * (P * Q) := Nat.mul_pos (Nat.mul_pos p2 p2) (Nat.mul_pos hP hQ)
  rw [hsum]
  generalize L * L = θ at *
  refine ⟨2 * s + P, θ * (2 * s + P + 2 * Q), by omega, ?_, ?_⟩
  · have e1 : (2 * s + P) * (θ * (P + Q + s)) + θ * (2 * s + P + 2 * Q) * (P + Q) =
        (2 * s + P) * (θ * P) + θ * (2 * s + P + 2 * Q) * (P + Q + s) + θ * (P * Q) := by ring
    omega
  · have e1 : (2 * s + P) * 0 + θ * (2 * s + P + 2 * Q) * (P + Q + s) =
        (2 * s + P) * (θ * (P + Q + s)) + θ * (2 * s + P + 2 * Q) * Q + θ * (P * Q) := by ring
    omega

/-- A solution of the equations gives linear functions that orient both rules. -/
theorem lin_of_solves (hE : Pure E) (hne : E ≠ []) (hm : ∀ a, 1 ≤ m a) (hs : SolvesE m E) :
    LinOriented [rule1 E, rule2 E] := by
  obtain ⟨μ, hμ, h0, h1, hs'⟩ := solves_norm hE hm hs
  obtain ⟨x, y, _, w1, w2⟩ := weights_of_solves hμ h0 h1 hE hne hs'
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := unk_rules hE
  let c : ℕ → ℕ := fun a => if a = 0 then x else if a = 1 then y else 0
  have c0 : c 0 = x := rfl
  have c1 : c 1 = y := rfl
  have value : ∀ {l r : List ℕ}, unk l = unk r → x * pre μ 0 r + y * pre μ 1 r < x * pre μ 0 l + y * pre μ 1 l →
      ∀ z, linVal μ c r z < linVal μ c l z := fun {l r} hu hlt z => by
    have k : ∀ w : List ℕ, (w.map μ).prod = ((unk w).map μ).prod := fun w => by
      rw [prod_split μ w, h0, h1, one_pow, one_pow, one_mul, one_mul]
    rw [linVal_eq μ c r, linVal_eq μ c l, k r, k l, hu, const_split h0 h1 c r, const_split h0 h1 c l, hu, c0, c1]
    omega
  refine ⟨μ, c, hμ, fun ρ hρ => ?_⟩
  rcases List.mem_cons.1 hρ with rfl | hρ
  · exact value (u1.trans u2.symm) w1
  · rw [List.mem_singleton.1 hρ]
    exact value (u3.trans u4.symm) w2

end Model

/-! ## Termination -/

section Terminates

/-- The word of the letters of the equations: at least two and different from the free letter `4`. -/
def core (w : List ℕ) : List ℕ := w.filter fun a => decide (2 ≤ a ∧ a ≠ 4)

theorem core_append (u v : List ℕ) : core (u ++ v) = core u ++ core v := List.filter_append _ _

theorem core_other {a : ℕ} (h : 2 ≤ a ∧ a ≠ 4) (w : List ℕ) : core (a :: w) = a :: core w :=
  List.filter_cons_of_pos (decide_eq_true h)

theorem letter_cases (a : ℕ) : a = 0 ∨ a = 1 ∨ a = 4 ∨ (2 ≤ a ∧ a ≠ 4) := by omega

theorem core_eq_unk {w : List ℕ} (h : ∀ x ∈ w, x ≠ 4) : core w = unk w :=
  List.filter_congr fun x hx => by
    have := h x hx
    simp only [decide_eq_decide]
    tauto

/-- The weight of a word behind the letters `o` of the equations, with the last letter of `o` first. A letter
`0` counts if the letter of `o` that is `2 N` places before is `z`, and a letter `1` counts if the letter of
`o` that is `N` places before is `s`. The free letter `4` has no weight. -/
def potT (N k z s : ℕ) : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | o, a :: w =>
    if a = 0 then (if o[2 * N - 1]? = some z then k ^ o.length else 0) + potT N k z s o w
    else if a = 1 then (if o[N - 1]? = some s then k ^ o.length else 0) + potT N k z s o w
    else if a = 4 then potT N k z s o w
    else potT N k z s (a :: o) w

variable {N k z s : ℕ}

theorem potT_other {a : ℕ} (h : 2 ≤ a ∧ a ≠ 4) (o w : List ℕ) :
    potT N k z s o (a :: w) = potT N k z s (a :: o) w := by
  rw [potT, if_neg (by omega), if_neg (by omega), if_neg h.2]

theorem potT_append (u : List ℕ) : ∀ o v : List ℕ,
    potT N k z s o (u ++ v) = potT N k z s o u + potT N k z s ((core u).reverse ++ o) v := by
  induction u with
  | nil => exact fun o v => (Nat.zero_add _).symm
  | cons a u ih =>
    intro o v
    rcases letter_cases a with rfl | rfl | rfl | h
    · show (if o[2 * N - 1]? = some z then k ^ o.length else 0) + potT N k z s o (u ++ v) =
        (if o[2 * N - 1]? = some z then k ^ o.length else 0) + potT N k z s o u +
          potT N k z s ((core u).reverse ++ o) v
      rw [ih, Nat.add_assoc]
    · show (if o[N - 1]? = some s then k ^ o.length else 0) + potT N k z s o (u ++ v) =
        (if o[N - 1]? = some s then k ^ o.length else 0) + potT N k z s o u +
          potT N k z s ((core u).reverse ++ o) v
      rw [ih, Nat.add_assoc]
    · exact ih o v
    · rw [core_other h, List.reverse_cons, List.append_assoc, List.cons_append, potT_other h, potT_other h]
      exact ih (a :: o) v

theorem potT_le (hk : 1 ≤ k) (w : List ℕ) : ∀ o : List ℕ, potT N k z s o w ≤
    (pre (fun _ => 1) 0 w + pre (fun _ => 1) 1 w) * k ^ (o.length + (core w).length) := by
  induction w with
  | nil => exact fun o => Nat.zero_le _
  | cons a w ih =>
    intro o
    have h1 : k ^ o.length ≤ k ^ (o.length + (core w).length) := Nat.pow_le_pow_right hk (Nat.le_add_right _ _)
    rw [pre_cons, pre_cons, one_mul, one_mul]
    rcases letter_cases a with rfl | rfl | rfl | h
    · have h2 : (if o[2 * N - 1]? = some z then k ^ o.length else 0) ≤ k ^ (o.length + (core w).length) := by
        split_ifs
        · exact h1
        · exact Nat.zero_le _
      rw [if_pos rfl, if_neg (by omega), add_zero, Nat.add_right_comm, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add h2 (ih o)
    · have h2 : (if o[N - 1]? = some s then k ^ o.length else 0) ≤ k ^ (o.length + (core w).length) := by
        split_ifs
        · exact h1
        · exact Nat.zero_le _
      rw [if_pos rfl, if_neg (by omega), add_zero, ← Nat.add_assoc, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add h2 (ih o)
    · rw [if_neg (by omega), if_neg (by omega), add_zero, add_zero]
      exact ih o
    · rw [if_neg (by omega), if_neg (by omega), add_zero, add_zero, core_other h, List.length_cons,
        show o.length + ((core w).length + 1) = (a :: o).length + (core w).length by
          rw [List.length_cons]; omega, potT_other h]
      exact ih (a :: o)

theorem potT_pure (hk : 1 ≤ k) {w : List ℕ} (h : ∀ x ∈ w, 2 ≤ x) (o : List ℕ) : potT N k z s o w = 0 := by
  have h1 := potT_le (N := N) (z := z) (s := s) hk w o
  rw [pre_pure (by omega) h, pre_pure (by omega) h, Nat.zero_add, zero_mul] at h1
  exact Nat.le_zero.1 h1

theorem potT_cp (o : List ℕ) (n : ℕ) :
    potT N k z s o (cp 0 n) = n * (if o[2 * N - 1]? = some z then k ^ o.length else 0) ∧
    potT N k z s o (cp 1 n) = n * (if o[N - 1]? = some s then k ^ o.length else 0) := by
  rw [cp_eq, cp_eq]
  induction n with
  | zero => exact ⟨(zero_mul _).symm, (zero_mul _).symm⟩
  | succ n ih =>
    rw [List.replicate_succ, List.replicate_succ, Nat.succ_mul n, Nat.succ_mul n, ← ih.1, ← ih.2]
    exact ⟨Nat.add_comm _ _, Nat.add_comm _ _⟩

theorem first_letter (u t o : List ℕ) (a : ℕ) :
    (u.reverse ++ ((a :: t).reverse ++ o))[u.length + t.length]? = some a := by
  rw [List.getElem?_append_right (by rw [List.length_reverse]; omega), List.length_reverse,
    Nat.add_sub_cancel_left, List.reverse_cons, List.append_assoc,
    List.getElem?_append_right (by rw [List.length_reverse]), List.length_reverse, Nat.sub_self]
  rfl

variable {E : List Eqn}

theorem path_length (e : Eqn) : (pathQ [] e).length = (pathP [] e).length ∧
    (pathR [] e).length = (pathP [] e).length := by
  have h : ins [] e = [] := by
    unfold ins
    cases e.1 <;> rfl
  constructor
  · simp only [pathQ, pathP, h, List.length_append, List.length_nil]
    omega
  · simp only [pathR, pathP, h, List.length_append, List.length_nil]
    omega

theorem flat_length {p q : Eqn → List ℕ} (h : ∀ e, (p e).length = (q e).length) : ∀ E : List Eqn,
    (E.flatMap p).length = (E.flatMap q).length
  | [] => rfl
  | e :: E => by
    rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append, h, flat_length h E]

/-- The words without inserted letters consist of letters of the equations. -/
theorem plain_letters (hE : Pure E) {x : ℕ}
    (hx : x ∈ half pathP [] E ∨ x ∈ half pathQ [] E ∨ x ∈ half pathR [] E) : 2 ≤ x ∧ x ≠ 4 := by
  have h : ∀ e ∈ E, ins [] e = [] := fun e _ => by
    unfold ins
    cases e.1 <;> rfl
  have hP : x ∈ E.flatMap (pathP []) → 2 ≤ x ∧ x ≠ 4 := fun hx => by
    obtain ⟨e, he, h1⟩ := List.mem_flatMap.1 hx
    refine hE e he x ?_
    simp only [pathP, List.nil_append, List.mem_append] at h1 ⊢
    tauto
  rcases hx with hx | hx | hx <;> rcases List.mem_append.1 hx with hx | hx
  · exact hP hx
  · exact hP hx
  · obtain ⟨e, he, h1⟩ := List.mem_flatMap.1 hx
    refine hE e he x ?_
    simp only [pathQ, h e he, List.nil_append, List.mem_append] at h1 ⊢
    tauto
  · exact hP hx
  · obtain ⟨e, he, h1⟩ := List.mem_flatMap.1 hx
    refine hE e he x ?_
    simp only [pathR, h e he, List.nil_append, List.mem_append] at h1 ⊢
    tauto
  · exact hP hx

/-- The free letter `4` occurs in neither rule. -/
theorem rule_letters (hE : Pure E) {x : ℕ}
    (hx : (x ∈ (rule1 E).1 ∨ x ∈ (rule1 E).2) ∨ x ∈ (rule2 E).1 ∨ x ∈ (rule2 E).2) : x ≠ 4 := by
  rintro rfl
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := unk_rules hE
  have h : ∀ {w : List ℕ}, 4 ∈ w → 4 ∈ unk w := fun h => List.mem_filter.2 ⟨h, rfl⟩
  have no : ¬ (4 ∈ half pathP [] E ∨ 4 ∈ half pathQ [] E ∨ 4 ∈ half pathR [] E) := fun h4 =>
    (plain_letters hE h4).2 rfl
  rcases hx with (hx | hx) | hx | hx
  · rcases List.mem_append.1 (u1 ▸ h hx) with h1 | h1 <;> tauto
  · rcases List.mem_append.1 (u2 ▸ h hx) with h1 | h1 <;> tauto
  · rcases List.mem_append.1 (u3 ▸ h hx) with h1 | h1 <;> tauto
  · rcases List.mem_append.1 (u4 ▸ h hx) with h1 | h1 <;> tauto

theorem prod_lam_one (E : List Eqn) : (E.map (lam fun _ => 1)).prod = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
  unfold lam
  rw [List.map_const', List.map_const', List.prod_replicate, List.prod_replicate, one_pow, one_pow]
  rfl

/-- The number of inserted letters in the words of the equations. -/
theorem count_flat (hE : Pure E) :
    pre (fun _ => 1) 0 (E.flatMap (pathP [0])) + pre (fun _ => 1) 1 (E.flatMap (pathP [0])) ≤ 4 * E.length ∧
    pre (fun _ => 1) 0 (E.flatMap (pathQ [1])) + pre (fun _ => 1) 1 (E.flatMap (pathQ [1])) ≤ 4 * E.length := by
  have h1 := fun (l : ℕ) (hl : l < 2) e (he : e ∈ E) => pre_letters (m := fun _ => 1) hE hl he
  have z : (0 : ℕ) < 2 := by omega
  have o : (1 : ℕ) < 2 := by omega
  have hP := fun (l : ℕ) (hl : l < 2) => (pre_flat (m := fun _ => 1) (l := l) (E := E) fun e he =>
    (path_facts (A := [0]) (by rfl) (h1 l hl e he).1 (h1 l hl e he).2).1).1
  have hQ := fun (l : ℕ) (hl : l < 2) => (pre_flat (m := fun _ => 1) (l := l) (E := E) fun e he =>
    (path_facts (A := [1]) (by rfl) (h1 l hl e he).1 (h1 l hl e he).2).2.1).1
  have hm : ∀ a : ℕ, 1 ≤ (fun _ : ℕ => 1) a := fun _ => le_rfl
  have h2 := (sumS_le (fun e => (g_bounds hm e).1) (lam_pos hm) E).1
  have h3 := (sumS_le (fun e => (g_bounds hm e).2.1) (lam_pos hm) E).1
  rw [prod_lam_one] at h2 h3
  rw [hP 0 z, hP 1 o, hQ 0 z, hQ 1 o]
  have e1 : pre (fun _ => 1) 0 [0] = 1 := rfl
  have e2 : pre (fun _ => 1) 1 [0] = 0 := rfl
  have e3 : pre (fun _ => 1) 0 [1] = 0 := rfl
  have e4 : pre (fun _ => 1) 1 [1] = 1 := rfl
  rw [e1, e2, e3, e4]
  omega

/-- The weight of the word around each rule goes down, if the words of the first rule and the words of the
second rule start with different letters of the equations. -/
theorem weight_drop (hE : Pure E) {t t' : List ℕ} (hz : half pathR [] E = z :: t)
    (hs : half pathQ [] E = s :: t') (hzs : z ≠ s) : ∃ N k, ∀ ρ ∈ [rule1 E, rule2 E], ∀ x y,
      potT N k z s [] (x ++ (ρ.2 ++ y)) < potT N k z s [] (x ++ (ρ.1 ++ y)) := by
  let M := (E.flatMap (pathP [])).length
  let k := 4 * E.length + 1
  have hk : 1 ≤ k := Nat.le_add_left _ _
  have lP : (half pathP [] E).length = M + M := List.length_append
  have lR : t.length + 1 = M + M := by
    have h1 := congrArg List.length hz
    rw [half, List.length_append, flat_length (fun e => (path_length e).2), List.length_cons] at h1
    exact h1.symm
  have lQ : t'.length + 1 = M + M := by
    have h1 := congrArg List.length hs
    rw [half, List.length_append, flat_length (fun e => (path_length e).1), List.length_cons] at h1
    exact h1.symm
  have hM : 1 ≤ M := by omega
  have hC : 1 ≤ cop E := Nat.le_add_left _ _
  have pP : ∀ x ∈ half pathP [] E, 2 ≤ x := fun x hx => (plain_letters hE (Or.inl hx)).1
  have pQ : ∀ x ∈ half pathQ [] E, 2 ≤ x := fun x hx => (plain_letters hE (Or.inr (Or.inl hx))).1
  have pR : ∀ x ∈ half pathR [] E, 2 ≤ x := fun x hx => (plain_letters hE (Or.inr (Or.inr hx))).1
  have hT : ∀ x ∈ E.flatMap (pathP []), 2 ≤ x := fun x hx => pP x (List.mem_append_left _ hx)
  have no : ∀ {x : ℕ}, x ∈ (rule1 E).1 ∨ x ∈ (rule1 E).2 ∨ x ∈ (rule2 E).1 ∨ x ∈ (rule2 E).2 → x ≠ 4 :=
    fun hx => rule_letters hE (by tauto)
  obtain ⟨u0P, u0Q, u0R⟩ := unk_half (E := E) (A := []) rfl hE
  obtain ⟨_, uQ, uR⟩ := unk_half (E := E) (A := [1]) rfl hE
  -- the words of the letters of the equations
  have c0P : core (half pathP [] E) = half pathP [] E :=
    (core_eq_unk fun x hx => (plain_letters hE (Or.inl hx)).2).trans u0P
  have c0Q : core (half pathQ [] E) = half pathQ [] E :=
    (core_eq_unk fun x hx => (plain_letters hE (Or.inr (Or.inl hx))).2).trans u0Q
  have c0R : core (half pathR [] E) = half pathR [] E :=
    (core_eq_unk fun x hx => (plain_letters hE (Or.inr (Or.inr hx))).2).trans u0R
  have cQ : core (half pathQ [1] E) = half pathQ [] E :=
    (core_eq_unk fun x hx => no (Or.inr (Or.inr (Or.inr (List.mem_append_left _ hx))))).trans uQ
  have cR : core (half pathR [1] E) = half pathR [] E :=
    (core_eq_unk fun x hx => no (Or.inl (List.mem_append_left _ hx))).trans uR
  have cC : ∀ a < 2, core (cp a (cop E)) = [] := fun a ha =>
    (core_eq_unk fun x hx => by
      rw [cp_eq] at hx
      rw [List.eq_of_mem_replicate hx]
      omega).trans (unk_cp ha _)
  have fP : core (E.flatMap (pathP [0])) = E.flatMap (pathP []) :=
    (core_eq_unk fun x hx => no (Or.inr (Or.inl (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ hx)))))).trans (unk_flat fun e he => (unk_path (A := [0]) rfl (hE e he)).1)
  have fQ : core (E.flatMap (pathQ [1])) = E.flatMap (pathQ []) :=
    (core_eq_unk fun x hx => no (Or.inr (Or.inr (Or.inr (List.mem_append_left _
      (List.mem_append_left _ hx)))))).trans (unk_flat fun e he => (unk_path (A := [1]) rfl (hE e he)).2.1)
  obtain ⟨n1, n2⟩ := count_flat hE
  have big : ∀ (n e a b : ℕ), n ≤ 4 * E.length → a + 1 ≤ b → n * k ^ (e + a) < cop E * k ^ (e + b) :=
    fun n e a b hn hab => by
      calc n * k ^ (e + a) < k * k ^ (e + a) :=
            Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hn) (Nat.pow_pos hk)
        _ = k ^ (e + (a + 1)) := by rw [← Nat.add_assoc, pow_succ, Nat.mul_comm]
        _ ≤ k ^ (e + b) := Nat.pow_le_pow_right hk (by omega)
        _ ≤ cop E * k ^ (e + b) := Nat.le_mul_of_pos_left _ hC
  have d1 : ∀ o, potT (M + M) k z s o (rule1 E).2 < potT (M + M) k z s o (rule1 E).1 := fun o => by
    have hl : potT (M + M) k z s o (rule1 E).1 ≥ cop E * k ^ (o.length + (M + M + (M + M))) := by
      rw [rule1, potT_append, potT_append, cR, c0P, (potT_cp _ _).1, hz]
      have h1 : ((half pathP [] E).reverse ++ ((z :: t).reverse ++ o))[2 * (M + M) - 1]? = some z := by
        have h2 := first_letter (half pathP [] E) t o z
        rwa [lP, show M + M + t.length = 2 * (M + M) - 1 by omega] at h2
      rw [if_pos h1]
      have h3 : ((half pathP [] E).reverse ++ ((z :: t).reverse ++ o)).length = o.length + (M + M + (M + M)) := by
        rw [List.length_append, List.length_append, List.length_reverse, List.length_reverse, lP, List.length_cons]
        omega
      rw [h3]
      omega
    have hr : potT (M + M) k z s o (rule1 E).2 ≤ 4 * E.length * k ^ (o.length + (M + M + M)) := by
      rw [rule1, potT_append, potT_append, c0R, potT_pure hk pR, cC 1 (by omega), (potT_cp _ _).2, hz]
      have h1 : ((z :: t).reverse ++ o)[M + M - 1]? = some z := by
        have h2 := first_letter [] t o z
        rwa [List.length_nil, List.reverse_nil, List.nil_append, show 0 + t.length = M + M - 1 by omega] at h2
      rw [if_neg (by rw [h1]; exact fun h => hzs (Option.some.inj h)), mul_zero, Nat.zero_add, Nat.zero_add,
        List.reverse_nil, List.nil_append, half, potT_append, potT_pure hk hT, Nat.add_zero]
      refine (potT_le hk _ _).trans ?_
      have h4 : ((z :: t).reverse ++ o).length + (core (E.flatMap (pathP [0]))).length =
          o.length + (M + M + M) := by
        rw [fP, List.length_append, List.length_reverse, List.length_cons]
        show t.length + 1 + o.length + M = _
        omega
      rw [h4]
      exact Nat.mul_le_mul_right _ n1
    exact lt_of_le_of_lt hr (lt_of_lt_of_le (big _ _ _ _ le_rfl (by omega)) hl)
  have d2 : ∀ o, potT (M + M) k z s o (rule2 E).2 < potT (M + M) k z s o (rule2 E).1 := fun o => by
    have hl : potT (M + M) k z s o (rule2 E).1 ≥ cop E * k ^ (o.length + (M + M)) := by
      rw [rule2, potT_append, potT_append, c0Q, (potT_cp _ _).2, hs]
      have h1 : ((s :: t').reverse ++ o)[M + M - 1]? = some s := by
        have h2 := first_letter [] t' o s
        rwa [List.length_nil, List.reverse_nil, List.nil_append, show 0 + t'.length = M + M - 1 by omega] at h2
      rw [if_pos h1]
      have h3 : ((s :: t').reverse ++ o).length = o.length + (M + M) := by
        rw [List.length_append, List.length_reverse, List.length_cons]
        omega
      rw [h3]
      omega
    have hr : potT (M + M) k z s o (rule2 E).2 ≤ 4 * E.length * k ^ (o.length + M) := by
      rw [rule2, potT_append, potT_append, cQ, c0P, potT_pure hk pP, (potT_cp _ _).1, hs]
      have h1 : ((half pathP [] E).reverse ++ ((s :: t').reverse ++ o))[2 * (M + M) - 1]? = some s := by
        have h2 := first_letter (half pathP [] E) t' o s
        rwa [lP, show M + M + t'.length = 2 * (M + M) - 1 by omega] at h2
      rw [if_neg (by rw [h1]; exact fun h => hzs (Option.some.inj h).symm), mul_zero, Nat.zero_add,
        Nat.add_zero, half, potT_append, potT_pure hk hT, Nat.add_zero]
      refine (potT_le hk _ _).trans ?_
      rw [fQ, flat_length fun e => (path_length e).1]
      exact Nat.mul_le_mul_right _ n2
    exact lt_of_le_of_lt hr (lt_of_lt_of_le (big _ _ _ _ le_rfl (by omega)) hl)
  obtain ⟨⟨v1, v2⟩, v3, v4⟩ := unk_rules hE
  refine ⟨M + M, k, fun ρ hρ x y => ?_⟩
  rw [potT_append, potT_append ρ.2, potT_append x, potT_append ρ.1]
  rcases List.mem_cons.1 hρ with rfl | hρ
  · rw [core_eq_unk fun x hx => no (Or.inl hx), core_eq_unk fun x hx => no (Or.inr (Or.inl hx)), v1, v2]
    have := d1 ((core x).reverse ++ [])
    omega
  · rw [List.mem_singleton.1 hρ, core_eq_unk fun x hx => no (Or.inr (Or.inr (Or.inl hx))),
      core_eq_unk fun x hx => no (Or.inr (Or.inr (Or.inr hx))), v3, v4]
    have := d2 ((core x).reverse ++ [])
    omega

end Terminates

/-! ## The system of a list of equations -/

section System

/-- The unknowns of the equations become the letters from five on. -/
def shift (w : List ℕ) : List ℕ := w.map fun a => a + 5

/-- The equations as a list, behind the equation `z = 1 + s` for the letters `3` and `2`. -/
def toE (E : Eqs) : List Eqn :=
  (true, [3], [2]) :: (E.1.map (fun r => ((true, [r.1 + 5], shift r.2) : Eqn)) ++
    E.2.map fun r => ((false, shift r.1, shift r.2) : Eqn))

/-- The two string rules of a list of equations. -/
def twoSys (E : Eqs) : List (List ℕ × List ℕ) := [rule1 (toE E), rule2 (toE E)]

variable {E : Eqs}

theorem toE_pure (E : Eqs) : Pure (toE E) := by
  have hsh : ∀ (w : List ℕ), ∀ x ∈ shift w, 2 ≤ x ∧ x ≠ 4 := fun w x hx => by
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    omega
  intro e he x hx
  rcases List.mem_cons.1 he with rfl | he
  · have h1 : x = 3 ∨ x = 2 := by simpa using hx
    omega
  rcases List.mem_append.1 he with he | he
  · obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    rcases List.mem_append.1 hx with hx | hx
    · rw [List.mem_singleton.1 hx]
      omega
    · exact hsh _ x hx
  · obtain ⟨r, _, rfl⟩ := List.mem_map.1 he
    rcases List.mem_append.1 hx with hx | hx
    · exact hsh _ x hx
    · exact hsh _ x hx

theorem toE_plus (E : Eqs) : ∃ e ∈ toE E, e.1 = true := ⟨_, List.mem_cons_self, rfl⟩

theorem prod_shift (m : ℕ → ℕ) (w : List ℕ) : ((shift w).map m).prod = (w.map fun k => m (k + 5)).prod := by
  rw [shift, List.map_map]
  rfl

theorem solves_toE : (∃ m : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ SolvesE m (toE E)) ↔
    ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := by
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨fun k => m (k + 5), fun k => hm _, fun r hr => ?_, fun r hr => ?_⟩
    · have h1 := h _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
      simp only [prod_shift, List.map_cons, List.map_nil, List.prod_singleton, cond_true] at h1
      exact h1
    · have h1 := h _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem hr)))
      simp only [prod_shift, cond_false, Nat.zero_add] at h1
      exact h1
  · rintro ⟨μ, hμ, h1, h2⟩
    let m : ℕ → ℕ := fun a => if a = 3 then 2 else if a = 2 then 1 else μ (a - 5)
    have h4 : (fun k => m (k + 5)) = μ := funext fun k => by
      show (if k + 5 = 3 then 2 else if k + 5 = 2 then 1 else μ (k + 5 - 5)) = μ k
      rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
    refine ⟨m, fun a => ?_, fun e he => ?_⟩
    · show 1 ≤ if a = 3 then 2 else if a = 2 then 1 else μ (a - 5)
      split_ifs
      · omega
      · exact le_rfl
      · exact hμ _
    rcases List.mem_cons.1 he with rfl | he
    · rfl
    rcases List.mem_append.1 he with he | he
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
      simp only [prod_shift, List.map_cons, List.map_nil, List.prod_singleton, cond_true]
      rw [h4]
      exact (congrFun h4 r.1).trans (h1 r hr)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
      simp only [prod_shift, cond_false, Nat.zero_add]
      rw [h4]
      exact h2 r hr

/-- Linear functions over the natural numbers orient the two rules if and only if the equations have
a solution in positive natural numbers. The same holds for linear functions that remove one of the two
rules. -/
theorem two_linear_iff (E : Eqs) :
    (LinOriented (twoSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) ∧
    (LinRemoves (twoSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) := by
  rw [← solves_toE]
  have h1 : LinOriented (twoSys E) → LinRemoves (twoSys E) := linRemoves_of_lin (List.cons_ne_nil _ _)
  have h2 : LinRemoves (twoSys E) → ∃ m : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ SolvesE m (toE E) :=
    solves_of_lin (toE_pure E) (toE_plus E)
  have h3 : (∃ m : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ SolvesE m (toE E)) → LinOriented (twoSys E) := by
    rintro ⟨m, hm, h⟩
    exact lin_of_solves (toE_pure E) (List.cons_ne_nil _ _) hm h
  exact ⟨⟨fun h => h2 (h1 h), h3⟩, h2, fun h => h1 (h3 h)⟩

theorem two_weight (E : Eqs) : ∃ N k, ∀ ρ ∈ twoSys E, ∀ x y,
    potT N k 3 2 [] (x ++ (ρ.2 ++ y)) < potT N k 3 2 [] (x ++ (ρ.1 ++ y)) :=
  weight_drop (z := 3) (s := 2) (toE_pure E) rfl rfl (by decide)

/-- Termination. The two rules of each list of equations terminate. -/
theorem two_terminates (E : Eqs) : StrTerminates (twoSys E) := by
  obtain ⟨N, k, h⟩ := two_weight E
  refine Subrelation.wf (r := InvImage (· < ·) (potT N k 3 2 [])) ?_ (InvImage.wf _ wellFounded_lt)
  rintro v u ⟨x, y, ρ, hρ, rfl, rfl⟩
  exact h ρ hρ x y

theorem shift_primrec : Primrec shift :=
  Primrec.list_map Primrec.id (Primrec.nat_add.comp Primrec.snd (Primrec.const 5)).to₂

theorem toE_primrec : Primrec toE := by
  have h1 : Primrec fun r : ℕ × List ℕ => ((true, [r.1 + 5], shift r.2) : Eqn) :=
    Primrec.pair (Primrec.const true) (Primrec.pair
      (Primrec.list_cons.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 5)) (Primrec.const []))
      (shift_primrec.comp Primrec.snd))
  have h2 : Primrec fun r : List ℕ × List ℕ => ((false, shift r.1, shift r.2) : Eqn) :=
    Primrec.pair (Primrec.const false) (Primrec.pair (shift_primrec.comp Primrec.fst)
      (shift_primrec.comp Primrec.snd))
  exact Primrec.list_cons.comp (Primrec.const _) (Primrec.list_append.comp
    (Primrec.list_map Primrec.fst (h1.comp Primrec.snd).to₂)
    (Primrec.list_map Primrec.snd (h2.comp Primrec.snd).to₂))

theorem path_primrec (A : List ℕ) : Primrec (pathP A) ∧ Primrec (pathQ A) ∧ Primrec (pathR A) := by
  have hu : Primrec fun e : Eqn => e.2.1 := Primrec.fst.comp Primrec.snd
  have hw : Primrec fun e : Eqn => e.2.2 := Primrec.snd.comp Primrec.snd
  have hA : Primrec fun _ : Eqn => A := Primrec.const A
  have hi : Primrec (ins A) := Primrec.cond Primrec.fst hA (Primrec.const [])
  have ap : ∀ {f g : Eqn → List ℕ}, Primrec f → Primrec g → Primrec fun e => f e ++ g e :=
    fun hf hg => Primrec.list_append.comp hf hg
  exact ⟨ap hu (ap hu (ap hA (ap hw hw))), ap hi (ap hw (ap hi (ap hi (ap hw (ap hA (ap hu hu)))))),
    ap hu (ap hi (ap hi (ap hw (ap hA (ap hA (ap hu hw))))))⟩

theorem half_primrec {p : List ℕ → Eqn → List ℕ} {A : List ℕ} (h : Primrec (p A)) : Primrec (half p A) :=
  Primrec.list_append.comp (Primrec.list_flatMap Primrec.id (h.comp Primrec.snd).to₂)
    (Primrec.list_flatMap Primrec.id ((path_primrec []).1.comp Primrec.snd).to₂)

theorem cp_primrec (a : ℕ) : Primrec fun E : List Eqn => cp a (cop E) := by
  have h1 : Primrec cop := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec.nat_mul.comp Primrec.list_length Primrec.list_length))
  exact Primrec.list_map (Primrec.list_range.comp h1) (Primrec.const a).to₂

/-- Computation. The map from the equations to the two rules is primitive recursive. -/
theorem twoSys_primrec : Primrec twoSys := by
  have ap : ∀ {f g : List Eqn → List ℕ}, Primrec f → Primrec g → Primrec fun E => f E ++ g E :=
    fun hf hg => Primrec.list_append.comp hf hg
  have hP := fun A => half_primrec (path_primrec A).1
  have hQ := fun A => half_primrec (path_primrec A).2.1
  have hR := fun A => half_primrec (path_primrec A).2.2
  have r1 : Primrec rule1 := Primrec.pair (ap (hR [1]) (ap (hP []) (cp_primrec 0)))
    (ap (hR []) (ap (cp_primrec 1) (hP [0])))
  have r2 : Primrec rule2 := Primrec.pair (ap (hQ []) (ap (cp_primrec 1) (hP [])))
    (ap (hQ [1]) (ap (hP []) (cp_primrec 0)))
  exact Primrec.list_cons.comp (r1.comp toE_primrec) (Primrec.list_cons.comp (r2.comp toE_primrec)
    (Primrec.const []))

end System

end ObservationBoundary.Meta.MatrixTermination
