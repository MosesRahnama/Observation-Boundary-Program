/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.TwoStringRules

set_option autoImplicit false

/-!
# Two string rules and polynomials

Strictly monotone functions on the natural numbers that are given by polynomials with real coefficients
orient the two rules of a list of equations only if the equations have a solution. The same holds for the
removal of one rule: both rules do not raise the value, and one rule lowers it for some argument. The degrees of the two
inserted letters are one. Then the degrees of the unknown letters solve the equations, or the leading
coefficients of the two inserted letters are one. In the second case the second rule bounds the increments of
a word with all unknown letters, so all functions are linear.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial

/-! ## Values, degrees and leading coefficients of words -/

section Words

variable {f : ℕ → ℕ → ℕ} {p : ℕ → ℝ[X]}

theorem wval_append (f : ℕ → ℕ → ℕ) (u v : List ℕ) (x : ℕ) : wval f (u ++ v) x = wval f u (wval f v x) := by
  induction u with
  | nil => rfl
  | cons a u ih => exact congrArg (f a) ih

theorem wval_strictMono (hf : ∀ a, StrictMono (f a)) (w : List ℕ) : StrictMono (wval f w) := by
  induction w with
  | nil => exact strictMono_id
  | cons a w ih => exact (hf a).comp ih

theorem wval_cp {a c : ℕ} (h : ∀ y, f a y = y + c) (n x : ℕ) : wval f (cp a n) x = x + n * c := by
  rw [cp_eq]
  induction n with
  | zero => rw [zero_mul]; rfl
  | succ n ih =>
    show f a (wval f (List.replicate n a) x) = _
    rw [h, ih, Nat.succ_mul, Nat.add_assoc]

/-- Inserted letters do not lower the value. -/
theorem unk_le_wval (hf : ∀ a, StrictMono (f a)) (w : List ℕ) (x : ℕ) : wval f (unk w) x ≤ wval f w x := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    match a with
    | 0 => exact ih.trans (le_wval hf [0] _)
    | 1 => exact ih.trans (le_wval hf [1] _)
    | a + 2 =>
      rw [unk_two]
      exact (hf (a + 2)).monotone ih

/-- Copies of the letter `1` that move to the right end raise the value, if the letter `0` is the identity
and the letter `1` adds `c`. -/
theorem wval_le_push (hf : ∀ a, StrictMono (f a)) {c : ℕ} (h0 : ∀ y, f 0 y = y) (h1 : ∀ y, f 1 y = y + c)
    (w : List ℕ) (x : ℕ) : wval f w x ≤ wval f (unk w) (x + pre (fun _ => 1) 1 w * c) := by
  induction w with
  | nil =>
    show x ≤ x + 0 * c
    omega
  | cons a w ih =>
    rw [pre_cons, one_mul]
    match a with
    | 0 =>
      rw [if_neg (by omega), add_zero]
      show f 0 (wval f w x) ≤ _
      rw [h0]
      exact ih
    | 1 =>
      rw [if_pos rfl, Nat.succ_mul, ← Nat.add_assoc]
      show f 1 (wval f w x) ≤ _
      rw [h1]
      exact (Nat.add_le_add_right ih c).trans (add_le_of_strictMono (wval_strictMono hf (unk w)) _ c)
    | a + 2 =>
      rw [if_neg (by omega), add_zero, unk_two]
      exact (hf (a + 2)).monotone ih

/-- If the two inserted letters are the identity, a word has the value of its unknown letters. -/
theorem wval_unk (hf : ∀ a, StrictMono (f a)) (h0 : ∀ y, f 0 y = y) (h1 : ∀ y, f 1 y = y) (w : List ℕ) (x : ℕ) :
    wval f w x = wval f (unk w) x := by
  have h2 := wval_le_push hf (c := 0) h0 (fun y => (h1 y).trans (Nat.add_zero y).symm) w x
  rw [mul_zero, Nat.add_zero] at h2
  exact le_antisymm h2 (unk_le_wval hf w x)

/-- The leading coefficient of a word splits into the powers of the two letters and the unknown letters. -/
theorem lead_split (hd : ∀ a, 0 < (p a).natDegree) (h0 : (p 0).natDegree = 1) (h1 : (p 1).natDegree = 1)
    (w : List ℕ) : (wpoly p w).leadingCoeff =
      (p 0).leadingCoeff ^ pre (fun a => (p a).natDegree) 0 w *
        (p 1).leadingCoeff ^ pre (fun a => (p a).natDegree) 1 w * (wpoly p (unk w)).leadingCoeff := by
  induction w with
  | nil =>
    show (X : ℝ[X]).leadingCoeff = _ ^ 0 * _ ^ 0 * (X : ℝ[X]).leadingCoeff
    rw [pow_zero, pow_zero, one_mul, one_mul]
  | cons a w ih =>
    have hw : (wpoly p w).natDegree ≠ 0 := by
      rw [wpoly_natDegree]
      exact (prod_pos_map hd w).ne'
    have hu : (wpoly p (unk w)).natDegree ≠ 0 := by
      rw [wpoly_natDegree]
      exact (prod_pos_map hd _).ne'
    show ((p a).comp (wpoly p w)).leadingCoeff = _
    rw [leadingCoeff_comp hw, ih, pre_cons, pre_cons]
    match a with
    | 0 =>
      rw [if_pos rfl, if_neg (by omega), show unk (0 :: w) = unk w from rfl, h0, one_mul, one_mul, pow_one,
        pow_succ, add_zero]
      ring
    | 1 =>
      rw [if_pos rfl, if_neg (by omega), show unk (1 :: w) = unk w from rfl, h1, one_mul, one_mul, pow_one,
        pow_succ, add_zero]
      ring
    | a + 2 =>
      rw [if_neg (by omega), if_neg (by omega), unk_two]
      show _ = _ * _ * ((p (a + 2)).comp (wpoly p (unk w))).leadingCoeff
      rw [leadingCoeff_comp hu, add_zero, add_zero, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
        mul_comm (pre _ 0 w), mul_comm (pre _ 1 w)]
      ring

/-- A rule that does not raise the value does not raise the degree, and it does not raise the leading
coefficient if both degrees agree. -/
theorem rule_le_of_poly {l r : List ℕ} (hf : ∀ a, StrictMono (f a))
    (hp : ∀ a, ∀ n : ℕ, (f a n : ℝ) = (p a).eval (n : ℝ)) (h : ∀ x, wval f r x ≤ wval f l x) :
    (r.map fun a => (p a).natDegree).prod ≤ (l.map fun a => (p a).natDegree).prod ∧
    ((r.map fun a => (p a).natDegree).prod = (l.map fun a => (p a).natDegree).prod →
      (wpoly p r).leadingCoeff ≤ (wpoly p l).leadingCoeff) := by
  obtain ⟨g1, g2⟩ := poly_facts (wval_strictMono hf r) (wpoly_eval hp r)
  have no : ¬ ∃ n : ℕ, (wpoly p l).eval (n : ℝ) < (wpoly p r).eval (n : ℝ) := by
    rintro ⟨n, hn⟩
    rw [← wpoly_eval hp, ← wpoly_eval hp] at hn
    exact absurd (Nat.cast_lt.1 hn) (not_lt.2 (h n))
  rw [← wpoly_natDegree, ← wpoly_natDegree]
  constructor
  · by_contra h1
    exact no (exists_lt_of_degree g2 (not_le.1 h1))
  · intro h1
    by_contra h2
    exact no (exists_lt_of_lead h1.symm g1 (not_le.1 h2))

/-- A strictly monotone polynomial function with bounded increments has degree one. -/
theorem degree_one_of_bounded {g : ℕ → ℕ} {q : ℝ[X]} (hg : StrictMono g)
    (hq : ∀ n : ℕ, (g n : ℝ) = q.eval (n : ℝ)) {K : ℕ} (h : ∀ y, g (y + 1) < g y + K) : q.natDegree = 1 := by
  obtain ⟨h1, h2⟩ := poly_facts hg hq
  rcases linear_or_big hg hq with ⟨c, b, _, h3⟩ | h3
  · by_contra h4
    obtain ⟨n, hn⟩ := exists_lt_of_degree (P := C (c : ℝ) * X + C (b : ℝ)) h2
      (lt_of_le_of_lt natDegree_linear_le (by omega))
    rw [← hq, h3, eval_add, eval_mul, eval_C, eval_X, eval_C, Nat.cast_add, Nat.cast_mul] at hn
    exact lt_irrefl _ hn
  · obtain ⟨Y, hY⟩ := h3 K
    exact absurd (hY Y le_rfl) (not_le.2 (h Y))

end Words

/-! ## The degrees or the linear functions solve the equations -/

section Solve

variable {E : List Eqn}

theorem rule_prod {m : ℕ → ℕ} (hE : Pure E) (h0 : m 0 = 1) (h1 : m 1 = 1) :
    (((rule1 E).1.map m).prod = tot m E * tot m E * (tot m E * tot m E) ∧
      ((rule1 E).2.map m).prod = tot m E * tot m E * (tot m E * tot m E)) ∧
    ((rule2 E).1.map m).prod = tot m E * tot m E * (tot m E * tot m E) ∧
      ((rule2 E).2.map m).prod = tot m E * tot m E * (tot m E * tot m E) := by
  have a0 : (([0] : List ℕ).map m).prod = 1 := by simp [h0]
  have a1 : (([1] : List ℕ).map m).prod = 1 := by simp [h1]
  have z : (0 : ℕ) < 2 := by omega
  obtain ⟨⟨_, p⟩, ⟨_, q⟩, _, r⟩ := half_facts (m := m) (A := []) (l := 0) hE z rfl
  obtain ⟨⟨_, p0⟩, _, _⟩ := half_facts (l := 0) hE z a0
  obtain ⟨_, ⟨_, q1⟩, _, r1⟩ := half_facts (l := 0) hE z a1
  have c0 := (pre_cp h0 0 (cop E)).2
  have c1 := (pre_cp h1 0 (cop E)).2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [rule1, List.map_append, List.map_append, List.prod_append, List.prod_append, r1, p, c0, mul_one]
  · rw [rule1, List.map_append, List.map_append, List.prod_append, List.prod_append, r, p0, c1, one_mul]
  · rw [rule2, List.map_append, List.map_append, List.prod_append, List.prod_append, q, p, c1, one_mul]
  · rw [rule2, List.map_append, List.map_append, List.prod_append, List.prod_append, q1, p, c0, mul_one]

/-- The first rule has fewer inserted letters `1` in front than copies on the right side. -/
theorem count_first (hE : Pure E) : pre (fun _ => 1) 1 (half pathR [1] E) < cop E := by
  have hm : ∀ a : ℕ, 1 ≤ (fun _ : ℕ => 1) a := fun _ => le_rfl
  have h1 := (half_facts (m := fun _ => 1) (A := [1]) (l := 1) hE (by omega) rfl).2.2.1
  have h2 := (sumS_le (fun e => (g_bounds hm e).2.2) (lam_pos hm) E).1
  rw [prod_lam_one, mul_one] at h2
  rw [h1, show pre (fun _ => 1) 1 [1] = 1 from rfl, one_mul]
  have h5 : E.length ≤ E.length * E.length := Nat.le_mul_self _
  unfold cop
  omega

/-- Strictly monotone functions on the natural numbers that are given by polynomials with real coefficients
raise the value for no rule, and they lower it for one rule and one argument. -/
def PolyRemoves (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ f : ℕ → ℕ → ℕ, (∀ a, StrictMono (f a) ∧ IsPoly (f a)) ∧ (∀ ρ ∈ rs, ∀ x, wval f ρ.2 x ≤ wval f ρ.1 x) ∧
    ∃ ρ ∈ rs, ∃ x, wval f ρ.2 x < wval f ρ.1 x

theorem polyRemoves_of_poly {rs : List (List ℕ × List ℕ)} (hne : rs ≠ []) (h : PolyOriented rs) :
    PolyRemoves rs := by
  obtain ⟨f, h1, h⟩ := h
  obtain ⟨ρ, hρ⟩ := List.exists_mem_of_ne_nil rs hne
  exact ⟨f, h1, fun σ hσ x => (h σ hσ x).le, ρ, hρ, 0, h ρ hρ 0⟩

/-- Strictly monotone functions that are given by polynomials with real coefficients orient both
rules, or remove one of them, only if the equations have a solution. -/
theorem solves_of_poly (hE : Pure E) (hplus : ∃ e ∈ E, e.1 = true) (h : PolyRemoves [rule1 E, rule2 E]) :
    ∃ m : ℕ → ℕ, (∀ a, 1 ≤ m a) ∧ SolvesE m E := by
  obtain ⟨f, h1, h2, σ, hσ, x, hx⟩ := h
  have hf := fun a => (h1 a).1
  choose p hp using fun a => (h1 a).2
  have hd : ∀ a, 1 ≤ (p a).natDegree := fun a => (poly_facts (hf a) (hp a)).1
  have R1 := h2 (rule1 E) List.mem_cons_self
  have R2 := h2 (rule2 E) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d1, l1⟩ := rule_le_of_poly hf hp R1
  obtain ⟨d2, l2⟩ := rule_le_of_poly hf hp R2
  obtain ⟨e0, e1⟩ := ones_of_prod (m := fun a => (p a).natDegree) hd hE hplus d1 d2
  by_cases hs : SolvesE (fun a => (p a).natDegree) E
  · exact ⟨_, hd, hs⟩
  have hne : E ≠ [] := by
    rintro rfl
    obtain ⟨e, he, _⟩ := hplus
    exact List.not_mem_nil he
  obtain ⟨⟨u1, u2⟩, u3, u4⟩ := unk_rules hE
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := rule_prod (m := fun a => (p a).natDegree) hE e0 e1
  obtain ⟨α, c0, hα, f0, lα⟩ := linear_of_degree_one (hf 0) (hp 0) e0
  obtain ⟨β, c1, hβ, f1, lβ⟩ := linear_of_degree_one (hf 1) (hp 1) e1
  have cancel : ∀ {l r : List ℕ}, unk l = unk r → (wpoly p r).leadingCoeff ≤ (wpoly p l).leadingCoeff →
      (α : ℝ) ^ pre (fun a => (p a).natDegree) 0 r * (β : ℝ) ^ pre (fun a => (p a).natDegree) 1 r ≤
        (α : ℝ) ^ pre (fun a => (p a).natDegree) 0 l * (β : ℝ) ^ pre (fun a => (p a).natDegree) 1 l :=
    fun {l r} hu hle => by
      rw [lead_split hd e0 e1 r, lead_split hd e0 e1 l, hu, lα, lβ] at hle
      exact le_of_mul_le_mul_right hle (poly_facts (wval_strictMono hf _) (wpoly_eval hp _)).2
  obtain ⟨g1, g2⟩ := gap (m := fun a => (p a).natDegree) hd e0 e1 hE hne hs
    (Nat.one_le_cast.2 hα) (Nat.one_le_cast.2 hβ)
    (cancel (u1.trans u2.symm) (l1 (t2.trans t1.symm))) (cancel (u3.trans u4.symm) (l2 (t4.trans t3.symm)))
  have hα1 : α = 1 := Nat.cast_eq_one.1 g1
  have hβ1 : β = 1 := Nat.cast_eq_one.1 g2
  subst hα1
  subst hβ1
  simp only [one_mul] at f0 f1
  have uh0 := unk_half (E := E) (A := [0]) rfl hE
  have uh1 := unk_half (E := E) (A := [1]) rfl hE
  rcases Nat.eq_zero_or_pos c0 with hc | hc
  · -- the letter `0` is the identity, and the first rule raises the value
    subst hc
    have r1 := R1 0
    rw [rule1, wval_append, wval_append, wval_append, wval_append, wval_cp f1, wval_cp f0, mul_zero,
      add_zero] at r1
    have k1 : wval f (half pathP [] E) 0 ≤ wval f (half pathP [0] E) 0 := by
      have := unk_le_wval hf (half pathP [0] E) 0
      rwa [uh0.1] at this
    have k2 := wval_le_push hf f0 f1 (half pathR [1] E) (wval f (half pathP [] E) 0)
    rw [uh1.2.2] at k2
    rcases Nat.eq_zero_or_pos c1 with hc1 | hc1
    · -- both letters are the identity, so both rules keep the value
      subst hc1
      have same := wval_unk hf (fun y => f0 y) (fun y => f1 y)
      rcases List.mem_cons.1 hσ with rfl | hσ
      · rw [same (rule1 E).2, same (rule1 E).1, u1, u2] at hx
        exact (lt_irrefl _ hx).elim
      · rw [List.mem_singleton.1 hσ, same (rule2 E).2, same (rule2 E).1, u3, u4] at hx
        exact (lt_irrefl _ hx).elim
    · have k3 := wval_strictMono hf (half pathR [] E)
        (Nat.add_lt_add_of_le_of_lt k1 (Nat.mul_lt_mul_of_pos_right (count_first hE) hc1))
      exact absurd (r1.trans k2) (not_le.2 k3)
  · -- the second rule bounds the increments of the word with all unknown letters
    have k1 : ∀ y, wval f (half pathP [] E) (y + 1) < wval f (half pathP [] E) y + (cop E * c1 + 1) := fun y => by
      have r2 := R2 y
      rw [rule2, wval_append, wval_append, wval_append, wval_append, wval_cp f1, wval_cp f0] at r2
      have k2 := unk_le_wval hf (half pathQ [1] E) (wval f (half pathP [] E) (y + cop E * c0))
      rw [uh1.2.1] at k2
      have k3 := (wval_strictMono hf (half pathQ [] E)).le_iff_le.1 (k2.trans r2)
      refine Nat.lt_succ_of_le (le_trans ((wval_strictMono hf _).monotone (Nat.add_le_add_left ?_ y)) k3)
      exact Nat.mul_pos (Nat.succ_pos _) hc
    have k4 := degree_one_of_bounded (wval_strictMono hf _) (wpoly_eval hp _) k1
    rw [wpoly_natDegree, (half_facts (m := fun a => (p a).natDegree) (A := []) (l := 0) hE (by omega) rfl).1.2]
      at k4
    rw [k4, one_mul] at t1 t2 t3 t4
    have one : ∀ w : List ℕ, (w.map fun a => (p a).natDegree).prod = 1 → ∀ a ∈ w, (p a).natDegree = 1 :=
      fun w hw a ha => Nat.dvd_one.1 (hw ▸ List.dvd_prod (List.mem_map_of_mem ha))
    have hlin : ∀ a, ∃ m c : ℕ, 1 ≤ m ∧ ((p a).natDegree = 1 → ∀ y, f a y = m * y + c) := fun a => by
      by_cases ha : (p a).natDegree = 1
      · obtain ⟨m, c, hm, h3, _⟩ := linear_of_degree_one (hf a) (hp a) ha
        exact ⟨m, c, hm, fun _ => h3⟩
      · exact ⟨1, 0, le_rfl, fun h => absurd h ha⟩
    choose m c hm hmc using hlin
    have val : ∀ w : List ℕ, (∀ a ∈ w, (p a).natDegree = 1) → ∀ x, wval f w x = linVal m c w x := by
      intro w hw x
      induction w with
      | nil => rfl
      | cons a w ih =>
        show f a (wval f w x) = m a * linVal m c w x + c a
        rw [hmc a (hw a List.mem_cons_self), ih fun b hb => hw b (List.mem_cons_of_mem _ hb)]
    refine solves_of_lin hE hplus ⟨m, c, hm, fun ρ hρ x => ?_, σ, hσ, x, ?_⟩
    · rcases List.mem_cons.1 hρ with rfl | hρ
      · rw [← val _ (one _ t2), ← val _ (one _ t1)]
        exact R1 x
      · rw [List.mem_singleton.1 hρ, ← val _ (one _ t4), ← val _ (one _ t3)]
        exact R2 x
    · rcases List.mem_cons.1 hσ with rfl | hσ
      · rw [← val _ (one _ t2), ← val _ (one _ t1)]
        exact hx
      · rw [List.mem_singleton.1 hσ] at hx ⊢
        rw [← val _ (one _ t4), ← val _ (one _ t3)]
        exact hx

end Solve

/-! ## No algorithm for two rules -/

section Undecidable

/-- Polynomials with real coefficients orient the two rules of a list of equations if and only if the
equations have a solution in positive natural numbers. The same holds for the removal of one rule. -/
theorem two_poly_iff (E : Eqs) :
    (PolyOriented (twoSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) ∧
    (PolyRemoves (twoSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) := by
  have h1 : PolyOriented (twoSys E) → PolyRemoves (twoSys E) := polyRemoves_of_poly (List.cons_ne_nil _ _)
  have h2 : PolyRemoves (twoSys E) → ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := fun h =>
    solves_toE.1 (solves_of_poly (toE_pure E) (toE_plus E) h)
  have h3 : (∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) → PolyOriented (twoSys E) := fun h =>
    polyOriented_of_nat (natPoly_of_linear ((two_linear_iff E).1.2 h))
  exact ⟨⟨fun h => h2 (h1 h), h3⟩, h2, fun h => h1 (h3 h)⟩

/-- The hypothesis is Matiyasevich's theorem. The class `X` is arbitrary between two classes. The
smaller class contains the systems that linear functions over the natural numbers orient. The larger class
contains the systems with one rule that strictly monotone functions on the natural numbers remove, for functions
given by polynomials with real coefficients. No computable function decides, for two string rules that terminate
together, if the two rules belong to `X`. -/
theorem not_computable_two_rules (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    {X : List (List ℕ × List ℕ) → Prop} (h1 : ∀ ρ₁ ρ₂, LinOriented [ρ₁, ρ₂] → X [ρ₁, ρ₂])
    (h2 : ∀ ρ₁ ρ₂, X [ρ₁, ρ₂] → PolyRemoves [ρ₁, ρ₂]) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ ρ₁ ρ₂, StrTerminates [ρ₁, ρ₂] → (f [ρ₁, ρ₂] = true ↔ X [ρ₁, ρ₂]) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (twoSys (chainE p)),
    hf.comp (twoSys_primrec.comp chainE_primrec).to_comp, ?_⟩)
  funext p
  have h3 : X (twoSys (chainE p)) ↔ SolvablePos ℕ p :=
    ⟨fun hx => (chainE_solvable p).1 ((two_poly_iff _).2.1 (h2 _ _ hx)),
      fun hp => h1 _ _ ((two_linear_iff _).1.2 ((chainE_solvable p).2 hp))⟩
  exact propext ((h _ _ (two_terminates (chainE p))).trans h3).symm

theorem linRemoves_poly {rs : List (List ℕ × List ℕ)} (h : LinRemoves rs) : PolyRemoves rs := by
  obtain ⟨m, c, hm, h1, ρ, hρ, x, h2⟩ := h
  refine ⟨fun a y => m a * y + c a, fun a => ⟨fun x y hxy => Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left hxy (hm a)) _, C (m a : ℝ) * X + C (c a : ℝ), fun n => ?_⟩, fun σ hσ y => ?_, ρ, hρ, x, ?_⟩
  · rw [eval_add, eval_mul, eval_C, eval_X, eval_C, Nat.cast_add, Nat.cast_mul]
  · rw [wval_linear, wval_linear]
    exact h1 σ hσ y
  · rw [wval_linear, wval_linear]
    exact h2

/-- The four leading cases: linear functions and polynomials with natural coefficients that orient both
rules, and linear functions and polynomials with real coefficients that remove one of them. -/
theorem not_computable_two_poly (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    {X : List (List ℕ × List ℕ) → Prop}
    (hX : X = LinOriented ∨ X = NatPolyOriented ∨ X = LinRemoves ∨ X = PolyRemoves) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ ρ₁ ρ₂, StrTerminates [ρ₁, ρ₂] → (f [ρ₁, ρ₂] = true ↔ X [ρ₁, ρ₂]) := by
  have ne : ∀ ρ₁ ρ₂ : List ℕ × List ℕ, [ρ₁, ρ₂] ≠ [] := fun _ _ => List.cons_ne_nil _ _
  rcases hX with rfl | rfl | rfl | rfl
  · exact not_computable_two_rules matiyasevich (fun _ _ h => h) fun _ _ h =>
      polyRemoves_of_poly (ne _ _) (polyOriented_of_nat (natPoly_of_linear h))
  · exact not_computable_two_rules matiyasevich (fun _ _ h => natPoly_of_linear h) fun _ _ h =>
      polyRemoves_of_poly (ne _ _) (polyOriented_of_nat h)
  · exact not_computable_two_rules matiyasevich (fun _ _ h => linRemoves_of_lin (ne _ _) h) fun _ _ h =>
      linRemoves_poly h
  · exact not_computable_two_rules matiyasevich
      (fun _ _ h => linRemoves_poly (linRemoves_of_lin (ne _ _) h)) fun _ _ h => h

end Undecidable

end ObservationBoundary.Meta.MatrixTermination
