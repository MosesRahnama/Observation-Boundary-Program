/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.OneStringRule
import Mathlib.Analysis.Polynomial.Basic

set_option autoImplicit false

/-!
# One string rewriting rule and polynomials over the natural numbers

A letter is interpreted by a strictly monotone function on the natural numbers that is given by a polynomial.
For one rule `u -> v` that no linear functions orient, the letters with the same number of places in `u` and
in `v` occur in the same order in both words. All other letters occur more often in `v`, and their functions
have degree one in every orientation. The degrees of the polynomials take the place of the numbers `m` of the
linear case. Polynomials orient the rule if and only if some letter with more places in `v` has equal sums of
prefix products in `u` and `v` for one choice of the numbers `m`. In the case of such a tie the file gives
the polynomials.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial

/-! ## Words of functions -/

section Words

/-- The value of a word, if each letter is a function on the natural numbers. -/
def wval (f : ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ
  | [], x => x
  | a :: w, x => f a (wval f w x)

theorem wval_linear (m c : ℕ → ℕ) (w : List ℕ) (x : ℕ) :
    wval (fun a y => m a * y + c a) w x = linVal m c w x := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (fun n => m a * n + c a) ih

theorem add_le_of_strictMono {g : ℕ → ℕ} (hg : StrictMono g) (y k : ℕ) : g y + k ≤ g (y + k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hg (Nat.lt_succ_self _)))

theorem le_wval {f : ℕ → ℕ → ℕ} (hf : ∀ a, StrictMono (f a)) (w : List ℕ) (x : ℕ) : x ≤ wval f w x := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    have h := add_le_of_strictMono (hf a) 0 (wval f w x)
    rw [Nat.zero_add] at h
    exact ih.trans ((Nat.le_add_left _ _).trans h)

/-- Two words with the same letters outside `A`, in the same order. -/
inductive Al (A : ℕ → Prop) : List ℕ → List ℕ → Prop
  | nil : Al A [] []
  | left {a : ℕ} {u v : List ℕ} : A a → Al A u v → Al A (a :: u) v
  | right {a : ℕ} {u v : List ℕ} : A a → Al A u v → Al A u (a :: v)
  | both {z : ℕ} {u v : List ℕ} : ¬ A z → Al A u v → Al A (z :: u) (z :: v)

variable {A : ℕ → Prop}

theorem al_nil [DecidablePred A] : ∀ v : List ℕ, (v.filter fun x => decide (¬ A x)) = [] → Al A [] v
  | [], _ => Al.nil
  | b :: v, h => by
    by_cases hb : A b
    · rw [List.filter_cons_of_neg (by simpa using hb)] at h
      exact Al.right hb (al_nil v h)
    · rw [List.filter_cons_of_pos (by simpa using hb)] at h
      exact absurd h (List.cons_ne_nil _ _)

theorem al_of_filter [DecidablePred A] : ∀ u v : List ℕ,
    (u.filter fun x => decide (¬ A x)) = (v.filter fun x => decide (¬ A x)) → Al A u v
  | [], v, h => al_nil v h.symm
  | a :: u, v, h => by
    by_cases ha : A a
    · rw [List.filter_cons_of_neg (by simpa using ha)] at h
      exact Al.left ha (al_of_filter u v h)
    · rw [List.filter_cons_of_pos (by simpa using ha)] at h
      induction v with
      | nil => exact absurd h (List.cons_ne_nil _ _)
      | cons b v ihv =>
        by_cases hb : A b
        · rw [List.filter_cons_of_neg (by simpa using hb)] at h
          exact Al.right hb (ihv h)
        · rw [List.filter_cons_of_pos (by simpa using hb)] at h
          obtain ⟨rfl, h1⟩ := List.cons.inj h
          exact Al.both ha (al_of_filter u v h1)

theorem pre_cons (m : ℕ → ℕ) (l x : ℕ) (w : List ℕ) :
    pre m l (x :: w) = m x * pre m l w + if x = l then 1 else 0 := rfl

theorem pre_filter [DecidablePred A] {m : ℕ → ℕ} (hA : ∀ x, A x → m x = 1) {l : ℕ} (hl : ¬ A l)
    (w : List ℕ) : pre m l (w.filter fun x => decide (¬ A x)) = pre m l w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : A x
    · have hne : ¬ x = l := by
        rintro rfl
        exact hl hx
      rw [List.filter_cons_of_neg (by simpa using hx), ih, pre_cons, hA x hx, one_mul, if_neg hne, add_zero]
    · rw [List.filter_cons_of_pos (by simpa using hx), pre_cons, pre_cons, ih]

/-- The sums of prefix products for the number two determine a word. -/
theorem eq_of_pre_two {m : ℕ → ℕ} : ∀ α β : List ℕ, (∀ x ∈ α, m x = 2) → (∀ x ∈ β, m x = 2) →
    (∀ l, pre m l α = pre m l β) → α = β
  | [], [], _, _, _ => rfl
  | [], y :: β, _, _, h => by
    have h1 := h y
    rw [pre_cons, if_pos rfl] at h1
    exact absurd h1.symm (Nat.succ_ne_zero _)
  | x :: α, [], _, _, h => by
    have h1 := h x
    rw [pre_cons, if_pos rfl] at h1
    exact absurd h1 (Nat.succ_ne_zero _)
  | x :: α, y :: β, h1, h2, h => by
    have e : ∀ l, 2 * pre m l α + (if x = l then 1 else 0) = 2 * pre m l β + if y = l then 1 else 0 := by
      intro l
      have h3 := h l
      rwa [pre_cons, pre_cons, h1 x List.mem_cons_self, h2 y List.mem_cons_self] at h3
    have hxy : y = x := by
      by_contra hne
      have h3 := e x
      rw [if_pos rfl, if_neg hne] at h3
      omega
    subst hxy
    rw [eq_of_pre_two α β (fun z hz => h1 z (List.mem_cons_of_mem _ hz))
      (fun z hz => h2 z (List.mem_cons_of_mem _ hz)) fun l => by
        have h3 := e l
        omega]

theorem linVal_pred {m : ℕ → ℕ} (hm : ∀ x, 1 ≤ m x) (w : List ℕ) :
    linVal m (fun x => m x - 1) w 0 + 1 = (w.map m).prod := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h1 := hm a
    rw [List.map_cons, List.prod_cons, ← ih]
    show m a * linVal m (fun x => m x - 1) w 0 + (m a - 1) + 1 = _
    rw [mul_add, mul_one]
    omega

/-- If the numbers of places and all sums of prefix products of `u` are at most those of `v`, the
letters with the same number of places occur in the same order in both words. -/
theorem al_of_le {u v : List ℕ} (h1 : ∀ a, u.count a ≤ v.count a)
    (h2 : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, pre m a u ≤ pre m a v) : Al (fun x => u.count x < v.count x) u v := by
  let m : ℕ → ℕ := fun x => if u.count x < v.count x then 1 else 2
  have hm : ∀ x, 1 ≤ m x := fun x => by
    show 1 ≤ if u.count x < v.count x then 1 else 2
    split_ifs <;> omega
  have hA : ∀ x, u.count x < v.count x → m x = 1 := fun x hx => if_pos hx
  have hB : ∀ x, ¬ u.count x < v.count x → m x = 2 := fun x hx => if_neg hx
  have hp : (u.map m).prod = (v.map m).prod := by
    have h3 : ((v.diff u).map m).prod = 1 := by
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have h4 := List.count_pos_iff.2 hz
      rw [List.count_diff] at h4
      exact hA z (by omega)
    rw [prod_diff m h1, h3, mul_one]
  have hL : ∀ l ∈ (u ++ v).toFinset, (m l - 1) * pre m l u = (m l - 1) * pre m l v := by
    refine (Finset.sum_eq_sum_iff_of_le fun l _ => Nat.mul_le_mul_left _ (h2 m hm hA l)).1 ?_
    have e1 := linVal_pred hm u
    have e2 := linVal_pred hm v
    rw [linVal_zero m _ u (L := (u ++ v).toFinset) fun x hx =>
      List.mem_toFinset.2 (List.mem_append_left _ hx)] at e1
    rw [linVal_zero m _ v (L := (u ++ v).toFinset) fun x hx =>
      List.mem_toFinset.2 (List.mem_append_right _ hx)] at e2
    omega
  refine al_of_filter _ _ (eq_of_pre_two (m := m) _ _ (fun x hx => ?_) (fun x hx => ?_) fun l => ?_)
  · exact hB x (by simpa using (List.mem_filter.1 hx).2)
  · exact hB x (by simpa using (List.mem_filter.1 hx).2)
  · by_cases hl : u.count l < v.count l
    · have h3 : ∀ w : List ℕ, l ∉ w.filter fun x => decide (¬ u.count x < v.count x) := fun w h4 => by
        have h5 := (List.mem_filter.1 h4).2
        exact absurd hl (by simpa using h5)
      rw [pre_eq_zero m (h3 u), pre_eq_zero m (h3 v)]
    · rw [pre_filter hA hl, pre_filter hA hl]
      by_cases h3 : l ∈ u ++ v
      · have h4 := hL l (List.mem_toFinset.2 h3)
        rw [hB l hl] at h4
        omega
      · rw [pre_eq_zero m fun h4 => h3 (List.mem_append_left _ h4),
          pre_eq_zero m fun h4 => h3 (List.mem_append_right _ h4)]

theorem Al.pre_eq {m : ℕ → ℕ} (hA : ∀ x, A x → m x = 1) {l : ℕ} (hl : ¬ A l) {u v : List ℕ}
    (h : Al A u v) : pre m l u = pre m l v := by
  induction h with
  | nil => rfl
  | @left a u v ha _ ih =>
    have hne : ¬ a = l := by
      rintro rfl
      exact hl ha
    rw [pre_cons, hA _ ha, one_mul, if_neg hne, add_zero, ih]
  | @right a u v ha _ ih =>
    have hne : ¬ a = l := by
      rintro rfl
      exact hl ha
    rw [pre_cons, hA _ ha, one_mul, if_neg hne, add_zero, ih]
  | both _ _ ih => rw [pre_cons, pre_cons, ih]

end Words

/-! ## Unbounded differences -/

section Dominance

/-- The difference of `g` and `f` exceeds every bound for large arguments. -/
def FarBelow (f g : ℕ → ℕ) : Prop := ∀ K, ∃ X, ∀ x, X ≤ x → f x + K ≤ g x

variable {f g : ℕ → ℕ}

theorem FarBelow.comp {h : ℕ → ℕ} (hh : StrictMono h) (d : FarBelow f g) :
    FarBelow (fun x => h (f x)) fun x => h (g x) := fun K => by
  obtain ⟨X, hX⟩ := d K
  exact ⟨X, fun x hx => (add_le_of_strictMono hh _ K).trans (hh.monotone (hX x hx))⟩

theorem FarBelow.mul {k : ℕ → ℕ} (hk : ∀ x, 1 ≤ x → 1 ≤ k x) (d : FarBelow f g) :
    FarBelow (fun x => k x * f x) fun x => k x * g x := fun K => by
  obtain ⟨X, hX⟩ := d K
  refine ⟨max X 1, fun x hx => ?_⟩
  have h1 := hX x (le_of_max_le_left hx)
  have h2 := hk x (le_of_max_le_right hx)
  calc k x * f x + K ≤ k x * f x + k x * K := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h2) _
    _ = k x * (f x + K) := (mul_add _ _ _).symm
    _ ≤ k x * g x := Nat.mul_le_mul_left _ h1

theorem FarBelow.add_left (d : FarBelow f g) (a : ℕ) : FarBelow (fun x => f x + a) g := fun K => by
  obtain ⟨X, hX⟩ := d (a + K)
  refine ⟨X, fun x hx => ?_⟩
  have h := hX x hx
  show f x + a + K ≤ g x
  omega

theorem FarBelow.add_right (d : FarBelow f g) (a : ℕ) : FarBelow f fun x => g x + a := fun K => by
  obtain ⟨X, hX⟩ := d K
  exact ⟨X, fun x hx => (hX x hx).trans (Nat.le_add_right _ _)⟩

end Dominance

/-! ## Words of shifts and strictly monotone functions -/

section Shifts

variable {A : ℕ → Prop}

/-- One step with a function of unbounded increments. -/
theorem farBelow_of_big {h F G : ℕ → ℕ} (hh : StrictMono h) (hF : ∀ x, x ≤ F x)
    (hb : ∀ K, ∃ Y, ∀ y, Y ≤ y → h y + K ≤ h (y + 1)) (hlt : ∀ x, F x < G x) :
    FarBelow (fun x => h (F x)) fun x => h (G x) := fun K => by
  obtain ⟨Y, hY⟩ := hb K
  exact ⟨Y, fun x hx => (hY _ (hx.trans (hF x))).trans (hh.monotone (hlt x))⟩

theorem farBelow_mul_self {F G : ℕ → ℕ} (hlt : ∀ x, F x < G x) : FarBelow (fun x => x * F x) fun x => x * G x :=
  fun K => ⟨K, fun x hx => by
    calc x * F x + K ≤ x * F x + x := Nat.add_le_add_left hx _
      _ = x * (F x + 1) := (Nat.mul_succ _ _).symm
      _ ≤ x * G x := Nat.mul_le_mul_left _ (hlt x)⟩

/-- The three possible states for two words with the same letters outside `A`: a constant difference, or an
unbounded difference in one of the two directions. The same state holds for the values of the words and for
the values of the linear functions with the numbers `k M`. -/
theorem shift_states {f k : ℕ → ℕ → ℕ} {e g : ℕ → ℕ} (hf : ∀ a, StrictMono (f a))
    (hA : ∀ a, A a → ∀ y, f a y = y + e a) (hkA : ∀ M a, A a → k M a = 1)
    (hz : ∀ z, ¬ A z → (∃ c b, 1 ≤ c ∧ (∀ y, f z y = c * y + b) ∧ ∀ M, k M z = c) ∨
      ((∀ K, ∃ Y, ∀ y, Y ≤ y → f z y + K ≤ f z (y + 1)) ∧ ∀ M, k M z = M))
    (hg : ∀ a, A a → g a = e a) (hg0 : ∀ z, ¬ A z → g z = 0) {u v : List ℕ} (h : Al A u v) :
    (∃ p q : ℕ, (∀ x, wval f u x + q = wval f v x + p) ∧
      ∀ M, linVal (k M) g u 0 + q = linVal (k M) g v 0 + p) ∨
    (FarBelow (wval f u) (wval f v) ∧ FarBelow (fun M => linVal (k M) g u 0) fun M => linVal (k M) g v 0) ∨
    (FarBelow (wval f v) (wval f u) ∧ FarBelow (fun M => linVal (k M) g v 0) fun M => linVal (k M) g u 0) := by
  have e1 : ∀ a, A a → ∀ w : List ℕ, wval f (a :: w) = fun x => wval f w x + e a := fun a ha w =>
    funext fun x => hA a ha _
  have e2 : ∀ a, A a → ∀ w : List ℕ, (fun M => linVal (k M) g (a :: w) 0) =
      fun M => linVal (k M) g w 0 + e a := fun a ha w => funext fun M => by
    show k M a * linVal (k M) g w 0 + g a = _
    rw [hkA M a ha, one_mul, hg a ha]
  have e3 : ∀ z, ¬ A z → ∀ w : List ℕ, (fun M => linVal (k M) g (z :: w) 0) =
      fun M => k M z * linVal (k M) g w 0 := fun z hz w => funext fun M => by
    show k M z * linVal (k M) g w 0 + g z = _
    rw [hg0 z hz, add_zero]
  induction h with
  | nil => exact Or.inl ⟨0, 0, fun _ => rfl, fun _ => rfl⟩
  | @left a u v ha _ ih =>
    rw [e1 a ha u, e2 a ha u]
    rcases ih with ⟨p, q, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨p + e a, q, fun x => ?_, fun M => ?_⟩
      · have := h1 x
        show wval f u x + e a + q = _
        omega
      · have := h2 M
        have h3 := congrFun (e2 a ha u) M
        simp only at h3
        omega
    · exact Or.inr (Or.inl ⟨h1.add_left _, h2.add_left _⟩)
    · exact Or.inr (Or.inr ⟨h1.add_right _, h2.add_right _⟩)
  | @right a u v ha _ ih =>
    rw [e1 a ha v, e2 a ha v]
    rcases ih with ⟨p, q, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨p, q + e a, fun x => ?_, fun M => ?_⟩
      · have := h1 x
        show _ = wval f v x + e a + p
        omega
      · have := h2 M
        have h3 := congrFun (e2 a ha v) M
        simp only at h3
        omega
    · exact Or.inr (Or.inl ⟨h1.add_right _, h2.add_right _⟩)
    · exact Or.inr (Or.inr ⟨h1.add_left _, h2.add_left _⟩)
  | @both z u v hzA _ ih =>
    have e4 : ∀ (w : List ℕ) M, linVal (k M) g (z :: w) 0 = k M z * linVal (k M) g w 0 := fun w M =>
      congrFun (e3 z hzA w) M
    rcases hz z hzA with ⟨c, b, hc, h3, h4⟩ | ⟨h3, h4⟩
    · rcases ih with ⟨p, q, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨c * p, c * q, fun x => ?_, fun M => ?_⟩
        · show f z (wval f u x) + c * q = f z (wval f v x) + c * p
          have h5 := congrArg (fun n => c * n) (h1 x)
          simp only [mul_add] at h5
          rw [h3, h3]
          omega
        · have h5 := congrArg (fun n => c * n) (h2 M)
          simp only [mul_add] at h5
          rw [e4, e4, h4]
          exact h5
      · rw [e3 z hzA u, e3 z hzA v]
        exact Or.inr (Or.inl ⟨h1.comp (hf z), h2.mul fun M _ => (h4 M).symm ▸ hc⟩)
      · rw [e3 z hzA u, e3 z hzA v]
        exact Or.inr (Or.inr ⟨h1.comp (hf z), h2.mul fun M _ => (h4 M).symm ▸ hc⟩)
    · have h6 : ∀ w : List ℕ, (fun M => linVal (k M) g (z :: w) 0) = fun M => M * linVal (k M) g w 0 :=
        fun w => funext fun M => by rw [e4, h4]
      rcases ih with ⟨p, q, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases lt_trichotomy p q with hpq | rfl | hpq
        · rw [h6 u, h6 v]
          exact Or.inr (Or.inl ⟨farBelow_of_big (hf z) (le_wval hf u) h3 fun x => by have := h1 x; omega,
            farBelow_mul_self fun M => by have := h2 M; omega⟩)
        · refine Or.inl ⟨0, 0, fun x => ?_, fun M => ?_⟩
          · show f z (wval f u x) + 0 = f z (wval f v x) + 0
            rw [Nat.add_right_cancel (h1 x)]
          · rw [e4, e4, Nat.add_right_cancel (h2 M)]
        · rw [h6 u, h6 v]
          exact Or.inr (Or.inr ⟨farBelow_of_big (hf z) (le_wval hf v) h3 fun x => by have := h1 x; omega,
            farBelow_mul_self fun M => by have := h2 M; omega⟩)
      · rw [h6 u, h6 v]
        exact Or.inr (Or.inl ⟨h1.comp (hf z), h2.mul fun M hM => hM⟩)
      · rw [h6 u, h6 v]
        exact Or.inr (Or.inr ⟨h1.comp (hf z), h2.mul fun M hM => hM⟩)

end Shifts

/-! ## Polynomials along a word -/

section Polynomials

/-- A function on the natural numbers that is given by a polynomial with real coefficients. -/
def IsPoly (g : ℕ → ℕ) : Prop := ∃ p : ℝ[X], ∀ n : ℕ, (g n : ℝ) = p.eval (n : ℝ)

theorem large_of_lead {q : ℝ[X]} (hd : 0 < q.degree) (hl : 0 ≤ q.leadingCoeff) (K : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → K ≤ q.eval (n : ℝ) := by
  have h := (q.tendsto_atTop_of_leadingCoeff_nonneg hd hl).comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.1 (h.eventually_ge_atTop K)

variable {g : ℕ → ℕ} {p : ℝ[X]}

theorem poly_facts (hg : StrictMono g) (hp : ∀ n : ℕ, (g n : ℝ) = p.eval (n : ℝ)) :
    0 < p.natDegree ∧ 0 < p.leadingCoeff := by
  have h01 : (g 0 : ℝ) < g 1 := Nat.cast_lt.2 (hg Nat.zero_lt_one)
  have hd : 0 < p.natDegree := by
    by_contra h0
    obtain ⟨r, hr⟩ : ∃ r : ℝ, p = C r := ⟨_, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0)⟩
    have h2 := hp 0
    have h3 := hp 1
    rw [hr, eval_C] at h2 h3
    linarith
  refine ⟨hd, ?_⟩
  by_contra h0
  obtain ⟨N, hN⟩ := large_of_lead (q := -p) (by rw [degree_neg]; exact natDegree_pos_iff_degree_pos.1 hd)
    (by rw [leadingCoeff_neg]; linarith) 1
  have h1 := hN N le_rfl
  rw [eval_neg, ← hp] at h1
  have h2 : (0 : ℝ) ≤ g N := Nat.cast_nonneg _
  linarith

/-- A strictly monotone function that is given by a polynomial is linear, or its increments are
unbounded. -/
theorem linear_or_big (hg : StrictMono g) (hp : ∀ n : ℕ, (g n : ℝ) = p.eval (n : ℝ)) :
    (∃ c b : ℕ, 1 ≤ c ∧ ∀ y, g y = c * y + b) ∨ ∀ K, ∃ Y, ∀ y, Y ≤ y → g y + K ≤ g (y + 1) := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ[X], ∀ n : ℕ, q.eval (n : ℝ) = (g (n + 1) : ℝ) - g n := by
    refine ⟨p.comp (X + C 1) - p, fun n => ?_⟩
    rw [eval_sub, eval_comp, eval_add, eval_X, eval_C, hp, hp, Nat.cast_add, Nat.cast_one]
  by_cases hd : 0 < q.degree
  · have hl : 0 ≤ q.leadingCoeff := by
      by_contra h0
      obtain ⟨N, hN⟩ := large_of_lead (q := -q) (by rwa [degree_neg])
        (by rw [leadingCoeff_neg]; linarith) 1
      have h1 := hN N le_rfl
      rw [eval_neg, hq] at h1
      have h2 : (g N : ℝ) < g (N + 1) := Nat.cast_lt.2 (hg (Nat.lt_succ_self N))
      linarith
    refine Or.inr fun K => ?_
    obtain ⟨N, hN⟩ := large_of_lead hd hl K
    refine ⟨N, fun y hy => ?_⟩
    have h1 := hN y hy
    rw [hq] at h1
    have h2 : ((g y + K : ℕ) : ℝ) ≤ g (y + 1) := by
      rw [Nat.cast_add]
      linarith
    exact_mod_cast h2
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, q = C r := ⟨_, eq_C_of_degree_le_zero (not_lt.1 hd)⟩
    have h2 : ∀ n : ℕ, (g (n + 1) : ℝ) - g n = r := fun n => by rw [← hq n, hr, eval_C]
    have h01 := hg Nat.zero_lt_one
    refine Or.inl ⟨g 1 - g 0, g 0, by omega, fun y => ?_⟩
    induction y with
    | zero => rw [mul_zero, zero_add]
    | succ y ih =>
      have h3 := h2 y
      have h4 := h2 0
      rw [zero_add] at h4
      have h5 : ((g (y + 1) + g 0 : ℕ) : ℝ) = (g y + g 1 : ℕ) := by
        rw [Nat.cast_add, Nat.cast_add]
        linarith
      have h6 : g (y + 1) + g 0 = g y + g 1 := by exact_mod_cast h5
      rw [Nat.mul_succ]
      omega

/-- A strictly monotone function that is given by a polynomial of degree one. -/
theorem linear_of_degree_one (hg : StrictMono g) (hp : ∀ n : ℕ, (g n : ℝ) = p.eval (n : ℝ))
    (h1 : p.natDegree = 1) :
    ∃ c b : ℕ, 1 ≤ c ∧ (∀ y, g y = c * y + b) ∧ p.leadingCoeff = c := by
  obtain ⟨r, s, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one h1.le
  have h2 : ∀ n : ℕ, (g n : ℝ) = r * n + s := fun n => by
    rw [hp, eval_add, eval_mul, eval_C, eval_X, eval_C]
  have hr : (C r * X + C s : ℝ[X]).leadingCoeff = r := by
    rw [leadingCoeff, h1, coeff_add, coeff_C_mul, coeff_X_one, coeff_C_succ, mul_one, add_zero]
  rcases linear_or_big hg hp with ⟨c, b, hc, h3⟩ | h3
  · refine ⟨c, b, hc, h3, ?_⟩
    have h4 := h2 0
    have h5 := h2 1
    rw [h3, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] at h4
    rw [h3, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at h5
    rw [hr]
    linarith
  · obtain ⟨K, hK⟩ := exists_nat_gt r
    obtain ⟨Y, hY⟩ := h3 K
    have h4 : ((g Y + K : ℕ) : ℝ) ≤ g (Y + 1) := Nat.cast_le.2 (hY Y le_rfl)
    rw [Nat.cast_add, h2, h2, Nat.cast_add, Nat.cast_one] at h4
    exact absurd h4 (not_le.2 (by linarith))

/-- The polynomial of a word. -/
noncomputable def wpoly (p : ℕ → ℝ[X]) : List ℕ → ℝ[X]
  | [] => X
  | a :: w => (p a).comp (wpoly p w)

theorem wpoly_eval {f : ℕ → ℕ → ℕ} {p : ℕ → ℝ[X]} (hp : ∀ a, ∀ n : ℕ, (f a n : ℝ) = (p a).eval (n : ℝ))
    (w : List ℕ) (n : ℕ) : (wval f w n : ℝ) = (wpoly p w).eval (n : ℝ) := by
  induction w with
  | nil => exact eval_X.symm
  | cons a w ih =>
    show (f a (wval f w n) : ℝ) = ((p a).comp (wpoly p w)).eval (n : ℝ)
    rw [hp, ih, eval_comp]

theorem wpoly_natDegree (p : ℕ → ℝ[X]) (w : List ℕ) :
    (wpoly p w).natDegree = (w.map fun a => (p a).natDegree).prod := by
  induction w with
  | nil => exact natDegree_X
  | cons a w ih =>
    show ((p a).comp (wpoly p w)).natDegree = _
    rw [natDegree_comp, ih, List.map_cons, List.prod_cons]

theorem wpoly_lead {p : ℕ → ℝ[X]} (hd : ∀ a, 0 < (p a).natDegree) {L : Finset ℕ} (w : List ℕ)
    (hL : ∀ x ∈ w, x ∈ L) : (wpoly p w).leadingCoeff =
      ∏ l ∈ L, (p l).leadingCoeff ^ pre (fun a => (p a).natDegree) l w := by
  induction w with
  | nil =>
    show (X : ℝ[X]).leadingCoeff = ∏ l ∈ L, (p l).leadingCoeff ^ 0
    rw [leadingCoeff_X]
    exact (Finset.prod_eq_one fun l _ => pow_zero _).symm
  | cons a w ih =>
    have h0 : (wpoly p w).natDegree ≠ 0 := by
      rw [wpoly_natDegree]
      exact (prod_pos_map hd w).ne'
    show ((p a).comp (wpoly p w)).leadingCoeff = _
    rw [leadingCoeff_comp h0, ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]
    have h1 : ∀ l ∈ L, (p l).leadingCoeff ^ pre (fun a => (p a).natDegree) l (a :: w) =
        ((p l).leadingCoeff ^ pre (fun a => (p a).natDegree) l w) ^ (p a).natDegree *
          if a = l then (p l).leadingCoeff else 1 := fun l _ => by
      rw [pre_cons, pow_add, mul_comm (p a).natDegree, pow_mul]
      split_ifs
      · rw [pow_one]
      · rw [pow_zero]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_ite_eq,
      if_pos (hL a List.mem_cons_self), mul_comm]

theorem exists_lt_of_degree {P Q : ℝ[X]} (hQ : 0 < Q.leadingCoeff) (h : P.natDegree < Q.natDegree) :
    ∃ n : ℕ, P.eval (n : ℝ) < Q.eval (n : ℝ) := by
  have h1 : P.degree < Q.degree := degree_lt_degree h
  obtain ⟨N, hN⟩ := large_of_lead (q := Q - P)
    (by rw [degree_sub_eq_left_of_degree_lt h1]; exact natDegree_pos_iff_degree_pos.1 (by omega))
    (by rw [leadingCoeff_sub_of_degree_lt h1]; exact hQ.le) 1
  have h2 := hN N le_rfl
  rw [eval_sub] at h2
  exact ⟨N, by linarith⟩

theorem exists_lt_of_lead {P Q : ℝ[X]} (hd : P.natDegree = Q.natDegree) (h0 : 0 < Q.natDegree)
    (h : P.leadingCoeff < Q.leadingCoeff) : ∃ n : ℕ, P.eval (n : ℝ) < Q.eval (n : ℝ) := by
  have h1 : (Q - P).coeff Q.natDegree = Q.leadingCoeff - P.leadingCoeff := by
    rw [coeff_sub, leadingCoeff, leadingCoeff, hd]
  have h2 : (Q - P).natDegree = Q.natDegree := by
    refine le_antisymm ((natDegree_sub_le Q P).trans (max_le le_rfl hd.le)) (le_natDegree_of_ne_zero ?_)
    rw [h1]
    exact (sub_pos.2 h).ne'
  obtain ⟨N, hN⟩ := large_of_lead (q := Q - P)
    (natDegree_pos_iff_degree_pos.1 (by rw [h2]; exact h0))
    (by rw [leadingCoeff, h2, h1]; linarith) 1
  have h3 := hN N le_rfl
  rw [eval_sub] at h3
  exact ⟨N, by linarith⟩

end Polynomials

/-! ## No polynomials without a tie -/

section Necessity

/-- If no linear functions orient the rule `u -> v` and there is no tie, no strictly monotone
functions that are given by polynomials with real coefficients orient it. -/
theorem not_polyOriented {u v : List ℕ} (h1 : ∀ a, u.count a ≤ v.count a)
    (h2 : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, pre m a u ≤ pre m a v)
    (h3 : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, u.count a < v.count a → pre m a u < pre m a v)
    {f : ℕ → ℕ → ℕ} (hf : ∀ a, StrictMono (f a)) (hp : ∀ a, IsPoly (f a)) :
    ∃ x, wval f u x ≤ wval f v x := by
  classical
  choose p hp using hp
  have hal := al_of_le h1 h2
  have fac := fun a => poly_facts (hf a) (hp a)
  have hd : ∀ a, 0 < (p a).natDegree := fun a => (fac a).1
  have back : (∃ n : ℕ, (wpoly p u).eval (n : ℝ) < (wpoly p v).eval (n : ℝ)) →
      ∃ x, wval f u x ≤ wval f v x := by
    rintro ⟨n, hn⟩
    rw [← wpoly_eval hp, ← wpoly_eval hp] at hn
    exact ⟨n, (Nat.cast_lt.1 hn).le⟩
  have hLu : ∀ x ∈ u, x ∈ (u ++ v).toFinset := fun x hx => List.mem_toFinset.2 (List.mem_append_left _ hx)
  have hLv : ∀ x ∈ v, x ∈ (u ++ v).toFinset := fun x hx => List.mem_toFinset.2 (List.mem_append_right _ hx)
  have hdeg := prod_diff (fun a => (p a).natDegree) h1
  have hpu : 0 < (u.map fun a => (p a).natDegree).prod := prod_pos_map hd u
  by_cases hA : ∀ a, u.count a < v.count a → (p a).natDegree = 1
  · have h4 : ((v.diff u).map fun a => (p a).natDegree).prod = 1 := by
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have h5 := List.count_pos_iff.2 hz
      rw [List.count_diff] at h5
      exact hA z (by omega)
    rw [h4, mul_one] at hdeg
    have hlin := fun a ha => linear_of_degree_one (hf a) (hp a) (hA a ha)
    by_cases hc : ∃ a, u.count a < v.count a ∧ (1 : ℝ) < (p a).leadingCoeff
    · obtain ⟨a, ha, hca⟩ := hc
      refine back (exists_lt_of_lead (by rw [wpoly_natDegree, wpoly_natDegree, hdeg])
        (by rw [wpoly_natDegree, hdeg]; exact hpu) ?_)
      rw [wpoly_lead hd u hLu, wpoly_lead hd v hLv]
      have h5 : ∀ l, u.count l < v.count l → (1 : ℝ) ≤ (p l).leadingCoeff := fun l hl => by
        obtain ⟨c, b, h6, _, h7⟩ := hlin l hl
        rw [h7]
        exact_mod_cast h6
      refine Finset.prod_lt_prod (fun l _ => pow_pos (fac l).2 _) (fun l _ => ?_)
        ⟨a, hLv a (List.count_pos_iff.1 (by omega)), pow_lt_pow_right₀ hca (h3 _ hd hA a ha)⟩
      by_cases hl : u.count l < v.count l
      · exact pow_le_pow_right₀ (h5 l hl) (h2 _ hd hA l)
      · rw [hal.pre_eq (m := fun a => (p a).natDegree) hA hl]
    · push_neg at hc
      have h5 : ∀ a, u.count a < v.count a → ∀ y, f a y = y + f a 0 := fun a ha y => by
        obtain ⟨c, b, h6, h7, h8⟩ := hlin a ha
        have h9 := hc a ha
        rw [h8] at h9
        have h10 : c ≤ 1 := by exact_mod_cast h9
        have h11 : c = 1 := le_antisymm h10 h6
        rw [h7, h7 0, h11, one_mul, mul_zero, zero_add]
      let k : ℕ → ℕ → ℕ := fun M z => if u.count z < v.count z then 1 else
        if h : ∃ c b, 1 ≤ c ∧ ∀ y, f z y = c * y + b then h.choose else M
      let g : ℕ → ℕ := fun a => if u.count a < v.count a then f a 0 else 0
      have hk1 : ∀ M a, u.count a < v.count a → k M a = 1 := fun M a ha => if_pos ha
      have hk : ∀ M, 1 ≤ M → ∀ z, 1 ≤ k M z := fun M hM z => by
        show 1 ≤ if u.count z < v.count z then 1 else
          if h : ∃ c b, 1 ≤ c ∧ ∀ y, f z y = c * y + b then h.choose else M
        split_ifs with h6 h7
        · exact le_rfl
        · exact h7.choose_spec.choose_spec.1
        · exact hM
      have hle : ∀ M, 1 ≤ M → linVal (k M) g u 0 ≤ linVal (k M) g v 0 := fun M hM => by
        rw [linVal_zero _ _ u hLu, linVal_zero _ _ v hLv]
        exact Finset.sum_le_sum fun l _ => Nat.mul_le_mul_left _ (h2 _ (hk M hM) (hk1 M) l)
      have hkz : ∀ z, ¬ u.count z < v.count z → (∃ c b, 1 ≤ c ∧ (∀ y, f z y = c * y + b) ∧ ∀ M, k M z = c) ∨
          ((∀ K, ∃ Y, ∀ y, Y ≤ y → f z y + K ≤ f z (y + 1)) ∧ ∀ M, k M z = M) := fun z hz => by
        by_cases h6 : ∃ c b, 1 ≤ c ∧ ∀ y, f z y = c * y + b
        · refine Or.inl ⟨h6.choose, h6.choose_spec.choose, h6.choose_spec.choose_spec.1,
            h6.choose_spec.choose_spec.2, fun M => ?_⟩
          show (if u.count z < v.count z then 1 else
            if h : ∃ c b, 1 ≤ c ∧ ∀ y, f z y = c * y + b then h.choose else M) = _
          rw [if_neg hz, dif_pos h6]
        · refine Or.inr ⟨(linear_or_big (hf z) (hp z)).resolve_left h6, fun M => ?_⟩
          show (if u.count z < v.count z then 1 else
            if h : ∃ c b, 1 ≤ c ∧ ∀ y, f z y = c * y + b then h.choose else M) = _
          rw [if_neg hz, dif_neg h6]
      rcases shift_states (e := fun a => f a 0) (g := g) (k := k) hf h5 hk1 hkz
        (fun a ha => if_pos ha) (fun z hz => if_neg hz) hal with ⟨q, r, h6, h7⟩ | ⟨h6, _⟩ | ⟨_, h7⟩
      · have h8 := hle 1 le_rfl
        have h9 := h7 1
        have h10 := h6 0
        exact ⟨0, by omega⟩
      · obtain ⟨Y, hY⟩ := h6 0
        exact ⟨Y, hY Y le_rfl⟩
      · obtain ⟨Y, hY⟩ := h7 1
        have h8 := hY (max Y 1) (le_max_left _ _)
        have h9 := hle (max Y 1) (le_max_right _ _)
        exact absurd (h8.trans h9) (Nat.not_succ_le_self _)
  · push_neg at hA
    obtain ⟨a, ha, hda⟩ := hA
    refine back (exists_lt_of_degree ?_ ?_)
    · rw [wpoly_lead hd v hLv]
      exact Finset.prod_pos fun l _ => pow_pos (fac l).2 _
    · rw [wpoly_natDegree, wpoly_natDegree, hdeg]
      have h4 : a ∈ v.diff u := List.count_pos_iff.1 (by rw [List.count_diff]; omega)
      have h5 : (p a).natDegree ∣ ((v.diff u).map fun a => (p a).natDegree).prod :=
        List.dvd_prod (List.mem_map_of_mem h4)
      have h6 := Nat.le_of_dvd (prod_pos_map hd _) h5
      have h7 := hd a
      exact lt_mul_of_one_lt_right hpu (by omega)

end Necessity

/-! ## Polynomials from a tie -/

section Sufficiency

variable {A : ℕ → Prop} [DecidablePred A]

/-- The functions for a tie at the letter `a`: a multiple for `a`, the identity for the other letters of `A`
and a power of a shift for each remaining letter. -/
def tieFun (A : ℕ → Prop) [DecidablePred A] (a c s : ℕ) (m : ℕ → ℕ) (x y : ℕ) : ℕ :=
  if x = a then c * y else if A x then y else (y + s) ^ m x

/-- The numbers that are one on `A` and `M` elsewhere. -/
def flatNum (A : ℕ → Prop) [DecidablePred A] (M x : ℕ) : ℕ := if A x then 1 else M

theorem pow_add_le {X σ D : ℕ} (hσ : 1 ≤ σ) (hD : 1 ≤ D) : X ^ D + σ ≤ (X + σ) ^ D := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  rw [pow_succ, pow_succ, mul_add]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)) ?_
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))

/-- The three states of the construction for two words with the same letters outside `A`. -/
theorem tie_states {a c N : ℕ} {m : ℕ → ℕ} (ha : A a) (hc : 2 ≤ c) (hm : ∀ x, 1 ≤ m x)
    (hmA : ∀ x, A x → m x = 1) {u v : List ℕ} (h : Al A u v) (hN : v.count a ≤ N) :
    (∃ (I : ℕ → ℕ) (p q : ℕ), q ≤ v.count a ∧ (∀ x, wval (tieFun A a c (c ^ N) m) u x = c ^ p * I x) ∧
      (∀ x, wval (tieFun A a c (c ^ N) m) v x = c ^ q * I x) ∧
      ∀ m' : ℕ → ℕ, (∀ x, A x → m' x = 1) → pre m' a u + q = pre m' a v + p) ∨
    (∃ (I : ℕ → ℕ) (σ q r D p' q' : ℕ), 1 ≤ σ ∧ c ^ N = σ * c ^ q ∧ q ≤ q' ∧ 1 ≤ D ∧ r ≤ v.length ∧
      (∀ x, c ^ p' * (I x + c * σ) ^ D ≤ wval (tieFun A a c (c ^ N) m) u x) ∧
      (∀ x, wval (tieFun A a c (c ^ N) m) v x ≤ c ^ q' * (I x + r * σ) ^ D) ∧
      pre m a u + q' = pre m a v + p') ∨
    FarBelow (fun M => pre (flatNum A M) a v) fun M => pre (flatNum A M) a u := by
  have hc0 : 0 < c := by omega
  have fa : ∀ y, tieFun A a c (c ^ N) m a y = c * y := fun y => if_pos rfl
  have fb : ∀ b, A b → ¬ b = a → ∀ y, tieFun A a c (c ^ N) m b y = y := fun b hb hne y => by
    show (if b = a then _ else if A b then y else _) = y
    rw [if_neg hne, if_pos hb]
  have fz : ∀ z, ¬ A z → ∀ y, tieFun A a c (c ^ N) m z y = (y + c ^ N) ^ m z := fun z hz y => by
    have hne : ¬ z = a := by
      rintro rfl
      exact hz ha
    show (if z = a then _ else if A z then y else _) = _
    rw [if_neg hne, if_neg hz]
  have pa : ∀ (m' : ℕ → ℕ), (∀ x, A x → m' x = 1) → ∀ w : List ℕ, pre m' a (a :: w) = pre m' a w + 1 :=
    fun m' h' w => by rw [pre_cons, h' a ha, one_mul, if_pos rfl]
  have pb : ∀ (m' : ℕ → ℕ), (∀ x, A x → m' x = 1) → ∀ b, A b → ¬ b = a → ∀ w : List ℕ,
      pre m' a (b :: w) = pre m' a w := fun m' h' b hb hne w => by
    rw [pre_cons, h' b hb, one_mul, if_neg hne, add_zero]
  have pz : ∀ (m' : ℕ → ℕ) z, ¬ A z → ∀ w : List ℕ, pre m' a (z :: w) = m' z * pre m' a w :=
    fun m' z hz w => by
    have hne : ¬ z = a := by
      rintro rfl
      exact hz ha
    rw [pre_cons, if_neg hne, add_zero]
  have hflat : ∀ M x, A x → flatNum A M x = 1 := fun M x hx => if_pos hx
  induction h with
  | nil => exact Or.inl ⟨fun x => x, 0, 0, Nat.zero_le _, fun x => by rw [pow_zero, one_mul]; rfl,
      fun x => by rw [pow_zero, one_mul]; rfl, fun _ _ => rfl⟩
  | @left b u v hb _ ih =>
    by_cases hba : b = a
    · subst hba
      rcases ih hN with ⟨I, p, q, h1, h2, h3, h4⟩ | ⟨I, σ, q, r, D, p', q', h1, h2, h3, h4, h5, h6, h7, h8⟩ | h1
      · refine Or.inl ⟨I, p + 1, q, h1, fun x => ?_, h3, fun m' h' => ?_⟩
        · show tieFun A b c (c ^ N) m b _ = _
          rw [fa, h2, pow_succ, mul_comm (c ^ p) c, mul_assoc]
        · have := h4 m' h'
          rw [pa m' h']
          omega
      · refine Or.inr (Or.inl ⟨I, σ, q, r, D, p' + 1, q', h1, h2, h3, h4, h5, fun x => ?_, h7, ?_⟩)
        · show _ ≤ tieFun A b c (c ^ N) m b _
          rw [fa, pow_succ, mul_comm (c ^ p') c, mul_assoc]
          exact Nat.mul_le_mul_left _ (h6 x)
        · rw [pa m hmA]
          omega
      · refine Or.inr (Or.inr ?_)
        have := h1.add_right 1
        rwa [show (fun M => pre (flatNum A M) b (b :: u)) = fun M => pre (flatNum A M) b u + 1 from
          funext fun M => pa _ (hflat M) u]
    · have e1 : ∀ x, wval (tieFun A a c (c ^ N) m) (b :: u) x = wval (tieFun A a c (c ^ N) m) u x :=
        fun x => fb b hb hba _
      rcases ih hN with ⟨I, p, q, h1, h2, h3, h4⟩ | ⟨I, σ, q, r, D, p', q', h1, h2, h3, h4, h5, h6, h7, h8⟩ | h1
      · exact Or.inl ⟨I, p, q, h1, fun x => (e1 x).trans (h2 x), h3, fun m' h' => by
          rw [pb m' h' b hb hba]
          exact h4 m' h'⟩
      · exact Or.inr (Or.inl ⟨I, σ, q, r, D, p', q', h1, h2, h3, h4, h5, fun x => (h6 x).trans (e1 x).ge, h7, by
          rw [pb m hmA b hb hba]
          exact h8⟩)
      · refine Or.inr (Or.inr ?_)
        rwa [show (fun M => pre (flatNum A M) a (b :: u)) = fun M => pre (flatNum A M) a u from
          funext fun M => pb _ (hflat M) b hb hba u]
  | @right b u v hb _ ih =>
    by_cases hba : b = a
    · subst hba
      have hcount : (b :: v).count b = v.count b + 1 := List.count_cons_self
      rcases ih (by omega) with
        ⟨I, p, q, h1, h2, h3, h4⟩ | ⟨I, σ, q, r, D, p', q', h1, h2, h3, h4, h5, h6, h7, h8⟩ | h1
      · refine Or.inl ⟨I, p, q + 1, by omega, h2, fun x => ?_, fun m' h' => ?_⟩
        · show tieFun A b c (c ^ N) m b _ = _
          rw [fa, h3, pow_succ, mul_comm (c ^ q) c, mul_assoc]
        · have := h4 m' h'
          rw [pa m' h']
          omega
      · refine Or.inr (Or.inl ⟨I, σ, q, r, D, p', q' + 1, h1, h2, by omega, h4, ?_, h6, fun x => ?_, ?_⟩)
        · rw [List.length_cons]
          omega
        · show tieFun A b c (c ^ N) m b _ ≤ _
          rw [fa, pow_succ, mul_comm (c ^ q') c, mul_assoc]
          exact Nat.mul_le_mul_left _ (h7 x)
        · rw [pa m hmA]
          omega
      · refine Or.inr (Or.inr ?_)
        have := h1.add_left 1
        rwa [show (fun M => pre (flatNum A M) b (b :: v)) = fun M => pre (flatNum A M) b v + 1 from
          funext fun M => pa _ (hflat M) v]
    · have e1 : ∀ x, wval (tieFun A a c (c ^ N) m) (b :: v) x = wval (tieFun A a c (c ^ N) m) v x :=
        fun x => fb b hb hba _
      have hcount : (b :: v).count a = v.count a := List.count_cons_of_ne hba
      rcases ih (by omega) with
        ⟨I, p, q, h1, h2, h3, h4⟩ | ⟨I, σ, q, r, D, p', q', h1, h2, h3, h4, h5, h6, h7, h8⟩ | h1
      · exact Or.inl ⟨I, p, q, by omega, h2, fun x => (e1 x).trans (h3 x), fun m' h' => by
          rw [pb m' h' b hb hba]
          exact h4 m' h'⟩
      · exact Or.inr (Or.inl ⟨I, σ, q, r, D, p', q', h1, h2, h3, h4, by rw [List.length_cons]; omega, h6,
          fun x => (e1 x).le.trans (h7 x), by
          rw [pb m hmA b hb hba]
          exact h8⟩)
      · refine Or.inr (Or.inr ?_)
        rwa [show (fun M => pre (flatNum A M) a (b :: v)) = fun M => pre (flatNum A M) a v from
          funext fun M => pb _ (hflat M) b hb hba v]
  | @both z u v hz _ ih =>
    have hza : ¬ z = a := by
      rintro rfl
      exact hz ha
    have hcount : (z :: v).count a = v.count a := List.count_cons_of_ne hza
    have e1 : ∀ (w : List ℕ) x, wval (tieFun A a c (c ^ N) m) (z :: w) x =
        (wval (tieFun A a c (c ^ N) m) w x + c ^ N) ^ m z := fun w x => fz z hz _
    have hflatz : ∀ w : List ℕ, (fun M => pre (flatNum A M) a (z :: w)) = fun M => M * pre (flatNum A M) a w :=
      fun w => funext fun M => by
        rw [pz _ z hz, show flatNum A M z = M from if_neg hz]
    rcases ih (by omega) with
      ⟨I, p, q, h1, h2, h3, h4⟩ | ⟨I, σ, q, r, D, p', q', h1, h2, h3, h4, h5, h6, h7, h8⟩ | h1
    · rcases lt_trichotomy p q with hpq | rfl | hpq
      · -- the word `u` has fewer places of `a` in the innermost region with a difference
        have hqN : q ≤ N := h1.trans (by omega)
        refine Or.inr (Or.inl ⟨I, c ^ (N - q), q, 1, m z, p * m z, q * m z, Nat.pow_pos hc0, ?_, ?_, hm z, ?_,
          fun x => ?_, fun x => ?_, ?_⟩)
        · rw [← pow_add, Nat.sub_add_cancel hqN]
        · exact Nat.le_mul_of_pos_right _ (hm z)
        · rw [List.length_cons]
          omega
        · rw [e1, h2, pow_mul, ← mul_pow]
          refine Nat.pow_le_pow_left ?_ _
          rw [mul_add]
          refine Nat.add_le_add_left ?_ _
          rw [← pow_succ', ← pow_add]
          exact Nat.pow_le_pow_right hc0 (by omega)
        · rw [e1, h3, pow_mul, ← mul_pow, one_mul, mul_add, ← pow_add, Nat.add_sub_cancel' hqN]
        · have := congrArg (fun n => m z * n) (h4 m hmA)
          simp only [mul_add] at this
          rw [pz m z hz, pz m z hz, mul_comm q, mul_comm p]
          exact this
      · refine Or.inl ⟨fun x => wval (tieFun A a c (c ^ N) m) (z :: u) x, 0, 0, Nat.zero_le _,
          fun x => by rw [pow_zero, one_mul], fun x => ?_, fun m' h' => ?_⟩
        · show wval (tieFun A a c (c ^ N) m) (z :: v) x = c ^ 0 * wval (tieFun A a c (c ^ N) m) (z :: u) x
          rw [pow_zero, one_mul, e1, e1, h2, h3]
        · rw [pz m' z hz, pz m' z hz, Nat.add_right_cancel (h4 m' h')]
      · refine Or.inr (Or.inr ?_)
        rw [hflatz u, hflatz v]
        exact farBelow_mul_self fun M => by
          have := h4 (flatNum A M) (hflat M)
          omega
    · refine Or.inr (Or.inl ⟨I, σ, q, r + 1, D * m z, p' * m z, q' * m z, h1, h2, ?_, ?_, ?_, fun x => ?_,
        fun x => ?_, ?_⟩)
      · exact h3.trans (Nat.le_mul_of_pos_right _ (hm z))
      · exact Nat.mul_pos h4 (hm z)
      · rw [List.length_cons]
        omega
      · rw [e1, pow_mul, pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left ((h6 x).trans (Nat.le_add_right _ _)) _
      · rw [e1, pow_mul, pow_mul, ← mul_pow]
        refine Nat.pow_le_pow_left ?_ _
        calc wval (tieFun A a c (c ^ N) m) v x + c ^ N
            ≤ c ^ q' * (I x + r * σ) ^ D + c ^ q' * σ := by
              refine Nat.add_le_add (h7 x) ?_
              rw [h2, mul_comm]
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hc0 h3)
          _ = c ^ q' * ((I x + r * σ) ^ D + σ) := (mul_add _ _ _).symm
          _ ≤ c ^ q' * (I x + r * σ + σ) ^ D := Nat.mul_le_mul_left _ (pow_add_le h1 h4)
          _ = c ^ q' * (I x + (r + 1) * σ) ^ D := by rw [add_mul, one_mul, add_assoc]
      · have := congrArg (fun n => m z * n) h8
        simp only [mul_add] at this
        rw [pz m z hz, pz m z hz, mul_comm q', mul_comm p']
        exact this
    · refine Or.inr (Or.inr ?_)
      rw [hflatz u, hflatz v]
      exact h1.mul fun M hM => hM

/-- Strictly monotone polynomials with natural coefficients lower the value of the left side of every
rule. -/
def NatPolyOriented (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ p : ℕ → ℕ[X], (∀ a, StrictMono fun n => (p a).eval n) ∧
    ∀ ρ ∈ rs, ∀ x, wval (fun a n => (p a).eval n) ρ.2 x < wval (fun a n => (p a).eval n) ρ.1 x

/-- Strictly monotone functions on the natural numbers that are given by polynomials with real coefficients
lower the value of the left side of every rule. -/
def PolyOriented (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ f : ℕ → ℕ → ℕ, (∀ a, StrictMono (f a) ∧ IsPoly (f a)) ∧ ∀ ρ ∈ rs, ∀ x, wval f ρ.2 x < wval f ρ.1 x

theorem polyOriented_of_nat {rs : List (List ℕ × List ℕ)} (h : NatPolyOriented rs) : PolyOriented rs := by
  obtain ⟨p, h1, h2⟩ := h
  refine ⟨fun a n => (p a).eval n, fun a => ⟨h1 a, (p a).map (Nat.castRingHom ℝ), fun n => ?_⟩, h2⟩
  exact (eval_natCast_map (Nat.castRingHom ℝ) (p a) n).symm

theorem natPoly_of_linear {rs : List (List ℕ × List ℕ)} (h : LinOriented rs) : NatPolyOriented rs := by
  obtain ⟨m, c, hm, h⟩ := h
  have h1 : (fun a n => (C (m a) * X + C (c a) : ℕ[X]).eval n) = fun a y => m a * y + c a :=
    funext fun a => funext fun n => by rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
  refine ⟨fun a => C (m a) * X + C (c a), fun a => ?_, fun ρ hρ x => ?_⟩
  · rw [show (fun n => (C (m a) * X + C (c a) : ℕ[X]).eval n) = fun y => m a * y + c a from congrFun h1 a]
    exact fun x y hxy => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hxy (hm a)) _
  · rw [h1, wval_linear, wval_linear]
    exact h ρ hρ x

/-- A tie at a letter with more places in `v` gives strictly monotone polynomials with natural
coefficients that orient the rule `u -> v`. -/
theorem natPoly_of_tie {u v : List ℕ} (h1 : ∀ a, u.count a ≤ v.count a)
    (h2 : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, pre m a u ≤ pre m a v)
    {m : ℕ → ℕ} (hm : ∀ x, 1 ≤ m x) (hmA : ∀ x, u.count x < v.count x → m x = 1) {a : ℕ}
    (ha : u.count a < v.count a) (h : pre m a u = pre m a v) : NatPolyOriented [(u, v)] := by
  have hlen : 1 ≤ v.length := (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt ha)).trans List.count_le_length
  let c := v.length + 1
  have hc : 2 ≤ c := Nat.succ_le_succ hlen
  let A : ℕ → Prop := fun x => u.count x < v.count x
  let p : ℕ → ℕ[X] := fun x => if x = a then C c * X else if A x then X else (X + C (c ^ v.count a)) ^ m x
  have hp : (fun x n => (p x).eval n) = tieFun A a c (c ^ v.count a) m := by
    funext x n
    show (if x = a then C c * X else if A x then X else (X + C (c ^ v.count a)) ^ m x : ℕ[X]).eval n =
      if x = a then c * n else if A x then n else (n + c ^ v.count a) ^ m x
    split_ifs
    · rw [eval_mul, eval_C, eval_X]
    · exact eval_X
    · rw [eval_pow, eval_add, eval_X, eval_C]
  refine ⟨p, fun x => ?_, fun ρ hρ x => ?_⟩
  · rw [show (fun n => (p x).eval n) = tieFun A a c (c ^ v.count a) m x from congrFun hp x]
    intro y z hyz
    show (if x = a then c * y else if A x then y else (y + c ^ v.count a) ^ m x) <
      if x = a then c * z else if A x then z else (z + c ^ v.count a) ^ m x
    split_ifs
    · exact Nat.mul_lt_mul_of_pos_left hyz (by omega)
    · exact hyz
    · exact Nat.pow_lt_pow_left (Nat.add_lt_add_right hyz _) (Nat.one_le_iff_ne_zero.1 (hm x))
  · rw [List.mem_singleton] at hρ
    subst hρ
    rw [hp]
    rcases tie_states (A := A) (N := v.count a) ha hc hm hmA (al_of_le h1 h2) le_rfl with
      ⟨I, q, r, _, _, _, h6⟩ | ⟨I, σ, q, r, D, p', q', h3, _, _, h4, h5, h6, h7, h8⟩ | h3
    · have h7 := h6 m hmA
      have h8 := h6 (fun _ => 1) fun _ _ => rfl
      rw [pre_one, pre_one] at h8
      omega
    · have h9 : q' = p' := by omega
      subst h9
      refine (h7 x).trans_lt (lt_of_lt_of_le ?_ (h6 x))
      refine Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ?_ (Nat.one_le_iff_ne_zero.1 h4))
        (Nat.pow_pos (by omega))
      exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le h5) h3) _
    · obtain ⟨M, hM⟩ := h3 1
      have h4 := hM (max M 1) (le_max_left _ _)
      have h5 := h2 (flatNum A (max M 1)) (fun x => by
        show 1 ≤ if A x then 1 else max M 1
        split_ifs
        · exact le_rfl
        · exact le_max_right _ _) (fun x hx => if_pos hx) a
      exact absurd (h4.trans h5) (Nat.not_succ_le_self _)

end Sufficiency

/-! ## The decision for one rule -/

section PolyDecision

/-- The condition of the linear case fails: comparisons of numbers of places and of sums. -/
theorem le_of_not_linear {u v : List ℕ} (h : ¬ LinOriented [(u, v)]) : (∀ a, u.count a ≤ v.count a) ∧
    ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, pre m a u ≤ pre m a v := by
  rw [oneRule_iff, not_or] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun a => ?_, fun m hm hmA a => ?_⟩
  · by_contra h3
    exact h1 ⟨a, List.count_pos_iff.1 (show 0 < u.count a by omega), not_le.1 h3⟩
  · by_contra h3
    refine h2 ⟨m, hm, hmA, a, ?_, not_le.1 h3⟩
    by_contra h4
    rw [pre_eq_zero m h4] at h3
    exact h3 (Nat.zero_le _)

/-- The rule has a tie: equal sums of prefix products for a letter with more places in the right side. -/
def Tie (ρ : List ℕ × List ℕ) : Prop :=
  ∃ m : ℕ → ℕ, (∀ x, 1 ≤ m x) ∧ (∀ x, ρ.1.count x < ρ.2.count x → m x = 1) ∧
    ∃ a, ρ.1.count a < ρ.2.count a ∧ pre m a ρ.1 = pre m a ρ.2

/-- First part. Strictly monotone polynomials orient one string rule if and only if linear functions
orient it or the rule has a tie. The equivalence holds for each class of interpretations between the
polynomials with natural coefficients and the polynomials with real coefficients. -/
theorem onePoly_iff (ρ : List ℕ × List ℕ) {T : Prop} (h1 : NatPolyOriented [ρ] → T)
    (h2 : T → PolyOriented [ρ]) : T ↔ LinOriented [ρ] ∨ Tie ρ := by
  obtain ⟨u, v⟩ := ρ
  constructor
  · intro hT
    by_contra h
    obtain ⟨h3, h4⟩ := not_or.1 h
    obtain ⟨h5, h6⟩ := le_of_not_linear h3
    obtain ⟨f, h7, h8⟩ := h2 hT
    obtain ⟨x, hx⟩ := not_polyOriented h5 h6
      (fun m hm hmA a ha => lt_of_le_of_ne (h6 m hm hmA a) fun h9 => h4 ⟨m, hm, hmA, a, ha, h9⟩)
      (fun a => (h7 a).1) fun a => (h7 a).2
    exact absurd (h8 (u, v) List.mem_cons_self x) (not_lt.2 hx)
  · intro h
    by_cases h3 : LinOriented [(u, v)]
    · exact h1 (natPoly_of_linear h3)
    · obtain ⟨m, hm, hmA, a, ha, h4⟩ := h.resolve_left h3
      obtain ⟨h5, h6⟩ := le_of_not_linear h3
      exact h1 (natPoly_of_tie h5 h6 hm hmA ha h4)

/-- The decision for polynomials: the decision for linear functions, then a finite search for a tie. -/
def decidePoly (ρ : List ℕ × List ℕ) : Bool :=
  decideRule ρ || ρ.2.any fun a => decide (ρ.1.count a < ρ.2.count a) &&
    (assigns (ruleBound (a :: ρ.1, ρ.2)) (a :: ρ.1 ++ ρ.2)).any fun m =>
      ((ρ.1 ++ ρ.2).all fun x => decide (ρ.1.count x < ρ.2.count x → m x = 1)) &&
        decide (pre m a ρ.2 ≤ pre m a ρ.1)

/-- Second part. The function `decidePoly` decides if strictly monotone polynomials over the natural
numbers orient one string rewriting rule. -/
theorem decide_onePoly (ρ : List ℕ × List ℕ) {T : Prop} (h1 : NatPolyOriented [ρ] → T)
    (h2 : T → PolyOriented [ρ]) : decidePoly ρ = true ↔ T := by
  rw [onePoly_iff ρ h1 h2]
  unfold decidePoly
  rw [Bool.or_eq_true, decide_oneRule]
  by_cases hlin : LinOriented [ρ]
  · exact ⟨fun _ => Or.inl hlin, fun _ => Or.inl hlin⟩
  refine or_congr Iff.rfl ?_
  simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, ha, m, hm, h3, h4⟩
    have hm1 := pos_of_assigns _ m hm
    have hmA : ∀ x, ρ.1.count x < ρ.2.count x → m x = 1 := fun x hx =>
      h3 x (List.mem_append_right _ (List.count_pos_iff.1 (by omega))) hx
    exact ⟨m, hm1, hmA, a, ha, le_antisymm ((le_of_not_linear (u := ρ.1) (v := ρ.2) hlin).2 m hm1 hmA a) h4⟩
  · rintro ⟨m, hm, hmA, a, ha, h3⟩
    have h4 : pre m a (a :: ρ.1, ρ.2).2 < pre m a (a :: ρ.1, ρ.2).1 := by
      show pre m a ρ.2 < pre m a (a :: ρ.1)
      rw [pre_cons, hmA a ha, one_mul, if_pos rfl, h3]
      exact Nat.lt_succ_self _
    obtain ⟨m', h5, h6, h7, h8, h9⟩ := exists_small hm h4
    refine ⟨a, List.count_pos_iff.1 (by omega), ha, m', mem_assigns ((h5 0).trans (h6 0)) _ m' h8 h5 h6,
      fun x _ hx => h7 x (hmA x hx), ?_⟩
    change pre m' a ρ.2 < pre m' a (a :: ρ.1) at h9
    rw [pre_cons, h7 a (hmA a ha), one_mul, if_pos rfl] at h9
    exact Nat.le_of_lt_succ h9

/-- The rule `z a a a a z -> a a a a z z a`, with `a = 0` and `z = 1`, is oriented by strictly
monotone polynomials with natural coefficients and by no linear functions. -/
theorem quadratic_not_linear : NatPolyOriented [([1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1, 0])] ∧
    ¬ LinOriented [([1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1, 0])] := by
  have hlin : ¬ LinOriented [([1, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1, 0])] := by
    rw [oneRule_iff]
    rintro (⟨a, ha, h⟩ | ⟨m, hm, hmA, a, ha, h⟩)
    · revert h
      revert a
      decide
    · have h0 : m 0 = 1 := hmA 0 (by decide)
      have h1 := hm 1
      have h2 : a = 1 ∨ a = 0 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        tauto
      obtain ⟨n, hn⟩ : ∃ n, m 1 = n + 1 := ⟨m 1 - 1, by omega⟩
      rcases h2 with rfl | rfl
      · simp only [pre_cons, h0, hn] at h
        simp [pre] at h
      · simp only [pre_cons, h0, hn] at h
        simp [pre] at h
        nlinarith [sq_nonneg ((n : ℤ) - 1)]
  refine ⟨(onePoly_iff _ id polyOriented_of_nat).2 (Or.inr ⟨fun x => if x = 1 then 2 else 1, fun x => ?_,
    fun x hx => ?_, 0, by decide, by decide⟩), hlin⟩
  · show 1 ≤ if x = 1 then 2 else 1
    split_ifs <;> omega
  · show (if x = 1 then 2 else 1) = 1
    refine if_neg ?_
    rintro rfl
    revert hx
    decide

/-- If strictly monotone polynomials orient the rule `u -> v`, some letter of `u` occurs in `v` at
most as often as in `u`. -/
theorem grid_of_poly {ρ : List ℕ × List ℕ} (h : PolyOriented [ρ]) :
    ∃ b ∈ ρ.1, ρ.2.count b ≤ ρ.1.count b := by
  by_contra hno
  push_neg at hno
  have h0 : ∀ x ∈ ρ.1 ++ ρ.2, ρ.1.count x < ρ.2.count x := fun x hx => by
    by_cases hx1 : x ∈ ρ.1
    · exact hno x hx1
    · rw [List.count_eq_zero_of_not_mem hx1]
      exact List.count_pos_iff.2 ((List.mem_append.1 hx).resolve_left hx1)
  have h1 : ∀ m : ℕ → ℕ, (∀ x, ρ.1.count x < ρ.2.count x → m x = 1) →
      ∀ a, pre m a ρ.1 = ρ.1.count a ∧ pre m a ρ.2 = ρ.2.count a := fun m hm a => by
    rw [← pre_one a ρ.1, ← pre_one a ρ.2]
    exact ⟨pre_congr a fun x hx => hm x (h0 x (List.mem_append_left _ hx)),
      pre_congr a fun x hx => hm x (h0 x (List.mem_append_right _ hx))⟩
  rcases (onePoly_iff ρ polyOriented_of_nat id).1 h with h2 | ⟨m, _, hm, a, ha, h2⟩
  · rcases (oneRule_iff ρ).1 h2 with ⟨a, ha, h3⟩ | ⟨m, _, hm, a, ha, h3⟩
    · exact absurd h3 (not_lt.2 (hno a ha).le)
    · rw [(h1 m hm a).1, (h1 m hm a).2] at h3
      exact absurd h3 (not_lt.2 (hno a ha).le)
  · rw [(h1 m hm a).1, (h1 m hm a).2] at h2
    exact absurd h2 ha.ne

end PolyDecision

end ObservationBoundary.Meta.MatrixTermination
