/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.TieStringRules

set_option autoImplicit false

/-!
# Two string rules and exponential interpretations

A function that is defined by addition, multiplication and exponentiation is a polynomial for large arguments,
or it grows fast: its values grow at least geometrically, and each power of a value is at most the value at a
multiple of the argument. A letter with a fast function strengthens a difference between two arguments, and
three such letters make one value larger than each power of the other value. So the two rules of a list of
equations exclude fast functions, and an exponential interpretation of the two rules gives polynomials and a
solution of the equations.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial Filter

/-! ## Polynomials with natural coefficients -/

section NatPolynomials

theorem nat_eval_mono (q : ℕ[X]) {m n : ℕ} (h : m ≤ n) : q.eval m ≤ q.eval n := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, eval_add]
    exact Nat.add_le_add hp hq
  | monomial k a =>
    rw [eval_monomial, eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)

theorem eval_lead (q : ℕ[X]) (x : ℕ) : q.eval x = q.eraseLead.eval x + q.leadingCoeff * x ^ q.natDegree := by
  conv_lhs => rw [← q.eraseLead_add_monomial_natDegree_leadingCoeff]
  rw [eval_add, eval_monomial]

theorem lead_pos {q : ℕ[X]} (hq : 0 < q.natDegree) : 0 < q.leadingCoeff :=
  Nat.pos_of_ne_zero (leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hq))

theorem nat_eval_strict {q : ℕ[X]} (hq : 0 < q.natDegree) : StrictMono fun n => q.eval n := by
  intro m n h
  show q.eval m < q.eval n
  rw [eval_lead q m, eval_lead q n]
  exact Nat.add_lt_add_of_le_of_lt (nat_eval_mono _ h.le)
    (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h hq.ne') (lead_pos hq))

theorem nat_eval_scale (q : ℕ[X]) (B n : ℕ) :
    B * q.eval n ≤ q.eval (B * n) + B * q.eval 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, eval_add, eval_add, Nat.mul_add, Nat.mul_add]
    omega
  | monomial k a =>
    rw [eval_monomial, eval_monomial, eval_monomial]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero, pow_zero, pow_zero]
      exact Nat.le_add_left _ _
    · have h1 : B ≤ B ^ k := Nat.le_self_pow hk.ne' B
      calc B * (a * n ^ k) = a * (B * n ^ k) := by ring
        _ ≤ a * (B ^ k * n ^ k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
        _ = a * (B * n) ^ k := by rw [mul_pow]
        _ ≤ a * (B * n) ^ k + B * (a * 0 ^ k) := Nat.le_add_right _ _

theorem nat_eval_up (q : ℕ[X]) : ∃ c, ∀ n, 2 ≤ n → q.eval n ≤ n ^ c := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, hc⟩ := hp
    obtain ⟨d, hd⟩ := hq
    refine ⟨c + d + 1, fun n hn => ?_⟩
    have h1 : n ^ c ≤ n ^ (c + d) := Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
    have h2 : n ^ d ≤ n ^ (c + d) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
    have h3 := hc n hn
    have h4 := hd n hn
    have h5 : n ^ (c + d) * 2 ≤ n ^ (c + d) * n := Nat.mul_le_mul_left _ hn
    rw [eval_add, pow_succ]
    omega
  | monomial k a =>
    refine ⟨a + k, fun n hn => ?_⟩
    rw [eval_monomial, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn a))

theorem self_le_of_strictMono {g : ℕ → ℕ} (hg : StrictMono g) (n : ℕ) : n ≤ g n := by
  have h := add_le_of_strictMono hg 0 n
  rw [Nat.zero_add] at h
  omega

end NatPolynomials

/-! ## Fast functions -/

section Growth

variable {f g : ℕ → ℕ}

/-- The values do not decrease for large arguments. -/
def EvMono (f : ℕ → ℕ) : Prop := ∃ N, ∀ m n, N ≤ m → m ≤ n → f m ≤ f n

/-- The values strictly increase for large arguments. -/
def EvStrict (f : ℕ → ℕ) : Prop := ∃ N, ∀ m n, N ≤ m → m < n → f m < f n

/-- The values grow at least geometrically for large arguments. -/
def Geo (f : ℕ → ℕ) : Prop := ∃ ρ : ℝ, 1 < ρ ∧ ∀ᶠ n in atTop, ρ * f n ≤ f (n + 1)

/-- Each multiple of a value is at most the value at a multiple of the argument, for large arguments. -/
def Scl (f : ℕ → ℕ) : Prop := ∀ B : ℕ, ∃ K, 1 ≤ K ∧ ∀ᶠ n in atTop, B * f n ≤ f (K * n)

/-- Each power of a value is at most the value at a multiple of the argument, for large arguments. -/
def Pw (f : ℕ → ℕ) : Prop := ∀ k : ℕ, ∃ K, 1 ≤ K ∧ ∀ᶠ n in atTop, f n ^ k ≤ f (K * n)

/-- A fast function. -/
def Fast (f : ℕ → ℕ) : Prop := (∀ᶠ n in atTop, 1 ≤ f n) ∧ Geo f ∧ Pw f

theorem EvStrict.mono (h : EvStrict f) : EvMono f := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun m n hm hmn => ?_⟩
  rcases Nat.lt_or_eq_of_le hmn with h1 | h1
  · exact (hN m n hm h1).le
  · rw [h1]

theorem Geo.evMono (h : Geo f) : EvMono f := by
  obtain ⟨ρ, hρ, h1⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  refine ⟨N, fun m n hm hmn => ?_⟩
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have h2 := hN n (hm.trans hmn)
    have h3 : (f n : ℝ) ≤ f (n + 1) := (le_mul_of_one_le_left (Nat.cast_nonneg _) hρ.le).trans h2
    exact ih.trans (Nat.cast_le.1 h3)

theorem ev_comp {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n in atTop, P (K * n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨N, fun n hn => hN _ (hn.trans (Nat.le_mul_of_pos_left _ hK))⟩

theorem EvMono.scale (h : EvMono f) {K L : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L) :
    ∀ᶠ n in atTop, f (K * n) ≤ f (L * n) := by
  obtain ⟨N, hN⟩ := h
  exact eventually_atTop.2 ⟨N, fun n hn => hN _ _ (hn.trans (Nat.le_mul_of_pos_left _ hK))
    (Nat.mul_le_mul_right _ hKL)⟩

theorem EvMono.self (h : EvMono f) {K : ℕ} (hK : 1 ≤ K) : ∀ᶠ n in atTop, f n ≤ f (K * n) := by
  obtain ⟨N, hN⟩ := h
  exact eventually_atTop.2 ⟨N, fun n hn => hN _ _ hn (Nat.le_mul_of_pos_left _ hK)⟩

/-- A fast function exceeds each power of the argument. -/
theorem Fast.super (h : Fast f) (c : ℕ) : ∀ᶠ n in atTop, n ^ c ≤ f n := by
  obtain ⟨h1, ⟨ρ, hρ, h2⟩, _⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have key : ∀ j : ℕ, ρ ^ j ≤ f (N + j) := by
    intro j
    induction j with
    | zero =>
      rw [pow_zero, Nat.add_zero]
      exact_mod_cast (hN N le_rfl).1
    | succ j ih =>
      calc ρ ^ (j + 1) = ρ * ρ ^ j := pow_succ' _ _
        _ ≤ ρ * f (N + j) := mul_le_mul_of_nonneg_left ih hρ0.le
        _ ≤ f (N + (j + 1)) := (hN (N + j) (Nat.le_add_right _ _)).2
  have h4 := tendsto_pow_const_div_const_pow_of_one_lt c hρ
  have h5 : (0 : ℝ) < 1 / ρ ^ N := by positivity
  filter_upwards [h4.eventually (gt_mem_nhds h5), eventually_ge_atTop N] with n h6 h7
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h7
  have h9 : 0 < ρ ^ N := pow_pos hρ0 N
  rw [div_lt_div_iff₀ (pow_pos hρ0 _) h9, one_mul, pow_add, mul_comm] at h6
  have h8 : (((N + j : ℕ) : ℝ)) ^ c < ρ ^ j := lt_of_mul_lt_mul_left h6 h9.le
  exact_mod_cast h8.le.trans (key j)

theorem Fast.large (h : Fast f) (B : ℕ) : ∀ᶠ n in atTop, B ≤ f n := by
  filter_upwards [h.super 1, eventually_ge_atTop B] with n h1 h2
  rw [pow_one] at h1
  exact h2.trans h1

theorem Fast.congr (h : Fast f) (hfg : ∀ᶠ n in atTop, f n = g n) : Fast g := by
  obtain ⟨h1, ⟨ρ, hρ, h2⟩, h3⟩ := h
  have hs : ∀ᶠ n in atTop, f (n + 1) = g (n + 1) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hfg
    exact eventually_atTop.2 ⟨N, fun n hn => hN _ (hn.trans (Nat.le_succ n))⟩
  refine ⟨?_, ⟨ρ, hρ, ?_⟩, fun k => ?_⟩
  · filter_upwards [h1, hfg] with n a1 a2
    rwa [← a2]
  · filter_upwards [h2, hfg, hs] with n a1 a2 a3
    rwa [← a2, ← a3]
  · obtain ⟨K, hK, h4⟩ := h3 k
    refine ⟨K, hK, ?_⟩
    filter_upwards [h4, hfg, ev_comp hfg hK] with n a1 a2 a3
    rwa [← a2, ← a3]

theorem Fast.strict (h : Fast f) : EvStrict f := by
  obtain ⟨N1, hN1⟩ := h.2.1.evMono
  obtain ⟨h1, ⟨ρ, hρ, h2⟩, _⟩ := h
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max N1 N2, fun m n hm hmn => ?_⟩
  obtain ⟨a1, a2⟩ := hN2 m (le_of_max_le_right hm)
  have a3 : (0 : ℝ) < f m := Nat.cast_pos.2 a1
  have a4 : (f m : ℝ) < f (m + 1) := lt_of_lt_of_le (by nlinarith) a2
  exact lt_of_lt_of_le (Nat.cast_lt.1 a4) (hN1 (m + 1) n ((le_of_max_le_left hm).trans (Nat.le_succ m)) hmn)

theorem Fast.scl (h : Fast f) : Scl f := fun B => by
  obtain ⟨K, hK, h1⟩ := h.2.2 2
  refine ⟨K, hK, ?_⟩
  filter_upwards [h1, h.large B] with n a1 a2
  refine (Nat.mul_le_mul_right _ a2).trans ?_
  rwa [← sq]

theorem Fast.add_slow (hf : Fast f) (hg : EvMono g) (hle : ∀ᶠ n in atTop, g n ≤ f n) :
    Fast fun n => f n + g n := by
  have h2 := hf.large 2
  obtain ⟨h1, ⟨ρ, hρ, hg1⟩, hp⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨?_, ⟨(1 + ρ) / 2, by linarith, ?_⟩, fun k => ?_⟩
  · filter_upwards [h1] with n h
    exact h.trans (Nat.le_add_right _ _)
  · filter_upwards [hg1, hle, eventually_ge_atTop N] with n h3 h4 h5
    have h6 : (g n : ℝ) ≤ g (n + 1) := Nat.cast_le.2 (hN n (n + 1) h5 (Nat.le_succ n))
    have h7 : (g n : ℝ) ≤ f n := Nat.cast_le.2 h4
    have h8 := mul_nonneg (sub_nonneg.2 hρ.le) (sub_nonneg.2 h7)
    push_cast
    nlinarith
  · obtain ⟨K, hK, h3⟩ := hp (2 * k)
    refine ⟨K, hK, ?_⟩
    filter_upwards [h3, hle, h2] with n h4 h5 h6
    calc (f n + g n) ^ k ≤ (f n * f n) ^ k := Nat.pow_le_pow_left (by nlinarith) k
      _ = f n ^ (2 * k) := by rw [← sq, ← pow_mul]
      _ ≤ f (K * n) := h4
      _ ≤ f (K * n) + g (K * n) := Nat.le_add_right _ _

theorem Fast.add_fast (hf : Fast f) (hg : Fast g) : Fast fun n => f n + g n := by
  have h2 := hf.large 2
  have k2 := hg.large 2
  have mf := hf.2.1.evMono
  have mg := hg.2.1.evMono
  obtain ⟨h1, ⟨ρ, hρ, h3⟩, hp⟩ := hf
  obtain ⟨_, ⟨σ, hσ, k3⟩, kp⟩ := hg
  refine ⟨?_, ⟨min ρ σ, lt_min hρ hσ, ?_⟩, fun k => ?_⟩
  · filter_upwards [h1] with n h
    exact h.trans (Nat.le_add_right _ _)
  · filter_upwards [h3, k3] with n a1 a2
    have a3 : min ρ σ * f n ≤ ρ * f n := mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
    have a4 : min ρ σ * g n ≤ σ * g n := mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
    push_cast
    rw [mul_add]
    linarith
  · obtain ⟨K, hK, a1⟩ := hp (2 * k)
    obtain ⟨L, hL, a2⟩ := kp (2 * k)
    refine ⟨max K L, hK.trans (le_max_left _ _), ?_⟩
    filter_upwards [a1, a2, h2, k2, mf.scale hK (le_max_left K L), mg.scale hL (le_max_right K L)]
      with n b1 b2 b3 b4 b5 b6
    have c1 : (f n + g n) ^ k ≤ f n ^ k * g n ^ k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) k
    have c2 : f n ^ k * g n ^ k ≤ f n ^ (2 * k) + g n ^ (2 * k) := by
      rw [two_mul, pow_add, pow_add]
      rcases Nat.le_total (f n) (g n) with h | h
      · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h k)).trans (Nat.le_add_left _ _)
      · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h k)).trans (Nat.le_add_right _ _)
    show (f n + g n) ^ k ≤ f (max K L * n) + g (max K L * n)
    omega

theorem Geo.mul (hf : Geo f) (hg : EvMono g) : Geo fun n => f n * g n := by
  obtain ⟨ρ, hρ, h1⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [h1, eventually_ge_atTop N] with n h2 h3
  have h4 : (g n : ℝ) ≤ g (n + 1) := Nat.cast_le.2 (hN n (n + 1) h3 (Nat.le_succ n))
  push_cast
  calc ρ * ((f n : ℝ) * g n) = ρ * f n * g n := by ring
    _ ≤ f (n + 1) * g (n + 1) := mul_le_mul h2 h4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem Fast.mul_slow (hf : Fast f) (hg : EvMono g) (hg1 : ∀ᶠ n in atTop, 1 ≤ g n)
    (hle : ∀ᶠ n in atTop, g n ≤ f n) : Fast fun n => f n * g n := by
  refine ⟨?_, hf.2.1.mul hg, fun k => ?_⟩
  · filter_upwards [hf.1, hg1] with n h1 h2
    exact Nat.mul_pos h1 h2
  · obtain ⟨K, hK, h3⟩ := hf.2.2 (2 * k)
    refine ⟨K, hK, ?_⟩
    filter_upwards [h3, hle, ev_comp hg1 hK] with n h4 h5 h6
    calc (f n * g n) ^ k ≤ (f n * f n) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h5) k
      _ = f n ^ (2 * k) := by rw [← sq, ← pow_mul]
      _ ≤ f (K * n) := h4
      _ ≤ f (K * n) * g (K * n) := Nat.le_mul_of_pos_right _ h6

theorem Fast.mul_fast (hf : Fast f) (hg : Fast g) : Fast fun n => f n * g n := by
  have mf := hf.2.1.evMono
  have mg := hg.2.1.evMono
  refine ⟨?_, hf.2.1.mul mg, fun k => ?_⟩
  · filter_upwards [hf.1, hg.1] with n h1 h2
    exact Nat.mul_pos h1 h2
  · obtain ⟨K, hK, a1⟩ := hf.2.2 k
    obtain ⟨L, hL, a2⟩ := hg.2.2 k
    refine ⟨max K L, hK.trans (le_max_left _ _), ?_⟩
    filter_upwards [a1, a2, mf.scale hK (le_max_left K L), mg.scale hL (le_max_right K L)] with n b1 b2 b3 b4
    show (f n * g n) ^ k ≤ f (max K L * n) * g (max K L * n)
    rw [mul_pow]
    exact Nat.mul_le_mul (b1.trans b3) (b2.trans b4)

theorem Fast.pow_const (hf : Fast f) {d : ℕ} (hd : 1 ≤ d) : Fast fun n => f n ^ d := by
  obtain ⟨h1, ⟨ρ, hρ, h2⟩, hp⟩ := hf
  refine ⟨?_, ⟨ρ, hρ, ?_⟩, fun k => ?_⟩
  · filter_upwards [h1] with n h
    exact Nat.pow_pos h
  · filter_upwards [h2] with n h
    push_cast
    calc ρ * (f n : ℝ) ^ d ≤ ρ ^ d * (f n : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hρ.le (Nat.one_le_iff_ne_zero.1 hd)) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (ρ * f n) ^ d := (mul_pow _ _ _).symm
      _ ≤ (f (n + 1) : ℝ) ^ d :=
          pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hρ.le) (Nat.cast_nonneg _)) h d
  · obtain ⟨K, hK, h3⟩ := hp k
    refine ⟨K, hK, ?_⟩
    filter_upwards [h3] with n h
    show (f n ^ d) ^ k ≤ f (K * n) ^ d
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h d

theorem fast_pow (hf : EvMono f) (hf2 : ∀ᶠ n in atTop, 2 ≤ f n) (hg : EvStrict g) (hs : Scl g) :
    Fast fun n => f n ^ g n := by
  refine ⟨?_, ⟨2, one_lt_two, ?_⟩, fun k => ?_⟩
  · filter_upwards [hf2] with n h
    exact Nat.pow_pos (by omega)
  · obtain ⟨N, hN⟩ := hf
    obtain ⟨M, hM⟩ := hg
    filter_upwards [hf2, eventually_ge_atTop N, eventually_ge_atTop M] with n h1 h2 h3
    have h4 := hN n (n + 1) h2 (Nat.le_succ n)
    have h5 := hM n (n + 1) h3 (Nat.lt_succ_self n)
    have h6 : 2 * f n ^ g n ≤ f (n + 1) ^ g (n + 1) := by
      calc 2 * f n ^ g n ≤ f n * f n ^ g n := Nat.mul_le_mul_right _ h1
        _ = f n ^ (g n + 1) := (pow_succ' _ _).symm
        _ ≤ f (n + 1) ^ (g n + 1) := Nat.pow_le_pow_left h4 _
        _ ≤ f (n + 1) ^ g (n + 1) := Nat.pow_le_pow_right (by omega) h5
    exact_mod_cast h6
  · obtain ⟨K, hK, h1⟩ := hs k
    refine ⟨K, hK, ?_⟩
    filter_upwards [h1, hf.self hK, ev_comp hf2 hK] with n h2 h3 h4
    show (f n ^ g n) ^ k ≤ f (K * n) ^ g (K * n)
    rw [← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_left h3 _).trans (Nat.pow_le_pow_right (by omega) h2)

theorem cst_iff {c : ℕ} : Cst c f ↔ ∀ᶠ n in atTop, f n = c := eventually_atTop.symm

theorem Pol.evMono (h : Pol f) : EvMono f := by
  obtain ⟨q, N, hN⟩ := h
  refine ⟨N, fun m n hm hmn => ?_⟩
  rw [hN m hm, hN n (hm.trans hmn)]
  exact nat_eval_mono q hmn

/-- A polynomial is constant for large arguments, or its values strictly increase and scale. -/
theorem Pol.cases (h : Pol f) : (∃ c, Cst c f) ∨ (EvStrict f ∧ Scl f) := by
  obtain ⟨q, N, hN⟩ := h
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
  · refine Or.inl ⟨q.coeff 0, N, fun n hn => ?_⟩
    rw [hN n hn, eq_C_of_natDegree_eq_zero h0, eval_C, coeff_C_zero]
  · refine Or.inr ⟨⟨N, fun m n hm hmn => ?_⟩, fun B => ?_⟩
    · rw [hN m hm, hN n (hm.trans hmn.le)]
      exact nat_eval_strict h0 hmn
    · refine ⟨2 * (B + 1), by omega, eventually_atTop.2 ⟨max N (2 * q.eval 0), fun n hn => ?_⟩⟩
      have h1 := le_of_max_le_left hn
      have h2 := (le_of_max_le_right hn).trans (self_le_of_strictMono (nat_eval_strict h0) n)
      have h4 := nat_eval_scale q (2 * (B + 1)) n
      rw [hN n h1, hN _ (h1.trans (Nat.le_mul_of_pos_left _ (by omega)))]
      have h5 : (B + 1) * (2 * q.eval 0) ≤ (B + 1) * q.eval n := Nat.mul_le_mul_left _ h2
      have e1 : 2 * (B + 1) * q.eval n = (B + 1) * q.eval n + (B + 1) * q.eval n := by ring
      have e2 : 2 * (B + 1) * q.eval 0 = (B + 1) * (2 * q.eval 0) := by ring
      have e3 : (B + 1) * q.eval n = B * q.eval n + q.eval n := by ring
      omega

theorem Pol.up (h : Pol f) : ∃ c, ∀ᶠ n in atTop, f n ≤ n ^ c := by
  obtain ⟨q, N, hN⟩ := h
  obtain ⟨c, hc⟩ := nat_eval_up q
  refine ⟨c, eventually_atTop.2 ⟨max N 2, fun n hn => ?_⟩⟩
  rw [hN n (le_of_max_le_left hn)]
  exact hc n (le_of_max_le_right hn)

theorem Pol.le_fast (hg : Pol g) (hf : Fast f) : ∀ᶠ n in atTop, g n ≤ f n := by
  obtain ⟨c, hc⟩ := hg.up
  filter_upwards [hc, hf.super c] with n h1 h2
  exact h1.trans h2

theorem EvStrict.large (h : EvStrict f) (B : ℕ) : ∀ᶠ n in atTop, B ≤ f n := by
  obtain ⟨N, hN⟩ := h
  have key : ∀ j, j ≤ f (N + j) := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hN (N + j) (N + (j + 1)) (Nat.le_add_right _ _) (by omega)))
  refine eventually_atTop.2 ⟨N + B, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  exact (show B ≤ j by omega).trans (key j)

theorem Pol.zero_or_pos (h : Pol f) : Cst 0 f ∨ ∀ᶠ n in atTop, 1 ≤ f n := by
  rcases h.cases with ⟨c, hc⟩ | ⟨h1, _⟩
  · rcases Nat.eq_zero_or_pos c with rfl | h0
    · exact Or.inl hc
    · refine Or.inr ?_
      filter_upwards [cst_iff.1 hc] with n h2
      omega
  · exact Or.inr (h1.large 1)

/-- A function that is defined by addition, multiplication and exponentiation is a polynomial with
natural coefficients for large arguments, or it is fast. -/
theorem pol_or_fast (h : IsExp f) : Pol f ∨ Fast f := by
  induction h with
  | id => exact Or.inl ⟨X, 0, fun n _ => eval_X.symm⟩
  | const c => exact Or.inl ⟨C c, 0, fun n _ => eval_C.symm⟩
  | @add f g _ _ hf hg =>
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact Or.inl (hf.add hg)
    · refine Or.inr ((hg.add_slow hf.evMono (hf.le_fast hg)).congr (Eventually.of_forall fun n => ?_))
      exact Nat.add_comm _ _
    · exact Or.inr (hf.add_slow hg.evMono (hg.le_fast hf))
    · exact Or.inr (hf.add_fast hg)
  | @mul f g _ _ hf hg =>
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact Or.inl (hf.mul hg)
    · rcases hf.zero_or_pos with h0 | h0
      · refine Or.inl (Cst.pol (c := 0) (cst_iff.2 ?_))
        filter_upwards [cst_iff.1 h0] with n h1
        rw [h1, Nat.zero_mul]
      · refine Or.inr ((hg.mul_slow hf.evMono h0 (hf.le_fast hg)).congr (Eventually.of_forall fun n => ?_))
        exact Nat.mul_comm _ _
    · rcases hg.zero_or_pos with h0 | h0
      · refine Or.inl (Cst.pol (c := 0) (cst_iff.2 ?_))
        filter_upwards [cst_iff.1 h0] with n h1
        rw [h1, Nat.mul_zero]
      · exact Or.inr (hf.mul_slow hg.evMono h0 (hg.le_fast hf))
    · exact Or.inr (hf.mul_fast hg)
  | @pow f g _ _ hf hg =>
    -- an exponent that is constant for large arguments, or one that strictly increases and scales
    have hg' : (∃ d, Cst d g) ∨ (EvStrict g ∧ Scl g) := by
      rcases hg with hg | hg
      · exact hg.cases
      · exact Or.inr ⟨hg.strict, hg.scl⟩
    rcases hg' with ⟨d, hd⟩ | ⟨g1, g2⟩
    · have hd' := cst_iff.1 hd
      rcases hf with hf | hf
      · obtain ⟨p, N, hN⟩ := hf
        refine Or.inl ⟨p ^ d, ?_⟩
        refine eventually_atTop.1 ?_
        filter_upwards [hd', eventually_ge_atTop N] with n h1 h2
        rw [h1, hN n h2, eval_pow]
      · rcases Nat.eq_zero_or_pos d with rfl | h0
        · refine Or.inl (Cst.pol (c := 1) (cst_iff.2 ?_))
          filter_upwards [hd'] with n h1
          rw [h1, pow_zero]
        · refine Or.inr ((hf.pow_const h0).congr ?_)
          filter_upwards [hd'] with n h1
          rw [h1]
    · have base : (∃ c, c ≤ 1 ∧ Cst c f) ∨ (EvMono f ∧ ∀ᶠ n in atTop, 2 ≤ f n) := by
        rcases hf with hf | hf
        · rcases hf.cases with ⟨c, hc⟩ | ⟨h1, _⟩
          · by_cases h2 : c ≤ 1
            · exact Or.inl ⟨c, h2, hc⟩
            · refine Or.inr ⟨hf.evMono, ?_⟩
              filter_upwards [cst_iff.1 hc] with n h3
              omega
          · exact Or.inr ⟨hf.evMono, h1.large 2⟩
        · exact Or.inr ⟨hf.2.1.evMono, hf.large 2⟩
      rcases base with ⟨c, hc1, hc⟩ | ⟨h1, h2⟩
      · refine Or.inl (Cst.pol (c := c) (cst_iff.2 ?_))
        filter_upwards [cst_iff.1 hc, g1.large 1] with n h3 h4
        rw [h3]
        rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl
        · exact zero_pow (Nat.one_le_iff_ne_zero.1 h4)
        · exact one_pow _
      · exact Or.inr (fast_pow h1 h2 g1 g2)

end Growth

/-! ## Heights of words -/

section WordHeights

theorem Hgt.comp {P Q : ℕ → ℕ} {i j : ℕ} (hP : Hgt i P) (hQ : Hgt j Q) : Hgt (i + j) fun n => P (Q n) := by
  obtain ⟨⟨N1, h1⟩, ⟨c, N2, hc, h2⟩, h3⟩ := hP
  obtain ⟨⟨N4, h4⟩, ⟨d, N5, hd, h5⟩, h6⟩ := hQ
  have big : ∀ n, N4 ≤ n → n ≤ Q n := fun n hn => (self_le_tower j n).trans (h4 n hn)
  refine ⟨⟨N1 + N4, fun n hn => ?_⟩, ⟨d * c, 2 + N2 + N4 + N5, Nat.mul_pos hd hc, fun n hn => ?_⟩, fun h => ?_⟩
  · have h7 := big n (by omega)
    rw [← tower_add]
    exact ((tower_strictMono i).monotone (h4 n (by omega))).trans (h1 _ (by omega))
  · have h7 := big n (by omega)
    calc P (Q n) ≤ tower i (Q n ^ c) := h2 _ (by omega)
      _ ≤ tower i (tower j (n ^ d) ^ c) :=
          (tower_strictMono i).monotone (Nat.pow_le_pow_left (h5 n (by omega)) c)
      _ ≤ tower i (tower j ((n ^ d) ^ c)) :=
          (tower_strictMono i).monotone (pow_tower_le hc (two_le_pow (by omega) hd) j)
      _ = tower (i + j) (n ^ (d * c)) := by rw [tower_add, pow_mul]
  · obtain ⟨p, M1, m1⟩ := h3 (by omega)
    obtain ⟨q, M2, m2⟩ := h6 (by omega)
    refine ⟨p.comp q, M1 + M2 + N4, fun n hn => ?_⟩
    have h7 := big n (by omega)
    show P (Q n) = _
    rw [m1 _ (by omega), m2 n (by omega), eval_comp]

/-- Arbitrarily large inputs suffice to compare the two heights. -/
theorem Hgt.le_cofinal {F G : ℕ → ℕ} {i j : ℕ} (hF : Hgt i F) (hG : Hgt j G) (h : ∀ B, ∃ n ≥ B, F n ≤ G n) : i ≤ j := by
  by_contra hij
  obtain ⟨⟨N1, h1⟩, _, _⟩ := hF
  obtain ⟨_, ⟨c, N2, _, h2⟩, _⟩ := hG
  have hd := tendsto_pow_const_div_const_pow_of_one_lt (c+1) (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (hd.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨n, hn, hle⟩ := h (2 + N1 + N2 + B)
  have h3 : n ^ (c+1) ≤ 2 ^ n := by
    have h4 := hB n (by omega)
    rw [div_lt_one (by positivity)] at h4
    exact_mod_cast h4.le
  have h4 : tower j (2 ^ n) ≤ tower j (n ^ c) := by
    calc tower j (2 ^ n) = tower (j + 1) n := tower_add j 1 n
      _ ≤ tower i n := tower_le (by omega) n
      _ ≤ F n := h1 n (by omega)
      _ ≤ G n := hle
      _ ≤ tower j (n ^ c) := h2 n (by omega)
  have h5 : 2 ^ n ≤ n ^ c := (tower_strictMono j).le_iff_le.1 h4
  have h6 : n ^ c < n ^ (c + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self c)
  omega

/-- A function that is at most another one has at most its height. -/
theorem Hgt.le {F G : ℕ → ℕ} {i j : ℕ} (hF : Hgt i F) (hG : Hgt j G) (h : ∀ n, F n ≤ G n) : i ≤ j :=
  hF.le_cofinal hG (fun B => ⟨B, le_rfl, h B⟩)

/-- The height of a word is the sum of the heights of its letters. -/
theorem wval_height {f : ℕ → ℕ → ℕ} {k : ℕ → ℕ} (hk : ∀ a, Hgt (k a) (f a)) (w : List ℕ) :
    Hgt (w.map k).sum (wval f w) := by
  induction w with
  | nil => exact ⟨⟨0, fun _ _ => le_rfl⟩, ⟨1, 0, le_rfl, fun n _ => (pow_one n).ge⟩, fun _ => ⟨X, 0, fun n _ => eval_X.symm⟩⟩
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons]
    exact (hk a).comp ih

theorem sum_heights (k : ℕ → ℕ) (w : List ℕ) :
    (((w.map k).sum : ℕ) : ℚ) = qVal (fun _ => (1 : ℚ)) (fun a => (k a : ℚ)) w 0 := by
  induction w with
  | nil => exact Nat.cast_zero
  | cons a w ih =>
    show _ = 1 * qVal (fun _ => (1 : ℚ)) (fun a => (k a : ℚ)) w 0 + (k a : ℚ)
    rw [List.map_cons, List.sum_cons, Nat.cast_add, ih]
    ring

/-- Each rule can have a different unbounded set of comparison inputs. -/
theorem heights_zero_cofinal {E : List Eqn} (hE : Pure E) (hplus : ∃ e ∈ E, e.1 = true) {f : ℕ → ℕ → ℕ} {k : ℕ → ℕ}
    (hk : ∀ a, Hgt (k a) (f a)) (hw : ∀ ρ ∈ [tie1 E, tie2 E], ∀ B, ∃ x ≥ B, wval f ρ.2 x ≤ wval f ρ.1 x) :
    k 0 = 0 ∧ k 1 = 0 := by
  obtain ⟨u1, u2⟩ := unk_ties hE
  have A : ∀ {u v : List ℕ}, unk u = unk v → (∀ B, ∃ x ≥ B, wval f v x ≤ wval f u x) →
      qVal (fun _ => (1 : ℚ)) (low fun a => (k a : ℚ)) v 0 ≤
        qVal (fun _ => (1 : ℚ)) (low fun a => (k a : ℚ)) u 0 := fun {u v} hu hle => by
    have h1 : (((v.map k).sum : ℕ) : ℚ) ≤ (((u.map k).sum : ℕ) : ℚ) :=
      Nat.cast_le.2 ((wval_height hk v).le_cofinal (wval_height hk u) hle)
    rw [sum_heights, sum_heights, qVal_split rfl rfl v, qVal_split rfl rfl u, hu] at h1
    linarith
  rcases (tie_core (m := fun _ => (1 : ℚ)) (c := fun a => (k a : ℚ)) (fun _ => le_rfl) rfl rfl
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hE (A u1 (hw _ List.mem_cons_self))
      (A u2 (hw _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2 with ⟨h3, h4⟩ | h3
  · exact ⟨Nat.cast_eq_zero.1 h3, Nat.cast_eq_zero.1 h4⟩
  · exfalso
    obtain ⟨e, he, h5⟩ := hplus
    have h6 := h3 e he
    unfold kX kV at h6
    rw [h5, List.map_const', List.map_const', List.prod_replicate, List.prod_replicate, one_pow, one_pow,
      cond_true] at h6
    norm_num at h6

/-- The two inserted letters have the height zero. -/
theorem heights_zero {E : List Eqn} (hE : Pure E) (hplus : ∃ e ∈ E, e.1 = true) {f : ℕ → ℕ → ℕ} {k : ℕ → ℕ}
    (hk : ∀ a, Hgt (k a) (f a)) (hw : ∀ ρ ∈ [tie1 E, tie2 E], ∀ x, wval f ρ.2 x ≤ wval f ρ.1 x) :
    k 0 = 0 ∧ k 1 = 0 :=
  heights_zero_cofinal hE hplus hk (fun r hr B => ⟨B, le_rfl, hw r hr B⟩)

end WordHeights

/-! ## Levels of a difference -/

section Levels

/-- Four levels of a difference between two functions, for large arguments: a difference of one, a difference
above each number, a quotient above each number, and a value above each power. -/
def Lv : ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | 0, U, V => ∀ᶠ x in atTop, U x + 1 ≤ V x
  | 1, U, V => ∀ B, ∀ᶠ x in atTop, U x + B ≤ V x
  | 2, U, V => ∀ B, ∀ᶠ x in atTop, B * U x ≤ V x
  | _ + 3, U, V => ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x

variable {f : ℕ → ℕ} {U V W : ℕ → ℕ}

theorem Lv.right {i : ℕ} (h : Lv i U V) (hVW : ∀ x, V x ≤ W x) : Lv i U W := by
  match i, h with
  | 0, h =>
    filter_upwards [show ∀ᶠ x in atTop, U x + 1 ≤ V x from h] with x h1
    exact h1.trans (hVW x)
  | 1, h =>
    intro B
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, U x + B ≤ V x from h) B] with x h1
    exact h1.trans (hVW x)
  | 2, h =>
    intro B
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, B * U x ≤ V x from h) B] with x h1
    exact h1.trans (hVW x)
  | i + 3, h =>
    intro k
    filter_upwards [(show ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x from h) k] with x h1
    exact h1.trans (hVW x)

theorem ev_at (hU : ∀ x, x ≤ U x) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ∀ᶠ x in atTop, P (U x) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨N, fun x hx => hN _ (hx.trans (hU x))⟩

/-- A letter on both sides keeps the level. -/
theorem Lv.both {i : ℕ} (hf : StrictMono f) (hc : Pol f ∨ Fast f) (hU : ∀ x, x ≤ U x) (h : Lv i U V) :
    Lv i (fun x => f (U x)) fun x => f (V x) := by
  have hs : Scl f := by
    rcases hc with hc | hc
    · rcases hc.cases with ⟨c, N, hN⟩ | ⟨_, h2⟩
      · have h1 := hf (Nat.lt_succ_self N)
        rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N)] at h1
        exact absurd h1 (lt_irrefl _)
      · exact h2
    · exact hc.scl
  match i, h with
  | 0, h =>
    filter_upwards [show ∀ᶠ x in atTop, U x + 1 ≤ V x from h] with x h1
    exact (add_le_of_strictMono hf (U x) 1).trans (hf.monotone h1)
  | 1, h =>
    intro B
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, U x + B ≤ V x from h) B] with x h1
    exact (add_le_of_strictMono hf (U x) B).trans (hf.monotone h1)
  | 2, h =>
    intro B
    obtain ⟨K, _, h2⟩ := hs B
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, B * U x ≤ V x from h) K, ev_at hU h2] with x h1 h3
    exact h3.trans (hf.monotone h1)
  | i + 3, h =>
    have h' : ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x := h
    intro k
    rcases hc with hc | hc
    · obtain ⟨c, h2⟩ := hc.up
      filter_upwards [h' (c * k), ev_at hU h2] with x h1 h3
      calc f (U x) ^ k ≤ (U x ^ c) ^ k := Nat.pow_le_pow_left h3 k
        _ = U x ^ (c * k) := (pow_mul _ _ _).symm
        _ ≤ V x := h1
        _ ≤ f (V x) := self_le_of_strictMono hf _
    · obtain ⟨K, _, h2⟩ := hc.2.2 k
      filter_upwards [h' 2, ev_at hU h2, ev_at hU (eventually_ge_atTop K)] with x h1 h3 h4
      refine h3.trans (hf.monotone (le_trans ?_ h1))
      rw [sq]
      exact Nat.mul_le_mul_right _ h4

/-- A fast letter on both sides raises the level. -/
theorem Lv.raise {i : ℕ} (hi : i ≤ 2) (hf : StrictMono f) (hc : Fast f) (hU : ∀ x, x ≤ U x) (h : Lv i U V) :
    Lv (i + 1) (fun x => f (U x)) fun x => f (V x) := by
  match i, hi, h with
  | 0, _, h =>
    intro B
    obtain ⟨ρ, hρ, h2⟩ := hc.2.1
    obtain ⟨B', hB'⟩ := exists_nat_ge ((B : ℝ) / (ρ - 1))
    filter_upwards [show ∀ᶠ x in atTop, U x + 1 ≤ V x from h, ev_at hU h2, ev_at hU (hc.large B')] with x h1 h3 h4
    have h5 : (0 : ℝ) < ρ - 1 := sub_pos.2 hρ
    have h6 : (B : ℝ) ≤ (ρ - 1) * f (U x) := by
      rw [div_le_iff₀ h5] at hB'
      have h7 : (B' : ℝ) ≤ f (U x) := Nat.cast_le.2 h4
      nlinarith
    have h8 : ((f (U x) + B : ℕ) : ℝ) ≤ f (U x + 1) := by
      push_cast
      nlinarith
    exact (Nat.cast_le.1 h8).trans (hf.monotone h1)
  | 1, _, h =>
    intro B
    obtain ⟨ρ, hρ, h2⟩ := hc.2.1
    obtain ⟨N, hN⟩ := eventually_atTop.1 h2
    have key : ∀ j n, N ≤ n → ρ ^ j * f n ≤ f (n + j) := by
      intro j
      induction j with
      | zero =>
        intro n _
        rw [pow_zero, one_mul, Nat.add_zero]
      | succ j ih =>
        intro n hn
        calc ρ ^ (j + 1) * f n = ρ * (ρ ^ j * f n) := by rw [pow_succ']; ring
          _ ≤ ρ * f (n + j) := mul_le_mul_of_nonneg_left (ih n hn) (zero_le_one.trans hρ.le)
          _ ≤ f (n + (j + 1)) := hN (n + j) (by omega)
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B : ℝ) hρ
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, U x + B ≤ V x from h) j, ev_at hU (eventually_ge_atTop N)] with x h1 h3
    have h4 : ((B * f (U x) : ℕ) : ℝ) ≤ f (U x + j) := by
      push_cast
      exact (mul_le_mul_of_nonneg_right hj.le (Nat.cast_nonneg _)).trans (key j _ h3)
    exact (Nat.cast_le.1 h4).trans (hf.monotone h1)
  | 2, _, h =>
    intro k
    obtain ⟨K, _, h2⟩ := hc.2.2 k
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, B * U x ≤ V x from h) K, ev_at hU h2] with x h1 h3
    exact h3.trans (hf.monotone h1)

/-- A polynomial on the smaller side keeps the highest level. -/
theorem Lv.left (hc : Pol f) (hU : ∀ x, x ≤ U x) (h : Lv 3 U V) : Lv 3 (fun x => f (U x)) V := by
  have h' : ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x := h
  intro k
  obtain ⟨c, h2⟩ := hc.up
  filter_upwards [h' (c * k), ev_at hU h2] with x h1 h3
  calc f (U x) ^ k ≤ (U x ^ c) ^ k := Nat.pow_le_pow_left h3 k
    _ = U x ^ (c * k) := (pow_mul _ _ _).symm
    _ ≤ V x := h1

/-- Level three implies a strict inequality beyond a finite prefix. -/
theorem Lv.eventually_lt (hU : ∀ x, x ≤ U x) (h : Lv 3 U V) : ∀ᶠ x in atTop, U x < V x := by
  have h' : ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x := h
  filter_upwards [h' 2, eventually_ge_atTop 2] with x hx hx2
  have h1 := hx2.trans (hU x)
  rw [sq] at hx
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left (by omega) (by omega)) hx

theorem Lv.lt (hU : ∀ x, x ≤ U x) (h : Lv 3 U V) : ∃ x, U x < V x := by
  have h' : ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h' 2)
  refine ⟨max N 2, lt_of_lt_of_le ?_ (hN _ (le_max_left _ _))⟩
  have h1 : 2 ≤ U (max N 2) := (le_max_right _ _).trans (hU _)
  rw [sq]
  exact lt_mul_of_one_lt_left (by omega) (by omega)

variable {F : ℕ → ℕ → ℕ}

/-- A word with more letters on the larger side: each place of a fast letter raises the level. -/
theorem Lv.sublist (hF : ∀ a, StrictMono (F a) ∧ (Pol (F a) ∨ Fast (F a))) {z : ℕ} (hz : Fast (F z)) {i : ℕ}
    (hU : ∀ x, x ≤ U x) (h : Lv i U V) (hi : i ≤ 3) {l r : List ℕ} (hlr : l.Sublist r) :
    Lv (min (i + l.count z) 3) (fun x => wval F l (U x)) fun x => wval F r (V x) := by
  have hm : ∀ a, StrictMono (F a) := fun a => (hF a).1
  induction hlr with
  | slnil =>
    rw [List.count_nil, Nat.add_zero, Nat.min_eq_left hi]
    exact h
  | @cons l r a _ ih => exact ih.right fun x => self_le_of_strictMono (hm a) _
  | @cons₂ l r a _ ih =>
    have hW : ∀ x, x ≤ wval F l (U x) := fun x => (hU x).trans (le_wval hm l _)
    by_cases ha : a = z
    · subst ha
      rw [List.count_cons_self]
      rcases Nat.lt_or_ge (i + l.count a) 3 with h1 | h1
      · rw [Nat.min_eq_left h1.le] at ih
        rw [Nat.min_eq_left (by omega), ← Nat.add_assoc]
        exact ih.raise (by omega) (hm a) hz hW
      · rw [Nat.min_eq_right h1] at ih
        rw [Nat.min_eq_right (by omega)]
        exact ih.both (hm a) (hF a).2 hW
    · rw [List.count_cons_of_ne ha]
      exact ih.both (hm a) (hF a).2 hW

/-- Letters with polynomials on both sides keep the highest level. -/
theorem Lv.al (hF : ∀ a, StrictMono (F a) ∧ (Pol (F a) ∨ Fast (F a))) {A : ℕ → Prop} (hA : ∀ a, A a → Pol (F a))
    (hU : ∀ x, x ≤ U x) (h : Lv 3 U V) {l r : List ℕ} (hlr : Al A l r) :
    Lv 3 (fun x => wval F l (U x)) fun x => wval F r (V x) := by
  have hm : ∀ a, StrictMono (F a) := fun a => (hF a).1
  induction hlr with
  | nil => exact h
  | @left a u v ha _ ih =>
    exact Lv.left (f := F a) (U := fun x => wval F u (U x)) (hA a ha) (fun x => (hU x).trans (le_wval hm u _)) ih
  | @right a u v _ _ ih => exact ih.right fun x => self_le_of_strictMono (hm a) _
  | @both a u v _ _ ih => exact ih.both (hm a) (hF a).2 fun x => (hU x).trans (le_wval hm u _)

end Levels

/-! ## The two rules exclude fast functions -/

section NoFast

variable {f : ℕ → ℕ → ℕ} {E : List Eqn}

theorem flat_sublist {p q : Eqn → List ℕ} (h : ∀ e, (p e).Sublist (q e)) : ∀ E : List Eqn,
    (E.flatMap p).Sublist (E.flatMap q)
  | [] => List.Sublist.refl _
  | e :: E => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h e).append (flat_sublist h E)

theorem count_even (z : ℕ) : ∀ E : List Eqn,
    (E.flatMap (pathP [])).count z = 2 * (E.flatMap fun e => e.2.1 ++ e.2.2).count z
  | [] => rfl
  | e :: E => by
    rw [List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append, count_even z E]
    simp only [pathP, List.nil_append, List.count_append]
    ring

/-- A fast letter would reverse the first comparison at every sufficiently large input. -/
theorem not_fast_cofinal (hE : Pure E) (hF : ∀ a, StrictMono (f a) ∧ (Pol (f a) ∨ Fast (f a))) (p0 : Pol (f 0))
    (p1 : Pol (f 1)) (h1 : ∃ x, f 1 x ≠ x) (hw : ∀ B, ∃ x ≥ B, wval f (tie1 E).2 x ≤ wval f (tie1 E).1 x) {z : ℕ}
    (hz : 3 ≤ (E.flatMap (pathP []) ++ [1, 4, 4, 4]).count z) : ¬ Fast (f z) := by
  intro hfast
  have hm : ∀ a, StrictMono (f a) := fun a => (hF a).1
  obtain ⟨x0, hx0⟩ := h1
  have L0 : Lv 0 (fun x => x) (f 1) := by
    refine eventually_atTop.2 ⟨x0, fun x hx => ?_⟩
    have h2 : x0 + 1 ≤ f 1 x0 := Nat.succ_le_of_lt (lt_of_le_of_ne (self_le_of_strictMono (hm 1) x0) (Ne.symm hx0))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hx
    have h3 := add_le_of_strictMono (hm 1) x0 j
    show x0 + j + 1 ≤ f 1 (x0 + j)
    omega
  have sub : (E.flatMap (pathP []) ++ [1, 4, 4, 4]).Sublist (E.flatMap (pathP [1, 1]) ++ [1, 1, 4, 4, 4]) :=
    (flat_sublist (fun e => (List.Sublist.refl _).append ((List.Sublist.refl _).append
      ((List.nil_sublist _).append (List.Sublist.refl _)))) E).append (by decide)
  have L3 := L0.sublist hF hfast (fun _ => le_rfl) (by omega) sub
  rw [Nat.min_eq_right (by omega)] at L3
  have hal : Al (fun a => a < 2) (E.flatMap (pathR [0]) ++ [0, 0]) (E.flatMap (pathR [])) := by
    refine al_of_filter _ _ ?_
    have hfil : ∀ w : List ℕ, (w.filter fun x => decide (¬ x < 2)) = unk w := fun w =>
      List.filter_congr fun x _ => decide_eq_decide.2 not_lt
    have hR : ∀ A : List ℕ, unk A = [] → unk (E.flatMap (pathR A)) = E.flatMap (pathR []) := fun A hA =>
      unk_flat fun e he => (unk_path hA (hE e he)).2.2
    rw [hfil, hfil, unk_append, hR [0] rfl, hR [] rfl]
    exact List.append_nil _
  have L4 := L3.al hF (fun a ha => by
    match a with
    | 0 => exact p0
    | 1 => exact p1
    | a + 2 => omega) (fun x => le_wval hm _ x) hal
  have sep : ∀ᶠ x in atTop,
      wval f (E.flatMap (pathR [0]) ++ [0, 0]) (wval f (E.flatMap (pathP []) ++ [1, 4, 4, 4]) x) <
      wval f (E.flatMap (pathR [])) (wval f (E.flatMap (pathP [1, 1]) ++ [1, 1, 4, 4, 4]) (f 1 x)) :=
    Lv.eventually_lt (fun x => (le_wval hm _ x).trans (le_wval hm _ _)) L4
  obtain ⟨B, hB⟩ := eventually_atTop.1 sep
  obtain ⟨x, hxB, h4⟩ := hw B
  have hx := hB x hxB
  have app : ∀ (u v : List ℕ) (y : ℕ), wval f (u ++ v) y = wval f u (wval f v y) := fun u v y => wval_append f u v y
  have e1 : wval f (tie1 E).1 x =
      wval f (E.flatMap (pathR [0]) ++ [0, 0]) (wval f (E.flatMap (pathP []) ++ [1, 4, 4, 4]) x) := by
    rw [← app, tie1, List.append_assoc]
  have e2 : wval f (tie1 E).2 x =
      wval f (E.flatMap (pathR [])) (wval f (E.flatMap (pathP [1, 1]) ++ [1, 1, 4, 4, 4]) (f 1 x)) := by
    show wval f (E.flatMap (pathR []) ++ (E.flatMap (pathP [1, 1]) ++ ([1, 1, 4, 4, 4] ++ [1]))) x = _
    simp only [app]
    rfl
  rw [e1, e2] at h4
  exact absurd h4 (not_le.2 hx)

/-- Let the letter `1` be different from the identity. Then a letter of the first rule that occurs at least three
times in the inner part of its left side is not fast. -/
theorem not_fast (hE : Pure E) (hF : ∀ a, StrictMono (f a) ∧ (Pol (f a) ∨ Fast (f a))) (p0 : Pol (f 0))
    (p1 : Pol (f 1)) (h1 : ∃ x, f 1 x ≠ x) (hw : ∀ x, wval f (tie1 E).2 x ≤ wval f (tie1 E).1 x) {z : ℕ}
    (hz : 3 ≤ (E.flatMap (pathP []) ++ [1, 4, 4, 4]).count z) : ¬ Fast (f z) :=
  not_fast_cofinal hE hF p0 p1 h1 (fun B => ⟨B, le_rfl, hw B⟩) hz

/-- If the letter `1` is the identity, a rule with letters `0` on the right side alone raises the value, unless
the letter `0` is the identity too. -/
theorem al_raise (hm : ∀ a, StrictMono (f a)) (h1 : ∀ x, f 1 x = x) {x0 : ℕ} (h0 : ∀ x, x0 ≤ x → x + 1 ≤ f 0 x)
    {u v : List ℕ} (h : Al (fun a => a < 2) u v) {x : ℕ} (hx : x0 ≤ x) : 0 ∉ u →
    wval f u x ≤ wval f v x ∧ (0 ∈ v → wval f u x + 1 ≤ wval f v x) := by
  induction h with
  | nil => exact fun _ => ⟨le_rfl, fun h => absurd h List.not_mem_nil⟩
  | @left a u v ha _ ih =>
    intro hu
    have h2 : a = 1 := by
      have h3 : a ≠ 0 := fun h => hu (h ▸ List.mem_cons_self)
      omega
    subst h2
    show f 1 (wval f u x) ≤ _ ∧ (_ → f 1 (wval f u x) + 1 ≤ _)
    rw [h1]
    exact ih fun h => hu (List.mem_cons_of_mem _ h)
  | @right a u v ha _ ih =>
    intro hu
    obtain ⟨h2, h3⟩ := ih hu
    have h4 : wval f v x ≤ f a (wval f v x) := self_le_of_strictMono (hm a) _
    refine ⟨h2.trans h4, fun h5 => ?_⟩
    show wval f u x + 1 ≤ f a (wval f v x)
    rcases Nat.eq_zero_or_pos a with rfl | h6
    · exact (Nat.add_le_add_right h2 1).trans (h0 _ (hx.trans (le_wval hm v x)))
    · rcases List.mem_cons.1 h5 with h7 | h7
      · omega
      · exact (h3 h7).trans h4
  | @both a u v ha _ ih =>
    intro hu
    obtain ⟨h2, h3⟩ := ih fun h => hu (List.mem_cons_of_mem _ h)
    refine ⟨(hm a).monotone h2, fun h5 => ?_⟩
    have h6 : 0 ∈ v := by
      rcases List.mem_cons.1 h5 with h7 | h7
      · exact absurd h7.symm (by omega)
      · exact h7
    exact (add_le_of_strictMono (hm a) (wval f u x) 1).trans ((hm a).monotone (h3 h6))

theorem ne_id_step {g : ℕ → ℕ} (hg : StrictMono g) {x0 : ℕ} (h : g x0 ≠ x0) : ∀ x, x0 ≤ x → x + 1 ≤ g x := by
  intro x hx
  have h2 : x0 + 1 ≤ g x0 := Nat.succ_le_of_lt (lt_of_le_of_ne (self_le_of_strictMono hg x0) (Ne.symm h))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hx
  have h3 := add_le_of_strictMono hg x0 j
  omega

/-- The second comparison forces the identity even on an unbounded subsequence. -/
theorem zero_id_cofinal (hE : Pure E) (hm : ∀ a, StrictMono (f a)) (h1 : ∀ x, f 1 x = x)
    (hw : ∀ B, ∃ x ≥ B, wval f (tie2 E).2 x ≤ wval f (tie2 E).1 x) : ∀ x, f 0 x = x := by
  by_contra hne
  obtain ⟨x0, hx0⟩ := not_forall.1 hne
  have hal : Al (fun a => a < 2) (tie2 E).1 (tie2 E).2 := by
    refine al_of_filter _ _ ?_
    have hfil : ∀ w : List ℕ, (w.filter fun x => decide (¬ x < 2)) = unk w := fun w =>
      List.filter_congr fun x _ => decide_eq_decide.2 not_lt
    rw [hfil, hfil]
    exact (unk_ties hE).2
  have no : 0 ∉ (tie2 E).1 := fun h => by
    simp only [tie2, List.mem_append] at h
    rcases h with h | h | h
    · rcases flat_letters hE (Or.inr (Or.inl h)) with h2 | h2
      · exact absurd h2 List.not_mem_nil
      · omega
    · rcases flat_letters hE (Or.inr (Or.inr h)) with h2 | h2
      · exact absurd h2 (by decide)
      · omega
    · exact absurd h (by decide)
  have yes : 0 ∈ (tie2 E).2 := by
    simp only [tie2, List.mem_append]
    exact Or.inr (Or.inl (by decide))
  obtain ⟨x,hx,h3⟩ := hw x0
  have h2 := (al_raise hm h1 (ne_id_step (hm 0) hx0) hal hx no).2 yes
  omega

/-- If the letter `1` is the identity, the second rule makes the letter `0` the identity. -/
theorem zero_id (hE : Pure E) (hm : ∀ a, StrictMono (f a)) (h1 : ∀ x, f 1 x = x)
    (hw : ∀ x, wval f (tie2 E).2 x ≤ wval f (tie2 E).1 x) : ∀ x, f 0 x = x :=
  zero_id_cofinal hE hm h1 (fun B => ⟨B, le_rfl, hw B⟩)

end NoFast

/-! ## Exponential interpretations give a solution -/

section ExpSolve

/-- Strictly monotone functions that are defined by addition, multiplication and exponentiation raise the value
for no rule, and they lower it for all arguments of one rule. -/
def ExpRemoves (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ f : ℕ → ℕ → ℕ, (∀ a, StrictMono (f a) ∧ IsExp (f a)) ∧ (∀ ρ ∈ rs, ∀ x, wval f ρ.2 x ≤ wval f ρ.1 x) ∧
    ∃ ρ ∈ rs, ∀ x, wval f ρ.2 x < wval f ρ.1 x

theorem expRemoves_of_exp {rs : List (List ℕ × List ℕ)} (hne : rs ≠ []) (h : ExpOriented rs) : ExpRemoves rs := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨ρ, hρ⟩ := List.exists_mem_of_ne_nil rs hne
  exact ⟨f, hf, fun σ hσ x => (h σ hσ x).le, ρ, hρ, fun x => h ρ hρ x⟩

theorem real_eval_mono (q : ℕ[X]) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    0 ≤ (q.map (Nat.castRingHom ℝ)).eval x ∧
    (q.map (Nat.castRingHom ℝ)).eval x ≤ (q.map (Nat.castRingHom ℝ)).eval y := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, eval_add, eval_add]
    exact ⟨add_nonneg hp.1 hq.1, add_le_add hp.2 hq.2⟩
  | monomial k a =>
    rw [map_monomial, eval_monomial, eval_monomial]
    have ha : (0 : ℝ) ≤ Nat.castRingHom ℝ a := Nat.cast_nonneg a
    exact ⟨mul_nonneg ha (pow_nonneg hx _), mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h _) ha⟩

/-- A polynomial with natural coefficients of a positive degree is strictly monotone over the real numbers. -/
theorem kmono_of_nat {q : ℕ[X]} (hq : 0 < q.natDegree) :
    KMono (1 : ℝ) fun x => (q.map (Nat.castRingHom ℝ)).eval x := by
  refine ⟨fun x hx => (real_eval_mono q hx le_rfl).1, fun x y hx hxy => ?_⟩
  have h1 : ∀ x : ℝ, (q.map (Nat.castRingHom ℝ)).eval x =
      (q.eraseLead.map (Nat.castRingHom ℝ)).eval x + (q.leadingCoeff : ℝ) * x ^ q.natDegree := fun x => by
    conv_lhs => rw [← q.eraseLead_add_monomial_natDegree_leadingCoeff]
    rw [Polynomial.map_add, eval_add, map_monomial, eval_monomial]
    rfl
  show (q.map (Nat.castRingHom ℝ)).eval x + 1 ≤ (q.map (Nat.castRingHom ℝ)).eval y
  rw [h1 x, h1 y]
  have h2 := (real_eval_mono q.eraseLead hx (by linarith : x ≤ y)).2
  have h3 : (1 : ℝ) ≤ q.leadingCoeff := Nat.one_le_cast.2 (lead_pos hq)
  have h4 : x ^ q.natDegree + 1 ≤ y ^ q.natDegree := by
    have h5 := pow_add_pow_le hx (zero_le_one (α := ℝ)) hq.ne'
    rw [one_pow] at h5
    exact h5.trans (pow_le_pow_left₀ (by linarith) hxy _)
  nlinarith

theorem path_letters {E : List Eqn} {A : List ℕ} {x : ℕ}
    (hx : x ∈ E.flatMap (pathP A) ∨ x ∈ E.flatMap (pathQ A) ∨ x ∈ E.flatMap (pathR A)) :
    x ∈ A ∨ x ∈ E.flatMap (pathP []) := by
  have hi : ∀ e : Eqn, x ∈ ins A e → x ∈ A := fun e h => by
    unfold ins at h
    cases hb : e.1
    · rw [hb, cond_false] at h
      exact absurd h List.not_mem_nil
    · rw [hb, cond_true] at h
      exact h
  have back : ∀ e ∈ E, x ∈ e.2.1 ∨ x ∈ e.2.2 → x ∈ E.flatMap (pathP []) := fun e he h => by
    refine List.mem_flatMap.2 ⟨e, he, ?_⟩
    simp only [pathP, List.mem_append]
    tauto
  rcases hx with hx | hx | hx
  · obtain ⟨e, he, h1⟩ := List.mem_flatMap.1 hx
    have h2 := back e he
    simp only [pathP, List.mem_append] at h1
    tauto
  · obtain ⟨e, he, h1⟩ := List.mem_flatMap.1 hx
    have h2 := back e he
    have h3 := hi e
    simp only [pathQ, List.mem_append] at h1
    tauto
  · obtain ⟨e, he, h1⟩ := List.mem_flatMap.1 hx
    have h2 := back e he
    have h3 := hi e
    simp only [pathR, List.mem_append] at h1
    tauto

/-- The letters of the two rules: the inserted letters, the letter `4` and the letters of the equations. -/
theorem rule_letter {E : List Eqn} {x : ℕ}
    (hx : x ∈ (tie1 E).1 ++ ((tie1 E).2 ++ ((tie2 E).1 ++ (tie2 E).2))) :
    x < 2 ∨ x = 4 ∨ x ∈ E.flatMap (pathP []) := by
  have low1 : ∀ {A : List ℕ}, (∀ y ∈ A, y < 2) → x ∈ A ∨ x ∈ E.flatMap (pathP []) →
      x < 2 ∨ x = 4 ∨ x ∈ E.flatMap (pathP []) := fun hA h => h.elim (fun h => Or.inl (hA x h)) fun h => Or.inr (Or.inr h)
  have fin : ∀ {A : List ℕ}, (∀ y ∈ A, y < 2 ∨ y = 4) → x ∈ A → x < 2 ∨ x = 4 ∨ x ∈ E.flatMap (pathP []) :=
    fun hA h => (hA x h).elim Or.inl fun h => Or.inr (Or.inl h)
  simp only [tie1, tie2, List.mem_append] at hx
  rcases hx with (h | h | h | h) | (h | h | h) | (h | h | h) | (h | h | h | h)
  · exact low1 (by decide) (path_letters (Or.inr (Or.inr h)))
  · exact fin (by decide) h
  · exact Or.inr (Or.inr h)
  · exact fin (by decide) h
  · exact low1 (by decide) (path_letters (Or.inr (Or.inr h)))
  · exact low1 (by decide) (path_letters (Or.inl h))
  · exact fin (by decide) h
  · exact low1 (by decide) (path_letters (Or.inr (Or.inl h)))
  · exact low1 (by decide) (path_letters (Or.inr (Or.inr h)))
  · exact fin (by decide) h
  · exact low1 (by decide) (path_letters (Or.inr (Or.inl h)))
  · exact fin (by decide) h
  · exact low1 (by decide) (path_letters (Or.inr (Or.inr h)))
  · exact fin (by decide) h

theorem common_bound {P : ℕ → ℕ → Prop} : ∀ L : List ℕ, (∀ z ∈ L, ∃ N, ∀ n, N ≤ n → P z n) →
    ∃ N, ∀ z ∈ L, ∀ n, N ≤ n → P z n
  | [], _ => ⟨0, fun z hz => absurd hz List.not_mem_nil⟩
  | a :: L, h => by
    obtain ⟨N, hN⟩ := common_bound L fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨M, hM⟩ := h a List.mem_cons_self
    refine ⟨max N M, fun z hz n hn => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hM n (le_of_max_le_right hn)
    · exact hN z hz n (le_of_max_le_left hn)

theorem Pol.congr {f g : ℕ → ℕ} (h : Pol f) (hfg : ∀ᶠ n in atTop, f n = g n) : Pol g := by
  obtain ⟨p, N, hN⟩ := h
  obtain ⟨M, hM⟩ := eventually_atTop.1 hfg
  exact ⟨p, max N M, fun n hn =>
    (hM n (le_of_max_le_right hn)).symm.trans (hN n (le_of_max_le_left hn))⟩

theorem Hgt.congr {k : ℕ} {f g : ℕ → ℕ} (h : Hgt k f) (hfg : ∀ᶠ n in atTop, f n = g n) : Hgt k g := by
  obtain ⟨⟨N, hN⟩, ⟨c, N', hc, hN'⟩, h0⟩ := h
  obtain ⟨M, hM⟩ := eventually_atTop.1 hfg
  refine ⟨⟨max N M, fun n hn => ?_⟩, ⟨c, max N' M, hc, fun n hn => ?_⟩, fun hk => (h0 hk).congr hfg⟩
  · rw [← hM n (le_of_max_le_right hn)]
    exact hN n (le_of_max_le_left hn)
  · rw [← hM n (le_of_max_le_right hn)]
    exact hN' n (le_of_max_le_left hn)

/-- Let the functions be strictly monotone, and let each of them agree for large
arguments with a function that is defined by addition, multiplication and exponentiation. If they raise the
value for no rule of a list of equations and lower it for all large arguments of one rule, then the equations
have a solution in positive natural numbers. -/
theorem solves_of_evExp {E : Eqs} {f : ℕ → ℕ → ℕ}
    (hf : ∀ a, StrictMono (f a) ∧ ∃ g, IsExp g ∧ ∀ᶠ n in atTop, g n = f a n)
    (hw : ∀ ρ ∈ tieSys E, ∀ x, wval f ρ.2 x ≤ wval f ρ.1 x) {σ : List ℕ × List ℕ} (hσ : σ ∈ tieSys E)
    {N₀ : ℕ} (hlt : ∀ x, N₀ ≤ x → wval f σ.2 x < wval f σ.1 x) :
    ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := by
  have hE := twice_pure E
  have hm : ∀ a, StrictMono (f a) := fun a => (hf a).1
  have hF : ∀ a, StrictMono (f a) ∧ (Pol (f a) ∨ Fast (f a)) := fun a => by
    obtain ⟨g, hg, hfg⟩ := (hf a).2
    exact ⟨(hf a).1, (pol_or_fast hg).imp (fun h => h.congr hfg) fun h => h.congr hfg⟩
  have hH : ∀ a, ∃ k, Hgt k (f a) := fun a => by
    obtain ⟨g, hg, hfg⟩ := (hf a).2
    rcases height_of_isExp hg with ⟨c, N, hN⟩ | ⟨k, hk⟩
    · obtain ⟨M, hM⟩ := eventually_atTop.1 hfg
      have h1 := hm a (Nat.lt_succ_self (max N M))
      rw [← hM _ (le_max_right N M), ← hM _ ((le_max_right N M).trans (Nat.le_succ _)),
        hN _ (le_max_left N M), hN _ ((le_max_left N M).trans (Nat.le_succ _))] at h1
      exact absurd h1 (lt_irrefl _)
    · exact ⟨k, hk.congr hfg⟩
  have w1 : ∀ x, wval f (tie1 (twice E)).2 x ≤ wval f (tie1 (twice E)).1 x := hw _ List.mem_cons_self
  have w2 : ∀ x, wval f (tie2 (twice E)).2 x ≤ wval f (tie2 (twice E)).1 x :=
    hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  choose k hk using hH
  obtain ⟨k0, k1⟩ := heights_zero hE (twice_plus E) hk hw
  have p0 : Pol (f 0) := (hk 0).2.2 k0
  have p1 : Pol (f 1) := (hk 1).2.2 k1
  obtain ⟨u1, u2⟩ := unk_ties hE
  -- the letter `1` is not the identity
  have ne1 : ∃ x, f 1 x ≠ x := by
    by_contra hid
    have h1 : ∀ x, f 1 x = x := fun x => by
      by_contra h
      exact hid ⟨x, h⟩
    have h0 := zero_id hE hm h1 w2
    have same := wval_unk hm h0 h1
    rcases List.mem_cons.1 hσ with rfl | hσ
    · have h3 := hlt N₀ le_rfl
      rw [same (tie1 _).2, same (tie1 _).1, u1] at h3
      exact lt_irrefl _ h3
    · rw [List.mem_singleton.1 hσ] at hlt
      have h3 := hlt N₀ le_rfl
      rw [same (tie2 _).2, same (tie2 _).1, u2] at h3
      exact lt_irrefl _ h3
  -- the letters of the rules have polynomials
  obtain ⟨L, hLd⟩ : ∃ L, L = (tie1 (twice E)).1 ++ ((tie1 (twice E)).2 ++ ((tie2 (twice E)).1 ++ (tie2 (twice E)).2)) :=
    ⟨_, rfl⟩
  have hL : ∀ z ∈ L, Pol (f z) := fun z hz => by
    rw [hLd] at hz
    have c4 : ([1, 4, 4, 4] : List ℕ).count 4 = 3 := rfl
    rcases rule_letter hz with h | h | h
    · match z, h with
      | 0, _ => exact p0
      | 1, _ => exact p1
    · refine (hF z).2.resolve_right (not_fast hE hF p0 p1 ne1 w1 ?_)
      rw [h, List.count_append, c4]
      exact Nat.le_add_left _ _
    · refine (hF z).2.resolve_right (not_fast hE hF p0 p1 ne1 w1 ?_)
      have h2 : z ∈ (toE E).flatMap (pathP []) := by
        unfold twice at h
        rw [List.flatMap_append] at h
        exact (List.mem_append.1 h).elim id id
      have h3 := List.count_pos_iff.2 h2
      rw [count_even] at h3
      unfold twice
      rw [List.count_append, List.flatMap_append, List.count_append, count_even]
      omega
  have hq : ∀ a, ∃ q : ℕ[X], 0 < q.natDegree ∧ (Pol (f a) → ∃ N, ∀ n, N ≤ n → f a n = q.eval n) := fun a => by
    by_cases h : Pol (f a)
    · obtain ⟨q, N, hN⟩ := h
      refine ⟨q, ?_, fun _ => ⟨N, hN⟩⟩
      by_contra h0
      have h1 : ∀ n, q.eval n = q.coeff 0 := fun n => by
        rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos h0), eval_C, coeff_C_zero]
      have h2 := hm a (Nat.lt_succ_self N)
      rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N), h1, h1] at h2
      exact lt_irrefl _ h2
    · exact ⟨X, by rw [natDegree_X]; exact one_pos, fun h1 => absurd h1 h⟩
  choose q hq0 hq1 using hq
  obtain ⟨N, hN⟩ := common_bound (P := fun z n => f z n = (q z).eval n) L fun z hz => hq1 z (hL z hz)
  have val : ∀ w : List ℕ, (∀ z ∈ w, z ∈ L) → ∀ n, N ≤ n →
      kval (fun a y => ((q a).map (Nat.castRingHom ℝ)).eval y) w (n : ℝ) = ((wval f w n : ℕ) : ℝ) := by
    intro w hwL n hn
    induction w with
    | nil => rfl
    | cons a w ih =>
      show ((q a).map (Nat.castRingHom ℝ)).eval
        (kval (fun a y => ((q a).map (Nat.castRingHom ℝ)).eval y) w (n : ℝ)) = ((f a (wval f w n) : ℕ) : ℝ)
      rw [ih fun z hz => hwL z (List.mem_cons_of_mem _ hz),
        hN a (hwL a List.mem_cons_self) _ (hn.trans (le_wval hm w n))]
      exact eval_natCast_map (Nat.castRingHom ℝ) (q a) _
  have mem : ∀ ρ ∈ [tie1 (twice E), tie2 (twice E)], (∀ z ∈ ρ.1, z ∈ L) ∧ ∀ z ∈ ρ.2, z ∈ L := fun ρ hρ => by
    rw [hLd]
    rcases List.mem_cons.1 hρ with rfl | hρ
    · exact ⟨fun z hz => List.mem_append_left _ hz, fun z hz => List.mem_append_right _ (List.mem_append_left _ hz)⟩
    · rw [List.mem_singleton.1 hρ]
      exact ⟨fun z hz => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hz)),
        fun z hz => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hz))⟩
  obtain ⟨m, hm1, h3⟩ := solves_of_tie (K := ℝ) hE (twice_plus E) (p := fun a => (q a).map (Nat.castRingHom ℝ))
    one_pos (fun a => kmono_of_nat (hq0 a)) (fun ρ hρ X => by
      obtain ⟨n, hn⟩ := exists_nat_ge X
      refine ⟨((max n N : ℕ) : ℝ), hn.trans (Nat.cast_le.2 (le_max_left _ _)), Nat.cast_nonneg _, ?_⟩
      rw [val _ (mem ρ hρ).2 _ (le_max_right _ _), val _ (mem ρ hρ).1 _ (le_max_right _ _)]
      exact Nat.cast_le.2 (hw ρ hρ _))
    ⟨σ, hσ, ((max N N₀ : ℕ) : ℝ), Nat.cast_nonneg _, by
      rw [val _ (mem σ hσ).2 _ (le_max_left _ _), val _ (mem σ hσ).1 _ (le_max_left _ _)]
      exact Nat.cast_lt.2 (hlt _ (le_max_right _ _))⟩
  exact solves_toE.1 ⟨m, hm1, solves_twice.1 h3⟩

/-- An exponential interpretation that removes one of the two rules of a list of equations gives a
solution of the equations in positive natural numbers. -/
theorem solves_of_exp {E : Eqs} (h : ExpRemoves (tieSys E)) : ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := by
  obtain ⟨f, hf, hw, σ, hσ, hlt⟩ := h
  exact solves_of_evExp (fun a => ⟨(hf a).1, f a, (hf a).2, Eventually.of_forall fun _ => rfl⟩) hw hσ
    (N₀ := 0) fun x _ => hlt x

/-! ### The numbers at least `c` as domain -/

/-- Functions that are defined by addition, multiplication and exponentiation, map the numbers at least `c`
to numbers at least `c` and are strictly monotone there. -/
def ExpOn (c : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ a, IsExp (f a) ∧ (∀ x y, c ≤ x → x < y → f a x < f a y) ∧ ∀ x, c ≤ x → c ≤ f a x

/-- Such functions lower the value of the left side of every rule, for all arguments at least `c`. -/
def ExpOrientedFrom (c : ℕ) (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ f, ExpOn c f ∧ ∀ ρ ∈ rs, ∀ x, c ≤ x → wval f ρ.2 x < wval f ρ.1 x

/-- Such functions raise the value for no rule, and they lower it for one rule, for all arguments at least
`c`. -/
def ExpRemovesFrom (c : ℕ) (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ f, ExpOn c f ∧ (∀ ρ ∈ rs, ∀ x, c ≤ x → wval f ρ.2 x ≤ wval f ρ.1 x) ∧
    ∃ ρ ∈ rs, ∀ x, c ≤ x → wval f ρ.2 x < wval f ρ.1 x

theorem expRemovesFrom_of_oriented {c : ℕ} {rs : List (List ℕ × List ℕ)} (hne : rs ≠ [])
    (h : ExpOrientedFrom c rs) : ExpRemovesFrom c rs := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨ρ, hρ⟩ := List.exists_mem_of_ne_nil rs hne
  exact ⟨f, hf, fun σ hσ x hx => (h σ hσ x hx).le, ρ, hρ, fun x hx => h ρ hρ x hx⟩

theorem expRemovesFrom_zero {rs : List (List ℕ × List ℕ)} (h : ExpRemoves rs) : ExpRemovesFrom 0 rs := by
  obtain ⟨f, hf, hw, ρ, hρ, hlt⟩ := h
  exact ⟨f, fun a => ⟨(hf a).2, fun _ _ _ hxy => (hf a).1 hxy, fun _ _ => Nat.zero_le _⟩,
    fun σ hσ x _ => hw σ hσ x, ρ, hρ, fun x _ => hlt x⟩

/-- The function `f a` on the numbers at least `c`, and the identity below. -/
def cutId (c : ℕ) (f : ℕ → ℕ → ℕ) (a y : ℕ) : ℕ := if y < c then y else f a y

theorem wval_cutId {c : ℕ} {f : ℕ → ℕ → ℕ} (h : ∀ a x, c ≤ x → c ≤ f a x) (w : List ℕ) {x : ℕ}
    (hx : c ≤ x) : c ≤ wval f w x ∧ wval (cutId c f) w x = wval f w x := by
  induction w with
  | nil => exact ⟨hx, rfl⟩
  | cons a w ih =>
    refine ⟨h a _ ih.1, ?_⟩
    show (if wval (cutId c f) w x < c then wval (cutId c f) w x else f a (wval (cutId c f) w x)) =
      f a (wval f w x)
    rw [ih.2, if_neg (not_lt.2 ih.1)]

theorem wval_cutId_below {c : ℕ} {f : ℕ → ℕ → ℕ} (w : List ℕ) {x : ℕ} (hx : x < c) :
    wval (cutId c f) w x = x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show (if wval (cutId c f) w x < c then wval (cutId c f) w x else f a (wval (cutId c f) w x)) = x
    rw [ih, if_pos hx]

/-- The domain of the numbers at least `c`. -/
theorem solves_of_exp_from {E : Eqs} {c : ℕ} (h : ExpRemovesFrom c (tieSys E)) :
    ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E := by
  obtain ⟨f, hf, hw, σ, hσ, hlt⟩ := h
  have hc : ∀ a x, c ≤ x → c ≤ f a x := fun a => (hf a).2.2
  refine solves_of_evExp (f := cutId c f) (fun a => ⟨fun x y hxy => ?_, f a, (hf a).1, ?_⟩)
    (fun ρ hρ x => ?_) hσ (N₀ := c) fun x hx => ?_
  · show (if x < c then x else f a x) < if y < c then y else f a y
    by_cases hx : x < c
    · by_cases hy : y < c
      · rw [if_pos hx, if_pos hy]
        exact hxy
      · rw [if_pos hx, if_neg hy]
        exact hx.trans_le (hc a y (not_lt.1 hy))
    · have hy : ¬ y < c := fun hy => hx (hxy.trans hy)
      rw [if_neg hx, if_neg hy]
      exact (hf a).2.1 x y (not_lt.1 hx) hxy
  · exact eventually_atTop.2 ⟨c, fun n hn => (if_neg (not_lt.2 hn)).symm⟩
  · by_cases hx : x < c
    · rw [wval_cutId_below ρ.2 hx, wval_cutId_below ρ.1 hx]
    · rw [(wval_cutId hc ρ.2 (not_lt.1 hx)).2, (wval_cutId hc ρ.1 (not_lt.1 hx)).2]
      exact hw ρ hρ x (not_lt.1 hx)
  · rw [(wval_cutId hc σ.2 hx).2, (wval_cutId hc σ.1 hx).2]
    exact hlt x hx

end ExpSolve

/-! ## No algorithm for two rules -/

section ExpUndecidable

theorem exp_of_nat {rs : List (List ℕ × List ℕ)} (h : NatPolyOriented rs) : ExpOriented rs := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨fun a n => (p a).eval n, fun a => ⟨h1 a, isExp_poly (p a)⟩, h2⟩

/-- An exponential interpretation orients the two rules of a list of equations if and only if the equations
have a solution in positive natural numbers. The same holds for the removal of one rule and for polynomials
with natural coefficients. -/
theorem tie_exp_iff (E : Eqs) :
    (NatPolyOriented (tieSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) ∧
    (ExpOriented (tieSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) ∧
    (ExpRemoves (tieSys E) ↔ ∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ E) := by
  have h1 : ExpOriented (tieSys E) → ExpRemoves (tieSys E) := expRemoves_of_exp (List.cons_ne_nil _ _)
  exact ⟨⟨fun h => solves_of_exp (h1 (exp_of_nat h)), natTie_of_solves⟩,
    ⟨fun h => solves_of_exp (h1 h), fun h => exp_of_nat (natTie_of_solves h)⟩,
    ⟨solves_of_exp, fun h => h1 (exp_of_nat (natTie_of_solves h))⟩⟩

/-- Polynomials with natural coefficients that orient all rules give an exponential interpretation on the
numbers at least `c`. -/
theorem expFrom_of_nat (c : ℕ) {rs : List (List ℕ × List ℕ)} (h : NatPolyOriented rs) :
    ExpOrientedFrom c rs := by
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨fun a n => (p a).eval n, fun a => ⟨isExp_poly (p a), fun _ _ _ hxy => h1 a hxy,
    fun x hx => hx.trans (le_wval (f := fun a n => (p a).eval n) h1 [a] x)⟩, fun ρ hρ x _ => h2 ρ hρ x⟩

/-- The hypothesis is Matiyasevich's theorem. The class `X` is arbitrary between the systems that
polynomials with natural coefficients orient and the systems with one rule that an exponential interpretation
on the numbers at least some `c` removes. No computable function decides, for two string rules that terminate
together, if the two rules belong to `X`. -/
theorem not_computable_two_exp (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    {X : List (List ℕ × List ℕ) → Prop} (h1 : ∀ ρ₁ ρ₂, NatPolyOriented [ρ₁, ρ₂] → X [ρ₁, ρ₂])
    (h2 : ∀ ρ₁ ρ₂, X [ρ₁, ρ₂] → ∃ c, ExpRemovesFrom c [ρ₁, ρ₂]) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ ρ₁ ρ₂, StrTerminates [ρ₁, ρ₂] → (f [ρ₁, ρ₂] = true ↔ X [ρ₁, ρ₂]) := by
  rintro ⟨f, hf, h⟩
  refine matiyasevich (ComputablePred.computable_iff.2 ⟨fun p => f (tieSys (chainE p)),
    hf.comp (tieSys_primrec.comp chainE_primrec).to_comp, ?_⟩)
  funext p
  have h3 : X (tieSys (chainE p)) ↔ SolvablePos ℕ p :=
    ⟨fun hx => by
      obtain ⟨c, hc⟩ := h2 _ _ hx
      exact (chainE_solvable p).1 (solves_of_exp_from hc),
      fun hp => h1 _ _ (natTie_of_solves ((chainE_solvable p).2 hp))⟩
  exact propext ((h _ _ (tie_terminates (chainE p))).trans h3).symm

/-- Exponential interpretations: orientation of two rules, the same with `2 ^ n` and polynomials alone, and
removal of one of two rules. -/
theorem not_computable_two_exponential (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    {X : List (List ℕ × List ℕ) → Prop} (hX : X = ExpOriented ∨ X = BasicExpOriented ∨ X = ExpRemoves) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ ρ₁ ρ₂, StrTerminates [ρ₁, ρ₂] → (f [ρ₁, ρ₂] = true ↔ X [ρ₁, ρ₂]) := by
  have ne : ∀ ρ₁ ρ₂ : List ℕ × List ℕ, [ρ₁, ρ₂] ≠ [] := fun _ _ => List.cons_ne_nil _ _
  rcases hX with rfl | rfl | rfl
  · exact not_computable_two_exp matiyasevich (fun _ _ h => exp_of_nat h)
      fun _ _ h => ⟨0, expRemovesFrom_zero (expRemoves_of_exp (ne _ _) h)⟩
  · refine not_computable_two_exp matiyasevich (fun _ _ h => ?_)
      fun _ _ h => ⟨0, expRemovesFrom_zero (expRemoves_of_exp (ne _ _) (exp_of_basic h))⟩
    obtain ⟨p, h1, h2⟩ := h
    exact ⟨fun a n => (p a).eval n, fun a => ⟨h1 a, Or.inr ⟨p a, rfl⟩⟩, h2⟩
  · exact not_computable_two_exp matiyasevich (fun _ _ h => expRemoves_of_exp (ne _ _) (exp_of_nat h))
      fun _ _ h => ⟨0, expRemovesFrom_zero h⟩

/-- The same for exponential interpretations on the numbers at least `c`, for each
`c`, and for the choice of `c` as a part of the interpretation. -/
theorem not_computable_two_exponential_from (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    {X : List (List ℕ × List ℕ) → Prop} (hX : (∃ c, X = ExpOrientedFrom c ∨ X = ExpRemovesFrom c) ∨
      (X = fun rs => ∃ c, ExpOrientedFrom c rs) ∨ X = fun rs => ∃ c, ExpRemovesFrom c rs) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ ρ₁ ρ₂, StrTerminates [ρ₁, ρ₂] → (f [ρ₁, ρ₂] = true ↔ X [ρ₁, ρ₂]) := by
  have ne : ∀ ρ₁ ρ₂ : List ℕ × List ℕ, [ρ₁, ρ₂] ≠ [] := fun _ _ => List.cons_ne_nil _ _
  rcases hX with ⟨c, rfl | rfl⟩ | rfl | rfl
  · exact not_computable_two_exp matiyasevich (fun _ _ h => expFrom_of_nat c h)
      fun _ _ h => ⟨c, expRemovesFrom_of_oriented (ne _ _) h⟩
  · exact not_computable_two_exp matiyasevich
      (fun _ _ h => expRemovesFrom_of_oriented (ne _ _) (expFrom_of_nat c h)) fun _ _ h => ⟨c, h⟩
  · exact not_computable_two_exp matiyasevich (X := fun rs => ∃ c, ExpOrientedFrom c rs)
      (fun _ _ h => ⟨0, expFrom_of_nat 0 h⟩)
      fun _ _ ⟨c, h⟩ => ⟨c, expRemovesFrom_of_oriented (ne _ _) h⟩
  · exact not_computable_two_exp matiyasevich (X := fun rs => ∃ c, ExpRemovesFrom c rs)
      (fun _ _ h => ⟨0, expRemovesFrom_of_oriented (ne _ _) (expFrom_of_nat 0 h)⟩) fun _ _ h => h

end ExpUndecidable

end ObservationBoundary.Meta.MatrixTermination
