/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StringPolynomialReduction
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

/-!
# String rewriting and exponential interpretations over the natural numbers

An exponential interpretation gives each letter a strictly monotone function on the natural numbers that is
defined by addition, multiplication and exponentiation. Each such function is a polynomial for large
arguments, or it lies between two towers of exponentials of the same height. The rule `p q -> q x p` bounds
the height of `x` by zero, so the letter `x` has a polynomial for large arguments. A second set of such rules
forces degree one. So exponential interpretations orient the system `degSys (degSys rs)` if and only if linear
functions orient `rs`, and no algorithm decides orientation by exponential interpretations.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial

/-! ## Towers of exponentials -/

section Towers

/-- The functions on the natural numbers that are defined by addition, multiplication and
exponentiation. -/
inductive IsExp : (ℕ → ℕ) → Prop
  | id : IsExp fun n => n
  | const (c : ℕ) : IsExp fun _ => c
  | add {f g : ℕ → ℕ} : IsExp f → IsExp g → IsExp fun n => f n + g n
  | mul {f g : ℕ → ℕ} : IsExp f → IsExp g → IsExp fun n => f n * g n
  | pow {f g : ℕ → ℕ} : IsExp f → IsExp g → IsExp fun n => f n ^ g n

/-- The tower of `k` exponentials with base two and top `n`. -/
def tower : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => 2 ^ tower k n

theorem tower_strictMono (k : ℕ) : StrictMono (tower k) := by
  induction k with
  | zero => exact strictMono_id
  | succ k ih => exact fun x y h => Nat.pow_lt_pow_right (by norm_num) (ih h)

theorem tower_le_succ (k n : ℕ) : tower k n ≤ tower (k + 1) n := Nat.lt_two_pow_self.le

theorem tower_le {k K : ℕ} (h : k ≤ K) (n : ℕ) : tower k n ≤ tower K n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (tower_le_succ _ n)

theorem self_le_tower (k n : ℕ) : n ≤ tower k n := tower_le (Nat.zero_le k) n

theorem tower_add (j k n : ℕ) : tower j (tower k n) = tower (j + k) n := by
  induction j with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih =>
    rw [Nat.succ_add]
    show 2 ^ tower j (tower k n) = 2 ^ tower (j + k) n
    rw [ih]

theorem mul_le_pow_self {c n : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c) : c * n ≤ n ^ c := by
  induction c, hc using Nat.le_induction with
  | base => rw [one_mul, pow_one]
  | succ c hc ih =>
    have h1 : n ≤ n ^ c := Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hc) n
    calc (c + 1) * n = c * n + n := by ring
      _ ≤ n ^ c + n ^ c := Nat.add_le_add ih h1
      _ = n ^ c * 2 := by ring
      _ ≤ n ^ c * n := Nat.mul_le_mul_left _ hn
      _ = n ^ (c + 1) := (pow_succ _ _).symm

theorem mul_tower_le {c n : ℕ} (hc : 1 ≤ c) (hn : 1 ≤ n) (k : ℕ) : c * tower k n ≤ tower k (c * n) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    show c * 2 ^ tower k n ≤ 2 ^ tower k (c * n)
    have h1 : 2 ≤ 2 ^ tower k n := Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 (hn.trans (self_le_tower k n))) 2
    refine (mul_le_pow_self h1 hc).trans ?_
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by norm_num) ih

theorem pow_tower_le {c n : ℕ} (hc : 1 ≤ c) (hn : 2 ≤ n) (k : ℕ) : tower k n ^ c ≤ tower k (n ^ c) := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    show (2 ^ tower k n) ^ c ≤ 2 ^ tower k (n ^ c)
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by norm_num) ((mul_tower_le hc (by omega) k).trans
      ((tower_strictMono k).monotone (mul_le_pow_self hn hc)))

/-- The function is at least the tower of height `k` for large arguments. -/
def Lo (k : ℕ) (f : ℕ → ℕ) : Prop := ∃ N, ∀ n, N ≤ n → tower k n ≤ f n

/-- The function is at most the tower of height `k` over a power, for large arguments. -/
def Up (k : ℕ) (f : ℕ → ℕ) : Prop := ∃ c N, 1 ≤ c ∧ ∀ n, N ≤ n → f n ≤ tower k (n ^ c)

/-- The function has the value `c` for large arguments. -/
def Cst (c : ℕ) (f : ℕ → ℕ) : Prop := ∃ N, ∀ n, N ≤ n → f n = c

/-- The function is a polynomial with natural coefficients for large arguments. -/
def Pol (f : ℕ → ℕ) : Prop := ∃ p : ℕ[X], ∃ N, ∀ n, N ≤ n → f n = p.eval n

variable {f g : ℕ → ℕ}

theorem Up.mono {k K : ℕ} (h : k ≤ K) : Up k f → Up K f
  | ⟨c, N, hc, hN⟩ => ⟨c, N, hc, fun n hn => (hN n hn).trans (tower_le h _)⟩

theorem Cst.up {c : ℕ} (k : ℕ) : Cst c f → Up k f
  | ⟨N, hN⟩ => ⟨1, max N c, le_rfl, fun n hn => by
    rw [hN n (le_of_max_le_left hn), pow_one]
    exact (le_of_max_le_right hn).trans (self_le_tower k n)⟩

/-- Two upper bounds with one exponent and one threshold. -/
theorem Up.common {k : ℕ} (h1 : Up k f) (h2 : Up k g) : ∃ c N, 1 ≤ c ∧ 2 ≤ N ∧
    ∀ n, N ≤ n → f n ≤ tower k (n ^ c) ∧ g n ≤ tower k (n ^ c) := by
  obtain ⟨c, N, hc, hN⟩ := h1
  obtain ⟨d, M, hd, hM⟩ := h2
  refine ⟨c + d, max 2 (max N M), by omega, le_max_left _ _, fun n hn => ?_⟩
  have h2n : 2 ≤ n := le_of_max_le_left hn
  have h3 := le_of_max_le_right hn
  exact ⟨(hN n (le_of_max_le_left h3)).trans ((tower_strictMono k).monotone
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))),
    (hM n (le_of_max_le_right h3)).trans ((tower_strictMono k).monotone
      (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))⟩

theorem Up.add {k : ℕ} (h1 : Up k f) (h2 : Up k g) : Up k fun n => f n + g n := by
  obtain ⟨c, N, hc, h2N, hN⟩ := h1.common h2
  refine ⟨c + 1, N, by omega, fun n hn => ?_⟩
  obtain ⟨h3, h4⟩ := hN n hn
  have h5 : 1 ≤ n ^ c := Nat.pow_pos (by omega)
  calc f n + g n ≤ 2 * tower k (n ^ c) := by omega
    _ ≤ tower k (2 * n ^ c) := mul_tower_le (by norm_num) h5 k
    _ ≤ tower k (n ^ (c + 1)) := (tower_strictMono k).monotone (by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_left _ (h2N.trans hn))

theorem two_le_pow {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c) : 2 ≤ n ^ c :=
  hn.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hc) n)

theorem Up.mul {k : ℕ} (h1 : Up k f) (h2 : Up k g) : Up k fun n => f n * g n := by
  obtain ⟨c, N, hc, h2N, hN⟩ := h1.common h2
  refine ⟨c * 2, N, by omega, fun n hn => ?_⟩
  obtain ⟨h3, h4⟩ := hN n hn
  calc f n * g n ≤ tower k (n ^ c) * tower k (n ^ c) := Nat.mul_le_mul h3 h4
    _ = tower k (n ^ c) ^ 2 := (sq _).symm
    _ ≤ tower k ((n ^ c) ^ 2) := pow_tower_le (by norm_num) (two_le_pow (h2N.trans hn) hc) k
    _ = tower k (n ^ (c * 2)) := by rw [← pow_mul]

theorem Up.pow {k : ℕ} (h1 : Up (k + 1) f) (h2 : Up k g) : Up (k + 1) fun n => f n ^ g n := by
  obtain ⟨c, N, hc, h2N, hN⟩ := h1.common (h2.mono (Nat.le_succ k))
  obtain ⟨d, M, hd, hM⟩ := h2
  refine ⟨(c + d) * 2, max N M, by omega, fun n hn => ?_⟩
  have h3 := (hN n (le_of_max_le_left hn)).1
  have h4 := hM n (le_of_max_le_right hn)
  have h2n : 2 ≤ n := h2N.trans (le_of_max_le_left hn)
  have e1 : tower k (n ^ c) ≤ tower k (n ^ (c + d)) :=
    (tower_strictMono k).monotone (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _))
  have e2 : tower k (n ^ d) ≤ tower k (n ^ (c + d)) :=
    (tower_strictMono k).monotone (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _))
  calc f n ^ g n ≤ (2 ^ tower k (n ^ c)) ^ g n := Nat.pow_le_pow_left h3 _
    _ = 2 ^ (tower k (n ^ c) * g n) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (tower k (n ^ (c + d)) * tower k (n ^ (c + d))) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul e1 (h4.trans e2))
    _ = 2 ^ tower k (n ^ (c + d)) ^ 2 := by rw [sq]
    _ ≤ 2 ^ tower k ((n ^ (c + d)) ^ 2) := Nat.pow_le_pow_right (by norm_num)
        (pow_tower_le (by norm_num) (two_le_pow h2n (by omega)) k)
    _ = tower (k + 1) (n ^ ((c + d) * 2)) := by rw [← pow_mul]; rfl

theorem Up.pow_const {k b : ℕ} (hb : 1 ≤ b) (h : Up k f) : Up k fun n => f n ^ b := by
  obtain ⟨c, N, hc, hN⟩ := h
  refine ⟨c * b, max 2 N, Nat.mul_pos hc hb, fun n hn => ?_⟩
  calc f n ^ b ≤ tower k (n ^ c) ^ b := Nat.pow_le_pow_left (hN n (le_of_max_le_right hn)) _
    _ ≤ tower k ((n ^ c) ^ b) := pow_tower_le hb (two_le_pow (le_of_max_le_left hn) hc) k
    _ = tower k (n ^ (c * b)) := by rw [← pow_mul]

theorem Lo.ge {k : ℕ} (h : Lo k f) (b : ℕ) : ∃ N, ∀ n, N ≤ n → b ≤ f n := by
  obtain ⟨N, hN⟩ := h
  exact ⟨max N b, fun n hn => (le_of_max_le_right hn).trans ((self_le_tower k n).trans
    (hN n (le_of_max_le_left hn)))⟩

theorem Lo.of_le {k : ℕ} (h : Lo k f) (h1 : ∃ N, ∀ n, N ≤ n → f n ≤ g n) : Lo k g := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := h1
  exact ⟨max N M, fun n hn => (hN n (le_of_max_le_left hn)).trans (hM n (le_of_max_le_right hn))⟩

theorem Lo.pow {k : ℕ} (h : Lo k g) (h1 : ∃ N, ∀ n, N ≤ n → 2 ≤ f n) : Lo (k + 1) fun n => f n ^ g n := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := h1
  exact ⟨max N M, fun n hn => (Nat.pow_le_pow_right (by norm_num) (hN n (le_of_max_le_left hn))).trans
    (Nat.pow_le_pow_left (hM n (le_of_max_le_right hn)) _)⟩

theorem Pol.add (h1 : Pol f) (h2 : Pol g) : Pol fun n => f n + g n := by
  obtain ⟨p, N, hN⟩ := h1
  obtain ⟨q, M, hM⟩ := h2
  exact ⟨p + q, max N M, fun n hn => by
    show f n + g n = _
    rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), eval_add]⟩

theorem Pol.mul (h1 : Pol f) (h2 : Pol g) : Pol fun n => f n * g n := by
  obtain ⟨p, N, hN⟩ := h1
  obtain ⟨q, M, hM⟩ := h2
  exact ⟨p * q, max N M, fun n hn => by
    show f n * g n = _
    rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), eval_mul]⟩

theorem Cst.pol {c : ℕ} : Cst c f → Pol f
  | ⟨N, hN⟩ => ⟨C c, N, fun n hn => by rw [hN n hn, eval_C]⟩

/-- A function of height `k`. For the height zero it is a polynomial for large arguments. -/
def Hgt (k : ℕ) (f : ℕ → ℕ) : Prop := Lo k f ∧ Up k f ∧ (k = 0 → Pol f)

theorem Lo.one_le {k : ℕ} (h : Lo k f) : ∃ N, ∀ n, N ≤ n → 1 ≤ f n := h.ge 1

/-- A function that is defined by addition, multiplication and exponentiation is constant for large
arguments or it has a height. -/
theorem height_of_isExp (h : IsExp f) : (∃ c, Cst c f) ∨ ∃ k, Hgt k f := by
  induction h with
  | id => exact Or.inr ⟨0, ⟨0, fun _ _ => le_rfl⟩, ⟨1, 0, le_rfl, fun n _ => (pow_one n).ge⟩,
      fun _ => ⟨X, 0, fun n _ => eval_X.symm⟩⟩
  | const c => exact Or.inl ⟨c, 0, fun _ _ => rfl⟩
  | @add f g _ _ hf hg =>
    rcases hf with ⟨c, hc⟩ | ⟨k, h1, h2, h3⟩ <;> rcases hg with ⟨d, hd⟩ | ⟨l, h4, h5, h6⟩
    · obtain ⟨N, hN⟩ := hc
      obtain ⟨M, hM⟩ := hd
      exact Or.inl ⟨c + d, max N M, fun n hn => by
        show f n + g n = _
        rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
    · exact Or.inr ⟨l, h4.of_le ⟨0, fun n _ => Nat.le_add_left _ _⟩, (hc.up l).add h5,
        fun h => hc.pol.add (h6 h)⟩
    · exact Or.inr ⟨k, h1.of_le ⟨0, fun n _ => Nat.le_add_right _ _⟩, h2.add (hd.up k),
        fun h => (h3 h).add hd.pol⟩
    · refine Or.inr ⟨max k l, ?_, (h2.mono (le_max_left _ _)).add (h5.mono (le_max_right _ _)),
        fun h => (h3 (by omega)).add (h6 (by omega))⟩
      rcases le_total k l with hkl | hkl
      · rw [max_eq_right hkl]
        exact h4.of_le ⟨0, fun n _ => Nat.le_add_left _ _⟩
      · rw [max_eq_left hkl]
        exact h1.of_le ⟨0, fun n _ => Nat.le_add_right _ _⟩
  | @mul f g _ _ hf hg =>
    rcases hf with ⟨c, hc⟩ | ⟨k, h1, h2, h3⟩ <;> rcases hg with ⟨d, hd⟩ | ⟨l, h4, h5, h6⟩
    · obtain ⟨N, hN⟩ := hc
      obtain ⟨M, hM⟩ := hd
      exact Or.inl ⟨c * d, max N M, fun n hn => by
        show f n * g n = _
        rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
    · obtain ⟨N, hN⟩ := hc
      rcases Nat.eq_zero_or_pos c with rfl | hc0
      · exact Or.inl ⟨0, N, fun n hn => by
          show f n * g n = 0
          rw [hN n hn, zero_mul]⟩
      · exact Or.inr ⟨l, h4.of_le ⟨N, fun n hn => by
          show g n ≤ f n * g n
          rw [hN n hn]
          exact Nat.le_mul_of_pos_left _ hc0⟩, (Cst.up l ⟨N, hN⟩).mul h5, fun h => (Cst.pol ⟨N, hN⟩).mul (h6 h)⟩
    · obtain ⟨N, hN⟩ := hd
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · exact Or.inl ⟨0, N, fun n hn => by
          show f n * g n = 0
          rw [hN n hn, mul_zero]⟩
      · exact Or.inr ⟨k, h1.of_le ⟨N, fun n hn => by
          show f n ≤ f n * g n
          rw [hN n hn]
          exact Nat.le_mul_of_pos_right _ hd0⟩, h2.mul (Cst.up k ⟨N, hN⟩), fun h => (h3 h).mul (Cst.pol ⟨N, hN⟩)⟩
    · refine Or.inr ⟨max k l, ?_, (h2.mono (le_max_left _ _)).mul (h5.mono (le_max_right _ _)),
        fun h => (h3 (by omega)).mul (h6 (by omega))⟩
      rcases le_total k l with hkl | hkl
      · rw [max_eq_right hkl]
        obtain ⟨N, hN⟩ := h1.one_le
        exact h4.of_le ⟨N, fun n hn => Nat.le_mul_of_pos_left _ (hN n hn)⟩
      · rw [max_eq_left hkl]
        obtain ⟨N, hN⟩ := h4.one_le
        exact h1.of_le ⟨N, fun n hn => Nat.le_mul_of_pos_right _ (hN n hn)⟩
  | @pow f g _ _ hf hg =>
    rcases hg with ⟨d, M, hM⟩ | ⟨l, h4, h5, h6⟩
    · rcases hf with ⟨c, N, hN⟩ | ⟨k, h1, h2, h3⟩
      · exact Or.inl ⟨c ^ d, max N M, fun n hn => by
          show f n ^ g n = _
          rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn)]⟩
      · rcases Nat.eq_zero_or_pos d with rfl | hd0
        · exact Or.inl ⟨1, M, fun n hn => by
            show f n ^ g n = 1
            rw [hM n hn, pow_zero]⟩
        · refine Or.inr ⟨k, h1.of_le ⟨M, fun n hn => ?_⟩, ?_, fun h => ?_⟩
          · show f n ≤ f n ^ g n
            rw [hM n hn]
            exact Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hd0) _
          · obtain ⟨c, N, hc, hN⟩ := h2.pow_const hd0
            exact ⟨c, max N M, hc, fun n hn => by
              show f n ^ g n ≤ _
              rw [hM n (le_of_max_le_right hn)]
              exact hN n (le_of_max_le_left hn)⟩
          · obtain ⟨p, N, hN⟩ := h3 h
            exact ⟨p ^ d, max N M, fun n hn => by
              show f n ^ g n = _
              rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), eval_pow]⟩
    · rcases hf with ⟨c, N, hN⟩ | ⟨k, h1, h2, h3⟩
      · obtain ⟨M, hM⟩ := h4.one_le
        rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc
        · exact Or.inl ⟨0, max N M, fun n hn => by
            show f n ^ g n = 0
            rw [hN n (le_of_max_le_left hn)]
            exact zero_pow (Nat.one_le_iff_ne_zero.1 (hM n (le_of_max_le_right hn)))⟩
        · exact Or.inl ⟨1, N, fun n hn => by
            show f n ^ g n = 1
            rw [hN n hn, one_pow]⟩
        · exact Or.inr ⟨l + 1, h4.pow ⟨N, fun n hn => (hN n hn).symm ▸ hc⟩,
            (Cst.up (l + 1) ⟨N, hN⟩).pow h5, fun h => absurd h (Nat.succ_ne_zero _)⟩
      · refine Or.inr ⟨max (k - 1) l + 1, ?_, (h2.mono (by omega)).pow (h5.mono (le_max_right _ _)),
          fun h => absurd h (Nat.succ_ne_zero _)⟩
        rcases le_total (k - 1) l with hkl | hkl
        · rw [max_eq_right hkl]
          exact h4.pow (h1.ge 2)
        · rw [max_eq_left hkl]
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · have hl : l = 0 := by omega
            subst hl
            exact h4.pow (h1.ge 2)
          · rw [Nat.sub_add_cancel hk]
            obtain ⟨M, hM⟩ := h4.one_le
            exact h1.of_le ⟨M, fun n hn => Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 (hM n hn)) _⟩

theorem height_of_strictMono (h : IsExp f) (hf : StrictMono f) : ∃ k, Hgt k f := by
  refine (height_of_isExp h).resolve_left ?_
  rintro ⟨c, N, hN⟩
  have h1 := hf (Nat.lt_succ_self N)
  rw [hN N le_rfl, hN (N + 1) (Nat.le_succ N)] at h1
  exact lt_irrefl _ h1

theorem exists_pow_le_two_pow (c N : ℕ) : ∃ n, N ≤ n ∧ n ^ c ≤ 2 ^ n := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt c (one_lt_two : (1 : ℝ) < 2)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max N M, le_max_left _ _, ?_⟩
  have h1 := hM (max N M) (le_max_right _ _)
  rw [div_lt_one (by positivity)] at h1
  exact_mod_cast h1.le

/-- The rule `p q -> q x p` forces the height zero for the letter `x`. -/
theorem height_zero {P Q R : ℕ → ℕ} {i j k : ℕ} (hP : Hgt i P) (hQ : Hgt j Q) (hR : Hgt k R)
    (mP : StrictMono P) (mQ : StrictMono Q) (h : ∀ n, Q (R (P n)) < P (Q n)) : k = 0 := by
  by_contra hk
  obtain ⟨⟨N1, h1⟩, ⟨c, N2, hc, h2⟩, _⟩ := hP
  obtain ⟨⟨N3, h3⟩, ⟨d, N4, hd, h4⟩, _⟩ := hQ
  obtain ⟨⟨N5, h5⟩, _, _⟩ := hR
  obtain ⟨n, hn, h6⟩ := exists_pow_le_two_pow (d * c) (2 + N1 + N2 + N3 + N4 + N5)
  have self : ∀ {F : ℕ → ℕ}, StrictMono F → ∀ y, y ≤ F y := fun hF y => by
    have := add_le_of_strictMono hF 0 y
    rw [Nat.zero_add] at this
    omega
  have u1 : P (Q n) ≤ tower (i + j) (2 ^ n) := by
    calc P (Q n) ≤ tower i (Q n ^ c) := h2 _ ((by omega : N2 ≤ n).trans (self mQ n))
      _ ≤ tower i (tower j (n ^ d) ^ c) :=
          (tower_strictMono i).monotone (Nat.pow_le_pow_left (h4 n (by omega)) c)
      _ ≤ tower i (tower j ((n ^ d) ^ c)) :=
          (tower_strictMono i).monotone (pow_tower_le hc (two_le_pow (by omega) hd) j)
      _ = tower (i + j) (n ^ (d * c)) := by rw [tower_add, pow_mul]
      _ ≤ tower (i + j) (2 ^ n) := (tower_strictMono _).monotone h6
  have hPn : n ≤ P n := self mP n
  have hR1 : tower 1 (P n) ≤ R (P n) :=
    (tower_le (Nat.one_le_iff_ne_zero.2 hk) _).trans (h5 _ (by omega))
  have hRn : P n ≤ R (P n) := (tower_le_succ 0 _).trans hR1
  have u2 : tower (i + j) (2 ^ n) ≤ Q (R (P n)) := by
    calc tower (i + j) (2 ^ n) = tower j (tower 1 (tower i n)) := by
          rw [tower_add, tower_add, show (2 : ℕ) ^ n = tower 1 n from rfl, tower_add]
          congr 1
          omega
      _ ≤ tower j (tower 1 (P n)) :=
          (tower_strictMono j).monotone ((tower_strictMono 1).monotone (h1 n (by omega)))
      _ ≤ tower j (R (P n)) := (tower_strictMono j).monotone hR1
      _ ≤ Q (R (P n)) := h3 _ (by omega)
  exact absurd (h n) (not_lt.2 (u1.trans u2))

end Towers

/-! ## Exponential interpretations of the enlarged system -/

section ExpRules

variable {rs : List (List ℕ × List ℕ)}

/-- Strictly monotone functions that are defined by addition, multiplication and exponentiation lower the
value of the left side of every rule. -/
def ExpOriented (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ f : ℕ → ℕ → ℕ, (∀ a, StrictMono (f a) ∧ IsExp (f a)) ∧ ∀ ρ ∈ rs, ∀ x, wval f ρ.2 x < wval f ρ.1 x

/-- The same with the function `2 ^ n` and polynomials with natural coefficients only. -/
def BasicExpOriented (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ f : ℕ → ℕ → ℕ, (∀ a, StrictMono (f a) ∧
    ((f a = fun n => 2 ^ n) ∨ ∃ p : ℕ[X], f a = fun n => p.eval n)) ∧
    ∀ ρ ∈ rs, ∀ x, wval f ρ.2 x < wval f ρ.1 x

theorem isExp_poly (p : ℕ[X]) : IsExp fun n => p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun n => (p + q).eval n) = fun n => p.eval n + q.eval n := funext fun n => eval_add
    rw [h]
    exact hp.add hq
  | monomial k a =>
    have h : (fun n => (monomial k a).eval n) = fun n => a * n ^ k := funext fun n => eval_monomial
    rw [h]
    exact (IsExp.const a).mul (IsExp.id.pow (IsExp.const k))

theorem exp_of_basic (h : BasicExpOriented rs) : ExpOriented rs := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨f, fun a => ⟨(h1 a).1, ?_⟩, h2⟩
  rcases (h1 a).2 with h3 | ⟨p, h3⟩ <;> rw [h3]
  · exact (IsExp.const 2).pow IsExp.id
  · exact isExp_poly p

/-- Strictly monotone functions that are polynomials for large arguments give polynomials for all
arguments, after a shift of the arguments. -/
theorem poly_of_pol {f : ℕ → ℕ → ℕ} (hf : ∀ a, StrictMono (f a)) (h1 : ∀ a ∈ ruleLetters rs, Pol (f (a + 2)))
    (h2 : ∀ ρ ∈ rs, ∀ x, wval f (up ρ.2) x < wval f (up ρ.1) x) : PolyOriented rs := by
  classical
  have hpol : ∀ a, ∃ p : ℕ[X], ∃ N, a ∈ ruleLetters rs → ∀ n, N ≤ n → f (a + 2) n = p.eval n := fun a => by
    by_cases ha : a ∈ ruleLetters rs
    · obtain ⟨p, N, hN⟩ := h1 a ha
      exact ⟨p, N, fun _ => hN⟩
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose p M hp using hpol
  let N := (ruleLetters rs).toFinset.sup M
  have hN : ∀ a ∈ ruleLetters rs, M a ≤ N := fun a ha => Finset.le_sup (f := M) (List.mem_toFinset.2 ha)
  have self : ∀ a y, y ≤ f a y := fun a y => by
    have := add_le_of_strictMono (hf a) 0 y
    rw [Nat.zero_add] at this
    omega
  let g : ℕ → ℕ → ℕ := fun a n => if a ∈ ruleLetters rs then f (a + 2) (n + N) - N else n
  have hg : ∀ a ∈ ruleLetters rs, ∀ n, g a n + N = f (a + 2) (n + N) := fun a ha n => by
    show (if a ∈ ruleLetters rs then f (a + 2) (n + N) - N else n) + N = _
    rw [if_pos ha]
    have := self (a + 2) (n + N)
    omega
  have hw : ∀ w : List ℕ, (∀ a ∈ w, a ∈ ruleLetters rs) → ∀ x,
      wval g w x + N = wval f (up w) (x + N) := by
    intro w hw x
    induction w with
    | nil => rfl
    | cons a w ih =>
      show g a (wval g w x) + N = f (a + 2) (wval f (up w) (x + N))
      rw [hg a (hw a List.mem_cons_self), ih fun b hb => hw b (List.mem_cons_of_mem _ hb)]
  refine ⟨g, fun a => ⟨fun x y hxy => ?_, ?_⟩, fun ρ hρ x => ?_⟩
  · by_cases ha : a ∈ ruleLetters rs
    · have h3 := hg a ha x
      have h4 := hg a ha y
      have h5 := hf (a + 2) (Nat.add_lt_add_right hxy N)
      omega
    · show (if a ∈ ruleLetters rs then _ else x) < if a ∈ ruleLetters rs then _ else y
      rwa [if_neg ha, if_neg ha]
  · by_cases ha : a ∈ ruleLetters rs
    · refine ⟨((p a).map (Nat.castRingHom ℝ)).comp (X + C (N : ℝ)) - C (N : ℝ), fun n => ?_⟩
      have h3 := hg a ha n
      rw [hp a ha (n + N) ((hN a ha).trans (Nat.le_add_left _ _))] at h3
      have h4 : ((g a n : ℕ) : ℝ) + N = ((p a).eval (n + N) : ℕ) := by exact_mod_cast h3
      rw [eval_sub, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
        eval_natCast_map (Nat.castRingHom ℝ) (p a) (n + N)]
      exact eq_sub_of_add_eq h4
    · refine ⟨X, fun n => ?_⟩
      rw [eval_X]
      show ((if a ∈ ruleLetters rs then _ else n : ℕ) : ℝ) = n
      rw [if_neg ha]
  · have h3 := h2 ρ hρ (x + N)
    have h4 := hw _ (mem_ruleLetters hρ).1 x
    have h5 := hw _ (mem_ruleLetters hρ).2 x
    omega

/-- First part. An exponential interpretation of the enlarged system gives a polynomial
interpretation of the system. -/
theorem poly_of_exp (h : ExpOriented (degSys rs)) : PolyOriented rs := by
  obtain ⟨f, h1, h2⟩ := h
  have hf := fun a => (h1 a).1
  choose k hk using fun a => height_of_strictMono (h1 a).2 (h1 a).1
  refine poly_of_pol hf (fun a ha => ?_) fun ρ hρ => h2 (up ρ.1, up ρ.2)
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun ρ => (up ρ.1, up ρ.2)) hρ))
  have h3 := h2 (degRule a) (List.mem_append_right _ (List.mem_map_of_mem ha))
  exact (hk (a + 2)).2.2 (height_zero (hk 0) (hk 1) (hk (a + 2)) (hf 0) (hf 1) h3)

theorem eval_le_pow (p : ℕ[X]) {m : ℕ} (hm : 1 ≤ m) : p.eval m ≤ p.eval 1 * m ^ p.natDegree := by
  rw [eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

/-- A square of an exponential function outgrows the square of a polynomial of an exponential function. -/
theorem exp_estimate (P : ℕ[X]) (h3 : 1 ≤ P.eval 1) {K : ℕ} (h2 : 2 * P.eval 1 + P.natDegree + 4 ≤ K) (x : ℕ) :
    (P.eval (2 ^ x) + K) ^ 2 < 2 ^ (x + K) ^ 2 := by
  set s := P.eval 1 with hs
  set d := P.natDegree with hd
  have h4 : P.eval (2 ^ x) ≤ 2 ^ (s + x * d) := by
    calc P.eval (2 ^ x) ≤ s * (2 ^ x) ^ d := eval_le_pow _ (Nat.pow_pos (by norm_num))
      _ ≤ 2 ^ s * (2 ^ x) ^ d := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (s + x * d) := by rw [← pow_mul, ← pow_add]
  have h5 : P.eval (2 ^ x) + K ≤ 2 ^ (s + x * d + K) := by
    have e1 : 2 ≤ 2 ^ (s + x * d) := Nat.le_self_pow (by omega) 2
    have e2 : 2 ≤ 2 ^ K := Nat.le_self_pow (by omega) 2
    have e3 : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
    rw [pow_add]
    nlinarith
  calc (P.eval (2 ^ x) + K) ^ 2 ≤ (2 ^ (s + x * d + K)) ^ 2 := Nat.pow_le_pow_left h5 2
    _ = 2 ^ ((s + x * d + K) * 2) := by rw [← pow_mul]
    _ < 2 ^ (x + K) ^ 2 := by
        refine Nat.pow_lt_pow_right (by norm_num) ?_
        have e1 : x * d ≤ x * K := Nat.mul_le_mul_left _ (by omega)
        nlinarith

/-- Second part. A polynomial interpretation of the system with natural coefficients gives an
exponential interpretation of the enlarged system. -/
theorem exp_of_poly (h : NatPolyOriented rs) : BasicExpOriented (degSys rs) := by
  obtain ⟨p, hp, h⟩ := h
  let K := (ruleLetters rs).toFinset.sup (fun y => 2 * (p y).eval 1 + (p y).natDegree) + 4
  have hK : ∀ y ∈ ruleLetters rs, 2 * (p y).eval 1 + (p y).natDegree + 4 ≤ K := fun y hy =>
    Nat.add_le_add_right (Finset.le_sup (f := fun y => 2 * (p y).eval 1 + (p y).natDegree)
      (List.mem_toFinset.2 hy)) 4
  let f : ℕ → ℕ → ℕ := fun
    | 0, n => 2 ^ n
    | 1, n => (n + K) ^ 2
    | y + 2, n => (p y).eval n
  refine ⟨f, fun a => ?_, fun ρ hρ x => ?_⟩
  · match a with
    | 0 => exact ⟨fun x y hxy => Nat.pow_lt_pow_right (by norm_num) hxy, Or.inl rfl⟩
    | 1 =>
      refine ⟨fun x y hxy => Nat.pow_lt_pow_left (Nat.add_lt_add_right hxy K) (by norm_num),
        Or.inr ⟨(X + C K) ^ 2, funext fun n => ?_⟩⟩
      show (n + K) ^ 2 = ((X + C K) ^ 2 : ℕ[X]).eval n
      rw [eval_pow, eval_add, eval_X, eval_C]
    | y + 2 => exact ⟨hp y, Or.inr ⟨p y, rfl⟩⟩
  · rcases List.mem_append.1 hρ with h1 | h1
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 h1
      show wval f (up σ.2) x < wval f (up σ.1) x
      rw [wval_up, wval_up]
      exact h σ hσ x
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
      exact exp_estimate (p y) (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hp y Nat.zero_lt_one)))
        (hK y hy) x

/-- Exponential interpretations orient the twice enlarged system if and only if linear functions
orient the system `rs`. -/
theorem expSys_iff {T : Prop} (h1 : BasicExpOriented (degSys (degSys rs)) → T)
    (h2 : T → ExpOriented (degSys (degSys rs))) : T ↔ LinOriented rs :=
  ⟨fun h => linear_of_degSys (poly_of_exp (h2 h)), fun h => h1 (exp_of_poly (degSys_of_linear h))⟩

/-- The hypothesis is Matiyasevich's theorem. No computable function decides, for the finite
terminating string rewriting systems, if an exponential interpretation orients all rules. The class `X` of
the orientable systems is arbitrary between the functions `2 ^ n` and polynomials on one side, and all
functions that are defined by addition, multiplication and exponentiation on the other side. -/
theorem not_computable_strings_exp (matiyasevich : ¬ ComputablePred (SolvablePos ℕ))
    {X : List (List ℕ × List ℕ) → Prop} (h1 : ∀ rs, BasicExpOriented rs → X rs)
    (h2 : ∀ rs, X rs → ExpOriented rs) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ X rs) := by
  rintro ⟨f, hf, h⟩
  refine not_computable_linear matiyasevich ⟨fun rs => f (degSys (degSys rs)),
    hf.comp (degSys_primrec.comp degSys_primrec).to_comp, fun rs hrs => ?_⟩
  show f (degSys (degSys rs)) = true ↔ LinOriented rs
  rw [h _ (degSys_terminates (degSys_terminates hrs))]
  exact expSys_iff (h1 _) (h2 _)

/-- The rule `z a b -> a z b a`, with `a = 0`, `b = 1` and `z = 2`, has an exponential interpretation
and no polynomial interpretation. -/
theorem exponential_not_polynomial : BasicExpOriented [([2, 0, 1], [0, 2, 1, 0])] ∧
    ¬ PolyOriented [([2, 0, 1], [0, 2, 1, 0])] := by
  constructor
  · let f : ℕ → ℕ → ℕ := fun
      | 0, n => n ^ 2
      | 1, n => 3 * n + 3
      | _ + 2, n => 2 ^ n
    refine ⟨f, fun a => ?_, fun ρ hρ x => ?_⟩
    · match a with
      | 0 =>
        refine ⟨fun x y hxy => Nat.pow_lt_pow_left hxy (by norm_num), Or.inr ⟨X ^ 2, funext fun n => ?_⟩⟩
        show n ^ 2 = (X ^ 2 : ℕ[X]).eval n
        rw [eval_pow, eval_X]
      | 1 =>
        refine ⟨fun x y hxy => by
          show 3 * x + 3 < 3 * y + 3
          omega, Or.inr ⟨C 3 * X + C 3, funext fun n => ?_⟩⟩
        show 3 * n + 3 = (C 3 * X + C 3 : ℕ[X]).eval n
        rw [eval_add, eval_mul, eval_X, eval_C]
      | a + 2 => exact ⟨fun x y hxy => Nat.pow_lt_pow_right (by norm_num) hxy, Or.inl rfl⟩
    · rw [List.mem_singleton] at hρ
      subst hρ
      show (2 ^ (3 * x ^ 2 + 3)) ^ 2 < 2 ^ (3 * x + 3) ^ 2
      rw [← pow_mul]
      refine Nat.pow_lt_pow_right (by norm_num) ?_
      rw [show (3 * x + 3) ^ 2 = (3 * x ^ 2 + 3) * 2 + (3 * x ^ 2 + 18 * x + 3) by ring]
      exact Nat.lt_add_of_pos_right (by positivity)
  · intro h
    have key : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → m 0 = 1 →
        pre m 0 [2, 0, 1] < pre m 0 [0, 2, 1, 0] ∧ pre m 1 [2, 0, 1] = pre m 1 [0, 2, 1, 0] ∧
          pre m 2 [2, 0, 1] = pre m 2 [0, 2, 1, 0] := fun m hm h0 => by
      have h1 := Nat.le_mul_of_pos_right (m 2) (hm 1)
      simp [pre, h0]
      omega
    rcases (onePoly_iff _ polyOriented_of_nat id).1 h with h1 | ⟨m, hm, hmA, a, ha, h1⟩
    · rcases (oneRule_iff _).1 h1 with ⟨a, ha, h2⟩ | ⟨m, hm, hmA, a, ha, h2⟩
      · revert h2
        revert a
        decide
      · obtain ⟨h3, h4, h5⟩ := key m hm (hmA 0 (by decide))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact absurd h2 (not_lt.2 h5.le)
        · exact absurd h2 (not_lt.2 h3.le)
        · exact absurd h2 (not_lt.2 h4.le)
    · obtain ⟨h3, _, _⟩ := key m hm (hmA 0 (by decide))
      have h4 : a = 0 := by
        have h5 : a ∈ [0, 2, 1, 0] := List.count_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) ha)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd ha (by decide)
        · exact absurd ha (by decide)
        · rfl
      subst h4
      exact absurd h1 h3.ne

end ExpRules

end ObservationBoundary.Meta.MatrixTermination
