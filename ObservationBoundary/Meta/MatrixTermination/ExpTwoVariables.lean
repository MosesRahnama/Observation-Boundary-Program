/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StatementForms

set_option autoImplicit false

/-!
# Exponential functions of two variables

A function of two natural numbers that is defined by addition, multiplication and exponentiation has the same
height in one argument for all values of the other argument from two on. If its values on the diagonal have a
polynomial bound, it is a polynomial with natural coefficients on the numbers from two on, and its degree in
one argument does not depend on the other argument. If the values on the diagonal have a linear bound, the
function is affine there.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial Filter

/-! ## Heights of sums, products and powers -/

section HeightOps

variable {f g : ℕ → ℕ} {k l c : ℕ}

theorem Hgt.add_cst (h : Hgt k f) (hg : Cst c g) : Hgt k fun n => f n + g n :=
  ⟨h.1.of_le ⟨0, fun _ _ => Nat.le_add_right _ _⟩, h.2.1.add (hg.up k), fun h0 => (h.2.2 h0).add hg.pol⟩

theorem Hgt.cst_add (hf : Cst c f) (h : Hgt k g) : Hgt k fun n => f n + g n :=
  ⟨h.1.of_le ⟨0, fun _ _ => Nat.le_add_left _ _⟩, (hf.up k).add h.2.1, fun h0 => hf.pol.add (h.2.2 h0)⟩

theorem Hgt.add (h1 : Hgt k f) (h2 : Hgt l g) : Hgt (max k l) fun n => f n + g n := by
  refine ⟨?_, (h1.2.1.mono (le_max_left _ _)).add (h2.2.1.mono (le_max_right _ _)),
    fun h => (h1.2.2 (by omega)).add (h2.2.2 (by omega))⟩
  rcases le_total k l with hkl | hkl
  · rw [max_eq_right hkl]
    exact h2.1.of_le ⟨0, fun n _ => Nat.le_add_left _ _⟩
  · rw [max_eq_left hkl]
    exact h1.1.of_le ⟨0, fun n _ => Nat.le_add_right _ _⟩

theorem Hgt.mul_cst (hc : 1 ≤ c) (h : Hgt k f) (hg : Cst c g) : Hgt k fun n => f n * g n := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨h.1.of_le ⟨N, fun n hn => ?_⟩, h.2.1.mul (Cst.up k ⟨N, hN⟩), fun h0 => (h.2.2 h0).mul (Cst.pol ⟨N, hN⟩)⟩
  show f n ≤ f n * g n
  rw [hN n hn]
  exact Nat.le_mul_of_pos_right _ hc

theorem Hgt.cst_mul (hc : 1 ≤ c) (hf : Cst c f) (h : Hgt k g) : Hgt k fun n => f n * g n := by
  have h1 := Hgt.mul_cst hc h hf
  have h2 : (fun n => g n * f n) = fun n => f n * g n := funext fun n => mul_comm _ _
  rwa [h2] at h1

theorem Hgt.mul (h1 : Hgt k f) (h2 : Hgt l g) : Hgt (max k l) fun n => f n * g n := by
  refine ⟨?_, (h1.2.1.mono (le_max_left _ _)).mul (h2.2.1.mono (le_max_right _ _)),
    fun h => (h1.2.2 (by omega)).mul (h2.2.2 (by omega))⟩
  rcases le_total k l with hkl | hkl
  · rw [max_eq_right hkl]
    obtain ⟨N, hN⟩ := h1.1.one_le
    exact h2.1.of_le ⟨N, fun n hn => Nat.le_mul_of_pos_left _ (hN n hn)⟩
  · rw [max_eq_left hkl]
    obtain ⟨N, hN⟩ := h2.1.one_le
    exact h1.1.of_le ⟨N, fun n hn => Nat.le_mul_of_pos_right _ (hN n hn)⟩

theorem Hgt.pow_cst (hc : 1 ≤ c) (h : Hgt k f) (hg : Cst c g) : Hgt k fun n => f n ^ g n := by
  obtain ⟨M, hM⟩ := hg
  refine ⟨h.1.of_le ⟨M, fun n hn => ?_⟩, ?_, fun h0 => ?_⟩
  · show f n ≤ f n ^ g n
    rw [hM n hn]
    exact Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 hc) _
  · obtain ⟨d, N, hd, hN⟩ := h.2.1.pow_const hc
    exact ⟨d, max N M, hd, fun n hn => by
      show f n ^ g n ≤ _
      rw [hM n (le_of_max_le_right hn)]
      exact hN n (le_of_max_le_left hn)⟩
  · obtain ⟨p, N, hN⟩ := h.2.2 h0
    exact ⟨p ^ c, max N M, fun n hn => by
      show f n ^ g n = _
      rw [hN n (le_of_max_le_left hn), hM n (le_of_max_le_right hn), eval_pow]⟩

theorem Hgt.cst_pow (hc : 2 ≤ c) (hf : Cst c f) (h : Hgt l g) : Hgt (l + 1) fun n => f n ^ g n := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨h.1.pow ⟨N, fun n hn => (hN n hn).symm ▸ hc⟩, (Cst.up (l + 1) ⟨N, hN⟩).pow h.2.1,
    fun h => absurd h (Nat.succ_ne_zero _)⟩

theorem Hgt.pow (h1 : Hgt k f) (h2 : Hgt l g) : Hgt (max (k - 1) l + 1) fun n => f n ^ g n := by
  refine ⟨?_, (h1.2.1.mono (by omega)).pow (h2.2.1.mono (le_max_right _ _)), fun h => absurd h (Nat.succ_ne_zero _)⟩
  rcases le_total (k - 1) l with hkl | hkl
  · rw [max_eq_right hkl]
    exact h2.1.pow (h1.1.ge 2)
  · rw [max_eq_left hkl]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hl : l = 0 := by omega
      subst hl
      exact h2.1.pow (h1.1.ge 2)
    · rw [Nat.sub_add_cancel hk]
      obtain ⟨M, hM⟩ := h2.1.one_le
      exact h1.1.of_le ⟨M, fun n hn => Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 (hM n hn)) _⟩

end HeightOps

/-! ## Two variables -/

section TwoVariables

/-- The functions of two natural numbers that are defined by addition, multiplication and exponentiation. -/
inductive IsExp2 : (ℕ → ℕ → ℕ) → Prop
  | fst : IsExp2 fun x _ => x
  | snd : IsExp2 fun _ y => y
  | const (c : ℕ) : IsExp2 fun _ _ => c
  | add {e₁ e₂ : ℕ → ℕ → ℕ} : IsExp2 e₁ → IsExp2 e₂ → IsExp2 fun x y => e₁ x y + e₂ x y
  | mul {e₁ e₂ : ℕ → ℕ → ℕ} : IsExp2 e₁ → IsExp2 e₂ → IsExp2 fun x y => e₁ x y * e₂ x y
  | pow {e₁ e₂ : ℕ → ℕ → ℕ} : IsExp2 e₁ → IsExp2 e₂ → IsExp2 fun x y => e₁ x y ^ e₂ x y

/-- The polynomials in two variables with natural coefficients. -/
inductive IsPol2 : (ℕ → ℕ → ℕ) → Prop
  | fst : IsPol2 fun x _ => x
  | snd : IsPol2 fun _ y => y
  | const (c : ℕ) : IsPol2 fun _ _ => c
  | add {e₁ e₂ : ℕ → ℕ → ℕ} : IsPol2 e₁ → IsPol2 e₂ → IsPol2 fun x y => e₁ x y + e₂ x y
  | mul {e₁ e₂ : ℕ → ℕ → ℕ} : IsPol2 e₁ → IsPol2 e₂ → IsPol2 fun x y => e₁ x y * e₂ x y

variable {e : ℕ → ℕ → ℕ}

theorem IsExp2.swap (h : IsExp2 e) : IsExp2 fun x y => e y x := by
  induction h with
  | fst => exact .snd
  | snd => exact .fst
  | const c => exact .const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | pow _ _ h1 h2 => exact h1.pow h2

theorem IsPol2.swap (h : IsPol2 e) : IsPol2 fun x y => e y x := by
  induction h with
  | fst => exact .snd
  | snd => exact .fst
  | const c => exact .const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2

theorem IsExp2.diag (h : IsExp2 e) : IsExp fun x => e x x := by
  induction h with
  | fst => exact .id
  | snd => exact .id
  | const c => exact .const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | pow _ _ h1 h2 => exact h1.pow h2

theorem IsExp.two {f : ℕ → ℕ} (h : IsExp f) : IsExp2 fun x _ => f x := by
  induction h with
  | id => exact .fst
  | const c => exact .const c
  | add _ _ h1 h2 => exact h1.add h2
  | mul _ _ h1 h2 => exact h1.mul h2
  | pow _ _ h1 h2 => exact h1.pow h2

theorem IsPol2.pow_const (h : IsPol2 e) (n : ℕ) : IsPol2 fun x y => e x y ^ n := by
  induction n with
  | zero =>
    have h1 : (fun x y => e x y ^ 0) = fun _ _ => 1 := funext fun x => funext fun y => pow_zero _
    rw [h1]
    exact .const 1
  | succ n ih =>
    have h1 : (fun x y => e x y ^ (n + 1)) = fun x y => e x y ^ n * e x y :=
      funext fun x => funext fun y => pow_succ _ _
    rw [h1]
    exact ih.mul h

/-- On the numbers from two on the function is constant, or its values are at least two and the
values on the diagonal are at least the argument. -/
theorem class2 (h : IsExp2 e) : (∃ c, ∀ x y, 2 ≤ x → 2 ≤ y → e x y = c) ∨
    ((∀ x y, 2 ≤ x → 2 ≤ y → 2 ≤ e x y) ∧ ∀ t, 2 ≤ t → t ≤ e t t) := by
  induction h with
  | fst => exact Or.inr ⟨fun _ _ hx _ => hx, fun _ _ => le_rfl⟩
  | snd => exact Or.inr ⟨fun _ _ _ hy => hy, fun _ _ => le_rfl⟩
  | const c => exact Or.inl ⟨c, fun _ _ _ _ => rfl⟩
  | @add e₁ e₂ _ _ h1 h2 =>
    rcases h1 with ⟨c, h1⟩ | ⟨h1, h1'⟩
    · rcases h2 with ⟨d, h2⟩ | ⟨h2, h2'⟩
      · exact Or.inl ⟨c + d, fun x y hx hy => by
          show e₁ x y + e₂ x y = _
          rw [h1 x y hx hy, h2 x y hx hy]⟩
      · exact Or.inr ⟨fun x y hx hy => (h2 x y hx hy).trans (Nat.le_add_left _ _),
          fun t ht => (h2' t ht).trans (Nat.le_add_left _ _)⟩
    · exact Or.inr ⟨fun x y hx hy => (h1 x y hx hy).trans (Nat.le_add_right _ _),
        fun t ht => (h1' t ht).trans (Nat.le_add_right _ _)⟩
  | @mul e₁ e₂ _ _ h1 h2 =>
    have big : ∀ {a b : ℕ → ℕ → ℕ}, ((∀ x y, 2 ≤ x → 2 ≤ y → 2 ≤ a x y) ∧ ∀ t, 2 ≤ t → t ≤ a t t) →
        (∀ x y, 2 ≤ x → 2 ≤ y → 1 ≤ b x y) →
        ((∀ x y, 2 ≤ x → 2 ≤ y → 2 ≤ a x y * b x y) ∧ ∀ t, 2 ≤ t → t ≤ a t t * b t t) := fun ha hb =>
      ⟨fun x y hx hy => (ha.1 x y hx hy).trans (Nat.le_mul_of_pos_right _ (hb x y hx hy)),
        fun t ht => (ha.2 t ht).trans (Nat.le_mul_of_pos_right _ (hb t t ht ht))⟩
    have comm : (fun x y => e₂ x y * e₁ x y) = fun x y => e₁ x y * e₂ x y :=
      funext fun x => funext fun y => mul_comm _ _
    rcases h1 with ⟨c, h1⟩ | h1
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · exact Or.inl ⟨0, fun x y hx hy => by
          show e₁ x y * e₂ x y = 0
          rw [h1 x y hx hy, zero_mul]⟩
      rcases h2 with ⟨d, h2⟩ | h2
      · exact Or.inl ⟨c * d, fun x y hx hy => by
          show e₁ x y * e₂ x y = _
          rw [h1 x y hx hy, h2 x y hx hy]⟩
      · refine Or.inr ?_
        have h3 := big h2 (b := e₁) fun x y hx hy => by rw [h1 x y hx hy]; exact hc
        exact ⟨fun x y hx hy => by
            show 2 ≤ e₁ x y * e₂ x y
            rw [mul_comm]
            exact h3.1 x y hx hy, fun t ht => by
            show t ≤ e₁ t t * e₂ t t
            rw [mul_comm]
            exact h3.2 t ht⟩
    · rcases h2 with ⟨d, h2⟩ | h2
      · rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact Or.inl ⟨0, fun x y hx hy => by
            show e₁ x y * e₂ x y = 0
            rw [h2 x y hx hy, mul_zero]⟩
        · exact Or.inr (big h1 fun x y hx hy => by rw [h2 x y hx hy]; exact hd)
      · exact Or.inr (big h1 fun x y hx hy => one_le_two.trans (h2.1 x y hx hy))
  | @pow e₁ e₂ _ _ h1 h2 =>
    rcases h2 with ⟨d, h2⟩ | h2
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact Or.inl ⟨1, fun x y hx hy => by
          show e₁ x y ^ e₂ x y = 1
          rw [h2 x y hx hy, pow_zero]⟩
      rcases h1 with ⟨c, h1⟩ | h1
      · exact Or.inl ⟨c ^ d, fun x y hx hy => by
          show e₁ x y ^ e₂ x y = _
          rw [h1 x y hx hy, h2 x y hx hy]⟩
      · refine Or.inr ⟨fun x y hx hy => ?_, fun t ht => ?_⟩
        · show 2 ≤ e₁ x y ^ e₂ x y
          rw [h2 x y hx hy]
          exact (h1.1 x y hx hy).trans (Nat.le_self_pow hd.ne' _)
        · show t ≤ e₁ t t ^ e₂ t t
          rw [h2 t t ht ht]
          exact (h1.2 t ht).trans (Nat.le_self_pow hd.ne' _)
    · have large : (∀ x y, 2 ≤ x → 2 ≤ y → 2 ≤ e₁ x y) →
          ((∀ x y, 2 ≤ x → 2 ≤ y → 2 ≤ e₁ x y ^ e₂ x y) ∧ ∀ t, 2 ≤ t → t ≤ e₁ t t ^ e₂ t t) := fun h =>
        ⟨fun x y hx hy => (h x y hx hy).trans (Nat.le_self_pow (by have := h2.1 x y hx hy; omega) _),
          fun t ht => (h2.2 t ht).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (h t t ht ht) _))⟩
      rcases h1 with ⟨c, h1⟩ | h1
      · rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc
        · exact Or.inl ⟨0, fun x y hx hy => by
            show e₁ x y ^ e₂ x y = 0
            rw [h1 x y hx hy]
            exact zero_pow (by have := h2.1 x y hx hy; omega)⟩
        · exact Or.inl ⟨1, fun x y hx hy => by
            show e₁ x y ^ e₂ x y = 1
            rw [h1 x y hx hy, one_pow]⟩
        · exact Or.inr (large fun x y hx hy => by rw [h1 x y hx hy]; exact hc)
      · exact Or.inr (large h1.1)

theorem cst_of {c : ℕ} (h : ∀ x y, 2 ≤ x → 2 ≤ y → e x y = c) {y : ℕ} (hy : 2 ≤ y) : Cst c fun x => e x y :=
  ⟨2, fun x hx => h x y hx hy⟩

/-- For all values of the second argument from two on, the function of the first argument is constant
for large arguments, or it has one height that does not depend on the second argument. -/
theorem height2 (h : IsExp2 e) : (∀ y, 2 ≤ y → ∃ c, Cst c fun x => e x y) ∨
    ∃ k, ∀ y, 2 ≤ y → Hgt k fun x => e x y := by
  have cst2 : ∀ {a : ℕ → ℕ → ℕ} {c y : ℕ}, (∀ x y, 2 ≤ x → 2 ≤ y → 2 ≤ a x y) → 2 ≤ y → Cst c (fun x => a x y) →
      2 ≤ c := fun {a c y} ha hy ⟨N, hN⟩ => by
    rw [← hN (max N 2) (le_max_left _ _)]
    exact ha _ y (le_max_right _ _) hy
  induction h with
  | fst => exact Or.inr ⟨0, fun y _ => ⟨⟨0, fun _ _ => le_rfl⟩, ⟨1, 0, le_rfl, fun n _ => (pow_one n).ge⟩,
      fun _ => ⟨X, 0, fun _ _ => eval_X.symm⟩⟩⟩
  | snd => exact Or.inl fun y _ => ⟨y, 0, fun _ _ => rfl⟩
  | const c => exact Or.inl fun y _ => ⟨c, 0, fun _ _ => rfl⟩
  | @add e₁ e₂ _ _ h1 h2 =>
    rcases h1 with h1 | ⟨k, h1⟩ <;> rcases h2 with h2 | ⟨l, h2⟩
    · refine Or.inl fun y hy => ?_
      obtain ⟨c, N, hN⟩ := h1 y hy
      obtain ⟨d, M, hM⟩ := h2 y hy
      exact ⟨c + d, max N M, fun n hn => by
        show e₁ n y + e₂ n y = _
        rw [show e₁ n y = c from hN n (le_of_max_le_left hn), show e₂ n y = d from hM n (le_of_max_le_right hn)]⟩
    · refine Or.inr ⟨l, fun y hy => ?_⟩
      obtain ⟨c, hc⟩ := h1 y hy
      exact Hgt.cst_add hc (h2 y hy)
    · refine Or.inr ⟨k, fun y hy => ?_⟩
      obtain ⟨c, hc⟩ := h2 y hy
      exact (h1 y hy).add_cst hc
    · exact Or.inr ⟨max k l, fun y hy => (h1 y hy).add (h2 y hy)⟩
  | @mul e₁ e₂ i1 i2 h1 h2 =>
    have zero : ((∀ x y, 2 ≤ x → 2 ≤ y → e₁ x y = 0) ∨ ∀ x y, 2 ≤ x → 2 ≤ y → e₂ x y = 0) →
        ∀ y, 2 ≤ y → ∃ c, Cst c fun x => e₁ x y * e₂ x y := by
      rintro (h | h) y hy
      · exact ⟨0, 2, fun x hx => by
          show e₁ x y * e₂ x y = 0
          rw [h x y hx hy, zero_mul]⟩
      · exact ⟨0, 2, fun x hx => by
          show e₁ x y * e₂ x y = 0
          rw [h x y hx hy, mul_zero]⟩
    have pos : ∀ {a : ℕ → ℕ → ℕ}, IsExp2 a → ¬ (∀ x y, 2 ≤ x → 2 ≤ y → a x y = 0) →
        ∀ x y, 2 ≤ x → 2 ≤ y → 1 ≤ a x y := fun ha h0 x y hx hy => by
      rcases class2 ha with ⟨c, hc⟩ | ha
      · rw [hc x y hx hy]
        by_contra h3
        exact h0 fun x y hx hy => by
          rw [hc x y hx hy]
          omega
      · exact one_le_two.trans (ha.1 x y hx hy)
    by_cases z1 : ∀ x y, 2 ≤ x → 2 ≤ y → e₁ x y = 0
    · exact Or.inl (zero (Or.inl z1))
    by_cases z2 : ∀ x y, 2 ≤ x → 2 ≤ y → e₂ x y = 0
    · exact Or.inl (zero (Or.inr z2))
    have p1 := pos i1 z1
    have p2 := pos i2 z2
    have cst1 : ∀ {a : ℕ → ℕ → ℕ} {c y : ℕ}, (∀ x y, 2 ≤ x → 2 ≤ y → 1 ≤ a x y) → 2 ≤ y → Cst c (fun x => a x y) →
        1 ≤ c := fun {a c y} ha hy ⟨N, hN⟩ => by
      rw [← hN (max N 2) (le_max_left _ _)]
      exact ha _ y (le_max_right _ _) hy
    rcases h1 with h1 | ⟨k, h1⟩ <;> rcases h2 with h2 | ⟨l, h2⟩
    · refine Or.inl fun y hy => ?_
      obtain ⟨c, N, hN⟩ := h1 y hy
      obtain ⟨d, M, hM⟩ := h2 y hy
      exact ⟨c * d, max N M, fun n hn => by
        show e₁ n y * e₂ n y = _
        rw [show e₁ n y = c from hN n (le_of_max_le_left hn), show e₂ n y = d from hM n (le_of_max_le_right hn)]⟩
    · refine Or.inr ⟨l, fun y hy => ?_⟩
      obtain ⟨c, hc⟩ := h1 y hy
      exact Hgt.cst_mul (cst1 p1 hy hc) hc (h2 y hy)
    · refine Or.inr ⟨k, fun y hy => ?_⟩
      obtain ⟨c, hc⟩ := h2 y hy
      exact Hgt.mul_cst (cst1 p2 hy hc) (h1 y hy) hc
    · exact Or.inr ⟨max k l, fun y hy => (h1 y hy).mul (h2 y hy)⟩
  | @pow e₁ e₂ i1 i2 h1 h2 =>
    rcases class2 i2 with ⟨d, hd⟩ | b2
    · rcases Nat.eq_zero_or_pos d with rfl | hd0
      · exact Or.inl fun y hy => ⟨1, 2, fun x hx => by
          show e₁ x y ^ e₂ x y = 1
          rw [hd x y hx hy, pow_zero]⟩
      rcases h1 with h1 | ⟨k, h1⟩
      · refine Or.inl fun y hy => ?_
        obtain ⟨c, N, hN⟩ := h1 y hy
        exact ⟨c ^ d, max N 2, fun n hn => by
          show e₁ n y ^ e₂ n y = _
          rw [show e₁ n y = c from hN n (le_of_max_le_left hn), hd n y (le_of_max_le_right hn) hy]⟩
      · exact Or.inr ⟨k, fun y hy => (h1 y hy).pow_cst hd0 (cst_of hd hy)⟩
    · have large : (∀ x y, 2 ≤ x → 2 ≤ y → 2 ≤ e₁ x y) → (∀ y, 2 ≤ y → ∃ c, Cst c fun x => e₁ x y ^ e₂ x y) ∨
          ∃ k, ∀ y, 2 ≤ y → Hgt k fun x => e₁ x y ^ e₂ x y := fun b1 => by
        rcases h1 with h1 | ⟨k, h1⟩ <;> rcases h2 with h2 | ⟨l, h2⟩
        · refine Or.inl fun y hy => ?_
          obtain ⟨c, N, hN⟩ := h1 y hy
          obtain ⟨d, M, hM⟩ := h2 y hy
          exact ⟨c ^ d, max N M, fun n hn => by
            show e₁ n y ^ e₂ n y = _
            rw [show e₁ n y = c from hN n (le_of_max_le_left hn), show e₂ n y = d from hM n (le_of_max_le_right hn)]⟩
        · refine Or.inr ⟨l + 1, fun y hy => ?_⟩
          obtain ⟨c, hc⟩ := h1 y hy
          exact Hgt.cst_pow (cst2 b1 hy hc) hc (h2 y hy)
        · refine Or.inr ⟨k, fun y hy => ?_⟩
          obtain ⟨c, hc⟩ := h2 y hy
          exact (h1 y hy).pow_cst (one_le_two.trans (cst2 b2.1 hy hc)) hc
        · exact Or.inr ⟨max (k - 1) l + 1, fun y hy => (h1 y hy).pow (h2 y hy)⟩
      rcases class2 i1 with ⟨c, hc⟩ | b1
      · rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2
        · exact Or.inl fun y hy => ⟨0, 2, fun x hx => by
            show e₁ x y ^ e₂ x y = 0
            rw [hc x y hx hy]
            exact zero_pow (by have := b2.1 x y hx hy; omega)⟩
        · exact Or.inl fun y hy => ⟨1, 2, fun x hx => by
            show e₁ x y ^ e₂ x y = 1
            rw [hc x y hx hy, one_pow]⟩
        · exact large fun x y hx hy => by rw [hc x y hx hy]; exact hc2
      · exact large b1.1

/-- If the values on the diagonal have a polynomial bound, the function is a polynomial with natural
coefficients on the numbers from two on. -/
theorem pol2_of_diag (h : IsExp2 e) (hb : ∃ c, ∀ᶠ t in atTop, e t t ≤ t ^ c) :
    ∃ q, IsPol2 q ∧ ∀ x y, 2 ≤ x → 2 ≤ y → e x y = q x y := by
  have tame : ∀ {a : ℕ → ℕ → ℕ}, (∀ t, 2 ≤ t → a t t ≤ e t t) → ∃ c, ∀ᶠ t in atTop, a t t ≤ t ^ c := fun ha => by
    obtain ⟨c, hc⟩ := hb
    refine ⟨c, ?_⟩
    filter_upwards [hc, eventually_ge_atTop 2] with t h1 h2
    exact (ha t h2).trans h1
  induction h with
  | fst => exact ⟨_, .fst, fun _ _ _ _ => rfl⟩
  | snd => exact ⟨_, .snd, fun _ _ _ _ => rfl⟩
  | const c => exact ⟨_, .const c, fun _ _ _ _ => rfl⟩
  | @add e₁ e₂ _ _ h1 h2 =>
    have b1 := tame (a := e₁) fun t _ => Nat.le_add_right _ _
    have b2 := tame (a := e₂) fun t _ => Nat.le_add_left _ _
    obtain ⟨q₁, i1, h3⟩ := h1 b1 fun ha => by
      obtain ⟨c, hc⟩ := b1
      exact ⟨c, by filter_upwards [hc, eventually_ge_atTop 2] with t h1 h2 using (ha t h2).trans h1⟩
    obtain ⟨q₂, i2, h4⟩ := h2 b2 fun ha => by
      obtain ⟨c, hc⟩ := b2
      exact ⟨c, by filter_upwards [hc, eventually_ge_atTop 2] with t h1 h2 using (ha t h2).trans h1⟩
    exact ⟨_, i1.add i2, fun x y hx hy => by
      show e₁ x y + e₂ x y = q₁ x y + q₂ x y
      rw [h3 x y hx hy, h4 x y hx hy]⟩
  | @mul e₁ e₂ i1 i2 h1 h2 =>
    have pos : ∀ {a : ℕ → ℕ → ℕ}, IsExp2 a → ¬ (∀ x y, 2 ≤ x → 2 ≤ y → a x y = 0) →
        ∀ x y, 2 ≤ x → 2 ≤ y → 1 ≤ a x y := fun ha h0 x y hx hy => by
      rcases class2 ha with ⟨c, hc⟩ | ha
      · rw [hc x y hx hy]
        by_contra h3
        exact h0 fun x y hx hy => by
          rw [hc x y hx hy]
          omega
      · exact one_le_two.trans (ha.1 x y hx hy)
    by_cases z1 : ∀ x y, 2 ≤ x → 2 ≤ y → e₁ x y = 0
    · exact ⟨_, .const 0, fun x y hx hy => by
        show e₁ x y * e₂ x y = 0
        rw [z1 x y hx hy, zero_mul]⟩
    by_cases z2 : ∀ x y, 2 ≤ x → 2 ≤ y → e₂ x y = 0
    · exact ⟨_, .const 0, fun x y hx hy => by
        show e₁ x y * e₂ x y = 0
        rw [z2 x y hx hy, mul_zero]⟩
    have b1 := tame (a := e₁) fun t ht => Nat.le_mul_of_pos_right _ (pos i2 z2 t t ht ht)
    have b2 := tame (a := e₂) fun t ht => Nat.le_mul_of_pos_left _ (pos i1 z1 t t ht ht)
    obtain ⟨q₁, j1, h3⟩ := h1 b1 fun ha => by
      obtain ⟨c, hc⟩ := b1
      exact ⟨c, by filter_upwards [hc, eventually_ge_atTop 2] with t h1 h2 using (ha t h2).trans h1⟩
    obtain ⟨q₂, j2, h4⟩ := h2 b2 fun ha => by
      obtain ⟨c, hc⟩ := b2
      exact ⟨c, by filter_upwards [hc, eventually_ge_atTop 2] with t h1 h2 using (ha t h2).trans h1⟩
    exact ⟨_, j1.mul j2, fun x y hx hy => by
      show e₁ x y * e₂ x y = q₁ x y * q₂ x y
      rw [h3 x y hx hy, h4 x y hx hy]⟩
  | @pow e₁ e₂ i1 i2 h1 h2 =>
    rcases class2 i2 with ⟨d, hd⟩ | b2
    · rcases Nat.eq_zero_or_pos d with rfl | hd0
      · exact ⟨_, .const 1, fun x y hx hy => by
          show e₁ x y ^ e₂ x y = 1
          rw [hd x y hx hy, pow_zero]⟩
      have b1 := tame (a := e₁) fun t ht => by
        show e₁ t t ≤ e₁ t t ^ e₂ t t
        rw [hd t t ht ht]
        exact Nat.le_self_pow hd0.ne' _
      obtain ⟨q₁, j1, h3⟩ := h1 b1 fun ha => by
        obtain ⟨c, hc⟩ := b1
        exact ⟨c, by filter_upwards [hc, eventually_ge_atTop 2] with t h1 h2 using (ha t h2).trans h1⟩
      exact ⟨_, j1.pow_const d, fun x y hx hy => by
        show e₁ x y ^ e₂ x y = q₁ x y ^ d
        rw [h3 x y hx hy, hd x y hx hy]⟩
    · have large : ¬ ∀ x y, 2 ≤ x → 2 ≤ y → 2 ≤ e₁ x y := fun h => by
        obtain ⟨c, hc⟩ := hb
        obtain ⟨t, h3, h4, h5⟩ := (hc.and ((pow_lt_two_pow_large c).and (eventually_ge_atTop 2))).exists
        have h6 : 2 ^ t ≤ e₁ t t ^ e₂ t t :=
          (Nat.pow_le_pow_right (by norm_num) (b2.2 t h5)).trans (Nat.pow_le_pow_left (h t t h5 h5) _)
        exact absurd (h6.trans h3) (not_le.2 h4)
      rcases class2 i1 with ⟨c, hc⟩ | b1
      · rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2
        · exact ⟨_, .const 0, fun x y hx hy => by
            show e₁ x y ^ e₂ x y = 0
            rw [hc x y hx hy]
            exact zero_pow (by have := b2.1 x y hx hy; omega)⟩
        · exact ⟨_, .const 1, fun x y hx hy => by
            show e₁ x y ^ e₂ x y = 1
            rw [hc x y hx hy, one_pow]⟩
        · exact absurd (fun x y hx hy => by rw [hc x y hx hy]; exact hc2) large
      · exact absurd b1.1 large

/-- The function is between a power and a multiple of this power, for all arguments from two on. -/
def Dg (d : ℕ) (f : ℕ → ℕ) : Prop := ∃ C, ∀ t, 2 ≤ t → t ^ d ≤ f t ∧ f t ≤ C * t ^ d

/-- A polynomial in two variables is zero on the numbers from two on, or it has one degree in the
first argument for all values of the second argument from two on. -/
theorem deg2 {q : ℕ → ℕ → ℕ} (h : IsPol2 q) : (∀ x y, 2 ≤ x → 2 ≤ y → q x y = 0) ∨
    ∃ d, ∀ y, 2 ≤ y → Dg d fun x => q x y := by
  induction h with
  | fst => exact Or.inr ⟨1, fun y _ => ⟨1, fun t _ => by rw [pow_one, one_mul]; exact ⟨le_rfl, le_rfl⟩⟩⟩
  | snd => exact Or.inr ⟨0, fun y hy => ⟨y, fun t _ => by rw [pow_zero, mul_one]; exact ⟨show 1 ≤ y by omega, le_rfl⟩⟩⟩
  | const c =>
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact Or.inl fun _ _ _ _ => rfl
    · exact Or.inr ⟨0, fun y _ => ⟨c, fun t _ => by rw [pow_zero, mul_one]; exact ⟨hc, le_rfl⟩⟩⟩
  | @add e₁ e₂ _ _ h1 h2 =>
    rcases h1 with h1 | ⟨d, h1⟩
    · rcases h2 with h2 | ⟨l, h2⟩
      · exact Or.inl fun x y hx hy => by
          show e₁ x y + e₂ x y = 0
          rw [h1 x y hx hy, h2 x y hx hy]
      · refine Or.inr ⟨l, fun y hy => ?_⟩
        obtain ⟨C, hC⟩ := h2 y hy
        exact ⟨C, fun t ht => by
          show t ^ l ≤ e₁ t y + e₂ t y ∧ e₁ t y + e₂ t y ≤ C * t ^ l
          rw [h1 t y ht hy, zero_add]
          exact hC t ht⟩
    · rcases h2 with h2 | ⟨l, h2⟩
      · refine Or.inr ⟨d, fun y hy => ?_⟩
        obtain ⟨C, hC⟩ := h1 y hy
        exact ⟨C, fun t ht => by
          show t ^ d ≤ e₁ t y + e₂ t y ∧ e₁ t y + e₂ t y ≤ C * t ^ d
          rw [h2 t y ht hy, add_zero]
          exact hC t ht⟩
      · refine Or.inr ⟨max d l, fun y hy => ?_⟩
        obtain ⟨C, hC⟩ := h1 y hy
        obtain ⟨C', hC'⟩ := h2 y hy
        refine ⟨C + C', fun t ht => ?_⟩
        obtain ⟨h3, h4⟩ := hC t ht
        obtain ⟨h5, h6⟩ := hC' t ht
        have h7 : t ^ d ≤ t ^ max d l := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        have h8 : t ^ l ≤ t ^ max d l := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
        constructor
        · show t ^ max d l ≤ e₁ t y + e₂ t y
          rcases le_total d l with h9 | h9
          · rw [max_eq_right h9]
            exact h5.trans (Nat.le_add_left _ _)
          · rw [max_eq_left h9]
            exact h3.trans (Nat.le_add_right _ _)
        · show e₁ t y + e₂ t y ≤ (C + C') * t ^ max d l
          rw [add_mul]
          exact Nat.add_le_add (h4.trans (Nat.mul_le_mul_left C h7)) (h6.trans (Nat.mul_le_mul_left C' h8))
  | @mul e₁ e₂ _ _ h1 h2 =>
    rcases h1 with h1 | ⟨d, h1⟩
    · exact Or.inl fun x y hx hy => by
        show e₁ x y * e₂ x y = 0
        rw [h1 x y hx hy, zero_mul]
    rcases h2 with h2 | ⟨l, h2⟩
    · exact Or.inl fun x y hx hy => by
        show e₁ x y * e₂ x y = 0
        rw [h2 x y hx hy, mul_zero]
    refine Or.inr ⟨d + l, fun y hy => ?_⟩
    obtain ⟨C, hC⟩ := h1 y hy
    obtain ⟨C', hC'⟩ := h2 y hy
    refine ⟨C * C', fun t ht => ?_⟩
    obtain ⟨h3, h4⟩ := hC t ht
    obtain ⟨h5, h6⟩ := hC' t ht
    constructor
    · show t ^ (d + l) ≤ e₁ t y * e₂ t y
      rw [pow_add]
      exact Nat.mul_le_mul h3 h5
    · show e₁ t y * e₂ t y ≤ C * C' * t ^ (d + l)
      calc e₁ t y * e₂ t y ≤ C * t ^ d * (C' * t ^ l) := Nat.mul_le_mul h4 h6
        _ = C * C' * t ^ (d + l) := by rw [pow_add]; ring

/-- If the values on the diagonal have a linear bound, the function is affine on the numbers from two
on. -/
theorem affine2 (h : IsExp2 e) (hb : ∃ C, ∀ᶠ t in atTop, e t t ≤ C * t) :
    ∃ a₁ a₂ a₀, ∀ x y, 2 ≤ x → 2 ≤ y → e x y = a₁ * x + a₂ * y + a₀ := by
  induction h with
  | fst => exact ⟨1, 0, 0, fun x y _ _ => by ring⟩
  | snd => exact ⟨0, 1, 0, fun x y _ _ => by ring⟩
  | const c => exact ⟨0, 0, c, fun x y _ _ => by ring⟩
  | @add e₁ e₂ _ _ h1 h2 =>
    obtain ⟨C, hC⟩ := hb
    obtain ⟨a₁, a₂, a₀, h3⟩ := h1 ⟨C, hC.mono fun t h => (Nat.le_add_right _ _).trans h⟩
    obtain ⟨b₁, b₂, b₀, h4⟩ := h2 ⟨C, hC.mono fun t h => (Nat.le_add_left _ _).trans h⟩
    exact ⟨a₁ + b₁, a₂ + b₂, a₀ + b₀, fun x y hx hy => by
      show e₁ x y + e₂ x y = _
      rw [h3 x y hx hy, h4 x y hx hy]
      ring⟩
  | @mul e₁ e₂ i1 i2 h1 h2 =>
    obtain ⟨C, hC⟩ := hb
    rcases class2 i1 with ⟨c, hc⟩ | b1
    · rcases Nat.eq_zero_or_pos c with rfl | hc0
      · exact ⟨0, 0, 0, fun x y hx hy => by
          show e₁ x y * e₂ x y = _
          rw [hc x y hx hy]
          ring⟩
      · obtain ⟨b₁, b₂, b₀, h4⟩ := h2 ⟨C, by
          filter_upwards [hC, eventually_ge_atTop 2] with t h3 h4
          exact (Nat.le_mul_of_pos_left _ (by rw [hc t t h4 h4]; exact hc0)).trans h3⟩
        exact ⟨c * b₁, c * b₂, c * b₀, fun x y hx hy => by
          show e₁ x y * e₂ x y = _
          rw [hc x y hx hy, h4 x y hx hy]
          ring⟩
    · rcases class2 i2 with ⟨c, hc⟩ | b2
      · rcases Nat.eq_zero_or_pos c with rfl | hc0
        · exact ⟨0, 0, 0, fun x y hx hy => by
            show e₁ x y * e₂ x y = _
            rw [hc x y hx hy]
            ring⟩
        · obtain ⟨b₁, b₂, b₀, h4⟩ := h1 ⟨C, by
            filter_upwards [hC, eventually_ge_atTop 2] with t h3 h4
            exact (Nat.le_mul_of_pos_right _ (by rw [hc t t h4 h4]; exact hc0)).trans h3⟩
          exact ⟨b₁ * c, b₂ * c, b₀ * c, fun x y hx hy => by
            show e₁ x y * e₂ x y = _
            rw [hc x y hx hy, h4 x y hx hy]
            ring⟩
      · obtain ⟨t, h3, h4, h5⟩ := (hC.and ((eventually_ge_atTop 2).and (eventually_gt_atTop C))).exists
        have h6 : t * t ≤ C * t := (Nat.mul_le_mul (b1.2 t h4) (b2.2 t h4)).trans h3
        exact absurd (Nat.le_of_mul_le_mul_right h6 (by omega)) (not_le.2 h5)
  | @pow e₁ e₂ i1 i2 h1 _ =>
    obtain ⟨C, hC⟩ := hb
    rcases class2 i2 with ⟨d, hd⟩ | b2
    · rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | hd2
      · exact ⟨0, 0, 1, fun x y hx hy => by
          show e₁ x y ^ e₂ x y = _
          rw [hd x y hx hy]
          ring⟩
      · obtain ⟨b₁, b₂, b₀, h4⟩ := h1 ⟨C, by
          filter_upwards [hC, eventually_ge_atTop 2] with t h3 h4
          have h5 : e₁ t t ^ e₂ t t ≤ C * t := h3
          rwa [hd t t h4 h4, pow_one] at h5⟩
        exact ⟨b₁, b₂, b₀, fun x y hx hy => by
          show e₁ x y ^ e₂ x y = _
          rw [hd x y hx hy, pow_one, h4 x y hx hy]⟩
      · rcases class2 i1 with ⟨c, hc⟩ | b1
        · exact ⟨0, 0, c ^ d, fun x y hx hy => by
            show e₁ x y ^ e₂ x y = _
            rw [hc x y hx hy, hd x y hx hy]
            ring⟩
        · obtain ⟨t, h3, h4, h5⟩ := (hC.and ((eventually_ge_atTop 2).and (eventually_gt_atTop C))).exists
          have h6 : t * t ≤ C * t := by
            calc t * t = t ^ 2 := (sq t).symm
              _ ≤ t ^ d := Nat.pow_le_pow_right (by omega) hd2
              _ ≤ e₁ t t ^ d := Nat.pow_le_pow_left (b1.2 t h4) d
              _ = e₁ t t ^ e₂ t t := by rw [hd t t h4 h4]
              _ ≤ C * t := h3
          exact absurd (Nat.le_of_mul_le_mul_right h6 (by omega)) (not_le.2 h5)
    · have large : ¬ ∀ x y, 2 ≤ x → 2 ≤ y → 2 ≤ e₁ x y := fun h => by
        obtain ⟨t, h3, h4, h5, h7⟩ := (hC.and ((pow_lt_two_pow_large 2).and
          ((eventually_ge_atTop 2).and (eventually_gt_atTop C)))).exists
        have h6 : 2 ^ t ≤ e₁ t t ^ e₂ t t :=
          (Nat.pow_le_pow_right (by norm_num) (b2.2 t h5)).trans (Nat.pow_le_pow_left (h t t h5 h5) _)
        have h8 : C * t ≤ t ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_right _ h7.le
        exact absurd (h6.trans (h3.trans h8)) (not_le.2 h4)
      rcases class2 i1 with ⟨c, hc⟩ | b1
      · rcases (show c = 0 ∨ c = 1 ∨ 2 ≤ c by omega) with rfl | rfl | hc2
        · exact ⟨0, 0, 0, fun x y hx hy => by
            show e₁ x y ^ e₂ x y = _
            rw [hc x y hx hy, zero_pow (by have := b2.1 x y hx hy; omega)]
            ring⟩
        · exact ⟨0, 0, 1, fun x y hx hy => by
            show e₁ x y ^ e₂ x y = _
            rw [hc x y hx hy, one_pow]
            ring⟩
        · exact absurd (fun x y hx hy => by rw [hc x y hx hy]; exact hc2) large
      · exact absurd b1.1 large

end TwoVariables

end ObservationBoundary.Meta.MatrixTermination
