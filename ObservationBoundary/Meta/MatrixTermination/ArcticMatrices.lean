/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StringRewriting
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Arctic matrices

The entries are the elements of a linearly ordered abelian group `Γ` and a least element `⊥`. The maximum
is the addition and the sum is the multiplication. The integers give the arctic matrices of Koprowski and
Waldmann, below zero.

The main result is about finitely many matrices that are invertible for an idempotent matrix `e` above the
unit matrix. If a word has a value other than `e` and the relators have the value `e`, then the word
survives in a finite quotient of the group of the relators. On one representative of each class of
coordinates such a matrix has one leading entry in each row. The leading entries give a monomial matrix over
a field, and the residual finiteness of finitely generated matrix groups applies.

* `amul_assoc`, `aone_mul`, `mul_aone`, `amul_mono`, `exists_amul`
* `squeeze`, `InvPair.exists_arrow`, `InvPair.arrow_mul`, `InvPair.near_of_arrow`,
  `InvPair.arrow_of_near`
* `mu_mul`, `mu_one`, `eq_of_mu_eq_one`, `survives_of_pairs`
* `exists_units_embedding`
-/

namespace ObservationBoundary.Meta.MatrixTermination

universe u

/-! ## Products -/

section Products

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {D : ℕ}

/-- The matrices over `Γ` with a least element. -/
abbrev ArcMat (Γ : Type*) (D : ℕ) := Matrix (Fin D) (Fin D) (WithBot Γ)

/-- The product with the maximum as addition and the sum as multiplication. -/
def amul (M N : ArcMat Γ D) : ArcMat Γ D :=
  Matrix.of fun i j => Finset.univ.sup fun k => M i k + N k j

/-- The unit matrix, with zero on the diagonal and `⊥` elsewhere. -/
def aone : ArcMat Γ D := Matrix.of fun i j => if i = j then 0 else ⊥

/-- The product of a matrix and a vector. -/
def avec (M : ArcMat Γ D) (v : Fin D → WithBot Γ) : Fin D → WithBot Γ :=
  fun i => Finset.univ.sup fun k => M i k + v k

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem aone_apply (i j : Fin D) : (aone : ArcMat Γ D) i j = if i = j then 0 else ⊥ := rfl

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem aone_self (i : Fin D) : (aone : ArcMat Γ D) i i = 0 := if_pos rfl

omit [IsOrderedAddMonoid Γ] in
theorem le_amul (M N : ArcMat Γ D) (i k j : Fin D) : M i k + N k j ≤ amul M N i j :=
  Finset.le_sup (f := fun k => M i k + N k j) (Finset.mem_univ k)

omit [IsOrderedAddMonoid Γ] in
theorem amul_le {M N : ArcMat Γ D} {i j : Fin D} {c : WithBot Γ} (h : ∀ k, M i k + N k j ≤ c) :
    amul M N i j ≤ c := by
  show (Finset.univ.sup fun k => M i k + N k j) ≤ c
  exact Finset.sup_le fun k _ => h k

omit [IsOrderedAddMonoid Γ] in
/-- The maximum is attained. -/
theorem exists_amul (M N : ArcMat Γ D) (i j : Fin D) : ∃ k, amul M N i j = M i k + N k j := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
    fun k => M i k + N k j
  exact ⟨k, hk⟩

theorem amul_assoc (M N P : ArcMat Γ D) : amul (amul M N) P = amul M (amul N P) := by
  ext i j
  refine le_antisymm (amul_le fun k => ?_) (amul_le fun l => ?_)
  · obtain ⟨l, hl⟩ := exists_amul M N i k
    rw [hl, add_assoc]
    exact (add_le_add_left (le_amul N P l k j) _).trans (le_amul M (amul N P) i l j)
  · obtain ⟨k, hk⟩ := exists_amul N P l j
    rw [hk, ← add_assoc]
    exact (add_le_add_right (le_amul M N i l k) _).trans (le_amul (amul M N) P i k j)

omit [IsOrderedAddMonoid Γ] in
theorem aone_mul (M : ArcMat Γ D) : amul aone M = M := by
  ext i j
  refine le_antisymm (amul_le fun k => ?_) ?_
  · rw [aone_apply]
    split_ifs with h
    · rw [h, zero_add]
    · rw [WithBot.bot_add]
      exact bot_le
  · have h := le_amul (aone : ArcMat Γ D) M i i j
    rwa [aone_self, zero_add] at h

omit [IsOrderedAddMonoid Γ] in
theorem mul_aone (M : ArcMat Γ D) : amul M aone = M := by
  ext i j
  refine le_antisymm (amul_le fun k => ?_) ?_
  · rw [aone_apply]
    split_ifs with h
    · rw [h, add_zero]
    · rw [WithBot.add_bot]
      exact bot_le
  · have h := le_amul M (aone : ArcMat Γ D) i j j
    rwa [aone_self, add_zero] at h

theorem amul_mono {M M' N N' : ArcMat Γ D} (h1 : ∀ i j, M i j ≤ M' i j) (h2 : ∀ i j, N i j ≤ N' i j)
    (i j : Fin D) : amul M N i j ≤ amul M' N' i j :=
  amul_le fun k => (add_le_add (h1 i k) (h2 k j)).trans (le_amul M' N' i k j)

omit [IsOrderedAddMonoid Γ] in
theorem le_avec (M : ArcMat Γ D) (v : Fin D → WithBot Γ) (i k : Fin D) : M i k + v k ≤ avec M v i :=
  Finset.le_sup (f := fun k => M i k + v k) (Finset.mem_univ k)

omit [IsOrderedAddMonoid Γ] in
theorem avec_le {M : ArcMat Γ D} {v : Fin D → WithBot Γ} {i : Fin D} {c : WithBot Γ}
    (h : ∀ k, M i k + v k ≤ c) : avec M v i ≤ c := by
  show (Finset.univ.sup fun k => M i k + v k) ≤ c
  exact Finset.sup_le fun k _ => h k

omit [IsOrderedAddMonoid Γ] in
theorem exists_avec (M : ArcMat Γ D) (v : Fin D → WithBot Γ) (i : Fin D) :
    ∃ k, avec M v i = M i k + v k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩
    fun k => M i k + v k
  exact ⟨k, hk⟩

theorem avec_mono {M M' : ArcMat Γ D} {v v' : Fin D → WithBot Γ} (h1 : ∀ i j, M i j ≤ M' i j)
    (h2 : ∀ i, v i ≤ v' i) (i : Fin D) : avec M v i ≤ avec M' v' i :=
  avec_le fun k => (add_le_add (h1 i k) (h2 k)).trans (le_avec M' v' i k)

theorem avec_amul (M N : ArcMat Γ D) (v : Fin D → WithBot Γ) :
    avec (amul M N) v = avec M (avec N v) := by
  funext i
  refine le_antisymm (avec_le fun k => ?_) (avec_le fun l => ?_)
  · obtain ⟨l, hl⟩ := exists_amul M N i k
    rw [hl, add_assoc]
    exact (add_le_add_left (le_avec N v l k) _).trans (le_avec M (avec N v) i l)
  · obtain ⟨k, hk⟩ := exists_avec N v l
    rw [hk, ← add_assoc]
    exact (add_le_add_right (le_amul M N i l k) _).trans (le_avec (amul M N) v i k)

omit [IsOrderedAddMonoid Γ] in
theorem aone_avec (v : Fin D → WithBot Γ) : avec aone v = v := by
  funext i
  refine le_antisymm (avec_le fun k => ?_) ?_
  · rw [aone_apply]
    split_ifs with h
    · rw [h, zero_add]
    · rw [WithBot.bot_add]
      exact bot_le
  · have h := le_avec (aone : ArcMat Γ D) v i i
    rwa [aone_self, zero_add] at h

theorem avec_sup (M : ArcMat Γ D) (v w : Fin D → WithBot Γ) : avec M (v ⊔ w) = avec M v ⊔ avec M w := by
  funext i
  refine le_antisymm (avec_le fun k => ?_) (sup_le ?_ ?_)
  · rcases le_total (v k) (w k) with h | h
    · rw [Pi.sup_apply, sup_eq_right.2 h]
      exact (le_avec M w i k).trans le_sup_right
    · rw [Pi.sup_apply, sup_eq_left.2 h]
      exact (le_avec M v i k).trans le_sup_left
  · exact avec_mono (fun _ _ => le_rfl) (fun _ => le_sup_left) i
  · exact avec_mono (fun _ _ => le_rfl) (fun _ => le_sup_right) i

end Products

/-! ## Matrices with an inverse for an idempotent matrix -/

/-- Two elements with the sum zero that bound two elements with a sum of at most zero are equal to
them. -/
theorem squeeze {A : Type*} [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A] {x x' y y' : A}
    (h : x + x' = 0) (h1 : x ≤ y) (h2 : x' ≤ y') (h3 : y + y' ≤ 0) : y = x ∧ y' = x' := by
  constructor
  · refine le_antisymm ?_ h1
    calc y = y + (x' + x) := by rw [add_comm x' x, h, add_zero]
      _ = y + x' + x := (add_assoc _ _ _).symm
      _ ≤ y + y' + x := add_le_add_right (add_le_add_left h2 y) x
      _ ≤ 0 + x := add_le_add_right h3 x
      _ = x := zero_add x
  · refine le_antisymm ?_ h2
    calc y' = x + x' + y' := by rw [h, zero_add]
      _ = x + y' + x' := by rw [add_assoc, add_comm x' y', ← add_assoc]
      _ ≤ y + y' + x' := add_le_add_right (add_le_add_right h1 y') x'
      _ ≤ 0 + x' := add_le_add_right h3 x'
      _ = x' := zero_add x'

section Pairs

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {D : ℕ}

/-- An idempotent matrix above the unit matrix. -/
structure Core (e : ArcMat Γ D) : Prop where
  one_le : ∀ i j, aone i j ≤ e i j
  idem : amul e e = e

/-- Two matrices that are inverse to each other for the unit `e`. -/
structure InvPair (e M M' : ArcMat Γ D) : Prop where
  mul_inv : amul M M' = e
  inv_mul : amul M' M = e
  left : amul e M = M
  right : amul M e = M
  left' : amul e M' = M'
  right' : amul M' e = M'

variable {e M M' N N' : ArcMat Γ D}

theorem Core.diag (hc : Core e) (i : Fin D) : e i i = 0 := by
  have h1 : 0 ≤ e i i := by
    have h := hc.one_le i i
    rwa [aone_self] at h
  have h2 : e i i + e i i ≤ e i i := by
    have h := le_amul e e i i i
    rwa [hc.idem] at h
  refine le_antisymm ?_ h1
  generalize e i i = x at h1 h2
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe c =>
    rw [← WithBot.coe_add, WithBot.coe_le_coe] at h2
    exact WithBot.coe_le_coe.2 ((add_le_iff_nonpos_right c).1 h2)

omit [IsOrderedAddMonoid Γ] in
theorem Core.pair (hc : Core e) : InvPair e e e :=
  ⟨hc.idem, hc.idem, hc.idem, hc.idem, hc.idem, hc.idem⟩

omit [IsOrderedAddMonoid Γ] in
theorem InvPair.symm (hp : InvPair e M M') : InvPair e M' M :=
  ⟨hp.inv_mul, hp.mul_inv, hp.left', hp.right', hp.left, hp.right⟩

theorem InvPair.mul (hp : InvPair e M M') (hq : InvPair e N N') :
    InvPair e (amul M N) (amul N' M') where
  mul_inv := by rw [amul_assoc, ← amul_assoc N N' M', hq.mul_inv, hp.left', hp.mul_inv]
  inv_mul := by rw [amul_assoc, ← amul_assoc M' M N, hp.inv_mul, hq.left, hq.inv_mul]
  left := by rw [← amul_assoc, hp.left]
  right := by rw [amul_assoc, hq.right]
  left' := by rw [← amul_assoc, hq.left']
  right' := by rw [amul_assoc, hp.right']

theorem InvPair.sum_le (hp : InvPair e M M') (hc : Core e) (i j : Fin D) : M i j + M' j i ≤ 0 := by
  have h := le_amul M M' i j i
  rwa [hp.mul_inv, hc.diag] at h

/-- Each row has a leading entry. -/
theorem InvPair.exists_arrow (hp : InvPair e M M') (hc : Core e) (i : Fin D) :
    ∃ j, M i j + M' j i = 0 := by
  obtain ⟨j, hj⟩ := exists_amul M M' i i
  rw [hp.mul_inv, hc.diag] at hj
  exact ⟨j, hj.symm⟩

/-- The leading entries of a product. -/
theorem InvPair.arrow_mul (hp : InvPair e M M') (hq : InvPair e N N') (hc : Core e) {i j k : Fin D}
    (h1 : M i j + M' j i = 0) (h2 : N j k + N' k j = 0) :
    amul M N i k = M i j + N j k ∧ amul M N i k + amul N' M' k i = 0 := by
  have h3 : M i j + N j k + (N' k j + M' j i) = 0 := by
    rw [add_assoc, ← add_assoc (N j k), h2, zero_add, h1]
  obtain ⟨b1, b2⟩ := squeeze h3 (le_amul M N i j k) (le_amul N' M' k j i) ((hp.mul hq).sum_le hc i k)
  exact ⟨b1, by rw [b1, b2, h3]⟩

/-- Two leading entries of one row belong to one class of coordinates. -/
theorem InvPair.near_of_arrow (hp : InvPair e M M') (hc : Core e) {i j j' : Fin D}
    (h1 : M i j + M' j i = 0) (h2 : M i j' + M' j' i = 0) : e j j' + e j' j = 0 := by
  have a1 : M' j i + M i j' ≤ e j j' := by
    have h := le_amul M' M j i j'
    rwa [hp.inv_mul] at h
  have a2 : M' j' i + M i j ≤ e j' j := by
    have h := le_amul M' M j' i j
    rwa [hp.inv_mul] at h
  have a4 : M' j i + M i j' + (M' j' i + M i j) = 0 := by
    rw [add_assoc, ← add_assoc (M i j'), h2, zero_add, add_comm, h1]
  obtain ⟨b1, b2⟩ := squeeze a4 a1 a2 (hc.pair.sum_le hc j j')
  rw [b1, b2, a4]

/-- A row has a leading entry at each coordinate of the class. -/
theorem InvPair.arrow_of_near (hp : InvPair e M M') (hc : Core e) {i j j' : Fin D}
    (h1 : M i j + M' j i = 0) (h2 : e j j' + e j' j = 0) : M i j' + M' j' i = 0 := by
  have a1 : M i j + e j j' ≤ M i j' := by
    have h := le_amul M e i j j'
    rwa [hp.right] at h
  have a2 : e j' j + M' j i ≤ M' j' i := by
    have h := le_amul e M' j' j i
    rwa [hp.left'] at h
  have a4 : M i j + e j j' + (e j' j + M' j i) = 0 := by
    rw [add_assoc, ← add_assoc (e j j'), h2, zero_add, h1]
  obtain ⟨b1, b2⟩ := squeeze a4 a1 a2 (hp.sum_le hc i j')
  rw [b1, b2, a4]

/-- The coordinate `j` is the least one of its class. -/
def Rep (e : ArcMat Γ D) (j : Fin D) : Prop := ∀ k, e j k + e k j = 0 → j ≤ k

theorem Core.exists_rep (hc : Core e) (j : Fin D) : ∃ t, Rep e t ∧ e j t + e t j = 0 := by
  classical
  have hne : (Finset.univ.filter fun k => e j k + e k j = 0).Nonempty :=
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, by rw [hc.diag, add_zero]⟩⟩
  refine ⟨_, fun k hk => Finset.min'_le _ k (Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩),
    (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2⟩
  exact hc.pair.arrow_of_near hc (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2 hk

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem Rep.eq {j k : Fin D} (hj : Rep e j) (hk : Rep e k) (h : e j k + e k j = 0) : j = k :=
  le_antisymm (hj k h) (hk j (by rw [add_comm]; exact h))

/-! ## Monomial matrices over a field -/

variable {K : Type*} [Field K] (φ : Multiplicative Γ →* Kˣ)

/-- The value of an entry in the field. -/
def uval (x : WithBot Γ) : K :=
  WithBot.recBotCoe (C := fun _ => K) 0 (fun c => (φ (Multiplicative.ofAdd c) : K)) x

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem uval_add (x y : WithBot Γ) : uval φ (x + y) = uval φ x * uval φ y := by
  induction x using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add]
    exact (zero_mul _).symm
  | coe a =>
    induction y using WithBot.recBotCoe with
    | bot =>
      rw [WithBot.add_bot]
      exact (mul_zero _).symm
    | coe b =>
      rw [← WithBot.coe_add]
      show ((φ (Multiplicative.ofAdd (a + b)) : Kˣ) : K) = _
      rw [ofAdd_add, map_mul, Units.val_mul]
      rfl

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem uval_zero : uval φ (0 : WithBot Γ) = 1 := by
  show ((φ (Multiplicative.ofAdd (0 : Γ)) : Kˣ) : K) = 1
  rw [ofAdd_zero, map_one, Units.val_one]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem eq_zero_of_uval (hφ : Function.Injective φ) {x : WithBot Γ} (h : uval φ x = 1) : x = 0 := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h zero_ne_one
  | coe a =>
    have h1 : φ (Multiplicative.ofAdd a) = φ 1 := by
      rw [map_one]
      exact Units.ext h
    have h2 : a = 0 := hφ h1
    rw [h2, WithBot.coe_zero]

open Classical in
/-- The matrix of the leading entries on the representatives, and the unit matrix elsewhere. -/
noncomputable def mu (e M M' : ArcMat Γ D) : Matrix (Fin D) (Fin D) K :=
  Matrix.of fun i j => if Rep e i ∧ Rep e j then (if M i j + M' j i = 0 then uval φ (M i j) else 0)
    else if i = j then 1 else 0

omit [IsOrderedAddMonoid Γ] in
open Classical in
theorem mu_apply (e M M' : ArcMat Γ D) (i j : Fin D) :
    mu φ e M M' i j = if Rep e i ∧ Rep e j then (if M i j + M' j i = 0 then uval φ (M i j) else 0)
      else if i = j then 1 else 0 := rfl

omit [IsOrderedAddMonoid Γ] in
theorem mu_of_rep {i j : Fin D} (hi : Rep e i) (hj : Rep e j) :
    mu φ e M M' i j = if M i j + M' j i = 0 then uval φ (M i j) else 0 := by
  rw [mu_apply]
  exact if_pos ⟨hi, hj⟩

omit [IsOrderedAddMonoid Γ] in
theorem mu_of_not_rep {i : Fin D} (hi : ¬ Rep e i) (j : Fin D) :
    mu φ e M M' i j = if i = j then 1 else 0 := by
  rw [mu_apply]
  exact if_neg fun h => hi h.1

omit [IsOrderedAddMonoid Γ] in
theorem mu_of_not_rep_right {j : Fin D} (hj : ¬ Rep e j) (i : Fin D) :
    mu φ e M M' i j = if i = j then 1 else 0 := by
  rw [mu_apply]
  exact if_neg fun h => hj h.2

/-- The matrix of the leading entries is multiplicative. -/
theorem mu_mul (hc : Core e) (hp : InvPair e M M') (hq : InvPair e N N') :
    mu φ e (amul M N) (amul N' M') = mu φ e M M' * mu φ e N N' := by
  ext i k
  rw [Matrix.mul_apply]
  by_cases hi : Rep e i
  · obtain ⟨j₀, hj₀⟩ := hp.exists_arrow hc i
    obtain ⟨t, ht, hjt⟩ := hc.exists_rep j₀
    have hit := hp.arrow_of_near hc hj₀ hjt
    rw [Finset.sum_eq_single t]
    · rw [mu_of_rep φ hi ht, if_pos hit]
      by_cases hk : Rep e k
      · rw [mu_of_rep φ hi hk, mu_of_rep φ ht hk]
        by_cases htk : N t k + N' k t = 0
        · obtain ⟨b1, b2⟩ := hp.arrow_mul hq hc hit htk
          rw [if_pos b2, if_pos htk, b1, uval_add]
        · rw [if_neg htk, mul_zero]
          refine if_neg fun h => htk ?_
          obtain ⟨k₀, hk₀⟩ := hq.exists_arrow hc t
          obtain ⟨k₁, hk₁, hkk⟩ := hc.exists_rep k₀
          have h4 := hq.arrow_of_near hc hk₀ hkk
          have h5 := (hp.arrow_mul hq hc hit h4).2
          have h6 := (hp.mul hq).near_of_arrow hc h h5
          rw [hk.eq hk₁ h6]
          exact h4
      · have hik : ¬ i = k := fun h => hk (h ▸ hi)
        have htk : ¬ t = k := fun h => hk (h ▸ ht)
        rw [mu_of_not_rep_right φ hk, mu_of_not_rep_right φ hk, if_neg hik, if_neg htk, mul_zero]
    · intro j _ hj
      have h1 : mu φ e M M' i j = 0 := by
        by_cases hjr : Rep e j
        · rw [mu_of_rep φ hi hjr]
          exact if_neg fun h => hj (hjr.eq ht (hp.near_of_arrow hc h hit))
        · have hij : ¬ i = j := fun h => hjr (h ▸ hi)
          rw [mu_of_not_rep_right φ hjr, if_neg hij]
      rw [h1, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [mu_of_not_rep φ hi, Finset.sum_eq_single i]
    · rw [mu_of_not_rep φ hi, mu_of_not_rep φ hi, if_pos rfl, one_mul]
    · intro j _ hj
      have hij : ¬ i = j := fun h => hj h.symm
      rw [mu_of_not_rep φ hi, if_neg hij, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

theorem mu_one (hc : Core e) : mu φ e e e = 1 := by
  ext i j
  rw [mu_apply, Matrix.one_apply]
  by_cases h : Rep e i ∧ Rep e j
  · rw [if_pos h]
    by_cases hij : i = j
    · subst hij
      rw [if_pos (by rw [hc.diag, add_zero]), if_pos rfl, hc.diag, uval_zero]
    · rw [if_neg hij]
      exact if_neg fun h' => hij (h.1.eq h.2 h')
  · rw [if_neg h]

/-- Only the idempotent goes to the unit matrix. -/
theorem eq_of_mu_eq_one (hφ : Function.Injective φ) (hc : Core e) (hp : InvPair e M M')
    (h : mu φ e M M' = 1) : M = e := by
  have key : ∀ i, M i i = 0 ∧ M' i i = 0 := by
    intro i
    obtain ⟨t, ht, hit⟩ := hc.exists_rep i
    have h1 := congrFun (congrFun h t) t
    rw [mu_of_rep φ ht ht, Matrix.one_apply_eq] at h1
    by_cases ha : M t t + M' t t = 0
    · rw [if_pos ha] at h1
      have h2 : M t t = 0 := eq_zero_of_uval φ hφ h1
      have h3 : M' t t = 0 := by rwa [h2, zero_add] at ha
      have aux : ∀ P : ArcMat Γ D, amul e P = P → amul P e = P → P t t = 0 → 0 ≤ P i i := by
        intro P hl hr hP
        have b1 : P t t + e t i ≤ P t i := by
          have b := le_amul P e t t i
          rwa [hr] at b
        have b2 : e i t + P t i ≤ P i i := by
          have b := le_amul e P i t i
          rwa [hl] at b
        rw [hP, zero_add] at b1
        rw [← hit]
        exact (add_le_add_left b1 _).trans b2
      exact squeeze (add_zero 0) (aux M hp.left hp.right h2) (aux M' hp.left' hp.right' h3)
        (hp.sum_le hc i i)
    · rw [if_neg ha] at h1
      exact absurd h1 zero_ne_one
  ext i k
  refine le_antisymm ?_ ?_
  · have b := le_amul M' M i i k
    rwa [hp.inv_mul, (key i).2, zero_add] at b
  · have b := le_amul M e i i k
    rwa [hp.right, (key i).1, zero_add] at b

/-! ## Words -/

/-- The value of a word, with `e` for the empty word. -/
def eprod (e : ArcMat Γ D) (A : ℕ × Bool → ArcMat Γ D) : List (ℕ × Bool) → ArcMat Γ D
  | [] => e
  | l :: w => amul (A l) (eprod e A w)

/-- The value of the inverse word. -/
def einv (e : ArcMat Γ D) (A : ℕ × Bool → ArcMat Γ D) : List (ℕ × Bool) → ArcMat Γ D
  | [] => e
  | l :: w => amul (einv e A w) (A (l.1, !l.2))

theorem pair_eprod (hc : Core e) {A : ℕ × Bool → ArcMat Γ D} {gs : List ℕ}
    (hA : ∀ i ∈ gs, InvPair e (A (i, true)) (A (i, false))) :
    ∀ w : List (ℕ × Bool), (∀ l ∈ w, l.1 ∈ gs) → InvPair e (eprod e A w) (einv e A w)
  | [], _ => hc.pair
  | l :: w, hw => by
    have h1 : InvPair e (A l) (A (l.1, !l.2)) := by
      obtain ⟨i, b⟩ := l
      have hi := hA i (hw _ List.mem_cons_self)
      cases b
      · exact hi.symm
      · exact hi
    exact h1.mul (pair_eprod hc hA w fun x hx => hw x (List.mem_cons_of_mem _ hx))

/-- Let the matrices of the generators have inverses for the idempotent matrix `e`. If the
relators have the value `e` and `h` has another value, then `h` survives in a finite quotient. -/
theorem survives_of_pairs (hφ : Function.Injective φ) (hc : Core e)
    {q : List (List (ℕ × Bool)) × List (ℕ × Bool)} {A : ℕ × Bool → ArcMat Γ D}
    (hA : ∀ i ∈ gens q, InvPair e (A (i, true)) (A (i, false)))
    (hr : ∀ r ∈ q.1, eprod e A r = e) (hh : eprod e A q.2 ≠ e) : Survives q := by
  classical
  have hinv : ∀ {M M' : ArcMat Γ D}, InvPair e M M' → mu φ e M M' * mu φ e M' M = 1 := by
    intro M M' hp
    rw [← mu_mul φ hc hp hp.symm, hp.mul_inv, mu_one φ hc]
  let gU : ℕ → (Matrix (Fin D) (Fin D) K)ˣ := fun i =>
    if hi : i ∈ gens q then
      ⟨mu φ e (A (i, true)) (A (i, false)), mu φ e (A (i, false)) (A (i, true)), hinv (hA i hi),
        hinv (hA i hi).symm⟩
    else 1
  have hev : ∀ w : List (ℕ × Bool), (∀ l ∈ w, l.1 ∈ gens q) →
      ((evalG gU w : (Matrix (Fin D) (Fin D) K)ˣ) : Matrix (Fin D) (Fin D) K) =
        mu φ e (eprod e A w) (einv e A w) := by
    intro w
    induction w with
    | nil =>
      intro _
      rw [evalG_nil, Units.val_one]
      exact (mu_one φ hc).symm
    | cons l w ih =>
      intro hw
      have hw' : ∀ x ∈ w, x.1 ∈ gens q := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      have hl : l.1 ∈ gens q := hw l List.mem_cons_self
      have hq := pair_eprod hc hA w hw'
      rw [evalG_cons, Units.val_mul, ih hw']
      obtain ⟨i, b⟩ := l
      have hi : i ∈ gens q := hl
      cases b
      · have h1 : (((gU i)⁻¹ : (Matrix (Fin D) (Fin D) K)ˣ) : Matrix (Fin D) (Fin D) K) =
            mu φ e (A (i, false)) (A (i, true)) := by
          simp only [gU, dif_pos hi]
          rfl
        have h2 := mu_mul φ hc (hA i hi).symm hq
        rw [← h1] at h2
        exact h2.symm
      · have h1 : ((gU i : (Matrix (Fin D) (Fin D) K)ˣ) : Matrix (Fin D) (Fin D) K) =
            mu φ e (A (i, true)) (A (i, false)) := by
          simp only [gU, dif_pos hi]
        have h2 := mu_mul φ hc (hA i hi) hq
        rw [← h1] at h2
        exact h2.symm
  refine survives_of_matrices (g := gU) (gens q).toFinset
    (fun i hi => dif_neg fun h => hi (List.mem_toFinset.2 h)) (rs := q.1) (h := q.2)
    (fun r hr' => Units.ext ?_) fun h1 => hh ?_
  · have hp := pair_eprod hc hA r (gens_of_rel hr')
    have h2 : einv e A r = e := by
      have h3 := hp.mul_inv
      rwa [hr r hr', hp.left'] at h3
    rw [hev r (gens_of_rel hr'), hr r hr', h2, mu_one φ hc, Units.val_one]
  · refine eq_of_mu_eq_one φ hφ hc (pair_eprod hc hA q.2 gens_of_word) ?_
    rw [← hev _ gens_of_word, h1, Units.val_one]

end Pairs

/-! ## A field for each ordered group -/

/-- A linearly ordered abelian group embeds into the units of a field. -/
theorem exists_units_embedding (Γ : Type u) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] :
    ∃ (K : Type u) (_ : Field K) (φ : Multiplicative Γ →* Kˣ), Function.Injective φ := by
  let K := FractionRing (AddMonoidAlgebra ℚ Γ)
  let ψ : Multiplicative Γ →* K :=
    (algebraMap (AddMonoidAlgebra ℚ Γ) K).toMonoidHom.comp (AddMonoidAlgebra.of ℚ Γ)
  refine ⟨K, inferInstance, ψ.toHomUnits, fun a b hab => ?_⟩
  have h1 : ψ a = ψ b := congrArg Units.val hab
  exact AddMonoidAlgebra.of_injective (IsFractionRing.injective (AddMonoidAlgebra ℚ Γ) K h1)

end ObservationBoundary.Meta.MatrixTermination
