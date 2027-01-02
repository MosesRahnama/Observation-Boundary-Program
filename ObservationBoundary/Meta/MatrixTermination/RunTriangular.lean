/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunPasses
import Mathlib.Data.Fintype.Sort

set_option autoImplicit false

/-!
# A triangular matrix interpretation for a run that ends

If a finite system of cells with ranks separates the input rule, then a monotone matrix interpretation over the natural
numbers orients all rules of the system of `RunPasses.lean`. All its matrices are upper triangular with diagonal entries
of at most one, and all entries of the matrices are at most four. The first entry of the value of a word of length `n` is
at most `5 * n`.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-- All matrices are upper triangular, and their diagonal entries are at most one. -/
def Interpretation.IsTriangular {R : Type*} [CommSemiring R] [LE R] {S : Signature} {D : ℕ}
    (I : Interpretation R S D) : Prop :=
  ∀ s p i, (∀ j, j < i → I.mat s p i j = 0) ∧ I.mat s p i i ≤ 1

/-! ## Triangular forms -/

section Forms

variable {ι : Type} [Fintype ι] {rk : ι → ℕ} {m : ℕ}

/-- A linear function with natural coefficients that depends on coordinates of a rank above `m` only. -/
def UpForm (rk : ι → ℕ) (m : ℕ) (g : (ι → ℕ) → ℕ) : Prop :=
  ∃ (r : ι → ℕ) (c : ℕ), (∀ j, r j ≠ 0 → m < rk j) ∧ ∀ y, g y = ∑ j, r j * y j + c

theorem UpForm.coord [DecidableEq ι] {i : ι} (h : m < rk i) : UpForm rk m fun y : ι → ℕ => y i := by
  refine ⟨Pi.single i 1, 0, fun j hj => ?_, fun y => ?_⟩
  · by_cases hij : j = i
    · rw [hij]
      exact h
    · exact absurd (Pi.single_eq_of_ne hij 1) hj
  · rw [add_zero, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem UpForm.const (c : ℕ) : UpForm rk m fun _ : ι → ℕ => c :=
  ⟨0, c, fun _ hj => absurd rfl hj, fun y => by simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]⟩

theorem UpForm.add {g g' : (ι → ℕ) → ℕ} (h : UpForm rk m g) (h' : UpForm rk m g') :
    UpForm rk m fun y => g y + g' y := by
  obtain ⟨r, c, h1, h⟩ := h
  obtain ⟨r', c', h1', h'⟩ := h'
  refine ⟨r + r', c + c', fun j hj => ?_, fun y => ?_⟩
  · by_cases h2 : r j = 0
    · refine h1' j fun h3 => hj ?_
      rw [Pi.add_apply, h2, h3]
    · exact h1 j h2
  · simp only [h, h', Pi.add_apply, add_mul, Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _

theorem UpForm.mul {g : (ι → ℕ) → ℕ} (k : ℕ) (h : UpForm rk m g) : UpForm rk m fun y => k * g y := by
  obtain ⟨r, c, h1, h⟩ := h
  exact ⟨fun j => k * r j, k * c, fun j hj => h1 j fun h2 => hj (by simp only [h2, mul_zero]),
    fun y => by simp only [h, mul_add, Finset.mul_sum, mul_assoc]⟩

theorem UpForm.mono {g : (ι → ℕ) → ℕ} (h : UpForm rk m g) {y y' : ι → ℕ} (hy : ∀ j, y j ≤ y' j) : g y ≤ g y' := by
  obtain ⟨r, c, _, h⟩ := h
  rw [h, h]
  exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hy j)) _

/-- The coordinate `i` with a coefficient of at most one, and a linear function of coordinates of a higher rank. -/
def TriForm (rk : ι → ℕ) (i : ι) (g : (ι → ℕ) → ℕ) : Prop :=
  ∃ t ≤ 1, ∃ g', UpForm rk (rk i) g' ∧ ∀ y, g y = t * y i + g' y

theorem UpForm.tri {i : ι} {g : (ι → ℕ) → ℕ} (h : UpForm rk (rk i) g) : TriForm rk i g :=
  ⟨0, Nat.zero_le _, g, h, fun y => by rw [zero_mul, zero_add]⟩

theorem UpForm.tri_add {i : ι} {g : (ι → ℕ) → ℕ} (h : UpForm rk (rk i) g) : TriForm rk i fun y => y i + g y :=
  ⟨1, le_rfl, g, h, fun y => by rw [one_mul]⟩

theorem TriForm.coord (i : ι) : TriForm rk i fun y => y i :=
  ⟨1, le_rfl, fun _ => 0, UpForm.const 0, fun y => by rw [one_mul, add_zero]⟩

/-- An enumeration in the order of the ranks. -/
theorem exists_sorted [Nonempty ι] (hrk : Function.Injective rk) :
    ∃ (D : ℕ) (e : Fin (D + 1) ≃ ι), ∀ i j, j < i → rk (e j) < rk (e i) := by
  obtain ⟨D, hD⟩ : ∃ D, Fintype.card ι = D + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos (α := ι); omega⟩
  letI : LinearOrder ι := LinearOrder.lift' rk hrk
  exact ⟨D, (Fintype.orderIsoFinOfCardEq ι hD).toEquiv, fun i j h => (Fintype.orderIsoFinOfCardEq ι hD).strictMono h⟩

/-- Functions with triangular forms as coordinates give a triangular interpretation. The coordinate `i₀` of the lowest
rank is the strict coordinate. -/
theorem exists_triangular_of_forms [DecidableEq ι] (hrk : Function.Injective rk) (i₀ : ι)
    (h0 : ∀ i, i ≠ i₀ → rk i₀ < rk i) {F : ℕ → (ι → ℕ) → ι → ℕ} (hF : ∀ a i, TriForm rk i fun y => F a y i)
    (hv : ∀ a, ∃ g, UpForm rk (rk i₀) g ∧ ∀ y, F a y i₀ = y i₀ + g y) :
    ∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)) (e : Fin (D + 1) ≃ ι), I.IsMonotone {0} ∧ I.IsTriangular ∧
      e 0 = i₀ ∧ (∀ (α : Unit → Fin (D + 1) → ℕ) w i, I.eval α (strT w) i = w.foldr F (α () ∘ e.symm) (e i)) ∧
        (∀ s p i j, I.mat s p i j + F s 0 (e i) = F s (Pi.single (e j) 1) (e i)) ∧
          ∀ s i, I.const s i = F s 0 (e i) := by
  have hrc : ∀ a i, ∃ (r : ι → ℕ) (c : ℕ), (∀ j, r j ≠ 0 → j = i ∨ rk i < rk j) ∧ r i ≤ 1 ∧
      ∀ y, F a y i = ∑ j, r j * y j + c := by
    intro a i
    obtain ⟨t, ht, g, ⟨r, c, hr, hg⟩, h⟩ := hF a i
    have hri : r i = 0 := by
      by_contra h'
      exact lt_irrefl _ (hr i h')
    refine ⟨r + Pi.single i t, c, fun j hj => ?_, ?_, fun y => ?_⟩
    · by_cases hij : j = i
      · exact Or.inl hij
      · refine Or.inr (hr j fun h' => hj ?_)
        rw [Pi.add_apply, h', Pi.single_eq_of_ne hij, Nat.add_zero]
    · rw [Pi.add_apply, hri, Pi.single_eq_same, zero_add]
      exact ht
    · have e1 : ∑ j, (Pi.single i t : ι → ℕ) j * y j = t * y i := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, zero_mul]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
      refine (h y).trans ?_
      rw [hg]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [e1]
      omega
  choose r c h1 h2 h3 using hrc
  let M : ℕ → Matrix ι ι ℕ := fun a => Matrix.of (r a)
  have hval : ∀ w y, evalF M c w y = w.foldr F y := by
    intro w y
    induction w with
    | nil => rfl
    | cons a w ih =>
      funext i
      show ∑ j, r a i j * evalF M c w y j + c a i = F a (w.foldr F y) i
      rw [ih]
      exact (h3 a i _).symm
  have at0 : ∀ a i, F a 0 i = c a i := fun a i => by
    refine (h3 a i 0).trans ?_
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  have at1 : ∀ a i j, F a (Pi.single j 1) i = r a i j + c a i := fun a i j => by
    refine (h3 a i _).trans ?_
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same, mul_one]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, mul_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'
  have corner : ∀ a, 1 ≤ r a i₀ i₀ := by
    intro a
    obtain ⟨g, hg, h⟩ := hv a
    have e0 := at0 a i₀
    have e1 := at1 a i₀ i₀
    have e2 := hg.mono (y := 0) (y' := Pi.single i₀ 1) fun j => Nat.zero_le _
    rw [h, Pi.zero_apply] at e0
    rw [h, Pi.single_eq_same] at e1
    omega
  haveI : Nonempty ι := ⟨i₀⟩
  obtain ⟨D, e, he⟩ := exists_sorted hrk
  have he0 : e 0 = i₀ := by
    by_contra h
    have h4 := h0 _ h
    have h5 : e.symm i₀ ≠ 0 := fun h6 => h (by rw [← h6, Equiv.apply_symm_apply])
    have h6 := he (e.symm i₀) 0 (Fin.pos_of_ne_zero h5)
    rw [Equiv.apply_symm_apply] at h6
    exact lt_asymm h4 h6
  refine ⟨D, idxI M c e, e, fun s p i hi => ⟨0, rfl, ?_⟩, fun s p i => ⟨fun j hj => ?_, h2 s (e i)⟩, he0, fun α w i => ?_,
    fun s p i j => ?_, fun s i => (at0 s (e i)).symm⟩
  · rw [Set.mem_singleton_iff.1 hi]
    show 1 ≤ r s (e 0) (e 0)
    rw [he0]
    exact corner s
  · show r s (e i) (e j) = 0
    by_contra h
    rcases h1 s (e i) (e j) h with h4 | h4
    · exact absurd (e.injective h4) (ne_of_lt hj)
    · exact lt_asymm h4 (he i j hj)
  · rw [idxI_eval, hval]
  · rw [at0, at1]
    rfl

end Forms

/-! ## Values on the cells -/

section Cells

variable (S : CellSys) {V V' : Type*}

/-- The value `m` outside the cells and the values `g` on the cells. -/
def atCells (m : V) (g : S.C → V) : Option S.C → V
  | none => m
  | some c => g c

/-- The values on the cells behind a word. The value `z` stands for a cell without an image, and the last letter `5`
gives the marked cells the value `m`. -/
noncomputable def cellV (z : V) (w : List ℕ) (m : V) (g : S.C → V) : S.C → V := fun c =>
  actV S z (fun _ b => b) id id w (atCells S m g) (some c)

open scoped Classical in
theorem cellV_single (z : V) (x : ℕ) (m : V) (g : S.C → V) (c : S.C) : cellV S z [x] m g c =
    if x = 2 ∨ x = 6 then z else if x = 5 then (if S.good c then m else z) else match S.mv x c with
      | some d => g d
      | none => z := by
  show (if x = 2 ∨ x = 6 then z else if x = 5 then (if S.good c then id m else z) else match S.mv x c with
      | some d => id (g d)
      | none => z) = _
  rfl

variable {S}

theorem actV_none {z : V} {add : V → V → V} {θ : V → V} {w : List ℕ} (h : ∀ x ∈ w, x ≠ 2) (y : Option S.C → V) :
    actV S z add id θ w y none = y none := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    show (if x = 2 then _ else id (actV S z add id θ w y none)) = _
    rw [if_neg (h x List.mem_cons_self), ih fun z hz => h z (List.mem_cons_of_mem _ hz)]
    rfl

theorem cellV_cons {z : V} {w : List ℕ} (h : ∀ x ∈ w, x ≠ 2) (x : ℕ) (m : V) (g : S.C → V) :
    cellV S z [x] m (cellV S z w m g) = cellV S z (x :: w) m g := by
  have e : atCells S m (cellV S z w m g) = actV S z (fun _ b => b) id id w (atCells S m g) := by
    funext o
    cases o with
    | none => exact (actV_none (z := z) (add := fun _ b => b) (θ := id) h (atCells S m g)).symm
    | some c => rfl
  funext c
  show letV S z (fun _ b => b) id id x (atCells S m (cellV S z w m g)) (some c) =
    letV S z (fun _ b => b) id id x (actV S z (fun _ b => b) id id w (atCells S m g)) (some c)
  rw [e]

/-- A relation between the values before a word is a relation between the values behind it. -/
theorem actV_rel {r : V → V' → Prop} {z : V} {z' : V'} (hz : r z z') (w : List ℕ) {y : Option S.C → V}
    {y' : Option S.C → V'} (h : ∀ o, r (y o) (y' o)) (o : Option S.C) :
    r (actV S z (fun _ b => b) id id w y o) (actV S z' (fun _ b => b) id id w y' o) := by
  classical
  induction w generalizing o with
  | nil => exact h o
  | cons x w ih =>
    cases o with
    | none =>
      show r (if x = 2 then id (actV S z (fun _ b => b) id id w y (some S.start))
          else id (actV S z (fun _ b => b) id id w y none))
        (if x = 2 then id (actV S z' (fun _ b => b) id id w y' (some S.start))
          else id (actV S z' (fun _ b => b) id id w y' none))
      split_ifs
      · exact ih _
      · exact ih none
    | some c =>
      show r (if x = 2 ∨ x = 6 then z else if x = 5 then
          (if S.good c then id (actV S z (fun _ b => b) id id w y none) else z) else match S.mv x c with
            | some d => id (actV S z (fun _ b => b) id id w y (some d))
            | none => z)
        (if x = 2 ∨ x = 6 then z' else if x = 5 then
          (if S.good c then id (actV S z' (fun _ b => b) id id w y' none) else z') else match S.mv x c with
            | some d => id (actV S z' (fun _ b => b) id id w y' (some d))
            | none => z')
      split_ifs
      · exact hz
      · exact ih none
      · exact hz
      · cases S.mv x c with
        | none => exact hz
        | some d => exact ih (some d)

theorem cellV_rel {r : V → V' → Prop} {z : V} {z' : V'} (hz : r z z') (w : List ℕ) {m : V} {m' : V'}
    {g : S.C → V} {g' : S.C → V'} (hm : r m m') (hg : ∀ c, r (g c) (g' c)) (c : S.C) :
    r (cellV S z w m g c) (cellV S z' w m' g' c) :=
  actV_rel hz w (fun o => by cases o with | none => exact hm | some d => exact hg d) (some c)

/-- A map that keeps `z` commutes with the reading of a word. -/
theorem cellV_map (f : V → V) {z : V} (hz : f z = z) (w : List ℕ) (m : V) (g : S.C → V) :
    cellV S z w (f m) (fun c => f (g c)) = fun c => f (cellV S z w m g c) :=
  funext fun c => (cellV_rel (r := fun a b => b = f a) hz.symm w rfl (fun _ => rfl) c)

theorem cellV_same {z : V} {u v : List ℕ} (h : S.Same u v) (m : V) (g : S.C → V) :
    cellV S z u m g = cellV S z v m g :=
  funext fun c => congrFun (actV_same S h (atCells S m g)) (some c)

theorem cellV_same_start {z : V} {u v : List ℕ} (h : S.Same (2 :: u) (2 :: v)) (m : V) (g : S.C → V) :
    cellV S z u m g S.start = cellV S z v m g S.start :=
  congrFun (actV_same S (z := z) (add := fun _ b => b) (θ := id) h (atCells S m g)) none

theorem cellV_marked {z : V} {u : List ℕ} (hu : Ord u) (h : S.At (S.path u S.start)) (m : V) (g : S.C → V) :
    cellV S z (u ++ [5]) m g S.start = m := by
  classical
  have h1 := (actV_last_id S (z := z) (add := fun _ b => b) (θ := id) (Or.inl rfl : (5 : ℕ) = 5 ∨ (5 : ℕ) = 6) hu
    (atCells S m g)).2 S.start
  exact h1.trans (if_pos ⟨rfl, h⟩)

theorem cellV_unmarked {z : V} {u : List ℕ} (hu : Ord u) (m : V) (g : S.C → V) :
    cellV S z (u ++ [6]) m g S.start = z := by
  classical
  have h1 := (actV_last_id S (z := z) (add := fun _ b => b) (θ := id) (Or.inr rfl : (6 : ℕ) = 5 ∨ (6 : ℕ) = 6) hu
    (atCells S m g)).2 S.start
  exact h1.trans (if_neg fun h => absurd h.1 (by decide))

end Cells

/-! ## The states -/

/-- Two numbers, and two numbers for each cell. -/
@[ext] structure PState (C : Type) where
  v : ℕ
  n : ℕ
  c : C → ℕ × ℕ

section States

variable (S : CellSys) (B : ℕ)

/-- A letter of fuel adds the second number of a pair to the first number. -/
def fuelMap (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + p.2, p.2)

theorem fuelMap_zero : fuelMap (0, 0) = (0, 0) := rfl

/-- The function of a letter. The number `n` counts the fuel up to the next head, copy or start letter, and `v` bounds
the number of steps. The cells keep the number `n` and the number one from the last letter of the first word of the input
rule. -/
noncomputable def pst (x : ℕ) (t : PState S.C) : PState S.C :=
  if x = B then ⟨t.v + 1, t.n + 1, fun c => fuelMap (t.c c)⟩
  else if x = B + 1 then ⟨t.v + 2, 0, fun _ => (0, 0)⟩
  else if x = B + 2 then ⟨t.v + 4 * t.n, 0, fun _ => (0, 0)⟩
  else if x = B + 3 then ⟨t.v + 1, 0, fun _ => (0, 0)⟩
  else if x = B + 4 then ⟨t.v + 2, t.n, fun _ => (0, 0)⟩
  else if x = 2 then ⟨t.v + (4 * (t.c S.start).1 + (t.c S.start).2), 0, fun _ => (0, 0)⟩
  else ⟨t.v, t.n, cellV S (0, 0) [x] (t.n, 1) t.c⟩

variable {S B}

theorem pst_fuel (t : PState S.C) : pst S B B t = ⟨t.v + 1, t.n + 1, fun c => fuelMap (t.c c)⟩ := if_pos rfl

theorem pst_copy (t : PState S.C) : pst S B (B + 1) t = ⟨t.v + 2, 0, fun _ => (0, 0)⟩ := by
  unfold pst
  rw [if_neg (by omega), if_pos rfl]

theorem pst_forward (t : PState S.C) : pst S B (B + 2) t = ⟨t.v + 4 * t.n, 0, fun _ => (0, 0)⟩ := by
  unfold pst
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pst_backward (t : PState S.C) : pst S B (B + 3) t = ⟨t.v + 1, 0, fun _ => (0, 0)⟩ := by
  unfold pst
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pst_pay (t : PState S.C) : pst S B (B + 4) t = ⟨t.v + 2, t.n, fun _ => (0, 0)⟩ := by
  unfold pst
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pst_start (h : 2 < B) (t : PState S.C) :
    pst S B 2 t = ⟨t.v + (4 * (t.c S.start).1 + (t.c S.start).2), 0, fun _ => (0, 0)⟩ := by
  unfold pst
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem pst_other {x : ℕ} (h0 : x ≠ B) (h1 : x ≠ B + 1) (h2 : x ≠ B + 2) (h3 : x ≠ B + 3) (h4 : x ≠ B + 4)
    (h5 : x ≠ 2) (t : PState S.C) : pst S B x t = ⟨t.v, t.n, cellV S (0, 0) [x] (t.n, 1) t.c⟩ := by
  unfold pst
  rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]

theorem pst_word {w : List ℕ} (h : ∀ x ∈ w, x < B) (h2 : ∀ x ∈ w, x ≠ 2) (t : PState S.C) :
    w.foldr (pst S B) t = ⟨t.v, t.n, cellV S (0, 0) w (t.n, 1) t.c⟩ := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := h x List.mem_cons_self
    have hw2 : ∀ y ∈ w, y ≠ 2 := fun y hy => h2 y (List.mem_cons_of_mem _ hy)
    rw [List.foldr_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hw2,
      pst_other (by omega) (by omega) (by omega) (by omega) (by omega) (h2 x List.mem_cons_self)]
    dsimp only
    rw [cellV_cons hw2]

/-- The comparison of two states. The first number decreases by at least one. -/
def PDown (s t : PState S.C) : Prop :=
  s.v + 1 ≤ t.v ∧ s.n ≤ t.n ∧ ∀ c, (s.c c).1 ≤ (t.c c).1 ∧ (s.c c).2 ≤ (t.c c).2

variable {rs : List (List ℕ × List ℕ)} {Γ : List ℕ} {ρ : List ℕ × List ℕ}

/-- The decrease. If the cells separate the rule `ρ`, then all rules decrease the states. -/
theorem passRule_down (hsame : ∀ τ ∈ rs, S.Same τ.1 τ.2) (hsep : S.Sep ρ)
    (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B) (hΓ : ∀ x ∈ Γ, x < B) (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x < B)
    {τ : List ℕ × List ℕ} (h : PassRule rs Γ B ρ τ) (t : PState S.C) :
    PDown (τ.2.foldr (pst S B) t) (τ.1.foldr (pst S B) t) := by
  have z : ∀ c : S.C, ((fun _ => (0, 0) : S.C → ℕ × ℕ) c).1 ≤ ((fun _ => (0, 0) : S.C → ℕ × ℕ) c).1 ∧
      ((fun _ => (0, 0) : S.C → ℕ × ℕ) c).2 ≤ ((fun _ => (0, 0) : S.C → ℕ × ℕ) c).2 := fun _ => ⟨le_rfl, le_rfl⟩
  have fuel : ∀ p : ℕ × ℕ, p.1 ≤ (fuelMap p).1 ∧ p.2 ≤ (fuelMap p).2 := fun p => ⟨Nat.le_add_right _ _, le_rfl⟩
  have cells : ∀ w (c : S.C), (cellV S (0, 0) w (t.n, 1) t.c c).1 ≤
        (cellV S (0, 0) w (t.n + 1, 1) (fun c => fuelMap (t.c c)) c).1 ∧
      (cellV S (0, 0) w (t.n, 1) t.c c).2 ≤ (cellV S (0, 0) w (t.n + 1, 1) (fun c => fuelMap (t.c c)) c).2 := by
    intro w c
    rw [show ((t.n + 1, 1) : ℕ × ℕ) = fuelMap (t.n, 1) from rfl, cellV_map fuelMap fuelMap_zero]
    exact fuel _
  cases h with
  | enter =>
    obtain ⟨u, hu, rfl, _⟩ := hsep
    have hB : 2 < B := hρ 2 (List.mem_append_left _ List.mem_cons_self)
    have r2 : ∀ x ∈ u ++ [6], x < B := fun x hx => hρ x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have n2 : ∀ x ∈ u ++ [6], x ≠ 2 := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact (hu x hx).1
      · rw [List.mem_singleton.1 hx]
        decide
    dsimp only
    rw [List.foldr_cons, pst_word r2 n2, pst_start hB, List.foldr_cons, List.foldr_nil, pst_backward]
    dsimp only
    rw [cellV_unmarked hu]
    exact ⟨le_rfl, le_rfl, z⟩
  | leave =>
    obtain ⟨u, hu, rfl, hat⟩ := hsep
    have hB : 2 < B := hρ 2 (List.mem_append_left _ List.mem_cons_self)
    have r2 : ∀ x ∈ u ++ [5], x < B := fun x hx => hρ x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))
    have n2 : ∀ x ∈ u ++ [5], x ≠ 2 := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact (hu x hx).1
      · rw [List.mem_singleton.1 hx]
        decide
    dsimp only
    rw [List.foldr_cons, List.foldr_nil, pst_forward, List.foldr_cons, pst_word r2 n2, pst_start hB]
    dsimp only
    rw [cellV_marked hu hat]
    exact ⟨le_rfl, le_rfl, z⟩
  | @use τ hτ =>
    dsimp only
    have hs := hsame τ hτ
    have r1 : ∀ x ∈ τ.1, x < B := fun x hx => hrs τ hτ x (List.mem_append_left _ hx)
    have r2 : ∀ x ∈ τ.2, x < B := fun x hx => hrs τ hτ x (List.mem_append_right _ hx)
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, pst_fuel]
    rcases hs.shape with ⟨h1, h2⟩ | ⟨⟨u, hu, hu2⟩, ⟨v, hv, hv2⟩⟩
    · rw [pst_word r1 h1, pst_word r2 h2]
      refine ⟨le_rfl, Nat.le_succ _, fun c => ?_⟩
      dsimp only
      rw [← cellV_same hs]
      exact cells τ.1 c
    · have hB : 2 < B := r1 2 (by rw [hu]; exact List.mem_cons_self)
      have hs' : S.Same (2 :: u) (2 :: v) := by
        rw [← hu, ← hv]
        exact hs
      have r1' : ∀ x ∈ u, x < B := fun x hx => r1 x (by rw [hu]; exact List.mem_cons_of_mem _ hx)
      have r2' : ∀ x ∈ v, x < B := fun x hx => r2 x (by rw [hv]; exact List.mem_cons_of_mem _ hx)
      rw [hu, hv, List.foldr_cons, List.foldr_cons, pst_word r1' hu2, pst_word r2' hv2, pst_start hB, pst_start hB]
      dsimp only
      rw [← cellV_same_start hs']
      obtain ⟨a1, a2⟩ := cells u S.start
      refine ⟨?_, le_rfl, z⟩
      dsimp only
      omega
  | @move x hx hx2 =>
    have hxB := hΓ x hx
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, pst_fuel, pst_fuel,
      pst_other (by omega) (by omega) (by omega) (by omega) (by omega) hx2,
      pst_other (by omega) (by omega) (by omega) (by omega) (by omega) hx2, pst_fuel]
    refine ⟨le_rfl, Nat.le_succ _, fun c => ?_⟩
    dsimp only
    rw [show ((t.n + 1 + 1, 1) : ℕ × ℕ) = fuelMap (fuelMap (t.n, 1)) from rfl,
      cellV_map (fun p => fuelMap (fuelMap p)) rfl]
    exact fuel _
  | copy =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons,
      List.foldr_nil, pst_fuel, pst_forward, pst_forward, pst_copy, pst_copy]
    refine ⟨?_, le_rfl, z⟩
    dsimp only
    omega
  | turn =>
    dsimp only
    rw [List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_nil, pst_backward, pst_pay,
      pst_forward]
    refine ⟨?_, le_rfl, z⟩
    dsimp only
    omega
  | back =>
    dsimp only
    rw [List.foldr_cons, List.foldr_cons, List.foldr_nil, List.foldr_cons, List.foldr_cons, List.foldr_nil, pst_fuel,
      pst_backward, pst_backward, pst_copy]
    exact ⟨le_rfl, le_rfl, z⟩

/-! ## A linear bound -/

/-- The first number of a word is at most five times its length. The proof keeps the part that a head or a start letter
can add. -/
theorem pst_bound (w : List ℕ) : (w.foldr (pst S B) ⟨0, 0, fun _ => (0, 0)⟩).v ≤ 5 * w.length := by
  classical
  suffices h : (w.foldr (pst S B) ⟨0, 0, fun _ => (0, 0)⟩).v + 4 * (w.foldr (pst S B) ⟨0, 0, fun _ => (0, 0)⟩).n ≤
      5 * w.length ∧ ∀ c, ((w.foldr (pst S B) ⟨0, 0, fun _ => (0, 0)⟩).c c).2 ≤ 1 ∧
        (w.foldr (pst S B) ⟨0, 0, fun _ => (0, 0)⟩).v + (4 * ((w.foldr (pst S B) ⟨0, 0, fun _ => (0, 0)⟩).c c).1 +
          ((w.foldr (pst S B) ⟨0, 0, fun _ => (0, 0)⟩).c c).2) ≤ 5 * w.length by
    exact (Nat.le_add_right _ _).trans h.1
  induction w with
  | nil => exact ⟨le_rfl, fun _ => ⟨Nat.zero_le _, le_rfl⟩⟩
  | cons x w ih =>
    rw [List.foldr_cons, List.length_cons]
    generalize w.foldr (pst S B) ⟨0, 0, fun _ => (0, 0)⟩ = t at ih ⊢
    generalize w.length = k at ih ⊢
    obtain ⟨h1, h2⟩ := ih
    by_cases e0 : x = B
    · subst e0
      rw [pst_fuel]
      dsimp only [fuelMap]
      refine ⟨by omega, fun c => ?_⟩
      have := h2 c
      omega
    by_cases e1 : x = B + 1
    · subst e1
      rw [pst_copy]
      dsimp only
      exact ⟨by omega, fun c => by omega⟩
    by_cases e2 : x = B + 2
    · subst e2
      rw [pst_forward]
      dsimp only
      exact ⟨by omega, fun c => by omega⟩
    by_cases e3 : x = B + 3
    · subst e3
      rw [pst_backward]
      dsimp only
      exact ⟨by omega, fun c => by omega⟩
    by_cases e4 : x = B + 4
    · subst e4
      rw [pst_pay]
      dsimp only
      exact ⟨by omega, fun c => by omega⟩
    by_cases e5 : x = 2
    · unfold pst
      rw [if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_pos e5]
      have := h2 S.start
      dsimp only
      exact ⟨by omega, fun c => by omega⟩
    · rw [pst_other e0 e1 e2 e3 e4 e5]
      dsimp only
      refine ⟨by omega, fun c => ?_⟩
      exact cellV_rel (S := S) (r := fun (a : ℕ × ℕ) (_ : Unit) => a.2 ≤ 1 ∧ t.v + (4 * a.1 + a.2) ≤ 5 * (k + 1))
        (z' := ()) ⟨Nat.zero_le _, by dsimp only; omega⟩ [x] (m' := ()) (g' := fun _ => ())
        ⟨le_rfl, by dsimp only; omega⟩ (fun d => ⟨(h2 d).1, by have := (h2 d).2; omega⟩) c

end States

/-! ## The coordinates -/

/-- The coordinates of the states. -/
inductive PIdx (C : Type)
  | v
  | n
  | cn (c : C)
  | ce (c : C)

instance {C : Type} [Finite C] : Finite (PIdx C) := by
  refine Finite.of_injective (β := Fin 2 ⊕ (Fin 2 × C)) (fun i => match i with
    | .v => Sum.inl 0
    | .n => Sum.inl 1
    | .cn c => Sum.inr (0, c)
    | .ce c => Sum.inr (1, c)) fun i j h => ?_
  cases i <;> cases j <;> simp_all

/-- The numbers of a state. -/
def pEnc {C : Type} (t : PState C) : PIdx C → ℕ
  | .v => t.v
  | .n => t.n
  | .cn c => (t.c c).1
  | .ce c => (t.c c).2

/-- The state of a vector. -/
def pDec {C : Type} (y : PIdx C → ℕ) : PState C := ⟨y .v, y .n, fun c => (y (.cn c), y (.ce c))⟩

theorem pEnc_pDec {C : Type} (y : PIdx C → ℕ) : pEnc (pDec y) = y := by
  funext i
  cases i <;> rfl

/-- The order of the coordinates. -/
def pRank {C : Type} (r : C → ℕ) (M : ℕ) : PIdx C → ℕ
  | .v => 0
  | .cn c => 1 + r c
  | .ce c => 1 + M + r c
  | .n => 1 + 2 * M

theorem pRank_injective {C : Type} {r : C → ℕ} {M : ℕ} (hr : Function.Injective r) (hM : ∀ c, r c < M) :
    Function.Injective (pRank r M) := by
  intro i j h
  cases i with
  | v => cases j <;> first | rfl | (dsimp only [pRank] at h; omega)
  | n =>
    cases j with
    | cn d => have := hM d; dsimp only [pRank] at h; omega
    | ce d => have := hM d; dsimp only [pRank] at h; omega
    | n => rfl
    | v => dsimp only [pRank] at h; omega
  | cn c =>
    have hc := hM c
    cases j with
    | cn d => exact congrArg PIdx.cn (hr (by dsimp only [pRank] at h; omega))
    | ce d => have := hM d; dsimp only [pRank] at h; omega
    | v => dsimp only [pRank] at h; omega
    | n => dsimp only [pRank] at h; omega
  | ce c =>
    have hc := hM c
    cases j with
    | cn d => have := hM d; dsimp only [pRank] at h; omega
    | ce d => exact congrArg PIdx.ce (hr (by dsimp only [pRank] at h; omega))
    | v => dsimp only [pRank] at h; omega
    | n => dsimp only [pRank] at h; omega

section Triangular

variable {S : CellSys} {B : ℕ} {r : S.C → ℕ} {M : ℕ}

/-- A number of a cell behind a letter is a triangular form. -/
theorem cellV_form [Fintype (PIdx S.C)] [DecidableEq (PIdx S.C)]
    (hstep : ∀ s c d, S.mv s c = some d → d = c ∨ r c < r d) (x : ℕ) (c : S.C) (k : S.C → PIdx S.C)
    (π : ℕ × ℕ → ℕ) (hπ : π (0, 0) = 0) {m : (PIdx S.C → ℕ) → ℕ × ℕ}
    (hm : UpForm (pRank r M) (pRank r M (k c)) fun y => π (m y)) {g : (PIdx S.C → ℕ) → S.C → ℕ × ℕ}
    (hg : ∀ y d, π (g y d) = y (k d)) (hk : ∀ d, r c < r d → pRank r M (k c) < pRank r M (k d)) :
    TriForm (pRank r M) (k c) fun y => π (cellV S (0, 0) [x] (m y) (g y) c) := by
  classical
  simp only [cellV_single]
  by_cases h1 : x = 2 ∨ x = 6
  · simp only [if_pos h1, hπ]
    exact (UpForm.const 0).tri
  by_cases h2 : x = 5
  · by_cases h3 : S.good c
    · simp only [if_neg h1, if_pos h2, if_pos h3]
      exact hm.tri
    · simp only [if_neg h1, if_pos h2, if_neg h3, hπ]
      exact (UpForm.const 0).tri
  · simp only [if_neg h1, if_neg h2]
    cases h4 : S.mv x c with
    | none =>
      simp only [hπ]
      exact (UpForm.const 0).tri
    | some d =>
      simp only [hg]
      rcases hstep x c d h4 with rfl | h5
      · exact TriForm.coord _
      · exact (UpForm.coord (hk d h5)).tri

/-- The first number behind a letter is the first number and a linear function of the other coordinates. -/
theorem pst_first [Fintype (PIdx S.C)] [DecidableEq (PIdx S.C)] (x : ℕ) :
    ∃ g, UpForm (pRank r M) (pRank r M .v) g ∧
      ∀ y : PIdx S.C → ℕ, pEnc (pst S B x (pDec y)) .v = y .v + g y := by
  have un : UpForm (pRank r M) (pRank r M .v) fun y : PIdx S.C → ℕ => y .n :=
    UpForm.coord (by dsimp only [pRank]; omega)
  have ucn : UpForm (pRank r M) (pRank r M .v) fun y : PIdx S.C → ℕ => y (.cn S.start) :=
    UpForm.coord (by dsimp only [pRank]; omega)
  have uce : UpForm (pRank r M) (pRank r M .v) fun y : PIdx S.C → ℕ => y (.ce S.start) :=
    UpForm.coord (by dsimp only [pRank]; omega)
  by_cases h0 : x = B
  · subst h0
    exact ⟨_, UpForm.const 1, fun y => by rw [pst_fuel]; rfl⟩
  by_cases h1 : x = B + 1
  · subst h1
    exact ⟨_, UpForm.const 2, fun y => by rw [pst_copy]; rfl⟩
  by_cases h2 : x = B + 2
  · subst h2
    exact ⟨_, un.mul 4, fun y => by rw [pst_forward]; rfl⟩
  by_cases h3 : x = B + 3
  · subst h3
    exact ⟨_, UpForm.const 1, fun y => by rw [pst_backward]; rfl⟩
  by_cases h4 : x = B + 4
  · subst h4
    exact ⟨_, UpForm.const 2, fun y => by rw [pst_pay]; rfl⟩
  by_cases h5 : x = 2
  · refine ⟨_, (ucn.mul 4).add uce, fun y => ?_⟩
    unfold pst
    rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
    rfl
  · exact ⟨_, UpForm.const 0, fun y => by rw [pst_other h0 h1 h2 h3 h4 h5]; rfl⟩

/-- All coordinates behind a letter are triangular forms. -/
theorem pst_form [Fintype (PIdx S.C)] [DecidableEq (PIdx S.C)] (hM : ∀ c, r c < M)
    (hstep : ∀ s c d, S.mv s c = some d → d = c ∨ r c < r d) (x : ℕ) (i : PIdx S.C) :
    TriForm (pRank r M) i fun y => pEnc (pst S B x (pDec y)) i := by
  have zero : ∀ i : PIdx S.C, TriForm (pRank r M) i fun _ : PIdx S.C → ℕ => 0 := fun i => (UpForm.const 0).tri
  have c2 : ∀ c : S.C, pRank r M (.cn c) < pRank r M (.ce c) := fun c => by
    have := hM c
    dsimp only [pRank]
    omega
  have c4 : ∀ c : S.C, pRank r M (.cn c) < pRank r M .n := fun c => by
    have := hM c
    dsimp only [pRank]
    omega
  cases i with
  | v =>
    obtain ⟨g, hg, h⟩ := pst_first (S := S) (B := B) (r := r) (M := M) x
    simp only [h]
    exact hg.tri_add
  | n =>
    by_cases h0 : x = B
    · subst h0
      simp only [pst_fuel]
      exact (UpForm.const 1).tri_add
    by_cases h1 : x = B + 1
    · subst h1
      simp only [pst_copy]
      exact zero _
    by_cases h2 : x = B + 2
    · subst h2
      simp only [pst_forward]
      exact zero _
    by_cases h3 : x = B + 3
    · subst h3
      simp only [pst_backward]
      exact zero _
    by_cases h4 : x = B + 4
    · subst h4
      simp only [pst_pay]
      exact TriForm.coord _
    by_cases h5 : x = 2
    · simp only [pst, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
      exact zero _
    · simp only [pst_other h0 h1 h2 h3 h4 h5]
      exact TriForm.coord _
  | cn c =>
    by_cases h0 : x = B
    · subst h0
      simp only [pst_fuel]
      exact (UpForm.coord (c2 c)).tri_add
    by_cases h1 : x = B + 1
    · subst h1
      simp only [pst_copy]
      exact zero _
    by_cases h2 : x = B + 2
    · subst h2
      simp only [pst_forward]
      exact zero _
    by_cases h3 : x = B + 3
    · subst h3
      simp only [pst_backward]
      exact zero _
    by_cases h4 : x = B + 4
    · subst h4
      simp only [pst_pay]
      exact zero _
    by_cases h5 : x = 2
    · simp only [pst, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
      exact zero _
    · simp only [pst_other h0 h1 h2 h3 h4 h5]
      exact cellV_form hstep x c PIdx.cn Prod.fst rfl (m := fun y => (y .n, 1)) (UpForm.coord (c4 c))
        (g := fun y d => (y (.cn d), y (.ce d))) (fun _ _ => rfl) fun d hd => by dsimp only [pRank]; omega
  | ce c =>
    by_cases h0 : x = B
    · subst h0
      simp only [pst_fuel]
      exact TriForm.coord _
    by_cases h1 : x = B + 1
    · subst h1
      simp only [pst_copy]
      exact zero _
    by_cases h2 : x = B + 2
    · subst h2
      simp only [pst_forward]
      exact zero _
    by_cases h3 : x = B + 3
    · subst h3
      simp only [pst_backward]
      exact zero _
    by_cases h4 : x = B + 4
    · subst h4
      simp only [pst_pay]
      exact zero _
    by_cases h5 : x = 2
    · simp only [pst, if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
      exact zero _
    · simp only [pst_other h0 h1 h2 h3 h4 h5]
      exact cellV_form hstep x c PIdx.ce Prod.snd rfl (m := fun y => (y .n, 1)) (UpForm.const 1)
        (g := fun y d => (y (.cn d), y (.ce d))) (fun _ _ => rfl) fun d hd => by dsimp only [pRank]; omega

/-- The coefficients are at most four and the constants are at most two. -/
theorem pst_entries [DecidableEq (PIdx S.C)] (x : ℕ) (i j : PIdx S.C) :
    pEnc (pst S B x (pDec (Pi.single j 1))) i ≤ 4 + pEnc (pst S B x (pDec 0)) i ∧
      pEnc (pst S B x (pDec 0)) i ≤ 2 := by
  have h1 : ∀ i : PIdx S.C, (Pi.single j 1 : PIdx S.C → ℕ) i ≤ 1 := fun i => by
    by_cases h : i = j
    · rw [h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact Nat.zero_le _
  have h2 : ∀ i i' : PIdx S.C, i ≠ i' →
      (Pi.single j 1 : PIdx S.C → ℕ) i = 0 ∨ (Pi.single j 1 : PIdx S.C → ℕ) i' = 0 := fun i i' h => by
    by_cases h3 : i = j
    · right
      exact Pi.single_eq_of_ne (fun h4 => h (h3.trans h4.symm)) 1
    · left
      exact Pi.single_eq_of_ne h3 1
  have cell : ∀ (y : PIdx S.C → ℕ), (∀ i, y i ≤ 1) → ∀ c : S.C,
      (cellV S (0, 0) [x] (y .n, 1) (fun d => (y (.cn d), y (.ce d))) c).1 ≤ 1 ∧
        (cellV S (0, 0) [x] (y .n, 1) (fun d => (y (.cn d), y (.ce d))) c).2 ≤ 1 := fun y hy c =>
    cellV_rel (S := S) (r := fun (a : ℕ × ℕ) (_ : Unit) => a.1 ≤ 1 ∧ a.2 ≤ 1) (z' := ())
      ⟨Nat.zero_le _, Nat.zero_le _⟩ [x] (m' := ()) (g' := fun _ => ()) ⟨hy _, le_rfl⟩ (fun d => ⟨hy _, hy _⟩) c
  generalize (Pi.single j 1 : PIdx S.C → ℕ) = y at h1 h2 ⊢
  have v1 := h1 .v
  have n1 := h1 .n
  have vn := h2 .v .n (by simp)
  have s1 := h1 (.cn S.start)
  have s2 := h1 (.ce S.start)
  have s3 := h2 .v (.cn S.start) (by simp)
  have s4 := h2 (.cn S.start) (.ce S.start) (by simp)
  by_cases e0 : x = B
  · subst e0
    rw [pst_fuel, pst_fuel]
    cases i with
    | v => dsimp only [pEnc, pDec, Pi.zero_apply]; omega
    | n => dsimp only [pEnc, pDec, Pi.zero_apply]; omega
    | cn c =>
      have := h1 (.cn c)
      have := h1 (.ce c)
      dsimp only [pEnc, pDec, Pi.zero_apply, fuelMap]
      omega
    | ce c =>
      have := h1 (.ce c)
      dsimp only [pEnc, pDec, Pi.zero_apply, fuelMap]
      omega
  by_cases e1 : x = B + 1
  · subst e1
    rw [pst_copy, pst_copy]
    cases i <;> dsimp only [pEnc, pDec, Pi.zero_apply] <;> omega
  by_cases e2 : x = B + 2
  · subst e2
    rw [pst_forward, pst_forward]
    cases i <;> dsimp only [pEnc, pDec, Pi.zero_apply] <;> omega
  by_cases e3 : x = B + 3
  · subst e3
    rw [pst_backward, pst_backward]
    cases i <;> dsimp only [pEnc, pDec, Pi.zero_apply] <;> omega
  by_cases e4 : x = B + 4
  · subst e4
    rw [pst_pay, pst_pay]
    cases i <;> dsimp only [pEnc, pDec, Pi.zero_apply] <;> omega
  by_cases e5 : x = 2
  · simp only [pst, if_neg e0, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_pos e5]
    cases i <;> dsimp only [pEnc, pDec, Pi.zero_apply] <;> omega
  · rw [pst_other e0 e1 e2 e3 e4 e5, pst_other e0 e1 e2 e3 e4 e5]
    cases i with
    | v => dsimp only [pEnc, pDec, Pi.zero_apply]; omega
    | n => dsimp only [pEnc, pDec, Pi.zero_apply]; omega
    | cn c => exact ⟨((cell y h1 c).1.trans (by omega)).trans (Nat.le_add_right 4 _),
        (cell 0 (fun _ => Nat.zero_le _) c).1.trans (by omega)⟩
    | ce c => exact ⟨((cell y h1 c).2.trans (by omega)).trans (Nat.le_add_right 4 _),
        (cell 0 (fun _ => Nat.zero_le _) c).2.trans (by omega)⟩

theorem foldr_pEnc (w : List ℕ) (y : PIdx S.C → ℕ) :
    w.foldr (fun x y => pEnc (pst S B x (pDec y))) y = pEnc (w.foldr (pst S B) (pDec y)) := by
  induction w with
  | nil => exact (pEnc_pDec y).symm
  | cons x w ih =>
    rw [List.foldr_cons, ih, List.foldr_cons]
    rfl

end Triangular

/-- One monotone interpretation over the natural numbers orients every rule. All its matrices are triangular with entries
of at most four, and the entries of the vectors are at most two. -/
def SmallTriangular (rs : List (List ℕ × List ℕ)) : Prop :=
  ∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧ I.IsTriangular ∧
    ((∀ s p i j, I.mat s p i j ≤ 4) ∧ ∀ s i, I.const s i ≤ 2) ∧
      ∀ ρ ∈ rs, I.Orients {0} 1 (strT ρ.1) (strT ρ.2)

/-- The interpretation. If a finite system of cells with ranks gives both sides of each exchange the same
reading and separates `ρ`, then a monotone interpretation over the natural numbers with triangular matrices orients all
rules. The entries of the matrices are at most four, the entries of the vectors are at most two, and the first entry of
the value of a word is at most five times its length. -/
theorem pass_orients_of_cells {S : CellSys} {B : ℕ} {rs : List (List ℕ × List ℕ)} {Γ : List ℕ} {ρ : List ℕ × List ℕ}
    (hrank : S.Ranked) (hsame : ∀ τ ∈ rs, S.Same τ.1 τ.2) (hsep : S.Sep ρ)
    (hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B) (hΓ : ∀ x ∈ Γ, x < B) (hρ : ∀ x ∈ ρ.1 ++ ρ.2, x < B) :
    ∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧ I.IsTriangular ∧
      ((∀ s p i j, I.mat s p i j ≤ 4) ∧ ∀ s i, I.const s i ≤ 2) ∧
        (∀ τ ∈ passSys rs Γ B ρ, I.Orients {0} 1 (strT τ.1) (strT τ.2)) ∧
          ∀ w, I.eval 0 (strT w) 0 ≤ 5 * w.length := by
  classical
  haveI := S.finite
  haveI := Fintype.ofFinite S.C
  haveI := Fintype.ofFinite (PIdx S.C)
  obtain ⟨r, hr, hstep⟩ := hrank
  obtain ⟨M, hM⟩ : ∃ M, ∀ c, r c < M :=
    ⟨Finset.univ.sup r + 1, fun c => Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ c))⟩
  obtain ⟨D, I, e, h1, h2, h3, h4, h5, h6⟩ := exists_triangular_of_forms (rk := pRank r M) (pRank_injective hr hM) .v
    (fun i hi => by cases i with
      | v => exact absurd rfl hi
      | n => dsimp only [pRank]; omega
      | cn c => dsimp only [pRank]; omega
      | ce c => dsimp only [pRank]; omega)
    (F := fun x y => pEnc (pst S B x (pDec y))) (fun x i => pst_form hM hstep x i) fun x => pst_first x
  refine ⟨D, I, h1, h2, ⟨fun s p i j => ?_, fun s i => ?_⟩, fun τ hτ α => ?_, fun w => ?_⟩
  · have a1 := h5 s p i j
    have a2 := (pst_entries (S := S) (B := B) s (e i) (e j)).1
    omega
  · rw [h6]
    exact (pst_entries (S := S) (B := B) s (e i) (e i)).2
  · obtain ⟨d1, d2, d3⟩ := passRule_down (S := S) hsame hsep hrs hΓ hρ (mem_passSys.1 hτ) (pDec (α () ∘ e.symm))
    refine ⟨fun i => ?_, 0, rfl, ?_⟩
    · rw [h4, h4, foldr_pEnc, foldr_pEnc]
      cases e i with
      | v => exact (Nat.le_succ _).trans d1
      | n => exact d2
      | cn c => exact (d3 c).1
      | ce c => exact (d3 c).2
    · rw [h4, h4, foldr_pEnc, foldr_pEnc, h3]
      exact d1
  · rw [h4, foldr_pEnc, h3]
    exact pst_bound w

end ObservationBoundary.Meta.MatrixTermination
