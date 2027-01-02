/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RationalSystemModel
import Mathlib.Data.Real.Archimedean

set_option autoImplicit false

/-!
# Termination, computability and the reduction for a field

The system of a list of equations terminates for each list, and it is computed from the list. A polynomial
equation has a solution in positive numbers of a field if and only if its list of equations has one. So for
each dimension `d + 2` a computable map sends a polynomial equation to a finite terminating string rewriting
system, and an interpretation of this dimension over the nonnegative numbers of the field orients the system
if and only if the equation has a solution in positive numbers of the field.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Termination -/

section Termination

/-- The number of letters `e`, the number of pairs with `q` in front of `c`, and twice the number of letters
`q`. -/
def potR (w : List ℕ) : ℕ := cnt (wt 1) w + invs (wt 0) (wt 2) w + 2 * cnt (wt 0) w

theorem potR_split (x y r : List ℕ) : potR (x ++ (r ++ y)) =
    potR x + potR y + cnt (wt 0) x * cnt (wt 2) y + potR r + cnt (wt 0) x * cnt (wt 2) r +
      cnt (wt 0) r * cnt (wt 2) y := by
  unfold potR
  simp only [cnt_append, invs_append]
  ring

theorem potR_ctx {l r : List ℕ} (h0 : cnt (wt 0) r ≤ cnt (wt 0) l) (h2 : cnt (wt 2) r ≤ cnt (wt 2) l)
    (x y : List ℕ) : (potR r ≤ potR l → potR (x ++ (r ++ y)) ≤ potR (x ++ (l ++ y))) ∧
      (potR r < potR l → potR (x ++ (r ++ y)) < potR (x ++ (l ++ y))) := by
  rw [potR_split, potR_split]
  have h1 : cnt (wt 0) x * cnt (wt 2) r ≤ cnt (wt 0) x * cnt (wt 2) l := Nat.mul_le_mul_left _ h2
  have h3 : cnt (wt 0) r * cnt (wt 2) y ≤ cnt (wt 0) l * cnt (wt 2) y := Nat.mul_le_mul_right _ h0
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem quietR {w : List ℕ} (h : ∀ a ∈ w, 3 ≤ a) :
    cnt (wt 0) w = 0 ∧ cnt (wt 1) w = 0 ∧ cnt (wt 2) w = 0 ∧ potR w = 0 := by
  have h0 : cnt (wt 0) w = 0 := cnt_zero fun a ha => if_neg (by have := h a ha; omega)
  have h1 : cnt (wt 1) w = 0 := cnt_zero fun a ha => if_neg (by have := h a ha; omega)
  have h2 : cnt (wt 2) w = 0 := cnt_zero fun a ha => if_neg (by have := h a ha; omega)
  refine ⟨h0, h1, h2, ?_⟩
  unfold potR
  rw [h1, h0, invs_zero (f := wt 0) (g := wt 2) fun a ha => if_neg (by have := h a ha; omega)]

/-- The letters of the equations between words. -/
theorem wordEqs_ge {d : ℕ} {E : Eqs} {ρ : List ℕ × List ℕ} (h : ρ ∈ wordEqs d E) :
    (∀ a ∈ ρ.1, 6 ≤ a) ∧ ∀ a ∈ ρ.2, 6 ≤ a := by
  have cge : ∀ {z : ℕ}, z ∈ coreL d E → 6 ≤ z := fun hz => by
    have h1 := isC_core hz
    unfold IsC at h1
    omega
  have pge : ∀ {i : ℕ}, 2 ≤ i → ∀ a ∈ pl d i, 6 ≤ a := fun hi a ha => le_trans (by norm_num) (pl_ge hi ha)
  have ap : ∀ {x y : List ℕ}, (∀ a ∈ x, 6 ≤ a) → (∀ a ∈ y, 6 ≤ a) → ∀ a ∈ x ++ y, 6 ≤ a := fun hx hy a ha =>
    (List.mem_append.1 ha).elim (hx a) (hy a)
  have co : ∀ {z : ℕ} {y : List ℕ}, 6 ≤ z → (∀ a ∈ y, 6 ≤ a) → ∀ a ∈ z :: y, 6 ≤ a := fun hz hy a ha =>
    (List.mem_cons.1 ha).elim (fun e => e ▸ hz) (hy a)
  have ni : ∀ a ∈ ([] : List ℕ), 6 ≤ a := fun a ha => absurd ha List.not_mem_nil
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, _, h⟩ := List.mem_flatMap.1 h
    have a1 := pge (i := i + 2) (by omega)
    have a2 := pge (i := i + 3) (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨ap a1 a1, a1⟩
    · exact ⟨ap a1 a2, a1⟩
    · exact ⟨ap a2 a1, a1⟩
  rcases List.mem_append.1 h with h | h
  · obtain ⟨z, hz, h⟩ := List.mem_flatMap.1 h
    have a1 := co (cge hz) ni
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨co (cge hz) (pge le_rfl), a1⟩
    · exact ⟨ap (pge le_rfl) a1, a1⟩
  rcases List.mem_append.1 h with h | h
  · simp only [pairsD, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have wge : ∀ {w : List ℕ}, (∀ k ∈ w, k ∈ vars E) → ∀ a ∈ w.map (xl d), 6 ≤ a := fun hw a ha =>
    cge (core_words (d := d) hw a ha)
  rcases List.mem_append.1 h with h | h
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    have a1 := cge (core_xl (d := d) hk)
    have a2 := cge (core_yl (d := d) hk)
    exact ⟨co a1 (co le_rfl ni), co a2 (co a1 ni)⟩
  rcases List.mem_append.1 h with h | h
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    obtain ⟨b1, b2⟩ := vars_plus hr
    exact ⟨co (cge (core_yl b1)) (wge b2), co le_rfl (ap (wge b2) (co le_rfl ni))⟩
  · obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
    obtain ⟨b1, b2⟩ := vars_mono hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨ap (wge b1) (wge b2), ap (wge b2) (wge b1)⟩
    · exact ⟨ap (wge b1) (co le_rfl (wge b2)), ap (wge b2) (co le_rfl (wge b1))⟩

/-- Matrices over the natural numbers for the letters `u` and `l`, and the matrix one for the other letters of
the core. -/
def natZ (a : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  if a = 6 then !![1, 1; 0, 1] else if a = 7 then !![1, 0; 1, 1] else 1

theorem natZ_corner (a : ℕ) : 1 ≤ natZ a 0 0 := by
  unfold natZ
  split_ifs <;> decide

theorem wvec_ctx {d : ℕ} {l r : List ℕ} (h : DnK (rI d natZ 2) l r) (x y : List ℕ) :
    wvec (rI d natZ 2) (x ++ (r ++ y)) 0 < wvec (rI d natZ 2) (x ++ (l ++ y)) 0 := by
  have h1 : ∀ i, wvec (rI d natZ 2) (r ++ y) i ≤ wvec (rI d natZ 2) (l ++ y) i := fun i => by
    rw [wvec_append, wvec_append]
    exact Nat.add_le_add (mulVec_le h.1 (fun _ => le_rfl) i) (h.2.1 i)
  have h2 : wvec (rI d natZ 2) (r ++ y) 0 < wvec (rI d natZ 2) (l ++ y) 0 := by
    rw [wvec_append, wvec_append]
    exact Nat.add_lt_add_of_le_of_lt (mulVec_le h.1 (fun _ => le_rfl) 0) (Nat.lt_of_succ_le h.2.2)
  have h3 : 0 < matW (lmat (rI d natZ 2)) x 0 0 := corner_word_pos (b := 2) (by norm_num) natZ_corner x
  rw [wvec_append _ x, wvec_append _ x]
  refine Nat.add_lt_add_right ?_ _
  exact Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left _ (h1 j))
    ⟨0, Finset.mem_univ _, Nat.mul_lt_mul_of_pos_left h2 h3⟩

theorem cnt_rep_zero (n : ℕ) : cnt (wt 0) (rep [0] n) = n ∧ cnt (wt 1) (rep [0] n) = 0 ∧
    cnt (wt 2) (rep [0] n) = 0 ∧ invs (wt 0) (wt 2) (rep [0] n) = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    show cnt (wt 0) (rep [0] n ++ [0]) = _ ∧ cnt (wt 1) (rep [0] n ++ [0]) = _ ∧
      cnt (wt 2) (rep [0] n ++ [0]) = _ ∧ invs (wt 0) (wt 2) (rep [0] n ++ [0]) = _
    rw [cnt_append, cnt_append, cnt_append, invs_append, i1, i2, i3, i4]
    refine ⟨rfl, rfl, rfl, ?_⟩
    show 0 + n * 0 + 0 = 0
    omega

/-- The system of each list of equations terminates. -/
theorem ratSys_terminates (d : ℕ) (E : Eqs) : StrTerminates (ratSys d E) := by
  obtain ⟨s1, s2, s3, s4⟩ := dnK_still (d := d) (Zc := natZ) (b := 2) rfl rfl
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
    fun w : List ℕ => (potR w, wvec (rI d natZ 2) w 0)) ?_
    (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  intro v u hvu
  obtain ⟨x, y, ρ, hρ, rfl, rfl⟩ := hvu
  show Prod.Lex (· < ·) (· < ·) (potR (x ++ (ρ.2 ++ y)), wvec (rI d natZ 2) (x ++ (ρ.2 ++ y)) 0)
    (potR (x ++ (ρ.1 ++ y)), wvec (rI d natZ 2) (x ++ (ρ.1 ++ y)) 0)
  rw [Prod.lex_def]
  have still : DnK (rI d natZ 2) ρ.1 ρ.2 → cnt (wt 0) ρ.2 ≤ cnt (wt 0) ρ.1 → cnt (wt 2) ρ.2 ≤ cnt (wt 2) ρ.1 →
      potR ρ.2 ≤ potR ρ.1 → potR (x ++ (ρ.2 ++ y)) < potR (x ++ (ρ.1 ++ y)) ∨
        potR (x ++ (ρ.2 ++ y)) = potR (x ++ (ρ.1 ++ y)) ∧
          wvec (rI d natZ 2) (x ++ (ρ.2 ++ y)) 0 < wvec (rI d natZ 2) (x ++ (ρ.1 ++ y)) 0 := fun h h0 h2 h3 => by
    rcases Nat.lt_or_eq_of_le ((potR_ctx h0 h2 x y).1 h3) with h4 | h4
    · exact Or.inl h4
    · exact Or.inr ⟨h4, wvec_ctx h x y⟩
  have drop : cnt (wt 0) ρ.2 ≤ cnt (wt 0) ρ.1 → cnt (wt 2) ρ.2 ≤ cnt (wt 2) ρ.1 → potR ρ.2 < potR ρ.1 →
      potR (x ++ (ρ.2 ++ y)) < potR (x ++ (ρ.1 ++ y)) ∨ potR (x ++ (ρ.2 ++ y)) = potR (x ++ (ρ.1 ++ y)) ∧
        wvec (rI d natZ 2) (x ++ (ρ.2 ++ y)) 0 < wvec (rI d natZ 2) (x ++ (ρ.1 ++ y)) 0 := fun h0 h2 h3 =>
    Or.inl ((potR_ctx h0 h2 x y).2 h3)
  have gone : (∀ a ∈ ρ.2, 3 ≤ a) → 0 < potR ρ.1 → potR (x ++ (ρ.2 ++ y)) < potR (x ++ (ρ.1 ++ y)) ∨
      potR (x ++ (ρ.2 ++ y)) = potR (x ++ (ρ.1 ++ y)) ∧
        wvec (rI d natZ 2) (x ++ (ρ.2 ++ y)) 0 < wvec (rI d natZ 2) (x ++ (ρ.1 ++ y)) 0 := fun h h0 => by
    obtain ⟨q0, _, q2, q3⟩ := quietR h
    exact drop (by rw [q0]; exact Nat.zero_le _) (by rw [q2]; exact Nat.zero_le _) (by rwa [q3])
  have pge : ∀ {i : ℕ}, 2 ≤ i → ∀ a ∈ pl d i, 3 ≤ a := fun hi a ha => le_trans (by norm_num) (pl_ge hi ha)
  have pos : ∀ w : List ℕ, 0 < potR (w ++ [1]) := fun w => by
    unfold potR
    rw [cnt_append]
    show 0 < cnt (wt 1) w + 1 + _ + _
    omega
  rcases List.mem_append.1 hρ with hρ | hρ
  · simp only [baseR, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact drop (by decide) (by decide) (by decide)
    · exact drop (by decide) (by decide) (by decide)
    · exact drop (by decide) (by decide) (by decide)
    · exact still s1 (by decide) (by decide) (by decide)
    · exact still s2 (by decide) (by decide) (by decide)
    · obtain ⟨i1, i2, i3, i4⟩ := cnt_rep_zero (d + 2)
      have a0 : ∀ k n : ℕ, cnt (wt k) [n] = wt k n := fun k n => by
        rw [cnt_cons, cnt_nil, add_zero]
      have b0 : ∀ n : ℕ, invs (wt 0) (wt 2) [n] = 0 := fun n => by
        rw [invs_cons, cnt_nil, invs_nil, mul_zero]
      refine drop ?_ ?_ ?_
      · show cnt (wt 0) (2 :: (rep [0] (d + 2) ++ [1])) ≤ cnt (wt 0) (rep [0] (d + 2) ++ [2])
        rw [cnt_cons, cnt_append, cnt_append, a0, a0]
        show 0 + (cnt (wt 0) (rep [0] (d + 2)) + 0) ≤ cnt (wt 0) (rep [0] (d + 2)) + 0
        omega
      · show cnt (wt 2) (2 :: (rep [0] (d + 2) ++ [1])) ≤ cnt (wt 2) (rep [0] (d + 2) ++ [2])
        rw [cnt_cons, cnt_append, cnt_append, a0, a0]
        show 1 + (cnt (wt 2) (rep [0] (d + 2)) + 0) ≤ cnt (wt 2) (rep [0] (d + 2)) + 1
        omega
      · show potR (2 :: (rep [0] (d + 2) ++ [1])) < potR (rep [0] (d + 2) ++ [2])
        have w01 : wt 0 1 = 0 := rfl
        have w02 : wt 0 2 = 0 := rfl
        have w11 : wt 1 1 = 1 := rfl
        have w12 : wt 1 2 = 0 := rfl
        have w21 : wt 2 1 = 0 := rfl
        have w22 : wt 2 2 = 1 := rfl
        unfold potR
        simp only [cnt_cons, invs_cons, cnt_append, invs_append, cnt_nil, invs_nil, i1, i2, i3, i4, w01, w02, w11,
          w12, w21, w22, mul_zero, add_zero, zero_add, mul_one]
        omega
    · exact still s3 (by decide) (by decide) (by decide)
  rcases List.mem_append.1 hρ with hρ | hρ
  · obtain ⟨z, hz, hρ⟩ := List.mem_flatMap.1 hρ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    swap
    · exact gone (pge le_rfl) (pos [z])
    refine gone (fun a ha => ?_) (by
      show 0 < potR [0]
      decide)
    have h1 := isC_core hz
    unfold IsC at h1
    rw [List.mem_singleton.1 ha]
    omega
  rcases List.mem_append.1 hρ with hρ | hρ
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hρ
    exact gone (pge (by omega)) (by
      show 0 < potR [0]
      decide)
  rcases List.mem_append.1 hρ with hρ | hρ
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hρ
    have hrep : ∀ n, ∀ a ∈ rep (pl d (i + 3)) n, 3 ≤ a := fun n => by
      induction n with
      | zero => exact fun a ha => absurd ha List.not_mem_nil
      | succ n ih =>
        intro a ha
        rcases List.mem_append.1 (show a ∈ rep (pl d (i + 3)) n ++ pl d (i + 3) from ha) with ha | ha
        · exact ih a ha
        · exact pge (by omega) a ha
    have h5 : ∀ a ∈ [5], 3 ≤ a := by decide
    have ap : ∀ {x y : List ℕ}, (∀ a ∈ x, 3 ≤ a) → (∀ a ∈ y, 3 ≤ a) → ∀ a ∈ x ++ y, 3 ≤ a := fun hx hy a ha =>
      (List.mem_append.1 ha).elim (hx a) (hy a)
    have c4 : ∀ {y : List ℕ}, (∀ a ∈ y, 3 ≤ a) → ∀ a ∈ 4 :: y, 3 ≤ a := fun hy a ha =>
      (List.mem_cons.1 ha).elim (fun e => by omega) (hy a)
    obtain ⟨l0, _, l2, l3⟩ := quietR (w := (sepR d i).1) (c4 (ap (hrep _) h5))
    obtain ⟨r0, _, r2, r3⟩ := quietR (w := (sepR d i).2)
      (c4 (ap (hrep _) (ap (pge (by omega)) (ap (hrep _) h5))))
    exact still (s4 i (List.mem_range.1 hi)) (by rw [l0, r0]) (by rw [l2, r2]) (by rw [l3, r3])
  · obtain ⟨⟨a, b⟩, hab, hρ⟩ := List.mem_flatMap.1 hρ
    obtain ⟨g1, g2⟩ := wordEqs_ge hab
    have h3 : ∀ {w : List ℕ}, (∀ x ∈ w, 6 ≤ x) → ∀ x ∈ w, 3 ≤ x := fun hw x hx => le_trans (by norm_num) (hw x hx)
    simp only [eqE, List.mem_cons, List.not_mem_nil, or_false] at hρ
    rcases hρ with rfl | rfl
    · exact gone (h3 g2) (pos a)
    · exact gone (h3 g1) (pos b)

end Termination

/-! ## The map from the equations to the system -/

section Computability

theorem xl_primrec (d : ℕ) : Primrec (xl d) :=
  Primrec.nat_add.comp (Primrec.const (d + 12)) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

theorem yl_primrec (d : ℕ) : Primrec (yl d) :=
  Primrec.nat_add.comp (Primrec.const (d + 13)) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

theorem coreL_primrec (d : ℕ) : Primrec (coreL d) := by
  have h : Primrec fun k : ℕ => [xl d k, yl d k] := Primrec.list_cons.comp (xl_primrec d)
    (Primrec.list_cons.comp (yl_primrec d) (Primrec.const []))
  exact Primrec.list_append.comp (Primrec.const [6, 7, 8])
    (Primrec.list_flatMap vars_primrec (h.comp Primrec.snd).to₂)

theorem wordEqs_primrec (d : ℕ) : Primrec (wordEqs d) := by
  have two : ∀ {α : Type} [Primcodable α] {f g : α → List ℕ × List ℕ}, Primrec f → Primrec g →
      Primrec fun a => [f a, g a] := fun hf hg =>
    Primrec.list_cons.comp hf (Primrec.list_cons.comp hg (Primrec.const []))
  have one : ∀ {α : Type} [Primcodable α] {f : α → ℕ}, Primrec f → Primrec fun a => [f a] := fun hf =>
    Primrec.list_cons.comp hf (Primrec.const [])
  have hS : Primrec fun z : ℕ => [((z :: pl d 2, [z]) : List ℕ × List ℕ), (pl d 2 ++ [z], [z])] :=
    two (Primrec.pair (Primrec.list_cons.comp Primrec.id (Primrec.const _)) (one Primrec.id))
      (Primrec.pair (Primrec.list_append.comp (Primrec.const _) (one Primrec.id)) (one Primrec.id))
  have x := xl_primrec d
  have y := yl_primrec d
  have c : ∀ {α : Type} [Primcodable α] {f : α → ℕ} {g : α → List ℕ}, Primrec f → Primrec g →
      Primrec fun a => f a :: g a := fun hf hg => Primrec.list_cons.comp hf hg
  have six : ∀ {α : Type} [Primcodable α], Primrec fun _ : α => 6 := Primrec.const 6
  have hX : Primrec fun k : ℕ => (([xl d k, 6], [yl d k, xl d k]) : List ℕ × List ℕ) :=
    Primrec.pair (c x (one six)) (c y (one x))
  have m : Primrec fun w : List ℕ => w.map (xl d) := Primrec.list_map Primrec.id (x.comp Primrec.snd).to₂
  have hP : Primrec fun r : ℕ × List ℕ => ((yl d r.1 :: r.2.map (xl d), 6 :: (r.2.map (xl d) ++ [6])) :
      List ℕ × List ℕ) :=
    Primrec.pair (c (y.comp Primrec.fst) (m.comp Primrec.snd))
      (c six (Primrec.list_append.comp (m.comp Primrec.snd) (Primrec.const [6])))
  have hM : Primrec fun r : List ℕ × List ℕ =>
      [((r.1.map (xl d) ++ r.2.map (xl d), r.2.map (xl d) ++ r.1.map (xl d)) : List ℕ × List ℕ),
        (r.1.map (xl d) ++ 6 :: r.2.map (xl d), r.2.map (xl d) ++ 6 :: r.1.map (xl d))] := by
    have m1 : Primrec fun r : List ℕ × List ℕ => r.1.map (xl d) := m.comp Primrec.fst
    have m2 : Primrec fun r : List ℕ × List ℕ => r.2.map (xl d) := m.comp Primrec.snd
    exact two (Primrec.pair (Primrec.list_append.comp m1 m2) (Primrec.list_append.comp m2 m1))
      (Primrec.pair (Primrec.list_append.comp m1 (c six m2)) (Primrec.list_append.comp m2 (c six m1)))
  exact Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp
    (Primrec.list_flatMap (coreL_primrec d) (hS.comp Primrec.snd).to₂) (Primrec.list_append.comp
      (Primrec.const _) (Primrec.list_append.comp
        (Primrec.list_map vars_primrec (hX.comp Primrec.snd).to₂) (Primrec.list_append.comp
          (Primrec.list_map Primrec.fst (hP.comp Primrec.snd).to₂)
          (Primrec.list_flatMap Primrec.snd (hM.comp Primrec.snd).to₂)))))

/-- The map from the equations to the system is primitive recursive for each dimension. -/
theorem ratSys_primrec (d : ℕ) : Primrec (ratSys d) := by
  have hq : Primrec fun z : ℕ => [(([0], [z]) : List ℕ × List ℕ), ([z, 1], pl d 2)] :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.const _) (Primrec.list_cons.comp Primrec.id (Primrec.const [])))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.list_cons.comp Primrec.id (Primrec.const [1]))
        (Primrec.const _)) (Primrec.const []))
  have he : Primrec fun r : List ℕ × List ℕ => eqE r.1 r.2 :=
    Primrec.list_cons.comp (Primrec.pair (Primrec.list_append.comp Primrec.fst (Primrec.const _)) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.list_append.comp Primrec.snd (Primrec.const _)) Primrec.fst)
        (Primrec.const []))
  exact Primrec.list_append.comp (Primrec.const _) (Primrec.list_append.comp
    (Primrec.list_flatMap (coreL_primrec d) (hq.comp Primrec.snd).to₂) (Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_append.comp (Primrec.const _)
        (Primrec.list_flatMap (wordEqs_primrec d) (he.comp Primrec.snd).to₂))))

end Computability

/-! ## Polynomial equations in positive numbers of a field -/

section Polynomials

variable {𝕂 : Type*} [Semifield 𝕂] [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂]

/-- Two polynomials `P` and `Q` such that `P = Q` has a solution in positive numbers. -/
def PosSol (𝕂 : Type*) [CommSemiring 𝕂] [LT 𝕂] (p : List (List ℕ) × List (List ℕ)) : Prop :=
  ∃ m : ℕ → 𝕂, (∀ k, 0 < m k) ∧ value m p.1 = value m p.2

omit [CanonicallyOrderedAdd 𝕂] in
/-- The identity behind the equations: `(1 + sz)(1 + xz) = 1 + zz(1 + sx)` holds for a positive `z` only if
`z = s + x`. -/
theorem sum_of_productsK {s x z : 𝕂} (hz : 0 < z)
    (h : (1 + s * z) * (1 + x * z) = 1 + z * (z * (1 + s * x))) : z = s + x := by
  have e1 : (1 + s * z) * (1 + x * z) = 1 + z * (s + x) + s * x * (z * z) := by ring
  have e2 : 1 + z * (z * (1 + s * x)) = 1 + z * z + s * x * (z * z) := by ring
  rw [e1, e2] at h
  exact (mul_left_cancel₀ hz.ne' (add_left_cancel (add_right_cancel h))).symm

omit [CanonicallyOrderedAdd 𝕂] in
theorem value_of_solvesK {μ : ℕ → 𝕂} (hμ : ∀ k, 0 < μ k) (L : List (List ℕ))
    (h1 : ∀ r ∈ plusL L, μ r.1 = 1 + (r.2.map μ).prod)
    (h2 : ∀ r ∈ monoL L, (r.1.map μ).prod = (r.2.map μ).prod) :
    μ (nS 0 L) = 1 + value (fun k => μ (nv k)) L := by
  induction L with
  | nil =>
    have h3 : μ (nS 0 []) * (μ (nS 0 []) * 1) = μ (nS 0 []) * 1 := h2 _ List.mem_cons_self
    have h4 := mul_left_cancel₀ (hμ (nS 0 [])).ne' h3
    show μ (nS 0 []) = 1 + 0
    rwa [mul_one, ← add_zero (1 : 𝕂)] at h4
  | cons X L ih =>
    have hs := ih (fun r hr => h1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))))) fun r hr => h2 r (List.mem_cons_of_mem _ hr)
    have ha : μ (nS 1 (X :: L)) = 1 + μ (nS 0 L) * (μ (nS 0 (X :: L)) * 1) := h1 _ List.mem_cons_self
    have hb := h1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hc := h1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hd : μ (nS 4 (X :: L)) = 1 + μ (nS 0 (X :: L)) * (μ (nS 0 (X :: L)) * (μ (nS 3 (X :: L)) * 1)) :=
      h1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have he : μ (nS 1 (X :: L)) * (μ (nS 2 (X :: L)) * 1) = μ (nS 4 (X :: L)) * 1 :=
      h2 _ List.mem_cons_self
    have hx : ((X.map nv).map μ).prod = (X.map fun k => μ (nv k)).prod := by
      rw [List.map_map]
      rfl
    have hb' : μ (nS 2 (X :: L)) = 1 + (X.map fun k => μ (nv k)).prod * μ (nS 0 (X :: L)) := by
      rw [← hx]
      refine hb.trans ?_
      rw [List.map_append, List.prod_append]
      show 1 + _ * (μ (nS 0 (X :: L)) * 1) = _
      rw [mul_one]
    have hc' : μ (nS 3 (X :: L)) = 1 + μ (nS 0 L) * (X.map fun k => μ (nv k)).prod := by
      rw [← hx]
      exact hc
    simp only [mul_one] at ha hd he
    rw [ha, hb', hd, hc'] at he
    have h3 := sum_of_productsK (hμ (nS 0 (X :: L))) he
    rw [h3, hs]
    show 1 + value _ L + _ = 1 + ((X.map fun k => μ (nv k)).prod + value _ L)
    ring

/-- The values of the new unknowns. -/
def auxK (m : ℕ → 𝕂) (i : ℕ) : List (List ℕ) → 𝕂
  | [] => 1
  | X :: L =>
    let s := 1 + value m L
    let x := (X.map m).prod
    match i with
    | 0 => s + x
    | 1 => 1 + s * (s + x)
    | 2 => 1 + x * (s + x)
    | 3 => 1 + s * x
    | _ => 1 + (s + x) * ((s + x) * (1 + s * x))

/-- The assignment of all unknowns that belongs to an assignment of the unknowns of the polynomials. -/
def allK (m : ℕ → 𝕂) (n : ℕ) : 𝕂 :=
  match (Nat.unpair n).1 with
  | 0 => m (Nat.unpair n).2
  | i + 1 => ((Encodable.decode (α := List (List ℕ)) (Nat.unpair n).2).map (auxK m i)).getD 1

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem allK_nv (m : ℕ → 𝕂) (k : ℕ) : allK m (nv k) = m k := by
  unfold allK nv
  rw [Nat.unpair_pair]

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem allK_nS (m : ℕ → 𝕂) (i : ℕ) (L : List (List ℕ)) : allK m (nS i L) = auxK m i L := by
  unfold allK nS
  rw [Nat.unpair_pair]
  show ((Encodable.decode (Encodable.encode L)).map (auxK m i)).getD 1 = _
  rw [Encodable.encodek]
  rfl

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem auxK_zero (m : ℕ → 𝕂) (L : List (List ℕ)) : auxK m 0 L = 1 + value m L := by
  cases L with
  | nil => exact (add_zero 1).symm
  | cons X L =>
    show 1 + value m L + (X.map m).prod = 1 + ((X.map m).prod + value m L)
    ring

theorem auxK_pos (m : ℕ → 𝕂) (i : ℕ) (L : List (List ℕ)) : 0 < auxK m i L := by
  have one : ∀ t : 𝕂, 0 < 1 + t := fun t => lt_of_lt_of_le one_pos (le_add_of_nonneg_right (zero_le t))
  cases L with
  | nil => exact one_pos
  | cons X L =>
    rcases i with _ | _ | _ | _ | i
    · exact lt_of_lt_of_le (one _) (le_add_of_nonneg_right (zero_le _))
    · exact one _
    · exact one _
    · exact one _
    · exact one _

theorem allK_pos {m : ℕ → 𝕂} (hm : ∀ k, 0 < m k) (n : ℕ) : 0 < allK m n := by
  unfold allK
  split
  · exact hm _
  · rename_i i _
    cases Encodable.decode (α := List (List ℕ)) (Nat.unpair n).2 with
    | none => exact one_pos
    | some L => exact auxK_pos m i L

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem map_allK (m : ℕ → 𝕂) (X : List ℕ) : ((X.map nv).map (allK m)).prod = (X.map m).prod := by
  rw [List.map_map]
  exact congrArg List.prod (List.map_congr_left fun k _ => allK_nv m k)

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem plusL_allK (m : ℕ → 𝕂) (L : List (List ℕ)) :
    ∀ r ∈ plusL L, allK m r.1 = 1 + (r.2.map (allK m)).prod := by
  induction L with
  | nil => exact fun r hr => absurd hr List.not_mem_nil
  | cons X L ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · show allK m (nS 1 (X :: L)) = 1 + allK m (nS 0 L) * (allK m (nS 0 (X :: L)) * 1)
      rw [allK_nS, allK_nS, allK_nS, mul_one, auxK_zero m L]
      rfl
    rcases List.mem_cons.1 hr with rfl | hr
    · show allK m (nS 2 (X :: L)) = 1 + ((X.map nv ++ [nS 0 (X :: L)]).map (allK m)).prod
      rw [List.map_append, List.prod_append, map_allK, allK_nS]
      show _ = 1 + _ * (allK m (nS 0 (X :: L)) * 1)
      rw [allK_nS, mul_one]
      rfl
    rcases List.mem_cons.1 hr with rfl | hr
    · show allK m (nS 3 (X :: L)) = 1 + allK m (nS 0 L) * ((X.map nv).map (allK m)).prod
      rw [map_allK, allK_nS, allK_nS, auxK_zero m L]
      rfl
    rcases List.mem_cons.1 hr with rfl | hr
    · show allK m (nS 4 (X :: L)) =
        1 + allK m (nS 0 (X :: L)) * (allK m (nS 0 (X :: L)) * (allK m (nS 3 (X :: L)) * 1))
      rw [allK_nS, allK_nS, allK_nS, mul_one]
      rfl
    · exact ih r hr

omit [LinearOrder 𝕂] [IsStrictOrderedRing 𝕂] [CanonicallyOrderedAdd 𝕂] in
theorem monoL_allK (m : ℕ → 𝕂) (L : List (List ℕ)) :
    ∀ r ∈ monoL L, (r.1.map (allK m)).prod = (r.2.map (allK m)).prod := by
  induction L with
  | nil =>
    intro r hr
    rw [monoL, List.mem_singleton] at hr
    subst hr
    show allK m (nS 0 []) * (allK m (nS 0 []) * 1) = allK m (nS 0 []) * 1
    rw [allK_nS]
    show (1 : 𝕂) * (1 * 1) = 1 * 1
    rw [one_mul]
  | cons X L ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · show allK m (nS 1 (X :: L)) * (allK m (nS 2 (X :: L)) * 1) = allK m (nS 4 (X :: L)) * 1
      rw [allK_nS, allK_nS, allK_nS, mul_one, mul_one]
      show (1 + (1 + value m L) * (1 + value m L + (X.map m).prod)) *
          (1 + (X.map m).prod * (1 + value m L + (X.map m).prod)) =
        1 + (1 + value m L + (X.map m).prod) * ((1 + value m L + (X.map m).prod) *
          (1 + (1 + value m L) * (X.map m).prod))
      ring
    · exact ih r hr

/-- The equations. The list of equations has a solution in positive numbers if and only if the
polynomial equation has one. -/
theorem chainE_solvableK (p : List (List ℕ) × List (List ℕ)) :
    (∃ μ : ℕ → 𝕂, (∀ k, 0 < μ k) ∧ SolvesK μ (chainE p)) ↔ PosSol 𝕂 p := by
  constructor
  · rintro ⟨μ, hμ, h1, h2⟩
    refine ⟨fun k => μ (nv k), fun k => hμ _, ?_⟩
    have e1 := value_of_solvesK hμ p.1 (fun r hr => h1 r (List.mem_append_left _ hr))
      fun r hr => h2 r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
    have e2 := value_of_solvesK hμ p.2 (fun r hr => h1 r (List.mem_append_right _ hr))
      fun r hr => h2 r (List.mem_cons_of_mem _ (List.mem_append_right _ hr))
    have e3 : μ (nS 0 p.1) * 1 = μ (nS 0 p.2) * 1 := h2 _ List.mem_cons_self
    rw [mul_one, mul_one, e1, e2] at e3
    exact add_left_cancel e3
  · rintro ⟨m, hm, h⟩
    refine ⟨allK m, allK_pos hm, ?_, ?_⟩
    · intro r hr
      rcases List.mem_append.1 hr with hr | hr
      · exact plusL_allK m _ r hr
      · exact plusL_allK m _ r hr
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · show allK m (nS 0 p.1) * 1 = allK m (nS 0 p.2) * 1
        rw [allK_nS, allK_nS, auxK_zero, auxK_zero, h]
      rcases List.mem_append.1 hr with hr | hr
      · exact monoL_allK m _ r hr
      · exact monoL_allK m _ r hr

/-- Let `d + 2` be a dimension and `J` a nonempty set of coordinates. A computable map sends two
polynomials to a finite terminating string rewriting system. Let `X` be a class between the systems that a
monotone interpretation of this dimension over the nonnegative numbers of the field orients for `J` with the
step one and the systems that some interpretation of this dimension orients for some set and some step. The
system lies in `X` if and only if the polynomial equation has a solution in positive numbers of the field. -/
theorem rational_reduction [Archimedean 𝕂] (φ : 𝕂 →+* ℝ) (d : ℕ) {J : Set (Fin (d + 2))} (hJ : J.Nonempty)
    {X : List (List ℕ × List ℕ) → Prop}
    (h1 : ∀ rs, (∃ I : Interpretation 𝕂 strSig (d + 2), I.IsMonotone J ∧
      ∀ ρ ∈ rs, I.Orients J 1 (strT ρ.1) (strT ρ.2)) → X rs)
    (h2 : ∀ rs, X rs → ∃ (J : Set (Fin (d + 2))) (δ : 𝕂), 0 < δ ∧
      ∃ I : Interpretation 𝕂 strSig (d + 2), ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ∃ g : List (List ℕ) × List (List ℕ) → List (List ℕ × List ℕ), Computable g ∧
      (∀ p, StrTerminates (g p)) ∧ ∀ p, X (g p) ↔ PosSol 𝕂 p := by
  refine ⟨fun p => ratSys d (chainE p), ((ratSys_primrec d).comp chainE_primrec).to_comp,
    fun p => ratSys_terminates d _, fun p => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨J, δ, hδ, I, ho⟩ := h2 _ h
    exact (chainE_solvableK p).1 (solves_of_rational φ hδ ho)
  · obtain ⟨μ, hμ, hs⟩ := (chainE_solvableK p).2 h
    exact h1 _ (rational_of_solves hJ hμ hs)

/-- The rational numbers. -/
theorem rational_reduction_rat (d : ℕ) {J : Set (Fin (d + 2))} (hJ : J.Nonempty)
    {X : List (List ℕ × List ℕ) → Prop}
    (h1 : ∀ rs, (∃ I : Interpretation ℚ≥0 strSig (d + 2), I.IsMonotone J ∧
      ∀ ρ ∈ rs, I.Orients J 1 (strT ρ.1) (strT ρ.2)) → X rs)
    (h2 : ∀ rs, X rs → ∃ (J : Set (Fin (d + 2))) (δ : ℚ≥0), 0 < δ ∧
      ∃ I : Interpretation ℚ≥0 strSig (d + 2), ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ∃ g : List (List ℕ) × List (List ℕ) → List (List ℕ × List ℕ), Computable g ∧
      (∀ p, StrTerminates (g p)) ∧ ∀ p, X (g p) ↔ PosSol ℚ≥0 p :=
  rational_reduction (NNRat.castHom ℝ) d hJ h1 h2

end Polynomials

end ObservationBoundary.Meta.MatrixTermination
