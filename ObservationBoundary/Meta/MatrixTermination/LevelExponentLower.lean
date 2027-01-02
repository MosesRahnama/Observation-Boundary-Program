/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelStates
import ObservationBoundary.Meta.MatrixTermination.WeightedAutomata

set_option autoImplicit false

/-! # Necessary exponents and weights at the minimum number of states

The fourth rule bounds the entry of the product of the gadget words.
The product term in the doubling inequality counts the strict costs of both letters.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

/-- The coefficient of the selected entry in the lower bound for all gadget words. -/
def growthCost (D : ℕ) : ℕ := D * (2 ^ (D + 1) - 1)

/-- The constant contribution of one gadget at natural weights. -/
def unitCost (D : ℕ) : ℕ := D + 2 + 2 * (2 ^ (D + 1) - 1)

/-- The lower bound per gadget with natural selected weight t. -/
def pumpCost (D t : ℕ) : ℕ := (2 ^ (D + 1) - 1) * t + unitCost D

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
  {d D N : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) R} {i f : Fin d}

/-- Both endpoint loops contribute to an off-diagonal product entry. -/
theorem endpoints_add {X Y : Matrix (Fin d) (Fin d) R} (hne : i ≠ f)
    (hx : 1 ≤ X i i) (hy : 1 ≤ Y f f) :
    Y i f + X i f ≤ (X * Y) i f :=
  (add_le_add (le_mul_of_one_le_left' hx) (le_mul_of_one_le_right' hy)).trans
    (two_le_mul_entry X Y i f hne)

/-- The entries of distinct gadget words add along their product. -/
theorem StRules.product_floor (H : StRules D A N) (hne : i ≠ f) {z : R}
    (hz : ∀ j < D, z ≤ matW A (pump D j) i f) :
    D • z ≤ matW A (pumps D) i f := by
  have aux : ∀ l : List ℕ, (∀ j ∈ l, j < D) →
      l.length • z ≤ matW A (l.flatMap (pump D)) i f := by
    intro l
    induction l with
    | nil => intro _; simp only [List.length_nil, zero_smul]; exact zero_le _
    | cons j l ih =>
      intro hl
      have hj := hl j List.mem_cons_self
      have ht : ∀ k ∈ l, k < D := fun k hk => hl k (List.mem_cons_of_mem _ hk)
      rw [List.flatMap_cons, matW_append, List.length_cons, succ_nsmul]
      exact (add_le_add (ih ht) (hz j hj)).trans (endpoints_add hne
        (diag_of_one_le (H.one_le_pump hj) _) (diag_of_one_le (H.one_le_flatMap ht) _))
  simpa only [pumps, List.length_range] using aux (List.range D) (fun _ h => List.mem_range.mp h)

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
/-- The f-row of both letters is a unit row. The powers add the i,f entry. -/
theorem Block.power_rows (B : Block A i f) (hne : i ≠ f) (hf : 1 ≤ A 2 f f) :
    (∀ M : Matrix (Fin d) (Fin d) R, ∀ q, (A 0 * M) i q = M i q + A 0 i f * M f q) ∧
    (∀ M : Matrix (Fin d) (Fin d) R, ∀ q, (A 0 * M) f q = M f q) ∧
    (∀ M : Matrix (Fin d) (Fin d) R, ∀ q, (A 2 * M) f q = M f q) ∧
    ∀ n : ℕ, (A 2 * A 0 ^ n) i f = n • A 0 i f + A 2 i f := by
  obtain ⟨oi, ofi, pf⟩ := o_rows hne.symm B.o_ii B.o_rr B.o_ri
    (fun q h g => ⟨(B.out q h g).1, (B.out q h g).2.1⟩)
  have kf : ∀ q, q ≠ f → A 2 f q = 0 := by
    intro q h
    rcases eq_or_ne q i with rfl | hi
    · exact B.k_ri
    exact (B.out q hi h).2.2 f
  refine ⟨oi, ofi, fun M q => ?_, fun n => ?_⟩
  · rw [mul_row_single kf, le_antisymm B.k_le hf, one_mul]
  have ho : (A 0 ^ n) i f = n • A 0 i f := by
    induction n with
    | zero => rw [pow_zero, Matrix.one_apply_ne hne, zero_smul]
    | succ n ih => rw [pow_succ', oi, ih, pf, Matrix.one_apply_eq, mul_one, succ_nsmul]
  rw [mul_row_pair hne.symm (fun q h g => (B.out q h g).2.2 i), B.k_ii, one_mul,
    ho, pf, Matrix.one_apply_eq, mul_one]

/-- A strict fourth rule bounds the entire product entry. -/
theorem StRules.product_ceiling (H : StRules D A N) (B : Block A i f) (hne : i ≠ f)
    (hf : 1 ≤ A 2 f f)
    (h : (A 2 * (matW A (pumps D) * A 2)) i f < (A 2 * A 0 ^ N) i f) :
    matW A (pumps D) i f < N • A 0 i f := by
  rw [(B.power_rows hne hf).2.2.2] at h
  have e := endpoints_add hne (diag_of_one_le H.one_le_pumps i) hf
  have e' := mul_le_mul_entry (A 2) (matW A (pumps D) * A 2) i i f
  rw [B.k_ii, one_mul] at e'
  rw [add_comm] at e
  exact lt_of_add_lt_add_right ((e.trans e').trans_lt h)

/-- Strictness for the slack rule forces different endpoints, even if the definition permits equality. -/
theorem strict_block [Archimedean R] (hd : d ≤ D + 2) (h : Compatible A i f (stSAt D N)) :
    i ≠ f ∧ 0 < A 0 i f ∧ Block A i f ∧
      (A 2 * (matW A (pumps D) * A 2)) i f < (A 2 * A 0 ^ N) i f := by
  obtain ⟨hi, hf, hw, hs⟩ := h
  have ho := hs ([0], []) List.mem_cons_self
  simp only [matW_single, matW_nil] at ho
  have H := stRules_of_weak hw
  have hne : i ≠ f := by
    intro he
    subst f
    have sl : Slow fun n => rowS (A 0 ^ n) i := row_slow (hi 0) (hi 1) H.grow
    rw [Matrix.one_apply_eq] at ho
    exact ho.not_ge (by simpa using sl.loop_le 1)
  rw [Matrix.one_apply_ne hne] at ho
  refine ⟨hne, ho, (stSAt_block hd hi hw hne.symm ho).2, ?_⟩
  have hb := hs (2 :: List.replicate N 0, 2 :: (pumps D ++ [2]))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simpa only [matW_cons, matW_append, matW_replicate, matW_nil, mul_one] using hb

/-- One gadget already forces an exponential contribution. -/
theorem StRules.pump_floor (H : StRules D A N) (hne : i ≠ f)
    {j : ℕ} (hj : j < D) :
    (2 ^ (D+1) - 1) • A 0 i f ≤ matW A (pump D j) i f := by
  have ha := H.aa j hj
  have hv := H.vv j hj
  have hM := one_le_mul_entries hv (one_le_mul_entries ha ha)
  have add : EntryLe (A (vS j) * (A (aS j) * A (aS j)) + cornerE (A 0 i f) i f)
      (A (aS j) * A (vS j)) := by
    refine EntryLe.trans ?_ ((EntryLe.mul (one_add_cornerE_le H.slack hne.symm) (EntryLe.refl _)).trans (H.gad j hj))
    rw [add_mul, one_mul]
    exact entryLe_add (EntryLe.refl _) (cornerE_le_right (diag_of_one_le hM f))
  rw [matW_pump]
  exact double_lower (diag_of_one_le ha _) (diag_of_one_le ha _)
    (diag_of_one_le hv _) (diag_of_one_le hv _) add _

/-- The exponent needed for one strictly orienting automaton with at most D+2 states. -/
theorem exponent_lower [Archimedean R] (hd : d ≤ D + 2) (h : Compatible A i f (stSAt D N)) :
    growthCost D < N := by
  obtain ⟨hne, _, B, h4⟩ := strict_block hd h
  have H := stRules_of_weak h.weak
  have upper := H.product_ceiling B hne (h.final 2) h4
  have lower := H.product_floor hne (fun j hj => H.pump_floor hne hj)
  have key := lower.trans_lt upper
  rw [← MulAction.mul_smul] at key
  unfold growthCost
  by_contra! hc
  rw [nsmul_eq_mul, nsmul_eq_mul] at key
  exact key.not_ge (mul_le_mul_right' (Nat.cast_le.mpr hc) _)

section Natural

variable {M : ℕ → Matrix (Fin d) (Fin d) ℕ}

/-- Each strict comparison contributes at least one at the selected entry. -/
theorem nat_pump_floor (H : StRules D M N) (hne : i ≠ f)
    (hs : ∀ r ∈ stSAt D N, matW M r.2 i f < matW M r.1 i f)
    {j : ℕ} (hj : j < D) :
    pumpCost D (M 0 i f) ≤ matW M (pump D j) i f := by
  have ha := H.aa j hj
  have hv := H.vv j hj
  have ax := hs ([aS j], []) (mem_stSAt_gad hj List.mem_cons_self)
  have vx := hs ([vS j], []) (mem_stSAt_gad hj (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [matW_single, matW_nil, Matrix.one_apply_ne hne] at ax vx
  have hg := hs ([aS j, vS j], [0, vS j, aS j, aS j])
    (mem_stSAt_gad hj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  simp only [matW_cons, matW_nil, mul_one] at hg
  have hM := one_le_mul_entries hv (one_le_mul_entries ha ha)
  have gap : EntryLe (M (vS j) * (M (aS j) * M (aS j)) + cornerE (M 0 i f + 1) i f)
      (M (aS j) * M (vS j)) := by
    intro p q
    rw [Matrix.add_apply]
    by_cases h : p = i ∧ q = f
    · obtain ⟨rfl, rfl⟩ := h
      rw [cornerE_same]
      have hxy := endpoints_add hne (diag_of_one_le H.slack p) (diag_of_one_le hM q)
      rw [← add_assoc]
      exact Nat.succ_le_of_lt (hxy.trans_lt hg)
    · simp only [cornerE, Matrix.of_apply, if_neg h, add_zero]
      exact (entryLe_one_le_mul H.slack p q).trans (H.gad j hj p q)
  have ai := diag_of_one_le ha i
  have af := diag_of_one_le ha f
  have vi := diag_of_one_le hv i
  have vf := diag_of_one_le hv f
  have hg' := double_lower_full ai af vi vf gap (D+1) i f
  rw [Matrix.add_apply, Matrix.smul_apply, cornerE_same, smul_eq_mul] at hg'
  have base := endpoints_add hne (one_le_loop vi (D+1)) (one_le_loop af (2^(D+1)))
  have h1 := nsmul_le_pow_entry hne ai af (show 1 ≤ M (aS j) i f from ax) (2^(D+1))
  have h2 := nsmul_le_pow_entry hne vi vf (show 1 ≤ M (vS j) i f from vx) (D+1)
  simp only [smul_eq_mul, mul_one] at h1 h2
  rw [matW_pump]
  refine le_trans ?_ hg'
  unfold pumpCost unitCost
  rw [mul_add, mul_one]
  have hp := Nat.one_le_two_pow (n := D+1)
  omega

/-- In the fence inequality, the other gadgets contribute at most one to the final loop. -/
theorem StRules.fence_last (H : StRules D M N) (B : Block M i f) (hne : i ≠ f)
    (hf : 1 ≤ M 2 f f) (j : ℕ) : matW M (fence D j) f f ≤ 1 := by
  obtain ⟨_, ofi, kf, _⟩ := B.power_rows hne hf
  have pf : ∀ n : ℕ, (M 0 ^ n) f f = 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, Matrix.one_apply_eq]
    | succ n ih => rw [pow_succ', ofi, ih]
  have hb := H.bound f f
  rw [kf, kf, pf] at hb
  have hp : matW M (pumps D) f f ≤ 1 :=
    (le_mul_of_one_le_right' hf).trans ((mul_le_mul_entry _ _ f f f).trans hb)
  rw [matW_fence, ofi, kf, ofi, ofi]
  exact (matW_flatMap_sublist (A := M) (D := D) (List.filter_sublist (p := fun h => decide (h ≠ j)) (l := List.range D))
    (fun _ hx => H.one_le_pump (List.mem_range.mp hx)) f f).trans hp

/-- Positive gadget count forces at least three units at the selected entry. -/
theorem nat_fence_lower (hp : 0 < D) (H : StRules D M N) (B : Block M i f) (hne : i ≠ f)
    (h : Compatible M i f (stSAt D N)) : 3 ≤ M 0 i f := by
  obtain ⟨hi,hf,_,hs⟩ := h
  have h8 := hs (0 :: fence D 0, fence D 0 ++ [vS 0, vS 0]) (mem_stSAt_gad hp
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hv := hs ([vS 0], []) (mem_stSAt_gad hp (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only [matW_single, matW_nil, Matrix.one_apply_ne hne] at hv
  have hw := nsmul_le_pow_entry hne (hi (vS 0)) (hf (vS 0)) (show 1 ≤ M (vS 0) i f from hv) 2
  simp only [pow_two, smul_eq_mul, mul_one] at hw
  simp only [matW_cons,matW_append,matW_nil,mul_one] at h8
  rw [(B.power_rows hne (hf 2)).1] at h8
  have hvv : 1 ≤ (M (vS 0) * M (vS 0)) f f :=
    diag_of_one_le (one_le_mul_entries (H.vv 0 hp) (H.vv 0 hp)) _
  have ha := endpoints_add hne (word_loop hi (fence D 0)) hvv
  have hb := Nat.mul_le_mul_left (M 0 i f) (H.fence_last B hne (hf 2) 0)
  rw [mul_one] at hb
  omega

/-- The cost and the fence condition for any one-step natural orientation. -/
theorem weight_lower (hd : d ≤ D + 2) (h : Compatible M i f (stSAt D N)) :
    0 < M 0 i f ∧ (0 < D → 3 ≤ M 0 i f) ∧ D * pumpCost D (M 0 i f) < N * M 0 i f := by
  obtain ⟨hne, hp, B, h4⟩ := strict_block hd h
  have H := stRules_of_weak h.weak
  refine ⟨hp, fun hD => nat_fence_lower hD H B hne h, ?_⟩
  have hh := H.product_floor hne (fun j hj => nat_pump_floor H hne h.strict hj)
  simpa only [smul_eq_mul] using hh.trans_lt (H.product_ceiling B hne (h.final 2) h4)

end Natural

end ObservationBoundary.Meta.MatrixTermination.Levels
