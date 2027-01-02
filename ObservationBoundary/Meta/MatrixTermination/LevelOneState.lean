/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelRelations
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Rat

set_option autoImplicit false

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix Filter Topology
open scoped NNReal

open Module in
/-- A rational linear map preserves positivity on a prescribed finite list.
The values on a basis vary in a product of copies of the real line. -/
theorem positiveOnList (xs : List ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ x ∈ xs, 0 < x → 0 < f x := by
  classical
  let ι := ↥(Basis.ofVectorSpaceIndex ℚ ℝ)
  let b : Basis ι ℚ ℝ := Basis.ofVectorSpace ℚ ℝ
  have hb : (b.constr ℚ) (fun i => b i) = LinearMap.id := by
    apply b.ext
    intro i
    rw [b.constr_basis, LinearMap.id_apply]
  have hc (x : ℝ) : Continuous (fun v : ι → ℝ => (b.constr ℚ v) x) := by
    simp only [Basis.constr_apply, Finsupp.sum]
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).const_smul _
  let U (xs : List ℝ) := {v : ι → ℝ | ∀ x ∈ xs, 0 < x → 0 < (b.constr ℚ v) x}
  have ho : IsOpen (U xs) := by
    induction xs with
    | nil => simp [U]
    | cons x xs ih =>
      by_cases hx : 0 < x
      · have he : U (x :: xs) = {v : ι → ℝ | 0 < (b.constr ℚ v) x} ∩ U xs := by
          ext v
          simp [U, hx]
        rw [he]
        exact (isOpen_lt continuous_const (hc x)).inter ih
      · have he : U (x :: xs) = U xs := by
          ext v
          simp [U, hx]
        rw [he]
        exact ih
  have hbU : (fun i => b i) ∈ U xs := by
    intro x _ hx
    rwa [hb, LinearMap.id_apply]
  have hd : DenseRange (fun v : ι → ℚ => fun i => (v i : ℝ)) :=
    DenseRange.piMap (X := fun _ : ι => ℚ) (Y := fun _ => ℝ)
      (f := fun _ => Rat.cast) (fun _ => Rat.denseRange_cast)
  obtain ⟨_, hv, v, rfl⟩ := mem_closure_iff.mp (hd (fun i => b i)) (U xs) ho hbU
  let f : ℝ →ₗ[ℚ] ℚ := b.constr ℚ v
  have he : (Algebra.linearMap ℚ ℝ).comp f = b.constr ℚ (fun i => (v i : ℝ)) := by
    apply b.ext
    intro i
    simp [f]
  refine ⟨f, fun x hx hp => ?_⟩
  have h := hv x hx hp
  rw [← he, LinearMap.comp_apply] at h
  simpa using h

/-- The same map, rescaled, takes natural values on the nonnegative inputs of the list. -/
theorem integralOnList (xs : List ℝ) :
    ∃ f : ℝ →ₗ[ℚ] ℚ, (∀ x ∈ xs, 0 < x → 0 < f x) ∧
      ∀ x ∈ xs, 0 ≤ x → ∃ n : ℕ, f x = n := by
  classical
  obtain ⟨g, hg⟩ := positiveOnList xs
  let D := ∏ x ∈ xs.toFinset, (g x).den
  have hD : 0 < D := Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨(D : ℚ) • g, ?_, ?_⟩
  · intro x hx hp
    exact mul_pos (Nat.cast_pos.mpr hD) (hg x hx hp)
  intro x hx hp
  have hgx : 0 ≤ g x := by
    rcases hp.eq_or_lt with eq | lt
    · rw [← eq, map_zero]
    exact (hg x hx lt).le
  obtain ⟨k, hk⟩ : (g x).den ∣ D :=
    Finset.dvd_prod_of_mem (fun t => (g t).den) (List.mem_toFinset.mpr hx)
  refine ⟨k * (g x).num.toNat, ?_⟩
  change (D : ℚ) * g x = _
  rw [hk, Nat.cast_mul, Nat.cast_mul, mul_comm _ (k : ℚ), mul_assoc, Rat.den_mul_eq_num]
  have he : (((g x).num.toNat : ℕ) : ℤ) = (g x).num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hgx)
  rw [← he, Int.cast_natCast, Int.toNat_natCast]

/-- A finite list of words has the same order, including ties, under powers of two.
The letters outside the list impose no conditions on the exponents. -/
theorem oneStatePowers (A : ℕ → Matrix (Fin 1) (Fin 1) ℝ≥0)
    (ha : ∀ x, 1 ≤ A x 0 0) (ws : List (List ℕ)) :
    ∃ k : ℕ → ℕ, ∀ u ∈ ws, ∀ v ∈ ws,
      (matW A u 0 0 < matW A v 0 0 ↔
        matW (fun x => (Matrix.of fun _ _ => 2 ^ k x : Matrix (Fin 1) (Fin 1) ℕ)) u 0 0 <
        matW (fun x => (Matrix.of fun _ _ => 2 ^ k x : Matrix (Fin 1) (Fin 1) ℕ)) v 0 0) := by
  classical
  let l (x : ℕ) : ℝ := Real.log (A x 0 0 : ℝ)
  let L (w : List ℕ) : ℝ := Real.log (matW A w 0 0 : ℝ)
  let gaps := ws.flatMap fun u => ws.map fun v => L v - L u
  let xs := ws.flatten.map l ++ gaps
  obtain ⟨f, hf, he⟩ := integralOnList xs
  let k (x : ℕ) := ⌊f (l x)⌋₊
  have hk (x : ℕ) (hx : x ∈ ws.flatten) : f (l x) = k x := by
    obtain ⟨n, hn⟩ := he (l x) (List.mem_append_left _ (List.mem_map_of_mem hx))
      (Real.log_nonneg (by exact_mod_cast ha x))
    simp only [k, hn, Nat.floor_natCast]
  let B (x : ℕ) : Matrix (Fin 1) (Fin 1) ℕ := Matrix.of fun _ _ => 2 ^ k x
  have pos (w : List ℕ) : 0 < (matW A w 0 0 : ℝ) :=
    NNReal.coe_pos.mpr (zero_lt_one.trans_le (word_loop ha w))
  have hw (w : List ℕ) (hs : w ⊆ ws.flatten) :
      ∃ n : ℕ, f (L w) = n ∧ matW B w 0 0 = 2 ^ n := by
    induction w with
    | nil => exact ⟨0, by simp [L, matW_nil], by simp [matW_nil]⟩
    | cons x w ih =>
      obtain ⟨n, hn, hn'⟩ := ih (fun _ hm => hs (List.mem_cons_of_mem _ hm))
      have hl : L (x :: w) = l x + L w := by
        have hx : 0 < (A x 0 0 : ℝ) := NNReal.coe_pos.mpr (zero_lt_one.trans_le (ha x))
        dsimp only [L, l]
        rw [matW_cons, Matrix.mul_apply, Fin.sum_univ_one, NNReal.coe_mul,
          Real.log_mul hx.ne' (pos w).ne']
      refine ⟨k x + n, ?_, ?_⟩
      · rw [hl, map_add, hk x (hs List.mem_cons_self), hn, Nat.cast_add]
      · rw [matW_cons, Matrix.mul_apply, Fin.sum_univ_one, hn', pow_add]
        rfl
  have mono (u v : List ℕ) (hu : u ∈ ws) (hv : v ∈ ws)
      (h : matW A u 0 0 < matW A v 0 0) : f (L u) < f (L v) := by
    have hp : 0 < L v - L u := sub_pos.mpr (Real.log_lt_log (pos u) (NNReal.coe_lt_coe.mpr h))
    have hm : L v - L u ∈ gaps :=
      List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩
    have hpos := hf _ (List.mem_append_right _ hm) hp
    rw [map_sub] at hpos
    exact sub_pos.mp hpos
  refine ⟨k, fun u hu v hv => ?_⟩
  obtain ⟨m, hm, hm'⟩ := hw u (fun a h => List.mem_flatten.mpr ⟨u, hu, h⟩)
  obtain ⟨n, hn, hn'⟩ := hw v (fun a h => List.mem_flatten.mpr ⟨v, hv, h⟩)
  change _ ↔ matW B u 0 0 < matW B v 0 0
  rw [hm', hn']
  constructor
  · intro h
    have ht := mono u v hu hv h
    rw [hm, hn, Nat.cast_lt] at ht
    exact Nat.pow_lt_pow_right (by decide) ht
  intro h
  by_contra! h'
  have ht : f (L v) ≤ f (L u) := by
    rcases h'.eq_or_lt with eq | lt
    · simp only [L, eq, le_refl]
    exact (mono v u hv hu lt).le
  rw [hm, hn, Nat.cast_le] at ht
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ht).not_gt h

/-- A one-state step over nonnegative reals has a natural realization. -/
theorem Step.natural_one {X Y : List (List ℕ × List ℕ)} (h : Step ℝ≥0 1 X Y) :
    Step ℕ 1 X Y := by
  obtain ⟨hYX, A, i, j, hi, _, hw, hs⟩ := h
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  let ws := X.map Prod.fst ++ X.map Prod.snd
  obtain ⟨k, hk⟩ := oneStatePowers A hi ws
  let B (x : ℕ) : Matrix (Fin 1) (Fin 1) ℕ := Matrix.of fun _ _ => 2 ^ k x
  have hB : ∀ x, 1 ≤ B x 0 0 := fun x => Nat.one_le_pow _ _ (by decide)
  have h1 : ∀ r ∈ X, r.1 ∈ ws := fun _ hr => List.mem_append_left _ (List.mem_map_of_mem hr)
  have h2 : ∀ r ∈ X, r.2 ∈ ws := fun _ hr => List.mem_append_right _ (List.mem_map_of_mem hr)
  refine ⟨hYX, B, 0, 0, hB, hB, fun r hr p q => ?_, fun r hr hy => ?_⟩
  · obtain rfl : p = 0 := Subsingleton.elim _ _
    obtain rfl : q = 0 := Subsingleton.elim _ _
    exact le_of_not_gt fun hlt => (hw r hr 0 0).not_gt ((hk _ (h1 r hr) _ (h2 r hr)).mpr hlt)
  · exact (hk _ (h2 r hr) _ (h1 r hr)).mp (hs r hr hy)

/-- At one state every domain and every positive step budget give the natural single-step class. -/
theorem oneStateDomains (W : Domain) {s : ℕ} (hs : 1 ≤ s) {X Y : List (List ℕ × List ℕ)} :
    W.Proves 1 s X Y ↔ Step ℕ 1 X Y := by
  constructor
  · intro h
    have hr : Steps ℝ≥0 1 s X Y := h.larger (W' := .real) (by cases W <;> decide)
    exact ((one_state_iff hs).mp hr).natural_one
  · intro h
    have hn : Domain.nat.Proves 1 s X Y := h.steps hs
    exact hn.larger (Nat.zero_le _)

/-- With unrestricted targets the second step can add a reverse rule.
No single step can remove a rule while retaining its reverse. -/
theorem looseOneInclusions {W W' : Domain} {s d' s' : ℕ} (hs : 1 ≤ s) (hd' : 1 ≤ d') (hs' : 1 ≤ s') :
    (∀ X Y, W.Loose 1 s X Y → W'.Loose d' s' X Y) ↔ s = 1 ∨ 2 ≤ s' := by
  have transfer (V : Domain) (e : ℕ) (he : 1 ≤ e) (t : ℕ) (X Y : List (List ℕ × List ℕ))
      (h : V.Loose 1 t X Y) (U : Domain) : U.Loose e t X Y :=
    h.extend fun _ _ hx =>
      ((oneStateDomains U le_rfl).mpr ((oneStateDomains V le_rfl).mp hx)).mono le_rfl he le_rfl
  constructor
  · intro h
    by_contra! hneg
    obtain rfl : s' = 1 := by omega
    have hn := LooseSteps.pad le_rfl (by omega : 2 ≤ s) (loose_opposite (R := ℕ)).1
    have hh := h _ _ (transfer .nat 1 le_rfl s _ _ hn W)
    cases W' <;> exact (loose_opposite (R := _)).2 d' hh
  · intro hb X Y h
    have ht : LooseSteps ℕ 1 s X Y := transfer W 1 le_rfl s X Y h .nat
    refine transfer .nat d' hd' s' X Y ?_ W'
    change LooseSteps ℕ 1 s' X Y
    rcases hb with h1 | h2
    · exact ht.pad le_rfl (by omega)
    by_cases hs2 : 2 ≤ s
    · exact (loose_one_state h2).mpr ((loose_one_state hs2).mp ht)
    exact ht.pad le_rfl (by omega)

end ObservationBoundary.Meta.MatrixTermination.Levels
