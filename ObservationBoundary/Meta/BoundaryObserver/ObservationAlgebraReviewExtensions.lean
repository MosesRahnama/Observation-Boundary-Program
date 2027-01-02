import ObservationBoundary.Meta.OperationalInexpressibility.ConfusabilityGraph
import ObservationBoundary.Meta.BoundaryObserver.StochasticGraph
import ObservationBoundary.Meta.BoundaryObserver.DiscriminationGarbling
import ObservationBoundary.Meta.BoundaryObserver.RecordPrediction
import ObservationBoundary.Meta.BoundaryObserver.DiscriminationLimits
import ObservationBoundary.Meta.BoundaryObserver.TupleInvariants
import ObservationBoundary.Meta.BoundaryGeneral.FiniteChannelCapacity
import ObservationBoundary.Meta.BoundaryObserver.TerminalGapCostExtensions

set_option autoImplicit false

noncomputable section
open scoped BigOperators Classical

namespace ObservationBoundary.Meta.BoundaryObserver.DiscriminationLimits

/-- For an equiprobable signed binary target, the least squared prediction risk
is one minus half the triangular discrimination of the two conditional rows. -/
theorem fair_signed_risk_discrimination {Y : Type} [Fintype Y] (P Q : Y → ℝ)
    (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y)
    (hP : ∑ y, P y = 1) (hQ : ∑ y, Q y = 1) :
    (∑ y, RecordPrediction.loss (P y / 2) (Q y / 2)
        (RecordPrediction.mean (P y / 2) (Q y / 2))) =
        1 - BoundarySingularity.discrimination P Q / 2 ∧
    ∀ f : Y → ℝ, 1 - BoundarySingularity.discrimination P Q / 2 ≤
        ∑ y, RecordPrediction.loss (P y / 2) (Q y / 2) (f y) := by
  let a : Y → ℝ := fun y => P y / 2
  let b : Y → ℝ := fun y => Q y / 2
  have ha : ∀ y, 0 ≤ a y := fun y => div_nonneg (hp y) (by norm_num)
  have hb : ∀ y, 0 ≤ b y := fun y => div_nonneg (hq y) (by norm_num)
  have hm := RecordPrediction.minimum_risk a b ha hb
  have hsum : 2 * (∑ y, 4 * a y * b y / (a y + b y)) =
      ∑ y, 4 * (P y * Q y) / (P y + Q y) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    dsimp [a, b]
    rw [← add_div]
    by_cases h : P y + Q y = 0
    · simp [h]
    · have hd : (P y + Q y) / 2 ≠ 0 := div_ne_zero h (by norm_num)
      field_simp [h, hd]
      ring
  have he := discrimination_eq_two_sub_overlap P Q hp hq hP hQ
  have hv : (∑ y, 4 * a y * b y / (a y + b y)) =
      1 - BoundarySingularity.discrimination P Q / 2 := by linarith
  exact ⟨hm.1.trans hv, fun f => hv.ge.trans (hm.2 f)⟩

end ObservationBoundary.Meta.BoundaryObserver.DiscriminationLimits

namespace ObservationBoundary.Meta.BoundaryObserver.TupleInvariants

/-- With infinitely many coordinates, matching records and equality patterns
need not extend to a common permutation, even with a single record. -/
theorem infinite_tuple_shift_control :
    (∀ i : ℕ, (fun _ : ℕ => ()) i = (fun _ : ℕ => ()) (Nat.succ i)) ∧
    (∀ i j : ℕ, i = j ↔ Nat.succ i = Nat.succ j) ∧
    ¬ ∃ σ : Equiv.Perm ℕ, ∀ i, σ i = Nat.succ i := by
  refine ⟨fun _ => rfl, fun _ _ => ⟨congrArg Nat.succ, fun h => Nat.succ.inj h⟩, ?_⟩
  rintro ⟨σ, hs⟩
  obtain ⟨i, hi⟩ := σ.surjective 0
  exact Nat.succ_ne_zero i ((hs i).symm.trans hi)

end ObservationBoundary.Meta.BoundaryObserver.TupleInvariants

namespace ObservationBoundary.Meta.BoundaryGeneral.FiniteChannelCapacity

/-- Every eligible gain on the left has an eligible upper bound on the right. -/
theorem capacityAt_le_of_eligible_domination {I J : Type} [Fintype I] [Fintype J]
    (M : ChannelMenu I) (N : ChannelMenu J) (a b : ℕ)
    (h : ∀ i ∈ eligible M a, ∃ j ∈ eligible N b, M.gainBits i ≤ N.gainBits j) :
    capacityAt M a ≤ capacityAt N b := by
  obtain ⟨j, hj, hgain⟩ := h (bestChannel M a) (bestChannel_mem M a)
  exact hgain.trans (bestChannel_max N b j hj)

/-- Comparison across different menus requires a common envelope. -/
theorem omegaAt_le_of_eligible_domination {I J : Type} [Fintype I] [Fintype J]
    (M : ChannelMenu I) (N : ChannelMenu J) (a b : ℕ)
    (henv : M.envelopeBits = N.envelopeBits)
    (h : ∀ i ∈ eligible M a, ∃ j ∈ eligible N b, M.gainBits i ≤ N.gainBits j) :
    omegaAt N b ≤ omegaAt M a := by
  unfold omegaAt
  rw [henv]
  linarith [capacityAt_le_of_eligible_domination M N a b h]

end ObservationBoundary.Meta.BoundaryGeneral.FiniteChannelCapacity

namespace ObservationBoundary.Meta.BoundaryObserver.TerminalGapCostExtensions

open ObservationBoundary.Meta.BoundaryObserver.TerminalGapCost

/-- A uniform floor can be reserved when counting paid decreases. -/
theorem paidDrop_card_bound_of_floor (d : ℕ → ℝ) (r : ℝ)
    (hr : ∀ n, r ≤ d n) (hd : Antitone d) (c : ℝ) (A : Finset ℕ)
    (paid : ∀ n ∈ A, c ≤ deficitDrop d n) :
    c * (A.card : ℝ) ≤ d 0 - r := by
  apply paidDrop_card_bound (fun n => d n - r) (fun n => sub_nonneg.mpr (hr n))
    (fun _ _ h => sub_le_sub_right (hd h) r) c A
  intro n hn
  calc
    c ≤ deficitDrop d n := paid n hn
    _ = deficitDrop (fun k => d k - r) n := by
      unfold deficitDrop
      ring

end ObservationBoundary.Meta.BoundaryObserver.TerminalGapCostExtensions

namespace ObservationBoundary.Meta.BoundaryObserver.DiscriminationGarbling

open ObservationBoundary.Meta.BoundaryObserver.BoundarySingularity

/-- Any reverse channel recovering both rows makes discrimination loss zero. -/
theorem discrimination_garbling_eq_of_recovery {Y Z : Type} [Fintype Y] [Fintype Z]
    (K : Y → Z → ℝ) (L : Z → Y → ℝ) (P Q : Y → ℝ)
    (hp : ∀ y, 0 ≤ P y) (hq : ∀ y, 0 ≤ Q y)
    (hk : ∀ y z, 0 ≤ K y z) (hkt : ∀ y, ∑ z, K y z = 1)
    (hl : ∀ z y, 0 ≤ L z y) (hlt : ∀ z, ∑ y, L z y = 1)
    (hrp : garble L (garble K P) = P) (hrq : garble L (garble K Q) = Q) :
    discrimination (garble K P) (garble K Q) = discrimination P Q := by
  have hp' (z : Z) : 0 ≤ garble K P z :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hp y) (hk y z)
  have hq' (z : Z) : 0 ≤ garble K Q z :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hq y) (hk y z)
  apply le_antisymm (discrimination_garbling_le K P Q hp hq hk hkt)
  have h := discrimination_garbling_le L (garble K P) (garble K Q) hp' hq' hl hlt
  simpa only [hrp, hrq] using h

end ObservationBoundary.Meta.BoundaryObserver.DiscriminationGarbling

namespace ObservationBoundary.Meta.BoundaryObserver.TupleInvariants
open ObservationBoundary.Meta.OperationalInexpressibility.LicenseStabilizer

/-- For arbitrary index types, the unused parts of each record fiber are the exact
additional obstruction to extending the prescribed matching to a common permutation. -/
theorem tuple_orbit_iff_unused_fibers {X Q I : Type*} (q : X → Q) (a b : I → X) :
    (∃ σ ∈ licenseStabilizer q, ∀ i, σ (a i) = b i) ↔
      (∀ i, q (a i) = q (b i)) ∧
      (∀ i j, a i = a j ↔ b i = b j) ∧
      ∀ y : Q, Nonempty
        ({u : {x : X // x ∉ Set.range a} // q u.1 = y} ≃
         {v : {x : X // x ∉ Set.range b} // q v.1 = y}) := by
  classical
  constructor
  · rintro ⟨σ, hσ, hm⟩
    have hmem (x : X) : x ∈ Set.range a ↔ σ x ∈ Set.range b := by
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, (hm i).symm⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, σ.injective ((hm i).trans hi)⟩
    refine ⟨fun i => (hσ (a i)).symm.trans (congrArg q (hm i)), ?_, ?_⟩
    · intro i j
      rw [← hm i, ← hm j]
      exact σ.injective.eq_iff.symm
    · intro y
      let e : {x : X // x ∉ Set.range a} ≃ {x : X // x ∉ Set.range b} :=
        σ.subtypeEquiv (fun x => not_congr (hmem x))
      refine ⟨e.subtypeEquiv (fun u => ?_)⟩
      change (q u.val = y ↔ q (σ u.val) = y)
      rw [hσ u.val]
  · rintro ⟨hq, heq, hc⟩
    let A := {x : X // x ∉ Set.range a}
    let B := {x : X // x ∉ Set.range b}
    let parts (y : Q) : {u : A // q u.1 = y} ≃ {v : B // q v.1 = y} :=
      Classical.choice (hc y)
    let e : A ≃ B := Equiv.ofFiberEquiv
      (f := fun u : A => q u.1) (g := fun v : B => q v.1) parts
    have ep (u : A) : q (e u).1 = q u.1 :=
      Equiv.ofFiberEquiv_map (f := fun v : A => q v.1) (g := fun v : B => q v.1) parts u
    let F (x : X) : X := if h : x ∈ Set.range a then b (Classical.choose h)
      else (e ⟨x, h⟩).1
    have fa (i : I) : F (a i) = b i := by
      have hi : a i ∈ Set.range a := ⟨i, rfl⟩
      simpa only [F, dif_pos hi] using (heq (Classical.choose hi) i).mp (Classical.choose_spec hi)
    have fc (x : X) (hx : x ∉ Set.range a) : F x = (e ⟨x, hx⟩).1 := dif_neg hx
    have inj : Function.Injective F := by
      intro x y h
      by_cases hx : x ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hx
        by_cases hy : y ∈ Set.range a
        · obtain ⟨j, rfl⟩ := hy
          exact (heq i j).mpr ((fa i).symm.trans (h.trans (fa j)))
        · exact False.elim ((e ⟨y, hy⟩).2 ⟨i, (fa i).symm.trans (h.trans (fc y hy))⟩)
      · by_cases hy : y ∈ Set.range a
        · obtain ⟨j, rfl⟩ := hy
          exact False.elim ((e ⟨x, hx⟩).2 ⟨j, (fa j).symm.trans (h.symm.trans (fc x hx))⟩)
        · have huv : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
            Subtype.ext ((fc x hx).symm.trans (h.trans (fc y hy)))
          exact congrArg Subtype.val (e.injective huv)
    have sur : Function.Surjective F := by
      intro y
      by_cases hy : y ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hy
        exact ⟨a i, fa i⟩
      · let u : A := e.symm ⟨y, hy⟩
        refine ⟨u.val, (fc u.val u.property).trans ?_⟩
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    refine ⟨Equiv.ofBijective F ⟨inj, sur⟩, ?_, fa⟩
    intro x
    change q (F x) = q x
    by_cases hx : x ∈ Set.range a
    · obtain ⟨i, rfl⟩ := hx
      exact (congrArg q (fa i)).trans (hq i).symm
    · exact (congrArg q (fc x hx)).trans (ep ⟨x, hx⟩)

end ObservationBoundary.Meta.BoundaryObserver.TupleInvariants

namespace ObservationBoundary.Meta.BoundaryObserver.TerminalGapCostExtensions
open ObservationBoundary.Meta.BoundaryObserver.TerminalGapCost

/-- A convergent deficit sequence has an exact total drop, including a positive residual. -/
theorem deficitDrop_tsum_eq_of_tendsto (d : ℕ → ℝ) (r : ℝ)
    (h0 : ∀ n, 0 ≤ d n) (hd : Antitone d)
    (hr : Filter.Tendsto d Filter.atTop (nhds r)) :
    ∑' n, deficitDrop d n = d 0 - r := by
  have hs := (deficitDrop_summable d h0 hd).hasSum.tendsto_sum_nat
  have ht : Filter.Tendsto (fun N => ∑ n ∈ Finset.range N, deficitDrop d n)
      Filter.atTop (nhds (d 0 - r)) := by
    simp only [deficitDrop_sum_range]
    exact tendsto_const_nhds.sub hr
  exact tendsto_nhds_unique hs ht

end ObservationBoundary.Meta.BoundaryObserver.TerminalGapCostExtensions

namespace ObservationBoundary.Meta.BoundaryObserver.StochasticGraph

/-- Occupancies over one output word for two independent uses of the cycle channel. -/
def cycleSquarePacking (s : Fin 5 → Fin 5 → ℕ) : Prop :=
  ∀ i j, s i j + s i (j + 1) + s (i + 1) j + s (i + 1) (j + 1) ≤ 1

def cycleRowSize (s : Fin 5 → Fin 5 → ℕ) (i : Fin 5) : ℕ :=
  s i 0 + s i 1 + s i 2 + s i 3 + s i 4

def cycleSquareSize (s : Fin 5 → Fin 5 → ℕ) : ℕ :=
  cycleRowSize s 0 + cycleRowSize s 1 + cycleRowSize s 2 +
  cycleRowSize s 3 + cycleRowSize s 4

/-- Each occupied input word is counted in two adjacent row pairs. -/
theorem cycleSquare_maximum :
    IsGreatest {n : ℕ | ∃ s, cycleSquarePacking s ∧ cycleSquareSize s = n} 5 := by
  constructor
  · let s (i j : Fin 5) : ℕ := if j = 2 * i then 1 else 0
    refine ⟨s, ?_, ?_⟩
    · change ∀ i j : Fin 5, s i j + s i (j + 1) + s (i + 1) j + s (i + 1) (j + 1) ≤ 1
      dsimp [s]
      decide
    · change cycleSquareSize (fun i j : Fin 5 => if j = 2 * i then 1 else 0) = 5
      decide
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := hn
    have rowPair (i : Fin 5) : cycleRowSize s i + cycleRowSize s (i + 1) ≤ 2 := by
      have h0 := hs i 0
      have h1 := hs i 1
      have h2 := hs i 2
      have h3 := hs i 3
      have h4 := hs i 4
      change s i 0 + s i 1 + s (i + 1) 0 + s (i + 1) 1 ≤ 1 at h0
      change s i 1 + s i 2 + s (i + 1) 1 + s (i + 1) 2 ≤ 1 at h1
      change s i 2 + s i 3 + s (i + 1) 2 + s (i + 1) 3 ≤ 1 at h2
      change s i 3 + s i 4 + s (i + 1) 3 + s (i + 1) 4 ≤ 1 at h3
      change s i 4 + s i 0 + s (i + 1) 4 + s (i + 1) 0 ≤ 1 at h4
      have ht := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3) h4
      clear h0 h1 h2 h3 h4
      unfold cycleRowSize
      omega
    have r0 : cycleRowSize s 0 + cycleRowSize s 1 ≤ 2 := rowPair 0
    have r1 : cycleRowSize s 1 + cycleRowSize s 2 ≤ 2 := rowPair 1
    have r2 : cycleRowSize s 2 + cycleRowSize s 3 ≤ 2 := rowPair 2
    have r3 : cycleRowSize s 3 + cycleRowSize s 4 ≤ 2 := rowPair 3
    have r4 : cycleRowSize s 4 + cycleRowSize s 0 ≤ 2 := rowPair 4
    have ht := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add r0 r1) r2) r3) r4
    clear r0 r1 r2 r3 r4
    unfold cycleSquareSize
    omega

end ObservationBoundary.Meta.BoundaryObserver.StochasticGraph

namespace ObservationBoundary.Meta.OperationalInexpressibility.Confusability
open ObservationBoundary.Meta.OperationalInexpressibility.LicenseCriterion
universe u v w

/-- The natural optimum counts target values on a fiber and also covers the empty input. -/
theorem isLeast_fin_resolving_iff {X : Type u} {Q : Type v} {V : Type w}
    (q : X → Q) (P : X → V) (m : ℕ) :
    IsLeast {n : ℕ | ∃ s : X → Fin n, Licensed (augmentObserver q s) P} m ↔
      (∀ o, Finite (FiberTargetValues q P o) ∧ Nat.card (FiberTargetValues q P o) ≤ m) ∧
        (m = 0 ∨ ∃ o, Nat.card (FiberTargetValues q P o) = m) := by
  classical
  constructor
  · rintro ⟨hm, hleast⟩
    have cap := (exists_fin_resolving_channel_iff_fiber_capacity q P m).mp hm
    refine ⟨cap, ?_⟩
    by_cases hz : m = 0
    · exact Or.inl hz
    · right
      by_contra h
      have smaller (o : Q) :
          Finite (FiberTargetValues q P o) ∧ Nat.card (FiberTargetValues q P o) ≤ m - 1 := by
        have hle := (cap o).2
        have hne : Nat.card (FiberTargetValues q P o) ≠ m := fun e => h ⟨o, e⟩
        exact ⟨(cap o).1, by omega⟩
      have bad : m ≤ m - 1 :=
        hleast ((exists_fin_resolving_channel_iff_fiber_capacity q P (m - 1)).mpr smaller)
      omega
  · rintro ⟨cap, hm⟩
    refine ⟨(exists_fin_resolving_channel_iff_fiber_capacity q P m).mpr cap, ?_⟩
    intro n hn
    rcases hm with hz | ⟨o, ho⟩
    · simpa only [hz] using (Nat.zero_le n)
    · have hle := ((exists_fin_resolving_channel_iff_fiber_capacity q P n).mp hn o).2
      omega



end ObservationBoundary.Meta.OperationalInexpressibility.Confusability
