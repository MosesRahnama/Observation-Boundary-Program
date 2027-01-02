/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.Problem28Observer
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

/-!
# A halting reduction in every neighborhood of one observation

The output can contain finitely many real coordinates.
At each requested precision, each coordinate needs a finite computable reading.
The program must return a record at every promised input. The choice of
program need not be uniform in the precision.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

open Filter

/-- Each finite set of readings is constant on the image of one halting reduction. -/
theorem joint_readings {ι : Type} (s : Finset ι) (q : ι → ℕ → ℕ) (t : ι → Finset ℕ)
    (hq : ∀ i, Computable (q i)) (ht : ∀ i n, q i n ∈ t i) :
    ∃ g : ℕ → ℕ, Computable g ∧ (∀ n, Halts (g n) ↔ Halts n) ∧
      ∀ i ∈ s, ∀ n m, q i (g n) = q i (g m) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, Computable.id, fun _ => Iff.rfl, fun i hi => (Finset.notMem_empty i hi).elim⟩
  | @insert i s _ ih =>
    obtain ⟨g,hg,he,hs⟩ := ih
    obtain ⟨y,h,hh,hy⟩ := hard_color (t i) (fun n => q i (g n))
      ((hq i).comp hg) (fun n => ht i (g n))
    refine ⟨fun n => g (h n),hg.comp hh,fun n => (he _).trans (hy n).2,?_⟩
    intro j hj n m
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hy n).1.trans (hy m).1.symm
    · exact hs j hj _ _

/-- Each reading has finite range. Its real decoding may be arbitrary. -/
def FinitePrecision {ι : Type} (p : Rules → ι → ℝ) (ok : Rules → Prop) : Prop :=
  ∀ i, ∀ ε : ℝ, 0 < ε → ∃ (b : ℕ) (q : Rules →. ℕ) (a : ℕ → ℝ),
    Partrec q ∧ ∀ r, ok r → ∃ j, j ∈ q r ∧ j ≤ b ∧ |p r i - a j| < ε

theorem reading_on {ι : Type} {p : Rules → ι → ℝ} {ok : Rules → Prop}
    (hp : FinitePrecision p ok) (u : ℕ → Rules) (hu : Computable u)
    (hok : ∀ n, ok (u n)) (i : ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ (b : ℕ) (g : ℕ → ℕ) (a : ℕ → ℝ), Computable g ∧
      ∀ n, g n ≤ b ∧ |p (u n) i - a (g n)| < ε := by
  obtain ⟨b,q,a,hq,h⟩ := hp i ε hε
  choose g hg he using fun n => h (u n) (hok n)
  refine ⟨b,g,a,?_,he⟩
  change Partrec (fun n => Part.some (g n))
  exact (hq.comp hu).of_eq fun n => Part.eq_some_iff.mpr (hg n)

theorem narrow_image {ι : Type} [Fintype ι] (p : Rules → ι → ℝ) {ok : Rules → Prop}
    (hp : FinitePrecision p ok) (u : ℕ → Rules) (hu : Computable u) (hok : ∀ n, ok (u n))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℕ → ℕ, Computable g ∧ (∀ n, Halts (g n) ↔ Halts n) ∧
      ∀ n m, dist (p (u (g n))) (p (u (g m))) < ε := by
  choose b q a hq hq' using fun i => reading_on hp u hu hok i (ε / 2) (half_pos hε)
  obtain ⟨g,hg,he,hs⟩ := joint_readings Finset.univ q
    (fun i => Finset.range (b i + 1)) hq
    (fun i n => Finset.mem_range.mpr (Nat.lt_succ_of_le (hq' i n).1))
  refine ⟨g,hg,he,fun n m => (dist_pi_lt_iff hε).mpr (fun i => ?_)⟩
  rw [Real.dist_eq]
  have hx := (hq' i (g n)).2
  have hy := (hq' i (g m)).2
  have eq : q i (g n) = q i (g m) := hs i (Finset.mem_univ i) n m
  rw [eq] at hx
  rw [abs_lt] at hx hy ⊢
  constructor <;> linarith

/-- A single center works for all radii. All centers belong to the given compact set. -/
theorem compact_image {ι : Type} [Fintype ι] (p : Rules → ι → ℝ) {ok : Rules → Prop}
    (hp : FinitePrecision p ok) (u : ℕ → Rules) (hu : Computable u) (hok : ∀ n, ok (u n))
    {K : Set (ι → ℝ)} (hk : IsCompact K)
    (hmem : ∀ n, p (u n) ∈ K) :
    ∃ z ∈ K, ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℕ, Computable g ∧
      (∀ n, Halts (g n) ↔ Halts n) ∧ ∀ n, dist (p (u (g n))) z < ε := by
  choose g hg he hd using fun k : ℕ =>
    narrow_image p hp u hu hok (1/((k : ℝ)+1)) (by positivity)
  let x : ℕ → ι → ℝ := fun k => p (u (g k 0))
  obtain ⟨z,hz,φ,hφ,ht⟩ := hk.tendsto_subseq (x := x) (fun k => hmem _)
  refine ⟨z,hz,fun ε hε => ?_⟩
  have he2 := half_pos hε
  obtain ⟨B,hB⟩ := exists_nat_gt (1/(ε/2))
  obtain ⟨k,hdist,hk'⟩ := ((Metric.tendsto_nhds.mp ht (ε/2) he2).and
    (eventually_ge_atTop B)).exists
  have small : 1 / ((φ k : ℝ) + 1) < ε/2 := by
    have hb : (B : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast le_trans hk' (hφ.id_le k)
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (φ k : ℝ) + 1)]
    have h₁ := (div_lt_iff₀ he2).mp hB
    nlinarith [mul_le_mul_of_nonneg_right hb he2.le]
  refine ⟨g (φ k),hg _,he _,fun n => ?_⟩
  have h1 := lt_trans (hd (φ k) n 0) small
  have h2 : dist (p (u (g (φ k) 0))) z < ε/2 := hdist
  exact lt_of_le_of_lt (dist_triangle _ (p (u (g (φ k) 0))) _) (by
    exact lt_of_lt_of_eq (add_lt_add h1 h2) (add_halves ε))

/-- The promise includes the original termination condition. -/
def Promised (A : List ℕ) (r : Rules) : Prop :=
  ProperPair r ∧ Over A r ∧ StrTerminates r

def AtRecord {Y : Type} (A : List ℕ) (q : Rules → Y) (y : Y) (F : List Rules)
    (r : Rules) : Prop := Promised A r ∧ r ∉ F ∧ q r = y

/-- The record precedes even the choice of real readings. The limit precedes
the exclusion list. The sequence of rule systems is computable in each case. -/
theorem rta28_limit :
    ∃ A : List ℕ, ∀ (Y : Type) [Primcodable Y] [Finite Y] (q : Rules → Y), Computable q →
      ∃ y, ∀ (ι : Type) [Fintype ι] (p : Rules → ι → ℝ), FinitePrecision p (Promised A) →
        ∀ K : Set (ι → ℝ), IsCompact K → (∀ r, Promised A r → p r ∈ K) →
          ∃ z ∈ K, ∀ ε : ℝ, 0 < ε → ∀ F : List Rules, ∃ v : ℕ → Rules, Computable v ∧
            ∀ n, AtRecord A q y F (v n) ∧ dist (p (v n)) z < ε ∧
              (ExpOriented (v n) ↔ Halts n) := by
  obtain ⟨A,hA⟩ := rta28_record
  refine ⟨A,?_⟩
  intro Y _ _ q hq
  obtain ⟨y,hy⟩ := hA Y q hq
  obtain ⟨u,hu,hr⟩ := hy []
  refine ⟨y,?_⟩
  intro ι _ p hp K hK hmem
  have hx (n : ℕ) : Promised A (u n) := ⟨(hr n).1,(hr n).2.1,(hr n).2.2.1⟩
  obtain ⟨z,hz,he⟩ := compact_image p hp u hu hx hK (fun n => hmem _ (hx n))
  refine ⟨z,hz,fun ε hε F => ?_⟩
  obtain ⟨g,hg,hh,hd⟩ := he ε hε
  have truth (n : ℕ) : ExpOriented (u (g n)) ↔ Halts n :=
    (hr _).2.2.2.2.2.trans (hh n)
  obtain ⟨k,hk,ha⟩ := avoid_finite F (fun n => u (g n)) (hu.comp hg) truth
  exact ⟨fun n => u (g (k n)),hu.comp (hg.comp hk),fun n =>
    ⟨⟨hx _,(ha n).1,(hr _).2.2.2.2.1⟩,hd _,(truth _).trans (ha n).2⟩⟩

/-- A probability law on a finite set of messages. -/
def IsLaw {ι : Type} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

theorem IsLaw.mem_box {ι : Type} [Fintype ι] {p : ι → ℝ} (h : IsLaw p) :
    p ∈ Set.Icc (0 : ι → ℝ) 1 := by
  refine ⟨h.1,fun i => ?_⟩
  change p i ≤ 1
  rw [← h.2]
  exact Finset.single_le_sum (f := p) (fun j _ => h.1 j) (Finset.mem_univ i)

/-- One record works simultaneously for all finite reports. -/
def CloseLaws {Y : Type} (A : List ℕ) (q : Rules → Y) (y : Y) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : Rules → ι → ℝ), FinitePrecision p (Promised A) →
    (∀ r, Promised A r → IsLaw (p r)) → ∀ ε : ℝ, 0 < ε → ∀ F : List Rules,
      ∃ u v, AtRecord A q y F u ∧ AtRecord A q y F v ∧ ExpOriented u ∧
        ¬ ExpOriented v ∧ ∀ i, |p u i - p v i| < ε

theorem rta28_close :
    ∃ A : List ℕ, ∀ (Y : Type) [Primcodable Y] [Finite Y] (q : Rules → Y), Computable q →
      ∃ y, CloseLaws A q y := by
  obtain ⟨A,hA⟩ := rta28_limit
  refine ⟨A,?_⟩
  intro Y _ _ q hq
  obtain ⟨y,hy⟩ := hA Y q hq
  refine ⟨y,?_⟩
  intro ι _ p hp hl ε hε F
  obtain ⟨z,_,hz⟩ := hy ι p hp (Set.Icc 0 1) isCompact_Icc
    (fun r hr => (hl r hr).mem_box)
  obtain ⟨v,_,hv⟩ := hz (ε/2) (half_pos hε) F
  obtain ⟨i,j,hi,hj⟩ := halts_both
  refine ⟨v i,v j,(hv i).1,(hv j).1,((hv i).2.2).mpr hi,
    fun h => hj (((hv j).2.2).mp h),fun b => ?_⟩
  rw [← Real.dist_eq]
  refine (dist_pi_lt_iff (f := p (v i)) (g := p (v j)) hε).mp ?_ b
  have h1 := (hv i).2.1
  have h2 := (hv j).2.1
  rw [dist_comm] at h2
  exact lt_of_le_of_lt (dist_triangle _ z _) (lt_of_lt_of_eq (add_lt_add h1 h2) (add_halves ε))

end ObservationBoundary.Meta.MatrixTermination.Problem28
