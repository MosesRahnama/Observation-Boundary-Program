/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelHierarchy

set_option autoImplicit false

/-!
# Relative soundness of finite chains of weighted automata

The rule sequence records the actual choice of rule at each position.
A context preserves any uniform drop at the distinguished entry. A finite
chain admits a tail using only rules of the target system.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

open Matrix

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R]
variable {d s : ℕ} {X Y : List (List ℕ × List ℕ)}

theorem context_gap {A : ℕ → Matrix (Fin d) (Fin d) R} {i f : Fin d}
    (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f)
    {u v : List ℕ} (hw : EntryLe (matW A v) (matW A u))
    {δ : R} (hδ : matW A v i f + δ ≤ matW A u i f) (x y : List ℕ) :
    matW A (x ++ (v ++ y)) i f + δ ≤ matW A (x ++ (u ++ y)) i f := by
  have h : EntryLe (matW A v + cornerE δ i f) (matW A u) := by
    intro p q
    rw [Matrix.add_apply]
    by_cases h' : p = i ∧ q = f
    · obtain ⟨rfl, rfl⟩ := h'
      rwa [cornerE_same]
    · simpa [cornerE, h'] using hw p q
  have h1 := EntryLe.mul (EntryLe.refl (matW A x)) (EntryLe.mul h (EntryLe.refl (matW A y)))
  rw [Matrix.add_mul, Matrix.mul_add] at h1
  have h2 : EntryLe (cornerE δ i f) (matW A x * (cornerE δ i f * matW A y)) :=
    (cornerE_le_left (word_loop hi x)).trans
      (EntryLe.mul (EntryLe.refl _) (cornerE_le_right (word_loop hf y)))
  have h3 := (entryLe_add (EntryLe.refl (matW A x * (matW A v * matW A y))) h2).trans h1
  simpa only [matW_append, Matrix.add_apply, cornerE_same] using h3 i f

variable [Archimedean R]

/-- A nonincreasing sequence can lose a fixed positive amount only finitely often. -/
theorem eventually_small (v : ℕ → R) (P : ℕ → Prop) {δ : R} (hd : 0 < δ)
    (hm : ∀ n, v (n + 1) ≤ v n) (hs : ∀ n, ¬ P n → v (n + 1) + δ ≤ v n) :
    ∃ N, ∀ n ≥ N, P n := by
  by_contra! h
  have hv : Antitone v := antitone_nat_of_succ_le hm
  have enough : ∀ k : ℕ, ∃ n, v n + k • δ ≤ v 0 := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hnm, hmp⟩ := h n
      refine ⟨m+1, ?_⟩
      rw [succ_nsmul, add_comm (k • δ) δ, ← add_assoc]
      exact (add_le_add ((hs m hmp).trans (hv hnm)) le_rfl).trans hn
  obtain ⟨k, hk⟩ := Archimedean.arch (v 0) hd
  obtain ⟨n, hn⟩ := enough (k+1)
  have hg : k • δ < (k+1) • δ := by
    rw [succ_nsmul]
    exact lt_add_of_pos_right _ hd
  exact (not_lt_of_ge hn) (lt_of_le_of_lt hk (lt_of_lt_of_le hg (le_add_self : (k+1) • δ ≤ v n + (k+1) • δ)))

/-- A trace with explicit rule labels and contexts. -/
def Follows (u : ℕ → List ℕ) (r : ℕ → List ℕ × List ℕ) : Prop :=
  ∀ n, ∃ x y, u n = x ++ ((r n).1 ++ y) ∧ u (n+1) = x ++ ((r n).2 ++ y)

theorem Step.relative (h : Step R d X Y) {u : ℕ → List ℕ} {r : ℕ → List ℕ × List ℕ}
    (hr : Follows u r) (hx : ∃ N, ∀ n ≥ N, r n ∈ X) :
    ∃ N, ∀ n ≥ N, r n ∈ Y := by
  obtain ⟨_, A, i, f, hi, hf, hw, ht⟩ := h
  obtain ⟨N, hN⟩ := hx
  obtain ⟨δ, hd, hg⟩ := exists_gap (X.filter fun a => decide (a ∉ Y))
    (fun a => matW A a.2 i f) (fun a => matW A a.1 i f) (fun a ha =>
      ht a (List.mem_filter.mp ha).1 (of_decide_eq_true (List.mem_filter.mp ha).2))
  let v := fun n => matW A (u (N + n)) i f
  have hdrop : ∀ n (b : R), matW A (r (N+n)).2 i f + b ≤ matW A (r (N+n)).1 i f →
      v (n+1) + b ≤ v n := by
    intro n b hb
    obtain ⟨x,y,h1,h2⟩ := hr (N+n)
    unfold v
    rw [← Nat.add_assoc, h1, h2]
    exact context_gap hi hf (hw _ (hN _ (Nat.le_add_right _ _))) hb x y
  have hm : ∀ n, v (n+1) ≤ v n := fun n => by
    simpa only [add_zero] using hdrop n 0 (by
      rw [add_zero]
      exact hw _ (hN _ (Nat.le_add_right _ _)) i f)
  obtain ⟨K,hK⟩ := eventually_small v (fun n => r (N+n) ∈ Y) hd hm
    (fun n hn => hdrop n δ (hg _ (List.mem_filter.mpr ⟨hN _ (Nat.le_add_right _ _), decide_eq_true hn⟩)))
  refine ⟨N+K, fun n hn => ?_⟩
  have h' := hK (n-N) (by omega)
  rwa [Nat.add_sub_of_le (by omega : N ≤ n)] at h'

theorem Steps.relative (h : Steps R d s X Y) {u : ℕ → List ℕ} {r : ℕ → List ℕ × List ℕ}
    (hr : Follows u r) (hx : ∃ N, ∀ n ≥ N, r n ∈ X) :
    ∃ N, ∀ n ≥ N, r n ∈ Y := by
  induction s generalizing X with
  | zero =>
    obtain ⟨N,hN⟩ := hx
    exact ⟨N, fun n hn => h.1 (hN n hn)⟩
  | succ s ih =>
    obtain ⟨Z, h₁, h₂⟩ := h
    exact ih h₂ (h₁.relative hr hx)

/-- Every finite chain to the empty target proves termination. -/
theorem Steps.terminates (h : Steps R d s X []) : StrTerminates X := by
  classical
  let r := fun v u => StrStep X u v
  change WellFounded r
  constructor
  intro a
  by_contra hn
  let T := {u : List ℕ // ¬ Acc r u}
  have hs : ∀ u : T, ∃ v : T, r v.val u.val := by
    intro u
    by_contra hg
    apply u.property
    apply Acc.intro
    intro v hv
    by_contra hbad
    exact hg ⟨⟨v,hbad⟩,hv⟩
  choose f hf using hs
  let w : ℕ → T := Nat.rec ⟨a,hn⟩ (fun _ t => f t)
  have hrun : ∀ n, StrStep X (w n).val (w (n+1)).val := fun n => hf (w n)
  unfold StrStep at hrun
  choose x y z hz hu hv using hrun
  have trace : Follows (fun n => (w n).val) z := fun n => ⟨x n,y n,hu n,hv n⟩
  obtain ⟨k,hk⟩ := h.relative trace ⟨0,fun n _ => hz n⟩
  exact List.not_mem_nil (hk k le_rfl)

end ObservationBoundary.Meta.MatrixTermination.Levels
