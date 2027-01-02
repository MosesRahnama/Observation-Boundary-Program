/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.Problem28Observer
import ObservationBoundary.Meta.MatchBounds.Overlaps

set_option autoImplicit false

/-!
# Records of observers of match bounds

The halting set is enumerable, so the strong form of the theorem of Berger gives a computable family of finite
systems. The system with the number `n` is match-bounded exactly if the program with the number `n` halts on
input zero. Each system of the family terminates and has two letters on each side of each rule. A computable
observer with finitely many values has one record with a copy of the whole halting set within this family, and
each enumerable set reduces to the halting set. So this record contains a copy of each enumerable set.
-/

namespace ObservationBoundary.Meta.MatchBounds

open Nat.Partrec (Code)
open ObservationBoundary.Meta.BoundaryObserver.MergedPair (IsMergedPair)
open ObservationBoundary.Meta.MatrixTermination.Problem28
  (Halts halts_enumerable halts_both hard_color hard_record)

/-- Each enumerable set reduces to the halting set. The program for `n` ignores its input and halts
exactly if `S n` holds. -/
theorem exists_halting_index {S : ℕ → Prop} (h : REPred S) :
    ∃ s : ℕ → ℕ, Computable s ∧ ∀ n, Halts (s n) ↔ S n := by
  have hf : Partrec fun n : ℕ =>
      (Part.assert (S n.unpair.1) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    (Partrec.comp h (Computable.fst.comp Computable.unpair)).map (Computable.const (0 : ℕ)).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine ⟨fun n => Encodable.encode (Code.curry c n),
    Computable.encode.comp (Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.id), fun n => ?_⟩
  unfold Halts
  rw [Denumerable.ofNat_encode, Code.eval_curry, hc]
  simp [Part.assert]

/-- A computable family of terminating systems with two letters on each side of each rule. Match-boundedness on
the family is the halting problem. -/
theorem exists_halting_family (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L) :
    ∃ u : ℕ → List (List ℕ × List ℕ), Computable u ∧ ∀ n,
      (∀ p ∈ u n, p.1.length = 2 ∧ p.2.length = 2) ∧ Terminates (listSystem (u n)) ∧
        (MatchBounded (listSystem (u n)) ↔ Halts n) := by
  obtain ⟨t, ht, h⟩ := berger _ halts_enumerable
  refine ⟨fun n => asLists (tileRules (t n)), (primrec_asLists.comp primrec_tileRules).to_comp.comp ht,
    fun n => ⟨fun p hp => ?_, ?_, ?_⟩⟩
  · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨rfl, rfl⟩
  · rw [listSystem_asLists]
    exact terminates_tileRules _
  · rw [listSystem_asLists, matchBounded_tileRules]
    exact (h n).symm

/-- One record of each computable observer with finitely many values contains a copy of each enumerable set of
questions about match bounds. The hypothesis is the strong form of the theorem of Berger. -/
theorem matchBounded_record (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    {Y : Type} [Primcodable Y] [Finite Y] (q : List (List ℕ × List ℕ) → Y) (hq : Computable q) :
    ∃ y, ∀ (F : List (List (List ℕ × List ℕ))) (S : ℕ → Prop), REPred S →
      ∃ v : ℕ → List (List ℕ × List ℕ), Computable v ∧ ∀ n, q (v n) = y ∧ v n ∉ F ∧
        (∀ p ∈ v n, p.1.length = 2 ∧ p.2.length = 2) ∧ Terminates (listSystem (v n)) ∧
        (MatchBounded (listSystem (v n)) ↔ S n) := by
  classical
  obtain ⟨u, hu, hp⟩ := exists_halting_family berger
  letI := Fintype.ofFinite Y
  obtain ⟨y, -, hy⟩ := hard_record hu (P := fun R => MatchBounded (listSystem R)) (fun n => (hp n).2.2) q
    (hq.comp hu) Finset.univ fun _ => Finset.mem_univ _
  refine ⟨y, fun F S hS => ?_⟩
  obtain ⟨g, hg, hm⟩ := hy F
  obtain ⟨s, hs, e⟩ := exists_halting_index hS
  exact ⟨fun n => u (g (s n)), hu.comp (hg.comp hs), fun n =>
    ⟨(hm _).2.1, (hm _).1, (hp _).1, (hp _).2.1, (hm _).2.2.trans (e n)⟩⟩

/-- Each computable observer with finitely many values gives the same record to two terminating systems with
different answers, outside of each finite list. -/
theorem matchBounded_merged (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    {Y : Type} [Primcodable Y] [Finite Y] (q : List (List ℕ × List ℕ) → Y) (hq : Computable q)
    (F : List (List (List ℕ × List ℕ))) :
    ∃ u v, u ∉ F ∧ v ∉ F ∧ IsMergedPair q u v ∧ Terminates (listSystem u) ∧ Terminates (listSystem v) ∧
      MatchBounded (listSystem u) ∧ ¬ MatchBounded (listSystem v) := by
  obtain ⟨y, hy⟩ := matchBounded_record berger q hq
  obtain ⟨v, -, hv⟩ := hy F Halts halts_enumerable
  obtain ⟨i, j, hi, hj⟩ := halts_both
  obtain ⟨qi, fi, -, ti, ei⟩ := hv i
  obtain ⟨qj, fj, -, tj, ej⟩ := hv j
  have yes := ei.mpr hi
  have no := mt ej.mp hj
  exact ⟨v i, v j, fi, fj, ⟨fun h => no (h ▸ yes), qi.trans qj.symm⟩, ti, tj, yes, no⟩

/-- A second proof of the main theorem. An algorithm for match-boundedness is an observer with two records, and one
record contains both answers. The proof does not use the undecidability of the halting problem. -/
theorem matchBounded_undecidable_by_observation
    (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L) :
    UndecidableOn (fun R : List (List ℕ × List ℕ) => Terminates (listSystem R))
      (fun R => MatchBounded (listSystem R)) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨u, hu, hp⟩ := exists_halting_family berger
  choose g hg e using fun n => h (u n) (hp n).2.1
  have cg : Computable g := (hf.comp hu).of_eq fun n => Part.eq_some_iff.mpr (hg n)
  obtain ⟨b, k, -, hk⟩ := hard_color Finset.univ g cg fun _ => Finset.mem_univ _
  have same : ∀ n, b = true ↔ Halts n := fun n => by
    rw [← (hk n).1]
    exact (e _).trans ((hp _).2.2.trans (hk n).2)
  obtain ⟨i, j, hi, hj⟩ := halts_both
  exact hj ((same j).mp ((same i).mpr hi))

/-! ### Random tests -/

/-- A random test has the result `i` for the system `R` with the probability `p R i`, and an algorithm computes
these probabilities with any given precision. For each `η > 0` two terminating systems with different answers
have probabilities that differ by less than `η` for each result. -/
theorem matchBounded_random_tests (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L) {k : ℕ}
    (p : List (List ℕ × List ℕ) → Fin k → ℝ) (range : ∀ R i, 0 ≤ p R i ∧ p R i ≤ 1)
    (approx : List (List ℕ × List ℕ) → ℕ → Fin k → ℕ)
    (computable : Computable fun x : (List (List ℕ × List ℕ) × ℕ) × Fin k => approx x.1.1 x.1.2 x.2)
    (close : ∀ R m i, |p R i * m - approx R m i| ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ R R', (∀ q ∈ R, q.1.length = 2 ∧ q.2.length = 2) ∧ (∀ q ∈ R', q.1.length = 2 ∧ q.2.length = 2) ∧
      Terminates (listSystem R) ∧ Terminates (listSystem R') ∧ MatchBounded (listSystem R) ∧
      ¬ MatchBounded (listSystem R') ∧ ∀ i, |p R i - p R' i| < η := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / η)
  have hm : 2 < η * m := by rwa [div_lt_iff₀' hη] at hm
  have pos : (0 : ℝ) < m := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hη.le (not_lt.1 h)
    linarith
  -- The rounded probabilities have finitely many values.
  have bound : ∀ R i, approx R m i ≤ m + 1 := by
    intro R i
    have h1 := (abs_le.1 (close R m i)).1
    have h2 := mul_le_mul_of_nonneg_right (range R i).2 pos.le
    have h3 : (approx R m i : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have cut : Primrec fun n : ℕ => (⟨min n (m + 1), by omega⟩ : Fin (m + 2)) :=
    Primrec.fin_val_iff.1 (Primrec.nat_min.comp Primrec.id (Primrec.const _))
  let q : List (List ℕ × List ℕ) → List.Vector (Fin (m + 2)) k := fun R =>
    List.Vector.ofFn fun i => ⟨min (approx R m i) (m + 1), by omega⟩
  have hq : Computable q := Computable.vector_ofFn fun i => cut.to_comp.comp
    (computable.comp ((Computable.id.pair (Computable.const m)).pair (Computable.const i)))
  obtain ⟨y, hy⟩ := matchBounded_record berger q hq
  obtain ⟨v, -, hv⟩ := hy [] Halts halts_enumerable
  obtain ⟨a, b, ha, hb⟩ := halts_both
  obtain ⟨qa, -, la, ta, ea⟩ := hv a
  obtain ⟨qb, -, lb, tb, eb⟩ := hv b
  refine ⟨v a, v b, la, lb, ta, tb, ea.2 ha, mt eb.1 hb, fun i => ?_⟩
  have same : approx (v a) m i = approx (v b) m i := by
    have e := congrArg (fun y => ((y.get i : Fin (m + 2)) : ℕ)) (qa.trans qb.symm)
    simpa [q, bound] using e
  have h1 := abs_le.1 (close (v a) m i)
  have h2 := abs_le.1 (close (v b) m i)
  rw [same] at h1
  rw [abs_lt]
  constructor
  · by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) pos.le
    linarith
  · by_contra h
    have := mul_le_mul_of_nonneg_right (not_lt.1 h) pos.le
    linarith

/-! ### Exclusion of systems as sets of rules -/

/-- The inclusion of two lists is a primitive recursive test. -/
theorem primrec_list_subset {β : Type*} [Primcodable β] [DecidableEq β] :
    Primrec fun x : List β × List β => decide (∀ b ∈ x.1, b ∈ x.2) := by
  have test : Primrec₂ fun (x : List β × List β) (y : β × Bool) =>
      decide (x.2.idxOf y.1 < x.2.length) && y.2 := by
    have s : Primrec fun z : (List β × List β) × (β × Bool) => z.1.2 := Primrec.snd.comp Primrec.fst
    have b : Primrec fun z : (List β × List β) × (β × Bool) => z.2.1 := Primrec.fst.comp Primrec.snd
    have t : Primrec fun z : (List β × List β) × (β × Bool) => z.2.2 := Primrec.snd.comp Primrec.snd
    exact Primrec.and.comp (Primrec.nat_lt.comp (Primrec.list_idxOf.comp b s) (Primrec.list_length.comp s)) t
  refine (Primrec.list_foldr Primrec.fst (Primrec.const true) test).of_eq fun x => ?_
  obtain ⟨l, s⟩ := x
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.idxOf_lt_length_iff] at ih
    simp only [List.foldr_cons, List.idxOf_lt_length_iff, ih, List.forall_mem_cons, Bool.decide_and]

/-- The test if two lists have the same members. -/
def sameMembers {β : Type*} [DecidableEq β] (l s : List β) : Bool :=
  decide (∀ b ∈ l, b ∈ s) && decide (∀ b ∈ s, b ∈ l)

theorem sameMembers_iff {β : Type*} [DecidableEq β] {l s : List β} :
    sameMembers l s = true ↔ ∀ b, b ∈ l ↔ b ∈ s := by
  simp only [sameMembers, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h b => ⟨h.1 b, h.2 b⟩, fun h => ⟨fun b => (h b).1, fun b => (h b).2⟩⟩

theorem primrec_sameMembers {β : Type*} [Primcodable β] [DecidableEq β] : Primrec₂ (sameMembers (β := β)) :=
  Primrec.and.comp primrec_list_subset (primrec_list_subset.comp (Primrec.snd.pair Primrec.fst))

/-- Finitely many sets of rules can be excluded from a family on which match-boundedness is the halting problem.
The family is colored by the index of the first excluded set with the same rules. -/
theorem avoid_rule_sets (F : List (List (List ℕ × List ℕ))) {u : ℕ → List (List ℕ × List ℕ)} (hu : Computable u)
    (he : ∀ n, MatchBounded (listSystem (u n)) ↔ Halts n) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, (∀ G ∈ F, ¬ ∀ p, p ∈ u (g n) ↔ p ∈ G) ∧ (Halts (g n) ↔ Halts n) := by
  have hc : Computable fun n => F.findIdx (sameMembers (u n)) :=
    (Primrec.list_findIdx (Primrec.const F) primrec_sameMembers).to_comp.comp hu
  obtain ⟨k, g, hg, hk⟩ := hard_color (Finset.range (F.length + 1)) _ hc fun n =>
    Finset.mem_range.2 (Nat.lt_succ_of_le List.findIdx_le_length)
  refine ⟨g, hg, fun n => ⟨fun G hG same => ?_, (hk n).2⟩⟩
  have lt : k < F.length := by
    rw [← (hk n).1]
    exact List.findIdx_lt_length_of_exists ⟨G, hG, sameMembers_iff.2 same⟩
  -- The color is the index of one member of the list, so all systems of the color have its rules.
  have all : ∀ m, listSystem (u (g m)) = listSystem F[k] := by
    intro m
    have eq := (hk m).1
    subst eq
    funext l r
    exact propext (sameMembers_iff.1 (List.findIdx_getElem (w := lt)) (l, r))
  obtain ⟨i, j, hi, hj⟩ := halts_both
  have yes := (he _).2 ((hk i).2.2 hi)
  rw [all i, ← all j] at yes
  exact hj ((hk j).2.1 ((he _).1 yes))

/-- One record with the whole problem. The systems in `F` are excluded as sets of rules. -/
theorem matchBounded_record_sets (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    {Y : Type} [Primcodable Y] [Finite Y] (q : List (List ℕ × List ℕ) → Y) (hq : Computable q) :
    ∃ y, ∀ (F : List (List (List ℕ × List ℕ))) (S : ℕ → Prop), REPred S →
      ∃ v : ℕ → List (List ℕ × List ℕ), Computable v ∧ ∀ n, q (v n) = y ∧
        (∀ G ∈ F, ¬ ∀ p, p ∈ v n ↔ p ∈ G) ∧ (∀ p ∈ v n, p.1.length = 2 ∧ p.2.length = 2) ∧
        Terminates (listSystem (v n)) ∧ (MatchBounded (listSystem (v n)) ↔ S n) := by
  obtain ⟨u, hu, hp⟩ := exists_halting_family berger
  letI := Fintype.ofFinite Y
  obtain ⟨y, k, hk, hy⟩ := hard_color Finset.univ _ (hq.comp hu) fun _ => Finset.mem_univ _
  refine ⟨y, fun F S hS => ?_⟩
  obtain ⟨g, hg, hm⟩ := avoid_rule_sets F (hu.comp hk) fun n => (hp _).2.2.trans (hy n).2
  obtain ⟨s, hs, e⟩ := exists_halting_index hS
  exact ⟨fun n => u (k (g (s n))), hu.comp (hk.comp (hg.comp hs)), fun n =>
    ⟨(hy _).1, (hm _).1, (hp _).1, (hp _).2.1,
      (hp _).2.2.trans ((hy _).2.trans ((hm _).2.trans (e n)))⟩⟩

end ObservationBoundary.Meta.MatchBounds
