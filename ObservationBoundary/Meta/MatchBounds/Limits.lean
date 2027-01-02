/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.Consequences
import ObservationBoundary.Meta.MatchBounds.Observer

set_option autoImplicit false

/-!
# Limits of the methods for match bounds

No algorithm decides a class of systems between the match-bounded systems and the systems with derivations of
less than quadratic length. The match-bounded systems of each restricted form are complete for the enumerable
sets, and the least match bounds exceed each computable function of the number of rules from some number on. A
system that an observer with finitely many values follows at places of its choice has derivations of linear
length, and no algorithm decides if such an observer exists.
-/

namespace ObservationBoundary.Meta.MatchBounds
open Relation

/-! ### Derivations of less than quadratic length -/

/-- If the tiles tile the plane, their rules have a derivation with `n ^ 2 / 4` steps from a word of length
`n`. -/
theorem exists_derives_tileRules {L : List (ℕ × ℕ × ℕ × ℕ)} (h : TilesPlane L) (n : ℕ) :
    ∃ w v : List ℕ, w.length = n ∧ Derives (pairSystem (tileRules L)) (n ^ 2 / 4) w v := by
  obtain ⟨w, v, hw, d⟩ := exists_derives_quarter (fun s => Tiles.mono h (Set.subset_univ (square s))) n
  exact ⟨_, _, by rw [List.length_map, hw], d.map _ (tileRule_code L)⟩

/-- No algorithm decides a class that contains all match-bounded systems if each of its systems has a length `n`
at which all derivations have fewer than `n ^ 2 / 4` steps. -/
theorem barrier_subquadratic_lists (berger : ¬ ComputablePred TilesPlane) (C : List (List ℕ × List ℕ) → Prop)
    (h1 : ∀ R, (∀ p ∈ R, p.1 ≠ []) → MatchBounded (listSystem R) → C R)
    (h2 : ∀ R, C R → ∃ n : ℕ, ∀ (k : ℕ) (w v : List ℕ), w.length = n → Derives (listSystem R) k w v → k < n ^ 2 / 4) :
    ¬ ComputablePred C := by
  intro hC
  refine not_computable_of_tileRules berger (fun R => C (asLists R)) (fun L => ⟨fun h hL => ?_, fun h => ?_⟩)
    (ComputablePred.computable_of_manyOneReducible ⟨asLists, primrec_asLists.to_comp, fun _ => Iff.rfl⟩ hC)
  · obtain ⟨n, hn⟩ := h2 _ h
    obtain ⟨w, v, hw, d⟩ := exists_derives_tileRules hL n
    exact lt_irrefl _ (hn _ w v hw (by rwa [listSystem_asLists]))
  · exact h1 _ left_ne_nil_of_mem_asLists (by rwa [listSystem_asLists, matchBounded_tileRules])

/-- The same is true if the lengths of the derivations are in `o(n ^ 2)` for each system of the class. -/
theorem barrier_littleO_lists (berger : ¬ ComputablePred TilesPlane) (C : List (List ℕ × List ℕ) → Prop)
    (h1 : ∀ R, (∀ p ∈ R, p.1 ≠ []) → MatchBounded (listSystem R) → C R)
    (h2 : ∀ R, C R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℕ) (w v : List ℕ), w.length = n →
      Derives (listSystem R) k w v → (k : ℝ) ≤ ε * n ^ 2) :
    ¬ ComputablePred C := by
  refine barrier_subquadratic_lists berger C h1 fun R h => ?_
  obtain ⟨N, hN⟩ := h2 R h (1 / 8) (by norm_num)
  refine ⟨2 * (N + 1), fun k w v hw d => ?_⟩
  have le := hN _ (by omega) k w v hw d
  rw [show (2 * (N + 1)) ^ 2 = (N + 1) ^ 2 * 4 by ring, Nat.mul_div_cancel _ (by norm_num)]
  have pos : (0 : ℝ) < ((N : ℝ) + 1) ^ 2 := by positivity
  have lt : (k : ℝ) < ((N : ℝ) + 1) ^ 2 := by
    push_cast at le
    linarith
  exact_mod_cast lt

/-! ### Completeness in the restricted classes -/

theorem matchBounded_complete_pairs (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    (given : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => MatchBoundedBy (pairSystem x.1) x.2) :
    REPred (fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => MatchBounded (pairSystem R)) ∧
      ∀ p : ℕ → Prop, REPred p → p ≤₀ fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => MatchBounded (pairSystem R) :=
  ⟨rePred_exists_nat given, fun p hp => (berger p hp).trans
    ⟨tileRules, primrec_tileRules.to_comp, fun L => (matchBounded_tileRules L).symm⟩⟩

theorem matchBounded_complete_triples (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    (given : ComputablePred fun x : List (Bool × ℕ × ℕ × ℕ) × ℕ => MatchBoundedBy (tripleSystem x.1) x.2) :
    REPred (fun R : List (Bool × ℕ × ℕ × ℕ) => MatchBounded (tripleSystem R)) ∧
      ∀ p : ℕ → Prop, REPred p → p ≤₀ fun R : List (Bool × ℕ × ℕ × ℕ) => MatchBounded (tripleSystem R) :=
  ⟨rePred_exists_nat given, fun p hp => (berger p hp).trans
    ⟨tripleRules, primrec_tripleRules.to_comp, fun L => (matchBounded_tripleRules L).symm⟩⟩

theorem matchBounded_complete_bool (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    (given : ComputablePred fun x : List (List Bool × List Bool) × ℕ =>
      MatchBoundedBy (fun l r => (l, r) ∈ x.1) x.2) :
    REPred (fun R : List (List Bool × List Bool) => MatchBounded fun l r => (l, r) ∈ R) ∧
      ∀ p : ℕ → Prop, REPred p → p ≤₀ fun R : List (List Bool × List Bool) => MatchBounded fun l r => (l, r) ∈ R :=
  ⟨rePred_exists_nat given, fun p hp => (berger p hp).trans
    ⟨codedTileRules, primrec_codedTileRules.to_comp, fun L => (matchBounded_codedTileRules L).symm⟩⟩

/-! ### Bounds that exceed each computable function -/

/-- No computable function of the system itself gives a match bound for each match-bounded system. -/
theorem no_computable_bound_of_system (berger : ¬ ComputablePred TilesPlane)
    (given : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => MatchBoundedBy (pairSystem x.1) x.2)
    {g : List ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ} (hg : Computable g) :
    ∃ R : List ((ℕ × ℕ) × (ℕ × ℕ)), MatchBounded (pairSystem R) ∧ ¬ MatchBoundedBy (pairSystem R) (g R) := by
  by_contra none
  push_neg at none
  exact not_computable_matchBounded_two berger (ComputablePred.computable_of_manyOneReducible
    ⟨fun R => (R, g R), Computable.id.pair hg, fun R => ⟨none R, fun h => ⟨_, h⟩⟩⟩ given)

/-- For each computable function `G` there are tile lists `W 0, W 1, …` that do not tile the plane, and the least
match bound of the list `W k` is larger than the value of `G` at `k + 1` plus the length of `W (k + 1)`. -/
theorem exists_late_bounds (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    (given : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => MatchBoundedBy (pairSystem x.1) x.2)
    {G : ℕ → ℕ} (hG : Computable G) :
    ∃ W : ℕ → List (ℕ × ℕ × ℕ × ℕ), ∀ k, ¬ TilesPlane (W k) ∧
      ¬ MatchBoundedBy (pairSystem (tileRules (W k))) (G ((W (k + 1)).length + (k + 1))) := by
  have halts : REPred fun n : ℕ =>
      ((Denumerable.ofNat Nat.Partrec.Code n.unpair.1).eval n.unpair.2).Dom :=
    Partrec.dom_re (Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat _).comp (Computable.fst.comp Primrec.unpair.to_comp))
      (Computable.snd.comp Primrec.unpair.to_comp))
  obtain ⟨W, hW, spec⟩ := berger _ halts
  -- The list of the program `c` and the input `k` tiles the plane exactly if `c` does not halt on `k`.
  have spec' : ∀ (c : Nat.Partrec.Code) (k : ℕ),
      (c.eval k).Dom ↔ ¬ TilesPlane (W (Nat.pair (Encodable.encode c) k)) := by
    intro c k
    simpa using spec (Nat.pair (Encodable.encode c) k)
  have list : ∀ {f : Nat.Partrec.Code × ℕ → ℕ}, Computable f →
      Computable fun x : Nat.Partrec.Code × ℕ => W (Nat.pair (Encodable.encode x.1) (f x)) := fun hf =>
    hW.comp (Primrec₂.natPair.to_comp.comp (Computable.encode.comp Computable.fst) hf)
  have next : Computable fun x : Nat.Partrec.Code × ℕ => x.2 + 1 := Computable.succ.comp Computable.snd
  have bound : Computable fun x : Nat.Partrec.Code × ℕ =>
      G ((W (Nat.pair (Encodable.encode x.1) (x.2 + 1))).length + (x.2 + 1)) :=
    hG.comp (Primrec.nat_add.to_comp.comp (Computable.list_length.comp (list next)) next)
  have test : ComputablePred fun x : Nat.Partrec.Code × ℕ =>
      MatchBoundedBy (pairSystem (tileRules (W (Nat.pair (Encodable.encode x.1) x.2))))
        (G ((W (Nat.pair (Encodable.encode x.1) (x.2 + 1))).length + (x.2 + 1))) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (primrec_tileRules.to_comp.comp (list Computable.snd)).pair bound, fun _ => Iff.rfl⟩ given
  obtain ⟨holds, computable, e⟩ := ComputablePred.computable_iff.1 test
  have search : Partrec₂ fun (c : Nat.Partrec.Code) (k : ℕ) => bif holds (c, k) then Part.none else Part.some 0 :=
    Partrec.cond computable (Partrec.none (σ := ℕ)) (Computable.const 0).partrec
  -- The program `c` halts on `k` exactly if the bound fails for its own list.
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ search
  refine ⟨fun k => W (Nat.pair (Encodable.encode c) k), fun k => ?_⟩
  have dom := spec' c k
  have same := congrFun e (c, k)
  simp only at same
  rw [hc] at dom
  rw [same]
  by_cases h : holds (c, k) = true
  · exact absurd (dom.2 ((matchBounded_tileRules _).1 ⟨_, same.mpr h⟩)) (by simp [h])
  · exact ⟨dom.1 (by simp [h]), h⟩

/-- New tiles with west colors that are no east colors fill a list of tiles up to each larger length, and no
tiling of the plane uses them. -/
theorem exists_filled {L : List (ℕ × ℕ × ℕ × ℕ)} (hL : ¬ TilesPlane L) {N : ℕ} (hN : L.length ≤ N) :
    ∃ L' : List (ℕ × ℕ × ℕ × ℕ), L'.Nodup ∧ L'.length = N ∧ L ⊆ L' ∧ ¬ TilesPlane L' := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ t ∈ L, t.1 < m ∧ t.2.2.2 < m := by
    refine ⟨(L.map fun t => t.1 + t.2.2.2).sum + 1, fun t ht => ?_⟩
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun t : ℕ × ℕ × ℕ × ℕ => t.1 + t.2.2.2) ht)
    simp only at this
    omega
  have m0 : ∀ t ∈ L, 0 < m := fun t ht => (Nat.zero_le _).trans_lt (hm t ht).1
  have len := (List.dedup_sublist L).length_le
  refine ⟨L.dedup ++ (List.range (N - L.dedup.length)).map fun i => (m + 1 + i, 0, 0, 0), ?_, ?_, ?_, ?_⟩
  · refine List.Nodup.append (List.nodup_dedup L) (List.Nodup.map (fun i j h => ?_) List.nodup_range) ?_
    · simpa using h
    · intro t ht ht'
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht'
      have := (hm _ (List.mem_dedup.1 ht)).1
      simp only at this
      omega
  · simp only [List.length_append, List.length_map, List.length_range]
    omega
  · exact fun t ht => List.mem_append_left _ (List.mem_dedup.2 ht)
  · rintro ⟨f, h1, h2, h3⟩
    refine hL ⟨f, fun i j _ => ?_, h2, h3⟩
    rcases List.mem_append.1 (h1 i j trivial) with h | h
    · exact List.mem_dedup.1 h
    · exfalso
      obtain ⟨k, -, e⟩ := List.mem_map.1 h
      have west := congrArg Prod.fst e
      have side := h2 i (j - 1) trivial trivial
      rw [sub_add_cancel] at side
      simp only at west
      rcases List.mem_append.1 (h1 i (j - 1) trivial) with h' | h'
      · have := (hm _ (List.mem_dedup.1 h')).2
        simp only at this
        omega
      · obtain ⟨k', -, e'⟩ := List.mem_map.1 h'
        have east := congrArg (fun t => t.2.2.2) e'
        simp only at east
        omega

/-- For each computable function `g` and all large `N` some match-bounded system with `N` different rules has no
match bound that is at most `g N`. -/
theorem eventually_no_computable_bound (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    (given : ComputablePred fun x : List ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ => MatchBoundedBy (pairSystem x.1) x.2)
    {g : ℕ → ℕ} (hg : Computable g) :
    ∃ N₀, ∀ N ≥ N₀, ∃ R : List ((ℕ × ℕ) × (ℕ × ℕ)), R.Nodup ∧ R.length = N ∧ MatchBounded (pairSystem R) ∧
      ¬ MatchBoundedBy (pairSystem R) (g N) := by
  -- The sum of the values below `n` is a computable upper bound for each of them.
  let G : ℕ → ℕ := fun n => Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + g i) n
  have hG : Computable G :=
    Computable.nat_rec (h := fun _ p => p.2 + g p.1) Computable.id (Computable.const 0)
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hg.comp (Computable.fst.comp Computable.snd)))
  have le : ∀ i n, i < n → g i ≤ G n := by
    intro i n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h
      change g i ≤ G n + g n
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact (ih h).trans (Nat.le_add_right _ _)
      · exact Nat.le_add_left _ _
  obtain ⟨W, hW⟩ := exists_late_bounds berger given hG
  refine ⟨(W 0).length, fun N hN => ?_⟩
  obtain ⟨k, low, high⟩ : ∃ k, (W k).length ≤ N ∧ N < (W (k + 1)).length + (k + 1) := by
    by_contra none
    push_neg at none
    have all : ∀ k, (W k).length + k ≤ N := by
      intro k
      induction k with
      | zero => exact hN
      | succ k ih => exact none k (by omega)
    have := all (N + 1)
    omega
  obtain ⟨L, nodup, length, sub, tiles⟩ := exists_filled (hW k).1 low
  refine ⟨tileRules L, nodup.map ?_, by rw [tileRules, List.length_map, length],
    (matchBounded_tileRules L).2 tiles, fun h => (hW k).2 ?_⟩
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  · intro w v hv a ha
    refine (h w v (hv.mono ?_) a ha).trans (le N _ high)
    rintro _ _ ⟨⟨p, hp, e, e'⟩, x, u, y, letters, m, mem, least⟩
    exact MStep.mk ⟨p, List.map_subset _ sub hp, e, e'⟩ x u y letters m mem least

/-! ### Observers that choose the place of a step -/

/-- A set of words with values follows the system `R`. Each word has an observed copy. For each observed word and
each step of `R` from its letters to a word `t`, some step at some place leads to an observed word with the
letters of `t`, and each new letter has a larger value than some replaced letter. -/
structure Follows {α Q : Type*} [Preorder Q] (R : List α → List α → Prop) (X : Set (List (α × Q))) : Prop where
  start : ∀ w : List α, ∃ u ∈ X, u.map Prod.fst = w
  step : ∀ z ∈ X, ∀ t, Step R (z.map Prod.fst) t → ∃ x u v y : List (α × Q), z = x ++ u ++ y ∧
    R (u.map Prod.fst) (v.map Prod.fst) ∧ x ++ v ++ y ∈ X ∧ (x ++ v ++ y).map Prod.fst = t ∧
    ∀ b ∈ v, ∃ a ∈ u, a.2 < b.2

theorem Certifies.follows {α Q : Type*} [Preorder Q] {R : List α → List α → Prop} {X : Set (List (α × Q))}
    (h : Certifies R X) : Follows R X := by
  refine ⟨h.start, fun z hz t st => ?_⟩
  generalize e : z.map Prod.fst = s at st
  obtain ⟨rule, x, y⟩ := st
  obtain ⟨xu, y, rfl, e', rfl⟩ := List.map_eq_append_iff.1 e
  obtain ⟨x, u, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e'
  obtain ⟨v, rfl, hv, grow⟩ := h.step _ _ rule x u y hz rfl
  exact ⟨x, u, v, y, rfl, rule, hv, by simp only [List.map_append], grow⟩

/-- A system that some observer with the values `0, …, c` follows has derivations of linear length. -/
theorem derives_le_of_follows {α : Type*} {R : List α → List α → Prop} {c g : ℕ}
    (hg : ∀ l r, R l r → r.length < g) {X : Set (List (α × Fin (c + 1)))} (h : Follows R X)
    (hR : ∀ l r, R l r → l ≠ []) {k : ℕ} {w v : List α} (d : Derives R k w v) : k ≤ g ^ c * w.length := by
  -- A system without rules has no steps, so `g` may be taken positive.
  rcases Nat.eq_zero_or_pos g with rfl | g0
  · obtain _ | ⟨_, rule, _, _⟩ := d
    · exact Nat.zero_le _
    · exact absurd (hg _ _ rule) (Nat.not_lt_zero _)
  suffices ∃ u ∈ X, u.map Prod.fst = v ∧ k + (u.map fun a => g ^ (c - (a.2 : ℕ))).sum ≤ g ^ c * w.length by
    obtain ⟨u, -, -, le⟩ := this
    exact (Nat.le_add_right _ _).trans le
  induction d with
  | refl w =>
    obtain ⟨u, hu, e⟩ := h.start w
    refine ⟨u, hu, e, ?_⟩
    have := List.sum_le_card_nsmul (u.map fun a => g ^ (c - (a.2 : ℕ))) (g ^ c) (by
      intro n hn
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hn
      exact Nat.pow_le_pow_right g0 (Nat.sub_le _ _))
    rw [List.length_map, smul_eq_mul, mul_comm] at this
    rwa [zero_add, ← e, List.length_map]
  | tail _ st ih =>
    obtain ⟨z, hz, rfl, le⟩ := ih
    obtain ⟨x, u, v, y, rfl, rule, hv, e, grow⟩ := h.step z hz _ st
    refine ⟨_, hv, e, ?_⟩
    have lt := sum_pow_lt (g := g) (fun e => hR _ _ rule (by rw [e, List.map_nil]))
      (by simpa using hg _ _ rule) grow
    simp only [List.map_append, List.sum_append] at le ⊢
    omega

/-- Two values are enough for the system `aa → a`, and this system has no match bound. -/
theorem follows_not_matchBounded :
    (∃ X : Set (List (Unit × Fin 2)), Follows (fun l r : List Unit => l = [(), ()] ∧ r = [()]) X) ∧
      ¬ MatchBounded fun l r : List Unit => l = [(), ()] ∧ r = [()] := by
  have same : ∀ s t : List Unit, s.length = t.length → s = t := fun s t h =>
    List.ext_getElem h fun _ _ _ => rfl
  constructor
  · -- The value one occurs at most at the last letter, and the observer changes the last two letters.
    refine ⟨{u | ∃ n, u = List.replicate n ((), 0) ∨ u = List.replicate n ((), 0) ++ [((), 1)]},
      fun w => ⟨_, ⟨w.length, Or.inl rfl⟩, same _ _ (by simp)⟩, ?_⟩
    intro z hz t st
    have len : z.length = t.length + 1 ∧ 1 ≤ t.length := by
      generalize e : z.map Prod.fst = s at st
      obtain ⟨⟨rfl, rfl⟩, x, y⟩ := st
      have := congrArg List.length e
      simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at this ⊢
      omega
    obtain ⟨n, rfl | rfl⟩ := hz
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by simp at len; omega⟩
      refine ⟨List.replicate m ((), 0), [((), 0), ((), 0)], [((), 1)], [], ?_, ⟨rfl, rfl⟩,
        ⟨m, Or.inr (List.append_nil _)⟩, same _ _ (by simp at len ⊢; omega), ?_⟩
      · rw [List.replicate_add, List.append_nil]
        rfl
      · simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at len; omega⟩
      refine ⟨List.replicate m ((), 0), [((), 0), ((), 1)], [((), 1)], [], ?_, ⟨rfl, rfl⟩,
        ⟨m, Or.inr (List.append_nil _)⟩, same _ _ (by simp at len ⊢; omega), ?_⟩
      · rw [List.replicate_add, List.append_nil, List.append_assoc]
        rfl
      · simp
  · rintro ⟨c, hc⟩
    obtain ⟨w, v, hv, hne, hh⟩ := reach_of_subsingleton
      (R := fun l r : List Unit => l = [(), ()] ∧ r = [()]) ⟨rfl, rfl⟩ (by simp) (by simp) (c + 1)
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil v hne
    have h1 := hc w v hv z hz
    have h2 := hh z hz
    omega

/-- No algorithm decides if an observer with finitely many values follows a given system. -/
theorem not_computable_follows (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List (List ℕ × List ℕ) => (∀ p ∈ R, p.1 ≠ []) ∧
      ∃ (c : ℕ) (X : Set (List (ℕ × Fin (c + 1)))), Follows (listSystem R) X := by
  refine barrier_linear_lists berger _ (fun R hR hb => ⟨hR, ?_⟩) (fun R h => ?_)
  · obtain ⟨c, hc⟩ := hb
    obtain ⟨X, hX⟩ := (exists_certifies_iff (fun l r rule => hR _ rule) c).2 hc
    exact ⟨c, X, hX.follows⟩
  · obtain ⟨hR, c, X, hX⟩ := h
    refine ⟨((R.map fun p => p.2.length).sum + 1) ^ c, fun k w v d =>
      derives_le_of_follows (fun l r rule => ?_) hX (fun l r rule => hR _ rule) d⟩
    exact Nat.lt_succ_of_le
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun p : List ℕ × List ℕ => p.2.length) rule))

/-! ### Termination on cyclic words for terminating systems -/

/-- No algorithm that answers on each terminating system with two letters on each side of each rule separates the
match-bounded systems from the systems that do not terminate on cyclic words. -/
theorem no_separation_on_terminating (gk : InseparablePeriodic) :
    ¬ ∃ f : List ((ℕ × ℕ) × (ℕ × ℕ)) →. Bool, Partrec f ∧
      ∀ R, Terminates (pairSystem R) → ∃ b ∈ f R,
        (MatchBounded (pairSystem R) → b = true) ∧ (¬ TerminatesOnCycles (pairSystem R) → b = false) := by
  rintro ⟨f, hf, h⟩
  -- The systems of tile lists terminate, so the algorithm answers on each of them.
  choose g hg yes no using fun L => h (tileRules L) (terminates_tileRules L)
  have cg : Computable g := (hf.comp primrec_tileRules.to_comp).of_eq fun L => Part.eq_some_iff.mpr (hg L)
  refine gk ⟨fun L => g L = true, ⟨fun _ => inferInstance, cg.of_eq fun L => by simp⟩,
    fun L hL => yes L ((matchBounded_tileRules L).2 hL), fun L hL e => ?_⟩
  exact Bool.noConfusion (e.symm.trans (no L (not_terminatesOnCycles_tileRules hL)))

/-- Termination on cyclic words is undecidable for terminating systems with two letters on each side of each
rule. -/
theorem terminatesOnCycles_undecidableOn (gk : InseparablePeriodic) :
    UndecidableOn (fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => Terminates (pairSystem R))
      (fun R => TerminatesOnCycles (pairSystem R)) := by
  rintro ⟨f, hf, h⟩
  refine no_separation_on_terminating gk ⟨f, hf, fun R hR => ?_⟩
  obtain ⟨b, hb, e⟩ := h R hR
  beta_reduce at e
  refine ⟨b, hb, fun hm => e.2 ?_, fun hn => ?_⟩
  · rw [← listSystem_asLists] at hm ⊢
    exact terminatesOnCycles_of_matchBounded left_ne_nil_of_mem_asLists hm
  · rwa [← Bool.not_eq_true, e]

/-! ### Completeness for length-preserving systems over two letters -/

/-- The two sides of each coded rule have the same length. -/
theorem length_codedTileRules (L : List (ℕ × ℕ × ℕ × ℕ)) : ∀ p ∈ codedTileRules L, p.1.length = p.2.length := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  obtain ⟨h1, h2, h3, h4⟩ := (tileBound_spec L).2 q hq
  simp only [List.length_append, length_codeWord h1, length_codeWord h2, length_codeWord h3,
    length_codeWord h4]

/-- The test if both sides of each rule have the same length is primitive recursive. -/
theorem primrec_lengthPreserving :
    Primrec fun R : List (List Bool × List Bool) => decide (∀ p ∈ R, p.1.length = p.2.length) := by
  have test : Primrec₂ fun (_ : List (List Bool × List Bool)) (y : (List Bool × List Bool) × Bool) =>
      decide (y.1.1.length = y.1.2.length) && y.2 := by
    have p : Primrec fun z : List (List Bool × List Bool) × ((List Bool × List Bool) × Bool) => z.2.1 :=
      Primrec.fst.comp Primrec.snd
    exact Primrec.and.comp (Primrec.eq.comp (Primrec.list_length.comp (Primrec.fst.comp p))
      (Primrec.list_length.comp (Primrec.snd.comp p))) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr Primrec.id (Primrec.const true) test).of_eq fun R => ?_
  induction R with
  | nil => simp
  | cons p R ih =>
    simp only [id] at ih
    simp only [id, List.foldr_cons, ih, List.forall_mem_cons, Bool.decide_and]

/-- The match-bounded length-preserving systems over two letters are complete for the enumerable sets. -/
theorem matchBounded_complete_bool_length (berger : ∀ p : ℕ → Prop, REPred p → p ≤₀ fun L => ¬ TilesPlane L)
    (given : ComputablePred fun x : List (List Bool × List Bool) × ℕ =>
      MatchBoundedBy (fun l r => (l, r) ∈ x.1) x.2) :
    REPred (fun R : List (List Bool × List Bool) =>
      (∀ p ∈ R, p.1.length = p.2.length) ∧ MatchBounded fun l r => (l, r) ∈ R) ∧
    ∀ p : ℕ → Prop, REPred p → p ≤₀ fun R : List (List Bool × List Bool) =>
      (∀ q ∈ R, q.1.length = q.2.length) ∧ MatchBounded fun l r => (l, r) ∈ R := by
  constructor
  · obtain ⟨_, hb⟩ := given
    have both : ComputablePred fun x : List (List Bool × List Bool) × ℕ =>
        (∀ p ∈ x.1, p.1.length = p.2.length) ∧ MatchBoundedBy (fun l r => (l, r) ∈ x.1) x.2 :=
      ⟨fun _ => inferInstance, (Primrec.and.to_comp.comp
        (primrec_lengthPreserving.to_comp.comp Computable.fst) hb).of_eq fun _ => (Bool.decide_and _ _).symm⟩
    exact (rePred_exists_nat both).of_eq fun _ =>
      ⟨fun ⟨c, h, hc⟩ => ⟨h, c, hc⟩, fun ⟨h, c, hc⟩ => ⟨c, h, hc⟩⟩
  · exact fun p hp => (berger p hp).trans ⟨codedTileRules, primrec_codedTileRules.to_comp, fun L =>
      ⟨fun h => ⟨length_codedTileRules L, (matchBounded_codedTileRules L).2 h⟩,
        fun h => (matchBounded_codedTileRules L).1 h.2⟩⟩

end ObservationBoundary.Meta.MatchBounds
