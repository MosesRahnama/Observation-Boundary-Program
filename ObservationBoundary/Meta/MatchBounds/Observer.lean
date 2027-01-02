/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.TopHeights
import ObservationBoundary.Meta.MatchBounds.Overlaps

set_option autoImplicit false

/-!
# Match heights and finite observers

An observer reads each word with values at its letters. It certifies a system if after each step each new letter
has a larger value than some replaced letter. The match heights are at most the values of each certifying
observer with the values `0, …, c`, and they are values of such an observer themselves if `c` is a match bound
and no left side is empty. So a system without empty left sides is match-bounded exactly if some observer with
finitely many values certifies it. Top heights and change heights are values of certifying observers, so their
bounds are match bounds. For the system of a tile set each match bound `c` gives the bound `2 * c` for the
change heights.
-/

namespace ObservationBoundary.Meta.MatchBounds
open Relation

/-- A set of words with values certifies the system `R`. Each word has an observed copy. After a step at any place
of an observed word, some observed word has the new letters at this place, the same letters with the same values
elsewhere, and for each new letter a larger value than some replaced letter. -/
structure Certifies {α Q : Type*} [Preorder Q] (R : List α → List α → Prop) (X : Set (List (α × Q))) : Prop where
  start : ∀ w : List α, ∃ u ∈ X, u.map Prod.fst = w
  step : ∀ l r, R l r → ∀ x u y : List (α × Q), x ++ u ++ y ∈ X → u.map Prod.fst = l →
    ∃ v : List (α × Q), v.map Prod.fst = r ∧ x ++ v ++ y ∈ X ∧ ∀ b ∈ v, ∃ a ∈ u, a.2 < b.2

-- In the namespace `Certifies` the name `start` also denotes the word with all heights zero.
namespace Certifies
export ObservationBoundary.Meta.MatchBounds (start)
end Certifies

/-- A word that is related to a concatenation is a concatenation of related words. -/
theorem forall₂_append_split {β γ : Type*} {P : β → γ → Prop} (u v : List β) : ∀ {w : List γ},
    List.Forall₂ P (u ++ v) w → ∃ u' v', w = u' ++ v' ∧ List.Forall₂ P u u' ∧ List.Forall₂ P v v' := by
  induction u with
  | nil => intro w h; exact ⟨[], w, rfl, .nil, h⟩
  | cons a u ih =>
    intro w h
    rw [List.cons_append] at h
    obtain _ | ⟨hab, h'⟩ := h
    obtain ⟨u', v', rfl, h1, h2⟩ := ih h'
    exact ⟨_ :: u', v', rfl, .cons hab h1, h2⟩

/-- Each member of the second word is related to a member of the first word. -/
theorem forall₂_exists_left {β γ : Type*} {P : β → γ → Prop} {u : List β} {v : List γ}
    (h : List.Forall₂ P u v) : ∀ b ∈ v, ∃ a ∈ u, P a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- The match heights of a derivation are at most the values of a certifying observer. -/
theorem Certifies.above {α : Type*} {R : List α → List α → Prop} {c : ℕ} {X : Set (List (α × Fin (c + 1)))}
    (h : Certifies R X) {w : List α} {v : HWord α} (hv : ReflTransGen (MStep R) (start w) v) :
    ∃ u ∈ X, List.Forall₂ (fun a b => a.1 = b.1 ∧ a.2 ≤ (b.2 : ℕ)) v u := by
  induction hv with
  | refl =>
    obtain ⟨u, hu, rfl⟩ := h.start w
    refine ⟨u, hu, ?_⟩
    rw [MatchBounds.start, List.map_map, List.forall₂_map_left_iff]
    exact List.forall₂_same.2 fun b _ => ⟨rfl, Nat.zero_le _⟩
  | tail reach st ih =>
    obtain ⟨z, hz, f⟩ := ih
    obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
    obtain ⟨xu, y', rfl, hxu, hy⟩ := forall₂_append_split _ _ f
    obtain ⟨x', u', rfl, hx, hu⟩ := forall₂_append_split _ _ hxu
    have same : u'.map Prod.fst = u.map Prod.fst := by
      clear reach hz f hxu letters mem least
      induction hu with
      | nil => rfl
      | cons e _ ih => rw [List.map_cons, List.map_cons, ih, e.1]
    obtain ⟨v', rfl, hv', grow⟩ := h.step _ _ rule x' u' y' hz (same.trans letters)
    refine ⟨_, hv', List.rel_append (List.rel_append hx ?_) hy⟩
    rw [List.map_map, List.forall₂_map_left_iff]
    refine List.forall₂_same.2 fun b hb => ⟨rfl, ?_⟩
    obtain ⟨a', ha', lt⟩ := grow b hb
    obtain ⟨a, ha, -, le⟩ := forall₂_exists_left hu a' ha'
    exact Nat.succ_le_of_lt (((least _ (List.mem_map_of_mem ha)).trans le).trans_lt lt)

/-- A strictly increasing change of the values keeps a certifying observer. -/
theorem Certifies.map_values {α Q Q' : Type*} [Preorder Q] [Preorder Q'] {R : List α → List α → Prop}
    {X : Set (List (α × Q))} (h : Certifies R X) (f : Q → Q') (hf : ∀ p q, p < q → f p < f q) :
    Certifies R (List.map (Prod.map id f) '' X) := by
  have same : ∀ u : List (α × Q), (u.map (Prod.map id f)).map Prod.fst = u.map Prod.fst := fun u => by
    rw [List.map_map]
    rfl
  refine ⟨fun w => ?_, ?_⟩
  · obtain ⟨u, hu, e⟩ := h.start w
    exact ⟨_, Set.mem_image_of_mem _ hu, (same u).trans e⟩
  · rintro l r rule x u y ⟨z, hz, e⟩ letters
    obtain ⟨xu, y, rfl, e', rfl⟩ := List.map_eq_append_iff.1 e
    obtain ⟨x, u, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 e'
    obtain ⟨v, hv, hX, grow⟩ := h.step l r rule x u y hz ((same u).symm.trans letters)
    refine ⟨v.map (Prod.map id f), (same v).trans hv, ⟨_, hX, by simp only [List.map_append]⟩, fun b hb => ?_⟩
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    obtain ⟨a, ha, lt⟩ := grow b' hb'
    exact ⟨_, List.mem_map_of_mem ha, hf _ _ lt⟩

/-- An observer with a finite ordered set of values that certifies a system gives a match bound. -/
theorem matchBoundedBy_of_certifies {α Q : Type*} [Preorder Q] [Finite Q] {R : List α → List α → Prop}
    {X : Set (List (α × Q))} (h : Certifies R X) : MatchBoundedBy R (Nat.card Q - 1) := by
  intro w v hv a ha
  -- The number of the values below `q` is a strictly increasing function of `q`.
  have lt : ∀ q : Q, {p | p < q}.ncard < Nat.card Q - 1 + 1 := by
    intro q
    have : {p | p < q}.ncard < (Set.univ : Set Q).ncard :=
      Set.ncard_lt_ncard (Set.ssubset_univ_iff.2 fun e => lt_irrefl q (e ▸ Set.mem_univ q : q ∈ {p | p < q}))
        (Set.toFinite _)
    rw [Set.ncard_univ] at this
    omega
  have mono : ∀ p q : Q, p < q → (⟨_, lt p⟩ : Fin (Nat.card Q - 1 + 1)) < ⟨_, lt q⟩ := by
    intro p q hpq
    refine Fin.mk_lt_mk.2 (Set.ncard_lt_ncard ?_ (Set.toFinite _))
    exact ⟨fun s hs => lt_trans hs hpq, fun sub => lt_irrefl p (sub hpq)⟩
  obtain ⟨u, -, f⟩ := (h.map_values (fun q => ⟨_, lt q⟩) mono).above hv
  obtain ⟨b, -, -, le⟩ := forall₂_exists_left f.flip a ha
  exact le.trans (Nat.le_of_lt_succ b.2.2)

/-- The words that are reachable with heights from heights zero certify the system if the heights are at most `c`
and each new letter has a larger height than some replaced letter. -/
theorem certifies_of_steps {α : Type*} {R : List α → List α → Prop} {S : HWord α → HWord α → Prop} {c : ℕ}
    (hS : ∀ l r, R l r → ∀ x u y : HWord α, u.map Prod.fst = l →
      ∃ v : HWord α, v.map Prod.fst = r ∧ S (x ++ u ++ y) (x ++ v ++ y) ∧ ∀ b ∈ v, ∃ a ∈ u, a.2 < b.2)
    (hc : ∀ (w : List α) (v : HWord α), ReflTransGen S (start w) v → ∀ a ∈ v, a.2 ≤ c) :
    Certifies R {u : List (α × Fin (c + 1)) |
      ∃ w, ReflTransGen S (start w) (u.map (Prod.map id fun q : Fin (c + 1) => (q : ℕ)))} := by
  refine ⟨fun w => ⟨w.map fun a => (a, 0), ⟨w, ?_⟩, ?_⟩, ?_⟩
  · rw [List.map_map]
    exact ReflTransGen.refl
  · rw [List.map_map]
    exact List.map_id w
  · rintro l r rule x u y ⟨w, hw⟩ letters
    rw [List.map_append, List.map_append] at hw
    obtain ⟨v, hv, st, grow⟩ := hS l r rule (x.map (Prod.map id fun q : Fin (c + 1) => (q : ℕ)))
      (u.map (Prod.map id fun q : Fin (c + 1) => (q : ℕ))) (y.map (Prod.map id fun q : Fin (c + 1) => (q : ℕ)))
      (by rw [← letters, List.map_map]; rfl)
    have hw' := hw.tail st
    have small : ∀ b ∈ v, b.2 ≤ c := fun b hb => hc w _ hw' b (by simp [hb])
    -- The word `v` with its heights as values of the observer.
    obtain ⟨v, rfl⟩ : ∃ v' : List (α × Fin (c + 1)), v'.map (Prod.map id fun q : Fin (c + 1) => (q : ℕ)) = v := by
      refine ⟨v.map fun b => (b.1, ⟨min b.2 c, by omega⟩), ?_⟩
      rw [List.map_map]
      refine (List.map_congr_left fun b hb => ?_).trans (List.map_id v)
      exact Prod.ext rfl (min_eq_left (small b hb))
    refine ⟨v, ?_, ⟨w, by rwa [List.map_append, List.map_append]⟩, fun b hb => ?_⟩
    · rw [← hv, List.map_map]
      rfl
    · obtain ⟨a, ha, lt⟩ := grow _ (List.mem_map_of_mem hb)
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      exact ⟨a', ha', lt⟩

/-- A nonempty word with values in a linear order has a letter with the least value. -/
theorem exists_least_value {α Q : Type*} [LinearOrder Q] {u : List (α × Q)} (hu : u ≠ []) :
    ∃ a ∈ u, ∀ b ∈ u, a.2 ≤ b.2 := by
  classical
  obtain ⟨a, ha, h⟩ := u.toFinset.exists_min_image Prod.snd ((List.toFinset_nonempty_iff u).2 hu)
  exact ⟨a, List.mem_toFinset.1 ha, fun b hb => h b (List.mem_toFinset.2 hb)⟩

/-- Some observer with the values `0, …, c` certifies a system exactly if `c` is a match bound. -/
theorem exists_certifies_iff {α : Type*} {R : List α → List α → Prop} (hR : ∀ l r, R l r → l ≠ []) (c : ℕ) :
    (∃ X : Set (List (α × Fin (c + 1))), Certifies R X) ↔ MatchBoundedBy R c := by
  constructor
  · rintro ⟨X, h⟩
    have := matchBoundedBy_of_certifies h
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_sub_cancel] at this
  · intro hc
    refine ⟨_, certifies_of_steps (fun l r rule x u y letters => ?_) hc⟩
    have hu : u ≠ [] := fun e => hR l r rule (by rw [← letters, e, List.map_nil])
    obtain ⟨a, ha, least⟩ := exists_least_value hu
    refine ⟨r.map fun b => (b, a.2 + 1), by rw [List.map_map]; exact List.map_id r,
      MStep.mk rule x u y letters a.2 (List.mem_map_of_mem ha) fun n hn => ?_, fun b hb => ⟨a, ha, ?_⟩⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hn
      exact least b hb
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
      exact Nat.lt_succ_self _

/-- The match-bounded systems are the systems with a certifying observer with finitely many values. -/
theorem matchBounded_iff_certified {α : Type*} {R : List α → List α → Prop} (hR : ∀ l r, R l r → l ≠ []) :
    MatchBounded R ↔
      ∃ (Q : Type) (_ : Preorder Q) (_ : Finite Q) (X : Set (List (α × Q))), Certifies R X := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨X, h⟩ := (exists_certifies_iff hR c).2 hc
    exact ⟨Fin (c + 1), inferInstance, inferInstance, X, h⟩
  · rintro ⟨Q, _, _, X, h⟩
    exact ⟨_, matchBoundedBy_of_certifies h⟩

/-- The sum of the numbers `g ^ (c - value)` decreases if each new letter has a larger value than some replaced
letter and fewer than `g` letters are new. -/
theorem sum_pow_lt {α : Type*} {c g : ℕ} {u v : List (α × Fin (c + 1))} (hu : u ≠ []) (hv : v.length < g)
    (grow : ∀ b ∈ v, ∃ a ∈ u, a.2 < b.2) :
    (v.map fun a => g ^ (c - (a.2 : ℕ))).sum < (u.map fun a => g ^ (c - (a.2 : ℕ))).sum := by
  have g0 : 0 < g := (Nat.zero_le _).trans_lt hv
  obtain ⟨a, ha, least⟩ := exists_least_value hu
  have h1 : g ^ (c - (a.2 : ℕ)) ≤ (u.map fun a => g ^ (c - (a.2 : ℕ))).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : α × Fin (c + 1) => g ^ (c - (a.2 : ℕ))) ha)
  refine lt_of_lt_of_le ?_ h1
  have larger : ∀ b ∈ v, (a.2 : ℕ) < b.2 := fun b hb =>
    let ⟨a', ha', lt⟩ := grow b hb
    (least a' ha').trans_lt lt
  rcases v with _ | ⟨b, v⟩
  · simpa using pow_pos g0 _
  · have h2 : c - (a.2 : ℕ) = c - (a.2 + 1) + 1 := by
      have := larger b List.mem_cons_self
      have := b.2.2
      omega
    have h3 := List.sum_le_card_nsmul ((b :: v).map fun a => g ^ (c - (a.2 : ℕ))) (g ^ (c - (a.2 + 1 : ℕ))) (by
      intro n hn
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hn
      have := larger b' hb'
      exact Nat.pow_le_pow_right g0 (by omega))
    rw [List.length_map, smul_eq_mul] at h3
    rw [h2, pow_succ, mul_comm]
    exact h3.trans_lt (Nat.mul_lt_mul_of_pos_right hv (pow_pos g0 _))

/-- A certified system has derivations of linear length. -/
theorem derives_le_of_certifies {α : Type*} {R : List α → List α → Prop} {c g : ℕ}
    (hg : ∀ l r, R l r → r.length < g) {X : Set (List (α × Fin (c + 1)))} (h : Certifies R X)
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
    obtain ⟨z, hz, e, le⟩ := ih
    obtain ⟨rule, x, y⟩ := st
    obtain ⟨xu, y, rfl, e', rfl⟩ := List.map_eq_append_iff.1 e
    obtain ⟨x, u, rfl, rfl, hu⟩ := List.map_eq_append_iff.1 e'
    obtain ⟨v, rfl, hv, grow⟩ := h.step _ _ rule x u y hz hu
    refine ⟨_, hv, by simp only [List.map_append], ?_⟩
    have lt := sum_pow_lt (g := g) (fun e => hR _ _ rule (by rw [← hu, e, List.map_nil]))
      (by simpa using hg _ _ rule) grow
    simp only [List.map_append, List.sum_append] at le ⊢
    omega

/-- Top heights are the values of a certifying observer, so a bound for top heights is a match bound. -/
theorem matchBoundedBy_of_topBoundedBy {α : Type*} {R : List α → List α → Prop} {c : ℕ}
    (h : TopBoundedBy R c) : MatchBoundedBy R c := by
  -- A rule with an empty left side has no steps with heights, so it may be left out.
  let R' : List α → List α → Prop := fun l r => R l r ∧ l ≠ []
  have key : MatchBoundedBy R' c := by
    refine (exists_certifies_iff (fun l r rule => rule.2) c).1
      ⟨_, certifies_of_steps (S := TStep R) (fun l r rule x u y letters => ?_) h⟩
    obtain _ | ⟨⟨a, n⟩, u⟩ := u
    · exact absurd letters.symm rule.2
    · refine ⟨r.map fun b => (b, n + 1), by rw [List.map_map]; exact List.map_id r,
        TStep.mk rule.1 x a n u y letters, fun b hb => ⟨(a, n), List.mem_cons_self, ?_⟩⟩
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hb
      exact Nat.lt_succ_self n
  refine fun w v hv => key w v (hv.mono ?_)
  rintro _ _ ⟨rule, x, u, y, letters, m, mem, least⟩
  refine MStep.mk ⟨rule, ?_⟩ x u y letters m mem least
  rintro rfl
  rw [List.map_eq_nil_iff.1 letters] at mem
  simp at mem

/-- Change heights are the values of a certifying observer, so a bound for change heights is a match bound. -/
theorem matchBoundedBy_of_changeBoundedBy {α : Type*} {R : List α → List α → Prop}
    (len : ∀ l r, R l r → l.length = r.length) {c : ℕ} (h : ChangeBoundedBy R c) : MatchBoundedBy R c := by
  have key := matchBoundedBy_of_certifies (certifies_of_steps (R := R) (S := CStep R) (c := c)
    (fun l r rule x u y letters => ⟨r.zip (u.map fun a => a.2 + 1), ?_, CStep.mk rule (len l r rule) x u y letters,
      fun b hb => ?_⟩) h)
  · rwa [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_sub_cancel] at key
  · refine List.map_fst_zip (le_of_eq ?_)
    rw [List.length_map, ← len l r rule, ← letters, List.length_map]
  · obtain ⟨a, ha, e⟩ := List.mem_map.1 (List.of_mem_zip (a := b.1) (b := b.2) hb).2
    exact ⟨a, ha, by omega⟩

/-- No algorithm decides for a terminating system with two letters on each side of each rule if an observer with
finitely many values certifies it. -/
theorem certified_undecidableOn (berger : ¬ ComputablePred TilesPlane) :
    UndecidableOn (fun R : List ((ℕ × ℕ) × (ℕ × ℕ)) => Terminates (pairSystem R))
      (fun R => ∃ (c : ℕ) (X : Set (List (ℕ × Fin (c + 1)))), Certifies (pairSystem R) X) := by
  rintro ⟨f, hf, h⟩
  refine matchBounded_undecidableOn_two berger ⟨f, hf, fun R hR => ?_⟩
  obtain ⟨b, hb, e⟩ := h R hR
  refine ⟨b, hb, e.trans (exists_congr fun c => exists_certifies_iff ?_ c)⟩
  rintro _ _ ⟨p, -, rfl, -⟩
  simp

/-- For the system of a tile set each match bound `c` gives the bound `2 * c` for the change heights. -/
theorem changeBoundedBy_of_matchBoundedBy {V H : Type*} {W : Set (Tile V H)} {c : ℕ}
    (h : MatchBoundedBy (TileRule W) c) : ChangeBoundedBy (TileRule W) (2 * c) := by
  refine changeBoundedBy_of_square fun ⟨f, h1, h2, h3⟩ => (matchBoundedBy_iff W c).1 h ?_
  -- The square contains the triangle with its right angle at the lower right cell of the square.
  have key : ∀ i j : ℤ, (i, j) ∈ triangle (c + 1) → (i + c, j + c) ∈ square (c + 1) := by
    rintro i j ⟨a, b, d⟩
    simp only at a b d
    push_cast at d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> push_cast <;> omega
  refine ⟨fun i j => f (i + c) (j + c), fun i j a => h1 _ _ (key i j a), fun i j a b => ?_, fun i j a b => ?_⟩
  · have b' := key _ _ b
    rw [add_right_comm] at b'
    beta_reduce
    rw [h2 _ _ (key i j a) b', add_right_comm j]
  · have b' := key _ _ b
    rw [add_right_comm] at b'
    beta_reduce
    rw [h3 _ _ (key i j a) b', add_right_comm i]

end ObservationBoundary.Meta.MatchBounds
