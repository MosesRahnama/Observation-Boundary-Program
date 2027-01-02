/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.TileSystems
import Mathlib.Data.Set.Card

set_option autoImplicit false

/-!
# A decidable criterion for match-boundedness

The set `level R k` contains all letters for `k = 0`. For `k + 1` it contains the letters in the right
sides of the rules whose left sides have only letters of `level R k`. A letter with height `k` is always in
`level R k`. So an empty level gives a match bound. The criterion is exact if all left sides have length
one, if all right sides have length at most one, and if the alphabet has at most one letter.
-/

namespace ObservationBoundary.Meta.MatchBounds

open Relation

variable {α : Type*}

/-- The letters that pass the test for the height `k`. -/
def level (R : List α → List α → Prop) : ℕ → Set α
  | 0 => Set.univ
  | k + 1 => {a | ∃ l r, R l r ∧ (∀ b ∈ l, b ∈ level R k) ∧ a ∈ r}

theorem level_anti (R : List α → List α → Prop) : ∀ k, level R (k + 1) ⊆ level R k
  | 0 => Set.subset_univ _
  | k + 1 => by
    rintro a ⟨l, r, h, hl, ha⟩
    exact ⟨l, r, h, fun b hb => level_anti R k (hl b hb), ha⟩

theorem level_le (R : List α → List α → Prop) {j k : ℕ} (h : j ≤ k) : level R k ⊆ level R j :=
  antitone_nat_of_succ_le (level_anti R) h

/-- Every letter in a derivation from heights zero passes the test for its height. -/
theorem mem_level_of_height {R : List α → List α → Prop} {w : List α} {v : HWord α}
    (hv : ReflTransGen (MStep R) (start w) v) : ∀ z ∈ v, z.1 ∈ level R z.2 := by
  induction hv with
  | refl =>
    intro z hz
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
    exact Set.mem_univ _
  | tail _hv st ih =>
    obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
    rename_i l r
    intro z hz
    rw [List.mem_append, List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · exact ih z (by simp [hz])
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
      refine ⟨l, r, rule, fun b hb => ?_, ha⟩
      rw [← letters] at hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      exact level_le R (least c.2 (List.mem_map_of_mem hc)) (ih c (by simp [hc]))
    · exact ih z (by simp [hz])

/-- An empty level gives a match bound. -/
theorem matchBoundedBy_of_level {R : List α → List α → Prop} {c : ℕ} (h : level R (c + 1) = ∅) :
    MatchBoundedBy R c := by
  intro w v hv z hz
  by_contra hlt
  have key := level_le R (Nat.succ_le_of_lt (not_le.1 hlt)) (mem_level_of_height hv z hz)
  rw [h] at key
  exact key

theorem level_const {R : List α → List α → Prop} {n : ℕ} (h : level R (n + 1) = level R n) :
    ∀ m, level R (n + m) = level R n
  | 0 => rfl
  | m + 1 => by
    have ih := level_const h m
    have e : level R (n + (m + 1)) = {a | ∃ l r, R l r ∧ (∀ b ∈ l, b ∈ level R (n + m)) ∧ a ∈ r} := rfl
    rw [e, ih]
    exact h

/-- For a finite alphabet it suffices to test the level whose number is the size of the alphabet. -/
theorem level_card_eq_empty_iff [Finite α] (R : List α → List α → Prop) :
    level R (Nat.card α) = ∅ ↔ ∃ k, level R k = ∅ := by
  classical
  refine ⟨fun h => ⟨_, h⟩, fun h => ?_⟩
  have hk := Nat.find_spec h
  set k := Nat.find h with hkdef
  have low : ∀ n < k, level R n ≠ ∅ := fun n hn => Nat.find_min h hn
  have size : ∀ n ≤ k, (level R n).ncard + n ≤ Nat.card α := by
    intro n
    induction n with
    | zero => intro _; simp [level, Set.ncard_univ]
    | succ n ih =>
      intro hn
      have hne : level R (n + 1) ≠ level R n := by
        intro e
        have c := level_const e (k - n)
        rw [Nat.add_sub_cancel' (by omega), hk] at c
        exact low n (by omega) c.symm
      have lt := Set.ncard_lt_ncard ((level_anti R n).ssubset_of_ne hne) (Set.toFinite _)
      have := ih (by omega)
      omega
  have hle : k ≤ Nat.card α := by
    have := size k le_rfl
    omega
  have := level_le R hle
  rw [hk] at this
  exact Set.subset_empty_iff.1 this

/-- A step stays a step inside a longer word. -/
theorem MStep.context {R : List α → List α → Prop} {u v : HWord α} (st : MStep R u v) (p q : HWord α) :
    MStep R (p ++ u ++ q) (p ++ v ++ q) := by
  obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
  have := MStep.mk rule (p ++ x) u (y ++ q) letters m mem least
  simpa [List.append_assoc] using this

theorem reach_context {R : List α → List α → Prop} {u v : HWord α} (h : ReflTransGen (MStep R) u v)
    (p q : HWord α) : ReflTransGen (MStep R) (p ++ u ++ q) (p ++ v ++ q) :=
  ReflTransGen.lift (fun u => p ++ u ++ q) (fun _ _ st => st.context p q) h

theorem reach_append {R : List α → List α → Prop} {u u' v v' : HWord α} (h : ReflTransGen (MStep R) u u')
    (h' : ReflTransGen (MStep R) v v') : ReflTransGen (MStep R) (u ++ v) (u' ++ v') := by
  have a := reach_context h [] v
  have b := reach_context h' u' []
  simp only [List.nil_append, List.append_nil] at a b
  exact a.trans b

theorem start_append (w w' : List α) : start (w ++ w') = start w ++ start w' := by simp [start]

theorem exists_least (l : List ℕ) (h : l ≠ []) : ∃ m ∈ l, ∀ n ∈ l, m ≤ n := by
  obtain ⟨m, hm, hl⟩ := l.toFinset.exists_min_image id (by simpa [List.toFinset_nonempty_iff] using h)
  exact ⟨m, List.mem_toFinset.1 hm, fun n hn => hl n (List.mem_toFinset.2 hn)⟩

/-- With left sides of length one, each letter of a level appears with the height of this level. -/
theorem reach_of_single {R : List α → List α → Prop} (h1 : ∀ l r, R l r → l.length = 1) :
    ∀ k, ∀ a ∈ level R k, ∃ w v, ReflTransGen (MStep R) (start w) v ∧ ∃ h, k ≤ h ∧ (a, h) ∈ v
  | 0, a, _ => ⟨[a], _, ReflTransGen.refl, 0, le_rfl, by simp [start]⟩
  | k + 1, a, ha => by
    obtain ⟨l, r, rule, hl, har⟩ := ha
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (h1 l r rule)
    obtain ⟨w, v, hv, h, hk, hm⟩ := reach_of_single h1 k b (hl b (by simp))
    obtain ⟨x, y, rfl⟩ := List.append_of_mem hm
    have st := MStep.mk rule x [(b, h)] y rfl h (by simp) (by simp)
    refine ⟨w, _, hv.tail (by simpa using st), h + 1, by omega, ?_⟩
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem har))

/-- With right sides of length at most one, each letter of a level is reached alone with the height of this
level. -/
theorem reach_of_short {R : List α → List α → Prop} (h0 : ∀ l r, R l r → l ≠ [])
    (h1 : ∀ l r, R l r → r.length ≤ 1) :
    ∀ k, ∀ a ∈ level R k, ∃ w h, k ≤ h ∧ ReflTransGen (MStep R) (start w) [(a, h)]
  | 0, a, _ => ⟨[a], 0, le_rfl, ReflTransGen.refl⟩
  | k + 1, a, ha => by
    obtain ⟨l, r, rule, hl, har⟩ := ha
    have hr : r = [a] := by
      match r, h1 l r rule, har with
      | [b], _, h => rw [List.mem_singleton.1 h]
    subst hr
    have all : ∀ l : List α, (∀ b ∈ l, b ∈ level R k) → ∃ w u, ReflTransGen (MStep R) (start w) u ∧
        u.map Prod.fst = l ∧ ∀ z ∈ u, k ≤ z.2 := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], [], ReflTransGen.refl, rfl, by simp⟩
      | cons b l ih =>
        intro hb
        obtain ⟨w, u, hu, e, hk⟩ := ih fun c hc => hb c (List.mem_cons_of_mem _ hc)
        obtain ⟨w', h, hh, hw'⟩ := reach_of_short h0 h1 k b (hb b List.mem_cons_self)
        refine ⟨w' ++ w, [(b, h)] ++ u, ?_, by simp [e], ?_⟩
        · rw [start_append]
          exact reach_append hw' hu
        · intro z hz
          rcases List.mem_append.1 hz with hz | hz
          · rw [List.mem_singleton.1 hz]
            exact hh
          · exact hk z hz
    obtain ⟨w, u, hu, e, hk⟩ := all l hl
    have hne : u.map Prod.snd ≠ [] := by
      intro h
      have : u = [] := by simpa using h
      rw [this] at e
      exact h0 l _ rule (by simpa using e.symm)
    obtain ⟨m, mem, least⟩ := exists_least _ hne
    have st := MStep.mk rule [] u [] e m mem least
    refine ⟨w, m + 1, ?_, hu.tail (by simpa using st)⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 mem
    exact Nat.succ_le_succ (hk z hz)

theorem reach_blocks {R : List α → List α → Prop} {l r : List α} (rule : R l r) (hl : l ≠ []) (h : ℕ) :
    ∀ q : ℕ, ReflTransGen (MStep R) ((List.replicate q (l.map fun a => (a, h))).flatten)
      ((List.replicate q (r.map fun a => (a, h + 1))).flatten)
  | 0 => ReflTransGen.refl
  | q + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
    refine reach_append (ReflTransGen.single ?_) (reach_blocks rule hl h q)
    obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    have st := MStep.mk rule [] ((b :: l').map fun a => (a, h)) [] (by simp [Function.comp_def]) h (by simp)
      (by simp)
    simpa using st

/-- Over one letter each height is reached by all letters of a word, if a right side is nonempty. -/
theorem reach_of_subsingleton [Subsingleton α] {R : List α → List α → Prop} {l r : List α} (rule : R l r)
    (hl : l ≠ []) (hr : r ≠ []) :
    ∀ h : ℕ, ∃ w v, ReflTransGen (MStep R) (start w) v ∧ v ≠ [] ∧ ∀ z ∈ v, z.2 = h
  | 0 => by
    refine ⟨l, start l, ReflTransGen.refl, by simpa [start] using hl, ?_⟩
    intro z hz
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz
    rfl
  | h + 1 => by
    obtain ⟨w, v, hv, hne, hh⟩ := reach_of_subsingleton rule hl hr h
    have copies : ∀ m : ℕ, ReflTransGen (MStep R) (start (List.replicate m w).flatten)
        (List.replicate m v).flatten := by
      intro m
      induction m with
      | zero => exact ReflTransGen.refl
      | succ m ih =>
        rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons, start_append]
        exact reach_append hv ih
    have e : (List.replicate l.length v).flatten = (List.replicate v.length (l.map fun a => (a, h))).flatten := by
      refine List.ext_getElem (by simp [Nat.mul_comm]) ?_
      intro i h1 h2
      refine Prod.ext (Subsingleton.elim _ _) ?_
      have a1 := List.getElem_mem h1
      have a2 := List.getElem_mem h2
      simp only [List.mem_flatten, List.mem_replicate] at a1 a2
      obtain ⟨s, ⟨-, rfl⟩, hs⟩ := a1
      obtain ⟨s', ⟨-, rfl⟩, hs'⟩ := a2
      obtain ⟨b, -, hb⟩ := List.mem_map.1 hs'
      rw [hh _ hs, ← hb]
    refine ⟨_, _, (copies l.length).trans (e ▸ reach_blocks rule hl h v.length), ?_, ?_⟩
    · intro hnil
      obtain ⟨z, v', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨b, r', rfl⟩ := List.exists_cons_of_ne_nil hr
      simp [List.replicate_succ] at hnil
    · intro z hz
      simp only [List.mem_flatten, List.mem_replicate] at hz
      obtain ⟨s, ⟨-, rfl⟩, hs⟩ := hz
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hs
      rfl

/-- The criterion is exact in three cases: all left sides have length one, all right sides have length at
most one, or the alphabet has at most one letter. -/
theorem matchBounded_iff_level [Finite α] {R : List α → List α → Prop} (h0 : ∀ l r, R l r → l ≠ [])
    (h : (∀ l r, R l r → l.length = 1) ∨ (∀ l r, R l r → r.length ≤ 1) ∨ Subsingleton α) :
    MatchBounded R ↔ level R (Nat.card α) = ∅ := by
  constructor
  · rintro ⟨c, hc⟩
    rw [level_card_eq_empty_iff]
    by_contra hn
    push_neg at hn
    obtain ⟨a, ha⟩ := hn (c + 1)
    rcases h with h | h | h
    · obtain ⟨w, v, hv, k, hk, hm⟩ := reach_of_single h _ a ha
      have := hc w v hv _ hm
      simp only at this
      omega
    · obtain ⟨w, k, hk, hv⟩ := reach_of_short h0 h _ a ha
      have := hc w _ hv (a, k) (by simp)
      simp only at this
      omega
    · obtain ⟨l, r, rule, -, har⟩ := ha
      obtain ⟨w, v, hv, hne, hh⟩ := reach_of_subsingleton rule (h0 l r rule) (List.ne_nil_of_mem har) (c + 1)
      obtain ⟨z, v', rfl⟩ := List.exists_cons_of_ne_nil hne
      have := hc w _ hv z List.mem_cons_self
      rw [hh z List.mem_cons_self] at this
      omega
  · intro he
    refine ⟨Nat.card α, matchBoundedBy_of_level ?_⟩
    have := level_anti R (Nat.card α)
    rw [he] at this
    exact Set.subset_empty_iff.1 this

end ObservationBoundary.Meta.MatchBounds
