/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.LetterLevels

set_option autoImplicit false

/-!
# Decidable cases of match-boundedness

The test starts with the list of all letters of the rules. Each round keeps the letters of the right sides of
the rules whose left sides have only letters of the present list. After more rounds than letters the list is
empty exactly if some level of the system is empty. So the test decides match-boundedness if all left sides have
length one, if all right sides have length at most one, and if at most one letter occurs.
-/

namespace ObservationBoundary.Meta.MatchBounds
open Relation

/-! ### The test -/

/-- The letters of the rules. -/
def ruleLetters (R : List (List ℕ × List ℕ)) : List ℕ := R.flatMap fun p => p.1 ++ p.2

/-- The letters of the right sides of the rules whose left sides have only letters of `S`. -/
def nextLetters (R : List (List ℕ × List ℕ)) (S : List ℕ) : List ℕ :=
  R.flatMap fun p => if ∀ b ∈ p.1, b ∈ S then p.2 else []

/-- The letters after `k` rounds. -/
def roundLetters (R : List (List ℕ × List ℕ)) (k : ℕ) : List ℕ := (nextLetters R)^[k] (ruleLetters R)

theorem mem_nextLetters {R : List (List ℕ × List ℕ)} {S : List ℕ} {a : ℕ} :
    a ∈ nextLetters R S ↔ ∃ p ∈ R, (∀ b ∈ p.1, b ∈ S) ∧ a ∈ p.2 := by
  rw [nextLetters, List.mem_flatMap]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  split_ifs with h
  · exact (and_iff_right h).symm
  · simp [h]

theorem roundLetters_succ (R : List (List ℕ × List ℕ)) (k : ℕ) :
    roundLetters R (k + 1) = nextLetters R (roundLetters R k) :=
  Function.iterate_succ_apply' _ _ _

theorem left_mem_ruleLetters {R : List (List ℕ × List ℕ)} {p : List ℕ × List ℕ} (hp : p ∈ R) {a : ℕ}
    (ha : a ∈ p.1) : a ∈ ruleLetters R :=
  List.mem_flatMap.2 ⟨p, hp, List.mem_append_left _ ha⟩

theorem right_mem_ruleLetters {R : List (List ℕ × List ℕ)} {p : List ℕ × List ℕ} (hp : p ∈ R) {a : ℕ}
    (ha : a ∈ p.2) : a ∈ ruleLetters R :=
  List.mem_flatMap.2 ⟨p, hp, List.mem_append_right _ ha⟩

/-! ### The rounds and the levels -/

/-- The letters of the rules in the level `k` stay in the list for `k` rounds. -/
theorem mem_roundLetters_of_level {R : List (List ℕ × List ℕ)} : ∀ k, ∀ a ∈ ruleLetters R,
    a ∈ level (listSystem R) k → a ∈ roundLetters R k
  | 0, _, ha, _ => ha
  | k + 1, a, _, ⟨l, r, rule, hl, har⟩ => by
    rw [roundLetters_succ, mem_nextLetters]
    exact ⟨(l, r), rule, fun b hb => mem_roundLetters_of_level k b (left_mem_ruleLetters rule hb) (hl b hb), har⟩

/-- The system over the finite alphabet of the letters of its rules. -/
def ownSystem (R : List (List ℕ × List ℕ)) :
    List {a // a ∈ ruleLetters R} → List {a // a ∈ ruleLetters R} → Prop :=
  fun l r => listSystem R (l.map Subtype.val) (r.map Subtype.val)

/-- The letters after `k` rounds lie in the level `k` of the system over its own letters. -/
theorem mem_level_of_roundLetters {R : List (List ℕ × List ℕ)} : ∀ k, ∀ a ∈ roundLetters R k,
    ∃ h : a ∈ ruleLetters R, (⟨a, h⟩ : {a // a ∈ ruleLetters R}) ∈ level (ownSystem R) k
  | 0, _, ha => ⟨ha, Set.mem_univ _⟩
  | k + 1, a, ha => by
    rw [roundLetters_succ, mem_nextLetters] at ha
    obtain ⟨⟨l, r⟩, rule, hl, har⟩ := ha
    have word : ∀ s : List ℕ, (∀ b ∈ s, b ∈ ruleLetters R) →
        ∃ s' : List {a // a ∈ ruleLetters R}, s'.map Subtype.val = s := fun s hs =>
      ⟨s.attach.map fun b => ⟨b.1, hs b.1 b.2⟩, by simp⟩
    obtain ⟨l', rfl⟩ := word l fun b hb => left_mem_ruleLetters rule hb
    obtain ⟨r', rfl⟩ := word r fun b hb => right_mem_ruleLetters rule hb
    refine ⟨right_mem_ruleLetters rule har, l', r', rule, fun b hb => ?_, ?_⟩
    · exact (mem_level_of_roundLetters k b.1 (hl b.1 (List.mem_map_of_mem hb))).2
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 har
      exact hb

/-! ### Computability -/

theorem primrec_forall_mem : Primrec fun x : List ℕ × List ℕ => decide (∀ b ∈ x.1, b ∈ x.2) := by
  have test : Primrec₂ fun (x : List ℕ × List ℕ) (y : ℕ × Bool) =>
      decide (x.2.idxOf y.1 < x.2.length) && y.2 := by
    have s : Primrec fun z : (List ℕ × List ℕ) × (ℕ × Bool) => z.1.2 := Primrec.snd.comp Primrec.fst
    have b : Primrec fun z : (List ℕ × List ℕ) × (ℕ × Bool) => z.2.1 := Primrec.fst.comp Primrec.snd
    have t : Primrec fun z : (List ℕ × List ℕ) × (ℕ × Bool) => z.2.2 := Primrec.snd.comp Primrec.snd
    exact Primrec.and.comp (Primrec.nat_lt.comp (Primrec.list_idxOf.comp b s) (Primrec.list_length.comp s)) t
  refine (Primrec.list_foldr Primrec.fst (Primrec.const true) test).of_eq fun x => ?_
  obtain ⟨l, s⟩ := x
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.idxOf_lt_length_iff] at ih
    simp only [List.foldr_cons, List.idxOf_lt_length_iff, ih, List.forall_mem_cons, Bool.decide_and]

theorem primrec_ruleLetters : Primrec ruleLetters := by
  have p : Primrec fun x : List (List ℕ × List ℕ) × (List ℕ × List ℕ) => x.2 := Primrec.snd
  exact Primrec.list_flatMap Primrec.id
    (Primrec.list_append.comp (Primrec.fst.comp p) (Primrec.snd.comp p)).to₂

theorem primrec_nextLetters : Primrec₂ nextLetters := by
  have p : Primrec fun x : (List (List ℕ × List ℕ) × List ℕ) × (List ℕ × List ℕ) => x.2 := Primrec.snd
  have s : Primrec fun x : (List (List ℕ × List ℕ) × List ℕ) × (List ℕ × List ℕ) => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have inside : PrimrecPred fun x : (List (List ℕ × List ℕ) × List ℕ) × (List ℕ × List ℕ) =>
      ∀ b ∈ x.2.1, b ∈ x.1.2 := primrec_forall_mem.comp ((Primrec.fst.comp p).pair s)
  exact Primrec.list_flatMap Primrec.fst
    (Primrec.ite inside (Primrec.snd.comp p) (Primrec.const ([] : List ℕ))).to₂

/-! ### The decision -/

/-- Match-boundedness is decidable for the systems in which all left sides have length one, all right sides have
length at most one, or at most one letter occurs. -/
theorem matchBounded_decidableOn :
    ∃ Q : List (List ℕ × List ℕ) → Prop, ComputablePred Q ∧ ∀ R, (∀ p ∈ R, p.1 ≠ []) →
      ((∀ p ∈ R, p.1.length = 1) ∨ (∀ p ∈ R, p.2.length ≤ 1) ∨ ∃ a, ∀ p ∈ R, ∀ b ∈ p.1 ++ p.2, b = a) →
      (Q R ↔ MatchBounded (listSystem R)) := by
  refine ⟨fun R => roundLetters R ((ruleLetters R).length + 1) = [], ⟨fun _ => inferInstance, ?_⟩,
    fun R h0 h => ⟨fun he => ?_, fun hb => ?_⟩⟩
  · have rounds : Primrec fun R : List (List ℕ × List ℕ) => roundLetters R ((ruleLetters R).length + 1) :=
      Primrec.nat_iterate (Primrec.succ.comp (Primrec.list_length.comp primrec_ruleLetters))
        primrec_ruleLetters primrec_nextLetters
    exact (Primrec.eq.comp rounds (Primrec.const [])).to_comp
  · refine ⟨_, matchBoundedBy_of_level (c := (ruleLetters R).length)
      (Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_)⟩
    have own : a ∈ ruleLetters R := by
      obtain ⟨l, r, rule, -, har⟩ := ha
      exact right_mem_ruleLetters rule har
    have key := mem_roundLetters_of_level _ a own ha
    rw [he] at key
    simp at key
  · have own : MatchBounded (ownSystem R) :=
      hb.imp fun c hc => MatchBoundedBy.of_map Subtype.val (fun _ _ h => h) hc
    have left : ∀ l r, ownSystem R l r → l ≠ [] := by
      rintro _ r rule rfl
      exact h0 _ rule rfl
    have cases3 : (∀ l r, ownSystem R l r → l.length = 1) ∨ (∀ l r, ownSystem R l r → r.length ≤ 1) ∨
        Subsingleton {a // a ∈ ruleLetters R} := by
      rcases h with h | h | ⟨a, h⟩
      · exact Or.inl fun l r rule => by simpa using h _ rule
      · exact Or.inr (Or.inl fun l r rule => by simpa using h _ rule)
      · have same : ∀ x ∈ ruleLetters R, x = a := by
          intro x hx
          obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
          exact h p hp x hx
        exact Or.inr (Or.inr ⟨fun x y => Subtype.ext ((same _ x.2).trans (same _ y.2).symm)⟩)
    have crit := (matchBounded_iff_level left cases3).1 own
    have card : Nat.card {a // a ∈ ruleLetters R} ≤ (ruleLetters R).length + 1 := by
      rw [Nat.subtype_card (ruleLetters R).toFinset fun _ => List.mem_toFinset]
      exact (List.toFinset_card_le _).trans (Nat.le_succ _)
    by_contra hne
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨_, key⟩ := mem_level_of_roundLetters _ a ha
    have key := level_le _ card key
    rw [crit] at key
    exact key

end ObservationBoundary.Meta.MatchBounds
