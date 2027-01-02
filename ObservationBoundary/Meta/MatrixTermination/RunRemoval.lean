/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.QueueMachineHalting
import ObservationBoundary.Meta.MatrixTermination.RunCells
import ObservationBoundary.Meta.MatrixTermination.ArcticStringRemoval
import ObservationBoundary.Meta.MatrixTermination.StringRewritingReduction

set_option autoImplicit false

/-!
# One fixed string rewriting system and the removal of one rule

There is one finite string rewriting system `rs`, closed under the exchange of the two sides of a rule, with the
following property. No algorithm decides for a rule `l → r` with sides of the same length if a matrix
interpretation of some dimension orients the rules of `rs` weakly and the rule `l → r` strictly. The same holds
for every property of rules that follows from a monotone matrix interpretation over the natural numbers with the
entries zero and one, and that excludes a conversion between `l` and `r`. Termination relative to `rs` is such a
property by `UnitRemoval.relTerminates` in `RunPolynomial.lean` and `not_relTerminates_of_conv` in this file. The
theorem has no hypothesis about another undecidable problem.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Conversions -/

/-- The conversion relation of a string rewriting system. -/
def StrConv (rs : List (List ℕ × List ℕ)) : List ℕ → List ℕ → Prop := Relation.EqvGen (StrStep rs)

theorem StrStep.context {rs : List (List ℕ × List ℕ)} {u v : List ℕ} (h : StrStep rs u v) (x y : List ℕ) :
    StrStep rs (x ++ (u ++ y)) (x ++ (v ++ y)) := by
  obtain ⟨x', y', ρ, hρ, rfl, rfl⟩ := h
  exact ⟨x ++ x', y' ++ y, ρ, hρ, by simp only [List.append_assoc], by simp only [List.append_assoc]⟩

theorem StrConv.context {rs : List (List ℕ × List ℕ)} {u v : List ℕ} (h : StrConv rs u v) (x y : List ℕ) :
    StrConv rs (x ++ (u ++ y)) (x ++ (v ++ y)) := by
  induction h with
  | rel u v h => exact .rel _ _ (h.context x y)
  | refl u => exact .refl _
  | symm u v _ ih => exact ih.symm
  | trans u v t _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2

/-- The rules and the rules with exchanged sides. -/
def both (E : List (List ℕ × List ℕ)) : List (List ℕ × List ℕ) := E.flatMap fun e => [e, e.swap]

theorem mem_both {E : List (List ℕ × List ℕ)} {ρ : List ℕ × List ℕ} :
    ρ ∈ both E ↔ ρ ∈ E ∨ ρ.swap ∈ E := by
  constructor
  · intro h
    obtain ⟨e, he, h⟩ := List.mem_flatMap.1 h
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl he
    · rw [List.mem_singleton.1 h]
      exact Or.inr he
  · rintro (h | h)
    · exact List.mem_flatMap.2 ⟨ρ, h, List.mem_cons_self⟩
    · exact List.mem_flatMap.2 ⟨ρ.swap, h, List.mem_cons_of_mem _ (by simp)⟩

theorem StrConv.append {rs : List (List ℕ × List ℕ)} {u u' v v' : List ℕ} (h1 : StrConv rs u u')
    (h2 : StrConv rs v v') : StrConv rs (u ++ v) (u' ++ v') := by
  have e1 : StrConv rs (u ++ v) (u' ++ v) := h1.context [] v
  have e2 : StrConv rs (u' ++ v) (u' ++ v') := by
    have h3 := h2.context (rs := rs) u' []
    rwa [List.append_nil, List.append_nil] at h3
  exact e1.trans _ _ _ e2

/-- The monoid of the words modulo the conversions. -/
def convCon (rs : List (List ℕ × List ℕ)) : Con (FreeMonoid ℕ) where
  r := StrConv rs
  iseqv := Relation.EqvGen.is_equivalence _
  mul' := fun h1 h2 => StrConv.append h1 h2

theorem valW_conv (rs : List (List ℕ × List ℕ)) (w : List ℕ) :
    valW (fun a => ((FreeMonoid.of a : FreeMonoid ℕ) : (convCon rs).Quotient)) w =
      ((FreeMonoid.ofList w : FreeMonoid ℕ) : (convCon rs).Quotient) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [valW_cons, ih, ← Con.coe_mul]
    rfl

/-! ## The separation -/

/-- The word before the last letter leads from the start cell to a marked cell. The two sides of the rule differ in
the last letter only. -/
def CellSys.Sep (S : CellSys) (ρ : List ℕ × List ℕ) : Prop :=
  ∃ u, Ord u ∧ ρ = (2 :: (u ++ [5]), 2 :: (u ++ [6])) ∧ S.At (S.path u S.start)

/-- The separation. One finite system `rs` is closed under the exchange of the sides, and a primitive
recursive map gives a rule for each number. No computable function is `false` for the rules that a finite system
of cells separates and `true` for the rules with convertible sides. All letters are in a finite list. -/
theorem exists_separating_system : ∃ (rs : List (List ℕ × List ℕ)) (pr : ℕ → List ℕ × List ℕ) (Γ : List ℕ),
    (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧ Primrec pr ∧
      (∀ n, (pr n).1 ≠ [] ∧ (pr n).1.length = (pr n).2.length) ∧
        ((∀ ρ ∈ rs, ∀ s ∈ ρ.1 ++ ρ.2, s ∈ Γ) ∧ ∀ n, ∀ s ∈ (pr n).1 ++ (pr n).2, s ∈ Γ) ∧
          ¬ ∃ f : ℕ → Bool, Computable f ∧ ∀ n,
            ((∃ S : CellSys, (∀ ρ ∈ rs, S.Same ρ.1 ρ.2) ∧ S.Sep (pr n)) → f n = false) ∧
              (StrConv rs (pr n).1 (pr n).2 → f n = true) := by
  obtain ⟨Q, A, hQ, hA, M, q₀, z₀, z₁, nm, w, hz, hz₀, hz₁, hnm, hw, hne, hsep⟩ := exists_queue_machine
  obtain ⟨nq, hnq⟩ : ∃ nq : Q → ℕ, Function.Injective nq := by
    obtain ⟨n, ⟨e⟩⟩ := hQ.exists_equiv_fin
    exact ⟨fun q => e q, fun a b hab => e.injective (Fin.ext hab)⟩
  haveI := Fintype.ofFinite Q
  haveI := Fintype.ofFinite A
  let Ql : List Q := Finset.univ.toList
  let Al : List A := Finset.univ.toList
  have mQ : ∀ q, q ∈ Ql := fun q => Finset.mem_toList.2 (Finset.mem_univ q)
  have mA : ∀ b, b ∈ Al := fun b => Finset.mem_toList.2 (Finset.mem_univ b)
  let E := sysEqs M nq nm z₀ z₁ q₀ Ql Al
  let pr : ℕ → List ℕ × List ℕ := fun n => (probe ((w n).map nm) 5, probe ((w n).map nm) 6)
  let Γ : List ℕ := ((both E).flatMap fun ρ => ρ.1 ++ ρ.2) ++ ([2, 3, 4, 5, 6] ++ Al.map fun a => loadT (nm a))
  have hpr : ∀ n b, b = 5 ∨ b = 6 → ∀ s ∈ probe ((w n).map nm) b, s ∈ Γ := by
    intro n b hb s hs
    refine List.mem_append_right _ ?_
    rcases List.mem_cons.1 hs with rfl | hs
    · exact List.mem_append_left _ (by decide)
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hm
        exact List.mem_append_right _ (List.mem_map.2 ⟨a, mA a, rfl⟩)
      · refine List.mem_append_left _ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
        omega
  refine ⟨both E, pr, Γ, fun ρ hρ => ?_, ?_, fun n => ⟨probe_ne_nil _ _, probe_length _ _ _⟩,
    ⟨fun ρ hρ s hs => List.mem_append_left _ (List.mem_flatMap.2 ⟨ρ, hρ, hs⟩), fun n s hs => ?_⟩, ?_⟩
  · refine ⟨?_, ?_, mem_both.2 ?_⟩
    · rcases mem_both.1 hρ with h | h
      · exact (sys_nonempty h).1
      · exact (sys_nonempty h).2
    · rcases mem_both.1 hρ with h | h
      · exact (sys_nonempty h).2
      · exact (sys_nonempty h).1
    · rcases mem_both.1 hρ with h | h
      · exact Or.inr h
      · exact Or.inl h
  · exact Primrec.pair ((probe_primrec 5).comp hw) ((probe_primrec 6).comp hw)
  · rcases List.mem_append.1 hs with hs | hs
    · exact hpr n 5 (Or.inl rfl) s hs
    · exact hpr n 6 (Or.inr rfl) s hs
  · rintro ⟨f, hf, h⟩
    refine hsep ⟨f, hf, fun n => ⟨?_, fun h1 => (h n).2 ?_⟩⟩
    · rintro ⟨T, hT⟩
      obtain ⟨h1, h2⟩ := cells_of_run (Ql := Ql) (Al := Al) hnq hnm hz hz₀ hz₁ hT
      refine (h n).1 ⟨runSys M nq nm q₀ (w n) T, fun ρ hρ => ?_, ((w n).map nm).map loadT ++ [3, 4],
        fun s hs => ?_, ?_, h2⟩
      · rcases mem_both.1 hρ with h3 | h3
        · exact h1 _ h3
        · exact (h1 _ h3).symm
      · rcases List.mem_append.1 hs with hs | hs
        · obtain ⟨m, _, rfl⟩ := List.mem_map.1 hs
          exact ord_tI m
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          omega
      · simp [pr, probe]
    · have h2 := merge_of_run (fun a => ((FreeMonoid.of a : FreeMonoid ℕ) : (convCon (both E)).Quotient))
        (fun e he => by
          rw [valW_conv, valW_conv]
          exact (Con.eq _).2 (.rel _ _ ⟨[], [], e, mem_both.2 (Or.inl he), by simp; rfl, by simp; rfl⟩))
        mQ mA hz hz₀ hz₁ (hne n) h1
      rw [valW_conv, valW_conv] at h2
      exact (Con.eq _).1 h2

/-! ## Values on the cells -/

section Act

variable (S : CellSys) {V : Type*} (z : V) (add : V → V → V) (σ θ : V → V)

open scoped Classical in
/-- The function of a letter on the values at the cells and at one more place. -/
noncomputable def letV (a : ℕ) (y : Option S.C → V) : Option S.C → V
  | none => if a = 2 then σ (add (y none) (y (some S.start))) else σ (y none)
  | some c => if a = 2 ∨ a = 6 then z else if a = 5 then (if S.good c then θ (y none) else z)
      else match S.mv a c with
        | some d => σ (y (some d))
        | none => z

/-- The function of a word. -/
noncomputable def actV : List ℕ → (Option S.C → V) → Option S.C → V
  | [], y => y
  | a :: w, y => letV S z add σ θ a (actV w y)

theorem actV_append (u v : List ℕ) (y : Option S.C → V) :
    actV S z add σ θ (u ++ v) y = actV S z add σ θ u (actV S z add σ θ v y) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    show letV S z add σ θ a (actV S z add σ θ (u ++ v) y) = _
    rw [ih]
    rfl

variable {z add σ θ}

theorem letV_two_none (y : Option S.C → V) :
    letV S z add σ θ 2 y none = σ (add (y none) (y (some S.start))) := by
  show (if (2 : ℕ) = 2 then σ (add (y none) (y (some S.start))) else σ (y none)) = _
  exact if_pos rfl

theorem actV_ord (hσ : σ z = z) {u : List ℕ} (hu : Ord u) (y : Option S.C → V) :
    actV S z add σ θ u y none = σ^[u.length] (y none) ∧ ∀ c, actV S z add σ θ u y (some c) =
      match S.path u c with
        | some d => σ^[u.length] (y (some d))
        | none => z := by
  induction u with
  | nil => exact ⟨rfl, fun c => rfl⟩
  | cons a u ih =>
    obtain ⟨h1, h2⟩ := ih fun s hs => hu s (List.mem_cons_of_mem _ hs)
    obtain ⟨a2, a5, a6⟩ := hu a List.mem_cons_self
    refine ⟨?_, fun c => ?_⟩
    · show (if a = 2 then _ else σ (actV S z add σ θ u y none)) = _
      rw [if_neg a2, h1, List.length_cons, Function.iterate_succ_apply']
    · show (if a = 2 ∨ a = 6 then z else if a = 5 then _ else match S.mv a c with
        | some d => σ (actV S z add σ θ u y (some d))
        | none => z) = match (S.mv a c).bind (S.path u) with
          | some d => σ^[u.length + 1] (y (some d))
          | none => z
      rw [if_neg (by omega), if_neg a5]
      cases S.mv a c with
      | none => rfl
      | some d =>
        show σ (actV S z add σ θ u y (some d)) = match S.path u d with
          | some d => σ^[u.length + 1] (y (some d))
          | none => z
        rw [h2 d]
        cases S.path u d with
        | none => exact hσ
        | some e => exact (Function.iterate_succ_apply' σ _ _).symm

theorem actV_ord_id {u : List ℕ} (hu : Ord u) (y : Option S.C → V) :
    actV S z add id θ u y none = y none ∧ ∀ c, actV S z add id θ u y (some c) =
      match S.path u c with
        | some d => y (some d)
        | none => z := by
  obtain ⟨h1, h2⟩ := actV_ord S (z := z) (add := add) (σ := id) (θ := θ) rfl hu y
  refine ⟨by rw [h1, Function.iterate_id]; rfl, fun c => ?_⟩
  rw [h2]
  cases S.path u c with
  | none => rfl
  | some d => show id^[u.length] _ = _; rw [Function.iterate_id]; rfl

theorem letV_last {b : ℕ} (hb : b = 5 ∨ b = 6) (y : Option S.C → V) (c : S.C) [Decidable (b = 5 ∧ S.good c)] :
    letV S z add σ θ b y (some c) = if b = 5 ∧ S.good c then θ (y none) else z := by
  classical
  show (if b = 2 ∨ b = 6 then z else if b = 5 then (if S.good c then θ (y none) else z) else _) = _
  rcases hb with rfl | rfl
  · rw [if_neg (by omega), if_pos rfl]
    by_cases h : S.good c
    · rw [if_pos h, if_pos ⟨rfl, h⟩]
    · rw [if_neg h, if_neg fun h' => h h'.2]
  · rw [if_pos (by omega), if_neg fun h => absurd h.1 (by omega)]

/-- The value of a word that ends with the letter `5` or `6`. -/
theorem actV_last (hσ : σ z = z) {b : ℕ} (hb : b = 5 ∨ b = 6) {u : List ℕ} (hu : Ord u) (y : Option S.C → V)
    [∀ c, Decidable (b = 5 ∧ S.At (S.path u c))] :
    actV S z add σ θ (u ++ [b]) y none = σ^[u.length + 1] (y none) ∧
      ∀ c, actV S z add σ θ (u ++ [b]) y (some c) =
        if b = 5 ∧ S.At (S.path u c) then σ^[u.length] (θ (y none)) else z := by
  classical
  have hz : ∀ n, σ^[n] z = z := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, hσ, ih]
  rw [actV_append]
  obtain ⟨h1, h2⟩ := actV_ord S (add := add) (θ := θ) hσ hu (actV S z add σ θ [b] y)
  refine ⟨h1.trans ?_, fun c => (h2 c).trans ?_⟩
  · show σ^[u.length] (if b = 2 then _ else σ (y none)) = _
    rw [if_neg (by omega), Function.iterate_succ_apply]
  · by_cases h5 : b = 5 ∧ S.At (S.path u c)
    · rw [if_pos h5]
      obtain ⟨hb5, d, hd, hg⟩ := h5
      rw [hd]
      show σ^[u.length] (letV S z add σ θ b y (some d)) = _
      rw [letV_last S hb, if_pos (⟨hb5, hg⟩ : b = 5 ∧ S.good d)]
    · rw [if_neg h5]
      cases h : S.path u c with
      | none => rfl
      | some d =>
        show σ^[u.length] (letV S z add σ θ b y (some d)) = _
        rw [letV_last S hb, if_neg (fun h' => h5 ⟨h'.1, d, h, h'.2⟩ : ¬ (b = 5 ∧ S.good d)), hz]

theorem actV_last_id {b : ℕ} (hb : b = 5 ∨ b = 6) {u : List ℕ} (hu : Ord u) (y : Option S.C → V)
    [∀ c, Decidable (b = 5 ∧ S.At (S.path u c))] :
    actV S z add id θ (u ++ [b]) y none = y none ∧ ∀ c, actV S z add id θ (u ++ [b]) y (some c) =
      if b = 5 ∧ S.At (S.path u c) then θ (y none) else z := by
  obtain ⟨h1, h2⟩ := actV_last S (z := z) (add := add) (σ := id) (θ := θ) rfl hb hu y
  refine ⟨by rw [h1, Function.iterate_id]; rfl, fun c => ?_⟩
  rw [h2, Function.iterate_id]
  rfl

/-- Words with the same reading have the same function if the letters do not change the values. -/
theorem actV_same {u v : List ℕ} (h : S.Same u v) (y : Option S.C → V) :
    actV S z add id θ u y = actV S z add id θ v y := by
  classical
  cases h with
  | ord hu hv _ _ h =>
    obtain ⟨h1, h2⟩ := actV_ord_id S (z := z) (add := add) (θ := θ) hu y
    obtain ⟨h3, h4⟩ := actV_ord_id S (z := z) (add := add) (θ := θ) hv y
    funext o
    cases o with
    | none => rw [h1, h3]
    | some c => rw [h2, h4, h c]
  | @start u v hu hv h =>
    obtain ⟨h1, h2⟩ := actV_ord_id S (z := z) (add := add) (θ := θ) hu y
    obtain ⟨h3, h4⟩ := actV_ord_id S (z := z) (add := add) (θ := θ) hv y
    funext o
    cases o with
    | none =>
      show letV S z add id θ 2 (actV S z add id θ u y) none = letV S z add id θ 2 (actV S z add id θ v y) none
      rw [letV_two_none, letV_two_none, h1, h3, h2, h4, h]
    | some c => rfl
  | last hu hv hb hb' h =>
    obtain ⟨h1, h2⟩ := actV_last_id S (z := z) (add := add) (θ := θ) hb hu y
    obtain ⟨h3, h4⟩ := actV_last_id S (z := z) (add := add) (θ := θ) hb' hv y
    funext o
    cases o with
    | none => rw [h1, h3]
    | some c =>
      rw [h2, h4]
      exact if_congr (h c) rfl rfl

/-- The values of the two sides of a separated rule. -/
theorem actV_sep (hσ : σ z = z) {u : List ℕ} (hu : Ord u) (h : S.At (S.path u S.start)) (y : Option S.C → V) :
    (actV S z add σ θ (2 :: (u ++ [5])) y none = σ (add (σ^[u.length + 1] (y none)) (σ^[u.length] (θ (y none)))) ∧
      actV S z add σ θ (2 :: (u ++ [6])) y none = σ (add (σ^[u.length + 1] (y none)) z)) ∧
        ∀ v c, actV S z add σ θ (2 :: v) y (some c) = z := by
  classical
  obtain ⟨h1, h2⟩ := actV_last S (add := add) (θ := θ) hσ (Or.inl rfl : (5 : ℕ) = 5 ∨ (5 : ℕ) = 6) hu y
  obtain ⟨h3, h4⟩ := actV_last S (add := add) (θ := θ) hσ (Or.inr rfl : (6 : ℕ) = 5 ∨ (6 : ℕ) = 6) hu y
  refine ⟨⟨?_, ?_⟩, fun v c => rfl⟩
  · show letV S z add σ θ 2 (actV S z add σ θ (u ++ [5]) y) none = _
    rw [letV_two_none, h1, h2, if_pos (⟨rfl, h⟩ : (5 : ℕ) = 5 ∧ S.At (S.path u S.start))]
  · show letV S z add σ θ 2 (actV S z add σ θ (u ++ [6]) y) none = _
    rw [letV_two_none, h3, h4,
      if_neg (fun h' => absurd h'.1 (by decide) : ¬ ((6 : ℕ) = 5 ∧ S.At (S.path u S.start)))]

end Act

/-! ## Interpretations with a finite index type -/

section Index

variable {R : Type*} [CommSemiring R] {ι : Type} [Fintype ι] {D : ℕ}

theorem exists_first [DecidableEq ι] (i₀ : ι) : ∃ (D : ℕ) (e : Fin (D + 1) ≃ ι), e 0 = i₀ := by
  obtain ⟨D, hD⟩ : ∃ D, Fintype.card ι = D + 1 :=
    ⟨Fintype.card ι - 1, by have := Fintype.card_pos_iff.2 ⟨i₀⟩; omega⟩
  let e₀ : Fin (D + 1) ≃ ι := (finCongr hD.symm).trans (Fintype.equivFin ι).symm
  exact ⟨D, e₀.trans (Equiv.swap (e₀ 0) i₀), by simp⟩

/-- The interpretation with the matrices `m` and the vectors `c` over the index type `ι`. -/
def idxI (m : ℕ → Matrix ι ι R) (c : ℕ → ι → R) (e : Fin (D + 1) ≃ ι) :
    Interpretation R strSig (D + 1) where
  mat := fun a _ => (m a).submatrix e e
  const := fun a i => c a (e i)

/-- The value of a word over the index type `ι`. -/
def evalF (m : ℕ → Matrix ι ι R) (c : ℕ → ι → R) : List ℕ → (ι → R) → ι → R
  | [], y => y
  | a :: w, y => m a *ᵥ evalF m c w y + c a

theorem idxI_eval (m : ℕ → Matrix ι ι R) (c : ℕ → ι → R) (e : Fin (D + 1) ≃ ι)
    (α : Unit → Fin (D + 1) → R) (w : List ℕ) (i : Fin (D + 1)) :
    (idxI m c e).eval α (strT w) i = evalF m c w (α () ∘ e.symm) (e i) := by
  induction w generalizing i with
  | nil =>
    show α () i = α () (e.symm (e i))
    rw [Equiv.symm_apply_apply]
  | cons a w ih =>
    rw [eval_strT_cons]
    show ((m a).submatrix e e *ᵥ (idxI m c e).eval α (strT w)) i + c a (e i) =
      (m a *ᵥ evalF m c w (α () ∘ e.symm)) (e i) + c a (e i)
    congr 1
    rw [Matrix.submatrix_mulVec_equiv, Function.comp_apply]
    congr 2
    funext k
    rw [Function.comp_apply, ih, Equiv.apply_symm_apply]

end Index

/-! ## The interpretation with the entries zero and one -/

section Natural

variable (S : CellSys)

open scoped Classical in
/-- The matrix of a letter over the cells and one more place. -/
noncomputable def cellMat (a : ℕ) : Matrix (Option S.C) (Option S.C) ℕ := Matrix.of fun i j =>
  match i, j with
  | none, none => 1
  | none, some d => if a = 2 ∧ d = S.start then 1 else 0
  | some _, none => 0
  | some c, some d => if (a ≠ 2 ∧ a ≠ 5 ∧ a ≠ 6) ∧ S.mv a c = some d then 1 else 0

open scoped Classical in
/-- The vector of a letter. The letter `5` counts one in each marked cell. -/
noncomputable def cellVec (a : ℕ) : Option S.C → ℕ
  | none => 0
  | some c => if a = 5 ∧ S.good c then 1 else 0

theorem cellMat_letV [Fintype S.C] (a : ℕ) (y : Option S.C → ℕ) :
    cellMat S a *ᵥ y + cellVec S a = letV S 0 (· + ·) id (fun _ => 1) a y := by
  classical
  funext o
  rw [Pi.add_apply]
  show ∑ j, cellMat S a o j * y j + cellVec S a o = _
  rw [Fintype.sum_option]
  cases o with
  | none =>
    show 1 * y none + ∑ d, (if a = 2 ∧ d = S.start then 1 else 0) * y (some d) + 0 =
      if a = 2 then y none + y (some S.start) else y none
    rw [one_mul, add_zero]
    by_cases h : a = 2
    · rw [if_pos h, Finset.sum_eq_single S.start]
      · rw [if_pos ⟨h, rfl⟩, one_mul]
      · intro d _ hd
        rw [if_neg fun h' => hd h'.2, zero_mul]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h, Finset.sum_eq_zero, add_zero]
      intro d _
      rw [if_neg fun h' => h h'.1, zero_mul]
  | some c =>
    show 0 * y none + ∑ d, (if (a ≠ 2 ∧ a ≠ 5 ∧ a ≠ 6) ∧ S.mv a c = some d then 1 else 0) * y (some d) +
      (if a = 5 ∧ S.good c then 1 else 0) = if a = 2 ∨ a = 6 then 0 else if a = 5 then
        (if S.good c then 1 else 0) else match S.mv a c with
          | some d => id (y (some d))
          | none => 0
    rw [zero_mul, zero_add]
    by_cases h : a ≠ 2 ∧ a ≠ 5 ∧ a ≠ 6
    · rw [if_neg (by omega : ¬ (a = 2 ∨ a = 6)), if_neg h.2.1, if_neg fun h' => h.2.1 h'.1, add_zero]
      cases hm : S.mv a c with
      | none =>
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [if_neg (by simp), zero_mul]
      | some e =>
        rw [Finset.sum_eq_single e]
        · rw [if_pos ⟨h, rfl⟩, one_mul]
          rfl
        · intro d _ hd
          rw [if_neg fun h' => hd (Option.some.inj h'.2).symm, zero_mul]
        · intro h'
          exact absurd (Finset.mem_univ _) h'
    · rw [Finset.sum_eq_zero fun d _ => by rw [if_neg fun h' => h h'.1, zero_mul], zero_add]
      by_cases h5 : a = 5
      · subst h5
        rw [if_neg (by decide : ¬ ((5 : ℕ) = 2 ∨ (5 : ℕ) = 6)), if_pos (rfl : (5 : ℕ) = 5)]
        by_cases hg : S.good c
        · rw [if_pos (⟨rfl, hg⟩ : (5 : ℕ) = 5 ∧ S.good c), if_pos hg]
        · rw [if_neg (fun h' => hg h'.2 : ¬ ((5 : ℕ) = 5 ∧ S.good c)), if_neg hg]
      · rw [if_neg (fun h' => h5 h'.1 : ¬ (a = 5 ∧ S.good c)), if_pos (by omega : a = 2 ∨ a = 6)]

/-- The rule `ρ` is oriented strictly and the rules of `rs` weakly by a monotone matrix interpretation over the
natural numbers with the entries zero and one. -/
def UnitRemoval (rs : List (List ℕ × List ℕ)) (ρ : List ℕ × List ℕ) : Prop :=
  ∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧
    ((∀ s p i j, I.mat s p i j ≤ 1) ∧ ∀ s i, I.const s i ≤ 1) ∧
      (∀ τ ∈ rs, I.Weak (strT τ.1) (strT τ.2)) ∧ I.Orients {0} 1 (strT ρ.1) (strT ρ.2)

/-- The interpretation. A finite system of cells that separates a rule gives a monotone interpretation
with the entries zero and one. -/
theorem unitRemoval_of_cells {rs : List (List ℕ × List ℕ)} (hrs : ∀ τ ∈ rs, S.Same τ.1 τ.2)
    {ρ : List ℕ × List ℕ} (hρ : S.Sep ρ) : UnitRemoval rs ρ := by
  classical
  haveI := S.finite
  haveI := Fintype.ofFinite S.C
  obtain ⟨D, e, he⟩ := exists_first (none : Option S.C)
  let I := idxI (cellMat S) (cellVec S) e
  have hval : ∀ w y, evalF (cellMat S) (cellVec S) w y = actV S 0 (· + ·) id (fun _ => 1) w y := by
    intro w y
    induction w with
    | nil => rfl
    | cons a w ih =>
      show cellMat S a *ᵥ evalF (cellMat S) (cellVec S) w y + cellVec S a = letV S 0 (· + ·) id _ a _
      rw [cellMat_letV, ih]
  have heval : ∀ α w i, I.eval α (strT w) i =
      actV S 0 (· + ·) id (fun _ => 1) w (α () ∘ e.symm) (e i) := fun α w i => by
    rw [idxI_eval, hval]
  have hone : ∀ p : Prop, ∀ [Decidable p], (if p then 1 else 0 : ℕ) ≤ 1 := by
    intro p _
    split_ifs <;> omega
  refine ⟨D, I, fun s p i hi => ⟨0, rfl, ?_⟩, ⟨fun s p i j => ?_, fun s i => ?_⟩, fun τ hτ α i => ?_, fun α => ?_⟩
  · rw [Set.mem_singleton_iff.1 hi]
    show 1 ≤ cellMat S s (e 0) (e 0)
    rw [he]
    exact le_rfl
  · show cellMat S s (e i) (e j) ≤ 1
    cases e i <;> cases e j
    · exact le_rfl
    · exact hone _
    · exact Nat.zero_le _
    · exact hone _
  · show cellVec S s (e i) ≤ 1
    cases e i
    · exact Nat.zero_le _
    · exact hone _
  · rw [heval, heval, actV_same S (hrs τ hτ)]
  · obtain ⟨u, hu, rfl, hat⟩ := hρ
    obtain ⟨⟨h1, h2⟩, h3⟩ := actV_sep S (z := 0) (add := (· + ·)) (σ := id) (θ := fun _ => 1) rfl hu hat
      (α () ∘ e.symm)
    refine ⟨fun i => ?_, 0, rfl, ?_⟩
    · rw [heval, heval]
      cases hi : e i with
      | none =>
        rw [h1, h2]
        exact Nat.add_le_add_left (Nat.zero_le _) _
      | some c => rw [h3, h3]
    · rw [heval, heval, he, h1, h2, Function.iterate_id, Function.iterate_id]
      exact le_rfl

end Natural

/-! ## Conversions and strict orientations -/

/-- A rule with convertible sides has no strict orientation together with a weak orientation of a system that is
closed under the exchange of the sides. The coefficients form an ordered semiring. -/
theorem not_orients_of_conv {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {D : ℕ}
    {J : Set (Fin D)} {δ : R} (hδ : 0 < δ) {I : Interpretation R strSig D} {rs : List (List ℕ × List ℕ)}
    (hs : ∀ τ ∈ rs, τ.swap ∈ rs) (hw : ∀ τ ∈ rs, I.Weak (strT τ.1) (strT τ.2)) {u v : List ℕ}
    (h : StrConv rs u v) : ¬ I.Orients J δ (strT u) (strT v) := by
  have key : ∀ {u v}, StrConv rs u v → ∀ α, I.eval α (strT u) = I.eval α (strT v) := by
    intro u v h
    induction h with
    | rel u v h =>
      intro α
      obtain ⟨x, y, τ, hτ, rfl, rfl⟩ := h
      have h1 : ∀ β, I.eval β (strT τ.1) = I.eval β (strT τ.2) := fun β =>
        funext fun i => le_antisymm (hw _ (hs τ hτ) β i) (hw τ hτ β i)
      rw [eval_append_str I α x (τ.1 ++ y), eval_append_str I α τ.1 y, h1, ← eval_append_str I α τ.2 y,
        ← eval_append_str I α x (τ.2 ++ y)]
    | refl u => exact fun α => rfl
    | symm u v _ ih => exact fun α => (ih α).symm
    | trans u v t _ _ ih1 ih2 => exact fun α => (ih1 α).trans (ih2 α)
  intro ho
  obtain ⟨_, i, _, hi⟩ := ho 0
  rw [key h 0] at hi
  exact absurd hi (not_le_of_gt (lt_add_of_pos_right _ hδ))

/-- The rule `ρ` terminates relative to the system `rs`. -/
def RelTerminates (rs : List (List ℕ × List ℕ)) (ρ : List ℕ × List ℕ) : Prop :=
  WellFounded fun v u => ∃ u' v', Relation.ReflTransGen (StrStep rs) u u' ∧ StrStep [ρ] u' v' ∧
    Relation.ReflTransGen (StrStep rs) v' v

theorem StrConv.steps {rs : List (List ℕ × List ℕ)} (hs : ∀ τ ∈ rs, τ.swap ∈ rs) {u v : List ℕ}
    (h : StrConv rs u v) : Relation.ReflTransGen (StrStep rs) u v := by
  have hsym : ∀ {u v}, StrStep rs u v → StrStep rs v u := by
    rintro u v ⟨x, y, τ, hτ, rfl, rfl⟩
    exact ⟨x, y, τ.swap, hs τ hτ, rfl, rfl⟩
  have hsymm : ∀ {u v}, Relation.ReflTransGen (StrStep rs) u v → Relation.ReflTransGen (StrStep rs) v u := by
    intro u v h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head (hsym h) ih
  induction h with
  | rel u v h => exact .single h
  | refl u => exact .refl
  | symm u v _ ih => exact hsymm ih
  | trans u v t _ _ ih1 ih2 => exact ih1.trans ih2

/-- A rule with convertible sides does not terminate relative to the system. -/
theorem not_relTerminates_of_conv {rs : List (List ℕ × List ℕ)} (hs : ∀ τ ∈ rs, τ.swap ∈ rs)
    {ρ : List ℕ × List ℕ} (h : StrConv rs ρ.1 ρ.2) : ¬ RelTerminates rs ρ := by
  intro hw
  have h1 : ∃ u' v', Relation.ReflTransGen (StrStep rs) ρ.1 u' ∧ StrStep [ρ] u' v' ∧
      Relation.ReflTransGen (StrStep rs) v' ρ.1 :=
    ⟨ρ.1, ρ.2, .refl, ⟨[], [], ρ, List.mem_singleton_self _, by simp, by simp⟩, StrConv.steps hs h.symm⟩
  exact (hw.isIrrefl.irrefl ρ.1) h1

/-! ## The theorems -/

/-- One fixed system. There is one finite string rewriting system `rs`, closed under the exchange of the
sides and with nonempty sides, with the following property. Let `X` be a property of rules that follows from a
monotone matrix interpretation over the natural numbers with the entries zero and one, and that excludes a
conversion of the two sides by `rs`. No computable function gives the right answer for `X` on every rule with
nonempty sides of the same length. -/
theorem exists_fixed_system : ∃ rs : List (List ℕ × List ℕ),
    (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧
      ∀ X : List ℕ × List ℕ → Prop, (∀ ρ, UnitRemoval rs ρ → X ρ) → (∀ ρ, X ρ → ¬ StrConv rs ρ.1 ρ.2) →
        ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
          ∀ ρ, ρ.1 ≠ [] → ρ.1.length = ρ.2.length → (f ρ = true ↔ X ρ) := by
  obtain ⟨rs, pr, _, h1, h2, h3, _, h4⟩ := exists_separating_system
  refine ⟨rs, h1, fun X hlow hup => ?_⟩
  rintro ⟨f, hf, h⟩
  refine h4 ⟨fun n => !f (pr n), Primrec.not.to_comp.comp (hf.comp h2.to_comp), fun n => ⟨?_, fun h5 => ?_⟩⟩
  · rintro ⟨S, hS, hsep⟩
    have h5 : f (pr n) = true := (h _ (h3 n).1 (h3 n).2).2 (hlow _ (unitRemoval_of_cells S hS hsep))
    show (!f (pr n)) = false
    rw [h5]
    rfl
  · have h6 : f (pr n) = false := Bool.eq_false_iff.2 fun h6 => hup _ ((h _ (h3 n).1 (h3 n).2).1 h6) h5
    show (!f (pr n)) = true
    rw [h6]
    rfl

/-- Matrices. For the fixed system `rs`, no algorithm decides if a matrix interpretation over the ordered
semiring `R` of some dimension orients the rules of `rs` weakly and a given rule strictly. -/
theorem exists_system_matrix (R : Type*) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] :
    ∃ rs : List (List ℕ × List ℕ), (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧
      ∀ X : List ℕ × List ℕ → Prop, (∀ ρ, UnitRemoval rs ρ → X ρ) →
        (∀ ρ, X ρ → ∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ ∃ I : Interpretation R strSig D,
          (∀ τ ∈ rs, I.Weak (strT τ.1) (strT τ.2)) ∧ I.Orients J δ (strT ρ.1) (strT ρ.2)) →
            ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
              ∀ ρ, ρ.1 ≠ [] → ρ.1.length = ρ.2.length → (f ρ = true ↔ X ρ) := by
  obtain ⟨rs, h1, h2⟩ := exists_fixed_system
  refine ⟨rs, h1, fun X hlow hup => h2 X hlow fun ρ hX hc => ?_⟩
  obtain ⟨D, J, δ, hδ, I, hw, ho⟩ := hup ρ hX
  exact not_orients_of_conv hδ (fun τ hτ => (h1 τ hτ).2.2) hw hc ho

/-- Relative termination. For the fixed system `rs`, every property between the interpretations with the
entries zero and one and termination relative to `rs` has no algorithm. -/
theorem exists_system_relative : ∃ rs : List (List ℕ × List ℕ),
    (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧
      ∀ X : List ℕ × List ℕ → Prop, (∀ ρ, UnitRemoval rs ρ → X ρ) → (∀ ρ, X ρ → RelTerminates rs ρ) →
        ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
          ∀ ρ, ρ.1 ≠ [] → ρ.1.length = ρ.2.length → (f ρ = true ↔ X ρ) := by
  obtain ⟨rs, h1, h2⟩ := exists_fixed_system
  exact ⟨rs, h1, fun X hlow hup => h2 X hlow fun ρ hX hc =>
    not_relTerminates_of_conv (fun τ hτ => (h1 τ hτ).2.2) hc (hup ρ hX)⟩

/-- The removal of one rule. The input is a finite system of weak rules and one strict rule, with
nonempty left sides. Let `X` hold if a monotone interpretation over the natural numbers with the entries zero and
one orients the weak rules weakly and the strict rule strictly, and let `X` imply such an orientation by a matrix
interpretation over the ordered semiring `R` of some dimension. No computable function decides `X`. -/
theorem no_algorithm_removal {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    {X : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Prop} (h1 : ∀ c, UnitRemoval c.1 c.2 → X c)
    (h2 : ∀ c, X c → ∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ ∃ I : Interpretation R strSig D,
      (∀ τ ∈ c.1, I.Weak (strT τ.1) (strT τ.2)) ∧ I.Orients J δ (strT c.2.1) (strT c.2.2)) :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, ((∀ ρ ∈ c.1, ρ.1 ≠ []) ∧ c.2.1 ≠ []) → (f c = true ↔ X c) := by
  rintro ⟨f, hf, h⟩
  obtain ⟨rs, h3, h4⟩ := exists_system_matrix R
  refine h4 (fun ρ => X (rs, ρ)) (fun ρ hρ => h1 _ hρ) (fun ρ hρ => h2 _ hρ) ⟨fun ρ => f (rs, ρ),
    hf.comp (Computable.pair (Computable.const rs) Computable.id), fun ρ hρ _ => h _ ⟨fun τ hτ => (h3 τ hτ).1, hρ⟩⟩

end ObservationBoundary.Meta.MatrixTermination
