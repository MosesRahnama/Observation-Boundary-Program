/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunArcticStrings

set_option autoImplicit false

/-!
# No algorithm for triangular interpretations, arctic interpretations and bounds for the number of steps

Triangular matrix interpretations are certificates for a polynomial number of steps, and arctic interpretations are
certificates for a linear number of steps. The file has one family of terminating string rewriting systems over one finite
list of letters. No algorithm decides for this family if a triangular or an arctic interpretation orients all rules, or if
the number of steps has a linear or a polynomial bound. For one fixed system no algorithm decides if a triangular
interpretation with the entries zero and one removes a given rule, if the rule terminates relative to the system, or if
the number of steps with the rule is at most the length of the first word. The theorems have no hypothesis about another
undecidable problem.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## The removal of one rule -/

/-- The rule `ρ` is oriented strictly and the rules of `rs` weakly by a monotone interpretation over the natural numbers
with triangular matrices and the entries zero and one. -/
def TriRemoval (rs : List (List ℕ × List ℕ)) (ρ : List ℕ × List ℕ) : Prop :=
  ∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧ I.IsTriangular ∧
    ((∀ s p i j, I.mat s p i j ≤ 1) ∧ ∀ s i, I.const s i ≤ 1) ∧
      (∀ τ ∈ rs, I.Weak (strT τ.1) (strT τ.2)) ∧ I.Orients {0} 1 (strT ρ.1) (strT ρ.2)

theorem TriRemoval.unitRemoval {rs : List (List ℕ × List ℕ)} {ρ : List ℕ × List ℕ} (h : TriRemoval rs ρ) :
    UnitRemoval rs ρ := by
  obtain ⟨D, I, h1, _, h2, h3⟩ := h
  exact ⟨D, I, h1, h2, h3⟩

/-- Each sequence with `n` uses of the rule `ρ` between steps of `rs` starts with a word of length at least `n`. -/
def RelLinear (rs : List (List ℕ × List ℕ)) (ρ : List ℕ × List ℕ) : Prop :=
  ∀ n (s : ℕ → List ℕ), (∀ i < n, ∃ u v, StrSteps rs (s i) u ∧ StrStep [ρ] u v ∧ StrSteps rs v (s (i + 1))) →
    n ≤ (s 0).length

/-- A use of the rule `ρ` between steps of `rs` lowers the first entry of the value. -/
theorem eval_rel_lt {rs : List (List ℕ × List ℕ)} {ρ : List ℕ × List ℕ} {D : ℕ}
    {I : Interpretation ℕ strSig (D + 1)} (hm : I.IsMonotone {0}) (hw : ∀ τ ∈ rs, I.Weak (strT τ.1) (strT τ.2))
    (ho : I.Orients {0} 1 (strT ρ.1) (strT ρ.2)) {u u' v' v : List ℕ} (h1 : StrSteps rs u u')
    (h2 : StrStep [ρ] u' v') (h3 : StrSteps rs v' v) : I.eval 0 (strT v) 0 + 1 ≤ I.eval 0 (strT u) 0 := by
  have a1 := eval_steps hw h1 0
  have a2 := eval_step_lt (rs := [ρ]) hm (fun σ hσ => by rw [List.mem_singleton.1 hσ]; exact ho) h2
  have a3 := eval_steps hw h3 0
  omega

/-- Relative termination. A monotone interpretation over the natural numbers that orients the rules of `rs`
weakly and the rule `ρ` strictly proves that `ρ` terminates relative to `rs`. -/
theorem UnitRemoval.relTerminates {rs : List (List ℕ × List ℕ)} {ρ : List ℕ × List ℕ} (h : UnitRemoval rs ρ) :
    RelTerminates rs ρ := by
  obtain ⟨D, I, hm, _, hw, ho⟩ := h
  refine Subrelation.wf (r := InvImage (· < ·) fun w : List ℕ => I.eval 0 (strT w) 0) ?_
    (InvImage.wf _ wellFounded_lt)
  rintro v u ⟨u', v', h1, h2, h3⟩
  exact Nat.lt_of_succ_le (eval_rel_lt hm hw ho h1 h2 h3)

/-- The matrix of a letter has no entry from a cell to a cell of a lower rank. -/
theorem cellMat_lower {S : CellSys} {r : S.C → ℕ} (hstep : ∀ s c d, S.mv s c = some d → d = c ∨ r c < r d) (a : ℕ)
    {c d : S.C} (h : r d < r c) : cellMat S a (some c) (some d) = 0 := by
  classical
  show (if (a ≠ 2 ∧ a ≠ 5 ∧ a ≠ 6) ∧ S.mv a c = some d then 1 else 0) = 0
  refine if_neg fun h1 => ?_
  rcases hstep a c d h1.2 with h2 | h2
  · rw [h2] at h
    exact lt_irrefl _ h
  · exact lt_asymm h h2

/-- The triangular interpretation for one rule. A finite system of cells with ranks that separates a rule gives
a monotone interpretation with triangular matrices and the entries zero and one, and the first entry of the value of a
word is at most its length. -/
theorem triRemoval_of_cells {S : CellSys} (hrank : S.Ranked) {rs : List (List ℕ × List ℕ)}
    (hrs : ∀ τ ∈ rs, S.Same τ.1 τ.2) {ρ : List ℕ × List ℕ} (hρ : S.Sep ρ) : TriRemoval rs ρ ∧ RelLinear rs ρ := by
  classical
  haveI := S.finite
  haveI := Fintype.ofFinite S.C
  obtain ⟨r, hr, hstep⟩ := hrank
  let rk : Option S.C → ℕ := fun o => o.elim 0 fun c => r c + 1
  have hrk : Function.Injective rk := by
    intro o o' h
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some c => exact absurd h (Nat.succ_ne_zero _).symm
    | some c =>
      cases o' with
      | none => exact absurd h (Nat.succ_ne_zero _)
      | some d => exact congrArg some (hr (Nat.succ.inj h))
  obtain ⟨D, e, hlt⟩ := exists_sorted hrk
  have he : e 0 = none := by
    by_contra h
    have h5 : e.symm none ≠ 0 := fun h6 => h (by rw [← h6, Equiv.apply_symm_apply])
    have h6 := hlt (e.symm none) 0 (Fin.pos_of_ne_zero h5)
    rw [Equiv.apply_symm_apply] at h6
    exact absurd h6 (Nat.not_lt_zero _)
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
  have hent : ∀ s i j, cellMat S s (e i) (e j) ≤ 1 := by
    intro s i j
    cases e i <;> cases e j
    · exact le_rfl
    · exact hone _
    · exact Nat.zero_le _
    · exact hone _
  have hmono : I.IsMonotone {0} := fun s p i hi => ⟨0, rfl, by
    rw [Set.mem_singleton_iff.1 hi]
    show 1 ≤ cellMat S s (e 0) (e 0)
    rw [he]
    exact le_rfl⟩
  have hweak : ∀ τ ∈ rs, I.Weak (strT τ.1) (strT τ.2) := fun τ hτ α i => by
    rw [heval, heval, actV_same S (hrs τ hτ)]
  have hor : I.Orients {0} 1 (strT ρ.1) (strT ρ.2) := fun α => by
    obtain ⟨u, hu, rfl, hat⟩ := hρ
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
  refine ⟨⟨D, I, hmono, fun s p i => ⟨fun j hj => ?_, hent s i i⟩, ⟨fun s p i j => hent s i j, fun s i => ?_⟩, hweak,
    hor⟩, ?_⟩
  · show cellMat S s (e i) (e j) = 0
    have h1 := hlt i j hj
    cases hi : e i with
    | none =>
      rw [hi] at h1
      exact absurd h1 (Nat.not_lt_zero _)
    | some c =>
      cases hj' : e j with
      | none => rfl
      | some d =>
        rw [hi, hj'] at h1
        have h2 : r d + 1 < r c + 1 := h1
        exact cellMat_lower hstep s (by omega)
  · show cellVec S s (e i) ≤ 1
    cases e i
    · exact Nat.zero_le _
    · exact hone _
  · -- the first entry of a value counts start letters at most
    have hbound : ∀ w : List ℕ, actV S 0 (· + ·) id (fun _ => 1) w (fun _ => 0) none ≤ w.length ∧
        ∀ c, actV S 0 (· + ·) id (fun _ => 1) w (fun _ => 0) (some c) ≤ 1 := by
      intro w
      induction w with
      | nil => exact ⟨le_rfl, fun _ => Nat.zero_le _⟩
      | cons a w ih =>
        obtain ⟨b1, b2⟩ := ih
        refine ⟨?_, fun c => ?_⟩
        · show (if a = 2 then id (actV S 0 (· + ·) id (fun _ => 1) w (fun _ => 0) none +
              actV S 0 (· + ·) id (fun _ => 1) w (fun _ => 0) (some S.start))
            else id (actV S 0 (· + ·) id (fun _ => 1) w (fun _ => 0) none)) ≤ w.length + 1
          split_ifs
          · exact Nat.add_le_add b1 (b2 _)
          · exact b1.trans (Nat.le_succ _)
        · show (if a = 2 ∨ a = 6 then 0 else if a = 5 then (if S.good c then 1 else 0) else match S.mv a c with
            | some d => id (actV S 0 (· + ·) id (fun _ => 1) w (fun _ => 0) (some d))
            | none => 0) ≤ 1
          split_ifs
          · exact Nat.zero_le _
          · exact le_rfl
          · exact Nat.zero_le _
          · cases S.mv a c with
            | none => exact Nat.zero_le _
            | some d => exact b2 d
    have hfirst : ∀ w : List ℕ, I.eval 0 (strT w) 0 ≤ w.length := by
      intro w
      rw [heval, he]
      exact (hbound w).1
    intro n s h
    have key : ∀ k ≤ n, k + I.eval 0 (strT (s k)) 0 ≤ I.eval 0 (strT (s 0)) 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.zero_add]
      | succ k ih =>
        intro hk
        obtain ⟨u, v, a1, a2, a3⟩ := h k hk
        have a4 := eval_rel_lt hmono hweak hor a1 a2 a3
        have a5 := ih (by omega)
        omega
    have a1 := key n le_rfl
    have a2 := hfirst (s 0)
    omega

/-- One fixed system. There is one finite string rewriting system `rs`, closed under the exchange of the sides
and with nonempty sides, with the following property. Let `X` hold for a rule if a monotone interpretation with
triangular matrices and the entries zero and one removes the rule and the number of its uses is at most the length of
the first word. Let `X` exclude a conversion of the two sides by `rs`. No computable function gives the right answer
for `X` on every rule with nonempty sides of the same length. -/
theorem exists_fixed_system_triangular : ∃ rs : List (List ℕ × List ℕ),
    (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧
      ∀ X : List ℕ × List ℕ → Prop, (∀ ρ, TriRemoval rs ρ → RelLinear rs ρ → X ρ) →
        (∀ ρ, X ρ → ¬ StrConv rs ρ.1 ρ.2) →
          ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
            ∀ ρ, ρ.1 ≠ [] → ρ.1.length = ρ.2.length → (f ρ = true ↔ X ρ) := by
  obtain ⟨rs, pr, _, h1, h2, h3, _, h4⟩ := exists_ranked_system
  refine ⟨rs, fun ρ hρ => ⟨(h1 ρ hρ).1, (h1 ρ hρ).2.1, (h1 ρ hρ).2.2.1⟩, fun X hlow hup => ?_⟩
  have h5 : ∀ n, (pr n).1 ≠ [] ∧ (pr n).1.length = (pr n).2.length := fun n => by
    obtain ⟨u, _, hu⟩ := h3 n
    rw [hu]
    exact ⟨List.cons_ne_nil _ _, by simp⟩
  rintro ⟨f, hf, h⟩
  refine h4 ⟨fun n => !f (pr n), Primrec.not.to_comp.comp (hf.comp h2.to_comp), fun n => ⟨?_, fun h6 => ?_⟩⟩
  · rintro ⟨S, hS, hsame, hsep⟩
    obtain ⟨a1, a2⟩ := triRemoval_of_cells hS hsame hsep
    have h6 : f (pr n) = true := (h _ (h5 n).1 (h5 n).2).2 (hlow _ a1 a2)
    show (!f (pr n)) = false
    rw [h6]
    rfl
  · have h7 : f (pr n) = false := Bool.eq_false_iff.2 fun h7 => hup _ ((h _ (h5 n).1 (h5 n).2).1 h7) h6
    show (!f (pr n)) = true
    rw [h7]
    rfl

/-- Relative termination. For one fixed finite system `rs` no computable function decides, on the rules with
nonempty sides of the same length, any property between a removal by a triangular interpretation with the entries zero
and one and termination relative to `rs`. -/
theorem exists_system_relative_triangular : ∃ rs : List (List ℕ × List ℕ),
    (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧
      ∀ X : List ℕ × List ℕ → Prop, (∀ ρ, TriRemoval rs ρ → RelLinear rs ρ → X ρ) →
        (∀ ρ, X ρ → RelTerminates rs ρ) →
          ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
            ∀ ρ, ρ.1 ≠ [] → ρ.1.length = ρ.2.length → (f ρ = true ↔ X ρ) := by
  obtain ⟨rs, h1, h2⟩ := exists_fixed_system_triangular
  exact ⟨rs, h1, fun X hlow hup => h2 X hlow fun ρ hX hc =>
    not_relTerminates_of_conv (fun τ hτ => (h1 τ hτ).2.2) hc (hup ρ hX)⟩

/-- A bound for the length of the descending sequences from `u` gives accessibility. -/
theorem acc_of_bounded {α : Type*} {r : α → α → Prop} (n : ℕ) : ∀ u : α,
    (∀ (m : ℕ) (s : ℕ → α), s 0 = u → (∀ i < m, r (s (i + 1)) (s i)) → m ≤ n) → Acc r u := by
  induction n with
  | zero =>
    intro u h
    refine ⟨_, fun v hv => ?_⟩
    have h1 := h 1 (fun i => if i = 0 then u else v) rfl fun i hi => by
      obtain rfl : i = 0 := by omega
      exact hv
    omega
  | succ n ih =>
    intro u h
    refine ⟨_, fun v hv => ih v fun m s h0 hs => ?_⟩
    have h1 := h (m + 1) (fun i => Nat.casesOn i u s) rfl fun i hi => by
      cases i with
      | zero =>
        show r (s 0) u
        rw [h0]
        exact hv
      | succ i => exact hs i (by omega)
    omega

/-- A linear bound for the number of uses of a rule gives relative termination. -/
theorem RelLinear.relTerminates {rs : List (List ℕ × List ℕ)} {ρ : List ℕ × List ℕ} (h : RelLinear rs ρ) :
    RelTerminates rs ρ := by
  refine ⟨fun u => acc_of_bounded u.length u fun m s h0 hs => ?_⟩
  rw [← h0]
  exact h m s hs

/-- One system and three problems. For one fixed finite system `rs` with nonempty sides none of the following
three properties of a rule has an algorithm, on the rules with nonempty sides of the same length: a monotone
interpretation with triangular matrices and the entries zero and one removes the rule, the rule terminates relative to
`rs`, and the number of uses of the rule is at most the length of the first word. -/
theorem exists_system_three : ∃ rs : List (List ℕ × List ℕ), (∀ ρ ∈ rs, ρ.1 ≠ [] ∧ ρ.2 ≠ [] ∧ ρ.swap ∈ rs) ∧
    (¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
      ∀ ρ, ρ.1 ≠ [] → ρ.1.length = ρ.2.length → (f ρ = true ↔ TriRemoval rs ρ)) ∧
    (¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
      ∀ ρ, ρ.1 ≠ [] → ρ.1.length = ρ.2.length → (f ρ = true ↔ RelTerminates rs ρ)) ∧
    ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧
      ∀ ρ, ρ.1 ≠ [] → ρ.1.length = ρ.2.length → (f ρ = true ↔ RelLinear rs ρ) := by
  obtain ⟨rs, h1, h2⟩ := exists_system_relative_triangular
  exact ⟨rs, h1, h2 _ (fun ρ h _ => h) fun ρ h => h.unitRemoval.relTerminates,
    h2 _ (fun ρ h _ => h.unitRemoval.relTerminates) fun ρ h => h, h2 _ (fun ρ _ h => h) fun ρ h => h.relTerminates⟩

/-! ## Terminating systems -/

/-- No computable function decides the property `X` for the systems `withPass R₀ B ρ` that terminate. The input is the
rule `ρ`, and all its letters are in the list `Δ`. -/
def NoFamilyAlgorithm (R₀ : List (List ℕ × List ℕ)) (B : ℕ) (Δ : List ℕ) (X : List (List ℕ × List ℕ) → Prop) :
    Prop :=
  ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧ ∀ ρ, (∀ x ∈ ρ.1 ++ ρ.2, x ∈ Δ) →
    StrTerminates (withPass R₀ B ρ) → (f ρ = true ↔ X (withPass R₀ B ρ))

/-- No computable function decides the property `X` for all string rewriting systems that terminate. -/
def NoSystemAlgorithm (X : List (List ℕ × List ℕ) → Prop) : Prop :=
  ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧ ∀ rs, StrTerminates rs → (f rs = true ↔ X rs)

theorem NoFamilyAlgorithm.system {R₀ : List (List ℕ × List ℕ)} {B : ℕ} {Δ : List ℕ}
    {X : List (List ℕ × List ℕ) → Prop} (h : NoFamilyAlgorithm R₀ B Δ X) : NoSystemAlgorithm X := by
  rintro ⟨f, hf, h1⟩
  exact h ⟨fun ρ => f (withPass R₀ B ρ), hf.comp (withPass_primrec R₀ B).to_comp, fun ρ _ hρ => h1 _ hρ⟩

/-- The common part of the theorems: one fixed system for each property between the systems of the finite systems of cells
with ranks and the systems without exponential growth. -/
theorem exists_pass_core : ∃ (rs : List (List ℕ × List ℕ)) (Γ : List ℕ) (B : ℕ),
    ∀ X : List (List ℕ × List ℕ) → Prop,
      (∀ (S : CellSys) (ρ : List ℕ × List ℕ), S.Ranked → (∀ τ ∈ rs, S.Same τ.1 τ.2) → S.Sep ρ →
        (∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B) → (∀ x ∈ Γ, x < B) → (∀ x ∈ ρ.1 ++ ρ.2, x < B) → X (passSys rs Γ B ρ)) →
          (∀ R, X R → ¬ Doubles R) → NoFamilyAlgorithm (passBase rs Γ B) B Γ X := by
  obtain ⟨rs, pr, Γ, h1, h2, h3, ⟨h4, h5⟩, h6⟩ := exists_ranked_system
  obtain ⟨B, hB⟩ := exists_letter_bound Γ
  refine ⟨rs, Γ, B, fun X hlow hup => ?_⟩
  rintro ⟨f, hf, h⟩
  have hrs : ∀ τ ∈ rs, ∀ x ∈ τ.1 ++ τ.2, x < B := fun τ hτ x hx => hB x (h4 τ hτ x hx)
  have hpr : ∀ n, ∀ x ∈ (pr n).1 ++ (pr n).2, x < B := fun n x hx => hB x (h5 n x hx)
  have hst : ∀ n, Started (pr n).1 ∧ Started (pr n).2 := fun n => by
    obtain ⟨u, hu, hp⟩ := h3 n
    have key : ∀ b, b = 5 ∨ b = 6 → ∀ x ∈ u ++ [b], x ≠ 2 := by
      intro b hb x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact (hu x hx).1
      · rw [List.mem_singleton.1 hx]
        omega
    rw [hp]
    exact ⟨⟨_, rfl, key 5 (Or.inl rfl)⟩, ⟨_, rfl, key 6 (Or.inr rfl)⟩⟩
  have ht : ∀ n, StrTerminates (withPass (passBase rs Γ B) B (pr n)) := fun n =>
    passSys_terminates hrs (fun τ hτ => (h1 τ hτ).2.2.2) hB (hpr n) (hst n)
  refine h6 ⟨fun n => !f (pr n), Primrec.not.to_comp.comp (hf.comp h2.to_comp), fun n => ⟨?_, fun hc => ?_⟩⟩
  · rintro ⟨S, hS, hsame, hsep⟩
    have h7 : f (pr n) = true := (h _ (h5 n) (ht n)).2 (hlow S (pr n) hS hsame hsep hrs hB (hpr n))
    show (!f (pr n)) = false
    rw [h7]
    rfl
  · have h7 : f (pr n) = false := Bool.eq_false_iff.2 fun h7 =>
      hup _ ((h _ (h5 n) (ht n)).1 h7) (doubles_of_conv (fun τ hτ => (h1 τ hτ).2.2.1) h4 (fun τ hτ => (h1 τ hτ).1)
        (fun τ hτ => (h1 τ hτ).2.2.2) (h5 n) (hst n).2 hc)
    show (!f (pr n)) = true
    rw [h7]
    rfl

/-- One family. There are a finite string rewriting system `R₀`, a letter `B` and a finite list `Δ` of letters
with the following properties. The systems `withPass R₀ B ρ` have two rules that depend on the input `ρ`. A property `X`
has no algorithm on the systems of this family that terminate in each of two cases.
* The property holds for each system with a small triangular interpretation over the natural numbers and at most `5 * n`
steps from each word of length `n`, and it excludes exponential growth of the lengths.
* The property holds for each system with a small arctic interpretation, and it excludes exponential growth of the
lengths. -/
theorem exists_pass_family : ∃ (R₀ : List (List ℕ × List ℕ)) (B : ℕ) (Δ : List ℕ),
    (∀ X : List (List ℕ × List ℕ) → Prop, (∀ rs, SmallTriangular rs → LinearSteps rs → X rs) →
      (∀ rs, X rs → ¬ Doubles rs) → NoFamilyAlgorithm R₀ B Δ X) ∧
    ∀ (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (γ : Γ), 0 < γ →
      ∀ X : List (List ℕ × List ℕ) → Prop, (∀ rs, SmallArctic γ rs → X rs) → (∀ rs, X rs → ¬ Doubles rs) →
        NoFamilyAlgorithm R₀ B Δ X := by
  obtain ⟨rs, Λ, B, h⟩ := exists_pass_core
  refine ⟨passBase rs Λ B, B, Λ, fun X hlow hup => h X (fun S ρ hS hsame hsep hrs hΛ hρ => ?_) hup,
    fun Γ _ _ _ γ hγ X hlow hup => h X (fun S ρ _ hsame hsep hrs hΛ hρ => ?_) hup⟩
  · obtain ⟨D, I, a1, a2, a3, a4, a5⟩ := pass_orients_of_cells hS hsame hsep hrs hΛ hρ
    exact hlow _ ⟨D, I, a1, a2, a3, a4⟩ (linearSteps_of_value a1 a4 a5)
  · exact hlow _ (pass_arctic_of_cells hγ hsame hsep hrs hΛ hρ)

/-- All certificates. For one family of string rewriting systems that terminate, over one finite list of letters
and with two rules that depend on the input, none of the following problems has an algorithm.
* A class of matrix interpretations over an Archimedean ordered semiring contains an interpretation that orients all
rules. The class contains all monotone interpretations over the natural numbers with triangular matrices, matrix entries
of at most four and vector entries of at most two. The values of its interpretations have polynomial bounds.
* A class of arctic interpretations over an Archimedean ordered group contains an interpretation that orients all rules
strictly. The class contains the small arctic interpretations, and all its vectors are `⊥`.
* The number of steps from each word of length `n` is at most `5 * n`.
* The number of steps from the words of length `n` is at most `C * (n + 1) ^ d` for some `C`, for each `d` of at least
one.
* The number of steps has a polynomial bound. -/
theorem exists_pass_problems : ∃ (R₀ : List (List ℕ × List ℕ)) (B : ℕ) (Δ : List ℕ),
    (∀ (R : Type*) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R]
      (X : List (List ℕ × List ℕ) → Prop), (∀ rs, SmallTriangular rs → X rs) → (∀ rs, X rs → PolyBoundOriented R rs) →
        NoFamilyAlgorithm R₀ B Δ X) ∧
    (∀ (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Archimedean Γ] (γ : Γ), 0 < γ →
      ∀ X : List (List ℕ × List ℕ) → Prop, (∀ rs, SmallArctic γ rs → X rs) → (∀ rs, X rs → ArcticOriented Γ rs) →
        NoFamilyAlgorithm R₀ B Δ X) ∧
    NoFamilyAlgorithm R₀ B Δ LinearSteps ∧ (∀ d, 1 ≤ d → NoFamilyAlgorithm R₀ B Δ fun rs => StepBound rs d) ∧
      NoFamilyAlgorithm R₀ B Δ fun rs => ∃ d, StepBound rs d := by
  obtain ⟨R₀, B, Δ, h1, h2⟩ := exists_pass_family
  refine ⟨R₀, B, Δ, fun R _ _ _ _ _ X hlow hup => h1 X (fun rs h _ => hlow rs h) fun rs h => (hup rs h).not_doubles,
    fun Γ _ _ _ _ γ hγ X hlow hup => h2 Γ γ hγ X hlow fun rs h => (hup rs h).stepBound.not_doubles,
    h1 _ (fun _ _ h => h) fun _ h => h.stepBound.not_doubles,
    fun d hd => h1 _ (fun _ _ h => h.stepBound.mono hd) fun _ h => h.not_doubles,
    h1 _ (fun _ _ h => ⟨1, h.stepBound⟩) fun _ ⟨_, h⟩ => h.not_doubles⟩

/-- Triangular interpretations. No computable function decides, for a string rewriting system that terminates,
if a monotone interpretation over the natural numbers with triangular matrices orients every rule. -/
theorem no_algorithm_triangular : NoSystemAlgorithm (TriOrientedOver ℕ) := by
  obtain ⟨R₀, B, Δ, h, _⟩ := exists_pass_problems.{0, 0}
  exact (h ℕ _ (fun _ h => h.over) fun _ h => h.poly).system

/-- Arctic interpretations. No computable function decides, for a string rewriting system that terminates, if
an arctic interpretation over the integers with vectors `⊥` orients every rule strictly. -/
theorem no_algorithm_arctic : NoSystemAlgorithm (ArcticOriented ℤ) := by
  obtain ⟨R₀, B, Δ, _, h, _⟩ := exists_pass_problems.{0, 0}
  exact (h ℤ 1 one_pos _ (fun _ h => h.oriented) fun _ h => h).system

/-- The number of steps. No computable function decides, for a string rewriting system that terminates, if the
number of steps has a linear bound, and none decides if it has a polynomial bound. -/
theorem no_algorithm_steps : NoSystemAlgorithm (fun rs => StepBound rs 1) ∧
    NoSystemAlgorithm fun rs => ∃ d, StepBound rs d := by
  obtain ⟨R₀, B, Δ, _, _, _, h1, h2⟩ := exists_pass_problems.{0, 0}
  exact ⟨(h1 1 le_rfl).system, h2.system⟩

end ObservationBoundary.Meta.MatrixTermination
