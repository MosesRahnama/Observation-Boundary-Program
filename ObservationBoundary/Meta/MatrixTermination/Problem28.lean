/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.CofinalExponential
import ObservationBoundary.Meta.MatrixTermination.OneTermRuleExponential
import ObservationBoundary.Meta.MatrixTermination.GivenInterpretation

set_option autoImplicit false

/-!
# Problem 28 on promised inputs


The program only has to answer on the generated inputs.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

abbrev Input := List (List ℕ) × List (List ℕ)
abbrev Rule := List ℕ × List ℕ
abbrev Rules := List Rule

def ProperPair (rs : Rules) : Prop :=
  ∃ u v w z : List ℕ, rs = [(u,v),(w,z)] ∧ u ≠ w ∧
    u ≠ [] ∧ v ≠ [] ∧ w ≠ [] ∧ z ≠ [] ∧ u ≠ v ∧ w ≠ z

/-- The rules have different left sides, nonempty words and different sides. -/
theorem proper (E : Eqs) : ProperPair (tieSys E) := by
  refine ⟨(tie1 (twice E)).1, (tie1 (twice E)).2, (tie2 (twice E)).1,
    (tie2 (twice E)).2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have t : (some 3 : Option ℕ) = some 2 := congrArg List.head? h
    contradiction
  · intro h
    have t : (some 3 : Option ℕ) = none := congrArg List.head? h
    contradiction
  · intro h
    have t : (some 3 : Option ℕ) = none := congrArg List.head? h
    contradiction
  · intro h
    have t : (some 2 : Option ℕ) = none := congrArg List.head? h
    contradiction
  · intro h
    have t : (some 0 : Option ℕ) = none := congrArg List.head? h
    contradiction
  · intro h
    have t := congrArg List.reverse h
    simp only [tie1, List.reverse_append] at t
    have q : (some 4 : Option ℕ) = some 1 := congrArg List.head? t
    contradiction
  · intro h
    have t : (some 2 : Option ℕ) = some 0 := congrArg List.head? h
    contradiction

def image (p : Input) : Rules := tieSys (chainE p)

/-- The inclusions concern only the output of a fixed construction. -/
def Between {α : Type} (u : α → Rules) (X : Rules → Prop) : Prop :=
  (∀ p, NatPolyOriented (u p) → X (u p)) ∧ (∀ p, X (u p) → CofinalDrop (u p))

theorem exponential_between {α : Type} {u : α → Rules} (h : ∀ p, u p ≠ []) :
    Between u ExpOriented :=
  ⟨fun _ hp => exp_of_nat hp, fun p hp => cofinal_of_exp (h p) hp⟩

theorem removal_between {α : Type} {u : α → Rules} (h : ∀ p, u p ≠ []) :
    Between u (fun rs => ∃ c, ExpRemovesFrom c rs) :=
  ⟨fun p hp => ⟨0, expRemovesFrom_of_oriented (h p) (expFrom_of_nat 0 hp)⟩, by
    rintro p ⟨_, hc⟩
    exact cofinal_of_removal hc⟩

theorem recovered {α : Type} {t : α → Eqs} {X : Rules → Prop}
    (hx : Between (fun a => tieSys (t a)) X) (a : α) :
    (∃ μ : ℕ → ℕ, (∀ k, 1 ≤ μ k) ∧ Solves μ (t a)) ↔ X (tieSys (t a)) :=
  ⟨fun h => hx.1 a (natTie_of_solves h), fun h =>
    (tie_exp_iff _).1.mp ((tie_cofinal_iff _).mp (hx.2 a h))⟩

theorem on_image {X : Rules → Prop} (hX : Between image X) :
    Primrec image ∧ (∀ p, ProperPair (image p) ∧ StrTerminates (image p)) ∧
    ∀ p, (SolvablePos ℕ p ↔ X (image p)) :=
  ⟨tieSys_primrec.comp chainE_primrec, fun p => ⟨proper (chainE p), tie_terminates (chainE p)⟩,
    fun p => (chainE_solvable p).symm.trans (recovered (t := chainE) hX p)⟩

/-- Composition turns a partial program on a computable image into a total program. -/
theorem no_partial {α β : Type} [Primcodable α] [Primcodable β] {H : α → Prop}
    (h : ¬ ComputablePred H) {u : α → β} (hu : Computable u)
    {f : β →. Bool} (hf : Partrec f)
    (ok : ∀ x, ∃ b, b ∈ f (u x) ∧ (b = true ↔ H x)) : False := by
  choose g hg hgH using ok
  have cg : Computable g := by
    change Partrec (fun x => Part.some (g x))
    have eq : (fun x => Part.some (g x)) = (fun x => f (u x)) := by
      funext x
      exact (Part.eq_some_iff.mpr (hg x)).symm
    rw [eq]
    exact hf.comp hu
  apply h
  apply ComputablePred.computable_iff.mpr
  refine ⟨g,cg,?_⟩
  funext x
  exact propext (hgH x).symm

/-- A program cannot decide a predicate in the interval even on the displayed family. -/
theorem partial_on_image {X : Rules → Prop} (hX : Between image X)
    (h10 : ¬ ComputablePred (SolvablePos ℕ)) :
    ¬ ∃ f : Rules →. Bool, Partrec f ∧
      ∀ p, ∃ b, b ∈ f (image p) ∧ (b = true ↔ X (image p)) := by
  rintro ⟨f,hf,h⟩
  obtain ⟨hr,_,he⟩ := on_image hX
  apply no_partial h10 hr.to_comp hf
  intro p
  obtain ⟨b,hb,e⟩ := h p
  exact ⟨b,hb,e.trans (he p).symm⟩

/-- The term rule is independent of the choice of starting value. -/
theorem term_some_tail (h10 : ¬ ComputablePred (SolvablePos ℕ)) :
    ¬ ∃ f : (List ℕ × List ℕ) →. Bool, Partrec f ∧
      ∀ x, TermTerminates x → ∃ b, b ∈ f x ∧
        (b = true ↔ ∃ c, ExpTermOrientable c x) := by
  rintro ⟨f,hf,h⟩
  obtain ⟨hc,ht,he⟩ := solvablePos_reduces_expTerm 0
  apply no_partial h10 hc hf
  intro p
  obtain ⟨b,hb,e⟩ := h _ (ht p)
  refine ⟨b,hb,e.trans ⟨?_,fun hp => ⟨0,(he p).mp hp⟩⟩⟩
  rintro ⟨c,hc'⟩
  exact ((solvablePos_reduces_expTerm c).2.2 p).mpr hc'

/-! ## The same four symbols, with a fixed witness of termination -/

def safeL (p : Input) := bT (aT (givenL p) (givenR p)) oT
def safeR (p : Input) := aT (givenR p) (givenR p)
def safeCode (p : Input) : Rule := (code (safeL p), code (safeR p))

/-- The second assignment is affine and independent of the equation. -/
def safeF : Fns where
  o := 0
  z := 0
  a x y := x + y
  b x y := 2*x + y + 1
  u _ x := x + 1

theorem safe_mono : Mono safeF 0 where
  o := le_rfl
  z := le_rfl
  a _ _ _ _ := Nat.zero_le _
  b _ _ _ _ := Nat.zero_le _
  u _ _ _ := Nat.zero_le _
  a_left _ _ y _ _ h := Nat.add_lt_add_right h y
  a_right x _ _ _ _ h := Nat.add_lt_add_left h x
  b_left x x' y _ _ h := by
    change 2*x + y + 1 < 2*x' + y + 1
    omega
  b_right x y y' _ _ h := by
    change 2*x + y + 1 < 2*x + y' + 1
    omega
  u_lt _ _ _ _ h := Nat.succ_lt_succ h

def safeI : NatAlgebra (sig ℕ) 0 := safe_mono.alg

theorem safe_exponential : safeI.Exponential :=
  safe_mono.alg_exponential (.add .fst .snd)
    (.add (.add (.mul (.const 2) .fst) .snd) (.const 1)) (fun _ => .add .id (.const 1))

theorem safe_orients (p : Input) : safeI.Orients (safeL p) (safeR p) := by
  intro α _
  unfold safeL safeR
  rw [safeI.eval_bT, safeI.eval_aT, safeI.eval_aT]
  change safeI.eval α (givenR p) + safeI.eval α (givenR p) <
    2*(safeI.eval α (givenL p) + safeI.eval α (givenR p)) + 0 + 1
  omega

theorem safe_terminates (p : Input) (Y : Type) :
    WellFounded fun t' t : Term (sig ℕ) Y => RuleStep (safeL p) (safeR p) t t' :=
  safeI.terminates (safe_orients p)

theorem safe_four (p : Input) :
    Four (safeL p) ∧ Four (safeR p) ∧ (∀ x, safeL p ≠ .var x) ∧ safeL p ≠ safeR p ∧
      ∀ x, Occurs x (safeR p) → Occurs x (safeL p) := by
  refine ⟨.b (.a (four_sumT _) (four_sumT _)) .o, .a (four_sumT _) (four_sumT _),
    (fun _ h => by cases h), (fun h => by cases h), ?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := hx
  refine ⟨(0 : Fin 2), ?_⟩
  change Occurs x (aT (givenL p) (givenR p))
  refine ⟨(1 : Fin 2), ?_⟩
  change Occurs x (givenR p)
  change Fin 2 at j
  fin_cases j <;> exact hj

theorem safe_iff (p : Input) : fixI.Orients (safeL p) (safeR p) ↔ ¬ SolvablePos ℕ p := by
  rw [← fix_orients_iff]
  unfold safeL safeR NatAlgebra.Orients
  apply forall_congr'
  intro α
  apply forall_congr'
  intro _
  rw [fixI.eval_bT, fixI.eval_aT, fixI.eval_aT]
  change fixI.eval α (givenR p) + fixI.eval α (givenR p) <
    (fixI.eval α (givenL p) + fixI.eval α (givenR p)) * 0 +
      (fixI.eval α (givenL p) + fixI.eval α (givenR p)) + 0 ↔ _
  simp

theorem safe_primrec : Primrec safeCode := by
  have h₁ : Primrec fun p : Input => p.1 := Primrec.fst
  have h₂ : Primrec fun p : Input => p.2 := Primrec.snd
  have hl : Primrec fun p => code (givenL p) :=
    code_sumT_primrec (Primrec.list_append.comp (mulP_flat_primrec.comp h₁ h₁)
      (mulP_flat_primrec.comp h₂ h₂))
  have hr : Primrec fun p => code (givenR p) :=
    code_sumT_primrec (Primrec.list_append.comp (mulP_flat_primrec.comp h₁ h₂)
      (mulP_flat_primrec.comp h₁ h₂))
  refine Primrec.pair (f := fun p => code (safeL p)) (g := fun p => code (safeR p)) ?_ ?_
  · exact (Primrec.list_cons.comp (Primrec.const 3)
      (Primrec.list_append.comp (Primrec.list_cons.comp (Primrec.const 2)
        (Primrec.list_append.comp hl hr)) (Primrec.const [0]))).of_eq fun p => by
          rw [safeL, code_bT, code_aT, code_oT]
  · exact (Primrec.list_cons.comp (Primrec.const 2)
      (Primrec.list_append.comp hr hr)).of_eq fun p => by rw [safeR, code_aT]

/-- Even a supplied proof of termination by the second fixed assignment does not decide
the comparison for the first assignment. -/
theorem no_fixed_check (h10 : ¬ ComputablePred (SolvablePos ℕ)) :
    ¬ ∃ f : Rule →. Bool, Partrec f ∧
      ∀ l r : Term (sig ℕ) ℕ, Four l → Four r → (∀ x, l ≠ .var x) → l ≠ r →
      (∀ x, Occurs x r → Occurs x l) → safeI.Orients l r →
      ∃ b, b ∈ f (code l, code r) ∧ (b = true ↔ fixI.Orients l r) := by
  rintro ⟨f,hf,h⟩
  apply no_partial (H := fun p => ¬ SolvablePos ℕ p)
    (fun hp => h10 (hp.not.of_eq fun _ => not_not)) safe_primrec.to_comp hf
  intro p
  obtain ⟨hl,hr,hn,hne,hv⟩ := safe_four p
  obtain ⟨b,hb,e⟩ := h _ _ hl hr hn hne hv (safe_orients p)
  exact ⟨b,hb,e.trans (safe_iff p)⟩

end ObservationBoundary.Meta.MatrixTermination.Problem28
