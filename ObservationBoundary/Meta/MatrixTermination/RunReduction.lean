/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.AnyDimensionReduction
import ObservationBoundary.Meta.MatrixTermination.QueueMachineHalting
import ObservationBoundary.Meta.MatrixTermination.RunObserver

set_option autoImplicit false

/-!
# One rule in some dimension and the end of a run

The equations of a queue machine and a start word are the equations of one rewrite rule. An orientation of this
rule by matrices of any dimension is a finite observer of the run, so the run ends. A run with `T` steps gives an
orientation of dimension `T + 1`. For the machine of `QueueMachineHalting.lean` this gives the theorem that no
algorithm decides if one rewrite rule has an orientation by matrices of some dimension. The theorem has no
hypothesis about another undecidable problem.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

section Equivalence

variable {Q A : Type} {M : QueueMachine Q A} {nq : Q → ℕ} {nm : A → ℕ} {z₀ q₀ : Q}
  {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- An orientation ends the run. If a matrix interpretation of any dimension over `R` orients the rule
of the machine and the start word, then the machine reaches the state `z₀`. -/
theorem reaches_of_orients [Archimedean R] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (φ : R →+* K) (hφ : Function.Injective φ) (hpos : ∀ r, 0 ≤ φ r) {Ql : List Q}
    {Al : List A} (hQ : ∀ q, q ∈ Ql) (hA : ∀ b, b ∈ Al) {w : List A} (hne : ∀ i, (M.run (q₀, w) i).2 ≠ [])
    {D : ℕ} {J : Set (Fin D)} {δ : R} (hδ : 0 < δ) {I : Interpretation R (sig ℕ) D}
    (h : I.Orients J δ (ruleTL (runNames nq nm Ql Al) (runEqs M nq nm z₀ q₀ Ql Al (w.map nm)))
      (ruleTR (runNames nq nm Ql Al) (runEqs M nq nm z₀ q₀ Ql Al (w.map nm)))) :
    M.Reaches (q₀, w) z₀ := by
  obtain ⟨F, ⟨r, s, hrs⟩, hF, hc, he⟩ := front_of_orients hδ h
  let T : Matrix (Fin D) (Fin D) R →+* Matrix (Fin D) (Fin D) K := φ.mapMatrix
  have hsum : ∀ ws : List (List ℕ), T (sumW (fun s => matU I (2 * s)) ws) =
      sumW (fun s => T (matU I (2 * s))) ws := by
    intro ws
    unfold sumW matW
    rw [map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    show T ((v.map fun s => matU I (2 * s)).prod) = _
    rw [map_list_prod, List.map_map]
    rfl
  refine reaches_of_front (nq := nq) (nm := nm) (Ql := Ql) (Al := Al) (F := T F)
    (a := fun s => T (matU I (2 * s))) ?_ (fun i j => hpos _) ?_ (fun s i j => hpos _) hQ hA hne
    (fun s hs => ?_) fun e he' => ?_
  · rw [← map_mul, hF]
  · intro h0
    exact hrs (hφ ((congrFun (congrFun h0 r) s).trans (map_zero φ).symm))
  · rw [← map_mul, ← map_mul, hc s hs]
  · rw [← hsum, ← hsum, ← map_mul, ← map_mul, he e he']

/-- The end of the run gives an orientation. If the machine is in the state `z₀` at step `T`, then a
monotone interpretation of dimension `T + 1` orients the rule. Its matrices have entries at most two, and its
vectors have entries at most one. -/
theorem orients_of_reaches (hnq : Function.Injective nq) (hnm : Function.Injective nm) (Ql : List Q)
    (Al : List A) {w : List A} {T : ℕ} (hT : (M.run (q₀, w) T).1 = z₀) :
    ∃ I : Interpretation R (sig ℕ) (T + 1), I.IsMonotone {0} ∧
      ((∀ s q i k, I.mat s q i k ≤ 2) ∧ ∀ s i, I.const s i ≤ 1) ∧
        I.Orients {0} 1 (ruleTL (runNames nq nm Ql Al) (runEqs M nq nm z₀ q₀ Ql Al (w.map nm)))
          (ruleTR (runNames nq nm Ql Al) (runEqs M nq nm z₀ q₀ Ql Al (w.map nm))) := by
  have hj : (0 : Fin (T + 1)) ∈ ({0} : Set (Fin (T + 1))) := rfl
  obtain ⟨h1, h2⟩ := tau_orients_of_solution (R := R) hj 1 (runNames nq nm Ql Al)
    (solution_of_run hnq hnm hT Ql Al)
  refine ⟨_, h2 fun s i hi => ⟨i, hi, ?_⟩, solI_entries (fun s i k => ?_) 1 0, h1⟩
  · show 1 ≤ (1 : Matrix _ _ R) i i + _
    rw [Matrix.one_apply_eq]
    exact le_add_of_nonneg_right (zero_le _)
  · show (1 : Matrix _ _ R) i k + cellM M nq nm (q₀, w) T (s / 2) i k ≤ 2
    have h3 : (1 : Matrix (Fin (T + 1)) (Fin (T + 1)) R) i k ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs
      · exact le_rfl
      · exact zero_le _
    have h4 := add_le_add h3 (cellM_le_one (R := R) (M := M) (nq := nq) (nm := nm) (q₀, w) T (s / 2) i k)
    rwa [one_add_one_eq_two] at h4

end Equivalence

/-! ## The code of the rule is primitive recursive in the start word -/

theorem posS_primrec : Primrec posS :=
  Primrec.list_flatMap Primrec.id ((Primrec.fst.comp expand_primrec).comp Primrec.snd).to₂

theorem negS_primrec : Primrec negS :=
  Primrec.list_flatMap Primrec.id ((Primrec.snd.comp expand_primrec).comp Primrec.snd).to₂

theorem relE_primrec : Primrec₂ relE := by
  have h : ∀ {f g : List (List ℕ) × List (List ℕ) → List (List ℕ)}, Primrec f → Primrec g →
      Primrec fun p => ([] :: (posS (f p) ++ negS (g p)) : List (List ℕ)) := fun hf hg =>
    Primrec.list_cons.comp (Primrec.const [])
      (Primrec.list_append.comp (posS_primrec.comp hf) (negS_primrec.comp hg))
  exact (Primrec.pair (h Primrec.fst Primrec.snd) (h Primrec.snd Primrec.fst)).to₂

theorem zeros_primrec : Primrec fun n : ℕ => List.replicate n 0 :=
  (Primrec.list_map Primrec.list_range (Primrec.const 0).to₂).of_eq fun n => by
    rw [List.map_const', List.length_range]

theorem writeEqs_primrec (p : List ℕ) : Primrec (writeEqs p) := by
  have hz : Primrec fun q : List ℕ × ℕ => List.replicate q.2 0 := zeros_primrec.comp Primrec.snd
  have hl : Primrec fun q : List ℕ × ℕ => letterN (q.1.getD q.2 0) :=
    linear_primrec ((Primrec.list_getD 0).comp Primrec.fst Primrec.snd) 2 10
  have h1 : Primrec fun q : List ℕ × ℕ => [p ++ (List.replicate q.2 0 ++ [letterN (q.1.getD q.2 0)])] :=
    Primrec.list_cons.comp (Primrec.list_append.comp (Primrec.const p)
      (Primrec.list_append.comp hz (Primrec.list_cons.comp hl (Primrec.const [])))) (Primrec.const [])
  have h2 : Primrec fun q : List ℕ × ℕ => [p ++ List.replicate q.2 0] :=
    Primrec.list_cons.comp (Primrec.list_append.comp (Primrec.const p) hz) (Primrec.const [])
  exact Primrec.list_map (Primrec.list_range.comp Primrec.list_length) (relE_primrec.comp h1 h2).to₂

theorem startEqs_primrec (i : ℕ) : Primrec (startEqs i) := by
  have h1 : Primrec fun v : List ℕ => [[2] ++ List.replicate v.length 0] :=
    Primrec.list_cons.comp (Primrec.list_append.comp (Primrec.const [2])
      (zeros_primrec.comp Primrec.list_length)) (Primrec.const [])
  exact Primrec.list_cons.comp (Primrec.const _) (Primrec.list_cons.comp
    (relE_primrec.comp (Primrec.const [[2, 8]]) h1) (writeEqs_primrec [2]))

/-- The code of the rule of a machine and the names of a start word. -/
noncomputable def runCode {Q A : Type} (M : QueueMachine Q A) (nq : Q → ℕ) (nm : A → ℕ) (z₀ q₀ : Q)
    (Ql : List Q) (Al : List A) (v : List ℕ) : List ℕ × List ℕ :=
  tauCode (runNames nq nm Ql Al, runEqs M nq nm z₀ q₀ Ql Al v)

/-- The code. For a fixed machine the code of the rule is primitive recursive in the start word. -/
theorem runCode_primrec {Q A : Type} (M : QueueMachine Q A) (nq : Q → ℕ) (nm : A → ℕ) (z₀ q₀ : Q)
    (Ql : List Q) (Al : List A) : Primrec (runCode M nq nm z₀ q₀ Ql Al) :=
  tauCode_primrec.comp (Primrec.pair (Primrec.const _)
    (Primrec.list_append.comp (Primrec.const _) (startEqs_primrec _)))

/-! ## The theorem -/

section Theorems

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [Archimedean R] {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Archimedean K]

/-- The rule of a machine and a start word has the following properties. The quadratic
interpretation orients it. A matrix interpretation of some dimension over `R` orients it if and only if the
machine reaches `z₀`. A monotone interpretation of some dimension with entries at most two orients it if and only
if the machine reaches `z₀`. -/
theorem run_dimension_iff (φ : R →+* K) (hφ : Function.Injective φ) (hpos : ∀ r, 0 ≤ φ r) {Q A : Type}
    {M : QueueMachine Q A} {nq : Q → ℕ} {nm : A → ℕ} (hnq : Function.Injective nq)
    (hnm : Function.Injective nm) {z₀ q₀ : Q} {Ql : List Q} {Al : List A} (hQ : ∀ q, q ∈ Ql)
    (hA : ∀ b, b ∈ Al) {w : List A} (hne : ∀ i, (M.run (q₀, w) i).2 ≠ []) :
    TQuadOrientable (runCode M nq nm z₀ q₀ Ql Al (w.map nm)) ∧
      (SomeOrientable R (runCode M nq nm z₀ q₀ Ql Al (w.map nm)) ↔ M.Reaches (q₀, w) z₀) ∧
        (SmallOrientable R (runCode M nq nm z₀ q₀ Ql Al (w.map nm)) ↔ M.Reaches (q₀, w) z₀) := by
  have hsmall : M.Reaches (q₀, w) z₀ → SmallOrientable R (runCode M nq nm z₀ q₀ Ql Al (w.map nm)) := by
    rintro ⟨T, hT⟩
    obtain ⟨I, h1, h2, h3⟩ := orients_of_reaches (R := R) hnq hnm Ql Al hT
    exact ⟨_, _, rfl, rfl, T, I, h1, h2, h3⟩
  refine ⟨⟨_, _, rfl, rfl, ruleT_quad _ fun e he => ?_⟩, ⟨?_, fun h => ?_⟩, ⟨?_, hsmall⟩⟩
  · obtain ⟨B, C, rfl⟩ := runEqs_form M nq nm he
    exact relE_nonempty B C
  · rintro ⟨D, J, δ, hδ, l, r, hl, hr, I, h⟩
    have e1 := code_injective hl
    have e2 := code_injective hr
    subst e1 e2
    exact reaches_of_orients φ hφ hpos hQ hA hne hδ h
  · obtain ⟨l, r, hl, hr, D, I, _, _, h1⟩ := hsmall h
    exact ⟨D + 1, {0}, 1, one_pos, l, r, hl, hr, I, h1⟩
  · rintro ⟨l, r, hl, hr, D, I, _, _, h⟩
    have e1 := code_injective hl
    have e2 := code_injective hr
    subst e1 e2
    exact reaches_of_orients φ hφ hpos hQ hA hne one_pos h

/-- The theorem for some dimension. Let `X` be a property of rules that holds if a monotone matrix
interpretation over the natural numbers of some dimension with entries at most two orients the rule, and that
implies an orientation by a matrix interpretation over `R` of some dimension. No computable function gives the
right answer for `X` on every rule that a quadratic interpretation over the natural numbers orients. The theorem
has no hypothesis about another undecidable problem. -/
theorem no_algorithm_some_dimension (φ : R →+* K) (hφ : Function.Injective φ) (hpos : ∀ r, 0 ≤ φ r)
    {X : List ℕ × List ℕ → Prop} (h1 : ∀ c, SmallOrientable ℕ c → X c) (h2 : ∀ c, X c → SomeOrientable R c) :
    ¬ ∃ f : List ℕ × List ℕ → Bool, Computable f ∧ ∀ c, TQuadOrientable c → (f c = true ↔ X c) := by
  rintro ⟨f, hf, h⟩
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
  have key : ∀ n, f (runCode M nq nm z₀ q₀ Ql Al ((w n).map nm)) = true ↔ M.Reaches (q₀, w n) z₀ := by
    intro n
    obtain ⟨hq, _, hN⟩ := run_dimension_iff (Nat.castRingHom ℚ) Nat.cast_injective
      (fun r => Nat.cast_nonneg r) hnq hnm (z₀ := z₀) mQ mA (hne n)
    obtain ⟨_, hR, _⟩ := run_dimension_iff φ hφ hpos hnq hnm (z₀ := z₀) mQ mA (hne n)
    exact ⟨fun h3 => hR.1 (h2 _ ((h _ hq).1 h3)), fun h3 => (h _ hq).2 (h1 _ (hN.2 h3))⟩
  refine hsep ⟨fun n => !f (runCode M nq nm z₀ q₀ Ql Al ((w n).map nm)), ?_, fun n => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩
  · exact Primrec.not.to_comp.comp (hf.comp ((runCode_primrec M nq nm z₀ q₀ Ql Al).comp hw).to_comp)
  · show (!f (runCode M nq nm z₀ q₀ Ql Al ((w n).map nm))) = false
    rw [(key n).2 h3]
    rfl
  · have h4 : f (runCode M nq nm z₀ q₀ Ql Al ((w n).map nm)) = false :=
      Bool.eq_false_iff.2 fun h5 => QueueMachine.not_both hz hz₀ hz₁ ((key n).1 h5) h3
    show (!f (runCode M nq nm z₀ q₀ Ql Al ((w n).map nm))) = true
    rw [h4]
    rfl

end Theorems

end ObservationBoundary.Meta.MatrixTermination
