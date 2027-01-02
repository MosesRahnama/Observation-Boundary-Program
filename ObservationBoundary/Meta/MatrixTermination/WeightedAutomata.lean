/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunStringsReduction
import ObservationBoundary.Meta.MatrixTermination.FiveStringRulesModel

set_option autoImplicit false

/-!
# Weighted automata and matrix interpretations of strings

Gebhardt and Waldmann (Acta Cybernetica 19, 2009) describe termination proofs for string rewriting by weighted automata.
An automaton has a matrix for each letter, an initial state and a final state. The loops of both states have a weight of
at least one. The automaton is strictly compatible with a system if no entry increases along a rule and if the entry of
the initial and the final state decreases strictly.

An automaton with `d` states gives an interpretation of dimension `d` that orients the same finite systems. An
interpretation of dimension `D` gives an automaton with `D + 1` states and a final state without other transitions. So
the theorems on interpretations give two theorems on automata. No algorithm decides if a terminating system has an
automaton with some number of states. For each `D`, no algorithm decides for five rules if there is an automaton with
`D + 1` states over the natural numbers with such a final state.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Automata -/

section Automata

variable {R : Type*} [CommSemiring R] [LinearOrder R]

/-- An automaton with the matrices `A`, the initial state `i` and the final state `f` is strictly compatible with a
system: the loops of `i` and `f` have a weight of at least one, no entry increases along a rule, and the entry at
`(i, f)` decreases strictly. -/
structure Compatible {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) R) (i f : Fin d) (rs : List (List ℕ × List ℕ)) :
    Prop where
  initial : ∀ a, 1 ≤ A a i i
  final : ∀ a, 1 ≤ A a f f
  weak : ∀ ρ ∈ rs, ∀ p q, matW A ρ.2 p q ≤ matW A ρ.1 p q
  strict : ∀ ρ ∈ rs, matW A ρ.2 i f < matW A ρ.1 i f

/-- The final state has a loop of weight one for each letter and no other transition. -/
def UnitFinal {d : ℕ} (A : ℕ → Matrix (Fin d) (Fin d) R) (f : Fin d) : Prop :=
  ∀ a q, A a f q = if q = f then 1 else 0

variable [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

/-- Finitely many strict inequalities have a common positive gap. -/
theorem exists_gap {ι : Type*} (l : List ι) (x y : ι → R) (h : ∀ k ∈ l, x k < y k) :
    ∃ δ : R, 0 < δ ∧ ∀ k ∈ l, x k + δ ≤ y k := by
  induction l with
  | nil => exact ⟨1, zero_lt_one, fun _ hk => absurd hk List.not_mem_nil⟩
  | cons k l ih =>
    obtain ⟨δ, hδ, h1⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    obtain ⟨e, he⟩ := exists_add_of_le (h k List.mem_cons_self).le
    have he0 : 0 < e := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have h2 := h k List.mem_cons_self
      rw [he, h0, add_zero] at h2
      exact lt_irrefl _ h2
    refine ⟨min δ e, lt_min hδ he0, fun j hj => ?_⟩
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [he]
      exact add_le_add le_rfl (min_le_right _ _)
    · exact (add_le_add le_rfl (min_le_left _ _)).trans (h1 j hj)

omit [IsStrictOrderedRing R] in
/-- **N157, the shifted interpretation.** For the matrices of an automaton and its final state `f` there are vectors `c`
with `A a * e = e + c a` for the unit vector `e` of `f`. The function of a letter is `x ↦ A a * (x + e) - e`. -/
theorem exists_shift {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) R} {f : Fin d} (hf : ∀ a, 1 ≤ A a f f) :
    ∃ c : ℕ → Fin d → R, ∀ a p, A a p f = (Pi.single f 1 : Fin d → R) p + c a p := by
  have h : ∀ a p, ∃ e, A a p f = (Pi.single f 1 : Fin d → R) p + e := fun a p => by
    refine exists_add_of_le ?_
    by_cases hp : p = f
    · subst hp
      rw [Pi.single_eq_same]
      exact hf a
    · rw [Pi.single_eq_of_ne hp]
      exact zero_le _
  choose c hc using h
  exact ⟨c, hc⟩

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
/-- The column of the final state in the matrix of a word is the vector of the word, shifted by the unit vector. -/
theorem matW_shift {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) R} {f : Fin d} {c : ℕ → Fin d → R}
    (hc : ∀ a p, A a p f = (Pi.single f 1 : Fin d → R) p + c a p) (w : List ℕ) (p : Fin d) :
    matW A w p f = (Pi.single f 1 : Fin d → R) p + wvec (⟨fun a _ => A a, c⟩ : Interpretation R strSig d) w p := by
  induction w generalizing p with
  | nil =>
    rw [matW_nil, Matrix.one_apply]
    show _ = _ + (0 : R)
    rw [add_zero, Pi.single_apply]
  | cons a w ih =>
    rw [matW_cons, Matrix.mul_apply]
    show _ = _ + ((∑ q, A a p q * wvec (⟨fun a _ => A a, c⟩ : Interpretation R strSig d) w q) + c a p)
    rw [Finset.sum_congr rfl fun q _ => by rw [ih q, mul_add], Finset.sum_add_distrib]
    have h1 : ∑ q, A a p q * (Pi.single f 1 : Fin d → R) q = A a p f := by
      rw [Finset.sum_eq_single f (fun q _ hq => by rw [Pi.single_eq_of_ne hq, mul_zero])
        fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, mul_one]
    rw [h1, hc a p]
    ring

/-- An automaton with `d` states gives a monotone interpretation of dimension `d` with the same matrices. For
each finite system the automaton is strictly compatible with the system if and only if the interpretation orients all
rules for some step. -/
theorem exists_interpretation [Archimedean R] {d : ℕ} {A : ℕ → Matrix (Fin d) (Fin d) R} {i f : Fin d}
    (hi : ∀ a, 1 ≤ A a i i) (hf : ∀ a, 1 ≤ A a f f) :
    ∃ I : Interpretation R strSig d, I.IsMonotone {i} ∧ ∀ rs : List (List ℕ × List ℕ),
      Compatible A i f rs ↔ ∃ δ : R, 0 < δ ∧ ∀ ρ ∈ rs, I.Orients {i} δ (strT ρ.1) (strT ρ.2) := by
  obtain ⟨c, hc⟩ := exists_shift hf
  have key := matW_shift hc
  refine ⟨⟨fun a _ => A a, c⟩, fun a _ j hj => ⟨i, rfl, ?_⟩, fun rs => ⟨fun h => ?_, ?_⟩⟩
  · rw [Set.mem_singleton_iff.1 hj]
    exact hi a
  · obtain ⟨δ, hδ, hgap⟩ := exists_gap rs (fun ρ => matW A ρ.2 i f) (fun ρ => matW A ρ.1 i f) h.strict
    refine ⟨δ, hδ, fun ρ hρ α => ?_⟩
    have hM : ∀ p, (matW A ρ.2 *ᵥ α ()) p ≤ (matW A ρ.1 *ᵥ α ()) p := fun p => by
      show ∑ q, matW A ρ.2 p q * α () q ≤ ∑ q, matW A ρ.1 p q * α () q
      exact Finset.sum_le_sum fun q _ => mul_le_mul_right' (h.weak ρ hρ p q) _
    rw [eval_strT, eval_strT]
    refine ⟨fun p => add_le_add (hM p) ?_, i, rfl, ?_⟩
    · have h1 := h.weak ρ hρ p f
      rw [key, key] at h1
      exact le_of_add_le_add_left h1
    · have h1 := hgap ρ hρ
      simp only [key] at h1
      rw [add_assoc] at h1
      show (matW A ρ.2 *ᵥ α ()) i + _ + δ ≤ (matW A ρ.1 *ᵥ α ()) i + _
      rw [add_assoc]
      exact add_le_add (hM i) (le_of_add_le_add_left h1)
  · rintro ⟨δ, hδ, h⟩
    have hM : ∀ ρ ∈ rs, ∀ p q, matW A ρ.2 p q ≤ matW A ρ.1 p q := fun ρ hρ p q =>
      matW_le_of_weak (h ρ hρ).weak p q
    refine ⟨hi, hf, hM, fun ρ hρ => ?_⟩
    obtain ⟨_, j, hj, h1⟩ := h ρ hρ 0
    rw [Set.mem_singleton_iff.1 hj, eval_strT, eval_strT] at h1
    simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add] at h1
    rw [key, key]
    exact (add_lt_add_iff_left _).2 ((lt_add_of_pos_right _ hδ).trans_le h1)

end Automata

/-! ## The automaton of an interpretation -/

section Bordered

variable {R : Type*} [CommSemiring R] {D : ℕ}

/-- The automaton of an interpretation: one more state, with a loop of weight one for each letter and no other
transition. The vector of a letter gives the transitions into this state. -/
def border (I : Interpretation R strSig D) (a : ℕ) : Matrix (Fin (D + 1)) (Fin (D + 1)) R :=
  Matrix.of fun p q => Fin.lastCases (motive := fun _ => R) (Fin.lastCases (motive := fun _ => R) 1 (fun _ => 0) q)
    (fun p' => Fin.lastCases (motive := fun _ => R) (lvec I a p') (fun q' => lmat I a p' q') q) p

variable (I : Interpretation R strSig D)

theorem border_ll (a : ℕ) : border I a (Fin.last D) (Fin.last D) = 1 := by simp [border]

theorem border_lc (a : ℕ) (q : Fin D) : border I a (Fin.last D) q.castSucc = 0 := by simp [border]

theorem border_cl (a : ℕ) (p : Fin D) : border I a p.castSucc (Fin.last D) = lvec I a p := by simp [border]

theorem border_cc (a : ℕ) (p q : Fin D) : border I a p.castSucc q.castSucc = lmat I a p q := by simp [border]

theorem border_unitFinal [LinearOrder R] : UnitFinal (border I) (Fin.last D) := fun a q => by
  refine Fin.lastCases ?_ (fun q => ?_) q
  · rw [border_ll, if_pos rfl]
  · rw [border_lc, if_neg (Fin.castSucc_lt_last q).ne]

/-- The matrix of a word in the automaton of an interpretation consists of the matrix and the vector of the
word. -/
theorem matW_border (w : List ℕ) :
    (∀ p q : Fin D, matW (border I) w p.castSucc q.castSucc = matW (lmat I) w p q) ∧
      (∀ p : Fin D, matW (border I) w p.castSucc (Fin.last D) = wvec I w p) ∧
      (∀ q : Fin D, matW (border I) w (Fin.last D) q.castSucc = 0) ∧
      matW (border I) w (Fin.last D) (Fin.last D) = 1 := by
  induction w with
  | nil =>
    refine ⟨fun p q => ?_, fun p => ?_, fun q => ?_, ?_⟩
    · rw [matW_nil, matW_nil, Matrix.one_apply, Matrix.one_apply]
      simp only [Fin.castSucc_inj]
    · rw [matW_nil, Matrix.one_apply_ne (Fin.castSucc_lt_last p).ne]
      rfl
    · rw [matW_nil, Matrix.one_apply_ne (Fin.castSucc_lt_last q).ne']
    · rw [matW_nil, Matrix.one_apply_eq]
  | cons a w ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨fun p q => ?_, fun p => ?_, fun q => ?_, ?_⟩
    · rw [matW_cons, matW_cons, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, h3, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun k _ => by rw [border_cc, h1]
    · rw [matW_cons, Matrix.mul_apply, Fin.sum_univ_castSucc, h4, mul_one, border_cl]
      show _ = (∑ k, lmat I a p k * wvec I w k) + lvec I a p
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [border_cc, h2]
    · rw [matW_cons, Matrix.mul_apply, Fin.sum_univ_castSucc, h3, mul_zero, add_zero]
      exact Finset.sum_eq_zero fun k _ => by rw [border_lc, zero_mul]
    · rw [matW_cons, Matrix.mul_apply, Fin.sum_univ_castSucc, h4, border_ll, mul_one]
      rw [Finset.sum_eq_zero fun k _ => by rw [border_lc, zero_mul], zero_add]

/-- A monotone interpretation of dimension `D` with one strict coordinate gives an automaton with `D + 1`
states that is strictly compatible with each system the interpretation orients. -/
theorem compatible_border [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] [Archimedean R]
    {j : Fin D} (hm : I.IsMonotone {j}) {δ : R} (hδ : 0 < δ) {rs : List (List ℕ × List ℕ)}
    (h : ∀ ρ ∈ rs, I.Orients {j} δ (strT ρ.1) (strT ρ.2)) :
    Compatible (border I) j.castSucc (Fin.last D) rs := by
  refine ⟨fun a => ?_, fun a => (border_ll I a).ge, fun ρ hρ p q => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨k, hk, h1⟩ := hm a (0 : Fin 1) j rfl
    rw [Set.mem_singleton_iff.1 hk] at h1
    rw [border_cc]
    exact h1
  · obtain ⟨a1, a2, a3, a4⟩ := matW_border I ρ.1
    obtain ⟨b1, b2, b3, b4⟩ := matW_border I ρ.2
    refine Fin.lastCases ?_ (fun p => ?_) p
    · refine Fin.lastCases ?_ (fun q => ?_) q
      · rw [a4, b4]
      · rw [a3, b3]
    · refine Fin.lastCases ?_ (fun q => ?_) q
      · rw [a2, b2]
        exact wvec_le_of_weak (h ρ hρ).weak p
      · rw [a1, b1]
        exact matW_le_of_weak (h ρ hρ).weak p q
  · rw [(matW_border I ρ.1).2.1, (matW_border I ρ.2).2.1]
    obtain ⟨_, k, hk, h1⟩ := h ρ hρ 0
    rw [Set.mem_singleton_iff.1 hk, eval_strT, eval_strT] at h1
    simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add] at h1
    exact (lt_add_of_pos_right _ hδ).trans_le h1

end Bordered

/-! ## A final state without other transitions -/

section Unit

/-- The interpretation of an automaton with such a final state `f`: the coordinates are the other states. -/
def inner {D : ℕ} (A : ℕ → Matrix (Fin (D + 1)) (Fin (D + 1)) ℕ) (f : Fin (D + 1)) : Interpretation ℕ strSig D :=
  ⟨fun a _ => Matrix.of fun p q => A a (f.succAbove p) (f.succAbove q), fun a p => A a (f.succAbove p) f⟩

/-- For a final state without other transitions the matrix and the vector of a word in the interpretation are
the entries of the matrix of the word in the automaton. -/
theorem matW_inner {D : ℕ} {A : ℕ → Matrix (Fin (D + 1)) (Fin (D + 1)) ℕ} {f : Fin (D + 1)} (hu : UnitFinal A f)
    (w : List ℕ) :
    (∀ p q : Fin D, matW A w (f.succAbove p) (f.succAbove q) = matW (lmat (inner A f)) w p q) ∧
      (∀ p : Fin D, matW A w (f.succAbove p) f = wvec (inner A f) w p) ∧
      (∀ q : Fin D, matW A w f (f.succAbove q) = 0) ∧ matW A w f f = 1 := by
  induction w with
  | nil =>
    refine ⟨fun p q => ?_, fun p => ?_, fun q => ?_, ?_⟩
    · rw [matW_nil, matW_nil, Matrix.one_apply, Matrix.one_apply]
      simp only [Fin.succAbove_right_inj]
    · rw [matW_nil, Matrix.one_apply_ne (Fin.succAbove_ne f p)]
      rfl
    · rw [matW_nil, Matrix.one_apply_ne (Fin.succAbove_ne f q).symm]
    · rw [matW_nil, Matrix.one_apply_eq]
  | cons a w ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have u1 : A a f f = 1 := by rw [hu a f, if_pos rfl]
    have u2 : ∀ q : Fin D, A a f (f.succAbove q) = 0 := fun q => by rw [hu a _, if_neg (Fin.succAbove_ne f q)]
    refine ⟨fun p q => ?_, fun p => ?_, fun q => ?_, ?_⟩
    · rw [matW_cons, matW_cons, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_succAbove _ f, h3, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun k _ => by rw [h1]; rfl
    · rw [matW_cons, Matrix.mul_apply, Fin.sum_univ_succAbove _ f, h4, mul_one]
      show _ = (∑ k, lmat (inner A f) a p k * wvec (inner A f) w k) + A a (f.succAbove p) f
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [h2]; rfl
    · rw [matW_cons, Matrix.mul_apply, Fin.sum_univ_succAbove _ f, h3, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun k _ => by rw [u2, zero_mul]
    · rw [matW_cons, Matrix.mul_apply, Fin.sum_univ_succAbove _ f, h4, u1, mul_one]
      rw [Finset.sum_eq_zero fun k _ => by rw [u2, zero_mul], add_zero]

/-- An automaton with `D + 1` states and such a final state gives an interpretation of dimension `D` that
orients each system the automaton is strictly compatible with. -/
theorem orients_inner {D : ℕ} {A : ℕ → Matrix (Fin (D + 1)) (Fin (D + 1)) ℕ} {i f : Fin (D + 1)}
    (hu : UnitFinal A f) {rs : List (List ℕ × List ℕ)} (h : Compatible A i f rs) :
    ∃ J : Set (Fin D), ∀ ρ ∈ rs, (inner A f).Orients J 1 (strT ρ.1) (strT ρ.2) := by
  refine ⟨{p | f.succAbove p = i}, fun ρ hρ α => ?_⟩
  obtain ⟨a1, a2, _, a4⟩ := matW_inner hu ρ.1
  obtain ⟨b1, b2, _, b4⟩ := matW_inner hu ρ.2
  have hs := h.strict ρ hρ
  have hif : i ≠ f := fun he => by
    rw [he, a4, b4] at hs
    exact lt_irrefl _ hs
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hif
  have hM : ∀ p, (matW (lmat (inner A f)) ρ.2 *ᵥ α ()) p ≤ (matW (lmat (inner A f)) ρ.1 *ᵥ α ()) p := fun p => by
    show ∑ q, matW (lmat (inner A f)) ρ.2 p q * α () q ≤ ∑ q, matW (lmat (inner A f)) ρ.1 p q * α () q
    refine Finset.sum_le_sum fun q _ => Nat.mul_le_mul_right _ ?_
    rw [← a1, ← b1]
    exact h.weak ρ hρ _ _
  rw [eval_strT, eval_strT]
  refine ⟨fun p => Nat.add_le_add (hM p) ?_, j, hj, ?_⟩
  · rw [← a2, ← b2]
    exact h.weak ρ hρ _ _
  · show (matW (lmat (inner A f)) ρ.2 *ᵥ α ()) j + wvec (inner A f) ρ.2 j + 1 ≤
      (matW (lmat (inner A f)) ρ.1 *ᵥ α ()) j + wvec (inner A f) ρ.1 j
    have h1 : wvec (inner A f) ρ.2 j + 1 ≤ wvec (inner A f) ρ.1 j := by
      rw [← a2, ← b2, hj]
      exact hs
    have h2 := hM j
    omega

end Unit

/-! ## The theorems -/

/-- Natural weights are weights in each ordered semiring. -/
theorem Compatible.cast {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℕ} {i f : Fin d} {rs : List (List ℕ × List ℕ)} (h : Compatible A i f rs) :
    Compatible (fun a => (A a).map (Nat.cast : ℕ → R)) i f rs := by
  have key : ∀ (w : List ℕ) p q, matW (fun a => (A a).map (Nat.cast : ℕ → R)) w p q = (matW A w p q : R) := by
    intro w
    induction w with
    | nil =>
      intro p q
      rw [matW_nil, matW_nil, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    | cons a w ih =>
      intro p q
      rw [matW_cons, matW_cons, Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [ih, Nat.cast_mul]; rfl
  refine ⟨fun a => ?_, fun a => ?_, fun ρ hρ p q => ?_, fun ρ hρ => ?_⟩
  · show (1 : R) ≤ (A a i i : R)
    exact_mod_cast h.initial a
  · show (1 : R) ≤ (A a f f : R)
    exact_mod_cast h.final a
  · rw [key, key]
    exact_mod_cast h.weak ρ hρ p q
  · rw [key, key]
    exact_mod_cast h.strict ρ hρ

/-- **N160, automata with some number of states.** No computable function decides for the terminating string rewriting
systems if some weighted automaton over the ordered semiring `R` is strictly compatible with the system. The natural
numbers and the nonnegative rational and real numbers are instances. The theorem has no hypothesis about another
undecidable problem. -/
theorem no_algorithm_automata (R : Type*) [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [CanonicallyOrderedAdd R] [Archimedean R] :
    ¬ ∃ g : List (List ℕ × List ℕ) → Bool, Computable g ∧ ∀ rs, StrTerminates rs →
      (g rs = true ↔ ∃ (d : ℕ) (A : ℕ → Matrix (Fin d) (Fin d) R) (i f : Fin d), Compatible A i f rs) := by
  refine no_algorithm_strings_matrix (R := R) ?_ ?_
  · rintro rs ⟨D, I, hm, h⟩
    exact ⟨_, _, _, _, (compatible_border I hm zero_lt_one h).cast⟩
  · rintro rs ⟨d, A, i, f, h⟩
    obtain ⟨I, _, h1⟩ := exists_interpretation h.initial h.final
    obtain ⟨δ, hδ, h2⟩ := (h1 rs).1 h
    exact ⟨d, {i}, δ, hδ, I, h2⟩

/-- **N160, a fixed number of states.** The hypothesis is Matiyasevich's theorem. For each `d` no computable function
decides for five string rewriting rules that terminate together if there is an automaton with `d + 2` states over the
natural numbers with the following two properties. It is strictly compatible with the rules. Its final state has a loop
of weight one for each letter and no other transition. -/
theorem not_computable_automata (matiyasevich : ¬ ComputablePred (SolvablePos ℕ)) (d : ℕ) :
    ¬ ∃ g : List (List ℕ × List ℕ) → Bool, Computable g ∧ ∀ rs, rs.length = 5 → StrTerminates rs →
      (g rs = true ↔ ∃ (A : ℕ → Matrix (Fin (d + 2)) (Fin (d + 2)) ℕ) (i f : Fin (d + 2)),
        UnitFinal A f ∧ Compatible A i f rs) := by
  refine not_computable_five matiyasevich d (J := {0}) (Set.singleton_nonempty _) ?_ ?_
  · rintro rs ⟨I, hm, h⟩
    exact ⟨border I, _, _, border_unitFinal I, compatible_border I hm zero_lt_one h⟩
  · rintro rs ⟨A, i, f, hu, h⟩
    obtain ⟨J, h1⟩ := orients_inner hu h
    exact ⟨J, 1, zero_lt_one, inner A f, h1⟩

end ObservationBoundary.Meta.MatrixTermination
