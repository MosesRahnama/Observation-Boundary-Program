/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.ArcticMatrices
import ObservationBoundary.Meta.MatrixTermination.StringRewritingReduction

/-!
# Removal of one string rule by arctic matrix interpretations

An arctic interpretation gives a letter the function `x ↦ M x ⊕ c`. A termination tool orients a finite list
of rules weakly, orients one rule strictly, and removes this rule. The search for such an interpretation of
some dimension has no algorithm. The input systems have rules with nonempty left sides.

* `relSysN`, `weak_relSysN_iff`, `not_computable_relative_nonempty`
* `one_le_of_not_survives`, `survives_of_arctic`, `survives_of_arctic_values`
* `arctic_of_survives`, `arctic_positive_of_survives`
* `not_computable_arctic`, `not_computable_arctic_class`, `not_computable_arctic_values`,
  `not_computable_arctic_naturals`, `not_computable_arctic_integers`
-/

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## Weak rules with nonempty left sides -/

/-- The letters of the generators and of their inverses. -/
def lets (gs : List ℕ) : List ℕ := gs.flatMap fun i => [gl (i, true), gl (i, false)]

/-- The rules `r → ε`, `a → a r` and `a → r a` for the nonempty words `r` of `relW` and the letters `a` of
the generators and of their inverses. -/
def relSysN (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : List (List ℕ × List ℕ) :=
  (relW (full p)).flatMap fun r => if r = [] then [] else
    (r, []) :: (lets (gens (full p))).flatMap fun a => [([a], a :: r), ([a], r ++ [a])]

/-- All rules have a nonempty left side. -/
def NonemptyLeft (c : List (List ℕ × List ℕ) × (List ℕ × List ℕ)) : Prop :=
  (∀ ρ ∈ c.1, ρ.1 ≠ []) ∧ c.2.1 ≠ []

theorem gl_mem_lets {gs : List ℕ} {l : ℕ × Bool} (h : l.1 ∈ gs) : gl l ∈ lets gs := by
  refine List.mem_flatMap.2 ⟨l.1, h, ?_⟩
  obtain ⟨i, b⟩ := l
  cases b
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self

theorem of_mem_lets {gs : List ℕ} {a : ℕ} (h : a ∈ lets gs) : ∃ l : ℕ × Bool, l.1 ∈ gs ∧ a = gl l := by
  obtain ⟨i, hi, ha⟩ := List.mem_flatMap.1 h
  rcases List.mem_cons.1 ha with rfl | ha
  · exact ⟨(i, true), hi, rfl⟩
  · exact ⟨(i, false), hi, List.mem_singleton.1 ha⟩

variable {p : List (List (ℕ × Bool)) × List (ℕ × Bool)}

theorem relSysN_erase {r : List ℕ} (hr : r ∈ relW (full p)) (h0 : r ≠ []) : (r, []) ∈ relSysN p :=
  List.mem_flatMap.2 ⟨r, hr, by rw [if_neg h0]; exact List.mem_cons_self⟩

theorem relSysN_right {r : List ℕ} (hr : r ∈ relW (full p)) (h0 : r ≠ []) {a : ℕ}
    (ha : a ∈ lets (gens (full p))) : ([a], a :: r) ∈ relSysN p :=
  List.mem_flatMap.2 ⟨r, hr, by
    rw [if_neg h0]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, ha, List.mem_cons_self⟩)⟩

theorem relSysN_left {r : List ℕ} (hr : r ∈ relW (full p)) (h0 : r ≠ []) {a : ℕ}
    (ha : a ∈ lets (gens (full p))) : ([a], r ++ [a]) ∈ relSysN p :=
  List.mem_flatMap.2 ⟨r, hr, by
    rw [if_neg h0]
    exact List.mem_cons_of_mem _
      (List.mem_flatMap.2 ⟨a, ha, List.mem_cons_of_mem _ List.mem_cons_self⟩)⟩

theorem of_mem_relSysN {ρ : List ℕ × List ℕ} (h : ρ ∈ relSysN p) :
    ∃ r ∈ relW (full p), r ≠ [] ∧ (ρ = (r, []) ∨
      ∃ a ∈ lets (gens (full p)), ρ = ([a], a :: r) ∨ ρ = ([a], r ++ [a])) := by
  obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
  by_cases h0 : r = []
  · rw [if_pos h0] at h
    exact absurd h List.not_mem_nil
  · rw [if_neg h0] at h
    refine ⟨r, hr, h0, ?_⟩
    rcases List.mem_cons.1 h with h | h
    · exact Or.inl h
    · obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
      refine Or.inr ⟨a, ha, ?_⟩
      rcases List.mem_cons.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_singleton.1 h)

/-- The inputs of the reduction have nonempty left sides. -/
theorem nonemptyLeft_relSysN (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    NonemptyLeft (relSysN p, testR (full p).2) := by
  refine ⟨fun ρ hρ => ?_, List.cons_ne_nil _ _⟩
  obtain ⟨r, _, h0, rfl | ⟨a, _, rfl | rfl⟩⟩ := of_mem_relSysN hρ
  · exact h0
  · exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _

theorem zero_mem_gens (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : 0 ∈ gens (full p) :=
  gens_of_word (p := full p) (0, true) List.mem_cons_self

theorem inv_mem_relW {q : List (List (ℕ × Bool)) × List (ℕ × Bool)} {i : ℕ} (hi : i ∈ gens q) :
    [gl (i, true), gl (i, false)] ∈ relW q ∧ [gl (i, false), gl (i, true)] ∈ relW q :=
  ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, List.mem_cons_self⟩)),
    List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩))⟩

/-! ## Matrices over an ordered semiring -/

section Ordinary

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]
  {D : ℕ}

/-- An idempotent matrix above the unit matrix is the unit matrix. -/
theorem eq_one_of_idem {M : Matrix (Fin D) (Fin D) R}
    (h1 : ∀ i j, (1 : Matrix (Fin D) (Fin D) R) i j ≤ M i j) (h2 : M * M = M) : M = 1 := by
  have hd : ∀ i, M i i = 1 := by
    intro i
    have h3 : 1 ≤ M i i := by
      have h := h1 i i
      rwa [Matrix.one_apply_eq] at h
    refine le_antisymm (not_lt.1 fun h4 => ?_) h3
    have h5 : M i i * M i i ≤ M i i := by
      conv_rhs => rw [← h2]
      exact mul_le_mul_entry M M i i i
    exact absurd (lt_mul_of_one_lt_left (zero_lt_one.trans_le h3) h4) (not_lt_of_ge h5)
  ext i j
  by_cases hij : i = j
  · rw [hij, hd, Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne hij]
    have h3 : M i j + M i j ≤ M i j := by
      conv_rhs => rw [← h2, Matrix.mul_apply]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset (Finset.subset_univ {i, j}))
      rw [Finset.sum_pair hij, hd, hd, one_mul, mul_one]
    exact le_antisymm (le_of_add_le_add_left (h3.trans_eq (add_zero _).symm)) (zero_le _)

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem eval_append_str (I : Interpretation R strSig D) (α : Unit → Fin D → R) (u v : List ℕ) :
    I.eval α (strT (u ++ v)) = I.eval (fun _ => I.eval α (strT v)) (strT u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append, eval_strT_cons, eval_strT_cons, ih]

/-- The two systems of weak rules have the same weak orientations. -/
theorem weak_relSysN_iff [Archimedean R] (I : Interpretation R strSig D) :
    (∀ ρ ∈ relSysN p, I.Weak (strT ρ.1) (strT ρ.2)) ↔ ∀ ρ ∈ relSys p, I.Weak (strT ρ.1) (strT ρ.2) := by
  constructor
  · intro h ρ hρ
    obtain ⟨r, hr, hρ⟩ := List.mem_flatMap.1 hρ
    by_cases h0 : r = []
    · subst h0
      rcases List.mem_cons.1 hρ with rfl | hρ
      · exact fun _ _ => le_rfl
      · rw [List.mem_singleton.1 hρ]
        exact fun _ _ => le_rfl
    · obtain ⟨w, rfl, hw, _⟩ := relW_spec hr
      obtain ⟨l, w, rfl⟩ := List.exists_cons_of_ne_nil (fun h' => h0 (by rw [h']; rfl) : w ≠ [])
      have hl : gl l ∈ lets (gens (full p)) := gl_mem_lets (hw l List.mem_cons_self)
      have e1 := h _ (relSysN_erase hr h0)
      have e2 := h _ (relSysN_left hr h0 hl)
      have m1 : ∀ i j, (1 : Matrix (Fin D) (Fin D) R) i j ≤ matW (lmat I) ((l :: w).map gl) i j := by
        have h3 := matW_le_of_weak e1
        rwa [matW_nil] at h3
      have m2 : matW (lmat I) ((l :: w).map gl) * lmat I (gl l) = lmat I (gl l) := by
        have h3 := matW_le_of_weak e2
        rw [matW_append] at h3
        have h4 : matW (lmat I) [gl l] = lmat I (gl l) := by
          show lmat I (gl l) * matW (lmat I) [] = _
          rw [matW_nil, mul_one]
        rw [h4] at h3
        ext i j
        refine le_antisymm (h3 i j) ?_
        have h5 := mul_le_mul_of_nonneg_right (m1 i i) (zero_le (lmat I (gl l) i j))
        rw [Matrix.one_apply_eq, one_mul] at h5
        exact h5.trans (mul_le_mul_entry _ _ i i j)
      have m3 : matW (lmat I) ((l :: w).map gl) = 1 := by
        refine eq_one_of_idem m1 ?_
        have h3 : matW (lmat I) ((l :: w).map gl) = lmat I (gl l) * matW (lmat I) (w.map gl) := rfl
        conv_lhs => rw [h3, ← mul_assoc, ← h3, m2]
        exact h3.symm
      have m4 : wvec I ((l :: w).map gl) = 0 := by
        funext i
        have h3 := e2 0 i
        rw [eval_append_str, eval_strT, m3, Matrix.one_mulVec, Pi.add_apply] at h3
        exact le_antisymm (le_of_add_le_add_left (h3.trans_eq (add_zero _).symm)) (zero_le _)
      have m5 : ∀ α, I.eval α (strT ((l :: w).map gl)) = I.eval α (strT []) := by
        intro α
        rw [eval_strT, m3, m4, Matrix.one_mulVec, add_zero]
        rfl
      rcases List.mem_cons.1 hρ with rfl | hρ
      · exact fun α i => (congrFun (m5 α) i).ge
      · rw [List.mem_singleton.1 hρ]
        exact fun α i => (congrFun (m5 α) i).le
  · intro h ρ hρ
    obtain ⟨r, hr, h0, hρ⟩ := of_mem_relSysN hρ
    have m1 : ∀ α, I.eval α (strT r) = α () := by
      intro α
      have h1 := h (r, []) (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩) α
      have h2 := h ([], r) (List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ List.mem_cons_self⟩) α
      funext i
      exact le_antisymm (h2 i) (h1 i)
    rcases hρ with rfl | ⟨a, ha, rfl | rfl⟩
    · exact fun α i => (congrFun (m1 α) i).ge
    · intro α i
      show I.eval α (strT (a :: r)) i ≤ I.eval α (strT [a]) i
      rw [eval_strT_cons, eval_strT_cons, m1]
      exact le_rfl
    · intro α i
      show I.eval α (strT (r ++ [a])) i ≤ I.eval α (strT [a]) i
      rw [eval_append_str, m1]

theorem lets_primrec : Primrec lets := by
  have h1 : Primrec fun i : ℕ => [gl (i, true), gl (i, false)] :=
    Primrec.list_cons.comp (glB_primrec true)
      (Primrec.list_cons.comp (glB_primrec false) (Primrec.const []))
  exact Primrec.list_flatMap Primrec.id (h1.comp Primrec.snd).to₂

theorem relSysN_primrec : Primrec relSysN := by
  have h1 : Primrec₂ fun (x : (List (List (ℕ × Bool)) × List (ℕ × Bool)) × List ℕ) (a : ℕ) =>
      ([([a], a :: x.2), ([a], x.2 ++ [a])] : List (List ℕ × List ℕ)) := by
    have ha : Primrec fun y : ((List (List (ℕ × Bool)) × List (ℕ × Bool)) × List ℕ) × ℕ => [y.2] :=
      Primrec.list_cons.comp Primrec.snd (Primrec.const [])
    have hx : Primrec fun y : ((List (List (ℕ × Bool)) × List (ℕ × Bool)) × List ℕ) × ℕ => y.1.2 :=
      Primrec.snd.comp Primrec.fst
    exact Primrec.list_cons.comp (Primrec.pair ha (Primrec.list_cons.comp Primrec.snd hx))
      (Primrec.list_cons.comp (Primrec.pair ha (Primrec.list_append.comp hx ha)) (Primrec.const []))
  have h2 : Primrec fun x : (List (List (ℕ × Bool)) × List (ℕ × Bool)) × List ℕ =>
      (lets (gens (full x.1))).flatMap fun a => [([a], a :: x.2), ([a], x.2 ++ [a])] :=
    Primrec.list_flatMap (lets_primrec.comp (gens_primrec.comp (full_primrec.comp Primrec.fst))) h1
  have h3 : Primrec₂ fun (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) (r : List ℕ) =>
      if r = [] then ([] : List (List ℕ × List ℕ)) else
        (r, []) :: (lets (gens (full p))).flatMap fun a => [([a], a :: r), ([a], r ++ [a])] :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const [])) (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.const [])) h2)
  exact Primrec.list_flatMap (relW_primrec.comp full_primrec) h3

theorem removal_computable :
    Computable fun p : List (List (ℕ × Bool)) × List (ℕ × Bool) => (relSysN p, testR (full p).2) :=
  (Primrec.pair relSysN_primrec (testR_primrec.comp (Primrec.snd.comp full_primrec))).to_comp

/-- The hypothesis is Slobodskoi's theorem. The input is a finite system of weak rules and one
strict rule, and all left sides are nonempty. -/
theorem not_computable_relative_nonempty [Archimedean R] {K : Type*} [Field K] (φ : R →+* K)
    (hφ : Function.Injective φ) (slobodskoi : ¬ ComputablePred Survives)
    {X : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Prop}
    (h1 : ∀ c, (∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧
      (∀ ρ ∈ c.1, I.Weak (strT ρ.1) (strT ρ.2)) ∧ I.Orients {0} 1 (strT c.2.1) (strT c.2.2)) → X c)
    (h2 : ∀ c, X c → ∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ ∃ I : Interpretation R strSig D,
      (∀ ρ ∈ c.1, I.Weak (strT ρ.1) (strT ρ.2)) ∧ I.Orients J δ (strT c.2.1) (strT c.2.2)) :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ X c) := by
  rintro ⟨f, hf, h⟩
  refine slobodskoi (ComputablePred.computable_iff.2
    ⟨fun p => f (relSysN p, testR (full p).2), hf.comp removal_computable, ?_⟩)
  funext p
  have hN := (relative_iff (Nat.castRingHom ℚ) Nat.cast_injective p).2
  have hR := (relative_iff φ hφ p).1
  have hp := h _ (nonemptyLeft_relSysN p)
  refine propext ⟨fun hs => hp.2 (h1 _ ?_), fun hx => hR.1 ?_⟩
  · obtain ⟨D, I, a, b, c⟩ := hN.2 hs
    exact ⟨D, I, a, (weak_relSysN_iff I).2 b, c⟩
  · obtain ⟨D, J, δ, hδ, I, b, c⟩ := h2 _ (hp.1 hx)
    exact ⟨D, J, δ, hδ, I, (weak_relSysN_iff I).1 b, c⟩

end Ordinary

/-! ## Arctic interpretations -/

/-- A letter `a` has the function `x ↦ M x ⊕ c` with `M = mat a` and `c = const a`. -/
structure ArcticInterpretation (Γ : Type*) (D : ℕ) where
  mat : ℕ → ArcMat Γ D
  const : ℕ → Fin D → WithBot Γ

namespace ArcticInterpretation

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {D : ℕ}

section Values

variable (I : ArcticInterpretation Γ D)

/-- The matrix of a word. -/
def wmat : List ℕ → ArcMat Γ D
  | [] => aone
  | a :: w => amul (I.mat a) (wmat w)

/-- The vector of a word. -/
def wconst : List ℕ → Fin D → WithBot Γ
  | [] => ⊥
  | a :: w => avec (I.mat a) (wconst w) ⊔ I.const a

/-- The value of a word at a vector. -/
def eval : List ℕ → (Fin D → WithBot Γ) → Fin D → WithBot Γ
  | [], x => x
  | a :: w, x => avec (I.mat a) (eval w x) ⊔ I.const a

/-- The function of a word is `x ↦ M x ⊕ c` with the matrix and the vector of the word. -/
theorem eval_eq (w : List ℕ) (x : Fin D → WithBot Γ) :
    I.eval w x = avec (I.wmat w) x ⊔ I.wconst w := by
  induction w with
  | nil =>
    show x = avec aone x ⊔ ⊥
    rw [aone_avec, sup_bot_eq]
  | cons a w ih =>
    show avec (I.mat a) (I.eval w x) ⊔ I.const a =
      avec (amul (I.mat a) (I.wmat w)) x ⊔ (avec (I.mat a) (I.wconst w) ⊔ I.const a)
    rw [ih, avec_sup, avec_amul, sup_assoc]

theorem wmat_append (u v : List ℕ) : I.wmat (u ++ v) = amul (I.wmat u) (I.wmat v) := by
  induction u with
  | nil => exact (aone_mul _).symm
  | cons a u ih =>
    show amul (I.mat a) (I.wmat (u ++ v)) = amul (amul (I.mat a) (I.wmat u)) (I.wmat v)
    rw [ih, amul_assoc]

omit [IsOrderedAddMonoid Γ] in
theorem wmat_single (a : ℕ) : I.wmat [a] = I.mat a := mul_aone _

theorem wconst_append (u v : List ℕ) :
    I.wconst (u ++ v) = avec (I.wmat u) (I.wconst v) ⊔ I.wconst u := by
  induction u with
  | nil =>
    show I.wconst v = avec aone (I.wconst v) ⊔ ⊥
    rw [aone_avec, sup_bot_eq]
  | cons a u ih =>
    show avec (I.mat a) (I.wconst (u ++ v)) ⊔ I.const a =
      avec (amul (I.mat a) (I.wmat u)) (I.wconst v) ⊔ (avec (I.mat a) (I.wconst u) ⊔ I.const a)
    rw [ih, avec_sup, avec_amul, sup_assoc]

/-- The rule `u → v` is oriented weakly: no entry of the matrix or of the vector increases. -/
def Weak (u v : List ℕ) : Prop :=
  (∀ i j, I.wmat v i j ≤ I.wmat u i j) ∧ ∀ i, I.wconst v i ≤ I.wconst u i

/-- The rule `u → v` is oriented strictly: each entry decreases or is `⊥` on both sides. -/
def Strict (u v : List ℕ) : Prop :=
  (∀ i j, I.wmat v i j < I.wmat u i j ∨ (I.wmat u i j = ⊥ ∧ I.wmat v i j = ⊥)) ∧
    ∀ i, I.wconst v i < I.wconst u i ∨ (I.wconst u i = ⊥ ∧ I.wconst v i = ⊥)

/-- If `h` does not survive in a finite quotient, its matrix is above the unit matrix. -/
theorem one_le_of_not_survives
    (h : ∀ ρ ∈ relSysN p, ∀ i j, I.wmat ρ.2 i j ≤ I.wmat ρ.1 i j) (hns : ¬ Survives p) (i j : Fin D) :
    aone i j ≤ I.wmat ((full p).2.map gl) i j := by
  obtain ⟨K, _, φ, hφ⟩ := exists_units_embedding Γ
  -- the rules
  have r1 : ∀ r ∈ relW (full p), r ≠ [] → ∀ i j, aone i j ≤ I.wmat r i j := fun r hr h0 =>
    h _ (relSysN_erase hr h0)
  have r2 : ∀ r ∈ relW (full p), r ≠ [] → ∀ a ∈ lets (gens (full p)),
      amul (I.mat a) (I.wmat r) = I.mat a := by
    intro r hr h0 a ha
    ext i j
    refine le_antisymm ?_ ?_
    · have h1 := h _ (relSysN_right hr h0 ha) i j
      rwa [wmat_single] at h1
    · have h1 := amul_mono (M := I.mat a) (fun _ _ => le_rfl) (r1 r hr h0) i j
      rwa [mul_aone] at h1
  have r3 : ∀ r ∈ relW (full p), r ≠ [] → ∀ a ∈ lets (gens (full p)),
      amul (I.wmat r) (I.mat a) = I.mat a := by
    intro r hr h0 a ha
    ext i j
    refine le_antisymm ?_ ?_
    · have h1 := h _ (relSysN_left hr h0 ha) i j
      rwa [wmat_append, wmat_single] at h1
    · have h1 := amul_mono (N := I.mat a) (r1 r hr h0) (fun _ _ => le_rfl) i j
      rwa [aone_mul] at h1
  -- the same for words
  have w1 : ∀ r ∈ relW (full p), r ≠ [] → ∀ w : List (ℕ × Bool), w ≠ [] →
      (∀ l ∈ w, l.1 ∈ gens (full p)) → amul (I.wmat r) (I.wmat (w.map gl)) = I.wmat (w.map gl) := by
    intro r hr h0 w hw0 hw
    obtain ⟨l, w, rfl⟩ := List.exists_cons_of_ne_nil hw0
    show amul (I.wmat r) (amul (I.mat (gl l)) (I.wmat (w.map gl))) = _
    rw [← amul_assoc, r3 r hr h0 _ (gl_mem_lets (hw l List.mem_cons_self))]
    rfl
  have w2 : ∀ r ∈ relW (full p), r ≠ [] → ∀ w : List (ℕ × Bool), w ≠ [] →
      (∀ l ∈ w, l.1 ∈ gens (full p)) → amul (I.wmat (w.map gl)) (I.wmat r) = I.wmat (w.map gl) := by
    intro r hr h0 w
    induction w with
    | nil => exact fun h' => absurd rfl h'
    | cons l w ih =>
      intro _ hw
      show amul (amul (I.mat (gl l)) (I.wmat (w.map gl))) (I.wmat r) = amul _ (I.wmat (w.map gl))
      by_cases hw0 : w = []
      · subst hw0
        show amul (amul (I.mat (gl l)) aone) (I.wmat r) = amul (I.mat (gl l)) aone
        rw [mul_aone, r2 r hr h0 _ (gl_mem_lets (hw l List.mem_cons_self))]
      · rw [amul_assoc, ih hw0 fun x hx => hw x (List.mem_cons_of_mem _ hx)]
  -- the idempotent matrix
  have h00 := zero_mem_gens p
  have hr0 : ([(0, true), (0, false)] : List (ℕ × Bool)).map gl ∈ relW (full p) := (inv_mem_relW h00).1
  have hl0 : ∀ l ∈ ([(0, true), (0, false)] : List (ℕ × Bool)), l.1 ∈ gens (full p) := by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact h00
    · rw [List.mem_singleton.1 hl]
      exact h00
  have hn0 : ([(0, true), (0, false)] : List (ℕ × Bool)).map gl ≠ [] := List.cons_ne_nil _ _
  obtain ⟨e, he⟩ : ∃ e, e = I.wmat (([(0, true), (0, false)] : List (ℕ × Bool)).map gl) := ⟨_, rfl⟩
  have hE : ∀ w : List (ℕ × Bool), w.map gl ∈ relW (full p) → w ≠ [] →
      (∀ l ∈ w, l.1 ∈ gens (full p)) → I.wmat (w.map gl) = e := by
    intro w hr hw0 hw
    have hr' : w.map gl ≠ [] := fun h' => hw0 (List.map_eq_nil_iff.1 h')
    rw [← w2 _ hr0 hn0 w hw0 hw, he]
    exact w1 _ hr hr' _ (List.cons_ne_nil _ _) hl0
  have hc : Core e :=
    ⟨fun i j => by rw [he]; exact r1 _ hr0 hn0 i j,
      by rw [he]; exact w1 _ hr0 hn0 _ (List.cons_ne_nil _ _) hl0⟩
  have hA : ∀ i ∈ gens (full p), InvPair e (I.mat (gl (i, true))) (I.mat (gl (i, false))) := by
    intro i hi
    have hm : ∀ b : Bool, ∀ l ∈ [(i, b), (i, !b)], l.1 ∈ gens (full p) := by
      intro b l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact hi
      · rw [List.mem_singleton.1 hl]
        exact hi
    have h1 := hE [(i, true), (i, false)] (inv_mem_relW hi).1 (List.cons_ne_nil _ _) (hm true)
    have h2 := hE [(i, false), (i, true)] (inv_mem_relW hi).2 (List.cons_ne_nil _ _) (hm false)
    have h3 : ∀ a b : ℕ, I.wmat [a, b] = amul (I.mat a) (I.mat b) := fun a b => by
      show amul (I.mat a) (I.wmat [b]) = _
      rw [wmat_single]
    have ht : gl (i, true) ∈ lets (gens (full p)) := gl_mem_lets (l := (i, true)) hi
    have hf : gl (i, false) ∈ lets (gens (full p)) := gl_mem_lets (l := (i, false)) hi
    exact ⟨(h3 _ _).symm.trans h1, (h3 _ _).symm.trans h2, by rw [he]; exact r3 _ hr0 hn0 _ ht,
      by rw [he]; exact r2 _ hr0 hn0 _ ht, by rw [he]; exact r3 _ hr0 hn0 _ hf,
      by rw [he]; exact r2 _ hr0 hn0 _ hf⟩
  have hprod : ∀ w : List (ℕ × Bool),
      eprod e (fun l => I.mat (gl l)) w = amul (I.wmat (w.map gl)) e := by
    intro w
    induction w with
    | nil => exact (aone_mul e).symm
    | cons l w ih =>
      show amul (I.mat (gl l)) (eprod e (fun l => I.mat (gl l)) w) =
        amul (amul (I.mat (gl l)) (I.wmat (w.map gl))) e
      rw [ih, amul_assoc]
  by_cases heq : I.wmat ((full p).2.map gl) = e
  · rw [heq]
    exact hc.one_le i j
  · refine absurd ((full_survives p).1 (survives_of_pairs φ hφ hc (q := full p)
      (A := fun l => I.mat (gl l)) hA (fun r hr => ?_) fun h1 => heq ?_)) hns
    · rw [hprod]
      by_cases h0 : r = []
      · subst h0
        exact aone_mul e
      · have hm : r.map gl ∈ relW (full p) :=
          List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩))
        rw [hE r hm h0 (gens_of_rel hr), hc.idem]
    · have h2 := w2 _ hr0 hn0 (full p).2 (List.cons_ne_nil _ _) (gens_of_word (p := full p))
      rw [hprod, he, h2] at h1
      rw [h1, he]

/-- Let the matrices of the weak rules not increase. If the test rule, read from right to left, is
not oriented weakly, then `h` survives in a finite quotient. -/
theorem survives_of_arctic
    (h : ∀ ρ ∈ relSysN p, ∀ i j, I.wmat ρ.2 i j ≤ I.wmat ρ.1 i j)
    (ht : ¬ I.Weak (testR (full p).2).2 (testR (full p).2).1) : Survives p := by
  by_contra hns
  have h1 := I.one_le_of_not_survives h hns
  refine ht ⟨fun i j => ?_, fun i => ?_⟩
  · show amul (I.mat 4) (I.wmat [5]) i j ≤ amul (I.mat 4) (I.wmat ((full p).2.map gl ++ [5])) i j
    refine amul_mono (fun _ _ => le_rfl) (fun k l => ?_) i j
    rw [wmat_append]
    have h2 := amul_mono (N := I.wmat [5]) h1 (fun _ _ => le_rfl) k l
    rwa [aone_mul] at h2
  · show (avec (I.mat 4) (I.wconst [5]) ⊔ I.const 4) i ≤
      (avec (I.mat 4) (I.wconst ((full p).2.map gl ++ [5])) ⊔ I.const 4) i
    refine sup_le_sup (avec_mono (fun _ _ => le_rfl) (fun k => ?_) i) le_rfl
    rw [wconst_append]
    have h2 := avec_mono (v := I.wconst [5]) h1 (fun _ => le_rfl) k
    rw [aone_avec] at h2
    exact h2.trans le_sup_left

end Values

/-! ## The comparison of values -/

section Domain

variable (I : ArcticInterpretation Γ (D + 1))

/-- The rule `u → v` is oriented weakly by the values at the vectors with first coordinate at least zero. -/
def WeakVal (u v : List ℕ) : Prop :=
  ∀ x : Fin (D + 1) → WithBot Γ, 0 ≤ x 0 → ∀ i, I.eval v x i ≤ I.eval u x i

/-- The rule `u → v` is oriented strictly by the values at the vectors with first coordinate at least
zero. -/
def StrictVal (u v : List ℕ) : Prop :=
  ∀ x : Fin (D + 1) → WithBot Γ, 0 ≤ x 0 → ∀ i,
    I.eval v x i < I.eval u x i ∨ (I.eval u x i = ⊥ ∧ I.eval v x i = ⊥)

theorem Weak.weakVal {u v : List ℕ} (h : I.Weak u v) : I.WeakVal u v := by
  intro x _ i
  rw [eval_eq, eval_eq]
  exact sup_le_sup (avec_mono h.1 (fun _ => le_rfl) i) (h.2 i)

/-- The order `≫` on the entries is stable under maxima and sums. -/
theorem Strict.strictVal {u v : List ℕ} (h : I.Strict u v) : I.StrictVal u v := by
  intro x _ i
  have hm : ∀ k, I.wmat v i k + x k < I.wmat u i k + x k ∨
      (I.wmat u i k + x k = ⊥ ∧ I.wmat v i k + x k = ⊥) := by
    intro k
    by_cases hx : x k = ⊥
    · rw [hx, WithBot.add_bot, WithBot.add_bot]
      exact Or.inr ⟨rfl, rfl⟩
    · rcases h.1 i k with h1 | ⟨h1, h2⟩
      · exact Or.inl (WithBot.add_lt_add_right hx h1)
      · rw [h1, h2, WithBot.bot_add]
        exact Or.inr ⟨rfl, rfl⟩
  rw [eval_eq, eval_eq]
  show avec (I.wmat v) x i ⊔ I.wconst v i < avec (I.wmat u) x i ⊔ I.wconst u i ∨ _
  by_cases hb : avec (I.wmat u) x i ⊔ I.wconst u i = ⊥
  · right
    refine ⟨hb, ?_⟩
    obtain ⟨h1, h2⟩ := sup_eq_bot_iff.1 hb
    refine sup_eq_bot_iff.2 ⟨le_bot_iff.1 (avec_le fun k => ?_), ?_⟩
    · rcases hm k with h3 | ⟨_, h3⟩
      · have h4 := le_avec (I.wmat u) x i k
        rw [h1, le_bot_iff] at h4
        rw [h4] at h3
        exact absurd h3 not_lt_bot
      · exact h3.le
    · rcases h.2 i with h3 | ⟨_, h3⟩
      · rw [h2] at h3
        exact absurd h3 not_lt_bot
      · exact h3
  · left
    have hpos : ⊥ < avec (I.wmat u) x i ⊔ I.wconst u i := bot_lt_iff_ne_bot.2 hb
    refine sup_lt_iff.2 ⟨?_, ?_⟩
    · obtain ⟨k, hk⟩ := exists_avec (I.wmat v) x i
      rw [hk]
      rcases hm k with h3 | ⟨_, h3⟩
      · exact h3.trans_le ((le_avec (I.wmat u) x i k).trans le_sup_left)
      · rwa [h3]
    · rcases h.2 i with h3 | ⟨_, h3⟩
      · exact h3.trans_le le_sup_right
      · rwa [h3]

/-- The values determine the comparison of the matrices. -/
theorem WeakVal.wmat_le [Nontrivial Γ] {u v : List ℕ} (h : I.WeakVal u v) (i j : Fin (D + 1)) :
    I.wmat v i j ≤ I.wmat u i j := by
  classical
  by_contra hcon
  have hlt := not_le.1 hcon
  obtain ⟨b, hb⟩ : ∃ b : Γ, I.wmat v i j = b := by
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.1 (ne_bot_of_gt hlt)
    exact ⟨b, hb.symm⟩
  obtain ⟨γ, hγ⟩ := exists_zero_lt (α := Γ)
  obtain ⟨c, hc⟩ : ∃ c : Γ, I.wmat u i 0 ⊔ I.wconst u i ≤ c := by
    generalize I.wmat u i 0 ⊔ I.wconst u i = m
    induction m using WithBot.recBotCoe with
    | bot => exact ⟨0, bot_le⟩
    | coe c => exact ⟨c, le_rfl⟩
  obtain ⟨t, ht0, ht⟩ : ∃ t : Γ, 0 ≤ t ∧ c < b + t :=
    ⟨max 0 (c - b + γ), le_max_left _ _, by
      have h1 : c - b + γ ≤ max 0 (c - b + γ) := le_max_right _ _
      have h2 : b + (c - b + γ) = c + γ := by abel
      calc c < c + γ := lt_add_of_pos_right c hγ
        _ = b + (c - b + γ) := h2.symm
        _ ≤ b + max 0 (c - b + γ) := add_le_add_left h1 b⟩
  let x : Fin (D + 1) → WithBot Γ := fun k => if k = j then (t : WithBot Γ) else if k = 0 then 0 else ⊥
  have hx0 : 0 ≤ x 0 := by
    show 0 ≤ if (0 : Fin (D + 1)) = j then (t : WithBot Γ) else if (0 : Fin (D + 1)) = 0 then 0 else ⊥
    split_ifs with h1 h2
    · rw [← WithBot.coe_zero, WithBot.coe_le_coe]
      exact ht0
    · exact le_rfl
    · exact absurd rfl h2
  have h1 := h x hx0 i
  rw [eval_eq, eval_eq] at h1
  have h2 : ((b + t : Γ) : WithBot Γ) ≤ avec (I.wmat v) x i := by
    have h3 := le_avec (I.wmat v) x i j
    rw [hb, show x j = (t : WithBot Γ) from if_pos rfl, ← WithBot.coe_add] at h3
    exact h3
  have h4 : avec (I.wmat u) x i ⊔ I.wconst u i < ((b + t : Γ) : WithBot Γ) := by
    have hct : (c : WithBot Γ) < ((b + t : Γ) : WithBot Γ) := WithBot.coe_lt_coe.2 ht
    refine sup_lt_iff.2 ⟨?_, (le_sup_right.trans hc).trans_lt hct⟩
    obtain ⟨k, hk⟩ := exists_avec (I.wmat u) x i
    rw [hk]
    by_cases hkj : k = j
    · subst hkj
      rw [show x k = (t : WithBot Γ) from if_pos rfl, WithBot.coe_add, ← hb]
      exact WithBot.add_lt_add_right WithBot.coe_ne_bot hlt
    · by_cases hk0 : k = 0
      · subst hk0
        rw [show x 0 = 0 from (if_neg hkj).trans (if_pos rfl), add_zero]
        exact (le_sup_left.trans hc).trans_lt hct
      · rw [show x k = ⊥ from (if_neg hkj).trans (if_neg hk0), WithBot.add_bot]
        exact WithBot.bot_lt_coe _
  exact absurd ((h2.trans le_sup_left).trans h1) (not_le_of_gt h4)

/-- The comparison of the values at the vectors with first coordinate at least zero is enough: the
weak rules do not increase a value, and the test rule decreases one value. -/
theorem survives_of_arctic_values [Nontrivial Γ] (h : ∀ ρ ∈ relSysN p, I.WeakVal ρ.1 ρ.2)
    (ht : ∃ x : Fin (D + 1) → WithBot Γ, 0 ≤ x 0 ∧ ∃ i,
      I.eval (testR (full p).2).2 x i < I.eval (testR (full p).2).1 x i) : Survives p := by
  refine I.survives_of_arctic (fun ρ hρ => WeakVal.wmat_le I (h ρ hρ)) fun hw => ?_
  obtain ⟨x, hx, i, hi⟩ := ht
  exact absurd (Weak.weakVal I hw x hx i) (not_le_of_gt hi)

/-- The function of each letter is finite in the first coordinate. -/
def SomewhereFinite : Prop := ∀ a, I.mat a 0 0 ≠ ⊥ ∨ I.const a 0 ≠ ⊥

variable {I}

omit [IsOrderedAddMonoid Γ] in
theorem SomewhereFinite.word (hf : I.SomewhereFinite) (w : List ℕ) :
    I.wmat w 0 0 ≠ ⊥ ∨ I.wconst w 0 ≠ ⊥ := by
  induction w with
  | nil =>
    left
    show (aone : ArcMat Γ (D + 1)) 0 0 ≠ ⊥
    rw [aone_self]
    exact WithBot.coe_ne_bot (a := (0 : Γ))
  | cons a w ih =>
    rcases hf a with h1 | h1
    · rcases ih with h2 | h2
      · left
        refine ne_bot_of_le_ne_bot ?_ (le_amul (I.mat a) (I.wmat w) 0 0 0)
        exact fun h => (WithBot.add_eq_bot.1 h).elim h1 h2
      · right
        refine ne_bot_of_le_ne_bot ?_
          ((le_avec (I.mat a) (I.wconst w) 0 0).trans (le_sup_left (b := I.const a 0)))
        exact fun h => (WithBot.add_eq_bot.1 h).elim h1 h2
    · right
      exact ne_bot_of_le_ne_bot h1 (le_sup_right (a := avec (I.mat a) (I.wconst w) 0))

omit [IsOrderedAddMonoid Γ] in
/-- A strictly oriented rule is not oriented weakly from right to left. -/
theorem Strict.not_weak (hf : I.SomewhereFinite) {u v : List ℕ} (h : I.Strict u v) : ¬ I.Weak v u := by
  intro hw
  rcases hf.word v with h1 | h1
  · rcases h.1 0 0 with h2 | ⟨_, h2⟩
    · exact absurd (hw.1 0 0) (not_le_of_gt h2)
    · exact h1 h2
  · rcases h.2 0 with h2 | ⟨_, h2⟩
    · exact absurd (hw.2 0) (not_le_of_gt h2)
    · exact h1 h2

theorem StrictVal.exists_lt (hf : I.SomewhereFinite) {u v : List ℕ} (h : I.StrictVal u v) :
    ∃ x : Fin (D + 1) → WithBot Γ, 0 ≤ x 0 ∧ ∃ i, I.eval v x i < I.eval u x i := by
  refine ⟨fun _ => 0, le_rfl, 0, ?_⟩
  rcases h (fun _ => 0) le_rfl 0 with h1 | ⟨_, h1⟩
  · exact h1
  · exfalso
    rw [eval_eq] at h1
    obtain ⟨h2, h3⟩ := sup_eq_bot_iff.1 h1
    rcases hf.word v with h4 | h4
    · have h5 := le_avec (I.wmat v) (fun _ => 0) 0 0
      rw [h2, add_zero, le_bot_iff] at h5
      exact h4 h5
    · exact h4 h3

variable (I) in
/-- The matrix entries are `⊥`, zero and `γ`, the first entries are zero, and the vectors are `⊥`. -/
def Small (γ : Γ) : Prop :=
  (∀ a i j, I.mat a i j = ⊥ ∨ I.mat a i j = 0 ∨ I.mat a i j = γ) ∧ (∀ a, I.mat a 0 0 = 0) ∧
    ∀ a i, I.const a i = ⊥

variable (I) in
/-- All entries are `⊥`, zero and `γ`, and the first entries of the vectors are zero. -/
def SmallPos (γ : Γ) : Prop :=
  (∀ a i j, I.mat a i j = ⊥ ∨ I.mat a i j = 0 ∨ I.mat a i j = γ) ∧
    (∀ a i, I.const a i = ⊥ ∨ I.const a i = 0 ∨ I.const a i = γ) ∧ ∀ a, I.const a 0 = 0

end Domain

end ArcticInterpretation

/-! ## The interpretations of a finite quotient -/

section Model

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {n : ℕ}

/-- The matrix of a permutation, with the additional coordinate `0`. -/
def parc (σ : Equiv.Perm (Fin n)) : ArcMat Γ (n + 1) :=
  Matrix.of (Fin.cons (Fin.cons 0 fun _ => ⊥ : Fin (n + 1) → WithBot Γ)
    (fun i => Fin.cons ⊥ fun j => if σ j = i then 0 else ⊥) : Fin (n + 1) → Fin (n + 1) → WithBot Γ)

/-- The matrix of the letter `p`. -/
def parcP (x : Fin n) : ArcMat Γ (n + 1) :=
  Matrix.of (Fin.cons (Fin.cons 0 fun j => if j = x then 0 else ⊥ : Fin (n + 1) → WithBot Γ)
    (fun _ _ => ⊥) : Fin (n + 1) → Fin (n + 1) → WithBot Γ)

/-- The vector with the entry zero at the coordinate `0` and the entry `γ` at the point `x`. -/
def pcol (x : Fin n) (γ : Γ) : Fin (n + 1) → WithBot Γ :=
  Fin.cons 0 fun i => if i = x then (γ : WithBot Γ) else ⊥

omit [IsOrderedAddMonoid Γ] in
theorem avec_bot (M : ArcMat Γ n) : avec M ⊥ = ⊥ := by
  funext i
  refine le_bot_iff.1 (avec_le fun k => ?_)
  show M i k + ⊥ ≤ ⊥
  rw [WithBot.add_bot]

omit [IsOrderedAddMonoid Γ] in
theorem avec_parc_zero (σ : Equiv.Perm (Fin n)) (v : Fin (n + 1) → WithBot Γ) :
    avec (parc σ) v 0 = v 0 := by
  refine le_antisymm (avec_le fun k => ?_) ?_
  · refine Fin.cases ?_ (fun k => ?_) k
    · show 0 + v 0 ≤ v 0
      rw [zero_add]
    · show ⊥ + v k.succ ≤ v 0
      rw [WithBot.bot_add]
      exact bot_le
  · have h : 0 + v 0 ≤ avec (parc σ) v 0 := le_avec (parc σ) v 0 0
    rwa [zero_add] at h

omit [IsOrderedAddMonoid Γ] in
theorem avec_parc_succ (σ : Equiv.Perm (Fin n)) (v : Fin (n + 1) → WithBot Γ) (i : Fin n) :
    avec (parc σ) v i.succ = v (σ⁻¹ i).succ := by
  refine le_antisymm (avec_le fun k => ?_) ?_
  · refine Fin.cases ?_ (fun k => ?_) k
    · show ⊥ + v 0 ≤ _
      rw [WithBot.bot_add]
      exact bot_le
    · show (if σ k = i then 0 else ⊥) + v k.succ ≤ _
      split_ifs with h
      · rw [zero_add, ← h, Equiv.Perm.inv_apply_self]
      · rw [WithBot.bot_add]
        exact bot_le
  · have h : (if σ (σ⁻¹ i) = i then (0 : WithBot Γ) else ⊥) + v (σ⁻¹ i).succ ≤ avec (parc σ) v i.succ :=
      le_avec (parc σ) v i.succ (σ⁻¹ i).succ
    rwa [if_pos (Equiv.Perm.apply_inv_self σ i), zero_add] at h

omit [IsOrderedAddMonoid Γ] in
theorem avec_parcP_zero (x : Fin n) (v : Fin (n + 1) → WithBot Γ) :
    avec (parcP x) v 0 = v 0 ⊔ v x.succ := by
  refine le_antisymm (avec_le fun k => ?_) (sup_le ?_ ?_)
  · refine Fin.cases ?_ (fun k => ?_) k
    · show 0 + v 0 ≤ _
      rw [zero_add]
      exact le_sup_left
    · show (if k = x then 0 else ⊥) + v k.succ ≤ _
      split_ifs with h
      · rw [zero_add, h]
        exact le_sup_right
      · rw [WithBot.bot_add]
        exact bot_le
  · have h : 0 + v 0 ≤ avec (parcP x) v 0 := le_avec (parcP x) v 0 0
    rwa [zero_add] at h
  · have h : (if x = x then (0 : WithBot Γ) else ⊥) + v x.succ ≤ avec (parcP x) v 0 :=
      le_avec (parcP x) v 0 x.succ
    rwa [if_pos rfl, zero_add] at h

omit [IsOrderedAddMonoid Γ] in
theorem avec_parcP_succ (x : Fin n) (v : Fin (n + 1) → WithBot Γ) (i : Fin n) :
    avec (parcP x) v i.succ = ⊥ := by
  refine le_bot_iff.1 (avec_le fun k => ?_)
  show ⊥ + v k ≤ ⊥
  rw [WithBot.bot_add]

omit [IsOrderedAddMonoid Γ] in
theorem amul_eq_avec (M N : ArcMat Γ n) (i j : Fin n) : amul M N i j = avec M (fun k => N k j) i := rfl

omit [IsOrderedAddMonoid Γ] in
theorem parc_mul (σ τ : Equiv.Perm (Fin n)) : amul (parc σ) (parc τ) = (parc (σ * τ) : ArcMat Γ (n + 1)) := by
  ext i j
  rw [amul_eq_avec]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [avec_parc_zero]
    rfl
  · rw [avec_parc_succ]
    refine Fin.cases rfl (fun j => ?_) j
    show (if τ j = σ⁻¹ i then (0 : WithBot Γ) else ⊥) = if (σ * τ) j = i then 0 else ⊥
    have h : τ j = σ⁻¹ i ↔ (σ * τ) j = i := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.eq_inv_iff_eq]
    simp only [h]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem parc_one : (parc 1 : ArcMat Γ (n + 1)) = aone := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact (aone_self (0 : Fin (n + 1))).symm
    · have h : (aone : ArcMat Γ (n + 1)) 0 j.succ = ⊥ := by
        rw [aone_apply]
        exact if_neg (Fin.succ_ne_zero j).symm
      exact h.symm
  · refine Fin.cases ?_ (fun j => ?_) j
    · have h : (aone : ArcMat Γ (n + 1)) i.succ 0 = ⊥ := by
        rw [aone_apply]
        exact if_neg (Fin.succ_ne_zero i)
      exact h.symm
    · show (if j = i then (0 : WithBot Γ) else ⊥) = if i.succ = j.succ then 0 else ⊥
      have h : j = i ↔ i.succ = j.succ := by rw [Fin.succ_inj, eq_comm]
      simp only [h]

variable (g : ℕ → Equiv.Perm (Fin n)) (x : Fin n) (c₀ : WithBot Γ) (Q : ArcMat Γ (n + 1))
  (d : Fin (n + 1) → WithBot Γ)

/-- The interpretation of a finite group with the point `x`. -/
def arcI : ArcticInterpretation Γ (n + 1) where
  mat a := if a = 4 then parcP x else if a = 5 then Q else if a < 6 then aone else parc (lperm g a)
  const a := if a = 5 then d else Fin.cons c₀ fun _ => ⊥

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem arcI_gl (l : ℕ × Bool) :
    (arcI g x c₀ Q d).mat (gl l) = parc (if l.2 then g l.1 else (g l.1)⁻¹) := by
  have h := gl_ge l
  show (if gl l = 4 then parcP x else if gl l = 5 then Q else if gl l < 6 then aone else
    parc (lperm g (gl l))) = _
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), lperm_gl]

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem arcI_const_gl (l : ℕ × Bool) : (arcI g x c₀ Q d).const (gl l) = Fin.cons c₀ fun _ => ⊥ := by
  have h := gl_ge l
  exact if_neg (by omega)

omit [IsOrderedAddMonoid Γ] in
theorem arcI_wmat (w : List (ℕ × Bool)) :
    (arcI g x c₀ Q d).wmat (w.map gl) = parc (evalG g w) := by
  induction w with
  | nil =>
    rw [evalG_nil, parc_one]
    rfl
  | cons l w ih =>
    show amul ((arcI g x c₀ Q d).mat (gl l)) ((arcI g x c₀ Q d).wmat (w.map gl)) = _
    rw [ih, arcI_gl, parc_mul, evalG_cons]

omit [IsOrderedAddMonoid Γ] in
theorem arcI_wconst (w : List (ℕ × Bool)) (i : Fin (n + 1)) :
    (arcI g x c₀ Q d).wconst (w.map gl) i ≤ (Fin.cons c₀ fun _ => ⊥ : Fin (n + 1) → WithBot Γ) i := by
  induction w generalizing i with
  | nil => exact bot_le
  | cons l w ih =>
    show avec ((arcI g x c₀ Q d).mat (gl l)) ((arcI g x c₀ Q d).wconst (w.map gl)) i ⊔
      (arcI g x c₀ Q d).const (gl l) i ≤ _
    rw [arcI_gl, arcI_const_gl]
    refine sup_le ?_ le_rfl
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [avec_parc_zero]
      exact ih 0
    · rw [avec_parc_succ]
      exact ih _

omit [IsOrderedAddMonoid Γ] in
theorem arcI_single (l : ℕ × Bool) :
    (arcI g x c₀ Q d).wconst [gl l] = Fin.cons c₀ fun _ => ⊥ := by
  show avec ((arcI g x c₀ Q d).mat (gl l)) ⊥ ⊔ (arcI g x c₀ Q d).const (gl l) = _
  rw [avec_bot, bot_sup_eq, arcI_const_gl]

/-- The weak rules keep the matrices, and no vector increases. -/
theorem arcI_weak (hr : ∀ r ∈ (full p).1, evalG g r = 1) :
    ∀ ρ ∈ relSysN p, (arcI g x c₀ Q d).Weak ρ.1 ρ.2 := by
  intro ρ hρ
  obtain ⟨r, hr', _, hρ⟩ := of_mem_relSysN hρ
  obtain ⟨w, rfl, _, hw⟩ := relW_spec hr'
  have h1 : (arcI g x c₀ Q d).wmat (w.map gl) = aone := by
    rw [arcI_wmat, hw g hr, parc_one]
  rcases hρ with rfl | ⟨a, ha, rfl | rfl⟩
  · exact ⟨fun i j => by rw [h1]; exact le_rfl, fun _ => bot_le⟩
  · obtain ⟨l, _, rfl⟩ := of_mem_lets ha
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · show amul ((arcI g x c₀ Q d).mat (gl l)) ((arcI g x c₀ Q d).wmat (w.map gl)) i j ≤ _
      rw [h1]
      exact le_rfl
    · rw [arcI_single]
      exact arcI_wconst g x c₀ Q d (l :: w) i
  · obtain ⟨l, _, rfl⟩ := of_mem_lets ha
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · show (arcI g x c₀ Q d).wmat (w.map gl ++ [gl l]) i j ≤ _
      rw [ArcticInterpretation.wmat_append, h1, aone_mul]
    · rw [arcI_single]
      have h2 : w.map gl ++ [gl l] = (w ++ [l]).map gl := by
        rw [List.map_append]
        rfl
      show (arcI g x c₀ Q d).wconst (w.map gl ++ [gl l]) i ≤ _
      rw [h2]
      exact arcI_wconst g x c₀ Q d (w ++ [l]) i

variable {g x} in
omit [IsOrderedAddMonoid Γ] in
theorem pcol_moved {γ : Γ} {h : List (ℕ × Bool)} (hx : evalG g h x ≠ x) :
    avec (parc (evalG g h)) (pcol x γ) x.succ = ⊥ := by
  rw [avec_parc_succ]
  refine if_neg fun h' => hx ?_
  conv_lhs => rw [← h']
  exact Equiv.Perm.apply_inv_self _ _

variable {g x} in
omit [IsOrderedAddMonoid Γ] in
theorem avec_p_pcol {γ : Γ} (hγ : 0 < γ) : avec (parcP x) (pcol x γ) 0 = (γ : WithBot Γ) := by
  rw [avec_parcP_zero]
  show (0 : WithBot Γ) ⊔ (if x = x then (γ : WithBot Γ) else ⊥) = γ
  rw [if_pos rfl]
  refine sup_eq_right.2 ?_
  rw [← WithBot.coe_zero, WithBot.coe_le_coe]
  exact hγ.le

variable {g x} in
omit [IsOrderedAddMonoid Γ] in
theorem avec_p_moved {γ : Γ} {h : List (ℕ × Bool)} (hx : evalG g h x ≠ x) :
    avec (parcP x) (avec (parc (evalG g h)) (pcol x γ)) 0 = 0 := by
  rw [avec_parcP_zero, pcol_moved hx, avec_parc_zero, sup_bot_eq]
  rfl

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem parc_entries (σ : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) :
    (parc σ : ArcMat Γ (n + 1)) i j = ⊥ ∨ (parc σ : ArcMat Γ (n + 1)) i j = 0 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Fin.cases (Or.inr rfl) (fun _ => Or.inl rfl) j
  · refine Fin.cases (Or.inl rfl) (fun j => ?_) j
    show (if σ j = i then (0 : WithBot Γ) else ⊥) = ⊥ ∨ (if σ j = i then (0 : WithBot Γ) else ⊥) = 0
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem parcP_entries (x : Fin n) (i j : Fin (n + 1)) :
    (parcP x : ArcMat Γ (n + 1)) i j = ⊥ ∨ (parcP x : ArcMat Γ (n + 1)) i j = 0 := by
  refine Fin.cases ?_ (fun i => Or.inl rfl) i
  refine Fin.cases (Or.inr rfl) (fun j => ?_) j
  show (if j = x then (0 : WithBot Γ) else ⊥) = ⊥ ∨ (if j = x then (0 : WithBot Γ) else ⊥) = 0
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem aone_entries (i j : Fin n) : (aone : ArcMat Γ n) i j = ⊥ ∨ (aone : ArcMat Γ n) i j = 0 := by
  rw [aone_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem pcol_entries (x : Fin n) (γ : Γ) (i : Fin (n + 1)) :
    pcol x γ i = ⊥ ∨ pcol x γ i = 0 ∨ pcol x γ i = γ := by
  refine Fin.cases (Or.inr (Or.inl rfl)) (fun i => ?_) i
  show (if i = x then (γ : WithBot Γ) else ⊥) = ⊥ ∨ (if i = x then (γ : WithBot Γ) else ⊥) = 0 ∨
    (if i = x then (γ : WithBot Γ) else ⊥) = γ
  split_ifs
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl rfl

omit [LinearOrder Γ] [IsOrderedAddMonoid Γ] in
theorem arcI_entries {γ : Γ} (hQ : ∀ i j, Q i j = ⊥ ∨ Q i j = 0 ∨ Q i j = γ) (a : ℕ)
    (i j : Fin (n + 1)) : (arcI g x c₀ Q d).mat a i j = ⊥ ∨ (arcI g x c₀ Q d).mat a i j = 0 ∨
      (arcI g x c₀ Q d).mat a i j = γ := by
  have h1 : ∀ {M : ArcMat Γ (n + 1)}, (M i j = ⊥ ∨ M i j = 0) → M i j = ⊥ ∨ M i j = 0 ∨ M i j = γ :=
    fun h => h.elim Or.inl fun h => Or.inr (Or.inl h)
  show (if a = 4 then parcP x else if a = 5 then Q else if a < 6 then aone else parc (lperm g a)) i j = ⊥ ∨
    (if a = 4 then parcP x else if a = 5 then Q else if a < 6 then aone else parc (lperm g a)) i j = 0 ∨
      (if a = 4 then parcP x else if a = 5 then Q else if a < 6 then aone else parc (lperm g a)) i j = γ
  split_ifs
  · exact h1 (parcP_entries x i j)
  · exact hQ i j
  · exact h1 (aone_entries i j)
  · exact h1 (parc_entries _ i j)

/-- The matrix with the column `pcol x γ`. -/
def pcolMat (x : Fin n) (γ : Γ) : ArcMat Γ (n + 1) :=
  Matrix.of fun i => Fin.cons (pcol x γ i) fun _ => ⊥

/-- The matrix with all entries `⊥`. -/
def botMat : ArcMat Γ (n + 1) := Matrix.of fun _ _ => ⊥

/-- If `h` survives in a finite quotient, an interpretation with small entries and without vectors
orients the weak rules weakly and the test rule strictly. -/
theorem arctic_of_survives (hp : Survives p) {γ : Γ} (hγ : 0 < γ) :
    ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), I.Small γ ∧
      (∀ ρ ∈ relSysN p, I.Weak ρ.1 ρ.2) ∧ I.Strict (testR (full p).2).1 (testR (full p).2).2 := by
  obtain ⟨n, g, hr, hh⟩ := (full_survives p).2 hp
  obtain ⟨x, hx⟩ : ∃ x, evalG g (full p).2 x ≠ x := by
    by_contra hcon
    push_neg at hcon
    exact hh (Equiv.ext hcon)
  have hconst : ∀ a, (arcI g x ⊥ (pcolMat x γ) ⊥).const a = ⊥ := by
    intro a
    show (if a = 5 then (⊥ : Fin (n + 1) → WithBot Γ) else Fin.cons ⊥ fun _ => ⊥) = ⊥
    split_ifs
    · rfl
    · funext i
      exact Fin.cases rfl (fun _ => rfl) i
  have hw : ∀ w, (arcI g x ⊥ (pcolMat x γ) ⊥).wconst w = ⊥ := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih =>
      show avec _ ((arcI g x ⊥ (pcolMat x γ) ⊥).wconst w) ⊔ (arcI g x ⊥ (pcolMat x γ) ⊥).const a = ⊥
      rw [ih, avec_bot, hconst, sup_bot_eq]
  refine ⟨n, arcI g x ⊥ (pcolMat x γ) ⊥, ⟨arcI_entries g x _ _ _ fun i j => ?_, fun a => ?_,
    fun a i => by rw [hconst]; rfl⟩, arcI_weak g x _ _ _ hr, fun i j => ?_, fun i => ?_⟩
  · exact Fin.cases (pcol_entries x γ i) (fun _ => Or.inl rfl) j
  · show (if a = 4 then parcP x else if a = 5 then pcolMat x γ else if a < 6 then aone else
      parc (lperm g a)) (0 : Fin (n + 1)) (0 : Fin (n + 1)) = (0 : WithBot Γ)
    split_ifs
    · rfl
    · rfl
    · exact aone_self 0
    · rfl
  · -- the matrices of the test rule
    have e5 : (arcI g x ⊥ (pcolMat x γ) ⊥).wmat [5] = pcolMat x γ :=
      ArcticInterpretation.wmat_single _ 5
    have e1 : (arcI g x ⊥ (pcolMat x γ) ⊥).wmat (testR (full p).2).1 i j =
        avec (parcP x) (fun k => pcolMat x γ k j) i := by
      show amul (parcP x) ((arcI g x ⊥ (pcolMat x γ) ⊥).wmat [5]) i j = _
      rw [e5]
      rfl
    have e2 : (arcI g x ⊥ (pcolMat x γ) ⊥).wmat (testR (full p).2).2 i j =
        avec (parcP x) (avec (parc (evalG g (full p).2)) fun k => pcolMat x γ k j) i := by
      show amul (parcP x) ((arcI g x ⊥ (pcolMat x γ) ⊥).wmat ((full p).2.map gl ++ [5])) i j = _
      rw [ArcticInterpretation.wmat_append, arcI_wmat, e5]
      rfl
    rw [e1, e2]
    refine Fin.cases ?_ (fun j => ?_) j
    · refine Fin.cases ?_ (fun i => ?_) i
      · left
        show avec (parcP x) (avec (parc (evalG g (full p).2)) (pcol x γ)) 0 < avec (parcP x) (pcol x γ) 0
        rw [avec_p_pcol hγ, avec_p_moved hx, ← WithBot.coe_zero, WithBot.coe_lt_coe]
        exact hγ
      · right
        exact ⟨avec_parcP_succ _ _ _, avec_parcP_succ _ _ _⟩
    · right
      have h0 : (fun k => pcolMat x γ k j.succ) = (⊥ : Fin (n + 1) → WithBot Γ) := rfl
      rw [h0]
      refine ⟨congrFun (avec_bot _) i, ?_⟩
      rw [avec_bot]
      exact congrFun (avec_bot _) i
  · right
    rw [hw, hw]
    exact ⟨rfl, rfl⟩

/-- The same with vectors that have the first entry zero. -/
theorem arctic_positive_of_survives (hp : Survives p) {γ : Γ} (hγ : 0 < γ) :
    ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), I.SmallPos γ ∧
      (∀ ρ ∈ relSysN p, I.Weak ρ.1 ρ.2) ∧ I.Strict (testR (full p).2).1 (testR (full p).2).2 := by
  obtain ⟨n, g, hr, hh⟩ := (full_survives p).2 hp
  obtain ⟨x, hx⟩ : ∃ x, evalG g (full p).2 x ≠ x := by
    by_contra hcon
    push_neg at hcon
    exact hh (Equiv.ext hcon)
  refine ⟨n, arcI g x 0 botMat (pcol x γ), ⟨arcI_entries g x _ _ _ fun _ _ => Or.inl rfl,
    fun a i => ?_, fun a => ?_⟩, arcI_weak g x _ _ _ hr, fun i j => ?_, fun i => ?_⟩
  · show (if a = 5 then pcol x γ else Fin.cons 0 fun _ => ⊥) i = ⊥ ∨
      (if a = 5 then pcol x γ else Fin.cons 0 fun _ => ⊥) i = 0 ∨
        (if a = 5 then pcol x γ else Fin.cons 0 fun _ => ⊥) i = (γ : WithBot Γ)
    split_ifs
    · exact pcol_entries x γ i
    · exact Fin.cases (Or.inr (Or.inl rfl)) (fun _ => Or.inl rfl) i
  · show (if a = 5 then pcol x γ else Fin.cons 0 fun _ => ⊥) (0 : Fin (n + 1)) = (0 : WithBot Γ)
    split_ifs
    · rfl
    · rfl
  · -- the matrices are `⊥`
    have e5 : (arcI g x 0 botMat (pcol x γ)).wmat [5] = botMat :=
      ArcticInterpretation.wmat_single _ 5
    have h0 : (fun k => (botMat : ArcMat Γ (n + 1)) k j) = (⊥ : Fin (n + 1) → WithBot Γ) := rfl
    right
    constructor
    · show amul (parcP x) ((arcI g x 0 botMat (pcol x γ)).wmat [5]) i j = ⊥
      rw [e5, amul_eq_avec, h0, avec_bot]
      rfl
    · show amul (parcP x) ((arcI g x 0 botMat (pcol x γ)).wmat ((full p).2.map gl ++ [5])) i j = ⊥
      rw [ArcticInterpretation.wmat_append, e5, amul_eq_avec]
      have h1 : (fun k => amul ((arcI g x 0 botMat (pcol x γ)).wmat ((full p).2.map gl)) botMat k j) =
          (⊥ : Fin (n + 1) → WithBot Γ) := by
        funext k
        rw [amul_eq_avec, h0, avec_bot]
      rw [h1, avec_bot]
      rfl
  · have e5 : (arcI g x 0 botMat (pcol x γ)).wconst [5] = pcol x γ := by
      show avec _ ⊥ ⊔ pcol x γ = _
      rw [avec_bot, bot_sup_eq]
    have e1 : (arcI g x 0 botMat (pcol x γ)).wconst (testR (full p).2).1 i =
        avec (parcP x) (pcol x γ) i ⊔ (Fin.cons 0 fun _ => ⊥ : Fin (n + 1) → WithBot Γ) i := by
      show (avec (parcP x) ((arcI g x 0 botMat (pcol x γ)).wconst [5]) ⊔ _) i = _
      rw [e5]
      rfl
    have e2 : (arcI g x 0 botMat (pcol x γ)).wconst (testR (full p).2).2 i =
        avec (parcP x) (avec (parc (evalG g (full p).2)) (pcol x γ) ⊔
          (arcI g x 0 botMat (pcol x γ)).wconst ((full p).2.map gl)) i ⊔
            (Fin.cons 0 fun _ => ⊥ : Fin (n + 1) → WithBot Γ) i := by
      show (avec (parcP x) ((arcI g x 0 botMat (pcol x γ)).wconst ((full p).2.map gl ++ [5])) ⊔ _) i = _
      rw [ArcticInterpretation.wconst_append, arcI_wmat, e5]
      rfl
    rw [e1, e2]
    refine Fin.cases ?_ (fun i => ?_) i
    · left
      have hle := arcI_wconst g x 0 botMat (pcol x γ) (full p).2
      have h1 : avec (parcP x) (avec (parc (evalG g (full p).2)) (pcol x γ) ⊔
          (arcI g x 0 botMat (pcol x γ)).wconst ((full p).2.map gl)) 0 ≤ 0 := by
        rw [avec_sup]
        refine sup_le (avec_p_moved hx).le ?_
        rw [avec_parcP_zero]
        exact sup_le (hle 0) ((hle x.succ).trans bot_le)
      have h2 : (0 : WithBot Γ) < γ := by
        rw [← WithBot.coe_zero, WithBot.coe_lt_coe]
        exact hγ
      rw [avec_p_pcol hγ]
      exact (sup_le h1 le_rfl).trans_lt (h2.trans_le le_sup_left)
    · right
      rw [avec_parcP_succ, avec_parcP_succ]
      exact ⟨sup_bot_eq _, sup_bot_eq _⟩

end Model

/-! ## The theorems -/

section Theorems

open ArcticInterpretation

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The hypothesis is Slobodskoi's theorem. The input is a finite list of weak rules and one strict
rule, with nonempty left sides. Let `X` hold if both small interpretations exist. Let `X` imply that for
some dimension an arctic interpretation does not increase the matrices of the weak rules and does not orient
the strict rule weakly from right to left. Then no computable function decides `X`. -/
theorem not_computable_arctic (slobodskoi : ¬ ComputablePred Survives) {γ : Γ} (hγ : 0 < γ)
    {Δ : Type*} [AddCommGroup Δ] [LinearOrder Δ] [IsOrderedAddMonoid Δ]
    {X : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Prop}
    (h1 : ∀ c, (∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), I.Small γ ∧
        (∀ ρ ∈ c.1, I.Weak ρ.1 ρ.2) ∧ I.Strict c.2.1 c.2.2) →
      (∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), I.SmallPos γ ∧
        (∀ ρ ∈ c.1, I.Weak ρ.1 ρ.2) ∧ I.Strict c.2.1 c.2.2) → X c)
    (h2 : ∀ c, X c → ∃ (D : ℕ) (I : ArcticInterpretation Δ D),
      (∀ ρ ∈ c.1, ∀ i j, I.wmat ρ.2 i j ≤ I.wmat ρ.1 i j) ∧ ¬ I.Weak c.2.2 c.2.1) :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ X c) := by
  rintro ⟨f, hf, h⟩
  refine slobodskoi (ComputablePred.computable_iff.2
    ⟨fun p => f (relSysN p, testR (full p).2), hf.comp removal_computable, ?_⟩)
  funext p
  have hp := h _ (nonemptyLeft_relSysN p)
  refine propext ⟨fun hs => hp.2 (h1 _ (arctic_of_survives hs hγ) (arctic_positive_of_survives hs hγ)),
    fun hx => ?_⟩
  obtain ⟨D, I, b, c⟩ := h2 _ (hp.1 hx)
  exact I.survives_of_arctic b c

/-- Classes of interpretations. Let `P` be a class of arctic interpretations with finite first
values that contains all small interpretations of one of the two kinds. No algorithm decides if an
interpretation in `P` orients the weak rules weakly and the other rule strictly. -/
theorem not_computable_arctic_class (slobodskoi : ¬ ComputablePred Survives) {γ : Γ} (hγ : 0 < γ)
    {P : ∀ D : ℕ, ArcticInterpretation Γ (D + 1) → Prop}
    (hP : (∀ D I, I.Small γ → P D I) ∨ ∀ D I, I.SmallPos γ → P D I)
    (hfin : ∀ D I, P D I → I.SomewhereFinite) :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), P D I ∧
        (∀ ρ ∈ c.1, I.Weak ρ.1 ρ.2) ∧ I.Strict c.2.1 c.2.2) := by
  refine not_computable_arctic (Δ := Γ) slobodskoi hγ (fun c a b => ?_) fun c => ?_
  · rcases hP with hP | hP
    · obtain ⟨D, I, hs, h⟩ := a
      exact ⟨D, I, hP D I hs, h⟩
    · obtain ⟨D, I, hs, h⟩ := b
      exact ⟨D, I, hP D I hs, h⟩
  · rintro ⟨D, I, hI, hw, hs⟩
    exact ⟨D + 1, I, fun ρ hρ => (hw ρ hρ).1, Strict.not_weak (hfin D I hI) hs⟩

/-- Values. The same if the rules are oriented by the values at all vectors with first coordinate
at least zero. -/
theorem not_computable_arctic_values (slobodskoi : ¬ ComputablePred Survives) {γ : Γ} (hγ : 0 < γ)
    {P : ∀ D : ℕ, ArcticInterpretation Γ (D + 1) → Prop}
    (hP : (∀ D I, I.Small γ → P D I) ∨ ∀ D I, I.SmallPos γ → P D I)
    (hfin : ∀ D I, P D I → I.SomewhereFinite) :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ ∃ (D : ℕ) (I : ArcticInterpretation Γ (D + 1)), P D I ∧
        (∀ ρ ∈ c.1, I.WeakVal ρ.1 ρ.2) ∧ I.StrictVal c.2.1 c.2.2) := by
  haveI : Nontrivial Γ := ⟨⟨0, γ, hγ.ne⟩⟩
  refine not_computable_arctic (Δ := Γ) slobodskoi hγ (fun c a b => ?_) fun c => ?_
  · rcases hP with hP | hP
    · obtain ⟨D, I, hs, hw, ht⟩ := a
      exact ⟨D, I, hP D I hs, fun ρ hρ => Weak.weakVal I (hw ρ hρ), Strict.strictVal I ht⟩
    · obtain ⟨D, I, hs, hw, ht⟩ := b
      exact ⟨D, I, hP D I hs, fun ρ hρ => Weak.weakVal I (hw ρ hρ), Strict.strictVal I ht⟩
  · rintro ⟨D, I, hI, hw, hs⟩
    refine ⟨D + 1, I, fun ρ hρ => WeakVal.wmat_le I (hw ρ hρ), fun h => ?_⟩
    obtain ⟨x, hx, i, hi⟩ := StrictVal.exists_lt (hfin D I hI) hs
    exact absurd (Weak.weakVal I h x hx i) (not_le_of_gt hi)

/-- Arctic natural numbers. The entries are natural numbers and `⊥`, and each letter has a finite
first entry of the matrix or of the vector. -/
theorem not_computable_arctic_naturals (slobodskoi : ¬ ComputablePred Survives) :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ ∃ (D : ℕ) (I : ArcticInterpretation ℤ (D + 1)),
        ((∀ a i j, I.mat a i j = ⊥ ∨ 0 ≤ I.mat a i j) ∧ (∀ a i, I.const a i = ⊥ ∨ 0 ≤ I.const a i) ∧
          I.SomewhereFinite) ∧ (∀ ρ ∈ c.1, I.Weak ρ.1 ρ.2) ∧ I.Strict c.2.1 c.2.2) := by
  refine not_computable_arctic_class slobodskoi (Γ := ℤ) one_pos
    (P := fun D I => (∀ a i j, I.mat a i j = ⊥ ∨ 0 ≤ I.mat a i j) ∧
      (∀ a i, I.const a i = ⊥ ∨ 0 ≤ I.const a i) ∧ I.SomewhereFinite) (Or.inl fun D I hs => ?_)
    fun D I h => h.2.2
  refine ⟨fun a i j => ?_, fun a i => Or.inl (hs.2.2 a i), fun a => Or.inl ?_⟩
  · rcases hs.1 a i j with h | h | h
    · exact Or.inl h
    · exact Or.inr h.ge
    · refine Or.inr ?_
      rw [h, ← WithBot.coe_zero, WithBot.coe_le_coe]
      exact zero_le_one
  · rw [hs.2.1 a]
    exact WithBot.coe_ne_bot (a := (0 : ℤ))

/-- Arctic integers. The entries are integers and `⊥`, and the first entry of each vector is at
least zero. -/
theorem not_computable_arctic_integers (slobodskoi : ¬ ComputablePred Survives) :
    ¬ ∃ f : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ c, NonemptyLeft c → (f c = true ↔ ∃ (D : ℕ) (I : ArcticInterpretation ℤ (D + 1)),
        (∀ a, 0 ≤ I.const a 0) ∧ (∀ ρ ∈ c.1, I.Weak ρ.1 ρ.2) ∧ I.Strict c.2.1 c.2.2) :=
  not_computable_arctic_class slobodskoi (Γ := ℤ) one_pos (P := fun _ I => ∀ a, 0 ≤ I.const a 0)
    (Or.inr fun _ _ hs a => (hs.2.2 a).ge) fun _ _ h a =>
      Or.inr (ne_bot_of_le_ne_bot (WithBot.coe_ne_bot (a := (0 : ℤ))) (h a))

end Theorems

end ObservationBoundary.Meta.MatrixTermination
