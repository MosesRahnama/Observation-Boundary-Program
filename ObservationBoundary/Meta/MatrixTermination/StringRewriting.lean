/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.AnyDimension

set_option autoImplicit false

/-!
# String rewriting systems and matrix interpretations of some dimension

For a finite list of relators and a word `h` in the generators of a group the file gives a finite string
rewriting system. A matrix interpretation of some dimension orients every rule of the system if and only
if `h` survives in some finite quotient of the group. The proof uses the words over the generators: a
part of the system limits the growth of their matrices, so on each strong component of the positive
entries the letters act as permutations, up to a change of the basis that Malcev's theorem absorbs. The
relative form has one strict rule and the relators as weak rules in both directions.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Matrix

/-! ## Words as terms -/

/-- The signature of string rewriting: one unary symbol for each natural number. -/
def strSig : Signature := ⟨ℕ, fun _ => 1⟩

/-- A word of unary symbols in front of the variable. -/
def strT : List ℕ → Term strSig Unit
  | [] => .var ()
  | a :: w => .app (S := strSig) a fun _ => strT w

/-- Weak orientation: the value of the left side is at least the value of the right side in every entry,
for every assignment. -/
def Interpretation.Weak {R : Type*} [CommSemiring R] [LE R] {S : Signature} {X : Type} {D : ℕ}
    (I : Interpretation R S D) (l r : Term S X) : Prop :=
  ∀ α i, I.eval α r i ≤ I.eval α l i

section Words

variable {R : Type*} [CommSemiring R] {D : ℕ}

theorem matW_nil (μ : ℕ → Matrix (Fin D) (Fin D) R) : matW μ [] = 1 := rfl

theorem matW_cons (μ : ℕ → Matrix (Fin D) (Fin D) R) (a : ℕ) (w : List ℕ) :
    matW μ (a :: w) = μ a * matW μ w := by
  unfold matW
  rw [List.map_cons, List.prod_cons]

theorem matW_append (μ : ℕ → Matrix (Fin D) (Fin D) R) (u v : List ℕ) :
    matW μ (u ++ v) = matW μ u * matW μ v := by
  unfold matW
  rw [List.map_append, List.prod_append]

theorem matW_single (μ : ℕ → Matrix (Fin D) (Fin D) R) (a : ℕ) : matW μ [a] = μ a := by
  rw [matW_cons, matW_nil, mul_one]

variable (I : Interpretation R strSig D)

/-- The matrix of a letter. -/
def lmat (a : ℕ) : Matrix (Fin D) (Fin D) R := I.mat a (0 : Fin 1)

/-- The vector of a letter. -/
def lvec (a : ℕ) : Fin D → R := I.const a

/-- The vector of a word. -/
def wvec : List ℕ → Fin D → R
  | [] => 0
  | a :: w => lmat I a *ᵥ wvec w + lvec I a

theorem eval_strT_cons (α : Unit → Fin D → R) (a : ℕ) (w : List ℕ) :
    I.eval α (strT (a :: w)) = lmat I a *ᵥ I.eval α (strT w) + lvec I a := by
  show (∑ p : Fin 1, I.mat a p *ᵥ I.eval α (strT w)) + I.const a = _
  rw [Fin.sum_univ_one]
  rfl

/-- The value of a word: the product of the matrices of its letters and its vector. -/
theorem eval_strT (α : Unit → Fin D → R) (w : List ℕ) :
    I.eval α (strT w) = matW (lmat I) w *ᵥ α () + wvec I w := by
  induction w with
  | nil =>
    show α () = (1 : Matrix (Fin D) (Fin D) R) *ᵥ α () + 0
    rw [Matrix.one_mulVec, add_zero]
  | cons a w ih =>
    rw [eval_strT_cons, ih, matW_cons]
    show _ = (lmat I a * matW (lmat I) w) *ᵥ α () + (lmat I a *ᵥ wvec I w + lvec I a)
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

theorem wvec_append (u v : List ℕ) :
    wvec I (u ++ v) = matW (lmat I) u *ᵥ wvec I v + wvec I u := by
  induction u with
  | nil =>
    show wvec I v = (1 : Matrix (Fin D) (Fin D) R) *ᵥ wvec I v + 0
    rw [Matrix.one_mulVec, add_zero]
  | cons a u ih =>
    show lmat I a *ᵥ wvec I (u ++ v) + lvec I a = _
    rw [ih, matW_cons, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
    rfl

end Words

/-! ## Entrywise order and growth -/

section Growth

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] {D : ℕ}

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem Interpretation.Orients.weak {S : Signature} {X : Type} {I : Interpretation R S D}
    {J : Set (Fin D)} {δ : R} {l r : Term S X} (h : I.Orients J δ l r) : I.Weak l r :=
  fun α i => (h α).1 i

/-- Every entry of `A` is at most the entry of `B` at the same place. -/
def EntryLe (A B : Matrix (Fin D) (Fin D) R) : Prop := ∀ i j, A i j ≤ B i j

omit [CommSemiring R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem EntryLe.refl (A : Matrix (Fin D) (Fin D) R) : EntryLe A A := fun _ _ => le_rfl

omit [CommSemiring R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem EntryLe.trans {A B C : Matrix (Fin D) (Fin D) R} (h1 : EntryLe A B) (h2 : EntryLe B C) :
    EntryLe A C := fun i j => (h1 i j).trans (h2 i j)

theorem EntryLe.mul {A B A' B' : Matrix (Fin D) (Fin D) R} (h : EntryLe A B) (h' : EntryLe A' B') :
    EntryLe (A * A') (B * B') := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ => mul_le_mul (h i k) (h' k j) (zero_le _) (zero_le _)

/-- An entry of a product is at least each of its summands. -/
theorem mul_le_mul_entry (A B : Matrix (Fin D) (Fin D) R) (i k j : Fin D) :
    A i k * B k j ≤ (A * B) i j := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun l => A i l * B l j) (fun _ _ => zero_le _) (Finset.mem_univ k)

/-- Matrices. -/
theorem matW_le_of_weak [Archimedean R] {I : Interpretation R strSig D} {l r : List ℕ}
    (h : I.Weak (strT l) (strT r)) : EntryLe (matW (lmat I) r) (matW (lmat I) l) := by
  intro i j
  refine entry_le (c := wvec I l) (c' := wvec I r) (fun v k => ?_) i j
  have h1 := h (fun _ => v) k
  rwa [eval_strT, eval_strT] at h1

omit [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
/-- Vectors. -/
theorem wvec_le_of_weak {I : Interpretation R strSig D} {l r : List ℕ}
    (h : I.Weak (strT l) (strT r)) (i : Fin D) : wvec I r i ≤ wvec I l i := by
  have h1 := h 0 i
  rw [eval_strT, eval_strT] at h1
  simpa only [Pi.zero_apply, Matrix.mulVec_zero, zero_add] using h1

variable (M : ℕ → Matrix (Fin D) (Fin D) R) (T : Matrix (Fin D) (Fin D) R) (Γ : List ℕ)

/-- Long words on the left. -/
theorem word_le (hT : ∀ a ∈ Γ, ∀ b ∈ Γ, ∀ c ∈ Γ, EntryLe (M b * M c * T) (T * M a)) (w : List ℕ) :
    ∀ v : List ℕ, (∀ a ∈ w, a ∈ Γ) → (∀ a ∈ v, a ∈ Γ) → v.length = 2 * w.length →
      EntryLe (matW M v * T) (T * matW M w) := by
  induction w with
  | nil =>
    intro v _ _ hl
    have hv : v = [] := List.length_eq_zero_iff.1 (by rw [hl, List.length_nil])
    subst hv
    rw [matW_nil, one_mul, mul_one]
    exact EntryLe.refl T
  | cons a w ih =>
    intro v hw hv hl
    obtain _ | ⟨b, _ | ⟨c, v⟩⟩ := v
    · rw [List.length_nil, List.length_cons] at hl
      omega
    · rw [List.length_cons, List.length_nil, List.length_cons] at hl
      omega
    · rw [List.length_cons, List.length_cons, List.length_cons] at hl
      have h1 := ih v (fun x hx => hw x (List.mem_cons_of_mem _ hx))
        (fun x hx => hv x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) (by omega)
      have h2 := hT a (hw a List.mem_cons_self) b (hv b List.mem_cons_self) c
        (hv c (List.mem_cons_of_mem _ List.mem_cons_self))
      have e1 : matW M (b :: c :: v) * T = M b * M c * (matW M v * T) := by
        rw [matW_cons, matW_cons]
        simp only [mul_assoc]
      have e2 : T * matW M (a :: w) = T * M a * matW M w := by rw [matW_cons, mul_assoc]
      have h3 := (EntryLe.refl (M b * M c)).mul h1
      rw [← mul_assoc (M b * M c) T] at h3
      rw [e1, e2]
      exact h3.trans (h2.mul (EntryLe.refl _))

/-- The sum of all entries. -/
def msum (A : Matrix (Fin D) (Fin D) R) : R := ∑ i, ∑ j, A i j

theorem msum_mul (A B : Matrix (Fin D) (Fin D) R) : msum (A * B) ≤ msum A * msum B := by
  unfold msum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  calc ∑ j, (A * B) i j = ∑ j, ∑ k, A i k * B k j :=
        Finset.sum_congr rfl fun j _ => Matrix.mul_apply
    _ = ∑ k, ∑ j, A i k * B k j := Finset.sum_comm
    _ ≤ ∑ k, A i k * ∑ k', ∑ j, B k' j := Finset.sum_le_sum fun k _ => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k' => ∑ j, B k' j)
          (fun _ _ => zero_le _) (Finset.mem_univ k)) (zero_le _)

theorem entry_le_msum (A : Matrix (Fin D) (Fin D) R) (i j : Fin D) : A i j ≤ msum A :=
  (Finset.single_le_sum (f := fun j => A i j) (fun _ _ => zero_le _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, A i j) (fun _ _ => zero_le _) (Finset.mem_univ i))

omit [CanonicallyOrderedAdd R] in
theorem msum_mono {A B : Matrix (Fin D) (Fin D) R} (h : EntryLe A B) : msum A ≤ msum B :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

/-- The word `w` repeated `2 ^ k` times. -/
def dbl (w : List ℕ) : ℕ → List ℕ
  | 0 => w
  | k + 1 => dbl w k ++ dbl w k

theorem mem_dbl {w : List ℕ} {a : ℕ} : ∀ {k : ℕ}, a ∈ dbl w k → a ∈ w
  | 0, h => h
  | _ + 1, h => (List.mem_append.1 h).elim mem_dbl mem_dbl

/-- Growth. The powers with exponent `2 ^ k` of a number above one pass every bound `c ^ k * C`. -/
theorem exists_pow_gt [Archimedean R] {d : R} (hd : 1 < d) (c C : R) :
    ∃ k : ℕ, c ^ k * C < d ^ (2 ^ k) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 * (c + 1)) hd
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (one_lt_two : (1 : R) < 2)
  have hmj := le_max_left m n
  have hnj := le_max_right m n
  generalize max m n = j at hmj hnj
  refine ⟨3 * j, ?_⟩
  have h1 : m * (3 * j) ≤ 2 ^ (3 * j) := by
    have h2 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have e : (j + 1) ^ 3 = j * (3 * j) + (j ^ 3 + 3 * j + 1) := by ring
    calc m * (3 * j) ≤ j * (3 * j) := Nat.mul_le_mul_right _ hmj
      _ ≤ (j + 1) ^ 3 := by rw [e]; exact Nat.le_add_right _ _
      _ ≤ (2 ^ j) ^ 3 := Nat.pow_le_pow_left h2 3
      _ = 2 ^ (3 * j) := by rw [← pow_mul, mul_comm]
  have h3 : C < (2 : R) ^ (3 * j) :=
    hn.trans_le (pow_le_pow_right₀ one_le_two (by omega))
  have h4 : (0 : R) < c + 1 := lt_of_lt_of_le one_pos (le_add_of_nonneg_left (zero_le _))
  calc c ^ (3 * j) * C ≤ (c + 1) ^ (3 * j) * C :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (zero_le _) (le_add_of_nonneg_right zero_le_one) _) (zero_le _)
    _ < (c + 1) ^ (3 * j) * 2 ^ (3 * j) := mul_lt_mul_of_pos_left h3 (pow_pos h4 _)
    _ = (2 * (c + 1)) ^ (3 * j) := by rw [mul_pow, mul_comm]
    _ ≤ (d ^ m) ^ (3 * j) := pow_le_pow_left₀ (zero_le _) hm.le _
    _ = d ^ (m * (3 * j)) := (pow_mul _ _ _).symm
    _ ≤ d ^ (2 ^ (3 * j)) := pow_le_pow_right₀ hd.le h1

/-- Every diagonal entry of every word over `Γ` is at most one. -/
theorem diag_le_one [Archimedean R]
    (hT : ∀ a ∈ Γ, ∀ b ∈ Γ, ∀ c ∈ Γ, EntryLe (M b * M c * T) (T * M a)) (hT1 : EntryLe 1 T)
    {w : List ℕ} (hw : ∀ a ∈ w, a ∈ Γ) (i : Fin D) : matW M w i i ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨k, hk⟩ := exists_pow_gt hlt (msum T) (msum (matW M w))
  have h1 : ∀ k, msum (matW M (dbl w k)) ≤ msum T ^ k * msum (matW M w) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact le_rfl
    | succ k ih =>
      have h2 : EntryLe (matW M (dbl w (k + 1))) (T * matW M (dbl w k)) := by
        have h3 := word_le M T Γ hT (dbl w k) (dbl w (k + 1)) (fun a ha => hw a (mem_dbl ha))
          (fun a ha => hw a (mem_dbl ha))
          (by
            show (dbl w k ++ dbl w k).length = _
            rw [List.length_append, two_mul])
        have h4 := (EntryLe.refl (matW M (dbl w (k + 1)))).mul hT1
        rw [mul_one] at h4
        exact h4.trans h3
      calc msum (matW M (dbl w (k + 1))) ≤ msum (T * matW M (dbl w k)) := msum_mono h2
        _ ≤ msum T * msum (matW M (dbl w k)) := msum_mul _ _
        _ ≤ msum T * (msum T ^ k * msum (matW M w)) := mul_le_mul_of_nonneg_left ih (zero_le _)
        _ = msum T ^ (k + 1) * msum (matW M w) := by rw [pow_succ', mul_assoc]
  have h5 : ∀ k, matW M w i i ^ (2 ^ k) ≤ matW M (dbl w k) i i := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_one]
      exact le_rfl
    | succ k ih =>
      show _ ≤ matW M (dbl w k ++ dbl w k) i i
      rw [matW_append, pow_succ 2 k, pow_mul, sq]
      exact (mul_le_mul ih ih (zero_le _) (zero_le _)).trans (mul_le_mul_entry _ _ i i i)
  exact absurd (((h5 k).trans (entry_le_msum _ i i)).trans (h1 k)) (not_le_of_gt hk)

/-! ## A strong component of the positive entries -/

/-- Some word over `Γ` has a positive entry at `(i, j)`. -/
def Reach (i j : Fin D) : Prop := ∃ w : List ℕ, (∀ a ∈ w, a ∈ Γ) ∧ 0 < matW M w i j

variable {M Γ}

omit [CanonicallyOrderedAdd R] in
theorem Reach.refl (i : Fin D) : Reach M Γ i i :=
  ⟨[], fun _ h => absurd h List.not_mem_nil, by
    rw [matW_nil, Matrix.one_apply_eq]
    exact one_pos⟩

theorem Reach.trans {i j k : Fin D} (h1 : Reach M Γ i j) (h2 : Reach M Γ j k) : Reach M Γ i k := by
  obtain ⟨u, hu, hu'⟩ := h1
  obtain ⟨v, hv, hv'⟩ := h2
  refine ⟨u ++ v, fun a ha => (List.mem_append.1 ha).elim (hu a) (hv a), ?_⟩
  rw [matW_append]
  exact (mul_pos hu' hv').trans_le (mul_le_mul_entry _ _ i j k)

variable (M Γ)

/-- The strong component of `i`. -/
def Comp (i j : Fin D) : Prop := Reach M Γ i j ∧ Reach M Γ j i

open Classical in
/-- The matrix `A` on the places of `Q`, and the identity matrix outside. -/
noncomputable def cut (Q : Fin D → Prop) (A : Matrix (Fin D) (Fin D) R) : Matrix (Fin D) (Fin D) R :=
  Matrix.of fun j k => if Q j ∧ Q k then A j k else if j = k then 1 else 0

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
theorem cut_one (Q : Fin D → Prop) : cut Q (1 : Matrix (Fin D) (Fin D) R) = 1 := by
  ext j k
  simp only [cut, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> rfl

omit [IsStrictOrderedRing R] in
/-- The restriction to `Q` is multiplicative if no positive product leaves `Q`. -/
theorem cut_mul {Q : Fin D → Prop} {A B : Matrix (Fin D) (Fin D) R}
    (h : ∀ j k l, Q j → Q k → 0 < A j l → 0 < B l k → Q l) : cut Q (A * B) = cut Q A * cut Q B := by
  ext j k
  simp only [cut, Matrix.of_apply, Matrix.mul_apply]
  by_cases hj : Q j
  · by_cases hk : Q k
    · rw [if_pos ⟨hj, hk⟩]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : Q l
      · rw [if_pos ⟨hj, hl⟩, if_pos ⟨hl, hk⟩]
      · rw [if_neg (fun h' => hl h'.2), if_neg (show ¬ j = l from fun h' => hl (h' ▸ hj)), zero_mul]
        rcases eq_or_lt_of_le (zero_le (A j l)) with h0 | h0
        · rw [← h0, zero_mul]
        · rcases eq_or_lt_of_le (zero_le (B l k)) with h1 | h1
          · rw [← h1, mul_zero]
          · exact absurd (h j k l hj hk h0 h1) hl
    · rw [if_neg (fun h' => hk h'.2), if_neg (show ¬ j = k from fun h' => hk (h' ▸ hj))]
      symm
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg (show ¬ (Q l ∧ Q k) from fun h' => hk h'.2)]
      by_cases hl : l = k
      · subst hl
        rw [if_neg (show ¬ (Q j ∧ Q l) from fun h' => hk h'.2),
          if_neg (show ¬ j = l from fun h' => hk (h' ▸ hj)), zero_mul]
      · rw [if_neg hl, mul_zero]
  · rw [if_neg (fun h' => hj h'.1), Finset.sum_eq_single j]
    · rw [if_neg (show ¬ (Q j ∧ Q j) from fun h' => hj h'.1), if_pos rfl, one_mul,
        if_neg (show ¬ (Q j ∧ Q k) from fun h' => hj h'.1)]
    · intro l _ hl
      rw [if_neg (show ¬ (Q j ∧ Q l) from fun h' => hj h'.1), if_neg (Ne.symm hl), zero_mul]
    · intro h'
      exact absurd (Finset.mem_univ _) h'

/-- Words. -/
theorem cut_append (i : Fin D) {u v : List ℕ} (hu : ∀ a ∈ u, a ∈ Γ) (hv : ∀ a ∈ v, a ∈ Γ) :
    cut (Comp M Γ i) (matW M (u ++ v)) =
      cut (Comp M Γ i) (matW M u) * cut (Comp M Γ i) (matW M v) := by
  rw [matW_append]
  exact cut_mul fun j k l hj hk h1 h2 =>
    ⟨hj.1.trans ⟨u, hu, h1⟩, Reach.trans ⟨v, hv, h2⟩ hk.2⟩

/-- The word `w` repeated `n` times. -/
def rep (w : List ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => rep w n ++ w

theorem mem_rep {w : List ℕ} {a : ℕ} : ∀ {n : ℕ}, a ∈ rep w n → a ∈ w
  | 0, h => absurd h List.not_mem_nil
  | _ + 1, h => (List.mem_append.1 h).elim mem_rep id

/-- A word with a matrix of at least one restricts to one on every strong component. -/
theorem cut_eq_one [Archimedean R]
    (hdiag : ∀ w : List ℕ, (∀ a ∈ w, a ∈ Γ) → ∀ i, matW M w i i ≤ 1) (i : Fin D) {w : List ℕ}
    (hw : ∀ a ∈ w, a ∈ Γ) (h1 : EntryLe 1 (matW M w)) : cut (Comp M Γ i) (matW M w) = 1 := by
  have hd : ∀ j, 1 ≤ matW M w j j := fun j => by
    have h2 := h1 j j
    rwa [Matrix.one_apply_eq] at h2
  ext j k
  simp only [cut, Matrix.of_apply]
  by_cases hjk : Comp M Γ i j ∧ Comp M Γ i k
  · rw [if_pos hjk]
    by_cases h3 : j = k
    · subst h3
      rw [Matrix.one_apply_eq]
      exact le_antisymm (hdiag w hw j) (hd j)
    · rw [Matrix.one_apply_ne h3]
      by_contra hne
      have hpos : 0 < matW M w j k := pos_iff_ne_zero.2 hne
      obtain ⟨u, hu, hu'⟩ : Reach M Γ k j := hjk.2.2.trans hjk.1.1
      have hpow : ∀ n : ℕ, (n : R) * matW M w j k ≤ matW M (rep w n) j k ∧
          1 ≤ matW M (rep w n) j j := by
        intro n
        induction n with
        | zero =>
          refine ⟨?_, ?_⟩
          · rw [Nat.cast_zero, zero_mul]
            exact zero_le _
          · show 1 ≤ (1 : Matrix (Fin D) (Fin D) R) j j
            rw [Matrix.one_apply_eq]
        | succ n ih =>
          obtain ⟨ih1, ih2⟩ := ih
          show ((n + 1 : ℕ) : R) * _ ≤ matW M (rep w n ++ w) j k ∧ 1 ≤ matW M (rep w n ++ w) j j
          rw [matW_append]
          constructor
          · rw [Matrix.mul_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
              Nat.cast_succ, add_mul, one_mul, add_comm]
            refine add_le_add ?_ ?_
            · have h4 := mul_le_mul_of_nonneg_right ih2 (zero_le (matW M w j k))
              rwa [one_mul] at h4
            · have h4 := mul_le_mul ih1 (hd k) zero_le_one (zero_le _)
              rw [mul_one] at h4
              exact h4.trans (Finset.single_le_sum
                (f := fun l => matW M (rep w n) j l * matW M w l k) (fun _ _ => zero_le _)
                (Finset.mem_erase.2 ⟨Ne.symm h3, Finset.mem_univ k⟩))
          · have h4 := mul_le_mul ih2 (hd j) zero_le_one (zero_le _)
            rw [one_mul] at h4
            exact h4.trans (mul_le_mul_entry _ _ j j j)
      obtain ⟨n, hn⟩ := Archimedean.arch (2 : R) (mul_pos hpos hu')
      have h5 := hdiag (rep w n ++ u)
        (fun a ha => (List.mem_append.1 ha).elim (fun h => hw a (mem_rep h)) (hu a)) j
      rw [matW_append] at h5
      have h6 : (n : R) * matW M w j k * matW M u k j ≤ 1 :=
        ((mul_le_mul_of_nonneg_right (hpow n).1 (zero_le _)).trans
          (mul_le_mul_entry _ _ j k j)).trans h5
      rw [nsmul_eq_mul, ← mul_assoc] at hn
      exact absurd (hn.trans h6) (not_le_of_gt one_lt_two)
  · rw [if_neg hjk, Matrix.one_apply]

end Growth

/-! ## The string system of a presentation and a word -/

/-- The letter of a generator or of its inverse. -/
def gl (l : ℕ × Bool) : ℕ := 2 * l.1 + (if l.2 then 6 else 7)

/-- The letters with limited growth: the letter `3` and the letters of the generators. -/
def gam (gs : List ℕ) : List ℕ := 3 :: gs.flatMap fun i => [gl (i, true), gl (i, false)]

/-- The words with the value one: the empty word, the products of a generator and its inverse, and the
relators. -/
def relW (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : List (List ℕ) :=
  [] :: ((gens p).flatMap (fun i => [[gl (i, true), gl (i, false)], [gl (i, false), gl (i, true)]]) ++
    p.1.map (List.map gl))

/-- The word `h` with a generator and its inverse in front, so the word is not empty. -/
def full (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    List (List (ℕ × Bool)) × List (ℕ × Bool) :=
  (p.1, (0, true) :: (0, false) :: p.2)

/-- The rule `p q → p h q`. -/
def testR (h : List (ℕ × Bool)) : List ℕ × List ℕ := ([4, 5], 4 :: (h.map gl ++ [5]))

/-- The string rewriting system of a list of relators and a word `h`: the rules `t a → t₂`, `t₂ → a t₃`,
`t₃ → a t` for the letters `a` of `gam`, the rule `t → ε`, the rules `s r → ε` for the words `r` of `relW`
and the rule `p q → p h q`. The letters are `t = 0`, `t₂ = 1`, `t₃ = 2`, `s = 3`, `p = 4`, `q = 5`. -/
def strSys (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : List (List ℕ × List ℕ) :=
  (gam (gens (full p))).flatMap (fun a => [([0, a], [1]), ([1], [a, 2]), ([2], [a, 0])]) ++
    ((([0], []) :: (relW (full p)).map fun r => (3 :: r, [])) ++ [testR (full p).2])

/-- The relators as weak rules in both directions. -/
def relSys (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : List (List ℕ × List ℕ) :=
  (relW (full p)).flatMap fun r => [(r, []), ([], r)]

theorem full_survives (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    Survives (full p) ↔ Survives p := by
  have h : ∀ {n : ℕ} (g : ℕ → Equiv.Perm (Fin n)), evalG g (full p).2 = evalG g p.2 := by
    intro n g
    show evalG g ((0, true) :: (0, false) :: p.2) = _
    rw [evalG_cons, evalG_cons]
    show g 0 * ((g 0)⁻¹ * evalG g p.2) = _
    rw [mul_inv_cancel_left]
  constructor
  · rintro ⟨n, g, h1, h2⟩
    exact ⟨n, g, h1, by rwa [h] at h2⟩
  · rintro ⟨n, g, h1, h2⟩
    exact ⟨n, g, h1, by rwa [h]⟩

theorem gl_mem {gs : List ℕ} {l : ℕ × Bool} (h : l.1 ∈ gs) : gl l ∈ gam gs := by
  refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨l.1, h, ?_⟩)
  obtain ⟨i, b⟩ := l
  cases b
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self

theorem map_gl_mem {gs : List ℕ} {w : List (ℕ × Bool)} (h : ∀ l ∈ w, l.1 ∈ gs) :
    ∀ a ∈ w.map gl, a ∈ gam gs := by
  intro a ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
  exact gl_mem (h l hl)

theorem gens_of_rel {p : List (List (ℕ × Bool)) × List (ℕ × Bool)} {r : List (ℕ × Bool)}
    (hr : r ∈ p.1) : ∀ l ∈ r, l.1 ∈ gens p := fun l hl =>
  List.mem_map.2 ⟨l, List.mem_append_left _ (List.mem_flatten.2 ⟨r, hr, hl⟩), rfl⟩

theorem gens_of_word {p : List (List (ℕ × Bool)) × List (ℕ × Bool)} : ∀ l ∈ p.2, l.1 ∈ gens p :=
  fun l hl => List.mem_map.2 ⟨l, List.mem_append_right _ hl, rfl⟩

/-- Every word of `relW` is the word of a product in the group with the value one. -/
theorem relW_spec {p : List (List (ℕ × Bool)) × List (ℕ × Bool)} {r : List ℕ} (hr : r ∈ relW p) :
    ∃ w : List (ℕ × Bool), r = w.map gl ∧ (∀ l ∈ w, l.1 ∈ gens p) ∧
      ∀ {G : Type} [Group G] (g : ℕ → G), (∀ s ∈ p.1, evalG g s = 1) → evalG g w = 1 := by
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil, fun g _ => rfl⟩
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    have hm : ∀ b : Bool, ∀ l ∈ [(i, b), (i, !b)], l.1 ∈ gens p := by
      intro b l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · exact hi
      · rw [List.mem_singleton.1 hl]
        exact hi
    rcases List.mem_cons.1 hr with rfl | hr
    · refine ⟨[(i, true), (i, false)], rfl, hm true, fun g _ => ?_⟩
      rw [evalG_cons, evalG_cons, evalG_nil]
      show g i * ((g i)⁻¹ * 1) = 1
      rw [mul_one, mul_inv_cancel]
    · rw [List.mem_singleton.1 hr]
      refine ⟨[(i, false), (i, true)], rfl, hm false, fun g _ => ?_⟩
      rw [evalG_cons, evalG_cons, evalG_nil]
      show (g i)⁻¹ * (g i * 1) = 1
      rw [mul_one, inv_mul_cancel]
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hr
    exact ⟨w, rfl, gens_of_rel hw, fun g h => h w hw⟩

/-! ## From an orientation to a finite quotient -/

section Forward

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] {D : ℕ}

/-- The test rule has no strict orientation if the matrix of `h` has a diagonal of ones. -/
theorem not_orients_test {I : Interpretation R strSig D} {J : Set (Fin D)} {δ : R} (hδ : 0 < δ)
    {h : List (ℕ × Bool)} (hone : ∀ i, 1 ≤ matW (lmat I) (h.map gl) i i) :
    ¬ I.Orients J δ (strT (testR h).1) (strT (testR h).2) := by
  intro ht
  obtain ⟨i, _, hi⟩ := (ht 0).2
  have hle : I.eval 0 (strT (testR h).1) i ≤ I.eval 0 (strT (testR h).2) i := by
    rw [eval_strT, eval_strT]
    simp only [Pi.zero_apply, Matrix.mulVec_zero, zero_add]
    show (lmat I 4 *ᵥ wvec I [5] + lvec I 4) i ≤ (lmat I 4 *ᵥ wvec I (h.map gl ++ [5]) + lvec I 4) i
    rw [Pi.add_apply, Pi.add_apply]
    refine add_le_add_right (mulVec_mono _ (fun k => ?_) i) _
    rw [wvec_append, Pi.add_apply]
    refine le_trans ?_ (le_add_of_nonneg_right (zero_le _))
    show _ ≤ ∑ j, matW (lmat I) (h.map gl) k j * wvec I [5] j
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun j => matW (lmat I) (h.map gl) k j * wvec I [5] j) (fun _ _ => zero_le _)
      (Finset.mem_univ k))
    have h1 := mul_le_mul_of_nonneg_right (hone k) (zero_le (wvec I [5] k))
    rwa [one_mul] at h1
  exact absurd (hi.trans hle) (not_le_of_gt (lt_add_of_pos_right _ hδ))

omit [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R] in
/-- A map `C` from words over the generators to matrices that is multiplicative, sends the relators to one
and sends the word `h` to a matrix with an entry different from the entry of the identity matrix shows that
`h` survives in a finite quotient. -/
theorem survives_of_multiplicative {K : Type*} [Field K] (φ : R →+* K) (hφ : Function.Injective φ)
    {q : List (List (ℕ × Bool)) × List (ℕ × Bool)} (C : List ℕ → Matrix (Fin D) (Fin D) R)
    (h0 : C [] = 1)
    (hmul : ∀ u v : List ℕ, (∀ a ∈ u, a ∈ gam (gens q)) → (∀ a ∈ v, a ∈ gam (gens q)) →
      C (u ++ v) = C u * C v)
    (hrel : ∀ r ∈ relW q, C r = 1) (hne : C (q.2.map gl) ≠ 1) : Survives q := by
  classical
  let ψ : Matrix (Fin D) (Fin D) R →+* Matrix (Fin D) (Fin D) K := φ.mapMatrix
  have hψ : Function.Injective ψ := fun A B hAB => by
    ext a b
    exact hφ (congrFun (congrFun hAB a) b)
  have hinv : ∀ i ∈ gens q, C [gl (i, true)] * C [gl (i, false)] = 1 ∧
      C [gl (i, false)] * C [gl (i, true)] = 1 := by
    intro i hi
    have hm : ∀ b : Bool, ∀ a ∈ [gl (i, b)], a ∈ gam (gens q) := fun b a ha => by
      rw [List.mem_singleton.1 ha]
      exact gl_mem (l := (i, b)) hi
    have hr : ∀ r ∈ [[gl (i, true), gl (i, false)], [gl (i, false), gl (i, true)]], r ∈ relW q :=
      fun r hr => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, hr⟩))
    refine ⟨?_, ?_⟩
    · rw [← hmul _ _ (hm true) (hm false)]
      exact hrel _ (hr _ List.mem_cons_self)
    · rw [← hmul _ _ (hm false) (hm true)]
      exact hrel _ (hr _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let gU : ℕ → (Matrix (Fin D) (Fin D) K)ˣ := fun i =>
    if hi : i ∈ gens q then
      ⟨ψ (C [gl (i, true)]), ψ (C [gl (i, false)]), by rw [← map_mul, (hinv i hi).1, map_one],
        by rw [← map_mul, (hinv i hi).2, map_one]⟩
    else 1
  have hev : ∀ w : List (ℕ × Bool), (∀ l ∈ w, l.1 ∈ gens q) →
      ((evalG gU w : (Matrix (Fin D) (Fin D) K)ˣ) : Matrix (Fin D) (Fin D) K) =
        ψ (C (w.map gl)) := by
    intro w
    induction w with
    | nil =>
      intro _
      rw [evalG_nil, Units.val_one, List.map_nil, h0, map_one]
    | cons l w ih =>
      intro hw
      have hl := hw l List.mem_cons_self
      have hw' : ∀ x ∈ w, x.1 ∈ gens q := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      have e : (l :: w).map gl = [gl l] ++ w.map gl := rfl
      rw [evalG_cons, Units.val_mul, ih hw', e, hmul _ _ (fun a ha => by
        rw [List.mem_singleton.1 ha]
        exact gl_mem hl) (map_gl_mem hw'), map_mul]
      congr 1
      obtain ⟨i, b⟩ := l
      have hi : i ∈ gens q := hl
      cases b
      · show ((gU i)⁻¹ : (Matrix (Fin D) (Fin D) K)ˣ).val = _
        simp only [gU, dif_pos hi]
        rfl
      · show (gU i).val = _
        simp only [gU, dif_pos hi]
  refine survives_of_matrices (g := gU) (gens q).toFinset
    (fun i hi => dif_neg fun h => hi (List.mem_toFinset.2 h)) (rs := q.1) (h := q.2)
    (fun r hr => Units.ext ?_) fun h1 => hne (hψ ?_)
  · rw [hev r (gens_of_rel hr), Units.val_one, hrel, map_one]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩))
  · rw [← hev _ gens_of_word, h1, Units.val_one, map_one]

/-- An interpretation of any dimension over `R` that orients all rules of the string system weakly
and the test rule strictly shows that `h` survives in a finite quotient. -/
theorem survives_of_weak [Archimedean R] {K : Type*} [Field K] (φ : R →+* K)
    (hφ : Function.Injective φ) {J : Set (Fin D)} {δ : R} (hδ : 0 < δ)
    {p : List (List (ℕ × Bool)) × List (ℕ × Bool)} {I : Interpretation R strSig D}
    (h : ∀ ρ ∈ strSys p, I.Weak (strT ρ.1) (strT ρ.2))
    (ht : I.Orients J δ (strT (testR (full p).2).1) (strT (testR (full p).2).2)) : Survives p := by
  rw [← full_survives]
  have mem1 : ∀ a ∈ gam (gens (full p)), ∀ ρ ∈ [([0, a], [1]), ([1], [a, 2]), ([2], [a, 0])],
      ρ ∈ strSys p := fun a ha ρ hρ =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨a, ha, hρ⟩)
  have mem2 : (([0], []) : List ℕ × List ℕ) ∈ strSys p :=
    List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
  have mem3 : ∀ r ∈ relW (full p), ((3 :: r, []) : List ℕ × List ℕ) ∈ strSys p := fun r hr =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨r, hr, rfl⟩)))
  generalize full p = q at *
  have hT : ∀ a ∈ gam (gens q), ∀ b ∈ gam (gens q), ∀ c ∈ gam (gens q),
      EntryLe (lmat I b * lmat I c * lmat I 0) (lmat I 0 * lmat I a) := by
    intro a ha b hb c hc
    have h1 := matW_le_of_weak (h _ (mem1 a ha _ List.mem_cons_self))
    have h2 := matW_le_of_weak (h _ (mem1 b hb _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h3 := matW_le_of_weak (h _ (mem1 c hc _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
    simp only [matW_cons, matW_nil, mul_one] at h1 h2 h3
    rw [mul_assoc]
    exact (((EntryLe.refl (lmat I b)).mul h3).trans h2).trans h1
  have hT1 : EntryLe 1 (lmat I 0) := by
    have h1 := matW_le_of_weak (h _ mem2)
    rwa [matW_nil, matW_single] at h1
  have hdiag : ∀ w : List ℕ, (∀ a ∈ w, a ∈ gam (gens q)) → ∀ i, matW (lmat I) w i i ≤ 1 :=
    fun w hw i => diag_le_one (lmat I) (lmat I 0) (gam (gens q)) hT hT1 hw i
  have hs : ∀ a ∈ [3], a ∈ gam (gens q) := fun a ha => by
    rw [List.mem_singleton.1 ha]
    exact List.mem_cons_self
  have hcut : ∀ i, ∀ r ∈ relW q, cut (Comp (lmat I) (gam (gens q)) i) (matW (lmat I) r) = 1 := by
    intro i
    have h1 : ∀ r ∈ relW q,
        cut (Comp (lmat I) (gam (gens q)) i) (matW (lmat I) ([3] ++ r)) = 1 ∧
          ∀ a ∈ r, a ∈ gam (gens q) := by
      intro r hr
      obtain ⟨w, rfl, hw, _⟩ := relW_spec hr
      have hm := map_gl_mem hw
      refine ⟨cut_eq_one (lmat I) (gam (gens q)) hdiag i
        (fun a ha => (List.mem_append.1 ha).elim (hs a) (hm a)) ?_, hm⟩
      have h2 := matW_le_of_weak (h _ (mem3 _ hr))
      rwa [matW_nil] at h2
    have h3 : cut (Comp (lmat I) (gam (gens q)) i) (matW (lmat I) [3]) = 1 :=
      (h1 [] List.mem_cons_self).1
    intro r hr
    have h4 := (h1 r hr).1
    rwa [cut_append (lmat I) (gam (gens q)) i hs (h1 r hr).2, h3, one_mul] at h4
  by_contra hns
  refine not_orients_test hδ (fun i => ?_) ht
  have hQ : Comp (lmat I) (gam (gens q)) i i := ⟨Reach.refl i, Reach.refl i⟩
  have h5 : cut (Comp (lmat I) (gam (gens q)) i) (matW (lmat I) (q.2.map gl)) = 1 := by
    by_contra hne
    exact hns (survives_of_multiplicative φ hφ
      (fun w => cut (Comp (lmat I) (gam (gens q)) i) (matW (lmat I) w)) (cut_one _)
      (fun u v hu hv => cut_append (lmat I) (gam (gens q)) i hu hv) (hcut i) hne)
  have h6 := congrFun (congrFun h5 i) i
  simp only [cut, Matrix.of_apply] at h6
  rw [if_pos ⟨hQ, hQ⟩, Matrix.one_apply_eq] at h6
  exact h6.ge

/-- One direction. -/
theorem survives_of_relative [Archimedean R] {K : Type*} [Field K] (φ : R →+* K)
    (hφ : Function.Injective φ) {J : Set (Fin D)} {δ : R} (hδ : 0 < δ)
    {p : List (List (ℕ × Bool)) × List (ℕ × Bool)} {I : Interpretation R strSig D}
    (h : ∀ ρ ∈ relSys p, I.Weak (strT ρ.1) (strT ρ.2))
    (ht : I.Orients J δ (strT (testR (full p).2).1) (strT (testR (full p).2).2)) : Survives p := by
  rw [← full_survives]
  have mem : ∀ r ∈ relW (full p), ∀ ρ ∈ [((r, []) : List ℕ × List ℕ), ([], r)], ρ ∈ relSys p :=
    fun r hr ρ hρ => List.mem_flatMap.2 ⟨r, hr, hρ⟩
  by_contra hns
  refine not_orients_test hδ (fun i => ?_) ht
  have h5 : matW (lmat I) ((full p).2.map gl) = 1 := by
    by_contra hne
    refine hns (survives_of_multiplicative φ hφ (matW (lmat I)) rfl
      (fun u v _ _ => matW_append _ u v) (fun r hr => ?_) hne)
    have h1 := matW_le_of_weak (h _ (mem r hr _ List.mem_cons_self))
    have h2 := matW_le_of_weak (h _ (mem r hr _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    ext a b
    exact le_antisymm (h2 a b) (h1 a b)
  rw [h5, Matrix.one_apply_eq]

end Forward

/-! ## From a finite quotient to an orientation -/

section Backward

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The matrix of a generator: the identity on the first coordinate and a permutation on the others. -/
def matX (σ : Equiv.Perm (Fin n)) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cons (Fin.cons 1 fun _ => 0 : Fin (n + 1) → R)
    (fun i => (Fin.cons 0 fun j => if σ j = i then 1 else 0 : Fin (n + 1) → R)) :
      Fin (n + 1) → Fin (n + 1) → R)

/-- The matrix of `t`: the factor five on the first coordinate, all entries one on the others. -/
def matT : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cons (Fin.cons 5 fun _ => 0 : Fin (n + 1) → R)
    (fun _ => (Fin.cons 0 fun _ => 1 : Fin (n + 1) → R)) : Fin (n + 1) → Fin (n + 1) → R)

/-- The matrix of `p`: the first row reads the first coordinate and the point `x`. -/
def matP (x : Fin n) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cons (Fin.cons 1 fun j => if j = x then 1 else 0 : Fin (n + 1) → R)
    (fun _ => fun _ => 0) : Fin (n + 1) → Fin (n + 1) → R)

/-- The matrix of `q`: the first coordinate alone. -/
def matQ : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cons (Fin.cons 1 fun _ => 0 : Fin (n + 1) → R) (fun _ => fun _ => 0) :
    Fin (n + 1) → Fin (n + 1) → R)

theorem matX_zero (σ : Equiv.Perm (Fin n)) (v : Fin (n + 1) → R) : (matX σ *ᵥ v) 0 = v 0 := by
  show ∑ j, matX σ 0 j * v j = v 0
  rw [Fin.sum_univ_succ]
  simp only [matX, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero]

theorem matX_succ (σ : Equiv.Perm (Fin n)) (v : Fin (n + 1) → R) (i : Fin n) :
    (matX σ *ᵥ v) i.succ = v (σ⁻¹ i).succ := by
  show ∑ j, matX σ i.succ j * v j = _
  rw [Fin.sum_univ_succ]
  simp only [matX, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · rw [if_pos (show σ (σ⁻¹ i) = i from σ.apply_symm_apply i), one_mul]
  · intro j _ hj
    rw [if_neg (fun h => hj (by rw [← h, Equiv.Perm.inv_apply_self])), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem matT_zero (v : Fin (n + 1) → R) : (matT *ᵥ v) 0 = 5 * v 0 := by
  show ∑ j, matT 0 j * v j = _
  rw [Fin.sum_univ_succ]
  simp only [matT, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul,
    Finset.sum_const_zero, add_zero]

theorem matT_succ (v : Fin (n + 1) → R) (i : Fin n) : (matT *ᵥ v) i.succ = ∑ j : Fin n, v j.succ := by
  show ∑ j, matT i.succ j * v j = _
  rw [Fin.sum_univ_succ]
  simp only [matT, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, one_mul]

theorem matP_zero (x : Fin n) (v : Fin (n + 1) → R) : (matP x *ᵥ v) 0 = v 0 + v x.succ := by
  show ∑ j, matP x 0 j * v j = _
  rw [Fin.sum_univ_succ]
  simp only [matP, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, one_mul]
  congr 1
  rw [Finset.sum_eq_single x]
  · rw [if_pos rfl, one_mul]
  · intro j _ hj
    rw [if_neg hj, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem matP_succ (x : Fin n) (v : Fin (n + 1) → R) (i : Fin n) : (matP x *ᵥ v) i.succ = 0 := by
  show ∑ j, matP x i.succ j * v j = _
  simp only [matP, Matrix.of_apply, Fin.cons_succ, zero_mul, Finset.sum_const_zero]

theorem matQ_zero (v : Fin (n + 1) → R) : (matQ *ᵥ v) 0 = v 0 := by
  show ∑ j, matQ 0 j * v j = _
  rw [Fin.sum_univ_succ]
  simp only [matQ, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero]

theorem matQ_succ (v : Fin (n + 1) → R) (i : Fin n) : (matQ *ᵥ v) i.succ = 0 := by
  show ∑ j, matQ i.succ j * v j = _
  simp only [matQ, Matrix.of_apply, Fin.cons_succ, zero_mul, Finset.sum_const_zero]

/-- The permutation of a letter of a generator. -/
def lperm (g : ℕ → Equiv.Perm (Fin n)) (a : ℕ) : Equiv.Perm (Fin n) :=
  if a % 2 = 0 then g ((a - 6) / 2) else (g ((a - 6) / 2))⁻¹

theorem lperm_gl (g : ℕ → Equiv.Perm (Fin n)) (l : ℕ × Bool) :
    lperm g (gl l) = if l.2 then g l.1 else (g l.1)⁻¹ := by
  obtain ⟨i, b⟩ := l
  cases b
  · show lperm g (2 * i + 7) = (g i)⁻¹
    unfold lperm
    rw [if_neg (by omega), show (2 * i + 7 - 6) / 2 = i by omega]
  · show lperm g (2 * i + 6) = g i
    unfold lperm
    rw [if_pos (by omega), show (2 * i + 6 - 6) / 2 = i by omega]

/-- The matrices of the letters. -/
def strM (g : ℕ → Equiv.Perm (Fin n)) (x : Fin n) (a : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  if a < 3 then matT else if a = 3 then 1 else if a = 4 then matP x else if a = 5 then matQ else
    matX (lperm g a)

/-- The vectors of the letters, with the weight `ω` for the generators and the entry `m` for `q`. -/
def strC (x : Fin n) (ω m : R) (a : ℕ) : Fin (n + 1) → R :=
  if a = 0 then Pi.single 0 1 else if a = 1 then Pi.single 0 5 else if a = 2 then Pi.single 0 3 else
    if a = 3 then Pi.single 0 1 else if a = 4 then 0 else if a = 5 then Pi.single x.succ m else
      Pi.single 0 ω

/-- The interpretation of a finite group with the point `x`. -/
def strI (g : ℕ → Equiv.Perm (Fin n)) (x : Fin n) (ω m : R) : Interpretation R strSig (n + 1) where
  mat a _ := strM g x a
  const a := strC x ω m a

variable (g : ℕ → Equiv.Perm (Fin n)) (x : Fin n) (ω m : R) (α : Unit → Fin (n + 1) → R)

theorem strI_cons (a : ℕ) (w : List ℕ) (i : Fin (n + 1)) :
    (strI g x ω m).eval α (strT (a :: w)) i =
      (strM g x a *ᵥ (strI g x ω m).eval α (strT w)) i + strC x ω m a i := by
  rw [eval_strT_cons]
  rfl

theorem gl_ge (l : ℕ × Bool) : 6 ≤ gl l := by
  unfold gl
  split_ifs <;> omega

theorem strM_gl (l : ℕ × Bool) :
    (strM g x (gl l) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) =
      matX (if l.2 then g l.1 else (g l.1)⁻¹) := by
  have h := gl_ge l
  unfold strM
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), lperm_gl]

theorem strC_gl (l : ℕ × Bool) : strC x ω m (gl l) = Pi.single 0 ω := by
  have h := gl_ge l
  unfold strC
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

/-- Words over the generators. Such a word adds its weight to the first coordinate and permutes
the other coordinates by its value in the group. -/
theorem eval_gen (u : List (ℕ × Bool)) (w : List ℕ) :
    (strI g x ω m).eval α (strT (u.map gl ++ w)) 0 =
        (strI g x ω m).eval α (strT w) 0 + (u.length : R) * ω ∧
      ∀ i : Fin n, (strI g x ω m).eval α (strT (u.map gl ++ w)) i.succ =
        (strI g x ω m).eval α (strT w) ((evalG g u)⁻¹ i).succ := by
  induction u with
  | nil =>
    refine ⟨?_, fun i => ?_⟩
    · rw [List.length_nil, Nat.cast_zero, zero_mul, add_zero]
      rfl
    · rw [evalG_nil, inv_one]
      rfl
  | cons l u ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e : (l :: u).map gl ++ w = gl l :: (u.map gl ++ w) := rfl
    refine ⟨?_, fun i => ?_⟩
    · rw [e, strI_cons, strM_gl, strC_gl, matX_zero, ih1, Pi.single_eq_same, List.length_cons,
        Nat.cast_succ, add_mul, one_mul, add_assoc]
    · rw [e, strI_cons, strM_gl, strC_gl, matX_succ, ih2, Pi.single_eq_of_ne (Fin.succ_ne_zero i),
        add_zero, evalG_cons, _root_.mul_inv_rev, Equiv.Perm.mul_apply]

theorem eval_nil (i : Fin (n + 1)) : (strI g x ω m).eval α (strT []) i = α () i := rfl

/-- The letters `t`, `t₂` and `t₃`. -/
theorem eval_t {a : ℕ} (ha : a < 3) (w : List ℕ) :
    (strI g x ω m).eval α (strT (a :: w)) 0 =
        5 * (strI g x ω m).eval α (strT w) 0 + strC x ω m a 0 ∧
      ∀ i : Fin n, (strI g x ω m).eval α (strT (a :: w)) i.succ =
        ∑ j : Fin n, (strI g x ω m).eval α (strT w) j.succ := by
  have hM : (strM g x a : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = matT := if_pos ha
  have hC : ∀ i : Fin n, strC x ω m a i.succ = 0 := by
    intro i
    have h3 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases h3 with rfl | rfl | rfl
    · exact Pi.single_eq_of_ne (M := fun _ => R) (Fin.succ_ne_zero i) 1
    · exact Pi.single_eq_of_ne (M := fun _ => R) (Fin.succ_ne_zero i) 5
    · exact Pi.single_eq_of_ne (M := fun _ => R) (Fin.succ_ne_zero i) 3
  refine ⟨?_, fun i => ?_⟩
  · rw [strI_cons, hM, matT_zero]
  · rw [strI_cons, hM, matT_succ, hC, add_zero]

/-- The letter `s`. -/
theorem eval_s (w : List ℕ) :
    (strI g x ω m).eval α (strT (3 :: w)) 0 = (strI g x ω m).eval α (strT w) 0 + 1 ∧
      ∀ i : Fin n, (strI g x ω m).eval α (strT (3 :: w)) i.succ =
        (strI g x ω m).eval α (strT w) i.succ := by
  have hM : (strM g x 3 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = 1 := rfl
  have hC : strC x ω m 3 = Pi.single 0 1 := rfl
  refine ⟨?_, fun i => ?_⟩
  · rw [strI_cons, hM, hC, Matrix.one_mulVec, Pi.single_eq_same]
  · rw [strI_cons, hM, hC, Matrix.one_mulVec, Pi.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]

/-- The letters of `gam` with the weight one. -/
theorem eval_gam {gs : List ℕ} {a : ℕ} (ha : a ∈ gam gs) (w : List ℕ) :
    (strI g x 1 m).eval α (strT (a :: w)) 0 = (strI g x 1 m).eval α (strT w) 0 + 1 ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (strI g x 1 m).eval α (strT (a :: w)) i.succ =
        (strI g x 1 m).eval α (strT w) (σ i).succ := by
  have hg : ∀ l : ℕ × Bool, (strI g x 1 m).eval α (strT (gl l :: w)) 0 =
        (strI g x 1 m).eval α (strT w) 0 + 1 ∧
      ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, (strI g x 1 m).eval α (strT (gl l :: w)) i.succ =
        (strI g x 1 m).eval α (strT w) (σ i).succ := by
    intro l
    obtain ⟨h1, h2⟩ := eval_gen g x 1 m α [l] w
    refine ⟨?_, (evalG g [l])⁻¹, h2⟩
    rw [List.length_singleton, Nat.cast_one, one_mul] at h1
    exact h1
  rcases List.mem_cons.1 ha with rfl | ha
  · obtain ⟨h1, h2⟩ := eval_s g x 1 m α w
    exact ⟨h1, 1, h2⟩
  · obtain ⟨i, _, ha⟩ := List.mem_flatMap.1 ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hg _
    · rw [List.mem_singleton.1 ha]
      exact hg _

/-- The letter `q`. -/
theorem eval_q (w : List ℕ) :
    (strI g x ω m).eval α (strT (5 :: w)) 0 = (strI g x ω m).eval α (strT w) 0 ∧
      ∀ i : Fin n, (strI g x ω m).eval α (strT (5 :: w)) i.succ = if i = x then m else 0 := by
  have hM : (strM g x 5 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = matQ := rfl
  have hC : strC x ω m 5 = Pi.single x.succ m := rfl
  refine ⟨?_, fun i => ?_⟩
  · rw [strI_cons, hM, hC, matQ_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero x).symm, add_zero]
  · rw [strI_cons, hM, hC, matQ_succ, zero_add]
    split_ifs with h
    · rw [h, Pi.single_eq_same]
    · exact Pi.single_eq_of_ne (fun h' => h (Fin.succ_injective _ h')) _

/-- The letter `p`. -/
theorem eval_p (w : List ℕ) :
    (strI g x ω m).eval α (strT (4 :: w)) 0 =
        (strI g x ω m).eval α (strT w) 0 + (strI g x ω m).eval α (strT w) x.succ ∧
      ∀ i : Fin n, (strI g x ω m).eval α (strT (4 :: w)) i.succ = 0 := by
  have hM : (strM g x 4 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) = matP x := rfl
  have hC : strC x ω m 4 = 0 := rfl
  refine ⟨?_, fun i => ?_⟩
  · rw [strI_cons, hM, hC, matP_zero, Pi.zero_apply, add_zero]
  · rw [strI_cons, hM, hC, matP_succ, Pi.zero_apply, add_zero]

variable [LinearOrder R] [IsStrictOrderedRing R] [CanonicallyOrderedAdd R]

theorem strI_monotone : (strI g x ω m).IsMonotone {0} := by
  intro a _ i hi
  rw [Set.mem_singleton_iff.1 hi]
  refine ⟨0, rfl, ?_⟩
  show 1 ≤ strM g x a 0 0
  have h5 : (1 : R) ≤ 5 := by
    have h : ((1 : ℕ) : R) ≤ ((5 : ℕ) : R) := Nat.cast_le.2 (by omega)
    rwa [Nat.cast_one, Nat.cast_ofNat] at h
  unfold strM
  split_ifs
  · exact h5
  · rw [Matrix.one_apply_eq]
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl

/-- The test rule. -/
theorem orients_test {h : List (ℕ × Bool)} (hx : evalG g h x ≠ x)
    (hm : (h.length : R) * ω + 1 ≤ m) :
    (strI g x ω m).Orients {0} 1 (strT (testR h).1) (strT (testR h).2) := by
  intro α
  obtain ⟨a1, a2⟩ := eval_p g x ω m α [5]
  obtain ⟨b1, b2⟩ := eval_q g x ω m α []
  obtain ⟨c1, c2⟩ := eval_p g x ω m α (h.map gl ++ [5])
  obtain ⟨d1, d2⟩ := eval_gen g x ω m α h [5]
  have hx' : (evalG g h)⁻¹ x ≠ x := fun h' => hx (by
    conv_lhs => rw [← h']
    exact Equiv.Perm.apply_inv_self _ _)
  have e0 : (strI g x ω m).eval α (strT (testR h).1) 0 = α () 0 + m := by
    show (strI g x ω m).eval α (strT (4 :: [5])) 0 = _
    rw [a1, b1, b2, if_pos rfl, eval_nil]
  have e1 : (strI g x ω m).eval α (strT (testR h).2) 0 = α () 0 + (h.length : R) * ω := by
    show (strI g x ω m).eval α (strT (4 :: (h.map gl ++ [5]))) 0 = _
    rw [c1, d1, d2, b1, b2, if_neg hx', eval_nil, add_zero]
  have hs : (strI g x ω m).eval α (strT (testR h).2) 0 + 1 ≤
      (strI g x ω m).eval α (strT (testR h).1) 0 := by
    rw [e0, e1, add_assoc]
    exact add_le_add_left hm _
  refine ⟨fun i => ?_, 0, rfl, hs⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · exact (le_add_of_nonneg_right zero_le_one).trans hs
  · exact ((c2 i).trans (a2 i).symm).le

theorem above_zero {u v : Fin (n + 1) → R} (h0 : v 0 + 1 ≤ u 0)
    (h1 : ∀ i : Fin n, v i.succ ≤ u i.succ) : Above {0} 1 u v :=
  ⟨fun i => Fin.cases (motive := fun i => v i ≤ u i)
    ((le_add_of_nonneg_right zero_le_one).trans h0) h1 i, 0, rfl, h0⟩

/-- If `h` survives in a finite quotient, a monotone interpretation of some dimension orients every
rule of the string system. -/
theorem orients_strings_of_survives {p : List (List (ℕ × Bool)) × List (ℕ × Bool)} (hp : Survives p) :
    ∃ (D : ℕ) (I : Interpretation R strSig (D + 1)), I.IsMonotone {0} ∧
      ∀ ρ ∈ strSys p, I.Orients {0} 1 (strT ρ.1) (strT ρ.2) := by
  rw [← full_survives] at hp
  unfold strSys
  generalize full p = q at *
  obtain ⟨n, g, hr, hh⟩ := hp
  obtain ⟨x, hx⟩ : ∃ x, evalG g q.2 x ≠ x := by
    by_contra hcon
    push_neg at hcon
    exact hh (Equiv.ext hcon)
  refine ⟨n, strI g x 1 ((q.2.length : R) * 1 + 1), strI_monotone g x _ _, ?_⟩
  have htest := orients_test (R := R) g x 1 ((q.2.length : R) * 1 + 1) hx le_rfl
  generalize (q.2.length : R) * 1 + 1 = m at htest ⊢
  have hC0 : strC x (1 : R) m 0 0 = 1 :=
    (congrFun (show strC x (1 : R) m 0 = Pi.single 0 1 from rfl) 0).trans (Pi.single_eq_same _ _)
  have hC1 : strC x (1 : R) m 1 0 = 5 :=
    (congrFun (show strC x (1 : R) m 1 = Pi.single 0 5 from rfl) 0).trans (Pi.single_eq_same _ _)
  have hC2 : strC x (1 : R) m 2 0 = 3 :=
    (congrFun (show strC x (1 : R) m 2 = Pi.single 0 3 from rfl) 0).trans (Pi.single_eq_same _ _)
  have h5 : (1 : R) ≤ 5 := by
    have h : ((1 : ℕ) : R) ≤ ((5 : ℕ) : R) := Nat.cast_le.2 (by omega)
    rwa [Nat.cast_one, Nat.cast_ofNat] at h
  intro ρ hρ
  rcases List.mem_append.1 hρ with hρ | hρ
  · obtain ⟨a, ha, hρ⟩ := List.mem_flatMap.1 hρ
    rcases List.mem_cons.1 hρ with rfl | hρ
    · intro α
      obtain ⟨a1, a2⟩ := eval_t g x 1 m α (a := 0) (by omega) [a]
      obtain ⟨b1, σ, b2⟩ := eval_gam g x m α ha []
      obtain ⟨c1, c2⟩ := eval_t g x 1 m α (a := 1) (by omega) []
      refine above_zero ?_ fun i => ?_
      · rw [c1, a1, b1, hC0, hC1]
        exact le_of_eq (by ring)
      · rw [c2, a2, Finset.sum_congr rfl fun j _ => b2 j]
        exact (Equiv.sum_comp σ fun j => (strI g x 1 m).eval α (strT []) j.succ).ge
    rcases List.mem_cons.1 hρ with rfl | hρ
    · intro α
      obtain ⟨a1, a2⟩ := eval_t g x 1 m α (a := 1) (by omega) []
      obtain ⟨b1, σ, b2⟩ := eval_gam g x m α ha [2]
      obtain ⟨c1, c2⟩ := eval_t g x 1 m α (a := 2) (by omega) []
      refine above_zero ?_ fun i => ?_
      · rw [b1, c1, a1, hC1, hC2]
        exact le_of_eq (by ring)
      · rw [b2, c2, a2]
    · rw [List.mem_singleton.1 hρ]
      intro α
      obtain ⟨a1, a2⟩ := eval_t g x 1 m α (a := 2) (by omega) []
      obtain ⟨b1, σ, b2⟩ := eval_gam g x m α ha [0]
      obtain ⟨c1, c2⟩ := eval_t g x 1 m α (a := 0) (by omega) []
      refine above_zero ?_ fun i => ?_
      · rw [b1, c1, a1, hC0, hC2]
        exact le_of_eq (by ring)
      · rw [b2, c2, a2]
  rcases List.mem_append.1 hρ with hρ | hρ
  · rcases List.mem_cons.1 hρ with rfl | hρ
    · intro α
      obtain ⟨a1, a2⟩ := eval_t g x 1 m α (a := 0) (by omega) []
      refine above_zero ?_ fun i => ?_
      · rw [a1, hC0]
        exact add_le_add_right (le_mul_of_one_le_left (zero_le _) h5) _
      · rw [a2]
        exact Finset.single_le_sum (f := fun j : Fin n => (strI g x 1 m).eval α (strT []) j.succ)
          (fun _ _ => zero_le _) (Finset.mem_univ i)
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hρ
      obtain ⟨w, rfl, _, hw⟩ := relW_spec hr'
      intro α
      obtain ⟨a1, a2⟩ := eval_s g x 1 m α (w.map gl)
      obtain ⟨b1, b2⟩ := eval_gen g x 1 m α w []
      rw [List.append_nil] at b1 b2
      refine above_zero ?_ fun i => ?_
      · rw [a1, b1]
        exact add_le_add_right (le_add_of_nonneg_right (zero_le _)) _
      · rw [a2, b2, hw g hr, inv_one]
        exact le_rfl
  · rw [List.mem_singleton.1 hρ]
    exact htest

/-- The other direction. With the weight zero for the generators the two sides of every relator
have the same value. -/
theorem relative_of_survives {p : List (List (ℕ × Bool)) × List (ℕ × Bool)} (hp : Survives p) :
    ∃ (D : ℕ) (I : Interpretation R strSig (D + 1)), I.IsMonotone {0} ∧
      (∀ ρ ∈ relSys p, I.Weak (strT ρ.1) (strT ρ.2)) ∧
        I.Orients {0} 1 (strT (testR (full p).2).1) (strT (testR (full p).2).2) := by
  rw [← full_survives] at hp
  unfold relSys
  generalize full p = q at *
  obtain ⟨n, g, hr, hh⟩ := hp
  obtain ⟨x, hx⟩ : ∃ x, evalG g q.2 x ≠ x := by
    by_contra hcon
    push_neg at hcon
    exact hh (Equiv.ext hcon)
  refine ⟨n, strI g x 0 1, strI_monotone g x _ _, fun ρ hρ => ?_,
    orients_test g x 0 1 hx (by rw [mul_zero, zero_add])⟩
  obtain ⟨r, hr', hρ⟩ := List.mem_flatMap.1 hρ
  obtain ⟨w, rfl, _, hw⟩ := relW_spec hr'
  have heq : ∀ α i, (strI g x (0 : R) 1).eval α (strT (w.map gl)) i =
      (strI g x (0 : R) 1).eval α (strT []) i := by
    intro α i
    obtain ⟨b1, b2⟩ := eval_gen g x (0 : R) 1 α w []
    rw [List.append_nil] at b1 b2
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [b1, mul_zero, add_zero]
    · rw [b2, hw g hr, inv_one]
      rfl
  rcases List.mem_cons.1 hρ with rfl | hρ
  · exact fun α i => (heq α i).ge
  · rw [List.mem_singleton.1 hρ]
    exact fun α i => (heq α i).le

end Backward

/-! ## The equivalences -/

section Equivalence

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [Archimedean R] {K : Type*} [Field K]

theorem test_mem (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) : testR (full p).2 ∈ strSys p :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _))

/-- For every coefficient semiring `R`, a matrix interpretation over `R` of some dimension
orients every rule of the string system if and only if `h` survives in a finite quotient, and then a
monotone interpretation with the first coordinate as strict coordinate and the step one orients it. -/
theorem strings_iff (φ : R →+* K) (hφ : Function.Injective φ)
    (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    ((∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ ∃ I : Interpretation R strSig D,
      ∀ ρ ∈ strSys p, I.Orients J δ (strT ρ.1) (strT ρ.2)) ↔ Survives p) ∧
    ((∃ (D : ℕ) (I : Interpretation R strSig (D + 1)), I.IsMonotone {0} ∧
      ∀ ρ ∈ strSys p, I.Orients {0} 1 (strT ρ.1) (strT ρ.2)) ↔ Survives p) := by
  refine ⟨⟨?_, fun hp => ?_⟩, ⟨?_, fun hp => orients_strings_of_survives hp⟩⟩
  · rintro ⟨D, J, δ, hδ, I, h⟩
    exact survives_of_weak φ hφ hδ (fun ρ hρ => (h ρ hρ).weak) (h _ (test_mem p))
  · obtain ⟨D, I, _, h⟩ := orients_strings_of_survives (R := R) hp
    exact ⟨D + 1, {0}, 1, one_pos, I, h⟩
  · rintro ⟨D, I, _, h⟩
    exact survives_of_weak φ hφ one_pos (fun ρ hρ => (h ρ hρ).weak) (h _ (test_mem p))

/-- The relative form: the relators as weak rules in both directions, and the one rule
`p q → p h q` as strict rule. -/
theorem relative_iff (φ : R →+* K) (hφ : Function.Injective φ)
    (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    ((∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ ∃ I : Interpretation R strSig D,
      (∀ ρ ∈ relSys p, I.Weak (strT ρ.1) (strT ρ.2)) ∧
        I.Orients J δ (strT (testR (full p).2).1) (strT (testR (full p).2).2)) ↔ Survives p) ∧
    ((∃ (D : ℕ) (I : Interpretation R strSig (D + 1)), I.IsMonotone {0} ∧
      (∀ ρ ∈ relSys p, I.Weak (strT ρ.1) (strT ρ.2)) ∧
        I.Orients {0} 1 (strT (testR (full p).2).1) (strT (testR (full p).2).2)) ↔ Survives p) := by
  refine ⟨⟨?_, fun hp => ?_⟩, ⟨?_, fun hp => relative_of_survives hp⟩⟩
  · rintro ⟨D, J, δ, hδ, I, h, ht⟩
    exact survives_of_relative φ hφ hδ h ht
  · obtain ⟨D, I, _, h, ht⟩ := relative_of_survives (R := R) hp
    exact ⟨D + 1, {0}, 1, one_pos, I, h, ht⟩
  · rintro ⟨D, I, _, h, ht⟩
    exact survives_of_relative φ hφ one_pos h ht

end Equivalence

end ObservationBoundary.Meta.MatrixTermination
