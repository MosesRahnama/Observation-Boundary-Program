/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Commercial use requires a paid license;
academic use is free.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatchBounds.LetterLevels

set_option autoImplicit false

namespace ObservationBoundary.Meta.MatchBounds
open Relation

/-!
# Match bounds over two letters

The code word of the letter `k` of an alphabet with `n` letters begins with `false false`, ends with
`true`, and has the factor `false false` at its beginning alone. So two occurrences of code words in a
word over `Bool` are equal or disjoint. Hence the coded rules of a length-preserving system have the same
match bounds as the system, and match-boundedness is undecidable for length-preserving systems over two
letters.
-/

/-- The code word of the letter `k < n` over the letters `false` and `true`. -/
def codeWord (n k : ℕ) : List Bool :=
  [false, false] ++ List.replicate (k + 1) true ++ [false] ++ List.replicate (n - k) true

/-- The code of a word. -/
def codeOf (n : ℕ) (w : List (Fin n)) : List Bool := w.flatMap fun k => codeWord n k

/-- The coded rules of a system. -/
inductive CodeRule {n : ℕ} (R : List (Fin n) → List (Fin n) → Prop) : List Bool → List Bool → Prop
  | mk {l r : List (Fin n)} (h : R l r) : CodeRule R (codeOf n l) (codeOf n r)

/-! ### Code words -/

/-- The code of a word is the sequence of the code words of its letters. In `codeOf` the word as a whole
is read as a word of natural numbers. -/
theorem codeOf_eq_flatMap (n : ℕ) (w : List (Fin n)) :
    codeOf n w = w.flatMap fun k => codeWord n k.val := by
  induction w with
  | nil => rfl
  | cons k w ih => exact congrArg (codeWord n k.val ++ ·) ih

theorem length_codeWord {n k : ℕ} (h : k < n) : (codeWord n k).length = n + 4 := by
  simp [codeWord]
  omega

theorem codeWord_ne_nil (n k : ℕ) : codeWord n k ≠ [] := by
  simp [codeWord]

/-- A code word has the letter `false` at its first, its second and its `k + 4`-th place alone. -/
theorem of_codeWord_eq_false {n k i : ℕ} (h : (codeWord n k)[i]? = some false) :
    i = 0 ∨ i = 1 ∨ i = k + 3 := by
  match i, h with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | j + 2, h =>
    simp [codeWord, List.getElem?_append, List.getElem?_cons, List.getElem?_replicate] at h
    split_ifs at h with h1 h2
    · simp at h
    · omega
    · simp at h

theorem codeWord_injective {n k k' : ℕ} (h : codeWord n k = codeWord n k') : k = k' := by
  have e : (codeWord n k)[k + 3]? = some false := by
    simp [codeWord]
  rw [h] at e
  have := of_codeWord_eq_false e
  omega

/-- Two occurrences of code words that overlap are equal. -/
theorem codeWord_overlap {n : ℕ} {k k' : Fin n} {p p' s s' : List Bool}
    (e : p ++ codeWord n k ++ s = p' ++ codeWord n k' ++ s') (h : p.length < p'.length + (n + 4))
    (h' : p'.length < p.length + (n + 4)) : p.length = p'.length ∧ k = k' := by
  wlog hle : p.length ≤ p'.length generalizing p p' s s' k k'
  · obtain ⟨a, b⟩ := this e.symm h' h (by omega)
    exact ⟨a.symm, b.symm⟩
  obtain ⟨t, rfl⟩ : p <+: p' := by
    refine List.prefix_of_prefix_length_le (l₃ := p ++ codeWord n k ++ s) ?_ ?_ hle
    · rw [List.append_assoc]
      exact List.prefix_append _ _
    · rw [e, List.append_assoc]
      exact List.prefix_append _ _
  simp only [List.append_assoc, List.append_cancel_left_eq] at e
  rw [List.length_append] at h' ⊢
  rcases Nat.eq_zero_or_pos t.length with h0 | h0
  · rw [List.length_eq_zero_iff] at h0
    subst h0
    rw [List.nil_append] at e
    have := (List.append_inj e (by rw [length_codeWord k.isLt, length_codeWord k'.isLt])).1
    exact ⟨rfl, Fin.ext (codeWord_injective this)⟩
  · exfalso
    have two : ∀ i < 2, (codeWord n k)[t.length + i]? = some false ∨ n + 4 ≤ t.length + i := by
      intro i hi
      by_cases hlt : t.length + i < n + 4
      · left
        rw [← List.getElem?_append_left (l₂ := s) (by rw [length_codeWord k.isLt]; exact hlt), e,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        match i, hi with
        | 0, _ => simp [codeWord]
        | 1, _ => simp [codeWord]
      · exact Or.inr (by omega)
    have k_lt := k.isLt
    rcases two 0 (by omega) with a | a
    · have a' := of_codeWord_eq_false a
      rcases two 1 (by omega) with b | b
      · have b' := of_codeWord_eq_false b
        omega
      · omega
    · omega

/-! ### Pieces -/

/-- A piece of a word is a single letter, or the code word of a letter in which all letters have one
height. -/
abbrev Piece (n : ℕ) := Bool ⊕ (Fin n × ℕ)

/-- The letters of a piece with their heights. A single letter has the height zero. -/
def Piece.word {n : ℕ} : Piece n → HWord Bool
  | .inl b => [(b, 0)]
  | .inr z => (codeWord n z.1).map fun b => (b, z.2)

/-- The word of a list of pieces. -/
def piecesWord {n : ℕ} (P : List (Piece n)) : HWord Bool := P.flatMap Piece.word

/-- The letters of `Fin n` with their heights that the code words of a list of pieces encode. -/
def decoded {n : ℕ} (P : List (Piece n)) : HWord (Fin n) := P.filterMap Sum.getRight?

/-- Each occurrence of a code word in the word of the pieces is one of the pieces. -/
def Aligned {n : ℕ} (P : List (Piece n)) : Prop :=
  ∀ (p s : List Bool) (k : Fin n), (piecesWord P).map Prod.fst = p ++ codeWord n k ++ s →
    ∃ A h B, P = A ++ .inr (k, h) :: B ∧ (piecesWord A).length = p.length

theorem piecesWord_append {n : ℕ} (P Q : List (Piece n)) :
    piecesWord (P ++ Q) = piecesWord P ++ piecesWord Q :=
  List.flatMap_append

theorem piecesWord_cons {n : ℕ} (t : Piece n) (P : List (Piece n)) :
    piecesWord (t :: P) = t.word ++ piecesWord P :=
  List.flatMap_cons

theorem Piece.word_ne_nil {n : ℕ} (t : Piece n) : t.word ≠ [] := by
  cases t <;> simp [Piece.word, codeWord_ne_nil]

/-- The letters of code words are the code of the encoded letters. -/
theorem map_fst_piecesWord_inr {n : ℕ} (U : HWord (Fin n)) :
    (piecesWord (U.map .inr)).map Prod.fst = codeOf n (U.map Prod.fst) := by
  induction U with
  | nil => rfl
  | cons z U ih =>
    rw [List.map_cons, piecesWord_cons, List.map_append, ih]
    simp [Piece.word, codeOf, Function.comp_def]

/-- All letters of a code word have the height of the encoded letter. -/
theorem mem_heights_piecesWord_inr {n h : ℕ} (U : HWord (Fin n)) :
    h ∈ (piecesWord (U.map .inr)).map Prod.snd ↔ h ∈ U.map Prod.snd := by
  induction U with
  | nil => simp [piecesWord]
  | cons z U ih =>
    rw [List.map_cons, piecesWord_cons, List.map_append, List.mem_append, ih, List.map_cons,
      List.mem_cons]
    simp [Piece.word, Function.comp_def, length_codeWord z.1.isLt, eq_comm]

/-- The code words of letters with one common height. -/
theorem piecesWord_inr_const {n : ℕ} (r : List (Fin n)) (h : ℕ) :
    piecesWord ((r.map fun a => (a, h)).map .inr) = (codeOf n r).map fun b => (b, h) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [List.map_cons, List.map_cons, piecesWord_cons, ih]
    simp [Piece.word, codeOf]

theorem length_piecesWord_inr {n : ℕ} (U : HWord (Fin n)) :
    (piecesWord (U.map .inr)).length = U.length * (n + 4) := by
  induction U with
  | nil => simp [piecesWord]
  | cons z U ih =>
    rw [List.map_cons, piecesWord_cons, List.length_append, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]
    simp [Piece.word, length_codeWord z.1.isLt]

/-! ### From `R` to the coded rules -/

/-- One step of `R` is one step of the coded rules on the code words. -/
theorem MStep.code {n : ℕ} {R : List (Fin n) → List (Fin n) → Prop} {u v : HWord (Fin n)}
    (st : MStep R u v) :
    MStep (CodeRule R) (piecesWord (u.map .inr)) (piecesWord (v.map .inr)) := by
  obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
  rename_i l r
  simp only [List.map_append, piecesWord_append, piecesWord_inr_const]
  refine MStep.mk (CodeRule.mk rule) _ _ _ ?_ m ((mem_heights_piecesWord_inr u).2 mem)
    fun k hk => least k ((mem_heights_piecesWord_inr u).1 hk)
  rw [map_fst_piecesWord_inr, letters]

/-! ### From the coded rules to `R` -/

/-- Each word splits into pieces with height zero. -/
theorem exists_aligned_start (n : ℕ) (z : List Bool) :
    ∃ P : List (Piece n), piecesWord P = start z ∧ Aligned P ∧ ∃ w, decoded P = start w := by
  induction hN : z.length using Nat.strong_induction_on generalizing z with
  | _ N ih =>
    have letters : ∀ (P : List (Piece n)) (z : List Bool), piecesWord P = start z →
        (piecesWord P).map Prod.fst = z := by
      intro P z h
      simp [h, start, Function.comp_def]
    by_cases hz : ∃ k : Fin n, codeWord n k <+: z
    · obtain ⟨k, z', rfl⟩ := hz
      rw [List.length_append, length_codeWord k.isLt] at hN
      obtain ⟨P, hP, hal, w, hw⟩ := ih z'.length (by omega) z' rfl
      have hcons : piecesWord (.inr (k, 0) :: P) = start (codeWord n k ++ z') := by
        rw [piecesWord_cons, hP, start_append]
        rfl
      refine ⟨.inr (k, 0) :: P, hcons, ?_, k :: w, congrArg (List.cons (k, 0)) hw⟩
      intro p s k' e
      rw [letters _ _ hcons] at e
      by_cases hp : p.length < n + 4
      · have e' : [] ++ codeWord n k ++ z' = p ++ codeWord n k' ++ s := e
        obtain ⟨hl, rfl⟩ := codeWord_overlap e' (by simp) (by simpa using hp)
        exact ⟨[], 0, P, rfl, hl⟩
      · obtain ⟨t, rfl⟩ : codeWord n k <+: p := by
          refine List.prefix_of_prefix_length_le (List.prefix_append (codeWord n k) z') ?_
            (by rw [length_codeWord k.isLt]; omega)
          rw [e, List.append_assoc]
          exact List.prefix_append _ _
        simp only [List.append_assoc, List.append_cancel_left_eq] at e
        obtain ⟨A, h, B, rfl, hA⟩ := hal t s k' (by rw [letters _ _ hP, e, List.append_assoc])
        refine ⟨.inr (k, 0) :: A, h, B, rfl, ?_⟩
        rw [piecesWord_cons, List.length_append, List.length_append, hA]
        simp [Piece.word]
    · cases z with
      | nil =>
        refine ⟨[], rfl, ?_, [], rfl⟩
        intro p s k e
        have := congrArg List.length e
        simp [piecesWord, length_codeWord k.isLt] at this
        omega
      | cons b z' =>
        obtain ⟨P, hP, hal, w, hw⟩ := ih z'.length (by simp [← hN]) z' rfl
        have hcons : piecesWord (.inl b :: P) = start (b :: z') := by
          rw [piecesWord_cons, hP]
          rfl
        refine ⟨.inl b :: P, hcons, ?_, w, hw⟩
        intro p s k e
        rw [letters _ _ hcons] at e
        cases p with
        | nil => exact absurd ⟨k, s, e.symm⟩ hz
        | cons b' p =>
          obtain ⟨-, e⟩ := List.cons.inj e
          obtain ⟨A, h, B, rfl, hA⟩ := hal p s k (by rw [letters _ _ hP]; exact e)
          refine ⟨.inl b :: A, h, B, rfl, ?_⟩
          rw [piecesWord_cons, List.length_append, hA, List.length_cons, Nat.add_comm]
          rfl

/-- Of two initial parts of a list of pieces, the one with the shorter word is an initial part of the
other. -/
theorem prefix_of_length_piecesWord {n : ℕ} {A B C D : List (Piece n)} (e : A ++ B = C ++ D)
    (h : (piecesWord A).length ≤ (piecesWord C).length) : A <+: C := by
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append A B) (e ▸ List.prefix_append C D) with
    hAC | ⟨T, rfl⟩
  · exact hAC
  · rw [piecesWord_append, List.length_append] at h
    cases T with
    | nil => simp
    | cons t T =>
      have := List.length_pos_of_ne_nil t.word_ne_nil
      rw [piecesWord_cons, List.length_append] at h
      omega

/-- A left side of the coded rules consists of pieces. -/
theorem Aligned.split {n : ℕ} {P : List (Piece n)} (hP : Aligned P) {l : List (Fin n)} (hl : l ≠ [])
    {x u y : HWord Bool} (hxy : piecesWord P = x ++ u ++ y) (hu : u.map Prod.fst = codeOf n l) :
    ∃ (P1 : List (Piece n)) (U : HWord (Fin n)) (P2 : List (Piece n)), P = P1 ++ U.map .inr ++ P2 ∧
      piecesWord P1 = x ∧ piecesWord (U.map .inr) = u ∧ piecesWord P2 = y ∧ U.map Prod.fst = l := by
  -- the pieces from a given place on
  have tail : ∀ (l : List (Fin n)) (P1 Q : List (Piece n)) (u y : HWord Bool), P = P1 ++ Q →
      piecesWord Q = u ++ y → u.map Prod.fst = codeOf n l → ∃ (U : HWord (Fin n)) (P2 : List (Piece n)),
        Q = U.map .inr ++ P2 ∧ piecesWord (U.map .inr) = u ∧ piecesWord P2 = y ∧ U.map Prod.fst = l := by
    intro l
    induction l with
    | nil =>
      intro P1 Q u y _ hQ hu
      obtain rfl : u = [] := List.map_eq_nil_iff.1 hu
      exact ⟨[], Q, rfl, rfl, hQ, rfl⟩
    | cons k l ih =>
      intro P1 Q u y hPQ hQ hu
      obtain ⟨u1, u2, rfl, h1, h2⟩ := List.map_eq_append_iff.1
        (show u.map Prod.fst = codeWord n k ++ codeOf n l from hu)
      have occ : (piecesWord P).map Prod.fst =
          (piecesWord P1).map Prod.fst ++ codeWord n k ++ (codeOf n l ++ y.map Prod.fst) := by
        rw [hPQ, piecesWord_append, hQ]
        simp [h1, h2]
      obtain ⟨A, h, B, e, hA⟩ := hP _ _ _ occ
      rw [List.length_map] at hA
      have e' : A ++ .inr (k, h) :: B = P1 ++ Q := e.symm.trans hPQ
      obtain rfl : A = P1 := by
        have a := prefix_of_length_piecesWord e' hA.le
        exact a.eq_of_length (le_antisymm a.length_le (prefix_of_length_piecesWord e'.symm hA.ge).length_le)
      obtain rfl := List.append_cancel_left e'
      rw [piecesWord_cons, List.append_assoc] at hQ
      have len : (Piece.word (.inr (k, h))).length = u1.length := by
        rw [← List.length_map (as := u1) Prod.fst, h1]
        simp [Piece.word]
      obtain ⟨e1, e2⟩ := List.append_inj hQ len
      obtain ⟨U, P2, rfl, a, b, c⟩ := ih (A ++ [.inr (k, h)]) B u2 y (by simp [e]) e2 h2
      refine ⟨(k, h) :: U, P2, rfl, ?_, b, congrArg (List.cons k) c⟩
      rw [List.map_cons, piecesWord_cons, e1, a]
  obtain ⟨k, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have occ : (piecesWord P).map Prod.fst =
      x.map Prod.fst ++ codeWord n k ++ (codeOf n l' ++ y.map Prod.fst) := by
    rw [hxy]
    simp [hu, codeOf]
  obtain ⟨A, h, B, e, hA⟩ := hP _ _ _ occ
  rw [List.length_map] at hA
  rw [e, piecesWord_append, List.append_assoc x] at hxy
  obtain ⟨e1, e2⟩ := List.append_inj hxy hA
  obtain ⟨U, P2, hQ, a, b, c⟩ := tail (k :: l') A (.inr (k, h) :: B) u y e e2 hu
  refine ⟨A, U, P2, ?_, e1, a, b, c⟩
  rw [e, hQ, List.append_assoc]

/-- The pieces stay aligned if some neighboring code words are replaced by the same number of code
words. -/
theorem Aligned.replace {n : ℕ} {P1 P2 : List (Piece n)} {U V : HWord (Fin n)}
    (hP : Aligned (P1 ++ U.map .inr ++ P2)) (hl : V.length = U.length) (hV : V ≠ []) :
    Aligned (P1 ++ V.map .inr ++ P2) := by
  intro p s k e
  have old : (piecesWord (P1 ++ U.map .inr ++ P2)).map Prod.fst = (piecesWord P1).map Prod.fst ++
      (piecesWord (U.map .inr)).map Prod.fst ++ (piecesWord P2).map Prod.fst := by
    simp only [piecesWord_append, List.map_append]
  rw [piecesWord_append, piecesWord_append, List.map_append, List.map_append] at e
  have len : (piecesWord (V.map .inr)).length = (piecesWord (U.map .inr)).length := by
    rw [length_piecesWord_inr, length_piecesWord_inr, hl]
  have klen := length_codeWord k.isLt
  by_cases before : p.length + (n + 4) ≤ (piecesWord P1).length
  · -- the occurrence lies before the replaced code words
    obtain ⟨t, ht⟩ : p ++ codeWord n k <+: (piecesWord P1).map Prod.fst := by
      refine List.prefix_of_prefix_length_le (l₃ := p ++ codeWord n k ++ s) (List.prefix_append _ _)
        ?_ (by simpa [klen] using before)
      rw [← e, List.append_assoc]
      exact List.prefix_append _ _
    obtain ⟨A, h, B, eP, hA⟩ := hP p
      (t ++ (piecesWord (U.map .inr)).map Prod.fst ++ (piecesWord P2).map Prod.fst) k
      (by rw [old, ← ht]; simp only [List.append_assoc])
    obtain ⟨C, hC⟩ : A ++ [.inr (k, h)] <+: P1 := by
      refine prefix_of_length_piecesWord (B := B) (D := U.map .inr ++ P2) (by simpa using eP.symm) ?_
      rw [piecesWord_append, List.length_append, hA]
      simpa [piecesWord, Piece.word, klen] using before
    refine ⟨A, h, C ++ V.map .inr ++ P2, ?_, hA⟩
    rw [← hC]
    simp
  by_cases after : (piecesWord P1).length + (piecesWord (V.map .inr)).length ≤ p.length
  · -- the occurrence lies after the replaced code words
    obtain ⟨t, rfl⟩ :
        (piecesWord P1).map Prod.fst ++ (piecesWord (V.map .inr)).map Prod.fst <+: p := by
      refine List.prefix_of_prefix_length_le (l₃ := p ++ codeWord n k ++ s) ?_ ?_
        (by simpa using after)
      · rw [← e]
        exact List.prefix_append _ _
      · rw [List.append_assoc]
        exact List.prefix_append _ _
    simp only [List.append_assoc, List.append_cancel_left_eq] at e
    obtain ⟨A, h, B, eP, hA⟩ := hP ((piecesWord P1).map Prod.fst ++
      (piecesWord (U.map .inr)).map Prod.fst ++ t) s k (by rw [old, e]; simp only [List.append_assoc])
    simp only [List.length_append, List.length_map] at hA
    obtain ⟨C, rfl⟩ : P1 ++ U.map .inr <+: A := by
      refine prefix_of_length_piecesWord (B := P2) (D := .inr (k, h) :: B) eP ?_
      rw [piecesWord_append, List.length_append]
      omega
    rw [List.append_assoc (P1 ++ U.map Sum.inr)] at eP
    obtain rfl := List.append_cancel_left eP
    refine ⟨P1 ++ V.map .inr ++ C, h, B, by simp, ?_⟩
    simp only [piecesWord_append, List.length_append, List.length_map] at hA ⊢
    omega
  · -- the occurrence overlaps one of the new code words
    have Vpos := List.length_pos_of_ne_nil hV
    rw [length_piecesWord_inr] at after
    obtain ⟨i, hi, low, high⟩ : ∃ i < V.length,
        p.length < (piecesWord P1).length + i * (n + 4) + (n + 4) ∧
          (piecesWord P1).length + i * (n + 4) < p.length + (n + 4) := by
      refine ⟨(p.length - (piecesWord P1).length) / (n + 4), ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by omega)]
        have := Nat.mul_le_mul_right (n + 4) Vpos
        omega
      · have a := Nat.div_mul_le_self (p.length - (piecesWord P1).length) (n + 4)
        have b := Nat.lt_div_mul_add (a := p.length - (piecesWord P1).length) (b := n + 4) (by omega)
        omega
    have split : V = V.take i ++ V[i] :: V.drop (i + 1) := by
      rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
    have pos : (piecesWord (P1 ++ (V.take i).map .inr)).length =
        (piecesWord P1).length + i * (n + 4) := by
      rw [piecesWord_append, List.length_append, length_piecesWord_inr, List.length_take,
        Nat.min_eq_left hi.le]
    have new : P1 ++ V.map .inr ++ P2 =
        (P1 ++ (V.take i).map .inr) ++ .inr V[i] :: ((V.drop (i + 1)).map .inr ++ P2) := by
      conv_lhs => rw [split]
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    have word : Piece.word (.inr V[i]) = (codeWord n V[i].1).map fun b => (b, V[i].2) := rfl
    have e' : (piecesWord (P1 ++ (V.take i).map .inr)).map Prod.fst ++ codeWord n V[i].1 ++
        (piecesWord ((V.drop (i + 1)).map .inr ++ P2)).map Prod.fst = p ++ codeWord n k ++ s := by
      rw [← e, ← List.map_append, ← List.map_append, ← piecesWord_append, ← piecesWord_append, new,
        piecesWord_append _ (_ :: _), piecesWord_cons, word]
      simp [Function.comp_def]
    obtain ⟨hpos, hk⟩ := codeWord_overlap e' (by rw [List.length_map, pos]; exact high)
      (by rw [List.length_map, pos]; exact low)
    refine ⟨P1 ++ (V.take i).map .inr, V[i].2, (V.drop (i + 1)).map .inr ++ P2, ?_, ?_⟩
    · rw [← hk]
      exact new
    · rwa [List.length_map] at hpos

/-- A step of the coded rules on aligned pieces is a step of `R` on the encoded letters. -/
theorem Aligned.step {n : ℕ} {R : List (Fin n) → List (Fin n) → Prop}
    (hR : ∀ l r, R l r → l.length = r.length ∧ l ≠ []) {P : List (Piece n)} (hP : Aligned P)
    {v : HWord Bool} (st : MStep (CodeRule R) (piecesWord P) v) :
    ∃ P', piecesWord P' = v ∧ Aligned P' ∧ MStep R (decoded P) (decoded P') := by
  generalize hw : piecesWord P = w at st
  obtain ⟨rule, x, u, y, letters, m, mem, least⟩ := st
  obtain @⟨l, r, rule⟩ := rule
  obtain ⟨len, hl⟩ := hR l r rule
  obtain ⟨P1, U, P2, rfl, hx, hU, hy, rfl⟩ := hP.split hl hw letters
  have decoded_eq : ∀ W : HWord (Fin n), decoded (P1 ++ W.map .inr ++ P2) =
      decoded P1 ++ W ++ decoded P2 := by
    intro W
    simp [decoded, List.filterMap_append, List.filterMap_map, Function.comp_def]
  refine ⟨P1 ++ (r.map fun a => (a, m + 1)).map .inr ++ P2, ?_, ?_, ?_⟩
  · rw [piecesWord_append, piecesWord_append, piecesWord_inr_const, hx, hy]
  · refine hP.replace (by simpa using len.symm) ?_
    rw [Ne, List.map_eq_nil_iff, ← List.length_eq_zero_iff, ← len, List.length_eq_zero_iff]
    exact hl
  · rw [← hU] at mem least
    rw [decoded_eq, decoded_eq]
    exact MStep.mk rule _ _ _ rfl m ((mem_heights_piecesWord_inr U).1 mem)
      fun k hk => least k ((mem_heights_piecesWord_inr U).2 hk)

/-- The code keeps every match bound. -/
theorem matchBoundedBy_codeRule {n : ℕ} {R : List (Fin n) → List (Fin n) → Prop}
    (hR : ∀ l r, R l r → l.length = r.length ∧ l ≠ []) (c : ℕ) :
    MatchBoundedBy (CodeRule R) c ↔ MatchBoundedBy R c := by
  constructor
  · intro hc w v hv a ha
    have start_code : piecesWord ((start w).map .inr) = start (codeOf n w) :=
      piecesWord_inr_const w 0
    have key : ReflTransGen (MStep (CodeRule R)) (start (codeOf n w)) (piecesWord (v.map .inr)) :=
      start_code ▸ ReflTransGen.lift (fun u => piecesWord (u.map .inr)) (fun _ _ st => st.code) hv
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (codeWord_ne_nil n a.1)
    refine hc _ _ key (b, a.2) (List.mem_flatMap.2 ⟨.inr a, List.mem_map_of_mem ha, ?_⟩)
    exact List.mem_map.2 ⟨b, hb, rfl⟩
  · intro hc z v hv a ha
    obtain ⟨P0, hP0, al0, w, hw⟩ := exists_aligned_start n z
    obtain ⟨P, rfl, -, reach⟩ : ∃ P, piecesWord P = v ∧ Aligned P ∧
        ReflTransGen (MStep R) (start w) (decoded P) := by
      clear ha
      induction hv with
      | refl => exact ⟨P0, hP0, al0, hw ▸ ReflTransGen.refl⟩
      | tail _ st ih =>
        obtain ⟨P, rfl, al, reach⟩ := ih
        obtain ⟨P', h', al', st'⟩ := al.step hR st
        exact ⟨P', h', al', reach.tail st'⟩
    obtain ⟨t, ht, hat⟩ := List.mem_flatMap.1 ha
    cases t with
    | inl b =>
      obtain rfl := List.mem_singleton.1 hat
      exact Nat.zero_le c
    | inr q =>
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hat
      exact hc w _ reach q (List.mem_filterMap.2 ⟨_, ht, rfl⟩)

/-! ### Undecidability -/

/-- A number above all letters of the rules of a list of tiles: the sum of these letters plus one. -/
def tileBound (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ :=
  (tileRules L).foldr (fun p s => p.1.1 + p.1.2 + p.2.1 + p.2.2 + s) 1

/-- The coded rules of a list of tiles. -/
def codedTileRules (L : List (ℕ × ℕ × ℕ × ℕ)) : List (List Bool × List Bool) :=
  (tileRules L).map fun p =>
    (codeWord (tileBound L) p.1.1 ++ codeWord (tileBound L) p.1.2,
      codeWord (tileBound L) p.2.1 ++ codeWord (tileBound L) p.2.2)

theorem tileBound_spec (L : List (ℕ × ℕ × ℕ × ℕ)) : 0 < tileBound L ∧ ∀ p ∈ tileRules L,
    p.1.1 < tileBound L ∧ p.1.2 < tileBound L ∧ p.2.1 < tileBound L ∧ p.2.2 < tileBound L := by
  have sum : ∀ T : List ((ℕ × ℕ) × (ℕ × ℕ)),
      0 < T.foldr (fun p s => p.1.1 + p.1.2 + p.2.1 + p.2.2 + s) 1 ∧ ∀ p ∈ T,
        p.1.1 + p.1.2 + p.2.1 + p.2.2 < T.foldr (fun p s => p.1.1 + p.1.2 + p.2.1 + p.2.2 + s) 1 := by
    intro T
    induction T with
    | nil => simp
    | cons q T ih =>
      rw [List.foldr_cons]
      refine ⟨by omega, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · omega
      · have := ih.2 p hp
        omega
  refine ⟨(sum _).1, fun p hp => ?_⟩
  have : p.1.1 + p.1.2 + p.2.1 + p.2.2 < tileBound L := (sum _).2 p hp
  omega

/-- The coded rules of a list of tiles are match-bounded exactly if the tiles do not tile the plane. -/
theorem matchBounded_codedTileRules (L : List (ℕ × ℕ × ℕ × ℕ)) :
    (MatchBounded fun l r => (l, r) ∈ codedTileRules L) ↔ ¬ TilesPlane L := by
  obtain ⟨npos, below⟩ := tileBound_spec L
  -- the system of the tiles with the letters below the bound
  let R : List (Fin (tileBound L)) → List (Fin (tileBound L)) → Prop :=
    fun l r => pairSystem (tileRules L) (l.map Fin.val) (r.map Fin.val)
  have hR : ∀ l r, R l r → l.length = r.length ∧ l ≠ [] := by
    rintro l r ⟨p, -, hl, hr⟩
    have a := congrArg List.length hl
    have b := congrArg List.length hr
    simp only [List.length_map, List.length_cons, List.length_nil] at a b
    refine ⟨a.trans b.symm, ?_⟩
    rintro rfl
    simp at a
  have coded : (fun l r => (l, r) ∈ codedTileRules L) = CodeRule R := by
    funext u v
    apply propext
    constructor
    · intro h
      obtain ⟨p, hp, e⟩ := List.mem_map.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      obtain ⟨h1, h2, h3, h4⟩ := below p hp
      have rule : R [⟨p.1.1, h1⟩, ⟨p.1.2, h2⟩] [⟨p.2.1, h3⟩, ⟨p.2.2, h4⟩] := ⟨p, hp, rfl, rfl⟩
      simpa [codeOf] using CodeRule.mk rule
    · rintro ⟨⟨p, hp, hl, hr⟩⟩
      rename_i l r
      have word : ∀ w : List (Fin (tileBound L)),
          codeOf (tileBound L) w = (w.map Fin.val).flatMap (codeWord (tileBound L)) := by
        intro w
        rw [codeOf_eq_flatMap, List.flatMap_map]
      refine List.mem_map.2 ⟨p, hp, ?_⟩
      rw [word, word, hl, hr]
      simp
  have bounds : ∀ c, MatchBoundedBy R c ↔ MatchBoundedBy (pairSystem (tileRules L)) c := by
    intro c
    constructor
    · refine MatchBoundedBy.of_map
        (fun a => if h : a < tileBound L then ⟨a, h⟩ else ⟨0, npos⟩) ?_
      rintro _ _ ⟨p, hp, rfl, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := below p hp
      refine ⟨p, hp, ?_, ?_⟩ <;> simp [h1, h2, h3, h4]
    · exact MatchBoundedBy.of_map Fin.val fun _ _ h => h
  rw [coded, ← matchBounded_tileRules]
  exact exists_congr fun c => (matchBoundedBy_codeRule hR c).trans (bounds c)

theorem primrec_codeWord : Primrec₂ codeWord := by
  have trues : Primrec fun m : ℕ => List.replicate m true := by
    have e : (fun m : ℕ => List.replicate m true) = fun m => (List.range m).map fun _ => true := by
      funext m
      simp [List.map_const']
    rw [e]
    exact Primrec.list_map Primrec.list_range (Primrec.const true).to₂
  exact Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const [false, false])
        (trues.comp (Primrec.succ.comp Primrec.snd)))
      (Primrec.const [false]))
    (trues.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))

theorem primrec_codedTileRules : Primrec codedTileRules := by
  have bound : Primrec tileBound := by
    have s : Primrec fun q : List (ℕ × ℕ × ℕ × ℕ) × (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) => q.2 :=
      Primrec.snd
    have p := Primrec.fst.comp s
    have add := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.fst.comp (Primrec.fst.comp p)) (Primrec.snd.comp (Primrec.fst.comp p)))
      (Primrec.fst.comp (Primrec.snd.comp p))) (Primrec.snd.comp (Primrec.snd.comp p)))
      (Primrec.snd.comp s)
    exact Primrec.list_foldr (h := fun _ (q : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) =>
      q.1.1.1 + q.1.1.2 + q.1.2.1 + q.1.2.2 + q.2) primrec_tileRules (Primrec.const 1) add
  have s : Primrec fun q : List (ℕ × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2 := Primrec.snd
  have n : Primrec fun q : List (ℕ × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => tileBound q.1 :=
    bound.comp Primrec.fst
  have pair : ∀ {f g : List (ℕ × ℕ × ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ}, Primrec f → Primrec g →
      Primrec fun q => codeWord (tileBound q.1) (f q) ++ codeWord (tileBound q.1) (g q) :=
    fun hf hg => Primrec.list_append.comp (primrec_codeWord.comp n hf) (primrec_codeWord.comp n hg)
  refine Primrec.list_map primrec_tileRules ?_
  exact (pair (Primrec.fst.comp (Primrec.fst.comp s)) (Primrec.snd.comp (Primrec.fst.comp s))).pair
    (pair (Primrec.fst.comp (Primrec.snd.comp s)) (Primrec.snd.comp (Primrec.snd.comp s)))

/-- Match-boundedness is undecidable for length-preserving systems over two letters. -/
theorem not_computable_matchBounded_bool (berger : ¬ ComputablePred TilesPlane) :
    ¬ ComputablePred fun R : List (List Bool × List Bool) =>
      (∀ p ∈ R, p.1.length = p.2.length) ∧ MatchBounded fun l r => (l, r) ∈ R := by
  intro h
  have same : ∀ L, ∀ p ∈ codedTileRules L, p.1.length = p.2.length := by
    intro L p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    obtain ⟨h1, h2, h3, h4⟩ := (tileBound_spec L).2 q hq
    simp only [List.length_append, length_codeWord h1, length_codeWord h2, length_codeWord h3,
      length_codeWord h4]
  have h1 : ComputablePred fun L => (∀ p ∈ codedTileRules L, p.1.length = p.2.length) ∧
      MatchBounded fun l r => (l, r) ∈ codedTileRules L :=
    ComputablePred.computable_of_manyOneReducible
      ⟨codedTileRules, primrec_codedTileRules.to_comp, fun _ => Iff.rfl⟩ h
  have h2 : ComputablePred fun L => ¬ TilesPlane L := by
    have e : (fun L => (∀ p ∈ codedTileRules L, p.1.length = p.2.length) ∧
        MatchBounded fun l r => (l, r) ∈ codedTileRules L) = fun L => ¬ TilesPlane L :=
      funext fun L => propext ((and_iff_right (same L)).trans (matchBounded_codedTileRules L))
    rwa [e] at h1
  have h3 := h2.not
  simp only [not_not] at h3
  exact berger h3

end ObservationBoundary.Meta.MatchBounds
