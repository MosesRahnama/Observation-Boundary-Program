/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StatementForms

set_option autoImplicit false

/-!
# One string rule and exponential interpretations

An exponential interpretation orients one string rule `u -> v` if and only if polynomials with natural
coefficients orient it or some letter `z` with the same number of places in both words has the following
property. After the deletion of the letters of a set `T` the parts of the two words to the right of one place
of `z` have the form `y b` and `y' b`, the words `y` and `y'` do not contain `z`, and polynomials orient the
rule `y -> y'`. In this case the letter `z` has the function `M ^ K ^ n`, and all other letters have
polynomials. A finite search decides the condition.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Polynomial Filter

/-! ## Letters that keep a level -/

section LevelBounds

variable {g : ℕ → ℕ} {U V : ℕ → ℕ}

/-- Three bounds for a function at large arguments: the argument with an additional number, a multiple of the
argument, and a power of the argument. -/
def Bd : ℕ → (ℕ → ℕ) → Prop
  | 0, g => ∃ B, ∀ᶠ x in atTop, g x ≤ x + B
  | 1, g => ∃ B, ∀ᶠ x in atTop, g x ≤ B * x
  | _ + 2, g => ∃ B, ∀ᶠ x in atTop, g x ≤ x ^ B

theorem Bd.succ {i : ℕ} (h : Bd i g) : Bd (i + 1) g := by
  match i, h with
  | 0, ⟨B, h⟩ =>
    refine ⟨B + 1, ?_⟩
    filter_upwards [h, eventually_ge_atTop 1] with x h1 h2
    have h3 : B ≤ B * x := Nat.le_mul_of_pos_right _ h2
    rw [add_mul, one_mul]
    omega
  | 1, ⟨B, h⟩ =>
    refine ⟨B + 1, ?_⟩
    filter_upwards [h, eventually_ge_atTop 2] with x h1 h2
    calc g x ≤ B * x := h1
      _ ≤ x ^ B * x := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2 B))
      _ = x ^ (B + 1) := (pow_succ x B).symm
  | i + 2, h => exact h

theorem Bd.mono {i j : ℕ} (hij : i ≤ j) (h : Bd i g) : Bd j g := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem Bd.of_id (h : ∀ y, g y = y) : Bd 0 g := ⟨0, Eventually.of_forall fun x => (h x).le⟩

/-- A letter within the bound on the smaller side keeps the next level. -/
theorem Lv.drop {i : ℕ} (hb : Bd i g) (hU : ∀ x, x ≤ U x) (h : Lv (i + 1) U V) :
    Lv (i + 1) (fun x => g (U x)) V := by
  match i, hb, h with
  | 0, ⟨B, hB⟩, h =>
    intro K
    filter_upwards [(show ∀ K, ∀ᶠ x in atTop, U x + K ≤ V x from h) (B + K), ev_at hU hB] with x h1 h2
    omega
  | 1, ⟨B, hB⟩, h =>
    intro K
    filter_upwards [(show ∀ K, ∀ᶠ x in atTop, K * U x ≤ V x from h) (K * B), ev_at hU hB] with x h1 h2
    calc K * g (U x) ≤ K * (B * U x) := Nat.mul_le_mul_left K h2
      _ = K * B * U x := (mul_assoc _ _ _).symm
      _ ≤ V x := h1
  | i + 2, ⟨B, hB⟩, h =>
    intro k
    filter_upwards [(show ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x from h) (B * k), ev_at hU hB] with x h1 h2
    calc g (U x) ^ k ≤ (U x ^ B) ^ k := Nat.pow_le_pow_left h2 k
      _ = U x ^ (B * k) := (pow_mul _ _ _).symm
      _ ≤ V x := h1

theorem Lv.lower {i : ℕ} (hU : ∀ x, x ≤ U x) (h : Lv (i + 1) U V) : Lv i U V := by
  match i, h with
  | 0, h => exact (show ∀ B, ∀ᶠ x in atTop, U x + B ≤ V x from h) 1
  | 1, h =>
    intro B
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, B * U x ≤ V x from h) 2,
      ev_at hU (eventually_ge_atTop B)] with x h1 h2
    omega
  | 2, h =>
    intro B
    filter_upwards [(show ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x from h) 2,
      ev_at hU (eventually_ge_atTop B)] with x h1 h2
    refine le_trans ?_ h1
    rw [sq]
    exact Nat.mul_le_mul_right _ h2
  | i + 3, h => exact h

theorem Lv.le : ∀ {i : ℕ}, (∀ x, x ≤ U x) → Lv i U V → ∀ᶠ x in atTop, U x ≤ V x
  | 0, _, h => (show ∀ᶠ x in atTop, U x + 1 ≤ V x from h).mono fun _ h1 => (Nat.le_succ _).trans h1
  | _ + 1, hU, h => Lv.le hU (h.lower hU)

/-- The smaller side may decrease. -/
theorem Lv.anti {i : ℕ} {U' : ℕ → ℕ} (h : Lv i U V) (hUU : ∀ᶠ x in atTop, U' x ≤ U x) : Lv i U' V := by
  match i, h with
  | 0, h =>
    filter_upwards [show ∀ᶠ x in atTop, U x + 1 ≤ V x from h, hUU] with x h1 h2
    omega
  | 1, h =>
    intro B
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, U x + B ≤ V x from h) B, hUU] with x h1 h2
    omega
  | 2, h =>
    intro B
    filter_upwards [(show ∀ B, ∀ᶠ x in atTop, B * U x ≤ V x from h) B, hUU] with x h1 h2
    exact (Nat.mul_le_mul_left B h2).trans h1
  | i + 3, h =>
    intro k
    filter_upwards [(show ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x from h) k, hUU] with x h1 h2
    exact (Nat.pow_le_pow_left h2 k).trans h1

/-- A level holds at each larger argument. -/
theorem Lv.at {i : ℕ} {W : ℕ → ℕ} (hW : ∀ x, x ≤ W x) (h : Lv i U V) :
    Lv i (fun x => U (W x)) fun x => V (W x) := by
  match i, h with
  | 0, h => exact ev_at hW (show ∀ᶠ x in atTop, U x + 1 ≤ V x from h)
  | 1, h => exact fun B => ev_at hW ((show ∀ B, ∀ᶠ x in atTop, U x + B ≤ V x from h) B)
  | 2, h => exact fun B => ev_at hW ((show ∀ B, ∀ᶠ x in atTop, B * U x ≤ V x from h) B)
  | i + 3, h => exact fun k => ev_at hW ((show ∀ k, ∀ᶠ x in atTop, U x ^ k ≤ V x from h) k)

/-- Two words with the same letters outside `A`, in the same order: letters of `A` within the bound
keep the next level. -/
theorem Lv.al_bd {F : ℕ → ℕ → ℕ} (hF : ∀ a, StrictMono (F a) ∧ (Pol (F a) ∨ Fast (F a))) {A : ℕ → Prop} {i : ℕ}
    (hA : ∀ a, A a → Bd i (F a)) (hU : ∀ x, x ≤ U x) (h : Lv (i + 1) U V) {l r : List ℕ} (hlr : Al A l r) :
    Lv (i + 1) (fun x => wval F l (U x)) fun x => wval F r (V x) := by
  have hm : ∀ a, StrictMono (F a) := fun a => (hF a).1
  induction hlr with
  | nil => exact h
  | @left a u v ha _ ih =>
    exact Lv.drop (g := F a) (U := fun x => wval F u (U x)) (hA a ha)
      (fun x => (hU x).trans (le_wval hm u _)) ih
  | @right a u v _ _ ih => exact ih.right fun x => self_le_of_strictMono (hm a) _
  | @both a u v _ _ ih => exact ih.both (hm a) (hF a).2 fun x => (hU x).trans (le_wval hm u _)

end LevelBounds

/-! ## The deletion of letters -/

section Deletion

/-- The word without the letters of `T`. -/
def del (T w : List ℕ) : List ℕ := w.filter fun x => decide (x ∉ T)

theorem del_append (T u v : List ℕ) : del T (u ++ v) = del T u ++ del T v := List.filter_append _ _

theorem mem_del {T w : List ℕ} {x : ℕ} : x ∈ del T w ↔ x ∈ w ∧ x ∉ T := by
  rw [del, List.mem_filter, decide_eq_true_eq]

theorem del_del (T R w : List ℕ) : del R (del T w) = del (T ++ R) w := by
  rw [del, del, del, List.filter_filter]
  refine List.filter_congr fun x _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.mem_append, not_or]
  exact and_comm

theorem al_of_del {T u v : List ℕ} (h : del T u = del T v) : Al (· ∈ T) u v :=
  al_of_filter (A := fun x => x ∈ T) u v h

theorem Al.filter_eq {A : ℕ → Prop} [DecidablePred A] {u v : List ℕ} (h : Al A u v) :
    (u.filter fun x => decide (¬ A x)) = v.filter fun x => decide (¬ A x) := by
  induction h with
  | nil => rfl
  | left ha _ ih => rwa [List.filter_cons_of_neg (by simpa using ha)]
  | right ha _ ih => rwa [List.filter_cons_of_neg (by simpa using ha)]
  | both ha _ ih => rw [List.filter_cons_of_pos (by simpa using ha), List.filter_cons_of_pos (by simpa using ha), ih]

theorem Al.del_eq {T u v : List ℕ} (h : Al (· ∈ T) u v) : del T u = del T v :=
  Al.filter_eq (A := fun x => x ∈ T) h

variable {f g : ℕ → ℕ → ℕ}

theorem wval_congr_on {w : List ℕ} (h : ∀ a ∈ w, ∀ x, f a x = g a x) (x : ℕ) : wval f w x = wval g w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    show f a (wval f w x) = g a (wval g w x)
    rw [ih fun b hb => h b (List.mem_cons_of_mem _ hb), h a List.mem_cons_self]

/-- Letters with the identity can be deleted. -/
theorem wval_del {T : List ℕ} (h : ∀ a ∈ T, ∀ y, f a y = y) (w : List ℕ) (x : ℕ) :
    wval f (del T w) x = wval f w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases ha : a ∈ T
    · rw [del, List.filter_cons_of_neg (by simpa using ha)]
      show wval f (del T w) x = f a (wval f w x)
      rw [ih, h a ha]
    · rw [del, List.filter_cons_of_pos (by simpa using ha)]
      exact congrArg (f a) ih

theorem wval_eq_of_del {T u v : List ℕ} (h : ∀ a ∈ T, ∀ y, f a y = y) (huv : del T u = del T v) (x : ℕ) :
    wval f u x = wval f v x := by
  rw [← wval_del h u, ← wval_del h v, huv]

/-- The deletion of letters does not raise a value. -/
theorem wval_del_le (hf : ∀ a, StrictMono (f a)) (T w : List ℕ) (x : ℕ) : wval f (del T w) x ≤ wval f w x := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    by_cases ha : a ∈ T
    · rw [del, List.filter_cons_of_neg (by simpa using ha)]
      exact ih.trans (self_le_of_strictMono (hf a) _)
    · rw [del, List.filter_cons_of_pos (by simpa using ha)]
      exact (hf a).monotone ih

end Deletion

/-! ## Polynomials for all arguments -/

section Shift

variable {f : ℕ → ℕ → ℕ}

/-- Strictly monotone functions that are polynomials for large arguments give functions that are polynomials
for all arguments, after a shift of the arguments. -/
theorem exists_polynomial_shift (hf : ∀ a, StrictMono (f a)) (L : List ℕ) (h : ∀ a ∈ L, Pol (f a)) :
    ∃ (N : ℕ) (g : ℕ → ℕ → ℕ), (∀ a, StrictMono (g a) ∧ IsPoly (g a)) ∧
      ∀ a ∈ L, ∀ n, g a n + N = f a (n + N) := by
  classical
  have hpol : ∀ a, ∃ p : ℕ[X], ∃ N, a ∈ L → ∀ n, N ≤ n → f a n = p.eval n := fun a => by
    by_cases ha : a ∈ L
    · obtain ⟨p, N, hN⟩ := h a ha
      exact ⟨p, N, fun _ => hN⟩
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose p M hp using hpol
  let N := L.toFinset.sup M
  have hN : ∀ a ∈ L, M a ≤ N := fun a ha => Finset.le_sup (f := M) (List.mem_toFinset.2 ha)
  let g : ℕ → ℕ → ℕ := fun a n => if a ∈ L then f a (n + N) - N else n
  have hg : ∀ a ∈ L, ∀ n, g a n + N = f a (n + N) := fun a ha n => by
    show (if a ∈ L then f a (n + N) - N else n) + N = _
    rw [if_pos ha]
    have := self_le_of_strictMono (hf a) (n + N)
    omega
  refine ⟨N, g, fun a => ⟨fun x y hxy => ?_, ?_⟩, hg⟩
  · by_cases ha : a ∈ L
    · have h3 := hg a ha x
      have h4 := hg a ha y
      have h5 := hf a (Nat.add_lt_add_right hxy N)
      omega
    · show (if a ∈ L then _ else x) < if a ∈ L then _ else y
      rwa [if_neg ha, if_neg ha]
  · by_cases ha : a ∈ L
    · refine ⟨((p a).map (Nat.castRingHom ℝ)).comp (X + C (N : ℝ)) - C (N : ℝ), fun n => ?_⟩
      have h3 := hg a ha n
      rw [hp a ha (n + N) ((hN a ha).trans (Nat.le_add_left _ _))] at h3
      have h4 : ((g a n : ℕ) : ℝ) + N = ((p a).eval (n + N) : ℕ) := by exact_mod_cast h3
      rw [eval_sub, eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add,
        eval_natCast_map (Nat.castRingHom ℝ) (p a) (n + N)]
      exact eq_sub_of_add_eq h4
    · refine ⟨X, fun n => ?_⟩
      rw [eval_X]
      show ((if a ∈ L then _ else n : ℕ) : ℝ) = n
      rw [if_neg ha]

theorem wval_shift {g : ℕ → ℕ → ℕ} {N : ℕ} {L : List ℕ} (hg : ∀ a ∈ L, ∀ n, g a n + N = f a (n + N)) :
    ∀ w : List ℕ, (∀ a ∈ w, a ∈ L) → ∀ x, wval g w x + N = wval f w (x + N)
  | [], _, _ => rfl
  | a :: w, hw, x => by
    show g a (wval g w x) + N = f a (wval f w (x + N))
    rw [hg a (hw a List.mem_cons_self), wval_shift hg w (fun b hb => hw b (List.mem_cons_of_mem _ hb)) x]

theorem ev_shift {P : ℕ → Prop} (N : ℕ) (h : ∀ᶠ x in atTop, P (x + N)) : ∀ᶠ n in atTop, P n := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  refine eventually_atTop.2 ⟨M + N, fun n hn => ?_⟩
  have h1 := hM (n - N) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h1

end Shift

/-! ## The level of a rule that no polynomials orient -/

section PolyLevels

theorem IsPoly.bd {g : ℕ → ℕ} (h : IsPoly g) : Bd 2 g := by
  obtain ⟨p, hp⟩ := h
  have hd : p.degree < (X ^ (p.natDegree + 1) : ℝ[X]).degree :=
    degree_lt_degree (by rw [natDegree_X_pow]; exact Nat.lt_succ_self _)
  obtain ⟨N, hN⟩ := large_of_lead (q := X ^ (p.natDegree + 1) - p)
    (by
      rw [degree_sub_eq_left_of_degree_lt hd]
      exact natDegree_pos_iff_degree_pos.1 (by rw [natDegree_X_pow]; exact Nat.succ_pos _))
    (by rw [leadingCoeff_sub_of_degree_lt hd, leadingCoeff_X_pow]; exact zero_le_one) 0
  refine ⟨p.natDegree + 1, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  have h1 := hN n hn
  rw [eval_sub, eval_pow, eval_X, ← hp] at h1
  have h2 : (g n : ℝ) ≤ ((n ^ (p.natDegree + 1) : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h2

theorem mul_le_of_degree {P Q : ℝ[X]} (hQ : 0 < Q.leadingCoeff) (h : P.natDegree < Q.natDegree) (B : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B * P.eval (n : ℝ) ≤ Q.eval (n : ℝ) := by
  have h1 : (C B * P).degree < Q.degree := degree_lt_degree ((natDegree_C_mul_le B P).trans_lt h)
  obtain ⟨N, hN⟩ := large_of_lead (q := Q - C B * P)
    (by rw [degree_sub_eq_left_of_degree_lt h1]; exact natDegree_pos_iff_degree_pos.1 (by omega))
    (by rw [leadingCoeff_sub_of_degree_lt h1]; exact hQ.le) 0
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [eval_sub, eval_mul, eval_C] at h2
  linarith

theorem add_le_of_lead {P Q : ℝ[X]} (hd : P.natDegree = Q.natDegree) (h0 : 0 < Q.natDegree)
    (h : P.leadingCoeff < Q.leadingCoeff) (B : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P.eval (n : ℝ) + B ≤ Q.eval (n : ℝ) := by
  have h1 : (Q - P).coeff Q.natDegree = Q.leadingCoeff - P.leadingCoeff := by
    rw [coeff_sub, leadingCoeff, leadingCoeff, hd]
  have h2 : (Q - P).natDegree = Q.natDegree := by
    refine le_antisymm ((natDegree_sub_le Q P).trans (max_le le_rfl hd.le)) (le_natDegree_of_ne_zero ?_)
    rw [h1]
    exact (sub_pos.2 h).ne'
  obtain ⟨N, hN⟩ := large_of_lead (q := Q - P)
    (natDegree_pos_iff_degree_pos.1 (by rw [h2]; exact h0))
    (by rw [leadingCoeff, h2, h1]; linarith) B
  refine ⟨N, fun n hn => ?_⟩
  have h3 := hN n hn
  rw [eval_sub] at h3
  linarith

/-- Let no linear functions orient the rule `u -> v`, and let it have no tie. Strictly monotone
functions that are given by polynomials either give the identity to each letter with more places in `v`, or the
value of `v` exceeds the value of `u` by a level at which these letters are within the bound. -/
theorem poly_levels {u v : List ℕ} (h1 : ∀ a, u.count a ≤ v.count a)
    (h2 : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, pre m a u ≤ pre m a v)
    (h3 : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, u.count a < v.count a → pre m a u < pre m a v)
    {f : ℕ → ℕ → ℕ} (hf : ∀ a, StrictMono (f a)) (hp : ∀ a, IsPoly (f a)) :
    (∀ a, u.count a < v.count a → ∀ y, f a y = y) ∨
      ∃ i ≤ 2, (∀ a, u.count a < v.count a → Bd i (f a)) ∧ Lv i (wval f u) (wval f v) := by
  classical
  have hbd : ∀ a, Bd 2 (f a) := fun a => (hp a).bd
  choose p hp using hp
  have hal := al_of_le h1 h2
  have fac := fun a => poly_facts (hf a) (hp a)
  have hd : ∀ a, 0 < (p a).natDegree := fun a => (fac a).1
  have hLu : ∀ x ∈ u, x ∈ (u ++ v).toFinset := fun x hx => List.mem_toFinset.2 (List.mem_append_left _ hx)
  have hLv : ∀ x ∈ v, x ∈ (u ++ v).toFinset := fun x hx => List.mem_toFinset.2 (List.mem_append_right _ hx)
  have hdeg := prod_diff (fun a => (p a).natDegree) h1
  have hpu : 0 < (u.map fun a => (p a).natDegree).prod := prod_pos_map hd u
  by_cases hA : ∀ a, u.count a < v.count a → (p a).natDegree = 1
  · have h4 : ((v.diff u).map fun a => (p a).natDegree).prod = 1 := by
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have h5 := List.count_pos_iff.2 hz
      rw [List.count_diff] at h5
      exact hA z (by omega)
    rw [h4, mul_one] at hdeg
    have hlin := fun a ha => linear_of_degree_one (hf a) (hp a) (hA a ha)
    by_cases hc : ∃ a, u.count a < v.count a ∧ (1 : ℝ) < (p a).leadingCoeff
    · obtain ⟨a, ha, hca⟩ := hc
      refine Or.inr ⟨1, by norm_num, fun b hb => ?_, fun B => ?_⟩
      · obtain ⟨c, e, _, h6, _⟩ := hlin b hb
        refine ⟨c + e, ?_⟩
        filter_upwards [eventually_ge_atTop 1] with x hx
        rw [h6, add_mul]
        exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hx) _
      · have h5 : ∀ l, u.count l < v.count l → (1 : ℝ) ≤ (p l).leadingCoeff := fun l hl => by
          obtain ⟨c, b, h6, _, h7⟩ := hlin l hl
          rw [h7]
          exact_mod_cast h6
        have hlead : (wpoly p u).leadingCoeff < (wpoly p v).leadingCoeff := by
          rw [wpoly_lead hd u hLu, wpoly_lead hd v hLv]
          refine Finset.prod_lt_prod (fun l _ => pow_pos (fac l).2 _) (fun l _ => ?_)
            ⟨a, hLv a (List.count_pos_iff.1 (by omega)), pow_lt_pow_right₀ hca (h3 _ hd hA a ha)⟩
          by_cases hl : u.count l < v.count l
          · exact pow_le_pow_right₀ (h5 l hl) (h2 _ hd hA l)
          · rw [hal.pre_eq (m := fun a => (p a).natDegree) hA hl]
        obtain ⟨N, hN⟩ := add_le_of_lead (by rw [wpoly_natDegree, wpoly_natDegree, hdeg])
          (by rw [wpoly_natDegree, hdeg]; exact hpu) hlead (B : ℝ)
        refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
        have h6 := hN n hn
        rw [← wpoly_eval hp, ← wpoly_eval hp] at h6
        exact_mod_cast h6
    · push_neg at hc
      have h5 : ∀ a, u.count a < v.count a → ∀ y, f a y = y + f a 0 := fun a ha y => by
        obtain ⟨c, b, h6, h7, h8⟩ := hlin a ha
        have h9 := hc a ha
        rw [h8] at h9
        have h10 : c ≤ 1 := by exact_mod_cast h9
        have h11 : c = 1 := le_antisymm h10 h6
        rw [h7, h7 0, h11, one_mul, mul_zero, zero_add]
      by_cases hid : ∀ a, u.count a < v.count a → f a 0 = 0
      · exact Or.inl fun a ha y => by rw [h5 a ha y, hid a ha, add_zero]
      push_neg at hid
      obtain ⟨b, hb, hb0⟩ := hid
      refine Or.inr ⟨0, by norm_num, fun a ha => ⟨f a 0, Eventually.of_forall fun y => (h5 a ha y).le⟩, ?_⟩
      let k : ℕ → ℕ → ℕ := fun M z => if u.count z < v.count z then 1 else
        if h : ∃ c b, 1 ≤ c ∧ ∀ y, f z y = c * y + b then h.choose else M
      let g : ℕ → ℕ := fun a => if u.count a < v.count a then f a 0 else 0
      have hk1 : ∀ M a, u.count a < v.count a → k M a = 1 := fun M a ha => if_pos ha
      have hk : ∀ M, 1 ≤ M → ∀ z, 1 ≤ k M z := fun M hM z => by
        show 1 ≤ if u.count z < v.count z then 1 else
          if h : ∃ c b, 1 ≤ c ∧ ∀ y, f z y = c * y + b then h.choose else M
        split_ifs with h6 h7
        · exact le_rfl
        · exact h7.choose_spec.choose_spec.1
        · exact hM
      have hlt : ∀ M, 1 ≤ M → linVal (k M) g u 0 < linVal (k M) g v 0 := fun M hM => by
        rw [linVal_zero _ _ u hLu, linVal_zero _ _ v hLv]
        refine Finset.sum_lt_sum (fun l _ => Nat.mul_le_mul_left _ (h2 _ (hk M hM) (hk1 M) l))
          ⟨b, hLv b (List.count_pos_iff.1 (by omega)), ?_⟩
        have hgb : 0 < g b := by
          show 0 < if u.count b < v.count b then f b 0 else 0
          rw [if_pos hb]
          omega
        exact Nat.mul_lt_mul_of_pos_left (h3 _ (hk M hM) (hk1 M) b hb) hgb
      have hkz : ∀ z, ¬ u.count z < v.count z → (∃ c b, 1 ≤ c ∧ (∀ y, f z y = c * y + b) ∧ ∀ M, k M z = c) ∨
          ((∀ K, ∃ Y, ∀ y, Y ≤ y → f z y + K ≤ f z (y + 1)) ∧ ∀ M, k M z = M) := fun z hz => by
        by_cases h6 : ∃ c b, 1 ≤ c ∧ ∀ y, f z y = c * y + b
        · refine Or.inl ⟨h6.choose, h6.choose_spec.choose, h6.choose_spec.choose_spec.1,
            h6.choose_spec.choose_spec.2, fun M => ?_⟩
          show (if u.count z < v.count z then 1 else
            if h : ∃ c b, 1 ≤ c ∧ ∀ y, f z y = c * y + b then h.choose else M) = _
          rw [if_neg hz, dif_pos h6]
        · refine Or.inr ⟨(linear_or_big (hf z) (hp z)).resolve_left h6, fun M => ?_⟩
          show (if u.count z < v.count z then 1 else
            if h : ∃ c b, 1 ≤ c ∧ ∀ y, f z y = c * y + b then h.choose else M) = _
          rw [if_neg hz, dif_neg h6]
      show ∀ᶠ x in atTop, wval f u x + 1 ≤ wval f v x
      rcases shift_states (e := fun a => f a 0) (g := g) (k := k) hf h5 hk1 hkz
        (fun a ha => if_pos ha) (fun z hz => if_neg hz) hal with ⟨q, r, h6, h7⟩ | ⟨h6, _⟩ | ⟨_, h7⟩
      · have h8 := hlt 1 le_rfl
        have h9 := h7 1
        refine Eventually.of_forall fun x => ?_
        have h10 := h6 x
        omega
      · obtain ⟨Y, hY⟩ := h6 1
        exact eventually_atTop.2 ⟨Y, hY⟩
      · obtain ⟨Y, hY⟩ := h7 1
        have h8 := hY (max Y 1) (le_max_left _ _)
        have h9 := (hlt (max Y 1) (le_max_right _ _)).le
        exact absurd (h8.trans h9) (Nat.not_succ_le_self _)
  · push_neg at hA
    obtain ⟨a, ha, hda⟩ := hA
    refine Or.inr ⟨2, le_rfl, fun b _ => hbd b, fun B => ?_⟩
    have hdlt : (wpoly p u).natDegree < (wpoly p v).natDegree := by
      rw [wpoly_natDegree, wpoly_natDegree, hdeg]
      have h4 : a ∈ v.diff u := List.count_pos_iff.1 (by rw [List.count_diff]; omega)
      have h5 : (p a).natDegree ∣ ((v.diff u).map fun a => (p a).natDegree).prod :=
        List.dvd_prod (List.mem_map_of_mem h4)
      have h6 := Nat.le_of_dvd (prod_pos_map hd _) h5
      have h7 := hd a
      exact lt_mul_of_one_lt_right hpu (by omega)
    have hlead : 0 < (wpoly p v).leadingCoeff := by
      rw [wpoly_lead hd v hLv]
      exact Finset.prod_pos fun l _ => pow_pos (fac l).2 _
    obtain ⟨N, hN⟩ := mul_le_of_degree hlead hdlt (B : ℝ)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have h6 := hN n hn
    rw [← wpoly_eval hp, ← wpoly_eval hp] at h6
    exact_mod_cast h6

/-- The same for functions that are polynomials for large arguments. -/
theorem pol_levels {u v : List ℕ} (hno : ¬ NatPolyOriented [(u, v)]) {f : ℕ → ℕ → ℕ}
    (hf : ∀ a, StrictMono (f a)) (hp : ∀ a ∈ u ++ v, Pol (f a)) :
    Al (fun x => u.count x < v.count x) u v ∧ ((∀ a, u.count a < v.count a → ∀ y, f a y = y) ∨
      ∃ i ≤ 2, (∀ a, u.count a < v.count a → Bd i (f a)) ∧ Lv i (wval f u) (wval f v)) := by
  rw [onePoly_iff (u, v) id polyOriented_of_nat, not_or] at hno
  obtain ⟨h1, h2⟩ := le_of_not_linear hno.1
  have h3 : ∀ m : ℕ → ℕ, (∀ x, 1 ≤ m x) → (∀ x, u.count x < v.count x → m x = 1) →
      ∀ a, u.count a < v.count a → pre m a u < pre m a v := fun m hm hmA a ha =>
    lt_of_le_of_ne (h2 m hm hmA a) fun h => hno.2 ⟨m, hm, hmA, a, ha, h⟩
  refine ⟨al_of_le h1 h2, ?_⟩
  obtain ⟨N, g, hg, hfg⟩ := exists_polynomial_shift hf (u ++ v) hp
  have hmem : ∀ a, u.count a < v.count a → a ∈ u ++ v := fun a ha =>
    List.mem_append_right _ (List.count_pos_iff.1 (by omega))
  have eu := wval_shift hfg u fun a ha => List.mem_append_left _ ha
  have ev := wval_shift hfg v fun a ha => List.mem_append_right _ ha
  rcases poly_levels h1 h2 h3 (fun a => (hg a).1) fun a => (hg a).2 with h | ⟨i, hi, hb, hl⟩
  · refine Or.inl fun a ha y => ?_
    have h4 := hfg a (hmem a ha) y
    rw [h a ha] at h4
    have h6 := add_le_of_strictMono (hf a) y N
    exact le_antisymm (by omega) (self_le_of_strictMono (hf a) y)
  · refine Or.inr ⟨i, hi, fun a ha => ?_, ?_⟩
    · have h4 := hfg a (hmem a ha)
      match i, hi, hb a ha with
      | 0, _, ⟨B, hB⟩ =>
        refine ⟨B, ev_shift N ?_⟩
        filter_upwards [hB] with x hx
        rw [← h4]
        omega
      | 1, _, ⟨B, hB⟩ =>
        refine ⟨B + 1, ev_shift N ?_⟩
        filter_upwards [hB] with x hx
        rw [← h4, add_mul, one_mul, mul_add]
        omega
      | 2, _, _ => exact (hp a (hmem a ha)).up
    · match i, hi, hl with
      | 0, _, hl =>
        refine ev_shift (P := fun n => wval f u n + 1 ≤ wval f v n) N ?_
        filter_upwards [show ∀ᶠ x in atTop, wval g u x + 1 ≤ wval g v x from hl] with x hx
        rw [← eu, ← ev]
        omega
      | 1, _, hl =>
        intro B
        refine ev_shift (P := fun n => wval f u n + B ≤ wval f v n) N ?_
        filter_upwards [(show ∀ B, ∀ᶠ x in atTop, wval g u x + B ≤ wval g v x from hl) B] with x hx
        rw [← eu, ← ev]
        omega
      | 2, _, hl =>
        intro B
        refine ev_shift (P := fun n => B * wval f u n ≤ wval f v n) N ?_
        filter_upwards [(show ∀ B, ∀ᶠ x in atTop, B * wval g u x ≤ wval g v x from hl) (2 * B),
          eventually_ge_atTop N] with x hx hxN
        rw [← eu, ← ev]
        have h5 : N ≤ wval g u x := hxN.trans (le_wval (fun a => (hg a).1) u x)
        have h6 : B * (wval g u x + N) ≤ B * (2 * wval g u x) := Nat.mul_le_mul_left B (by omega)
        have h7 : B * (2 * wval g u x) = 2 * B * wval g u x := by ring
        omega

end PolyLevels

/-! ## Words with fast letters -/

section States

variable {f : ℕ → ℕ → ℕ}

/-- The state of two suffixes: they are equal after the deletion of letters with polynomials. Either all these
letters have the identity, or they are within a bound and the values differ by a level that belongs to the
bound. -/
def St (f : ℕ → ℕ → ℕ) (j : ℕ) (p q : List ℕ) : Prop :=
  ∃ T : List ℕ, (∀ a ∈ T, Pol (f a)) ∧ del T p = del T q ∧
    ((∀ a ∈ T, ∀ y, f a y = y) ∨ ∃ i ≤ 2, (∀ a ∈ T, Bd i (f a)) ∧ Lv (i + j) (wval f p) (wval f q))

/-- A letter in front of both suffixes that is no polynomial raises the level. -/
theorem St.fast (hF : ∀ a, StrictMono (f a) ∧ (Pol (f a) ∨ Fast (f a))) {z : ℕ} (hz : ¬ Pol (f z)) {p q : List ℕ}
    (h : St f 0 p q) : St f 1 (z :: p) (z :: q) := by
  obtain ⟨T, hT, hd, h⟩ := h
  have hzT : z ∉ T := fun h1 => hz (hT z h1)
  refine ⟨T, hT, ?_, h.imp_right ?_⟩
  · rw [del, del, List.filter_cons_of_pos (by simpa using hzT), List.filter_cons_of_pos (by simpa using hzT)]
    exact congrArg (z :: ·) hd
  · rintro ⟨i, hi, hb, hl⟩
    exact ⟨i, hi, hb, Lv.raise (f := f z) (U := wval f p) (V := wval f q) hi (hF z).1 ((hF z).2.resolve_left hz)
      (le_wval (fun a => (hF a).1) p) hl⟩

/-- Two words of letters with polynomials in front of two suffixes. If no polynomials orient the
rule of the two words after the deletion of the letters of the state, the state passes to the longer
suffixes. -/
theorem St.block (hF : ∀ a, StrictMono (f a) ∧ (Pol (f a) ∨ Fast (f a))) {p q y y' : List ℕ}
    (hy : ∀ a ∈ y ++ y', Pol (f a)) (h : St f 1 p q) :
    (∃ T : List ℕ, (∀ a ∈ T, Pol (f a)) ∧ del T p = del T q ∧ NatPolyOriented [(del T y, del T y')]) ∨
      St f 0 (y ++ p) (y' ++ q) := by
  obtain ⟨T, hT, hd, h⟩ := h
  have hf : ∀ a, StrictMono (f a) := fun a => (hF a).1
  by_cases hno : NatPolyOriented [(del T y, del T y')]
  · exact Or.inl ⟨T, hT, hd, hno⟩
  refine Or.inr ?_
  have hY : ∀ a ∈ del T y ++ del T y', Pol (f a) := fun a ha => hy a (by
    rcases List.mem_append.1 ha with h1 | h1
    · exact List.mem_append_left _ (mem_del.1 h1).1
    · exact List.mem_append_right _ (mem_del.1 h1).1)
  obtain ⟨hal, hlv⟩ := pol_levels hno hf hY
  let A : List ℕ := (del T y').filter fun x => decide ((del T y).count x < (del T y').count x)
  have hA : ∀ x, x ∈ A ↔ (del T y).count x < (del T y').count x := fun x => by
    show x ∈ List.filter _ _ ↔ _
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨List.count_pos_iff.1 (lt_of_le_of_lt (Nat.zero_le _) h1), h1⟩⟩
  have hAp : ∀ a ∈ A, Pol (f a) := fun a ha => hY a (List.mem_append_right _ (List.mem_filter.1 ha).1)
  have hyA : del (T ++ A) y = del (T ++ A) y' := by
    have h1 := hal.filter_eq
    rw [← del_del, ← del_del]
    calc (del T y).filter (fun x => decide (x ∉ A)) =
          (del T y).filter fun x => decide (¬ (del T y).count x < (del T y').count x) :=
          List.filter_congr fun x _ => by rw [decide_eq_decide, hA]
      _ = (del T y').filter fun x => decide (¬ (del T y).count x < (del T y').count x) := h1
      _ = (del T y').filter fun x => decide (x ∉ A) :=
          List.filter_congr fun x _ => by rw [decide_eq_decide, hA]
  have hpA : del (T ++ A) p = del (T ++ A) q := by rw [← del_del, ← del_del, hd]
  have hall : ∀ {P : ℕ → Prop}, (∀ a ∈ T, P a) → (∀ a ∈ A, P a) → ∀ a ∈ T ++ A, P a := fun h1 h2 a ha =>
    (List.mem_append.1 ha).elim (h1 a) (h2 a)
  refine ⟨T ++ A, hall hT hAp, by rw [del_append, del_append, hyA, hpA], ?_⟩
  have hU : ∀ w : List ℕ, ∀ x, x ≤ wval f w x := fun w => le_wval hf w
  have e1 : wval f (y ++ p) = fun x => wval f y (wval f p x) := funext fun x => wval_append f y p x
  have e2 : wval f (y' ++ q) = fun x => wval f y' (wval f q x) := funext fun x => wval_append f y' q x
  rcases h with hid | ⟨i, hi, hb, hl⟩
  · have epq : ∀ x, wval f p x = wval f q x := wval_eq_of_del hid hd
    rcases hlv with h1 | ⟨s, hs, h1, h2⟩
    · exact Or.inl (hall hid fun a ha => h1 a ((hA a).1 ha))
    · refine Or.inr ⟨s, hs, hall (fun a ha => (Bd.of_id (hid a ha)).mono (Nat.zero_le s))
        (fun a ha => h1 a ((hA a).1 ha)), ?_⟩
      have h3 := h2.at (hU q)
      rw [e1, e2, Nat.add_zero]
      have e3 : (fun x => wval f y (wval f p x)) = fun x => wval f (del T y) (wval f q x) :=
        funext fun x => by rw [wval_del hid, epq]
      have e4 : (fun x => wval f y' (wval f q x)) = fun x => wval f (del T y') (wval f q x) :=
        funext fun x => by rw [wval_del hid]
      rw [e3, e4]
      exact h3
  · refine Or.inr ?_
    by_cases hc : ∀ a ∈ A, Bd i (f a)
    · refine ⟨i, hi, hall hb hc, ?_⟩
      have h1 := Lv.al_bd (A := (· ∈ T ++ A)) hF (hall hb hc) (hU p) hl (al_of_del hyA)
      rw [e1, e2, Nat.add_zero]
      exact h1.lower fun x => (hU p x).trans (hU y _)
    · obtain ⟨s, hs, h1, h2⟩ := hlv.resolve_left fun h1 => hc fun a ha =>
        (Bd.of_id (h1 a ((hA a).1 ha))).mono (Nat.zero_le i)
      have his : i ≤ s := by
        by_contra h3
        exact hc fun a ha => (h1 a ((hA a).1 ha)).mono (not_le.1 h3).le
      refine ⟨s, hs, hall (fun a ha => (hb a ha).mono his) (fun a ha => h1 a ((hA a).1 ha)), ?_⟩
      have h3 : del T y = del T (del T y) := by
        rw [del_del]
        refine List.filter_congr fun x _ => ?_
        rw [decide_eq_decide, List.mem_append, or_self]
      have h4 := (Lv.al_bd (A := (· ∈ T)) hF hb (hU p) hl (al_of_del h3)).le
        fun x => (hU p x).trans (hU y _)
      rw [e1, e2, Nat.add_zero]
      exact ((h2.at (hU q)).anti h4).right fun x => wval_del_le hf T y' _

/-- A place at which polynomials orient the two words between two letters that are no polynomials. -/
def Hit (f : ℕ → ℕ → ℕ) (u v : List ℕ) : Prop :=
  ∃ (z : ℕ) (T γ γ' y y' β β' : List ℕ), ¬ Pol (f z) ∧ (∀ a ∈ T, Pol (f a)) ∧ (∀ a ∈ y ++ y', Pol (f a)) ∧
    u = γ ++ z :: (y ++ β) ∧ v = γ' ++ z :: (y' ++ β') ∧ γ.count z = γ'.count z ∧ del T β = del T β' ∧
    NatPolyOriented [(del T y, del T y')]

/-- The two words have such a place, or a state holds behind the first words with polynomials. -/
theorem hit_or_state (hF : ∀ a, StrictMono (f a) ∧ (Pol (f a) ∨ Fast (f a))) {A : ℕ → Prop}
    (hA : ∀ a, A a → Pol (f a)) {u v : List ℕ} (h : Al A u v) : Hit f u v ∨
    ∃ y y' p q, u = y ++ p ∧ v = y' ++ q ∧ (∀ a ∈ y ++ y', Pol (f a)) ∧ St f 1 p q := by
  induction h with
  | nil =>
    exact Or.inr ⟨[], [], [], [], rfl, rfl, fun a ha => absurd ha List.not_mem_nil,
      [], fun a ha => absurd ha List.not_mem_nil, rfl, Or.inl fun a ha => absurd ha List.not_mem_nil⟩
  | @left a u v ha _ ih =>
    rcases ih with ⟨z, T, γ, γ', y, y', β, β', hz, hT, hy, rfl, rfl, h1, h2, h3⟩ | ⟨y, y', p, q, rfl, rfl, hy, h1⟩
    · have hne : a ≠ z := fun h => hz (h ▸ hA a ha)
      exact Or.inl ⟨z, T, a :: γ, γ', y, y', β, β', hz, hT, hy, rfl, rfl, by rw [List.count_cons_of_ne hne, h1], h2, h3⟩
    · refine Or.inr ⟨a :: y, y', p, q, rfl, rfl, fun b hb => ?_, h1⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hA _ ha
      · exact hy b hb
  | @right a u v ha _ ih =>
    rcases ih with ⟨z, T, γ, γ', y, y', β, β', hz, hT, hy, rfl, rfl, h1, h2, h3⟩ | ⟨y, y', p, q, rfl, rfl, hy, h1⟩
    · have hne : a ≠ z := fun h => hz (h ▸ hA a ha)
      exact Or.inl ⟨z, T, γ, a :: γ', y, y', β, β', hz, hT, hy, rfl, rfl, by rw [List.count_cons_of_ne hne, h1], h2, h3⟩
    · refine Or.inr ⟨y, a :: y', p, q, rfl, rfl, fun b hb => ?_, h1⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact hy b (List.mem_append_left _ hb)
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact hA _ ha
        · exact hy b (List.mem_append_right _ hb)
  | @both a u v _ _ ih =>
    rcases ih with ⟨z, T, γ, γ', y, y', β, β', hz, hT, hy, rfl, rfl, h1, h2, h3⟩ | ⟨y, y', p, q, rfl, rfl, hy, h1⟩
    · exact Or.inl ⟨z, T, a :: γ, a :: γ', y, y', β, β', hz, hT, hy, rfl, rfl,
        by rw [List.count_cons, List.count_cons, h1], h2, h3⟩
    · by_cases ha : Pol (f a)
      · refine Or.inr ⟨a :: y, a :: y', p, q, rfl, rfl, fun b hb => ?_, h1⟩
        rcases List.mem_append.1 hb with hb | hb <;> rcases List.mem_cons.1 hb with rfl | hb
        · exact ha
        · exact hy b (List.mem_append_left _ hb)
        · exact ha
        · exact hy b (List.mem_append_right _ hb)
      · rcases h1.block hF hy with ⟨T, hT, h2, h3⟩ | h2
        · exact Or.inl ⟨a, T, [], [], y, y', p, q, ha, hT, hy, rfl, rfl, rfl, h2, h3⟩
        · exact Or.inr ⟨[], [], a :: (y ++ p), a :: (y' ++ q), rfl, rfl, fun b hb => absurd hb List.not_mem_nil,
            h2.fast hF ha⟩

/-- Polynomials for two words extend to the words with suffixes that are equal after the deletion. -/
theorem natPoly_of_front {T y y' β β' : List ℕ} (h : NatPolyOriented [(del T y, del T y')])
    (hβ : del T β = del T β') : NatPolyOriented [(y ++ β, y' ++ β')] := by
  classical
  obtain ⟨p, h1, h2⟩ := h
  let q : ℕ → ℕ[X] := fun a => if a ∈ T then X else p a
  have hq : ∀ a ∈ T, ∀ n : ℕ, (q a).eval n = n := fun a ha n => by
    show (if a ∈ T then X else p a : ℕ[X]).eval n = n
    rw [if_pos ha, eval_X]
  have hq' : ∀ a, a ∉ T → q a = p a := fun a ha => if_neg ha
  have key : ∀ (w : List ℕ) (x : ℕ), wval (fun a n => (q a).eval n) w x = wval (fun a n => (p a).eval n) (del T w) x :=
    fun w x => by
      rw [← wval_del (f := fun a n => (q a).eval n) hq w x]
      exact wval_congr_on (fun a ha n => by
        show (q a).eval n = (p a).eval n
        rw [hq' a (mem_del.1 ha).2]) x
  refine ⟨q, fun a => ?_, fun ρ hρ x => ?_⟩
  · by_cases ha : a ∈ T
    · intro m n hmn
      show (q a).eval m < (q a).eval n
      rwa [hq a ha, hq a ha]
    · rw [hq' a ha]
      exact h1 a
  · rw [List.mem_singleton] at hρ
    subst hρ
    show wval _ (y' ++ β') x < wval _ (y ++ β) x
    rw [wval_append, wval_append, key y', key y, key β', key β, hβ]
    exact h2 _ List.mem_cons_self _

/-- Strict comparison on an unbounded set already forces the one-rule criterion. -/
theorem hit_of_cofinal {u v : List ℕ}
    (hF : ∀ a, StrictMono (f a) ∧ (Pol (f a) ∨ Fast (f a))) (hH : ∀ a, ∃ k, Hgt k (f a))
    (h : ∃ᶠ x in atTop, wval f v x < wval f u x) : NatPolyOriented [(u, v)] ∨ Hit f u v := by
  have hf : ∀ a, StrictMono (f a) := fun a => (hF a).1
  by_cases hlin : LinOriented [(u, v)]
  · exact Or.inl (natPoly_of_linear hlin)
  obtain ⟨h1, h2⟩ := le_of_not_linear hlin
  choose k hk using hH
  have hA : ∀ a, u.count a < v.count a → Pol (f a) := fun a ha => by
    refine (hk a).2.2 ?_
    have h3 := (wval_height hk v).le_of_frequently (wval_height hk u) (h.mono fun _ hx => hx.le)
    have h4 : (v.map k).sum = (u.map k).sum + ((v.diff u).map k).sum := by
      rw [← List.sum_append, ← List.map_append]
      exact ((List.subperm_append_diff_self_of_count_le fun x _ => h1 x).map k).sum_eq.symm
    have h5 : a ∈ v.diff u := List.count_pos_iff.1 (by rw [List.count_diff]; omega)
    have h6 : k a ≤ ((v.diff u).map k).sum := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h5)
    omega
  rcases hit_or_state hF hA (al_of_le h1 h2) with h3 | ⟨y, y', p, q, rfl, rfl, hy, h3⟩
  · exact Or.inr h3
  · rcases h3.block hF hy with ⟨T, _, h4, h5⟩ | ⟨T, _, h4, h5⟩
    · exact Or.inl (natPoly_of_front h5 h4)
    · have h6 : ∀ᶠ x in atTop, wval f (y ++ p) x ≤ wval f (y' ++ q) x := by
        rcases h5 with h5 | ⟨i, _, _, h5⟩
        · exact Eventually.of_forall fun x => (wval_eq_of_del h5 h4 x).le
        · exact h5.le (le_wval hf _)
      obtain ⟨x, hx1, hx2⟩ := (h.and_eventually h6).exists
      exact absurd hx1 (not_lt.2 hx2)

/-- If strictly monotone functions with heights lower the value of `u -> v` for all large arguments,
polynomials orient the rule or the words have a place at which polynomials orient two words. -/
theorem hit_of_eventually {u v : List ℕ}
    (hF : ∀ a, StrictMono (f a) ∧ (Pol (f a) ∨ Fast (f a))) (hH : ∀ a, ∃ k, Hgt k (f a))
    (h : ∀ᶠ x in atTop, wval f v x < wval f u x) : NatPolyOriented [(u, v)] ∨ Hit f u v :=
  hit_of_cofinal hF hH h.frequently

end States

/-! ## One exponential letter -/

section Climb

variable {F : ℕ → ℕ → ℕ} {z d M : ℕ}

theorem wval_pow_le (hF : ∀ a, StrictMono (F a)) {w : List ℕ} (h : ∀ a ∈ w, ∀ x, M ≤ x → F a x ≤ x ^ d) {x : ℕ}
    (hx : M ≤ x) : wval F w x ≤ x ^ d ^ w.length := by
  induction w with
  | nil =>
    show x ≤ x ^ d ^ 0
    rw [pow_zero, pow_one]
  | cons a w ih =>
    have h1 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    calc F a (wval F w x) ≤ wval F w x ^ d := h a List.mem_cons_self _ (hx.trans (le_wval hF w x))
      _ ≤ (x ^ d ^ w.length) ^ d := Nat.pow_le_pow_left h1 d
      _ = x ^ d ^ (a :: w).length := by rw [← pow_mul, List.length_cons, pow_succ]

/-- The letter `z` has the function `M ^ K ^ s` with a large `K`. A difference of one in front of
one place of `z` gives a difference of one in front of each word with the same number of places of `z`. -/
theorem climb (hF : ∀ a, StrictMono (F a)) (hM : 2 ≤ M) (hd : 1 ≤ d) {n : ℕ}
    (hz : ∀ s, F z s = M ^ (d ^ n + 1) ^ s) : ∀ (k : ℕ) (α α' : List ℕ), α.count z = k → α'.count z = k →
    α'.length ≤ n → (∀ a ∈ α', a ≠ z → ∀ x, M ≤ x → F a x ≤ x ^ d) →
    ∀ U V, V + 1 ≤ U → wval F α' (F z V) + 1 ≤ wval F α (F z U) := by
  have step : ∀ δ δ' : List ℕ, z ∉ δ' → δ'.length ≤ n → (∀ a ∈ δ', a ≠ z → ∀ x, M ≤ x → F a x ≤ x ^ d) →
      ∀ U V, V + 1 ≤ U → wval F δ' (F z V) + 1 ≤ wval F δ (F z U) := by
    intro δ δ' hδ hn h U V hUV
    have hV : M ≤ F z V := by
      rw [hz]
      exact Nat.le_self_pow (pow_pos (Nat.succ_pos _) _).ne' M
    have h1 := wval_pow_le hF (fun a ha => h a ha fun hc => hδ (hc ▸ ha)) hV
    have h2 : F z V ^ d ^ δ'.length ≤ F z V ^ d ^ n :=
      Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hd hn)
    have h3 : F z V ^ d ^ n < F z V ^ (d ^ n + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
    have h4 : F z V ^ (d ^ n + 1) = F z (V + 1) := by rw [hz, hz, ← pow_mul, pow_succ]
    have h5 : F z (V + 1) ≤ F z U := (hF z).monotone hUV
    have h6 := le_wval hF δ (F z U)
    omega
  intro k
  induction k with
  | zero =>
    intro α α' _ hα' hn h
    exact step α α' (List.count_eq_zero.1 hα') hn h
  | succ k ih =>
    intro α α' hα hα' hn h U V hUV
    obtain ⟨δ, γ, rfl, hδ⟩ := List.eq_append_cons_of_mem (List.count_pos_iff.1 (by omega) : z ∈ α)
    obtain ⟨δ', γ', rfl, hδ'⟩ := List.eq_append_cons_of_mem (List.count_pos_iff.1 (by omega) : z ∈ α')
    rw [List.count_append, List.count_cons_self, List.count_eq_zero.2 hδ, Nat.zero_add] at hα
    rw [List.count_append, List.count_cons_self, List.count_eq_zero.2 hδ', Nat.zero_add] at hα'
    rw [List.length_append, List.length_cons] at hn
    have h1 := ih γ γ' (Nat.succ_injective hα) (Nat.succ_injective hα') (by omega)
      (fun a ha => h a (List.mem_append_right _ (List.mem_cons_of_mem _ ha))) U V hUV
    rw [wval_append, wval_append]
    exact step δ δ' hδ' (by omega) (fun a ha => h a (List.mem_append_left _ ha)) _ _ h1

end Climb

/-! ## The criterion -/

section Criterion

/-- The condition for an exponential letter `z`: after the deletion of the letters of `T` the two words agree
behind the words `y` and `y'` that follow corresponding places of `z`, and polynomials orient `y -> y'`. -/
def ExpPlace (ρ : List ℕ × List ℕ) : Prop :=
  ∃ (z : ℕ) (T γ γ' y y' β β' : List ℕ), z ∉ T ∧ ρ.1 = γ ++ z :: (y ++ β) ∧ ρ.2 = γ' ++ z :: (y' ++ β') ∧
    γ.count z = γ'.count z ∧ z ∉ y ∧ z ∉ y' ∧ del T β = del T β' ∧ NatPolyOriented [(del T y, del T y')]

theorem expPlace_of_hit {f : ℕ → ℕ → ℕ} {u v : List ℕ} (h : Hit f u v) : ExpPlace (u, v) := by
  obtain ⟨z, T, γ, γ', y, y', β, β', hz, hT, hy, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, T, γ, γ', y, y', β, β', fun h => hz (hT z h), h1, h2, h3,
    fun h => hz (hy z (List.mem_append_left _ h)), fun h => hz (hy z (List.mem_append_right _ h)), h4, h5⟩

/-- The condition gives an exponential interpretation with one letter that is no polynomial. -/
theorem exp_of_place {ρ : List ℕ × List ℕ} (h : ExpPlace ρ) : ∃ (z M K : ℕ) (f : ℕ → ℕ → ℕ) (p : ℕ → ℕ[X]),
    2 ≤ M ∧ 2 ≤ K ∧ (∀ a, StrictMono (f a)) ∧ (f z = fun n => M ^ K ^ n) ∧
    (∀ a, a ≠ z → f a = fun n => (p a).eval n) ∧ ∀ x, wval f ρ.2 x < wval f ρ.1 x := by
  classical
  obtain ⟨u, v⟩ := ρ
  obtain ⟨z, T, γ, γ', y, y', β, β', hzT, hu, hv, hc, hy, hy', hβ, p, hp, hor⟩ := h
  simp only at hu hv
  let q : ℕ → ℕ[X] := fun a => if a ∈ T then X else p a
  have hq : ∀ a ∈ T, ∀ n : ℕ, (q a).eval n = n := fun a ha n => by
    show (if a ∈ T then X else p a : ℕ[X]).eval n = n
    rw [if_pos ha, eval_X]
  have hq' : ∀ a, a ∉ T → q a = p a := fun a ha => if_neg ha
  have hqm : ∀ a, StrictMono fun n => (q a).eval n := fun a => by
    by_cases ha : a ∈ T
    · intro m n hmn
      show (q a).eval m < (q a).eval n
      rwa [hq a ha, hq a ha]
    · rw [hq' a ha]
      exact hp a
  let d : ℕ := (v.map fun a => (q a).natDegree).sum + 1
  let M : ℕ := (v.map fun a => (q a).eval 1).sum + 2
  let K : ℕ := d ^ v.length + 1
  have hd : 1 ≤ d := Nat.succ_pos _
  have hK : 2 ≤ K := Nat.succ_le_succ (Nat.one_le_pow _ _ hd)
  have hM : 2 ≤ M := Nat.le_add_left _ _
  let F : ℕ → ℕ → ℕ := fun a n => if a = z then M ^ K ^ n else (q a).eval n
  have hFz : F z = fun n => M ^ K ^ n := funext fun n => if_pos rfl
  have hFa : ∀ a, a ≠ z → F a = fun n => (q a).eval n := fun a ha => funext fun n => if_neg ha
  have hFm : ∀ a, StrictMono (F a) := fun a => by
    by_cases ha : a = z
    · rw [ha, hFz]
      exact fun m n hmn => Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) hmn)
    · rw [hFa a ha]
      exact hqm a
  have hFT : ∀ a ∈ T, ∀ n, F a n = n := fun a ha n => by
    rw [hFa a fun h => hzT (h ▸ ha)]
    exact hq a ha n
  have key : ∀ w : List ℕ, z ∉ w → ∀ x, wval F w x = wval (fun a n => (p a).eval n) (del T w) x := fun w hw x => by
    rw [← wval_del hFT w x]
    refine wval_congr_on (fun a ha n => ?_) x
    have h1 := mem_del.1 ha
    rw [hFa a fun h => hw (h ▸ h1.1), hq' a h1.2]
  have hbound : ∀ a ∈ γ', a ≠ z → ∀ x, M ≤ x → F a x ≤ x ^ d := fun a ha haz x hx => by
    have hav : a ∈ v := by
      rw [hv]
      exact List.mem_append_left _ ha
    have h1 : (q a).eval 1 ≤ (v.map fun a => (q a).eval 1).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun a => (q a).eval 1) hav)
    have h2 : (q a).natDegree ≤ (v.map fun a => (q a).natDegree).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun a => (q a).natDegree) hav)
    have hx1 : 1 ≤ x := by omega
    rw [hFa a haz]
    calc (q a).eval x ≤ (q a).eval 1 * x ^ (q a).natDegree := eval_le_pow (q a) hx1
      _ ≤ x * x ^ (q a).natDegree := Nat.mul_le_mul_right _ (by omega)
      _ = x ^ ((q a).natDegree + 1) := by rw [pow_succ, mul_comm]
      _ ≤ x ^ d := Nat.pow_le_pow_right hx1 (Nat.succ_le_succ h2)
  refine ⟨z, M, K, F, q, hM, hK, hFm, hFz, hFa, fun x => ?_⟩
  show wval F v x < wval F u x
  have hlen : γ'.length ≤ v.length := by
    rw [hv, List.length_append]
    exact Nat.le_add_right _ _
  have h1 : wval F y' (wval F β' x) + 1 ≤ wval F y (wval F β x) := by
    rw [wval_eq_of_del hFT hβ x, key y' hy', key y hy]
    exact hor _ List.mem_cons_self _
  have h2 := climb hFm hM hd (n := v.length) (fun s => congrFun hFz s) (γ.count z) γ γ' rfl hc.symm hlen hbound _ _ h1
  rw [hu, hv, wval_append, wval_append]
  show wval F γ' (F z (wval F (y' ++ β') x)) < wval F γ (F z (wval F (y ++ β) x))
  rw [wval_append, wval_append]
  exact h2

theorem isExp_double (M K : ℕ) : IsExp fun n => M ^ K ^ n := (IsExp.const M).pow ((IsExp.const K).pow IsExp.id)

theorem exp_of_expPlace {ρ : List ℕ × List ℕ} (h : ExpPlace ρ) : ExpOriented [ρ] := by
  obtain ⟨z, M, K, f, p, _, _, h1, h2, h3, h4⟩ := exp_of_place h
  refine ⟨f, fun a => ⟨h1 a, ?_⟩, fun σ hσ x => ?_⟩
  · by_cases ha : a = z
    · rw [ha, h2]
      exact isExp_double M K
    · rw [h3 a ha]
      exact isExp_poly (p a)
  · rw [List.mem_singleton.1 hσ]
    exact h4 x

/-- An exponential interpretation orients one string rule if and only if polynomials with
natural coefficients orient it or the condition for an exponential letter holds. -/
theorem oneExp_iff (ρ : List ℕ × List ℕ) : ExpOriented [ρ] ↔ NatPolyOriented [ρ] ∨ ExpPlace ρ := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact (hit_of_eventually (u := ρ.1) (v := ρ.2) (fun a => ⟨(hf a).1, pol_or_fast (hf a).2⟩)
      (fun a => height_of_strictMono (hf a).2 (hf a).1)
      (Eventually.of_forall (h ρ List.mem_cons_self))).imp id expPlace_of_hit
  · rintro (h | h)
    · exact exp_of_nat h
    · exact exp_of_expPlace h

/-- The domain of the numbers at least `c`. The same condition holds for each such domain. -/
theorem oneExpFrom_iff (c : ℕ) (ρ : List ℕ × List ℕ) : ExpOrientedFrom c [ρ] ↔ NatPolyOriented [ρ] ∨ ExpPlace ρ := by
  constructor
  · rintro ⟨f, hf, h⟩
    have hc : ∀ a x, c ≤ x → c ≤ f a x := fun a => (hf a).2.2
    have hcut : ∀ a, ∀ᶠ n in atTop, f a n = cutId c f a n := fun a =>
      eventually_atTop.2 ⟨c, fun n hn => (if_neg (not_lt.2 hn)).symm⟩
    have hm : ∀ a, StrictMono (cutId c f a) := fun a x y hxy => by
      show (if x < c then x else f a x) < if y < c then y else f a y
      by_cases hx : x < c
      · by_cases hy : y < c
        · rw [if_pos hx, if_pos hy]
          exact hxy
        · rw [if_pos hx, if_neg hy]
          exact hx.trans_le (hc a y (not_lt.1 hy))
      · have hy : ¬ y < c := fun hy => hx (hxy.trans hy)
        rw [if_neg hx, if_neg hy]
        exact (hf a).2.1 x y (not_lt.1 hx) hxy
    refine (hit_of_eventually (f := cutId c f) (u := ρ.1) (v := ρ.2)
      (fun a => ⟨hm a, (pol_or_fast (hf a).1).imp (fun h1 => h1.congr (hcut a)) fun h1 => h1.congr (hcut a)⟩)
      (fun a => ?_) ?_).imp id expPlace_of_hit
    · rcases height_of_isExp (hf a).1 with ⟨e, N, hN⟩ | ⟨k, hk⟩
      · have h1 := (hf a).2.1 (max N c) (max N c + 1) (le_max_right _ _) (Nat.lt_succ_self _)
        rw [hN _ (le_max_left N c), hN _ ((le_max_left N c).trans (Nat.le_succ _))] at h1
        exact absurd h1 (lt_irrefl _)
      · exact ⟨k, hk.congr (hcut a)⟩
    · refine eventually_atTop.2 ⟨c, fun x hx => ?_⟩
      rw [(wval_cutId hc ρ.2 hx).2, (wval_cutId hc ρ.1 hx).2]
      exact h ρ List.mem_cons_self x hx
  · rintro (h | h)
    · exact expFrom_of_nat c h
    · obtain ⟨f, hf, h1⟩ := exp_of_expPlace h
      exact ⟨f, fun a => ⟨(hf a).2, fun _ _ _ hxy => (hf a).1 hxy,
        fun x hx => hx.trans (self_le_of_strictMono (hf a).1 x)⟩, fun σ hσ x _ => h1 σ hσ x⟩

end Criterion

/-! ## The decision -/

section ExpDecision

/-- All ways to write a word as a product of two words. -/
def cuts (l : List ℕ) : List (List ℕ × List ℕ) := (List.range (l.length + 1)).map fun i => (l.take i, l.drop i)

theorem mem_cuts {l a b : List ℕ} : (a, b) ∈ cuts l ↔ l = a ++ b := by
  rw [cuts, List.mem_map]
  constructor
  · rintro ⟨i, _, h⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← h1, ← h2, List.take_append_drop]
  · rintro rfl
    exact ⟨a.length, List.mem_range.2 (by rw [List.length_append]; omega),
      Prod.ext (List.take_left' rfl) (List.drop_left' rfl)⟩

/-- The search for a place of an exponential letter. -/
def searchPlace (ρ : List ℕ × List ℕ) : Bool :=
  ρ.1.any fun z => (ρ.1 ++ ρ.2).sublists.any fun T => (cuts ρ.1).any fun c => (cuts ρ.2).any fun c' =>
    decide (z ∉ T ∧ [z] = c.2.take 1 ∧ [z] = c'.2.take 1 ∧ c.1.count z = c'.1.count z) &&
      (cuts c.2.tail).any fun e => (cuts c'.2.tail).any fun e' =>
        decide (z ∉ e.1 ∧ z ∉ e'.1 ∧ del T e.2 = del T e'.2) && decidePoly (del T e.1, del T e'.1)

/-- The decision for one rule and exponential interpretations. -/
def decideExp (ρ : List ℕ × List ℕ) : Bool := decidePoly ρ || searchPlace ρ

theorem eq_cons_of_take {z : ℕ} {r : List ℕ} (h : [z] = r.take 1) : ∃ s, r = z :: s := by
  cases r with
  | nil => exact absurd h (List.cons_ne_nil _ _)
  | cons a s => exact ⟨s, by rw [(List.cons.inj h).1]⟩

/-- The search finds a place if and only if the condition for an exponential letter holds. -/
theorem searchPlace_iff (ρ : List ℕ × List ℕ) : searchPlace ρ = true ↔ ExpPlace ρ := by
  have hdec : ∀ σ : List ℕ × List ℕ, decidePoly σ = true ↔ NatPolyOriented [σ] := fun σ =>
    decide_onePoly σ id polyOriented_of_nat
  unfold searchPlace
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, hdec]
  constructor
  · rintro ⟨z, _, T, _, ⟨γ, r⟩, h1, ⟨γ', r'⟩, h2, ⟨h3, h4, h5, h6⟩, ⟨y, β⟩, h7, ⟨y', β'⟩, h8, ⟨h9, h10, h11⟩, h12⟩
    obtain ⟨s, rfl⟩ := eq_cons_of_take h4
    obtain ⟨s', rfl⟩ := eq_cons_of_take h5
    have h13 : s = y ++ β := mem_cuts.1 h7
    have h14 : s' = y' ++ β' := mem_cuts.1 h8
    subst h13 h14
    exact ⟨z, T, γ, γ', y, y', β, β', h3, mem_cuts.1 h1, mem_cuts.1 h2, h6, h9, h10, h11, h12⟩
  · rintro ⟨z, T, γ, γ', y, y', β, β', h3, h1, h2, h6, h9, h10, h11, h12⟩
    let R : List ℕ := (ρ.1 ++ ρ.2).filter fun x => decide (x ∈ T)
    have hR : ∀ w : List ℕ, (∀ x ∈ w, x ∈ ρ.1 ++ ρ.2) → del R w = del T w := fun w hw =>
      List.filter_congr fun x hx => by
        rw [decide_eq_decide, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h h' => h ⟨hw x hx, h'⟩, fun h h' => h h'.2⟩
    have hu : ∀ x, x ∈ y ∨ x ∈ β → x ∈ ρ.1 ++ ρ.2 := fun x hx => by
      rw [h1]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append.2 hx)))
    have hv : ∀ x, x ∈ y' ∨ x ∈ β' → x ∈ ρ.1 ++ ρ.2 := fun x hx => by
      rw [h2]
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append.2 hx)))
    refine ⟨z, ?_, R, List.mem_sublists.2 List.filter_sublist, (γ, z :: (y ++ β)), mem_cuts.2 h1,
      (γ', z :: (y' ++ β')), mem_cuts.2 h2, ⟨fun h => h3 ?_, rfl, rfl, h6⟩, (y, β), mem_cuts.2 rfl,
      (y', β'), mem_cuts.2 rfl, ⟨h9, h10, ?_⟩, ?_⟩
    · rw [h1]
      exact List.mem_append_right _ List.mem_cons_self
    · have h := (List.mem_filter.1 h).2
      rwa [decide_eq_true_eq] at h
    · show del R β = del R β'
      rw [hR β fun x hx => hu x (Or.inr hx), hR β' fun x hx => hv x (Or.inr hx), h11]
    · show NatPolyOriented [(del R y, del R y')]
      rwa [hR y fun x hx => hu x (Or.inl hx), hR y' fun x hx => hv x (Or.inl hx)]

/-- The function `decideExp` decides if an exponential interpretation orients one string rewriting
rule. -/
theorem decide_oneExp (ρ : List ℕ × List ℕ) : decideExp ρ = true ↔ ExpOriented [ρ] := by
  rw [oneExp_iff, decideExp, Bool.or_eq_true, searchPlace_iff, decide_onePoly ρ id polyOriented_of_nat]

end ExpDecision

/-- The starting value is arbitrary. The algorithm receives only the two words. -/
theorem decide_oneExpFrom (c : ℕ) (r : List ℕ × List ℕ) :
    decideExp r = true ↔ ExpOrientedFrom c [r] := by
  rw [decide_oneExp, oneExp_iff, oneExpFrom_iff]

/-- A choice of starting value has no effect for one string rule. -/
theorem decide_oneExp_some (r : List ℕ × List ℕ) :
    decideExp r = true ↔ ∃ c, ExpOrientedFrom c [r] :=
  ⟨fun h => ⟨0, (decide_oneExpFrom 0 r).mp h⟩, by
    rintro ⟨c,hc⟩
    exact (decide_oneExpFrom c r).mpr hc⟩

/-- The same positive instances work on every tail. -/
theorem decide_oneExp_all (r : List ℕ × List ℕ) :
    decideExp r = true ↔ ∀ c, ExpOrientedFrom c [r] :=
  ⟨fun h c => (decide_oneExpFrom c r).mp h, fun h => (decide_oneExpFrom 0 r).mpr (h 0)⟩

end ObservationBoundary.Meta.MatrixTermination
