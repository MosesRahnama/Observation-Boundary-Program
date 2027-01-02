/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelExponentLower
import ObservationBoundary.Meta.MatrixTermination.LevelModels

set_option autoImplicit false

/-! # Attaining the exponent and weight bounds with natural entries -/

namespace ObservationBoundary.Meta.MatrixTermination.Levels
open Automaton Matrix

namespace ExponentModel

abbrev Mat (D : ℕ) := Matrix (St 1 D) (St 1 D) ℕ

variable {D : ℕ}

def edge : Mat D := un (qs 0) fs
def arm (j : Fin D) : Mat D := un (qs 0) (gs j)
def gate : Mat D := un (qs 0) (qs 0) + un fs fs
def shift (t : ℕ) : Mat D := 1 + t • edge
def grow : Mat D := 1 + 2 • un fs fs
def branch (t : ℕ) (j : Fin D) : Mat D := un (gs j) (gs j) + (t + 2) • un (gs j) fs
def left (j : Fin D) : Mat D := 1 + arm j + edge
def right (t : ℕ) (j : Fin D) : Mat D := 1 + branch t j + edge

theorem unit_mul (a b c d : St 1 D) :
    (un a b : Mat D) * un c d = if b = c then un a d else 0 := by
  split
  · subst c; exact un_mul_same _ _ _
  · exact un_mul_ne ‹b ≠ c›

theorem ee : (edge : Mat D) * edge = 0 := by simp [edge, unit_mul, qs, fs]
theorem exg : (edge : Mat D) * un fs fs = edge := un_mul_same _ _ _
theorem gxe : (un fs fs : Mat D) * edge = 0 := by simp [edge, unit_mul, qs, fs]

theorem ke : (gate : Mat D) * edge = edge := by simp [gate, edge, add_mul, unit_mul, qs, fs]
theorem ek : (edge : Mat D) * gate = edge := by simp [gate, edge, mul_add, unit_mul, qs, fs]
theorem kk : (gate : Mat D) * gate = gate := by
  simp [gate, mul_add, add_mul, unit_mul, qs, fs]

theorem ks (j : Fin D) : gate * arm j = arm j := by simp [gate, arm, add_mul, unit_mul, qs, fs, gs]
theorem sk (j : Fin D) : arm j * gate = 0 := by simp [gate, arm, mul_add, unit_mul, qs, fs, gs]
theorem ss (j k : Fin D) : arm j * arm k = 0 := by simp [arm, unit_mul, qs, gs]
theorem es (j : Fin D) : edge * arm j = 0 := by simp [arm, edge, unit_mul, qs, gs, fs]
theorem se (j : Fin D) : arm j * edge = 0 := by simp [arm, edge, unit_mul, qs, gs, fs]

theorem kn (t : ℕ) (j : Fin D) : gate * branch t j = 0 := by
  simp only [gate, branch, mul_add, add_mul, mul_smul_comm, unit_mul]
  simp [qs, fs, gs]
theorem ns (t : ℕ) (j k : Fin D) : branch t j * arm k = 0 := by
  simp only [arm, branch, add_mul, smul_mul_assoc, unit_mul]
  simp [qs, fs, gs]
theorem sn (t : ℕ) (j : Fin D) : arm j * branch t j = arm j + (t+2) • edge := by
  simp only [arm, branch, edge, mul_add, mul_smul_comm, unit_mul]
  simp [qs, fs, gs]
theorem sn_zero (t : ℕ) {j k : Fin D} (h : j ≠ k) : arm j * branch t k = 0 := by
  simp only [arm, branch, mul_add, mul_smul_comm, unit_mul]
  simp [gs, h]
theorem en (t : ℕ) (j : Fin D) : edge * branch t j = 0 := by
  simp only [edge, branch, mul_add, mul_smul_comm, unit_mul]
  simp [fs, gs]
theorem ne (t : ℕ) (j : Fin D) : branch t j * edge = 0 := by
  simp only [edge, branch, add_mul, smul_mul_assoc, unit_mul]
  simp [qs, fs, gs]
theorem nn (t : ℕ) (j : Fin D) : branch t j * branch t j = branch t j := by
  simp only [branch, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, unit_mul]
  simp [fs, gs]

theorem shift_pow (t n : ℕ) : (shift t : Mat D)^n = 1 + (n*t) • edge := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, shift]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ee, smul_zero, add_zero]
    module

theorem right_pow (t n : ℕ) (j : Fin D) :
    (right t j)^n = 1 + (2^n-1) • branch t j + n • edge := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨u, hu⟩ : ∃ u, 2^n = u + 1 := ⟨2^n-1, by have := Nat.one_le_two_pow (n := n); omega⟩
    have hu' : 2^(n+1) - 1 = 2*u+1 := by rw [pow_succ, hu]; omega
    rw [pow_succ, ih, hu', hu, Nat.add_sub_cancel, right]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, nn, ne, en, ee, smul_zero, add_zero]
    module

theorem pump_product (t : ℕ) (j : Fin D) :
    left j * (right t j)^(D+1) =
      1 + (2^(D+1)-1) • branch t j + 2^(D+1) • arm j + pumpCost D t • edge := by
  obtain ⟨u, hu⟩ : ∃ u, 2^(D+1) = u + 1 :=
    ⟨2^(D+1)-1, by have := Nat.one_le_two_pow (n := D+1); omega⟩
  rw [right_pow, pumpCost, unitCost, hu, Nat.add_sub_cancel, left]
  simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, sn, se, en, ee, add_zero]
  module

/-- The gadget alphabet uses the same numbering as the system. -/
def lettersAt (D t y : ℕ) : Mat D :=
  if y = 0 then shift t else if y = 1 then grow else if y = 2 then gate
  else if h : (y-5)/2 < D then
    if (y-5)%2=0 then left ⟨(y-5)/2,h⟩ else right t ⟨(y-5)/2,h⟩
  else 1

theorem read_left (t : ℕ) (j : Fin D) : lettersAt D t (aS j) = left j := by
  unfold lettersAt
  rw [if_neg (by unfold aS; omega), if_neg (by unfold aS; omega), if_neg (by unfold aS; omega),
    dif_pos (show (aS j - 5) / 2 < D by unfold aS; omega), if_pos (by unfold aS; omega)]
  exact congrArg left (Fin.ext (by simp only [aS]; omega))

theorem read_right (t : ℕ) (j : Fin D) : lettersAt D t (vS j) = right t j := by
  unfold lettersAt
  rw [if_neg (by unfold vS; omega), if_neg (by unfold vS; omega), if_neg (by unfold vS; omega),
    dif_pos (show (vS j - 5) / 2 < D by unfold vS; omega), if_neg (by unfold vS; omega)]
  exact congrArg (right t) (Fin.ext (by simp only [vS]; omega))

theorem letter_loops (D t y : ℕ) :
    1 ≤ lettersAt D t y (qs 0) (qs 0) ∧ 1 ≤ lettersAt D t y fs fs := by
  have one (P : Mat D) : 1 ≤ (1 + P) (qs 0) (qs 0) ∧ 1 ≤ (1 + P) fs fs := by
    simp only [Matrix.add_apply, Matrix.one_apply_eq]
    exact ⟨le_self_add, le_self_add⟩
  unfold lettersAt
  split_ifs
  · exact one _
  · exact one _
  · simp [gate, Matrix.add_apply, un_apply, qs, fs]
  · rw [left, add_assoc]; exact one _
  · rw [right, add_assoc]; exact one _
  · simp

variable {t : ℕ}

/-- Product of a list of gadget words. -/
def word (D t : ℕ) (l : List ℕ) := wm (lettersAt D t) (l.flatMap (pump D))

theorem word_cons (t : ℕ) (j : Fin D) (l : List ℕ) :
    word D t (j.val :: l) =
      (1 + (2^(D+1)-1) • branch t j + 2^(D+1) • arm j + pumpCost D t • edge) * word D t l := by
  rw [word, List.flatMap_cons, wm_append, pump, wm_cons, wm_replicate, read_left, read_right, pump_product]
  rfl

theorem edge_word {l : List ℕ} (hl : ∀ x ∈ l, x < D) :
    edge * word D t l = edge := by
  induction l with
  | nil => simp [word, wm_nil]
  | cons j l ih =>
    let h : Fin D := ⟨j,hl j List.mem_cons_self⟩
    rw [word_cons t h, ← mul_assoc]
    simp only [mul_add, mul_one, mul_smul_comm, en, es, ee, smul_zero, add_zero]
    exact ih (fun _ hx => hl _ (List.mem_cons_of_mem _ hx))

theorem arm_word (j : Fin D) {l : List ℕ} (hl : ∀ x ∈ l, x < D) (hj : j.val ∉ l) :
    arm j * word D t l = arm j := by
  induction l with
  | nil => simp [word, wm_nil]
  | cons k l ih =>
    let p : Fin D := ⟨k,hl k List.mem_cons_self⟩
    have h : j ≠ p := fun he => hj (by rw [he]; exact List.mem_cons_self)
    rw [word_cons t p, ← mul_assoc]
    simp only [mul_add, mul_one, mul_smul_comm, sn_zero _ h, ss, se, smul_zero, add_zero]
    exact ih (fun _ hx => hl _ (List.mem_cons_of_mem _ hx))
      (fun hj' => hj (List.mem_cons_of_mem _ hj'))

/-- Each gadget contributes once. An omitted gadget contributes no transition to its state. -/
theorem word_product {l : List ℕ} (hl : ∀ x ∈ l, x < D) (hd : l.Nodup) :
    gate * word D t l * gate = gate + (l.length * pumpCost D t) • edge ∧
    gate * word D t l * edge = edge ∧
    ∀ j : Fin D, j.val ∉ l → gate * word D t l * branch t j = 0 := by
  induction l with
  | nil =>
    simp only [word, List.flatMap_nil, wm_nil, mul_one, kk, ke, kn,
      List.length_nil, zero_mul, zero_smul, add_zero]
    simp
  | cons k l ih =>
    let p : Fin D := ⟨k,hl k List.mem_cons_self⟩
    have ht : ∀ x ∈ l, x < D := fun x hx => hl _ (List.mem_cons_of_mem _ hx)
    obtain ⟨hp, he, hn⟩ := ih ht (List.nodup_cons.mp hd).2
    have h : gate * word D t (k :: l) =
        gate * word D t l + 2^(D+1) • arm p + pumpCost D t • edge := by
      rw [word_cons t p, ← mul_assoc]
      simp only [mul_add, mul_one, mul_smul_comm, kn, ks, ke, smul_zero, add_zero,
        add_mul, smul_mul_assoc, edge_word ht, arm_word p ht (List.nodup_cons.mp hd).1]
    rw [h]
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · rw [List.length_cons, Nat.succ_mul l.length, add_smul]
      simp only [add_mul, smul_mul_assoc, sk, ek, hp, smul_zero, zero_add, add_assoc]
    · simp only [add_mul, smul_mul_assoc, se, ee, he, smul_zero, add_zero]
    · have hne : p ≠ j := fun h0 => hj (by rw [← h0]; exact List.mem_cons_self)
      simp only [add_mul, smul_mul_assoc, sn_zero _ hne, en, smul_zero,
        hn j (fun h0 => hj (List.mem_cons_of_mem _ h0)), add_zero]

/-- The preliminary word contributes three copies of the selected weight. -/
theorem fence_prod (t : ℕ) (j : Fin D) :
    let G := wm (lettersAt D t) (fence D j)
    edge * G = edge ∧ G * edge = edge ∧ G * branch t j = 0 := by
  let l := (List.range D).filter (· ≠ j.val)
  have hl : ∀ x ∈ l, x < D := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
  have hj : j.val ∉ l := by simp [l]
  have hd : l.Nodup := List.nodup_range.filter _
  have hm : wm (lettersAt D t) (fence D j) =
      gate * word D t l + (3*t) • (edge : Mat D) := by
    have ho : lettersAt D t 0 = shift t := rfl
    have hk : lettersAt D t 2 = gate := rfl
    have front : shift t * (gate * (shift t * (shift t : Mat D))) = gate + (3*t) • edge := by
      simp only [shift, mul_add, add_mul, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, ee, ek, ke, smul_zero, add_zero]
      module
    rw [fence, wm_cons, wm_cons, wm_cons, wm_cons, ho, hk]
    change shift t * (gate * (shift t * (shift t * word D t l))) = _
    rw [← mul_assoc (shift t) (shift t), ← mul_assoc gate, ← mul_assoc, front, add_mul,
      smul_mul_assoc, edge_word hl]
  have hh := word_product (t := t) hl hd
  dsimp only
  rw [hm]
  simp only [add_mul, mul_add, ← mul_assoc edge gate, ek, mul_smul_comm, smul_mul_assoc, ee,
    smul_zero, add_zero, edge_word hl, hh.2.1, hh.2.2 j hj, en, and_self]

theorem falls_edge {P Z : Mat D} {n : ℕ} (hn : 0 < n) :
    Falls (qs 0) fs (P + Z + n • edge) P := by
  constructor
  · intro x y
    rw [Matrix.add_apply, Matrix.add_apply]
    exact le_self_add.trans le_self_add
  · rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply]
    have he : (edge : Mat D) (qs 0) fs = 1 := by simp [edge, un_apply]
    rw [he, smul_eq_mul, mul_one]
    omega

theorem falls_more {P : Mat D} {m n : ℕ} (h : m < n) :
    Falls (qs 0) fs (P + n • edge) (P + m • edge) := by
  have eq : P + n • edge = P + m • edge + 0 + (n-m) • edge := by
    rw [add_zero, add_assoc, ← add_smul, Nat.add_sub_of_le h.le]
  rw [eq]
  exact falls_edge (Nat.sub_pos_of_lt h)

theorem falls_gadget (t : ℕ) (j : Fin D) :
    left j * right t j = shift t * (right t j * (left j * left j)) + edge := by
  have h1 : left j * left j = 1 + 2 • arm j + 2 • edge := by
    simp only [left, add_mul, mul_add, one_mul, mul_one, ss, se, es, ee, add_zero]
    module
  have h2 : right t j * (left j * left j) = 1 + branch t j + 2 • arm j + 3 • edge := by
    rw [h1]
    simp only [right, add_mul, mul_add, one_mul, mul_one, mul_smul_comm, ns, ne, es, ee, add_zero]
    module
  rw [h2]
  simp only [left, right, shift, add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
    sn, en, se, ee, es, smul_zero, add_zero]
  module

theorem falls_fence (ht : 3 ≤ t) (j : Fin D) :
    Falls (qs 0) fs (shift t * wm (lettersAt D t) (fence D j))
      (wm (lettersAt D t) (fence D j) * (right t j * right t j)) := by
  obtain ⟨h1,h2,h3⟩ := fence_prod t j
  rw [shift, add_mul, one_mul, smul_mul_assoc, h1, ← mul_assoc _ (right t j)]
  simp only [right, mul_add, add_mul, mul_one, h3, h2, en, ee, add_zero]
  simpa only [two_smul, add_assoc] using
    (falls_more (P := wm (lettersAt D t) (fence D j)) (show 2 < t from ht))

theorem orient {N : ℕ} (ht : 0 < t) (hD : 0 < D → 3 ≤ t)
    (hN : D * pumpCost D t < N * t) :
    ∀ r ∈ stSAt D N,
      Falls (qs 0) fs (wm (lettersAt D t) r.1) (wm (lettersAt D t) r.2) := by
  intro r hr
  have ho : lettersAt D t 0 = shift t := rfl
  have hg : lettersAt D t 1 = grow := rfl
  have hk : lettersAt D t 2 = gate := rfl
  have h2 : shift t * (shift t : Mat D) = 1 + (2*t) • edge := by
    rw [← pow_two, shift_pow]
  rcases stS_cases hr with rfl | rfl | rfl | rfl | ⟨j,hj,rfl | rfl | rfl | rfl⟩
  · simp only [wm_cons, wm_nil, mul_one, ho]
    simpa only [shift, add_zero] using falls_edge (P := (1 : Mat D)) (Z := 0) ht
  · simp only [wm_cons, wm_nil, mul_one, ho, hg, h2]
    have a : shift t * (grow : Mat D) = grow + (3*t) • edge := by
      simp only [shift, grow, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, exg]
      module
    have b : (grow : Mat D) * (1 + (2*t) • edge) = grow + (2*t) • edge := by
      simp only [grow, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, gxe, smul_zero, add_zero]
    rw [a,b]
    exact falls_more (by omega)
  · simp only [wm_cons, wm_nil, mul_one, ho, hk]
    rw [← mul_assoc,h2]
    simp only [shift, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, ek, ke]
    exact falls_more (by omega)
  · have rightSide :
        wm (lettersAt D t) (2 :: (pumps D ++ [2])) = gate + (D * pumpCost D t) • edge := by
      rw [wm_cons, wm_append, wm_cons, wm_nil, mul_one, hk, ← mul_assoc]
      simpa only [List.length_range, word, pumps] using
        (word_product (t := t) (l := List.range D) (fun _ h => List.mem_range.mp h) List.nodup_range).1
    have leftSide : wm (lettersAt D t) (2 :: List.replicate N 0) = gate + (N*t) • edge := by
      rw [wm_cons, wm_replicate, ho, hk, shift_pow, mul_add, mul_one, mul_smul_comm, ke]
    rw [leftSide,rightSide]
    exact falls_more hN
  · let p : Fin D := ⟨j,hj⟩
    simp only [wm_cons, wm_nil, mul_one]
    rw [read_left t p, left]
    simpa only [one_smul] using falls_edge (P := (1 : Mat D)) (Z := arm p) (n := 1) one_pos
  · let p : Fin D := ⟨j,hj⟩
    simp only [wm_cons, wm_nil, mul_one]
    rw [read_right t p, right]
    simpa only [one_smul] using falls_edge (P := (1 : Mat D)) (Z := branch t p) (n := 1) one_pos
  · let p : Fin D := ⟨j,hj⟩
    simp only [wm_cons, wm_nil, mul_one, ho]
    rw [read_left t p, read_right t p, falls_gadget]
    simpa only [one_smul,add_zero] using falls_edge
      (P := shift t * (right t p * (left p * left p))) (Z := 0) (n := 1) one_pos
  · let p : Fin D := ⟨j,hj⟩
    rw [wm_cons,wm_append,wm_cons,wm_cons,wm_nil,mul_one,ho,read_right t p]
    exact falls_fence (hD (by omega)) p

end ExponentModel

open ExponentModel in
/-- A model attaining the prescribed entry with the minimum number of states. -/
theorem weighted_model {D N t : ℕ} (ht : 0 < t) (hD : 0 < D → 3 ≤ t)
    (hN : D * pumpCost D t < N * t) :
    ∃ (A : ℕ → Matrix (Fin (D+2)) (Fin (D+2)) ℕ) (i f : Fin (D+2)),
      i ≠ f ∧ A 0 i f = t ∧ Compatible A i f (stSAt D N) := by
  let e : Fin (D+2) ≃ St 1 D := (Fintype.equivFinOfCardEq (by rw [card_St]; omega)).symm
  let M := lettersAt D t
  have key : ∀ w, matW (fun y => (M y).submatrix e e) w = (wm M w).submatrix e e :=
    fun w => wm_reindex e M w
  have hr := orient ht hD hN
  refine ⟨fun y => (M y).submatrix e e, e.symm (qs 0), e.symm fs, ?_, ?_,
    fun x => ?_, fun x => ?_, fun r h x y => ?_, fun r h => ?_⟩
  · exact fun h => by have := e.symm.injective h; simp [qs,fs] at this
  · change M 0 (e (e.symm (qs 0))) (e (e.symm fs)) = t
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change (ExponentModel.shift t : Mat D) (qs 0) fs = t
    rw [ExponentModel.shift, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne (by simp [qs, fs]),
      zero_add, edge, un_apply, if_pos ⟨rfl, rfl⟩, smul_eq_mul, mul_one]
  · rw [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact (letter_loops D t x).1
  · rw [Matrix.submatrix_apply, Equiv.apply_symm_apply]
    exact (letter_loops D t x).2
  · rw [key,key]
    exact (hr r h).1 _ _
  · rw [key,key,Matrix.submatrix_apply,Matrix.submatrix_apply,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact (hr r h).2

end ObservationBoundary.Meta.MatrixTermination.Levels
