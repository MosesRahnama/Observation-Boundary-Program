/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.RunWords
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Finite.Prod
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

/-!
# A finite set of cells for a run that ends

A run that ends after `T` steps has finitely many cells. The letters of `RunWords.lean` are partial functions on
them. A cell `lam j` stands for the first `j` letters of the start word, the cells `row j i` hold these letters,
and the cells `run i` are the steps of the run. For each equation of the system the two sides are the same
partial function, and the two words `probe v 5` and `probe v 6` lead to a cell that the last letter separates.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## Finite systems of cells -/

/-- The partial function of a word. -/
def pathC {C : Type} (mv : ℕ → C → Option C) : List ℕ → C → Option C
  | [], c => some c
  | s :: w, c => (mv s c).bind (pathC mv w)

theorem opt_bind_self {α : Type} (o : Option α) : o.bind some = o := by
  cases o <;> rfl

theorem pathC_append {C : Type} (mv : ℕ → C → Option C) (u v : List ℕ) (c : C) :
    pathC mv (u ++ v) c = (pathC mv u c).bind (pathC mv v) := by
  induction u generalizing c with
  | nil => rfl
  | cons s u ih =>
    show (mv s c).bind (pathC mv (u ++ v)) = ((mv s c).bind (pathC mv u)).bind (pathC mv v)
    cases mv s c with
    | none => rfl
    | some d => exact ih d

/-- A finite set of cells with a partial function for each letter, a start cell and a set of marked cells. -/
structure CellSys where
  C : Type
  finite : Finite C
  mv : ℕ → C → Option C
  start : C
  good : C → Prop

namespace CellSys

variable (S : CellSys)

/-- The partial function of a word on the cells. -/
def path (w : List ℕ) : S.C → Option S.C := pathC S.mv w

/-- The value is a marked cell. -/
def At (o : Option S.C) : Prop := ∃ c, o = some c ∧ S.good c

end CellSys

/-- The word has no start letter and no last letter. -/
def Ord (w : List ℕ) : Prop := ∀ s ∈ w, s ≠ 2 ∧ s ≠ 5 ∧ s ≠ 6

/-- Two words have the same reading on the cells. The letter `2` reads the start cell, the letter `5` reads the
marked cells, and the letter `6` reads no cell. -/
inductive CellSys.Same (S : CellSys) : List ℕ → List ℕ → Prop
  | ord {u v : List ℕ} (hu : Ord u) (hv : Ord v) (hu' : u ≠ []) (hv' : v ≠ [])
      (h : ∀ c, S.path u c = S.path v c) : S.Same u v
  | start {u v : List ℕ} (hu : Ord u) (hv : Ord v) (h : S.path u S.start = S.path v S.start) :
      S.Same (2 :: u) (2 :: v)
  | last {u v : List ℕ} {b b' : ℕ} (hu : Ord u) (hv : Ord v) (hb : b = 5 ∨ b = 6) (hb' : b' = 5 ∨ b' = 6)
      (h : ∀ c, (b = 5 ∧ S.At (S.path u c)) ↔ (b' = 5 ∧ S.At (S.path v c))) : S.Same (u ++ [b]) (v ++ [b'])

theorem CellSys.Same.symm {S : CellSys} {u v : List ℕ} (h : S.Same u v) : S.Same v u := by
  cases h with
  | ord hu hv hu' hv' h => exact .ord hv hu hv' hu' fun c => (h c).symm
  | start hu hv h => exact .start hv hu h.symm
  | last hu hv hb hb' h => exact .last hv hu hb' hb fun c => (h c).symm

/-! ## The cells of a run -/

/-- The cells. -/
inductive Cell
  | lam (j : ℕ)
  | row (j i : ℕ)
  | run (i : ℕ)
  deriving DecidableEq

section Run

variable {Q A : Type} (M : QueueMachine Q A) (nq : Q → ℕ) (nm : A → ℕ) (q₀ : Q) (w : List A) (T : ℕ)

/-- The partial function of a letter on the cells of the run with the start word `w` and `T` steps. -/
def cmv (s : ℕ) : Cell → Option Cell
  | .lam j =>
    if s = 1 then (if j ≤ T then some (.row j j) else none)
    else if s = 3 then some (.row j 0)
    else if (w[j]?).map (fun a => loadT (nm a)) = some s then some (.lam (j + 1)) else none
  | .row j i =>
    if s = 0 then (if i + 1 ≤ T then some (.row j (i + 1)) else none)
    else if s = 4 then (if j = w.length then some (.run i) else none)
    else if (w[j]?).map (fun a => loadT (nm a)) = some s then some (.row (j + 1) i)
    else if i < j ∧ (w[i]?).map (fun a => letterT (nm a)) = some s then some (.row j i) else none
  | .run i =>
    if s = 0 then (if i + 1 ≤ T then some (.run (i + 1)) else none)
    else if s = 1 then
      (if i + (M.run (q₀, w) i).2.length ≤ T then some (.run (i + (M.run (q₀, w) i).2.length)) else none)
    else if stateT (nq (M.run (q₀, w) i).1) = s ∨ ((M.run (q₀, w) i).2.head?).map (fun a => letterT (nm a)) = some s then
      some (.run i) else none

variable {M nq nm q₀ w T}

theorem opt_tI {o : Option A} {s : ℕ} (hs : ∀ n, loadT n ≠ s) : ¬ o.map (fun a => loadT (nm a)) = some s := by
  cases o with
  | none => simp
  | some a => exact fun h => hs _ (Option.some.inj h)

theorem opt_tA {o : Option A} {s : ℕ} (hs : ∀ n, letterT n ≠ s) : ¬ o.map (fun a => letterT (nm a)) = some s := by
  cases o with
  | none => simp
  | some a => exact fun h => hs _ (Option.some.inj h)

theorem opt_tI_iff (hnm : Function.Injective nm) {o : Option A} {a : A} :
    o.map (fun a => loadT (nm a)) = some (loadT (nm a)) ↔ o = some a := by
  cases o with
  | none => simp
  | some b =>
    simp only [Option.map_some, Option.some.injEq, loadT]
    exact ⟨fun h => hnm (by omega), fun h => by rw [h]⟩

theorem opt_tA_iff (hnm : Function.Injective nm) {o : Option A} {a : A} :
    o.map (fun a => letterT (nm a)) = some (letterT (nm a)) ↔ o = some a := by
  cases o with
  | none => simp
  | some b =>
    simp only [Option.map_some, Option.some.injEq, letterT]
    exact ⟨fun h => hnm (by omega), fun h => by rw [h]⟩

section Values

open scoped Classical

theorem zero_lam (j : ℕ) : cmv M nq nm q₀ w T 0 (.lam j) = none := by
  unfold cmv
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (opt_tI fun n => by unfold loadT; omega)]

theorem zero_row (j i : ℕ) :
    cmv M nq nm q₀ w T 0 (.row j i) = if i + 1 ≤ T then some (.row j (i + 1)) else none := by
  unfold cmv
  dsimp only
  rw [if_pos rfl]

theorem zero_run (i : ℕ) :
    cmv M nq nm q₀ w T 0 (.run i) = if i + 1 ≤ T then some (.run (i + 1)) else none := by
  unfold cmv
  dsimp only
  rw [if_pos rfl]

theorem one_lam (j : ℕ) : cmv M nq nm q₀ w T 1 (.lam j) = if j ≤ T then some (.row j j) else none := by
  unfold cmv
  dsimp only
  rw [if_pos rfl]

theorem one_row (j i : ℕ) : cmv M nq nm q₀ w T 1 (.row j i) = none := by
  unfold cmv
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (opt_tI fun n => by unfold loadT; omega),
    if_neg fun h => opt_tA (fun n => by unfold letterT; omega) h.2]

theorem one_run (i : ℕ) : cmv M nq nm q₀ w T 1 (.run i) =
    if i + (M.run (q₀, w) i).2.length ≤ T then some (.run (i + (M.run (q₀, w) i).2.length)) else none := by
  unfold cmv
  dsimp only
  rw [if_neg (by omega), if_pos rfl]

theorem three_lam (j : ℕ) : cmv M nq nm q₀ w T 3 (.lam j) = some (.row j 0) := by
  unfold cmv
  dsimp only
  rw [if_neg (by omega), if_pos rfl]

theorem three_row (j i : ℕ) : cmv M nq nm q₀ w T 3 (.row j i) = none := by
  unfold cmv
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (opt_tI fun n => by unfold loadT; omega),
    if_neg fun h => opt_tA (fun n => by unfold letterT; omega) h.2]

theorem small_run {s : ℕ} (h0 : s ≠ 0) (h1 : s ≠ 1) (hS : ∀ n, stateT n ≠ s) (hA : ∀ n, letterT n ≠ s) (i : ℕ) :
    cmv M nq nm q₀ w T s (.run i) = none := by
  unfold cmv
  dsimp only
  rw [if_neg h0, if_neg h1, if_neg]
  rintro (h | h)
  · exact hS _ h
  · exact opt_tA hA h

theorem three_run (i : ℕ) : cmv M nq nm q₀ w T 3 (.run i) = none :=
  small_run (by omega) (by omega) (fun n => by unfold stateT; omega) (fun n => by unfold letterT; omega) i

theorem four_lam (j : ℕ) : cmv M nq nm q₀ w T 4 (.lam j) = none := by
  unfold cmv
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (opt_tI fun n => by unfold loadT; omega)]

theorem four_row (j i : ℕ) :
    cmv M nq nm q₀ w T 4 (.row j i) = if j = w.length then some (.run i) else none := by
  unfold cmv
  dsimp only
  rw [if_neg (by omega), if_pos rfl]

theorem four_run (i : ℕ) : cmv M nq nm q₀ w T 4 (.run i) = none :=
  small_run (by omega) (by omega) (fun n => by unfold stateT; omega) (fun n => by unfold letterT; omega) i

theorem tI_lam (hnm : Function.Injective nm) (a : A) (j : ℕ) :
    cmv M nq nm q₀ w T (loadT (nm a)) (.lam j) = if w[j]? = some a then some (.lam (j + 1)) else none := by
  unfold cmv
  dsimp only
  rw [if_neg (by unfold loadT; omega), if_neg (by unfold loadT; omega)]
  exact if_congr (opt_tI_iff hnm) rfl rfl

theorem tI_row (hnm : Function.Injective nm) (a : A) (j i : ℕ) :
    cmv M nq nm q₀ w T (loadT (nm a)) (.row j i) = if w[j]? = some a then some (.row (j + 1) i) else none := by
  unfold cmv
  dsimp only
  rw [if_neg (by unfold loadT; omega), if_neg (by unfold loadT; omega)]
  refine if_congr (opt_tI_iff hnm) rfl (if_neg fun h => ?_)
  exact opt_tA (fun n => by unfold letterT loadT; omega) h.2

theorem tI_run (a : A) (i : ℕ) : cmv M nq nm q₀ w T (loadT (nm a)) (.run i) = none :=
  small_run (by unfold loadT; omega) (by unfold loadT; omega) (fun n => by unfold stateT loadT; omega)
    (fun n => by unfold letterT loadT; omega) i

theorem tA_lam (a : A) (j : ℕ) : cmv M nq nm q₀ w T (letterT (nm a)) (.lam j) = none := by
  unfold cmv
  dsimp only
  rw [if_neg (by unfold letterT; omega), if_neg (by unfold letterT; omega),
    if_neg (opt_tI fun n => by unfold letterT loadT; omega)]

theorem tA_row (hnm : Function.Injective nm) (a : A) (j i : ℕ) : cmv M nq nm q₀ w T (letterT (nm a)) (.row j i) =
    if i < j ∧ w[i]? = some a then some (.row j i) else none := by
  unfold cmv
  dsimp only
  rw [if_neg (by unfold letterT; omega), if_neg (by unfold letterT; omega),
    if_neg (opt_tI fun n => by unfold letterT loadT; omega)]
  exact if_congr (and_congr_right fun _ => opt_tA_iff hnm) rfl rfl

theorem tA_run (hnm : Function.Injective nm) (a : A) (i : ℕ) : cmv M nq nm q₀ w T (letterT (nm a)) (.run i) =
    if (M.run (q₀, w) i).2.head? = some a then some (.run i) else none := by
  unfold cmv
  dsimp only
  rw [if_neg (by unfold letterT; omega), if_neg (by unfold letterT; omega)]
  refine if_congr ⟨fun h => ?_, fun h => Or.inr ((opt_tA_iff hnm).2 h)⟩ rfl rfl
  rcases h with h | h
  · unfold stateT letterT at h
    omega
  · exact (opt_tA_iff hnm).1 h

theorem tS_lam (n j : ℕ) : cmv M nq nm q₀ w T (stateT n) (.lam j) = none := by
  unfold cmv
  dsimp only
  rw [if_neg (by unfold stateT; omega), if_neg (by unfold stateT; omega),
    if_neg (opt_tI fun n => by unfold stateT loadT; omega)]

theorem tS_row (n j i : ℕ) : cmv M nq nm q₀ w T (stateT n) (.row j i) = none := by
  unfold cmv
  dsimp only
  rw [if_neg (by unfold stateT; omega), if_neg (by unfold stateT; omega),
    if_neg (opt_tI fun n => by unfold stateT loadT; omega),
    if_neg fun h => opt_tA (fun n => by unfold stateT letterT; omega) h.2]

theorem tS_run (hnq : Function.Injective nq) (q : Q) (i : ℕ) : cmv M nq nm q₀ w T (stateT (nq q)) (.run i) =
    if (M.run (q₀, w) i).1 = q then some (.run i) else none := by
  unfold cmv
  dsimp only
  rw [if_neg (by unfold stateT; omega), if_neg (by unfold stateT; omega)]
  refine if_congr ⟨fun h => ?_, fun h => Or.inl (by rw [h])⟩ rfl rfl
  rcases h with h | h
  · unfold stateT at h
    exact hnq (by omega)
  · exact absurd h (opt_tA fun n => by unfold stateT letterT; omega)

end Values

/-- The cells of the run and of the start word. -/
def cellSet (k T : ℕ) : Set Cell := fun c => match c with
  | .lam j => j ≤ k
  | .row j i => j ≤ k ∧ i ≤ T
  | .run i => i ≤ T

theorem cellSet_finite (k T : ℕ) : (cellSet k T).Finite := by
  have h1 : ((fun j => Cell.lam j) '' Set.Iic k ∪ (fun p : ℕ × ℕ => Cell.row p.1 p.2) '' (Set.Iic k ×ˢ Set.Iic T) ∪
      (fun i => Cell.run i) '' Set.Iic T).Finite :=
    (((Set.finite_Iic k).image _).union (((Set.finite_Iic k).prod (Set.finite_Iic T)).image _)).union
      ((Set.finite_Iic T).image _)
  refine h1.subset fun c hc => ?_
  cases c with
  | lam j => exact Or.inl (Or.inl ⟨j, hc, rfl⟩)
  | row j i => exact Or.inl (Or.inr ⟨(j, i), hc, rfl⟩)
  | run i => exact Or.inr ⟨i, hc, rfl⟩

theorem lt_of_opt {o : Option A} {f : A → ℕ} {s : ℕ} (h : o.map f = some s) : ∃ a, o = some a := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl⟩

/-- The partial functions stay on the cells of the run and of the start word. -/
theorem cmv_mem {s : ℕ} {c d : Cell} (hc : c ∈ cellSet w.length T) (h : cmv M nq nm q₀ w T s c = some d) :
    d ∈ cellSet w.length T := by
  have key : ∀ (p : Prop) [Decidable p] (x : Cell) (o : Option Cell), (p → x ∈ cellSet w.length T) →
      (¬ p → o = some d → d ∈ cellSet w.length T) → (if p then some x else o) = some d → d ∈ cellSet w.length T := by
    intro p _ x o h1 h2 h
    by_cases hp : p
    · rw [if_pos hp] at h
      exact Option.some.inj h ▸ h1 hp
    · rw [if_neg hp] at h
      exact h2 hp h
  have none' : ∀ {p : Prop}, ¬ p → (none : Option Cell) = some d → d ∈ cellSet w.length T := fun _ h => by cases h
  cases c with
  | lam j =>
    have hj : j ≤ w.length := hc
    unfold cmv at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4
    · exact Option.some.inj h ▸ (⟨hj, h2⟩ : j ≤ w.length ∧ j ≤ T)
    · exact Option.some.inj h ▸ (⟨hj, Nat.zero_le _⟩ : j ≤ w.length ∧ 0 ≤ T)
    · obtain ⟨a, ha⟩ := lt_of_opt h4
      have h5 : j < w.length := (List.getElem?_eq_some_iff.1 ha).1
      exact Option.some.inj h ▸ (h5 : j + 1 ≤ w.length)
  | row j i =>
    have hj : j ≤ w.length ∧ i ≤ T := hc
    unfold cmv at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
    · exact Option.some.inj h ▸ (⟨hj.1, h2⟩ : j ≤ w.length ∧ i + 1 ≤ T)
    · exact Option.some.inj h ▸ (hj.2 : i ≤ T)
    · obtain ⟨a, ha⟩ := lt_of_opt h5
      have h7 : j < w.length := (List.getElem?_eq_some_iff.1 ha).1
      exact Option.some.inj h ▸ (⟨h7, hj.2⟩ : j + 1 ≤ w.length ∧ i ≤ T)
    · exact Option.some.inj h ▸ hj
  | run i =>
    have hi : i ≤ T := hc
    unfold cmv at h
    dsimp only at h
    split_ifs at h with h1 h2 h3 h4 h5
    · exact Option.some.inj h ▸ (h2 : i + 1 ≤ T)
    · exact Option.some.inj h ▸ (h4 : i + (M.run (q₀, w) i).2.length ≤ T)
    · exact Option.some.inj h ▸ (hi : i ≤ T)

variable (M nq nm q₀ w T) in
/-- The finite system of the cells of a run. The cells of the run are marked. -/
def runSys : CellSys where
  C := cellSet w.length T
  finite := (cellSet_finite w.length T).to_subtype
  mv := fun s c => (cmv M nq nm q₀ w T s c.1).pmap (fun d hd => ⟨d, hd⟩) fun _ hd => cmv_mem c.2 hd
  start := ⟨.lam 0, Nat.zero_le _⟩
  good := fun c => ∃ i, c.1 = .run i

/-- A partial function on a set and its restriction have the same reading. -/
theorem pmap_bind_val {α : Type} {p : Set α} {o : Option α} (h : ∀ d, o = some d → d ∈ p) (f : p → Option p)
    (g : α → Option α) (hf : ∀ c : p, (f c).map Subtype.val = g c.1) :
    ((o.pmap (fun d hd => (⟨d, hd⟩ : p)) h).bind f).map Subtype.val = o.bind g := by
  cases o with
  | none => rfl
  | some d => exact hf ⟨d, h d rfl⟩

theorem run_path (u : List ℕ) (c : cellSet w.length T) :
    ((runSys M nq nm q₀ w T).path u c).map Subtype.val = pathC (cmv M nq nm q₀ w T) u c.1 := by
  induction u generalizing c with
  | nil => rfl
  | cons s u ih =>
    show (((cmv M nq nm q₀ w T s c.1).pmap (fun d hd => (⟨d, hd⟩ : cellSet w.length T)) fun _ hd =>
      cmv_mem c.2 hd).bind ((runSys M nq nm q₀ w T).path u)).map Subtype.val =
        (cmv M nq nm q₀ w T s c.1).bind (pathC (cmv M nq nm q₀ w T) u)
    exact pmap_bind_val _ _ _ ih

theorem run_path_eq {u v : List ℕ}
    (h : ∀ c, pathC (cmv M nq nm q₀ w T) u c = pathC (cmv M nq nm q₀ w T) v c) (c : cellSet w.length T) :
    (runSys M nq nm q₀ w T).path u c = (runSys M nq nm q₀ w T).path v c :=
  Option.map_injective Subtype.val_injective (by rw [run_path, run_path, h])

theorem run_at {u : List ℕ} {c : cellSet w.length T} :
    (runSys M nq nm q₀ w T).At ((runSys M nq nm q₀ w T).path u c) ↔
      ∃ i, pathC (cmv M nq nm q₀ w T) u c.1 = some (.run i) := by
  rw [← run_path]
  constructor
  · rintro ⟨d, hd, i, hi⟩
    exact ⟨i, by rw [hd, Option.map_some, hi]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨d, hd, h⟩ := Option.map_eq_some_iff.1 hi
    exact ⟨d, hd, i, h⟩

theorem ord_zeros (r : ℕ) : Ord (List.replicate r 0) := fun s hs => by
  rw [List.eq_of_mem_replicate hs]
  omega

theorem Ord.append {u v : List ℕ} (hu : Ord u) (hv : Ord v) : Ord (u ++ v) := fun s hs =>
  (List.mem_append.1 hs).elim (hu s) (hv s)

theorem ord_tS (n : ℕ) : stateT n ≠ 2 ∧ stateT n ≠ 5 ∧ stateT n ≠ 6 := by unfold stateT; omega

theorem ord_tA (n : ℕ) : letterT n ≠ 2 ∧ letterT n ≠ 5 ∧ letterT n ≠ 6 := by unfold letterT; omega

theorem ord_tI (n : ℕ) : loadT n ≠ 2 ∧ loadT n ≠ 5 ∧ loadT n ≠ 6 := by unfold loadT; omega

theorem run_zeros (r i : ℕ) (hi : i ≤ T) : pathC (cmv M nq nm q₀ w T) (List.replicate r 0) (.run i) =
    if i + r ≤ T then some (.run (i + r)) else none := by
  induction r generalizing i with
  | zero => exact (if_pos hi).symm
  | succ r ih =>
    show (cmv M nq nm q₀ w T 0 (.run i)).bind (pathC _ (List.replicate r 0)) = _
    rw [zero_run]
    by_cases h : i + 1 ≤ T
    · rw [if_pos h, Option.bind_some, ih (i + 1) h, show i + 1 + r = i + (r + 1) by omega]
    · rw [if_neg h, if_neg (by omega)]
      rfl

/-- Let the machine reach the first final state `z₀` after `T` steps. Then each equation of the system
has the same reading on both sides on the finite system of cells, and the word before the last letter of the two
words leads from the start cell to a marked cell. -/
theorem cells_of_run (hnq : Function.Injective nq) (hnm : Function.Injective nm) {z₀ z₁ : Q}
    (hz : z₀ ≠ z₁) (hz₀ : ∀ a, M.next z₀ a = z₀) (hz₁ : ∀ a, M.next z₁ a = z₁) {Ql : List Q} {Al : List A}
    (hT : (M.run (q₀, w) T).1 = z₀) :
    (∀ e ∈ sysEqs M nq nm z₀ z₁ q₀ Ql Al, (runSys M nq nm q₀ w T).Same e.1 e.2) ∧
      (runSys M nq nm q₀ w T).At ((runSys M nq nm q₀ w T).path ((w.map nm).map loadT ++ [3, 4])
        (runSys M nq nm q₀ w T).start) := by
  classical
  have hstay : ∀ i, T ≤ i → (M.run (q₀, w) i).1 = z₀ := fun i hi => by
    have := QueueMachine.stays hz₀ hT (i - T)
    rwa [show T + (i - T) = i by omega] at this
  have hno : ∀ i, (M.run (q₀, w) i).1 ≠ z₁ := fun i hi =>
    QueueMachine.not_both hz hz₀ hz₁ ⟨T, hT⟩ ⟨i, hi⟩
  have headw : ∀ i a, w[i]? = some a → (M.run (q₀, w) i).2.head? = some a := fun i a h => by
    have := head_later (M := M) (c := (q₀, w)) (i := 0) (r := i) h
    rwa [Nat.zero_add] at this
  -- the reading of one letter after another
  have two : ∀ s t c, pathC (cmv M nq nm q₀ w T) [s, t] c =
      (cmv M nq nm q₀ w T s c).bind (cmv M nq nm q₀ w T t) := fun s t c => by
    show (cmv M nq nm q₀ w T s c).bind (fun d => (cmv M nq nm q₀ w T t d).bind some) = _
    simp only [opt_bind_self]
  have three : ∀ s t r c, pathC (cmv M nq nm q₀ w T) [s, t, r] c =
      ((cmv M nq nm q₀ w T s c).bind (cmv M nq nm q₀ w T t)).bind (cmv M nq nm q₀ w T r) := fun s t r c => by
    rw [show [s, t, r] = [s, t] ++ [r] from rfl, pathC_append, two]
    congr 1
    funext d
    show (cmv M nq nm q₀ w T r d).bind some = _
    rw [opt_bind_self]
  have one : ∀ s c, pathC (cmv M nq nm q₀ w T) [s] c = cmv M nq nm q₀ w T s c := fun s c => by
    show (cmv M nq nm q₀ w T s c).bind some = _
    rw [opt_bind_self]
  refine ⟨fun e he => ?_, ?_⟩
  · rcases sys_cases he with he | rfl | ⟨q, a, hq, he⟩
    · rcases List.mem_append.1 he with he | he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · refine .start (u := [1]) (v := [3]) (fun s hs => ?_) (fun s hs => ?_)
            (Option.map_injective Subtype.val_injective ?_)
          · rw [List.mem_singleton.1 hs]; omega
          · rw [List.mem_singleton.1 hs]; omega
          · rw [run_path, run_path, one, one]
            show cmv M nq nm q₀ w T 1 (.lam 0) = cmv M nq nm q₀ w T 3 (.lam 0)
            rw [one_lam, three_lam, if_pos (Nat.zero_le _)]
        · refine .ord (fun s hs => ?_) (fun s hs => ?_) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (run_path_eq fun c => ?_)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega
          · rw [two, two]
            cases c with
            | lam j => rw [zero_lam, four_lam]; rfl
            | row j i =>
              rw [zero_row, four_row]
              by_cases h1 : i + 1 ≤ T <;> by_cases h2 : j = w.length <;>
                simp [h1, h2, four_row, zero_run]
            | run i =>
              rw [zero_run, four_run]
              by_cases h1 : i + 1 ≤ T <;> simp [h1, four_run]
        · refine .ord (fun s hs => ?_) (fun s hs => ?_) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (run_path_eq fun c => ?_)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega
          · rw [two, three]
            cases c with
            | lam j =>
              rw [three_lam, one_lam, Option.bind_some, four_row]
              by_cases h2 : j = w.length
              · have h3 : (M.run (q₀, w) 0).2.length = j := h2.symm
                rw [if_pos h2, Option.bind_some, one_run, h3, Nat.zero_add]
                by_cases h1 : j ≤ T
                · rw [if_pos h1, if_pos h1, Option.bind_some, four_row, if_pos h2]
                · rw [if_neg h1, if_neg h1]
                  rfl
              · rw [if_neg h2]
                by_cases h1 : j ≤ T
                · rw [if_pos h1, Option.bind_some, four_row, if_neg h2]
                  rfl
                · rw [if_neg h1]
                  rfl
            | row j i => rw [three_row, one_row]; rfl
            | run i =>
              rw [three_run, one_run]
              by_cases h1 : i + (M.run (q₀, w) i).2.length ≤ T
              · rw [if_pos h1, Option.bind_some, four_run]
                rfl
              · rw [if_neg h1]
                rfl
        · refine .ord (fun s hs => ?_) (fun s hs => ?_) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (run_path_eq fun c => ?_)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl
            exacts [by omega, by omega, ord_tS _]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega
          · rw [two, three]
            cases c with
            | lam j =>
              rw [three_lam, Option.bind_some, four_row]
              by_cases h2 : j = w.length
              · rw [if_pos h2, Option.bind_some, tS_run hnq]
                exact if_pos rfl
              · rw [if_neg h2]
                rfl
            | row j i => rw [three_row]; rfl
            | run i => rw [three_run]; rfl
      · obtain ⟨a, _, he⟩ := List.mem_flatMap.1 he
        rcases List.mem_append.1 he with he | he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl
          · refine .ord (fun s hs => ?_) (fun s hs => ?_) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              (run_path_eq fun c => ?_)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              exacts [ord_tI _, by omega]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              exacts [by omega, ord_tI _]
            · rw [two, two]
              cases c with
              | lam j =>
                rw [three_lam, tI_lam hnm, Option.bind_some, tI_row hnm]
                by_cases h : w[j]? = some a
                · rw [if_pos h, if_pos h, Option.bind_some, three_lam]
                · rw [if_neg h, if_neg h]
                  rfl
              | row j i =>
                rw [three_row, tI_row hnm]
                by_cases h : w[j]? = some a
                · rw [if_pos h, Option.bind_some, three_row]
                  rfl
                · rw [if_neg h]
                  rfl
              | run i => rw [three_run, tI_run]; rfl
          · refine .ord (fun s hs => ?_) (fun s hs => ?_) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              (run_path_eq fun c => ?_)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              exacts [ord_tI _, by omega]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl
              exacts [by omega, by omega, ord_tI _]
            · rw [two, three]
              cases c with
              | lam j =>
                rw [one_lam, tI_lam hnm]
                by_cases h : w[j]? = some a
                · rw [if_pos h, Option.bind_some, one_lam]
                  by_cases h1 : j + 1 ≤ T
                  · rw [if_pos h1, if_pos (by omega), Option.bind_some, zero_row, if_pos h1, Option.bind_some,
                      tI_row hnm, if_pos h]
                  · rw [if_neg h1]
                    by_cases h2 : j ≤ T
                    · rw [if_pos h2, Option.bind_some, zero_row, if_neg h1]
                      rfl
                    · rw [if_neg h2]
                      rfl
                · rw [if_neg h]
                  by_cases h2 : j ≤ T
                  · rw [if_pos h2, Option.bind_some, zero_row]
                    by_cases h1 : j + 1 ≤ T
                    · rw [if_pos h1, Option.bind_some, tI_row hnm, if_neg h]
                      rfl
                    · rw [if_neg h1]
                      rfl
                  · rw [if_neg h2]
                    rfl
              | row j i =>
                rw [one_row, tI_row hnm]
                by_cases h : w[j]? = some a
                · rw [if_pos h, Option.bind_some, one_row]
                  rfl
                · rw [if_neg h]
                  rfl
              | run i =>
                rw [one_run, tI_run]
                by_cases h1 : i + (M.run (q₀, w) i).2.length ≤ T
                · rw [if_pos h1, Option.bind_some, zero_run]
                  by_cases h2 : i + (M.run (q₀, w) i).2.length + 1 ≤ T
                  · rw [if_pos h2, Option.bind_some, tI_run]
                    rfl
                  · rw [if_neg h2]
                    rfl
                · rw [if_neg h1]
                  rfl
          · refine .ord (fun s hs => ?_) (fun s hs => ?_) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              (run_path_eq fun c => ?_)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl
              exacts [by omega, ord_tI _, ord_tA _]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              exacts [by omega, ord_tI _]
            · rw [two, three]
              cases c with
              | lam j =>
                rw [one_lam]
                by_cases h2 : j ≤ T
                · rw [if_pos h2, Option.bind_some, tI_row hnm]
                  by_cases h : w[j]? = some a
                  · rw [if_pos h, Option.bind_some, tA_row hnm, if_pos ⟨by omega, h⟩]
                  · rw [if_neg h]
                    rfl
                · rw [if_neg h2]
                  rfl
              | row j i => rw [one_row]; rfl
              | run i =>
                rw [one_run]
                by_cases h1 : i + (M.run (q₀, w) i).2.length ≤ T
                · rw [if_pos h1, Option.bind_some, tI_run]
                  rfl
                · rw [if_neg h1]
                  rfl
          · refine .ord (fun s hs => ?_) (fun s hs => ?_) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              (run_path_eq fun c => ?_)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              exacts [by omega, ord_tI _]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              exacts [ord_tI _, by omega]
            · rw [two, two]
              cases c with
              | lam j =>
                rw [zero_lam, tI_lam hnm]
                by_cases h : w[j]? = some a
                · rw [if_pos h, Option.bind_some, zero_lam]
                  rfl
                · rw [if_neg h]
                  rfl
              | row j i =>
                rw [zero_row, tI_row hnm]
                by_cases h : w[j]? = some a <;> by_cases h1 : i + 1 ≤ T <;>
                  simp [h, h1, tI_row hnm, zero_row]
              | run i =>
                rw [zero_run, tI_run]
                by_cases h1 : i + 1 ≤ T
                · rw [if_pos h1, Option.bind_some, tI_run]
                  rfl
                · rw [if_neg h1]
                  rfl
          · refine .ord (fun s hs => ?_) (fun s hs => ?_) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              (run_path_eq fun c => ?_)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl
              exacts [ord_tA _, by omega, ord_tA _]
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl
              exacts [ord_tA _, by omega]
            · rw [two, three]
              cases c with
              | lam j => rw [tA_lam]; rfl
              | row j i =>
                rw [tA_row hnm]
                by_cases h : i < j ∧ w[i]? = some a
                · rw [if_pos h, Option.bind_some, four_row]
                  by_cases h2 : j = w.length
                  · rw [if_pos h2, Option.bind_some, tA_run hnm, if_pos (headw i a h.2)]
                  · rw [if_neg h2]
                    rfl
                · rw [if_neg h]
                  rfl
              | run i =>
                rw [tA_run hnm]
                by_cases h : (M.run (q₀, w) i).2.head? = some a
                · rw [if_pos h, Option.bind_some, four_run]
                  rfl
                · rw [if_neg h]
                  rfl
        · obtain ⟨b, _, rfl⟩ := List.mem_map.1 he
          refine .ord (fun s hs => ?_) (fun s hs => ?_) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (run_path_eq fun c => ?_)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl
            exacts [ord_tA _, ord_tI _, ord_tA _]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            exacts [ord_tA _, ord_tI _]
          · rw [two, three]
            cases c with
            | lam j => rw [tA_lam]; rfl
            | row j i =>
              rw [tA_row hnm]
              by_cases h : i < j ∧ w[i]? = some b
              · rw [if_pos h, Option.bind_some, tI_row hnm]
                by_cases h2 : w[j]? = some a
                · rw [if_pos h2, Option.bind_some, tA_row hnm, if_pos ⟨by omega, h.2⟩]
                · rw [if_neg h2]
                  rfl
              · rw [if_neg h]
                rfl
            | run i =>
              rw [tA_run hnm]
              by_cases h : (M.run (q₀, w) i).2.head? = some b
              · rw [if_pos h, Option.bind_some, tI_run]
                rfl
              · rw [if_neg h]
                rfl
    · refine .last (u := [stateT (nq z₁)]) (v := [stateT (nq z₁)]) (fun s hs => ?_) (fun s hs => ?_) (Or.inl rfl)
        (Or.inr rfl) fun c => ⟨fun h => ?_, fun h => absurd h.1 (by omega)⟩
      · rw [List.mem_singleton.1 hs]; exact ord_tS _
      · rw [List.mem_singleton.1 hs]; exact ord_tS _
      · exfalso
        obtain ⟨i, hi⟩ := run_at.1 h.2
        rw [one] at hi
        obtain ⟨c, hc⟩ := c
        cases c with
        | lam j => rw [tS_lam] at hi; cases hi
        | row j k => rw [tS_row] at hi; cases hi
        | run k =>
          rw [tS_run hnq, if_neg (hno k)] at hi
          cases hi
    · -- the equations of one step
      have pre : ∀ i, (M.run (q₀, w) i).1 = q → (M.run (q₀, w) i).2.head? = some a →
          (M.run (q₀, w) (i + 1)).1 = M.next q a ∧ i + 1 ≤ T ∧ ∃ v, (M.run (q₀, w) i).2 = a :: v ∧
            (M.run (q₀, w) (i + 1)).2 = v ++ M.out q a := by
        intro i h1 h2
        have h3 : i < T := by
          by_contra h
          exact hq (h1.symm.trans (hstay i (by omega)))
        obtain ⟨v, hv⟩ : ∃ v, (M.run (q₀, w) i).2 = a :: v := by
          cases h : (M.run (q₀, w) i).2 with
          | nil => rw [h] at h2; cases h2
          | cons b v =>
            rw [h] at h2
            exact ⟨v, by rw [Option.some.inj h2]⟩
        have h4 : M.run (q₀, w) (i + 1) = (M.next q a, v ++ M.out q a) := by
          rw [QueueMachine.run_succ, show M.run (q₀, w) i = (q, a :: v) from Prod.ext h1 hv]
          rfl
        exact ⟨by rw [h4], h3, v, hv, by rw [h4]⟩
      -- the first two letters test the state and the first letter
      have test : ∀ (u : List ℕ) c, pathC (cmv M nq nm q₀ w T) ([stateT (nq q), letterT (nm a)] ++ u) c =
          match c with
          | .run i => if (M.run (q₀, w) i).1 = q ∧ (M.run (q₀, w) i).2.head? = some a then
              pathC (cmv M nq nm q₀ w T) u (.run i) else none
          | _ => none := by
        intro u c
        rw [pathC_append, two]
        cases c with
        | lam j => rw [tS_lam]; rfl
        | row j i => rw [tS_row]; rfl
        | run i =>
          rw [tS_run hnq]
          by_cases h1 : (M.run (q₀, w) i).1 = q
          · rw [if_pos h1, Option.bind_some, tA_run hnm]
            by_cases h2 : (M.run (q₀, w) i).2.head? = some a
            · rw [if_pos h2, Option.bind_some]
              exact (if_pos ⟨h1, h2⟩).symm
            · rw [if_neg h2]
              exact (if_neg fun h => h2 h.2).symm
          · rw [if_neg h1]
            exact (if_neg fun h => h1 h.1).symm
      have t0 : ∀ (u : List ℕ) i, ¬ ((M.run (q₀, w) i).1 = q ∧ (M.run (q₀, w) i).2.head? = some a) →
          pathC (cmv M nq nm q₀ w T) ([stateT (nq q), letterT (nm a)] ++ u) (.run i) = none := fun u i h =>
        (test u (.run i)).trans (if_neg h)
      have t1 : ∀ (u : List ℕ) i, ((M.run (q₀, w) i).1 = q ∧ (M.run (q₀, w) i).2.head? = some a) →
          pathC (cmv M nq nm q₀ w T) ([stateT (nq q), letterT (nm a)] ++ u) (.run i) =
            pathC (cmv M nq nm q₀ w T) u (.run i) := fun u i h => (test u (.run i)).trans (if_pos h)
      have t2 : ∀ (u : List ℕ) j, pathC (cmv M nq nm q₀ w T) ([stateT (nq q), letterT (nm a)] ++ u) (.lam j) = none :=
        fun u j => test u (.lam j)
      have t3 : ∀ (u : List ℕ) j i, pathC (cmv M nq nm q₀ w T) ([stateT (nq q), letterT (nm a)] ++ u) (.row j i) = none :=
        fun u j i => test u (.row j i)
      have same : ∀ u v : List ℕ, (∀ i, (M.run (q₀, w) i).1 = q → (M.run (q₀, w) i).2.head? = some a →
          pathC (cmv M nq nm q₀ w T) u (.run i) = pathC (cmv M nq nm q₀ w T) v (.run i)) →
            ∀ c, pathC (cmv M nq nm q₀ w T) ([stateT (nq q), letterT (nm a)] ++ u) c =
              pathC (cmv M nq nm q₀ w T) ([stateT (nq q), letterT (nm a)] ++ v) c := by
        intro u v h c
        rw [test, test]
        cases c with
        | lam j => rfl
        | row j i => rfl
        | run i =>
          by_cases h1 : (M.run (q₀, w) i).1 = q ∧ (M.run (q₀, w) i).2.head? = some a
          · show (if _ then _ else _) = if _ then _ else _
            rw [if_pos h1, if_pos h1, h i h1.1 h1.2]
          · show (if _ then _ else _) = if _ then _ else _
            rw [if_neg h1, if_neg h1]
      have oT : Ord [stateT (nq q), letterT (nm a)] := fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        exacts [ord_tS _, ord_tA _]
      have oz : ∀ s : ℕ, s = 0 ∨ s = 1 → Ord [s] := fun s hs t ht => by
        rw [List.mem_singleton.1 ht]
        omega
      rcases List.mem_append.1 he with he | he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · refine .ord (oT.append ((oz 0 (Or.inl rfl)).append fun s hs => ?_)) (oT.append (oz 0 (Or.inl rfl)))
            (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (run_path_eq (same [0, stateT (nq (M.next q a))] [0] fun i h1 h2 => ?_))
          · rw [List.mem_singleton.1 hs]; exact ord_tS _
          · obtain ⟨h3, h4, _⟩ := pre i h1 h2
            rw [two, one, zero_run, if_pos h4, Option.bind_some, tS_run hnq, if_pos h3]
        · have k := same [0, 1] ([1] ++ List.replicate (M.out q a).length 0) fun i h1 h2 => by
            obtain ⟨_, h4, v, hv, hv'⟩ := pre i h1 h2
            rw [two, pathC_append, one, zero_run, if_pos h4, Option.bind_some, one_run, one_run, hv, hv',
              List.length_append, List.length_cons]
            by_cases h5 : i + (v.length + 1) ≤ T
            · rw [if_pos h5, Option.bind_some, run_zeros _ _ h5]
              rw [show i + 1 + (v.length + (M.out q a).length) = i + (v.length + 1) + (M.out q a).length by omega]
            · rw [if_neg h5, if_neg (by omega)]
              rfl
          exact .ord (oT.append ((oz 0 (Or.inl rfl)).append (oz 1 (Or.inr rfl))))
            (oT.append ((oz 1 (Or.inr rfl)).append (ord_zeros _))) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            (run_path_eq k)
        · refine .last (u := [stateT (nq q), letterT (nm a), 0]) (v := [stateT (nq q), letterT (nm a)])
            (oT.append (oz 0 (Or.inl rfl))) oT (Or.inl rfl) (Or.inl rfl) fun c => and_congr_right fun _ => ?_
          rw [run_at, run_at]
          obtain ⟨c, hc⟩ := c
          show (∃ j, pathC (cmv M nq nm q₀ w T) ([stateT (nq q), letterT (nm a)] ++ [0]) c = some (.run j)) ↔
            ∃ j, pathC (cmv M nq nm q₀ w T) ([stateT (nq q), letterT (nm a)] ++ []) c = some (.run j)
          cases c with
          | lam j => rw [t2, t2]
          | row j i => rw [t3, t3]
          | run i =>
            by_cases h1 : (M.run (q₀, w) i).1 = q ∧ (M.run (q₀, w) i).2.head? = some a
            · obtain ⟨_, h4, _⟩ := pre i h1.1 h1.2
              rw [t1 _ _ h1, t1 _ _ h1, one, zero_run, if_pos h4]
              exact ⟨fun _ => ⟨i, rfl⟩, fun _ => ⟨i + 1, rfl⟩⟩
            · rw [t0 _ _ h1, t0 _ _ h1]
        · exact .last (u := [stateT (nq q), letterT (nm a), 0]) (v := [stateT (nq q), letterT (nm a)])
            (oT.append (oz 0 (Or.inl rfl))) oT (Or.inr rfl) (Or.inr rfl) fun c =>
              ⟨fun h => absurd h.1 (by omega), fun h => absurd h.1 (by omega)⟩
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 he
        have hr' := List.mem_range.1 hr
        refine .ord (oT.append ((oz 1 (Or.inr rfl)).append ((ord_zeros r).append fun s hs => ?_)))
          (oT.append ((oz 1 (Or.inr rfl)).append (ord_zeros r))) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          (run_path_eq (same ([1] ++ (List.replicate r 0 ++ [letterT (((M.out q a).map nm).getD r 0)]))
            ([1] ++ List.replicate r 0) fun i h1 h2 => ?_))
        · rw [List.mem_singleton.1 hs]; exact ord_tA _
        · obtain ⟨_, h4, v, hv, hv'⟩ := pre i h1 h2
          obtain ⟨b, hb⟩ : ∃ b, (M.out q a)[r]? = some b := ⟨_, List.getElem?_eq_getElem hr'⟩
          have hget : ((M.out q a).map nm).getD r 0 = nm b := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, hb]
            rfl
          rw [hget, pathC_append, pathC_append, one, one_run, hv, List.length_cons]
          by_cases h5 : i + (v.length + 1) ≤ T
          · rw [if_pos h5, Option.bind_some, Option.bind_some, pathC_append, run_zeros _ _ h5]
            by_cases h6 : i + (v.length + 1) + r ≤ T
            · rw [if_pos h6, Option.bind_some, one, tA_run hnm, if_pos]
              have h7 : (M.run (q₀, w) (i + 1)).2[v.length + r]? = some b := by
                rw [hv', List.getElem?_append_right (by omega), show v.length + r - v.length = r by omega, hb]
              have h8 := head_later h7
              rwa [show i + 1 + (v.length + r) = i + (v.length + 1) + r by omega] at h8
            · rw [if_neg h6]
              rfl
          · rw [if_neg h5]
            rfl
  · -- the word before the last letter
    rw [run_at]
    refine ⟨0, ?_⟩
    have h1 : ∀ (u u' : List A), w = u ++ u' →
        pathC (cmv M nq nm q₀ w T) (u'.map fun a => loadT (nm a)) (.lam u.length) = some (.lam w.length) := by
      intro u u'
      induction u' generalizing u with
      | nil =>
        intro h
        rw [h, List.append_nil]
        rfl
      | cons a u' ih =>
        intro h
        show (cmv M nq nm q₀ w T (loadT (nm a)) (.lam u.length)).bind
          (pathC _ (u'.map fun a => loadT (nm a))) = _
        have h2 : w[u.length]? = some a := by
          rw [h, List.getElem?_append_right le_rfl, Nat.sub_self]
          rfl
        have h3 := ih (u ++ [a]) (by rw [h, List.append_assoc]; rfl)
        rw [List.length_append, List.length_singleton] at h3
        rw [tI_lam hnm, if_pos h2, Option.bind_some, h3]
    have h2 := h1 [] w rfl
    show pathC (cmv M nq nm q₀ w T) ((w.map nm).map loadT ++ [3, 4]) (.lam 0) = _
    rw [List.map_map, pathC_append]
    have h3 : pathC (cmv M nq nm q₀ w T) (w.map (loadT ∘ nm)) (.lam 0) = some (.lam w.length) := h2
    rw [h3, Option.bind_some, two, three_lam, Option.bind_some, four_row, if_pos rfl]

end Run

end ObservationBoundary.Meta.MatrixTermination
