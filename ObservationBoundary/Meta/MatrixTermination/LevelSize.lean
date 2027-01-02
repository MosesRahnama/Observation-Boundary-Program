/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.LevelTower
import ObservationBoundary.Meta.MatrixTermination.LevelEquations

set_option autoImplicit false

/-! # Sizes in the equation and rule encodings

Counts refer to the explicit lists, before equal monomials or repeated rules are merged.
They separate local polynomial size from enumeration of all intermediate sublists.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Levels

theorem flat_count {α β : Type*} (f : α → List β) (n : ℕ) (l : List α)
    (h : ∀ x ∈ l, (f x).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.add_mul, one_mul, add_comm]

theorem sfx_count (w : List ℕ) : (sfx w).length = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [sfx, ih]

theorem words_length_bound (p : List (List ℕ) × List (List ℕ)) :
    (words p).length ≤ 1 + 2 * ((p.1 ++ p.2).map List.length).sum := by
  have hc : ∀ l : List (List ℕ), (once l).length ≤ l.length := by
    intro l
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      change (if a ∈ once l then once l else a :: once l).length ≤ l.length + 1
      split
      · omega
      · rw [List.length_cons]
        omega
  have hL : ∀ l : List (List ℕ),
      (l.flatMap fun w => sfx w ++ w.map fun x => [x]).length = 2 * (l.map List.length).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, sfx_count, List.length_map, ih,
        List.map_cons, List.sum_cons]
      omega
  unfold words
  rw [List.length_cons, ← hL, add_comm 1]
  exact Nat.add_le_add_right (hc _) _

theorem sys_length_formula (D : ℕ) (p : List (List ℕ) × List (List ℕ)) :
    (sys D p).length = 4 * D + 7 * (words p).length + 6 := by
  let l := (words p).tail
  have hw : words p = [] :: l := rfl
  have hn : [] ∉ l := (List.nodup_cons.mp (show ([] :: l).Nodup from words_nodup (p := p))).1
  have sh : (l.flatMap (shiftR D)).length = l.length * 1 := by
    apply flat_count
    intro w h
    cases w with
    | nil => exact (hn h).elim
    | cons => rfl
  let f := fun w => (br [uL D w, 0], br [0, uL D w]) :: wordP D w
  have hf : (l.flatMap f).length = l.length * 3 := by
    apply flat_count
    intro w h
    cases w with
    | nil => exact (hn h).elim
    | cons => rfl
  have hp : (pairsS D p).length = 4 + l.length * 3 := by
    unfold pairsS
    rw [hw]
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    change (1 + (l.flatMap f).length + 1 + 1 + 1 = _)
    rw [hf]
    omega
  have hr := flat_count pairR 2 (pairsS D p) (fun _ _ => rfl)
  have hsh : ((words p).flatMap (shiftR D)).length = l.length := by
    rw [hw, List.flatMap_cons, List.length_append, sh]
    simp [shiftR]
  unfold sys
  rw [List.length_append, stS_length, List.length_cons, List.length_append, hsh, hr, hp, hw,
    List.length_cons]
  omega

/-- Number of monomial occurrences on both sides. -/
def occurrences (e : List (List ℕ) × List (List ℕ)) : ℕ := e.1.length + e.2.length

theorem mulP_count (p q : List (List ℕ)) : (mulP p q).length = p.length * q.length :=
  flat_count (fun u => q.map (fun v => u ++ v)) q.length p (fun _ _ => by rw [List.length_map])

theorem allE_count (l : List (List (List ℕ) × List (List ℕ))) :
    occurrences (allE l) = (l.map fun e => (occurrences e)^2).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [occurrences, allE, List.flatMap_cons, List.length_append, mulP_count,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [← ih]
    ring

theorem orE_count (a b : List (List ℕ) × List (List ℕ)) :
    occurrences (orE a b) = occurrences a * occurrences b := by
  simp only [occurrences, orE, List.length_append, mulP_count]
  ring

theorem anyE_count (l : List (List (List ℕ) × List (List ℕ))) :
    occurrences (anyE l) = (l.map occurrences).prod := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change occurrences (orE e (anyE l)) = _
    rw [orE_count, ih, List.map_cons, List.prod_cons]

theorem subs_count (X : List (List ℕ × List ℕ)) : (subs X).length = 2 ^ X.length := by
  induction X with
  | nil => rfl
  | cons a X ih => simp only [subs, List.length_append, List.length_map, ih, List.length_cons, pow_succ, mul_two]

theorem eqns_count (d : ℕ) (X Y : List (List ℕ × List ℕ)) (i f : ℕ) :
    (eqns d X Y i f).length =
      d^2 + (ends X).length * (d^2 + 2) + X.length * d^2 +
        (X.filter fun a => !(memB a Y)).length := by
  have hc : (cells d).length = d^2 := by
    unfold cells
    rw [flat_count _ d _ (fun _ _ => by simp), List.length_range, pow_two]
  have hE := flat_count (fun w => (cells d).map (eqWord d w)) (d^2) (ends X)
    (fun _ _ => by rw [List.length_map,hc])
  have hR := flat_count (fun r => (cells d).map (eqRule r)) (d^2) X
    (fun _ _ => by rw [List.length_map,hc])
  have hS : (X.flatMap fun r => if memB r Y = true then [] else [eqStrict i f r]).length =
      (X.filter fun a => !(memB a Y)).length := by
    clear hE hR
    induction X with
    | nil => rfl
    | cons r X ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.filter_cons]
      cases memB r Y <;> simp [Nat.add_comm]
  simp only [eqns, eqNil, List.length_append, List.length_map, hE, hR, hS, hc]
  ring

end ObservationBoundary.Meta.MatrixTermination.Levels
