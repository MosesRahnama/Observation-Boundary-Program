/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import Mathlib.Computability.TMToPartrec
import Mathlib.Computability.Halting
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Finite.Range

set_option autoImplicit false

/-!
# Machines with one queue

A machine with one queue removes the first letter of a word and writes a word at the end. The file simulates
the stack machines of Mathlib by such machines. The queue holds all stacks one after another, and one passage
of the queue is one instruction. The result is one fixed machine with two final states. No computable function
separates the inputs that lead to the first final state from the inputs that lead to the second one.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

open Turing

/-! ## The machines -/

/-- A machine with one queue. In the state `q` a step removes the first letter `a` of the queue, goes to the
state `next q a` and writes the word `out q a` at the end of the queue. -/
structure QueueMachine (Q A : Type) where
  next : Q → A → Q
  out : Q → A → List A

namespace QueueMachine

variable {Q A : Type} (M : QueueMachine Q A)

/-- One step. A machine with an empty queue does not change. -/
def step (c : Q × List A) : Q × List A :=
  match c with
  | (q, []) => (q, [])
  | (q, a :: w) => (M.next q a, w ++ M.out q a)

/-- The configuration after `i` steps. -/
def run (c : Q × List A) (i : ℕ) : Q × List A := M.step^[i] c

theorem run_zero (c : Q × List A) : M.run c 0 = c := rfl

theorem run_succ (c : Q × List A) (i : ℕ) : M.run c (i + 1) = M.step (M.run c i) :=
  Function.iterate_succ_apply' _ _ _

theorem run_add (c : Q × List A) (i j : ℕ) : M.run c (i + j) = M.run (M.run c i) j := by
  rw [run, run, run, Nat.add_comm, Function.iterate_add_apply]

/-- The machine reaches the state `z`. -/
def Reaches (c : Q × List A) (z : Q) : Prop := ∃ i, (M.run c i).1 = z

/-- Some number of steps leads from `c` to `d`. -/
def Leads (c d : Q × List A) : Prop := ∃ n, M.run c n = d

variable {M}

theorem Leads.refl (c : Q × List A) : M.Leads c c := ⟨0, rfl⟩

theorem Leads.trans {c d e : Q × List A} (h1 : M.Leads c d) (h2 : M.Leads d e) : M.Leads c e := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [run_add, hn, hm]⟩

theorem Leads.one {c d : Q × List A} (h : M.step c = d) : M.Leads c d := ⟨1, h⟩

theorem Leads.reaches {c d : Q × List A} (h : M.Leads c d) {z : Q} (hz : M.Reaches d z) :
    M.Reaches c z := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨i, hi⟩ := hz
  exact ⟨n + i, by rw [run_add, hn, hi]⟩

/-- A word of letters that the state copies moves from the front of the queue to its end. -/
theorem leads_pass {q : Q} : ∀ (w r : List A), (∀ a ∈ w, M.next q a = q ∧ M.out q a = [a]) →
    M.Leads (q, w ++ r) (q, r ++ w)
  | [], r, _ => by
    rw [List.append_nil]
    exact Leads.refl _
  | a :: w, r, h => by
    have h1 := h a List.mem_cons_self
    have e : M.step (q, a :: w ++ r) = (q, w ++ (r ++ [a])) := by
      show (M.next q a, (w ++ r) ++ M.out q a) = _
      rw [h1.1, h1.2, List.append_assoc]
    have h2 := leads_pass w (r ++ [a]) fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.append_assoc] at h2
    exact (Leads.one e).trans h2

/-- A final state is never left. -/
theorem stays {z : Q} (hz : ∀ a, M.next z a = z) {c : Q × List A} {i : ℕ} (h : (M.run c i).1 = z) (j : ℕ) :
    (M.run c (i + j)).1 = z := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [← Nat.add_assoc, run_succ]
    generalize M.run c (i + j) = d at ih
    obtain ⟨q, w⟩ := d
    cases w with
    | nil => exact ih
    | cons a w =>
      have h1 : q = z := ih
      show M.next q a = z
      rw [h1, hz]

/-- A machine does not reach two final states. -/
theorem not_both {y z : Q} (hyz : y ≠ z) (hy : ∀ a, M.next y a = y) (hz : ∀ a, M.next z a = z)
    {c : Q × List A} (h1 : M.Reaches c y) (h2 : M.Reaches c z) : False := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  have e1 := stays hy hi j
  have e2 := stays hz hj i
  rw [Nat.add_comm] at e2
  exact hyz (e1.symm.trans e2)

/-- The machine on a set of states that no step leaves. -/
def restrict (M : QueueMachine Q A) (P : Set Q) (h : ∀ q ∈ P, ∀ a, M.next q a ∈ P) :
    QueueMachine P A where
  next q a := ⟨M.next q.1 a, h _ q.2 a⟩
  out q a := M.out q.1 a

theorem restrict_run (P : Set Q) (h : ∀ q ∈ P, ∀ a, M.next q a ∈ P) (c : P × List A) (i : ℕ) :
    (((M.restrict P h).run c i).1.1, ((M.restrict P h).run c i).2) = M.run (c.1.1, c.2) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run_succ, run_succ, ← ih]
    generalize (M.restrict P h).run c i = d
    obtain ⟨q, w⟩ := d
    cases w with
    | nil => rfl
    | cons a w => rfl

end QueueMachine

/-! ## The simulation of stacks -/

open TM2.Stmt

/-- The letters of the queue: a mark in front of each stack, the letters of the stacks, and a mark for the
end. -/
inductive QLetter (K G : Type) : Type
  | mark (k : K)
  | sym (g : G)
  | fin

/-- The mode of the control: it looks for the mark of a stack, it reads the letter behind the mark, or it copies
the rest of the queue. -/
inductive Mode : Type
  | seek | look | copy

instance : Finite Mode :=
  Finite.of_surjective (fun i : Fin 3 => match i with | 0 => Mode.seek | 1 => Mode.look | 2 => Mode.copy)
    fun m => by cases m <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

/-- The statements of the stack machines of Mathlib with one alphabet for all stacks. -/
abbrev StackStmt (K G Λ σ : Type) := TM2.Stmt (fun _ : K => G) Λ σ

/-- The states of the control: a statement, the value of the store and a mode, or one of two final states. -/
abbrev Ctrl (K G Λ σ : Type) := (StackStmt K G Λ σ × σ × Mode) ⊕ Bool

section Simulation

variable {K G Λ σ : Type} [DecidableEq K]

/-- The action in the mode `seek`. -/
def seekAct (N : Λ → StackStmt K G Λ σ) (k₀ : K) :
    StackStmt K G Λ σ → σ → QLetter K G → Ctrl K G Λ σ × List (QLetter K G)
  | push k f q, v, .mark k' =>
    if k' = k then (.inl (q, v, .copy), [.mark k', .sym (f v)]) else (.inl (push k f q, v, .seek), [.mark k'])
  | peek k f q, v, .mark k' =>
    if k' = k then (.inl (peek k f q, v, .look), [.mark k']) else (.inl (peek k f q, v, .seek), [.mark k'])
  | pop k f q, v, .mark k' =>
    if k' = k then (.inl (pop k f q, v, .look), [.mark k']) else (.inl (pop k f q, v, .seek), [.mark k'])
  | halt, v, .mark k' =>
    if k' = k₀ then (.inl (halt, v, .look), [.mark k']) else (.inl (halt, v, .seek), [.mark k'])
  | load a q, v, .fin => (.inl (q, a v, .seek), [.fin])
  | branch p q₁ q₂, v, .fin => (.inl (cond (p v) q₁ q₂, v, .seek), [.fin])
  | goto l, v, .fin => (.inl (N (l v), v, .seek), [.fin])
  | q, v, a => (.inl (q, v, .seek), [a])

/-- The action in the mode `look`. The statement `halt` reads one letter and goes to a final state. -/
def lookAct (d : G → Bool) :
    StackStmt K G Λ σ → σ → QLetter K G → Ctrl K G Λ σ × List (QLetter K G)
  | peek _ f q, v, .sym g => (.inl (q, f v (some g), .copy), [.sym g])
  | peek _ f q, v, .mark k' => (.inl (q, f v none, .copy), [.mark k'])
  | peek _ f q, v, .fin => (.inl (q, f v none, .seek), [.fin])
  | pop _ f q, v, .sym g => (.inl (q, f v (some g), .copy), [])
  | pop _ f q, v, .mark k' => (.inl (q, f v none, .copy), [.mark k'])
  | pop _ f q, v, .fin => (.inl (q, f v none, .seek), [.fin])
  | halt, _, .sym g => (.inr (d g), [.sym g])
  | q, v, a => (.inl (q, v, .look), [a])

/-- The action of the control on one letter. -/
def stackAct (N : Λ → StackStmt K G Λ σ) (k₀ : K) (d : G → Bool) :
    Ctrl K G Λ σ → QLetter K G → Ctrl K G Λ σ × List (QLetter K G)
  | .inr b, a => (.inr b, [a])
  | .inl (q, v, .seek), a => seekAct N k₀ q v a
  | .inl (q, v, .look), a => lookAct d q v a
  | .inl (q, v, .copy), .fin => (.inl (q, v, .seek), [.fin])
  | .inl (q, v, .copy), a => (.inl (q, v, .copy), [a])

/-- The queue machine of a stack machine. -/
def queueOf (N : Λ → StackStmt K G Λ σ) (k₀ : K) (d : G → Bool) :
    QueueMachine (Ctrl K G Λ σ) (QLetter K G) where
  next s a := (stackAct N k₀ d s a).1
  out s a := (stackAct N k₀ d s a).2

/-- The stacks in the list `l`, each one behind its mark. -/
def body (l : List K) (S : K → List G) : List (QLetter K G) :=
  l.flatMap fun k => .mark k :: (S k).map .sym

/-- The queue of a list of stacks. -/
def encS (ks : List K) (S : K → List G) : List (QLetter K G) := body ks S ++ [.fin]

omit [DecidableEq K] in
theorem body_append (l₁ l₂ : List K) (S : K → List G) : body (l₁ ++ l₂) S = body l₁ S ++ body l₂ S :=
  List.flatMap_append

omit [DecidableEq K] in
theorem body_cons (k : K) (l : List K) (S : K → List G) :
    body (k :: l) S = .mark k :: ((S k).map .sym ++ body l S) := by
  rw [body, List.flatMap_cons, List.cons_append]
  rfl

theorem body_update {k : K} {l : List K} (h : k ∉ l) (S : K → List G) (x : List G) :
    body l (Function.update S k x) = body l S := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [body_cons, body_cons, ih fun hj => h (List.mem_cons_of_mem _ hj),
      Function.update_of_ne fun hj : j = k => h (hj ▸ List.mem_cons_self)]

omit [DecidableEq K] in
theorem fin_notMem_body (l : List K) (S : K → List G) : QLetter.fin ∉ body l S := by
  intro h
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 h
  rcases List.mem_cons.1 hk with h1 | h1
  · cases h1
  · obtain ⟨g, _, hg⟩ := List.mem_map.1 h1
    cases hg

variable (N : Λ → StackStmt K G Λ σ) (k₀ : K) (d : G → Bool)

/-- In the mode `copy` the control copies the queue up to the end mark. -/
theorem leads_copy (q : StackStmt K G Λ σ) (v : σ) {w : List (QLetter K G)} (hw : QLetter.fin ∉ w)
    (r : List (QLetter K G)) :
    (queueOf N k₀ d).Leads (.inl (q, v, .copy), w ++ .fin :: r)
      (.inl (q, v, .seek), r ++ (w ++ [.fin])) := by
  have h1 : (queueOf N k₀ d).Leads (.inl (q, v, .copy), w ++ .fin :: r)
      (.inl (q, v, .copy), .fin :: r ++ w) := by
    refine QueueMachine.leads_pass w _ fun a ha => ?_
    cases a with
    | mark k => exact ⟨rfl, rfl⟩
    | sym g => exact ⟨rfl, rfl⟩
    | fin => exact absurd ha hw
  refine h1.trans (QueueMachine.Leads.one ?_)
  show (Sum.inl (q, v, Mode.seek), (r ++ w) ++ [QLetter.fin]) = _
  rw [List.append_assoc]

/-- The statement `q` waits for the mark of the stack `k`. -/
def Waits (k : K) (q : StackStmt K G Λ σ) : Prop :=
  ∀ v, (∀ g, seekAct N k₀ q v (.sym g) = (.inl (q, v, .seek), [.sym g])) ∧
    ∀ k', k' ≠ k → seekAct N k₀ q v (.mark k') = (.inl (q, v, .seek), [.mark k'])

theorem waits_push (k : K) (f : σ → G) (q : StackStmt K G Λ σ) : Waits N k₀ k (push k f q) :=
  fun _ => ⟨fun _ => rfl, fun _ h => if_neg h⟩

theorem waits_peek (k : K) (f : σ → Option G → σ) (q : StackStmt K G Λ σ) : Waits N k₀ k (peek k f q) :=
  fun _ => ⟨fun _ => rfl, fun _ h => if_neg h⟩

theorem waits_pop (k : K) (f : σ → Option G → σ) (q : StackStmt K G Λ σ) : Waits N k₀ k (pop k f q) :=
  fun _ => ⟨fun _ => rfl, fun _ h => if_neg h⟩

theorem waits_halt : Waits N k₀ k₀ (halt : StackStmt K G Λ σ) :=
  fun _ => ⟨fun _ => rfl, fun _ h => if_neg h⟩

/-- A waiting statement moves the stacks in front of its mark to the end of the queue. -/
theorem leads_seek {k : K} {q : StackStmt K G Λ σ} (hq : Waits N k₀ k q) (v : σ) {l : List K}
    (hl : k ∉ l) (S : K → List G) (r : List (QLetter K G)) :
    (queueOf N k₀ d).Leads (.inl (q, v, .seek), body l S ++ r) (.inl (q, v, .seek), r ++ body l S) := by
  refine QueueMachine.leads_pass _ _ fun a ha => ?_
  obtain ⟨j, hj, h1⟩ := List.mem_flatMap.1 ha
  have key : seekAct N k₀ q v a = (.inl (q, v, .seek), [a]) := by
    rcases List.mem_cons.1 h1 with rfl | h1
    · exact (hq v).2 j fun h2 => hl (h2 ▸ hj)
    · obtain ⟨g, _, rfl⟩ := List.mem_map.1 h1
      exact (hq v).1 g
  exact ⟨congrArg Prod.fst key, congrArg Prod.snd key⟩

/-- A statement without a stack moves all stacks to the end of the queue. -/
theorem leads_free {q : StackStmt K G Λ σ}
    (hq : ∀ v a, a ≠ QLetter.fin → seekAct N k₀ q v a = (.inl (q, v, .seek), [a])) (v : σ) (ks : List K)
    (S : K → List G) :
    (queueOf N k₀ d).Leads (.inl (q, v, .seek), encS ks S) (.inl (q, v, .seek), .fin :: body ks S) := by
  refine QueueMachine.leads_pass (body ks S) [.fin] fun a ha => ?_
  have h1 := hq v a fun h => fin_notMem_body ks S (h ▸ ha)
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

variable {ks : List K} (hks : ks.Nodup) (hall : ∀ k, k ∈ ks)

omit [DecidableEq K] in
include hks hall in
/-- The queue is cut at the mark of the stack `k`. -/
theorem split_at (k : K) : ∃ l₁ l₂ : List K, k ∉ l₁ ∧ k ∉ l₂ ∧ ks = l₁ ++ k :: l₂ := by
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem (hall k)
  rw [h] at hks
  have h1 := List.nodup_append.1 hks
  refine ⟨l₁, l₂, fun h2 => ?_, (List.nodup_cons.1 h1.2.1).1, h⟩
  exact h1.2.2 k h2 k List.mem_cons_self rfl

omit [DecidableEq K] in
theorem encS_split (l₁ l₂ : List K) (k : K) (S : K → List G) :
    encS (l₁ ++ k :: l₂) S =
      body l₁ S ++ .mark k :: ((S k).map .sym ++ (body l₂ S ++ [.fin])) := by
  rw [encS, body_append, body_cons]
  simp only [List.append_assoc, List.cons_append]

include hks hall in
theorem leads_push (k : K) (f : σ → G) (q : StackStmt K G Λ σ) (v : σ) (S : K → List G) :
    (queueOf N k₀ d).Leads (.inl (push k f q, v, .seek), encS ks S)
      (.inl (q, v, .seek), encS ks (Function.update S k (f v :: S k))) := by
  obtain ⟨l₁, l₂, h1, h2, rfl⟩ := split_at hks hall k
  rw [encS_split, encS_split, body_update h1, body_update h2, Function.update_self]
  refine (leads_seek N k₀ d (waits_push N k₀ k f q) v h1 S _).trans ?_
  have e1 : (queueOf N k₀ d).step (.inl (push k f q, v, .seek),
      .mark k :: ((S k).map .sym ++ (body l₂ S ++ [.fin])) ++ body l₁ S) =
        (.inl (q, v, .copy), ((S k).map .sym ++ body l₂ S) ++
          .fin :: (body l₁ S ++ [.mark k, .sym (f v)])) := by
    have h3 : stackAct N k₀ d (.inl (push k f q, v, .seek)) (.mark k) =
        (.inl (q, v, .copy), [.mark k, .sym (f v)]) := if_pos rfl
    show ((stackAct N k₀ d (.inl (push k f q, v, .seek)) (.mark k)).1,
      ((S k).map .sym ++ (body l₂ S ++ [.fin]) ++ body l₁ S) ++
        (stackAct N k₀ d (.inl (push k f q, v, .seek)) (.mark k)).2) = _
    rw [h3]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine (QueueMachine.Leads.one e1).trans ?_
  have hw : QLetter.fin ∉ (S k).map QLetter.sym ++ body l₂ S := by
    intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨g, _, hg⟩ := List.mem_map.1 h
      cases hg
    · exact fin_notMem_body l₂ S h
  have h4 := leads_copy N k₀ d q v hw (body l₁ S ++ [.mark k, .sym (f v)])
  have e2 : (body l₁ S ++ [QLetter.mark k, QLetter.sym (f v)]) ++
      (((S k).map QLetter.sym ++ body l₂ S) ++ [QLetter.fin]) =
        body l₁ S ++ QLetter.mark k :: ((f v :: S k).map QLetter.sym ++ (body l₂ S ++ [QLetter.fin])) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons]
  rwa [e2] at h4

/-- After the letter behind the mark, the control finishes the passage. -/
theorem leads_none (q : StackStmt K G Λ σ) (v' : σ) {s : Ctrl K G Λ σ}
    (hm : ∀ k', stackAct N k₀ d s (.mark k') = (.inl (q, v', .copy), [.mark k']))
    (hf : stackAct N k₀ d s .fin = (.inl (q, v', .seek), [.fin])) (l₂ : List K) (S : K → List G)
    (r : List (QLetter K G)) :
    (queueOf N k₀ d).Leads (s, (body l₂ S ++ [.fin]) ++ r)
      (.inl (q, v', .seek), r ++ (body l₂ S ++ [.fin])) := by
  cases l₂ with
  | nil =>
    refine QueueMachine.Leads.one ?_
    show ((stackAct N k₀ d s .fin).1, r ++ (stackAct N k₀ d s .fin).2) = _
    rw [hf]
    rfl
  | cons j l =>
    rw [body_cons]
    have e1 : (queueOf N k₀ d).step (s, (.mark j :: ((S j).map .sym ++ body l S) ++ [.fin]) ++ r) =
        (.inl (q, v', .copy), ((S j).map .sym ++ body l S) ++ .fin :: (r ++ [.mark j])) := by
      show ((stackAct N k₀ d s (.mark j)).1, (((S j).map .sym ++ body l S) ++ [.fin] ++ r) ++
        (stackAct N k₀ d s (.mark j)).2) = _
      rw [hm]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    refine (QueueMachine.Leads.one e1).trans ?_
    have hw : QLetter.fin ∉ (S j).map QLetter.sym ++ body l S := by
      intro h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨g, _, hg⟩ := List.mem_map.1 h
        cases hg
      · exact fin_notMem_body l S h
    have h4 := leads_copy N k₀ d q v' hw (r ++ [.mark j])
    have e2 : (r ++ [QLetter.mark j]) ++ (((S j).map QLetter.sym ++ body l S) ++ [QLetter.fin]) =
        r ++ (QLetter.mark j :: ((S j).map QLetter.sym ++ body l S) ++ [QLetter.fin]) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rwa [e2] at h4

/-- The control reads the top letter of a stack and keeps it or removes it. -/
theorem leads_some (q : StackStmt K G Λ σ) (v' : σ) {s : Ctrl K G Λ σ} {g : G}
    {o : List (QLetter K G)} (hs : stackAct N k₀ d s (.sym g) = (.inl (q, v', .copy), o)) (gs : List G)
    (l₂ : List K) (S : K → List G) (r : List (QLetter K G)) :
    (queueOf N k₀ d).Leads (s, .sym g :: (gs.map .sym ++ (body l₂ S ++ [.fin])) ++ r)
      (.inl (q, v', .seek), (r ++ o) ++ (gs.map .sym ++ (body l₂ S ++ [.fin]))) := by
  have e1 : (queueOf N k₀ d).step (s, .sym g :: (gs.map .sym ++ (body l₂ S ++ [.fin])) ++ r) =
      (.inl (q, v', .copy), (gs.map .sym ++ body l₂ S) ++ .fin :: (r ++ o)) := by
    show ((stackAct N k₀ d s (.sym g)).1, (gs.map .sym ++ (body l₂ S ++ [.fin]) ++ r) ++
      (stackAct N k₀ d s (.sym g)).2) = _
    rw [hs]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine (QueueMachine.Leads.one e1).trans ?_
  have hw : QLetter.fin ∉ gs.map QLetter.sym ++ body l₂ S := by
    intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨g, _, hg⟩ := List.mem_map.1 h
      cases hg
    · exact fin_notMem_body l₂ S h
  have h4 := leads_copy N k₀ d q v' hw (r ++ o)
  have e2 : (gs.map QLetter.sym ++ body l₂ S) ++ [QLetter.fin] =
      gs.map QLetter.sym ++ (body l₂ S ++ [QLetter.fin]) := List.append_assoc _ _ _
  rwa [e2] at h4

include hks hall in
theorem leads_peek (k : K) (f : σ → Option G → σ) (q : StackStmt K G Λ σ) (v : σ) (S : K → List G) :
    (queueOf N k₀ d).Leads (.inl (peek k f q, v, .seek), encS ks S)
      (.inl (q, f v (S k).head?, .seek), encS ks S) := by
  obtain ⟨l₁, l₂, h1, h2, rfl⟩ := split_at hks hall k
  rw [encS_split]
  refine (leads_seek N k₀ d (waits_peek N k₀ k f q) v h1 S _).trans ?_
  have e1 : (queueOf N k₀ d).step (.inl (peek k f q, v, .seek),
      .mark k :: ((S k).map .sym ++ (body l₂ S ++ [.fin])) ++ body l₁ S) =
        (.inl (peek k f q, v, .look), ((S k).map .sym ++ (body l₂ S ++ [.fin])) ++
          (body l₁ S ++ [.mark k])) := by
    have h3 : stackAct N k₀ d (.inl (peek k f q, v, .seek)) (.mark k) =
        (.inl (peek k f q, v, .look), [.mark k]) := if_pos rfl
    show ((stackAct N k₀ d (.inl (peek k f q, v, .seek)) (.mark k)).1,
      ((S k).map .sym ++ (body l₂ S ++ [.fin]) ++ body l₁ S) ++
        (stackAct N k₀ d (.inl (peek k f q, v, .seek)) (.mark k)).2) = _
    rw [h3]
    simp only [List.append_assoc]
  refine (QueueMachine.Leads.one e1).trans ?_
  cases hS : S k with
  | nil =>
    have h4 := leads_none N k₀ d q (f v none) (s := .inl (peek k f q, v, .look)) (fun _ => rfl) rfl l₂ S
      (body l₁ S ++ [.mark k])
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.map_nil,
      List.head?_nil] using h4
  | cons g gs =>
    have h4 := leads_some N k₀ d q (f v (some g)) (s := .inl (peek k f q, v, .look)) (g := g)
      (o := [.sym g]) rfl gs l₂ S (body l₁ S ++ [.mark k])
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons,
      List.head?_cons] using h4

include hks hall in
theorem leads_pop (k : K) (f : σ → Option G → σ) (q : StackStmt K G Λ σ) (v : σ) (S : K → List G) :
    (queueOf N k₀ d).Leads (.inl (pop k f q, v, .seek), encS ks S)
      (.inl (q, f v (S k).head?, .seek), encS ks (Function.update S k (S k).tail)) := by
  obtain ⟨l₁, l₂, h1, h2, rfl⟩ := split_at hks hall k
  rw [encS_split, encS_split, body_update h1, body_update h2, Function.update_self]
  refine (leads_seek N k₀ d (waits_pop N k₀ k f q) v h1 S _).trans ?_
  have e1 : (queueOf N k₀ d).step (.inl (pop k f q, v, .seek),
      .mark k :: ((S k).map .sym ++ (body l₂ S ++ [.fin])) ++ body l₁ S) =
        (.inl (pop k f q, v, .look), ((S k).map .sym ++ (body l₂ S ++ [.fin])) ++
          (body l₁ S ++ [.mark k])) := by
    have h3 : stackAct N k₀ d (.inl (pop k f q, v, .seek)) (.mark k) =
        (.inl (pop k f q, v, .look), [.mark k]) := if_pos rfl
    show ((stackAct N k₀ d (.inl (pop k f q, v, .seek)) (.mark k)).1,
      ((S k).map .sym ++ (body l₂ S ++ [.fin]) ++ body l₁ S) ++
        (stackAct N k₀ d (.inl (pop k f q, v, .seek)) (.mark k)).2) = _
    rw [h3]
    simp only [List.append_assoc]
  refine (QueueMachine.Leads.one e1).trans ?_
  cases hS : S k with
  | nil =>
    have h4 := leads_none N k₀ d q (f v none) (s := .inl (pop k f q, v, .look)) (fun _ => rfl) rfl l₂ S
      (body l₁ S ++ [.mark k])
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.map_nil,
      List.head?_nil, List.tail_nil] using h4
  | cons g gs =>
    have h4 := leads_some N k₀ d q (f v (some g)) (s := .inl (pop k f q, v, .look)) (g := g)
      (o := []) rfl gs l₂ S (body l₁ S ++ [.mark k])
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
      List.head?_cons, List.tail_cons] using h4

/-- The configurations of the stack machine and of the queue machine. A label is a statement `goto`. -/
def StackRep (ks : List K) : TM2.Cfg (fun _ : K => G) Λ σ → Ctrl K G Λ σ × List (QLetter K G) → Prop
  | ⟨some l, v, S⟩, c => ∃ f : σ → Λ, f v = l ∧ c = (.inl (goto f, v, .seek), encS ks S)
  | ⟨none, v, S⟩, c => c = (.inl (halt, v, .seek), encS ks S)

include hks hall in
/-- One statement of the stack machine is one or more passages of the queue. -/
theorem rep_stepAux (q : StackStmt K G Λ σ) (v : σ) (S : K → List G) :
    ∃ c, (queueOf N k₀ d).Leads (.inl (q, v, .seek), encS ks S) c ∧ StackRep ks (TM2.stepAux q v S) c := by
  induction q generalizing v S with
  | push k f q ih =>
    obtain ⟨c, h1, h2⟩ := ih v (Function.update S k (f v :: S k))
    exact ⟨c, (leads_push N k₀ d hks hall k f q v S).trans h1, h2⟩
  | peek k f q ih =>
    obtain ⟨c, h1, h2⟩ := ih (f v (S k).head?) S
    exact ⟨c, (leads_peek N k₀ d hks hall k f q v S).trans h1, h2⟩
  | pop k f q ih =>
    obtain ⟨c, h1, h2⟩ := ih (f v (S k).head?) (Function.update S k (S k).tail)
    exact ⟨c, (leads_pop N k₀ d hks hall k f q v S).trans h1, h2⟩
  | load a q ih =>
    obtain ⟨c, h1, h2⟩ := ih (a v) S
    refine ⟨c, ((leads_free N k₀ d (fun v a ha => ?_) v ks S).trans
      (QueueMachine.Leads.one ?_)).trans h1, h2⟩
    · cases a with
      | mark k => rfl
      | sym g => rfl
      | fin => exact absurd rfl ha
    · rfl
  | branch p q₁ q₂ ih₁ ih₂ =>
    have h0 : (queueOf N k₀ d).Leads (.inl (branch p q₁ q₂, v, .seek), encS ks S)
        (.inl (cond (p v) q₁ q₂, v, .seek), encS ks S) := by
      refine (leads_free N k₀ d (fun v a ha => ?_) v ks S).trans (QueueMachine.Leads.one ?_)
      · cases a with
        | mark k => rfl
        | sym g => rfl
        | fin => exact absurd rfl ha
      · rfl
    cases hp : p v with
    | true =>
      obtain ⟨c, h1, h2⟩ := ih₁ v S
      rw [hp] at h0
      refine ⟨c, h0.trans h1, ?_⟩
      show StackRep ks (cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S)) c
      rw [hp]
      exact h2
    | false =>
      obtain ⟨c, h1, h2⟩ := ih₂ v S
      rw [hp] at h0
      refine ⟨c, h0.trans h1, ?_⟩
      show StackRep ks (cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S)) c
      rw [hp]
      exact h2
  | goto l => exact ⟨_, QueueMachine.Leads.refl _, l, rfl, rfl⟩
  | halt => exact ⟨_, QueueMachine.Leads.refl _, rfl⟩

include hks hall in
theorem rep_step {b b' : TM2.Cfg (fun _ : K => G) Λ σ} {c : Ctrl K G Λ σ × List (QLetter K G)}
    (h : StackRep ks b c) (hb : b' ∈ TM2.step N b) : ∃ c', (queueOf N k₀ d).Leads c c' ∧ StackRep ks b' c' := by
  obtain ⟨l, v, S⟩ := b
  cases l with
  | none => cases hb
  | some l =>
    obtain ⟨f, hf, rfl⟩ := h
    have h1 : TM2.stepAux (N l) v S = b' := Option.some.inj hb
    obtain ⟨c', h2, h3⟩ := rep_stepAux N k₀ d hks hall (N l) v S
    refine ⟨c', ((leads_free N k₀ d (fun v a ha => ?_) v ks S).trans
      (QueueMachine.Leads.one ?_)).trans h2, h1 ▸ h3⟩
    · cases a with
      | mark k => rfl
      | sym g => rfl
      | fin => exact absurd rfl ha
    · show (Sum.inl (N (f v), v, Mode.seek), body ks S ++ [QLetter.fin]) = _
      rw [hf]
      rfl

include hks hall in
/-- The end of the stack machine with the letter `g` on top of the stack `k₀` leads to the final state
`d g`. -/
theorem reaches_of_eval {b b' : TM2.Cfg (fun _ : K => G) Λ σ} {c : Ctrl K G Λ σ × List (QLetter K G)}
    (h : StackRep ks b c) (hb : b' ∈ Turing.eval (TM2.step N) b) {g : G} {gs : List G}
    (hg : b'.stk k₀ = g :: gs) : (queueOf N k₀ d).Reaches c (.inr (d g)) := by
  obtain ⟨h1, h2⟩ := Turing.mem_eval.1 hb
  have h3 : ∃ c', (queueOf N k₀ d).Leads c c' ∧ StackRep ks b' c' := by
    clear hg h2 hb
    induction h1 with
    | refl => exact ⟨c, QueueMachine.Leads.refl _, h⟩
    | tail _ hs ih =>
      obtain ⟨c', h4, h5⟩ := ih
      obtain ⟨c'', h6, h7⟩ := rep_step N k₀ d hks hall h5 hs
      exact ⟨c'', h4.trans h6, h7⟩
  obtain ⟨c', h4, h5⟩ := h3
  refine h4.reaches ?_
  obtain ⟨l, v, S⟩ := b'
  cases l with
  | some l => cases h2
  | none =>
    have h6 : c' = (.inl (halt, v, .seek), encS ks S) := h5
    subst h6
    obtain ⟨l₁, l₂, h7, _, rfl⟩ := split_at hks hall k₀
    have h8 : S k₀ = g :: gs := hg
    rw [encS_split, h8]
    refine (leads_seek N k₀ d (waits_halt N k₀) v h7 S _).reaches ⟨2, ?_⟩
    have h9 : stackAct N k₀ d (.inl (halt, v, .seek)) (.mark k₀) = (.inl (halt, v, .look), [.mark k₀]) :=
      if_pos rfl
    have e1 : (queueOf N k₀ d).step (.inl (halt, v, .seek), .mark k₀ ::
        ((g :: gs).map .sym ++ (body l₂ S ++ [.fin])) ++ body l₁ S) =
          (.inl (halt, v, .look), .sym g :: (gs.map .sym ++ (body l₂ S ++ [.fin]) ++ body l₁ S ++
            [.mark k₀])) := by
      show ((stackAct N k₀ d (.inl (halt, v, .seek)) (.mark k₀)).1, _ ++
        (stackAct N k₀ d (.inl (halt, v, .seek)) (.mark k₀)).2) = _
      rw [h9]
      rfl
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, QueueMachine.run_succ, QueueMachine.run_succ,
      QueueMachine.run_zero, e1]
    rfl

/-! ## The end mark stays in the queue, and finitely many states suffice -/

theorem fin_mem_out (s : Ctrl K G Λ σ) : QLetter.fin ∈ (queueOf N k₀ d).out s .fin := by
  rcases s with ⟨q, v, m⟩ | b
  · cases m
    · cases q <;> exact List.mem_singleton.2 rfl
    · cases q <;> exact List.mem_singleton.2 rfl
    · exact List.mem_singleton.2 rfl
  · exact List.mem_singleton.2 rfl

theorem fin_mem_run {c : Ctrl K G Λ σ × List (QLetter K G)} (h : QLetter.fin ∈ c.2) (i : ℕ) :
    QLetter.fin ∈ ((queueOf N k₀ d).run c i).2 := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [QueueMachine.run_succ]
    generalize (queueOf N k₀ d).run c i = e at ih
    obtain ⟨s, w⟩ := e
    cases w with
    | nil => exact ih
    | cons a w =>
      show QLetter.fin ∈ w ++ (queueOf N k₀ d).out s a
      rcases List.mem_cons.1 ih with rfl | h1
      · exact List.mem_append_right _ (fin_mem_out N k₀ d s)
      · exact List.mem_append_left _ h1

/-- The states with a statement in a given set, and the two final states. -/
def InSet (T : Set (StackStmt K G Λ σ)) : Set (Ctrl K G Λ σ)
  | .inl (q, _, _) => q ∈ T
  | .inr _ => True

omit [DecidableEq K] in
theorem inSet_finite [Finite σ] {T : Set (StackStmt K G Λ σ)} (hT : T.Finite) : (InSet T).Finite := by
  have h1 : (Sum.inl '' (T ×ˢ (Set.univ : Set (σ × Mode))) ∪ Set.range Sum.inr :
      Set (Ctrl K G Λ σ)).Finite :=
    ((hT.prod Set.finite_univ).image _).union (Set.finite_range _)
  refine h1.subset fun s hs => ?_
  rcases s with ⟨q, v, m⟩ | b
  · exact Or.inl ⟨(q, v, m), ⟨hs, trivial⟩, rfl⟩
  · exact Or.inr ⟨b, rfl⟩

/-- A set of statements that is closed under the parts of a statement and under the jumps. -/
structure Closed (T : Set (StackStmt K G Λ σ)) : Prop where
  push : ∀ k f q, push k f q ∈ T → q ∈ T
  peek : ∀ k f q, peek k f q ∈ T → q ∈ T
  pop : ∀ k f q, pop k f q ∈ T → q ∈ T
  load : ∀ a q, load a q ∈ T → q ∈ T
  branch : ∀ p q₁ q₂, branch p q₁ q₂ ∈ T → q₁ ∈ T ∧ q₂ ∈ T
  goto : ∀ l, goto l ∈ T → ∀ v, N (l v) ∈ T

theorem next_mem {T : Set (StackStmt K G Λ σ)} (hT : Closed N T) (s : Ctrl K G Λ σ) (hs : s ∈ InSet T)
    (a : QLetter K G) : (queueOf N k₀ d).next s a ∈ InSet T := by
  rcases s with ⟨q, v, m⟩ | b
  · have hq : q ∈ T := hs
    cases m with
    | copy => cases a <;> exact hq
    | look =>
      cases q with
      | peek k f q => cases a <;> exact hT.peek k f q hq
      | pop k f q => cases a <;> exact hT.pop k f q hq
      | halt => cases a <;> first | exact hq | exact trivial
      | push k f q => cases a <;> exact hq
      | load a' q => cases a <;> exact hq
      | branch p q₁ q₂ => cases a <;> exact hq
      | goto l => cases a <;> exact hq
    | seek =>
      cases q with
      | push k f q =>
        cases a with
        | mark k' =>
          show (seekAct N k₀ (TM2.Stmt.push k f q) v (.mark k')).1 ∈ InSet T
          by_cases hk : k' = k
          · rw [show seekAct N k₀ (TM2.Stmt.push k f q) v (.mark k') = _ from if_pos hk]
            exact hT.push k f q hq
          · rw [show seekAct N k₀ (TM2.Stmt.push k f q) v (.mark k') = _ from if_neg hk]
            exact hq
        | sym g => exact hq
        | fin => exact hq
      | peek k f q =>
        cases a with
        | mark k' =>
          show (seekAct N k₀ (TM2.Stmt.peek k f q) v (.mark k')).1 ∈ InSet T
          by_cases hk : k' = k
          · rw [show seekAct N k₀ (TM2.Stmt.peek k f q) v (.mark k') = _ from if_pos hk]
            exact hq
          · rw [show seekAct N k₀ (TM2.Stmt.peek k f q) v (.mark k') = _ from if_neg hk]
            exact hq
        | sym g => exact hq
        | fin => exact hq
      | pop k f q =>
        cases a with
        | mark k' =>
          show (seekAct N k₀ (TM2.Stmt.pop k f q) v (.mark k')).1 ∈ InSet T
          by_cases hk : k' = k
          · rw [show seekAct N k₀ (TM2.Stmt.pop k f q) v (.mark k') = _ from if_pos hk]
            exact hq
          · rw [show seekAct N k₀ (TM2.Stmt.pop k f q) v (.mark k') = _ from if_neg hk]
            exact hq
        | sym g => exact hq
        | fin => exact hq
      | halt =>
        cases a with
        | mark k' =>
          show (seekAct N k₀ TM2.Stmt.halt v (.mark k')).1 ∈ InSet T
          by_cases hk : k' = k₀
          · rw [show seekAct N k₀ TM2.Stmt.halt v (.mark k') = _ from if_pos hk]
            exact hq
          · rw [show seekAct N k₀ TM2.Stmt.halt v (.mark k') = _ from if_neg hk]
            exact hq
        | sym g => exact hq
        | fin => exact hq
      | load a' q => cases a <;> first | exact hq | exact hT.load a' q hq
      | branch p q₁ q₂ =>
        cases a with
        | mark k' => exact hq
        | sym g => exact hq
        | fin =>
          show cond (p v) q₁ q₂ ∈ T
          cases p v
          · exact (hT.branch p q₁ q₂ hq).2
          · exact (hT.branch p q₁ q₂ hq).1
      | goto l => cases a <;> first | exact hq | exact hT.goto l hq v
  · exact trivial

omit [DecidableEq K] in
/-- The statements of the labels in a supported set, together with one jump into the set. -/
theorem closed_of_supports [Inhabited Λ] {Y : Finset Λ} (hY : TM2.Supports N Y) {f : σ → Λ}
    (hf : ∀ v, f v ∈ Y) :
    Closed N ({q | ∃ l ∈ Y, q ∈ TM2.stmts₁ (N l)} ∪ {TM2.Stmt.goto f}) := by
  have part : ∀ {p q : StackStmt K G Λ σ}, p ∈ TM2.stmts₁ q → q ≠ TM2.Stmt.goto f →
      q ∈ ({q | ∃ l ∈ Y, q ∈ TM2.stmts₁ (N l)} ∪ {TM2.Stmt.goto f} : Set (StackStmt K G Λ σ)) →
        p ∈ ({q | ∃ l ∈ Y, q ∈ TM2.stmts₁ (N l)} ∪ {TM2.Stmt.goto f} : Set (StackStmt K G Λ σ)) := by
    intro p q hp hne hq
    rcases hq with ⟨l, hl, hq⟩ | hq
    · exact Or.inl ⟨l, hl, TM2.stmts₁_trans hq hp⟩
    · exact absurd hq hne
  classical
  refine ⟨fun k g q h => part ?_ (by simp) h, fun k g q h => part ?_ (by simp) h,
    fun k g q h => part ?_ (by simp) h, fun a q h => part ?_ (by simp) h,
    fun p q₁ q₂ h => ⟨part ?_ (by simp) h, part ?_ (by simp) h⟩, fun l h v => ?_⟩
  · simp [TM2.stmts₁, TM2.stmts₁_self]
  · simp [TM2.stmts₁, TM2.stmts₁_self]
  · simp [TM2.stmts₁, TM2.stmts₁_self]
  · simp [TM2.stmts₁, TM2.stmts₁_self]
  · simp [TM2.stmts₁, TM2.stmts₁_self]
  · simp [TM2.stmts₁, TM2.stmts₁_self]
  · have h1 : l v ∈ Y := by
      rcases h with ⟨j, hj, h⟩ | h
      · exact TM2.stmts₁_supportsStmt_mono h (hY.2 j hj) v
      · have h2 : l = f := TM2.Stmt.goto.inj h
        rw [h2]
        exact hf v
    exact Or.inl ⟨l v, h1, TM2.stmts₁_self⟩

end Simulation

end ObservationBoundary.Meta.MatrixTermination
