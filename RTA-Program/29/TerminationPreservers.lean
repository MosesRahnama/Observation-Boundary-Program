import Std

/-!
# Invariant relations preserving termination

A relation is directed from a source to a reduct. Subterm descent has
the same direction. Symbols can have any finite arity, including zero.
-/

set_option autoImplicit false

namespace TerminationPreservers

def SN {X : Type} (R : X → X → Prop) : Prop :=
  ∀ x, Acc (fun y x => R x y) x

def SumRel {X : Type} (R S : X → X → Prop) : X → X → Prop :=
  fun x y => R x y ∨ S x y

theorem measure_sn {X : Type} (R : X → X → Prop) (m : X → Nat)
    (h : ∀ x y, R x y → m y < m x) : SN R := by
  intro x
  suffices aux : ∀ n, ∀ t, m t < n → Acc (fun y x => R x y) t from
    aux (m x + 1) x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro t ht; omega
  | succ n ih =>
    intro t ht
    exact .intro t fun y hy => ih y (Nat.lt_of_lt_of_le (h t y hy) (Nat.le_of_lt_succ ht))

theorem no_cycle {X : Type} {R : X → X → Prop} (h : SN R) (x y : X)
    (a : R x y) (b : R y x) : False := by
  have hw := h x
  induction hw generalizing y with
  | intro x _ ih => exact ih y a x b a

theorem pullback {X : Type} {R T : X → X → Prop} (f : X → X)
    (hf : ∀ x y, R x y → T (f x) (f y)) (ht : SN T) : SN R := by
  intro a
  have aux : ∀ b, ∀ x, f x = b → Acc (fun y x => R x y) x := by
    intro b
    induction ht b with
    | intro b _ ih =>
      rintro x rfl
      exact .intro _ fun y h => ih _ (hf x y h) y rfl
  exact aux (f a) a rfl

theorem union_sn {X : Type} (R S : X → X → Prop) (hr : SN R) (hs : SN S)
    (tr : ∀ x y z, S x y → S y z → S x z)
    (liftStep : ∀ x y z, S x y → R y z → ∃ t, R x t ∧ S t z) :
    SN (SumRel R S) := by
  have accessible : ∀ x, Acc (fun y x => R x y) x →
      Acc (fun y x => SumRel R S x y) x := by
    intro x a
    -- The auxiliary predicate includes every point below the current source.
    let P := fun x => ∀ z, (x = z ∨ S x z) → Acc (fun y x => SumRel R S x y) z
    suffices aux : ∀ w, Acc (fun y x => R x y) w → P w from aux x a x (.inl rfl)
    intro w hw
    induction hw with
    | intro w _ outer =>
      intro z hz
      induction hs z with
      | intro z _ inner =>
        apply Acc.intro
        intro b hb
        rcases hb with step | small
        · rcases hz with same | lower
          · subst z
            exact outer b step b (.inl rfl)
          · obtain ⟨c,hc,hcb⟩ := liftStep w z b lower step
            exact outer c hc b (.inr hcb)
        · apply inner b small
          rcases hz with same | lower
          · subst z
            exact .inr small
          · exact .inr (tr w z b lower small)
  exact fun x => accessible x (hr x)

structure Sig where
  sym : Type
  ar : sym → Nat

inductive T (L : Sig) where
  | var (x : Nat)
  | app (f : L.sym) (u : Fin (L.ar f) → T L)

open T
variable {L : Sig}

abbrev Rel (L : Sig) := T L → T L → Prop
abbrev Sub (L : Sig) := Nat → T L

def inst (σ : Sub L) : T L → T L
  | var x => σ x
  | app f u => app f fun i => inst σ (u i)

theorem subst_comp (σ τ : Sub L) (t : T L) :
    inst σ (inst τ t) = inst (fun i => inst σ (τ i)) t := by
  induction t with
  | var => rfl
  | app f u ih =>
    simp only [inst]
    exact congrArg (app f) (funext ih)

def Ground (t : T L) : Prop := ∀ σ, inst σ t = t

def Grounds (σ : Sub L) : Prop := ∀ i, Ground (σ i)

theorem inst_ground {σ : Sub L} (hg : Grounds σ) (t : T L) : Ground (inst σ t) := by
  intro τ
  rw [subst_comp, show (fun i => inst τ (σ i)) = σ from funext fun i => hg i τ]

def Stable (R : Rel L) : Prop := ∀ σ x y, R x y → R (inst σ x) (inst σ y)

def Mono (R : Rel L) : Prop :=
  ∀ (f : L.sym) (u v : Fin (L.ar f) → T L) (i : Fin (L.ar f)),
    (∀ j, j ≠ i → u j = v j) → R (u i) (v i) → R (app f u) (app f v)

def Safe (S : Rel L) : Prop :=
  ∀ R : Rel L, Stable R → Mono R → SN R → SN (SumRel R S)

inductive Proper : T L → T L → Prop where
  | child {f : L.sym} (u : Fin (L.ar f) → T L) (i : Fin (L.ar f)) :
      Proper (app f u) (u i)
  | deeper {f : L.sym} (u : Fin (L.ar f) → T L) (i : Fin (L.ar f)) {z} :
      Proper (u i) z → Proper (app f u) z

theorem proper_stable : Stable (L := L) Proper := by
  intro σ x y h
  induction h with
  | child u i => exact .child (fun j => inst σ (u j)) i
  | deeper u i _ ih => exact .deeper (fun j => inst σ (u j)) i ih

theorem proper_trans (x y z : T L) (a : Proper x y) (b : Proper y z) :
    Proper x z := by
  induction a with
  | child u i => exact .deeper u i b
  | deeper u i _ ih => exact .deeper u i (ih b)

theorem proper_sn : SN (Proper (L := L)) := by
  intro x
  induction x with
  | var i =>
    apply Acc.intro
    intro y hy
    cases hy
  | app f u ih =>
    apply Acc.intro
    intro y hy
    cases hy with
    | child _ i => exact ih i
    | deeper _ i h => exact (ih i).inv h

theorem proper_lift {R : Rel L} (m : Mono R) (x y z : T L) (h : Proper x y)
    (g : R y z) : ∃ w, R x w ∧ Proper w z := by
  have frame (f : L.sym) (u : Fin (L.ar f) → T L) (i : Fin (L.ar f))
      (v : T L) (hv : R (u i) v) :
      ∃ w : Fin (L.ar f) → T L, R (app f u) (app f w) ∧ w i = v := by
    let w := fun j => if j = i then v else u j
    exact ⟨w, m f u w i (by intro j hj; simp [w, hj]) (by simpa [w] using hv),
      by simp [w]⟩
  induction h with
  | @child f u i =>
    obtain ⟨w,hw,hw'⟩ := frame f u i z g
    exact ⟨app f w,hw,hw' ▸ Proper.child w i⟩
  | @deeper f u i _ _ ih =>
    obtain ⟨v,hv,hp⟩ := ih g
    obtain ⟨w,hw,hw'⟩ := frame f u i v hv
    exact ⟨app f w,hw,.deeper w i (hw'.symm ▸ hp)⟩

theorem proper_safe : Safe (L := L) Proper :=
  fun R _ m h => union_sn R Proper h proper_sn proper_trans (proper_lift m)


theorem sum_strict {n : Nat} (u v : Fin n → Nat) (i : Fin n)
    (eq : ∀ j, j ≠ i → u j = v j) (lt : u i < v i) :
    ((List.finRange n).map u).sum < ((List.finRange n).map v).sum := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_cons, List.map_map, List.map_map,
      List.sum_cons, List.sum_cons]
    refine Fin.cases ?_ (fun k => ?_) i eq lt
    · intro e h
      have ee : u ∘ Fin.succ = v ∘ Fin.succ := funext fun j => e _ (Fin.succ_ne_zero j)
      rw [ee]
      omega
    · intro e h
      have e0 := e 0 (Ne.symm (Fin.succ_ne_zero k))
      have h' := ih (u ∘ Fin.succ) (v ∘ Fin.succ) k
        (fun j hj => e _ (fun he => hj (Fin.ext (Nat.succ.inj (congrArg Fin.val he))))) h
      omega

def total {n : Nat} (u : Fin n → Nat) := ((List.finRange n).map u).sum

theorem total_ge {n : Nat} (u : Fin n → Nat) (i : Fin n) :
    u i ≤ total u := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have h : total u = u 0 + total (u ∘ Fin.succ) := by
      simp [total, List.finRange_succ, List.map_map]
    rw [h]
    refine Fin.cases ?_ (fun k => ?_) i
    · omega
    · exact Nat.le_trans (ih (u ∘ Fin.succ) k) (Nat.le_add_left _ _)

theorem total_zero {n : Nat} (u : Fin n → Nat) (h : ∀ i, u i = 0) : total u = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : total u = u 0 + total (u ∘ Fin.succ) := by
      simp [total,List.finRange_succ,List.map_map]
    rw [eq,h,Nat.zero_add]
    exact ih _ (fun i => h _)

def nodes : T L → Nat
  | var _ => 1
  | app _ u => 1 + total fun i => nodes (u i)

theorem smaller {x y : T L} (h : Proper x y) : nodes y < nodes x := by
  induction h with
  | child u i =>
    rw [nodes]
    have h' := total_ge (fun j => nodes (u j)) i
    omega
  | deeper u i _ ih =>
    rw [nodes]
    have h' := total_ge (fun j => nodes (u j)) i
    omega

inductive RuleStep (l r : T L) : T L → T L → Prop where
  | base (σ : Sub L) : RuleStep l r (inst σ l) (inst σ r)
  | under (f : L.sym) (u v : Fin (L.ar f) → T L) (i : Fin (L.ar f)) :
      (∀ j, j ≠ i → u j = v j) → RuleStep l r (u i) (v i) →
      RuleStep l r (app f u) (app f v)

theorem rule_mono (l r : T L) : Mono (RuleStep l r) := RuleStep.under

theorem rule_stable (l r : T L) : Stable (RuleStep l r) := by
  intro σ x y h
  induction h with
  | base τ => rw [subst_comp,subst_comp]; exact .base _
  | under f u v i he _ ih =>
    exact .under f (fun j => inst σ (u j)) (fun j => inst σ (v j)) i
      (fun j hj => congrArg (inst σ) (he j hj)) ih

theorem id_inst (x : T L) : inst var x = x := by
  induction x with
  | var => rfl
  | app f u ih => exact congrArg (app f) (funext ih)

theorem forbidden {S : Rel L} (hs : Safe S) {s t : T L} (h : S s t)
    (wf : SN (RuleStep t s)) : False := by
  have h₀ := hs _ (rule_stable t s) (rule_mono t s) wf
  have st : RuleStep t s t s := by simpa only [id_inst] using (RuleStep.base (l := t) (r := s) var)
  exact no_cycle h₀ s t (.inr h) (.inl st)

theorem safe_ne {S : Rel L} (hs : Safe S) {s t : T L} (h : S s t) : s ≠ t := by
  rintro rfl
  have a := hs (fun _ _ => False) (by intro _ _ _ e; cases e)
    (by intro _ _ _ _ _ e; cases e)
    (measure_sn _ (fun _ => 0) (by intro _ _ e; cases e))
  exact no_cycle a s s (.inr h) (.inr h)

theorem project_sn {l r : T L} (h : Proper l r) : SN (RuleStep l r) := by
  apply measure_sn _ nodes
  intro x y e
  induction e with
  | base σ => exact smaller (proper_stable σ l r h)
  | under f u v i he _ ih =>
    simp only [nodes]
    exact Nat.add_lt_add_left (sum_strict (fun j => nodes (v j)) (fun j => nodes (u j)) i
      (fun j hj => congrArg nodes (he j hj).symm) ih) _

noncomputable section
open Classical

def occ (t : T L) : T L → Nat
  | var i => if var i = t then 1 else 0
  | app f u => (if app f u = t then 1 else 0) + total (fun i => occ t (u i))

theorem occ_self (t : T L) : 0 < occ t t := by
  cases t <;> simp [occ] <;> omega

theorem occ_zero {t u : T L} (ne : u ≠ t) (h : ¬ Proper u t) : occ t u = 0 := by
  induction u with
  | var => simp [occ,ne]
  | app f v ih =>
    rw [occ,if_neg ne,Nat.zero_add]
    apply total_zero
    intro i
    exact ih i (fun e => h (e ▸ Proper.child v i)) (fun e => h (.deeper v i e))

theorem reverse_ground {l r : T L} (hl : Ground l) (hr : Ground r)
    (ne : r ≠ l) (hp : ¬ Proper r l) : SN (RuleStep l r) := by
  by_cases h : Proper l r
  · exact project_sn h
  have dec : ∀ x y, RuleStep l r x y → (y = r ∨ Proper y r) ∧ occ l y < occ l x := by
    intro x y e
    induction e with
    | base σ =>
      rw [hl σ,hr σ,occ_zero ne hp]
      exact ⟨.inl rfl,occ_self l⟩
    | under f u v i he _ ih =>
      have hy : Proper (app f v) r := by
        rcases ih.1 with eq | hs
        · exact eq ▸ Proper.child v i
        · exact .deeper v i hs
      have hn : app f v ≠ l := by rintro rfl; exact h hy
      refine ⟨.inr hy,?_⟩
      simp only [occ, if_neg hn, Nat.zero_add]
      have hsum : total (fun j => occ l (v j)) < total (fun j => occ l (u j)) :=
        sum_strict _ _ i (fun j hj => congrArg (occ l) (he j hj).symm) ih.2
      exact Nat.lt_of_lt_of_le hsum (Nat.le_add_left _ _)
  exact measure_sn _ (occ l) fun x y h' => (dec x y h').2

def GroundTest (s t : T L) : Prop :=
  ∀ σ, Grounds σ → Proper (inst σ s) (inst σ t)

theorem test_stable : Stable (L := L) GroundTest := by
  intro τ s t h σ hg
  rw [subst_comp,subst_comp]
  exact h _ (fun i => inst_ground hg (τ i))

theorem universal_test {S : Rel L} (gs : ∃ a : T L, Ground a) (st : Stable S) :
    Safe S ↔ ∀ s t, S s t → GroundTest s t := by
  constructor
  · intro h s t e σ hg
    apply Classical.byContradiction
    intro hp
    have he := st σ s t e
    exact forbidden h he (reverse_ground (inst_ground hg _) (inst_ground hg _)
      (safe_ne h he) hp)
  · intro h R rs rm rn
    obtain ⟨a,ha⟩ := gs
    refine pullback (inst (fun _ => a)) ?_ (proper_safe R rs rm rn)
    intro x y hy
    rcases hy with r | e
    · exact .inl (rs _ x y r)
    · exact .inr (h x y e _ (fun _ => ha))

theorem greatest_ground (gs : ∃ a : T L, Ground a) :
    Stable (L := L) GroundTest ∧ Safe (L := L) GroundTest ∧
      ∀ R : Rel L, Stable R → Safe R → ∀ s t, R s t → GroundTest s t :=
  ⟨test_stable, (universal_test gs test_stable).mpr (fun _ _ h => h),
    fun _ st sf => (universal_test gs st).mp sf⟩

end


/-- A relation that disappears after substitution and cannot take two
successive steps preserves termination of every stable relation. -/
theorem erased_safe {S : Rel L} (σ : Sub L)
    (erase : ∀ x y, S x y → inst σ x = inst σ y)
    (single : ∀ x y z, S x y → S y z → False) : Safe S := by
  intro R st _ sn a
  have aux : ∀ w, ∀ x, inst σ x = w → Acc (fun y x => SumRel R S x y) x := by
    intro w
    induction sn w with
    | intro w _ ih =>
      intro x hx
      apply Acc.intro
      intro y h
      rcases h with r | s
      · have e := st σ x y r
        rw [hx] at e
        exact ih _ e y rfl
      · apply Acc.intro
        intro z e
        rcases e with r | s'
        · have e := st σ y z r
          rw [← erase x y s, hx] at e
          exact ih _ e z rfl
        · exact (single x y z s s').elim
  exact aux _ a rfl

def Contains (S U : Rel L) : Prop := ∀ x y, S x y → U x y

theorem no_common {S V : Rel L} (x y : T L) (a : S x y) (b : V y x) :
    ¬ ∃ M : Rel L, Safe M ∧ Contains S M ∧ Contains V M := by
  rintro ⟨M,safeM,h₁,h₂⟩
  have h := safeM (fun _ _ => False) (by intro _ _ _ e; cases e)
    (by intro _ _ _ _ _ e; cases e)
    (measure_sn _ (fun _ => 0) (by intro _ _ e; cases e))
  exact no_cycle h x y (.inr (h₁ x y a)) (.inr (h₂ y x b))

/-- Variables retain their names, and the added relation need not be invariant. -/
theorem no_greatest (L : Sig) :
    ¬ ∃ M : Rel L, Safe M ∧ ∀ S : Rel L, Safe S → Contains S M := by
  rintro ⟨M,hm,he⟩
  let V : Rel L := fun x y => x = var 0 ∧ y = var 1
  let U : Rel L := fun x y => x = var 1 ∧ y = var 0
  have h₀ : Safe V := by
    refine erased_safe (fun _ => var 0) ?_ ?_
    · rintro _ _ ⟨rfl,rfl⟩
      rfl
    · rintro _ _ _ ⟨rfl,rfl⟩ ⟨h,_⟩
      cases h
  have h₁ : Safe U := by
    refine erased_safe (fun _ => var 0) ?_ ?_
    · rintro _ _ ⟨rfl,rfl⟩
      rfl
    · rintro _ _ _ ⟨rfl,rfl⟩ ⟨h,_⟩
      cases h
  exact no_common (S := V) (V := U) (var 0) (var 1) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    ⟨M,hm,he V h₀,he U h₁⟩

end TerminationPreservers
