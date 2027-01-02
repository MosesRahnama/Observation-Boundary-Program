import Std

/-!
# A depth cutoff for ordinary completion

Words denote strings of unary symbols above one common tail. The two initial
rules are AC to C and CDD to DC. The formation of a critical pair uses
prefix agreement, since the two tails are independent variables.
-/

set_option autoImplicit false

namespace OverlapDepth

inductive Letter where
  | A | C | D
  deriving DecidableEq, Repr

open Letter
abbrev Word := List Letter

inductive Rule where
  | p (i : Nat)
  | q
  deriving DecidableEq, Repr

open Rule

def ds (i : Nat) : Word := List.replicate i D
def tail (i : Nat) : Word := ds i ++ [C]

def lhs : Rule → Word
  | p i => A :: tail i
  | q => [C,D,D]

def rhs : Rule → Word
  | p i => tail i
  | q => [D,C]

def active (n : Nat) : Rule → Prop
  | p i => i ≤ n
  | q => True

@[simp] theorem ds_len (n : Nat) : (ds n).length = n := by simp [ds]
@[simp] theorem tail_len (n : Nat) : (tail n).length = n+1 := by simp [tail]
@[simp] theorem tail_zero : tail 0 = [C] := rfl
theorem ds_succ (n : Nat) : ds (n+1) = D :: ds n := by
  simp [ds, List.replicate_succ]
theorem tail_succ (n : Nat) : tail (n+1) = D :: tail n := by
  simp [tail, ds_succ]

theorem shorter (r : Rule) : (lhs r).length = (rhs r).length + 1 := by
  cases r <;> simp [lhs, rhs]

/-- Two words agree up to the end of the shorter one. -/
def agree : Word → Word → Prop
  | [], _ => True
  | _ :: _, [] => True
  | a :: u, b :: v => a = b ∧ agree u v

def Overlap (r s : Rule) (k : Nat) : Prop :=
  k < (lhs r).length ∧ agree ((lhs r).drop k) (lhs s)

theorem agree_tail (i j : Nat) : agree (tail i) (tail j) ↔ i = j := by
  induction i generalizing j with
  | zero => cases j <;> simp [tail_succ, agree]
  | succ i ih => cases j <;> simp [tail_succ, agree, ih]

theorem head_clash (a : Word) (s : Rule) : ¬ agree (D :: a) (lhs s) := by
  cases s <;> simp [lhs, agree]

theorem tail_overlap (i k : Nat) (s : Rule) :
    (k < (tail i).length ∧ agree ((tail i).drop k) (lhs s)) ↔ k = i ∧ s = q := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => cases s <;> simp [lhs, agree]
    | succ k => simp
  | succ i ih =>
    cases k with
    | zero => simp [tail_succ, head_clash]
    | succ k => simpa only [tail_succ, List.length_cons, List.drop_succ_cons,
        Nat.succ_lt_succ_iff, Nat.succ.injEq] using ih k

/-- All ordered rule pairs, including inclusions and root overlaps. -/
theorem overlap_iff (r s : Rule) (k : Nat) :
    Overlap r s k ↔ (k = 0 ∧ r = s) ∨ (∃ i, r = p i ∧ s = q ∧ k = i+1) := by
  cases r with
  | p i =>
    cases k with
    | zero => cases s <;> simp [Overlap, lhs, agree, agree_tail]
    | succ k =>
      have h : Overlap (p i) s (k+1) ↔ k = i ∧ s = q := by
        unfold Overlap
        rw [show lhs (p i) = A :: tail i from rfl, List.length_cons,
          Nat.succ_lt_succ_iff, List.drop_succ_cons, tail_overlap]
      simp only [h, Nat.succ_ne_zero, false_and, false_or, Rule.p.injEq,
        Nat.succ.injEq, and_comm]
      constructor
      · exact fun h => ⟨i,rfl,h⟩
      · rintro ⟨j,rfl,hj⟩
        exact hj
  | q =>
    match k with
    | 0 => cases s <;> simp [Overlap, lhs, agree]
    | 1 => cases s <;> simp [Overlap, lhs, agree]
    | 2 => cases s <;> simp [Overlap, lhs, agree]
    | k+3 =>
      simp [Overlap, lhs]
      omega

/-- Ordinary rewriting in arbitrary left and right contexts. -/
def Step (n : Nat) (x y : Word) : Prop :=
  ∃ (r : Rule) (u v : Word), active n r ∧ x = u ++ lhs r ++ v ∧ y = u ++ rhs r ++ v

inductive Steps (n : Nat) : Word → Word → Prop
  | refl (x) : Steps n x x
  | cons {x y z} : Step n x y → Steps n y z → Steps n x z

def Join (n : Nat) (x y : Word) : Prop := ∃ z, Steps n x z ∧ Steps n y z
def Normal (n : Nat) (x : Word) : Prop := ∀ y, ¬ Step n x y

theorem drop_one {n : Nat} {x y : Word} (h : Step n x y) :
    x.length = y.length + 1 := by
  obtain ⟨r,u,v,_,rfl,rfl⟩ := h
  simp only [List.length_append, shorter]
  omega

theorem agree_suffix (a b : Word) : agree (a ++ b) a := by
  induction a with
  | nil => cases b <;> simp [agree]
  | cons _ _ ih => simp [agree, ih]

theorem lhs_overlap {r s : Rule} {u v : Word} (h : lhs r = u ++ lhs s ++ v) :
    Overlap r s u.length := by
  unfold Overlap
  rw [h, List.append_assoc, List.drop_left]
  refine ⟨?_, agree_suffix _ _⟩
  simp only [List.length_append, shorter]
  omega

/-- A left side contains no left side except itself at the root. -/
theorem reduced {r s : Rule} {u v : Word} (h : lhs r = u ++ lhs s ++ v) :
    r = s ∧ u = [] ∧ v = [] := by
  have eq := congrArg List.length h
  simp only [List.length_append] at eq
  rcases (overlap_iff _ _ _).mp (lhs_overlap h) with ⟨_,rfl⟩ | ⟨i,rfl,rfl,hk⟩
  · exact ⟨rfl,List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega)⟩
  · simp [lhs] at eq
    omega

theorem normal_tail (n i : Nat) : Normal n (tail i) := by
  rintro y ⟨r,u,v,_,he,_⟩
  have h : lhs (p i) = (A :: u) ++ lhs r ++ v := by
    change A :: tail i = A :: (u ++ lhs r ++ v)
    rw [he]
  have e := (reduced h).2.1
  cases e

theorem normal_rhs (n : Nat) (r : Rule) : Normal n (rhs r) := by
  cases r with
  | p i => exact normal_tail n i
  | q => exact normal_tail n 1

theorem normal_future {n i : Nat} (lt : n < i) : Normal n (lhs (p i)) := by
  rintro y ⟨r,u,v,hr,he,_⟩
  obtain ⟨rfl,_,_⟩ := reduced he
  exact Nat.not_le_of_lt lt hr

theorem normal_steps {n : Nat} {x y : Word} (hx : Normal n x) (h : Steps n x y) :
    x = y := by
  cases h with
  | refl => rfl
  | cons h _ => exact False.elim (hx _ h)

/-- The two reductions of the shortest common overlap word, inner first. -/
def inner (r s : Rule) (k : Nat) : Word :=
  (lhs r).take k ++ rhs s ++ ((lhs r).drop k).drop (lhs s).length
def outer (r s : Rule) (k : Nat) : Word :=
  rhs r ++ (lhs s).drop ((lhs r).drop k).length

theorem tail_parts (i : Nat) :
    (tail i).take i = ds i ∧ (tail i).drop i = [C] := by
  simp [tail]

theorem ds_end (i : Nat) : ds i ++ [D] = ds (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [ds_succ i, List.cons_append, ih, ds_succ (i+1)]

theorem pair_inner (i : Nat) : inner (p i) q (i+1) = lhs (p (i+1)) := by
  simp only [inner, lhs, rhs, List.take_succ_cons, List.drop_succ_cons,
    (tail_parts i).1, (tail_parts i).2]
  change (A :: ds i) ++ [D,C] ++ [] = A :: tail (i+1)
  rw [List.append_nil, List.cons_append]
  have h : ds i ++ [D,C] = tail (i+1) := by
    unfold tail
    rw [← ds_end i, List.append_assoc]
    rfl
  exact congrArg (List.cons A) h

theorem pair_outer (i : Nat) : outer (p i) q (i+1) = ds i ++ lhs q := by
  simp only [outer, lhs, rhs, List.drop_succ_cons, (tail_parts i).2]
  change tail i ++ [D,D] = ds i ++ [C,D,D]
  simp [tail]

theorem outer_step (n i : Nat) : Step n (outer (p i) q (i+1)) (rhs (p (i+1))) := by
  refine ⟨q,ds i,[],trivial,?_,?_⟩
  · rw [List.append_nil, pair_outer]
  · change tail (i+1) = ds i ++ [D,C] ++ []
    unfold tail
    rw [List.append_nil, ← ds_end i, List.append_assoc]
    rfl

theorem resolved {n i : Nat} (h : i < n) :
    Join n (inner (p i) q (i+1)) (outer (p i) q (i+1)) := by
  rw [pair_inner]
  refine ⟨rhs (p (i+1)), .cons ?_ (.refl _), .cons (outer_step n i) (.refl _)⟩
  exact ⟨p (i+1),[],[],h,by simp,by simp⟩

theorem no_A_right (s : Rule) : A ∉ rhs s := by
  cases s <;> simp [rhs, tail, ds]

theorem no_A_steps {n : Nat} {x y : Word} (hx : A ∉ x) (h : Steps n x y) :
    A ∉ y := by
  induction h with
  | refl => exact hx
  | cons h _ ih =>
    apply ih
    obtain ⟨r,u,v,_,rfl,rfl⟩ := h
    simp only [List.mem_append, not_or] at hx ⊢
    exact ⟨⟨hx.1.1, no_A_right r⟩, hx.2⟩

theorem unresolved (i : Nat) :
    ¬ Join i (inner (p i) q (i+1)) (outer (p i) q (i+1)) := by
  rw [pair_inner, pair_outer]
  rintro ⟨z,h₁,h₂⟩
  have hz := normal_steps (normal_future (Nat.lt_succ_self i)) h₁
  subst z
  have hn := no_A_steps (by simp [ds, lhs]) h₂
  exact hn (by simp [lhs])

theorem self_join (n : Nat) (r : Rule) :
    Join n (inner r r 0) (outer r r 0) := by
  simp only [inner, outer, List.take_zero, List.nil_append, List.drop_zero,
    List.drop_length, List.append_nil]
  exact ⟨rhs r,.refl _,.refl _⟩

def Pending (n : Nat) (r s : Rule) (k : Nat) : Prop :=
  active n r ∧ active n s ∧ Overlap r s k ∧ ¬ Join n (inner r s k) (outer r s k)

theorem pending_iff (n : Nat) (r s : Rule) (k : Nat) :
    Pending n r s k ↔ r = p n ∧ s = q ∧ k = n+1 := by
  constructor
  · rintro ⟨hr,_,ho,hj⟩
    rcases (overlap_iff _ _ _).mp ho with ⟨rfl,rfl⟩ | ⟨i,rfl,rfl,rfl⟩
    · exact False.elim (hj (self_join n r))
    · change i ≤ n at hr
      have e : i = n := by
        have hn : ¬ i < n := fun h => hj (resolved h)
        omega
      subst i
      exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨Nat.le_refl _,trivial,(overlap_iff _ _ _).mpr (.inr ⟨n,rfl,rfl,rfl⟩),unresolved n⟩

/-- A normalized critical pair with the longer side first. -/
def Inference (permit : Nat → Prop) (n : Nat) (l r : Word) : Prop :=
  ∃ a b k, Pending n a b k ∧ permit k ∧
    Steps n (inner a b k) l ∧ Steps n (outer a b k) r ∧
    Normal n l ∧ Normal n r ∧ r.length < l.length

theorem extension_iff (permit : Nat → Prop) (n : Nat) :
    Inference permit n (lhs (p (n+1))) (rhs (p (n+1))) ↔ permit (n+1) := by
  constructor
  · rintro ⟨a,b,k,h,hk,_⟩
    rw [(pending_iff n a b k).mp h |>.2.2] at hk
    exact hk
  · intro h
    refine ⟨p n,q,n+1,(pending_iff _ _ _ _).mpr ⟨rfl,rfl,rfl⟩,h,?_,
      .cons (outer_step n n) (.refl _), normal_future (Nat.lt_succ_self n),
      normal_rhs _ _, ?_⟩
    · rw [pair_inner]
      exact .refl _
    · rw [shorter]
      exact Nat.lt_succ_self _

theorem next_set (n : Nat) (r : Rule) :
    active (n+1) r ↔ active n r ∨ r = p (n+1) := by
  cases r <;> simp [active] <;> omega

def Saturated (permit : Nat → Prop) (n : Nat) : Prop :=
  ∀ a b k, Pending n a b k → ¬ permit k

theorem stop_iff (permit : Nat → Prop) (n : Nat) :
    Saturated permit n ↔ ¬ permit (n+1) := by
  constructor
  · intro h
    exact h (p n) q (n+1) ((pending_iff _ _ _ _).mpr ⟨rfl,rfl,rfl⟩)
  · intro h a b k hp
    rw [((pending_iff _ _ _ _).mp hp).2.2]
    exact h

/-- Each unrestricted stage admits the new rule. Each finite bound admits
exactly the preceding extensions and no unjoinable pair at the last stage. -/
theorem all_cutoffs :
    (∀ n, Inference (fun _ => True) n (lhs (p (n+1))) (rhs (p (n+1)))) ∧
    (∀ d, (∀ n, n < d → Inference (fun k => k ≤ d) n
      (lhs (p (n+1))) (rhs (p (n+1)))) ∧ Saturated (fun k => k ≤ d) d) := by
  refine ⟨fun n => (extension_iff _ _).mpr trivial, fun d => ⟨?_,?_⟩⟩
  · exact fun n h => (extension_iff _ _).mpr h
  · exact (stop_iff _ _).mpr (Nat.not_succ_le_self d)

/-- The outer branch has no alternative first step. -/
theorem only_outer (n i : Nat) {w : Word} (h : Step n (ds i ++ lhs q) w) :
    w = rhs (p (i+1)) := by
  obtain ⟨r,u,v,_,he,hy⟩ := h
  have hu : r = q ∧ u = ds i ∧ v = [] := by
    clear hy
    induction i generalizing u with
    | zero =>
      change lhs q = u ++ lhs r ++ v at he
      obtain ⟨h₁,h₂,h₃⟩ := reduced he
      exact ⟨h₁.symm,h₂,h₃⟩
    | succ i ih =>
      rw [ds_succ, List.cons_append] at he
      cases u with
      | nil => cases r <;> simp [lhs] at he
      | cons a u =>
        rw [List.cons_append, List.cons_append] at he
        obtain ⟨rfl,h'⟩ := List.cons.inj he
        obtain ⟨rfl,rfl,rfl⟩ := ih u h'
        exact ⟨rfl, (ds_succ _).symm, rfl⟩
  obtain ⟨rfl,rfl,rfl⟩ := hu
  rw [hy,List.append_nil]
  change ds i ++ [D,C] = tail (i+1)
  unfold tail
  rw [← ds_end, List.append_assoc]
  rfl

theorem only_inner {n i : Nat} {w : Word} (h : Step n (lhs (p i)) w) :
    i ≤ n ∧ w = rhs (p i) := by
  obtain ⟨r,u,v,hr,he,hy⟩ := h
  obtain ⟨rfl,rfl,rfl⟩ := reduced he
  exact ⟨hr,by simpa using hy⟩

theorem outer_normalizes (n i : Nat) {w : Word}
    (h : Steps n (outer (p i) q (i+1)) w) (hw : Normal n w) :
    w = rhs (p (i+1)) := by
  rw [pair_outer] at h
  cases h with
  | refl =>
    have hs := outer_step n i
    rw [pair_outer] at hs
    exact (hw _ hs).elim
  | cons hs ht =>
    rw [only_outer n i hs] at ht
    exact (normal_steps (normal_rhs _ _) ht).symm

/-- The move uses only orientation, normalization and syntactic overlaps. -/
def Adds (permit : Nat → Prop) (n : Nat) (l r : Word) : Prop :=
  ∃ a b k, active n a ∧ active n b ∧ Overlap a b k ∧ permit k ∧
    Steps n (inner a b k) l ∧ Steps n (outer a b k) r ∧
    Normal n l ∧ Normal n r ∧ l ≠ r

theorem adds_iff (permit : Nat → Prop) (n : Nat) (l r : Word) :
    Adds permit n l r ↔ permit (n+1) ∧ l = lhs (p (n+1)) ∧ r = rhs (p (n+1)) := by
  constructor
  · rintro ⟨a,b,k,ha,_,ho,hk,hl,hr,hnl,hnr,hne⟩
    rcases (overlap_iff _ _ _).mp ho with ⟨rfl,rfl⟩ | ⟨i,rfl,rfl,rfl⟩
    · simp only [inner,outer,List.take_zero,List.drop_zero,List.append_nil,List.nil_append,
        List.drop_length] at hl hr
      exact (hne ((normal_steps (normal_rhs _ _) hl).symm.trans
        (normal_steps (normal_rhs _ _) hr))).elim
    · have hR := outer_normalizes n i hr hnr
      rw [pair_inner] at hl
      have hL : l = lhs (p (i+1)) ∧ n < i+1 := by
        cases hl with
        | refl =>
          refine ⟨rfl, Nat.lt_of_not_ge ?_⟩
          intro hi
          exact hnl (rhs (p (i+1))) ⟨p (i+1),[],[],hi,by simp,by simp⟩
        | cons h₁ h₂ =>
          rw [(only_inner h₁).2] at h₂
          exact (hne ((normal_steps (normal_rhs _ _) h₂).symm.trans hR.symm)).elim
      change i ≤ n at ha
      have hi : i = n := by omega
      subst i
      exact ⟨hk,hL.1,hR⟩
  · rintro ⟨hk,rfl,rfl⟩
    obtain ⟨a,b,k,⟨ha,hb,ho,_⟩,had,hl,hr,hnl,hnr,hlen⟩ :=
      (extension_iff permit n).mpr hk
    exact ⟨a,b,k,ha,hb,ho,had,hl,hr,hnl,hnr,fun eq => (Nat.ne_of_lt hlen)
      (congrArg List.length eq.symm)⟩

def Extend (permit : Nat → Prop) (n m : Nat) : Prop :=
  ∃ l r, Adds permit n l r ∧
    ∀ a, active m a ↔ active n a ∨ (lhs a = l ∧ rhs a = r)

theorem extend_iff (permit : Nat → Prop) (n m : Nat) :
    Extend permit n m ↔ permit (n+1) ∧ m = n+1 := by
  constructor
  · rintro ⟨l,r,h,hset⟩
    obtain ⟨hperm,rfl,rfl⟩ := (adds_iff _ _ _ _).mp h
    have h₁ : n+1 ≤ m := (hset (p (n+1))).mpr (.inr ⟨rfl,rfl⟩)
    rcases (hset (p m)).mp (Nat.le_refl _) with hm | ⟨he,_⟩
    · change m ≤ n at hm
      omega
    · have eq := congrArg List.length he
      simp [lhs] at eq
      exact ⟨hperm,by omega⟩
  · rintro ⟨hp,rfl⟩
    refine ⟨_,_,(adds_iff _ _ _ _).mpr ⟨hp,rfl,rfl⟩,fun a => ?_⟩
    rw [next_set]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨he,_⟩
      exact (reduced (r := a) (s := p (n+1)) (u := []) (v := []) (by simpa using he)).1

/-- Beginning with stage zero, the identity sequence is the unrestricted
run. Its prefix through d is maximal at depth bound d. -/
theorem answer :
    (∀ n, Extend (fun _ => True) n (n+1)) ∧
    (∀ d, (∀ n, n < d → Extend (fun k => k ≤ d) n (n+1)) ∧
          (∀ m, ¬ Extend (fun k => k ≤ d) d m)) := by
  refine ⟨fun n => (extend_iff _ _ _).mpr ⟨trivial,rfl⟩, fun d => ⟨?_,?_⟩⟩
  · exact fun n h => (extend_iff _ _ _).mpr ⟨h,rfl⟩
  · intro m h
    exact Nat.not_succ_le_self _ ((extend_iff _ _ _).mp h).1

end OverlapDepth
