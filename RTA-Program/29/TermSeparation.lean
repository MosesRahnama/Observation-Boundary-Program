import TerminationPreservers

/-!
# Separation without constants

The interpretation remembers a finite collection of subterms. Two
incomparable roots receive one common color. A multiplier at only one
of the two transitions supplies strict descent.
-/

set_option autoImplicit false
open TerminationPreservers
open TerminationPreservers.T

namespace TermSeparation
noncomputable section
open Classical

variable {L : Sig}

def bare (L : Sig) := ∀ f : L.sym, 0 < L.ar f

inductive Color (L : Sig) where
  | lit (w : T L)
  | joint
  | blue
  | red
  | idx (n : Nat)

open Color

def decode : Color L → T L
  | lit w => w
  | _ => var 0

def plain {n : Nat} (v : Fin n → Color L) := ∀ i, v i = lit (decode (v i))

def get {n : Nat} (v : Fin n → Color L) (k : Nat) :=
  if hk : k < n then v ⟨k,hk⟩ else blue

def pair : Color L → Color L → Color L
  | blue, red | red, blue => lit (var 0)
  | lit (var i), blue | lit (var i), red => lit (var (i+1))
  | blue, blue => red
  | _, _ => blue

structure Spec (L : Sig) where
  pos : bare L
  h : L.sym
  g : L.sym
  width : h = g → 1 < L.ar h
  s : T L
  t : T L

variable (P : Spec L)

def aux (f : L.sym) (v : Fin (L.ar f) → Color L) : Color L :=
  if P.h = P.g then pair (get v 0) (get v 1)
  else if f = P.g then
    match get v 0 with
    | idx i => idx (i+1)
    | _ => idx 0
  else
    match get v 0 with
    | idx i => lit (var i)
    | _ => blue

def parse (x : T L) : Color L :=
  if x = P.s ∨ x = P.t then joint
  else if Proper P.s x ∨ Proper P.t x then lit x else blue

def paint (f : L.sym) (v : Fin (L.ar f) → Color L) : Color L :=
  if plain v then parse P (app f (fun i => decode (v i))) else aux P f v

def factor (K : Nat) (f : L.sym) (v : Fin (L.ar f) → Color L) : Nat :=
  if plain v ∧ app f (fun i => decode (v i)) = P.t then K else 1

def color : T L → Color L
  | var _ => blue
  | app f u => paint P f (fun i => color (u i))

def cost (K : Nat) : T L → Nat
  | var _ => 1
  | app f u => factor P K f (fun i => color P (u i)) * total (fun i => cost K (u i))

theorem total_scale {n : Nat} (u : Fin n → Nat) (z : Nat) :
    total (fun i => u i * z) = total u * z := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have add (v : Fin (n+1) → Nat) : total v = v 0 + total (v ∘ Fin.succ) := by
      simp [total, List.finRange_succ, List.map_map]
    rw [add,add u,Nat.add_mul]
    exact congrArg (u 0 * z + ·) (ih (u ∘ Fin.succ))

theorem total_pos {n : Nat} (hn : 0 < n) (a : Fin n → Nat) (ha : ∀ i, 0 < a i) :
    0 < total a := Nat.lt_of_lt_of_le (ha ⟨0,hn⟩) (total_ge a _)

theorem pos_factor {K : Nat} (hk : 0 < K) (f : L.sym) (c : Fin (L.ar f) → Color L) :
    0 < factor P K f c := by unfold factor; split <;> omega

theorem cost_pos {K : Nat} (hk : 0 < K) (x : T L) : 0 < cost P K x := by
  induction x with
  | var i => exact Nat.zero_lt_one
  | app f u ih =>
    rw [cost]
    exact Nat.mul_pos (pos_factor P hk f _) (total_pos (P.pos f) _ ih)

theorem rule_sn {K : Nat} (hk : 0 < K) (l r : T L)
    (cmp : ∀ τ, color P (inst τ l) = color P (inst τ r) ∧
      cost P K (inst τ r) < cost P K (inst τ l)) : SN (RuleStep l r) := by
  have aux' : ∀ x y, RuleStep l r x y → color P x = color P y ∧ cost P K y < cost P K x := by
    intro x y step
    induction step with
    | base σ => exact cmp σ
    | under f u v i he _ ih =>
      have same : (fun j => color P (u j)) = fun j => color P (v j) := by
        funext j
        by_cases hj : j = i
        · exact hj.symm ▸ ih.1
        · rw [he j hj]
      constructor
      · rw [color, color, same]
      · rw [cost, cost, same]
        exact Nat.mul_lt_mul_of_pos_left (sum_strict (fun j => cost P K (v j))
          (fun j => cost P K (u j)) i (fun j hj => congrArg _ (he j hj).symm) ih.2)
          (pos_factor P hk f _)
  exact measure_sn _ (cost P K) fun x y h => (aux' x y h).2

def ordinary (x : T L) := Proper P.s x ∨ Proper P.t x

def limit := nodes P.s + nodes P.t + 1

def level : Color L → Nat
  | blue | red => 0
  | joint => 1
  | lit x => limit P + 2 - min (nodes x) (limit P)
  | idx _ => limit P + 3

def diag (f : L.sym) (x : T L) := app f (fun _ => x)

theorem level_zero (c : Color L) : level P c = 0 ↔ c = blue ∨ c = red := by
  cases c <;> simp [level] <;> omega

theorem level_bd (c : Color L) : level P c ≤ limit P + 3 := by
  cases c <;> simp [level] <;> omega

theorem level_lit (x : T L) :
    level P (parse P (diag P.h x)) < level P (lit x) := by
  have le := smaller (Proper.child (f := P.h) (fun _ => x) ⟨0,P.pos P.h⟩)
  change nodes x < nodes (diag P.h x) at le
  unfold parse
  split
  · simp only [level]; omega
  · split
    · rename_i h
      have small : nodes (diag P.h x) < limit P := by
        unfold limit
        rcases h with h|h <;> have hs := smaller h <;> omega
      simp only [level]; omega
    · simp only [level]; omega

def spring : Color L → Color L
  | idx i => if P.h = P.g then blue else lit (var i)
  | blue => if P.h = P.g then red else blue
  | _ => blue

theorem diag_color (c : Color L) :
    paint P P.h (fun _ => c) =
    match c with
    | lit x => parse P (diag P.h x)
    | _ => spring P c := by
  have pos := P.pos P.h
  have hz : ¬ (∀ _ : Fin (L.ar P.h), False) := fun k => k ⟨0,pos⟩
  by_cases e : P.h = P.g
  · have h1 := P.width e
    cases c <;> simp only [paint, plain, decode, diag, aux, if_pos e,
      get, dif_pos h1, dif_pos pos, pair, spring] <;> simp [hz]
  · cases c <;> simp [paint, plain, decode, diag, aux, e, get, pos, spring, hz]

theorem diag_bound (x : T L) :
    level P (color P (diag P.h x)) ≤ level P (color P x) - 1 := by
  rw [diag, color, diag_color]
  cases h : color P x with
  | lit z => exact Nat.le_sub_one_of_lt (level_lit P z)
  | blue => by_cases e : P.h = P.g <;> simp [spring,e,level]
  | red | joint => simp [spring, level]
  | idx i => by_cases e : P.h = P.g <;> simp [spring, level, e]

def tower (f : L.sym) : Nat → T L → T L
  | 0, x => x
  | n+1, x => diag f (tower f n x)

def seed := tower P.h (limit P + 3) (var 0)

theorem inst_tower (σ : Sub L) (f : L.sym) (x : T L) (n : Nat) :
    inst σ (tower f n x) = tower f n (inst σ x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tower,diag,inst,ih]

theorem seed_color (σ : Sub L) :
    color P (inst σ (seed P)) = blue ∨ color P (inst σ (seed P)) = red := by
  have aux' (x : T L) (n : Nat) :
      level P (color P (tower P.h n x)) ≤ limit P + 3 - n := by
    induction n with
    | zero => exact level_bd P _
    | succ n ih =>
      rw [tower]
      have h := diag_bound P (tower P.h n x)
      omega
  rw [seed, inst_tower, ← level_zero]
  exact Nat.eq_zero_of_le_zero (by simpa using aux' (inst σ (var 0)) (limit P + 3))


def Scaled (x : T L) : Prop :=
  ∃ d : Nat, 0 < d ∧ ∀ (K : Nat) (σ : Sub L),
    cost P K (inst σ x) = d * cost P K (inst σ (seed P))

theorem scaled_seed : Scaled P (seed P) := ⟨1,Nat.zero_lt_one,fun _ _ => (Nat.one_mul _).symm⟩

theorem scaled_node (f : L.sym) (v : Fin (L.ar f) → T L)
    (hv : ∀ i, Scaled P (v i))
    (auxiliary : ∀ σ, ¬ plain (fun i => color P (inst σ (v i)))) :
    Scaled P (app f v) := by
  have choose (i) := Classical.choose_spec (hv i)
  let d := fun i => Classical.choose (hv i)
  refine ⟨total d,total_pos (P.pos f) d (fun i => (choose i).1),?_⟩
  intro K σ
  rw [inst,cost, factor, if_neg (fun h => auxiliary σ h.1), Nat.one_mul]
  have h : (fun i => cost P K (inst σ (v i))) =
      fun i => d i * cost P K (inst σ (seed P)) := funext fun i => (choose i).2 K σ
  rw [h,total_scale]

def Yields (c : Color L) : Prop :=
  ∃ x, Scaled P x ∧ ∀ σ, color P (inst σ x) = c

theorem nonlit {n : Nat} (v : Fin n → Color L) (i : Fin n)
    (hn : v i ≠ lit (decode (v i))) : ¬plain v := fun h => hn (h i)

theorem diagonal_step (f : L.sym) (u : T L) (hu : Scaled P u)
    (h : ∀ σ, color P (inst σ u) ≠ lit (decode (color P (inst σ u)))) :
    Scaled P (diag f u) := by
  exact scaled_node P f _ (fun _ => hu)
    (fun σ => nonlit _ ⟨0,P.pos f⟩ (h σ))

theorem distinct_codes (e : P.h ≠ P.g) (i : Nat) : Yields P (lit (var i)) := by
  have hpos := P.pos P.g
  have num (j : Nat) : Yields P (idx j) := by
    induction j with
    | zero =>
      have hn (σ : Sub L) : color P (inst σ (seed P)) ≠
          lit (decode (color P (inst σ (seed P)))) := by
        rcases seed_color P σ with h|h <;> simp [h]
      refine ⟨diag P.g (seed P),diagonal_step P _ _ (scaled_seed P) hn,?_⟩
      intro σ
      rw [diag,inst,color,paint,if_neg (nonlit _ ⟨0,P.pos P.g⟩ (hn σ))]
      rcases seed_color P σ with h|h <;> simp [aux, e, get, hpos, h]
    | succ j ih =>
      obtain ⟨u,hu,cu⟩ := ih
      have hn (σ : Sub L) : color P (inst σ u) ≠ lit (decode (color P (inst σ u))) := by
        simp [cu]
      refine ⟨diag P.g u,diagonal_step P _ _ hu hn,?_⟩
      intro σ
      rw [diag,inst,color,paint,if_neg (nonlit _ ⟨0,P.pos P.g⟩ (hn σ))]
      simp [aux,e,get,hpos,cu]
  obtain ⟨u,hu,cu⟩ := num i
  refine ⟨diag P.h u,diagonal_step P _ _ hu (by intro σ; simp [cu]),?_⟩
  intro σ
  rw [diag,inst,color,diag_color,cu]
  simp [spring,e]

def two (x y : T L) (j : Fin (L.ar P.h)) := if j.val = 0 then x else y

theorem combine (e : P.h = P.g) (x y : T L) (c : Color L)
    (hx : Scaled P x) (hy : Scaled P y)
    (nt : ∀ σ, color P (inst σ y) ≠ lit (decode (color P (inst σ y))))
    (hc : ∀ σ, pair (color P (inst σ x)) (color P (inst σ y)) = c) : Yields P c := by
  let one : Fin (L.ar P.h) := ⟨1,P.width e⟩
  have hp (σ : Sub L) : ¬ plain (fun i => color P (inst σ (two P x y i))) :=
    nonlit _ one (by simpa [two,one] using nt σ)
  refine ⟨app P.h (two P x y),scaled_node P P.h _ ?_ hp,?_⟩
  · intro i
    unfold two
    split <;> assumption
  · intro σ
    rw [inst,color,paint,if_neg (hp σ),aux, if_pos e, get, get,
      dif_pos (P.pos P.h), dif_pos (P.width e)]
    exact hc σ

theorem equal_codes (e : P.h = P.g) (i : Nat) : Yields P (lit (var i)) := by
  have hn (σ : Sub L) : color P (inst σ (seed P)) ≠
      lit (decode (color P (inst σ (seed P)))) := by
    rcases seed_color P σ with h|h <;> simp [h]
  induction i with
  | zero =>
    apply combine P e (seed P) (diag P.h (seed P)) _ (scaled_seed P)
      (diagonal_step P _ _ (scaled_seed P) hn)
    · intro σ
      rcases seed_color P σ with h|h <;> simp [diag,inst,color,diag_color,h,spring,e]
    · intro σ
      rcases seed_color P σ with h|h <;> simp [diag,inst,color,diag_color,h,spring,e,pair]
  | succ i ih =>
    obtain ⟨u,hu,hc⟩ := ih
    apply combine P e u (seed P) _ hu (scaled_seed P) hn
    intro σ
    rcases seed_color P σ with h|h <;> simp [hc,h,pair]

theorem codes (i : Nat) : Yields P (lit (var i)) := by
  by_cases e : P.h = P.g
  · exact equal_codes P e i
  · exact distinct_codes P e i


def Apart (P : Spec L) := P.s ≠ P.t ∧ ¬ Proper P.s P.t ∧ ¬ Proper P.t P.s

theorem not_root (apart : Apart P) (x : T L) (hx : ordinary P x) :
    ¬ (x = P.s ∨ x = P.t) := by
  rcases hx with hs|ht
  · rintro (rfl|rfl)
    · have := smaller hs; omega
    · exact apart.2.1 hs
  · rintro (rfl|rfl)
    · exact apart.2.2 ht
    · have := smaller ht; omega

def Realizes (τ : Sub L) (x : T L) : Prop :=
  Scaled P (inst τ x) ∧ ∀ σ, color P (inst σ (inst τ x)) = lit x

theorem build (τ : Sub L) (f : L.sym) (v : Fin (L.ar f) → T L)
    (hv : ∀ i, Realizes P τ (v i)) :
    (∀ σ, color P (inst σ (inst τ (app f v))) = parse P (app f v)) ∧
    ∃ d : Nat, 0 < d ∧ ∀ K σ,
      cost P K (inst σ (inst τ (app f v))) =
      (if app f v = P.t then K else 1) * (d * cost P K (inst σ (seed P))) := by
  have cl (σ : Sub L) :
      (fun i => color P (inst σ (inst τ (v i)))) = fun i => lit (v i) :=
    funext fun i => (hv i).2 σ
  have pl : plain (fun i => lit (v i)) := fun _ => rfl
  constructor
  · intro σ
    rw [inst,inst,color,cl σ,paint,if_pos pl]
    rfl
  · let d := fun i => Classical.choose (hv i).1
    have hd := fun i => Classical.choose_spec (hv i).1
    refine ⟨total d,total_pos (P.pos f) d (fun i => (hd i).1),?_⟩
    intro K σ
    have hc : (fun i => cost P K (inst σ (inst τ (v i)))) =
        fun i => d i * cost P K (inst σ (seed P)) :=
      funext fun i => (hd i).2 K σ
    rw [inst,inst,cost,cl σ,hc,total_scale]
    simp only [factor,pl,true_and,decode]

theorem literals (apart : Apart P) (τ : Sub L)
    (hτ : ∀ j, Realizes P τ (var j)) (x : T L) (hx : ordinary P x) :
    Realizes P τ x := by
  induction x with
  | var j => exact hτ j
  | app f v ih =>
    have hn := not_root P apart _ hx
    have hh (i) : ordinary P (v i) := by
      rcases hx with h|h
      · exact .inl (proper_trans _ _ _ h (.child v i))
      · exact .inr (proper_trans _ _ _ h (.child v i))
    obtain ⟨hc,d,hd,he⟩ := build P τ f v (fun i => ih i (hh i))
    constructor
    · refine ⟨d,hd,?_⟩
      intro K σ
      rw [he, if_neg (fun z => hn (.inr z)), Nat.one_mul]
    · intro σ
      unfold ordinary at hx
      rw [hc, parse, if_neg hn, if_pos hx]

def Composite (x : T L) := ∃ (f : L.sym) (u : Fin (L.ar f) → T L), x = app f u

theorem evaluate_root (apart : Apart P) (τ : Sub L)
    (hτ : ∀ j, Realizes P τ (var j)) (x : T L)
    (root : x = P.s ∨ x = P.t) (hx : Composite x) :
    (∀ σ, color P (inst σ (inst τ x)) = joint) ∧
    ∃ d : Nat, 0 < d ∧ ∀ K σ, cost P K (inst σ (inst τ x)) =
      (if x = P.t then K else 1) * (d * cost P K (inst σ (seed P))) := by
  obtain ⟨f,v,rfl⟩ := hx
  have hi (i) : ordinary P (v i) := by
    rcases root with h|h
    · left; rw [← h]; exact .child _ _
    · right; rw [← h]; exact .child _ _
  obtain ⟨hc,hr⟩ := build P τ f v (fun i => literals P apart τ hτ _ (hi i))
  refine ⟨fun σ => ?_,hr⟩
  rw [hc,parse,if_pos root]

theorem separation (apart : Apart P) (hs : Composite P.s) (ht : Composite P.t) :
    ∃ τ : Sub L, SN (RuleStep (inst τ P.t) (inst τ P.s)) := by
  let τ : Sub L := fun i => Classical.choose (codes P i)
  have hτ : ∀ j, Realizes P τ (var j) := fun j => Classical.choose_spec (codes P j)
  obtain ⟨cs,m,_,ws⟩ := evaluate_root P apart τ hτ _ (.inl rfl) hs
  obtain ⟨ct,n,hn,wt⟩ := evaluate_root P apart τ hτ _ (.inr rfl) ht
  refine ⟨τ,rule_sn P (Nat.succ_pos m) _ _ ?_⟩
  intro σ
  refine ⟨(ct σ).trans (cs σ).symm,?_⟩
  rw [wt,ws,if_pos rfl,if_neg apart.1,Nat.one_mul,← Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (cost_pos P (Nat.succ_pos m) _)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_mul_of_pos_right _ hn)


def Unify (s t : T L) := ∃ σ : Sub L, inst σ s = inst σ t

theorem unaffected (x : Nat) (s u : T L) (h : s ≠ var x) (n : ¬ Proper s (var x)) :
    inst (fun i => if i = x then u else var i) s = s := by
  induction s with
  | var j =>
    have ne : j ≠ x := by rintro rfl; exact h rfl
    simp [inst,ne]
  | app f v ih =>
    rw [inst]
    exact congrArg (app f) (funext fun i =>
      ih i (fun e => n (e ▸ Proper.child v i)) (fun e => n (.deeper v i e)))

theorem var_alt (x : Nat) (s : T L) : Proper s (var x) ∨ Unify s (var x) := by
  by_cases h : Proper s (var x)
  · exact .inl h
  right
  by_cases eq : s = var x
  · exact ⟨var,by rw [eq]⟩
  refine ⟨fun i => if i = x then s else var i,?_⟩
  rw [unaffected x s s eq h,inst,if_pos rfl]

theorem unary_vec (a : ∀ f, L.ar f = 1) {f : L.sym}
    (i j : Fin (L.ar f)) : i = j := by
  have h := a f
  apply Fin.ext
  omega

theorem unary_step (a : ∀ f, L.ar f = 1) (one : ∀ f g : L.sym, f = g)
    (f : L.sym) {s t : T L} (h : Proper s t) :
    s = app f (fun _ => t) ∨ Proper s (app f (fun _ => t)) := by
  induction h with
  | @child g v i =>
    left
    have e := one g f
    subst g
    exact congrArg (app f) (funext fun j => congrArg v (unary_vec a j i))
  | deeper v i _ ih =>
    right
    rcases ih with h|h
    · exact h ▸ Proper.child v i
    · exact .deeper v i h

theorem unary_alt (a : ∀ f, L.ar f = 1) (one : ∀ f g : L.sym, f = g)
    (s t : T L) : Proper s t ∨ Proper t s ∨ Unify s t := by
  induction s generalizing t with
  | var x =>
    right
    rcases var_alt x t with h|⟨σ,h⟩
    · exact .inl h
    · exact .inr ⟨σ,h.symm⟩
  | app f u ih =>
    cases t with
    | var y =>
      rcases var_alt y (app f u) with h|h
      · exact .inl h
      · exact .inr (.inr h)
    | app g v =>
      have e := one g f
      subst g
      let i : Fin (L.ar f) := ⟨0,by rw [a]; decide⟩
      rcases ih i (v i) with h|h|⟨σ,h⟩
      · left
        have t := unary_step a one f h
        rw [show (fun _ : Fin (L.ar f) => v i) = v from
          funext fun j => congrArg v (unary_vec a i j)] at t
        rcases t with q|q
        · exact q ▸ Proper.child u i
        · exact .deeper u i q
      · right; left
        have t := unary_step a one f h
        rw [show (fun _ : Fin (L.ar f) => u i) = u from
          funext fun j => congrArg u (unary_vec a i j)] at t
        rcases t with q|q
        · exact q ▸ Proper.child v i
        · exact .deeper v i q
      · right; right
        refine ⟨σ,?_⟩
        simp only [inst]
        apply congrArg (app f)
        funext j
        rw [unary_vec a j i]
        exact h

theorem bare_test (pos : bare L) {S : Rel L} (st : Stable S) :
    Safe S ↔ Contains S Proper := by
  constructor
  · intro safe s t step
    have ne := safe_ne safe step
    have nu : ¬ Unify s t := by
      rintro ⟨σ,h⟩
      exact safe_ne safe (st σ s t step) h
    have rev (r : Proper t s) : False := forbidden safe step (project_sn r)
    apply Classical.byContradiction
    intro ns
    by_cases rich : ∃ h g : L.sym, h = g → 1 < L.ar h
    · obtain ⟨h,g,width⟩ := rich
      have hs : Composite s := by
        cases s with
        | var x =>
          rcases var_alt x t with z|⟨σ,z⟩
          · exact (rev z).elim
          · exact (nu ⟨σ,z.symm⟩).elim
        | app f v => exact ⟨f,v,rfl⟩
      have ht : Composite t := by
        cases t with
        | var x =>
          rcases var_alt x s with z|z
          · exact (ns z).elim
          · exact (nu z).elim
        | app f v => exact ⟨f,v,rfl⟩
      let W : Spec L := ⟨pos,h,g,width,s,t⟩
      obtain ⟨τ,hr⟩ := separation W ⟨ne,ns,rev⟩ hs ht
      exact forbidden safe (st τ s t step) hr
    · have one : ∀ f g : L.sym, f = g := by
        intro f g
        apply Classical.byContradiction
        intro h
        exact rich ⟨f,g,fun e => (h e).elim⟩
      have ar : ∀ f, L.ar f = 1 := by
        intro f
        have h : ¬ 1 < L.ar f := fun z => rich ⟨f,f,fun _ => z⟩
        have := pos f
        omega
      rcases unary_alt ar one s t with h|h|h
      · exact ns h
      · exact rev h
      · exact nu h
  · intro h R a b c
    exact pullback id (fun x y e => Or.imp id (h x y) e) (proper_safe R a b c)

theorem greatest_bare (pos : bare L) :
    Stable (L := L) Proper ∧ Safe (L := L) Proper ∧
      ∀ S : Rel L, Stable S → Safe S → Contains S Proper :=
  ⟨proper_stable, proper_safe,fun _ st => (bare_test pos st).mp⟩

theorem has_ground (h : ¬ bare L) : ∃ x : T L, Ground x := by
  have ex : ∃ f, L.ar f = 0 := by
    apply Classical.byContradiction
    intro k
    apply h
    intro f
    exact Nat.pos_of_ne_zero (fun e => k ⟨f,e⟩)
  obtain ⟨f,hf⟩ := ex
  let v : Fin (L.ar f) → T L := fun i => False.elim (by have hi := i.isLt; omega)
  refine ⟨app f v,?_⟩
  intro σ
  rw [inst]
  apply congrArg (app f)
  funext i
  have hi := i.isLt
  omega

def Largest (s t : T L) := if bare L then Proper s t else GroundTest s t

theorem greatest (L : Sig) :
    Stable (L := L) Largest ∧ Safe (L := L) Largest ∧
      ∀ S : Rel L, Stable S → Safe S → Contains S Largest := by
  by_cases h : bare L
  · have e : Largest (L := L) = Proper := by funext s t; simp [Largest,h]
    rw [e]; exact greatest_bare h
  · have e : Largest (L := L) = GroundTest := by funext s t; simp [Largest,h]
    rw [e]; exact greatest_ground (has_ground h)



end
end TermSeparation
