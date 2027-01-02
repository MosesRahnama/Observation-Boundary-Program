import ObservationBoundary.Meta.UniqueNormalization.GroundUnification
import ObservationBoundary.Meta.UniqueNormalization.NormalizationCore
set_option autoImplicit false

/-!
# Comparison by positive patterns on an arbitrary first-order signature

All patterns in a family can share the same size bound without the
family being finite. Any successful match at that depth can be turned
into a diagonal match by one uniform change of substitution.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit
open ObservationBoundary.Meta.Rewriting

universe u v
variable {σ : Type u} {ν : Type v}

def unary (d : σ) (x : Term σ ν) := Term.app d [x]

def tower (d : σ) : Nat → Term σ ν → Term σ ν
  | 0, t => t
  | n+1, t => unary d (tower d n t)

def pair (e : σ) (x y : Term σ ν) := Term.app e [x,y]

def Matches (L : Term σ ν → Prop) (t : Term σ ν) :=
  ∃ p, L p ∧ ∃ s : Subst σ ν, Subst.apply s p = t

theorem closed_const (c : σ) : Ground (Term.app c [] : Term σ ν) := by
  intro _ occ
  obtain ⟨_,h,_⟩ := occ.app_inv
  cases h

theorem closed_unary (d : σ) {x : Term σ ν} (h : Ground x) : Ground (unary d x) := by
  intro i occ
  obtain ⟨w,hw,hx⟩ := occ.app_inv
  obtain rfl := List.mem_singleton.mp hw
  exact h i hx

theorem closed_tower (d : σ) (n : Nat) {x : Term σ ν} (h : Ground x) :
    Ground (tower d n x) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact closed_unary d ih

theorem tower_injective (d : σ) (n : Nat) {x y : Term σ ν}
    (h : tower d n x = tower d n y) : x = y := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih (List.cons.inj (Term.app.inj h).2).1

section
variable [DecidableEq σ]

def erase (d c : σ) : Term σ ν → Term σ ν
  | .app f [x] => if f = d then unary d (erase d c x) else .app c []
  | _ => .app c []

theorem erase_tower (d c : σ) (n : Nat) {x : Term σ ν}
    (h : erase d c x = .app c []) :
    erase d c (tower d n x) = tower d n (.app c []) := by
  induction n with
  | zero => exact h
  | succ n ih => simp [tower,unary,erase,ih]

theorem replace_tail (d c : σ) (s : Subst σ ν) {x : Term σ ν}
    (hx : erase d c x = .app c []) (n : Nat) (p : Term σ ν) (h : p.size ≤ n)
    (eq : Subst.apply s p = tower d n x) :
    Subst.apply (fun i => erase d c (s i)) p = tower d n (.app c []) := by
  induction n generalizing p with
  | zero => exact (Nat.not_lt_of_ge h (Term.one_le_size p)).elim
  | succ n ih =>
    cases p with
    | var i =>
      change s i = _ at eq
      exact (congrArg (erase d c) eq).trans (erase_tower d c _ hx)
    | app f args =>
      cases args with
      | nil => simp [tower,unary] at eq
      | cons a tail =>
        cases tail with
        | cons => simp [tower,unary] at eq
        | nil =>
          simp only [Subst.apply_app,Subst.applyList_cons,Subst.applyList_nil,tower,unary,
            Term.app.injEq,List.cons.injEq] at eq
          obtain ⟨rfl,ha,_⟩ := eq
          have le := Nat.le_of_lt_succ (lt_of_lt_of_le (Term.size_lt_of_mem
            (f := f) (List.mem_cons_self : a ∈ [a])) h)
          simp only [Subst.apply_app,Subst.applyList_cons,Subst.applyList_nil,tower,unary,
            ih a le ha]

theorem diagonal_of_match (e d c m : σ) (ne : m ≠ d)
    {p : Term σ ν} {n : Nat} (le : p.size ≤ n) (s : Subst σ ν)
    (eq : Subst.apply s p =
      pair e (tower d n (.app c [])) (tower d n (unary m (.app c [])))) :
    ∃ z, Ground z ∧ ∃ t : Subst σ ν, Subst.apply t p = pair e z z := by
  cases p with
  | var i =>
    exact ⟨_,closed_const c,fun _ => pair e (.app c []) (.app c []),rfl⟩
  | app f args =>
    cases args with
    | nil => simp [pair] at eq
    | cons a us =>
      cases us with
      | nil => simp [pair] at eq
      | cons b rest =>
        cases rest with
        | cons => simp [pair] at eq
        | nil =>
          simp only [pair,Subst.apply_app,Subst.applyList_cons,Subst.applyList_nil,
            Term.app.injEq,List.cons.injEq] at eq
          obtain ⟨rfl,ha,hb,_⟩ := eq
          have la : a.size ≤ n :=
            (Term.size_lt_of_mem (f := f) (by simp : a ∈ [a,b])).le.trans le
          have lb : b.size ≤ n :=
            (Term.size_lt_of_mem (f := f) (by simp : b ∈ [a,b])).le.trans le
          refine ⟨_,closed_tower d n (closed_const c),fun i => erase d c (s i),?_⟩
          have xa := replace_tail d c s (by simp [erase]) n a la ha
          have xb := replace_tail d c s (by simp [erase,unary,ne]) n b lb hb
          simp only [pair,Subst.apply_app,Subst.applyList_cons,Subst.applyList_nil,xa,xb]

end

theorem bounded_obstruction (e d c m : σ) (ne : m ≠ d) (L : Term σ ν → Prop)
    (n : Nat) (bound : ∀ p, L p → p.size ≤ n) :
    (∃ z, Ground z ∧ Matches L (pair e z z)) ∨
      (∃ a b, Ground a ∧ Ground b ∧ a ≠ b ∧ ¬ Matches L (pair e a b)) := by
  classical
  let a : Term σ ν := .app c []
  by_cases hit : Matches L (pair e (tower d n a) (tower d n (unary m a)))
  · obtain ⟨p,hp,s,eq⟩ := hit
    obtain ⟨z,closed,t,tz⟩ := diagonal_of_match e d c m ne (bound _ hp) s eq
    exact .inl ⟨z,closed,p,hp,t,tz⟩
  · right
    refine ⟨_,_,closed_tower d n (closed_const c),
      closed_tower d n (closed_unary m (closed_const c)),?_,hit⟩
    intro eq
    have := tower_injective _ _ eq
    cases this

theorem finite_obstruction (e d c m : σ) (ne : m ≠ d) (ps : List (Term σ ν)) :
    (∃ z, Ground z ∧ Matches (fun p => p ∈ ps) (pair e z z)) ∨
    (∃ a b, Ground a ∧ Ground b ∧ a ≠ b ∧ ¬ Matches (fun p => p ∈ ps) (pair e a b)) := by
  have bound : ∃ n, ∀ p ∈ ps, p.size ≤ n := by
    induction ps with
    | nil => exact ⟨0,by simp⟩
    | cons p ps ih =>
      obtain ⟨n,le⟩ := ih
      refine ⟨max p.size n, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|mem
      · exact le_max_left _ _
      · exact (le q mem).trans (le_max_right _ _)
  obtain ⟨n,le⟩ := bound
  exact bounded_obstruction e d c m ne (fun p => p ∈ ps) n le

theorem redex_iff (R : TRS σ ν) (x : Term σ ν) :
    Matches (fun p => p ∈ R.map Rule.lhs) x ↔ ∃ y, rootStep R x y := by
  constructor
  · rintro ⟨p,hp,s,eq⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact ⟨_,r,hr,s,eq.symm,rfl⟩
  · rintro ⟨_,r,hr,s,eq,_⟩
    exact ⟨_,List.mem_map_of_mem hr,s,eq.symm⟩

theorem guard_impossible (e d c m : σ) (ne : m ≠ d) (R : TRS σ ν) :
    ¬ ∀ a b, Ground a → Ground b → ((∃ y, rootStep R (pair e a b) y) ↔ a ≠ b) := by
  intro spec
  rcases finite_obstruction e d c m ne (R.map Rule.lhs) with ⟨x,h,hx⟩ | ⟨a,b,ha,hb,ab,miss⟩
  · exact (spec x x h h).mp ((redex_iff _ _).mp hx) rfl
  · exact miss ((redex_iff _ _).mpr ((spec _ _ ha hb).mpr ab))

open ObservationBoundary.Meta.UniqueNormalization.Normalization

theorem completion_cost {X : Type u} {R S : X → X → Prop} {x y : X}
    (ne : x ≠ y) (eq : Conv R x y) (incl : ∀ a b, Conv R a b → Conv S a b)
    (h : CR S) : (∃ u, S x u) ∨ (∃ v, S y v) := by
  classical
  by_cases left : ∃ u, S x u
  · exact .inl left
  · right
    apply Classical.byContradiction
    intro right
    exact ne (unc_of_cr h (fun u st => left ⟨u,st⟩) (fun v st => right ⟨v,st⟩)
      (incl x y eq))

end ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit

#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.unary
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.tower
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.pair
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.Matches
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.closed_const
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.closed_unary
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.closed_tower
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.tower_injective
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.erase
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.erase_tower
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.replace_tail
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.diagonal_of_match
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.bounded_obstruction
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.finite_obstruction
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.redex_iff
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.guard_impossible
#print axioms ObservationBoundary.Meta.UniqueNormalization.DiagonalPatternLimit.completion_cost
