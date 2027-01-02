/-
Copyright (c) 2027 Moses Rahnama. All rights reserved.
Source-available. The repository license governs use.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.UniqueNormalization.Problem79Binary
import ObservationBoundary.Meta.UniqueNormalization.Problem79TwoRules

set_option autoImplicit false

namespace ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization
open DistinguishingExtension GroundConstantReduction GroundWitnessCheck

/-!
# Preservation of the finite signatures of the counterexamples

The ambient syntax uses lists of arguments and natural-number symbols.
The two predicates restrict the symbols and variables separately.
The empty set of variables describes the ground fragment.
-/

inductive Within (letters permitted : Nat → Prop) (ar : Nat → Nat) : T → Prop
  | var {x : Nat} : permitted x → Within letters permitted ar (.var x)
  | app {f : Nat} {xs : List T} : letters f → xs.length = ar f →
      (∀ t ∈ xs, Within letters permitted ar t) → Within letters permitted ar (.app f xs)

def anyVar (_ : Nat) : Prop := True
def closed (_ : Nat) : Prop := False

variable {L V : Nat → Prop} {ar : Nat → Nat} {s t : T} {R : Rules}

theorem var_iff (x : Nat) : Within L V ar (.var x) ↔ V x :=
  ⟨fun h => by cases h with | var v => exact v, Within.var⟩

theorem app_iff (f : Nat) (xs : List T) : Within L V ar (.app f xs) ↔
    L f ∧ xs.length = ar f ∧ ∀ x ∈ xs, Within L V ar x := by
  constructor
  · intro h
    cases h with
    | app a b c => exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    exact .app a b c

theorem Within.ranked (h : Within L V ar s) : Term.ArityCorrect ar s := by
  induction h with
  | var => exact .var _
  | app _ eq _ ih => exact .app _ _ eq ih

theorem Within.ground (h : Within L closed ar s) : Ground s := by
  intro x a
  induction a with
  | here => exact (var_iff x).mp h
  | arg m _ ih => exact ih (((app_iff _ _).mp h).2.2 _ m)

theorem Within.of_subterm (h : Within L V ar t) (m : Subterm s t) : Within L V ar s := by
  induction m with
  | refl => exact h
  | arg mem _ ih => exact ih (((app_iff _ _).mp h).2.2 _ mem)

theorem instantiate (σ : Subst Nat Nat) (h : Within L anyVar ar t)
    (v : ∀ x, VarOccurs x t → Within L V ar (σ x)) :
    Within L V ar (Subst.apply σ t) := by
  induction h with
  | @var x _ => exact v x .here
  | @app f xs a b _ ih =>
    rw [Subst.apply_app,Subst.applyList_eq_map]
    refine .app a (by simpa only [List.length_map] using b) ?_
    intro s m
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp m
    exact ih y mem (fun x occ => v x (.arg mem occ))

def RightSides (R : Rules) (L : Nat → Prop) (ar : Nat → Nat) : Prop :=
  ∀ r ∈ R, Within L anyVar ar r.rhs

theorem preserve_step (legalR : Legal R) (right : RightSides R L ar)
    (step : Step R s t) (hs : Within L V ar s) : Within L V ar t := by
  induction step with
  | root h =>
    obtain ⟨r,m,σ,rfl,rfl⟩ := h
    exact instantiate σ (right r m) (fun x hx => hs.of_subterm ((legalR r m x hx).subterm_apply σ))
  | @arg f pre post x y _ ih =>
    obtain ⟨a,b,c⟩ := (app_iff _ _).mp hs
    refine .app a (by simpa only [List.length_append,List.length_cons] using b) ?_
    intro u mem
    simp only [List.mem_append,List.mem_cons] at mem
    rcases mem with h|rfl|h
    · exact c u (List.mem_append_left _ h)
    · exact ih (c x (by simp))
    · exact c u (by simp [h])

theorem preserve_path (legalR : Legal R) (right : RightSides R L ar)
    (path : StepStar R s t) (hs : Within L V ar s) : Within L V ar t := by
  induction path with
  | refl => exact hs
  | tail _ step ih => exact preserve_step legalR right step ih

theorem closed_reduct (legalR : Legal R) (right : RightSides R L ar)
    (hs : Within L closed ar s) (path : StepStar R s t) :
    Within L closed ar t ∧ Ground t ∧ Term.ArityCorrect ar t := by
  have ht := preserve_path legalR right path hs
  exact ⟨ht,ht.ground,ht.ranked⟩

def basic (i : Nat) : Prop := i ≤ 4
def six (i : Nat) : Prop := i ≤ 2
def binary (i : Nat) : Prop := i = 0 ∨ i = 2

theorem right_basic : RightSides system basic arity := by
  intro r m
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;>
    simp [diagRule,offRule,swapRule,seedRule,zero,one,seed,test,swap,atom,
      app_iff,var_iff,anyVar,basic,arity]

theorem basic_term : Within basic closed arity (swap seed seed) := by
  simp [swap,seed,atom,app_iff,basic,arity]

theorem basic_reduct (path : StepStar system (swap seed seed) t) :
    Within basic closed arity t ∧ Ground t ∧ Term.ArityCorrect arity t :=
  closed_reduct legal right_basic basic_term path

theorem right_six : RightSides BinaryChoice.rules six BinaryChoice.arity := by
  intro r m
  simp only [BinaryChoice.rules,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;>
    simp [BinaryChoice.firstRule,BinaryChoice.secondRule,BinaryChoice.body,BinaryChoice.call,
      BinaryChoice.aux,BinaryChoice.eqTest,BinaryChoice.op,zero,one,atom,
      app_iff,var_iff,anyVar,six,BinaryChoice.arity]

theorem six_term : Within six closed BinaryChoice.arity BinaryChoice.switch := by
  simp [BinaryChoice.switch,BinaryChoice.call,BinaryChoice.initial,BinaryChoice.aux,
    BinaryChoice.op,zero,one,atom,app_iff,six,BinaryChoice.arity]

theorem six_reduct (path : StepStar BinaryChoice.rules BinaryChoice.switch t) :
    Within six closed BinaryChoice.arity t ∧ Ground t ∧ Term.ArityCorrect BinaryChoice.arity t :=
  closed_reduct BinaryChoice.legal right_six six_term path

theorem six_choice (hs : Within six V BinaryChoice.arity s)
    (ht : Within six V BinaryChoice.arity t) :
    Within six V BinaryChoice.arity (BinaryChoice.chooser s t) ∧
    (∀ z, StepStar BinaryChoice.rules (BinaryChoice.chooser s t) z →
      Within six V BinaryChoice.arity z) := by
  have b : Within six V BinaryChoice.arity BinaryChoice.switch := by
    simp [BinaryChoice.switch,BinaryChoice.call,BinaryChoice.initial,BinaryChoice.aux,
      BinaryChoice.op,zero,one,atom,app_iff,six,BinaryChoice.arity]
  have q : Within six V BinaryChoice.arity (BinaryChoice.chooser s t) := by
    simp [BinaryChoice.chooser,BinaryChoice.op,zero,atom,
      app_iff,six,BinaryChoice.arity,b,hs,ht]
  exact ⟨q,fun _ h => preserve_path BinaryChoice.legal right_six h q⟩

theorem right_binary : RightSides BinarySignature.rules binary BinarySignature.arity := by
  intro r m
  simp only [BinarySignature.rules,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;>
    simp [BinarySignature.firstRule,BinarySignature.secondRule,BinarySignature.body,BinarySignature.call,
      BinarySignature.aux,BinarySignature.eqTest,BinarySignature.op,zero,BinarySignature.unitTree,BinarySignature.pair,BinarySignature.node,atom,
      app_iff,var_iff,anyVar,binary,BinarySignature.arity]

theorem binary_term : Within binary closed BinarySignature.arity BinarySignature.switch := by
  simp [BinarySignature.switch,BinarySignature.call,BinarySignature.initial,BinarySignature.aux,
    BinarySignature.op,zero,BinarySignature.unitTree,BinarySignature.pair,BinarySignature.node,atom,app_iff,binary,BinarySignature.arity]

theorem binary_reduct (path : StepStar BinarySignature.rules BinarySignature.switch t) :
    Within binary closed BinarySignature.arity t ∧ Ground t ∧ Term.ArityCorrect BinarySignature.arity t :=
  closed_reduct BinarySignature.legal right_binary binary_term path

theorem binary_choice (hs : Within binary V BinarySignature.arity s)
    (ht : Within binary V BinarySignature.arity t) :
    Within binary V BinarySignature.arity (BinarySignature.chooser s t) ∧
    (∀ z, StepStar BinarySignature.rules (BinarySignature.chooser s t) z →
      Within binary V BinarySignature.arity z) := by
  have b : Within binary V BinarySignature.arity BinarySignature.switch := by
    simp [BinarySignature.switch,BinarySignature.call,BinarySignature.initial,BinarySignature.aux,
      BinarySignature.op,zero,BinarySignature.unitTree,BinarySignature.pair,BinarySignature.node,atom,app_iff,binary,BinarySignature.arity]
  have q : Within binary V BinarySignature.arity (BinarySignature.chooser s t) := by
    simp [BinarySignature.chooser,BinarySignature.op,zero,BinarySignature.pair,BinarySignature.node,atom,
      app_iff,binary,BinarySignature.arity,b,hs,ht]
  exact ⟨q,fun _ h => preserve_path BinarySignature.legal right_binary h q⟩

/-! ## Exact lengths for the displayed paths -/

inductive PathN (R : Rules) : Nat → T → T → Prop
  | start (x : T) : PathN R 0 x x
  | last {n : Nat} {x y z : T} : PathN R n x y → Step R y z → PathN R (n+1) x z

variable {i j : Nat} {u : T}

theorem PathN.once (h : Step R s t) : PathN R 1 s t := .last (.start s) h

theorem PathN.erase (h : PathN R i s t) : StepStar R s t := by
  induction h with
  | start => exact .refl _ _
  | last _ e ih => exact .tail ih e

theorem PathN.join (a : PathN R i s t) (b : PathN R j t u) :
    PathN R (i+j) s u := by
  induction b with
  | start => exact a
  | last _ e ih => exact .last (ih a) e

theorem PathN.arg (g : Nat) (pre post : List T) (p : PathN R i s t) :
    PathN R i (.app g (pre ++ s :: post)) (.app g (pre ++ t :: post)) := by
  induction p with
  | start => exact .start _
  | last _ e ih => exact .last ih (.arg g pre post e)

theorem basic_lengths :
    PathN system 11 (swap seed seed) zero ∧ PathN system 9 (swap seed seed) one := by
  have q : PathN system 3 (swap seed zero) one :=
    .last (.last (.once (exchange seed zero)) (.arg 2 [] [swap zero seed] unfold_seed))
      (diagonal (swap zero seed))
  have p : PathN system 5 (swap zero seed) zero :=
    .last ((PathN.once (exchange zero seed)).join (.arg 2 [zero] [] q)) off_diagonal
  have a : PathN system 6 seed zero := (PathN.once unfold_seed).join p
  exact ⟨(PathN.arg 3 [] [seed] a).join p,(PathN.arg 3 [seed] [] a).join q⟩

abbrev SixOp := T → T → T → T → T → T → T

def diagonalTerm (op : SixOp) (o s t : T) := op s t o zero zero zero
def control (op : SixOp) (o m s t : T) := op zero o m s t o
def runCall (op : SixOp) (o s t : T) := control op o o s t
def baseTerm (op : SixOp) (o : T) := control op o zero zero zero
def switchTerm (op : SixOp) (o : T) := runCall op o (baseTerm op o) (baseTerm op o)
def chooseTerm (op : SixOp) (o s t : T) := op zero (switchTerm op o) s t zero zero
def selectBody (op : SixOp) (o u v w : T) :=
  op zero u (runCall op o zero (control op o zero v w))
    (diagonalTerm op o v (runCall op o w v)) zero zero

/-- The simulations use four argument contexts and the two root steps. -/
structure Simulation (R : Rules) (op : SixOp) (o : T) : Prop where
  left : ∀ x a b c d, Step R (op x x a b c d) a
  right : ∀ a b c d, Step R (op zero o a b c d)
    (op zero d b (selectBody op o a b c) zero zero)
  first : ∀ {n x y} b c d e f, PathN R n x y → PathN R n (op x b c d e f) (op y b c d e f)
  second : ∀ {n x y} a c d e f, PathN R n x y → PathN R n (op a x c d e f) (op a y c d e f)
  fourth : ∀ {n x y} a b c e f, PathN R n x y → PathN R n (op a b c x e f) (op a b c y e f)
  fifth : ∀ {n x y} a b c d f, PathN R n x y → PathN R n (op a b c d x f) (op a b c d y f)

theorem Simulation.lengths {op : SixOp} {o : T} (m : Simulation R op o) (s t : T) :
    PathN R 39 (chooseTerm op o s t) s ∧ PathN R 33 (chooseTerm op o s t) t := by
  let a := baseTerm op o
  let D := diagonalTerm op o
  let F := runCall op o
  have take (u v w : T) : PathN R 2 (op zero o u v w zero) v :=
    .last (.once (m.right u v w zero)) (m.left zero v (selectBody op o u v w) zero zero)
  have start (u v w : T) : PathN R 3 (control op o u v w) (selectBody op o u v w) :=
    (PathN.once (m.right u v w o)).join (take v (selectBody op o u v w) zero)
  have expand : PathN R 4 a (F zero a) :=
    .last (start zero zero zero) (m.left zero (F zero a) (D zero (F zero zero)) zero zero)
  have swapPath (x y : T) : PathN R 5 (F x y) (D x (F y x)) :=
    (start o x y).join (take (F zero (control op o zero x y)) (D x (F y x)) zero)
  have q : PathN R 10 (F a zero) o :=
    .last ((swapPath a zero).join (m.first (F zero a) o zero zero zero expand))
      (m.left (F zero a) o zero zero zero)
  have p : PathN R 17 (F zero a) zero :=
    ((swapPath zero a).join (m.second zero o zero zero zero q)).join (take o zero zero)
  have g : PathN R 21 a zero := expand.join p
  have h : PathN R 38 (F a a) zero := (m.fourth zero o o a o g).join p
  have k : PathN R 31 (F a a) o := (m.fifth zero o o a o g).join q
  exact ⟨.last (m.second zero s t zero zero h) (m.left zero s t zero zero),
    (m.second zero s t zero zero k).join (take s t zero)⟩

theorem six_simulation : Simulation BinaryChoice.rules BinaryChoice.op one where
  left := BinaryChoice.left
  right := BinaryChoice.right
  first b c d e f p := .arg 2 [] [b,c,d,e,f] p
  second a c d e f p := .arg 2 [a] [c,d,e,f] p
  fourth a b c e f p := .arg 2 [a,b,c] [e,f] p
  fifth a b c d f p := .arg 2 [a,b,c,d] [f] p

theorem six_lengths (s t : T) :
    PathN BinaryChoice.rules 39 (BinaryChoice.chooser s t) s ∧
    PathN BinaryChoice.rules 33 (BinaryChoice.chooser s t) t :=
  six_simulation.lengths s t

open BinarySignature in
theorem left_pair (y : T) (p : PathN R i s t) :
    PathN R i (pair s y) (pair t y) :=
  .arg 2 [] [y] (.arg 2 [] [zero] p)

open BinarySignature in
theorem right_pair (y : T) (p : PathN R i s t) :
    PathN R i (pair y s) (pair y t) :=
  .arg 2 [node y zero] [] p

open BinarySignature in
theorem binary_simulation : Simulation rules op unitTree where
  left := BinarySignature.left
  right := BinarySignature.right
  first b c d e f p :=
    .arg 2 [zero] [] (left_pair (pair b (pair c (pair d (pair e f)))) p)
  second a c d e f p :=
    .arg 2 [zero] [] (right_pair a (left_pair (pair c (pair d (pair e f))) p))
  fourth a b c e f p :=
    .arg 2 [zero] [] (right_pair a (right_pair b (right_pair c (left_pair (pair e f) p))))
  fifth a b c d f p :=
    .arg 2 [zero] [] (right_pair a (right_pair b (right_pair c (right_pair d (left_pair f p)))))

theorem binary_lengths (s t : T) :
    PathN BinarySignature.rules 39 (BinarySignature.chooser s t) s ∧
    PathN BinarySignature.rules 33 (BinarySignature.chooser s t) t :=
  binary_simulation.lengths s t

/-- Proper argument patterns contain only variables and the two constructors. -/
def ConstructorPatterns (R : Rules) (ar : Nat → Nat) : Prop :=
  ∀ r ∈ R, ∃ g xs, r.lhs = .app g xs ∧ g ≠ 0 ∧ g ≠ 1 ∧
    ∀ x ∈ xs, Within (fun k => k = 0 ∨ k = 1) anyVar ar x

theorem basic_patterns : ConstructorPatterns system arity := by
  intro r m
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> refine ⟨_,_,rfl,by decide,by decide,?_⟩ <;>
    simp [zero,one,atom,app_iff,var_iff,anyVar,arity]

theorem six_patterns : ConstructorPatterns BinaryChoice.rules BinaryChoice.arity := by
  intro r m
  simp only [BinaryChoice.rules,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl <;> refine ⟨_,_,rfl,by decide,by decide,?_⟩ <;>
    simp [zero,one,atom,app_iff,var_iff,anyVar,BinaryChoice.arity]

theorem collapse {M : Type*} (z o a : M) (d f : M → M → M)
    (diag : ∀ x, d x x = o) (off : d z o = z)
    (recursion : ∀ x y, f x y = d x (f y x)) (seed_eq : a = f z a) :
    z = o := by
  have q : f a z = o := (recursion a z).trans (by rw [← seed_eq,diag])
  have p : f z a = z := (recursion z a).trans (by rw [q,off])
  have az := seed_eq.trans p
  rw [az] at p q
  exact p.symm.trans q

/-- Both endpoints of each step must belong to the indicated language. -/
def Inside (R : Rules) (P : T → Prop) (s t : T) : Prop :=
  P s ∧ Step R s t ∧ P t

theorem inside_path {P : T → Prop} (h : StepStar R s t)
    (closedUnder : ∀ x, StepStar R s x → P x) :
    Relation.ReflTransGen (Inside R P) s t := by
  induction h with
  | refl => exact .refl
  | tail a b ih =>
    exact .tail ih ⟨closedUnder _ a,b,closedUnder _ (.tail a b)⟩

def basicGround (t : T) : Prop :=
  Within basic closed arity t ∧ Ground t ∧ Term.ArityCorrect arity t

theorem ground_failure :
    Legal system ∧ ConstructorPatterns system arity ∧
    (∀ r ∈ system, Term.ArityCorrect arity r.lhs ∧ Term.ArityCorrect arity r.rhs) ∧
    (∀ r ∈ system, ∀ v ∈ system, ∀ q, Subterm q r.lhs → q.isApp = true →
      InfiniteOmegaUnifiable q v.lhs → r = v ∧ q = r.lhs) ∧
    basicGround (swap seed seed) ∧ basicGround zero ∧ basicGround one ∧
    Relation.ReflTransGen (Inside system basicGround) (swap seed seed) zero ∧
    Relation.ReflTransGen (Inside system basicGround) (swap seed seed) one ∧
    NormalForm system zero ∧ NormalForm system one ∧ zero ≠ one :=
  ⟨legal,basic_patterns,ranked,infinite_nonoverlap,basic_reduct (.refl _ _),
    basic_reduct fork.1,basic_reduct fork.2,inside_path fork.1 (fun _ => basic_reduct),
    inside_path fork.2 (fun _ => basic_reduct),normal_zero,normal_one,distinct⟩

end ObservationBoundary.Meta.UniqueNormalization.Problem79.Ranked
