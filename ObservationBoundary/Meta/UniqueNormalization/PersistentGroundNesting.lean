import ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport
import ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth
import ObservationBoundary.Meta.UniqueNormalization.ModelInfeasibility

set_option autoImplicit false

/-!
# Persistent nesting of three indispensable ground equations

This example tests cardinality together with finite clash depth.
Its right endpoint has steps. The two normal constants remain separated.
-/
namespace ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting

open ObservationBoundary.Meta.Rewriting
open ObservationBoundary.Meta.UniqueNormalization.DistinguishingExtension
open ObservationBoundary.Meta.UniqueNormalization.GroundConstantReduction
open ObservationBoundary.Meta.UniqueNormalization.GroundWitnessCheck
open ObservationBoundary.Meta.UniqueNormalization.GroundTraceNesting
open ObservationBoundary.Meta.UniqueNormalization.GroundSupportShift
open ObservationBoundary.Meta.UniqueNormalization.LeastGroundSupport
open ObservationBoundary.Meta.UniqueNormalization.UniformOverlapDepth

def F (x y : T) : T := .app 3 [x,y]
def D (x : T) : T := .app 4 [x]
def J (x y : T) : T := .app 5 [x,y]
def Q (x y : T) : T := .app 6 [x,y]
def X : T := .var 0
def c : T := atom 2
def diag : Entry := ⟨F X X,atom 0,rfl⟩
def off : Entry := ⟨F (J X X) c,atom 1,rfl⟩
def gen : Entry := ⟨D X,J X (D X),rfl⟩
def system : Rules := [diag,off,gen]

theorem legal : Legal system := by
  rw [← legal_iff]
  simp [legalB,system,diag,off,gen,F,J,c,D,X,atom,Term.varOccurrences]

theorem apart : ¬ OmegaUnifiable diag.lhs off.lhs := by
  rintro ⟨E,h,eq⟩
  change E (.app 3 [.var (.inl 0),.var (.inl 0)])
    (.app 3 [.app 5 [.var (.inr 0),.var (.inr 0)],.app 2 []]) at eq
  have hs := h.args_forall₂ eq
  cases hs with
  | cons u rest =>
    cases rest with
    | cons v _ => cases h.symbol_eq (h.trans' (h.symm' u) v)

theorem child {a t : T} (h : a = X ∨ a = c ∨ a = J X X)
    (s : Subterm t a) (ht : t.isApp = true) : t = c ∨ t = J X X := by
  rcases h with rfl|rfl|rfl
  · rw [s.eq_of_var] at ht; cases ht
  · change Subterm t (.app 2 []) at s
    cases s with
    | refl => exact .inl rfl
    | arg m _ => simp at m
  · change Subterm t (.app 5 [X,X]) at s
    cases s with
    | refl => exact .inr rfl
    | arg m sub =>
      simp at m
      subst m
      rw [sub.eq_of_var] at ht; cases ht

theorem positions {r : Entry} (hr : r ∈ system) {t : T} (h : Subterm t r.lhs)
    (ht : t.isApp = true) : t = r.lhs ∨ t = c ∨ t = J X X := by
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · change Subterm t (.app 3 [X,X]) at h
    cases h with
    | refl => exact .inl rfl
    | arg m sub => exact .inr (child (.inl (by simpa using m)) sub ht)
  · change Subterm t (.app 3 [J X X,c]) at h
    cases h with
    | refl => exact .inl rfl
    | arg m sub =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      exact .inr (child (.inr m.symm) sub ht)
  · change Subterm t (.app 4 [X]) at h
    cases h with
    | refl => exact .inl rfl
    | arg m sub => exact .inr (child (.inl (List.mem_singleton.mp m)) sub ht)

theorem eligible : NonOmegaOverlapping system := by
  intro r hr s hs t sub app u
  have et : t = r.lhs := by
    rcases positions hr sub app with e|rfl|rfl
    · exact e
    · simp only [system,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl <;> cases root_eq_of_omegaUnifiable u
    · simp only [system,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl <;> cases root_eq_of_omegaUnifiable u
  subst t
  refine ⟨?_,rfl⟩
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at hr hs
  rcases hr with rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl
  · rfl
  · exact (apart u).elim
  · cases root_eq_of_omegaUnifiable u
  · exact (apart u.symm).elim
  · rfl
  · cases root_eq_of_omegaUnifiable u
  · cases root_eq_of_omegaUnifiable u
  · cases root_eq_of_omegaUnifiable u
  · rfl

def tower : Nat → T
  | 0 => D c
  | n+1 => J c (tower n)

def base : Entry := ⟨tower 0,tower 1,rfl⟩
def red (n : Nat) : Entry := ⟨F (tower n) (tower n),atom 0,rfl⟩
def blue (n : Nat) : Entry := ⟨F (J (tower n) (tower n)) c,atom 1,rfl⟩
def rows (m n : Nat) : Rules := [red m,blue n,base]
def lhs : T := Q (atom 0) (atom 1)
def rhs : T := Q (F (tower 0) (tower 1)) (F (J (tower 0) (tower 0)) c)

theorem atom_ground (i : Nat) : Ground (atom i) := app_ground (by simp)
theorem tower_ground (n : Nat) : Ground (tower n) := by
  induction n with
  | zero =>
    rw [tower]
    exact app_ground (by intro t h;obtain rfl := List.mem_singleton.mp h;exact atom_ground 2)
  | succ n ih =>
    rw [tower]
    apply app_ground
    intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact atom_ground 2
    · exact ih

theorem used_base : Used system base := by
  refine ⟨tower_ground 0,tower_ground 1,gen,by simp [system],fun _ => c,?_,?_⟩ <;> rfl

theorem used_red (n) : Used system (red n) := by
  have h := supported_instance (r := diag) (by simp [system]) legal (fun _ => tower n)
    (fun _ _ => tower_ground n)
  exact h

theorem used_blue (n) : Used system (blue n) := by
  have h := supported_instance (r := off) (by simp [system]) legal (fun _ => tower n)
    (fun _ _ => tower_ground n)
  exact h

theorem support_rows (m n) : Support system (rows m n) := by
  intro r hr
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · exact used_red m
  · exact used_blue n
  · exact used_base

theorem tower_next {G : Rules} (mem : base ∈ G) (n : Nat) : Step G (tower n) (tower (n+1)) := by
  induction n with
  | zero => exact .root ⟨base,mem,Term.var,(fixed _ _ (tower_ground 0)).symm,
      (fixed _ _ (tower_ground 1)).symm⟩
  | succ n ih =>
    change Step G (J c (tower n)) (J c (tower (n+1)))
    exact .arg 5 [c] [] ih

theorem tower_eq {G : Rules} (m : base ∈ G) (i j : Nat) : conv G (tower i) (tower j) := by
  have start : ∀ n, conv G (tower 0) (tower n) := by
    intro n
    induction n with
    | zero => exact conv.refl _ _
    | succ n ih => exact ih.trans (conv.of_step (tower_next m n))
  exact (start i).symm.trans (start j)

theorem connects (m n : Nat) : conv (rows m n) lhs rhs := by
  have mem : base ∈ rows m n := by simp [rows]
  have redEdge : conv (rows m n) (F (tower m) (tower m)) (atom 0) :=
    mem_eq (a := red m) (by simp [rows]) (used_red m).1 (used_red m).2.1
  have blueEdge : conv (rows m n) (F (J (tower n) (tower n)) c) (atom 1) :=
    mem_eq (a := blue n) (by simp [rows]) (used_blue n).1 (used_blue n).2.1
  have left := redEdge.symm.trans
    (conv.args 3 (.cons (tower_eq mem m 0) (.cons (tower_eq mem m 1) .nil)))
  have right := blueEdge.symm.trans
    (conv.args 3 (.cons (conv.args 5 (.cons (tower_eq mem n 0)
      (.cons (tower_eq mem n 0) .nil))) (.cons (conv.refl _ _) .nil)))
  exact conv.args 6 (.cons left (.cons right .nil))

def model (i : Nat) : SymbolInterp Nat Bool where
  op
    | 1,[] => true
    | 3,[a,b] => if i = 0 then true else if i = 1 then false else xor a b
    | 4,[_] => decide (i = 3)
    | 5,[_,_] => decide (2 ≤ i)
    | 6,[a,b] => if i = 1 then b else a
    | _,_ => false

theorem separates (i : Nat) (hi : i < 3) :
    (model i).eval (fun _ => false) lhs ≠ (model i).eval (fun _ => false) rhs := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp [lhs,rhs,Q,F,J,c,tower,D,SymbolInterp.eval,SymbolInterp.evalList,model,atom]

theorem needs {G : Rules} (s : Support system G) (p : conv G lhs rhs)
    (i : Nat) (hi : i < 3) : ∃ r ∈ G,
      (model i).eval (fun _ => false) r.lhs ≠ (model i).eval (fun _ => false) r.rhs := by
  by_contra! h
  have valid : (model i).RulesHold G := by
    intro r hr ρ
    have e (t : T) (gt : Ground t) :
        (model i).eval ρ t = (model i).eval (fun _ => false) t := by
      let sub : Subst Nat Nat := fun _ => atom 0
      rw [← fixed sub t gt,SymbolInterp.eval_apply,SymbolInterp.eval_apply]
      have eq : (fun x => (model i).eval ρ (sub x)) =
          (fun x => (model i).eval (fun _ => false) (sub x)) := by
        funext x
        simp [sub,atom]
      rw [eq]
    rw [e _ (s _ hr).1,e _ (s _ hr).2.1]
    exact h _ hr
  exact separates i hi (SymbolInterp.eval_eq_of_conv valid p _)

def tag (r : Entry) : Nat :=
  if r.rhs = atom 0 then 0 else if r.rhs = atom 1 then 1 else 2

theorem classify {r : Entry} (u : Used system r) (i : Nat) (hi : i < 3)
    (bad : (model i).eval (fun _ => false) r.lhs ≠ (model i).eval (fun _ => false) r.rhs) :
    tag r = i := by
  obtain ⟨w,m,σ,l,t⟩ := u.2.2
  unfold tag
  rw [l,t,SymbolInterp.eval_apply,SymbolInterp.eval_apply] at bad
  rw [t]
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
    simp [diag,off,gen,F,J,c,D,X,atom,SymbolInterp.eval,SymbolInterp.evalList,model] at bad ⊢

theorem minimum_size {G : Rules} (s : Support system G) (p : conv G lhs rhs) :
    3 ≤ G.toFinset.card := by
  have cover : Finset.range 3 ⊆ G.toFinset.image tag := by
    intro i hi
    have h := Finset.mem_range.mp hi
    obtain ⟨r,m,b⟩ := needs s p i h
    exact Finset.mem_image.mpr ⟨r,List.mem_toFinset.mpr m,classify (s _ m) i h b⟩
  simpa using (Finset.card_le_card cover).trans Finset.card_image_le

theorem exact_size (m n : Nat) : (rows m n).toFinset.card = 3 :=
  Nat.le_antisymm (List.toFinset_card_le (rows m n)) (minimum_size (support_rows m n) (connects m n))

theorem full_model : (model 3).RulesHold system := by
  intro r h ρ
  simp only [system,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;>
    simp [diag,off,gen,F,J,c,D,X,atom,SymbolInterp.eval,SymbolInterp.evalList,model]

theorem constants_separate : ¬ conv system (atom 0) (atom 1) := by
  intro eq
  have bad := SymbolInterp.eval_eq_of_conv full_model eq (fun _ => false)
  simp [atom,model] at bad

theorem normal_lhs : NormalForm system lhs := by
  intro y st
  change Step system (.app 6 [atom 0,atom 1]) y at st
  rcases Step.app_inv st with ⟨r,hr,σ,eq,_⟩|⟨pre,post,a,b,eq,_,u⟩
  · simp only [system,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> cases eq
  · have m : a ∈ [atom 0,atom 1] := by rw [eq];simp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact (inert_iff 0).mp (by decide : inert system 0 = true) b u
    · exact (inert_iff 1).mp (by decide : inert system 1 = true) b u

theorem reducible_rhs : ¬ NormalForm system rhs := by
  intro n
  have step : Step system (tower 0) (tower 1) := .root used_base.2.2
  exact n _ (.arg 6 [] [F (J (tower 0) (tower 0)) c] (.arg 3 [] [tower 1] step))

theorem buried (n : Nat) : Subterm base.lhs (tower n) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    rw [tower]
    exact .arg (by simp) ih

theorem persistent (m n : Nat) : Nested (rows m n) :=
  ⟨red m,by simp [rows],base,by simp [rows],3,[tower m,tower m],tower m,rfl,
    List.mem_cons_self ..,buried m⟩

theorem early_clash (m n : Nat) : view 2 (red m).lhs ≠ view 2 (blue n).lhs := by
  cases m <;> simp [red,blue,view,F,J,c,atom,tower,D]

theorem growing (n : Nat) : (tower n).size < (tower (n+1)).size := by
  rw [tower]
  exact Term.size_lt_of_mem (by simp)

theorem copy_on_rows (m n i j : Nat) {x y : T} (p : conv (rows m n) x y) :
    conv (rows i j) x y := by
  have mem : base ∈ rows i j := by simp [rows]
  refine simulate (support_rows m n) ?_ p
  intro r hr
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl
  · have e := mem_eq (G := rows i j) (a := red i) (by simp [rows])
      (used_red i).1 (used_red i).2.1
    exact (conv.args 3 (.cons (tower_eq mem m i) (.cons (tower_eq mem m i) .nil))).trans e
  · have e := mem_eq (G := rows i j) (a := blue j) (by simp [rows])
      (used_blue j).1 (used_blue j).2.1
    have q := conv.args 5 (.cons (tower_eq mem n j) (.cons (tower_eq mem n j) .nil))
    exact (conv.args 3 (.cons q (.cons (conv.refl _ c) .nil))).trans e
  · exact mem_eq mem used_base.1 used_base.2.1

theorem invariant (m n i j : Nat) (x y : T) :
    conv (rows m n) x y ↔ conv (rows i j) x y :=
  ⟨copy_on_rows m n i j,copy_on_rows i j m n⟩

end ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting

#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.F
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.D
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.J
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.Q
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.X
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.c
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.diag
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.off
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.gen
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.system
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.legal
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.apart
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.child
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.positions
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.eligible
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.base
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.red
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.blue
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.rows
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.lhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.rhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.atom_ground
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower_ground
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.used_base
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.used_red
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.used_blue
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.support_rows
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower_next
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tower_eq
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.connects
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.model
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.separates
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.needs
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.tag
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.classify
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.minimum_size
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.exact_size
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.full_model
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.constants_separate
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.normal_lhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.reducible_rhs
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.buried
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.persistent
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.early_clash
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.growing
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.copy_on_rows
#print axioms ObservationBoundary.Meta.UniqueNormalization.PersistentGroundNesting.invariant
