/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.ArithmeticConsequences

set_option autoImplicit false

/-!
# Two linear rules on a fixed finite unary signature

A word encodes one chain of unary applications on a single
variable. The signature also contains a constant. A context gives a prefix,
and a substitution gives a suffix. The proofs use the general term syntax,
contextual RuleStep and NatAlgebra at the same starting value.
-/

namespace ObservationBoundary.Meta.MatrixTermination.Problem28

def chainSig (d : ℕ) : Signature :=
  ⟨Option (Fin (d+1)),fun s => Option.elim s 0 (fun _ => 1)⟩

def chainLetter (d i : ℕ) : Fin (d+1) := ⟨min i d,by omega⟩

def InAlphabet (d : ℕ) (rs : Rules) : Prop :=
  ∀ r ∈ rs, ∀ i ∈ r.1 ++ r.2, i ≤ d

theorem inAlphabet_of_over {A : List ℕ} {rs : Rules} (h : Over A rs) :
    InAlphabet A.sum rs := by
  have bound (l : List ℕ) (i : ℕ) (hi : i ∈ l) : i ≤ l.sum := by
    induction l with
    | nil => exact (List.not_mem_nil hi).elim
    | cons j l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · exact le_add_left (ih hi)
  exact fun r hr i hi => bound _ _ (h r hr i hi)

variable {d c : ℕ} {rs : Rules} {X : Type}

def wrap : List ℕ → Term (chainSig d) X → Term (chainSig d) X
  | [],t => t
  | a :: w,t => .app (some (chainLetter d a)) (fun _ => wrap w t)

def unaryWord (d : ℕ) (w : List ℕ) : Term (chainSig d) Unit := wrap w (.var ())

def chainRead : Term (chainSig d) X → List ℕ
  | .var _ => []
  | .app none _ => []
  | .app (some a) ts => a.val :: chainRead (ts (0 : Fin 1))

theorem chain_read (w : List ℕ) (t : Term (chainSig d) X) (hw : ∀ i ∈ w, i ≤ d) :
    chainRead (wrap w t) = w ++ chainRead t := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change min i d :: chainRead (wrap w t) = i :: (w ++ chainRead t)
    rw [min_eq_left (hw i List.mem_cons_self),ih (fun j h => hw j (List.mem_cons_of_mem _ h))]

theorem unary_read (w : List ℕ) (hw : ∀ i ∈ w, i ≤ d) :
    chainRead (unaryWord d w) = w := by
  simpa [unaryWord,chainRead] using chain_read w (.var () : Term (chainSig d) Unit) hw

/-- The number of variable leaves in a unary term. -/
def chainLeaves : Term (chainSig d) Unit → ℕ
  | .var _ => 1
  | .app none _ => 0
  | .app (some _) t => chainLeaves (t (0 : Fin 1))

theorem unary_leaves (w : List ℕ) : chainLeaves (unaryWord d w) = 1 := by
  unfold unaryWord
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem unary_injective {x y : List ℕ} (hx : ∀ i ∈ x, i ≤ d) (hy : ∀ i ∈ y, i ≤ d)
    (h : unaryWord d x = unaryWord d y) : x = y := by
  have h' := congrArg chainRead h
  rwa [unary_read _ hx,unary_read _ hy] at h'

theorem unary_not_variable {w : List ℕ} (hw : w ≠ []) (x : Unit) :
    unaryWord d w ≠ .var x := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons _ _ => intro h; cases h

theorem wrap_append (w v : List ℕ) (t : Term (chainSig d) X) :
    wrap (w ++ v) t = wrap w (wrap v t) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.cons_append,wrap,ih]

theorem unary_subst (w : List ℕ) (σ : Unit → Term (chainSig d) X) :
    (unaryWord d w).subst σ = wrap w (σ ()) := by
  unfold unaryWord
  induction w with
  | nil => rfl
  | cons a w ih => simp only [wrap,Term.subst,ih]

def unaryStep (rs : Rules) (s t : Term (chainSig d) X) : Prop :=
  ∃ r ∈ rs, RuleStep (unaryWord d r.1) (unaryWord d r.2) s t

theorem read_unary_step (ha : InAlphabet d rs) {s t : Term (chainSig d) X}
    (h : unaryStep rs s t) : StrStep rs (chainRead s) (chainRead t) := by
  obtain ⟨r,hr,hs⟩ := h
  induction hs with
  | root σ =>
    rw [unary_subst, unary_subst]
    exact ⟨[],chainRead (σ ()),r,hr,
      chain_read _ _ (fun i hi => ha r hr i (List.mem_append_left _ hi)),
      chain_read _ _ (fun i hi => ha r hr i (List.mem_append_right _ hi))⟩
  | arg a ts j v _ ih =>
    change Option (Fin (d+1)) at a
    cases a with
    | none => exact Fin.elim0 j
    | some b =>
      obtain ⟨p,q,r,hr,hp,hq⟩ := ih
      have eq : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j _
      subst j
      refine ⟨b.val :: p,q,r,hr,?_,?_⟩
      · simp only [chainRead,List.cons_append,hp]
      · simp only [chainRead,List.cons_append,Function.update_self,hq]

theorem wrap_unary_step {u v : List ℕ} (h : StrStep rs u v) (t : Term (chainSig d) X) :
    unaryStep rs (wrap u t) (wrap v t) := by
  obtain ⟨p,q,r,hr,rfl,rfl⟩ := h
  refine ⟨r,hr,?_⟩
  induction p with
  | nil =>
    have hroot := RuleStep.root (l := unaryWord d r.1) (r := unaryWord d r.2)
      (fun _ => wrap q t)
    rw [unary_subst,unary_subst] at hroot
    simpa only [List.nil_append,wrap_append] using hroot
  | cons i p ih =>
    have hc := RuleStep.arg (l := unaryWord d r.1) (r := unaryWord d r.2)
      (some (chainLetter d i))
      (fun _ => wrap (p ++ (r.1 ++ q)) t) (0 : Fin 1) _ ih
    have eq : Function.update (fun _ : Fin 1 => wrap (p ++ (r.1 ++ q)) t) 0
        (wrap (p ++ (r.2 ++ q)) t) = fun _ => wrap (p ++ (r.2 ++ q)) t := by
      funext j
      rw [Subsingleton.elim j 0,Function.update_self]
    exact (congrArg (fun f : Fin 1 → Term (chainSig d) X =>
      RuleStep (unaryWord d r.1) (unaryWord d r.2)
        (wrap ((i :: p) ++ (r.1 ++ q)) t) (.app (some (chainLetter d i)) f)) eq).mp hc

def UnaryTerminates (d : ℕ) (rs : Rules) : Prop :=
  ∀ X : Type, WellFounded fun v u : Term (chainSig d) X => unaryStep rs u v

theorem unary_terminates (ha : InAlphabet d rs) (h : StrTerminates rs) :
    UnaryTerminates d rs :=
  fun _ => Subrelation.wf (r := InvImage (fun v u => StrStep rs u v) chainRead)
    (fun hs => read_unary_step ha hs) (InvImage.wf _ h)

theorem unary_ground (ha : InAlphabet d rs) :
    (WellFounded fun v u : Term (chainSig d) Empty => unaryStep rs u v) ↔ StrTerminates rs := by
  let t : Term (chainSig d) Empty := .app none (fun i => Fin.elim0 i)
  exact ⟨fun h => Subrelation.wf (r := InvImage (fun v u : Term (chainSig d) Empty => unaryStep rs u v)
    (fun w => wrap w t)) (fun hs => wrap_unary_step hs t) (InvImage.wf _ h),
    fun h => unary_terminates ha h _⟩

def chainAlgebra (d : ℕ) {f : ℕ → ℕ → ℕ} (h : ExpOn c f) :
    NatAlgebra (chainSig d) c where
  fn
    | none,_ => c
    | some i,x => f i.val (x (0 : Fin 1))
  closed s x hx := by
    change Option (Fin (d+1)) at s
    cases s with
    | none => exact le_rfl
    | some i => exact (h i.val).2.2 _ (hx (0 : Fin 1))
  mono s x y j hx _ hlt _ := by
    change Option (Fin (d+1)) at s
    cases s with
    | none => exact Fin.elim0 j
    | some i =>
      have hj : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ j _
      rw [hj] at hlt
      exact (h i.val).2.1 _ _ (hx (0 : Fin 1)) hlt

theorem chain_exponential {f : ℕ → ℕ → ℕ} (h : ExpOn c f) :
    (chainAlgebra d h).Exponential := by
  intro s
  change Option (Fin (d+1)) at s
  cases s with
  | none => exact .const c
  | some i => exact (h i.val).1.toN

def chainFunction (I : NatAlgebra (chainSig d) c) (i n : ℕ) : ℕ :=
  I.fn (some (chainLetter d i)) (fun _ => n)

theorem chain_on (I : NatAlgebra (chainSig d) c) (h : I.Exponential) :
    ExpOn c (chainFunction I) := by
  intro a
  let j := some (chainLetter d a)
  refine ⟨(h j).one,?_,?_⟩
  · intro x y hx hxy
    exact I.mono j (fun _ => x) (fun _ => y) (0 : Fin 1)
      (fun _ => hx) (fun _ => le_trans hx hxy.le) hxy
      (fun k hk => (hk (@Subsingleton.elim (Fin 1) _ k 0)).elim)
  · intro x hx
    exact I.closed j (fun _ => x) (fun _ => hx)

theorem unary_eval (I : NatAlgebra (chainSig d) c) (w : List ℕ) (a : Unit → ℕ) :
    I.eval a (unaryWord d w) = wval (chainFunction I) w (a ()) := by
  unfold unaryWord
  induction w with
  | nil => rfl
  | cons i w ih =>
    change I.fn (some (chainLetter d i)) (fun _ => I.eval a (wrap w (.var ()))) = _
    rw [ih]
    rfl

def UnaryOrientable (d c : ℕ) (rs : Rules) : Prop :=
  ∃ I : NatAlgebra (chainSig d) c, I.Exponential ∧
    ∀ r ∈ rs, I.Orients (unaryWord d r.1) (unaryWord d r.2)

theorem unary_iff (ha : InAlphabet d rs) (c : ℕ) :
    UnaryOrientable d c rs ↔ ExpOrientedFrom c rs := by
  constructor
  · rintro ⟨I,hi,h⟩
    refine ⟨chainFunction I,chain_on I hi,fun r hr x hx => ?_⟩
    have H := h r hr (fun _ => x) (fun _ => hx)
    rwa [unary_eval,unary_eval] at H
  · rintro ⟨f,hf,h⟩
    have he (w : List ℕ) (hw : ∀ i ∈ w, i ≤ d) (x : ℕ) :
        wval (chainFunction (chainAlgebra d hf)) w x = wval f w x := by
      induction w with
      | nil => rfl
      | cons i w ih =>
        change f (min i d) (wval (chainFunction (chainAlgebra d hf)) w x) = f i (wval f w x)
        rw [min_eq_left (hw _ List.mem_cons_self),ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))]
    refine ⟨chainAlgebra d hf,chain_exponential hf,fun r hr a ha' => ?_⟩
    rw [unary_eval,unary_eval,he _ (fun i hi => ha r hr i (List.mem_append_right _ hi)),
      he _ (fun i hi => ha r hr i (List.mem_append_left _ hi))]
    exact h r hr _ (ha' ())

theorem unary_family {S : ℕ → Prop} (hS : REPred S) :
    ∃ (d : ℕ) (u : ℕ → Rules), Primrec u ∧
      (∀ n, ProperPair (u n) ∧ InAlphabet d (u n) ∧ UnaryTerminates d (u n)) ∧
      ∀ n c, S n ↔ UnaryOrientable d c (u n) := by
  obtain ⟨A,u,hu,hp,he⟩ := individually_certified hS
  have hn : ∀ n, u n ≠ [] := by
    intro n
    obtain ⟨_,_,_,_,hr,_⟩ := (hp n).1
    rw [hr]
    exact List.cons_ne_nil _ _
  have ha (n : ℕ) := inAlphabet_of_over (hp n).2.1
  refine ⟨A.sum,u,hu,fun n => ⟨(hp n).1,ha n,unary_terminates (ha n) (hp n).2.2.1⟩,
    fun n c => ?_⟩
  rw [unary_iff (ha n)]
  exact he (ExpOrientedFrom c) ⟨fun _ h => expFrom_of_nat c h,
    fun k h => cofinal_of_removal (expRemovesFrom_of_oriented (hn k) h)⟩ n

/-- One fixed signature and one family work for every cutoff test between the
universal and existential readings. The solver may be partial outside the promise. -/
theorem rta28_unary :
    ∃ d : ℕ, ∀ X : Rules → Prop,
      (∀ r, (∀ c, UnaryOrientable d c r) → X r) →
      (∀ r, X r → ∃ c, UnaryOrientable d c r) →
      ¬ ∃ f : Rules →. Bool, Partrec f ∧
        ∀ r, ProperPair r → InAlphabet d r → UnaryTerminates d r →
          ∃ b, b ∈ f r ∧ (b = true ↔ X r) := by
  obtain ⟨n,u,hu,hp,he⟩ := unary_family halts_enumerable
  refine ⟨n,?_⟩
  rintro P h₁ h₂ ⟨f,hf,h⟩
  apply no_partial halts_undecidable hu.to_comp hf
  intro i
  obtain ⟨b,hb,hv⟩ := h _ (hp i).1 (hp i).2.1 (hp i).2.2
  refine ⟨b,hb,hv.trans ⟨?_, fun hi => h₁ _ (fun c => (he i c).mp hi)⟩⟩
  intro hx
  obtain ⟨c,hc⟩ := h₂ _ hx
  exact (he i c).mpr hc

end ObservationBoundary.Meta.MatrixTermination.Problem28
