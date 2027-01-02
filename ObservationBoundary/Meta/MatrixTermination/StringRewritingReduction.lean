/-
Copyright (c) 2026 Moses Rahnama. All rights reserved.
Source-available; see the file LICENSE. Free for individual research;
departmental academic use and commercial use require a paid license.
Authors: Moses Rahnama
-/
import ObservationBoundary.Meta.MatrixTermination.StringRewriting
import ObservationBoundary.Meta.MatrixTermination.AnyDimensionReduction

set_option autoImplicit false

/-!
# No algorithm for matrix interpretations of string rewriting systems

Every string rewriting system of the family of `StringRewriting.lean` terminates, and the map from a
presentation and a word to its system is primitive recursive. Slobodskoi's theorem on finite quotients of
groups then excludes an algorithm that decides, for a finite terminating string rewriting system, if a
matrix interpretation of some dimension orients it. This holds for every class of matrix interpretations
between the monotone ones over the natural numbers and all interpretations over a coefficient semiring.

Trust: kernel-only. No `sorry`, `admit`, `axiom`, `native_decide`.
-/

namespace ObservationBoundary.Meta.MatrixTermination

/-! ## Steps and termination -/

/-- One step of a string rewriting system. -/
def StrStep (rs : List (List ℕ × List ℕ)) (u v : List ℕ) : Prop :=
  ∃ x y, ∃ ρ ∈ rs, u = x ++ (ρ.1 ++ y) ∧ v = x ++ (ρ.2 ++ y)

/-- The converse of the step relation is well-founded, so no word starts an infinite sequence of steps. -/
def StrTerminates (rs : List (List ℕ × List ℕ)) : Prop := WellFounded fun v u => StrStep rs u v

/-- A scan from right to left with a counter and a state. The state is `0` if no `q` waits for a `p`, and
after a `q` it is `2`. Letters of generators turn `2` into `1`, the letters `0` to `3` turn every state
except `0` into `3`. The letter `p` counts one if it meets the state `2` or `3`. -/
def rd (a : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if a = 5 then (s.1, 2)
  else if a = 4 then (s.1 + (if s.2 = 2 ∨ s.2 = 3 then 1 else 0), 0)
  else if a ≤ 3 then (s.1, if s.2 = 0 then 0 else 3)
  else (s.1, if s.2 = 2 then 1 else s.2)

/-- The scan of a word. -/
def scan (w : List ℕ) (s : ℕ × ℕ) : ℕ × ℕ := w.foldr rd s

theorem scan_append (u v : List ℕ) (s : ℕ × ℕ) : scan (u ++ v) s = scan u (scan v s) :=
  List.foldr_append

/-- The counter of `s'` is larger by at least `k`, and the state of `s'` is the state of `s` or `3`. -/
def Dom (k : ℕ) (s s' : ℕ × ℕ) : Prop := s.1 + k ≤ s'.1 ∧ (s.2 = s'.2 ∨ (s'.2 = 3 ∧ s.2 ≠ 0))

theorem rd_dom {k : ℕ} {s s' : ℕ × ℕ} (h : Dom k s s') (a : ℕ) : Dom k (rd a s) (rd a s') := by
  obtain ⟨c, t⟩ := s
  obtain ⟨c', t'⟩ := s'
  obtain ⟨h1, h2⟩ := h
  replace h1 : c + k ≤ c' := h1
  replace h2 : t = t' ∨ (t' = 3 ∧ t ≠ 0) := h2
  unfold Dom rd
  by_cases h5 : a = 5
  · simp only [if_pos h5]
    exact ⟨h1, Or.inl trivial⟩
  by_cases h4 : a = 4
  · simp only [if_neg h5, if_pos h4]
    refine ⟨?_, Or.inl trivial⟩
    rcases h2 with rfl | ⟨rfl, _⟩ <;> split_ifs <;> omega
  by_cases h3 : a ≤ 3
  · simp only [if_neg h5, if_neg h4, if_pos h3]
    refine ⟨h1, ?_⟩
    rcases h2 with rfl | ⟨rfl, ht⟩
    · exact Or.inl rfl
    · left
      rw [if_neg ht, if_neg (by omega)]
  · simp only [if_neg h5, if_neg h4, if_neg h3]
    refine ⟨h1, ?_⟩
    rcases h2 with rfl | ⟨rfl, ht⟩
    · exact Or.inl rfl
    · right
      refine ⟨by rw [if_neg (by omega)], ?_⟩
      split_ifs <;> omega

theorem scan_dom {k : ℕ} {s s' : ℕ × ℕ} (h : Dom k s s') (x : List ℕ) :
    Dom k (scan x s) (scan x s') := by
  induction x with
  | nil => exact h
  | cons a x ih => exact rd_dom ih a

/-- The value of a letter on the natural numbers. -/
def val (a v : ℕ) : ℕ :=
  if a = 0 then 5 * v + 1 else if a = 1 then 5 * v + 5 else if a = 2 then 5 * v + 3 else
    if a = 4 ∨ a = 5 then v else v + 1

/-- The value of a word. -/
def num (w : List ℕ) (v : ℕ) : ℕ := w.foldr val v

theorem num_append (u v : List ℕ) (n : ℕ) : num (u ++ v) n = num u (num v n) := List.foldr_append

theorem val_lt {v v' : ℕ} (h : v < v') (a : ℕ) : val a v < val a v' := by
  unfold val
  split_ifs <;> omega

theorem num_lt {v v' : ℕ} (h : v < v') (x : List ℕ) : num x v < num x v' := by
  induction x with
  | nil => exact h
  | cons a x ih => exact val_lt ih a

/-- A rule that lowers the counter in every context, or keeps the bound on the counter and lowers the value
of the word. -/
def Good (ρ : List ℕ × List ℕ) : Prop :=
  (∀ s, Dom 1 (scan ρ.2 s) (scan ρ.1 s)) ∨
    ((∀ s, Dom 0 (scan ρ.2 s) (scan ρ.1 s)) ∧ ∀ v, num ρ.2 v < num ρ.1 v)

theorem terminates_of_good {rs : List (List ℕ × List ℕ)} (h : ∀ ρ ∈ rs, Good ρ) :
    StrTerminates rs := by
  let m : List ℕ → ℕ × ℕ := fun w => ((scan w (0, 0)).1, num w 0)
  have hwf : WellFounded (Prod.Lex (α := ℕ) (β := ℕ) (· < ·) (· < ·)) :=
    (Prod.lex ⟨(· < ·), wellFounded_lt⟩ ⟨(· < ·), wellFounded_lt⟩).wf
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·)) m) ?_ (InvImage.wf m hwf)
  rintro v u ⟨x, y, ρ, hρ, rfl, rfl⟩
  refine Prod.lex_def.2 ?_
  show (scan (x ++ (ρ.2 ++ y)) (0, 0)).1 < (scan (x ++ (ρ.1 ++ y)) (0, 0)).1 ∨
    (scan (x ++ (ρ.2 ++ y)) (0, 0)).1 = (scan (x ++ (ρ.1 ++ y)) (0, 0)).1 ∧
      num (x ++ (ρ.2 ++ y)) 0 < num (x ++ (ρ.1 ++ y)) 0
  simp only [scan_append, num_append]
  rcases h ρ hρ with h1 | ⟨h1, h2⟩
  · have h3 := (scan_dom (h1 (scan y (0, 0))) x).1
    exact Or.inl (by omega)
  · have h3 := (scan_dom (h1 (scan y (0, 0))) x).1
    have h4 := num_lt (h2 (num y 0)) x
    omega

/-- The state after a letter `0` to `3`. -/
def lv (s : ℕ × ℕ) : ℕ × ℕ := (s.1, if s.2 = 0 then 0 else 3)

theorem rd_small {a : ℕ} (ha : a ≤ 3) (s : ℕ × ℕ) : rd a s = lv s := by
  unfold rd lv
  rw [if_neg (by omega), if_neg (by omega), if_pos ha]

theorem rd_gl (l : ℕ × Bool) (s : ℕ × ℕ) : rd (gl l) s = (s.1, if s.2 = 2 then 1 else s.2) := by
  have h := gl_ge l
  unfold rd
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem lv_rd_gl (l : ℕ × Bool) (s : ℕ × ℕ) : lv (rd (gl l) s) = lv s := by
  rw [rd_gl]
  unfold lv
  refine Prod.ext rfl ?_
  dsimp only
  split_ifs <;> omega

theorem rd_gl_lv (l : ℕ × Bool) (s : ℕ × ℕ) : rd (gl l) (lv s) = lv s := by
  rw [rd_gl]
  unfold lv
  refine Prod.ext rfl ?_
  dsimp only
  split_ifs <;> omega

theorem lv_lv (s : ℕ × ℕ) : lv (lv s) = lv s := by
  unfold lv
  refine Prod.ext rfl ?_
  dsimp only
  split_ifs <;> omega

/-- A letter of `gam` is `3` or the letter of a generator. -/
theorem gam_cases {gs : List ℕ} {a : ℕ} (ha : a ∈ gam gs) : a = 3 ∨ ∃ l, a = gl l := by
  rcases List.mem_cons.1 ha with rfl | ha
  · exact Or.inl rfl
  · obtain ⟨i, _, ha⟩ := List.mem_flatMap.1 ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, List.mem_singleton.1 ha⟩

theorem lv_rd_gam {gs : List ℕ} {a : ℕ} (ha : a ∈ gam gs) (s : ℕ × ℕ) :
    lv (rd a s) = lv s ∧ rd a (lv s) = lv s := by
  rcases gam_cases ha with rfl | ⟨l, rfl⟩
  · rw [rd_small le_rfl, rd_small le_rfl, lv_lv]
    exact ⟨rfl, rfl⟩
  · exact ⟨lv_rd_gl l s, rd_gl_lv l s⟩

theorem val_gam {gs : List ℕ} {a : ℕ} (ha : a ∈ gam gs) (v : ℕ) : val a v = v + 1 := by
  rcases gam_cases ha with rfl | ⟨l, rfl⟩
  · rfl
  · have h := gl_ge l
    unfold val
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem lv_scan_gen (w : List (ℕ × Bool)) (s : ℕ × ℕ) : lv (scan (w.map gl) s) = lv s := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    show lv (rd (gl l) (scan (w.map gl) s)) = _
    rw [lv_rd_gl, ih]

theorem scan_gen_two (w : List (ℕ × Bool)) (c : ℕ) :
    scan (w.map gl) (c, 2) = (c, if w = [] then 2 else 1) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    show rd (gl l) (scan (w.map gl) (c, 2)) = _
    rw [ih, rd_gl, if_neg (List.cons_ne_nil l w)]
    refine Prod.ext rfl ?_
    dsimp only
    split_ifs <;> omega

theorem le_num_gen (w : List (ℕ × Bool)) (v : ℕ) : v ≤ num (w.map gl) v := by
  induction w with
  | nil => exact le_rfl
  | cons l w ih =>
    show v ≤ val (gl l) (num (w.map gl) v)
    rw [val_gam (gs := [l.1]) (gl_mem List.mem_cons_self)]
    omega

theorem dom_lv (s : ℕ × ℕ) : Dom 0 s (lv s) := by
  obtain ⟨c, t⟩ := s
  refine ⟨le_rfl, ?_⟩
  show t = (if t = 0 then 0 else 3) ∨ ((if t = 0 then 0 else 3) = 3 ∧ t ≠ 0)
  split_ifs with h
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

theorem dom_refl (s : ℕ × ℕ) : Dom 0 s s := ⟨le_rfl, Or.inl rfl⟩

/-- Every string rewriting system of the family terminates. -/
theorem strSys_terminates (p : List (List (ℕ × Bool)) × List (ℕ × Bool)) :
    StrTerminates (strSys p) := by
  refine terminates_of_good fun ρ hρ => ?_
  have hne : (full p).2 ≠ [] := List.cons_ne_nil _ _
  unfold strSys at hρ
  generalize full p = q at hρ hne
  rcases List.mem_append.1 hρ with hρ | hρ
  · obtain ⟨a, ha, hρ⟩ := List.mem_flatMap.1 hρ
    have h1 := fun s => (lv_rd_gam ha s).1
    have h2 := fun s => (lv_rd_gam ha s).2
    have h3 := val_gam ha
    rcases List.mem_cons.1 hρ with rfl | hρ
    · refine Or.inr ⟨fun s => ?_, fun v => ?_⟩
      · show Dom 0 (rd 1 s) (rd 0 (rd a s))
        rw [rd_small (by omega), rd_small (by omega), h1]
        exact dom_refl _
      · show val 1 v < val 0 (val a v)
        rw [h3]
        show 5 * v + 5 < 5 * (v + 1) + 1
        omega
    rcases List.mem_cons.1 hρ with rfl | hρ
    · refine Or.inr ⟨fun s => ?_, fun v => ?_⟩
      · show Dom 0 (rd a (rd 2 s)) (rd 1 s)
        rw [rd_small (a := 2) (by omega), rd_small (a := 1) (by omega), h2]
        exact dom_refl _
      · show val a (val 2 v) < val 1 v
        rw [h3]
        show 5 * v + 3 + 1 < 5 * v + 5
        omega
    · rw [List.mem_singleton.1 hρ]
      refine Or.inr ⟨fun s => ?_, fun v => ?_⟩
      · show Dom 0 (rd a (rd 0 s)) (rd 2 s)
        rw [rd_small (a := 0) (by omega), rd_small (a := 2) (by omega), h2]
        exact dom_refl _
      · show val a (val 0 v) < val 2 v
        rw [h3]
        show 5 * v + 1 + 1 < 5 * v + 3
        omega
  rcases List.mem_append.1 hρ with hρ | hρ
  · rcases List.mem_cons.1 hρ with rfl | hρ
    · refine Or.inr ⟨fun s => ?_, fun v => ?_⟩
      · show Dom 0 s (rd 0 s)
        rw [rd_small (by omega)]
        exact dom_lv s
      · show v < 5 * v + 1
        omega
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hρ
      obtain ⟨w, rfl, _, _⟩ := relW_spec hr
      refine Or.inr ⟨fun s => ?_, fun v => ?_⟩
      · show Dom 0 s (rd 3 (scan (w.map gl) s))
        rw [rd_small le_rfl, lv_scan_gen]
        exact dom_lv s
      · show v < num (w.map gl) v + 1
        have h1 := le_num_gen w v
        omega
  · rw [List.mem_singleton.1 hρ]
    refine Or.inl fun s => ?_
    show Dom 1 (rd 4 (scan (q.2.map gl ++ [5]) s)) (rd 4 (rd 5 s))
    have e : scan (q.2.map gl ++ [5]) s = (s.1, 1) := by
      rw [scan_append]
      show scan (q.2.map gl) (s.1, 2) = _
      rw [scan_gen_two, if_neg hne]
    rw [e]
    exact ⟨le_rfl, Or.inl rfl⟩

/-! ## The map to the string system is primitive recursive -/

theorem gl_primrec : Primrec gl := by
  have h1 : Primrec fun l : ℕ × Bool => cond l.2 6 7 :=
    Primrec.cond Primrec.snd (Primrec.const 6) (Primrec.const 7)
  refine (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst) h1).of_eq
    fun l => ?_
  obtain ⟨i, b⟩ := l
  cases b <;> rfl

theorem glB_primrec (b : Bool) : Primrec fun i : ℕ => gl (i, b) :=
  gl_primrec.comp (Primrec.pair Primrec.id (Primrec.const b))

theorem map_gl_primrec : Primrec fun w : List (ℕ × Bool) => w.map gl :=
  Primrec.list_map Primrec.id (gl_primrec.comp Primrec.snd).to₂

theorem full_primrec : Primrec full :=
  Primrec.pair Primrec.fst (Primrec.list_cons.comp (Primrec.const _)
    (Primrec.list_cons.comp (Primrec.const _) Primrec.snd))

theorem gam_primrec : Primrec gam := by
  have h1 : Primrec fun i : ℕ => [gl (i, true), gl (i, false)] :=
    Primrec.list_cons.comp (glB_primrec true)
      (Primrec.list_cons.comp (glB_primrec false) (Primrec.const []))
  exact Primrec.list_cons.comp (Primrec.const 3)
    (Primrec.list_flatMap Primrec.id (h1.comp Primrec.snd).to₂)

theorem relW_primrec : Primrec relW := by
  have h2 : ∀ b : Bool, Primrec fun i : ℕ => [gl (i, b), gl (i, !b)] := fun b =>
    Primrec.list_cons.comp (glB_primrec b)
      (Primrec.list_cons.comp (glB_primrec (!b)) (Primrec.const []))
  have h3 : Primrec fun i : ℕ => [[gl (i, true), gl (i, false)], [gl (i, false), gl (i, true)]] :=
    Primrec.list_cons.comp (h2 true) (Primrec.list_cons.comp (h2 false) (Primrec.const []))
  exact Primrec.list_cons.comp (Primrec.const [])
    (Primrec.list_append.comp (Primrec.list_flatMap gens_primrec (h3.comp Primrec.snd).to₂)
      (Primrec.list_map Primrec.fst (map_gl_primrec.comp Primrec.snd).to₂))

theorem testR_primrec : Primrec testR :=
  Primrec.pair (Primrec.const [4, 5]) (Primrec.list_cons.comp (Primrec.const 4)
    (Primrec.list_append.comp map_gl_primrec (Primrec.const [5])))

/-- The map from a presentation and a word to the string system is primitive recursive. -/
theorem strSys_primrec : Primrec strSys := by
  have h1 : Primrec fun a : ℕ => [0, a] :=
    Primrec.list_cons.comp (Primrec.const 0) (Primrec.list_cons.comp Primrec.id (Primrec.const []))
  have h2 : ∀ c : ℕ, Primrec fun a : ℕ => [a, c] := fun c =>
    Primrec.list_cons.comp Primrec.id (Primrec.const [c])
  have h3 : Primrec fun a : ℕ =>
      ([([0, a], [1]), ([1], [a, 2]), ([2], [a, 0])] : List (List ℕ × List ℕ)) :=
    Primrec.list_cons.comp (Primrec.pair h1 (Primrec.const [1]))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const [1]) (h2 2))
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const [2]) (h2 0)) (Primrec.const [])))
  have h4 : Primrec fun r : List ℕ => ((3 :: r, []) : List ℕ × List ℕ) :=
    Primrec.pair (Primrec.list_cons.comp (Primrec.const 3) Primrec.id) (Primrec.const [])
  have hf := full_primrec
  exact Primrec.list_append.comp
    (Primrec.list_flatMap (gam_primrec.comp (gens_primrec.comp hf)) (h3.comp Primrec.snd).to₂)
    (Primrec.list_append.comp
      (Primrec.list_cons.comp (Primrec.const _)
        (Primrec.list_map (relW_primrec.comp hf) (h4.comp Primrec.snd).to₂))
      (Primrec.list_cons.comp (testR_primrec.comp (Primrec.snd.comp hf)) (Primrec.const [])))

theorem relSys_primrec : Primrec relSys := by
  have h1 : Primrec fun r : List ℕ => ([(r, []), ([], r)] : List (List ℕ × List ℕ)) :=
    Primrec.list_cons.comp (Primrec.pair Primrec.id (Primrec.const []))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const []) Primrec.id) (Primrec.const []))
  exact Primrec.list_flatMap (relW_primrec.comp full_primrec) (h1.comp Primrec.snd).to₂

/-! ## The theorems -/

section Theorems

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
  [CanonicallyOrderedAdd R] [Archimedean R] {K : Type*} [Field K]

/-- String rewriting systems. The hypothesis is Slobodskoi's theorem. Let `X` be a property of
finite string rewriting systems that holds if a monotone matrix interpretation over the natural numbers of
some dimension orients every rule, and that implies an orientation of every rule by one matrix
interpretation over `R` of some dimension. No computable function gives the right answer for `X` on every
terminating system. -/
theorem not_computable_strings (φ : R →+* K) (hφ : Function.Injective φ)
    (slobodskoi : ¬ ComputablePred Survives) {X : List (List ℕ × List ℕ) → Prop}
    (h1 : ∀ rs, (∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧
      ∀ ρ ∈ rs, I.Orients {0} 1 (strT ρ.1) (strT ρ.2)) → X rs)
    (h2 : ∀ rs, X rs → ∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧
      ∃ I : Interpretation R strSig D, ∀ ρ ∈ rs, I.Orients J δ (strT ρ.1) (strT ρ.2)) :
    ¬ ∃ f : List (List ℕ × List ℕ) → Bool, Computable f ∧
      ∀ rs, StrTerminates rs → (f rs = true ↔ X rs) := by
  rintro ⟨f, hf, h⟩
  refine slobodskoi (ComputablePred.computable_iff.2
    ⟨fun p => f (strSys p), hf.comp strSys_primrec.to_comp, ?_⟩)
  funext p
  have hN := (strings_iff (Nat.castRingHom ℚ) Nat.cast_injective p).2
  have hR := (strings_iff φ hφ p).1
  have hp := h _ (strSys_terminates p)
  exact propext ⟨fun hs => hp.2 (h1 _ (hN.2 hs)), fun hf' => hR.1 (h2 _ (hp.1 hf'))⟩

/-- The relative form. The input is a finite system `S` of weak rules and one strict rule `ρ`. -/
theorem not_computable_relative (φ : R →+* K) (hφ : Function.Injective φ)
    (slobodskoi : ¬ ComputablePred Survives)
    {X : List (List ℕ × List ℕ) × (List ℕ × List ℕ) → Prop}
    (h1 : ∀ c, (∃ (D : ℕ) (I : Interpretation ℕ strSig (D + 1)), I.IsMonotone {0} ∧
      (∀ ρ ∈ c.1, I.Weak (strT ρ.1) (strT ρ.2)) ∧ I.Orients {0} 1 (strT c.2.1) (strT c.2.2)) → X c)
    (h2 : ∀ c, X c → ∃ (D : ℕ) (J : Set (Fin D)) (δ : R), 0 < δ ∧ ∃ I : Interpretation R strSig D,
      (∀ ρ ∈ c.1, I.Weak (strT ρ.1) (strT ρ.2)) ∧ I.Orients J δ (strT c.2.1) (strT c.2.2)) :
    ¬ ComputablePred X := by
  intro hX
  refine slobodskoi (ComputablePred.computable_of_manyOneReducible
    ⟨fun p => (relSys p, testR (full p).2), (Primrec.pair relSys_primrec
      (testR_primrec.comp (Primrec.snd.comp full_primrec))).to_comp, fun p => ?_⟩ hX)
  have hN := (relative_iff (Nat.castRingHom ℚ) Nat.cast_injective p).2
  have hR := (relative_iff φ hφ p).1
  exact ⟨fun hs => h1 _ (hN.2 hs), fun hx => hR.1 (h2 _ hx)⟩

end Theorems

end ObservationBoundary.Meta.MatrixTermination
