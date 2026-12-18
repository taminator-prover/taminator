/-
Executions by induction, with lists (proved, not trusted).

The trusted core defines executions as in the Tamarin book (`Execution.wellFormed`: conditions
(E1)--(E3) on vectors of states and rule instances). For proofs it is more convenient to
write states and actions as lists of facts and to build executions step by step:
`Run E sig R S tr ns` holds if some execution ends in the state `↑S` and has the actions
`tr`, where `ns` are the fresh values created so far (the `x` of the steps whose state
difference is `{Fr(x)}`, condition (E3)).
`Theory.traces_iff_run` shows that both describe the same traces.
-/
import TamarinLib.Core.Theory
import TamarinLib.Helpers.Equational

namespace TamarinLib

/-! ## Facts and rules modulo E -/

theorem Forall2.refl {α : Type} {R : α → α → Prop} (h : ∀ a, R a a) : ∀ l : List α, List.Forall₂ R l l
  | [] => .nil
  | a :: l => .cons (h a) (Forall2.refl h l)

theorem Forall2.symm {α : Type} {R : α → α → Prop} (h : ∀ a b, R a b → R b a) :
    ∀ {l₁ l₂ : List α}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₂ l₁
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (h _ _ h1) (Forall2.symm h h2)

theorem Forall2.trans {α : Type} {R : α → α → Prop} (h : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l₁ l₂ l₃ : List α}, List.Forall₂ R l₁ l₂ → List.Forall₂ R l₂ l₃ → List.Forall₂ R l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 h2, .cons h3 h4 => .cons (h _ _ _ h1 h3) (Forall2.trans h h2 h4)

theorem Fact.EqE.refl (E : Set Equation) (sig : TermSignature) (f : Fact) : Fact.EqE E sig f f :=
  ⟨rfl, Forall2.refl (fun t => TamarinLib.EqE.refl t) _⟩

theorem Fact.EqE.symm {E : Set Equation} {sig : TermSignature} {f g : Fact} (h : Fact.EqE E sig f g) :
    Fact.EqE E sig g f :=
  ⟨h.1.symm, Forall2.symm (fun _ _ h => TamarinLib.EqE.symm h) h.2⟩

theorem Fact.EqE.trans {E : Set Equation} {sig : TermSignature} {f g k : Fact} (h1 : Fact.EqE E sig f g)
    (h2 : Fact.EqE E sig g k) : Fact.EqE E sig f k :=
  ⟨h1.1.trans h2.1,
    Forall2.trans (R := TamarinLib.EqE E sig) (fun _ _ _ a b => TamarinLib.EqE.trans a b) h1.2 h2.2⟩

theorem FactMultiset.EqE.refl (E : Set Equation) (sig : TermSignature) (M : FactMultiset) : M.EqE E sig M :=
  Multiset.rel_refl_of_refl_on (fun f _ => Fact.EqE.refl E sig f)

theorem FactMultiset.EqE.symm {E : Set Equation} {sig : TermSignature} {M N : FactMultiset}
    (h : M.EqE E sig N) : N.EqE E sig M :=
  Multiset.rel_flip.1 (h.mono fun _ _ _ _ hab => hab.symm)

theorem FactMultiset.EqE.trans {E : Set Equation} {sig : TermSignature} {M N K : FactMultiset}
    (h₁ : M.EqE E sig N) (h₂ : N.EqE E sig K) : M.EqE E sig K :=
  haveI : IsTrans Fact (Fact.EqE E sig) := ⟨fun _ _ _ => Fact.EqE.trans⟩
  Multiset.Rel.trans _ h₁ h₂

/-- Every fact of `M` has an E-equal partner in `N`, if `M =_E N`. -/
theorem FactMultiset.EqE.mem {E : Set Equation} {sig : TermSignature} {M N : FactMultiset}
    (h : M.EqE E sig N) {f : Fact} (hf : f ∈ M) : ∃ g ∈ N, Fact.EqE E sig f g :=
  Multiset.exists_mem_of_rel_of_mem h hf

/-- Lists of pairwise E-equal facts are E-equal multisets. -/
theorem FactMultiset.EqE.of_forall2 {E : Set Equation} {sig : TermSignature} {A B : List Fact}
    (h : List.Forall₂ (Fact.EqE E sig) A B) : FactMultiset.EqE E sig ↑A ↑B := by
  induction h with
  | nil => exact Multiset.Rel.zero
  | cons hab _ ih => rw [← Multiset.cons_coe, ← Multiset.cons_coe]; exact ih.cons hab

/-- A fact of `M =_E {f}` is E-equal to `f`. -/
theorem FactMultiset.EqE.singleton {E : Set Equation} {sig : TermSignature} {M : FactMultiset} {f : Fact}
    (h : M.EqE E sig {f}) : ∃ g ∈ M, Fact.EqE E sig g f :=
  h.symm.mem (Multiset.mem_singleton_self f) |>.imp fun _ ⟨hg, he⟩ => ⟨hg, he.symm⟩

/-- `{Fr(x)} =_E {Fr(y)}` iff `x =_E y`. -/
theorem FactMultiset.EqE.frFact_iff {E : Set Equation} {sig : TermSignature} {x y : Term} :
    FactMultiset.EqE E sig {frFact x} {frFact y} ↔ TamarinLib.EqE E sig x y := by
  have hf : Fact.EqE E sig (frFact x) (frFact y) ↔ TamarinLib.EqE E sig x y := by
    simp [Fact.EqE, frFact]
  constructor
  · intro h
    obtain ⟨g, hg, he⟩ := h.singleton
    rw [Multiset.mem_singleton.1 hg] at he; exact hf.1 he
  · intro h
    simpa using FactMultiset.EqE.of_forall2 (E := E) (sig := sig) (.cons (hf.2 h) .nil)

theorem Rule.EqE.refl (E : Set Equation) (sig : TermSignature) (r : Rule) : r.EqE E sig r :=
  ⟨rfl, .refl E sig _, .refl E sig _, .refl E sig _⟩

theorem Rule.EqE.symm {E : Set Equation} {sig : TermSignature} {r₁ r₂ : Rule}
    (h : r₁.EqE E sig r₂) : r₂.EqE E sig r₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem Rule.EqE.trans {E : Set Equation} {sig : TermSignature} {r₁ r₂ r₃ : Rule}
    (h₁ : r₁.EqE E sig r₂) (h₂ : r₂.EqE E sig r₃) : r₁.EqE E sig r₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.trans h₂.2.2.2⟩

/-! ## Multisets of facts written as lists -/

@[simp] theorem lfacts_coe (L : List Fact) :
    lfacts (L : Multiset Fact) = ↑(L.filter (fun p => !p.symbol.persistent)) := by
  simp only [lfacts, Multiset.filter_coe]; congr 2

@[simp] theorem pfacts_coe (L : List Fact) :
    pfacts (L : Multiset Fact) = ↑(L.filter (fun p => p.symbol.persistent)) := by
  simp only [pfacts, Multiset.filter_coe]; congr 2

theorem lfacts_map_subst (σ : Var → Term) (M : Multiset Fact) :
    lfacts (M.map (Fact.subst σ)) = (lfacts M).map (Fact.subst σ) := by
  simp only [lfacts, Multiset.filter_map]; rfl

theorem pfacts_map_subst (σ : Var → Term) (M : Multiset Fact) :
    pfacts (M.map (Fact.subst σ)) = (pfacts M).map (Fact.subst σ) := by
  simp only [pfacts, Multiset.filter_map]; rfl

/-! ## Steps with states written as lists -/

/-- A step between states written as lists. -/
def LStep (E : Set Equation) (sig : TermSignature) (R : Set Rule) (S : List Fact) (ρ : Rule)
    (S' : List Fact) : Prop :=
  Step E sig R ↑S ρ ↑S'

/-- The step from `S` to `S'` creates the fresh value `x`: the state difference is `{Fr(x)}`
(condition (E3) of `Execution.wellFormed`; the difference uses the core's classical equality). -/
def NewFresh (S S' : FactMultiset) (x : Term) : Prop :=
  @HSub.hSub FactMultiset FactMultiset FactMultiset (@instHSub FactMultiset (@Multiset.instSub Fact
    (fun a b => Classical.propDecidable (a = b)))) S' S = {frFact x}

/-- Multiset difference does not depend on the decidable-equality instance. -/
theorem Multiset.sub_inst {α : Type} (i j : DecidableEq α) (s t : Multiset α) :
    @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub α i)) s t =
      @HSub.hSub _ _ _ (@instHSub _ (@Multiset.instSub α j)) s t := by
  cases Subsingleton.elim i j; rfl

/-- `NewFresh`, with the difference computed by any decidable equality on facts. -/
theorem newFresh_iff [DecidableEq Fact] (S S' : FactMultiset) (x : Term) :
    NewFresh S S' x ↔ S' - S = {frFact x} := by
  unfold NewFresh; rw [Multiset.sub_inst]

/-- The set of the actions of a step, written as a list. -/
def actSet (a : List Fact) : Set Fact := set (a : Multiset Fact)

theorem Multiset.coe_out {α : Type} (M : Multiset α) : ((Quot.out M : List α) : Multiset α) = M :=
  Quot.out_eq M

/-- The actions of a run, as a trace. -/
def Trace.ofLists (tr : List (List Fact)) : Trace tr.length :=
  ⟨(tr.map actSet).toArray, by simp⟩

@[simp] theorem Trace.ofLists_toList (tr : List (List Fact)) :
    (Trace.ofLists tr).toList = tr.map actSet := by
  simp [Trace.ofLists, Vector.toList]

@[simp] theorem Trace.ofLists_getElem (tr : List (List Fact)) (k : Nat) (hk : k < tr.length) :
    (Trace.ofLists tr)[k] = actSet tr[k] := by
  simp [Trace.ofLists]

/-- Executions built step by step; the `fresh` steps are those that create a fresh value `x`
(state difference `{Fr(x)}`), and `ns` records these values. The actions of a step are
written as the list `acts`. -/
inductive Run (E : Set Equation) (sig : TermSignature) (R : Set Rule) :
    List Fact → List (List Fact) → List Term → Prop where
  | nil : Run E sig R [] [] []
  | step {S tr ns ρ S'} (acts : List Fact) :
      Run E sig R S tr ns → LStep E sig R S ρ S' → ρ.acts = ↑acts → (∀ x, ¬ NewFresh ↑S ↑S' x) →
      Run E sig R S' (tr ++ [acts]) ns
  | fresh {S tr ns ρ S'} (acts : List Fact) (x : Term) :
      Run E sig R S tr ns → LStep E sig R S ρ S' → ρ.acts = ↑acts → NewFresh ↑S ↑S' x →
      x ∉ ns → Run E sig R S' (tr ++ [acts]) (x :: ns)

/-! ## From `Run` to well-formed executions -/

/-- `ex` extended by one step `ρ`, `S'`. -/
def Execution.snoc {n : Nat} (ex : Execution n)
    (ρ : Rule) (S' : FactMultiset) : Execution (n + 1) :=
  ⟨ex.states.push S', ex.rules.push ρ⟩

theorem Execution.snoc_trace {n : Nat} (ex : Execution n)
    (ρ : Rule) (S' : FactMultiset) : (ex.snoc ρ S').trace.toList = ex.trace.toList ++ [set ρ.acts] := by
  simp [Execution.trace, Execution.snoc, Vector.map_push, Vector.toList_push]

/-- `Execution.wellFormed`, with (E3) written with `NewFresh`. -/
theorem Execution.wellFormed_iff {E : Set Equation} {sig : TermSignature} {n : Nat} {R : Set Rule}
    (ex : Execution n) :
    ex.wellFormed E sig R ↔ ex.states[0] = ∅ ∧
      (∀ i (hi : i < n), Step E sig R ex.states[i] ex.rules[i] ex.states[i + 1]) ∧
      (∀ i j x (hi : i < n) (hj : j < n), i ≠ j →
        NewFresh ex.states[i] ex.states[i + 1] x → ¬ NewFresh ex.states[j] ex.states[j + 1] x) := by
  unfold Execution.wellFormed NewFresh
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, h3⟩

theorem Run.execution {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact}
    {tr : List (List Fact)} {ns : List Term} (h : Run E sig R S tr ns) :
    ∃ n, ∃ ex : Execution n, n = tr.length ∧ ex.wellFormed E sig R ∧
      ex.trace.toList = tr.map actSet ∧ ex.states[n] = ↑S ∧
      ∀ i x (hi : i < n), NewFresh ex.states[i] ex.states[i + 1] x → x ∈ ns := by
  induction h with
  | nil =>
    refine ⟨0, ⟨#v[∅], #v[]⟩, rfl, (Execution.wellFormed_iff _).2 ⟨rfl, ?_, ?_⟩,
      by simp [Execution.trace], rfl, ?_⟩
    · intro i hi; omega
    · intro i j x hi; omega
    · intro i x hi; omega
  | @step S tr ns ρ S' acts _ hst hacts hnf ih =>
    obtain ⟨n, ex, hn, hv, htr, hlast, hfr⟩ := ih
    obtain ⟨h1, h2, h3⟩ := (Execution.wellFormed_iff ex).1 hv
    have hs : ∀ i (hi : i < n + 1), (ex.snoc ρ ↑S').states[i] = ex.states[i] := fun i hi => by
      simp [Execution.snoc, Vector.getElem_push_lt hi]
    have hs' : (ex.snoc ρ ↑S').states[n + 1] = ↑S' := by simp [Execution.snoc]
    have hr : ∀ i (hi : i < n), (ex.snoc ρ ↑S').rules[i] = ex.rules[i] := fun i hi => by
      simp [Execution.snoc, Vector.getElem_push_lt hi]
    have hr' : (ex.snoc ρ ↑S').rules[n] = ρ := by simp [Execution.snoc]
    have fr : ∀ i x (hi : i < n + 1),
        NewFresh (ex.snoc ρ ↑S').states[i] (ex.snoc ρ ↑S').states[i + 1] x →
        ∃ hi' : i < n, NewFresh ex.states[i] ex.states[i + 1] x := by
      intro i x hi hx
      by_cases hin : i < n
      · rw [hs i (by omega), hs (i + 1) (by omega)] at hx; exact ⟨hin, hx⟩
      · have : i = n := by omega
        subst this; rw [hs i (by omega), hs', hlast] at hx; exact absurd hx (hnf x)
    refine ⟨n + 1, ex.snoc ρ ↑S', by simp [hn], (Execution.wellFormed_iff _).2 ⟨?_, ?_, ?_⟩, ?_, hs', ?_⟩
    · rw [hs 0 (by omega)]; exact h1
    · intro i hi
      by_cases hin : i < n
      · rw [hs i (by omega), hs (i + 1) (by omega), hr i hin]; exact h2 i hin
      · have : i = n := by omega
        subst this; rw [hs i (by omega), hs', hr', hlast]; exact hst
    · intro i j x hi hj hij hfi hfj
      obtain ⟨hi', hfi⟩ := fr i x hi hfi
      obtain ⟨hj', hfj⟩ := fr j x hj hfj
      exact h3 i j x hi' hj' hij hfi hfj
    · rw [Execution.snoc_trace, htr, hacts]; simp [actSet]
    · intro i x hi hx
      obtain ⟨hi', hx⟩ := fr i x hi hx
      exact hfr i x hi' hx
  | @fresh S tr ns ρ S' acts y _ hst hacts hfy hns ih =>
    obtain ⟨n, ex, hn, hv, htr, hlast, hfr⟩ := ih
    obtain ⟨h1, h2, h3⟩ := (Execution.wellFormed_iff ex).1 hv
    have hs : ∀ i (hi : i < n + 1), (ex.snoc ρ ↑S').states[i] = ex.states[i] := fun i hi => by
      simp [Execution.snoc, Vector.getElem_push_lt hi]
    have hs' : (ex.snoc ρ ↑S').states[n + 1] = ↑S' := by simp [Execution.snoc]
    have hr : ∀ i (hi : i < n), (ex.snoc ρ ↑S').rules[i] = ex.rules[i] := fun i hi => by
      simp [Execution.snoc, Vector.getElem_push_lt hi]
    have hr' : (ex.snoc ρ ↑S').rules[n] = ρ := by simp [Execution.snoc]
    -- a step of the extended execution: an old step, or the last one (which creates `y`)
    have fr : ∀ i x (hi : i < n + 1),
        NewFresh (ex.snoc ρ ↑S').states[i] (ex.snoc ρ ↑S').states[i + 1] x →
        (∃ hi' : i < n, NewFresh ex.states[i] ex.states[i + 1] x) ∨ (i = n ∧ x = y) := by
      intro i x hi hx
      by_cases hin : i < n
      · rw [hs i (by omega), hs (i + 1) (by omega)] at hx; exact .inl ⟨hin, hx⟩
      · have : i = n := by omega
        subst this; rw [hs i (by omega), hs', hlast] at hx
        refine .inr ⟨rfl, ?_⟩
        have := hx.symm.trans hfy
        simpa [frFact] using this
    refine ⟨n + 1, ex.snoc ρ ↑S', by simp [hn], (Execution.wellFormed_iff _).2 ⟨?_, ?_, ?_⟩, ?_, hs', ?_⟩
    · rw [hs 0 (by omega)]; exact h1
    · intro i hi
      by_cases hin : i < n
      · rw [hs i (by omega), hs (i + 1) (by omega), hr i hin]; exact h2 i hin
      · have : i = n := by omega
        subst this; rw [hs i (by omega), hs', hr', hlast]; exact hst
    · intro i j x hi hj hij hfi hfj
      rcases fr i x hi hfi with ⟨hi', hfi⟩ | ⟨hi', hx⟩ <;>
        rcases fr j x hj hfj with ⟨hj', hfj⟩ | ⟨hj', hx'⟩
      · exact h3 i j x hi' hj' hij hfi hfj
      · subst hx'; exact hns (hfr i _ hi' hfi)
      · subst hx; exact hns (hfr j _ hj' hfj)
      · exact hij (hi'.trans hj'.symm)
    · rw [Execution.snoc_trace, htr, hacts]; simp [actSet]
    · intro i x hi hx
      rcases fr i x hi hx with ⟨hi', hx⟩ | ⟨-, rfl⟩
      · exact List.mem_cons_of_mem _ (hfr i x hi' hx)
      · exact List.mem_cons_self

/-! ## From well-formed executions to `Run` -/

theorem Execution.run {E : Set Equation} {sig : TermSignature} {R : Set Rule} {n : Nat}
    {ex : Execution n} (hv : ex.wellFormed E sig R) :
    ∃ S tr ns, Run E sig R S tr ns ∧ ex.trace.toList = tr.map actSet := by
  obtain ⟨h1, h2, h3⟩ := (Execution.wellFormed_iff ex).1 hv
  have key : ∀ m (hm : m ≤ n), ∃ (S : List Fact) (tr : List (List Fact)) (ns : List Term),
      (↑S : Multiset Fact) = ex.states[m] ∧ Run E sig R S tr ns ∧
      tr.map actSet = ex.trace.toList.take m ∧
      ∀ x ∈ ns, ∃ i, ∃ hi : i < m,
        NewFresh (ex.states[i]'(by omega)) (ex.states[i + 1]'(by omega)) x := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], [], [], h1.symm, Run.nil, by simp, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨S, tr, ns, hS, hrun, htr, hns⟩ := ih (by omega)
      have hst := h2 m (by omega)
      have hl : LStep E sig R S ex.rules[m] (Quot.out ex.states[m + 1]) := by
        unfold LStep; rw [hS, Multiset.coe_out]; exact hst
      have hacts : ex.rules[m].acts = ↑(Quot.out ex.rules[m].acts) := (Multiset.coe_out _).symm
      have htr' : (tr ++ [Quot.out ex.rules[m].acts]).map actSet =
          ex.trace.toList.take (m + 1) := by
        rw [List.map_append, htr, List.take_add_one]
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp [Execution.trace, actSet, Multiset.coe_out]
      have hS' : (↑(Quot.out ex.states[m + 1]) : Multiset Fact) = ex.states[m + 1] := Multiset.coe_out _
      by_cases hf : ∃ x, NewFresh ex.states[m] ex.states[m + 1] x
      · obtain ⟨x, hx⟩ := hf
        refine ⟨_, _, x :: ns, hS', Run.fresh _ x hrun hl hacts (by rw [hS, hS']; exact hx) ?_, htr', ?_⟩
        · intro hx'
          obtain ⟨i, hi, hfi⟩ := hns x hx'
          exact h3 i m x (by omega) (by omega) (by omega) hfi hx
        · intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact ⟨m, by omega, hx⟩
          · obtain ⟨i, hi, hfi⟩ := hns y hy
            exact ⟨i, by omega, hfi⟩
      · refine ⟨_, _, ns, hS', Run.step _ hrun hl hacts
          (fun x hx => hf ⟨x, by rw [hS, hS'] at hx; exact hx⟩), htr', ?_⟩
        intro y hy
        obtain ⟨i, hi, hfi⟩ := hns y hy
        exact ⟨i, by omega, hfi⟩
  obtain ⟨S, tr, ns, -, hrun, htr, -⟩ := key n (Nat.le_refl _)
  exact ⟨S, tr, ns, hrun, by rw [htr]; exact (List.take_of_length_le (le_of_eq Vector.length_toList)).symm⟩

/-- The traces of a theory are exactly the traces of `Run`. -/
theorem Theory.traces_iff_run (T : Theory) {n : Nat} (tr : Trace n) :
    T.Traces tr ↔ ∃ S trl ns, Run T.equations T.sig T.protocol S trl ns ∧
      tr.toList = trl.map actSet := by
  constructor
  · rintro ⟨ex, hv, rfl⟩; exact Execution.run hv
  · rintro ⟨S, trl, ns, h, htr⟩
    obtain ⟨m, ex, -, hv, htr', -⟩ := h.execution
    have : m = n := by
      have := congrArg List.length (htr'.trans htr.symm); simpa using this
    subst this
    exact ⟨ex, hv, Vector.toList_inj.1 (htr'.trans htr.symm)⟩

theorem Theory.traces_of_run {T : Theory} {S : List Fact} {tr : List (List Fact)} {ns : List Term}
    (h : Run T.equations T.sig T.protocol S tr ns) : T.Traces (Trace.ofLists tr) :=
  (Theory.traces_iff_run T _).2 ⟨S, tr, ns, h, by simp⟩

end TamarinLib
