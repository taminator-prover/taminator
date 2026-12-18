/-
Helper lemmas for proofs about theories (proved, not trusted).

* constructing executions: `Subst.ofList`, `Valuation.ofList`, `Run.step_exact`,
  `Run.step_modE`, `Run.freshValue`, `Theory.traces_of_run` (see `Helpers/Executions.lean`
  for `Run` and its equivalence with the executions of the core);
* reasoning about executions: `LStep.mem_prem`, `LStep.mem_succ`, `Formula.sat_act`, ...;
* facts modulo E: `Fact.EqE.refl/symm/trans`.
-/
import TamarinLib.Helpers.Executions

namespace TamarinLib

/-- The timepoint `q ∈ ℚ`. -/
def tp (q : Rat) : Term := .const (.time q)

theorem Forall2.length_eq {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.length = l₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [Forall2.length_eq h]

theorem Forall2.append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {m₁ m₂ : List β}, List.Forall₂ R l₁ m₁ → List.Forall₂ R l₂ m₂ →
      List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (Forall2.append h2 h)

theorem Fact.EqE.of_eq {E : Set Equation} {sig : TermSignature} {f g : Fact} (h : f = g) :
    Fact.EqE E sig f g :=
  h ▸ Fact.EqE.refl E sig f

@[simp] theorem Fact.subst_symbol (σ : Subst) (f : Fact) : (f.subst σ).symbol = f.symbol := rfl
@[simp] theorem Fact.subst_args (σ : Subst) (f : Fact) :
    (f.subst σ).args = f.args.map (Term.subst σ) := rfl

/-! ## Steps on lists

A step `LStep E sig R S ρ S'` fires a rule `ρ` that is E-equal to a ground instance `r` of a
rule of `R` (or of `Fresh`); its premises are matched syntactically against the state. -/

mutual
theorem Term.ground_subst {σ : Subst} (hσ : σ.ground) : ∀ t : Term, (t.subst σ).isGround = true
  | .const _ => rfl
  | .var v => hσ v
  | .app _ ts => by simp only [Term.subst, Term.isGround]; exact Term.groundList_subst hσ ts
theorem Term.groundList_subst {σ : Subst} (hσ : σ.ground) :
    ∀ ts : List Term, Term.isGroundList (Term.substList σ ts) = true
  | [] => rfl
  | t :: ts => by
    simp only [Term.substList, Term.isGroundList, Term.ground_subst hσ t, Term.groundList_subst hσ ts,
      Bool.and_self]
end

/-- An instance of a rule under a ground substitution is ground. -/
theorem Rule.ground_subst {σ : Subst} (hσ : σ.ground) (r : Rule) : (r.subst σ).isGround := by
  unfold Rule.isGround FactMultiset.isGround
  intro f hf t ht
  simp only [Rule.subst, Multiset.mem_add, Multiset.mem_map] at hf
  rcases hf with (⟨g, -, rfl⟩ | ⟨g, -, rfl⟩) | ⟨g, -, rfl⟩ <;>
  · simp only [Fact.subst, List.mem_map] at ht
    obtain ⟨u, -, rfl⟩ := ht
    exact Term.ground_subst hσ u

instance (r : Rule) : Decidable r.isGround := by
  unfold Rule.isGround FactMultiset.isGround Fact.isGround; infer_instance

/-- Discharges `ρ.isGround` for a concrete rule instance. -/
macro "rule_ground" : tactic =>
  `(tactic| first | decide | (simp [Rule.isGround, FactMultiset.isGround, Fact.isGround, frFact, kFact]; done))

/-- Build a step from a decomposition `S = lfacts(ρ) + rest` of the state, `S' = rest + r`. -/
theorem LStep.intro {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {ρ : Rule}
    {S' : List Fact} (r : Rule) (rest : List Fact) (hg : r ∈ gri sig (R ∪ {freshRule}))
    (hEq : ρ.EqE E sig r) (hFr : r ∈ gri sig {freshRule} → ρ = r)
    (hS : (S : Multiset Fact) = lfacts ρ.prems + ↑rest)
    (hpers : ∀ p ∈ ρ.prems, p.symbol.persistent = true → p ∈ S)
    (hS' : (S' : Multiset Fact) = ↑rest + ρ.concs) (hρ : ρ.isGround := by rule_ground) :
    LStep E sig R S ρ S' := by
  refine ⟨r, hg, hρ, hEq, hFr, ?_, ?_, ?_⟩
  · rw [Multiset.sub_inst (fun a b => Classical.propDecidable (a = b)) inferInstance, hS, hS', Multiset.add_comm (lfacts ρ.prems), Multiset.add_sub_cancel_right]
  · rw [hS]; exact Multiset.le_add_right _ _
  · intro p hp
    simp only [set, pfacts, Multiset.mem_filter] at hp
    exact Multiset.mem_coe.2 (hpers p hp.1 hp.2)

/-- Every fact of the successor state is a fact of `S` or a conclusion. -/
theorem LStep.mem_succ {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {ρ : Rule}
    {S' : List Fact} (h : LStep E sig R S ρ S') {f : Fact} (hf : f ∈ S') : f ∈ S ∨ f ∈ ρ.concs := by
  obtain ⟨-, -, -, -, -, h2, -, -⟩ := h
  rw [Multiset.sub_inst (fun a b => Classical.propDecidable (a = b)) inferInstance] at h2
  have : f ∈ (S' : Multiset Fact) := Multiset.mem_coe.2 hf
  rw [h2, Multiset.mem_add] at this
  rcases this with h | h
  · exact .inl (Multiset.mem_coe.1 (Multiset.mem_of_le (Multiset.sub_le_self _ _) h))
  · exact .inr h

/-- Every premise of a step is a fact of the state. -/
theorem LStep.mem_prem {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {ρ : Rule}
    {S' : List Fact} (h : LStep E sig R S ρ S') {p : Fact} (hp : p ∈ ρ.prems) : p ∈ S := by
  obtain ⟨-, -, -, -, -, -, h3, h4⟩ := h
  apply Multiset.mem_coe.1
  cases hpp : p.symbol.persistent
  · exact Multiset.mem_of_le h3 (Multiset.mem_filter.2 ⟨hp, by simp [hpp]⟩)
  · exact h4 (Multiset.mem_filter.2 ⟨hp, hpp⟩)

/-- A step whose conclusions contain no `Fr` fact creates no fresh value. -/
theorem LStep.not_newFresh {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {ρ : Rule}
    {S' : List Fact} (h : LStep E sig R S ρ S') (hc : ∀ c ∈ ρ.concs, c.symbol.name ≠ "Fr") :
    ∀ x, ¬ NewFresh ↑S ↑S' x := by
  classical
  intro x hx
  obtain ⟨-, -, -, -, -, h2, -, -⟩ := h
  rw [newFresh_iff] at hx
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at h2
  have hmem : frFact x ∈ (S' : Multiset Fact) - ↑S := by rw [hx]; exact Multiset.mem_singleton_self _
  have hnc : Multiset.count (frFact x) ρ.concs = 0 :=
    Multiset.count_eq_zero.2 (fun hm => hc _ hm rfl)
  rw [Multiset.mem_sub, h2, Multiset.count_add, Multiset.count_sub, hnc] at hmem
  omega

/-! ## Building substitutions and valuations -/

/-- A value of each sort (used for unmentioned variables). -/
def TSort.default : TSort → Term
  | .fresh => .const (.fresh "")
  | .pub => .const (.pub "")
  | .msg => .const (.pub "")
  | .temp => .const (.time 0)

theorem TSort.default_ground (s : TSort) : s.default.isGround = true := by cases s <;> rfl
theorem TSort.default_wellSorted (sig : TermSignature) (s : TSort) : s.default.wellSorted sig := by
  cases s <;> simp [TSort.default]
theorem TSort.default_sort (s : TSort) : s.default.sort ≼ s := by cases s <;> rfl

/-- The substitution mapping the listed variables to the listed terms, and every
other variable to a default value of its sort. -/
def Subst.ofList (l : List (Var × Term)) : Subst :=
  fun v => (l.lookup v).getD v.sort.default

@[simp] theorem Subst.ofList_nil (v : Var) : Subst.ofList [] v = v.sort.default := rfl
@[simp] theorem Subst.ofList_cons (k : Var) (t : Term) (l : List (Var × Term)) (v : Var) :
    Subst.ofList ((k, t) :: l) v = if v = k then t else Subst.ofList l v := by
  by_cases h : v = k
  · subst h; simp [Subst.ofList, List.lookup]
  · have : (v == k) = false := by simpa using h
    simp [Subst.ofList, List.lookup, this, h]

/-- A property of all values of `Subst.ofList l`, from the listed pairs and the defaults. -/
theorem Subst.ofList_forall (P : Var → Term → Prop) (l : List (Var × Term))
    (hd : ∀ v, P v v.sort.default) (h : ∀ p ∈ l, P p.1 p.2) (v : Var) : P v (Subst.ofList l v) := by
  unfold Subst.ofList
  induction l with
  | nil => exact hd v
  | cons p l ih =>
    obtain ⟨k, b⟩ := p
    by_cases hv : v = k
    · subst hv; simpa [List.lookup] using h _ List.mem_cons_self
    · have : (v == k) = false := by simpa using hv
      simp only [List.lookup, this]
      exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- `Subst.ofList l` is well-sorted when each listed term is well-sorted and has (a subsort
of) the sort of its variable (e.g. to instantiate an equation with `EqE.subst`). -/
theorem Subst.wellSorted_ofList {sig : TermSignature} (l : List (Var × Term))
    (h : ∀ p ∈ l, p.2.wellSorted sig ∧ p.2.sort ≼ p.1.sort) : (Subst.ofList l).wellSorted sig :=
  Subst.ofList_forall (fun v t => t.wellSorted sig ∧ t.sort ≼ v.sort) l
    (fun _ => ⟨TSort.default_wellSorted sig _, TSort.default_sort _⟩) h

theorem Subst.ground_ofList (l : List (Var × Term)) (h : ∀ p ∈ l, p.2.isGround = true) :
    (Subst.ofList l).ground :=
  Subst.ofList_forall (fun _ t => t.isGround = true) l (fun _ => TSort.default_ground _) h

theorem Subst.valuation_ofList {sig : TermSignature} (l : List (Var × Term))
    (h : ∀ p ∈ l, p.2.isGround = true ∧ p.2.wellSorted sig ∧ p.2.sort ≼ p.1.sort) :
    (Subst.ofList l).valuation sig :=
  ⟨Subst.ground_ofList l (fun p hp => (h p hp).1), Subst.wellSorted_ofList l (fun p hp => (h p hp).2)⟩

/-- The valuation mapping the listed variables to the listed values (and every other
variable to a default value of its sort). -/
def Valuation.ofList {sig : TermSignature} (l : List (Var × Term))
    (h : ∀ p ∈ l, p.2.isGround = true ∧ p.2.wellSorted sig ∧ p.2.sort ≼ p.1.sort) : Valuation sig :=
  ⟨Subst.ofList l, Subst.valuation_ofList l h⟩

@[simp] theorem Valuation.upd_val {sig : TermSignature} (θ : Valuation sig) (v : Var)
    (u : Dom sig v.sort) : (θ.upd v u).1 = fun w => if w = v then u.1 else θ.1 w := rfl

/-! ## Building executions -/

@[simp] theorem Rule.subst_name (σ : Subst) (r : Rule) : (r.subst σ).name = r.name := rfl
@[simp] theorem Rule.subst_prems (σ : Subst) (r : Rule) :
    (r.subst σ).prems = r.prems.map (Fact.subst σ) := rfl
@[simp] theorem Rule.subst_acts (σ : Subst) (r : Rule) :
    (r.subst σ).acts = r.acts.map (Fact.subst σ) := rfl
@[simp] theorem Rule.subst_concs (σ : Subst) (r : Rule) :
    (r.subst σ).concs = r.concs.map (Fact.subst σ) := rfl

theorem gri_of_mem {sig : TermSignature} {R : Set Rule} {r : Rule} (σ : Subst) (hr : r ∈ R)
    (hσ : σ.valuation sig) : r.subst σ ∈ gri sig (R ∪ {freshRule}) :=
  ⟨r, Set.mem_union_left _ hr, σ, hσ, rfl⟩

/-- A rule instance that is E-equal to an instance of `Fresh` concludes an `Fr` fact. -/
theorem Rule.EqE.fr_of_fresh {E : Set Equation} {sig : TermSignature} {ρ r : Rule}
    (hEq : ρ.EqE E sig r) (hr : r ∈ gri sig {freshRule}) : ∃ c ∈ ρ.concs, c.symbol.name = "Fr" := by
  obtain ⟨r0, h0, σ, -, rfl⟩ := hr
  rw [Set.mem_singleton_iff] at h0
  subst h0
  have h := hEq.2.2.2
  simp only [freshRule, Rule.subst, Multiset.map_singleton] at h
  obtain ⟨c, hc, hce⟩ := h.singleton
  exact ⟨c, hc, by rw [hce.1]; rfl⟩

/-- Discharges `∀ c ∈ concs, c.symbol.name ≠ "Fr"` for a concrete rule. -/
macro "not_fresh" : tactic => `(tactic| first | decide | simp | simp [Multiset.mem_coe])

/-- One step of a rule instance `ρ` that is E-equal to the instance `r σ` of a rule `r ∈ R`
(use `Rule.EqE.refl` when `ρ = r.subst σ`, or `FactMultiset.EqE.of_forall2` for the components); the
premises of `ρ` are matched syntactically against the state `S = lfacts(ρ) + rest`. -/
theorem Run.step_modE {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact}
    {tr : List (List Fact)} {ns : List Term} (r : Rule) (σ : Subst) (ρ : Rule) (rest : List Fact)
    {S' : List Fact} {acts : List Fact}
    (h : Run E sig R S tr ns) (hr : r ∈ R) (hσ : σ.valuation sig) (hEq : ρ.EqE E sig (r.subst σ))
    (hS : (S : Multiset Fact) = lfacts ρ.prems + ↑rest)
    (hpers : ∀ p ∈ ρ.prems, p.symbol.persistent = true → p ∈ S)
    (hacts : ρ.acts = ↑acts)
    (hS' : ↑rest + ρ.concs = (S' : Multiset Fact))
    (hc : ∀ c ∈ ρ.concs, c.symbol.name ≠ "Fr" := by not_fresh) (hρ : ρ.isGround := by rule_ground) :
    Run E sig R S' (tr ++ [acts]) ns := by
  have hst : LStep E sig R S ρ S' := LStep.intro _ rest (gri_of_mem σ hr hσ) hEq
    (fun hf => (hEq.fr_of_fresh hf).elim fun c ⟨hc', hn⟩ => (hc c hc' hn).elim) hS hpers hS'.symm hρ
  exact Run.step acts h hst hacts (hst.not_newFresh hc)

/-- One step whose premises match the state syntactically (no reasoning modulo E), for a
rule instance `r σ` that creates no fresh value: the state is `S = lfacts(r)σ + rest`. -/
theorem Run.step_exact {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact}
    {tr : List (List Fact)} {ns : List Term} (r : Rule) (σ : Subst) (rest : List Fact) {S' : List Fact}
    {acts : List Fact}
    (h : Run E sig R S tr ns) (hr : r ∈ R) (hσ : σ.valuation sig)
    (hS : (S : Multiset Fact) = (lfacts r.prems).map (Fact.subst σ) + ↑rest)
    (hpers : ∀ p ∈ r.prems, p.symbol.persistent = true → p.subst σ ∈ S)
    (hacts : r.acts.map (Fact.subst σ) = ↑acts)
    (hS' : ↑rest + r.concs.map (Fact.subst σ) = (S' : Multiset Fact))
    (hc : ∀ c ∈ r.concs, c.symbol.name ≠ "Fr" := by not_fresh) :
    Run E sig R S' (tr ++ [acts]) ns := by
  refine Run.step_modE r σ (r.subst σ) rest h hr hσ (Rule.EqE.refl E sig _) ?_ ?_ hacts hS' ?_
    (Rule.ground_subst hσ.1 r)
  · rw [Rule.subst_prems, lfacts_map_subst]; exact hS
  · intro p hp hpp
    simp only [Rule.subst_prems, Multiset.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact hpers q hq hpp
  · intro c hc'
    simp only [Rule.subst_concs, Multiset.mem_map] at hc'
    obtain ⟨q, hq, rfl⟩ := hc'
    exact hc q hq

/-- The substitution `~x ↦ n` used to instantiate the `Fresh` rule. -/
def freshSubst (n : String) : Subst :=
  fun v => if v = ⟨"x", .fresh⟩ then .const (.fresh n) else v.sort.default

theorem freshSubst_valuation {sig : TermSignature} (n : String) : (freshSubst n).valuation sig := by
  refine ⟨fun v => ?_, fun v => ?_⟩ <;> unfold freshSubst <;> split
  · rfl
  · exact TSort.default_ground _
  · subst_vars; exact ⟨by simp, rfl⟩
  · exact ⟨TSort.default_wellSorted sig _, TSort.default_sort _⟩

/-- A `Fresh` step: creates `Fr(~n)` for a fresh value not created before. -/
theorem Run.freshValue {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact}
    {tr : List (List Fact)} {ns : List Term} (n : String) (h : Run E sig R S tr ns)
    (hn : Term.const (.fresh n) ∉ ns) :
    Run E sig R (S ++ [frFact (.const (.fresh n))]) (tr ++ [[]]) (.const (.fresh n) :: ns) := by
  classical
  have hri : freshRule.subst (freshSubst n) = ⟨"Fresh", 0, 0, {frFact (.const (.fresh n))}⟩ := by
    simp [freshRule, Rule.subst, Fact.subst, frFact, freshSubst]
  have hS' : ((S ++ [frFact (.const (.fresh n))] : List Fact) : Multiset Fact) =
      ↑S + {frFact (.const (.fresh n))} := by rw [← Multiset.coe_add, Multiset.coe_singleton]
  refine Run.fresh [] (.const (.fresh n)) h
    (LStep.intro (freshRule.subst (freshSubst n)) S
      ⟨freshRule, Set.mem_union_right _ rfl, _, freshSubst_valuation n, rfl⟩
      (by rw [hri]; exact Rule.EqE.refl E sig _) (fun _ => hri.symm) (by simp [lfacts]) (by simp)
      (by rw [hS']))
    rfl ?_ hn
  rw [newFresh_iff, hS', Multiset.add_comm, Multiset.add_sub_cancel_right]

theorem Theory.mem_allRules_of_mem {T : Theory} {r : Rule} (h : r ∈ T.rules) : r ∈ T.protocol :=
  Set.mem_union_left _ h

theorem Theory.md_mem_allRules {T : Theory} {r : Rule} (h : r ∈ MD.MDRules T.sig) : r ∈ T.protocol :=
  Set.mem_union_right _ h

theorem MD.out_mem (sig : TermSignature) : MD.out ∈ MD.MDRules sig := Set.mem_union_left _ (by simp)
theorem MD.inn_mem (sig : TermSignature) : MD.inn ∈ MD.MDRules sig := Set.mem_union_left _ (by simp)
theorem MD.fresh_mem (sig : TermSignature) : MD.fresh ∈ MD.MDRules sig := Set.mem_union_left _ (by simp)
theorem MD.pub_mem (sig : TermSignature) : MD.pub ∈ MD.MDRules sig := Set.mem_union_left _ (by simp)
theorem MD.fn_mem {sig : TermSignature} {f : FunctionSymbol} (hf : f ∈ sig.symbols) :
    MD.fn f ∈ MD.MDRules sig := Set.mem_union_right _ ⟨f, hf, rfl⟩

/-! ## Reasoning about executions -/

/-- The rules that can fire: protocol rules or message deduction rules. -/
theorem Theory.mem_allRules {T : Theory} {r : Rule} :
    r ∈ T.protocol ↔ r ∈ T.rules ∨ r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨
      ∃ f ∈ T.sig.symbols, MD.fn f = r := by
  simp only [Theory.protocol, MD.MDRules, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_image, or_assoc]

/-- Every list of actions of the trace comes from some step. -/
theorem acts_mem_of_getElem? {tr : List (List Fact)} {n : Nat} {acts : List Fact}
    (h : tr[n]? = some acts) : acts ∈ tr := List.mem_of_getElem? h

/-- Timepoints are equal iff their rationals are (e.g. `tp 10 = tp (9 + 1)` by `simp; grind`). -/
@[simp] theorem tp_inj {p q : Rat} : tp p = tp q ↔ p = q := by
  simp [tp]

/-- A valuation maps a temporal variable to a timepoint. -/
theorem Valuation.temp_tp {sig : TermSignature} (θ : Valuation sig) (i : String) :
    ∃ q, θ.1 ⟨i, .temp⟩ = tp q := by
  have hg := θ.2.1 ⟨i, .temp⟩
  have hs := (θ.2.2 ⟨i, .temp⟩).2
  cases h : θ.1 ⟨i, .temp⟩ with
  | const c => cases c <;> simp_all [Term.sort, Const.sort, TSort.subsort, tp]
  | var v => simp_all
  | app f ts => simp_all [Term.sort, TSort.subsort]

theorem Term.time_eq {t : Term} (h₁ h₂) {q : Rat} (h : t = tp q) : t.time h₁ h₂ = q := by
  subst h; rfl

theorem Valuation.time_of_eq {sig : TermSignature} {θ : Valuation sig} {i : String} {q : Rat}
    (h : θ.1 ⟨i, .temp⟩ = tp q) : θ.time i = q :=
  Term.time_eq _ _ h

/-- A valuation maps a temporal variable to the timepoint `θ(i)`. -/
theorem Valuation.temp_eq {sig : TermSignature} (θ : Valuation sig) (i : String) :
    θ.1 ⟨i, .temp⟩ = tp (θ.time i) := by
  obtain ⟨q, h⟩ := θ.temp_tp i
  rw [Valuation.time_of_eq h, h]

/-- Unfolding an action atom on a trace given by lists of actions. -/
theorem Formula.sat_act (E : Set Equation) (sig : TermSignature) (tr : List (List Fact)) (f : Fact)
    (i : String) (θ : Valuation sig) :
    (Formula.act f i).sat E sig (Trace.ofLists tr) θ ↔
      ∃ n : Nat, θ.1 ⟨i, .temp⟩ = tp (n + 1) ∧
        ∃ acts, tr[n]? = some acts ∧ ∃ g ∈ acts, Fact.EqE E sig (f.subst θ.1) g := by
  unfold Formula.sat Fact.memE Trace.at
  constructor
  · rintro ⟨-, g, ⟨k, hk, hq, hg⟩, he⟩
    rw [Trace.ofLists_getElem] at hg
    refine ⟨k, ?_, tr[k], List.getElem?_eq_getElem hk, g, Multiset.mem_coe.1 hg, he⟩
    rw [Valuation.temp_eq, hq]
  · rintro ⟨k, hθ, acts, h, g, hg, he⟩
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
    have ht := Valuation.time_of_eq hθ
    refine ⟨⟨k + 1, ⟨by omega, hk⟩, by rw [ht]; push_cast; rfl⟩,
      g, ⟨k, hk, ht, by rw [Trace.ofLists_getElem]; exact Multiset.mem_coe.2 hg⟩, he⟩

end TamarinLib
