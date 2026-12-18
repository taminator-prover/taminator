/-
TamarinLib: facts, multiset rewriting rules, the adversary, and executions.

Semantics of Tamarin rules as in Basin, Cremers, Dreier, Sasse, "Modeling and Analyzing
Security Protocols with Tamarin: A Comprehensive Guide" (the Tamarin book, draft v0.9.5),
Sect. 3.1.8 (p. 38) and Sect. 3.2 (pp. 39--41); see also Schmidt et al., CSF 2012, Sect. 3.

* Facts are compared modulo E (`Fact.EqE`). A state is a multiset of facts (a Mathlib
  `Multiset Fact`). Facts are linear (consumed when used as premises) or persistent (`!F`,
  never consumed).
* A rule `[L]--[A]->[R]` has multisets of facts. `gri(R)` is the set of ground instances of
  the rules `R` (p. 39): the rules instantiated by ground, sort-respecting substitutions.
  A step fires a ground rule that is E-equal to a ground instance (`Rule.EqE`); instances
  of the `Fresh` rule are fired as they are, not modulo E.
* `steps(R)` (p. 40): a ground instance `[l]--[a]->[r]` of `R ∪ {Fresh}` takes `S` to
  `S' = S \♯ lfacts(l) ∪♯ r` if `lfacts(l) ⊆♯ S` and `set(pfacts(l)) ⊆ set(S)`; the book's
  `\♯`, `∪♯` and `⊆♯` are Mathlib's multiset difference `-`, sum `+` and inclusion `≤`.
* Executions (pp. 40--41) are alternating sequences of states and ground rule instances
  that start from the empty state (E1), take steps (E2), and in which every instance
  `[]--[]->[Fr(n)]` of the `Fresh` rule occurs at most once, modulo E (E3). The trace of
  an execution is `[set(a₁), ..., set(aₖ)]` (p. 41).
* The adversary is given by Tamarin's default network model and message deduction rules
  (p. 38):
    [ Out(x) ] --> [ !K(x) ]
    [ !K(x) ] --[ K(x) ]-> [ In(x) ]
    [ Fr(~x) ] --> [ !K(~x) ]
    [ ] --> [ !K($x) ]
    [ !K(x1), ..., !K(xk) ] --> [ !K(f(x1, ..., xk)) ]     (every public f ∈ Σ of arity k)
  `K(t) @ i` thus means that the adversary sends `t` at position `i`.

Trusted base.
-/
import TamarinLib.Core.Term
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Set.Defs
import Mathlib.Order.Interval.Set.Defs

namespace TamarinLib

/-! ## Facts -/

/-- A fact symbol `F/k`, linear or persistent (`!F`). -/
structure FactSymbol where
  name : String
  persistent : Bool
  arity : Nat
  deriving Repr, Inhabited

/-- A fact `F(t1, ..., tk)`, linear or persistent (`!F`). The arity of a fact symbol is
fixed by the theory (checked by the parser); facts of different arities never match. -/
structure Fact where
  symbol : FactSymbol
  args : List Term
  deriving Repr, Inhabited

/-- `St(f)`: the syntactic subterms of the arguments of `f`. -/
def Fact.subTerms (f : Fact) : Set Term := Term.argSubTerms f.args

/-- A fact is ground if its arguments are. -/
def Fact.isGround (f : Fact) : Prop := ∀ t ∈ f.args, t.isGround

/-- Instantiation of a fact. -/
def Fact.subst (σ : Var → Term) (f : Fact) : Fact :=
  { f with args := f.args.map (Term.subst σ) }

/-- Equality of facts modulo E. -/
def Fact.EqE (E : Set Equation) (sig : TermSignature) (F G : Fact) : Prop :=
  F.symbol = G.symbol ∧ List.Forall₂ (TamarinLib.EqE E sig) F.args G.args

/-- `f ∈_E A`: `f` is E-equal to an element of `A`. -/
def Fact.memE (E : Set Equation) (sig : TermSignature) (f : Fact) (A : Set Fact) : Prop :=
  ∃ g ∈ A, Fact.EqE E sig f g

/-! ## States and ground rule instances -/

/-- A state: a multiset of facts. -/
abbrev FactMultiset := Multiset Fact

/-- A multiset of ground facts. -/
def FactMultiset.isGround (st : FactMultiset) : Prop := ∀ f ∈ st, f.isGround

/-- `M =_E N` for multisets of facts. -/
def FactMultiset.EqE (E : Set Equation) (sig : TermSignature) (M N : FactMultiset) := Multiset.Rel (Fact.EqE E sig) M N

/-! ## Multisets (book, p. 40) -/

/-- `lfacts(l)` and `pfacts(l)`: the multisets of linear and persistent facts of `l`. -/
def lfacts (l : Multiset Fact) : Multiset Fact := l.filter (fun f => !f.symbol.persistent)
def pfacts (l : Multiset Fact) : Multiset Fact := l.filter (fun f => f.symbol.persistent)

/-- `set(M)`: the set of elements of the multiset `M`. -/
def set {α : Type} (M : Multiset α) : Set α := {x | x ∈ M}

/-! ## Rules -/

/-- A multiset rewriting rule `rule name: [prems] --[acts]-> [concs]`: multisets of facts. -/
structure Rule where
  name : String
  prems : FactMultiset
  acts : FactMultiset
  concs : FactMultiset

/-- Instantiation of a rule. -/
def Rule.subst (σ : Var → Term) (r : Rule) : Rule :=
  ⟨r.name, r.prems.map (Fact.subst σ), r.acts.map (Fact.subst σ), r.concs.map (Fact.subst σ)⟩

/-- Rules modulo E: same name, and E-equal premises, actions and conclusions. -/
def Rule.EqE (E : Set Equation) (sig : TermSignature) (r1 r2 : Rule) :=
    r1.name = r2.name
  ∧ r1.prems.EqE E sig r2.prems
  ∧ r1.acts.EqE  E sig r2.acts
  ∧ r1.concs.EqE E sig r2.concs

/-- A rule is ground if its facts are. -/
def Rule.isGround (r : Rule) : Prop := FactMultiset.isGround (r.prems + r.acts + r.concs)

/-- `gri(R)` (book, p. 39): the ground instances of the rules `R`. -/
def gri (sig : TermSignature) (R : Set Rule) : Set Rule :=
  {ρ | ∃ r ∈ R, ∃ σ : Subst, σ.valuation sig ∧ ρ = r.subst σ}

/-- `Fr(t)`. -/
def frFact (t : Term) : Fact := ⟨⟨"Fr", false, 1⟩, [t]⟩
/-- The adversary-knowledge fact `!K(t)`. -/
def kFact (t : Term) : Fact := ⟨⟨"K", true, 1⟩, [t]⟩

/-- The built-in `Fresh` rule `[] --[]-> [Fr(~x)]` (book, p. 38). -/
def freshRule : Rule := ⟨"Fresh", 0, 0, {frFact (.var ⟨"x", .fresh⟩)}⟩

namespace MD
/-- The variable `x.i` of sort `s`. -/
def x (i : Nat) (s : TSort := .msg) : Term := .var ⟨s!"x.{i}", s⟩
def out : Rule := ⟨"MD_Out", {⟨⟨"Out", false, 1⟩, [x 0]⟩}, 0, {kFact (x 0)}⟩
def inn : Rule :=
  ⟨"MD_In", {kFact (x 0)}, {kFact (x 0)}, {⟨⟨"In", false, 1⟩, [x 0]⟩}⟩
def fresh : Rule :=
  ⟨"MD_Fresh", {frFact (x 0 .fresh)}, 0, {kFact (x 0 .fresh)}⟩
def pub : Rule := ⟨"MD_Pub", 0, 0, {kFact (x 0 .pub)}⟩
/-- Arguments `x.0, ..., x.(k-1)` of sort `msg` of a function-application rule. -/
def args (k : Nat) : List Term := (List.range k).map (fun i => x i .msg)
/-- `[ !K(x1), ..., !K(xk) ] --> [ !K(f(x1, ..., xk)) ]`. -/
def fn (f : FunctionSymbol) : Rule :=
  let xs := args f.arity
  ⟨"MD_" ++ f.name, ↑(xs.map kFact), 0, {kFact (.app f xs)}⟩
/-- All message deduction rules for a signature (public symbols only). -/
def MDRules (sig : TermSignature) : Set Rule :=
  {out, inn, fresh, pub} ∪ sig.symbols.image fn
end MD


/-! ## Steps, executions and traces -/

/-- MSR conditions (Meier 2013, pp. 12, 77). MSR1: no rule contains a fresh value. -/
def MSR1 (R : Set Rule) : Prop :=
  ∀ r ∈ R, ∀ f ∈ r.prems + r.acts + r.concs, ∀t ∈ f.subTerms, !t.isFreshName
/-- MSR2: no rule other than `Fresh` has a conclusion `Fr(t)`. -/
def MSR2 (R : Set Rule) : Prop :=
  ∀ r ∈ R, ∀ x, frFact x ∉ r.concs
/-- MSR3: fresh values in the conclusions of a ground instance occur in its premises. -/
def MSR3 (E : Set Equation) (sig : TermSignature) (R : Set Rule) : Prop :=
  ∀ ρ ∈ gri sig R, ∀ (ρ' : Rule), ρ.EqE E sig ρ' →         -- For each rule instance ρ' = (l--[a]-->r) ∈_E ginsts(R),
    (∀t, (∀r', ρ'.concs.EqE E sig r'                       -- if ∀ r', r' =_E r → ...
              → ∃f ∈ r', t ∈ f.subTerms ∧ t.isFreshName)   --  ... t ∈ St(r') ∩ FN (i.e., t ∈ ⋂_{r' =_E r} St(r') ∩ FN)
          → ∃f ∈ ρ'.prems, t ∈ f.subTerms ∧ t.isFreshName) -- then t ∈ St(l) ∩ FN

/-- The rules `R` satisfy MSR1--MSR3. -/
def Rule.MSR (E : Set Equation) (sig : TermSignature) (R : Set Rule) : Prop :=
  MSR1 R ∧ MSR2 R ∧ MSR3 E sig R

open Classical in
/-- `(S, [l]--[a]->[r], S') ∈ steps(R)` (book, p. 40), for `ρ` E-equal to a
    ground instance. Multiset difference needs equality of facts, decided
    classically. There are two additions from the formalization on p.77 of Simon
    Meier's thesis, which (i) is that we require ρ to be ground and (ii) that if
    ρ is an instance of the Fresh rule, it must be strictly equal to it, not
    modulo E. We explain these decisions in the paper. -/
def Step (E : Set Equation) (sig : TermSignature) (R : Set Rule) (S : FactMultiset) (ρ : Rule) (S' : FactMultiset) : Prop :=
    ∃ r, r ∈ gri sig (R ∪ {freshRule})
  ∧ ρ.isGround ∧ ρ.EqE E sig r        -- ρ ∈_E gri(R ∪ {Fresh})
  ∧ (r ∈ gri sig {freshRule} → ρ = r) -- instances of {Fresh} not modulo E
  ∧ S' = S - lfacts ρ.prems + ρ.concs -- S' = S \♯ lfacts(l) ∪♯ r
  ∧ lfacts ρ.prems ≤ S                -- lfacts(l) ⊆♯ S
  ∧ set (pfacts ρ.prems) ⊆ set S      -- set(pfacts(l)) ⊆ set(S)

/-- Traces: sequences of sets of ground facts. -/
abbrev Trace (n : Nat) := Vector (Set Fact) n

/-- `idx(tr) = {1, ..., |tr|}` (book, p. 56), as a set of timepoints. -/
def Trace.idx {n : Nat} (_ : Trace n) : Set Nat := Set.Icc 1 n

/-- `tr_q`, the `q`-th element of `tr = [tr₁, ..., trₙ]` (empty outside `idx(tr)`); in Lean
`tr_q` is `tr[q - 1]`. -/
def Trace.at {n : Nat} (tr : Trace n) (q : Rat) : Set Fact :=
  {f | ∃ k : Nat, ∃ _ : k < n, q = k + 1 ∧ f ∈ tr[k]}

/-- An execution `[S₀, ρ₁, S₁, ..., ρₙ, Sₙ]` (book, p. 40): states and rule instances. -/
structure Execution (n : Nat) where
  states : Vector FactMultiset (n + 1)
  rules : Vector Rule n

open Classical in
/-- `ex ∈ execs(R)` (book, pp. 40--41). -/
def Execution.wellFormed {n} (E : Set Equation) (sig : TermSignature) (R : Set Rule) (ex : Execution n) : Prop :=
    ex.states[0] = ∅
  ∧ (∀ i, (hi : i < n) →
      Step E sig R (ex.states[i]'(Nat.lt_succ_of_lt hi)) (ex.rules[i]'hi)
        (ex.states[i + 1]'(Nat.succ_lt_succ hi)))
  ∧ (∀ i j x, (hi : i < n) → (hj : j < n) → i ≠ j
      → ex.states[i + 1]'(Nat.succ_lt_succ hi) - ex.states[i]'(Nat.lt_succ_of_lt hi) = {frFact x}
      → ex.states[j + 1]'(Nat.succ_lt_succ hj) - ex.states[j]'(Nat.lt_succ_of_lt hj) ≠ {frFact x})

/-- The trace `[set(a₁), ..., set(aₖ)]` of an execution (book, p. 41). -/
def Execution.trace {n} (ex : Execution n) : Trace n :=
  ex.rules.map (fun r => set r.acts)

end TamarinLib
