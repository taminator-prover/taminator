/-
TamarinLib: security protocol theories.

A theory has a signature, equations, protocol rules, restrictions and lemmas. A lemma
`all-traces φ` holds if φ holds on every trace of the theory that satisfies all restrictions;
`exists-trace φ` holds if φ holds on some such trace.

The adversary is part of the rules (see `Rules.lean`); `K(t) @ #i` is an ordinary action
atom: the adversary sends `t` at position i.

Trusted base.
-/
import TamarinLib.Core.Formula

namespace TamarinLib

/-- A lemma: `lemma name: exists-trace "φ"` or `lemma name: all-traces "φ"`. -/
inductive Property where
  | existsTrace : String → Formula → Property
  | forallTrace : String → Formula → Property

/-- A security protocol theory (`theory ... begin ... end`), with the builtins expanded: all
function symbols and all equations. -/
structure Theory where
  name : String
  /-- the function symbols: pairing, the builtins' and the user's (`functions: ...`) -/
  sig : TermSignature
  /-- the equations: pairing's, the builtins' and the user's (`equations: ...`) -/
  equations : Set Equation
  /-- protocol rules -/
  rules : Set Rule
  /-- restrictions -/
  restrictions : Set Formula
  /-- lemmata -/
  lemmata : Set Property

/-- All rules: the protocol rules and the message deduction rules of the adversary. -/
def Theory.protocol (T : Theory) : Set Rule := T.rules ∪ MD.MDRules T.sig

/-- The rules of the theory (protocol and adversary rules) satisfy the MSR conditions
MSR1--MSR3 (`Rule.MSR`). -/
def Theory.MSR (T : Theory) : Prop :=
  Rule.MSR T.equations T.sig T.protocol

/-- `traces(R)` (book, p. 41) for the protocol and adversary rules of the theory: `tr` is the
trace of an execution with `n` steps. -/
def Theory.Traces (T : Theory) {n : Nat} (tr : Trace n) : Prop :=
  ∃ ex : Execution n, ex.wellFormed T.equations T.sig T.protocol ∧ ex.trace = tr

/-- The trace satisfies all restrictions of the theory. -/
def Theory.Admissible (T : Theory) {n : Nat} (tr : Trace n) : Prop :=
  ∀ ρ ∈ T.restrictions, ρ.holds T.equations T.sig tr

/-- `lemma name: all-traces "φ"`: φ holds on every admissible trace of the theory. -/
def Theory.AllTraces (T : Theory) (φ : Formula) : Prop :=
  ∀ n (tr : Trace n), T.Traces tr → T.Admissible tr → φ.holds T.equations T.sig tr

/-- `lemma name: exists-trace "φ"`: φ holds on some admissible trace of the theory. -/
def Theory.ExistsTrace (T : Theory) (φ : Formula) : Prop :=
  ∃ n, ∃ tr : Trace n, T.Traces tr ∧ T.Admissible tr ∧ φ.holds T.equations T.sig tr

/-- A lemma of the theory holds. -/
def Theory.Holds (T : Theory) : Property → Prop
  | .forallTrace _ φ => T.AllTraces φ
  | .existsTrace _ φ => T.ExistsTrace φ

/-- All lemmas of the theory hold. -/
def Theory.Proven (T : Theory) : Prop := ∀ l ∈ T.lemmata, T.Holds l

end TamarinLib
