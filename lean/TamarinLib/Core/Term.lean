/-
TamarinLib: terms, substitutions and equality modulo an equational theory.

This follows the Tamarin message model (Tamarin book, Sect. 3.1; Schmidt, Meier, Cremers,
Basin, CSF 2012; Meier's PhD thesis, ETH 2013): messages are order-sorted terms over a signature Σ and
sorted variables, considered modulo an equational theory E. The sorts are `fresh` and
`pub`, each below `msg`, and `temp` for timepoints. Each sort `s` has a domain `D_s`
(Sect. 3.1.2, p. 56): fresh values, public constants `'c'`, all messages (ground terms), and
ℚ. Fresh values are created by the `Fresh` rule only;
they do not occur in theories. A ground substitution maps each variable `x : s` (`~x`
fresh, `$x` pub, `x` msg, `#i` temp) into `D_s`.

Trusted base: definitions only (lemmas are in `TamarinLib.Helpers.TermLemmas`).
-/
import Batteries.Data.List.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Defs

namespace TamarinLib

/-- A function symbol `f/k` of Σ: name and arity. -/
structure FunctionSymbol where
  name : String
  arity : Nat
  deriving Repr

/-- A signature Σ: its function symbols. -/
structure TermSignature where
  symbols : Set FunctionSymbol

/-- Sorts (`~x : fresh`, `$x : pub`, `x : msg`). Temporal
variables only occur in formulas and are handled there. -/
inductive TSort where
  | fresh | pub | msg | temp
  deriving DecidableEq, Repr, Inhabited

/-- The subsort order: `fresh` and `pub` are below `msg`, and every sort is below
itself. Written `s ≼ s'`. -/
def TSort.subsort : TSort → TSort → Bool
  | fresh, msg
  | pub, msg => true
  | x, y => x = y

@[inherit_doc] infix:50 " ≼ " => TSort.subsort

/-- A logical variable: name, sort. -/
structure Var where
  name : String
  sort : TSort
  deriving DecidableEq, Repr, Inhabited

/-- Constants: fresh values and public constants (two countably infinite sets, book,
Sect. 3.1.2), and timepoints `q ∈ ℚ` (book, p. 56). -/
inductive Const where
  | fresh : String → Const
  | pub : String → Const
  | time : Rat → Const
  deriving DecidableEq, Repr, Inhabited

/-- The sort of a constant. -/
def Const.sort : Const → TSort
  | .fresh _ => .fresh
  | .pub _ => .pub
  | .time _ => .temp

/-- Terms: constants, variables, and applications of function symbols
(name and arity). AC symbols (`mult`, `xor`, `union`) are binary
applications; associativity and commutativity are equations of E. -/
inductive Term where
  | const (c : Const)
  | var (v : Var)
  | app (f : FunctionSymbol) (args : List Term)
  deriving Repr, Inhabited

/-! ## Ground terms and sorts -/

/-- `t` is a fresh value (a name of `FN`). -/
def Term.isFreshName : Term → Bool
  | .const c => c.sort = .fresh
  | _ => false

mutual
/-- `St(t)`: the syntactic subterms of `t`. -/
def Term.subTerms : Term → Set Term
  | .const c => { .const c }
  | .var v => { .var v }
  | .app f ts => { app f ts } ∪ Term.argSubTerms ts
def Term.argSubTerms : List Term → Set Term
  | [] => ∅
  | t :: ts => t.subTerms ∪ argSubTerms ts
end

/-- The sort of a term: that of a constant or variable, `msg` for applications. -/
def Term.sort : Term → TSort
  | .const c => c.sort
  | .var v => v.sort
  | .app _ _ => .msg

mutual
/-- A term is ground if it contains no variables. -/
def Term.isGround : Term → Bool
  | .const _ => true
  | .var _ => false
  | .app _ ts => Term.isGroundList ts
def Term.isGroundList : List Term → Bool
  | [] => true
  | t :: ts => t.isGround && Term.isGroundList ts
end

/-- `t` uses only symbols of Σ, with their arities, applied to arguments of sort `msg`. -/
def Term.wellSorted : Term → TermSignature → Prop
  | .const _, _
  | .var _, _ => True
  | .app f args, sig => f ∈ sig.symbols ∧ f.arity = args.length ∧ ∀ a ∈ args, a.sort ≼ TSort.msg ∧ a.wellSorted sig

/-- The domain `D_s` of a sort (book, Sect. 3.1.2 and p. 56): fresh values, public constants,
ground messages, and ℚ. -/
def TSort.dom : TSort → Set Term
   | .fresh => {t | ∃ n, t = .const (.fresh n)}
   | .pub => {t | ∃ n, t = .const (.pub n)}
   | .msg => {t | t.sort ≼ TSort.msg ∧ t.isGround}
   | .temp => {t | ∃ q, t = .const (.time q)}

/-- The timepoint `q` of a ground term `tp q` of sort `temp` (other terms have other sorts or
are not ground). -/
def Term.time : (t : Term) → t.isGround → t.sort ≼ .temp → Rat
  | .const (.time q), _, _ => q
  | .const (.fresh _), _, h | .const (.pub _), _, h | .app _ _, _, h => nomatch h
  | .var _, h, _ => nomatch h

/-! ## Substitution -/

abbrev Subst := Var → Term

mutual
/-- Apply a substitution (a total map from variables to terms). -/
def Term.subst (σ : Subst) : Term → Term
  | .const c => .const c
  | .var v => σ v
  | .app f ts => .app f (Term.substList σ ts)
def Term.substList (σ : Subst) : List Term → List Term
  | [] => []
  | t :: ts => t.subst σ :: Term.substList σ ts
end

/-- A ground substitution: every `σ(x)` is ground. -/
def Subst.ground (σ : Subst) : Prop := ∀ v, (σ v).isGround

/-- A well-sorted substitution: `σ(x)` has the sort of `x` (`σ(X_s) ⊆ T_{Σ,s}(X)`). -/
def Subst.wellSorted (sig : TermSignature) (σ : Subst) : Prop := ∀ v, (σ v).wellSorted sig ∧ (σ v).sort ≼ v.sort

/-- A valuation is a ground and well-sorted substitution. -/
def Subst.valuation (sig : TermSignature) (σ : Subst) : Prop := σ.ground ∧ σ.wellSorted sig

/-! ## Equational theories -/

/-- An equation `lhs = rhs` (with variables, implicitly universally quantified). -/
structure Equation where
  lhs : Term
  rhs : Term
  deriving Repr

/-- Both sides are well-sorted and have the same sort. -/
def Equation.wellSorted (eq : Equation) (sig : TermSignature) : Prop :=
  eq.lhs.wellSorted sig ∧ eq.rhs.wellSorted sig ∧ eq.lhs.sort = eq.rhs.sort

/-- `EqE E t u`: `t =_E u`, the least congruence containing all instances of the
equations of `E` under well-sorted substitutions (Baader and Nipkow, Term Rewriting and All That, p. 42; Tamarin book,
Sect. 3.1, footnote 2). -/
inductive EqE (E : Set Equation) (sig : TermSignature) : Term → Term → Prop where
  | refl (t : Term) : EqE E sig t t
  | symm {t u : Term} : EqE E sig t u → EqE E sig u t
  | trans {t u v : Term} : EqE E sig t u → EqE E sig u v → EqE E sig t v
  /-- congruence: `t₁ =_E u₁, …, tₖ =_E uₖ` gives `f(t₁,…,tₖ) =_E f(u₁,…,uₖ)` -/
  | cong (f : FunctionSymbol) {ts us : List Term} :
      List.Forall₂ (EqE E sig) ts us
    → (Term.app f ts).wellSorted sig
    → (Term.app f us).wellSorted sig
    → EqE E sig (.app f ts) (.app f us)
  /-- closure under well-sorted substitutions -/
  | subst {σ : Subst} {t u : Term} :
      EqE E sig t u
    → σ.wellSorted sig
    → EqE E sig (t.subst σ) (u.subst σ)
  /-- the (well-sorted) equations of E -/
  | eq (e : Equation) :
      e ∈ E
    → e.wellSorted sig
    → EqE E sig e.lhs e.rhs

end TamarinLib
