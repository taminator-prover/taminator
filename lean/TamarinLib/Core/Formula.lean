/-
TamarinLib: trace formulas.

Trace formulas and their semantics follow the Tamarin book (Sect. 5, pp. 54--57):
first-order formulas with `All`, `Ex`, `==>`, `&`, `|`, `not`, `T`, `F` over
  * action atoms `F(t..) @ #i` (the action F(t..) occurs, modulo E, at timepoint i),
  * temporal atoms `#i < #j`, `#i = #j`,
  * term equality `t = u` (modulo E).
A valuation is a ground, well-sorted substitution; a quantified variable ranges over the
domain of its sort (`TSort.dom`), temporal variables over ℚ. `tr ⊨ φ` if φ holds under every
valuation.

Trusted base.
-/
import TamarinLib.Core.Rules

namespace TamarinLib

/-- A trace formula. -/
inductive Formula where
  /-- `T` and `F` -/
  | top | bot
  /-- action atom `f @ #i` -/
  | act (f : Fact) (i : String)
  /-- `#i < #j` -/
  | tplt (i j : String)
  /-- `#i = #j` -/
  | tpeq (i j : String)
  /-- `t = u` (modulo E) -/
  | eq (t u : Term)
  | not (φ : Formula)
  | and (φ ψ : Formula)
  | or (φ ψ : Formula)
  | imp (φ ψ : Formula)
  | all (v : Var) (φ : Formula)
  | ex (v : Var) (φ : Formula)
  deriving Repr, Inhabited

/-- A valuation θ (book, p. 56): a ground, well-sorted substitution, i.e. a sort-respecting
map from variables into the ground terms of their sorts (timepoints into ℚ). -/
abbrev Valuation (sig : TermSignature) := {σ : Subst // σ.valuation sig}

/-- The domain `D_s` of the sort `s` (book, p. 56), for terms over the signature. -/
abbrev Dom (sig : TermSignature) (s : TSort) := {u : Term // u ∈ s.dom ∧ u.wellSorted sig}

/-- The substitution `θ[v ↦ u]`: `u` for `v`, `θ(w)` for every other variable `w`. -/
def Valuation.updSubst {sig : TermSignature} (θ : Valuation sig) (v : Var) (u : Term) : Subst :=
  fun w => if w = v then u else θ.1 w

set_option linter.defProp false in
/-- `θ[v ↦ u]` is again a valuation (ground and well-sorted) if `u ∈ D_s`, where `s` is the
sort of `v`. A `def`, not a `theorem`, since the Core contains no theorems. -/
def Valuation.updSubst_valuation {sig : TermSignature} (θ : Valuation sig) (v : Var)
    (u : Dom sig v.sort) : (θ.updSubst v u.1).valuation sig := by
  obtain ⟨u, hd, hw⟩ := u; dsimp only
  refine ⟨fun w => ?_, fun w => ?_⟩ <;> unfold Valuation.updSubst <;> split
  · cases hs : v.sort <;> simp only [hs, TSort.dom, Set.mem_ofPred_eq] at hd <;>
      first | (obtain ⟨_, rfl⟩ := hd; rfl) | exact hd.2
  · exact θ.2.1 w
  · subst_vars; refine ⟨hw, ?_⟩
    cases hs : w.sort <;> simp only [hs, TSort.dom, Set.mem_ofPred_eq] at hd ⊢ <;>
      first | (obtain ⟨_, rfl⟩ := hd; rfl) | (cases u <;> simp_all [Term.sort])
  · exact θ.2.2 w

/-- `θ[v ↦ u]` for `u ∈ D_s`, where `s` is the sort of `v` (book, p. 56). -/
def Valuation.upd {sig : TermSignature} (θ : Valuation sig) (v : Var) (u : Dom sig v.sort) :
    Valuation sig :=
  ⟨θ.updSubst v u.1, θ.updSubst_valuation v u⟩

/-- `θ(i) ∈ ℚ` for a temporal variable `i`. -/
def Valuation.time {sig : TermSignature} (θ : Valuation sig) (i : String) : Rat :=
  (θ.1 ⟨i, .temp⟩).time (θ.2.1 _) (θ.2.2 _).2

/-- `θ[v ↦ u]` (book, p. 56), in this file. -/
local notation:max θ "[" v " ↦ " u "]" => Valuation.upd θ v u

/-- `Formula.sat E sig tr φ θ`: `(tr, θ) ⊨_E φ` (book, p. 56), clause by clause. -/
def Formula.sat (E : Set Equation) (sig : TermSignature) {n : Nat} (tr : Trace n) :
    Formula → Valuation sig → Prop
  | .top, _ => True
  | .bot, _ => False
  -- θ(i) ∈ idx(tr) and faθ ∈_E tr_θ(i)
  | .act f i, θ => θ.time i ∈ tr.idx.image Nat.cast ∧ (f.subst θ.1).memE E sig (tr.at (θ.time i))
  | .all v φ, θ => ∀ u : Dom sig v.sort, φ.sat E sig tr θ[v ↦ u]
  | .ex v φ, θ => ∃ u : Dom sig v.sort, φ.sat E sig tr θ[v ↦ u]
  | .imp φ ψ, θ => φ.sat E sig tr θ → ψ.sat E sig tr θ
  | .and φ ψ, θ => φ.sat E sig tr θ ∧ ψ.sat E sig tr θ
  | .or φ ψ, θ => φ.sat E sig tr θ ∨ ψ.sat E sig tr θ
  | .not φ, θ => ¬ φ.sat E sig tr θ
  -- θ(i) < θ(j)
  | .tplt i j, θ => θ.time i < θ.time j
  -- θ(i) = θ(j)
  | .tpeq i j, θ => θ.time i = θ.time j
  -- modulo E, as everywhere else in Tamarin
  | .eq t u, θ => EqE E sig (t.subst θ.1) (u.subst θ.1)

/-- `tr ⊨_E φ` if `(tr, θ) ⊨_E φ` for all valuations θ (book, p. 57). -/
def Formula.holds (E : Set Equation) (sig : TermSignature) {n : Nat} (tr : Trace n) (φ : Formula) : Prop :=
  ∀ θ : Valuation sig, φ.sat E sig tr θ

end TamarinLib
