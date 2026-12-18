/-
Derived facts about equality modulo E (proved, not trusted).

* `EqE.app`: full congruence (all arguments at once).
* `Model` / `Model.eval_sound`: any algebra that satisfies the equations of E
  identifies E-equal terms. This is the standard way to show that two terms are
  *not* E-equal, or that a property of messages is invariant under E: pick a model
  (e.g. an algebra of normal forms with smart constructors) and evaluate.
-/
import TamarinLib.Helpers.TermLemmas

namespace TamarinLib

namespace EqE
variable {E : Set Equation} {sig : TermSignature}

theorem of_eq {t u : Term} (h : t = u) : EqE E sig t u := h ▸ EqE.refl t

/-- An instance of an equation of E under a well-sorted substitution (the core rules
`EqE.eq` and `EqE.subst`). -/
theorem ax (e : Equation) (σ : Subst) (he : e ∈ E) (hw : e.wellSorted sig) (hσ : σ.wellSorted sig) :
    EqE E sig (e.lhs.subst σ) (e.rhs.subst σ) :=
  EqE.subst (EqE.eq e he hw) hσ

/-- Congruence for whole argument lists (the core rule `EqE.cong`). -/
theorem app (f : FunctionSymbol) {ts us : List Term} (h : List.Forall₂ (EqE E sig) ts us)
    (hts : (Term.app f ts).wellSorted sig) (hus : (Term.app f us).wellSorted sig) :
    EqE E sig (.app f ts) (.app f us) :=
  EqE.cong f h hts hus

mutual
/-- Instantiating a term with pointwise E-equal substitutions gives E-equal terms (when both
instances are well-sorted). -/
theorem subst_cong (σ τ : Subst) (h : ∀ v, EqE E sig (σ v) (τ v)) :
    ∀ t : Term, (t.subst σ).wellSorted sig → (t.subst τ).wellSorted sig →
      EqE E sig (t.subst σ) (t.subst τ)
  | .var v, _, _ => by simpa using h v
  | .const c, _, _ => by simpa using EqE.refl (E := E) (sig := sig) (Term.const c)
  | .app f ts, hσ, hτ => by
      simp only [Term.subst_app'] at hσ hτ ⊢
      refine EqE.app f (subst_congList σ τ h ts ?_ ?_) hσ hτ
      · intro t ht; exact ((Term.wellSorted_app _ _ _).1 hσ).2.2 _ (List.mem_map_of_mem ht) |>.2
      · intro t ht; exact ((Term.wellSorted_app _ _ _).1 hτ).2.2 _ (List.mem_map_of_mem ht) |>.2
theorem subst_congList (σ τ : Subst) (h : ∀ v, EqE E sig (σ v) (τ v)) :
    ∀ ts : List Term, (∀ t ∈ ts, (t.subst σ).wellSorted sig) → (∀ t ∈ ts, (t.subst τ).wellSorted sig) →
      List.Forall₂ (EqE E sig) (ts.map (Term.subst σ)) (ts.map (Term.subst τ))
  | [], _, _ => List.Forall₂.nil
  | t :: ts, hσ, hτ => List.Forall₂.cons
      (subst_cong σ τ h t (hσ t (by simp)) (hτ t (by simp)))
      (subst_congList σ τ h ts (fun u hu => hσ u (by simp [hu])) (fun u hu => hτ u (by simp [hu])))
end

end EqE

/-! ## Models of an equational theory -/

/-- An algebra interpreting constants and function symbols. -/
structure Model where
  V : Type
  const : Const → V
  fn : FunctionSymbol → List V → V

mutual
/-- Evaluation of a term in a model under a valuation of its variables. -/
def Model.eval (M : Model) (ρ : Var → M.V) : Term → M.V
  | .var v => ρ v
  | .const c => M.const c
  | .app f ts => M.fn f (Model.evalList M ρ ts)
def Model.evalList (M : Model) (ρ : Var → M.V) : List Term → List M.V
  | [] => []
  | t :: ts => Model.eval M ρ t :: Model.evalList M ρ ts
end

@[simp] theorem Model.evalList_eq_map (M : Model) (ρ : Var → M.V) (ts : List Term) :
    M.evalList ρ ts = ts.map (M.eval ρ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Model.evalList, ih]

@[simp] theorem Model.eval_var (M : Model) (ρ) (v : Var) : M.eval ρ (.var v) = ρ v := by
  simp [Model.eval]
@[simp] theorem Model.eval_const (M : Model) (ρ) (c : Const) : M.eval ρ (.const c) = M.const c := by
  simp [Model.eval]
@[simp] theorem Model.eval_app (M : Model) (ρ) (f : FunctionSymbol) (ts : List Term) :
    M.eval ρ (.app f ts) = M.fn f (ts.map (M.eval ρ)) := by
  simp [Model.eval]

mutual
/-- Substitution lemma. -/
theorem Model.eval_subst (M : Model) (ρ : Var → M.V) (σ : Subst) :
    ∀ t : Term, M.eval ρ (t.subst σ) = M.eval (fun v => M.eval ρ (σ v)) t
  | .var v => by simp
  | .const c => by simp
  | .app f ts => by
      simp only [Term.subst_app', Model.eval_app, List.map_map]
      exact congrArg (M.fn f) (Model.eval_substList M ρ σ ts)
theorem Model.eval_substList (M : Model) (ρ : Var → M.V) (σ : Subst) :
    ∀ ts : List Term, ts.map (M.eval ρ ∘ Term.subst σ) = ts.map (M.eval (fun v => M.eval ρ (σ v)))
  | [] => rfl
  | t :: ts => by
      simp only [List.map_cons, Function.comp]
      rw [Model.eval_subst M ρ σ t]
      exact congrArg _ (Model.eval_substList M ρ σ ts)
end

/-- `M` satisfies the equations of `E`. -/
def Model.Satisfies (M : Model) (E : Set Equation) : Prop :=
  ∀ e ∈ E, ∀ ρ : Var → M.V, M.eval ρ e.lhs = M.eval ρ e.rhs

/-- Soundness: E-equal terms are equal in every model of E (by the nested recursor of `EqE`). -/
theorem Model.eval_sound {M : Model} {E : Set Equation} {sig : TermSignature} (hM : M.Satisfies E)
    (ρ : Var → M.V) {t u : Term} (h : EqE E sig t u) : M.eval ρ t = M.eval ρ u :=
  EqE.rec (motive_1 := fun t u _ => ∀ ρ : Var → M.V, M.eval ρ t = M.eval ρ u)
    (motive_2 := fun ts us _ => ∀ ρ : Var → M.V, ts.map (M.eval ρ) = us.map (M.eval ρ))
    (fun _ _ => rfl)
    (fun _ ih ρ => (ih ρ).symm)
    (fun _ _ ih1 ih2 ρ => (ih1 ρ).trans (ih2 ρ))
    (fun f {_ _} _ _ _ ih ρ => by simp only [Model.eval_app]; rw [ih ρ])
    (fun {σ _ _} _ _ ih ρ => by rw [Model.eval_subst, Model.eval_subst]; exact ih _)
    (fun e he _ ρ => hM e he ρ)
    (fun _ => rfl)
    (fun _ _ ih ihs ρ => by simp only [List.map_cons]; rw [ih ρ, ihs ρ])
    h ρ

/-- Typical use: E-equal terms cannot be told apart by any model of E. -/
theorem Model.not_eqE {M : Model} {E : Set Equation} {sig : TermSignature} (hM : M.Satisfies E)
    (ρ : Var → M.V) {t u : Term} (h : M.eval ρ t ≠ M.eval ρ u) : ¬ EqE E sig t u :=
  fun h' => h (Model.eval_sound hM ρ h')

end TamarinLib
