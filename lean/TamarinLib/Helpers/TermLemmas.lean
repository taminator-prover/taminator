/-
Lemmas about the Core term definitions (proved, not trusted): simp lemmas for lists,
substitution, groundness, sorts and point updates, and decidable equality of terms,
equations and facts.
-/
import TamarinLib.Core.Rules

namespace TamarinLib

@[simp] theorem Forall2.nil_iff {α β : Type} (R : α → β → Prop) : List.Forall₂ R [] [] ↔ True :=
  ⟨fun _ => trivial, fun _ => .nil⟩
@[simp] theorem Forall2.cons_iff {α β : Type} (R : α → β → Prop) {a b l₁ l₂} :
    List.Forall₂ R (a :: l₁) (b :: l₂) ↔ R a b ∧ List.Forall₂ R l₁ l₂ :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun h => .cons h.1 h.2⟩
@[simp] theorem Forall2.nil_cons_iff {α β : Type} (R : α → β → Prop) {b l} :
    List.Forall₂ R ([] : List α) (b :: l) ↔ False := ⟨fun h => (nomatch h), False.elim⟩
@[simp] theorem Forall2.cons_nil_iff {α β : Type} (R : α → β → Prop) {a l} :
    List.Forall₂ R (a :: l) ([] : List β) ↔ False := ⟨fun h => (nomatch h), False.elim⟩

/-! ## Decidable equality -/

deriving instance DecidableEq for FunctionSymbol
deriving instance DecidableEq for FactSymbol

mutual
def Term.beq : Term → Term → Bool
  | .const a, .const b => a == b
  | .var v, .var w => v == w
  | .app f ts, .app g us => f == g && Term.beqList ts us
  | _, _ => false
def Term.beqList : List Term → List Term → Bool
  | [], [] => true
  | t :: ts, u :: us => Term.beq t u && Term.beqList ts us
  | _, _ => false
end

mutual
theorem Term.eq_of_beq : ∀ {t u : Term}, Term.beq t u = true → t = u
  | .const a, .const b, h => by simp [Term.beq] at h; rw [h]
  | .var v, .var w, h => by simp [Term.beq] at h; rw [h]
  | .app f ts, .app g us, h => by
      simp only [Term.beq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Term.eq_of_beqList h.2]
  | .const _, .var _, h | .const _, .app _ _, h | .var _, .const _, h | .var _, .app _ _, h
  | .app _ _, .const _, h | .app _ _, .var _, h => by simp [Term.beq] at h
theorem Term.eq_of_beqList : ∀ {ts us : List Term}, Term.beqList ts us = true → ts = us
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
      simp only [Term.beqList, Bool.and_eq_true] at h
      rw [Term.eq_of_beq h.1, Term.eq_of_beqList h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Term.beqList] at h
end

mutual
theorem Term.beq_refl : ∀ t : Term, Term.beq t t = true
  | .const a => by simp [Term.beq]
  | .var v => by simp [Term.beq]
  | .app f ts => by simp [Term.beq, Term.beqList_refl ts]
theorem Term.beqList_refl : ∀ ts : List Term, Term.beqList ts ts = true
  | [] => rfl
  | t :: ts => by simp [Term.beqList, Term.beq_refl t, Term.beqList_refl ts]
end

instance : DecidableEq Term := fun t u =>
  if h : Term.beq t u then isTrue (Term.eq_of_beq h)
  else isFalse (fun e => h (e ▸ Term.beq_refl t))

deriving instance DecidableEq for Equation
deriving instance DecidableEq for Fact

/-! ## Substitution, ground terms, sorts, point updates -/

@[simp] theorem Term.substList_eq_map (σ : Var → Term) (ts : List Term) :
    Term.substList σ ts = ts.map (Term.subst σ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.substList, ih]

@[simp] theorem Term.subst_var (σ : Var → Term) (v : Var) : (Term.var v).subst σ = σ v := by
  simp [Term.subst]
@[simp] theorem Term.subst_const (σ : Var → Term) (c : Const) : (Term.const c).subst σ = .const c := by
  simp [Term.subst]
@[simp] theorem Term.subst_app (σ : Var → Term) (f : FunctionSymbol) (ts : List Term) :
    (Term.app f ts).subst σ = .app f (ts.map (Term.subst σ)) := by
  simp [Term.subst]

/-- The same for `σ : Subst` (`Subst` is not reducible, so simp needs both forms). -/
@[simp] theorem Term.substList_eq_map' (σ : Subst) (ts : List Term) :
    Term.substList σ ts = ts.map (Term.subst σ) := Term.substList_eq_map σ ts
@[simp] theorem Term.subst_var' (σ : Subst) (v : Var) : (Term.var v).subst σ = σ v := Term.subst_var σ v
@[simp] theorem Term.subst_const' (σ : Subst) (c : Const) : (Term.const c).subst σ = .const c :=
  Term.subst_const σ c
@[simp] theorem Term.subst_app' (σ : Subst) (f : FunctionSymbol) (ts : List Term) :
    (Term.app f ts).subst σ = .app f (ts.map (Term.subst σ)) := Term.subst_app σ f ts

@[simp] theorem Term.isGroundList_eq_all (ts : List Term) :
    Term.isGroundList ts = ts.all Term.isGround := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.isGroundList, ih]

@[simp] theorem Term.ground_var (v : Var) : (Term.var v).isGround = false := by simp [Term.isGround]
@[simp] theorem Term.ground_const (c : Const) : (Term.const c).isGround = true := by simp [Term.isGround]
@[simp] theorem Term.ground_app (f : FunctionSymbol) (ts : List Term) :
    (Term.app f ts).isGround = ts.all Term.isGround := by simp [Term.isGround]

@[simp] theorem TSort.subsort_refl (s : TSort) : (s ≼ s) = true := by cases s <;> rfl
@[simp] theorem TSort.fresh_subsort_msg : (TSort.fresh ≼ TSort.msg) = true := rfl
@[simp] theorem TSort.pub_subsort_msg : (TSort.pub ≼ TSort.msg) = true := rfl
@[simp] theorem Const.sort_fresh (n : String) : (Const.fresh n).sort = .fresh := rfl
@[simp] theorem Const.sort_pub (n : String) : (Const.pub n).sort = .pub := rfl
@[simp] theorem Const.sort_time (q : Rat) : (Const.time q).sort = .temp := rfl

@[simp] theorem Term.sort_const (c : Const) : (Term.const c).sort = c.sort := rfl
@[simp] theorem Term.sort_var (v : Var) : (Term.var v).sort = v.sort := rfl
@[simp] theorem Term.sort_app (f : FunctionSymbol) (ts : List Term) : (Term.app f ts).sort = .msg := rfl

@[simp] theorem Term.wellSorted_const (c : Const) (sig : TermSignature) : (Term.const c).wellSorted sig := by
  simp [Term.wellSorted]
@[simp] theorem Term.wellSorted_var (v : Var) (sig : TermSignature) : (Term.var v).wellSorted sig := by
  simp [Term.wellSorted]
theorem Term.wellSorted_app (f : FunctionSymbol) (ts : List Term) (sig : TermSignature) :
    (Term.app f ts).wellSorted sig ↔
      f ∈ sig.symbols ∧ f.arity = ts.length ∧ ∀ a ∈ ts, a.sort ≼ TSort.msg ∧ a.wellSorted sig := by
  simp [Term.wellSorted]

@[simp] theorem upd_same {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) :
    Function.update f a b a = b := by simp [Function.update]
theorem upd_ne {α β : Type} [DecidableEq α] (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    Function.update f a b x = f x := by simp [Function.update, h]

end TamarinLib
