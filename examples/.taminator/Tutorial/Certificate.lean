import TamarinLib
open TamarinLib

namespace LM_Tutorial

/-- Tamarin rule:
  rule Register_pk:
    [ Fr(~ltk) ]
    -->
    [ !Ltk($A, ~ltk), !Pk($A, pk(~ltk)) ]
-/

def rule_Register_pk : Rule where
  name := "Register_pk"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"ltk", .fresh⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"A", .pub⟩, .var ⟨"ltk", .fresh⟩]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"A", .pub⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Get_pk:
    [ !Pk(A, pk) ]
    -->
    [ Out(pk) ]
-/

def rule_Get_pk : Rule where
  name := "Get_pk"
  prems := ([⟨⟨"Pk", true, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"pk", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"pk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_ltk:
      [ !Ltk(A, ltk) ]
    --[ LtkReveal(A) ]->
      [ Out(ltk) ]
-/

def rule_Reveal_ltk : Rule where
  name := "Reveal_ltk"
  prems := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"ltk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"A", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"ltk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Client_1:
      [ Fr(~k)
      , !Pk($S, pkS)
      ]
    -->
      [ Client_1( $S, ~k )
      , Out( aenc{'1', ~k}pkS )
      ]
-/

def rule_Client_1 : Rule where
  name := "Client_1"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"k", .fresh⟩]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"S", .pub⟩, .var ⟨"pkS", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Client_1", false, 2⟩, [.var ⟨"S", .pub⟩, .var ⟨"k", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "1"), .var ⟨"k", .fresh⟩], .var ⟨"pkS", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Client_2:
      [ Client_1(S, k)
      , In( h(k) )
      ]
    --[ SessKeyC( S, k ) ]->
      []
-/

def rule_Client_2 : Rule where
  name := "Client_2"
  prems := ([⟨⟨"Client_1", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"k", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"h", 1⟩ [.var ⟨"k", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"SessKeyC", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"k", .msg⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule Serv_1:
      [ !Ltk($S, ~ltkS)
      , In( request )
      ]
    --[ Eq(fst(adec(request, ~ltkS)), '1')
      , AnswerRequest($S, snd(adec(request, ~ltkS)))
      ]->
      [ Out( h(snd(adec(request, ~ltkS))) ) ]
-/

def rule_Serv_1 : Rule where
  name := "Serv_1"
  prems := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"S", .pub⟩, .var ⟨"ltkS", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"request", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Eq", false, 2⟩, [.app ⟨"fst", 1⟩ [.app ⟨"adec", 2⟩ [.var ⟨"request", .msg⟩, .var ⟨"ltkS", .fresh⟩]], .const (.pub "1")]⟩,
     ⟨⟨"AnswerRequest", false, 2⟩, [.var ⟨"S", .pub⟩, .app ⟨"snd", 1⟩ [.app ⟨"adec", 2⟩ [.var ⟨"request", .msg⟩, .var ⟨"ltkS", .fresh⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"h", 1⟩ [.app ⟨"snd", 1⟩ [.app ⟨"adec", 2⟩ [.var ⟨"request", .msg⟩, .var ⟨"ltkS", .fresh⟩]]]]⟩] : List Fact)

/-- restriction Equality_Checks_Succeed: "All x y #i. Eq(x,y) @ i ==> x = y" -/
def restriction_Equality_Checks_Succeed : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"y", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Eq", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i")
          (.eq (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩)))))

/-- lemma Client_session_key_secrecy: all-traces
  "not(
        Ex S k #i #j.
          SessKeyC(S, k) @ #i
        & K(k) @ #j
        & not(Ex #r. LtkReveal(S) @ r)
      )" -/
def lemma_Client_session_key_secrecy : Formula :=
  .not (.ex ⟨"S", .msg⟩ (
      .ex ⟨"k", .msg⟩ (
        .ex ⟨"i", .temp⟩ (
          .ex ⟨"j", .temp⟩ (
            .and
              (.and
                (.act ⟨⟨"SessKeyC", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"k", .msg⟩]⟩ "i")
                (.act ⟨⟨"K", true, 1⟩, [.var ⟨"k", .msg⟩]⟩ "j"))
              (.not (.ex ⟨"r", .temp⟩ (
                  .act ⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"S", .msg⟩]⟩ "r"))))))))

/-- lemma Client_auth: all-traces
  "( All S k #i.  SessKeyC(S, k) @ #i
         ==>
         ( (Ex #a. AnswerRequest(S, k) @ a)
         | (Ex #r. LtkReveal(S) @ r & r < i)
         )
      )" -/
def lemma_Client_auth : Formula :=
  .all ⟨"S", .msg⟩ (
    .all ⟨"k", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"SessKeyC", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"k", .msg⟩]⟩ "i")
          (.or
            (.ex ⟨"a", .temp⟩ (
              .act ⟨⟨"AnswerRequest", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"k", .msg⟩]⟩ "a"))
            (.ex ⟨"r", .temp⟩ (
              .and
                (.act ⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"S", .msg⟩]⟩ "r")
                (.tplt "r" "i")))))))

/-- lemma Client_auth_injective: all-traces
  "( All S k #i.  SessKeyC(S, k) @ #i
         ==>
         ( (Ex #a. AnswerRequest(S, k) @ a
             & (All #j. SessKeyC(S, k) @ #j ==> #i = #j)
         )
         | (Ex #r. LtkReveal(S) @ r & r < i)
         )
      )" -/
def lemma_Client_auth_injective : Formula :=
  .all ⟨"S", .msg⟩ (
    .all ⟨"k", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"SessKeyC", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"k", .msg⟩]⟩ "i")
          (.or
            (.ex ⟨"a", .temp⟩ (
              .and
                (.act ⟨⟨"AnswerRequest", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"k", .msg⟩]⟩ "a")
                (.all ⟨"j", .temp⟩ (
                  .imp
                    (.act ⟨⟨"SessKeyC", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"k", .msg⟩]⟩ "j")
                    (.tpeq "i" "j")))))
            (.ex ⟨"r", .temp⟩ (
              .and
                (.act ⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"S", .msg⟩]⟩ "r")
                (.tplt "r" "i")))))))

/-- lemma Client_session_key_honest_setup: exists-trace
  "Ex S k #i.
          SessKeyC(S, k) @ #i
        & not(Ex #r. LtkReveal(S) @ r)" -/
def lemma_Client_session_key_honest_setup : Formula :=
  .ex ⟨"S", .msg⟩ (
    .ex ⟨"k", .msg⟩ (
      .ex ⟨"i", .temp⟩ (
        .and
          (.act ⟨⟨"SessKeyC", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"k", .msg⟩]⟩ "i")
          (.not (.ex ⟨"r", .temp⟩ (
              .act ⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"S", .msg⟩]⟩ "r"))))))

/-- theory Tutorial -/
def thy : Theory where
  name := "Tutorial"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"h", 1⟩, ⟨"aenc", 2⟩, ⟨"adec", 2⟩, ⟨"pk", 1⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"adec", 2⟩ [.app ⟨"aenc", 2⟩ [.var ⟨"m", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"k", .msg⟩]], .var ⟨"k", .msg⟩], .var ⟨"m", .msg⟩⟩}
  rules := {rule_Register_pk, rule_Get_pk, rule_Reveal_ltk, rule_Client_1, rule_Client_2, rule_Serv_1}
  restrictions := {restriction_Equality_Checks_Succeed}
  lemmata := {.forallTrace "Client_session_key_secrecy" lemma_Client_session_key_secrecy, .forallTrace "Client_auth" lemma_Client_auth, .forallTrace "Client_auth_injective" lemma_Client_auth_injective, .existsTrace "Client_session_key_honest_setup" lemma_Client_session_key_honest_setup}

/-! ## Lemma library -/

def msrConst (n : String) : Const → Const
  | .fresh m => .fresh (if m = n then n ++ "_" else m)
  | c => c

def msrErase (n : String) (t : Term) : Term :=
  (⟨Term, fun c => .const (msrConst n c), Term.app⟩ : Model).eval Term.var t

def msrEraseFact (n : String) (f : Fact) : Fact :=
  {f with args := f.args.map (msrErase n)}

def msrBound (r : Rule) : Prop :=
  ∀ f ∈ r.concs, ∀ v : Var, Term.var v ∈ f.subTerms →
    v.sort = .pub ∨ ∃ p ∈ r.prems, Term.var v ∈ p.args

def msrSorted (r : Rule) : Prop := ∀ f ∈ r.concs, ∀ t ∈ f.args, t.wellSorted thy.sig

theorem msr_arg_mem : ∀ (t : Term) (ts : List Term), t ∈ Term.argSubTerms ts ↔ ∃ a ∈ ts, t ∈ a.subTerms := by
  intro t ts
  induction ts with
  | nil => simp [Term.argSubTerms]
  | cons a ts ih => simp only [Term.argSubTerms, Set.mem_union, ih, List.mem_cons]; aesop

theorem msr_erase_app : ∀ n f ts, msrErase n (.app f ts) = .app f (ts.map (msrErase n)) := by
  intros; simp [msrErase]

theorem msr_no_fr_concs : MSR2 thy.protocol := by
  intro r hr x hx
  rcases Theory.mem_allRules.1 hr with hr | rfl | rfl | rfl | rfl | ⟨g, hg, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rule_Register_pk, rule_Get_pk, rule_Reveal_ltk, rule_Client_1, rule_Client_2, rule_Serv_1, frFact] at hx
  · simp [MD.out, kFact, frFact] at hx
  · simp [MD.inn, frFact] at hx
  · simp [MD.fresh, kFact, frFact] at hx
  · simp [MD.pub, kFact, frFact] at hx
  · simp [MD.fn, kFact, frFact] at hx

theorem msr_const_ne : ∀ n c, msrConst n c ≠ .fresh n := by
  intro n c
  cases c with
  | pub | time => simp [msrConst]
  | fresh m =>
    simp only [msrConst]
    split
    · intro he
      have hh := congrArg String.length (Const.fresh.inj he)
      simp at hh
    · intro he
      exact ‹m ≠ n› (Const.fresh.inj he)

theorem msr_no_fresh : MSR1 thy.protocol := by
  intro r hr f hf t ht
  rcases Theory.mem_allRules.1 hr with hr | rfl | rfl | rfl | rfl | ⟨g, hg, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rule_Register_pk, rule_Get_pk, rule_Reveal_ltk, rule_Client_1, rule_Client_2, rule_Serv_1, Multiset.mem_add] at hf <;>
      repeat' (first | subst f | rcases hf with hf | hf)
    all_goals simp [Fact.subTerms, Term.argSubTerms, Term.subTerms] at ht
    all_goals repeat' (first | subst t | rcases ht with ht | ht)
    all_goals rfl
  · simp [MD.out, Multiset.mem_add] at hf
    rcases hf with rfl | rfl <;> simp [kFact, Fact.subTerms, Term.argSubTerms, Term.subTerms] at ht <;> subst t <;> rfl
  · simp [MD.inn, Multiset.mem_add] at hf
    rcases hf with rfl | rfl <;> simp [kFact, Fact.subTerms, Term.argSubTerms, Term.subTerms] at ht <;> subst t <;> rfl
  · simp [MD.fresh, Multiset.mem_add] at hf
    rcases hf with rfl | rfl <;> simp [frFact, kFact, Fact.subTerms, Term.argSubTerms, Term.subTerms] at ht <;> subst t <;> rfl
  · simp [MD.pub, Multiset.mem_add] at hf
    subst f
    simp [kFact, Fact.subTerms, Term.argSubTerms, Term.subTerms] at ht
    subst t
    rfl
  · simp [MD.fn, Multiset.mem_add] at hf
    rcases hf with ⟨a, ha, rfl⟩ | rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      simp [kFact, Fact.subTerms, Term.argSubTerms, MD.x, Term.subTerms] at ht
      subst t
      rfl
    · simp [kFact, Fact.subTerms, Term.argSubTerms, Term.subTerms, msr_arg_mem] at ht
      rcases ht with rfl | ⟨a, ha, ht⟩
      · rfl
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        simp [MD.x, Term.subTerms] at ht
        subst t
        rfl

theorem msr_erase_comm : ∀ (n : String) (σ : Subst) (t : Term), msrErase n (t.subst σ) = (msrErase n t).subst (msrErase n ∘ σ) := by
  intro n σ t
  refine Term.rec (motive_1 := fun t => msrErase n (t.subst σ) = (msrErase n t).subst (msrErase n ∘ σ))
    (motive_2 := fun ts => (ts.map (Term.subst σ)).map (msrErase n) = (ts.map (msrErase n)).map (Term.subst (msrErase n ∘ σ))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih; simp only [Term.subst_app', msr_erase_app]; rw [ih]
  · rfl
  · intro a ts ih ihs; simp only [List.map_cons, ih, ihs]

theorem msr_erase_sort : ∀ n t, (msrErase n t).sort = t.sort := by
  intro n t
  cases t with
  | const c => cases c <;> rfl
  | var v => rfl
  | app f ts => rfl

theorem msr_root_mem : ∀ t : Term, t ∈ t.subTerms := by
  intro t; cases t <;> simp [Term.subTerms]

theorem msr_erase_fixed : ∀ n t, Term.const (.fresh n) ∉ t.subTerms → msrErase n t = t := by
  intro n t
  refine Term.rec (motive_1 := fun t => Term.const (.fresh n) ∉ t.subTerms → msrErase n t = t)
    (motive_2 := fun ts => (∀ a ∈ ts, Term.const (.fresh n) ∉ a.subTerms) → ts.map (msrErase n) = ts) ?_ ?_ ?_ ?_ ?_ t
  · intro c h
    cases c with
    | pub | time => rfl
    | fresh m =>
      have hn : m ≠ n := by intro he; subst m; exact h (msr_root_mem _)
      simp [msrErase, msrConst, hn]
  · intro v h; rfl
  · intro f ts ih h
    rw [msr_erase_app, ih]
    intro a ha hs
    exact h (Or.inr ((msr_arg_mem _ _).2 ⟨a, ha, hs⟩))
  · simp
  · intro a ts ih ihs h
    simp only [List.map_cons, ih (h a (by simp)), ihs (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem msr_erase_avoids : ∀ n t, Term.const (.fresh n) ∉ (msrErase n t).subTerms := by
  intro n t
  refine Term.rec (motive_1 := fun t => Term.const (.fresh n) ∉ (msrErase n t).subTerms)
    (motive_2 := fun ts => ∀ a ∈ ts, Term.const (.fresh n) ∉ (msrErase n a).subTerms) ?_ ?_ ?_ ?_ ?_ t
  · intro c; simpa [msrErase, Term.subTerms, eq_comm] using msr_const_ne n c
  · intro v; simp [msrErase, Term.subTerms]
  · intro f ts ih
    simp only [msr_erase_app, Term.subTerms, Set.mem_union, Set.mem_singleton_iff, reduceCtorEq, false_or, msr_arg_mem]
    rintro ⟨b, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    exact ih a ha h
  · simp
  · intro a ts ih ihs b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ih
    · exact ihs b hb

theorem msr_erase_ws : ∀ n (sig : TermSignature) t, t.wellSorted sig → (msrErase n t).wellSorted sig := by
  intro n sig t
  refine Term.rec (motive_1 := fun t => t.wellSorted sig → (msrErase n t).wellSorted sig)
    (motive_2 := fun ts => ∀ a ∈ ts, a.wellSorted sig → (msrErase n a).wellSorted sig) ?_ ?_ ?_ ?_ ?_ t
  · intro c h; exact Term.wellSorted_const _ _
  · intro v h; exact Term.wellSorted_var _ _
  · intro f ts ih h
    rw [msr_erase_app, Term.wellSorted_app]
    rcases (Term.wellSorted_app _ _ _).1 h with ⟨hf, hl, ha⟩
    refine ⟨hf, by simpa using hl, ?_⟩
    intro b hb
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hb
    rw [msr_erase_sort]
    exact ⟨(ha a ha').1, ih a ha' (ha a ha').2⟩
  · simp
  · intro a ts ih ihs b hb hw
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ih hw
    · exact ihs b hb hw

theorem msr_bound_rules : ∀ r ∈ thy.protocol, msrBound r := by
  intro r hr f hf v hv
  rcases Theory.mem_allRules.1 hr with hr | rfl | rfl | rfl | rfl | ⟨g, hg, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rule_Register_pk, rule_Get_pk, rule_Reveal_ltk, rule_Client_1, rule_Client_2, rule_Serv_1] at hf <;>
      repeat' (first | subst f | rcases hf with hf | hf)
    all_goals simp [Fact.subTerms, Term.argSubTerms, Term.subTerms] at hv
    all_goals repeat' (first | subst v | rcases hv with hv | hv)
    all_goals simp [rule_Register_pk, rule_Get_pk, rule_Reveal_ltk, rule_Client_1, rule_Client_2, rule_Serv_1]
  · simp [MD.out] at hf
    subst f
    simp [kFact, Fact.subTerms, Term.argSubTerms, Term.subTerms, MD.x] at hv
    subst v
    simp [MD.out, MD.x]
  · simp [MD.inn] at hf
    subst f
    simp [Fact.subTerms, Term.argSubTerms, Term.subTerms, MD.x] at hv
    subst v
    simp [MD.inn, kFact, MD.x]
  · simp [MD.fresh] at hf
    subst f
    simp [kFact, Fact.subTerms, Term.argSubTerms, Term.subTerms, MD.x] at hv
    subst v
    simp [MD.fresh, frFact, MD.x]
  · simp [MD.pub] at hf
    subst f
    simp [kFact, Fact.subTerms, Term.argSubTerms, Term.subTerms, MD.x] at hv
    subst v
    exact Or.inl rfl
  · simp [MD.fn] at hf
    subst f
    simp [kFact, Fact.subTerms, Term.argSubTerms, Term.subTerms, msr_arg_mem] at hv
    obtain ⟨a, ha, hv⟩ := hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    simp [MD.x, Term.subTerms] at hv
    subst v
    refine Or.inr ⟨kFact (MD.x i), ?_, by simp [kFact, MD.x]⟩
    change kFact (MD.x i) ∈ (↑((MD.args g.arity).map kFact) : Multiset Fact)
    exact Multiset.mem_coe.2 (List.mem_map_of_mem ha)

theorem msr_sorted_rules : ∀ r ∈ thy.protocol, msrSorted r := by
  intro r hr f hf t ht
  rcases Theory.mem_allRules.1 hr with hr | rfl | rfl | rfl | rfl | ⟨g, hg, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [rule_Register_pk, rule_Get_pk, rule_Reveal_ltk, rule_Client_1, rule_Client_2, rule_Serv_1] at hf <;>
      repeat' (first | subst f | rcases hf with hf | hf)
    all_goals simp at ht
    all_goals repeat' (first | subst t | rcases ht with ht | ht)
    all_goals simp [Term.wellSorted, thy]
  · simp [MD.out] at hf
    subst f
    simp [kFact] at ht
    subst t
    exact Term.wellSorted_var _ _
  · simp [MD.inn] at hf
    subst f
    simp at ht
    subst t
    exact Term.wellSorted_var _ _
  · simp [MD.fresh] at hf
    subst f
    simp [kFact] at ht
    subst t
    exact Term.wellSorted_var _ _
  · simp [MD.pub] at hf
    subst f
    simp [kFact] at ht
    subst t
    exact Term.wellSorted_var _ _
  · simp [MD.fn] at hf
    subst f
    simp [kFact] at ht
    subst t
    rw [Term.wellSorted_app]
    refine ⟨hg, by simp [MD.args], ?_⟩
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    simp [MD.x]

theorem msr_subst_local : ∀ (σ τ : Subst) (t : Term), (t.subst σ).wellSorted thy.sig → (t.subst τ).wellSorted thy.sig → (∀ v, Term.var v ∈ t.subTerms → EqE thy.equations thy.sig (σ v) (τ v)) → EqE thy.equations thy.sig (t.subst σ) (t.subst τ) := by
  intro σ τ t
  refine Term.rec (motive_1 := fun t => (t.subst σ).wellSorted thy.sig → (t.subst τ).wellSorted thy.sig → (∀ v, Term.var v ∈ t.subTerms → EqE thy.equations thy.sig (σ v) (τ v)) → EqE thy.equations thy.sig (t.subst σ) (t.subst τ))
    (motive_2 := fun ts => (∀ a ∈ ts, (a.subst σ).wellSorted thy.sig) → (∀ a ∈ ts, (a.subst τ).wellSorted thy.sig) → (∀ v, Term.var v ∈ Term.argSubTerms ts → EqE thy.equations thy.sig (σ v) (τ v)) → List.Forall₂ (EqE thy.equations thy.sig) (ts.map (Term.subst σ)) (ts.map (Term.subst τ))) ?_ ?_ ?_ ?_ ?_ t
  · intro c _ _ _; exact EqE.refl _
  · intro v _ _ hv; exact hv v (msr_root_mem _)
  · intro f ts ih hs ht hv
    simp only [Term.subst_app'] at hs ht ⊢
    refine EqE.app f (ih ?_ ?_ ?_) hs ht
    · intro a ha; exact ((Term.wellSorted_app _ _ _).1 hs).2.2 _ (List.mem_map_of_mem ha) |>.2
    · intro a ha; exact ((Term.wellSorted_app _ _ _).1 ht).2.2 _ (List.mem_map_of_mem ha) |>.2
    · intro v h; exact hv v (Or.inr h)
  · intros; exact .nil
  · intro a ts ih iht hs ht hv
    exact .cons (ih (hs a (by simp)) (ht a (by simp)) (fun v h => hv v (Or.inl h)))
      (iht (fun b hb => hs b (List.mem_cons_of_mem _ hb)) (fun b hb => ht b (List.mem_cons_of_mem _ hb)) (fun v h => hv v (Or.inr h)))

theorem msr_list_match : ∀ {ts us : List Term}, List.Forall₂ (EqE thy.equations thy.sig) ts us → ∀ t ∈ ts, ∃ u ∈ us, EqE thy.equations thy.sig t u := by
  intro ts us h
  induction h with
  | nil => simp
  | cons h hu ih =>
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨u, hu, he⟩ := ih t ht
      exact ⟨u, List.mem_cons_of_mem _ hu, he⟩

theorem msr_subst_ws : ∀ {sig : TermSignature} {σ : Subst}, σ.wellSorted sig → ∀ (t : Term), t.wellSorted sig → (t.subst σ).wellSorted sig := by
  intro sig σ hσ
  have hs : ∀ (t : Term), t.sort ≼ .msg → (t.subst σ).sort ≼ .msg := by
    intro t ht
    cases t with
    | var v =>
      have h := (hσ v).2
      change v.sort ≼ .msg at ht
      change (σ v).sort ≼ .msg
      cases v with
      | mk name s => cases s <;> cases ht' : (σ ⟨name, _⟩).sort <;> simp_all [TSort.subsort]
    | const => exact ht
    | app => rfl
  intro t
  refine Term.rec (motive_1 := fun t => t.wellSorted sig → (t.subst σ).wellSorted sig)
    (motive_2 := fun ts => ∀ a ∈ ts, a.wellSorted sig → (a.subst σ).wellSorted sig) ?_ ?_ ?_ ?_ ?_ t
  · intro c hw; exact Term.wellSorted_const _ _
  · intro v hw; exact (hσ v).1
  · intro f ts ih hw
    rw [Term.subst_app', Term.wellSorted_app]
    rcases (Term.wellSorted_app _ _ _).1 hw with ⟨hf, hl, ha⟩
    refine ⟨hf, by simpa using hl, ?_⟩
    intro b hb
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 hb
    exact ⟨hs a (ha a ha').1, ih a ha' (ha a ha').2⟩
  · simp
  · intro a ts ih ihs b hb hw
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ih hw
    · exact ihs b hb hw

theorem msr_erase_pub : ∀ (n : String) (σ : Subst), σ.valuation thy.sig → ∀ v : Var, v.sort = .pub → msrErase n (σ v) = σ v := by
  intro n σ hσ v hv
  have hg := hσ.1 v
  have hs := (hσ.2 v).2
  rw [hv] at hs
  cases he : σ v with
  | const c => cases c <;> simp_all [Term.sort, Const.sort, TSort.subsort, msrErase, msrConst]
  | var w => rw [he, Term.ground_var] at hg; contradiction
  | app f ts => rw [he] at hs; contradiction

theorem msr_erase_eqE : ∀ (n : String) {t u : Term}, EqE thy.equations thy.sig t u → EqE thy.equations thy.sig (msrErase n t) (msrErase n u) := by
  intro n t u he
  refine EqE.rec (motive_1 := fun t u _ => EqE thy.equations thy.sig (msrErase n t) (msrErase n u))
    (motive_2 := fun ts us _ => List.Forall₂ (EqE thy.equations thy.sig) (ts.map (msrErase n)) (us.map (msrErase n))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ he
  · intro a; exact EqE.refl _
  · intro a b _ ih; exact ih.symm
  · intro a b c _ _ ih ih'; exact ih.trans ih'
  · intro f ts us _ hts hus ih
    have h1 := msr_erase_ws n thy.sig _ hts
    have h2 := msr_erase_ws n thy.sig _ hus
    simp only [msr_erase_app] at h1 h2 ⊢
    exact EqE.app f ih h1 h2
  · intro σ a b _ hw ih
    simp only [msr_erase_comm]
    refine EqE.subst ih (fun v => ⟨msr_erase_ws n thy.sig _ (hw v).1, ?_⟩)
    change (msrErase n (σ v)).sort ≼ v.sort
    rw [msr_erase_sort]
    exact (hw v).2
  · intro e he hw
    have h := EqE.eq e he hw
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl <;> exact h
  · exact .nil
  · intro a b l₁ l₂ _ _ ih ihs; exact .cons ih ihs

theorem msr_fresh_shape : ∀ t : Term, t.isFreshName → ∃ n, t = .const (.fresh n) := by
  intro t ht
  cases t with
  | var => contradiction
  | app => contradiction
  | const c => cases c <;> first | (exact ⟨_, rfl⟩) | contradiction

theorem msr_erase_fact_avoids : ∀ n f, Term.const (.fresh n) ∉ (msrEraseFact n f).subTerms := by
  intro n f h
  change Term.const (.fresh n) ∈ Term.argSubTerms (f.args.map (msrErase n)) at h
  obtain ⟨b, hb, h⟩ := (msr_arg_mem _ _).1 h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  exact msr_erase_avoids n a h

theorem msr_concs_erase : ∀ (r : Rule) (σ : Subst) (n : String), r ∈ thy.protocol → σ.valuation thy.sig → (∀ f ∈ r.concs, ∀ v, Term.var v ∈ f.subTerms → EqE thy.equations thy.sig (σ v) (msrErase n (σ v))) → (r.subst σ).concs.EqE thy.equations thy.sig ((r.subst σ).concs.map (msrEraseFact n)) := by
  intro r σ n hr hσ hvars
  unfold FactMultiset.EqE
  simp only [Rule.subst_concs, Multiset.map_map]
  rw [Multiset.rel_map]
  apply (Multiset.rel_eq.2 (rfl : r.concs = r.concs)).mono
  intro f hf g hg he
  subst g
  refine ⟨rfl, ?_⟩
  change List.Forall₂ (EqE thy.equations thy.sig) (f.args.map (Term.subst σ)) ((f.args.map (Term.subst σ)).map (msrErase n))
  rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro t ht
  change EqE thy.equations thy.sig (t.subst σ) (msrErase n (t.subst σ))
  have ht' : Term.const (.fresh n) ∉ t.subTerms := by
    intro h
    have hn := msr_no_fresh r hr f (Multiset.mem_add.2 (Or.inr hf)) _ ((msr_arg_mem _ _).2 ⟨t, ht, h⟩)
    contradiction
  have hws := msr_subst_ws hσ.2 t (msr_sorted_rules r hr f hf t ht)
  have he : msrErase n (t.subst σ) = t.subst (msrErase n ∘ σ) := by
    rw [msr_erase_comm, msr_erase_fixed n t ht']
  have hw' := msr_erase_ws n thy.sig _ hws
  rw [he] at hw' ⊢
  exact msr_subst_local σ (msrErase n ∘ σ) t hws hw' (fun v hv => hvars f hf v ((msr_arg_mem _ _).2 ⟨t, ht, hv⟩))

abbrev hsS : Term := .const (.pub "server")
abbrev hsL : Term := .const (.fresh "server-key")
abbrev hsK : Term := .const (.fresh "session-key")
abbrev hsOne : Term := .const (.pub "1")
abbrev hsPk : Term := .app ⟨"pk", 1⟩ [hsL]
abbrev hsPlain : Term := .app ⟨"pair", 2⟩ [hsOne, hsK]
abbrev hsReq : Term := .app ⟨"aenc", 2⟩ [hsPlain, hsPk]
abbrev hsHash (t : Term) : Term := .app ⟨"h", 1⟩ [t]
abbrev hsDec : Term := .app ⟨"adec", 2⟩ [hsReq, hsL]
abbrev hsProj (f : String) : Term := .app ⟨f, 1⟩ [hsDec]
abbrev hsFact (name : String) (args : List Term) (pers : Bool := false) : Fact := ⟨⟨name, pers, args.length⟩, args⟩
abbrev hsBase : List Fact := [hsFact "Ltk" [hsS, hsL] true, hsFact "Pk" [hsS, hsPk] true]
abbrev hsCli : Fact := hsFact "Client_1" [hsS, hsK]
abbrev hsEq : Fact := hsFact "Eq" [hsOne, hsOne]
abbrev hsAns : Fact := hsFact "AnswerRequest" [hsS, hsK]
abbrev hsSess : Fact := hsFact "SessKeyC" [hsS, hsK]
abbrev hsB : List Fact := hsBase ++ [hsCli, kFact hsReq]
abbrev hsSS : List Fact := hsB ++ [kFact (hsHash hsK)]
def hsTrace : List (List Fact) := [[], [], [], [], [], [kFact hsReq], [hsEq, hsAns], [], [kFact (hsHash hsK)], [hsSess]]

theorem hs_prefix : Run thy.equations thy.sig thy.protocol (hsB ++ [hsFact "In" [hsReq]]) [[], [], [], [], [], [kFact hsReq]] [hsK, hsL] := by
  have r1 : Run thy.equations thy.sig thy.protocol [frFact hsL] [[]] [hsL] := Run.freshValue "server-key" Run.nil (by simp)
  have r2 : Run thy.equations thy.sig thy.protocol hsBase [[], []] [hsL] := by
    refine Run.step_exact rule_Register_pk (Subst.ofList [(⟨"A", .pub⟩, hsS), (⟨"ltk", .fresh⟩, hsL)]) [] r1 (Theory.mem_allRules_of_mem (by simp [thy])) (Subst.valuation_ofList _ (by simp)) (by decide) ?_ rfl rfl
    simp [rule_Register_pk, frFact]
  have r3 : Run thy.equations thy.sig thy.protocol (hsBase ++ [frFact hsK]) [[], [], []] [hsK, hsL] := Run.freshValue "session-key" r2 (by decide)
  have r4 : Run thy.equations thy.sig thy.protocol (hsBase ++ [hsCli, hsFact "Out" [hsReq]]) [[], [], [], []] [hsK, hsL] := by
    refine Run.step_exact rule_Client_1 (Subst.ofList [(⟨"S", .pub⟩, hsS), (⟨"k", .fresh⟩, hsK), (⟨"pkS", .msg⟩, hsPk)]) hsBase r3 (Theory.mem_allRules_of_mem (by simp [thy])) (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted])) (by decide) ?_ rfl rfl
    intro p hp hpP
    simp only [rule_Client_1, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · cases hpP
    · decide
  have r5 : Run thy.equations thy.sig thy.protocol hsB [[], [], [], [], []] [hsK, hsL] := by
    refine Run.step_exact MD.out (Subst.ofList [(⟨"x.0", .msg⟩, hsReq)]) (hsBase ++ [hsCli]) r4 (Theory.md_mem_allRules (MD.out_mem _)) (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted])) (by decide) ?_ rfl rfl
    simp [MD.out]
  refine Run.step_exact MD.inn (Subst.ofList [(⟨"x.0", .msg⟩, hsReq)]) hsB r5 (Theory.md_mem_allRules (MD.inn_mem _)) (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted])) (by decide) ?_ rfl rfl
  intro p hp _
  simp only [MD.inn, Multiset.mem_singleton] at hp
  subst p
  decide

theorem hs_projection : (EqE thy.equations thy.sig (hsProj "fst") hsOne) ∧ (EqE thy.equations thy.sig (hsProj "snd") hsK) := by
  let p (f : String) : Equation := ⟨.app ⟨f, 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨if f = "fst" then "x.1" else "x.2", .msg⟩⟩
  let d : Equation := ⟨.app ⟨"adec", 2⟩ [.app ⟨"aenc", 2⟩ [.var ⟨"m", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"k", .msg⟩]], .var ⟨"k", .msg⟩], .var ⟨"m", .msg⟩⟩
  have hd : EqE thy.equations thy.sig hsDec hsPlain := by
    exact EqE.ax d (Subst.ofList [(⟨"m", .msg⟩, hsPlain), (⟨"k", .msg⟩, hsL)]) (by simp [thy, d]) (by simp [d, thy, Equation.wellSorted, Term.wellSorted]) (Subst.wellSorted_ofList _ (by simp [thy, Term.wellSorted]))
  refine ⟨?_, ?_⟩
  · refine EqE.trans (EqE.app ⟨"fst", 1⟩ (.cons hd .nil) (by simp [thy, Term.wellSorted]) (by simp [thy, Term.wellSorted])) ?_
    exact EqE.ax (p "fst") (Subst.ofList [(⟨"x.1", .msg⟩, hsOne), (⟨"x.2", .msg⟩, hsK)]) (by simp [thy, p]) (by simp [thy, p, Equation.wellSorted, Term.wellSorted]) (Subst.wellSorted_ofList _ (by simp))
  · refine EqE.trans (EqE.app ⟨"snd", 1⟩ (.cons hd .nil) (by simp [thy, Term.wellSorted]) (by simp [thy, Term.wellSorted])) ?_
    exact EqE.ax (p "snd") (Subst.ofList [(⟨"x.1", .msg⟩, hsOne), (⟨"x.2", .msg⟩, hsK)]) (by simp [thy, p]) (by simp [thy, p, Equation.wellSorted, Term.wellSorted]) (Subst.wellSorted_ofList _ (by simp))

theorem hs_action_cases : ∀ {acts : List Fact} {n : Nat} {f : Fact}, hsTrace[n]? = some acts → f ∈ acts → f = kFact hsReq ∨ f = hsEq ∨ f = hsAns ∨ f = kFact (hsHash hsK) ∨ f = hsSess := by
  intro acts n f hn hf
  have hm := List.mem_of_getElem? hn
  simp only [hsTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  rcases hf with rfl | rfl <;> simp

theorem hs_run : Run thy.equations thy.sig thy.protocol (hsBase ++ [kFact hsReq, kFact (hsHash hsK)]) hsTrace [hsK, hsL] := by
  let ρ : Rule := ⟨"Serv_1", ([hsFact "Ltk" [hsS, hsL] true, hsFact "In" [hsReq]] : List Fact), ([hsEq, hsAns] : List Fact), ([hsFact "Out" [hsHash hsK]] : List Fact)⟩
  let σ := Subst.ofList [(⟨"S", .pub⟩, hsS), (⟨"ltkS", .fresh⟩, hsL), (⟨"request", .msg⟩, hsReq)]
  have r7 : Run thy.equations thy.sig thy.protocol (hsB ++ [hsFact "Out" [hsHash hsK]]) [[], [], [], [], [], [kFact hsReq], [hsEq, hsAns]] [hsK, hsL] := by
    refine Run.step_modE rule_Serv_1 σ ρ hsB hs_prefix (Theory.mem_allRules_of_mem (by simp [thy])) (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted])) ?_ (by decide) ?_ rfl rfl
    · refine ⟨rfl, FactMultiset.EqE.refl _ _ _, ?_, ?_⟩
      · exact FactMultiset.EqE.of_forall2 (.cons ⟨rfl, .cons hs_projection.1.symm (.cons (.refl _) .nil)⟩ (.cons ⟨rfl, .cons (.refl _) (.cons hs_projection.2.symm .nil)⟩ .nil))
      · refine FactMultiset.EqE.of_forall2 (.cons ⟨rfl, .cons ?_ .nil⟩ .nil)
        have hh : EqE thy.equations thy.sig (hsHash hsK) (hsHash (hsProj "snd")) :=
          EqE.app ⟨"h", 1⟩ (.cons hs_projection.2.symm .nil) (by simp [thy, Term.wellSorted]) (by simp [thy, Term.wellSorted])
        exact hh
    · intro p hp hpP
      simp only [ρ, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · decide
      · cases hpP
  have r8 : Run thy.equations thy.sig thy.protocol hsSS [[], [], [], [], [], [kFact hsReq], [hsEq, hsAns], []] [hsK, hsL] := by
    refine Run.step_exact MD.out (Subst.ofList [(⟨"x.0", .msg⟩, hsHash hsK)]) hsB r7 (Theory.md_mem_allRules (MD.out_mem _)) (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted, hsHash])) (by decide) ?_ rfl rfl
    simp [MD.out]
  have r9 : Run thy.equations thy.sig thy.protocol (hsSS ++ [hsFact "In" [hsHash hsK]]) [[], [], [], [], [], [kFact hsReq], [hsEq, hsAns], [], [kFact (hsHash hsK)]] [hsK, hsL] := by
    refine Run.step_exact MD.inn (Subst.ofList [(⟨"x.0", .msg⟩, hsHash hsK)]) hsSS r8 (Theory.md_mem_allRules (MD.inn_mem _)) (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted, hsHash])) (by decide) ?_ rfl rfl
    intro p hp _
    simp only [MD.inn, Multiset.mem_singleton] at hp
    subst p
    decide
  refine Run.step_exact rule_Client_2 (Subst.ofList [(⟨"S", .msg⟩, hsS), (⟨"k", .msg⟩, hsK)]) (hsBase ++ [kFact hsReq, kFact (hsHash hsK)]) r9 (Theory.mem_allRules_of_mem (by simp [thy])) (Subst.valuation_ofList _ (by simp)) (by decide) ?_ rfl rfl
  intro p hp hpP
  simp only [rule_Client_2, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> cases hpP

abbrev secF (n : String) : Term := .const (.fresh n)
abbrev secPk (t : Term) : Term := .app ⟨"pk", 1⟩ [t]
abbrev secPair (t u : Term) : Term := .app ⟨"pair", 2⟩ [t,u]
abbrev secEnc (t u : Term) : Term := .app ⟨"aenc", 2⟩ [t,u]
abbrev secDec (t u : Term) : Term := .app ⟨"adec", 2⟩ [t,u]
abbrev secFst (t : Term) : Term := .app ⟨"fst", 1⟩ [t]
abbrev secSnd (t : Term) : Term := .app ⟨"snd", 1⟩ [t]

def secNFfn (f : FunctionSymbol) (xs : List Term) : Term :=
  match f, xs with
  | ⟨"fst", 1⟩, [.app ⟨"pair", 2⟩ [x, _]] => x
  | ⟨"snd", 1⟩, [.app ⟨"pair", 2⟩ [_, y]] => y
  | ⟨"adec", 2⟩, [.app ⟨"aenc", 2⟩ [x, .app ⟨"pk", 1⟩ [k]], l] =>
      if k = l then x else .app f xs
  | _, _ => .app f xs

def secModel : Model := ⟨Term, Term.const, secNFfn⟩
abbrev secNF : Term → Term := secModel.eval Term.var
abbrev secE := EqE thy.equations thy.sig

inductive SecRole where
  | unused | exposed | server | session
  deriving DecidableEq
abbrev SecAlloc := String → SecRole
def secExt (a b : SecAlloc) : Prop := ∀ n, a n ≠ .unused → b n = a n

inductive SecSafe (a : SecAlloc) : Term → Prop where
  | pub (n : String) : SecSafe a (.const (.pub n))
  | fresh (n : String) : a n = .exposed → SecSafe a (secF n)
  | pk (t : Term) : SecSafe a (secPk t)
  | hash (t : Term) : SecSafe a (hsHash t)
  | pair {t u} : SecSafe a t → SecSafe a u → SecSafe a (secPair t u)
  | enc {t u} : SecSafe a t → SecSafe a u → SecSafe a (secEnc t u)
  | guard (t : Term) (n : String) : a n = .server → SecSafe a (secEnc t (secPk (secF n)))
  | dec {t u} : SecSafe a t → SecSafe a u → SecSafe a (secDec t u)
  | fst {t} : SecSafe a t → SecSafe a (secFst t)
  | snd {t} : SecSafe a t → SecSafe a (secSnd t)

def secTag (s : Term) (t : Term) : Term × Prop := (secNF t, secE t s)

def secGood (s : Term) (a : SecAlloc) (f : Fact) : Prop :=
  match f.symbol.name, f.args.map (secTag s) with
  | "K", [t] | "In", [t] | "Out", [t] => SecSafe a t.1
  | "Ltk", [u,t] => ∃ n, t.1 = secF n ∧ (u.2 → a n = .server) ∧ (¬u.2 → a n = .exposed)
  | "Pk", [u,t] => ∃ n, t.1 = secPk (secF n) ∧ (u.2 → a n = .server) ∧ (¬u.2 → a n = .exposed)
  | "Client_1", [u,t] | "SessKeyC", [u,t] => u.2 → ∃ n, t.1 = secF n ∧ a n = .session
  | _, _ => True

def secNoReveal (s : Term) (tr : List (List Fact)) : Prop :=
  ∀ acts ∈ tr, ∀ f ∈ acts, ¬ Fact.EqE thy.equations thy.sig (hsFact "LtkReveal" [s]) f

def secFrInv (a : SecAlloc) (S : List Fact) (ns : List Term) : Prop :=
  (∀ f ∈ S, f.symbol.name = "Fr" → ∃ n, f = frFact (secF n) ∧ secF n ∈ ns ∧ a n = .unused) ∧
  ∀ n, Multiset.count (frFact (secF n)) (S : Multiset Fact) ≤ 1

def secInv (s : Term) (a : SecAlloc) (S : List Fact) (tr : List (List Fact)) (ns : List Term) : Prop :=
  secFrInv a S ns ∧ (∀ f ∈ S, secGood s a f) ∧ ∀ acts ∈ tr, ∀ f ∈ acts, secGood s a f

theorem sec_fresh_value : ∀ {σ : Subst} {x : String}, σ.valuation thy.sig → ∃ n, σ ⟨x, .fresh⟩ = secF n := by
  intro σ x h
  have hg := h.1 ⟨x, .fresh⟩
  have hs := (h.2 ⟨x, .fresh⟩).2
  cases hv : σ ⟨x, .fresh⟩ with
  | var => simp_all
  | app => simp_all [TSort.subsort]
  | const c => cases c <;> simp_all [TSort.subsort]

theorem sec_safe_ext : ∀ {a b : SecAlloc} {t : Term}, secExt a b → SecSafe a t → SecSafe b t := by
  intro a b t h ht
  induction ht with
  | pub n => exact .pub n
  | fresh n hn => exact .fresh n ((h n (by simp [hn])).trans hn)
  | pk t => exact .pk t
  | hash t => exact .hash t
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | enc _ _ ih1 ih2 => exact .enc ih1 ih2
  | guard t n hn => exact .guard t n ((h n (by simp [hn])).trans hn)
  | dec _ _ ih1 ih2 => exact .dec ih1 ih2
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih

theorem sec_good_ext : ∀ {s : Term} {a b : SecAlloc} {f : Fact}, secExt a b → secGood s a f → secGood s b f := by
  intro s a b f he hg
  unfold secGood at hg ⊢
  split at hg <;> try simp_all only []
  all_goals first
    | exact sec_safe_ext he hg
    | obtain ⟨n, hn, ht, hf⟩ := hg; exact ⟨n, hn, fun hu => (he n (by simp [ht hu])).trans (ht hu), fun hu => (he n (by simp [hf hu])).trans (hf hu)⟩
    | intro hu; obtain ⟨n,hn,hr⟩ := hg hu; exact ⟨n,hn,(he n (by simp [hr])).trans hr⟩
    | trivial

theorem sec_decrypt_safe : ∀ {a : SecAlloc} {t k : Term}, SecSafe a (secEnc t (secPk k)) → SecSafe a k → SecSafe a t := by
  intro a t k h hk
  generalize hx : secEnc t (secPk k) = v at h
  cases h <;> simp at hx
  case enc => obtain ⟨rfl,rfl⟩ := hx; assumption
  case guard t' n hn =>
    obtain ⟨rfl,rfl⟩ := hx
    cases hk with | fresh n hn' => rw [hn] at hn'; contradiction

theorem sec_pair_inv : ∀ {a : SecAlloc} {x y : Term}, SecSafe a (secPair x y) → SecSafe a x ∧ SecSafe a y := by
  intro a x y h
  generalize hx : secPair x y = v at h
  cases h <;> simp at hx
  case pair => obtain ⟨rfl,rfl⟩ := hx; exact ⟨‹SecSafe _ _›,‹SecSafe _ _›⟩

theorem sec_pub_value : ∀ {σ : Subst} {x : String}, σ.valuation thy.sig → ∃ n, σ ⟨x, .pub⟩ = .const (.pub n) := by
  intro σ x h
  have hg := h.1 ⟨x, .pub⟩
  have hs := (h.2 ⟨x, .pub⟩).2
  cases hv : σ ⟨x, .pub⟩ with
  | var => simp_all
  | app => simp_all [TSort.subsort]
  | const c => cases c <;> simp_all [TSort.subsort]

theorem sec_model_ok : secModel.Satisfies thy.equations := by
  intro e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl
  · rfl
  · rfl
  · let p : Var → Term := ρ
    change (if p ⟨"k", .msg⟩ = p ⟨"k", .msg⟩ then p ⟨"m", .msg⟩ else secDec (secEnc (p ⟨"m", .msg⟩) (secPk (p ⟨"k", .msg⟩))) (p ⟨"k", .msg⟩)) = p ⟨"m", .msg⟩
    rw [if_pos rfl]

theorem sec_rule_cases : ∀ {r : Rule}, r ∈ thy.protocol → r = rule_Register_pk ∨ r = rule_Get_pk ∨ r = rule_Reveal_ltk ∨ r = rule_Client_1 ∨ r = rule_Client_2 ∨ r = rule_Serv_1 ∨ r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, r = MD.fn f := by
  intro r hr
  have h := Theory.mem_allRules.1 hr
  rcases h with h|h
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    tauto
  · rcases h with h | h | h | h | ⟨f,hf,he⟩ <;> tauto

theorem sec_app_safe : ∀ (a : SecAlloc) (f : FunctionSymbol) (xs : List Term), f ∈ thy.sig.symbols → xs.length = f.arity → (∀ t ∈ xs, SecSafe a t) → SecSafe a (secNFfn f xs) := by
  intro a f xs hf hl hs
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z,zs⟩⟩⟩ <;> simp_all only [List.length_nil, List.length_cons, FunctionSymbol.arity, Nat.succ.injEq, Nat.reduceEqDiff, Nat.add_eq_zero, and_false]
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  · exact .pair hs.1 hs.2
  · unfold secNFfn
    split <;> simp_all
    · exact (sec_pair_inv hs).1
    · exact .fst hs
  · unfold secNFfn
    split <;> simp_all
    · exact (sec_pair_inv hs).2
    · exact .snd hs
  · exact .hash x
  · exact .enc hs.1 hs.2
  · unfold secNFfn
    split <;> simp_all
    · split
      · rename_i he
        subst_vars
        exact sec_decrypt_safe hs.1 hs.2
      · exact .dec hs.1 hs.2
    · exact .dec hs.1 hs.2
  · exact .pk x

theorem sec_eval_app : ∀ (f : FunctionSymbol) (ts : List Term), secNF (.app f ts) = secNFfn f (ts.map secNF) := by
  intro f ts; exact Model.eval_app secModel Term.var f ts

theorem sec_alloc_update : ∀ (a : SecAlloc) (n : String) (z : SecRole), a n = .unused → secExt a (Function.update a n z) := by
  intro a n z ha i hi
  by_cases h : i = n
  · subst i; contradiction
  · exact upd_ne a z h

theorem sec_safe_fresh_inv : ∀ {a : SecAlloc} {n : String}, SecSafe a (secF n) → a n = .exposed := by
  intro a n h
  cases h with | fresh _ h => exact h

theorem sec_no_reveal_step : ∀ {s : Term} {tr : List (List Fact)} {acts : List Fact}, secNoReveal s (tr ++ [acts]) → secNoReveal s tr ∧ ∀ f ∈ acts, ¬ Fact.EqE thy.equations thy.sig (hsFact "LtkReveal" [s]) f := by
  intro s tr acts h
  exact ⟨fun l hl => h l (List.mem_append_left _ hl), h acts (by simp)⟩

theorem sec_good_eq : ∀ {s : Term} {a : SecAlloc} {f g : Fact}, Fact.EqE thy.equations thy.sig f g → secGood s a f = secGood s a g := by
  intro s a f g ⟨hh,ha⟩
  have aux : ∀ {xs ys : List Term}, List.Forall₂ secE xs ys → xs.map (secTag s) = ys.map (secTag s) := by
    intro xs ys h
    induction h with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨Prod.ext (Model.eval_sound sec_model_ok Term.var h) (propext ⟨fun he => .trans (.symm h) he, fun he => .trans h he⟩), ih⟩
  unfold secGood
  rw [hh, aux ha]

def secAllocInv (a : SecAlloc) (ns : List Term) : Prop := ∀ n, secF n ∉ ns → a n = .unused

def secRuleGood (s : Term) (a : SecAlloc) (r : Rule) : Prop :=
  (∀ p ∈ r.prems, secGood s a p) →
  (∀ n, frFact (secF n) ∈ r.prems → a n = .unused) →
  (∀ f ∈ r.acts, ¬ Fact.EqE thy.equations thy.sig (hsFact "LtkReveal" [s]) f) →
  ∃ b : SecAlloc, secExt a b ∧
    (∀ n, b n ≠ a n → frFact (secF n) ∈ r.prems) ∧
    (∀ f ∈ r.concs, secGood s b f) ∧ (∀ f ∈ r.acts, secGood s b f)

theorem sec_rg_reveal : ∀ (s : Term) (a : SecAlloc) (σ : Subst), secRuleGood s a (rule_Reveal_ltk.subst σ) := by
  intro s a σ hp hfr hr
  let u := σ ⟨"A", .msg⟩
  let t := σ ⟨"ltk", .msg⟩
  have hgood := hp (hsFact "Ltk" [u,t] true) (by simp [rule_Reveal_ltk, hsFact, Fact.subst, u,t])
  change (∃ n, secNF t = secF n ∧ (secE u s → a n = .server) ∧ (¬secE u s → a n = .exposed)) at hgood
  obtain ⟨n,hn,_,hex⟩ := hgood
  have hne : ¬secE u s := by
    intro he
    apply hr (hsFact "LtkReveal" [u]) (by simp [rule_Reveal_ltk, hsFact, Fact.subst, u])
    exact ⟨rfl, .cons he.symm .nil⟩
  refine ⟨a, fun _ _ => rfl, fun _ h => (h rfl).elim, ?_, ?_⟩
  · intro f hf
    simp [rule_Reveal_ltk] at hf
    subst f
    change SecSafe a (secNF t)
    rw [hn]
    exact .fresh n (hex hne)
  · intro f hf; simp [rule_Reveal_ltk] at hf; subst f; trivial

theorem sec_rg_register : ∀ (s : Term) (a : SecAlloc) (σ : Subst), σ.valuation thy.sig → secRuleGood s a (rule_Register_pk.subst σ) := by
  intro s a σ hv hp hfr hr
  obtain ⟨n, hn⟩ := sec_fresh_value (x := "ltk") hv
  let id := σ ⟨"A", .pub⟩
  classical
  let z : SecRole := if secE id s then .server else .exposed
  have hm : frFact (secF n) ∈ (rule_Register_pk.subst σ).prems := by simp [rule_Register_pk, Fact.subst, frFact, hn]
  let b := Function.update a n z
  refine ⟨b, sec_alloc_update a n z (hfr n hm), ?_, ?_, ?_⟩
  · intro i hi
    by_cases he : i = n
    · simpa [he] using hm
    · exact (hi (upd_ne a z he)).elim
  · intro f hf
    simp [rule_Register_pk, Multiset.mem_coe] at hf
    rcases hf with rfl | rfl
    · change ∃ m, secNF (σ ⟨"ltk", .fresh⟩) = secF m ∧ (secE id s → b m = .server) ∧ (¬secE id s → b m = .exposed)
      exact ⟨n, by rw [hn]; rfl, fun h => by simp [b,z,h], fun h => by simp [b,z,h]⟩
    · change ∃ m, secNF (secPk (σ ⟨"ltk", .fresh⟩)) = secPk (secF m) ∧ (secE id s → b m = .server) ∧ (¬secE id s → b m = .exposed)
      exact ⟨n, by rw [hn]; rfl, fun h => by simp [b,z,h], fun h => by simp [b,z,h]⟩
  · simp [rule_Register_pk]

theorem sec_rg_get : ∀ (s : Term) (a : SecAlloc) (σ : Subst), secRuleGood s a (rule_Get_pk.subst σ) := by
  intro s a σ hp hfr hr
  let u := σ ⟨"A", .msg⟩
  let t := σ ⟨"pk", .msg⟩
  have hgood := hp (hsFact "Pk" [u,t] true) (by simp [rule_Get_pk, hsFact, Fact.subst, u,t])
  change (∃ n, secNF t = secPk (secF n) ∧ (secE u s → a n = .server) ∧ (¬secE u s → a n = .exposed)) at hgood
  obtain ⟨n,hn,_,_⟩ := hgood
  refine ⟨a, fun _ _ => rfl, fun _ h => (h rfl).elim, ?_, by simp [rule_Get_pk]⟩
  intro f hf; simp [rule_Get_pk] at hf; subst f
  change SecSafe a (secNF t)
  rw [hn]; exact .pk _

theorem sec_rg_client2 : ∀ (s : Term) (a : SecAlloc) (σ : Subst), secRuleGood s a (rule_Client_2.subst σ) := by
  intro s a σ hp hfr hr
  let u := σ ⟨"S", .msg⟩
  let t := σ ⟨"k", .msg⟩
  refine ⟨a, fun _ _ => rfl, fun _ h => (h rfl).elim, by simp [rule_Client_2], ?_⟩
  intro f hf; simp [rule_Client_2] at hf; subst f
  exact hp (hsFact "Client_1" [u,t]) (by simp [rule_Client_2, hsFact, Fact.subst, u,t])

theorem sec_rg_serv : ∀ (s : Term) (a : SecAlloc) (σ : Subst), secRuleGood s a (rule_Serv_1.subst σ) := by
  intro s a σ hp hfr hr
  refine ⟨a, fun _ _ => rfl, fun _ h => (h rfl).elim, ?_, ?_⟩
  · intro f hf; simp [rule_Serv_1] at hf; subst f
    exact SecSafe.hash _
  · intro f hf; simp [rule_Serv_1] at hf; rcases hf with rfl | rfl <;> trivial

theorem sec_no_fr : ∀ {r : Rule}, r ∈ thy.protocol → ∀ f ∈ r.concs, f.symbol.name ≠ "Fr" := by
  intro r hr f hf
  rcases sec_rule_cases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
  all_goals simp [rule_Register_pk, rule_Get_pk, rule_Reveal_ltk, rule_Client_1, rule_Client_2, rule_Serv_1, MD.out, MD.inn, MD.fresh, MD.pub, MD.fn, kFact, Multiset.mem_coe] at hf
  all_goals (rcases hf with rfl | rfl) <;> change _ ≠ "Fr" <;> first | exact (by decide : "K" ≠ "Fr") | decide

theorem sec_rg_client1 : ∀ (s : Term) (a : SecAlloc) (σ : Subst), σ.valuation thy.sig → secRuleGood s a (rule_Client_1.subst σ) := by
  intro s a σ hv hp hfr hr
  obtain ⟨n, hn⟩ := sec_fresh_value (x := "k") hv
  let u := σ ⟨"S", .pub⟩
  let t := σ ⟨"pkS", .msg⟩
  have hpk := hp (hsFact "Pk" [u,t] true) (by simp [rule_Client_1, hsFact, Fact.subst, u,t])
  change (∃ m, secNF t = secPk (secF m) ∧ (secE u s → a m = .server) ∧ (¬secE u s → a m = .exposed)) at hpk
  obtain ⟨m,hm,hserv,_⟩ := hpk
  classical
  let z : SecRole := if secE u s then .session else .exposed
  let b := Function.update a n z
  have hmem : frFact (secF n) ∈ (rule_Client_1.subst σ).prems := by simp [rule_Client_1, Multiset.mem_coe, Fact.subst, frFact, hn]
  have he := sec_alloc_update a n z (hfr n hmem)
  refine ⟨b, he, ?_, ?_, by simp [rule_Client_1]⟩
  · intro i hi
    by_cases eq : i = n
    · simpa [eq] using hmem
    · exact (hi (upd_ne a z eq)).elim
  · intro f hf
    simp [rule_Client_1, Multiset.mem_coe] at hf
    rcases hf with rfl | rfl
    · change secE u s → ∃ j, secNF (σ ⟨"k", .fresh⟩) = secF j ∧ b j = .session
      intro hs; exact ⟨n, by rw [hn]; rfl, by simp [b,z,hs]⟩
    · change SecSafe b (secEnc (secPair (.const (.pub "1")) (secNF (σ ⟨"k", .fresh⟩))) (secNF t))
      rw [hm, hn]
      by_cases hs : secE u s
      · exact SecSafe.guard _ m ((he m (by simp [hserv hs])).trans (hserv hs))
      · exact SecSafe.enc (.pair (.pub "1") (.fresh n (by simp [b,z,hs]))) (.pk _)

theorem sec_rg_md_pub : ∀ (s : Term) (a : SecAlloc) (σ : Subst), σ.valuation thy.sig → secRuleGood s a (MD.pub.subst σ) := by
  intro s a σ hv hp hfr hr
  obtain ⟨n, hn⟩ := sec_pub_value (x := "x.0") hv
  refine ⟨a, fun _ _ => rfl, fun _ h => (h rfl).elim, ?_, by simp [MD.pub]⟩
  intro f hf; simp [MD.pub] at hf; subst f
  change SecSafe a (secNF (σ ⟨"x.0", .pub⟩))
  rw [hn]; exact SecSafe.pub n

theorem sec_rg_md_basic : ∀ (s : Term) (a : SecAlloc) (σ : Subst), (r = MD.out ∨ r = MD.inn) → secRuleGood s a (r.subst σ) := by
  intro s a σ h
  rcases h with rfl | rfl <;> intro hp hfr hr
  · have h := hp (hsFact "Out" [σ ⟨"x.0", .msg⟩]) (by simp [MD.out, MD.x, hsFact, Fact.subst] <;> rfl)
    refine ⟨a, fun _ _ => rfl, fun _ h => (h rfl).elim, ?_, by simp [MD.out]⟩
    intro f hf; simp [MD.out] at hf; subst f; exact h
  · have h := hp (kFact (σ ⟨"x.0", .msg⟩)) (by simp [MD.inn, MD.x, kFact, Fact.subst] <;> rfl)
    refine ⟨a, fun _ _ => rfl, fun _ h => (h rfl).elim, ?_, ?_⟩
    · intro f hf; simp [MD.inn] at hf; subst f; exact h
    · intro f hf; simp [MD.inn] at hf; subst f; exact h

theorem sec_rg_md_fresh : ∀ (s : Term) (a : SecAlloc) (σ : Subst), σ.valuation thy.sig → secRuleGood s a (MD.fresh.subst σ) := by
  intro s a σ hv hp hfr hr
  obtain ⟨n, hn⟩ := sec_fresh_value (x := "x.0") hv
  let b := Function.update a n SecRole.exposed
  have hm : frFact (secF n) ∈ (MD.fresh.subst σ).prems := by
    change frFact (secF n) ∈ {frFact (σ ⟨"x.0", .fresh⟩)}
    simp [hn]
  refine ⟨b, sec_alloc_update a n .exposed (hfr n hm), ?_, ?_, by simp [MD.fresh]⟩
  · intro i hi
    by_cases h : i = n
    · simpa [h] using hm
    · exact (hi (upd_ne a .exposed h)).elim
  · intro f hf; simp [MD.fresh] at hf; subst f
    change SecSafe b (secNF (σ ⟨"x.0", .fresh⟩))
    rw [hn]; exact SecSafe.fresh n (by simp [b])

theorem sec_inst_no_fr : ∀ {r ρ : Rule} {σ : Subst}, r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → ∀ f ∈ ρ.concs, f.symbol.name ≠ "Fr" := by
  intro r ρ σ hr he f hf
  obtain ⟨g,hg,heq⟩ := he.2.2.2.mem hf
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.1 hg
  rw [heq.1]
  exact sec_no_fr hr p hp

theorem sec_fr_prem : ∀ {S S' : List Fact} {ns : List Term} {a : SecAlloc} {ρ r : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → secFrInv a S ns → ρ.EqE thy.equations thy.sig r → ∀ n, frFact (secF n) ∈ r.prems → frFact (secF n) ∈ ρ.prems ∧ secF n ∈ ns ∧ a n = .unused := by
  intro S S' ns a ρ r hst hfr he n hn
  obtain ⟨p,hp,hep⟩ := he.2.1.symm.mem hn
  have hname : p.symbol.name = "Fr" := congrArg FactSymbol.name hep.1.symm
  obtain ⟨m,rfl,hmns,hm⟩ := hfr.1 p (hst.mem_prem hp) hname
  have heq : secE (secF n) (secF m) := by simpa [frFact] using hep.2
  have hnm : secF n = secF m := Model.eval_sound sec_model_ok Term.var heq
  have : n = m := by simpa using hnm
  subst m
  exact ⟨hp,hmns,hm⟩

theorem sec_count_step : ∀ {S S' : List Fact} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → (∀ f ∈ ρ.concs, f.symbol.name ≠ "Fr") → ∀ n, Multiset.count (frFact (secF n)) (S' : Multiset Fact) = Multiset.count (frFact (secF n)) (S : Multiset Fact) - Multiset.count (frFact (secF n)) (lfacts ρ.prems) := by
  intro S S' ρ hst hn n
  obtain ⟨_,_,_,_,_,hs,_,_⟩ := hst
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hs
  have hc : Multiset.count (frFact (secF n)) ρ.concs = 0 := Multiset.count_eq_zero.2 (fun hm => hn _ hm rfl)
  rw [hs, Multiset.count_add, Multiset.count_sub, hc, Nat.add_zero]

theorem sec_commit_fr : ∀ {S S' : List Fact} {ns : List Term} {ρ : Rule} {a b : SecAlloc}, LStep thy.equations thy.sig thy.protocol S ρ S' → secFrInv a S ns → secAllocInv a ns → (∀ f ∈ ρ.concs, f.symbol.name ≠ "Fr") → (∀ n, b n ≠ a n → frFact (secF n) ∈ ρ.prems ∧ secF n ∈ ns) → secFrInv b S' ns ∧ secAllocInv b ns := by
  intro S S' ns ρ a b hst hfr ha hnc hchg
  have hcount := sec_count_step hst hnc
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f hf hname
    rcases hst.mem_succ hf with hold | hnew
    · obtain ⟨n,rfl,hn,hu⟩ := hfr.1 f hold hname
      refine ⟨n,rfl,hn,?_⟩
      by_cases he : b n = a n
      · exact he.trans hu
      · have hmem := (hchg n he).1
        have hlin : frFact (secF n) ∈ lfacts ρ.prems := Multiset.mem_filter.2 ⟨hmem,rfl⟩
        have hpos := Multiset.count_pos.2 hlin
        have hpos' := Multiset.count_pos.2 (Multiset.mem_coe.2 hf)
        have hle := hfr.2 n
        have hh := hcount n
        omega
    · exact (hnc f hnew hname).elim
  · intro n
    rw [hcount]
    exact (Nat.sub_le ..).trans (hfr.2 n)
  · intro n hn
    have h : b n = a n := by
      by_contra he
      exact hn (hchg n he).2
    exact h.trans (ha n hn)

theorem sec_fresh_data : ∀ {ρ : Rule} {S S' : List Fact} {x : Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → NewFresh (S : Multiset Fact) (S' : Multiset Fact) x → ∃ n, x = secF n ∧ ρ.acts = 0 ∧ (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (secF n)} := by
  intro ρ S S' x hst hx
  have hdata := hst
  obtain ⟨r,⟨r₀,hr,σ,hσ,rfl⟩,_,he,hfr,hs,_,_⟩ := hdata
  rcases (Set.mem_union _ _ _).1 hr with hr | hr
  · exact ((hst.not_newFresh (sec_inst_no_fr hr he)) x hx).elim
  · rw [Set.mem_singleton_iff] at hr; subst r₀
    have eq := hfr ⟨freshRule, rfl, σ, hσ, rfl⟩
    subst ρ
    obtain ⟨n,hn⟩ := sec_fresh_value (x := "x") hσ
    have key : freshRule.subst σ = ⟨"Fresh", 0, 0, {frFact (secF n)}⟩ := by simp [freshRule, Rule.subst, frFact, Fact.subst, hn]
    rw [key] at hs
    have hstate : (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (secF n)} := by simpa [lfacts] using hs
    rw [newFresh_iff, hstate, Multiset.add_comm, Multiset.add_sub_cancel_right] at hx
    refine ⟨n, ?_, by rw [key], hstate⟩
    simpa [frFact] using hx.symm

theorem sec_rg_md_fn : ∀ (s : Term) (a : SecAlloc) (σ : Subst) (g : FunctionSymbol), g ∈ thy.sig.symbols → secRuleGood s a ((MD.fn g).subst σ) := by
  intro s a σ g hg hp hfr hr
  refine ⟨a, fun _ _ => rfl, fun _ h => (h rfl).elim, ?_, by simp [MD.fn]⟩
  intro f hf; simp [MD.fn] at hf; subst f
  change SecSafe a (secNF (.app g (Term.substList σ (MD.args g.arity))))
  rw [Term.substList_eq_map', sec_eval_app]
  apply sec_app_safe a g _ hg
  · simp [MD.args]
  · intro t ht
    rcases List.mem_map.1 ht with ⟨u,hu,rfl⟩
    rcases List.mem_map.1 hu with ⟨v,hv,rfl⟩
    exact hp ((kFact v).subst σ) (by simp [MD.fn, Multiset.mem_map, Multiset.mem_coe]; exact ⟨v,hv,rfl⟩)

theorem sec_commit_good : ∀ {s : Term} {a b : SecAlloc} {S S' : List Fact} {tr : List (List Fact)} {acts : List Fact} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = (acts : Multiset Fact) → secExt a b → (∀ f ∈ S, secGood s a f) → (∀ as ∈ tr, ∀ f ∈ as, secGood s a f) → (∀ f ∈ ρ.concs, secGood s b f) → (∀ f ∈ ρ.acts, secGood s b f) → (∀ f ∈ S', secGood s b f) ∧ (∀ as ∈ tr ++ [acts], ∀ f ∈ as, secGood s b f) := by
  intro s a b S S' tr acts ρ hst hacts he hS htr hc hA
  constructor
  · intro f hf
    rcases hst.mem_succ hf with h|h
    · exact sec_good_ext he (hS f h)
    · exact hc f h
  · intro as has f hf
    rcases List.mem_append.1 has with h|h
    · exact sec_good_ext he (htr as h f hf)
    · obtain rfl := List.mem_singleton.1 h
      exact hA f (hacts ▸ Multiset.mem_coe.2 hf)

theorem sec_fresh_commit : ∀ {s : Term} {a : SecAlloc} {S S' : List Fact} {tr : List (List Fact)} {ns : List Term} {n : String}, secInv s a S tr ns → secAllocInv a ns → secF n ∉ ns → (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (secF n)} → secInv s a S' (tr ++ [[]]) (secF n :: ns) ∧ secAllocInv a (secF n :: ns) := by
  intro s a S S' tr ns n ⟨⟨hshape,hcount⟩,hS,htr⟩ halloc hn hs
  have hsplit : ∀ f ∈ S', f ∈ S ∨ f = frFact (secF n) := by
    intro f hf
    have hm := Multiset.mem_coe.2 hf
    rw [hs, Multiset.mem_add, Multiset.mem_singleton] at hm
    exact hm.imp Multiset.mem_coe.1 id
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro f hf hname
    rcases hsplit f hf with h | rfl
    · obtain ⟨m,rfl,hm,hrole⟩ := hshape f h hname
      exact ⟨m,rfl,List.mem_cons_of_mem _ hm,hrole⟩
    · exact ⟨n,rfl,by simp,halloc n hn⟩
  · intro m
    rw [hs, Multiset.count_add, Multiset.count_singleton]
    split
    · rename_i he
      have hmn : m = n := by simpa [frFact] using he
      subst m
      have hz : Multiset.count (frFact (secF n)) (S : Multiset Fact) = 0 := by
        apply Multiset.count_eq_zero.2
        intro hm
        obtain ⟨i,hi,hin,_⟩ := hshape _ (Multiset.mem_coe.1 hm) rfl
        have eq : n = i := by simpa [frFact] using hi
        subst i
        exact hn hin
      omega
    · simpa using hcount m
  · intro f hf
    rcases hsplit f hf with h | rfl
    · exact hS f h
    · trivial
  · intro as has f hf
    rcases List.mem_append.1 has with h|h
    · exact htr as h f hf
    · obtain rfl := List.mem_singleton.1 h; simp at hf
  · intro m hm
    exact halloc m (fun he => hm (List.mem_cons_of_mem _ he))

theorem sec_nonfresh_data : ∀ {S S' : List Fact} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → (∀ x, ¬ NewFresh (S : Multiset Fact) (S' : Multiset Fact) x) → ∃ r ∈ thy.protocol, ∃ σ : Subst, σ.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst σ) := by
  intro S S' ρ hst hnf
  obtain ⟨r,⟨r₀,hr,σ,hσ,rfl⟩,_,he,hfr,hs,_,_⟩ := hst
  rcases (Set.mem_union _ _ _).1 hr with hr | hr
  · exact ⟨r₀,hr,σ,hσ,he⟩
  · rw [Set.mem_singleton_iff] at hr; subst r₀
    have eq := hfr ⟨freshRule,rfl,σ,hσ,rfl⟩
    subst ρ
    have hstate : (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (σ ⟨"x", .fresh⟩)} := by
      simpa [freshRule, Rule.subst, lfacts, Fact.subst, frFact] using hs
    apply (hnf (σ ⟨"x", .fresh⟩) ?_).elim
    rw [newFresh_iff, hstate, Multiset.add_comm, Multiset.add_sub_cancel_right]

theorem sec_good_contradiction : ∀ {s k : Term} {a : SecAlloc}, secGood s a (hsFact "SessKeyC" [s,k]) → secGood s a (kFact k) → False := by
  intro s k a hc hk
  change secE s s → ∃ n, secNF k = secF n ∧ a n = .session at hc
  obtain ⟨n,hn,ha⟩ := hc (.refl s)
  change SecSafe a (secNF k) at hk
  rw [hn] at hk
  have he := sec_safe_fresh_inv hk
  rw [ha] at he
  contradiction

theorem sec_rg_protocol : ∀ {r : Rule} {σ : Subst}, r ∈ thy.protocol → σ.valuation thy.sig → ∀ s a, secRuleGood s a (r.subst σ) := by
  intro r σ hr hσ s a
  rcases sec_rule_cases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
  · exact sec_rg_register s a σ hσ
  · exact sec_rg_get s a σ
  · exact sec_rg_reveal s a σ
  · exact sec_rg_client1 s a σ hσ
  · exact sec_rg_client2 s a σ
  · exact sec_rg_serv s a σ
  · exact sec_rg_md_basic s a σ (.inl rfl)
  · exact sec_rg_md_basic s a σ (.inr rfl)
  · exact sec_rg_md_fresh s a σ hσ
  · exact sec_rg_md_pub s a σ hσ
  · exact sec_rg_md_fn s a σ g hg

theorem sec_act_member : ∀ {tr : List (List Fact)} {f : Fact} {i : String} {θ : Valuation thy.sig}, (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists tr) θ → ∃ acts ∈ tr, ∃ g ∈ acts, Fact.EqE thy.equations thy.sig (f.subst θ.1) g := by
  intro tr f i θ h
  obtain ⟨n,_,as,hn,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
  exact ⟨as, List.mem_of_getElem? hn, g, hg, he⟩

theorem sec_regular_step : ∀ {s : Term} {a : SecAlloc} {S S' : List Fact} {tr : List (List Fact)} {ns : List Term} {ρ : Rule} {acts : List Fact}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (S' : Multiset Fact) x) → secInv s a S tr ns → secAllocInv a ns → (∀ f ∈ acts, ¬ Fact.EqE thy.equations thy.sig (hsFact "LtkReveal" [s]) f) → ∃ b, secInv s b S' (tr ++ [acts]) ns ∧ secAllocInv b ns := by
  intro s a S S' tr ns ρ acts hst hacts hnf ⟨hfr,hS,htr⟩ halloc hnr
  obtain ⟨r,hr,σ,hσ,he⟩ := sec_nonfresh_data hst hnf
  have hp : ∀ p ∈ (r.subst σ).prems, secGood s a p := by
    intro p h
    obtain ⟨g,hg,hpg⟩ := he.2.1.symm.mem h
    rw [sec_good_eq hpg]
    exact hS g (hst.mem_prem hg)
  have hf := sec_fr_prem hst hfr he
  have hnr' : ∀ f ∈ (r.subst σ).acts, ¬ Fact.EqE thy.equations thy.sig (hsFact "LtkReveal" [s]) f := by
    intro f hm h
    obtain ⟨g,hg,hfg⟩ := he.2.2.1.symm.mem hm
    rw [hacts] at hg
    exact hnr g (Multiset.mem_coe.1 hg) (h.trans hfg)
  obtain ⟨b,hext,hchg,hC,hA⟩ := sec_rg_protocol hr hσ s a hp (fun n hn => (hf n hn).2.2) hnr'
  have hc : ∀ f ∈ ρ.concs, secGood s b f := by
    intro f hm
    obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem hm
    rw [sec_good_eq hfg]; exact hC g hg
  have ha : ∀ f ∈ ρ.acts, secGood s b f := by
    intro f hm
    obtain ⟨g,hg,hfg⟩ := he.2.2.1.mem hm
    rw [sec_good_eq hfg]; exact hA g hg
  obtain ⟨hfr',halloc'⟩ := sec_commit_fr hst hfr halloc (sec_inst_no_fr hr he) (fun n hn => ⟨(hf n (hchg n hn)).1, (hf n (hchg n hn)).2.1⟩)
  exact ⟨b, ⟨hfr', sec_commit_good hst hacts hext hS htr hc ha⟩, halloc'⟩

theorem sec_reveal_member : ∀ {tr : List (List Fact)} {s : Term} {θ : Valuation thy.sig}, θ.1 ⟨"S", .msg⟩ = s → (¬ ∃ u : Dom thy.sig .temp, (Formula.act (hsFact "LtkReveal" [.var ⟨"S", .msg⟩]) "r").sat thy.equations thy.sig (Trace.ofLists tr) (θ.upd ⟨"r",.temp⟩ u)) → secNoReveal s tr := by
  intro tr s θ hs hn as has f hf he
  obtain ⟨n,hidx⟩ := List.mem_iff_getElem?.1 has
  let u : Dom thy.sig .temp := ⟨tp (n + 1), ⟨_,rfl⟩, by simp [tp]⟩
  apply hn
  refine ⟨u, (Formula.sat_act _ _ _ _ _ _).2 ⟨n, ?_, as,hidx,f,hf,?_⟩⟩
  · simp [u]
  · simpa [hsFact, Fact.subst, hs] using he

theorem sec_run_inv : ∀ {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ s, secNoReveal s tr → ∃ a, secInv s a S tr ns ∧ secAllocInv a ns := by
  intro S tr ns h
  induction h with
  | nil =>
    intro s hn
    refine ⟨fun _ => .unused, ⟨⟨by simp, by simp⟩, by simp, by simp⟩, fun _ _ => rfl⟩
  | step acts h hst hacts hnf ih =>
    intro s hn
    obtain ⟨hn₁,hn₂⟩ := sec_no_reveal_step hn
    obtain ⟨a,ha,halloc⟩ := ih s hn₁
    exact sec_regular_step hst hacts hnf ha halloc hn₂
  | fresh acts x h hst hacts hx hnx ih =>
    intro s hn
    obtain ⟨hn₁,_⟩ := sec_no_reveal_step hn
    obtain ⟨a,ha,halloc⟩ := ih s hn₁
    obtain ⟨n,rfl,hzero,hstate⟩ := sec_fresh_data hst hx
    have hempty : acts = [] := (Multiset.coe_eq_zero acts).1 (hacts.symm.trans hzero)
    subst acts
    exact ⟨a, sec_fresh_commit ha halloc hnx hstate⟩

inductive AuthSafe (key : Term) (a : SecAlloc) : Term → Prop where
  | pub (n : String) : AuthSafe key a (.const (.pub n))
  | fresh (n : String) : a n = .exposed → AuthSafe key a (secF n)
  | pk (t : Term) : AuthSafe key a (secPk t)
  | hash (t : Term) : t ≠ key → AuthSafe key a (hsHash t)
  | pair {t u} : AuthSafe key a t → AuthSafe key a u → AuthSafe key a (secPair t u)
  | enc {t u} : AuthSafe key a t → AuthSafe key a u → AuthSafe key a (secEnc t u)
  | guard (t : Term) (n : String) : a n = .server → AuthSafe key a (secEnc t (secPk (secF n)))
  | dec {t u} : AuthSafe key a t → AuthSafe key a u → AuthSafe key a (secDec t u)
  | fst {t} : AuthSafe key a t → AuthSafe key a (secFst t)
  | snd {t} : AuthSafe key a t → AuthSafe key a (secSnd t)

def authGood (k : Term) (a : SecAlloc) (f : Fact) : Prop :=
  match f.symbol.name, f.args.map secNF with
  | "K", [t] | "In", [t] | "Out", [t] => AuthSafe k a t
  | _, _ => True

def authNoAnswer (s k : Term) (tr : List (List Fact)) : Prop :=
  ∀ acts ∈ tr, ∀ f ∈ acts, ¬ Fact.EqE thy.equations thy.sig (hsFact "AnswerRequest" [s,k]) f

def authInv (s : Term) (a : SecAlloc) (S : List Fact) (tr : List (List Fact)) : Prop :=
  ∀ k, k.wellSorted thy.sig → ¬ SecSafe a (secNF k) → authNoAnswer s k tr → ∀ f ∈ S, authGood (secNF k) a f

theorem auth_safe_ext : ∀ {k : Term} {a b : SecAlloc} {t : Term}, secExt a b → AuthSafe k a t → AuthSafe k b t := by
  intro k a b t h ht
  induction ht with
  | pub n => exact .pub n
  | fresh n hn => exact .fresh n ((h n (by simp [hn])).trans hn)
  | pk t => exact .pk t
  | hash t hn => exact .hash t hn
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | enc _ _ ih1 ih2 => exact .enc ih1 ih2
  | guard t n hn => exact .guard t n ((h n (by simp [hn])).trans hn)
  | dec _ _ ih1 ih2 => exact .dec ih1 ih2
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih

theorem auth_safe_base : ∀ {k : Term} {a : SecAlloc} {t : Term}, AuthSafe k a t → SecSafe a t := by
  intro k a t h
  induction h with
  | pub n => exact .pub n
  | fresh n hn => exact .fresh n hn
  | pk t => exact .pk t
  | hash t _ => exact .hash t
  | pair _ _ ih1 ih2 => exact .pair ih1 ih2
  | enc _ _ ih1 ih2 => exact .enc ih1 ih2
  | guard t n hn => exact .guard t n hn
  | dec _ _ ih1 ih2 => exact .dec ih1 ih2
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih

theorem auth_pair_inv : ∀ {k : Term} {a : SecAlloc} {x y : Term}, AuthSafe k a (secPair x y) → AuthSafe k a x ∧ AuthSafe k a y := by
  intro k a x y h
  generalize hx : secPair x y = v at h
  cases h <;> simp at hx
  case pair => obtain ⟨rfl,rfl⟩ := hx; exact ⟨‹AuthSafe _ _ _›,‹AuthSafe _ _ _›⟩

theorem auth_no_hash : ∀ {k : Term} {a : SecAlloc}, ¬ AuthSafe k a (hsHash k) := by
  intro k a h
  generalize hx : hsHash k = v at h
  cases h <;> simp at hx
  case hash t hn => exact hn hx.symm

theorem auth_dec_inv : ∀ {key : Term} {a : SecAlloc} {t k : Term}, AuthSafe key a (secEnc t (secPk k)) → AuthSafe key a k → AuthSafe key a t := by
  intro key a t k h hk
  generalize hx : secEnc t (secPk k) = v at h
  cases h <;> simp at hx
  case enc => obtain ⟨rfl,rfl⟩ := hx; assumption
  case guard t' n hn =>
    obtain ⟨rfl,rfl⟩ := hx
    have he := sec_safe_fresh_inv (auth_safe_base hk)
    rw [hn] at he; contradiction

theorem auth_good_eq : ∀ {k : Term} {a : SecAlloc} {f g : Fact}, Fact.EqE thy.equations thy.sig f g → authGood k a f = authGood k a g := by
  intro k a f g ⟨hs,ha⟩
  have aux : ∀ {xs ys : List Term}, List.Forall₂ secE xs ys → xs.map secNF = ys.map secNF := by
    intro xs ys h
    induction h with
    | nil => rfl
    | cons h _ ih => simp only [List.map_cons, ih, Model.eval_sound sec_model_ok Term.var h]
  unfold authGood
  rw [hs,aux ha]

theorem auth_nf_redex : ∀ (f : FunctionSymbol) (ts : List Term), (Term.app f ts).wellSorted thy.sig → ((secNFfn f ts).sort ≼ .msg ∧ (secNFfn f ts).wellSorted thy.sig) ∧ secE (.app f ts) (secNFfn f ts) := by
  intro f ts hw
  have h := (Term.wellSorted_app _ _ _).1 hw
  unfold secNFfn
  split
  · rename_i x y
    have hxy := (Term.wellSorted_app _ _ _).1 (h.2.2 (secPair x y) (by simp)).2
    have hx := hxy.2.2 x (by simp)
    have hy := hxy.2.2 y (by simp)
    refine ⟨hx, ?_⟩
    let e : Equation := ⟨secFst (secPair (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)), .var ⟨"x.1",.msg⟩⟩
    let l : List (Var × Term) := [(⟨"x.1",.msg⟩,x),(⟨"x.2",.msg⟩,y)]
    have he := EqE.ax e (Subst.ofList l) (E := thy.equations) (sig := thy.sig) (by simp [e,thy]) (by simp [e,Equation.wellSorted,Term.wellSorted,thy]) (Subst.wellSorted_ofList l (by simp [l,hx,hy]))
    simpa [e,l] using he
  · rename_i x y
    have hxy := (Term.wellSorted_app _ _ _).1 (h.2.2 (secPair x y) (by simp)).2
    have hx := hxy.2.2 x (by simp)
    have hy := hxy.2.2 y (by simp)
    refine ⟨hy, ?_⟩
    let e : Equation := ⟨secSnd (secPair (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)), .var ⟨"x.2",.msg⟩⟩
    let l : List (Var × Term) := [(⟨"x.1",.msg⟩,x),(⟨"x.2",.msg⟩,y)]
    have he := EqE.ax e (Subst.ofList l) (E := thy.equations) (sig := thy.sig) (by simp [e,thy]) (by simp [e,Equation.wellSorted,Term.wellSorted,thy]) (Subst.wellSorted_ofList l (by simp [l,hx,hy]))
    simpa [e,l] using he
  · rename_i x k l
    split
    · rename_i heq
      subst l
      have hx := ((Term.wellSorted_app _ _ _).1 (h.2.2 (secEnc x (secPk k)) (by simp)).2).2.2 x (by simp)
      have hk := h.2.2 k (by simp)
      refine ⟨hx, ?_⟩
      let e : Equation := ⟨secDec (secEnc (.var ⟨"m",.msg⟩) (secPk (.var ⟨"k",.msg⟩))) (.var ⟨"k",.msg⟩), .var ⟨"m",.msg⟩⟩
      let ls : List (Var × Term) := [(⟨"m",.msg⟩,x),(⟨"k",.msg⟩,k)]
      have he := EqE.ax e (Subst.ofList ls) (E := thy.equations) (sig := thy.sig) (by simp [e,thy]) (by simp [e,Equation.wellSorted,Term.wellSorted,thy]) (Subst.wellSorted_ofList ls (by simp [ls,hx,hk]))
      simpa [e,ls] using he
    · exact ⟨⟨rfl,hw⟩,.refl _⟩
  · exact ⟨⟨rfl,hw⟩,.refl _⟩

theorem auth_app_safe : ∀ (a : SecAlloc) (key : Term) (f : FunctionSymbol) (xs : List Term), ¬ SecSafe a key → f ∈ thy.sig.symbols → xs.length = f.arity → (∀ t ∈ xs, AuthSafe key a t) → AuthSafe key a (secNFfn f xs) := by
  intro a key f xs hkey hf hl hs
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z,zs⟩⟩⟩ <;> simp_all only [List.length_nil, List.length_cons, FunctionSymbol.arity, Nat.succ.injEq, Nat.reduceEqDiff, Nat.add_eq_zero, and_false]
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  · exact .pair hs.1 hs.2
  · unfold secNFfn
    split <;> simp_all
    · exact (auth_pair_inv hs).1
    · exact .fst hs
  · unfold secNFfn
    split <;> simp_all
    · exact (auth_pair_inv hs).2
    · exact .snd hs
  · exact .hash x (fun he => hkey (he ▸ auth_safe_base hs))
  · exact .enc hs.1 hs.2
  · unfold secNFfn
    split <;> simp_all
    · split
      · rename_i he
        subst_vars
        exact auth_dec_inv hs.1 hs.2
      · exact .dec hs.1 hs.2
    · exact .dec hs.1 hs.2
  · exact .pk x

theorem auth_base_app : ∀ {a : SecAlloc} {t u : Term}, SecSafe a t → SecSafe a u → SecSafe a (secNFfn ⟨"snd",1⟩ [secNFfn ⟨"adec",2⟩ [t,u]]) := by
  intro a t u ht hu
  have hd : SecSafe a (secNFfn ⟨"adec",2⟩ [t,u]) := sec_app_safe a _ _ (by simp [thy]) rfl (by simpa using And.intro ht hu)
  exact sec_app_safe a _ _ (by simp [thy]) rfl (by simpa using hd)

theorem auth_nf_sound : ∀ (t : Term), t.wellSorted thy.sig → (t.sort ≼ .msg → (secNF t).sort ≼ .msg) ∧ (secNF t).wellSorted thy.sig ∧ secE t (secNF t) := by
  intro t
  induction t using (measure (fun u : Term => sizeOf u)).wf.induction with
  | h t ih =>
    intro hw
    cases t with
    | const c => exact ⟨id,hw,.refl _⟩
    | var v => exact ⟨id,hw,.refl _⟩
    | app f ts =>
      have h := (Term.wellSorted_app _ _ _).1 hw
      have ha : ∀ u ∈ ts, (secNF u).sort ≼ .msg ∧ (secNF u).wellSorted thy.sig ∧ secE u (secNF u) := by
        intro u hu
        obtain ⟨hs,hw'⟩ := h.2.2 u hu
        have hlt := List.sizeOf_lt_of_mem hu
        have hl : sizeOf u < sizeOf (Term.app f ts) := by simp only [Term.app.sizeOf_spec]; omega
        obtain ⟨hs',hw'',he⟩ := ih u hl hw'
        exact ⟨hs' hs,hw'',he⟩
      have hw' : (Term.app f (ts.map secNF)).wellSorted thy.sig := by
        apply (Term.wellSorted_app _ _ _).2
        refine ⟨h.1, by simpa using h.2.1, ?_⟩
        intro v hv
        obtain ⟨u,hu,rfl⟩ := List.mem_map.1 hv
        exact ⟨(ha u hu).1,(ha u hu).2.1⟩
      have he : List.Forall₂ secE ts (ts.map secNF) := by
        rw [List.forall₂_map_right_iff, List.forall₂_same]
        exact fun u hu => (ha u hu).2.2
      obtain ⟨⟨hs,hsw⟩,he'⟩ := auth_nf_redex f _ hw'
      rw [sec_eval_app]
      exact ⟨fun _ => hs,hsw,(EqE.app f he hw hw').trans he'⟩

theorem auth_good_ext : ∀ {a b : SecAlloc} {k : Term} {f : Fact}, secExt a b → authGood k a f → authGood k b f := by
  intro a b k f he h
  unfold authGood at *
  split at h <;> simp_all
  all_goals exact auth_safe_ext he h

theorem auth_lift_fresh : ∀ {a : SecAlloc} {k : Term} {n : String}, SecSafe a (secF n) → AuthSafe k a (secF n) := by
  intro a k n h
  exact .fresh n (sec_safe_fresh_inv h)

theorem auth_lift_client : ∀ {a : SecAlloc} {k t : Term} {n : String}, SecSafe a (secEnc (secPair hsOne (secF n)) (secPk t)) → AuthSafe k a (secEnc (secPair hsOne (secF n)) (secPk t)) := by
  intro a k t n h
  generalize hx : secEnc (secPair hsOne (secF n)) (secPk t) = v at h
  cases h <;> simp at hx
  case enc =>
    obtain ⟨rfl,rfl⟩ := hx
    exact .enc (.pair (.pub "1") (.fresh n (sec_safe_fresh_inv (sec_pair_inv ‹SecSafe a (secPair hsOne (secF n))›).2))) (.pk _)
  case guard t' m hm =>
    obtain ⟨rfl,rfl⟩ := hx
    exact .guard _ m hm

theorem auth_get_step : ∀ {S S' : List Fact} {tr : List (List Fact)} {ns : List Term}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ (j : Nat) (acts : List Fact), tr[j]? = some acts → acts ≠ [] → ∃ pre S₀ S₁ ns₀ ρ, pre.length = j ∧ Run thy.equations thy.sig thy.protocol S₀ pre ns₀ ∧ LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ (∀ x, ¬ NewFresh (S₀ : Multiset Fact) (S₁ : Multiset Fact) x) ∧ ρ.acts = (acts : Multiset Fact) ∧ ∃ post, tr = pre ++ acts :: post := by
  intro S S' tr ns h
  induction h with
  | nil => simp
  | step acts h hst hacts hnf ih =>
    rename_i S₀ pre ns₀ ρ S₁
    intro j as hj hne
    by_cases hlt : j < pre.length
    · obtain ⟨p,T₀,T₁,ms,r,hlen,hr,hs,hn,ha,post,he⟩ := ih j as (by rwa [List.getElem?_append_left hlt] at hj) hne
      exact ⟨p,T₀,T₁,ms,r,hlen,hr,hs,hn,ha,post ++ [acts], by rw [he,List.append_assoc]; rfl⟩
    · have hj' : j = pre.length := by
        obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.1 hj
        simp at hh
        omega
      subst j
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
      simp at hj
      subst as
      exact ⟨pre,S₀,S₁,ns₀,ρ,rfl,h,hst,hnf,hacts,[],rfl⟩
  | fresh acts x h hst hacts hx hnx ih =>
    rename_i S₀ pre ns₀ ρ S₁
    intro j as hj hne
    obtain ⟨m,_,hzero,_⟩ := sec_fresh_data hst hx
    have hempty : acts = [] := (Multiset.coe_eq_zero acts).1 (hacts.symm.trans hzero)
    by_cases hlt : j < pre.length
    · obtain ⟨p,T₀,T₁,ms,r,hlen,hr,hs,hn,ha,post,he⟩ := ih j as (by rwa [List.getElem?_append_left hlt] at hj) hne
      exact ⟨p,T₀,T₁,ms,r,hlen,hr,hs,hn,ha,post ++ [acts], by rw [he,List.append_assoc]; rfl⟩
    · have hj' : j = pre.length := by
        obtain ⟨hh,_⟩ := List.getElem?_eq_some_iff.1 hj
        simp at hh
        omega
      subst j
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
      simp at hj
      exact (hne (hj.symm.trans hempty)).elim

theorem auth_client_action : ∀ {r : Rule} {σ : Subst} {s k : Term}, r ∈ thy.protocol → (∃ f ∈ (r.subst σ).acts, Fact.EqE thy.equations thy.sig (hsFact "SessKeyC" [s,k]) f) → r = rule_Client_2 ∧ secE s (σ ⟨"S",.msg⟩) ∧ secE k (σ ⟨"k",.msg⟩) := by
  intro r σ s k hr ⟨f,hf,he⟩
  rcases sec_rule_cases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩ <;>
    simp [rule_Register_pk, rule_Get_pk, rule_Reveal_ltk, rule_Client_1, rule_Client_2, rule_Serv_1, MD.out, MD.inn, MD.fresh, MD.pub, MD.fn] at hf
  · subst f; have h := he.1; simp [hsFact] at h
  · subst f
    exact ⟨rfl,(Forall2.cons_iff _).1 he.2 |>.1, (Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 he.2 |>.2) |>.1⟩
  · rcases hf with rfl | rfl <;> have h := he.1 <;> simp [hsFact] at h
  · subst f; have h := he.1; simp [hsFact,kFact] at h

theorem auth_append_witness : ∀ {pre post : List (List Fact)} {acts : List Fact} {f : Fact}, (∃ bs ∈ pre, ∃ g ∈ bs, Fact.EqE thy.equations thy.sig f g) → ∃ j : Nat, j < pre.length ∧ ∃ bs, (pre ++ acts :: post)[j]? = some bs ∧ ∃ g ∈ bs, Fact.EqE thy.equations thy.sig f g := by
  intro pre post acts f ⟨bs,hbs,g,hg,he⟩
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hbs
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.1 hj
  exact ⟨j,hlt,bs,(List.getElem?_append_left hlt).trans hj,g,hg,he⟩

theorem auth_serv_safe : ∀ (s k : Term) (a b : SecAlloc) (σ : Subst), σ.valuation thy.sig → k.wellSorted thy.sig → secExt a b → ¬ SecSafe b (secNF k) → (∀ p ∈ (rule_Serv_1.subst σ).prems, secGood s a p) → (∀ f ∈ (rule_Serv_1.subst σ).acts, ¬ Fact.EqE thy.equations thy.sig (hsFact "AnswerRequest" [s,k]) f) → ∀ f ∈ (rule_Serv_1.subst σ).concs, authGood (secNF k) b f := by
  intro s k a b σ hv hk he hkey hp hna f hf
  simp [rule_Serv_1] at hf
  subst f
  let u := σ ⟨"S",.pub⟩
  let l := σ ⟨"ltkS",.fresh⟩
  let t := σ ⟨"request",.msg⟩
  let v := secSnd (secDec t l)
  change AuthSafe (secNF k) b (hsHash (secNF v))
  apply AuthSafe.hash
  intro heq
  by_cases hs : secE u s
  · have hw : v.wellSorted thy.sig := by
      change ((secSnd (secDec (.var ⟨"request",.msg⟩) (.var ⟨"ltkS",.fresh⟩))).subst σ).wellSorted thy.sig
      apply msr_subst_ws hv.2
      simp [thy, Term.wellSorted]
    have hekv : secE k v := (auth_nf_sound k hk).2.2.trans (heq ▸ (auth_nf_sound v hw).2.2.symm)
    apply hna (hsFact "AnswerRequest" [u,v]) (by simp [rule_Serv_1, hsFact, Fact.subst, u,v,t,l])
    exact ⟨rfl,.cons hs.symm (.cons hekv .nil)⟩
  · have hL := hp (hsFact "Ltk" [u,l] true) (by simp [rule_Serv_1, hsFact, Fact.subst,u,l])
    change (∃ m, secNF l = secF m ∧ (secE u s → a m = .server) ∧ (¬secE u s → a m = .exposed)) at hL
    obtain ⟨m,hm,_,hex⟩ := hL
    have hl : SecSafe a (secNF l) := hm ▸ SecSafe.fresh m (hex hs)
    have ht : SecSafe a (secNF t) := hp (hsFact "In" [t]) (by simp [rule_Serv_1, hsFact, Fact.subst,t])
    have hsafe : SecSafe a (secNF v) := by
      change SecSafe a (secNF (.app ⟨"snd",1⟩ [.app ⟨"adec",2⟩ [t,l]]))
      rw [sec_eval_app]; simp only [List.map_cons,List.map_nil]; rw [sec_eval_app]; simp only [List.map_cons,List.map_nil]
      exact auth_base_app ht hl
    exact hkey (sec_safe_ext he (heq ▸ hsafe))

theorem auth_protocol_safe : ∀ {r : Rule} {σ : Subst}, r ∈ thy.protocol → σ.valuation thy.sig → ∀ (s k : Term) (a b : SecAlloc), k.wellSorted thy.sig → secExt a b → ¬ SecSafe b (secNF k) → (∀ p ∈ (r.subst σ).prems, secGood s a p) → (∀ p ∈ (r.subst σ).prems, authGood (secNF k) a p) → (∀ f ∈ (r.subst σ).concs, secGood s b f) → (∀ f ∈ (r.subst σ).acts, ¬ Fact.EqE thy.equations thy.sig (hsFact "AnswerRequest" [s,k]) f) → ∀ f ∈ (r.subst σ).concs, authGood (secNF k) b f := by
  intro r σ hr hv s k a b hk he hkey hp hpa hc hna
  rcases sec_rule_cases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
  · intro f hf; simp [rule_Register_pk, Multiset.mem_coe] at hf; rcases hf with rfl | rfl <;> trivial
  · intro f hf; simp [rule_Get_pk] at hf; subst f
    let u := σ ⟨"A",.msg⟩
    let t := σ ⟨"pk",.msg⟩
    have h := hp (hsFact "Pk" [u,t] true) (by simp [rule_Get_pk, hsFact, Fact.subst,u,t])
    change (∃ n, secNF t = secPk (secF n) ∧ (secE u s → a n = .server) ∧ (¬secE u s → a n = .exposed)) at h
    obtain ⟨n,hn,_⟩ := h
    change AuthSafe (secNF k) b (secNF t)
    rw [hn]; exact .pk _
  · intro f hf
    have hh := hc f hf
    simp [rule_Reveal_ltk] at hf; subst f
    let u := σ ⟨"A",.msg⟩
    let t := σ ⟨"ltk",.msg⟩
    have h := hp (hsFact "Ltk" [u,t] true) (by simp [rule_Reveal_ltk, hsFact, Fact.subst,u,t])
    change (∃ n, secNF t = secF n ∧ (secE u s → a n = .server) ∧ (¬secE u s → a n = .exposed)) at h
    obtain ⟨n,hn,_⟩ := h
    change SecSafe b (secNF t) at hh
    change AuthSafe (secNF k) b (secNF t)
    rw [hn] at hh ⊢; exact auth_lift_fresh hh
  · intro f hf
    have hh := hc f hf
    simp [rule_Client_1, Multiset.mem_coe] at hf
    rcases hf with rfl | rfl
    · trivial
    · obtain ⟨n,hn⟩ := sec_fresh_value (x := "k") hv
      let u := σ ⟨"S",.pub⟩
      let t := σ ⟨"pkS",.msg⟩
      have h := hp (hsFact "Pk" [u,t] true) (by simp [rule_Client_1, hsFact, Fact.subst,u,t])
      change (∃ m, secNF t = secPk (secF m) ∧ (secE u s → a m = .server) ∧ (¬secE u s → a m = .exposed)) at h
      obtain ⟨m,hm,_⟩ := h
      change SecSafe b (secEnc (secPair hsOne (secNF (σ ⟨"k",.fresh⟩))) (secNF t)) at hh
      change AuthSafe (secNF k) b (secEnc (secPair hsOne (secNF (σ ⟨"k",.fresh⟩))) (secNF t))
      rw [hm,hn] at hh ⊢
      exact auth_lift_client hh
  · simp [rule_Client_2]
  · exact auth_serv_safe s k a b σ hv hk he hkey hp hna
  · intro f hf; simp [MD.out] at hf; subst f
    have h := hpa (hsFact "Out" [σ ⟨"x.0",.msg⟩]) (by simp [MD.out, MD.x, hsFact, Fact.subst] <;> rfl)
    exact auth_safe_ext he h
  · intro f hf; simp [MD.inn] at hf; subst f
    have h := hpa (kFact (σ ⟨"x.0",.msg⟩)) (by simp [MD.inn, MD.x, kFact, Fact.subst] <;> rfl)
    exact auth_safe_ext he h
  · intro f hf
    have h := hc f hf
    simp [MD.fresh] at hf; subst f
    obtain ⟨n,hn⟩ := sec_fresh_value (x := "x.0") hv
    change SecSafe b (secNF (σ ⟨"x.0",.fresh⟩)) at h
    change AuthSafe (secNF k) b (secNF (σ ⟨"x.0",.fresh⟩))
    rw [hn] at h ⊢; exact auth_lift_fresh h
  · intro f hf; simp [MD.pub] at hf; subst f
    obtain ⟨n,hn⟩ := sec_pub_value (x := "x.0") hv
    change AuthSafe (secNF k) b (secNF (σ ⟨"x.0",.pub⟩))
    rw [hn]; exact .pub _
  · intro f hf; simp [MD.fn] at hf; subst f
    change AuthSafe (secNF k) b (secNF (.app g (Term.substList σ (MD.args g.arity))))
    rw [Term.substList_eq_map', sec_eval_app]
    apply auth_app_safe b _ g _ hkey hg
    · simp [MD.args]
    · intro t ht
      rcases List.mem_map.1 ht with ⟨u,hu,rfl⟩
      rcases List.mem_map.1 hu with ⟨v,hv,rfl⟩
      apply auth_safe_ext he
      exact hpa ((kFact v).subst σ) (by simp [MD.fn, Multiset.mem_map, Multiset.mem_coe]; exact ⟨v,hv,rfl⟩)

theorem auth_client_block : ∀ {S S' : List Fact} {pre : List (List Fact)} {ns : List Term} {ρ : Rule} {acts : List Fact} {s k : Term} {a : SecAlloc}, LStep thy.equations thy.sig thy.protocol S ρ S' → (∀ x, ¬ NewFresh (S : Multiset Fact) (S' : Multiset Fact) x) → ρ.acts = (acts : Multiset Fact) → (∃ f ∈ acts, Fact.EqE thy.equations thy.sig (hsFact "SessKeyC" [s,k]) f) → k.wellSorted thy.sig → secInv s a S pre ns → authInv s a S pre → ¬ authNoAnswer s k pre := by
  intro S S' pre ns ρ acts s k a hst hnf hacts ⟨f,hf,hsess⟩ hk inv hai hna
  obtain ⟨r,hr,σ,hσ,he⟩ := sec_nonfresh_data hst hnf
  have hfm : f ∈ ρ.acts := hacts ▸ Multiset.mem_coe.2 hf
  obtain ⟨g,hg,hfg⟩ := he.2.2.1.mem hfm
  obtain ⟨rfl,hs,ht⟩ := auth_client_action hr ⟨g,hg,hsess.trans hfg⟩
  let u := σ ⟨"S",.msg⟩
  let t := σ ⟨"k",.msg⟩
  have hcm : hsFact "Client_1" [u,t] ∈ (rule_Client_2.subst σ).prems := by simp [rule_Client_2, Multiset.mem_coe, hsFact, Fact.subst,u,t]
  obtain ⟨c,hc,hce⟩ := he.2.1.symm.mem hcm
  have hg := inv.2.1 c (hst.mem_prem hc)
  rw [←sec_good_eq hce] at hg
  change secE u s → ∃ n, secNF t = secF n ∧ a n = .session at hg
  obtain ⟨n,hn,ha⟩ := hg hs.symm
  have heq : secNF k = secF n := (Model.eval_sound sec_model_ok Term.var ht).trans hn
  have hunsafe : ¬ SecSafe a (secNF k) := by
    rw [heq]; intro h
    have h' := sec_safe_fresh_inv h
    rw [ha] at h'; contradiction
  have him : hsFact "In" [hsHash t] ∈ (rule_Client_2.subst σ).prems := by simp [rule_Client_2, Multiset.mem_coe, hsFact, Fact.subst,t]
  obtain ⟨p,hp,hpe⟩ := he.2.1.symm.mem him
  have hsafe := hai k hk hunsafe hna p (hst.mem_prem hp)
  rw [←auth_good_eq hpe] at hsafe
  change AuthSafe (secNF k) a (hsHash (secNF t)) at hsafe
  rw [hn, ←heq] at hsafe
  exact auth_no_hash hsafe

theorem auth_regular_step : ∀ {s : Term} {a : SecAlloc} {S S' : List Fact} {tr : List (List Fact)} {ns : List Term} {ρ : Rule} {acts : List Fact}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (S' : Multiset Fact) x) → secInv s a S tr ns → secAllocInv a ns → authInv s a S tr → (∀ f ∈ acts, ¬ Fact.EqE thy.equations thy.sig (hsFact "LtkReveal" [s]) f) → ∃ b, secInv s b S' (tr ++ [acts]) ns ∧ secAllocInv b ns ∧ authInv s b S' (tr ++ [acts]) := by
  intro s a S S' tr ns ρ acts hst hacts hnf ⟨hfr,hS,htr⟩ halloc hai hnr
  obtain ⟨r,hr,σ,hσ,he⟩ := sec_nonfresh_data hst hnf
  have hp : ∀ p ∈ (r.subst σ).prems, secGood s a p := by
    intro p h
    obtain ⟨g,hg,hpg⟩ := he.2.1.symm.mem h
    rw [sec_good_eq hpg]
    exact hS g (hst.mem_prem hg)
  have hf := sec_fr_prem hst hfr he
  have hno : ∀ f : Fact, (∀ g ∈ acts, ¬ Fact.EqE thy.equations thy.sig f g) → ∀ g ∈ (r.subst σ).acts, ¬ Fact.EqE thy.equations thy.sig f g := by
    intro f hh g hm h
    obtain ⟨p,hp,hgp⟩ := he.2.2.1.symm.mem hm
    rw [hacts] at hp
    exact hh p (Multiset.mem_coe.1 hp) (h.trans hgp)
  obtain ⟨b,hext,hchg,hC,hA⟩ := sec_rg_protocol hr hσ s a hp (fun n hn => (hf n hn).2.2) (hno _ hnr)
  have hc : ∀ f ∈ ρ.concs, secGood s b f := by
    intro f hm
    obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem hm
    rw [sec_good_eq hfg]; exact hC g hg
  have ha : ∀ f ∈ ρ.acts, secGood s b f := by
    intro f hm
    obtain ⟨g,hg,hfg⟩ := he.2.2.1.mem hm
    rw [sec_good_eq hfg]; exact hA g hg
  obtain ⟨hfr',halloc'⟩ := sec_commit_fr hst hfr halloc (sec_inst_no_fr hr he) (fun n hn => ⟨(hf n (hchg n hn)).1, (hf n (hchg n hn)).2.1⟩)
  refine ⟨b, ⟨hfr', sec_commit_good hst hacts hext hS htr hc ha⟩, halloc', ?_⟩
  intro k hk hkey hna
  have hi := hai k hk (fun h => hkey (sec_safe_ext hext h)) (fun ac hm => hna ac (List.mem_append_left _ hm))
  have hpa : ∀ p ∈ (r.subst σ).prems, authGood (secNF k) a p := by
    intro p h
    obtain ⟨g,hg,hpg⟩ := he.2.1.symm.mem h
    rw [auth_good_eq hpg]
    exact hi g (hst.mem_prem hg)
  have hCA := auth_protocol_safe hr hσ s k a b hk hext hkey hp hpa hC (hno _ (hna acts (by simp)))
  intro f hm
  rcases hst.mem_succ hm with old|new
  · exact auth_good_ext hext (hi f old)
  · obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem new
    rw [auth_good_eq hfg]; exact hCA g hg

theorem auth_run_inv : ∀ {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ s, secNoReveal s tr → ∃ a, secInv s a S tr ns ∧ secAllocInv a ns ∧ authInv s a S tr := by
  intro S tr ns h
  induction h with
  | nil =>
    intro s hn
    refine ⟨fun _ => .unused, ⟨⟨by simp, by simp⟩, by simp, by simp⟩, fun _ _ => rfl, ?_⟩
    intro k hk hkey hna f hf
    simp at hf
  | step acts h hst hacts hnf ih =>
    intro s hn
    obtain ⟨hn₁,hn₂⟩ := sec_no_reveal_step hn
    obtain ⟨a,ha,halloc,hai⟩ := ih s hn₁
    exact auth_regular_step hst hacts hnf ha halloc hai hn₂
  | fresh acts x h hst hacts hx hnx ih =>
    intro s hn
    obtain ⟨hn₁,_⟩ := sec_no_reveal_step hn
    obtain ⟨a,ha,halloc,hai⟩ := ih s hn₁
    obtain ⟨n,rfl,hzero,hstate⟩ := sec_fresh_data hst hx
    have hempty : acts = [] := (Multiset.coe_eq_zero acts).1 (hacts.symm.trans hzero)
    subst acts
    obtain ⟨hv,hav⟩ := sec_fresh_commit ha halloc hnx hstate
    refine ⟨a,hv,hav,?_⟩
    intro k hk hkey hna f hf
    have hm := Multiset.mem_coe.2 hf
    rw [hstate, Multiset.mem_add, Multiset.mem_singleton] at hm
    rcases hm with h | rfl
    · exact hai k hk hkey (fun ac hac => hna ac (List.mem_append_left _ hac)) f (Multiset.mem_coe.1 h)
    · trivial

theorem auth_trace_order : ∀ {S : List Fact} {tr : List (List Fact)} {ns : List Term} {i : Nat} {acts : List Fact} {s k : Term}, Run thy.equations thy.sig thy.protocol S tr ns → tr[i]? = some acts → k.wellSorted thy.sig → (∃ f ∈ acts, Fact.EqE thy.equations thy.sig (hsFact "SessKeyC" [s,k]) f) → ∃ j : Nat, j < i ∧ ∃ bs, tr[j]? = some bs ∧ ((∃ g ∈ bs, Fact.EqE thy.equations thy.sig (hsFact "AnswerRequest" [s,k]) g) ∨ (∃ g ∈ bs, Fact.EqE thy.equations thy.sig (hsFact "LtkReveal" [s]) g)) := by
  classical
  intro S tr ns i acts s k hR hi hk hc
  have hne : acts ≠ [] := by
    rintro rfl
    obtain ⟨g,hg,_⟩ := hc
    simp at hg
  obtain ⟨pre,T₀,T₁,ns₀,ρ,hlen,hPre,hStep,hnf,hacts,post,htr⟩ := auth_get_step (S' := S) hR i acts hi hne
  subst tr
  by_cases hnr : secNoReveal s pre
  · obtain ⟨a,hInv,_,hAuth⟩ := auth_run_inv hPre s hnr
    have hna := auth_client_block hStep hnf hacts hc hk hInv hAuth
    unfold authNoAnswer at hna
    push_neg at hna
    obtain ⟨j,hj,bs,hbs,hg⟩ := auth_append_witness (acts := acts) (post := post) hna
    exact ⟨j, hlen ▸ hj, bs,hbs,.inl hg⟩
  · unfold secNoReveal at hnr
    push_neg at hnr
    obtain ⟨j,hj,bs,hbs,hg⟩ := auth_append_witness (acts := acts) (post := post) hnr
    exact ⟨j,hlen ▸ hj,bs,hbs,.inr hg⟩

def injKey (f : Fact) : Option Term :=
  match f.symbol.name, f.args with
  | "Fr", [t] => some (secNF t)
  | "Client_1", [_,t] | "SessKeyC", [_,t] => some (secNF t)
  | _, _ => none

def injMark (k : Term) (f : Fact) : Prop := injKey f = some k

instance (k : Term) : DecidablePred (injMark k) := fun f => inferInstanceAs (Decidable (injKey f = some k))

abbrev injCount (k : Term) (M : FactMultiset) : Nat := M.countP (injMark k)

def injBudget (k : Term) (ns : List Term) : Nat := if k ∈ ns then 1 else 0

theorem inj_count_append : ∀ (k : Term) (tr : List (List Fact)) (as : List Fact), injCount k ((tr ++ [as]).flatten : FactMultiset) = injCount k (tr.flatten : FactMultiset) + injCount k (as : FactMultiset) := by
  intro k tr as
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, ← Multiset.coe_add, Multiset.countP_add]

theorem inj_count_singleton : ∀ (p : Fact → Prop) [DecidablePred p] (f : Fact), Multiset.countP p ({f} : Multiset Fact) = (if p f then 1 else 0) := by
  intro p _ f
  rw [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, Nat.zero_add]

theorem inj_key_eq : ∀ {f g : Fact}, Fact.EqE thy.equations thy.sig f g → injKey f = injKey g := by
  rintro ⟨s, xs⟩ ⟨t, ys⟩ ⟨he, ha⟩
  change s = t at he
  subst t
  change List.Forall₂ secE xs ys at ha
  cases ha with
  | nil => rfl
  | cons h₁ ht =>
    have e₁ := Model.eval_sound sec_model_ok Term.var h₁
    cases ht with
    | nil =>
      unfold injKey
      split <;> simp_all <;> rfl
    | cons h₂ ht =>
      have e₂ := Model.eval_sound sec_model_ok Term.var h₂
      cases ht with
      | nil =>
        unfold injKey
        split <;> simp_all <;> rfl
      | cons _ _ =>
        unfold injKey
        split <;> simp_all

theorem inj_position_bound : ∀ (k : Term) (tr : List (List Fact)), injCount k (tr.flatten : FactMultiset) ≤ 1 → ∀ {i j : Nat} {as bs : List Fact} {f g : Fact}, tr[i]? = some as → tr[j]? = some bs → f ∈ as → g ∈ bs → injMark k f → injMark k g → i = j := by
  intro k tr
  induction tr with
  | nil => simp
  | cons xs ts ih =>
    intro hb i j as bs f g hi hj hf hg hm hn
    have hb' : injCount k (xs : FactMultiset) + injCount k (ts.flatten : FactMultiset) ≤ 1 := by
      simpa only [injCount, List.flatten_cons, ← Multiset.coe_add, Multiset.countP_add] using hb
    have hpos : ∀ {ls : List Fact} {p : Fact}, p ∈ ls → injMark k p → 0 < injCount k (ls : FactMultiset) :=
      fun hl hmark => Multiset.countP_pos.2 ⟨_, Multiset.mem_coe.2 hl, hmark⟩
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst as
        rw [List.getElem?_cons_succ] at hj
        have h1 := hpos hf hm
        have h2 := hpos (List.mem_flatten.2 ⟨bs,List.mem_of_getElem? hj,hg⟩) hn
        omega
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst bs
        have h1 := hpos (List.mem_flatten.2 ⟨as,List.mem_of_getElem? hi,hf⟩) hm
        have h2 := hpos hg hn
        omega
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        exact congrArg Nat.succ (ih (by omega) hi hj hf hg hm hn)

theorem inj_count_eq_gen : ∀ (p : Fact → Prop) [DecidablePred p], (∀ {f g : Fact}, Fact.EqE thy.equations thy.sig f g → p f = p g) → ∀ {M N : FactMultiset}, M.EqE thy.equations thy.sig N → M.countP p = N.countP p := by
  intro p _ hp M N he
  change Multiset.Rel (Fact.EqE thy.equations thy.sig) M N at he
  induction he with
  | zero => rfl
  | cons heq hrel ih => simp only [Multiset.countP_cons, ih, hp heq]

theorem inj_protocol_balance : ∀ {r : Rule}, r ∈ thy.protocol → ∀ σ : Subst, ∀ k : Term, injCount k (r.subst σ).concs + injCount k (r.subst σ).acts ≤ injCount k (lfacts (r.subst σ).prems) := by
  intro r hr σ k
  rcases sec_rule_cases hr with h|h|h|h|h|h|h|h|h|h|⟨f,hf,h⟩ <;> subst r <;>
    simp [rule_Register_pk, rule_Get_pk, rule_Reveal_ltk, rule_Client_1, rule_Client_2, rule_Serv_1, MD.out, MD.inn, MD.fresh, MD.pub, MD.fn, lfacts, Fact.subst, injMark, injKey, frFact, kFact, Multiset.coe_countP, List.countP_cons, inj_count_singleton]

theorem inj_balance_mod : ∀ {r ρ : Rule} {σ : Subst}, r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → ∀ k : Term, injCount k ρ.concs + injCount k ρ.acts ≤ injCount k (lfacts ρ.prems) := by
  intro r ρ σ hr he k
  have hmk : ∀ {f g : Fact}, Fact.EqE thy.equations thy.sig f g → injMark k f = injMark k g := by
    intro f g h
    unfold injMark
    rw [inj_key_eq h]
  have hlin : injCount k (lfacts ρ.prems) = injCount k (lfacts (r.subst σ).prems) := by
    simp only [injCount, lfacts, Multiset.countP_filter]
    apply inj_count_eq_gen _ _ he.2.1
    intro f g h
    rw [hmk h, h.1]
  rw [show injCount k ρ.concs = injCount k (r.subst σ).concs from inj_count_eq_gen _ hmk he.2.2.2,
      show injCount k ρ.acts = injCount k (r.subst σ).acts from inj_count_eq_gen _ hmk he.2.2.1, hlin]
  exact inj_protocol_balance hr σ k

theorem inj_sess_mark : ∀ {s k : Term} {f : Fact}, Fact.EqE thy.equations thy.sig (hsFact "SessKeyC" [s,k]) f → injMark (secNF k) f := by
  intro s k f he
  unfold injMark
  rw [← inj_key_eq he]
  rfl

theorem inj_budget_fresh : ∀ (k : Term) (ns : List Term) (n : String), secF n ∉ ns → injBudget k ns + injCount k ({frFact (secF n)} : FactMultiset) = injBudget k (secF n :: ns) := by
  intro k ns n hn
  have he : secNF (secF n) = secF n := rfl
  by_cases h : k = secF n
  · subst k
    simp [injBudget, hn, injCount, inj_count_singleton, injMark, injKey, frFact, he]
  · have h' := Ne.symm h
    simp [injBudget, h, h', injCount, inj_count_singleton, injMark, injKey, frFact, he]

theorem inj_step_account : ∀ {S S' : List Fact} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → ∀ k : Term, injCount k (S' : FactMultiset) + injCount k (lfacts ρ.prems) = injCount k (S : FactMultiset) + injCount k ρ.concs := by
  intro S S' ρ h k
  obtain ⟨_,_,_,_,_,hs,hle,_⟩ := h
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hs
  let rest := (S : FactMultiset) - lfacts ρ.prems
  have hcancel : rest + lfacts ρ.prems = (S : FactMultiset) := Multiset.sub_add_cancel hle
  have hA : injCount k (S' : FactMultiset) = injCount k rest + injCount k ρ.concs := by
    rw [show (S' : FactMultiset) = rest + ρ.concs from hs]
    exact Multiset.countP_add (injMark k) _ _
  have hB : injCount k (S : FactMultiset) = injCount k rest + injCount k (lfacts ρ.prems) := by
    rw [← hcancel]
    exact Multiset.countP_add (injMark k) _ _
  rw [hA, hB]
  omega

theorem inj_run_account : ∀ {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ k : Term, injCount k (S : FactMultiset) + injCount k (tr.flatten : FactMultiset) ≤ injBudget k ns := by
  intro S tr ns h
  induction h with
  | nil => intro k; exact Nat.zero_le _
  | step acts h hst hacts hnf ih =>
    rename_i S₀ pre ns₀ ρ S₁
    intro k
    obtain ⟨r, hr, σ, _, he⟩ := sec_nonfresh_data hst hnf
    have hbal := inj_balance_mod hr he k
    have hcnt := inj_step_account hst k
    have hprev := ih k
    rw [inj_count_append, ← hacts]
    omega
  | fresh acts x h hst hacts hfx hnx ih =>
    rename_i S₀ pre ns₀ ρ S₁
    intro k
    obtain ⟨n,rfl,hzero,hstate⟩ := sec_fresh_data hst hfx
    have hstate' : injCount k (S₁ : FactMultiset) = injCount k (S₀ : FactMultiset) + injCount k ({frFact (secF n)} : FactMultiset) := by
      rw [hstate]
      exact Multiset.countP_add (injMark k) _ _
    have hb := inj_budget_fresh k ns₀ n hnx
    have hprev := ih k
    have hz : injCount k ρ.acts = 0 := by rw [hzero]; rfl
    rw [inj_count_append, ← hacts, hz, hstate']
    omega

theorem MSR_verified : thy.MSR := by
  refine ⟨msr_no_fresh, msr_no_fr_concs, ?_⟩
  intro ρ hρ ρ' hEq t ht
  obtain ⟨r, hr, σ, hσ, rfl⟩ := hρ
  obtain ⟨f₀, hf₀, hsub₀, hft⟩ := ht _ (FactMultiset.EqE.refl _ _ _)
  obtain ⟨n, rfl⟩ := msr_fresh_shape t hft
  by_contra hn
  have havoid : ∀ p ∈ ρ'.prems, Term.const (.fresh n) ∉ p.subTerms := by
    intro p hp h
    exact hn ⟨p, hp, h, rfl⟩
  have hvars : ∀ f ∈ r.concs, ∀ v, Term.var v ∈ f.subTerms → EqE thy.equations thy.sig (σ v) (msrErase n (σ v)) := by
    intro f hf v hv
    rcases msr_bound_rules r hr f hf v hv with hpub | ⟨p, hp, harg⟩
    · exact EqE.of_eq (msr_erase_pub n σ hσ v hpub).symm
    · have hp' : p.subst σ ∈ (r.subst σ).prems := Multiset.mem_map.2 ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hEqpq⟩ := hEq.2.1.mem hp'
      have hv' : σ v ∈ (p.subst σ).args := List.mem_map_of_mem (f := Term.subst σ) harg
      obtain ⟨u, hu, hEqvu⟩ := msr_list_match hEqpq.2 _ hv'
      have hu' : msrErase n u = u := msr_erase_fixed n u (fun h => havoid q hq ((msr_arg_mem _ _).2 ⟨u, hu, h⟩))
      have h := msr_erase_eqE n hEqvu
      rw [hu'] at h
      exact hEqvu.trans h.symm
  have hConcs := hEq.2.2.2.symm.trans (msr_concs_erase r σ n hr hσ hvars)
  obtain ⟨g, hg, hgsub, _⟩ := ht _ hConcs
  obtain ⟨f, _, rfl⟩ := Multiset.mem_map.1 hg
  exact msr_erase_fact_avoids n f hgsub

theorem Client_session_key_secrecy_verified : thy.AllTraces lemma_Client_session_key_secrecy := by
  intro n tr hrun _ θ
  obtain ⟨S,trl,ns,hR,htr⟩ := (Theory.traces_iff_run thy tr).1 hrun
  have hlen : n = trl.length := by simpa using congrArg List.length htr
  subst n
  have he : tr = Trace.ofLists trl := Vector.toList_inj.1 (htr.trans (Trace.ofLists_toList _).symm)
  subst tr
  simp only [lemma_Client_session_key_secrecy, Formula.sat]
  rintro ⟨s,k,i,j,⟨hc,hk⟩,hn⟩
  let η := (((θ.upd ⟨"S",.msg⟩ s).upd ⟨"k",.msg⟩ k).upd ⟨"i",.temp⟩ i).upd ⟨"j",.temp⟩ j
  have hs : η.1 ⟨"S",.msg⟩ = s.1 := rfl
  have hkey : η.1 ⟨"k",.msg⟩ = k.1 := rfl
  change (Formula.act (hsFact "SessKeyC" [.var ⟨"S",.msg⟩, .var ⟨"k",.msg⟩]) "i").sat thy.equations thy.sig (Trace.ofLists trl) η at hc
  change (Formula.act (kFact (.var ⟨"k",.msg⟩)) "j").sat thy.equations thy.sig (Trace.ofLists trl) η at hk
  obtain ⟨as,has,f,hf,hec⟩ := sec_act_member hc
  obtain ⟨bs,hbs,g,hg,hek⟩ := sec_act_member hk
  obtain ⟨a,hinv,_⟩ := sec_run_inv hR s.1 (sec_reveal_member hs hn)
  have eqc : Fact.EqE thy.equations thy.sig (hsFact "SessKeyC" [s.1,k.1]) f := by
    simpa [hsFact, Fact.subst, hs, hkey] using hec
  have eqk : Fact.EqE thy.equations thy.sig (kFact k.1) g := by
    simpa [kFact, Fact.subst, hkey] using hek
  apply sec_good_contradiction (s := s.1) (k := k.1) (a := a)
  · rw [sec_good_eq eqc]; exact hinv.2.2 as has f hf
  · rw [sec_good_eq eqk]; exact hinv.2.2 bs hbs g hg

theorem Client_auth_verified : thy.AllTraces lemma_Client_auth := by
  intro n tr hrun _ θ
  obtain ⟨S,trl,ns,hR,htr⟩ := (Theory.traces_iff_run thy tr).1 hrun
  have hlen : n = trl.length := by simpa using congrArg List.length htr
  subst n
  have he : tr = Trace.ofLists trl := Vector.toList_inj.1 (htr.trans (Trace.ofLists_toList _).symm)
  subst tr
  simp only [lemma_Client_auth, Formula.sat]
  intro s k i hc
  let η := ((θ.upd ⟨"S",.msg⟩ s).upd ⟨"k",.msg⟩ k).upd ⟨"i",.temp⟩ i
  change (Formula.act (hsFact "SessKeyC" [.var ⟨"S",.msg⟩, .var ⟨"k",.msg⟩]) "i").sat thy.equations thy.sig (Trace.ofLists trl) η at hc
  obtain ⟨ix,hti,acts,hacts,f,hf,hef⟩ := (Formula.sat_act _ _ _ _ _ _).1 hc
  have hsa : Fact.EqE thy.equations thy.sig (hsFact "SessKeyC" [s.1,k.1]) f := hef
  obtain ⟨j,hj,bs,hbs,hcases⟩ := auth_trace_order hR hacts k.2.2 ⟨f,hf,hsa⟩
  let u : Dom thy.sig .temp := ⟨tp (j+1),⟨_,rfl⟩,by simp [tp]⟩
  rcases hcases with ⟨g,hg,he⟩ | ⟨g,hg,he⟩
  · left
    refine ⟨u, ?_⟩
    change (Formula.act (hsFact "AnswerRequest" [.var ⟨"S",.msg⟩, .var ⟨"k",.msg⟩]) "a").sat thy.equations thy.sig (Trace.ofLists trl) (η.upd ⟨"a",.temp⟩ u)
    exact (Formula.sat_act _ _ _ _ _ _).2 ⟨j,rfl,bs,hbs,g,hg,he⟩
  · right
    refine ⟨u, ?_, ?_⟩
    · change (Formula.act (hsFact "LtkReveal" [.var ⟨"S",.msg⟩]) "r").sat thy.equations thy.sig (Trace.ofLists trl) (η.upd ⟨"r",.temp⟩ u)
      exact (Formula.sat_act _ _ _ _ _ _).2 ⟨j,rfl,bs,hbs,g,hg,he⟩
    · let ξ := η.upd ⟨"r",.temp⟩ u
      change ξ.time "r" < ξ.time "i"
      have hr : ξ.time "r" = (j : Rat) + 1 := Valuation.time_of_eq (show ξ.1 ⟨"r",.temp⟩ = tp (j+1) from rfl)
      have hi : ξ.time "i" = (ix : Rat) + 1 := Valuation.time_of_eq (show ξ.1 ⟨"i",.temp⟩ = tp (ix+1) from hti)
      rw [hr,hi]
      exact Rat.add_lt_add_right.2 (Rat.natCast_lt_natCast.2 hj)

theorem Client_auth_injective_verified : thy.AllTraces lemma_Client_auth_injective := by
  intro n tr hrun _ θ
  obtain ⟨S,trl,ns,hR,htr⟩ := (Theory.traces_iff_run thy tr).1 hrun
  have hlen : n = trl.length := by simpa using congrArg List.length htr
  subst n
  have he : tr = Trace.ofLists trl := Vector.toList_inj.1 (htr.trans (Trace.ofLists_toList _).symm)
  subst tr
  simp only [lemma_Client_auth_injective, Formula.sat]
  intro s k i hc
  let η := ((θ.upd ⟨"S",.msg⟩ s).upd ⟨"k",.msg⟩ k).upd ⟨"i",.temp⟩ i
  change (Formula.act (hsFact "SessKeyC" [.var ⟨"S",.msg⟩, .var ⟨"k",.msg⟩]) "i").sat thy.equations thy.sig (Trace.ofLists trl) η at hc
  obtain ⟨ix,hti,acts,hacts,f,hf,hef⟩ := (Formula.sat_act _ _ _ _ _ _).1 hc
  have hsa : Fact.EqE thy.equations thy.sig (hsFact "SessKeyC" [s.1,k.1]) f := hef
  obtain ⟨a,ha,bs,hbs,hcases⟩ := auth_trace_order hR hacts k.2.2 ⟨f,hf,hsa⟩
  let u : Dom thy.sig .temp := ⟨tp (a+1),⟨_,rfl⟩,by simp [tp]⟩
  rcases hcases with ⟨g,hg,he⟩ | ⟨g,hg,he⟩
  · left
    refine ⟨u, ?_, ?_⟩
    · change (Formula.act (hsFact "AnswerRequest" [.var ⟨"S",.msg⟩, .var ⟨"k",.msg⟩]) "a").sat thy.equations thy.sig (Trace.ofLists trl) (η.upd ⟨"a",.temp⟩ u)
      exact (Formula.sat_act _ _ _ _ _ _).2 ⟨a,rfl,bs,hbs,g,hg,he⟩
    · intro j hj
      let ζ := (η.upd ⟨"a",.temp⟩ u).upd ⟨"j",.temp⟩ j
      change (Formula.act (hsFact "SessKeyC" [.var ⟨"S",.msg⟩, .var ⟨"k",.msg⟩]) "j").sat thy.equations thy.sig (Trace.ofLists trl) ζ at hj
      obtain ⟨jx,htj,cs,hcs,p,hp,hep⟩ := (Formula.sat_act _ _ _ _ _ _).1 hj
      have hsj : Fact.EqE thy.equations thy.sig (hsFact "SessKeyC" [s.1,k.1]) p := hep
      have hacc := inj_run_account hR (secNF k.1)
      have hbud : injBudget (secNF k.1) ns ≤ 1 := by unfold injBudget; split <;> omega
      have hcnt : injCount (secNF k.1) (trl.flatten : FactMultiset) ≤ 1 := by omega
      have hsame := inj_position_bound (secNF k.1) trl hcnt hacts hcs hf hp (inj_sess_mark hsa) (inj_sess_mark hsj)
      subst jx
      change ζ.time "i" = ζ.time "j"
      exact (Valuation.time_of_eq (show ζ.1 ⟨"i",.temp⟩ = tp (ix+1) from hti)).trans (Valuation.time_of_eq htj).symm
  · right
    refine ⟨u, ?_, ?_⟩
    · change (Formula.act (hsFact "LtkReveal" [.var ⟨"S",.msg⟩]) "r").sat thy.equations thy.sig (Trace.ofLists trl) (η.upd ⟨"r",.temp⟩ u)
      exact (Formula.sat_act _ _ _ _ _ _).2 ⟨a,rfl,bs,hbs,g,hg,he⟩
    · let ξ := η.upd ⟨"r",.temp⟩ u
      change ξ.time "r" < ξ.time "i"
      have hr : ξ.time "r" = (a : Rat) + 1 := Valuation.time_of_eq (show ξ.1 ⟨"r",.temp⟩ = tp (a+1) from rfl)
      have hi : ξ.time "i" = (ix : Rat) + 1 := Valuation.time_of_eq (show ξ.1 ⟨"i",.temp⟩ = tp (ix+1) from hti)
      rw [hr,hi]
      exact Rat.add_lt_add_right.2 (Rat.natCast_lt_natCast.2 ha)

theorem Client_session_key_honest_setup_verified : thy.ExistsTrace lemma_Client_session_key_honest_setup := by
  refine ⟨_, _, Theory.traces_of_run hs_run, ?_, ?_⟩
  · intro φ hφ
    simp only [thy, Set.mem_singleton_iff] at hφ
    subst φ
    intro θ
    simp only [restriction_Equality_Checks_Succeed, Formula.sat]
    intro x y i h
    change (Formula.act ⟨⟨"Eq", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i").sat thy.equations thy.sig (Trace.ofLists hsTrace) _ at h
    rw [Formula.sat_act] at h
    obtain ⟨n, _, acts, hn, f, hf, he⟩ := h
    rcases hs_action_cases hn hf with rfl | rfl | rfl | rfl | rfl <;>
      try (have ht := congrArg FactSymbol.name he.1; simp [kFact, hsFact] at ht)
    have hh := he.2
    simp only [Fact.subst_args, hsFact, List.map_cons, List.map_nil, Forall2.cons_iff, Forall2.nil_iff, and_true] at hh
    exact hh.1.trans hh.2.symm
  · intro θ
    simp only [lemma_Client_session_key_honest_setup, Formula.sat]
    let q : Rat := (↑(9 : Nat) : Rat) + 1
    refine ⟨⟨hsS, ⟨rfl, rfl⟩, by simp⟩, ⟨hsK, ⟨rfl, rfl⟩, by simp⟩, ⟨tp q, ⟨q, rfl⟩, by simp [tp]⟩, ?_, ?_⟩
    · change (Formula.act ⟨⟨"SessKeyC", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"k", .msg⟩]⟩ "i").sat thy.equations thy.sig (Trace.ofLists hsTrace) _
      rw [Formula.sat_act]
      exact ⟨9, rfl, [hsSess], rfl, hsSess, by simp, Fact.EqE.refl _ _ _⟩
    · rintro ⟨r, h⟩
      change (Formula.act ⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"S", .msg⟩]⟩ "r").sat thy.equations thy.sig (Trace.ofLists hsTrace) _ at h
      rw [Formula.sat_act] at h
      obtain ⟨n, _, acts, hn, f, hf, he⟩ := h
      rcases hs_action_cases hn hf with rfl | rfl | rfl | rfl | rfl <;> (have ht := congrArg FactSymbol.name he.1; simp [kFact, hsFact] at ht)

end LM_Tutorial

#print axioms LM_Tutorial.MSR_verified
#print axioms LM_Tutorial.Client_session_key_secrecy_verified
#print axioms LM_Tutorial.Client_auth_verified
#print axioms LM_Tutorial.Client_auth_injective_verified
#print axioms LM_Tutorial.Client_session_key_honest_setup_verified
