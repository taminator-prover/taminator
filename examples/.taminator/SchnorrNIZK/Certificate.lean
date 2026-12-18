import TamarinLib
open TamarinLib

namespace LM_SchnorrNIZK

/-- Tamarin rule:
  rule Register:
      [ Fr(~a) ]
    --[ Secret($U, ~a) ]->
      [ !Ltk($U, ~a), !Pk($U, sm(~a, G)), Out(sm(~a, G)) ]
-/

def rule_Register : Rule where
  name := "Register"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"a", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Secret", false, 2⟩, [.var ⟨"U", .pub⟩, .var ⟨"a", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"U", .pub⟩, .var ⟨"a", .fresh⟩]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"U", .pub⟩, .app ⟨"sm", 2⟩ [.var ⟨"a", .fresh⟩, .app ⟨"G", 0⟩ []]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"sm", 2⟩ [.var ⟨"a", .fresh⟩, .app ⟨"G", 0⟩ []]]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal:
      [ !Ltk($U, a) ]
    --[ Reveal($U) ]->
      [ Out(a) ]
-/

def rule_Reveal : Rule where
  name := "Reveal"
  prems := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"U", .pub⟩, .var ⟨"a", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Reveal", false, 1⟩, [.var ⟨"U", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"a", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Prove:
      let
          A = sm(a, G)
          V = sm(~v, G)
          c = h(<G, V, A, $U, $info>)
          r = sadd(~v, sneg(smul(a, c)))
      in
      [ !Ltk($U, a), Fr(~v) ]
    --[ Prove($U, A, $info) ]->
      [ Out(<$U, $info, V, r>) ]
-/

def rule_Prove : Rule where
  name := "Prove"
  prems := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"U", .pub⟩, .var ⟨"a", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"v", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Prove", false, 3⟩, [.var ⟨"U", .pub⟩, .app ⟨"sm", 2⟩ [.var ⟨"a", .msg⟩, .app ⟨"G", 0⟩ []], .var ⟨"info", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"U", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"info", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"v", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"sadd", 2⟩ [.var ⟨"v", .fresh⟩, .app ⟨"sneg", 1⟩ [.app ⟨"smul", 2⟩ [.var ⟨"a", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.app ⟨"G", 0⟩ [], .app ⟨"pair", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"v", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"pair", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"a", .msg⟩, .app ⟨"G", 0⟩ []], .app ⟨"pair", 2⟩ [.var ⟨"U", .pub⟩, .var ⟨"info", .pub⟩]]]]]]]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Verify:
      let
          c = h(<G, V, A, $U, $info>)
      in
      [ !Pk($U, A), In(<$U, $info, V, r>) ]
    --[ Eq(V, padd(sm(r, G), sm(c, A)))
      , Accept($U, A, $info) ]->
      [ ]
-/

def rule_Verify : Rule where
  name := "Verify"
  prems := ([⟨⟨"Pk", true, 2⟩, [.var ⟨"U", .pub⟩, .var ⟨"A", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"U", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"info", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .var ⟨"r", .msg⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"Eq", false, 2⟩, [.var ⟨"V", .msg⟩, .app ⟨"padd", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"G", 0⟩ []], .app ⟨"sm", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.app ⟨"G", 0⟩ [], .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"U", .pub⟩, .var ⟨"info", .pub⟩]]]]], .var ⟨"A", .msg⟩]]]⟩,
     ⟨⟨"Accept", false, 3⟩, [.var ⟨"U", .pub⟩, .var ⟨"A", .msg⟩, .var ⟨"info", .pub⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- restriction equality: "All x y #i. Eq(x, y)@#i ==> x = y" -/
def restriction_equality : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"y", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Eq", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i")
          (.eq (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩)))))

/-- lemma executable: exists-trace
  "Ex U A info #i. Accept(U, A, info)@#i & not (Ex V #j. Reveal(V)@#j)" -/
def lemma_executable : Formula :=
  .ex ⟨"U", .msg⟩ (
    .ex ⟨"A", .msg⟩ (
      .ex ⟨"info", .msg⟩ (
        .ex ⟨"i", .temp⟩ (
          .and
            (.act ⟨⟨"Accept", false, 3⟩, [.var ⟨"U", .msg⟩, .var ⟨"A", .msg⟩, .var ⟨"info", .msg⟩]⟩ "i")
            (.not (.ex ⟨"V", .msg⟩ (
                .ex ⟨"j", .temp⟩ (
                  .act ⟨⟨"Reveal", false, 1⟩, [.var ⟨"V", .msg⟩]⟩ "j"))))))))

/-- lemma soundness: all-traces
  "All U A info #i. Accept(U, A, info)@#i
     ==> (Ex #j. Prove(U, A, info)@#j & #j < #i) | (Ex #j. Reveal(U)@#j & #j < #i)" -/
def lemma_soundness : Formula :=
  .all ⟨"U", .msg⟩ (
    .all ⟨"A", .msg⟩ (
      .all ⟨"info", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Accept", false, 3⟩, [.var ⟨"U", .msg⟩, .var ⟨"A", .msg⟩, .var ⟨"info", .msg⟩]⟩ "i")
            (.or
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"Prove", false, 3⟩, [.var ⟨"U", .msg⟩, .var ⟨"A", .msg⟩, .var ⟨"info", .msg⟩]⟩ "j")
                  (.tplt "j" "i")))
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"Reveal", false, 1⟩, [.var ⟨"U", .msg⟩]⟩ "j")
                  (.tplt "j" "i"))))))))

/-- lemma key_secrecy: all-traces
  "All U a #i. Secret(U, a)@#i ==> not (Ex #j. K(a)@#j) | (Ex #j. Reveal(U)@#j)" -/
def lemma_key_secrecy : Formula :=
  .all ⟨"U", .msg⟩ (
    .all ⟨"a", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Secret", false, 2⟩, [.var ⟨"U", .msg⟩, .var ⟨"a", .msg⟩]⟩ "i")
          (.or
            (.not (.ex ⟨"j", .temp⟩ (
                .act ⟨⟨"K", true, 1⟩, [.var ⟨"a", .msg⟩]⟩ "j")))
            (.ex ⟨"j", .temp⟩ (
              .act ⟨⟨"Reveal", false, 1⟩, [.var ⟨"U", .msg⟩]⟩ "j"))))))

/-- theory SchnorrNIZK -/
def thy : Theory where
  name := "SchnorrNIZK"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"h", 1⟩, ⟨"sadd", 2⟩, ⟨"sneg", 1⟩, ⟨"szero", 0⟩, ⟨"smul", 2⟩, ⟨"sone", 0⟩, ⟨"padd", 2⟩, ⟨"pneg", 1⟩, ⟨"pzero", 0⟩, ⟨"sm", 2⟩, ⟨"G", 0⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"sadd", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .app ⟨"sadd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"x", .msg⟩]⟩,
    ⟨.app ⟨"sadd", 2⟩ [.app ⟨"sadd", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .var ⟨"z", .msg⟩], .app ⟨"sadd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"sadd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]]⟩,
    ⟨.app ⟨"sadd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"szero", 0⟩ []], .var ⟨"x", .msg⟩⟩,
    ⟨.app ⟨"sadd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"sneg", 1⟩ [.var ⟨"x", .msg⟩]], .app ⟨"szero", 0⟩ []⟩,
    ⟨.app ⟨"smul", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .app ⟨"smul", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"x", .msg⟩]⟩,
    ⟨.app ⟨"smul", 2⟩ [.app ⟨"smul", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .var ⟨"z", .msg⟩], .app ⟨"smul", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"smul", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]]⟩,
    ⟨.app ⟨"smul", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"sone", 0⟩ []], .var ⟨"x", .msg⟩⟩,
    ⟨.app ⟨"smul", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"sadd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]], .app ⟨"sadd", 2⟩ [.app ⟨"smul", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .app ⟨"smul", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"z", .msg⟩]]⟩,
    ⟨.app ⟨"padd", 2⟩ [.var ⟨"p", .msg⟩, .var ⟨"q", .msg⟩], .app ⟨"padd", 2⟩ [.var ⟨"q", .msg⟩, .var ⟨"p", .msg⟩]⟩,
    ⟨.app ⟨"padd", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"p", .msg⟩, .var ⟨"q", .msg⟩], .var ⟨"r", .msg⟩], .app ⟨"padd", 2⟩ [.var ⟨"p", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"q", .msg⟩, .var ⟨"r", .msg⟩]]⟩,
    ⟨.app ⟨"padd", 2⟩ [.var ⟨"p", .msg⟩, .app ⟨"pzero", 0⟩ []], .var ⟨"p", .msg⟩⟩,
    ⟨.app ⟨"padd", 2⟩ [.var ⟨"p", .msg⟩, .app ⟨"pneg", 1⟩ [.var ⟨"p", .msg⟩]], .app ⟨"pzero", 0⟩ []⟩,
    ⟨.app ⟨"sm", 2⟩ [.app ⟨"sadd", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .var ⟨"p", .msg⟩], .app ⟨"padd", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"p", .msg⟩], .app ⟨"sm", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"p", .msg⟩]]⟩,
    ⟨.app ⟨"sm", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"p", .msg⟩, .var ⟨"q", .msg⟩]], .app ⟨"padd", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"p", .msg⟩], .app ⟨"sm", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"q", .msg⟩]]⟩,
    ⟨.app ⟨"sm", 2⟩ [.app ⟨"smul", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .var ⟨"p", .msg⟩], .app ⟨"sm", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"sm", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"p", .msg⟩]]⟩,
    ⟨.app ⟨"sm", 2⟩ [.app ⟨"sone", 0⟩ [], .var ⟨"p", .msg⟩], .var ⟨"p", .msg⟩⟩}
  rules := {rule_Register, rule_Reveal, rule_Prove, rule_Verify}
  restrictions := {restriction_equality}
  lemmata := {.existsTrace "executable" lemma_executable, .forallTrace "soundness" lemma_soundness, .forallTrace "key_secrecy" lemma_key_secrecy}

/-! ## Lemma library -/

def snGood (t : Term) : Prop := t.wellSorted thy.sig ∧ t.sort ≼ TSort.msg

def snReady (r : Rule) : Prop :=
  (∀ f ∈ r.concs, ∀ t ∈ f.args, snGood t) ∧
  (∀ f ∈ r.concs, ∀ v, Term.var v ∈ f.subTerms →
    v.sort = .pub ∨ ∃ p ∈ r.prems, Term.var v ∈ p.args)

def snClean (r : Rule) : Prop :=
  ∀ f ∈ r.prems + r.acts + r.concs, ∀ t ∈ f.subTerms, !t.isFreshName

def snNoFr (r : Rule) : Prop := ∀ x, frFact x ∉ r.concs

theorem sn_arg_mem : ∃(_ : True), ∀ (x : Term) (ts : List Term), x ∈ Term.argSubTerms ts ↔ ∃ t ∈ ts, x ∈ t.subTerms := by
  refine ⟨trivial, ?_⟩
  intro x ts
  induction ts with
  | nil => simp [Term.argSubTerms]
  | cons a as ih => simp [Term.argSubTerms, ih, List.mem_cons, exists_eq_or_imp]

theorem sn_good_subst : ∀ (σ : Subst), (∀ v, snGood (σ v) ↔ v.sort ≼ TSort.msg) → ∀ t : Term, snGood (t.subst σ) ↔ snGood t := by
  intro σ hσ t
  cases t with
  | var v => simpa [snGood] using hσ v
  | const c => rfl
  | app f ts =>
    simp only [snGood, Term.subst_app', Term.sort_app, TSort.subsort_refl, and_true, Term.wellSorted_app, List.length_map, List.forall_mem_map]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    apply forall_congr' (fun a => imp_congr_right (fun ha => ?_))
    have ih := sn_good_subst σ hσ a
    unfold snGood at ih
    simpa only [and_comm] using ih
  termination_by σ hσ t => sizeOf t
  decreasing_by
    have := List.sizeOf_lt_of_mem ha
    simp_wf
    omega

theorem sn_val_good : ∀ {σ : Subst}, σ.wellSorted thy.sig → ∀ v, snGood (σ v) ↔ v.sort ≼ TSort.msg := by
  intro σ hσ v
  have hw := (hσ v).1
  have hs := (hσ v).2
  unfold snGood
  rw [and_iff_right hw]
  cases v with
  | mk n s =>
    cases he : (σ ⟨n, s⟩).sort <;> cases s <;> simp_all [TSort.subsort]

theorem sn_pair_mem : ∀ {as bs : List Term} {R : Term → Term → Prop}, List.Forall₂ R as bs → ∀ a ∈ as, ∃ b ∈ bs, R a b := by
  intro as bs R h
  induction h with
  | nil => simp
  | @cons a b as bs hab _ ih =>
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨b, List.mem_cons_self, hab⟩
    · obtain ⟨u, hu, he⟩ := ih _ ht
      exact ⟨u, List.mem_cons_of_mem _ hu, he⟩

theorem sn_eq_sorts : ∀ e ∈ thy.equations, e.lhs.sort = .msg ∧ e.rhs.sort = .msg := by
  intro e he
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem sn_eq_good : ∀ {t u}, EqE thy.equations thy.sig t u → (snGood t ↔ snGood u) := by
  intro t u h
  refine EqE.rec (motive_1 := fun t u _ => snGood t ↔ snGood u) (motive_2 := fun _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · exact fun _ => Iff.rfl
  · exact fun _ ih => ih.symm
  · exact fun _ _ h₁ h₂ => h₁.trans h₂
  · intro f ts us _ ht hu _
    simp [snGood, ht, hu]
  · intro σ t u _ hσ ih
    rw [sn_good_subst σ (sn_val_good hσ), sn_good_subst σ (sn_val_good hσ)]
    exact ih
  · intro e he hw
    obtain ⟨hl, hr⟩ := sn_eq_sorts e he
    simp [snGood, hl, hr, hw.1, hw.2.1]
  · trivial
  · intros; trivial

theorem sn_subst_avoids : ∀ (x : Term) (τ : Subst), x.isFreshName → ∀ t : Term, x ∉ t.subTerms → (∀ v, Term.var v ∈ t.subTerms → x ∉ (τ v).subTerms) → x ∉ (t.subst τ).subTerms := by
  intro x τ hx
  refine fun t => match t with
  | .const c => fun ht _ => ht
  | .var v => fun _ hv => hv v (by simp [Term.subTerms])
  | .app f ts => fun ht hv => by
    rw [Term.subst_app']
    simp only [Term.subTerms, Set.mem_union, Set.mem_singleton_iff, not_or]
    refine ⟨fun h => ?_, ?_⟩
    · rw [h] at hx; exact Bool.false_ne_true hx
    · rw [sn_arg_mem.2]
      rintro ⟨u, hu, hxu⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
      have hmem : ∀ y, y ∈ a.subTerms → y ∈ (Term.app f ts).subTerms := fun y hy =>
        Set.mem_union_right _ ((sn_arg_mem.2 y ts).2 ⟨a, ha, hy⟩)
      exact sn_subst_avoids x τ hx a (fun hh => ht (hmem _ hh)) (fun v hh => hv v (hmem _ hh)) hxu
  termination_by x τ hx t => sizeOf t
  decreasing_by
    have := List.sizeOf_lt_of_mem ha
    simp_wf
    omega

theorem sn_concs_cong : ∀ {r : Rule} {σ τ : Subst}, snReady r → (∀ v, EqE thy.equations thy.sig (σ v) (τ v)) → (∀ v, snGood (σ v) ↔ v.sort ≼ TSort.msg) → FactMultiset.EqE thy.equations thy.sig (r.concs.map (Fact.subst σ)) (r.concs.map (Fact.subst τ)) := by
  intro r σ τ hr he hs
  have ht : ∀ v, snGood (τ v) ↔ v.sort ≼ TSort.msg := fun v => (sn_eq_good (he v)).symm.trans (hs v)
  unfold FactMultiset.EqE
  rw [Multiset.rel_map]
  have h : ∀ f ∈ r.concs, Fact.EqE thy.equations thy.sig (f.subst σ) (f.subst τ) := by
    intro f hf
    refine ⟨rfl, EqE.subst_congList σ τ he f.args ?_ ?_⟩
    · exact fun t hm => ((sn_good_subst σ hs t).2 (hr.1 f hf t hm)).1
    · exact fun t hm => ((sn_good_subst τ ht t).2 (hr.1 f hf t hm)).1
  generalize r.concs = s at *
  induction s using Multiset.induction_on with
  | empty => exact .zero
  | cons f s ih =>
    exact .cons (h f (by simp)) (ih (fun g hg => h g (by simp [hg])))

theorem sn_prem_replacement : ∀ {r ρ : Rule} {σ : Subst} {x : Term} {v : Var}, ρ.EqE thy.equations thy.sig (r.subst σ) → (∀ p ∈ ρ.prems, x ∉ p.subTerms) → (∃ p ∈ r.prems, Term.var v ∈ p.args) → ∃ u, EqE thy.equations thy.sig (σ v) u ∧ x ∉ u.subTerms := by
  intro r ρ σ x v he hn h
  obtain ⟨p, hp, hv⟩ := h
  have hm : p.subst σ ∈ (r.subst σ).prems := Multiset.mem_map.2 ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hEq⟩ := he.2.1.symm.mem hm
  have ha : σ v ∈ (p.subst σ).args := List.mem_map.2 ⟨Term.var v, hv, rfl⟩
  obtain ⟨u, hu, heu⟩ := sn_pair_mem hEq.2 _ ha
  exact ⟨u, heu, fun hh => hn q hq ((sn_arg_mem.2 x q.args).2 ⟨u, hu, hh⟩)⟩

theorem sn_pub_avoids : ∀ {σ : Subst} {x : Term} {v : Var}, σ.valuation thy.sig → x.isFreshName → v.sort = .pub → x ∉ (σ v).subTerms := by
  intro σ x v hσ hx hv
  have hg := hσ.1 v
  have hs := (hσ.2 v).2
  rw [hv] at hs
  cases he : σ v with
  | var w => simp [he] at hg
  | app f ts => simp [he, TSort.subsort] at hs
  | const c =>
    cases c with
    | fresh n => simp [he, TSort.subsort] at hs
    | time q => simp [he, TSort.subsort] at hs
    | pub n =>
      rw [Term.subTerms, Set.mem_singleton_iff]
      intro h
      rw [h] at hx
      exact Bool.false_ne_true hx

theorem sn_mdarg_var : ∀ {k : Nat} {t : Term}, t ∈ MD.args k → ∃ v : Var, t = Term.var v ∧ v.sort = .msg := by
  intro k t h
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
  exact ⟨_, rfl, rfl⟩

theorem sn_msr3_instance : ∀ {r ρ : Rule} {σ : Subst}, snClean r → snReady r → σ.valuation thy.sig → ρ.EqE thy.equations thy.sig (r.subst σ) → ∀ x, (∀ r', ρ.concs.EqE thy.equations thy.sig r' → ∃ f ∈ r', x ∈ f.subTerms ∧ x.isFreshName) → ∃ p ∈ ρ.prems, x ∈ p.subTerms := by
  classical
  intro r ρ σ hc hr hσ he x hx
  by_contra hn
  have hp : ∀ p ∈ ρ.prems, x ∉ p.subTerms := fun p hm ht => hn ⟨p, hm, ht⟩
  obtain ⟨_, _, _, hxf⟩ := hx _ (FactMultiset.EqE.refl _ _ _)
  let P : Var → Term → Prop := fun v t => EqE thy.equations thy.sig (σ v) t ∧ x ∉ t.subTerms
  let τ : Subst := fun v => if h : ∃ t, P v t then Classical.choose h else σ v
  have hτeq : ∀ v, EqE thy.equations thy.sig (σ v) (τ v) := by
    intro v
    unfold τ
    split
    · rename_i h; exact (Classical.choose_spec h).1
    · exact EqE.refl _
  have hce := sn_concs_cong hr hτeq (sn_val_good hσ.2)
  obtain ⟨f, hf, hxf', _⟩ := hx _ (he.2.2.2.trans hce)
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 hf
  obtain ⟨t, ht, hxt⟩ := (sn_arg_mem.2 x (g.subst τ).args).1 hxf'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ht
  refine sn_subst_avoids x τ hxf a (fun hm => ?_) (fun v hv => ?_) hxt
  · have hclean := hc g (Multiset.mem_add.2 (.inr hg)) x ((sn_arg_mem.2 x g.args).2 ⟨a, ha, hm⟩)
    simpa [hxf] using hclean
  · have he' : ∃ t, P v t := by
      rcases hr.2 g hg v ((sn_arg_mem.2 (.var v) g.args).2 ⟨a, ha, hv⟩) with hpub | hpre
      · exact ⟨σ v, EqE.refl _, sn_pub_avoids hσ hxf hpub⟩
      · exact sn_prem_replacement he hp hpre
    unfold τ
    rw [dif_pos he']
    exact (Classical.choose_spec he').2

theorem sn_rules_fixed : ∀ r, (r ∈ thy.rules ∨ r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub) → snClean r ∧ snNoFr r ∧ snReady r := by
  intro r h
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;>
    simp [snClean, snNoFr, snReady, rule_Register, rule_Reveal, rule_Prove, rule_Verify, MD.out, MD.inn, MD.fresh, MD.pub, MD.x, snGood, kFact, frFact, Multiset.mem_coe, Fact.subTerms, Term.argSubTerms, Term.subTerms, Term.isFreshName, thy, Term.wellSorted, or_imp, forall_and]

theorem sn_fn_noFr : ∀ f : FunctionSymbol, snNoFr (MD.fn f) := by
  intro f x
  simp [MD.fn, frFact, kFact]

theorem sn_fn_ready : ∀ f ∈ thy.sig.symbols, snReady (MD.fn f) := by
  intro f hf
  constructor
  · intro g hg t ht
    simp only [MD.fn, Multiset.mem_singleton] at hg
    subst g
    change t ∈ [Term.app f (MD.args f.arity)] at ht
    simp only [List.mem_singleton] at ht
    subst t
    refine ⟨(Term.wellSorted_app _ _ _).2 ⟨hf, by simp [MD.args], ?_⟩, rfl⟩
    intro a ha
    obtain ⟨v, rfl, hv⟩ := sn_mdarg_var ha
    simp [hv]
  · intro g hg v hv
    simp only [MD.fn, Multiset.mem_singleton] at hg
    subst g
    simp only [Fact.subTerms, kFact, Term.argSubTerms, Set.union_empty, Term.subTerms, Set.mem_union, Set.mem_singleton_iff] at hv
    rcases hv with h | h
    · cases h
    · obtain ⟨a, ha, hva⟩ := (sn_arg_mem.2 (.var v) (MD.args f.arity)).1 h
      obtain ⟨w, rfl, _⟩ := sn_mdarg_var ha
      simp only [Term.subTerms, Set.mem_singleton_iff, Term.var.injEq] at hva
      subst w
      exact Or.inr ⟨kFact (.var v), by simpa only [MD.fn, Multiset.mem_coe] using List.mem_map_of_mem ha, by simp [kFact]⟩

theorem sn_fn_clean : ∀ f : FunctionSymbol, snClean (MD.fn f) := by
  intro f g hg t ht
  simp only [MD.fn, Multiset.add_zero, Multiset.mem_add, Multiset.mem_coe, List.mem_map, Multiset.mem_singleton] at hg
  rcases hg with ⟨a, ha, rfl⟩ | rfl
  · obtain ⟨v, rfl, _⟩ := sn_mdarg_var ha
    simp [Fact.subTerms, kFact, Term.argSubTerms, Term.subTerms] at ht
    subst t
    rfl
  · simp only [Fact.subTerms, kFact, Term.argSubTerms, Set.union_empty, Term.subTerms, Set.mem_union, Set.mem_singleton_iff] at ht
    rcases ht with rfl | ht
    · rfl
    · obtain ⟨a, ha, hta⟩ := (sn_arg_mem.2 t (MD.args f.arity)).1 ht
      obtain ⟨v, rfl, _⟩ := sn_mdarg_var ha
      simp [Term.subTerms] at hta
      subst t
      rfl

def snG : Term := .app ⟨"G", 0⟩ []
def snSM (a p : Term) : Term := .app ⟨"sm", 2⟩ [a,p]
def snSA (a b : Term) : Term := .app ⟨"sadd", 2⟩ [a,b]
def snPA (a b : Term) : Term := .app ⟨"padd", 2⟩ [a,b]
def snMul (a b : Term) : Term := .app ⟨"smul", 2⟩ [a,b]
def snNeg (a : Term) : Term := .app ⟨"sneg", 1⟩ [a]
def snPair (a b : Term) : Term := .app ⟨"pair", 2⟩ [a,b]
def snZero : Term := .app ⟨"szero", 0⟩ []
def snEA : Term := .const (.fresh "key")
def snEV : Term := .const (.fresh "nonce")
def snEU : Term := .const (.pub "user")
def snEI : Term := .const (.pub "context")
def snEP : Term := snSM snEA snG
def snEC : Term := snSM snEV snG
def snEH : Term := .app ⟨"h", 1⟩ [snPair snG (snPair snEC (snPair snEP (snPair snEU snEI)))]
def snER : Term := snSA snEV (snNeg (snMul snEA snEH))
def snEM : Term := snPair snEU (snPair snEI (snPair snEC snER))
def snELtk : Fact := ⟨⟨"Ltk", true, 2⟩, [snEU,snEA]⟩
def snEPk : Fact := ⟨⟨"Pk", true, 2⟩, [snEU,snEP]⟩
def snEOut (t : Term) : Fact := ⟨⟨"Out", false, 1⟩, [t]⟩
def snEIn (t : Term) : Fact := ⟨⟨"In", false, 1⟩, [t]⟩
def snESecret : Fact := ⟨⟨"Secret", false, 2⟩, [snEU,snEA]⟩
def snEProve : Fact := ⟨⟨"Prove", false, 3⟩, [snEU,snEP,snEI]⟩
def snEAccept : Fact := ⟨⟨"Accept", false, 3⟩, [snEU,snEP,snEI]⟩
def snEEq : Fact := ⟨⟨"Eq", false, 2⟩, [snEC, snPA (snSM snER snG) (snSM snEH snEP)]⟩
def snETrace : List (List Fact) := [[], [snESecret], [], [snEProve], [], [kFact snEM], [snEEq,snEAccept]]

theorem snE_run : Run thy.equations thy.sig thy.protocol [snELtk, snEPk, snEOut snEP, kFact snEM] snETrace [snEV,snEA] := by
  have run0 : Run thy.equations thy.sig thy.protocol [] [] [] := .nil
  have run1 : Run thy.equations thy.sig thy.protocol [frFact snEA] [[]] [snEA] := run0.freshValue "key" (by simp)
  have run2 : Run thy.equations thy.sig thy.protocol [snELtk,snEPk,snEOut snEP] [[],[snESecret]] [snEA] := by
    refine Run.step_exact rule_Register (Subst.ofList [(⟨"a", .fresh⟩, snEA),(⟨"U", .pub⟩, snEU)]) [] run1 (Theory.mem_allRules_of_mem (by simp [thy])) (Subst.valuation_ofList _ (by simp [snEA,snEU])) (by decide) ?_ rfl rfl
    simp [rule_Register]
  have run3 : Run thy.equations thy.sig thy.protocol [snELtk,snEPk,snEOut snEP,frFact snEV] [[],[snESecret],[]] [snEV,snEA] := run2.freshValue "nonce" (by decide)
  have run4 : Run thy.equations thy.sig thy.protocol [snELtk,snEPk,snEOut snEP,snEOut snEM] [[],[snESecret],[],[snEProve]] [snEV,snEA] := by
    refine Run.step_exact rule_Prove (Subst.ofList [(⟨"a", .msg⟩, snEA),(⟨"U", .pub⟩, snEU),(⟨"v", .fresh⟩, snEV),(⟨"info", .pub⟩, snEI)]) [snELtk,snEPk,snEOut snEP] run3 (Theory.mem_allRules_of_mem (by simp [thy])) (Subst.valuation_ofList _ (by simp [snEA,snEU,snEV,snEI])) (by decide) ?_ rfl rfl
    intro p hp hpp
    simp [rule_Prove] at hp
    rcases hp with rfl | rfl
    · exact List.mem_cons_self
    · contradiction
  have run5 : Run thy.equations thy.sig thy.protocol [snELtk,snEPk,snEOut snEP,kFact snEM] [[],[snESecret],[],[snEProve],[]] [snEV,snEA] := by
    refine Run.step_exact MD.out (Subst.ofList [(⟨"x.0", .msg⟩, snEM)]) [snELtk,snEPk,snEOut snEP] run4 (Theory.md_mem_allRules (MD.out_mem _)) (Subst.valuation_ofList _ ?_) (by decide) ?_ rfl rfl
    · simp [snEM,snEU,snEI,snEC,snER,snEH,snEP,snEA,snEV,snG,snSM,snSA,snMul,snNeg,snPair,Term.wellSorted,thy]
    · simp [MD.out]
  have run6 : Run thy.equations thy.sig thy.protocol [snELtk,snEPk,snEOut snEP,kFact snEM,snEIn snEM] [[],[snESecret],[],[snEProve],[],[kFact snEM]] [snEV,snEA] := by
    refine Run.step_exact MD.inn (Subst.ofList [(⟨"x.0", .msg⟩, snEM)]) [snELtk,snEPk,snEOut snEP,kFact snEM] run5 (Theory.md_mem_allRules (MD.inn_mem _)) (Subst.valuation_ofList _ ?_) (by decide) ?_ rfl rfl
    · simp [snEM,snEU,snEI,snEC,snER,snEH,snEP,snEA,snEV,snG,snSM,snSA,snMul,snNeg,snPair,Term.wellSorted,thy]
    · intro p hp _
      simp [MD.inn] at hp
      subst p
      decide
  refine Run.step_exact rule_Verify (Subst.ofList [(⟨"U", .pub⟩, snEU),(⟨"A", .msg⟩, snEP),(⟨"info", .pub⟩, snEI),(⟨"V", .msg⟩, snEC),(⟨"r", .msg⟩, snER)]) [snELtk,snEPk,snEOut snEP,kFact snEM] run6 (Theory.mem_allRules_of_mem (by simp [thy])) (Subst.valuation_ofList _ ?_) (by decide) ?_ rfl rfl
  · simp [snEU,snEI,snEC,snER,snEH,snEP,snEA,snEV,snG,snSM,snSA,snMul,snNeg,snPair,Term.wellSorted,thy]
  · intro p hp hpp
    simp [rule_Verify] at hp
    rcases hp with rfl | rfl
    · decide
    · contradiction

theorem snE_congr : ∀ (f : FunctionSymbol) {a b c d : Term}, EqE thy.equations thy.sig a b → EqE thy.equations thy.sig c d → (Term.app f [a,c]).wellSorted thy.sig → (Term.app f [b,d]).wellSorted thy.sig → EqE thy.equations thy.sig (Term.app f [a,c]) (Term.app f [b,d]) := by
  intro f a b c d hab hcd hl hr
  exact EqE.app f (.cons hab (.cons hcd .nil)) hl hr

theorem snE_cancel : ∀ {v t : Term}, snGood v → snGood t → EqE thy.equations thy.sig (snSA (snSA v (snNeg t)) t) v := by
  intro v t hv ht
  let x := Term.var ⟨"x", .msg⟩
  let y := Term.var ⟨"y", .msg⟩
  let z := Term.var ⟨"z", .msg⟩
  have hv' := hv.1
  have ht' := ht.1
  simp only [thy] at hv' ht'
  have assoc : EqE thy.equations thy.sig (snSA (snSA v (snNeg t)) t) (snSA v (snSA (snNeg t) t)) := by
    exact EqE.ax ⟨snSA (snSA x y) z, snSA x (snSA y z)⟩ (Subst.ofList [(⟨"x", .msg⟩, v),(⟨"y", .msg⟩, snNeg t),(⟨"z", .msg⟩, t)]) (by simp [thy,x,y,z,snSA]) (by simp [Equation.wellSorted,snSA,x,y,z,Term.wellSorted,thy]) (Subst.wellSorted_ofList _ (by simp [hv',hv.2,ht',ht.2,snNeg,Term.wellSorted,thy]))
  have swap : EqE thy.equations thy.sig (snSA (snNeg t) t) (snSA t (snNeg t)) := by
    exact EqE.ax ⟨snSA x y, snSA y x⟩ (Subst.ofList [(⟨"x", .msg⟩, snNeg t),(⟨"y", .msg⟩, t)]) (by simp [thy,x,y,snSA]) (by simp [Equation.wellSorted,snSA,x,y,Term.wellSorted,thy]) (Subst.wellSorted_ofList _ (by simp [ht',ht.2,snNeg,Term.wellSorted,thy]))
  have inv : EqE thy.equations thy.sig (snSA t (snNeg t)) snZero := by
    exact EqE.ax ⟨snSA x (snNeg x), snZero⟩ (Subst.ofList [(⟨"x", .msg⟩, t)]) (by simp [thy,x,snSA,snNeg,snZero]) (by simp [Equation.wellSorted,snSA,snNeg,snZero,x,Term.wellSorted,thy]) (Subst.wellSorted_ofList _ (by simp [ht.1,ht.2]))
  have unit : EqE thy.equations thy.sig (snSA v snZero) v := by
    exact EqE.ax ⟨snSA x snZero, x⟩ (Subst.ofList [(⟨"x", .msg⟩, v)]) (by simp [thy,x,snSA,snZero]) (by simp [Equation.wellSorted,snSA,snZero,x,Term.wellSorted,thy]) (Subst.wellSorted_ofList _ (by simp [hv.1,hv.2]))
  refine assoc.trans ((EqE.app ⟨"sadd",2⟩ (.cons (.refl v) (.cons (swap.trans inv) .nil)) ?_ ?_).trans unit)
  all_goals simp [snSA,snNeg,snZero,Term.wellSorted,thy,hv',hv.2,ht',ht.2]

theorem snE_combine : EqE thy.equations thy.sig (snPA (snSM snER snG) (snSM snEH snEP)) (snSM (snSA snER (snMul snEA snEH)) snG) := by
  let x := Term.var ⟨"x", .msg⟩
  let y := Term.var ⟨"y", .msg⟩
  let p := Term.var ⟨"p", .msg⟩
  have comm : EqE thy.equations thy.sig (snMul snEH snEA) (snMul snEA snEH) := by
    exact EqE.ax ⟨snMul x y, snMul y x⟩ (Subst.ofList [(⟨"x", .msg⟩, snEH), (⟨"y", .msg⟩, snEA)]) (by simp [thy,snMul,x,y]) (by simp [thy,Equation.wellSorted,Term.wellSorted,snMul,x,y]) (Subst.wellSorted_ofList _ (by simp [thy,Term.wellSorted,snEH,snEA,snEC,snEP,snSM,snG,snPair,snEV,snEU,snEI]))
  have comp : EqE thy.equations thy.sig (snSM (snMul snEH snEA) snG) (snSM snEH snEP) := by
    exact EqE.ax ⟨snSM (snMul x y) p, snSM x (snSM y p)⟩ (Subst.ofList [(⟨"x", .msg⟩, snEH), (⟨"y", .msg⟩, snEA), (⟨"p", .msg⟩, snG)]) (by simp [thy,snMul,snSM,x,y,p]) (by simp [thy,Equation.wellSorted,Term.wellSorted,snMul,snSM,x,y,p]) (Subst.wellSorted_ofList _ (by simp [thy,Term.wellSorted,snEH,snEA,snEC,snEP,snSM,snG,snPair,snEV,snEU,snEI]))
  have dist : EqE thy.equations thy.sig (snSM (snSA snER (snMul snEA snEH)) snG) (snPA (snSM snER snG) (snSM (snMul snEA snEH) snG)) := by
    exact EqE.ax ⟨snSM (snSA x y) p, snPA (snSM x p) (snSM y p)⟩ (Subst.ofList [(⟨"x", .msg⟩, snER), (⟨"y", .msg⟩, snMul snEA snEH), (⟨"p", .msg⟩, snG)]) (by simp [thy,snSA,snPA,snSM,x,y,p]) (by simp [thy,Equation.wellSorted,Term.wellSorted,snSA,snPA,snSM,x,y,p]) (Subst.wellSorted_ofList _ (by simp [thy,Term.wellSorted,snER,snSA,snNeg,snMul,snEH,snEA,snEC,snEP,snSM,snG,snPair,snEV,snEU,snEI]))
  have smcomm : EqE thy.equations thy.sig (snSM (snMul snEH snEA) snG) (snSM (snMul snEA snEH) snG) := by
    refine snE_congr ⟨"sm",2⟩ comm (.refl snG) ?_ ?_ <;> simp [thy,Term.wellSorted,snMul,snEH,snEA,snEC,snEP,snSM,snG,snPair,snEV,snEU,snEI]
  refine (snE_congr ⟨"padd",2⟩ (.refl (snSM snER snG)) (comp.symm.trans smcomm) ?_ ?_).trans dist.symm <;>
    simp [thy,Term.wellSorted,snER,snSA,snNeg,snMul,snEH,snEA,snEC,snEP,snSM,snG,snPair,snEV,snEU,snEI]

theorem snE_property : lemma_executable.holds thy.equations thy.sig (Trace.ofLists snETrace) := by
  intro θ
  unfold lemma_executable
  let q : Rat := ((6 : Nat) : Rat) + 1
  refine ⟨⟨snEU, ⟨rfl,rfl⟩, by simp [snEU]⟩, ⟨snEP, ⟨rfl,rfl⟩, by simp [snEP,snSM,snEA,snG,Term.wellSorted,thy]⟩, ⟨snEI, ⟨rfl,rfl⟩, by simp [snEI]⟩, ⟨tp q, ⟨q,rfl⟩, by simp [tp]⟩, ?_, ?_⟩
  · apply (Formula.sat_act _ _ snETrace ⟨⟨"Accept", false, 3⟩, [.var ⟨"U", .msg⟩, .var ⟨"A", .msg⟩, .var ⟨"info", .msg⟩]⟩ "i" _).2
    exact ⟨6, rfl, [snEEq,snEAccept], rfl, snEAccept, by simp, Fact.EqE.refl _ _ _⟩
  · rintro ⟨V,j,h⟩
    obtain ⟨n, _, acts, hacts, g, hg, he⟩ := (Formula.sat_act _ _ snETrace ⟨⟨"Reveal", false, 1⟩, [.var ⟨"V", .msg⟩]⟩ "j" _).1 h
    have hm := List.mem_of_getElem? hacts
    simp only [snETrace, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    all_goals first | (subst g; exact (by decide : (⟨"Reveal",false,1⟩ : FactSymbol) ≠ _) he.1) | (rcases hg with rfl | rfl <;> exact (by decide : (⟨"Reveal",false,1⟩ : FactSymbol) ≠ _) he.1)

theorem snE_admissible : thy.Admissible (Trace.ofLists snETrace) := by
  intro φ hφ
  simp only [thy, Set.mem_singleton_iff] at hφ
  subst φ
  unfold restriction_equality
  intro θ x y i h
  obtain ⟨n, _, acts, hacts, g, hg, he⟩ := (Formula.sat_act _ _ snETrace ⟨⟨"Eq", false, 2⟩,[.var ⟨"x", .msg⟩,.var ⟨"y", .msg⟩]⟩ "i" _).1 h
  have hm := List.mem_of_getElem? hacts
  simp only [snETrace, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  all_goals try (subst g; exact False.elim ((by decide : (⟨"Eq",false,2⟩ : FactSymbol) ≠ _) he.1))
  rcases hg with rfl | rfl
  · have hcancel : EqE thy.equations thy.sig (snSA snER (snMul snEA snEH)) snEV := by
      apply snE_cancel <;> simp [snGood,thy,Term.wellSorted,snMul,snEH,snEA,snEC,snEP,snSM,snG,snPair,snEV,snEU,snEI]
    have htotal : EqE thy.equations thy.sig (snPA (snSM snER snG) (snSM snEH snEP)) snEC := by
      refine snE_combine.trans (snE_congr ⟨"sm",2⟩ hcancel (.refl snG) ?_ ?_) <;>
        simp [thy,Term.wellSorted,snER,snSA,snNeg,snMul,snEH,snEA,snEC,snEP,snSM,snG,snPair,snEV,snEU,snEI]
    have ha := he.2
    simp only [Fact.subst_args, List.map_cons, List.map_nil, snEEq, Term.subst_var, Forall2.cons_iff, Forall2.nil_iff, and_true] at ha
    exact ha.1.trans (htotal.symm.trans ha.2.symm)
  · exact False.elim ((by decide : (⟨"Eq",false,2⟩ : FactSymbol) ≠ _) he.1)

structure SnVal where
  b : Int
  a : Int
  p : Int
  w : List Nat → Int

def snZ : SnVal := ⟨0,0,0,fun _ => 0⟩
def snB (b : Int) : SnVal := ⟨b,0,0,fun _ => 0⟩
def snK : SnVal := ⟨0,1,0,fun _ => 0⟩
def snVAdd (x y : SnVal) : SnVal := ⟨x.b+y.b,x.a+y.a,x.p+y.p,fun n => x.w n+y.w n⟩
def snVNeg (x : SnVal) : SnVal := ⟨-x.b,-x.a,-x.p,fun n => -x.w n⟩
def snVMul (x y : SnVal) : SnVal := ⟨x.b*y.b,x.b*y.a + y.b*x.a,x.b*y.p + y.b*x.p,fun n => x.b*y.w n + y.b*x.w n⟩
def snVAct (x y : SnVal) : SnVal := ⟨x.b*y.b,x.b*y.a,x.b*y.p + x.a*y.b,fun n => x.b*y.w n⟩
def snVRead (x : SnVal) : List Nat → Int
  | [0] => x.b
  | [1] => x.a
  | [2] => x.p
  | 3 :: ns => x.w ns
  | _ => 0

def snVPair (x y : SnVal) : SnVal := ⟨0,if x.a = 0 ∧ y.a = 0 then 0 else 1,0,fun
  | 0 :: ns => snVRead x ns
  | 1 :: ns => snVRead y ns
  | _ => 0⟩
def snVUnpack (x : SnVal) (i : Nat) : SnVal := ⟨x.w [i,0],x.w [i,1],x.w [i,2],fun ns => x.w (i :: 3 :: ns)⟩
noncomputable def snVFst (x : SnVal) : SnVal := by
  classical
  exact if snVPair (snVUnpack x 0) (snVUnpack x 1) = x then snVUnpack x 0 else snZ
noncomputable def snVSnd (x : SnVal) : SnVal := by
  classical
  exact if snVPair (snVUnpack x 0) (snVUnpack x 1) = x then snVUnpack x 1 else snZ
noncomputable def snVH (x : SnVal) : SnVal :=
  snB (if (snVSnd (snVSnd (snVSnd (snVSnd x)))).b = 2 ∧ (snVFst (snVSnd x)).p = 0 then 1 else 0)
noncomputable def snModel (key info : String) : Model where
  V := SnVal
  const := fun
    | .fresh n => if n = key then snK else snZ
    | .pub n => if n = info then snB 2 else snZ
    | .time _ => snZ
  fn := fun f xs => match f.name, xs with
    | "pair", [x,y] => snVPair x y
    | "fst", [x] => snVFst x
    | "snd", [x] => snVSnd x
    | "h", [x] => snVH x
    | "sadd", [x,y] | "padd", [x,y] => snVAdd x y
    | "sneg", [x] | "pneg", [x] => snVNeg x
    | "smul", [x,y] => snVMul x y
    | "sm", [x,y] => snVAct x y
    | "sone", [] | "G", [] => snB 1
    | _, _ => snZ
noncomputable def snVal (key info : String) (t : Term) : SnVal := (snModel key info).eval (fun _ => snZ) t

theorem snV_pair_props : ∀ x y, snVFst (snVPair x y) = x ∧ snVSnd (snVPair x y) = y := by
  intro x y
  have h₀ : snVUnpack (snVPair x y) 0 = x := by cases x; rfl
  have h₁ : snVUnpack (snVPair x y) 1 = y := by cases y; rfl
  simp [snVFst, snVSnd, h₀, h₁]

theorem snV_fn_safe : ∀ key info f (xs : List SnVal), (∀ x ∈ xs, (x : SnVal).a = 0) → ((snModel key info).fn f xs).a = 0 := by
  intro key info f xs hs
  have hf : ∀ x : SnVal, x.a = 0 → (snVFst x).a = 0 ∧ (snVSnd x).a = 0 := by
    intro x hx
    classical
    by_cases h : snVPair (snVUnpack x 0) (snVUnpack x 1) = x
    · have ha := congrArg SnVal.a h
      rw [hx] at ha
      simp [snVPair] at ha
      simp [snVFst, snVSnd, h, ha]
    · simp [snVFst, snVSnd, h, snZ]
  rcases f with ⟨n,k⟩
  change (∀ x ∈ xs, SnVal.a x = 0) at hs
  unfold snModel
  simp only []
  split <;> simp_all [snZ, snB, snVH, snVNeg, snVPair, snVAdd, snVMul, snVAct, List.mem_cons, List.not_mem_nil, or_false, or_imp]

abbrev snEq := EqE thy.equations thy.sig
abbrev snFEq := Fact.EqE thy.equations thy.sig
def snF (n : String) (p : Bool) (xs : List Term) : Fact := ⟨⟨n,p,xs.length⟩,xs⟩
def snPub (u : String) : Term := .const (.pub u)
def snFresh (k : String) : Term := .const (.fresh k)
def snPK (k : String) : Term := snSM (snFresh k) snG
def snL (u a : Term) : Fact := snF "Ltk" true [u,a]
def snP (u a : Term) : Fact := snF "Pk" true [u,a]
def snR (u : Term) : Fact := snF "Reveal" false [u]
def snPr (u a i : Term) : Fact := snF "Prove" false [u,a,i]
def snAc (u a i : Term) : Fact := snF "Accept" false [u,a,i]
def snCh (u a i v : Term) : Term := .app ⟨"h",1⟩ [snPair snG (snPair v (snPair a (snPair u i)))]
def snMsg (u i v r : Term) : Term := snPair u (snPair i (snPair v r))
def snPrMsg (u a i v : Term) : Term := snMsg u i (snSM v snG) (snSA v (snNeg (snMul a (snCh u (snSM a snG) i (snSM v snG)))))
def snRhs (u a i v r : Term) : Term := snPA (snSM r snG) (snSM (snCh u a i v) a)
def snSafe (k i : String) (t : Term) : Prop := (snVal k i t).a = 0
def snKnow (k i : String) (f : Fact) : Prop :=
  f.symbol.name ∈ (["In", "Out", "K"] : List String) → ∀ t ∈ f.args, snSafe k i t
def snAt (tr : List (List Fact)) (j : Nat) (f : Fact) : Prop :=
  ∃ acts, tr[j]? = some acts ∧ ∃ g ∈ acts, snFEq f g
def snBad (tr : List (List Fact)) (k u i : String) : Prop :=
  ∃ j, snAt tr j (snR (snPub u)) ∨ snAt tr j (snPr (snPub u) (snPK k) (snPub i))
def snLive (reg : List (String × String)) (S : List Fact) (ns : List Term) (k u : String) : Prop :=
  snFresh k ∉ ns ∨ frFact (snFresh k) ∈ S ∨ (k,u) ∈ reg

def snStruct (reg : List (String × String)) (S : List Fact) (ns : List Term) : Prop :=
  (∀ t, Multiset.count (frFact t) (S : Multiset Fact) ≤ if t ∈ ns then 1 else 0) ∧
  (∀ k u, (k,u) ∈ reg → snFresh k ∈ ns ∧ frFact (snFresh k) ∉ S) ∧
  (∀ k u u', (k,u) ∈ reg → (k,u') ∈ reg → u = u') ∧
  (∀ f ∈ S, f.symbol.name = "Fr" → ∃ k, f = frFact (snFresh k)) ∧
  (∀ f ∈ S, f.symbol.name = "Ltk" → ∃ k u, (k,u) ∈ reg ∧ snFEq f (snL (snPub u) (snFresh k))) ∧
  (∀ f ∈ S, f.symbol.name = "Pk" → ∃ k u, (k,u) ∈ reg ∧ snFEq f (snP (snPub u) (snPK k)))

inductive SnKind where
  | register (u k : String)
  | reveal (u : String) (a : Term)
  | prove (u : String) (a : Term) (i v : String)
  | verify (u i : String) (a v r : Term)
  | out (t : Term)
  | inn (t : Term)
  | mdFresh (k : String)
  | pub (u : String)
  | fn (f : FunctionSymbol) (xs : List Term)

def SnKind.prems : SnKind → List Fact
  | .register _ k | .mdFresh k => [frFact (snFresh k)]
  | .reveal u a => [snL (snPub u) a]
  | .prove u a _ v => [snL (snPub u) a,frFact (snFresh v)]
  | .verify u i a v r => [snP (snPub u) a,snEIn (snMsg (snPub u) (snPub i) v r)]
  | .out t => [snEOut t]
  | .inn t => [kFact t]
  | .pub _ => []
  | .fn _ xs => xs.map kFact

def SnKind.acts : SnKind → List Fact
  | .register u k => [snF "Secret" false [snPub u,snFresh k]]
  | .reveal u _ => [snR (snPub u)]
  | .prove u a i _ => [snPr (snPub u) (snSM a snG) (snPub i)]
  | .verify u i a v r => [snF "Eq" false [v,snRhs (snPub u) a (snPub i) v r],snAc (snPub u) a (snPub i)]
  | .inn t => [kFact t]
  | _ => []

def SnKind.concs : SnKind → List Fact
  | .register u k => [snL (snPub u) (snFresh k),snP (snPub u) (snPK k),snEOut (snPK k)]
  | .reveal _ a => [snEOut a]
  | .prove u a i v => [snEOut (snPrMsg (snPub u) a (snPub i) (snFresh v))]
  | .verify .. => []
  | .out t => [kFact t]
  | .inn t => [snEIn t]
  | .mdFresh k => [kFact (snFresh k)]
  | .pub u => [kFact (snPub u)]
  | .fn f xs => [kFact (.app f xs)]

def SnKind.reg : SnKind → List (String × String)
  | .register u k => [(k,u)]
  | _ => []

def SnKind.good : SnKind → Prop
  | .verify u i a v r => snGood v ∧ snGood (snRhs (snPub u) a (snPub i) v r) ∧ v.isGround ∧ (snRhs (snPub u) a (snPub i) v r).isGround
  | _ => True

structure SnFrame (q : SnKind) (S S' acts : List Fact) : Prop where
  prem : ∀ c ∈ q.prems, ∃ f ∈ S, snFEq f c
  succ : ∀ f ∈ S', f ∈ S ∨ ∃ c ∈ q.concs, snFEq f c
  actFwd : ∀ g ∈ acts, ∃ c ∈ q.acts, snFEq g c
  actBwd : ∀ c ∈ q.acts, ∃ g ∈ acts, snFEq c g
  count : ∀ t, Multiset.count (frFact t) (S' : Multiset Fact) ≤ Multiset.count (frFact t) (S : Multiset Fact)
  useFr : ∀ k, frFact (snFresh k) ∈ q.prems → ∃ j, frFact (snFresh j) ∈ S ∧ snEq (snFresh j) (snFresh k) ∧ Multiset.count (frFact (snFresh j)) (S' : Multiset Fact) < Multiset.count (frFact (snFresh j)) (S : Multiset Fact)
  good : q.good

theorem snV_model_ok : ∀ key info, (snModel key info).Satisfies thy.equations := by
  intro key info e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Model.eval_app, Model.eval_var, List.map_cons, List.map_nil]
  all_goals dsimp [snModel] at ρ ⊢
  all_goals first | exact (snV_pair_props _ _).1 | exact (snV_pair_props _ _).2 | skip
  all_goals try (cases ρ ⟨"x", .msg⟩; cases ρ ⟨"y", .msg⟩; cases ρ ⟨"z", .msg⟩; cases ρ ⟨"p", .msg⟩; cases ρ ⟨"q", .msg⟩; cases ρ ⟨"r", .msg⟩)
  all_goals simp [snVAdd, snVNeg, snVMul, snVAct, snB, snZ, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.add_comm, Int.add_left_comm, Int.add_assoc, Int.add_right_neg]

theorem sn_val_eq : ∀ k i {t u}, snEq t u → snVal k i t = snVal k i u := by
  intro k i t u h
  exact Model.eval_sound (snV_model_ok k i) (fun _ => snZ) h

theorem sn_sorted_const : ∀ {σ : Subst}, σ.valuation thy.sig → (∀ n, ∃ s, σ ⟨n,.fresh⟩ = snFresh s) ∧ (∀ n, ∃ s, σ ⟨n,.pub⟩ = snPub s) := by
  intro σ h
  constructor <;> intro n
  · have hg := h.1 ⟨n,.fresh⟩
    have hs := (h.2 ⟨n,.fresh⟩).2
    cases he : σ ⟨n,.fresh⟩ with
    | const c => cases c <;> simp_all [snFresh, Term.sort, TSort.subsort]
    | var v => simp_all
    | app f ts => simp_all [TSort.subsort]
  · have hg := h.1 ⟨n,.pub⟩
    have hs := (h.2 ⟨n,.pub⟩).2
    cases he : σ ⟨n,.pub⟩ with
    | const c => cases c <;> simp_all [snPub, Term.sort, TSort.subsort]
    | var v => simp_all
    | app f ts => simp_all [TSort.subsort]

theorem sn_at_append : ∀ {tr acts j f}, snAt (tr ++ [acts]) j f ↔ (j < tr.length ∧ snAt tr j f) ∨ (j = tr.length ∧ ∃ g ∈ acts, snFEq f g) := by
  intro tr acts j f
  unfold snAt
  by_cases hj : j < tr.length
  · simp [List.getElem?_append_left hj, hj, show j ≠ tr.length by omega]
  · by_cases h : j = tr.length
    · subst j; simp
    · have hx : [acts][j - tr.length]? = none := List.getElem?_eq_none (by simp; omega)
      simp [List.getElem?_append, hj, h, hx]

theorem sn_know_congr : ∀ k i {f g}, snFEq f g → snKnow k i g → snKnow k i f := by
  intro k i f g h hg hn t ht
  have hn' : g.symbol.name ∈ (["In", "Out", "K"] : List String) := by simpa only [← h.1] using hn
  have aux : ∀ {xs ys : List Term}, List.Forall₂ snEq xs ys → ∀ x ∈ xs, ∃ y ∈ ys, snEq x y := by
    intro xs ys hxy
    induction hxy with
    | nil => simp
    | cons he _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, by simp, he⟩
      · obtain ⟨y, hy, he'⟩ := ih _ hx
        exact ⟨y,List.mem_cons_of_mem _ hy,he'⟩
  obtain ⟨y,hy,he⟩ := aux h.2 t ht
  unfold snSafe
  rw [sn_val_eq k i he]
  exact hg hn' y hy

theorem sn_const_inj : (∀ {j k}, snEq (snFresh j) (snFresh k) → j = k) ∧ (∀ {j k}, snEq (snPub j) (snPub k) → j = k) := by
  constructor <;> intro j k h <;> by_contra hn
  · have hv := congrArg SnVal.a (sn_val_eq k "" h)
    change (if j = k then snK else snZ).a = (if k = k then snK else snZ).a at hv
    simp [hn,snK,snZ] at hv
  · have hv := congrArg SnVal.b (sn_val_eq "" k h)
    change (if j = k then snB 2 else snZ).b = (if k = k then snB 2 else snZ).b at hv
    simp [hn,snB,snZ] at hv

theorem sn_safe_msg : ∀ k i u j v r, snSafe k i (snMsg u j v r) ↔ snSafe k i u ∧ snSafe k i j ∧ snSafe k i v ∧ snSafe k i r := by
  intro k i u j v r
  simp only [snSafe,snMsg,snVal,snPair,Model.eval_app,List.map_cons,List.map_nil]
  change (snVPair _ (snVPair _ (snVPair _ _))).a = 0 ↔ _
  simp [snVPair]

theorem sn_val_ch : ∀ k i u a j v, snVal k i (snCh u a j v) = snB (if (snVal k i j).b = 2 ∧ (snVal k i v).p = 0 then 1 else 0) := by
  intro k i u a j v
  let g := snVal k i snG
  let vv := snVal k i v
  let aa := snVal k i a
  let uu := snVal k i u
  let jj := snVal k i j
  change snVH (snVPair g (snVPair vv (snVPair aa (snVPair uu jj)))) = snB (if jj.b = 2 ∧ vv.p = 0 then 1 else 0)
  unfold snVH
  rw [(snV_pair_props _ _).2, (snV_pair_props _ _).2, (snV_pair_props _ _).2, (snV_pair_props _ _).2, (snV_pair_props _ _).1]

theorem sn_safe_basics : (∀ k i u, snSafe k i (snPub u)) ∧ (∀ k i n, snSafe k i (snFresh n) ↔ n ≠ k) ∧ (∀ k i n, snSafe k i (snPK n)) := by
  refine ⟨?_,?_,?_⟩
  · intro k i u
    change (if u = i then snB 2 else snZ).a = 0
    split <;> rfl
  · intro k i n
    change (if n = k then snK else snZ).a = 0 ↔ _
    by_cases h : n = k <;> simp [h,snK,snZ]
  · intro k i n
    change (snVAct (if n = k then snK else snZ) (snB 1)).a = 0
    split <;> rfl

theorem sn_kind_norm : ∀ r ∈ thy.protocol, ∀ σ : Subst, σ.valuation thy.sig → ∃ q : SnKind, (r.subst σ).prems = (q.prems : Multiset Fact) ∧ (r.subst σ).acts = (q.acts : Multiset Fact) ∧ (r.subst σ).concs = (q.concs : Multiset Fact) ∧ q.good := by
  intro r hr σ hs
  obtain ⟨hf,hp⟩ := sn_sorted_const hs
  obtain ⟨u,hu⟩ := hp "U"
  obtain ⟨i,hi⟩ := hp "info"
  obtain ⟨k,hk⟩ := hf "a"
  obtain ⟨v,hv⟩ := hf "v"
  obtain ⟨k0,hk0⟩ := hf (toString "x." ++ Nat.repr 0)
  obtain ⟨u0,hu0⟩ := hp (toString "x." ++ Nat.repr 0)
  apply Theory.mem_allRules.mp at hr
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | ⟨f, hfs, rfl⟩
  · refine ⟨.register u k, ?_⟩
    simp [rule_Register, Fact.subst, SnKind.prems, SnKind.acts, SnKind.concs, SnKind.good, snL, snP, snF, snEOut, frFact, snPK, snSM, snG, hu, hk]
  · refine ⟨.reveal u (σ ⟨"a",.msg⟩), ?_⟩
    simp [rule_Reveal, Fact.subst, SnKind.prems, SnKind.acts, SnKind.concs, SnKind.good, snL, snR, snF, snEOut, hu]
  · refine ⟨.prove u (σ ⟨"a",.msg⟩) i v, ?_⟩
    simp [rule_Prove, Fact.subst, SnKind.prems, SnKind.acts, SnKind.concs, SnKind.good, snL, snPr, snPrMsg, snMsg, snCh, snEOut, snF, frFact, snSM, snG, snPair, snSA, snNeg, snMul, hu, hi, hv]
  · refine ⟨.verify u i (σ ⟨"A",.msg⟩) (σ ⟨"V",.msg⟩) (σ ⟨"r",.msg⟩), ?_⟩
    have g (n : String) := (sn_val_good hs.2 ⟨n,.msg⟩).2 rfl
    have gw (n : String) : (σ ⟨n,.msg⟩).wellSorted (thy.sig) := (g n).1
    have gg (n : String) := hs.1 ⟨n,.msg⟩
    simp [rule_Verify, Fact.subst, SnKind.prems, SnKind.acts, SnKind.concs, SnKind.good, snP, snAc, snMsg, snRhs, snCh, snEIn, snF, snSM, snG, snPair, snPA, hu, hi, snGood, Term.wellSorted, snPub, gw, (g "A").2, (g "V").2, (g "r").2, gg, show (⟨"padd",2⟩ : FunctionSymbol) ∈ thy.sig.symbols by simp [thy], show (⟨"sm",2⟩ : FunctionSymbol) ∈ thy.sig.symbols by simp [thy], show (⟨"pair",2⟩ : FunctionSymbol) ∈ thy.sig.symbols by simp [thy], show (⟨"h",1⟩ : FunctionSymbol) ∈ thy.sig.symbols by simp [thy], show (⟨"G",0⟩ : FunctionSymbol) ∈ thy.sig.symbols by simp [thy]]
  · exact ⟨.out (σ ⟨"x.0",.msg⟩), rfl, rfl, rfl, trivial⟩
  · exact ⟨.inn (σ ⟨"x.0",.msg⟩), rfl, rfl, rfl, trivial⟩
  · refine ⟨.mdFresh k0, ?_⟩
    simp [MD.fresh, MD.x, Fact.subst, frFact, kFact, SnKind.prems, SnKind.acts, SnKind.concs, SnKind.good, hk0]
  · refine ⟨.pub u0, ?_⟩
    simp [MD.pub, MD.x, Fact.subst, kFact, SnKind.prems, SnKind.acts, SnKind.concs, SnKind.good, hu0]
  · exact ⟨.fn f ((MD.args f.arity).map (Term.subst σ)), by simp [MD.fn, SnKind.prems, Fact.subst, kFact, List.map_map, Function.comp_def], rfl, by simp [MD.fn, SnKind.concs, Fact.subst, kFact], trivial⟩

theorem sn_kind_noFr : ∀ (q : SnKind) (c : Fact), c ∈ q.concs → c.symbol.name ≠ "Fr" := by
  intro q c hc
  cases q <;> simp [SnKind.concs] at hc <;> rcases hc with rfl | rfl | rfl <;> simp [snL,snP,snF,snEOut,snEIn,kFact]

theorem sn_prove_model : ∀ k i u a j v n, snEq a (snFresh n) → v ≠ k → (n ≠ k ∨ j ≠ i) → snSafe k i (snPrMsg (snPub u) a (snPub j) (snFresh v)) := by
  intro k i u a j v n ha hv hnj
  apply (sn_safe_msg ..).2
  refine ⟨sn_safe_basics.1 ..,sn_safe_basics.1 ..,sn_safe_basics.2.2 ..,?_⟩
  let ch := snCh (snPub u) (snSM a snG) (snPub j) (snPK v)
  change (snVAdd (snVal k i (snFresh v)) (snVNeg (snVMul (snVal k i a) (snVal k i ch)))).a = 0
  have hva : (snVal k i (snFresh v)).a = 0 := (sn_safe_basics.2.1 ..).2 hv
  rw [show snVal k i ch = _ from sn_val_ch ..]
  rcases hnj with hn | hj
  · have ha' : (snVal k i a).a = 0 := (congrArg SnVal.a (sn_val_eq k i ha)).trans ((sn_safe_basics.2.1 ..).2 hn)
    simp [snVAdd,snVNeg,snVMul,snB,hva,ha']
  · have hj' : snVal k i (snPub j) = snZ := by
      change (if j = i then snB 2 else snZ) = _
      simp [hj]
    simp [snVAdd,snVNeg,snVMul,snB,snZ,hva,hj']

theorem sn_check_model : ∀ k i u a v r, snEq a (snPK k) → snSafe k i r → ¬ snEq v (snRhs (snPub u) a (snPub i) v r) := by
  intro k i u a v r ha hr he
  have h := sn_val_eq k i he
  have hp := sn_val_eq k i ha
  have ht : snVal k i (snPub i) = snB 2 := by
    change (if i = i then snB 2 else snZ) = _
    simp
  have hk : snVal k i (snPK k) = snVAct snK (snB 1) := by
    change snVAct (if k = k then snK else snZ) (snB 1) = _
    simp
  change snVal k i v = snVAdd (snVAct (snVal k i r) (snB 1)) (snVAct (snVal k i (snCh (snPub u) a (snPub i) v)) (snVal k i a)) at h
  rw [sn_val_ch, hp, hk, ht] at h
  have h' := congrArg SnVal.p h
  change (snVal k i r).a = 0 at hr
  by_cases hv : (snVal k i v).p = 0 <;> simp [snVAdd, snVAct, snB, snK, hr, hv] at h' <;> contradiction

theorem sn_bad_mono : ∀ {tr acts k u i}, snBad tr k u i → snBad (tr ++ [acts]) k u i := by
  intro tr acts k u i h
  obtain ⟨j,h⟩ := h
  refine ⟨j,?_⟩
  have hm {f : Fact} (h : snAt tr j f) : snAt (tr ++ [acts]) j f := by
    obtain ⟨l,hl,hh⟩ := h
    exact sn_at_append.mpr (.inl ⟨(List.getElem?_eq_some_iff.mp hl).choose,⟨l,hl,hh⟩⟩)
  exact Or.imp hm hm h

theorem sn_extract : ∀ {S S' acts : List Fact} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = (acts : Multiset Fact) → (∀ f ∈ S, f.symbol.name = "Fr" → ∃ j, f = frFact (snFresh j)) → (∃ k, acts = [] ∧ (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (snFresh k)}) ∨ ∃ q, SnFrame q S S' acts := by
  intro S S' acts ρ hst hacts hfr
  have hst' := hst
  obtain ⟨_,⟨r,hr,σ,hσ,rfl⟩,_,he,hident,hstate,_,_⟩ := hst'
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hstate
  rcases hr with hr | hr
  · right
    obtain ⟨q,hp,ha,hc,hg⟩ := sn_kind_norm r hr σ hσ
    have ep := he.2.1
    have ea := he.2.2.1
    have ec := he.2.2.2
    rw [hp] at ep
    rw [ha,hacts] at ea
    rw [hc] at ec
    have hcnt (t : Term) : Multiset.count (frFact t) ρ.concs = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hm
      obtain ⟨c,hcm,hh⟩ := ec.mem hm
      exact sn_kind_noFr q c (Multiset.mem_coe.mp hcm) (congrArg FactSymbol.name hh.1).symm
    refine ⟨q,⟨?_,?_,?_,?_,?_,?_,hg⟩⟩
    · intro c hm
      obtain ⟨f,hf,hh⟩ := ep.symm.mem (Multiset.mem_coe.mpr hm)
      exact ⟨f,hst.mem_prem hf,hh.symm⟩
    · intro f hm
      rcases hst.mem_succ hm with h | h
      · exact .inl h
      · obtain ⟨c,hc',hh⟩ := ec.mem h
        exact .inr ⟨c,Multiset.mem_coe.mp hc',hh⟩
    · intro g hm
      obtain ⟨c,hc',hh⟩ := ea.mem (Multiset.mem_coe.mpr hm)
      exact ⟨c,Multiset.mem_coe.mp hc',hh⟩
    · intro c hm
      obtain ⟨g,hg',hh⟩ := ea.symm.mem (Multiset.mem_coe.mpr hm)
      exact ⟨g,Multiset.mem_coe.mp hg',hh⟩
    · intro t
      rw [hstate,Multiset.count_add,Multiset.count_sub,hcnt,Nat.add_zero]
      exact Nat.sub_le ..
    · intro k hm
      obtain ⟨f,hf,hh⟩ := ep.symm.mem (Multiset.mem_coe.mpr hm)
      have hmem := hst.mem_prem hf
      obtain ⟨j,rfl⟩ := hfr f hmem (congrArg FactSymbol.name hh.1).symm
      have heq : snEq (snFresh j) (snFresh k) := by simpa [frFact] using hh.symm.2
      refine ⟨j,hmem,heq,?_⟩
      have hp : frFact (snFresh j) ∈ lfacts ρ.prems := Multiset.mem_filter.mpr ⟨hf,rfl⟩
      have hpos := Multiset.count_pos.mpr hp
      have hpos' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hmem)
      rw [hstate,Multiset.count_add,Multiset.count_sub,hcnt,Nat.add_zero]
      omega
  · left
    have hr' : r = freshRule := hr
    subst r
    obtain ⟨hf,_⟩ := sn_sorted_const hσ
    obtain ⟨k,hk⟩ := hf "x"
    have hr' := hident ⟨freshRule,rfl,σ,hσ,rfl⟩
    subst ρ
    refine ⟨k,?_,?_⟩
    · simpa [freshRule] using hacts.symm
    · simpa [freshRule,lfacts,Fact.subst,frFact,hk] using hstate

theorem sn_struct_grow : ∀ {reg : List (String × String)} {S S' : List Fact} {ns : List Term} {k : String}, snStruct reg S ns → snFresh k ∉ ns → (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (snFresh k)} → snStruct reg S' (snFresh k :: ns) := by
  intro reg S S' ns k h hn hs
  obtain ⟨hcnt,hreg,hu,hfr,hl,hp⟩ := h
  have hcase (f : Fact) : f ∈ S' ↔ f ∈ S ∨ f = frFact (snFresh k) := by
    rw [← Multiset.mem_coe,hs,Multiset.mem_add,Multiset.mem_coe,Multiset.mem_singleton]
  refine ⟨?_,?_,hu,?_,?_,?_⟩
  · intro t
    rw [hs,Multiset.count_add,Multiset.count_singleton]
    have hc := hcnt t
    by_cases ht : t = snFresh k
    · subst t; simp [hn] at hc; simp [hc]
    · have hf : frFact t ≠ frFact (snFresh k) := by simpa [frFact] using ht
      simpa [hf,ht] using hc
  · intro n u hm
    obtain ⟨hns,hnot⟩ := hreg n u hm
    refine ⟨by simp [hns],?_⟩
    intro hm'
    rcases (hcase _).mp hm' with h | h
    · exact hnot h
    · have he : snFresh n = snFresh k := by simpa [frFact] using h
      exact hn (he ▸ hns)
  · intro f hm hf
    rcases (hcase _).mp hm with h | rfl
    · exact hfr f h hf
    · exact ⟨k,rfl⟩
  · intro f hm hf
    rcases (hcase _).mp hm with h | rfl
    · exact hl f h hf
    · simp [frFact] at hf
  · intro f hm hf
    rcases (hcase _).mp hm with h | rfl
    · exact hp f h hf
    · simp [frFact] at hf

theorem sn_frame_ltk : ∀ {q S S' acts reg ns u a}, SnFrame q S S' acts → snStruct reg S ns → snL (snPub u) a ∈ q.prems → ∃ n, (n,u) ∈ reg ∧ snEq a (snFresh n) := by
  intro q S S' acts reg ns u a h hs hm
  obtain ⟨f,hf,he⟩ := h.prem _ hm
  obtain ⟨n,w,hn,hl⟩ := hs.2.2.2.2.1 f hf (congrArg FactSymbol.name he.1)
  have ha := (he.symm.trans hl).2
  simp only [snL,snF,Forall2.cons_iff,Forall2.nil_iff,and_true] at ha
  have hu := sn_const_inj.2 ha.1
  exact ⟨n,hu.symm ▸ hn,ha.2⟩

theorem sn_frame_pk : ∀ {q S S' acts reg ns u a}, SnFrame q S S' acts → snStruct reg S ns → snP (snPub u) a ∈ q.prems → ∃ n, (n,u) ∈ reg ∧ snEq a (snPK n) := by
  intro q S S' acts reg ns u a h hs hm
  obtain ⟨f,hf,he⟩ := h.prem _ hm
  obtain ⟨n,w,hn,hl⟩ := hs.2.2.2.2.2 f hf (congrArg FactSymbol.name he.1)
  have ha := (he.symm.trans hl).2
  simp only [snP,snF,Forall2.cons_iff,Forall2.nil_iff,and_true] at ha
  have hu := sn_const_inj.2 ha.1
  exact ⟨n,hu.symm ▸ hn,ha.2⟩

theorem sn_use : ∀ {q S S' acts reg ns k}, SnFrame q S S' acts → snStruct reg S ns → frFact (snFresh k) ∈ q.prems → snFresh k ∈ ns ∧ frFact (snFresh k) ∈ S ∧ frFact (snFresh k) ∉ S' := by
  intro q S S' acts reg ns k h hs hm
  obtain ⟨j,hj,he,hlt⟩ := h.useFr k hm
  have hjk := sn_const_inj.1 he
  subst j
  have hb := hs.1 (snFresh k)
  have hc := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hj)
  refine ⟨?_,hj,?_⟩
  · by_contra hn; simp only [if_neg hn] at hb; omega
  · intro hp
    have hp' := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hp)
    split at hb <;> omega

theorem sn_live_move : ∀ {q S S' acts reg ns k u}, SnFrame q S S' acts → snStruct reg S ns → snLive (q.reg ++ reg) S' ns k u → snLive reg S ns k u := by
  intro q S S' acts reg ns k u h hs hl
  rcases hl with hn | hf | hr
  · exact .inl hn
  · right; left
    have hc := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hf)
    exact Multiset.mem_coe.mp (Multiset.count_pos.mp (hc.trans_le (h.count _)))
  · rcases List.mem_append.mp hr with hr | hr
    · right; left
      cases q <;> simp [SnKind.reg] at hr
      rcases hr with ⟨rfl,rfl⟩
      exact (sn_use h hs (by simp [SnKind.prems])).2.1
    · exact .inr (.inr hr)

theorem sn_struct_move : ∀ {q S S' acts reg ns}, SnFrame q S S' acts → snStruct reg S ns → snStruct (q.reg ++ reg) S' ns := by
  intro q S S' acts reg ns h hs
  have hnew : ∀ k u, (k,u) ∈ q.reg → snFresh k ∈ ns ∧ frFact (snFresh k) ∈ S ∧ frFact (snFresh k) ∉ S' := by
    intro k u hm
    apply sn_use h hs
    cases q <;> simp [SnKind.reg] at hm
    rcases hm with ⟨rfl,rfl⟩
    simp [SnKind.prems]
  have hold : ∀ k u, (k,u) ∈ reg → snFresh k ∈ ns ∧ frFact (snFresh k) ∉ S' := by
    intro k u hm
    obtain ⟨hn,hf⟩ := hs.2.1 k u hm
    refine ⟨hn,?_⟩
    have hz := Multiset.count_eq_zero.mpr (fun h' => hf (Multiset.mem_coe.mp h'))
    intro hp
    have hc := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hp)
    have hb := h.count (snFresh k)
    omega
  refine ⟨fun t => (h.count t).trans (hs.1 t),?_,?_,?_,?_,?_⟩
  · intro k u hm
    rcases List.mem_append.mp hm with hf | hf
    · exact ⟨(hnew k u hf).1,(hnew k u hf).2.2⟩
    · exact hold k u hf
  · intro k u u' h₁ h₂
    rcases List.mem_append.mp h₁ with h₁ | h₁ <;> rcases List.mem_append.mp h₂ with h₂ | h₂
    · cases q <;> simp [SnKind.reg] at h₁ h₂
      exact h₁.2.trans h₂.2.symm
    · exact False.elim ((hs.2.1 k u' h₂).2 (hnew k u h₁).2.1)
    · exact False.elim ((hs.2.1 k u h₁).2 (hnew k u' h₂).2.1)
    · exact hs.2.2.1 k u u' h₁ h₂
  · intro f hm hf
    rcases h.succ f hm with hm' | ⟨c,hc,he⟩
    · exact hs.2.2.2.1 f hm' hf
    · exact False.elim (sn_kind_noFr q c hc ((congrArg FactSymbol.name he.1).symm.trans hf))
  · intro f hm hf
    rcases h.succ f hm with hm' | ⟨c,hc,he⟩
    · obtain ⟨k,u,hr,hl⟩ := hs.2.2.2.2.1 f hm' hf
      exact ⟨k,u,List.mem_append_right _ hr,hl⟩
    · have hn := (congrArg FactSymbol.name he.1).symm.trans hf
      cases q <;> simp [SnKind.concs] at hc <;> rcases hc with rfl | rfl | rfl <;> simp [snL,snP,snF,kFact,snEOut,snEIn] at hn
      exact ⟨_,_,by simp [SnKind.reg],he⟩
  · intro f hm hf
    rcases h.succ f hm with hm' | ⟨c,hc,he⟩
    · obtain ⟨k,u,hr,hl⟩ := hs.2.2.2.2.2 f hm' hf
      exact ⟨k,u,List.mem_append_right _ hr,hl⟩
    · have hn := (congrArg FactSymbol.name he.1).symm.trans hf
      cases q <;> simp [SnKind.concs] at hc <;> rcases hc with rfl | rfl | rfl <;> simp [snL,snP,snF,kFact,snEOut,snEIn] at hn
      exact ⟨_,_,by simp [SnKind.reg],he⟩

theorem sn_sm_key_eq : ∀ {a k}, snEq a (snFresh k) → snEq (snSM a snG) (snPK k) := by
  intro a k h
  have g : snGood a := (sn_eq_good h).2 (by simp [snGood,snFresh])
  apply snE_congr _ h (.refl snG)
  · simp [snSM,snG,Term.wellSorted, g.1,g.2, show (⟨"sm",2⟩ : FunctionSymbol) ∈ thy.sig.symbols by simp [thy],show (⟨"G",0⟩ : FunctionSymbol) ∈ thy.sig.symbols by simp [thy]]
  · simp [snPK,snSM,snFresh,snG,Term.wellSorted,thy]

theorem sn_live_fr : ∀ {q S S' acts reg ns k u n}, SnFrame q S S' acts → snStruct reg S ns → q.reg = [] → frFact (snFresh n) ∈ q.prems → snLive (q.reg ++ reg) S' ns k u → n ≠ k := by
  intro q S S' acts reg ns k u n h hs hreg hfr hl he
  subst n
  obtain ⟨hn,hf,hf'⟩ := sn_use h hs hfr
  rcases hl with h | h | h
  · exact h hn
  · exact hf' h
  · rw [hreg,List.nil_append] at h
    exact (hs.2.1 k u h).2 hf

theorem sn_live_owner : ∀ {reg S ns k u w}, snStruct reg S ns → snLive reg S ns k u → (k,w) ∈ reg → w = u := by
  intro reg S ns k u w hs hl hm
  obtain ⟨hn,hf⟩ := hs.2.1 k w hm
  rcases hl with h | h | h
  · exact (h hn).elim
  · exact (hf h).elim
  · exact hs.2.2.1 k w u hm h

theorem sn_frame_event : ∀ {q S S' acts tr c f}, SnFrame q S S' acts → c ∈ q.acts → snFEq f c → snAt (tr ++ [acts]) tr.length f := by
  intro q S S' acts tr c f h hc he
  obtain ⟨g,hg,he'⟩ := h.actBwd c hc
  exact ⟨acts,List.getElem?_concat_length,g,hg,he.trans he'⟩

theorem sn_kn_single : ∀ k i t, (snKnow k i (snEOut t) ↔ snSafe k i t) ∧ (snKnow k i (snEIn t) ↔ snSafe k i t) ∧ (snKnow k i (kFact t) ↔ snSafe k i t) := by
  intro k i t
  simp [snKnow,snEOut,snEIn,kFact]

theorem sn_notfresh_frame : ∀ {q S S' acts x}, SnFrame q S S' acts → ¬ NewFresh (S : Multiset Fact) (S' : Multiset Fact) x := by
  intro q S S' acts x h hf
  rw [newFresh_iff] at hf
  have hc := congrArg (Multiset.count (frFact x)) hf
  rw [Multiset.count_sub, Multiset.count_singleton, if_pos rfl] at hc
  have hb := h.count x
  omega

theorem sn_fresh_diff : ∀ {S S' : List Fact} {k : String}, (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (snFresh k)} → NewFresh (S : Multiset Fact) (S' : Multiset Fact) (snFresh k) := by
  intro S S' k h
  rw [newFresh_iff, h, Multiset.add_comm, Multiset.add_sub_cancel_right]

theorem sn_at_lt : ∀ {tr j f}, snAt tr j f → j < tr.length := by
  intro tr j f h
  obtain ⟨acts,ha,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp ha).choose

def snProtect (reg : List (String × String)) (S : List Fact) (tr : List (List Fact)) (ns : List Term) : Prop :=
  ∀ k u i, snLive reg S ns k u → ¬ snBad tr k u i → ∀ f ∈ S, snKnow k i f
def snEqualAt (tr : List (List Fact)) : Prop :=
  ∀ j x y, snGood x → snGood y → x.isGround → y.isGround → snAt tr j (snF "Eq" false [x,y]) → snEq x y
def snCorrespond (tr : List (List Fact)) : Prop :=
  ∀ n u a i, snAt tr n (snAc u a i) → ∃ j, j < n ∧ (snAt tr j (snPr u a i) ∨ snAt tr j (snR u))

theorem sn_at_congr : ∀ {tr j f g}, snFEq f g → snAt tr j g → snAt tr j f := by
  intro tr j f g he h
  obtain ⟨acts,ha,c,hc,hce⟩ := h
  exact ⟨acts,ha,c,hc,he.trans hce⟩

theorem sn_at_lift : ∀ {tr acts j f}, snAt tr j f → snAt (tr ++ [acts]) j f := by
  intro tr acts j f h
  exact sn_at_append.mpr (.inl ⟨sn_at_lt h,h⟩)

theorem sn_verify_event : ∀ {S S' acts reg ns tr w i a v r}, SnFrame (.verify w i a v r) S S' acts → snStruct reg S ns → snProtect reg S tr ns → snEqualAt (tr ++ [acts]) → ∃ k, snEq a (snPK k) ∧ snBad tr k w i := by
  intro S S' acts reg ns tr w i a v r h hs hp he
  obtain ⟨k,hk,hak⟩ := sn_frame_pk (u := w) (a := a) h hs (by simp [SnKind.prems])
  refine ⟨k,hak,?_⟩
  by_contra hb
  have hkn := hp k w i (.inr (.inr hk)) hb
  let m := snMsg (snPub w) (snPub i) v r
  have hm : snEIn m ∈ (SnKind.verify w i a v r).prems := by simp [m,SnKind.prems]
  obtain ⟨g,hg,hge⟩ := h.prem _ hm
  have hsafe := (sn_kn_single k i m).2.1.mp (sn_know_congr k i hge.symm (hkn g hg))
  have hr := ((sn_safe_msg k i (snPub w) (snPub i) v r).mp hsafe).2.2.2
  have hv := h.good
  change snGood v ∧ snGood (snRhs (snPub w) a (snPub i) v r) ∧ v.isGround ∧ (snRhs (snPub w) a (snPub i) v r).isGround at hv
  have hev : snEq v (snRhs (snPub w) a (snPub i) v r) := he tr.length _ _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 (sn_frame_event h (by simp [SnKind.acts]) (Fact.EqE.refl _ _ _))
  exact sn_check_model k i w a v r hak hr hev

theorem sn_fresh_id : ∀ {S S' : List Fact} {x y : Term}, NewFresh (S : Multiset Fact) (S' : Multiset Fact) x → NewFresh (S : Multiset Fact) (S' : Multiset Fact) y → x = y := by
  intro S S' x y hx hy
  rw [newFresh_iff] at hx hy
  have h := hx.symm.trans hy
  simpa [frFact] using h

theorem sn_safe_application : ∀ k i f xs, (∀ t ∈ xs, snSafe k i t) → snSafe k i (.app f xs) := by
  intro k i f xs h
  simp only [snSafe, snVal, Model.eval_app]
  apply snV_fn_safe
  have he : (snModel k i).evalList (fun _ => snZ) xs = xs.map (snVal k i) := Model.evalList_eq_map _ _ _
  intro x hx
  have hx' : x ∈ xs.map (snVal k i) := by
    have hx0 : x ∈ (snModel k i).evalList (fun _ => snZ) xs := hx
    exact he ▸ hx0
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx'
  exact h t ht

theorem sn_corr_grow : ∀ {tr}, (snEqualAt tr → snCorrespond tr) → snEqualAt (tr ++ [[]]) → snCorrespond (tr ++ [[]]) := by
  intro tr ih he n u a i hn
  rcases sn_at_append.mp hn with ⟨_,hn⟩ | ⟨_,g,hg,_⟩
  · have hpre : snEqualAt tr := fun j x y hx hy hg hg' hat => he j x y hx hy hg hg' (sn_at_lift hat)
    obtain ⟨j,hj,hjc⟩ := ih hpre n u a i hn
    exact ⟨j,hj,Or.imp sn_at_lift sn_at_lift hjc⟩
  · simp at hg

theorem sn_corr_move : ∀ {q S S' acts reg ns tr}, SnFrame q S S' acts → snStruct reg S ns → snProtect reg S tr ns → (snEqualAt tr → snCorrespond tr) → snEqualAt (tr ++ [acts]) → snCorrespond (tr ++ [acts]) := by
  intro q S S' acts reg ns tr h hs hp ih he n u a i hn
  rcases sn_at_append.mp hn with ⟨_,hn⟩ | ⟨rfl,g,hg,hge⟩
  · have hpre : snEqualAt tr := fun j x y hx hy hg hg' hat => he j x y hx hy hg hg' (sn_at_lift hat)
    obtain ⟨j,hj,hjc⟩ := ih hpre n u a i hn
    exact ⟨j,hj,Or.imp sn_at_lift sn_at_lift hjc⟩
  · obtain ⟨c,hc,hce⟩ := h.actFwd g hg
    have hfull := hge.trans hce
    have hname := congrArg FactSymbol.name hfull.1
    cases q <;> simp [SnKind.acts] at hc <;> rcases hc with rfl | rfl <;> simp [snAc,snF,snR,snPr,kFact] at hname
    rename_i w j a' v r
    obtain ⟨k,hk,hbad⟩ := sn_verify_event h hs hp he
    have hargs := hfull.2
    simp only [snAc,snF,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
    obtain ⟨m, hm | hm⟩ := hbad
    · have hlt := sn_at_lt hm
      refine ⟨m,hlt,.inr (sn_at_lift (sn_at_congr ?_ hm))⟩
      exact ⟨rfl,.cons hargs.1 .nil⟩
    · have hlt := sn_at_lt hm
      refine ⟨m,hlt,.inl (sn_at_lift (sn_at_congr ?_ hm))⟩
      exact ⟨rfl,.cons hargs.1 (.cons (hargs.2.1.trans hk) (.cons hargs.2.2 .nil))⟩

theorem sn_protect_grow : ∀ {reg : List (String × String)} {S S' : List Fact} {tr : List (List Fact)} {ns : List Term} {k : String}, (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (snFresh k)} → snFresh k ∉ ns → snProtect reg S tr ns → snProtect reg S' (tr ++ [[]]) (snFresh k :: ns) := by
  intro reg S S' tr ns k h hnew i n u j hl hb f hf
  have hm : (f ∈ S ∨ f = frFact (snFresh k)) := by
    rw [← Multiset.mem_coe, h, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_singleton] at hf
    exact hf
  rcases hm with hf | rfl
  · apply i n u j ?_ (fun h => hb (sn_bad_mono h)) f hf
    rcases hl with hn | hp | hr
    · exact .inl (fun hh => hn (List.mem_cons_of_mem _ hh))
    · rw [← Multiset.mem_coe,h,Multiset.mem_add,Multiset.mem_coe,Multiset.mem_singleton] at hp
      rcases hp with hp | hp
      · exact .inr (.inl hp)
      · have he : snFresh n = snFresh k := by simpa [frFact] using hp
        exact .inl (fun hm => hnew (he ▸ hm))
    · exact .inr (.inr hr)
  · simp [snKnow,frFact]

theorem sn_safe_move : ∀ {q S S' acts reg ns tr k u i}, SnFrame q S S' acts → snStruct reg S ns → snLive (q.reg ++ reg) S' ns k u → ¬ snBad (tr ++ [acts]) k u i → (∀ f ∈ S, snKnow k i f) → ∀ f ∈ S', snKnow k i f := by
  intro q S S' acts reg ns tr k u i h hs hl hb ih f hf
  have hl₀ := sn_live_move h hs hl
  have fromPrem : ∀ c ∈ q.prems, snKnow k i c := by
    intro c hc
    obtain ⟨g,hg,he⟩ := h.prem c hc
    exact sn_know_congr k i he.symm (ih g hg)
  rcases h.succ f hf with hf | ⟨c,hc,he⟩
  · exact ih f hf
  apply sn_know_congr k i he
  clear he f hf
  cases q with
  | register w n =>
    simp [SnKind.concs] at hc
    rcases hc with rfl | rfl | rfl
    · simp [snKnow,snL,snF]
    · simp [snKnow,snP,snF]
    · exact (sn_kn_single ..).1.mpr (sn_safe_basics.2.2 ..)
  | reveal w a =>
    simp [SnKind.concs] at hc; subst c
    obtain ⟨n,hn,he⟩ := sn_frame_ltk (u := w) (a := a) h hs (by simp [SnKind.prems])
    apply (sn_kn_single ..).1.mpr
    unfold snSafe
    rw [sn_val_eq k i he]
    apply (sn_safe_basics.2.1 ..).2
    intro hh; subst n
    have hw := sn_live_owner hs hl₀ hn
    subst w
    exact hb ⟨tr.length,.inl (sn_frame_event h (by simp [SnKind.acts]) (Fact.EqE.refl _ _ (snR (snPub u))))⟩
  | prove w a j v =>
    simp [SnKind.concs] at hc; subst c
    obtain ⟨n,hn,he⟩ := sn_frame_ltk (u := w) (a := a) h hs (by simp [SnKind.prems])
    have hv : v ≠ k := sn_live_fr h hs rfl (by simp [SnKind.prems]) hl
    apply (sn_kn_single ..).1.mpr
    refine sn_prove_model k i w a j v n he hv ?_
    by_cases hh : n = k
    · right; intro hj; subst n; subst j
      have hw := sn_live_owner hs hl₀ hn
      subst w
      have he' : snFEq (snPr (snPub u) (snPK k) (snPub i)) (snPr (snPub u) (snSM a snG) (snPub i)) :=
        ⟨rfl,.cons (.refl _) (.cons (sn_sm_key_eq he).symm (.cons (.refl _) .nil))⟩
      exact hb ⟨tr.length,.inr (sn_frame_event h (by simp [SnKind.acts]) he')⟩
    · exact .inl hh
  | verify w j a v r => simp [SnKind.concs] at hc
  | out t =>
    simp [SnKind.concs] at hc; subst c
    exact (sn_kn_single ..).2.2.mpr ((sn_kn_single ..).1.mp (fromPrem _ (by simp [SnKind.prems])))
  | inn t =>
    simp [SnKind.concs] at hc; subst c
    exact (sn_kn_single ..).2.1.mpr ((sn_kn_single ..).2.2.mp (fromPrem _ (by simp [SnKind.prems])))
  | mdFresh n =>
    simp [SnKind.concs] at hc; subst c
    exact (sn_kn_single ..).2.2.mpr ((sn_safe_basics.2.1 ..).2 (sn_live_fr h hs rfl (by simp [SnKind.prems]) hl))
  | pub w =>
    simp [SnKind.concs] at hc; subst c
    exact (sn_kn_single ..).2.2.mpr (sn_safe_basics.1 ..)
  | fn sym ts =>
    simp [SnKind.concs] at hc; subst c
    apply (sn_kn_single ..).2.2.mpr
    apply sn_safe_application
    intro t ht
    exact (sn_kn_single ..).2.2.mp (fromPrem (kFact t) (List.mem_map_of_mem ht))

theorem sn_formula_correspond : ∀ {tr : List (List Fact)}, snCorrespond tr → lemma_soundness.holds thy.equations thy.sig (Trace.ofLists tr) := by
  intro tr hc θ
  unfold lemma_soundness
  intro u a i tim h
  let θ' := (((θ.upd ⟨"U",.msg⟩ u).upd ⟨"A",.msg⟩ a).upd ⟨"info",.msg⟩ i).upd ⟨"i",.temp⟩ tim
  let af := snAc (.var ⟨"U",.msg⟩) (.var ⟨"A",.msg⟩) (.var ⟨"info",.msg⟩)
  have hs : (Formula.act af "i").sat thy.equations thy.sig (Trace.ofLists tr) θ' := h
  obtain ⟨n,ht,hat⟩ := (Formula.sat_act _ _ _ _ _ _).mp hs
  have hat' : snAt tr n (snAc u.1 a.1 i.1) := hat
  obtain ⟨j,hj,hj'⟩ := hc n u.1 a.1 i.1 hat'
  let jj : Dom thy.sig .temp := ⟨tp ((j : Rat)+1),⟨_,rfl⟩,by simp [tp]⟩
  let θ'' := θ'.upd ⟨"j",.temp⟩ jj
  have ht' : θ''.1 ⟨"i",.temp⟩ = tp ((n : Rat)+1) := ht
  have htime : θ''.time "j" < θ''.time "i" := by
    rw [Valuation.time_of_eq ht',Valuation.time_of_eq (show θ''.1 ⟨"j",.temp⟩ = tp ((j : Rat)+1) from rfl)]
    exact Rat.add_lt_add_right.mpr (Rat.natCast_lt_natCast.mpr hj)
  rcases hj' with hp | hr
  · left
    refine ⟨jj,?_,htime⟩
    apply (Formula.sat_act _ _ _ _ _ θ'').mpr
    exact ⟨j,rfl,hp⟩
  · right
    refine ⟨jj,?_,htime⟩
    apply (Formula.sat_act _ _ _ _ _ θ'').mpr
    exact ⟨j,rfl,hr⟩

theorem sn_run_inv : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∃ reg, snStruct reg S ns ∧ snProtect reg S tr ns ∧ (snEqualAt tr → snCorrespond tr) := by
  intro S tr ns h
  induction h with
  | nil =>
      refine ⟨[],?_,?_,?_⟩
      · simp [snStruct]
      · simp [snProtect]
      · intro _ n u a i hi
        exact (Nat.not_lt_zero _ (sn_at_lt hi)).elim
  | step acts h hst hacts hnf ih =>
      obtain ⟨reg,hs,hp,hc⟩ := ih
      rcases sn_extract hst hacts hs.2.2.2.1 with ⟨k,_,hstate⟩ | ⟨q,hq⟩
      · exact (hnf _ (sn_fresh_diff hstate)).elim
      · refine ⟨q.reg ++ reg,sn_struct_move hq hs,?_,sn_corr_move hq hs hp hc⟩
        intro k u i hl hb
        exact sn_safe_move hq hs hl hb (hp k u i (sn_live_move hq hs hl) (fun h => hb (sn_bad_mono h)))
  | fresh acts x h hst hacts hx hn ih =>
      obtain ⟨reg,hs,hp,hc⟩ := ih
      rcases sn_extract hst hacts hs.2.2.2.1 with ⟨k,rfl,hstate⟩ | ⟨q,hq⟩
      · have he := sn_fresh_id hx (sn_fresh_diff hstate)
        subst x
        exact ⟨reg,sn_struct_grow hs hn hstate,sn_protect_grow hstate hn hp,sn_corr_grow hc⟩
      · exact (sn_notfresh_frame hq hx).elim

theorem sn_restriction_equal : ∀ {tr : List (List Fact)}, thy.Admissible (Trace.ofLists tr) → snEqualAt tr := by
  intro tr ha j x y hx hy hg hg' hat
  have hh := ha restriction_equality (by simp [thy])
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  let xx : Dom thy.sig .msg := ⟨x,⟨hx.2,hg⟩,hx.1⟩
  let yy : Dom thy.sig .msg := ⟨y,⟨hy.2,hg'⟩,hy.1⟩
  let jj : Dom thy.sig .temp := ⟨tp ((j : Rat)+1),⟨_,rfl⟩,by simp [tp]⟩
  let θ' := ((θ.upd ⟨"x",.msg⟩ xx).upd ⟨"y",.msg⟩ yy).upd ⟨"i",.temp⟩ jj
  change ∀ θ, _ at hh
  have hv := hh θ
  unfold restriction_equality at hv
  have hl := hv xx yy jj
  let ef : Fact := snF "Eq" false [.var ⟨"x",.msg⟩,.var ⟨"y",.msg⟩]
  have hh' : (Formula.act ef "i").sat thy.equations thy.sig (Trace.ofLists tr) θ' := by
    apply (Formula.sat_act _ _ _ _ _ _).2
    refine ⟨j, ?_, ?_⟩
    · rfl
    · change snAt tr j (ef.subst θ'.1)
      exact hat
  exact hl hh'

def snSecret (u a : Term) : Fact := snF "Secret" false [u,a]

def snSecretOrigin (reg : List (String × String)) (tr : List (List Fact)) : Prop :=
  ∀ j u a, snAt tr j (snSecret u a) → ∃ k w, (k,w) ∈ reg ∧ snEq u (snPub w) ∧ snEq a (snFresh k)

def snKeyEvents (reg : List (String × String)) (S : List Fact) (tr : List (List Fact)) (ns : List Term) : Prop :=
  ∀ k u i, snLive reg S ns k u → ¬ snBad tr k u i → ∀ j a, snAt tr j (kFact a) → snSafe k i a

theorem sn_context_bound : ∀ (fs : List Fact) (u p : Term), ∃ n : Nat, ∀ f ∈ fs, ∀ i : String, snFEq (snPr u p (snPub i)) f → i.length ≤ n := by
  intro fs u p
  induction fs with
  | nil => exact ⟨0, by simp⟩
  | cons f fs ih =>
    obtain ⟨n,hn⟩ := ih
    classical
    by_cases hf : ∃ i : String, snFEq (snPr u p (snPub i)) f
    · obtain ⟨w,hw⟩ := hf
      refine ⟨max w.length n, ?_⟩
      intro g hg i hi
      rcases List.mem_cons.mp hg with rfl | hg
      · have he := (hi.trans hw.symm).2
        simp only [snPr,snF,Forall2.cons_iff,Forall2.nil_iff,and_true] at he
        rw [sn_const_inj.2 he.2.2]
        exact Nat.le_max_left ..
      · exact (hn g hg i hi).trans (Nat.le_max_right ..)
    · refine ⟨n, ?_⟩
      intro g hg i hi
      rcases List.mem_cons.mp hg with rfl | hg
      · exact (hf ⟨i,hi⟩).elim
      · exact hn g hg i hi

theorem sn_key_event_move : ∀ {q S S' acts reg tr ns}, SnFrame q S S' acts → snStruct reg S ns → snProtect reg S tr ns → snKeyEvents reg S tr ns → snKeyEvents (q.reg ++ reg) S' (tr ++ [acts]) ns := by
  intro q S S' acts reg tr ns h hs hp ih k u i hl hb j a hj
  have hl₀ := sn_live_move h hs hl
  have hb₀ : ¬ snBad tr k u i := fun he => hb (sn_bad_mono he)
  rcases sn_at_append.mp hj with ⟨_,hj⟩ | ⟨rfl,g,hg,he⟩
  · exact ih k u i hl₀ hb₀ j a hj
  · obtain ⟨c,hc,hgc⟩ := h.actFwd g hg
    have hv := he.trans hgc
    have hn := congrArg FactSymbol.name hv.1
    cases q <;> simp [SnKind.acts] at hc <;> rcases hc with rfl | rfl <;> simp [snSecret,snF,snR,snPr,snAc,kFact] at hn
    rename_i t
    obtain ⟨p,hpS,hpe⟩ := h.prem (kFact t) (by simp [SnKind.prems])
    exact (sn_kn_single ..).2.2.mp (sn_know_congr k i (hv.trans hpe.symm) (hp k u i hl₀ hb₀ p hpS))

theorem sn_secret_move : ∀ {q S S' acts reg tr}, SnFrame q S S' acts → snSecretOrigin reg tr → snSecretOrigin (q.reg ++ reg) (tr ++ [acts]) := by
  intro q S S' acts reg tr h ih j u a hj
  rcases sn_at_append.mp hj with ⟨_,hj⟩ | ⟨rfl,g,hg,he⟩
  · obtain ⟨k,w,hw,hu,ha⟩ := ih j u a hj
    exact ⟨k,w,List.mem_append.mpr (.inr hw),hu,ha⟩
  · obtain ⟨c,hc,hgc⟩ := h.actFwd g hg
    have hv := he.trans hgc
    have hn := congrArg FactSymbol.name hv.1
    cases q <;> simp [SnKind.acts] at hc <;> rcases hc with rfl | rfl <;> simp [snSecret,snF,snR,snPr,snAc,kFact] at hn
    rename_i w k
    have ha := hv.2
    simp only [snSecret,snF,Forall2.cons_iff,Forall2.nil_iff,and_true] at ha
    exact ⟨k,w,by simp [SnKind.reg],ha.1,ha.2⟩

theorem sn_unused_context : ∀ (tr : List (List Fact)) (u p : Term), ∃ i : String, ∀ j, ¬ snAt tr j (snPr u p (snPub i)) := by
  intro tr u p
  obtain ⟨n,hn⟩ := sn_context_bound tr.flatten u p
  let i := String.ofList (List.replicate (n + 1) 'a')
  refine ⟨i,?_⟩
  intro j hj
  obtain ⟨acts,hacts,g,hg,he⟩ := hj
  have h := hn g (List.mem_flatten.mpr ⟨acts,List.mem_of_getElem? hacts,hg⟩) i he
  simp [i,String.length_ofList] at h
  omega

theorem sn_secrecy_run : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∃ reg, snStruct reg S ns ∧ snProtect reg S tr ns ∧ snSecretOrigin reg tr ∧ snKeyEvents reg S tr ns := by
  intro S tr ns h
  induction h with
  | nil =>
    refine ⟨[],by simp [snStruct],by simp [snProtect],?_,?_⟩
    · intro j u a ha
      exact (Nat.not_lt_zero _ (sn_at_lt ha)).elim
    · intro k u i hl hb j a ha
      exact (Nat.not_lt_zero _ (sn_at_lt ha)).elim
  | step acts h hst hacts hnf ih =>
    obtain ⟨reg,hs,hp,ho,hk⟩ := ih
    rcases sn_extract hst hacts hs.2.2.2.1 with ⟨k,_,hstate⟩ | ⟨q,hq⟩
    · exact (hnf _ (sn_fresh_diff hstate)).elim
    · refine ⟨q.reg ++ reg,sn_struct_move hq hs,?_,sn_secret_move hq ho,sn_key_event_move hq hs hp hk⟩
      intro k u i hl hb
      exact sn_safe_move hq hs hl hb (hp k u i (sn_live_move hq hs hl) (fun he => hb (sn_bad_mono he)))
  | fresh acts x h hst hacts hx hn ih =>
    obtain ⟨reg,hs,hp,ho,hk⟩ := ih
    rcases sn_extract hst hacts hs.2.2.2.1 with ⟨w,rfl,hstate⟩ | ⟨q,hq⟩
    · have he := sn_fresh_id hx (sn_fresh_diff hstate)
      subst x
      refine ⟨reg,sn_struct_grow hs hn hstate,sn_protect_grow hstate hn hp,?_,?_⟩
      · intro j u a ha
        rcases sn_at_append.mp ha with ⟨_,ha⟩ | ⟨_,g,hg,_⟩
        · exact ho j u a ha
        · simp at hg
      · intro k u i hl hb j a ha
        rcases sn_at_append.mp ha with ⟨_,ha⟩ | ⟨_,g,hg,_⟩
        · refine hk k u i ?_ (fun he => hb (sn_bad_mono he)) j a ha
          rcases hl with hns | hf | hreg
          · exact .inl (fun hm => hns (List.mem_cons_of_mem _ hm))
          · have hm := Multiset.mem_coe.mpr hf
            rw [hstate,Multiset.mem_add,Multiset.mem_singleton] at hm
            rcases hm with hm | hm
            · exact .inr (.inl (Multiset.mem_coe.mp hm))
            · have ht := congrArg Fact.args hm
              change [snFresh k] = [snFresh w] at ht
              have he : snFresh k = snFresh w := (List.cons.inj ht).1
              exact .inl (fun hm => hn (he ▸ hm))
          · exact .inr (.inr hreg)
        · simp at hg
    · exact (sn_notfresh_frame hq hx).elim

theorem sn_secrecy_events : ∀ {reg S tr ns}, snSecretOrigin reg tr → snKeyEvents reg S tr ns → ∀ j n u a, snAt tr j (snSecret u a) → snAt tr n (kFact a) → ∃ m, snAt tr m (snR u) := by
  intro reg S tr ns ho hk j n u a hsec hknow
  obtain ⟨k,w,hw,hu,ha⟩ := ho j u a hsec
  obtain ⟨i,hi⟩ := sn_unused_context tr (snPub w) (snPK k)
  classical
  by_contra hn
  have hb : ¬ snBad tr k w i := by
    rintro ⟨m,hm | hm⟩
    · have he : snFEq (snR u) (snR (snPub w)) := ⟨rfl,.cons hu .nil⟩
      exact hn ⟨m,sn_at_congr he hm⟩
    · exact hi m hm
  have hs := hk k w i (.inr (.inr hw)) hb n a hknow
  unfold snSafe at hs
  rw [sn_val_eq k i ha] at hs
  exact ((sn_safe_basics.2.1 k i k).mp hs) rfl

theorem MSR_verified : thy.MSR := by
  have hall : ∀ r ∈ thy.protocol, snClean r ∧ snNoFr r ∧ snReady r := by
    intro r hr
    rcases Theory.mem_allRules.1 hr with hp | ho | hi | hf | hu | ⟨f, hf, rfl⟩
    · exact sn_rules_fixed r (.inl hp)
    · exact sn_rules_fixed r (.inr (.inl ho))
    · exact sn_rules_fixed r (.inr (.inr (.inl hi)))
    · exact sn_rules_fixed r (.inr (.inr (.inr (.inl hf))))
    · exact sn_rules_fixed r (.inr (.inr (.inr (.inr hu))))
    · exact ⟨sn_fn_clean f, sn_fn_noFr f, sn_fn_ready f hf⟩
  refine ⟨fun r hr => (hall r hr).1, fun r hr => (hall r hr).2.1, ?_⟩
  rintro _ ⟨r, hr, σ, hσ, rfl⟩ ρ' he x hx
  obtain ⟨p, hp, hxp⟩ := sn_msr3_instance (hall r hr).1 (hall r hr).2.2 hσ he.symm x hx
  obtain ⟨_, _, _, hxf⟩ := hx _ (FactMultiset.EqE.refl _ _ _)
  exact ⟨p, hp, hxp, hxf⟩

theorem executable_verified : thy.ExistsTrace lemma_executable := by
  exact ⟨_, Trace.ofLists snETrace, Theory.traces_of_run snE_run, snE_admissible, snE_property⟩

theorem soundness_verified : thy.AllTraces lemma_soundness := by
  intro n tr ht ha
  obtain ⟨S,trl,ns,hr,hl⟩ := (Theory.traces_iff_run thy tr).mp ht
  have he : n = trl.length := by
    simpa only [Vector.length_toList,List.length_map] using congrArg List.length hl
  subst n
  have htr : tr = Trace.ofLists trl := Vector.toList_inj.mp (hl.trans (Trace.ofLists_toList trl).symm)
  subst tr
  obtain ⟨_,_,_,hc⟩ := sn_run_inv hr
  exact sn_formula_correspond (hc (sn_restriction_equal ha))

theorem key_secrecy_verified : thy.AllTraces lemma_key_secrecy := by
  intro n tr ht ha
  obtain ⟨S,trl,ns,hr,hl⟩ := (Theory.traces_iff_run thy tr).mp ht
  have he : n = trl.length := by
    simpa only [Vector.length_toList,List.length_map] using congrArg List.length hl
  subst n
  have htr : tr = Trace.ofLists trl := Vector.toList_inj.mp (hl.trans (Trace.ofLists_toList trl).symm)
  subst tr
  obtain ⟨_,_,_,ho,hk⟩ := sn_secrecy_run hr
  intro θ
  unfold lemma_key_secrecy
  intro u a tim hsec
  let θ' := ((θ.upd ⟨"U",.msg⟩ u).upd ⟨"a",.msg⟩ a).upd ⟨"i",.temp⟩ tim
  let sf := snSecret (.var ⟨"U",.msg⟩) (.var ⟨"a",.msg⟩)
  have hs : (Formula.act sf "i").sat thy.equations thy.sig (Trace.ofLists trl) θ' := hsec
  obtain ⟨j,_,hj⟩ := (Formula.sat_act _ _ _ _ _ _).mp hs
  have hj' : snAt trl j (snSecret u.1 a.1) := hj
  classical
  by_cases hK : ∃ n, snAt trl n (kFact a.1)
  · obtain ⟨n,hn⟩ := hK
    obtain ⟨m,hm⟩ := sn_secrecy_events ho hk j n u.1 a.1 hj' hn
    right
    let mm : Dom thy.sig .temp := ⟨tp ((m : Rat)+1),⟨_,rfl⟩,by simp [tp]⟩
    refine ⟨mm,?_⟩
    apply (Formula.sat_act _ _ _ _ _ (θ'.upd ⟨"j",.temp⟩ mm)).mpr
    exact ⟨m,rfl,hm⟩
  · left
    rintro ⟨jj,hj⟩
    have hh : (Formula.act (kFact (.var ⟨"a",.msg⟩)) "j").sat thy.equations thy.sig (Trace.ofLists trl) (θ'.upd ⟨"j",.temp⟩ jj) := hj
    obtain ⟨m,_,hm⟩ := (Formula.sat_act _ _ _ _ _ _).mp hh
    exact hK ⟨m,hm⟩

end LM_SchnorrNIZK

#print axioms LM_SchnorrNIZK.MSR_verified
#print axioms LM_SchnorrNIZK.executable_verified
#print axioms LM_SchnorrNIZK.soundness_verified
#print axioms LM_SchnorrNIZK.key_secrecy_verified
