import TamarinLib
open TamarinLib

namespace LM_NSPK3

/-- Tamarin rule:
  rule Register_pk:
    [ Fr(~ltkA) ]
    -->
    [ !Ltk($A, ~ltkA), !Pk($A, pk(~ltkA)), Out(pk(~ltkA)) ]
-/

def rule_Register_pk : Rule where
  name := "Register_pk"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"ltkA", .fresh⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"A", .pub⟩, .var ⟨"ltkA", .fresh⟩]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"A", .pub⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkA", .fresh⟩]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ltkA", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_ltk:
    [ !Ltk(A, ltkA) ] --[ RevLtk(A)    ]-> [ Out(ltkA) ]
-/

def rule_Reveal_ltk : Rule where
  name := "Reveal_ltk"
  prems := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"ltkA", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"RevLtk", false, 1⟩, [.var ⟨"A", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"ltkA", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule I_1:
    let m1 = aenc{'1', ~ni, $I}pkR
    in
      [ Fr(~ni)
      , !Pk($R, pkR)
      ]
    --[ OUT_I_1(m1)
      ]->
      [ Out( m1 )
      , St_I_1($I, $R, ~ni)
      ]
-/

def rule_I_1 : Rule where
  name := "I_1"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"ni", .fresh⟩]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"R", .pub⟩, .var ⟨"pkR", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"OUT_I_1", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "1"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .fresh⟩, .var ⟨"I", .pub⟩]], .var ⟨"pkR", .msg⟩]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "1"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .fresh⟩, .var ⟨"I", .pub⟩]], .var ⟨"pkR", .msg⟩]]⟩,
     ⟨⟨"St_I_1", false, 3⟩, [.var ⟨"I", .pub⟩, .var ⟨"R", .pub⟩, .var ⟨"ni", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule R_1:
    let m1 = aenc{'1', ni, I}pk(ltkR)
        m2 = aenc{'2', ni, ~nr}pkI
    in
      [ !Ltk($R, ltkR)
      , In( m1 )
      , !Pk(I, pkI)
      , Fr(~nr)
      ]
    --[ IN_R_1_ni( ni, m1 )
      , OUT_R_1( m2 )
      , Running(I, $R, <'init',ni,~nr>)
      ]->
      [ Out( m2 )
      , St_R_1($R, I, ni, ~nr)
      ]
-/

def rule_R_1 : Rule where
  name := "R_1"
  prems := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"R", .pub⟩, .var ⟨"ltkR", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "1"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .msg⟩, .var ⟨"I", .msg⟩]], .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .msg⟩]]]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"I", .msg⟩, .var ⟨"pkI", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"nr", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"IN_R_1_ni", false, 2⟩, [.var ⟨"ni", .msg⟩, .app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "1"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .msg⟩, .var ⟨"I", .msg⟩]], .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .msg⟩]]]⟩,
     ⟨⟨"OUT_R_1", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "2"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .msg⟩, .var ⟨"nr", .fresh⟩]], .var ⟨"pkI", .msg⟩]]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"I", .msg⟩, .var ⟨"R", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "init"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .msg⟩, .var ⟨"nr", .fresh⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "2"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .msg⟩, .var ⟨"nr", .fresh⟩]], .var ⟨"pkI", .msg⟩]]⟩,
     ⟨⟨"St_R_1", false, 4⟩, [.var ⟨"R", .pub⟩, .var ⟨"I", .msg⟩, .var ⟨"ni", .msg⟩, .var ⟨"nr", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule I_2:
    let m2 = aenc{'2', ni, nr}pk(ltkI)
        m3 = aenc{'3', nr}pkR
    in
      [ St_I_1(I, R, ni)
      , !Ltk(I, ltkI)
      , In( m2 )
      , !Pk(R, pkR)
      ]
    --[ IN_I_2_nr( nr, m2)
      , Commit (I, R, <'init',ni,nr>)
      , Running(R, I, <'resp',ni,nr>)
      ]->
      [ Out( m3 )
      , Secret(I,R,nr)
      , Secret(I,R,ni)
      ]
-/

def rule_I_2 : Rule where
  name := "I_2"
  prems := ([⟨⟨"St_I_1", false, 3⟩, [.var ⟨"I", .msg⟩, .var ⟨"R", .msg⟩, .var ⟨"ni", .msg⟩]⟩,
     ⟨⟨"Ltk", true, 2⟩, [.var ⟨"I", .msg⟩, .var ⟨"ltkI", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "2"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .msg⟩, .var ⟨"nr", .msg⟩]], .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .msg⟩]]]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"R", .msg⟩, .var ⟨"pkR", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"IN_I_2_nr", false, 2⟩, [.var ⟨"nr", .msg⟩, .app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "2"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .msg⟩, .var ⟨"nr", .msg⟩]], .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .msg⟩]]]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"I", .msg⟩, .var ⟨"R", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "init"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .msg⟩, .var ⟨"nr", .msg⟩]]]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"R", .msg⟩, .var ⟨"I", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "resp"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .msg⟩, .var ⟨"nr", .msg⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "3"), .var ⟨"nr", .msg⟩], .var ⟨"pkR", .msg⟩]]⟩,
     ⟨⟨"Secret", false, 3⟩, [.var ⟨"I", .msg⟩, .var ⟨"R", .msg⟩, .var ⟨"nr", .msg⟩]⟩,
     ⟨⟨"Secret", false, 3⟩, [.var ⟨"I", .msg⟩, .var ⟨"R", .msg⟩, .var ⟨"ni", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule R_2:
      [ St_R_1(R, I, ni, nr)
      , !Ltk(R, ltkR)
      , In( aenc{'3', nr}pk(ltkR) )
      ]
    --[ Commit (R, I, <'resp',ni,nr>)
      ]->
      [ Secret(R,I,nr)
      , Secret(R,I,ni)
      ]
-/

def rule_R_2 : Rule where
  name := "R_2"
  prems := ([⟨⟨"St_R_1", false, 4⟩, [.var ⟨"R", .msg⟩, .var ⟨"I", .msg⟩, .var ⟨"ni", .msg⟩, .var ⟨"nr", .msg⟩]⟩,
     ⟨⟨"Ltk", true, 2⟩, [.var ⟨"R", .msg⟩, .var ⟨"ltkR", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "3"), .var ⟨"nr", .msg⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .msg⟩]]]⟩] : List Fact)
  acts := ([⟨⟨"Commit", false, 3⟩, [.var ⟨"R", .msg⟩, .var ⟨"I", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "resp"), .app ⟨"pair", 2⟩ [.var ⟨"ni", .msg⟩, .var ⟨"nr", .msg⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"Secret", false, 3⟩, [.var ⟨"R", .msg⟩, .var ⟨"I", .msg⟩, .var ⟨"nr", .msg⟩]⟩,
     ⟨⟨"Secret", false, 3⟩, [.var ⟨"R", .msg⟩, .var ⟨"I", .msg⟩, .var ⟨"ni", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Secrecy_claim:
    [ Secret(A, B, m) ] --[ Secret(A, B, m) ]-> []
-/

def rule_Secrecy_claim : Rule where
  name := "Secrecy_claim"
  prems := ([⟨⟨"Secret", false, 3⟩, [.var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Secret", false, 3⟩, [.var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- lemma nonce_secrecy: all-traces
  "not(
          Ex A B s #i.
            Secret(A, B, s) @ i
          & (Ex #j. K(s) @ j)
          & not (Ex #r. RevLtk(A) @ r)
          & not (Ex #r. RevLtk(B) @ r)
         )" -/
def lemma_nonce_secrecy : Formula :=
  .not (.ex ⟨"A", .msg⟩ (
      .ex ⟨"B", .msg⟩ (
        .ex ⟨"s", .msg⟩ (
          .ex ⟨"i", .temp⟩ (
            .and
              (.and
                (.and
                  (.act ⟨⟨"Secret", false, 3⟩, [.var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"s", .msg⟩]⟩ "i")
                  (.ex ⟨"j", .temp⟩ (
                    .act ⟨⟨"K", true, 1⟩, [.var ⟨"s", .msg⟩]⟩ "j")))
                (.not (.ex ⟨"r", .temp⟩ (
                    .act ⟨⟨"RevLtk", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "r"))))
              (.not (.ex ⟨"r", .temp⟩ (
                  .act ⟨⟨"RevLtk", false, 1⟩, [.var ⟨"B", .msg⟩]⟩ "r"))))))))

/-- lemma injective_agree: all-traces
  "All actor peer params #i.
          Commit(actor, peer, params) @ i
        ==>
            (Ex #j. Running(actor, peer, params) @ j & j < i
              & not(Ex actor2 peer2 #i2.
                      Commit(actor2, peer2, params) @ i2 & not(#i = #i2)
                   )
            )
          | (Ex #r. RevLtk(actor) @ r)
          | (Ex #r. RevLtk(peer)  @ r)" -/
def lemma_injective_agree : Formula :=
  .all ⟨"actor", .msg⟩ (
    .all ⟨"peer", .msg⟩ (
      .all ⟨"params", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"actor", .msg⟩, .var ⟨"peer", .msg⟩, .var ⟨"params", .msg⟩]⟩ "i")
            (.or
              (.or
                (.ex ⟨"j", .temp⟩ (
                  .and
                    (.and
                      (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"actor", .msg⟩, .var ⟨"peer", .msg⟩, .var ⟨"params", .msg⟩]⟩ "j")
                      (.tplt "j" "i"))
                    (.not (.ex ⟨"actor2", .msg⟩ (
                        .ex ⟨"peer2", .msg⟩ (
                          .ex ⟨"i2", .temp⟩ (
                            .and
                              (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"actor2", .msg⟩, .var ⟨"peer2", .msg⟩, .var ⟨"params", .msg⟩]⟩ "i2")
                              (.not (.tpeq "i" "i2")))))))))
                (.ex ⟨"r", .temp⟩ (
                  .act ⟨⟨"RevLtk", false, 1⟩, [.var ⟨"actor", .msg⟩]⟩ "r")))
              (.ex ⟨"r", .temp⟩ (
                .act ⟨⟨"RevLtk", false, 1⟩, [.var ⟨"peer", .msg⟩]⟩ "r")))))))

/-- lemma session_key_setup_possible: exists-trace
  "Ex A B s #i.
        Secret(A, B, s) @ i
      & not (Ex #r. RevLtk(A) @ r)
      & not (Ex #r. RevLtk(B) @ r)" -/
def lemma_session_key_setup_possible : Formula :=
  .ex ⟨"A", .msg⟩ (
    .ex ⟨"B", .msg⟩ (
      .ex ⟨"s", .msg⟩ (
        .ex ⟨"i", .temp⟩ (
          .and
            (.and
              (.act ⟨⟨"Secret", false, 3⟩, [.var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"s", .msg⟩]⟩ "i")
              (.not (.ex ⟨"r", .temp⟩ (
                  .act ⟨⟨"RevLtk", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "r"))))
            (.not (.ex ⟨"r", .temp⟩ (
                .act ⟨⟨"RevLtk", false, 1⟩, [.var ⟨"B", .msg⟩]⟩ "r")))))))

/-- theory NSPK3 -/
def thy : Theory where
  name := "NSPK3"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"aenc", 2⟩, ⟨"adec", 2⟩, ⟨"pk", 1⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"adec", 2⟩ [.app ⟨"aenc", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩}
  rules := {rule_Register_pk, rule_Reveal_ltk, rule_I_1, rule_R_1, rule_I_2, rule_R_2, rule_Secrecy_claim}
  restrictions := ∅
  lemmata := {.forallTrace "nonce_secrecy" lemma_nonce_secrecy, .forallTrace "injective_agree" lemma_injective_agree, .existsTrace "session_key_setup_possible" lemma_session_key_setup_possible}

/-! ## Lemma library -/

def msrNF (f : FunctionSymbol) (xs : List Term) : Term :=
  if f = ⟨"fst", 1⟩ then
    match xs with
    | [.app g [a,b]] => if g = ⟨"pair", 2⟩ then a else .app f xs
    | _ => .app f xs
  else if f = ⟨"snd", 1⟩ then
    match xs with
    | [.app g [a,b]] => if g = ⟨"pair", 2⟩ then b else .app f xs
    | _ => .app f xs
  else if f = ⟨"adec", 2⟩ then
    match xs with
    | [.app g [a,.app h [k]], j] => if g = ⟨"aenc", 2⟩ ∧ h = ⟨"pk", 1⟩ ∧ k = j then a else .app f xs
    | _ => .app f xs
  else .app f xs

def msrModel : Model := ⟨Term, Term.const, msrNF⟩
def msrEval : Term → Term := msrModel.eval (fun _ => .const (.pub ""))

def msrCtor (f : FunctionSymbol) : Bool := decide (f ≠ ⟨"fst", 1⟩ ∧ f ≠ ⟨"snd", 1⟩ ∧ f ≠ ⟨"adec", 2⟩)

noncomputable def msrVars : Term → List Var :=
  Term.rec (motive_2 := fun _ => List Var) (fun _ => []) (fun v => [v]) (fun _ _ vs => vs) [] (fun _ _ vs ws => vs ++ ws)
noncomputable def msrVarsList (ts : List Term) : List Var := ts.flatMap msrVars

noncomputable def msrConstructor : Term → Bool :=
  Term.rec (motive_2 := fun _ => Bool) (fun _ => true) (fun _ => true) (fun f _ b => msrCtor f && b) true (fun _ _ a b => a && b)

noncomputable def msrNoFresh : Term → Bool :=
  Term.rec (motive_2 := fun _ => Bool) (fun c => c.sort != .fresh) (fun _ => true) (fun _ _ b => b) true (fun _ _ a b => a && b)

def msrFactsOK (M : FactMultiset) : Prop := ∀ f ∈ M, f.args.all msrNoFresh = true

def msrPremOK (M : FactMultiset) : Prop := ∀ f ∈ M, f.args.all msrConstructor = true

def msrVarsOK (r : Rule) : Prop := ∀ f ∈ r.concs, ∀ v ∈ msrVarsList f.args,
   ∃ g ∈ r.prems, v ∈ msrVarsList g.args

def msrRuleOK (r : Rule) : Prop :=
   msrFactsOK (r.prems + r.acts + r.concs) ∧ (∀ f ∈ r.concs, f.symbol.name ≠ "Fr") ∧
   msrPremOK r.prems ∧ msrVarsOK r ∧
   (∀ f ∈ r.concs, ∀ t ∈ f.args, t.wellSorted thy.sig ∧ t.sort ≼ .msg)

theorem msrNF_shape : ∀ f xs, msrNF f xs = .app f xs ∨
  (∃ a b, f = ⟨"fst", 1⟩ ∧ xs = [.app ⟨"pair", 2⟩ [a,b]] ∧ msrNF f xs = a) ∨
  (∃ a b, f = ⟨"snd", 1⟩ ∧ xs = [.app ⟨"pair", 2⟩ [a,b]] ∧ msrNF f xs = b) ∨
  (∃ a k, f = ⟨"adec", 2⟩ ∧ xs = [.app ⟨"aenc", 2⟩ [a,.app ⟨"pk", 1⟩ [k]], k] ∧ msrNF f xs = a) := by
  intro f xs
  unfold msrNF
  split
  · rename_i hf
    split
    · split
      · rename_i a b hg
        subst_vars
        exact Or.inr (Or.inl ⟨_, _, rfl, rfl, rfl⟩)
      · exact Or.inl rfl
    · exact Or.inl rfl
  · split
    · rename_i hf
      split
      · split
        · rename_i hg
          subst_vars
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, rfl⟩))
        · exact Or.inl rfl
      · exact Or.inl rfl
    · split
      · rename_i hf
        split
        · split
          · rename_i hg
            obtain ⟨hg, hh, hj⟩ := hg
            subst_vars
            exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl, rfl, rfl⟩))
          · exact Or.inl rfl
        · exact Or.inl rfl
      · exact Or.inl rfl

theorem msrSyntax : (∀ f ts, msrVars (.app f ts) = msrVarsList ts) ∧
  (∀ f ts, msrConstructor (.app f ts) = (msrCtor f && ts.all msrConstructor)) ∧
  (∀ f ts, msrNoFresh (.app f ts) = ts.all msrNoFresh) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro f ts
  · unfold msrVars msrVarsList
    induction ts with
    | nil => rfl
    | cons a as ih =>
      change msrVars a ++ msrVars (.app f as) = msrVars a ++ as.flatMap msrVars
      exact congrArg (msrVars a ++ ·) ih
  · have ht : Term.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool) (fun _ => true) (fun _ => true) (fun f _ b => msrCtor f && b) true (fun _ _ a b => a && b) ts = ts.all msrConstructor := by
      induction ts with
      | nil => rfl
      | cons a as ih =>
        change (msrConstructor a && _) = (msrConstructor a && as.all msrConstructor)
        rw [ih]
    exact congrArg (msrCtor f && ·) ht
  · induction ts with
    | nil => rfl
    | cons a as ih =>
      change (msrNoFresh a && msrNoFresh (.app f as)) = (msrNoFresh a && as.all msrNoFresh)
      rw [ih]

theorem msrNF_sub : ∀ f xs, (msrNF f xs).subTerms ⊆ (Term.app f xs).subTerms := by
  intro f xs u hu
  rcases msrNF_shape f xs with h | ⟨a,b,rfl,rfl,h⟩ | ⟨a,b,rfl,rfl,h⟩ | ⟨a,k,rfl,rfl,h⟩
  · rwa [h] at hu
  all_goals rw [h] at hu; simp [Term.subTerms, Term.argSubTerms, hu]

theorem msrSortedSubst : ∀ t : Term, ∀ σ : Subst, σ.wellSorted thy.sig → t.wellSorted thy.sig → t.sort ≼ .msg → (t.subst σ).wellSorted thy.sig ∧ (t.subst σ).sort ≼ .msg := by
  intro t σ hσ
  refine Term.rec (motive_1 := fun t => t.wellSorted thy.sig → t.sort ≼ .msg → (t.subst σ).wellSorted thy.sig ∧ (t.subst σ).sort ≼ .msg)
   (motive_2 := fun ts => ∀ t ∈ ts, t.wellSorted thy.sig → t.sort ≼ .msg → (t.subst σ).wellSorted thy.sig ∧ (t.subst σ).sort ≼ .msg) ?_ ?_ ?_ ?_ ?_ t
  · exact fun c h s => ⟨h,s⟩
  · intro v _ hs
    refine ⟨(hσ v).1, ?_⟩
    have hv := (hσ v).2
    change v.sort ≼ .msg at hs
    cases hv' : (σ v).sort <;> cases vs : v.sort <;> simp_all [TSort.subsort]
  · intro f ts ih hw _
    rcases (Term.wellSorted_app _ _ _).1 hw with ⟨hf,hl,ha⟩
    simp only [Term.subst_app', Term.wellSorted_app, List.length_map, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Term.sort_app, TSort.subsort_refl, and_true]
    refine ⟨hf,hl,?_⟩
    intro a ha'
    exact And.comm.mp (ih a ha' (ha a ha').2 (ha a ha').1)
  · simp
  · intro a as ia ias b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ia
    · exact ias b h

theorem msrListSub : ∀ ts : List Term, ∀ u : Term, u ∈ Term.argSubTerms ts ↔ ∃ t ∈ ts, u ∈ t.subTerms := by
  intro ts u
  induction ts with
  | nil => simp [Term.argSubTerms]
  | cons a as ih => simp [Term.argSubTerms, ih, or_and_right, exists_or]

theorem msrCtor_app : ∀ f xs, msrCtor f = true → msrNF f xs = .app f xs := by
  intro f xs h
  simp only [msrCtor, decide_eq_true_eq] at h
  simp [msrNF, h.1, h.2.1, h.2.2]

theorem msrNF_step : ∀ f xs, (Term.app f xs).wellSorted thy.sig →
  (msrNF f xs).wellSorted thy.sig ∧ (msrNF f xs).sort ≼ .msg ∧ EqE thy.equations thy.sig (.app f xs) (msrNF f xs) := by
  intro f xs hw
  rcases msrNF_shape f xs with h | ⟨a,b,rfl,rfl,h⟩ | ⟨a,b,rfl,rfl,h⟩ | ⟨a,b,rfl,rfl,h⟩
  · rw [h]; exact ⟨hw, rfl, .refl _⟩
  all_goals
   rw [h]
   simp only [Term.wellSorted_app, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hw
   have ha' : a.sort ≼ .msg ∧ a.wellSorted thy.sig := by tauto
   have hb' : b.sort ≼ .msg ∧ b.wellSorted thy.sig := by tauto
   refine ⟨?_, ?_, ?_⟩
   · first | exact ha'.2 | exact hb'.2
   · first | exact ha'.1 | exact hb'.1
   let σ := Subst.ofList [(⟨"x.1", .msg⟩, a), (⟨"x.2", .msg⟩, b)]
   have hσ : σ.wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa using And.intro (And.comm.mp ha') (And.comm.mp hb'))
   first
   | exact EqE.ax ⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩ σ (by simp [thy]) (by simp [Equation.wellSorted, Term.wellSorted, thy]) hσ
   | exact EqE.ax ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩ σ (by simp [thy]) (by simp [Equation.wellSorted, Term.wellSorted, thy]) hσ
   | exact EqE.ax ⟨.app ⟨"adec", 2⟩ [.app ⟨"aenc", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩ σ (by simp [thy]) (by simp [Equation.wellSorted, Term.wellSorted, thy]) hσ

theorem msrNoFresh_support : ∀ t u : Term, msrNoFresh t = true → u ∈ t.subTerms → !u.isFreshName := by
  intro t u
  refine Term.rec (motive_1 := fun t => msrNoFresh t = true → u ∈ t.subTerms → !u.isFreshName)
   (motive_2 := fun ts => ∀ a ∈ ts, msrNoFresh a = true → u ∈ a.subTerms → !u.isFreshName) ?_ ?_ ?_ ?_ ?_ t
  · intro c hn h
    have e : u = .const c := h
    subst u
    exact hn
  · intro v _ h
    have e : u = .var v := h
    subst u; rfl
  · intro f ts ih hn h
    rw [msrSyntax.2.2, List.all_eq_true] at hn
    rcases h with h | h
    · have e : u = .app f ts := h
      subst u; rfl
    · obtain ⟨a, ha, hs⟩ := (msrListSub _ _).mp h
      exact ih a ha (hn a ha) hs
  · simp
  · intro a as ia ias b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ia
    · exact ias b h

theorem msrEval_app : ∀ (ρ : Var → Term) f ts, msrModel.eval ρ (.app f ts) = msrNF f (ts.map (fun t => msrModel.eval ρ t)) := by
  intro ρ f ts
  exact Model.eval_app msrModel ρ f ts

theorem msrModel_sat : msrModel.Satisfies thy.equations := by
  intro e he ρ
  change Var → Term at ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl <;>
    simp [msrModel, msrNF, Model.eval, Model.evalList] <;> simp

def msrPublicVarsOK (r : Rule) : Prop := ∀ f ∈ r.concs, ∀ v ∈ msrVarsList f.args,
   v.sort = .pub ∨ ∃ g ∈ r.prems, v ∈ msrVarsList g.args

def msrRuleValid (r : Rule) : Prop :=
   msrFactsOK (r.prems + r.acts + r.concs) ∧ (∀ f ∈ r.concs, f.symbol.name ≠ "Fr") ∧
   msrPremOK r.prems ∧ msrPublicVarsOK r ∧
   (∀ f ∈ r.concs, ∀ t ∈ f.args, t.wellSorted thy.sig ∧ t.sort ≼ .msg)

theorem msrCtor_support : ∀ t : Term, ∀ (ρ : Var → Term) (u : Term) (v : Var), msrConstructor t = true → v ∈ msrVars t → u ∈ (ρ v).subTerms → u ∈ (msrModel.eval ρ t).subTerms := by
  intro t ρ u v
  refine Term.rec (motive_1 := fun t => msrConstructor t = true → v ∈ msrVars t → u ∈ (ρ v).subTerms → u ∈ (msrModel.eval ρ t).subTerms)
   (motive_2 := fun ts => ∀ a ∈ ts, msrConstructor a = true → v ∈ msrVars a → u ∈ (ρ v).subTerms → u ∈ (msrModel.eval ρ a).subTerms) ?_ ?_ ?_ ?_ ?_ t
  · intro c _ h; simp [msrVars] at h
  · intro w _ hw h
    have e : v = w := by simpa [msrVars] using hw
    subst w; exact h
  · intro f ts ih h hv hu
    rw [msrSyntax.2.1, Bool.and_eq_true, List.all_eq_true] at h
    rw [msrSyntax.1] at hv
    obtain ⟨a, ha, hv⟩ := List.mem_flatMap.mp hv
    rw [msrEval_app, msrCtor_app _ _ h.1]
    exact Or.inr ((msrListSub _ _).mpr ⟨_, List.mem_map_of_mem ha, ih a ha (h.2 a ha) hv hu⟩)
  · simp
  · intro a as ia ias b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ia
    · exact ias b h

theorem msrNF_support : ∀ t : Term, ∀ (ρ : Var → Term) (u : Term), u.isFreshName → u ∈ (msrModel.eval ρ t).subTerms →
  u ∈ t.subTerms ∨ ∃ v ∈ msrVars t, u ∈ (ρ v).subTerms := by
  intro t ρ u hu
  refine Term.rec (motive_1 := fun t => u ∈ (msrModel.eval ρ t).subTerms → u ∈ t.subTerms ∨ ∃ v ∈ msrVars t, u ∈ (ρ v).subTerms)
   (motive_2 := fun ts => ∀ a ∈ ts, u ∈ (msrModel.eval ρ a).subTerms → u ∈ a.subTerms ∨ ∃ v ∈ msrVars a, u ∈ (ρ v).subTerms) ?_ ?_ ?_ ?_ ?_ t
  · intro c h; exact Or.inl h
  · intro v h; exact .inr ⟨v, by simp [msrVars], h⟩
  · intro f ts ih h
    rw [msrEval_app] at h
    have he := msrNF_sub f (ts.map (fun a => msrModel.eval ρ a)) h
    simp only [Term.subTerms, Set.mem_union, Set.mem_singleton_iff] at he
    rcases he with he | he
    · exfalso; rw [he] at hu; exact Bool.noConfusion hu
    · obtain ⟨b, hb, hub⟩ := (msrListSub _ _).mp he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      rcases ih a ha hub with hsub | ⟨v, hv, huv⟩
      · exact .inl (Or.inr ((msrListSub _ _).mpr ⟨a, ha, hsub⟩))
      · exact .inr ⟨v, by rw [msrSyntax.1]; exact List.mem_flatMap.mpr ⟨a,ha,hv⟩, huv⟩
  · simp
  · intro a as ia ias b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ia
    · exact ias b h

theorem msrRelMap : ∀ (M : FactMultiset) (f g : Fact → Fact), (∀ a ∈ M, Fact.EqE thy.equations thy.sig (f a) (g a)) → FactMultiset.EqE thy.equations thy.sig (M.map f) (M.map g) := by
  intro M f g
  induction M using Multiset.induction_on with
  | empty => intro; exact FactMultiset.EqE.refl _ _ _
  | cons a M ih =>
    intro h
    unfold FactMultiset.EqE
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.rel_iff]
    exact .inr ⟨_, _, _, _, h a (by simp), ih (fun b hb => h b (by simp [hb])), rfl, rfl⟩

theorem msrRules_valid : ∀ r ∈ thy.protocol, msrRuleValid r := by
  intro r hr
  rw [Theory.mem_allRules] at hr
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | ⟨f,(rfl | rfl | rfl | rfl | rfl | rfl),rfl⟩ <;>
    simp [msrRuleValid, msrFactsOK, msrPremOK, msrPublicVarsOK, rule_Register_pk, rule_Reveal_ltk, rule_I_1, rule_R_1, rule_I_2, rule_R_2, rule_Secrecy_claim, MD.out, MD.inn, MD.fresh, MD.pub, MD.fn, MD.args, MD.x, List.range_succ, frFact, kFact, Multiset.mem_add, Multiset.mem_coe, msrVarsList, msrVars, msrConstructor, msrCtor, msrNoFresh, thy, Term.wellSorted, forall_eq_or_imp, exists_eq_or_imp, forall_and, or_imp, imp_and] <;>
    simp_all

theorem msrEval_sound : ∀ t : Term, t.wellSorted thy.sig → t.sort ≼ .msg → t.isGround →
  (msrEval t).wellSorted thy.sig ∧ (msrEval t).sort ≼ .msg ∧ EqE thy.equations thy.sig t (msrEval t) := by
  intro t
  refine Term.rec (motive_1 := fun t => t.wellSorted thy.sig → t.sort ≼ .msg → t.isGround → (msrEval t).wellSorted thy.sig ∧ (msrEval t).sort ≼ .msg ∧ EqE thy.equations thy.sig t (msrEval t))
   (motive_2 := fun ts => (∀ a ∈ ts, a.sort ≼ .msg ∧ a.wellSorted thy.sig) → ts.all Term.isGround = true →
    (∀ b ∈ ts.map msrEval, b.sort ≼ .msg ∧ b.wellSorted thy.sig) ∧ List.Forall₂ (EqE thy.equations thy.sig) ts (ts.map msrEval)) ?_ ?_ ?_ ?_ ?_ t
  · intro c hw hs _; exact ⟨hw, hs, .refl _⟩
  · intro v _ _ h; simp at h
  · intro f ts ih hw _ hg
    obtain ⟨hf,hlen,ha⟩ := (Term.wellSorted_app _ _ _).1 hw
    obtain ⟨hn,he⟩ := ih ha (by simpa using hg)
    have hw' : (Term.app f (ts.map msrEval)).wellSorted thy.sig := (Term.wellSorted_app _ _ _).2 ⟨hf, by simpa using hlen, hn⟩
    have hn' := msrNF_step f _ hw'
    have hs : msrEval (.app f ts) = msrNF f (ts.map msrEval) := msrEval_app _ _ _
    rw [hs]
    exact ⟨hn'.1, hn'.2.1, (EqE.app f he hw hw').trans hn'.2.2⟩
  · simp
  · intro a as ia ias hs hg
    simp only [List.all_cons, Bool.and_eq_true] at hg
    have ha := hs a (by simp)
    obtain ⟨hn, sn, he⟩ := ia ha.2 ha.1 hg.1
    obtain ⟨hq, eq⟩ := ias (fun b hb => hs b (List.mem_cons_of_mem _ hb)) hg.2
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨sn,hn⟩
      · exact hq b hb
    · exact .cons he eq

theorem msrEval_subst : ∀ t (σ : Subst), msrEval (t.subst σ) = msrModel.eval (fun v => msrEval (σ v)) t := by
  intro t σ
  exact Model.eval_subst msrModel _ σ t

theorem msrListMapRel : ∀ (ts : List Term) (fn : Term → Term) (R : Term → Term → Prop), (∀ a ∈ ts, R a (fn a)) → List.Forall₂ R ts (ts.map fn) := by
  intro ts fn R
  induction ts with
  | nil => intro; exact .nil
  | cons a as ih => intro h; exact .cons (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem msrEval_contains : ∀ t u, u.isFreshName → u ∈ (msrEval t).subTerms → u ∈ t.subTerms := by
  intro t u hu h
  rcases msrNF_support t (fun _ => .const (.pub "")) u hu h with ht | ⟨v,_,he⟩
  · exact ht
  · have hh : u = .const (.pub "") := he
    rw [hh] at hu
    exact Bool.noConfusion hu

theorem msrEqEvalArgs : ∀ {ts us : List Term}, List.Forall₂ (EqE thy.equations thy.sig) ts us → ts.map msrEval = us.map msrEval := by
  intro ts us h
  induction h with
  | nil => rfl
  | @cons a b as bs he ht ih =>
    exact congrArg₂ List.cons (Model.eval_sound msrModel_sat _ he) ih

def msrEvalFact (f : Fact) : Fact := { f with args := f.args.map msrEval }

theorem msrCheck1 : MSR1 thy.protocol := by
  intro r hr f hf t ht
  have h := (msrRules_valid r hr).1 f hf
  obtain ⟨a,ha,ht'⟩ := (msrListSub f.args t).1 ht
  exact msrNoFresh_support a t (List.all_eq_true.mp h a ha) ht'

theorem msrEval_pub : ∀ (σ : Subst) (v : Var), σ.valuation thy.sig → v.sort = .pub → ∀ u, u.isFreshName → u ∉ (msrEval (σ v)).subTerms := by
  intro σ v hσ hv u hu
  have hg := hσ.1 v
  have hs := (hσ.2 v).2
  rw [hv] at hs
  cases h : σ v with
  | var w => simp [h] at hg
  | app f xs => simp [h, TSort.subsort] at hs
  | const c =>
    cases c with
    | fresh n => simp [h, TSort.subsort] at hs
    | time q => simp [h, TSort.subsort] at hs
    | pub n =>
      intro he
      have hh : u = .const (.pub n) := he
      rw [hh] at hu
      exact Bool.noConfusion hu

theorem msrCheck2 : MSR2 thy.protocol := by
  intro r hr x hx
  exact (msrRules_valid r hr).2.1 _ hx rfl

theorem msrEvalFact_prem : ∀ {r : Rule}, msrPremOK r.prems → ∀ (σ : Subst) (u : Term) (v : Var), u ∈ (msrEval (σ v)).subTerms →
  ∀ g ∈ r.prems, v ∈ msrVarsList g.args → u ∈ (msrEvalFact (g.subst σ)).subTerms := by
  intro r hp σ u v hv g hg hv'
  obtain ⟨a,ha,hva⟩ := List.mem_flatMap.mp hv'
  change u ∈ Term.argSubTerms ((g.args.map (Term.subst σ)).map msrEval)
  apply (msrListSub _ _).mpr
  refine ⟨msrEval (a.subst σ), List.mem_map_of_mem (List.mem_map_of_mem ha), ?_⟩
  rw [msrEval_subst]
  exact msrCtor_support a _ u v (List.all_eq_true.mp (hp g hg) a ha) hva hv

theorem msrFact_transport : ∀ {p q : Fact} {u : Term}, Fact.EqE thy.equations thy.sig p q → u.isFreshName → u ∈ (msrEvalFact p).subTerms → u ∈ q.subTerms := by
  intro p q u he hu h
  change u ∈ Term.argSubTerms (p.args.map msrEval) at h
  rw [msrEqEvalArgs he.2] at h
  obtain ⟨b,hb,hsub⟩ := (msrListSub _ _).mp h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact (msrListSub _ _).mpr ⟨a,ha,msrEval_contains a u hu hsub⟩

theorem msrConcs_eval : ∀ r ∈ thy.protocol, ∀ (σ : Subst), σ.valuation thy.sig →
  FactMultiset.EqE thy.equations thy.sig (r.subst σ).concs (r.concs.map (fun f => msrEvalFact (f.subst σ))) := by
  intro r hr σ hσ
  rw [Rule.subst_concs]
  apply msrRelMap
  intro f hf
  refine ⟨rfl, ?_⟩
  change List.Forall₂ (EqE thy.equations thy.sig) (f.args.map (Term.subst σ)) ((f.args.map (Term.subst σ)).map msrEval)
  apply msrListMapRel
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  obtain ⟨hw,hs⟩ := (msrRules_valid r hr).2.2.2.2 f hf a ha
  obtain ⟨hw',hs'⟩ := msrSortedSubst a σ hσ.2 hw hs
  exact (msrEval_sound _ hw' hs' (Term.ground_subst hσ.1 a)).2.2

theorem msrEvalFact_conc : ∀ r ∈ thy.protocol, ∀ (σ : Subst), σ.valuation thy.sig → ∀ (u : Term), u.isFreshName →
  ∀ f ∈ r.concs, u ∈ (msrEvalFact (f.subst σ)).subTerms → ∃ v, u ∈ (msrEval (σ v)).subTerms ∧ ∃ g ∈ r.prems, v ∈ msrVarsList g.args := by
  intro r hr σ hσ u hu f hf hsub
  have hok := msrRules_valid r hr
  change u ∈ Term.argSubTerms ((f.args.map (Term.subst σ)).map msrEval) at hsub
  obtain ⟨b,hb,hsub⟩ := (msrListSub _ _).mp hsub
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  rw [msrEval_subst] at hsub
  rcases msrNF_support a (fun v => msrEval (σ v)) u hu hsub with ht | ⟨v,hva,hv⟩
  · have hn := hok.1 f (Multiset.mem_add.mpr (.inr hf))
    have hc := msrNoFresh_support a u (List.all_eq_true.mp hn a ha) ht
    simp [hu] at hc
  · have h := hok.2.2.2.1 f hf v (List.mem_flatMap.mpr ⟨a,ha,hva⟩)
    rcases h with hv' | hg
    · exact (msrEval_pub σ v hσ hv' u hu hv).elim
    · exact ⟨v,hv,hg⟩

def setupA : Term := .const (.pub "Alice")
def setupB : Term := .const (.pub "Bob")
def setupKa : Term := .const (.fresh "ka")
def setupKb : Term := .const (.fresh "kb")
def setupNa : Term := .const (.fresh "na")
def setupNb : Term := .const (.fresh "nb")
def setupPair (a b : Term) : Term := .app ⟨"pair", 2⟩ [a,b]
def setupPk (k : Term) : Term := .app ⟨"pk", 1⟩ [k]
def setupEnc (a b : Term) : Term := .app ⟨"aenc", 2⟩ [a,b]
def setupPub (s : String) : Term := .const (.pub s)
def setupM1 : Term := setupEnc (setupPair (setupPub "1") (setupPair setupNa setupA)) (setupPk setupKb)
def setupM2 : Term := setupEnc (setupPair (setupPub "2") (setupPair setupNa setupNb)) (setupPk setupKa)
def setupM3 : Term := setupEnc (setupPair (setupPub "3") setupNb) (setupPk setupKb)
def setupFact (s : String) (p : Bool) (ts : List Term) : Fact := ⟨⟨s,p,ts.length⟩,ts⟩
def setupLtk (a k : Term) : Fact := setupFact "Ltk" true [a,k]
def setupKey (a k : Term) : Fact := setupFact "Pk" true [a,setupPk k]
def setupOut (t : Term) : Fact := setupFact "Out" false [t]
def setupIn (t : Term) : Fact := setupFact "In" false [t]
def setupStI : Fact := setupFact "St_I_1" false [setupA,setupB,setupNa]
def setupStR : Fact := setupFact "St_R_1" false [setupB,setupA,setupNa,setupNb]
def setupSecret (t : Term) : Fact := setupFact "Secret" false [setupA,setupB,t]
def setupParams (tag : String) : Term := setupPair (setupPub tag) (setupPair setupNa setupNb)
def setupAct1 : List Fact := [setupFact "OUT_I_1" false [setupM1]]
def setupActR : List Fact := [setupFact "IN_R_1_ni" false [setupNa,setupM1], setupFact "OUT_R_1" false [setupM2], setupFact "Running" false [setupA,setupB,setupParams "init"]]
def setupActI : List Fact := [setupFact "IN_I_2_nr" false [setupNb,setupM2], setupFact "Commit" false [setupA,setupB,setupParams "init"], setupFact "Running" false [setupB,setupA,setupParams "resp"]]
def setupKeys : List Fact := [setupLtk setupA setupKa,setupKey setupA setupKa,setupOut (setupPk setupKa),setupLtk setupB setupKb,setupKey setupB setupKb,setupOut (setupPk setupKb)]
def setupTr : List (List Fact) := [[],[],[],[],[],setupAct1,[],[kFact setupM1],[],setupActR,[],[kFact setupM2],setupActI,[setupSecret setupNa]]
abbrev SetupRun := Run thy.equations thy.sig thy.protocol

theorem setupToI1 : SetupRun (setupKeys ++ [setupOut setupM1, setupStI]) [[],[],[],[],[],setupAct1] [setupNa,setupKb,setupKa] := by
  have r1 : SetupRun [frFact setupKa] [[]] [setupKa] := Run.freshValue "ka" Run.nil (by simp)
  have r2 : SetupRun [setupLtk setupA setupKa,setupKey setupA setupKa,setupOut (setupPk setupKa)] [[],[]] [setupKa] := by
    apply Run.step_exact rule_Register_pk (Subst.ofList [(⟨"A", .pub⟩, setupA),(⟨"ltkA", .fresh⟩, setupKa)]) [] r1
    · exact Theory.mem_allRules_of_mem (by simp [thy])
    · exact Subst.valuation_ofList _ (by simp [setupA,setupKa])
    · decide
    · simp [rule_Register_pk]
    · rfl
    · rfl
  have r3 : SetupRun [setupLtk setupA setupKa,setupKey setupA setupKa,setupOut (setupPk setupKa),frFact setupKb] [[],[],[]] [setupKb,setupKa] := Run.freshValue "kb" r2 (by decide)
  have r4 : SetupRun setupKeys [[],[],[],[]] [setupKb,setupKa] := by
    apply Run.step_exact rule_Register_pk (Subst.ofList [(⟨"A", .pub⟩, setupB),(⟨"ltkA", .fresh⟩, setupKb)]) [setupLtk setupA setupKa,setupKey setupA setupKa,setupOut (setupPk setupKa)] r3
    · exact Theory.mem_allRules_of_mem (by simp [thy])
    · exact Subst.valuation_ofList _ (by simp [setupB,setupKb])
    · decide
    · simp [rule_Register_pk]
    · rfl
    · rfl
  have r5 : SetupRun (setupKeys ++ [frFact setupNa]) [[],[],[],[],[]] [setupNa,setupKb,setupKa] := Run.freshValue "na" r4 (by decide)
  apply Run.step_exact rule_I_1 (Subst.ofList [(⟨"I", .pub⟩, setupA),(⟨"R", .pub⟩, setupB),(⟨"ni", .fresh⟩, setupNa),(⟨"pkR", .msg⟩, setupPk setupKb)]) setupKeys r5
  · exact Theory.mem_allRules_of_mem (by simp [thy])
  · exact Subst.valuation_ofList _ (by simp [setupA,setupB,setupNa,setupPk,setupKb,thy,Term.wellSorted])
  · decide
  · intro p hp hpp
    simp [rule_I_1] at hp
    rcases hp with rfl | rfl
    · contradiction
    · decide
  · rfl
  · rfl

theorem setupResponder : ∀ {tr}, SetupRun ((setupKeys ++ [setupStI]) ++ [kFact setupM1,setupIn setupM1,frFact setupNb]) tr [setupNb,setupNa,setupKb,setupKa] → SetupRun ((setupKeys ++ [setupStI,kFact setupM1,setupStR]) ++ [setupOut setupM2]) (tr ++ [setupActR]) [setupNb,setupNa,setupKb,setupKa] := by
  intro tr h
  apply Run.step_exact rule_R_1 (Subst.ofList [(⟨"R", .pub⟩, setupB),(⟨"ltkR", .msg⟩,setupKb),(⟨"ni", .msg⟩,setupNa),(⟨"I", .msg⟩,setupA),(⟨"pkI", .msg⟩,setupPk setupKa),(⟨"nr", .fresh⟩,setupNb)]) (setupKeys ++ [setupStI,kFact setupM1]) h
  · exact Theory.mem_allRules_of_mem (by simp [thy])
  · exact Subst.valuation_ofList _ (by simp [setupA,setupB,setupNa,setupNb,setupPk,setupKa,setupKb,thy,Term.wellSorted])
  · decide
  · intro p hp hpp
    simp [rule_R_1] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · decide
    · contradiction
    · decide
    · contradiction
  · rfl
  · decide

theorem setupInitiatorDone : ∀ {tr}, SetupRun ((setupKeys ++ [setupStI,kFact setupM1,setupStR]) ++ [kFact setupM2,setupIn setupM2]) tr [setupNb,setupNa,setupKb,setupKa] → SetupRun (setupKeys ++ [kFact setupM1,setupStR,kFact setupM2,setupOut setupM3,setupSecret setupNb,setupSecret setupNa]) (tr ++ [setupActI]) [setupNb,setupNa,setupKb,setupKa] := by
  intro tr h
  apply Run.step_exact rule_I_2 (Subst.ofList [(⟨"I", .msg⟩, setupA),(⟨"R", .msg⟩,setupB),(⟨"ni", .msg⟩,setupNa),(⟨"nr", .msg⟩,setupNb),(⟨"ltkI", .msg⟩,setupKa),(⟨"pkR", .msg⟩,setupPk setupKb)]) (setupKeys ++ [kFact setupM1,setupStR,kFact setupM2]) h
  · exact Theory.mem_allRules_of_mem (by simp [thy])
  · exact Subst.valuation_ofList _ (by simp [setupA,setupB,setupNa,setupNb,setupPk,setupKa,setupKb,thy,Term.wellSorted])
  · decide
  · intro p hp hpp
    simp [rule_I_2] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · contradiction
    · decide
    · contradiction
    · decide
  · rfl
  · rfl

theorem setupNoReveal : ∀ f : Fact, f.symbol.name = "RevLtk" → ∀ i θ, ¬ (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists setupTr) θ := by
  intro f hf i θ h
  rw [Formula.sat_act] at h
  obtain ⟨n,_,acts,hh,g,hg,he⟩ := h
  have hmem : g ∈ setupTr.flatten := List.mem_flatten.2 ⟨acts, List.mem_of_getElem? hh, hg⟩
  have hno : ∀ k ∈ setupTr.flatten, k.symbol.name ≠ "RevLtk" := by decide
  apply hno _ hmem
  rw [← he.1]
  exact hf

theorem setupRelay : ∀ {s tr ns t}, SetupRun (s ++ [setupOut t]) tr ns → t.isGround = true → t.wellSorted thy.sig → t.sort ≼ .msg → SetupRun (s ++ [kFact t,setupIn t]) (tr ++ [[],[kFact t]]) ns := by
  intro s tr ns t h hg hw hs
  let σ := Subst.ofList [(⟨"x.0", .msg⟩,t)]
  have hσ : σ.valuation thy.sig := Subst.valuation_ofList _ (by simpa using ⟨hg,hw,hs⟩)
  have h1 : SetupRun (s ++ [kFact t]) (tr ++ [[]]) ns := by
    apply Run.step_exact MD.out σ s h (Theory.md_mem_allRules (MD.out_mem _)) hσ
    · change (↑(s ++ [setupOut t]) : Multiset Fact) = ↑([setupOut t] : List Fact) + ↑s
      rw [← Multiset.coe_add, Multiset.add_comm]
    · simp [MD.out]
    · rfl
    · rfl
  change SetupRun (s ++ [kFact t,setupIn t]) (tr ++ ([[]] ++ [[kFact t]])) ns
  rw [← List.append_assoc]
  apply Run.step_exact MD.inn σ (s ++ [kFact t]) h1 (Theory.md_mem_allRules (MD.inn_mem _)) hσ
  · rfl
  · intro p hp _
    simp [MD.inn] at hp
    subst p
    change kFact t ∈ s ++ [kFact t]
    simp
  · rfl
  · change (↑(s ++ [kFact t]) : Multiset Fact) + ↑([setupIn t] : List Fact) = ↑(s ++ [kFact t,setupIn t])
    rw [Multiset.coe_add, List.append_assoc]
    rfl

theorem setupClaim : ∀ {tr}, SetupRun (setupKeys ++ [kFact setupM1,setupStR,kFact setupM2,setupOut setupM3,setupSecret setupNb,setupSecret setupNa]) tr [setupNb,setupNa,setupKb,setupKa] → SetupRun (setupKeys ++ [kFact setupM1,setupStR,kFact setupM2,setupOut setupM3,setupSecret setupNb]) (tr ++ [[setupSecret setupNa]]) [setupNb,setupNa,setupKb,setupKa] := by
  intro tr h
  apply Run.step_exact rule_Secrecy_claim (Subst.ofList [(⟨"A", .msg⟩,setupA),(⟨"B", .msg⟩,setupB),(⟨"m", .msg⟩,setupNa)]) (setupKeys ++ [kFact setupM1,setupStR,kFact setupM2,setupOut setupM3,setupSecret setupNb]) h
  · exact Theory.mem_allRules_of_mem (by simp [thy])
  · exact Subst.valuation_ofList _ (by simp [setupA,setupB,setupNa])
  · decide
  · simp [rule_Secrecy_claim]
  · rfl
  · rfl

theorem setupRunReorder : ∀ {s s' : List Fact} {tr ns}, SetupRun s tr ns → (s : Multiset Fact) = ↑s' → SetupRun s' tr ns := by
  intro s s' tr ns h he
  cases h with
  | nil =>
    have hempty : s' = [] := by simpa using he.symm
    subst s'
    exact Run.nil
  | step acts h hs ha hf =>
    apply Run.step acts h _ ha _
    · unfold LStep at hs ⊢
      rw [← he]
      exact hs
    · simpa only [← he] using hf
  | fresh acts x h hs ha hf hn =>
    apply Run.fresh acts x h _ ha _ hn
    · unfold LStep at hs ⊢
      rw [← he]
      exact hs
    · simpa only [← he] using hf

theorem setupFormula : lemma_session_key_setup_possible.holds thy.equations thy.sig (Trace.ofLists setupTr) := by
  intro θ
  refine ⟨⟨setupA, ⟨rfl, rfl⟩, by simp [setupA]⟩, ?_⟩
  refine ⟨⟨setupB, ⟨rfl, rfl⟩, by simp [setupB]⟩, ?_⟩
  refine ⟨⟨setupNa, ⟨rfl, rfl⟩, by simp [setupNa]⟩, ?_⟩
  refine ⟨⟨tp 14, ⟨14, rfl⟩, by simp [tp]⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Formula.sat_act]
    refine ⟨13, ?_, [setupSecret setupNa], rfl, setupSecret setupNa, by simp, ?_⟩
    · change tp 14 = tp ((13 : Nat) + 1)
      simp <;> grind
    · apply Fact.EqE.of_eq
      rfl
  · rintro ⟨r, hr⟩
    exact setupNoReveal _ rfl "r" _ hr
  · rintro ⟨r, hr⟩
    exact setupNoReveal _ rfl "r" _ hr

theorem setupWitnessRun : SetupRun (setupKeys ++ [kFact setupM1,setupStR,kFact setupM2,setupOut setupM3,setupSecret setupNb]) setupTr [setupNb,setupNa,setupKb,setupKa] := by
  have h6 : SetupRun ((setupKeys ++ [setupStI]) ++ [setupOut setupM1]) [[],[],[],[],[],setupAct1] [setupNa,setupKb,setupKa] := setupRunReorder setupToI1 (by decide)
  have h8 := setupRelay h6 rfl (by simp [setupM1,setupEnc,setupPair,setupPub,setupNa,setupA,setupPk,setupKb,thy,Term.wellSorted]) rfl
  have h9 : SetupRun ((setupKeys ++ [setupStI]) ++ [kFact setupM1,setupIn setupM1,frFact setupNb]) [[],[],[],[],[],setupAct1,[],[kFact setupM1],[]] [setupNb,setupNa,setupKb,setupKa] := Run.freshValue "nb" h8 (by decide)
  have h10 := setupResponder h9
  have h12 := setupRelay h10 rfl (by simp [setupM2,setupEnc,setupPair,setupPub,setupNa,setupNb,setupPk,setupKa,thy,Term.wellSorted]) rfl
  exact setupClaim (setupInitiatorDone h12)

def nsC : Term := setupPub "Carol"
def nsKc : Term := .const (.fresh "kc")
def nsP1 : Term := setupPair (setupPub "1") (setupPair setupNa setupA)
def nsP3 : Term := setupPair (setupPub "3") setupNb
def nsM1 : Term := setupEnc nsP1 (setupPk nsKc)
def nsM3 : Term := setupEnc nsP3 (setupPk nsKc)
def nsRev : Fact := setupFact "RevLtk" false [setupB]
def nsStR : Fact := setupFact "St_R_1" false [nsC, setupA, setupNa, setupNb]
def nsActR : List Fact := [setupFact "IN_R_1_ni" false [setupNa,nsM1], setupFact "OUT_R_1" false [setupM2], setupFact "Running" false [setupA,nsC,setupParams "init"]]
def nsCommit : Fact := setupFact "Commit" false [nsC,setupA,setupParams "resp"]
def nsSecret (t : Term) : Fact := setupFact "Secret" false [nsC,setupA,t]
def nsGood (t : Term) : Prop := t.isGround = true ∧ t.wellSorted thy.sig ∧ t.sort ≼ .msg

def nsS0 : List Fact := [setupLtk setupA setupKa,setupKey setupA setupKa,setupOut (setupPk setupKa),setupLtk setupB setupKb,setupKey setupB setupKb]
def nsS1 : List Fact := nsS0 ++ [setupStI,setupLtk nsC nsKc,setupKey nsC nsKc]
def nsS2 : List Fact := nsS1 ++ [kFact setupKb,kFact (setupPk nsKc),kFact setupM1,kFact nsP1,kFact nsM1]
def nsS3 : List Fact := nsS2 ++ [nsStR,kFact setupM2]
def nsS4 : List Fact := nsS0 ++ [setupLtk nsC nsKc,setupKey nsC nsKc,kFact setupKb,kFact (setupPk nsKc),kFact setupM1,kFact nsP1,kFact nsM1,nsStR,kFact setupM2,setupSecret setupNb,setupSecret setupNa]
def nsS5 : List Fact := nsS4 ++ [kFact setupM3,kFact nsP3,kFact setupNb,kFact nsM3]
def nsS6 : List Fact := nsS0 ++ [setupLtk nsC nsKc,setupKey nsC nsKc,kFact setupKb,kFact (setupPk nsKc),kFact setupM1,kFact nsP1,kFact nsM1,kFact setupM2,setupSecret setupNb,setupSecret setupNa,kFact setupM3,kFact nsP3,kFact setupNb,kFact nsM3,setupIn setupNb]
def nsT0 : List (List Fact) := [[],[],[],[],[],setupAct1,[],[],[nsRev]]
def nsT1 : List (List Fact) := nsT0 ++ [[],[],[],[],[],[kFact nsM1],[]]
def nsT2 : List (List Fact) := nsT1 ++ [nsActR,[],[kFact setupM2],setupActI]
def nsT3 : List (List Fact) := nsT2 ++ [[],[],[],[kFact setupNb],[],[kFact nsM3]]
def nsTr : List (List Fact) := nsT3 ++ [[nsCommit],[nsSecret setupNb]]

def nsNames0 : List Term := [nsKc, setupNa,setupKb,setupKa]
def nsNames : List Term := setupNb :: nsNames0

def nsFrame : List Fact := [setupOut (setupPk setupKb)]

theorem nsRead : ∀ {s tr ns t}, SetupRun (s ++ [setupOut t]) tr ns → nsGood t → SetupRun (s ++ [kFact t]) (tr ++ [[]]) ns := by
    intro s tr ns t h ht
    let σ := Subst.ofList [(⟨"x.0", .msg⟩, t)]
    apply Run.step_exact MD.out σ s h (Theory.md_mem_allRules (MD.out_mem _)) (Subst.valuation_ofList _ (by simpa [nsGood] using ht))
    · change (↑(s ++ [setupOut t]) : Multiset Fact) = ↑([setupOut t] : List Fact) + ↑s
      rw [← Multiset.coe_add, Multiset.add_comm]
    · simp [MD.out]
    · rfl
    · change (↑s : Multiset Fact) + ↑([kFact t] : List Fact) = ↑(s ++ [kFact t])
      exact (Multiset.coe_add _ _).symm

theorem nsSend : ∀ {s tr ns t}, SetupRun s tr ns → kFact t ∈ s → nsGood t → SetupRun (s ++ [setupIn t]) (tr ++ [[kFact t]]) ns := by
    intro s tr ns t h hk ht
    let σ := Subst.ofList [(⟨"x.0", .msg⟩, t)]
    apply Run.step_exact MD.inn σ s h (Theory.md_mem_allRules (MD.inn_mem _)) (Subst.valuation_ofList _ (by simpa [nsGood] using ht))
    · rfl
    · intro p hp _
      simp [MD.inn] at hp
      subst p
      exact hk
    · rfl
    · change (↑s : Multiset Fact) + ↑([setupIn t] : List Fact) = ↑(s ++ [setupIn t])
      exact (Multiset.coe_add _ _).symm

theorem nsDecEq : ∀ {m k}, nsGood m → nsGood k → EqE thy.equations thy.sig m (.app ⟨"adec",2⟩ [setupEnc m (setupPk k),k]) := by
    intro m k hm hk
    let e : Equation := ⟨.app ⟨"adec", 2⟩ [.app ⟨"aenc", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩
    let l : List (Var × Term) := [(⟨"x.1",.msg⟩,m),(⟨"x.2",.msg⟩,k)]
    have h := EqE.ax (sig := thy.sig) (E := thy.equations) e (Subst.ofList l) (by simp [thy,e])
      (by simp [e,Equation.wellSorted,thy,Term.wellSorted])
      (Subst.wellSorted_ofList l (by simp [l]; exact ⟨hm.2,hk.2⟩))
    exact h.symm

theorem nsSndEq : ∀ {a b}, nsGood a → nsGood b → EqE thy.equations thy.sig b (.app ⟨"snd",1⟩ [setupPair a b]) := by
    intro a b ha hb
    let e : Equation := ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩
    let l : List (Var × Term) := [(⟨"x.1",.msg⟩,a),(⟨"x.2",.msg⟩,b)]
    have h := EqE.ax (sig := thy.sig) (E := thy.equations) e (Subst.ofList l) (by simp [thy,e])
      (by simp [e,Equation.wellSorted,thy,Term.wellSorted])
      (Subst.wellSorted_ofList l (by simp [l]; exact ⟨ha.2,hb.2⟩))
    exact h.symm

theorem nsRun0 : SetupRun ((nsFrame ++ nsS1) ++ [setupOut setupKb, setupOut (setupPk nsKc), setupOut setupM1]) nsT0 nsNames0 := by
    have h7 : SetupRun ((setupKeys ++ [setupOut setupM1,setupStI]) ++ [frFact nsKc]) ([[],[],[],[],[],setupAct1] ++ [[]]) nsNames0 := Run.freshValue "kc" setupToI1 (by decide)
    have h8 : SetupRun ((setupKeys ++ [setupOut setupM1,setupStI]) ++ [setupLtk nsC nsKc,setupKey nsC nsKc,setupOut (setupPk nsKc)]) ([[],[],[],[],[],setupAct1] ++ [[],[]]) nsNames0 := by
      apply Run.step_exact rule_Register_pk (Subst.ofList [(⟨"A",.pub⟩,nsC),(⟨"ltkA",.fresh⟩,nsKc)]) (setupKeys ++ [setupOut setupM1,setupStI]) h7
      · exact Theory.mem_allRules_of_mem (by simp [thy])
      · exact Subst.valuation_ofList _ (by simp [nsC,nsKc,setupPub])
      · decide
      · simp [rule_Register_pk]
      · rfl
      · rfl
    have h9 : SetupRun (((setupKeys ++ [setupOut setupM1,setupStI]) ++ [setupLtk nsC nsKc,setupKey nsC nsKc,setupOut (setupPk nsKc)]) ++ [setupOut setupKb]) nsT0 nsNames0 := by
      apply Run.step_exact rule_Reveal_ltk (Subst.ofList [(⟨"A",.msg⟩,setupB),(⟨"ltkA",.msg⟩,setupKb)]) _ h8
      · exact Theory.mem_allRules_of_mem (by simp [thy])
      · exact Subst.valuation_ofList _ (by simp [setupB,setupKb])
      · rfl
      · intro p hp _
        simp [rule_Reveal_ltk] at hp
        subst p
        decide
      · rfl
      · rfl
    exact setupRunReorder h9 (by decide)

theorem nsOnlyRev : ∀ g ∈ nsTr.flatten, g.symbol.name = "RevLtk" → g = nsRev := by
    decide

theorem nsRunFinish : SetupRun ((nsFrame ++ nsS5) ++ [setupIn setupNb, setupIn nsM3]) nsT3 nsNames → SetupRun ((nsFrame ++ nsS6) ++ [nsSecret setupNa]) nsTr nsNames := by
    intro h
    have hR : SetupRun ((nsFrame ++ nsS6) ++ [nsSecret setupNb,nsSecret setupNa]) (nsT3 ++ [[nsCommit]]) nsNames := by
      apply Run.step_exact rule_R_2 (Subst.ofList [(⟨"R",.msg⟩,nsC),(⟨"I",.msg⟩,setupA),(⟨"ni",.msg⟩,setupNa),(⟨"nr",.msg⟩,setupNb),(⟨"ltkR",.msg⟩,nsKc)]) (nsFrame ++ nsS6) h
      · exact Theory.mem_allRules_of_mem (by simp [thy])
      · exact Subst.valuation_ofList _ (by simp [nsC,nsKc,setupPub,setupNa,setupA,setupNb])
      · decide
      · intro p hp hpp
        simp [rule_R_2] at hp
        rcases hp with rfl | rfl | rfl
        · contradiction
        · decide
        · contradiction
      · rfl
      · rfl
    apply Run.step_exact rule_Secrecy_claim (Subst.ofList [(⟨"A",.msg⟩,nsC),(⟨"B",.msg⟩,setupA),(⟨"m",.msg⟩,setupNb)]) ((nsFrame ++ nsS6) ++ [nsSecret setupNa]) hR
    · exact Theory.mem_allRules_of_mem (by simp [thy])
    · exact Subst.valuation_ofList _ (by simp [nsC,setupPub,setupA,setupNb])
    · decide
    · simp [rule_Secrecy_claim]
    · rfl
    · simp [rule_Secrecy_claim]

theorem nsRunHonest : SetupRun ((nsFrame ++ nsS2) ++ [setupIn nsM1,frFact setupNb]) nsT1 nsNames → SetupRun ((nsFrame ++ nsS4) ++ [setupOut setupM3]) nsT2 nsNames := by
    intro h
    have hR : SetupRun ((nsFrame ++ nsS2) ++ [nsStR,setupOut setupM2]) (nsT1 ++ [nsActR]) nsNames := by
      apply Run.step_exact rule_R_1 (Subst.ofList [(⟨"R",.pub⟩,nsC),(⟨"ltkR",.msg⟩,nsKc),(⟨"ni",.msg⟩,setupNa),(⟨"I",.msg⟩,setupA),(⟨"pkI",.msg⟩,setupPk setupKa),(⟨"nr",.fresh⟩,setupNb)]) (nsFrame ++ nsS2) h
      · exact Theory.mem_allRules_of_mem (by simp [thy])
      · exact Subst.valuation_ofList _ (by simp [nsC,nsKc,setupPub,setupNa,setupA,setupPk,setupKa,setupNb,thy,Term.wellSorted])
      · decide
      · intro p hp hpp
        simp [rule_R_1] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · decide
        · contradiction
        · decide
        · contradiction
      · rfl
      · decide
    have hg : nsGood setupM2 := by simp [nsGood,setupM2,setupEnc,setupPair,setupPk,thy,Term.wellSorted,setupPub,setupNa,setupNb,setupKa]
    have hRead : SetupRun (nsFrame ++ nsS3) (nsT1 ++ [nsActR,[]]) nsNames :=
      setupRunReorder (nsRead (s := (nsFrame ++ nsS2) ++ [nsStR]) (t := setupM2) hR hg) (by decide)
    have hRelay : SetupRun ((nsFrame ++ nsS3) ++ [setupIn setupM2]) (nsT1 ++ [nsActR,[],[kFact setupM2]]) nsNames :=
      nsSend hRead (by decide) hg
    apply Run.step_exact rule_I_2 (Subst.ofList [(⟨"I",.msg⟩,setupA),(⟨"R",.msg⟩,setupB),(⟨"ni",.msg⟩,setupNa),(⟨"nr",.msg⟩,setupNb),(⟨"ltkI",.msg⟩,setupKa),(⟨"pkR",.msg⟩,setupPk setupKb)]) _ hRelay
    · exact Theory.mem_allRules_of_mem (by simp [thy])
    · exact Subst.valuation_ofList _ (by simp [setupA,setupB,setupNa,setupNb,setupPk,setupKa,setupKb,thy,Term.wellSorted])
    · exact (show (↑((nsFrame ++ nsS3) ++ [setupIn setupM2]) : Multiset Fact) = ↑([setupStI,setupIn setupM2] : List Fact) + ↑(nsFrame ++ nsS0 ++ [setupLtk nsC nsKc,setupKey nsC nsKc,kFact setupKb,kFact (setupPk nsKc),kFact setupM1,kFact nsP1,kFact nsM1,nsStR,kFact setupM2]) from by decide)
    · intro p hp hpp
      simp [rule_I_2] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · contradiction
      · decide
      · contradiction
      · decide
    · rfl
    · decide

theorem nsFn1 : ∀ {s tr ns a t} {f : FunctionSymbol}, SetupRun s tr ns → kFact a ∈ s → nsGood a → nsGood t → f.arity = 1 → f ∈ thy.sig.symbols → EqE thy.equations thy.sig t (.app f [a]) → SetupRun (s ++ [kFact t]) (tr ++ [[]]) ns := by
    intro s tr ns a t f h ha hga hgt hf hm he
    let σ := Subst.ofList [(⟨"x.0", .msg⟩, a)]
    let ρ : Rule := ⟨"MD_" ++ f.name, {kFact a}, 0, {kFact t}⟩
    have hc : (MD.fn f).subst σ = ⟨"MD_" ++ f.name, {kFact a}, 0, {kFact (.app f [a])}⟩ := by
      simp only [MD.fn, hf]
      rfl
    refine Run.step_modE (MD.fn f) σ ρ s h (Theory.md_mem_allRules (MD.fn_mem hm)) ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
    · exact Subst.valuation_ofList _ (by simpa [nsGood] using hga)
    · rw [hc]
      exact ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.of_forall2 (A := [kFact t]) (B := [kFact (.app f [a])]) (.cons ⟨rfl,.cons he .nil⟩ .nil)⟩
    · rfl
    · intro p hp _
      simp [ρ] at hp
      subst p
      exact ha
    · change (↑s : Multiset Fact) + ↑([kFact t] : List Fact) = ↑(s ++ [kFact t])
      exact (Multiset.coe_add _ _).symm
    · simp [ρ,kFact]
    · intro p hp u hu
      simp [ρ] at hp
      rcases hp with rfl | rfl <;> simp [kFact] at hu <;> subst u <;> first | exact hga.1 | exact hgt.1

theorem nsFn2 : ∀ {s tr ns a b t} {f : FunctionSymbol}, SetupRun s tr ns → kFact a ∈ s → kFact b ∈ s → nsGood a → nsGood b → nsGood t → f.arity = 2 → f ∈ thy.sig.symbols → EqE thy.equations thy.sig t (.app f [a,b]) → SetupRun (s ++ [kFact t]) (tr ++ [[]]) ns := by
    intro s tr ns a b t f h ha hb hga hgb hgt hf hm he
    let σ := Subst.ofList [(⟨"x.0", .msg⟩, a),(⟨"x.1", .msg⟩, b)]
    let ρ : Rule := ⟨"MD_" ++ f.name, ([kFact a,kFact b] : List Fact), 0, {kFact t}⟩
    have hc : (MD.fn f).subst σ = ⟨"MD_" ++ f.name, ([kFact a,kFact b] : List Fact), 0, {kFact (.app f [a,b])}⟩ := by
      simp only [MD.fn, hf]
      rfl
    refine Run.step_modE (MD.fn f) σ ρ s h (Theory.md_mem_allRules (MD.fn_mem hm)) ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_
    · apply Subst.valuation_ofList
      simpa only [nsGood, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] using And.intro hga hgb
    · rw [hc]
      exact ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.of_forall2 (A := [kFact t]) (B := [kFact (.app f [a,b])]) (.cons ⟨rfl,.cons he .nil⟩ .nil)⟩
    · rfl
    · intro p hp _
      simp [ρ] at hp
      rcases hp with rfl | rfl <;> assumption
    · change (↑s : Multiset Fact) + ↑([kFact t] : List Fact) = ↑(s ++ [kFact t])
      exact (Multiset.coe_add _ _).symm
    · simp [ρ,kFact]
    · intro p hp u hu
      simp [ρ] at hp
      rcases hp with (rfl | rfl) | rfl <;> simp [kFact] at hu <;> subst u <;> first | exact hga.1 | exact hgb.1 | exact hgt.1

theorem nsNoReveal : ∀ (x i : String) (θ : Valuation thy.sig), msrEval (θ.1 ⟨x,.msg⟩) ≠ msrEval setupB → ¬ (Formula.act (setupFact "RevLtk" false [.var ⟨x,.msg⟩]) i).sat thy.equations thy.sig (Trace.ofLists nsTr) θ := by
    intro x i θ hn h
    rw [Formula.sat_act] at h
    obtain ⟨n,_,acts,hh,g,hg,he⟩ := h
    have hmem : g ∈ nsTr.flatten := List.mem_flatten.2 ⟨acts, List.mem_of_getElem? hh, hg⟩
    have hg' := nsOnlyRev g hmem (by rw [← he.1]; rfl)
    subst g
    have e : EqE thy.equations thy.sig (θ.1 ⟨x,.msg⟩) setupB := by
      simpa [Fact.EqE, setupFact, nsRev] using he
    exact hn (Model.eval_sound msrModel_sat _ e)

theorem nsMessagesGood : nsGood setupKb ∧ nsGood (setupPk nsKc) ∧ nsGood setupM1 ∧ nsGood nsP1 ∧ nsGood nsM1 ∧ nsGood setupM3 ∧ nsGood nsP3 ∧ nsGood setupNb ∧ nsGood nsM3 := by
    simp [nsGood,setupKb,setupKa,nsKc,setupPk,setupM1,nsP1,nsM1,setupM3,nsP3,nsM3,setupEnc,setupPair,setupPub,setupNa,setupNb,setupA,thy,Term.wellSorted]

theorem nsFormulaFalse : ¬ lemma_nonce_secrecy.holds thy.equations thy.sig (Trace.ofLists nsTr) := by
    intro h
    have hh := h (Valuation.ofList [] (by simp))
    unfold lemma_nonce_secrecy at hh
    apply hh
    refine ⟨⟨nsC, ⟨rfl,rfl⟩, by simp [nsC,setupPub]⟩, ?_⟩
    refine ⟨⟨setupA, ⟨rfl,rfl⟩, by simp [setupA]⟩, ?_⟩
    refine ⟨⟨setupNb, ⟨rfl,rfl⟩, by simp [setupNb]⟩, ?_⟩
    refine ⟨⟨tp 28, ⟨28,rfl⟩, by simp [tp]⟩, ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩⟩
    · rw [Formula.sat_act]
      refine ⟨27, ?_, [nsSecret setupNb], rfl, nsSecret setupNb, by simp, Fact.EqE.of_eq rfl⟩
      change tp 28 = tp ((27 : Nat) + 1)
      simp <;> grind
    · refine ⟨⟨tp 24, ⟨24,rfl⟩, by simp [tp]⟩, ?_⟩
      rw [Formula.sat_act]
      refine ⟨23, ?_, [kFact setupNb], rfl, kFact setupNb, by simp, Fact.EqE.of_eq rfl⟩
      change tp 24 = tp ((23 : Nat) + 1)
      simp <;> grind
    · rintro ⟨r, hr⟩
      apply nsNoReveal "A" "r" _ _ hr
      change msrEval nsC ≠ msrEval setupB
      decide
    · rintro ⟨r, hr⟩
      apply nsNoReveal "B" "r" _ _ hr
      change msrEval setupA ≠ msrEval setupB
      decide

theorem nsRunToResponder : SetupRun ((nsFrame ++ nsS2) ++ [setupIn nsM1,frFact setupNb]) nsT1 nsNames := by
    obtain ⟨gk,gpk,gm,gp,gm',_⟩ := nsMessagesGood
    let base := nsFrame ++ nsS1
    have h0 : SetupRun (((base ++ [setupOut (setupPk nsKc), setupOut setupM1]) ++ [setupOut setupKb])) nsT0 nsNames0 := setupRunReorder nsRun0 (by decide)
    have h1 : SetupRun ((base ++ [kFact setupKb,setupOut setupM1]) ++ [setupOut (setupPk nsKc)]) (nsT0 ++ [[]]) nsNames0 := setupRunReorder (nsRead h0 gk) (by decide)
    have h2 : SetupRun ((base ++ [kFact setupKb,kFact (setupPk nsKc)]) ++ [setupOut setupM1]) (nsT0 ++ [[],[]]) nsNames0 := setupRunReorder (nsRead h1 gpk) (by decide)
    have h3 := nsRead h2 gm
    have h4 := nsFn2 (f := ⟨"adec",2⟩) h3 (by decide) (by decide) gm gk gp rfl (by simp [thy]) (nsDecEq gp gk)
    have h5 : SetupRun (nsFrame ++ nsS2) (nsT0 ++ [[],[],[],[],[]]) nsNames0 :=
      nsFn2 (f := ⟨"aenc",2⟩) h4 (by decide) (by decide) gp gpk gm' rfl (by simp [thy]) (.refl nsM1)
    exact Run.freshValue "nb" (nsSend h5 (by decide) gm') (by decide)

theorem nsRunToFinish : SetupRun ((nsFrame ++ nsS4) ++ [setupOut setupM3]) nsT2 nsNames → SetupRun ((nsFrame ++ nsS5) ++ [setupIn setupNb,setupIn nsM3]) nsT3 nsNames := by
    intro h
    obtain ⟨gk,gpk,_,_,_,gm,gp,gn,gm'⟩ := nsMessagesGood
    have g3 : nsGood (setupPub "3") := by simp [nsGood,setupPub]
    have h1 := nsRead h gm
    have h2 := nsFn2 (f := ⟨"adec",2⟩) h1 (by decide) (by decide) gm gk gp rfl (by simp [thy]) (nsDecEq gp gk)
    have h3 := nsFn1 (f := ⟨"snd",1⟩) h2 (by decide) gp gn rfl (by simp [thy]) (nsSndEq g3 gn)
    have h4 := nsSend h3 (by decide) gn
    have h5 := nsFn2 (f := ⟨"aenc",2⟩) h4 (by decide) (by decide) gp gpk gm' rfl (by simp [thy]) (.refl nsM3)
    exact setupRunReorder (nsSend h5 (by decide) gm') (by decide)

theorem nsRunningMismatch : ∀ g ∈ nsTr.flatten, g.symbol.name = "Running" → g.args.map msrEval ≠ [nsC, setupA, setupParams "resp"].map msrEval := by
  decide

theorem MSR_verified : thy.MSR := by
  change MSR1 thy.protocol ∧ MSR2 thy.protocol ∧ MSR3 thy.equations thy.sig thy.protocol
  refine ⟨msrCheck1, msrCheck2, ?_⟩
  intro ρ hρ ρ' he u hu
  obtain ⟨r, hr, σ, hσ, rfl⟩ := hρ
  let normal := r.concs.map (fun f => msrEvalFact (f.subst σ))
  have he' : ρ'.concs.EqE thy.equations thy.sig normal := he.2.2.2.symm.trans (msrConcs_eval r hr σ hσ)
  obtain ⟨f', hf', hsub, huf⟩ := hu normal he'
  obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp hf'
  obtain ⟨v,hv,g,hg,hvg⟩ := msrEvalFact_conc r hr σ hσ u huf f hf hsub
  have hgp : g.subst σ ∈ (r.subst σ).prems := Multiset.mem_map_of_mem _ hg
  obtain ⟨p,hp,hpe⟩ := he.2.1.mem hgp
  have hsup := msrEvalFact_prem (msrRules_valid r hr).2.2.1 σ u v hv g hg hvg
  exact ⟨p, hp, msrFact_transport hpe huf hsup, huf⟩

theorem nonce_secrecy_falsified : ¬ thy.AllTraces lemma_nonce_secrecy := by
    intro h
    have run := nsRunFinish (nsRunToFinish (nsRunHonest nsRunToResponder))
    have ha : thy.Admissible (Trace.ofLists nsTr) := by
      intro φ hφ
      simp [thy] at hφ
    exact nsFormulaFalse (h _ _ (Theory.traces_of_run run) ha)

theorem injective_agree_falsified : ¬ thy.AllTraces lemma_injective_agree := by
  intro h
  have run := nsRunFinish (nsRunToFinish (nsRunHonest nsRunToResponder))
  have ha : thy.Admissible (Trace.ofLists nsTr) := by
    intro φ hφ
    simp [thy] at hφ
  have hh := h _ _ (Theory.traces_of_run run) ha
  unfold Formula.holds lemma_injective_agree at hh
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  let a : Dom thy.sig .msg := ⟨nsC, ⟨rfl,rfl⟩, by simp [nsC, setupPub]⟩
  let b : Dom thy.sig .msg := ⟨setupA, ⟨rfl,rfl⟩, by simp [setupA]⟩
  let p : Dom thy.sig .msg := ⟨setupParams "resp", ⟨rfl,rfl⟩, by simp [setupParams, setupPair, setupPub, setupNa, setupNb, thy, Term.wellSorted]⟩
  let i : Dom thy.sig .temp := ⟨tp ((26 : Nat) + 1), ⟨_,rfl⟩, by simp [tp]⟩
  have hw := hh θ a b p i
  have hc : (Formula.act (setupFact "Commit" false [.var ⟨"actor", .msg⟩, .var ⟨"peer", .msg⟩, .var ⟨"params", .msg⟩]) "i").sat thy.equations thy.sig (Trace.ofLists nsTr) ((((θ.upd ⟨"actor", .msg⟩ a).upd ⟨"peer", .msg⟩ b).upd ⟨"params", .msg⟩ p).upd ⟨"i", .temp⟩ i) := by
    rw [Formula.sat_act]
    exact ⟨26, rfl, [nsCommit], rfl, nsCommit, by simp, Fact.EqE.refl _ _ _⟩
  have hd := hw hc
  rcases hd with (⟨j, hj⟩ | ⟨r, hr⟩) | ⟨r, hr⟩
  · obtain ⟨⟨hRunning, _⟩, _⟩ := hj
    rw [Formula.sat_act] at hRunning
    obtain ⟨n, _, acts, hn, g, hg, he⟩ := hRunning
    have hm : g ∈ nsTr.flatten := List.mem_flatten.2 ⟨acts, List.mem_of_getElem? hn, hg⟩
    have hname : g.symbol.name = "Running" := by rw [← he.1]; rfl
    exact nsRunningMismatch g hm hname (msrEqEvalArgs he.2).symm
  · apply nsNoReveal "actor" "r" _ _ hr
    change msrEval nsC ≠ msrEval setupB
    decide
  · apply nsNoReveal "peer" "r" _ _ hr
    change msrEval setupA ≠ msrEval setupB
    decide

theorem session_key_setup_possible_verified : thy.ExistsTrace lemma_session_key_setup_possible := by
  refine ⟨_, Trace.ofLists setupTr, Theory.traces_of_run setupWitnessRun, ?_, setupFormula⟩
  intro φ hφ
  simp [thy] at hφ

end LM_NSPK3

#print axioms LM_NSPK3.MSR_verified
#print axioms LM_NSPK3.nonce_secrecy_falsified
#print axioms LM_NSPK3.injective_agree_falsified
#print axioms LM_NSPK3.session_key_setup_possible_verified
