import TamarinLib
open TamarinLib

namespace LM_Taproot

/-- Tamarin rule:
  rule Create_output:
      let
          P = sm(~x, G)
          root = h(<'TapLeaf', $script>)
          Q = padd(P, sm(h(<'TapTweak', P, root>), G))
      in
      [ Fr(~x) ]
    --[ Output(~x, Q, P, root) ]->
      [ !Wallet(~x, P, root, Q), Out(Q) ]
-/

def rule_Create_output : Rule where
  name := "Create_output"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"x", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Output", false, 4⟩, [.var ⟨"x", .fresh⟩, .app ⟨"padd", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"x", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"sm", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TapTweak"), .app ⟨"pair", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"x", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TapLeaf"), .var ⟨"script", .pub⟩]]]]], .app ⟨"G", 0⟩ []]], .app ⟨"sm", 2⟩ [.var ⟨"x", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TapLeaf"), .var ⟨"script", .pub⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"Wallet", true, 4⟩, [.var ⟨"x", .fresh⟩, .app ⟨"sm", 2⟩ [.var ⟨"x", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TapLeaf"), .var ⟨"script", .pub⟩]], .app ⟨"padd", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"x", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"sm", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TapTweak"), .app ⟨"pair", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"x", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TapLeaf"), .var ⟨"script", .pub⟩]]]]], .app ⟨"G", 0⟩ []]]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"padd", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"x", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"sm", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TapTweak"), .app ⟨"pair", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"x", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TapLeaf"), .var ⟨"script", .pub⟩]]]]], .app ⟨"G", 0⟩ []]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Compromise:
      [ !Wallet(x, P, root, Q) ]
    --[ Compromise(x) ]->
      [ Out(x) ]
-/

def rule_Compromise : Rule where
  name := "Compromise"
  prems := ([⟨⟨"Wallet", true, 4⟩, [.var ⟨"x", .msg⟩, .var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩, .var ⟨"Q", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Compromise", false, 1⟩, [.var ⟨"x", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"x", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Key_path_sign:
      let
          d = sadd(x, h(<'TapTweak', P, root>))
          R = sm(~k, G)
          e = h(<'BIP0340/challenge', R, Q, $m>)
          s = sadd(~k, smul(e, d))
      in
      [ !Wallet(x, P, root, Q), Fr(~k) ]
    --[ KeySign(x, Q, $m) ]->
      [ Out(<Q, $m, R, s>) ]
-/

def rule_Key_path_sign : Rule where
  name := "Key_path_sign"
  prems := ([⟨⟨"Wallet", true, 4⟩, [.var ⟨"x", .msg⟩, .var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩, .var ⟨"Q", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"k", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"KeySign", false, 3⟩, [.var ⟨"x", .msg⟩, .var ⟨"Q", .msg⟩, .var ⟨"m", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"Q", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"m", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"k", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"sadd", 2⟩ [.var ⟨"k", .fresh⟩, .app ⟨"smul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "BIP0340/challenge"), .app ⟨"pair", 2⟩ [.app ⟨"sm", 2⟩ [.var ⟨"k", .fresh⟩, .app ⟨"G", 0⟩ []], .app ⟨"pair", 2⟩ [.var ⟨"Q", .msg⟩, .var ⟨"m", .pub⟩]]]], .app ⟨"sadd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TapTweak"), .app ⟨"pair", 2⟩ [.var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩]]]]]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Script_path_reveal:
      [ !Wallet(x, P, root, Q) ]
    --[ ScriptReveal(x, Q) ]->
      [ Out(<Q, P, root>) ]
-/

def rule_Script_path_reveal : Rule where
  name := "Script_path_reveal"
  prems := ([⟨⟨"Wallet", true, 4⟩, [.var ⟨"x", .msg⟩, .var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩, .var ⟨"Q", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"ScriptReveal", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"Q", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"Q", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Key_path_verify:
      [ In(<Q, m, R, s>) ]
    --[ Eq(sm(s, G), padd(R, sm(h(<'BIP0340/challenge', R, Q, m>), Q)))
      , KeyPathAccept(Q, m) ]->
      [ ]
-/

def rule_Key_path_verify : Rule where
  name := "Key_path_verify"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"Q", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"m", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"R", .msg⟩, .var ⟨"s", .msg⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"Eq", false, 2⟩, [.app ⟨"sm", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"G", 0⟩ []], .app ⟨"padd", 2⟩ [.var ⟨"R", .msg⟩, .app ⟨"sm", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "BIP0340/challenge"), .app ⟨"pair", 2⟩ [.var ⟨"R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Q", .msg⟩, .var ⟨"m", .msg⟩]]]], .var ⟨"Q", .msg⟩]]]⟩,
     ⟨⟨"KeyPathAccept", false, 2⟩, [.var ⟨"Q", .msg⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule Script_path_verify:
      [ In(<Q, P, root>) ]
    --[ Eq(Q, padd(P, sm(h(<'TapTweak', P, root>), G)))
      , ScriptPathAccept(Q, root) ]->
      [ ]
-/

def rule_Script_path_verify : Rule where
  name := "Script_path_verify"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"Q", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩]]]⟩] : List Fact)
  acts := ([⟨⟨"Eq", false, 2⟩, [.var ⟨"Q", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"P", .msg⟩, .app ⟨"sm", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TapTweak"), .app ⟨"pair", 2⟩ [.var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩]]], .app ⟨"G", 0⟩ []]]]⟩,
     ⟨⟨"ScriptPathAccept", false, 2⟩, [.var ⟨"Q", .msg⟩, .var ⟨"root", .msg⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- restriction equality: "All x y #i. Eq(x, y)@#i ==> x = y" -/
def restriction_equality : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"y", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Eq", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i")
          (.eq (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩)))))

/-- lemma key_path_executable: exists-trace
  "Ex x Q P root m #i #j. Output(x, Q, P, root)@#i & KeyPathAccept(Q, m)@#j
     & not (Ex y #k. Compromise(y)@#k)" -/
def lemma_key_path_executable : Formula :=
  .ex ⟨"x", .msg⟩ (
    .ex ⟨"Q", .msg⟩ (
      .ex ⟨"P", .msg⟩ (
        .ex ⟨"root", .msg⟩ (
          .ex ⟨"m", .msg⟩ (
            .ex ⟨"i", .temp⟩ (
              .ex ⟨"j", .temp⟩ (
                .and
                  (.and
                    (.act ⟨⟨"Output", false, 4⟩, [.var ⟨"x", .msg⟩, .var ⟨"Q", .msg⟩, .var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩]⟩ "i")
                    (.act ⟨⟨"KeyPathAccept", false, 2⟩, [.var ⟨"Q", .msg⟩, .var ⟨"m", .msg⟩]⟩ "j"))
                  (.not (.ex ⟨"y", .msg⟩ (
                      .ex ⟨"k", .temp⟩ (
                        .act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"y", .msg⟩]⟩ "k")))))))))))

/-- lemma script_path_executable: exists-trace
  "Ex x Q P root #i #j. Output(x, Q, P, root)@#i & ScriptPathAccept(Q, root)@#j
     & not (Ex y #k. Compromise(y)@#k)" -/
def lemma_script_path_executable : Formula :=
  .ex ⟨"x", .msg⟩ (
    .ex ⟨"Q", .msg⟩ (
      .ex ⟨"P", .msg⟩ (
        .ex ⟨"root", .msg⟩ (
          .ex ⟨"i", .temp⟩ (
            .ex ⟨"j", .temp⟩ (
              .and
                (.and
                  (.act ⟨⟨"Output", false, 4⟩, [.var ⟨"x", .msg⟩, .var ⟨"Q", .msg⟩, .var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩]⟩ "i")
                  (.act ⟨⟨"ScriptPathAccept", false, 2⟩, [.var ⟨"Q", .msg⟩, .var ⟨"root", .msg⟩]⟩ "j"))
                (.not (.ex ⟨"y", .msg⟩ (
                    .ex ⟨"k", .temp⟩ (
                      .act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"y", .msg⟩]⟩ "k"))))))))))

/-- lemma key_path_unforgeable: all-traces
  "All x Q P root m #i #j. Output(x, Q, P, root)@#i & KeyPathAccept(Q, m)@#j
     ==> (Ex #k. KeySign(x, Q, m)@#k) | (Ex #k. Compromise(x)@#k)" -/
def lemma_key_path_unforgeable : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"Q", .msg⟩ (
      .all ⟨"P", .msg⟩ (
        .all ⟨"root", .msg⟩ (
          .all ⟨"m", .msg⟩ (
            .all ⟨"i", .temp⟩ (
              .all ⟨"j", .temp⟩ (
                .imp
                  (.and
                    (.act ⟨⟨"Output", false, 4⟩, [.var ⟨"x", .msg⟩, .var ⟨"Q", .msg⟩, .var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩]⟩ "i")
                    (.act ⟨⟨"KeyPathAccept", false, 2⟩, [.var ⟨"Q", .msg⟩, .var ⟨"m", .msg⟩]⟩ "j"))
                  (.or
                    (.ex ⟨"k", .temp⟩ (
                      .act ⟨⟨"KeySign", false, 3⟩, [.var ⟨"x", .msg⟩, .var ⟨"Q", .msg⟩, .var ⟨"m", .msg⟩]⟩ "k"))
                    (.ex ⟨"k", .temp⟩ (
                      .act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"x", .msg⟩]⟩ "k"))))))))))

/-- lemma script_path_binding: all-traces
  "All x Q P root root2 #i #j. Output(x, Q, P, root)@#i & ScriptPathAccept(Q, root2)@#j
     ==> root2 = root" -/
def lemma_script_path_binding : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"Q", .msg⟩ (
      .all ⟨"P", .msg⟩ (
        .all ⟨"root", .msg⟩ (
          .all ⟨"root2", .msg⟩ (
            .all ⟨"i", .temp⟩ (
              .all ⟨"j", .temp⟩ (
                .imp
                  (.and
                    (.act ⟨⟨"Output", false, 4⟩, [.var ⟨"x", .msg⟩, .var ⟨"Q", .msg⟩, .var ⟨"P", .msg⟩, .var ⟨"root", .msg⟩]⟩ "i")
                    (.act ⟨⟨"ScriptPathAccept", false, 2⟩, [.var ⟨"Q", .msg⟩, .var ⟨"root2", .msg⟩]⟩ "j"))
                  (.eq (.var ⟨"root2", .msg⟩) (.var ⟨"root", .msg⟩)))))))))

/-- theory Taproot -/
def thy : Theory where
  name := "Taproot"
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
  rules := {rule_Create_output, rule_Compromise, rule_Key_path_sign, rule_Script_path_reveal, rule_Key_path_verify, rule_Script_path_verify}
  restrictions := {restriction_equality}
  lemmata := {.existsTrace "key_path_executable" lemma_key_path_executable, .existsTrace "script_path_executable" lemma_script_path_executable, .forallTrace "key_path_unforgeable" lemma_key_path_unforgeable, .forallTrace "script_path_binding" lemma_script_path_binding}

/-! ## Lemma library -/

def msrRename (g : String → String) : Term → Term
  | .const (.fresh n) => .const (.fresh (g n))
  | .const c => .const c
  | .var v => .var v
  | .app f ts => .app f (ts.map (msrRename g))
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  simp_wf
  omega

def msrErase (n d : String) : Term → Term := msrRename (fun k => if k = n then d else k)

def msrOK (P : Var → Prop) : Term → Prop
  | .var v => P v
  | .const (.fresh _) => False
  | .const _ => True
  | .app _ ts => ∀ t ∈ ts, msrOK P t
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  simp_wf
  omega

def msrBound (r : Rule) (v : Var) : Prop :=
  v.sort = .pub ∨ ∃ f ∈ r.prems, Term.var v ∈ f.args

def msrFactBound (r : Rule) (f : Fact) : Prop :=
  ∀ t ∈ f.args, t.wellSorted thy.sig ∧ msrOK (msrBound r) t

theorem msrRename_ok : ∀ (g : String → String) (P : Var → Prop) (t : Term), msrOK P t → msrRename g t = t := by
  intro g P t
  refine Term.recOn (motive_1 := fun t => msrOK P t → msrRename g t = t) (motive_2 := fun ts => (∀ a ∈ ts, msrOK P a) → ts.map (msrRename g) = ts) t ?_ ?_ ?_ ?_ ?_
  · intro c; cases c <;> simp [msrOK, msrRename]
  · intro v; simp [msrRename]
  · intro f ts ih h; simp only [msrRename.eq_4, Term.app.injEq, true_and]; exact ih (by simpa [msrOK] using h)
  · simp
  · intro a ts ha hts h; simp [ha (h _ (by simp)), hts (fun b hb => h b (by simp [hb]))]

theorem msrRename_sort : ∀ (g : String → String) (t : Term), (msrRename g t).sort = t.sort := by
  intro g t
  cases t with
  | const c => cases c <;> simp [msrRename]
  | var v => simp [msrRename]
  | app f ts => simp [msrRename]

theorem msrOK_noFresh : ∀ (P : Var → Prop) (t : Term) {u : Term}, msrOK P t → u ∈ t.subTerms → !u.isFreshName := by
  intro P t u
  refine Term.recOn (motive_1 := fun t => msrOK P t → u ∈ t.subTerms → (!u.isFreshName) = true) (motive_2 := fun ts => (∀ a ∈ ts, msrOK P a) → u ∈ Term.argSubTerms ts → (!u.isFreshName) = true) t ?_ ?_ ?_ ?_ ?_
  · intro c hc hu
    have he : u = .const c := by simpa [Term.subTerms] using hu
    subst u; cases c <;> simp_all [msrOK, Term.isFreshName]
  · intro v _ hu
    have he : u = .var v := by simpa [Term.subTerms] using hu
    subst u; rfl
  · intro f ts ih ht hu
    simp only [Term.subTerms, Set.mem_union, Set.mem_singleton_iff] at hu
    rcases hu with h | h
    · subst u; rfl
    · exact ih (by simpa [msrOK] using ht) h
  · simp [Term.argSubTerms]
  · intro a ts ha hts h hu
    simp only [Term.argSubTerms, Set.mem_union] at hu
    exact hu.elim (ha (h _ (by simp))) (hts (fun b hb => h b (by simp [hb])))

theorem msrArgSub_mem : ∀ (u : Term) (ts : List Term), u ∈ Term.argSubTerms ts ↔ ∃ t ∈ ts, u ∈ t.subTerms := by
  intro u ts
  induction ts with
  | nil => simp [Term.argSubTerms]
  | cons a ts ih =>
    simp only [Term.argSubTerms, Set.mem_union, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨b, hb, h⟩)
      · exact ⟨a, .inl rfl, ha⟩
      · exact ⟨b, .inr hb, h⟩
    · rintro ⟨b, rfl | hb, h⟩
      · exact .inl h
      · exact .inr ⟨b, hb, h⟩

theorem msrRename_ws : ∀ (g : String → String) (sig : TermSignature) (t : Term), t.wellSorted sig → (msrRename g t).wellSorted sig := by
  intro g sig t
  refine Term.recOn (motive_1 := fun t => t.wellSorted sig → (msrRename g t).wellSorted sig) (motive_2 := fun ts => ∀ a ∈ ts, a.wellSorted sig → (msrRename g a).wellSorted sig) t ?_ ?_ ?_ ?_ ?_
  · intro c; cases c <;> simp [msrRename]
  · simp [msrRename]
  · intro f ts ih h
    simp only [Term.wellSorted_app] at h
    simp only [msrRename.eq_4, Term.wellSorted_app, List.length_map]
    refine ⟨h.1, h.2.1, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨by rw [msrRename_sort]; exact (h.2.2 b hb).1, ih b hb (h.2.2 b hb).2⟩
  · simp
  · intro a ts ha hts b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hts b hb

theorem msrRename_subst : ∀ (g : String → String) (σ : Subst) (t : Term), msrRename g (t.subst σ) = (msrRename g t).subst (fun v => msrRename g (σ v)) := by
  intro g σ t
  refine Term.recOn (motive_1 := fun t => msrRename g (t.subst σ) = (msrRename g t).subst (fun v => msrRename g (σ v))) (motive_2 := fun ts => (ts.map (Term.subst σ)).map (msrRename g) = (ts.map (msrRename g)).map (Term.subst (fun v => msrRename g (σ v)))) t ?_ ?_ ?_ ?_ ?_
  · intro c; cases c <;> simp [msrRename]
  · intro v; simp [msrRename]
  · intro f ts ih; simp only [Term.subst_app', msrRename.eq_4, Term.subst_app, ih]
  · rfl
  · intro a l ha hl; simp only [List.map_cons, ha, hl]

theorem msrErase_clean : ∀ (n d : String) (t : Term), d ≠ n → Term.const (.fresh n) ∉ (msrErase n d t).subTerms := by
  intro n d t hd
  unfold msrErase
  let g : String → String := fun k => if k = n then d else k
  change Term.const (.fresh n) ∉ (msrRename g t).subTerms
  refine Term.recOn (motive_1 := fun t => Term.const (.fresh n) ∉ (msrRename g t).subTerms) (motive_2 := fun ts => ∀ a ∈ ts, Term.const (.fresh n) ∉ (msrRename g a).subTerms) t ?_ ?_ ?_ ?_ ?_
  · intro c; cases c with
    | fresh a => by_cases h : a = n <;> simp_all [g, msrRename, Term.subTerms, eq_comm]
    | pub a => simp [msrRename, Term.subTerms]
    | time q => simp [msrRename, Term.subTerms]
  · simp [msrRename, Term.subTerms]
  · intro f ts ih h
    rw [msrRename.eq_4] at h
    simp only [Term.subTerms, Set.mem_union, Set.mem_singleton_iff] at h
    rcases h with he | hm
    · cases he
    · obtain ⟨a, ha, hn⟩ := (msrArgSub_mem _ _).mp hm
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact ih b hb hn
  · simp
  · intro a ts ha hts b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hts b hb

theorem msrSubst_ws : ∀ {sig : TermSignature} {σ : Subst}, σ.wellSorted sig → ∀ (t : Term), t.wellSorted sig → (t.subst σ).wellSorted sig := by
  intro sig σ hs t
  have hsort : ∀ a : Term, a.sort ≼ .msg → (a.subst σ).sort ≼ .msg := by
    intro a ha
    cases a with
    | var v =>
      have h := (hs v).2
      simp only [Term.sort_var] at ha
      simp only [Term.subst_var']
      cases hv : v.sort <;> cases hσ : (σ v).sort <;> simp_all [TSort.subsort]
    | const c => simpa using ha
    | app f ts => simp
  refine Term.recOn (motive_1 := fun t => t.wellSorted sig → (t.subst σ).wellSorted sig) (motive_2 := fun ts => ∀ a ∈ ts, a.wellSorted sig → (a.subst σ).wellSorted sig) t ?_ ?_ ?_ ?_ ?_
  · simp
  · intro v _; exact (hs v).1
  · intro f ts ih h
    simp only [Term.wellSorted_app] at h
    simp only [Term.subst_app', Term.wellSorted_app, List.length_map]
    refine ⟨h.1, h.2.1, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨hsort b (h.2.2 b hb).1, ih b hb (h.2.2 b hb).2⟩
  · simp
  · intro a ts ha hts b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hts b hb

theorem msrErase_id : ∀ (n d : String) (t : Term), Term.const (.fresh n) ∉ t.subTerms → msrErase n d t = t := by
  intro n d t
  let u := Term.const (.fresh n)
  refine Term.recOn (motive_1 := fun t => u ∉ t.subTerms → msrErase n d t = t) (motive_2 := fun ts => (∀ a ∈ ts, u ∉ a.subTerms) → ts.map (msrErase n d) = ts) t ?_ ?_ ?_ ?_ ?_
  · intro c; cases c with
    | fresh a =>
      intro h
      have h' : a ≠ n := by simpa [Term.subTerms, u, eq_comm] using h
      simp [msrErase, msrRename, h']
    | pub a => simp [msrErase, msrRename]
    | time q => simp [msrErase, msrRename]
  · simp [msrErase, msrRename]
  · intro f ts ih hu
    have h : ∀ a ∈ ts, u ∉ a.subTerms := by
      intro a ha hau
      apply hu
      exact Or.inr ((msrArgSub_mem u ts).mpr ⟨a, ha, hau⟩)
    unfold msrErase
    rw [msrRename.eq_4]
    exact congrArg (Term.app f) (ih h)
  · simp
  · intro a ts ha hts h
    simp [ha (h _ (by simp)), hts (fun b hb => h b (by simp [hb]))]

theorem msrEquations_ok : ∀ e ∈ thy.equations, msrOK (fun _ => True) e.lhs ∧ msrOK (fun _ => True) e.rhs := by
  intro e he
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst e <;>
    simp [msrOK, List.forall_mem_cons]

theorem msrRename_eqE : ∀ (g : String → String) {t u : Term}, EqE thy.equations thy.sig t u → EqE thy.equations thy.sig (msrRename g t) (msrRename g u) := by
  intro g t u h
  refine EqE.rec (motive_1 := fun t u _ => EqE thy.equations thy.sig (msrRename g t) (msrRename g u)) (motive_2 := fun ts us _ => List.Forall₂ (EqE thy.equations thy.sig) (ts.map (msrRename g)) (us.map (msrRename g))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro t; exact .refl _
  · intro _ _ _ ih; exact .symm ih
  · intro _ _ _ _ _ ih₁ ih₂; exact .trans ih₁ ih₂
  · intro f ts us _ ht hu ih
    have ht' := msrRename_ws g _ _ ht
    have hu' := msrRename_ws g _ _ hu
    simp only [msrRename.eq_4] at ht' hu' ⊢
    exact .cong f ih ht' hu'
  · intro σ t u _ hs ih
    rw [msrRename_subst, msrRename_subst]
    apply EqE.subst ih
    intro v
    exact ⟨msrRename_ws g _ _ (hs v).1, by rw [msrRename_sort]; exact (hs v).2⟩
  · intro e he hw
    obtain ⟨hl, hr⟩ := msrEquations_ok e he
    rw [msrRename_ok g _ _ hl, msrRename_ok g _ _ hr]
    exact .eq e he hw
  · exact .nil
  · intro _ _ _ _ _ _ ha hl
    exact .cons ha hl

theorem msrRename_local : ∀ (g : String → String) (P : Var → Prop) {σ : Subst}, σ.wellSorted thy.sig → (∀ v, P v → EqE thy.equations thy.sig (σ v) (msrRename g (σ v))) → ∀ (t : Term), t.wellSorted thy.sig → msrOK P t → EqE thy.equations thy.sig (t.subst σ) (msrRename g (t.subst σ)) := by
  intro g P σ hs hv t
  refine Term.recOn (motive_1 := fun t => t.wellSorted thy.sig → msrOK P t → EqE thy.equations thy.sig (t.subst σ) (msrRename g (t.subst σ))) (motive_2 := fun ts => (∀ a ∈ ts, a.wellSorted thy.sig ∧ msrOK P a) → List.Forall₂ (EqE thy.equations thy.sig) (ts.map (Term.subst σ)) ((ts.map (Term.subst σ)).map (msrRename g))) t ?_ ?_ ?_ ?_ ?_
  · intro c _ h; rw [Term.subst_const', msrRename_ok g _ _ h]; exact .refl _
  · intro v _ h; exact hv v (by simpa [msrOK] using h)
  · intro f ts ih hw ho
    have h₁ := msrSubst_ws hs _ hw
    have h₂ := msrRename_ws g _ _ h₁
    simp only [Term.subst_app', msrRename.eq_4] at h₁ h₂ ⊢
    apply EqE.cong f (ih ?_) h₁ h₂
    intro a ha
    exact ⟨((Term.wellSorted_app _ _ _).mp hw).2.2 a ha |>.2, (msrOK.eq_4 P f ts ▸ ho) a ha⟩
  · intro _; exact .nil
  · intro a ts ha ht h
    exact .cons (ha (h _ (by simp)).1 (h _ (by simp)).2) (ht (fun b hb => h b (by simp [hb])))

theorem msrRules_noFr : MSR2 thy.protocol := by
  intro r hr t hf
  have h : (frFact t).symbol.name = "Fr" := rfl
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨s, hs, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with e | e | e | e | e | e <;> subst r <;>
      simp [rule_Create_output, rule_Compromise, rule_Key_path_sign, rule_Script_path_reveal, rule_Key_path_verify, rule_Script_path_verify, frFact] at hf
  · simp [MD.out, kFact, frFact] at hf
  · simp [MD.inn, frFact] at hf
  · simp [MD.fresh, kFact, frFact] at hf
  · simp [MD.pub, kFact, frFact] at hf
  · simp [MD.fn, kFact, frFact] at hf

theorem msrForall_match : ∀ {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ a ∈ as, ∃ b ∈ bs, R a b := by
  intro α β R as bs h
  induction h with
  | nil => simp
  | @cons a b as bs hab h ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨b, by simp, hab⟩
    · obtain ⟨u, hu, htu⟩ := ih t ht
      exact ⟨u, by simp [hu], htu⟩

theorem msrPublic_erase : ∀ (n d : String) {σ : Subst}, σ.valuation thy.sig → ∀ v : Var, v.sort = .pub → msrErase n d (σ v) = σ v := by
  intro n d σ h v hv
  have hs := (h.2 v).2
  have hg := h.1 v
  rw [hv] at hs
  cases ht : σ v with
  | var w => simp_all
  | app f ts => simp_all [TSort.subsort]
  | const c => cases c <;> simp_all [TSort.subsort, Const.sort, msrErase, msrRename]

theorem msrConcs_ok : ∀ r ∈ thy.protocol, ∀ f ∈ r.concs, msrFactBound r f := by
  intro r hr f hf
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨s, hs, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h | h | h | h | h | h <;> subst r <;>
      simp only [rule_Create_output, rule_Compromise, rule_Key_path_sign, rule_Script_path_reveal, rule_Key_path_verify, rule_Script_path_verify, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
    all_goals first | (rcases hf with h | h <;> subst f) | subst f
    all_goals simp [msrFactBound, msrBound, msrOK, thy, Term.wellSorted, rule_Create_output, rule_Compromise, rule_Key_path_sign, rule_Script_path_reveal]
  · simp [MD.out] at hf
    subst f
    simp [msrFactBound, msrBound, msrOK, MD.out, MD.x, kFact]
  · simp [MD.inn] at hf
    subst f
    simp [msrFactBound, msrBound, msrOK, MD.inn, MD.x, kFact]
  · simp [MD.fresh] at hf
    subst f
    simp [msrFactBound, msrBound, msrOK, MD.fresh, MD.x, kFact, frFact]
  · simp [MD.pub] at hf
    subst f
    simp [msrFactBound, msrBound, msrOK, MD.pub, MD.x, kFact]
  · simp [MD.fn] at hf
    subst f
    simp only [msrFactBound, kFact, List.forall_mem_singleton, Term.wellSorted_app, msrOK.eq_4]
    refine ⟨⟨hs, by simp [MD.args], ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      simp [MD.x]
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      simp only [MD.x, msrOK.eq_1, msrBound]
      right
      exact ⟨kFact (MD.x i .msg), Multiset.mem_coe.mpr (List.mem_map_of_mem ha), by simp [kFact, MD.x]⟩

theorem msrPremise_erase : ∀ (n d : String) {r ρ : Rule} {σ : Subst}, ((r.subst σ).prems).EqE thy.equations thy.sig ρ.prems → (∀ f ∈ ρ.prems, Term.const (.fresh n) ∉ f.subTerms) → ∀ v : Var, (∃ f ∈ r.prems, Term.var v ∈ f.args) → EqE thy.equations thy.sig (σ v) (msrErase n d (σ v)) := by
  intro n d r ρ σ hp hc v hv
  obtain ⟨f, hf, hav⟩ := hv
  have hf' : f.subst σ ∈ (r.subst σ).prems := Multiset.mem_map.mpr ⟨f, hf, rfl⟩
  obtain ⟨b, hb, he⟩ := hp.mem hf'
  have ha' : σ v ∈ (f.subst σ).args := List.mem_map.mpr ⟨Term.var v, hav, rfl⟩
  obtain ⟨u, hu, htu⟩ := msrForall_match he.2 _ ha'
  have hclean : Term.const (.fresh n) ∉ u.subTerms := fun h => hc b hb ((msrArgSub_mem _ _).mpr ⟨u, hu, h⟩)
  have he' : EqE thy.equations thy.sig (msrErase n d (σ v)) (msrErase n d u) := msrRename_eqE _ htu
  rw [msrErase_id n d u hclean] at he'
  exact htu.trans he'.symm

theorem msrForall_mapBoth : ∀ {α β γ : Type} {R : β → γ → Prop} (f : α → β) (g : α → γ) (as : List α), (∀ a ∈ as, R (f a) (g a)) → List.Forall₂ R (as.map f) (as.map g) := by
  intro α β γ R f g as
  induction as with
  | nil => intro _; exact .nil
  | cons a as ih =>
    intro h
    exact .cons (h _ (by simp)) (ih (fun b hb => h b (by simp [hb])))

theorem msrRules_noFresh : MSR1 thy.protocol := by
  intro r hr f hf u hu
  obtain ⟨t, ht, hut⟩ := (msrArgSub_mem u f.args).mp hu
  apply msrOK_noFresh (fun _ => True) t _ hut
  clear hut
  revert t
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨s, hs, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h | h | h | h | h | h <;> subst r <;>
      simp only [rule_Create_output, rule_Compromise, rule_Key_path_sign, rule_Script_path_reveal, rule_Key_path_verify, rule_Script_path_verify, Multiset.mem_add, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf <;>
      rcases hf with hf | hf <;> (repeat' (first | subst f | rcases hf with hf | hf)) <;> simp [msrOK]
  · simp [MD.out, Multiset.mem_add] at hf
    rcases hf with rfl | rfl <;> simp [kFact, MD.x, msrOK]
  · simp [MD.inn, Multiset.mem_add] at hf
    rcases hf with (rfl | rfl) | rfl <;> simp [kFact, MD.x, msrOK]
  · simp [MD.fresh, Multiset.mem_add] at hf
    rcases hf with rfl | rfl <;> simp [frFact, kFact, MD.x, msrOK]
  · simp [MD.pub, Multiset.mem_add] at hf
    subst f
    simp [kFact, MD.x, msrOK]
  · simp [MD.fn, Multiset.mem_add] at hf
    rcases hf with ⟨t, ht, rfl⟩ | rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
      simp [kFact, MD.x, msrOK]
    · simp only [kFact, List.forall_mem_singleton, msrOK.eq_4]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      simp [MD.x, msrOK]

def kpG : Term := .app ⟨"G", 0⟩ []
def kpPair (a b : Term) : Term := .app ⟨"pair", 2⟩ [a,b]
def kpHash (a : Term) : Term := .app ⟨"h", 1⟩ [a]
def kpSm (a b : Term) : Term := .app ⟨"sm", 2⟩ [a,b]
def kpPAdd (a b : Term) : Term := .app ⟨"padd", 2⟩ [a,b]
def kpSAdd (a b : Term) : Term := .app ⟨"sadd", 2⟩ [a,b]
def kpMul (a b : Term) : Term := .app ⟨"smul", 2⟩ [a,b]
def kpPub (a : String) : Term := .const (.pub a)
def kpX : Term := .const (.fresh "kp-x")
def kpNonce : Term := .const (.fresh "kp-nonce")
def kpScript : Term := kpPub "kp-script"
def kpM : Term := kpPub "kp-message"
def kpP : Term := kpSm kpX kpG
def kpRoot : Term := kpHash (kpPair (kpPub "TapLeaf") kpScript)
def kpTweak : Term := kpHash (kpPair (kpPub "TapTweak") (kpPair kpP kpRoot))
def kpQ : Term := kpPAdd kpP (kpSm kpTweak kpG)
def kpR : Term := kpSm kpNonce kpG
def kpCh : Term := kpHash (kpPair (kpPub "BIP0340/challenge") (kpPair kpR (kpPair kpQ kpM)))
def kpS : Term := kpSAdd kpNonce (kpMul kpCh (kpSAdd kpX kpTweak))
def kpPacket : Term := kpPair kpQ (kpPair kpM (kpPair kpR kpS))
def kpOut (a : Term) : Fact := ⟨⟨"Out", false, 1⟩, [a]⟩
def kpIn (a : Term) : Fact := ⟨⟨"In", false, 1⟩, [a]⟩
def kpWallet : Fact := ⟨⟨"Wallet", true, 4⟩, [kpX,kpP,kpRoot,kpQ]⟩
def kpOutput : Fact := ⟨⟨"Output", false, 4⟩, [kpX,kpQ,kpP,kpRoot]⟩
def kpSign : Fact := ⟨⟨"KeySign", false, 3⟩, [kpX,kpQ,kpM]⟩
def kpLhs : Term := kpSm kpS kpG
def kpRhs : Term := kpPAdd kpR (kpSm kpCh kpQ)
def kpEq : Fact := ⟨⟨"Eq", false, 2⟩, [kpLhs,kpRhs]⟩
def kpAccept : Fact := ⟨⟨"KeyPathAccept", false, 2⟩, [kpQ,kpM]⟩
def kpTrace : List (List Fact) := [[], [kpOutput], [], [kpSign], [], [kFact kpPacket], [kpEq, kpAccept]]
def kpCreateSub : Subst := Subst.ofList [(⟨"x", .fresh⟩, kpX), (⟨"script", .pub⟩, kpScript)]
def kpSignSub : Subst := Subst.ofList [(⟨"x", .msg⟩, kpX), (⟨"P", .msg⟩, kpP), (⟨"root", .msg⟩, kpRoot), (⟨"Q", .msg⟩, kpQ), (⟨"m", .pub⟩, kpM), (⟨"k", .fresh⟩, kpNonce)]
def kpNetSub : Subst := Subst.ofList [(⟨"x.0", .msg⟩, kpPacket)]
def kpVerifySub : Subst := Subst.ofList [(⟨"Q", .msg⟩, kpQ), (⟨"m", .msg⟩, kpM), (⟨"R", .msg⟩, kpR), (⟨"s", .msg⟩, kpS)]

theorem kpCreateVal : kpCreateSub.valuation thy.sig := by
  unfold kpCreateSub
  apply Subst.valuation_ofList
  simp [kpX, kpScript, kpPub, Term.sort, Term.wellSorted]

theorem kpLinear : ∀ a b p : Term, a.wellSorted thy.sig → b.wellSorted thy.sig → p.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → p.sort ≼ .msg → EqE thy.equations thy.sig (kpSm (kpSAdd a b) p) (kpPAdd (kpSm a p) (kpSm b p)) := by
  intro a b p ha hb hp sa sb sp
  let e : Equation := ⟨kpSm (kpSAdd (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩)) (.var ⟨"p", .msg⟩), kpPAdd (kpSm (.var ⟨"x", .msg⟩) (.var ⟨"p", .msg⟩)) (kpSm (.var ⟨"y", .msg⟩) (.var ⟨"p", .msg⟩))⟩
  let l : List (Var × Term) := [(⟨"x", .msg⟩,a),(⟨"y", .msg⟩,b),(⟨"p", .msg⟩,p)]
  have hs : (Subst.ofList l).wellSorted thy.sig := Subst.wellSorted_ofList l (by simp [l, ha, hb, hp, sa, sb, sp])
  have he : e ∈ thy.equations := by simp [e, kpSm, kpSAdd, kpPAdd, thy]
  have hw : e.wellSorted thy.sig := by simp [e, kpSm, kpSAdd, kpPAdd, Equation.wellSorted, Term.wellSorted, thy]
  simpa [e, l, kpSm, kpSAdd, kpPAdd] using EqE.ax e (Subst.ofList l) he hw hs

theorem kpCompose : ∀ a b p : Term, a.wellSorted thy.sig → b.wellSorted thy.sig → p.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → p.sort ≼ .msg → EqE thy.equations thy.sig (kpSm (kpMul a b) p) (kpSm a (kpSm b p)) := by
  intro a b p ha hb hp sa sb sp
  let e : Equation := ⟨kpSm (kpMul (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩)) (.var ⟨"p", .msg⟩), kpSm (.var ⟨"x", .msg⟩) (kpSm (.var ⟨"y", .msg⟩) (.var ⟨"p", .msg⟩))⟩
  let l : List (Var × Term) := [(⟨"x", .msg⟩,a),(⟨"y", .msg⟩,b),(⟨"p", .msg⟩,p)]
  have hs : (Subst.ofList l).wellSorted thy.sig := Subst.wellSorted_ofList l (by simp [l, ha, hb, hp, sa, sb, sp])
  have he : e ∈ thy.equations := by simp [e, kpSm, kpMul, thy]
  have hw : e.wellSorted thy.sig := by simp [e, kpSm, kpMul, Equation.wellSorted, Term.wellSorted, thy]
  simpa [e, l, kpSm, kpMul] using EqE.ax e (Subst.ofList l) he hw hs

theorem kpRun : Run thy.equations thy.sig thy.protocol [kpWallet, kpOut kpQ, kFact kpPacket] kpTrace [kpNonce, kpX] := by
  have r0 : Run thy.equations thy.sig thy.protocol [] [] [] := .nil
  have r1 : Run thy.equations thy.sig thy.protocol [frFact kpX] [[]] [kpX] := Run.freshValue "kp-x" r0 (by simp)
  have r2 : Run thy.equations thy.sig thy.protocol [kpWallet, kpOut kpQ] [[],[kpOutput]] [kpX] := by
    refine Run.step_exact rule_Create_output kpCreateSub [] r1 (Theory.mem_allRules_of_mem (by simp [thy])) kpCreateVal (by decide) ?_ rfl rfl
    simp [rule_Create_output]
  have r3 : Run thy.equations thy.sig thy.protocol [kpWallet, kpOut kpQ, frFact kpNonce] [[],[kpOutput],[]] [kpNonce,kpX] :=
    Run.freshValue "kp-nonce" r2 (by simp [kpX])
  have r4 : Run thy.equations thy.sig thy.protocol [kpWallet, kpOut kpQ, kpOut kpPacket] [[],[kpOutput],[],[kpSign]] [kpNonce,kpX] := by
    refine Run.step_exact rule_Key_path_sign kpSignSub [kpWallet,kpOut kpQ] r3 (Theory.mem_allRules_of_mem (by simp [thy])) ?_ (by decide) ?_ rfl rfl
    · unfold kpSignSub
      apply Subst.valuation_ofList
      simp [kpPacket,kpPair,kpQ,kpP,kpPAdd,kpSm,kpX,kpNonce,kpR,kpS,kpSAdd,kpMul,kpCh,kpTweak,kpRoot,kpHash,kpPub,kpScript,kpG,kpM,Term.wellSorted,thy]
    · intro p hp h
      simp [rule_Key_path_sign] at hp
      rcases hp with rfl | rfl
      · exact List.mem_cons_self
      · cases h
  have hv : kpNetSub.valuation thy.sig := by
    unfold kpNetSub
    apply Subst.valuation_ofList
    simp [kpPacket,kpPair,kpQ,kpP,kpPAdd,kpSm,kpX,kpNonce,kpR,kpS,kpSAdd,kpMul,kpCh,kpTweak,kpRoot,kpHash,kpPub,kpScript,kpG,kpM,Term.wellSorted,thy]
  have r5 : Run thy.equations thy.sig thy.protocol [kpWallet,kpOut kpQ,kFact kpPacket] [[],[kpOutput],[],[kpSign],[]] [kpNonce,kpX] := by
    refine Run.step_exact MD.out kpNetSub [kpWallet,kpOut kpQ] r4 (Theory.md_mem_allRules (MD.out_mem _)) hv (by decide) ?_ rfl rfl
    simp [MD.out]
  have r6 : Run thy.equations thy.sig thy.protocol [kpWallet,kpOut kpQ,kFact kpPacket,kpIn kpPacket] [[],[kpOutput],[],[kpSign],[],[kFact kpPacket]] [kpNonce,kpX] := by
    refine Run.step_exact MD.inn kpNetSub [kpWallet,kpOut kpQ,kFact kpPacket] r5 (Theory.md_mem_allRules (MD.inn_mem _)) hv (by decide) ?_ rfl rfl
    intro p hp _
    simp [MD.inn] at hp
    subst p
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine Run.step_exact rule_Key_path_verify kpVerifySub [kpWallet,kpOut kpQ,kFact kpPacket] r6 (Theory.mem_allRules_of_mem (by simp [thy])) ?_ (by decide) ?_ rfl rfl
  · unfold kpVerifySub
    apply Subst.valuation_ofList
    simp [kpPacket,kpPair,kpQ,kpP,kpPAdd,kpSm,kpX,kpNonce,kpR,kpS,kpSAdd,kpMul,kpCh,kpTweak,kpRoot,kpHash,kpPub,kpScript,kpG,kpM,Term.wellSorted,thy]
  · simp [rule_Key_path_verify]

theorem kpSigEquation : EqE thy.equations thy.sig kpLhs kpRhs := by
  have h1 : EqE thy.equations thy.sig kpLhs (kpPAdd kpR (kpSm (kpMul kpCh (kpSAdd kpX kpTweak)) kpG)) := by
    apply kpLinear <;> simp [kpPair,kpQ,kpP,kpPAdd,kpSm,kpX,kpNonce,kpR,kpS,kpSAdd,kpMul,kpCh,kpTweak,kpRoot,kpHash,kpPub,kpScript,kpG,kpM,Term.wellSorted,thy]
  have h2 : EqE thy.equations thy.sig (kpSm (kpMul kpCh (kpSAdd kpX kpTweak)) kpG) (kpSm kpCh (kpSm (kpSAdd kpX kpTweak) kpG)) := by
    apply kpCompose <;> simp [kpPair,kpQ,kpP,kpPAdd,kpSm,kpX,kpNonce,kpR,kpS,kpSAdd,kpMul,kpCh,kpTweak,kpRoot,kpHash,kpPub,kpScript,kpG,kpM,Term.wellSorted,thy]
  have h3 : EqE thy.equations thy.sig (kpSm (kpSAdd kpX kpTweak) kpG) kpQ := by
    apply kpLinear <;> simp [kpPair,kpP,kpSm,kpX,kpTweak,kpRoot,kpHash,kpPub,kpScript,kpG,Term.wellSorted,thy]
  have h4 : EqE thy.equations thy.sig (kpSm kpCh (kpSm (kpSAdd kpX kpTweak) kpG)) (kpSm kpCh kpQ) := by
    refine EqE.app ⟨"sm",2⟩ (.cons (.refl kpCh) (.cons h3 .nil)) ?_ ?_ <;>
      simp [kpPair,kpQ,kpP,kpPAdd,kpSm,kpX,kpNonce,kpR,kpSAdd,kpCh,kpTweak,kpRoot,kpHash,kpPub,kpScript,kpG,kpM,Term.wellSorted,thy]
  apply h1.trans
  refine EqE.app ⟨"padd",2⟩ (.cons (.refl kpR) (.cons (h2.trans h4) .nil)) ?_ ?_ <;>
    simp [kpPair,kpQ,kpP,kpPAdd,kpSm,kpX,kpNonce,kpR,kpSAdd,kpMul,kpCh,kpTweak,kpRoot,kpHash,kpPub,kpScript,kpG,kpM,Term.wellSorted,thy]

theorem kpAdmissible : thy.Admissible (Trace.ofLists kpTrace) := by
  intro φ hφ
  have heq : φ = restriction_equality := by simpa [thy] using hφ
  subst φ
  intro θ
  simp only [restriction_equality, Formula.sat]
  intro x y i h
  obtain ⟨n, -, acts, ha, g, hg, he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
  have hm := List.mem_of_getElem? ha
  simp only [kpTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hg
  all_goals first | subst g | rcases hg with rfl | rfl
  all_goals try
    have hn := congrArg FactSymbol.name he.1
    solve | simp [kpOutput,kpSign,kpAccept,kFact] at hn
  have hh := he.2
  simp only [Fact.subst_args, List.map_cons, List.map_nil, kpEq, Forall2.cons_iff, Forall2.nil_iff, and_true] at hh
  exact hh.1.trans (kpSigEquation.trans hh.2.symm)

theorem kpWitnessFormula : Formula.holds thy.equations thy.sig (Trace.ofLists kpTrace) lemma_key_path_executable := by
  intro θ
  simp only [lemma_key_path_executable, Formula.sat]
  let dom (t : Term) (hs : t.sort ≼ .msg) (hg : t.isGround) (hw : t.wellSorted thy.sig) : Dom thy.sig .msg := ⟨t, ⟨hs, hg⟩, hw⟩
  let time (n : Nat) : Dom thy.sig .temp := ⟨tp (n + 1), ⟨_, rfl⟩, by simp [tp]⟩
  refine ⟨dom kpX (by decide) (by decide) (by simp [kpX]), dom kpQ (by decide) (by decide) ?_, dom kpP (by decide) (by decide) ?_, dom kpRoot (by decide) (by decide) ?_, dom kpM (by decide) (by decide) (by simp [kpM,kpPub]), time 1, time 6, ?_⟩
  all_goals try solve | simp [kpQ,kpP,kpPAdd,kpSm,kpX,kpTweak,kpRoot,kpHash,kpPair,kpPub,kpScript,kpG,Term.wellSorted,thy]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨1, rfl, [kpOutput], rfl, kpOutput, List.mem_cons_self, Fact.EqE.refl _ _ kpOutput⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨6, rfl, [kpEq,kpAccept], rfl, kpAccept, by simp, Fact.EqE.refl _ _ kpAccept⟩
  · rintro ⟨y, k, h⟩
    obtain ⟨n, -, acts, ha, g, hg, he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
    have hm := List.mem_of_getElem? ha
    simp only [kpTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hg
    all_goals first | subst g | rcases hg with rfl | rfl
    all_goals have hn := congrArg FactSymbol.name he.1
    all_goals simp [kpOutput,kpSign,kpEq,kpAccept,kFact] at hn

def spPacket : Term := kpPair kpQ (kpPair kpP kpRoot)
def spReveal : Fact := ⟨⟨"ScriptReveal", false, 2⟩, [kpX,kpQ]⟩
def spEq : Fact := ⟨⟨"Eq", false, 2⟩, [kpQ,kpQ]⟩
def spAccept : Fact := ⟨⟨"ScriptPathAccept", false, 2⟩, [kpQ,kpRoot]⟩
def spTrace : List (List Fact) := [[], [kpOutput], [spReveal], [], [kFact spPacket], [spEq, spAccept]]
def spRevealSub : Subst := Subst.ofList [(⟨"x", .msg⟩, kpX), (⟨"P", .msg⟩, kpP), (⟨"root", .msg⟩, kpRoot), (⟨"Q", .msg⟩, kpQ)]
def spNetSub : Subst := Subst.ofList [(⟨"x.0", .msg⟩, spPacket)]
def spVerifySub : Subst := Subst.ofList [(⟨"Q", .msg⟩, kpQ), (⟨"P", .msg⟩, kpP), (⟨"root", .msg⟩, kpRoot)]

theorem spAdmissible : thy.Admissible (Trace.ofLists spTrace) := by
  intro φ hφ
  have heq : φ = restriction_equality := by simpa [thy] using hφ
  subst φ
  intro θ
  simp only [restriction_equality, Formula.sat]
  intro x y i h
  obtain ⟨n, -, acts, ha, g, hg, he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
  have hm := List.mem_of_getElem? ha
  simp only [spTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hg
  all_goals first | subst g | rcases hg with rfl | rfl
  all_goals try
    have hn := congrArg FactSymbol.name he.1
    solve | simp [kpOutput,spReveal,spAccept,kFact] at hn
  have hh := he.2
  simp only [Fact.subst_args, List.map_cons, List.map_nil, spEq, Forall2.cons_iff, Forall2.nil_iff, and_true] at hh
  exact hh.1.trans hh.2.symm

theorem spWitnessFormula : Formula.holds thy.equations thy.sig (Trace.ofLists spTrace) lemma_script_path_executable := by
  intro θ
  simp only [lemma_script_path_executable, Formula.sat]
  let dom (t : Term) (hs : t.sort ≼ .msg) (hg : t.isGround) (hw : t.wellSorted thy.sig) : Dom thy.sig .msg := ⟨t, ⟨hs, hg⟩, hw⟩
  let time (n : Nat) : Dom thy.sig .temp := ⟨tp (n + 1), ⟨_, rfl⟩, by simp [tp]⟩
  refine ⟨dom kpX (by decide) (by decide) (by simp [kpX]), dom kpQ (by decide) (by decide) ?_, dom kpP (by decide) (by decide) ?_, dom kpRoot (by decide) (by decide) ?_, time 1, time 5, ?_⟩
  all_goals try solve | simp [kpQ,kpP,kpPAdd,kpSm,kpX,kpTweak,kpRoot,kpHash,kpPair,kpPub,kpScript,kpG,Term.wellSorted,thy]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨1, rfl, [kpOutput], rfl, kpOutput, List.mem_cons_self, Fact.EqE.refl _ _ kpOutput⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨5, rfl, [spEq,spAccept], rfl, spAccept, by simp, Fact.EqE.refl _ _ spAccept⟩
  · rintro ⟨y, k, h⟩
    obtain ⟨n, -, acts, ha, g, hg, he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
    have hm := List.mem_of_getElem? ha
    simp only [spTrace, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hg
    all_goals first | subst g | rcases hg with rfl | rfl
    all_goals have hn := congrArg FactSymbol.name he.1
    all_goals simp [kpOutput,spReveal,spEq,spAccept,kFact] at hn

theorem spRun : Run thy.equations thy.sig thy.protocol [kpWallet, kpOut kpQ, kFact spPacket] spTrace [kpX] := by
  have r0 : Run thy.equations thy.sig thy.protocol [] [] [] := .nil
  have r1 : Run thy.equations thy.sig thy.protocol [frFact kpX] [[]] [kpX] := Run.freshValue "kp-x" r0 (by simp)
  have r2 : Run thy.equations thy.sig thy.protocol [kpWallet, kpOut kpQ] [[],[kpOutput]] [kpX] := by
    refine Run.step_exact rule_Create_output kpCreateSub [] r1 (Theory.mem_allRules_of_mem (by simp [thy])) kpCreateVal (by decide) ?_ rfl rfl
    simp [rule_Create_output]
  have r3 : Run thy.equations thy.sig thy.protocol [kpWallet, kpOut kpQ, kpOut spPacket] [[],[kpOutput],[spReveal]] [kpX] := by
    refine Run.step_exact rule_Script_path_reveal spRevealSub [kpWallet,kpOut kpQ] r2 (Theory.mem_allRules_of_mem (by simp [thy])) ?_ (by decide) ?_ rfl rfl
    · apply Subst.valuation_ofList
      simp [kpQ,kpP,kpPAdd,kpSm,kpX,kpTweak,kpRoot,kpHash,kpPair,kpPub,kpScript,kpG,Term.wellSorted,thy]
    · intro p hp _
      simp [rule_Script_path_reveal] at hp
      subst p
      exact List.mem_cons_self
  have hv : spNetSub.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [spPacket,kpQ,kpP,kpPAdd,kpSm,kpX,kpTweak,kpRoot,kpHash,kpPair,kpPub,kpScript,kpG,Term.wellSorted,thy]
  have r4 : Run thy.equations thy.sig thy.protocol [kpWallet, kpOut kpQ, kFact spPacket] [[],[kpOutput],[spReveal],[]] [kpX] := by
    refine Run.step_exact MD.out spNetSub [kpWallet,kpOut kpQ] r3 (Theory.md_mem_allRules (MD.out_mem _)) hv (by decide) ?_ rfl rfl
    simp [MD.out]
  have r5 : Run thy.equations thy.sig thy.protocol [kpWallet, kpOut kpQ, kFact spPacket, kpIn spPacket] [[],[kpOutput],[spReveal],[],[kFact spPacket]] [kpX] := by
    refine Run.step_exact MD.inn spNetSub [kpWallet,kpOut kpQ,kFact spPacket] r4 (Theory.md_mem_allRules (MD.inn_mem _)) hv (by decide) ?_ rfl rfl
    intro p hp _
    simp [MD.inn] at hp
    subst p
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine Run.step_exact rule_Script_path_verify spVerifySub [kpWallet,kpOut kpQ,kFact spPacket] r5 (Theory.mem_allRules_of_mem (by simp [thy])) ?_ (by decide) ?_ rfl rfl
  · apply Subst.valuation_ofList
    simp [kpQ,kpP,kpPAdd,kpSm,kpX,kpTweak,kpRoot,kpHash,kpPair,kpPub,kpScript,kpG,Term.wellSorted,thy]
  · simp [rule_Script_path_verify]

abbrev kuTerms := Dom thy.sig .msg

def kuDefault : kuTerms := ⟨kpPub "", ⟨rfl,rfl⟩, by simp [kpPub]⟩

def kuSetoid : Setoid kuTerms where
  r a b := EqE thy.equations thy.sig a.1 b.1
  iseqv := ⟨fun a => .refl a.1, fun h => h.symm, fun a b => a.trans b⟩

abbrev kuTag := Quotient kuSetoid

def kuClass (t : kuTerms) : kuTag := Quotient.mk kuSetoid t

noncomputable def kuRep (q : kuTag) : kuTerms := q.out

noncomputable def kuBuild (f : FunctionSymbol) (ts : List kuTerms) : kuTerms := by
  classical
  by_cases h : f ∈ thy.sig.symbols ∧ f.arity = ts.length
  · refine ⟨.app f (ts.map Subtype.val), ⟨rfl, ?_⟩, ?_⟩
    · rw [Term.ground_app, List.all_eq_true]
      intro a ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
      exact u.2.1.2
    · apply (Term.wellSorted_app _ _ _).2
      refine ⟨h.1, by simpa using h.2, ?_⟩
      intro a ha
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
      exact ⟨u.2.1.1,u.2.2⟩
  · exact kuDefault

noncomputable def kuTagFn (f : FunctionSymbol) (qs : List kuTag) : kuTag :=
  kuClass (kuBuild f (qs.map kuRep))

noncomputable def kuTagConst (c : Const) : kuTag :=
  match c with
  | .time _ => kuClass kuDefault
  | .fresh n => kuClass ⟨.const (.fresh n), ⟨rfl,rfl⟩, by simp⟩
  | .pub n => kuClass ⟨.const (.pub n), ⟨rfl,rfl⟩, by simp⟩

noncomputable def kuTagModel : Model := ⟨kuTag, kuTagConst, kuTagFn⟩

theorem kuTagList : ∀ a : List kuTerms, List.Forall₂ (EqE thy.equations thy.sig) (a.map (fun t => (kuRep (kuClass t)).1)) (a.map Subtype.val) := by
  intro a
  induction a with
  | nil => exact .nil
  | cons t ts ih =>
    apply List.Forall₂.cons _ ih
    change EqE thy.equations thy.sig (kuRep (kuClass t)).1 t.1
    exact Quotient.exact (Quotient.out_eq (kuClass t))

abbrev kuNum := Int → Bool → Nat → Int

def kuSafe (a : kuNum) : Prop := ∀ i : Int, 0 ≤ i → ∀ j, a i false j = a i true j

def kuNumConst (x : String) : Const → kuNum
  | .fresh n => fun i b _ => if n = x ∧ i = 0 ∧ b = false then 1 else 0
  | .pub n => fun _ _ _ => if n = "BIP0340/challenge" then 1 else 0
  | .time _ => fun _ _ _ => 0

noncomputable def kuNumFn (target : kuTag → Prop) (bit : Int) (f : FunctionSymbol) (tags : List kuTag) (xs : List kuNum) : kuNum := by
  classical
  exact match f.name, xs with
    | "sadd", [a,b] | "padd", [a,b] => fun i k j => a i k j + b i k j
    | "sneg", [a] | "pneg", [a] => fun i k j => -a i k j
    | "smul", [a,b] => fun i k j => a i k j * b i k j
    | "sm", [a,b] => fun i k j => a (i+1) k j * b i k j
    | "sone", [] | "G", [] => fun _ _ _ => 1
    | "pair", [a,b] => fun i k j => if j % 2 = 0 then a i k (j / 2) else b i k (j / 2)
    | "fst", [a] => fun i k j => a i k (2*j)
    | "snd", [a] => fun i k j => a i k (2*j+1)
    | "h", [_] => fun _ _ _ => if ∃ t ∈ tags, target t then bit else 0
    | _, _ => fun _ _ _ => 0

noncomputable def kuModel (x : String) (target : kuTag → Prop) (bit : Int) : Model :=
  ⟨kuTag × kuNum, fun c => (kuTagConst c, kuNumConst x c), fun f vs =>
    (kuTagFn f (vs.map Prod.fst), kuNumFn target bit f (vs.map Prod.fst) (vs.map Prod.snd))⟩

noncomputable def kuEval (x : String) (target : kuTag → Prop) (bit : Int) (t : Term) : kuNum :=
  ((kuModel x target bit).eval (fun _ => (kuClass kuDefault, fun _ _ _ => 0)) t).2

noncomputable def kuTEval (t : Term) : kuTag := kuTagModel.eval (fun _ => kuClass kuDefault) t

def kuChallenge (r q m : Term) : Term := kpPair (kpPub "BIP0340/challenge") (kpPair r (kpPair q m))
def kuTweakTerm (p root : Term) : Term := kpPair (kpPub "TapTweak") (kpPair p root)

def kuPubkey (x script : Term) : Term :=
  kpPAdd (kpSm x kpG) (kpSm (kpHash (kuTweakTerm (kpSm x kpG) (kpHash (kpPair (kpPub "TapLeaf") script)))) kpG)

def kuSig (x p root q m k : Term) : Term :=
  kpPair q (kpPair m (kpPair (kpSm k kpG)
    (kpSAdd k (kpMul (kpHash (kuChallenge (kpSm k kpG) q m)) (kpSAdd x (kpHash (kuTweakTerm p root)))))))

theorem kuTagBuild : ∀ (f : FunctionSymbol) (a : List kuTerms), f ∈ thy.sig.symbols → f.arity = a.length → kuTagFn f (a.map kuClass) = kuClass (kuBuild f a) := by
  intro f a hf hn
  classical
  unfold kuTagFn
  rw [List.map_map]
  apply Quotient.sound
  change EqE thy.equations thy.sig _ _
  have h₁ : f ∈ thy.sig.symbols ∧ f.arity = (a.map (kuRep ∘ kuClass)).length := ⟨hf, by simpa using hn⟩
  have h₂ : f ∈ thy.sig.symbols ∧ f.arity = a.length := ⟨hf,hn⟩
  have w₁ := (kuBuild f (a.map (kuRep ∘ kuClass))).2.2
  have w₂ := (kuBuild f a).2.2
  simp only [kuBuild, dif_pos h₁, dif_pos h₂] at w₁ w₂ ⊢
  apply EqE.app f _ w₁ w₂
  simpa only [List.map_map, Function.comp_def] using kuTagList a

noncomputable def kuQuote (t : Term) : kuTerms := by
  classical
  exact if h : t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig then ⟨t,h⟩ else kuDefault

noncomputable def kuEnv (ρ : Var → kuTag) : Subst :=
  fun v => if v.sort = .msg then (kuRep (ρ v)).1 else v.sort.default

theorem kuQuote_val : ∀ t : kuTerms, (kuQuote t.1).1 = t.1 := by
  intro t
  classical
  simp only [kuQuote, dif_pos t.2]

theorem kuTermArgs : ∀ (f : FunctionSymbol) (l : List Term), (Term.app f l).wellSorted thy.sig → (Term.app f l).isGround → ∀ t ∈ l, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig := by
  intro f l hw hg t ht
  have h := (Term.wellSorted_app _ _ _).1 hw |>.2.2 t ht
  rw [Term.ground_app, List.all_eq_true] at hg
  exact ⟨⟨h.1,hg t ht⟩,h.2⟩

theorem kuSubEnv : ∀ ρ, (kuEnv ρ).valuation thy.sig := by
  intro ρ
  constructor <;> intro v <;> by_cases h : v.sort = .msg
  · simpa only [kuEnv, h, if_true] using (kuRep (ρ v)).2.1.2
  · simp [kuEnv, h, TSort.default_ground]
  · simpa only [kuEnv, h, if_true] using And.intro (kuRep (ρ v)).2.2 (kuRep (ρ v)).2.1.1
  · simp [kuEnv, h, TSort.default_wellSorted, TSort.default_sort]

theorem kuTagFaithful : ∀ t : kuTerms, kuTEval t.1 = kuClass t := by
  intro t
  induction hsize : sizeOf t.1 using Nat.strong_induction_on generalizing t with
  | h n ih =>
    obtain ⟨t, ht, hw⟩ := t
    cases t with
    | var v => exact False.elim (by have hh := ht.2; simp at hh)
    | const c => cases c <;> first | rfl | exact False.elim (by have hh := ht.1; simp [TSort.subsort] at hh)
    | app f ts =>
      have hh := (Term.wellSorted_app _ _ _).1 hw
      let as := ts.map kuQuote
      have hva : as.map Subtype.val = ts := by
        unfold as
        rw [List.map_map]
        conv_rhs => rw [← List.map_id ts]
        apply List.map_congr_left
        intro t hm
        exact kuQuote_val (⟨t, kuTermArgs f ts hw ht.2 t hm⟩ : kuTerms)
      have hae : ts.map kuTEval = as.map kuClass := by
        unfold as
        rw [List.map_map]
        apply List.map_congr_left
        intro t hm
        let ht' : kuTerms := ⟨t, kuTermArgs f ts hw ht.2 t hm⟩
        have hs := List.sizeOf_lt_of_mem hm
        have he := ih (sizeOf t) (by simp at hsize; omega) ht' rfl
        change kuTEval t = _
        rw [he]
        congr 1
        apply Subtype.ext
        exact (kuQuote_val ht').symm
      change kuTagFn f (Model.evalList kuTagModel (fun _ => kuClass kuDefault) ts) = _
      have he : Model.evalList kuTagModel (fun _ => kuClass kuDefault) ts = ts.map kuTEval := Model.evalList_eq_map kuTagModel _ _
      rw [he, hae, kuTagBuild f as hh.1 (by simpa [as] using hh.2.1)]
      congr 1
      apply Subtype.ext
      have ha : f ∈ thy.sig.symbols ∧ f.arity = as.length := ⟨hh.1, by simpa [as] using hh.2.1⟩
      simp only [kuBuild, dif_pos ha]
      rw [hva]

theorem kuNumClosed : ∀ target bit f tags xs, (∀ a ∈ xs, kuSafe a) → kuSafe (kuNumFn target bit f tags xs) := by
  intro target bit f tags xs h
  unfold kuNumFn
  by_cases ht : ∃ t ∈ tags, target t <;> simp only [ht, if_true, if_false]
  all_goals split <;> subst_vars <;> intro i hi j <;> dsimp only
  all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  all_goals try first | rfl | (rw [h _ hi]) | (rw [h.1 _ hi, h.2 _ hi]) | (rw [h.1 _ (by omega : 0 ≤ i+1), h.2 _ hi])
  all_goals split <;> first | exact h.1 _ hi _ | exact h.2 _ hi _

theorem kuEnvVal : ∀ ρ v, v.sort = .msg → kuTEval (kuEnv ρ v) = ρ v := by
  intro ρ v hv
  rw [kuEnv, if_pos hv]
  exact (kuTagFaithful _).trans (Quotient.out_eq _)

theorem kuEquationWS : ∀ e ∈ thy.equations, e.wellSorted thy.sig ∧ e.lhs.sort ≼ .msg ∧ e.rhs.sort ≼ .msg := by
  intro e he
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> simp [Equation.wellSorted, Term.wellSorted, thy]

def kuDepth : Term → Nat
  | .const _ | .var _ => 0
  | .app f ts => (ts.attach.map (fun t => kuDepth t.1)).foldr max 0 + (if f.name = "h" then 1 else 0)
termination_by t => sizeOf t
decreasing_by
  have hh := List.sizeOf_lt_of_mem t.2
  simp_wf
  omega

def kuFst (t : Term) : Term := .app ⟨"fst",1⟩ [t]
def kuSnd (t : Term) : Term := .app ⟨"snd",1⟩ [t]

abbrev kuEE := EqE thy.equations thy.sig
abbrev kuFE := Fact.EqE thy.equations thy.sig

theorem kuSubsortMsg : ∀ a b : TSort, a ≼ b → b ≼ .msg → a ≼ .msg := by
  intro a b
  cases a <;> cases b <;> decide

theorem kuProjTag : ∀ (x : String) (target : kuTag → Prop) (bit : Int) (ρ : Var → kuTag × kuNum) (t : Term), ((kuModel x target bit).eval ρ t).1 = kuTagModel.eval (fun v => (ρ v).1) t := by
  intro x target bit ρ t
  induction hs : sizeOf t using Nat.strong_induction_on generalizing t with
  | h n ih =>
    cases t with
    | var v => rfl
    | const c => rfl
    | app f ts =>
      have h₁ := Model.evalList_eq_map (kuModel x target bit) ρ ts
      have h₂ := Model.evalList_eq_map kuTagModel (fun v => (ρ v).1) ts
      change kuTagFn f ((Model.evalList (kuModel x target bit) ρ ts).map Prod.fst) = kuTagFn f (Model.evalList kuTagModel (fun v => (ρ v).1) ts)
      congr 1
      rw [h₁,h₂]
      let L : Term → kuTag × kuNum := fun t => (kuModel x target bit).eval ρ t
      let R : Term → kuTag := fun t => kuTagModel.eval (fun v => (ρ v).1) t
      change (ts.map L).map Prod.fst = ts.map R
      rw [List.map_map]
      apply List.map_congr_left
      intro u hu
      have hlt := List.sizeOf_lt_of_mem hu
      exact ih (sizeOf u) (by simp at hs; omega) u rfl

theorem kuPairProj : ∀ (a b : kuTerms), kuEE (kuFst (kpPair a.1 b.1)) a.1 ∧ kuEE (kuSnd (kpPair a.1 b.1)) b.1 := by
  intro a b
  let σ := Subst.ofList [(⟨"x.1",.msg⟩,a.1),(⟨"x.2",.msg⟩,b.1)]
  have hv : σ.wellSorted thy.sig := by
    apply Subst.wellSorted_ofList
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact ⟨a.2.2,a.2.1.1⟩
    · exact ⟨b.2.2,b.2.1.1⟩
  let e₁ : Equation := ⟨kuFst (kpPair (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)), .var ⟨"x.1",.msg⟩⟩
  let e₂ : Equation := ⟨kuSnd (kpPair (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)), .var ⟨"x.2",.msg⟩⟩
  have h₁ : e₁ ∈ thy.equations := by simp [thy,e₁,kuFst,kpPair]
  have h₂ : e₂ ∈ thy.equations := by simp [thy,e₂,kuSnd,kpPair]
  exact ⟨EqE.ax e₁ σ h₁ (kuEquationWS _ h₁).1 hv, EqE.ax e₂ σ h₂ (kuEquationWS _ h₂).1 hv⟩

theorem kuFreshValue : ∀ (σ : Subst), σ.valuation thy.sig → ∀ v, v.sort = .fresh → ∃ n, σ v = .const (.fresh n) := by
  intro σ h v hv
  have hg := h.1 v
  have hs := (h.2 v).2
  rw [hv] at hs
  cases ht : σ v with
  | const c => cases c <;> simp_all [TSort.subsort]
  | var v => simp_all
  | app f ts => simp_all [TSort.subsort]

theorem kuTagEquations : kuTagModel.Satisfies thy.equations := by
  intro e he ρ
  let σ := kuEnv ρ
  have hv := kuSubEnv ρ
  have hw := kuEquationWS e he
  have hs (t : Term) (ht : t.sort ≼ .msg) : (t.subst σ).sort ≼ .msg := by
    cases t with
    | const c => exact ht
    | app f a => rfl
    | var v => exact kuSubsortMsg _ _ (hv.2 v).2 ht
  let l : kuTerms := ⟨e.lhs.subst σ, ⟨hs _ hw.2.1, Term.ground_subst hv.1 _⟩, msrSubst_ws hv.2 _ hw.1.1⟩
  let r : kuTerms := ⟨e.rhs.subst σ, ⟨hs _ hw.2.2, Term.ground_subst hv.1 _⟩, msrSubst_ws hv.2 _ hw.1.2.1⟩
  have eq : kuClass l = kuClass r := Quotient.sound (EqE.ax _ σ he hw.1 hv.2)
  have heval := (kuTagFaithful l).trans (eq.trans (kuTagFaithful r).symm)
  let base : Var → kuTagModel.V := fun _ => kuClass kuDefault
  change kuTagModel.eval base (e.lhs.subst σ) = kuTagModel.eval base (e.rhs.subst σ) at heval
  rw [Model.eval_subst kuTagModel, Model.eval_subst kuTagModel] at heval
  have ht (n : String) : kuTagModel.eval base (σ ⟨n,.msg⟩) = ρ ⟨n,.msg⟩ := kuEnvVal ρ _ rfl
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;>
    dsimp only [Equation.lhs, Equation.rhs] at heval ⊢ <;>
    simpa only [Model.eval_app kuTagModel, Model.eval_var kuTagModel, List.map_cons, List.map_nil, ht] using heval

theorem kuMsgValue : ∀ (σ : Subst), σ.valuation thy.sig → ∀ v, v.sort ≼ .msg → (σ v) ∈ TSort.msg.dom ∧ (σ v).wellSorted thy.sig := by
  intro σ h v hv
  exact ⟨⟨kuSubsortMsg _ _ (h.2 v).2 hv,h.1 v⟩,(h.2 v).1⟩

def kuWallet (x p root q : Term) : Fact := ⟨⟨"Wallet",true,4⟩,[x,p,root,q]⟩
def kuOutput (x q p root : Term) : Fact := ⟨⟨"Output",false,4⟩,[x,q,p,root]⟩
def kuSignAct (x q m : Term) : Fact := ⟨⟨"KeySign",false,3⟩,[x,q,m]⟩
def kuCompAct (x : Term) : Fact := ⟨⟨"Compromise",false,1⟩,[x]⟩
def kuAcceptAct (q m : Term) : Fact := ⟨⟨"KeyPathAccept",false,2⟩,[q,m]⟩
def kuEqAct (a b : Term) : Fact := ⟨⟨"Eq",false,2⟩,[a,b]⟩
def kuVerifyL (s : Term) : Term := kpSm s kpG
def kuVerifyR (r q m : Term) : Term := kpPAdd r (kpSm (kpHash (kuChallenge r q m)) q)
def kuVerifyPacket (q m r s : Term) : Term := kpPair q (kpPair m (kpPair r s))
def kuSM (t : List (List Fact)) (f : Fact) : Prop := ∃ acts ∈ t, ∃ g ∈ acts, kuFE f g

def kuRulesGround (r : Rule) (σ : Subst) (a : List Fact) (S : List Fact) : Prop :=
  FactMultiset.EqE thy.equations thy.sig (r.subst σ).acts ↑a ∧
  ∀ p ∈ (r.subst σ).prems, ∃ f ∈ S, kuFE p f

def kuP (x : Term) : Term := kpSm x kpG
def kuRoot (sc : Term) : Term := kpHash (kpPair (kpPub "TapLeaf") sc)

theorem kuEvalApp : ∀ x target bit f ts, kuEval x target bit (.app f ts) = kuNumFn target bit f (ts.map kuTEval) (ts.map (kuEval x target bit)) := by
  intro x target bit f ts
  let ρ : Var → kuTag × kuNum := fun _ => (kuClass kuDefault, fun _ _ _ => 0)
  let ev : Term → kuTag × kuNum := fun t => (kuModel x target bit).eval ρ t
  have h := Model.evalList_eq_map (kuModel x target bit) ρ ts
  change kuNumFn target bit f ((Model.evalList (kuModel x target bit) ρ ts).map Prod.fst) ((Model.evalList (kuModel x target bit) ρ ts).map Prod.snd) = _
  rw [h]
  change kuNumFn target bit f ((ts.map ev).map Prod.fst) ((ts.map ev).map Prod.snd) = _
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact kuProjTag x target bit ρ t

theorem kuDepthChild : ∀ f ts t, t ∈ ts → kuDepth t + (if f.name = "h" then 1 else 0) ≤ kuDepth (.app f ts) := by
  intro f ts t ht
  rw [kuDepth]
  apply Nat.add_le_add_right
  have hh : kuDepth t ∈ ts.attach.map (fun t => kuDepth t.1) := List.mem_map.2 ⟨⟨t, ht⟩, List.mem_attach _ _, rfl⟩
  generalize ts.attach.map (fun t => kuDepth t.1) = xs at hh ⊢
  induction xs with
  | nil => simp at hh
  | cons u us ih =>
    simp only [List.mem_cons,List.foldr_cons] at hh ⊢
    rcases hh with h | h
    · omega
    · have := ih h; omega

theorem kuPairDom : ∀ (a b : kuTerms), (kpPair a.1 b.1) ∈ TSort.msg.dom ∧ (kpPair a.1 b.1).wellSorted thy.sig := by
  intro a b
  have ha := a.2.1
  have hb := b.2.1
  change a.1.sort ≼ .msg ∧ a.1.isGround at ha
  change b.1.sort ≼ .msg ∧ b.1.isGround at hb
  have ha' := a.2.2
  have hb' := b.2.2
  simp [thy] at ha' hb'
  simp [kpPair, TSort.dom, Term.wellSorted, thy, ha, hb, ha', hb']

theorem kuStepGround : ∀ {S S' acts : List Fact} {ri : Rule}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = (acts : Multiset Fact) → ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ kuRulesGround r σ acts S := by
  intro S S' acts ri hs ha
  have hprem := @LStep.mem_prem _ _ _ _ _ _ hs
  obtain ⟨_, ⟨r, hr, σ, hv, rfl⟩, _, he, _⟩ := hs
  refine ⟨r, hr, σ, hv, he, ?_, ?_⟩
  · rw [← ha]; exact he.2.2.1.symm
  · intro p hp
    obtain ⟨f,hf,hpf⟩ := he.2.1.symm.mem hp
    exact ⟨f, hprem hf, hpf⟩

theorem kuFstDom : ∀ a : kuTerms, (kuFst a.1) ∈ TSort.msg.dom ∧ (kuFst a.1).wellSorted thy.sig ∧ (kuSnd a.1) ∈ TSort.msg.dom ∧ (kuSnd a.1).wellSorted thy.sig := by
  intro a
  have ha := a.2.1
  change a.1.sort ≼ .msg ∧ a.1.isGround at ha
  have hw := a.2.2
  simp [thy] at hw
  simp [kuFst,kuSnd,TSort.dom, Term.wellSorted,thy,ha,hw]

theorem kuTagReflect : ∀ a b : kuTerms, kuTEval a.1 = kuTEval b.1 ↔ kuEE a.1 b.1 := by
  intro a b
  rw [kuTagFaithful a,kuTagFaithful b]
  exact ⟨fun h => @Quotient.exact _ kuSetoid a b h, fun h => @Quotient.sound _ kuSetoid a b h⟩

theorem kuRuleCases : ∀ {r : Rule}, r ∈ thy.protocol ∪ {freshRule} → r = rule_Create_output ∨ r = rule_Compromise ∨ r = rule_Key_path_sign ∨ r = rule_Script_path_reveal ∨ r = rule_Key_path_verify ∨ r = rule_Script_path_verify ∨ r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ (∃ f ∈ thy.sig.symbols, r = MD.fn f) ∨ r = freshRule := by
  intro r hr
  rcases hr with hr | hr
  · rcases Theory.mem_allRules.1 hr with hp|h|h|h|h|⟨f,hf,he⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      tauto
    · tauto
    · tauto
    · tauto
    · tauto
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨f,hf,he.symm⟩))))))))))
  · have hh : r = freshRule := hr
    tauto

theorem kuMinDepth : ∀ r : kuTerms, ∃ r' : kuTerms, kuEE r'.1 r.1 ∧ ∀ r'' : kuTerms, kuEE r''.1 r.1 → kuDepth r'.1 ≤ kuDepth r''.1 := by
  intro r
  have hf : ∀ n : Nat, (∃ t : kuTerms, kuEE t.1 r.1 ∧ kuDepth t.1 = n) → ∃ t : kuTerms, kuEE t.1 r.1 ∧ ∀ t' : kuTerms, kuEE t'.1 r.1 → kuDepth t.1 ≤ kuDepth t'.1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro ⟨t, ht, hdep⟩
      by_cases hh : ∃ t' : kuTerms, kuEE t'.1 r.1 ∧ kuDepth t'.1 < n
      · obtain ⟨u, hu, hlt⟩ := hh
        exact ih _ hlt ⟨u,hu,rfl⟩
      · refine ⟨t,ht,?_⟩
        intro u hu
        by_contra hn
        exact hh ⟨u,hu,by omega⟩
  exact hf _ ⟨r,.refl _,rfl⟩

theorem kuNumEquations : ∀ (x : String) (target : kuTag → Prop) (bit : Int) (e : Equation), e ∈ thy.equations → ∀ ρ : Var → (kuModel x target bit).V, ((kuModel x target bit).eval ρ e.lhs).2 = ((kuModel x target bit).eval ρ e.rhs).2 := by
  intro x target bit e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> funext i k j <;>
    dsimp only [Equation.lhs, Equation.rhs] <;>
    simp only [Model.eval_app, Model.eval_var, List.map_cons, List.map_nil] <;>
    change Var → kuTag × kuNum at ρ <;>
    simp [kuModel, kuNumFn, Int.add_assoc, Int.add_comm, Int.add_left_comm, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm, Int.mul_add, Int.add_mul]
  all_goals first | (rw [if_pos (by omega : (2*j)%2=0), show (2*j)/2=j by omega]) | (rw [if_neg (by omega : (2*j+1)%2≠0), show (2*j+1)/2=j by omega]) | (rw [show (2*j+1)/2=j by omega]) | (congr 2 <;> omega) | omega

theorem kuEvalPairSafe : ∀ x tg b a c, kuSafe (kuEval x tg b (kpPair a c)) ↔ kuSafe (kuEval x tg b a) ∧ kuSafe (kuEval x tg b c) := by
  intro x tg b a c
  rw [kpPair, kuEvalApp]
  constructor
  · intro h
    refine ⟨?_,?_⟩ <;> intro i hi j
    · have h' := h i hi (2*j)
      simpa [kuNumFn, show 2*j%2=0 by omega, show 2*j/2=j by omega] using h'
    · have h' := h i hi (2*j+1)
      simpa [kuNumFn, show (2*j+1)%2≠0 by omega, show (2*j+1)/2=j by omega] using h'
  · rintro ⟨ha,hc⟩
    apply kuNumClosed
    simp [ha,hc]

theorem kuDepthProject : ∀ t, kuDepth (kuFst t) = kuDepth t ∧ kuDepth (kuSnd t) = kuDepth t := by
  intro t
  simp [kuFst,kuSnd,kuDepth]

theorem kuModelSound : ∀ x target bit, (kuModel x target bit).Satisfies thy.equations := by
  intro x target bit e he ρ
  apply Prod.ext
  · exact (kuProjTag x target bit ρ _).trans ((kuTagEquations e he _).trans (kuProjTag x target bit ρ _).symm)
  · exact kuNumEquations x target bit e he ρ

theorem kuPairEq : ∀ a b c d : kuTerms, kuEE (kpPair a.1 b.1) (kpPair c.1 d.1) → kuEE a.1 c.1 ∧ kuEE b.1 d.1 := by
  intro a b c d h
  have hl := kuFstDom (⟨_,kuPairDom a b⟩ : kuTerms)
  have hr := kuFstDom (⟨_,kuPairDom c d⟩ : kuTerms)
  exact ⟨(kuPairProj a b).1.symm.trans ((EqE.app ⟨"fst",1⟩ (.cons h .nil) hl.2.1 hr.2.1).trans (kuPairProj c d).1), (kuPairProj a b).2.symm.trans ((EqE.app ⟨"snd",1⟩ (.cons h .nil) hl.2.2.2 hr.2.2.2).trans (kuPairProj c d).2)⟩

theorem kuSuccIn : ∀ {S S' : List Fact} {ri : Rule} {r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (r.subst σ) → ∀ f ∈ S', f ∈ S ∨ ∃ g ∈ (r.subst σ).concs, kuFE f g := by
  intro S S' ri r σ hs he f hf
  rcases hs.mem_succ hf with h|h
  · exact .inl h
  · exact .inr (he.2.2.2.mem h)

theorem kuConcsFr : ∀ {r : Rule}, r ∈ thy.protocol → ∀ c ∈ r.concs, c.symbol.name ≠ "Fr" := by
  intro r hr
  rcases kuRuleCases (Set.mem_union_left {freshRule} hr) with h|h|h|h|h|h|h|h|h|h|⟨f,hf,h⟩|h <;> subst r <;>
    try simp [rule_Create_output,rule_Compromise,rule_Key_path_sign,rule_Script_path_reveal,rule_Key_path_verify,rule_Script_path_verify,MD.out,MD.inn,MD.pub,MD.fresh,MD.fn,kFact]
  exfalso
  apply msrRules_noFr freshRule hr (.var ⟨"x",.fresh⟩)
  simp [freshRule]

theorem kuEvalSound : ∀ {t u : Term}, kuEE t u → ∀ x tg b, kuEval x tg b t = kuEval x tg b u := by
  intro t u h x tg b
  exact congrArg Prod.snd (Model.eval_sound (kuModelSound x tg b) _ h)

theorem kuFreshStep : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → (σ.valuation thy.sig) → ri.EqE thy.equations thy.sig (freshRule.subst σ) → (freshRule.subst σ ∈ gri thy.sig {freshRule} → ri = freshRule.subst σ) → ∃ n : String, ri.acts = 0 ∧ (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (.const (.fresh n))} := by
  intro S S' ri σ hs hv he hh
  have her := hh ⟨freshRule,rfl,σ,hv,rfl⟩
  obtain ⟨n,hn⟩ := kuFreshValue σ hv ⟨"x",.fresh⟩ rfl
  obtain ⟨_,_,_,_,_,hs',_,_⟩ := hs
  rw [her] at hs' ⊢
  refine ⟨n, rfl, ?_⟩
  simpa [freshRule,lfacts,Fact.subst,frFact,hn] using hs'

theorem kuNoFrStep : ∀ {r : Rule} {ri : Rule} {σ : Subst}, r ∈ thy.protocol → ri.EqE thy.equations thy.sig (r.subst σ) → ∀ g ∈ ri.concs, g.symbol.name ≠ "Fr" := by
  intro r ri σ hr he g hg hn
  obtain ⟨f,hf,hef⟩ := he.2.2.2.mem hg
  simp only [Rule.subst_concs,Multiset.mem_map] at hf
  obtain ⟨v,hv,rfl⟩ := hf
  apply kuConcsFr hr v hv
  exact (congrArg FactSymbol.name hef.1).symm.trans hn

theorem kuEvalOps : ∀ x tg b, (∀ a c, kuEval x tg b (kpSm a c) = fun i k j => kuEval x tg b a (i+1) k j * kuEval x tg b c i k j) ∧ (∀ a c, kuEval x tg b (kpSAdd a c) = fun i k j => kuEval x tg b a i k j + kuEval x tg b c i k j) ∧ (∀ a c, kuEval x tg b (kpPAdd a c) = fun i k j => kuEval x tg b a i k j + kuEval x tg b c i k j) ∧ (∀ a c, kuEval x tg b (kpMul a c) = fun i k j => kuEval x tg b a i k j * kuEval x tg b c i k j) ∧ (∀ a, kuEval x tg b (kpHash a) = fun _ _ _ => @ite Int (tg (kuTEval a)) (Classical.propDecidable _) b 0) ∧ kuEval x tg b kpG = fun _ _ _ => 1 := by
  classical
  intro x tg b
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> (try intro a c) <;> (try intro a) <;> simp [kpSm,kpSAdd,kpPAdd,kpMul,kpHash,kpG,kuEvalApp,kuNumFn]

theorem kuBitsDepth : ∀ x tg (d : Nat), (∀ t : kuTerms, tg (kuTEval t.1) → d ≤ kuDepth t.1) → ∀ u : kuTerms, kuDepth u.1 ≤ d → kuEval x tg 0 u.1 = kuEval x tg 1 u.1 := by
  intro x tg d h u
  induction hsize : sizeOf u.1 using Nat.strong_induction_on generalizing u with
  | h n ih =>
    intro hd
    obtain ⟨u,hu,hw⟩ := u
    cases u with
    | const c => rfl
    | var v => rfl
    | app f ts =>
      change sizeOf (.app f ts : Term) = n at hsize
      change kuDepth (.app f ts) ≤ d at hd
      change kuEval x tg 0 (.app f ts) = kuEval x tg 1 (.app f ts)
      rw [kuEvalApp,kuEvalApp]
      have hm : ts.map (kuEval x tg 0) = ts.map (kuEval x tg 1) := by
        apply List.map_congr_left
        intro t ht
        let v : kuTerms := ⟨t,kuTermArgs f ts hw hu.2 t ht⟩
        have hlt := List.sizeOf_lt_of_mem ht
        have hdt := kuDepthChild f ts t ht
        have hn : sizeOf t < n := by simp at hsize; omega
        have hv : kuDepth t ≤ d := by omega
        exact ih _ hn v rfl hv
      rw [hm]
      have hh : f.name ≠ "h" ∨ ¬ ∃ t ∈ ts.map kuTEval, tg t := by
        by_cases hf : f.name = "h"
        · right
          rintro ⟨t,ht,hg⟩
          obtain ⟨a,ha,rfl⟩ := List.mem_map.1 ht
          let v : kuTerms := ⟨a,kuTermArgs f ts hw hu.2 a ha⟩
          have h₁ := h v hg
          have h₂ := kuDepthChild f ts a ha
          rw [if_pos hf] at h₂
          change d ≤ kuDepth a at h₁
          omega
        · exact .inl hf
      unfold kuNumFn
      generalize ts.map (kuEval x tg 1) = as
      split <;> try rfl
      rename_i he
      have hn : ¬∃ t ∈ ts.map kuTEval, tg t := hh.resolve_left (fun h => h he)
      simp only [if_neg hn]

def kuTarget (r q m : Term) (t : kuTag) : Prop := t = kuTEval (kuChallenge r q m)
def kuSyn (a : Term) (n : String) : Prop := kuEE a (.const (.fresh n))
def kuHasOutput (tr : List (List Fact)) (n : String) : Prop := ∃ q p root, kuSM tr (kuOutput (.const (.fresh n)) q p root)
def kuStateWF (S : List Fact) : Prop := ∀ f ∈ S, (f.symbol.name = "Fr" → ∃ n, f = frFact (.const (.fresh n))) ∧ (f.symbol.name = "Wallet" → ∃ n sc, kuFE f (kuWallet (.const (.fresh n)) (kuP (.const (.fresh n))) (kuRoot sc) (kuPubkey (.const (.fresh n)) sc)))

theorem kuFreshRunAdd : ∀ {S S' acts : List Fact} {ri : Rule} {x : Term}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = (acts : Multiset Fact) → NewFresh ↑S ↑S' x → ∃ n, x = .const (.fresh n) ∧ acts = [] ∧ (S' : Multiset Fact) = (S : Multiset Fact) + {frFact x} := by
  intro S S' acts ri x hs ha hx
  have hst := hs
  obtain ⟨_,⟨r,hr,σ,hv,rfl⟩,_,he,hFr,_,_,_⟩ := hst
  rcases hr with hr | hr
  · exact (LStep.not_newFresh hs (kuNoFrStep hr he) x hx).elim
  · have hr' : r = freshRule := hr
    subst r
    obtain ⟨n,han,hsn⟩ := kuFreshStep hs hv he hFr
    rw [newFresh_iff,hsn,Multiset.add_comm,Multiset.add_sub_cancel_right] at hx
    have heq : frFact (.const (.fresh n)) = frFact x := Multiset.singleton_inj.1 hx
    have hxeq : x = .const (.fresh n) := by simpa [frFact] using heq.symm
    refine ⟨n,hxeq,?_,hxeq ▸ hsn⟩
    exact (Multiset.coe_eq_zero acts).1 (ha.symm.trans han)

theorem kuFreshRunStep : ∀ {S S' acts : List Fact} {ri : Rule}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = (acts : Multiset Fact) → (∀ x, ¬NewFresh ↑S ↑S' x) → ∃ r ∈ thy.protocol, ∃ σ : Subst, σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ kuRulesGround r σ acts S := by
  intro S S' acts ri hs ha hn
  have hp := @LStep.mem_prem _ _ _ _ _ _ hs
  have hh := hs
  obtain ⟨_,⟨r,hr,σ,hv,rfl⟩,_,he,hFr,_,_,_⟩ := hh
  rcases hr with hr | hr
  · refine ⟨r,hr,σ,hv,he,?_ ,?_⟩
    · rw [← ha]; exact he.2.2.1.symm
    · intro p hm
      obtain ⟨f,hf,hef⟩ := he.2.1.symm.mem hm
      exact ⟨f,hp hf,hef⟩
  · have hr' : r = freshRule := hr
    subst r
    obtain ⟨n,_,hns⟩ := kuFreshStep hs hv he hFr
    apply (hn (.const (.fresh n))).elim
    rw [newFresh_iff, hns, Multiset.add_comm, Multiset.add_sub_cancel_right]

theorem kuTargetDom : ∀ r q m : kuTerms, (kuChallenge r.1 q.1 m.1) ∈ TSort.msg.dom ∧ (kuChallenge r.1 q.1 m.1).wellSorted thy.sig := by
  intro r q m
  let p : kuTerms := ⟨kpPair q.1 m.1,kuPairDom q m⟩
  let rp : kuTerms := ⟨kpPair r.1 p.1,kuPairDom r p⟩
  exact kuPairDom ⟨kpPub "BIP0340/challenge",⟨rfl,rfl⟩,by simp [kpPub]⟩ rp

theorem kuProjEq : ∀ {a b : kuTerms}, kuEE a.1 b.1 → kuEE (kuFst a.1) (kuFst b.1) ∧ kuEE (kuSnd a.1) (kuSnd b.1) := by
  intro a b h
  have ha := kuFstDom a
  have hb := kuFstDom b
  exact ⟨EqE.app ⟨"fst",1⟩ (.cons h .nil) ha.2.1 hb.2.1,EqE.app ⟨"snd",1⟩ (.cons h .nil) ha.2.2.2 hb.2.2.2⟩

theorem kuSafePoint : ∀ x y tg bit, kuSafe (kuEval x tg bit (kuP (.const (.fresh y)))) := by
  intro x y tg bit i hi j
  obtain ⟨hs,_,_,_,_,hg⟩ := kuEvalOps x tg bit
  simp only [kuP,hs,hg,Int.mul_one]
  change (if y = x ∧ i+1=0 ∧ false=false then (1:Int) else 0) = (if y=x ∧ i+1=0 ∧ true=false then (1:Int) else 0)
  simp [show i+1 ≠ 0 by omega]

theorem kuRDepthBound : ∀ r q m : kuTerms, ∀ t : kuTerms, kuTarget r.1 q.1 m.1 (kuTEval t.1) → ∃ u : kuTerms, kuEE u.1 r.1 ∧ kuDepth u.1 = kuDepth t.1 := by
  intro r q m t ht
  let mq : kuTerms := ⟨kpPair q.1 m.1,kuPairDom q m⟩
  let rr : kuTerms := ⟨kpPair r.1 mq.1,kuPairDom r mq⟩
  let tg : kuTerms := ⟨kpPub "BIP0340/challenge",⟨rfl,rfl⟩,by simp [kpPub]⟩
  let tr : kuTerms := ⟨_,kuPairDom tg rr⟩
  have he : kuEE t.1 tr.1 := (kuTagReflect t tr).1 ht
  let t' : kuTerms := ⟨kuSnd t.1,(kuFstDom t).2.2⟩
  let u : kuTerms := ⟨kuFst t'.1,⟨(kuFstDom t').1,(kuFstDom t').2.1⟩⟩
  have he' := (kuProjEq he).2.trans (kuPairProj tg rr).2
  refine ⟨u,(kuProjEq he').1.trans (kuPairProj r mq).1,?_⟩
  exact (kuDepthProject t'.1).1.trans (kuDepthProject t.1).2

theorem kuSafePubkey : ∀ x y tg bit script, kuSafe (kuEval x tg bit (kuPubkey (.const (.fresh y)) script)) := by
  classical
  intro x y tg bit script i hi j
  obtain ⟨hs,_,hp,_,hh,hg⟩ := kuEvalOps x tg bit
  simp only [kuPubkey,hp,hs,hh,hg,Int.mul_one]
  have h := kuSafePoint x y tg bit i hi j
  simp only [kuP,hs,hg,Int.mul_one] at h
  rw [h]

theorem kuEvalPubkeyDiff : ∀ x y tg bit script, kuEval x tg bit (kuPubkey (.const (.fresh y)) script) (-1) false 0 - kuEval x tg bit (kuPubkey (.const (.fresh y)) script) (-1) true 0 = if y = x then 1 else 0 := by
  classical
  intro x y tg bit script
  obtain ⟨hsm,_,hpadd,_,hh,hG⟩ := kuEvalOps x tg bit
  simp only [kuPubkey,hpadd,hsm,hh,hG,Int.mul_one]
  change ((if y = x ∧ (0:Int) = 0 ∧ false = false then (1:Int) else 0) + _) - ((if y = x ∧ (0:Int) = 0 ∧ true = false then (1:Int) else 0) + _) = _
  simp

theorem kuActTransport : ∀ {r : Rule} {σ : Subst} {S acts : List Fact}, kuRulesGround r σ acts S → ∀ f ∈ (r.subst σ).acts, ∃ g ∈ acts, kuFE f g := by
  intro r σ S acts h f hf
  obtain ⟨g,hg,he⟩ := h.1.mem hf
  exact ⟨g,Multiset.mem_coe.1 hg,he⟩

theorem kuChallengeMatch : ∀ r q m r' q' m' : kuTerms, kuTarget r.1 q.1 m.1 (kuTEval (kuChallenge r'.1 q'.1 m'.1)) → kuEE q.1 q'.1 ∧ kuEE m.1 m'.1 := by
  intro r q m r' q' m' ht
  let p : kuTerms := ⟨_,kuPairDom q m⟩
  let p' : kuTerms := ⟨_,kuPairDom q' m'⟩
  let o : kuTerms := ⟨_,kuPairDom r p⟩
  let o' : kuTerms := ⟨_,kuPairDom r' p'⟩
  let l : kuTerms := ⟨kpPub "BIP0340/challenge",⟨rfl,rfl⟩,by simp [kpPub]⟩
  have he := (kuTagReflect ⟨_,kuPairDom l o⟩ ⟨_,kuPairDom l o'⟩).1 (Eq.symm ht)
  exact kuPairEq q m q' m' (kuPairEq r p r' p' (kuPairEq l o l o' he).2).2

def kuNetOK (x : String) (tg : kuTag → Prop) (f : Fact) : Prop :=
  (f.symbol.name = "In" ∨ f.symbol.name = "Out" ∨ f.symbol.name = "K") → ∀ t ∈ f.args, ∀ b : Int, kuSafe (kuEval x tg b t)

def kuCap (x : String) (S : List Fact) (ns : List Term) : Prop :=
  Multiset.count (frFact (.const (.fresh x))) (S : Multiset Fact) ≤ if Term.const (.fresh x) ∈ ns then 1 else 0

def kuActive (x : String) (S : List Fact) (tr : List (List Fact)) (ns : List Term) : Prop :=
  Term.const (.fresh x) ∉ ns ∨ frFact (.const (.fresh x)) ∈ S ∨ kuHasOutput tr x

def kuEqAll (tr : List (List Fact)) : Prop := ∀ a b : kuTerms, kuSM tr (kuEqAct a.1 b.1) → kuEE a.1 b.1

theorem kuRBits : ∀ x (r q m : kuTerms), kuEval x (kuTarget r.1 q.1 m.1) 0 r.1 = kuEval x (kuTarget r.1 q.1 m.1) 1 r.1 := by
  intro x r q m
  obtain ⟨r',hr',hm⟩ := kuMinDepth r
  have hh (t : kuTerms) (h : kuTarget r.1 q.1 m.1 (kuTEval t.1)) : kuDepth r'.1 ≤ kuDepth t.1 := by
    obtain ⟨u,hu,he⟩ := kuRDepthBound r q m t h
    rw [← he]
    exact hm u hu
  exact (kuEvalSound hr' x _ 0).symm.trans ((kuBitsDepth x _ _ hh r' le_rfl).trans (kuEvalSound hr' x _ 1))

theorem kuFreshDistinct : ∀ n n' : String, kuEE (.const (.fresh n)) (.const (.fresh n')) → n = n' := by
  intro n n' he
  by_contra hn
  have h := congrFun (congrFun (congrFun (kuEvalSound he n (fun _ => False) 0) 0) false) 0
  change (if n=n ∧ (0:Int)=0 ∧ false=false then (1:Int) else 0) = (if n'=n ∧ (0:Int)=0 ∧ false=false then (1:Int) else 0) at h
  simp [Ne.symm hn] at h

theorem kuNetTransport : ∀ x tg {f g : Fact}, kuFE f g → kuNetOK x tg f → kuNetOK x tg g := by
  intro x tg f g he hf hname t ht b
  have hname' : f.symbol.name = g.symbol.name := congrArg FactSymbol.name he.1
  obtain ⟨u,hu,hut⟩ := msrForall_match he.symm.2 t ht
  rw [kuEvalSound hut x tg b]
  exact hf (by simpa only [hname'] using hname) u hu b

theorem kuFactList : ∀ {s : FactSymbol} {a b : List Term}, List.Forall₂ kuEE a b → kuFE ⟨s,a⟩ ⟨s,b⟩ := by
  intro s a b h
  exact ⟨rfl,h⟩

theorem kuFreshSafe : ∀ x n tg b, n ≠ x → kuSafe (kuEval x tg b (.const (.fresh n))) := by
  intro x n tg b h i hi j
  change (if n=x ∧ i=0 ∧ false=false then (1:Int) else 0) = (if n=x ∧ i=0 ∧ true=false then (1:Int) else 0)
  simp [h]

theorem kuConsumed : ∀ {S S' : List Fact} {ri : Rule} {x : Term}, LStep thy.equations thy.sig thy.protocol S ri S' → (∀ g ∈ ri.concs, g.symbol.name ≠ "Fr") → frFact x ∈ ri.prems → Multiset.count (frFact x) (S : Multiset Fact) ≤ 1 → frFact x ∉ S' := by
  classical
  intro S S' ri x hs hc hp hcount hn
  have hl : frFact x ∈ lfacts ri.prems := Multiset.mem_filter.2 ⟨hp,rfl⟩
  have hz : Multiset.count (frFact x) ri.concs = 0 := Multiset.count_eq_zero.2 (fun h => hc _ h rfl)
  have hn' : 0 < Multiset.count (frFact x) (S' : Multiset Fact) := Multiset.count_pos.2 hn
  obtain ⟨_,_,_,_,_,he,_,_⟩ := hs
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at he
  rw [he,Multiset.count_add,Multiset.count_sub,hz] at hn'
  have ht := Multiset.count_pos.2 hl
  omega

abbrev kuRow := Rule × Subst

inductive kuLog : List Fact → List (List Fact) → List Term → List kuRow → Prop where
  | nil : kuLog [] [] [] []
  | step {S S' tr ns log ri} (r : Rule) (σ : Subst) (acts : List Fact) :
      kuLog S tr ns log →
      LStep thy.equations thy.sig thy.protocol S ri S' → r ∈ thy.protocol → σ.valuation thy.sig →
      ri.EqE thy.equations thy.sig (r.subst σ) → kuRulesGround r σ acts S →
      kuLog S' (tr ++ [acts]) ns (log ++ [(r,σ)])
  | fresh {S S' : List Fact} {tr ns log} (n : String) :
      kuLog S tr ns log → .const (.fresh n) ∉ ns →
      (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (.const (.fresh n))} →
      kuLog S' (tr ++ [[]]) (.const (.fresh n) :: ns) (log ++ [(freshRule, freshSubst n)])

def kuHasRow (log : List kuRow) (x : String) : Prop :=
  ∃ σ : Subst, (rule_Create_output,σ) ∈ log ∧ σ ⟨"x",.fresh⟩ = .const (.fresh x)

def kuLive (x : String) (S : List Fact) (ns : List Term) (log : List kuRow) : Prop :=
  Term.const (.fresh x) ∉ ns ∨ frFact (.const (.fresh x)) ∈ S ∨ kuHasRow log x

def kuVR (σ : Subst) : Term := σ ⟨"R",.msg⟩
def kuVQ (σ : Subst) : Term := σ ⟨"Q",.msg⟩
def kuVM (σ : Subst) : Term := σ ⟨"m",.msg⟩
def kuVS (σ : Subst) : Term := σ ⟨"s",.msg⟩
def kuVX (σ : Subst) : Term := σ ⟨"x",.msg⟩
def kuVP (σ : Subst) : Term := σ ⟨"P",.msg⟩
def kuVRoot (σ : Subst) : Term := σ ⟨"root",.msg⟩
def kuCK (σ : Subst) : Term := σ ⟨"x",.fresh⟩
def kuCS (σ : Subst) : Term := σ ⟨"script",.pub⟩
def kuSK (σ : Subst) : Term := σ ⟨"k",.fresh⟩
def kuSMes (σ : Subst) : Term := σ ⟨"m",.pub⟩

theorem kuLogOfRun : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∃ log, kuLog S tr ns log := by
  intro S tr ns h
  induction h with
  | nil => exact ⟨[],.nil⟩
  | step acts h hs ha hnf ih =>
    obtain ⟨log,hl⟩ := ih
    obtain ⟨r,hr,σ,hv,he,hg⟩ := kuFreshRunStep hs ha hnf
    exact ⟨_,kuLog.step r σ acts hl hs hr hv he hg⟩
  | fresh acts x h hs ha hx hns ih =>
    obtain ⟨log,hl⟩ := ih
    obtain ⟨n,rfl,rfl,hh⟩ := kuFreshRunAdd hs ha hx
    exact ⟨_,kuLog.fresh n hl hns hh⟩

theorem kuNetSingle : ∀ x tg sym t, (∀ b, kuSafe (kuEval x tg b t)) → kuNetOK x tg ⟨sym,[t]⟩ := by
  intro x tg s t h _ u hu b
  have he := List.mem_singleton.1 hu
  subst u
  exact h b

theorem kuLogActs : ∀ {S tr ns log}, kuLog S tr ns log → ∀ f, kuSM tr f ↔ ∃ r σ, (r,σ) ∈ log ∧ ∃ g ∈ (r.subst σ).acts, kuFE f g := by
  intro S tr ns log h f
  induction h with
  | nil => simp [kuSM]
  | step r σ acts h hs hr hv he hg ih =>
    constructor
    · rintro ⟨a,ha,g,hg',hf⟩
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha|rfl
      · obtain ⟨r',σ',hm,v,hv',hv⟩ := ih.1 ⟨a,ha,g,hg',hf⟩
        exact ⟨r',σ',List.mem_append_left _ hm,v,hv',hv⟩
      · obtain ⟨v,hv',hfv⟩ := hg.1.symm.mem (Multiset.mem_coe.2 hg')
        exact ⟨r,σ,List.mem_append_right _ (by simp),v,hv',hf.trans hfv⟩
    · rintro ⟨r',σ',hm,v,hv',hf⟩
      simp only [List.mem_append,List.mem_singleton] at hm
      rcases hm with hm|hm
      · obtain ⟨a,ha,g,hg',hh⟩ := ih.2 ⟨r',σ',hm,v,hv',hf⟩
        exact ⟨a,List.mem_append_left _ ha,g,hg',hh⟩
      · cases hm
        obtain ⟨g,hgm,hg'⟩ := kuActTransport hg _ hv'
        exact ⟨acts,List.mem_append_right _ (by simp),g,hgm,hf.trans hg'⟩
  | fresh n h hn he ih =>
    constructor
    · rintro ⟨a,ha,g,hg,hf⟩
      rcases List.mem_append.1 ha with ha|ha
      · obtain ⟨r,σ,hr,v,hv,hv'⟩ := ih.1 ⟨a,ha,g,hg,hf⟩
        exact ⟨r,σ,List.mem_append_left _ hr,v,hv,hv'⟩
      · simp_all
    · rintro ⟨r,σ,hr,v,hv,hv'⟩
      rcases List.mem_append.1 hr with hr|hr
      · obtain ⟨a,ha,g,hg,hf⟩ := ih.2 ⟨r,σ,hr,v,hv,hv'⟩
        exact ⟨a,List.mem_append_left _ ha,g,hg,hf⟩
      · have hh := List.mem_singleton.1 hr
        cases hh
        simp [freshRule] at hv

theorem kuLogRows : ∀ {S tr ns log}, kuLog S tr ns log → ∀ r σ, (r,σ) ∈ log → (r ∈ thy.protocol ∨ r = freshRule) ∧ σ.valuation thy.sig := by
  intro S tr ns log h
  induction h with
  | nil => simp
  | step r σ a h hs hr hv he hg ih =>
    intro ru su hm
    rcases List.mem_append.1 hm with hm|hm
    · exact ih ru su hm
    · cases List.mem_singleton.1 hm
      exact ⟨.inl hr,hv⟩
  | fresh n h hn he ih =>
    intro ru su hm
    rcases List.mem_append.1 hm with hm|hm
    · exact ih ru su hm
    · cases List.mem_singleton.1 hm
      exact ⟨.inr rfl,freshSubst_valuation n⟩

theorem kuConsumePrem : ∀ {S S' : List Fact} {ri : Rule} {r : Rule} {σ : Subst}, kuStateWF S → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (r.subst σ) → ∀ n : String, frFact (.const (.fresh n)) ∈ (r.subst σ).prems → frFact (.const (.fresh n)) ∈ ri.prems ∧ frFact (.const (.fresh n)) ∈ S := by
  intro S S' ri r σ hw hs he n hn
  obtain ⟨p,hp,hep⟩ := he.2.1.symm.mem hn
  have hm := hs.mem_prem hp
  have hname := (congrArg FactSymbol.name hep.1).symm
  obtain ⟨m,rfl⟩ := (hw p hm).1 hname
  have hh := hep.2
  simp only [frFact,Forall2.cons_iff,Forall2.nil_iff,and_true] at hh
  have heq := kuFreshDistinct n m hh
  subst m
  exact ⟨hp,hm⟩

theorem kuActsOrigin : ∀ {r : Rule} {σ : Subst} {g : Fact}, r ∈ thy.protocol ∪ {freshRule} → g ∈ (r.subst σ).acts → (g.symbol.name = "Output" → r = rule_Create_output) ∧ (g.symbol.name = "KeyPathAccept" → r = rule_Key_path_verify) := by
  intro r σ g hr hg
  rcases kuRuleCases hr with e|e|e|e|e|e|e|e|e|e|⟨u,hu,e⟩|e <;> subst r <;>
    simp [rule_Create_output,rule_Compromise,rule_Key_path_sign,rule_Script_path_reveal,rule_Key_path_verify,rule_Script_path_verify,MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,freshRule] at hg
  all_goals try (subst g; simp [Fact.subst,kFact])
  all_goals rcases hg with rfl|rfl <;> simp [Fact.subst]

theorem kuVerifyDom : ∀ {σ : Subst}, σ.valuation thy.sig → (kuVerifyL (kuVS σ) ∈ TSort.msg.dom ∧ (kuVerifyL (kuVS σ)).wellSorted thy.sig) ∧ (kuVerifyR (kuVR σ) (kuVQ σ) (kuVM σ) ∈ TSort.msg.dom ∧ (kuVerifyR (kuVR σ) (kuVQ σ) (kuVM σ)).wellSorted thy.sig) := by
  intro σ hv
  have hr := kuMsgValue σ hv ⟨"R",.msg⟩ rfl
  have hq := kuMsgValue σ hv ⟨"Q",.msg⟩ rfl
  have hm := kuMsgValue σ hv ⟨"m",.msg⟩ rfl
  have hs := kuMsgValue σ hv ⟨"s",.msg⟩ rfl
  simp [thy,TSort.dom] at hr hq hm hs
  simp [kuVerifyL,kuVerifyR,kuVR,kuVQ,kuVM,kuVS,kuChallenge,kpSm,kpG,kpPAdd,kpHash,kpPair,kpPub,Term.wellSorted,TSort.dom,thy,hr,hq,hm,hs]

theorem kuCreatePrem : ∀ σ n, kuCK σ = .const (.fresh n) → frFact (.const (.fresh n)) ∈ (rule_Create_output.subst σ).prems := by
  intro σ n hn
  simp [rule_Create_output,kuCK,Fact.subst,frFact] at hn ⊢
  exact hn.symm

theorem kuPlainCap : ∀ {S S' : List Fact} {ri : Rule}, LStep thy.equations thy.sig thy.protocol S ri S' → (∀ g ∈ ri.concs, g.symbol.name ≠ "Fr") → ∀ x, Multiset.count (frFact (.const (.fresh x))) (S' : Multiset Fact) ≤ Multiset.count (frFact (.const (.fresh x))) (S : Multiset Fact) := by
  classical
  intro S S' ri hs hc x
  let f := frFact (.const (.fresh x))
  have hz : Multiset.count f ri.concs = 0 := Multiset.count_eq_zero.2 (fun hf => hc _ hf rfl)
  obtain ⟨_,_,_,_,_,h₂,_,_⟩ := hs
  change Multiset.count f (S' : Multiset Fact) ≤ Multiset.count f (S : Multiset Fact)
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at h₂
  rw [h₂,Multiset.count_add,Multiset.count_sub,hz]
  omega

theorem kuLogWF : ∀ {S tr ns log}, kuLog S tr ns log → kuStateWF S := by
  intro S tr ns log h
  induction h with
  | nil => simp [kuStateWF]
  | fresh n h hn he ih =>
    intro f hf
    have hm := Multiset.mem_coe.2 hf
    rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm
    rcases hm with hm|rfl
    · exact ih _ (Multiset.mem_coe.1 hm)
    · simp [frFact]
  | step r σ a h hs hr hv he hg ih =>
    intro f hf
    rcases kuSuccIn hs he f hf with hm|⟨g,hgm,hef⟩
    · exact ih f hm
    have hsym := congrArg FactSymbol.name hef.1
    constructor
    · intro hn
      simp only [Rule.subst_concs,Multiset.mem_map] at hgm
      obtain ⟨v,hv,rfl⟩ := hgm
      exact (kuConcsFr hr v hv (hsym.symm.trans hn)).elim
    · intro hn
      rcases kuRuleCases (Set.mem_union_left {freshRule} hr) with e|e|e|e|e|e|e|e|e|e|⟨u,hu,e⟩|e <;> subst r
      all_goals simp [rule_Create_output,rule_Compromise,rule_Key_path_sign,rule_Script_path_reveal,rule_Key_path_verify,rule_Script_path_verify,MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,freshRule] at hgm
      all_goals try (subst g; simp [Fact.subst, kFact, frFact, hn] at hsym)
      rcases hgm with rfl|rfl
      · obtain ⟨n,hn'⟩ := kuFreshValue σ hv ⟨"x",.fresh⟩ rfl
        refine ⟨n,kuCS σ,?_⟩
        rw [← hn']
        exact hef
      · simp [Fact.subst,hn] at hsym

theorem kuLogOutput : ∀ {S tr ns log} {f : Fact}, kuLog S tr ns log → f.symbol.name = "Output" → kuSM tr f → ∃ n sc, kuHasRow log n ∧ kuFE f (kuOutput (.const (.fresh n)) (kuPubkey (.const (.fresh n)) sc) (kuP (.const (.fresh n))) (kuRoot sc)) := by
  intro S tr ns log f hl hn hf
  obtain ⟨r,σ,hm,g,hg,hfg⟩ := (kuLogActs hl f).1 hf
  obtain ⟨hr,hv⟩ := kuLogRows hl r σ hm
  have hr' : r ∈ thy.protocol ∪ {freshRule} := by rcases hr with hr|rfl <;> first | exact Set.mem_union_left _ hr | exact Set.mem_union_right _ rfl
  have ho := (kuActsOrigin hr' hg).1 ((congrArg FactSymbol.name hfg.1).symm.trans hn)
  subst r
  obtain ⟨n,he⟩ := kuFreshValue σ hv ⟨"x",.fresh⟩ rfl
  refine ⟨n,kuCS σ,⟨σ,hm,he⟩,?_⟩
  simp [rule_Create_output] at hg
  subst g
  rw [← he]
  exact hfg

theorem kuLogCap : ∀ {S tr ns log}, kuLog S tr ns log → ∀ x, kuCap x S ns := by
  intro S tr ns log h
  induction h with
  | nil => simp [kuCap]
  | step r σ a h hs hr hv he hg ih =>
    intro x
    exact (kuPlainCap hs (kuNoFrStep hr he) x).trans (ih x)
  | fresh n h hn he ih =>
    intro x
    have hh := ih x
    unfold kuCap at hh ⊢
    rw [he,Multiset.count_add,Multiset.count_singleton]
    by_cases h : x = n
    · subst x
      simp [hn] at hh ⊢
      omega
    · simp [frFact, h, Ne.symm h] at *
      exact hh

theorem kuLogAccept : ∀ {S tr ns log} {q m : Term}, kuLog S tr ns log → kuSM tr (kuAcceptAct q m) → ∃ σ : Subst, (rule_Key_path_verify,σ) ∈ log ∧ kuEE q (kuVQ σ) ∧ kuEE m (kuVM σ) ∧ kuSM tr (kuEqAct (kuVerifyL (kuVS σ)) (kuVerifyR (kuVR σ) (kuVQ σ) (kuVM σ))) := by
  intro S tr ns log q m hl hf
  obtain ⟨r,σ,hm,g,hg,hfg⟩ := (kuLogActs hl _).1 hf
  obtain ⟨hr,hv⟩ := kuLogRows hl r σ hm
  have hr' : r ∈ thy.protocol ∪ {freshRule} := by rcases hr with hr|rfl <;> first | exact Set.mem_union_left _ hr | exact Set.mem_union_right _ rfl
  have ho := (kuActsOrigin hr' hg).2 (congrArg FactSymbol.name hfg.1).symm
  subst r
  simp [rule_Key_path_verify] at hg
  rcases hg with rfl|rfl
  · have h := congrArg FactSymbol.name hfg.1
    simp [kuAcceptAct] at h
  · have he := hfg.2
    change List.Forall₂ kuEE [q,m] [kuVQ σ,kuVM σ] at he
    simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at he
    refine ⟨σ,hm,he.1,he.2,(kuLogActs hl _).2 ⟨rule_Key_path_verify,σ,hm,_,?_,Fact.EqE.refl _ _ _⟩⟩
    simp [rule_Key_path_verify]
    left
    rfl

theorem kuNoCheck : ∀ x script (r q m s : kuTerms), kuEE q.1 (kuPubkey (.const (.fresh x)) script) → kuEE (kuVerifyL s.1) (kuVerifyR r.1 q.1 m.1) → (∀ b : Int, kuSafe (kuEval x (kuTarget r.1 q.1 m.1) b s.1)) → False := by
  classical
  intro x script r q m s hq he hs
  let tg := kuTarget r.1 q.1 m.1
  have hg : tg (kuTEval (kuChallenge r.1 q.1 m.1)) := rfl
  have hdiff (b : Int) : kuEval x tg b q.1 (-1) false 0 - kuEval x tg b q.1 (-1) true 0 = 1 := by
    rw [kuEvalSound hq x tg b]
    simpa using kuEvalPubkeyDiff x x tg b script
  have hb (b : Int) : kuEval x tg b r.1 (-1) false 0 + b * kuEval x tg b q.1 (-1) false 0 = kuEval x tg b r.1 (-1) true 0 + b * kuEval x tg b q.1 (-1) true 0 := by
    have he' := kuEvalSound he x tg b
    obtain ⟨hsm,_,hpadd,_,hh,hG⟩ := kuEvalOps x tg b
    simp only [kuVerifyL,kuVerifyR,hsm,hpadd,hh,hG,if_pos hg,Int.mul_one] at he'
    have hfalse := congrFun (congrFun (congrFun he' (-1)) false) 0
    have htrue := congrFun (congrFun (congrFun he' (-1)) true) 0
    change kuEval x tg b s.1 0 false 0 = _ at hfalse
    change kuEval x tg b s.1 0 true 0 = _ at htrue
    exact hfalse.symm.trans ((hs b 0 (by decide) 0).trans htrue)
  have h0 := hb 0
  have h1 := hb 1
  have ht := kuRBits x r q m
  change kuEval x tg 0 r.1 = kuEval x tg 1 r.1 at ht
  rw [ht] at h0
  simp at h0 h1
  have hh := hdiff 1
  omega

theorem kuPubValue : ∀ (σ : Subst), σ.valuation thy.sig → ∀ v, v.sort = .pub → ∃ n, σ v = .const (.pub n) := by
  intro σ h v hv
  have hg := h.1 v
  have hs := (h.2 v).2
  rw [hv] at hs
  cases ht : σ v with
  | const c => cases c <;> simp_all [TSort.subsort]
  | var v => simp_all
  | app f ts => simp_all [TSort.subsort]

theorem kuPremNet : ∀ {r : Rule} {σ : Subst} {S acts : List Fact}, kuRulesGround r σ acts S → ∀ x tg, (∀ f ∈ S, kuNetOK x tg f) → ∀ g ∈ (r.subst σ).prems, kuNetOK x tg g := by
  intro r σ S acts hg x tg h g hm
  obtain ⟨f,hf,he⟩ := hg.2 g hm
  exact kuNetTransport x tg he.symm (h f hf)

theorem kuWalletPrem : ∀ {r : Rule} {σ : Subst} {S acts : List Fact}, kuStateWF S → kuRulesGround r σ acts S → kuWallet (kuVX σ) (kuVP σ) (kuVRoot σ) (kuVQ σ) ∈ (r.subst σ).prems → ∃ n sc, kuEE (kuVX σ) (.const (.fresh n)) ∧ kuEE (kuVP σ) (kuP (.const (.fresh n))) ∧ kuEE (kuVRoot σ) (kuRoot sc) ∧ kuEE (kuVQ σ) (kuPubkey (.const (.fresh n)) sc) := by
  intro r σ S acts hw hg hp
  obtain ⟨f,hf,he⟩ := hg.2 _ hp
  obtain ⟨n,sc,he'⟩ := (hw f hf).2 (congrArg FactSymbol.name he.1).symm
  have hh := (he.trans he').2
  simp only [kuWallet,Forall2.cons_iff,Forall2.nil_iff,and_true] at hh
  exact ⟨n,sc,hh⟩

theorem kuHashSafe : ∀ x t tg b, kuSafe (kuEval x tg b (kpHash t)) := by
  intro x t tg b i hi j
  rw [(kuEvalOps x tg b).2.2.2.2.1]

theorem kuPubSafe : ∀ x y tg b, kuSafe (kuEval x tg b (.const (.pub y))) := by
  intro x y tg b i hi j
  rfl

theorem kuActAppend : ∀ {r : Rule} {σ : Subst} {S acts tr : List Fact} {pre : List (List Fact)}, kuRulesGround r σ acts S → ∀ {a f}, a ∈ (r.subst σ).acts → kuFE f a → kuSM (pre ++ [acts]) f := by
  intro r σ S acts tr pre h a f ha he
  obtain ⟨g,hg,hef⟩ := kuActTransport h a ha
  exact ⟨acts,List.mem_append_right _ (by simp),g,hg,he.trans hef⟩

theorem kuSafeSig : ∀ x n tg bit a p root q m, n ≠ x → (kuSafe (kuEval x tg bit a) ∨ ¬ tg (kuTEval (kuChallenge (kpSm (.const (.fresh n)) kpG) q m))) → kuSafe (kuEval x tg bit q) → kuSafe (kuEval x tg bit m) → kuSafe (kuEval x tg bit (kuSig a p root q m (.const (.fresh n)))) := by
  classical
  intro x n tg bit a p root q m hn ha hq hm
  simp only [kuSig,kuEvalPairSafe,hq,hm,true_and]
  refine ⟨kuSafePoint x n tg bit,?_⟩
  obtain ⟨_,hadd,_,hmul,hh,_⟩ := kuEvalOps x tg bit
  intro i hi j
  simp only [hadd,hmul,hh]
  have hn' := kuFreshSafe x n tg bit hn i hi j
  rw [hn']
  rcases ha with h | h
  · rw [h i hi j]
  · simp [h]

theorem kuSmDom : ∀ a : kuTerms, (kpSm a.1 kpG) ∈ TSort.msg.dom ∧ (kpSm a.1 kpG).wellSorted thy.sig := by
  intro a
  have ha := a.2
  simp [thy,TSort.dom] at ha
  simp [kpSm,kpG,TSort.dom,Term.wellSorted,thy,ha]

theorem kuLiveStep : ∀ {S S' : List Fact} {tr ns log ri r σ}, kuLog S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → r ∈ thy.protocol → ri.EqE thy.equations thy.sig (r.subst σ) → ∀ x, kuLive x S' ns (log ++ [(r,σ)]) → kuLive x S ns log := by
  intro S S' tr ns log ri r σ h hs hr he x hh
  rcases hh with hh|hh|⟨σ',hm,hx⟩
  · exact .inl hh
  · exact .inr (.inl ((hs.mem_succ hh).resolve_right (fun hh' => kuNoFrStep hr he _ hh' rfl)))
  · rcases List.mem_append.1 hm with hm|hm
    · exact .inr (.inr ⟨σ',hm,hx⟩)
    · have h := kuLogWF h
      cases List.mem_singleton.1 hm
      exact .inr (.inl (kuConsumePrem h hs he x (kuCreatePrem _ _ hx)).2)

theorem kuLiveFresh : ∀ {S S' : List Fact} {ns : List Term} {log : List kuRow} {n : String}, Term.const (.fresh n) ∉ ns → (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (.const (.fresh n))} → ∀ x, kuLive x S' (.const (.fresh n) :: ns) (log ++ [(freshRule, freshSubst n)]) → kuLive x S ns log := by
  intro S S' ns log n hn he x h
  rcases h with h|h|⟨σ,hm,hx⟩
  · exact .inl (fun hm => h (List.mem_cons_of_mem _ hm))
  · have hm := Multiset.mem_coe.2 h
    rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm
    rcases hm with hm|hm
    · exact .inr (.inl (Multiset.mem_coe.1 hm))
    · have heq : x = n := by simpa [frFact] using hm
      exact .inl (heq ▸ hn)
  · rcases List.mem_append.1 hm with hm|hm
    · exact .inr (.inr ⟨σ,hm,hx⟩)
    · have hh := congrArg (Rule.name ∘ Prod.fst) (List.mem_singleton.1 hm)
      simp [rule_Create_output,freshRule,Function.comp_def] at hh

theorem kuCompOK : ∀ {σ : Subst} {S a : List Fact} {tr : List (List Fact)}, kuStateWF S → kuRulesGround rule_Compromise σ a S → ∀ x tg, ¬ kuSM (tr ++ [a]) (kuCompAct (.const (.fresh x))) → ∀ b, kuSafe (kuEval x tg b (kuVX σ)) := by
  intro σ S a tr hw hg x tg hno b
  obtain ⟨y,sc,hx,hp,hr,hq⟩ := kuWalletPrem hw hg (by simp [rule_Compromise,kuWallet,kuVX,kuVP,kuVRoot,kuVQ,Fact.subst])
  have hne : y ≠ x := by
    intro he
    subst y
    apply hno
    apply kuActAppend (tr := []) hg (a := kuCompAct (kuVX σ))
    · simp [rule_Compromise]; rfl
    · exact kuFactList (.cons hx.symm .nil)
  rw [kuEvalSound hx x tg b]
  exact kuFreshSafe x y tg b hne

theorem kuLogResource : ∀ {S tr ns log}, kuLog S tr ns log → ∀ x : String, kuHasRow log x → Term.const (.fresh x) ∈ ns ∧ frFact (.const (.fresh x)) ∉ S := by
  intro S tr ns log h
  induction h with
  | nil => simp [kuHasRow]
  | @step S S' tr ns log ri r σ a h hs hr hv he hg ih =>
    intro x hx
    have hnfr := kuNoFrStep hr he
    obtain ⟨σ',hm,hx⟩ := hx
    rcases List.mem_append.1 hm with hm|hm
    · obtain ⟨hn,hf⟩ := ih x ⟨σ',hm,hx⟩
      refine ⟨hn,fun hf' => hf ?_⟩
      exact (hs.mem_succ hf').resolve_right (fun hm => hnfr _ hm rfl)
    · cases List.mem_singleton.1 hm
      obtain ⟨hp,hf⟩ := kuConsumePrem (kuLogWF h) hs he x (kuCreatePrem _ _ hx)
      have hc := kuLogCap h x
      unfold kuCap at hc
      have hpos := Multiset.count_pos.2 (Multiset.mem_coe.2 hf)
      by_cases hn : Term.const (.fresh x) ∈ ns
      · exact ⟨hn,kuConsumed hs hnfr hp (by simpa [hn] using hc)⟩
      · rw [if_neg hn] at hc
        omega
  | fresh n h hn he ih =>
    intro x hx
    obtain ⟨σ,hm,hx⟩ := hx
    rcases List.mem_append.1 hm with hm|hm
    · obtain ⟨hns,hfr⟩ := ih x ⟨σ,hm,hx⟩
      refine ⟨List.mem_cons_of_mem _ hns,?_⟩
      intro hf
      have hm := Multiset.mem_coe.2 hf
      rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm
      rcases hm with hm|hm
      · exact hfr (Multiset.mem_coe.1 hm)
      · have eq : x = n := by simpa [frFact] using hm
        exact hn (eq ▸ hns)
    · have hh := congrArg (Rule.name ∘ Prod.fst) (List.mem_singleton.1 hm)
      simp [rule_Create_output,freshRule,Function.comp_def] at hh

theorem kuRevealOK : ∀ {σ : Subst} {S a : List Fact}, kuStateWF S → kuRulesGround rule_Script_path_reveal σ a S → ∀ x tg b, kuSafe (kuEval x tg b (kpPair (kuVQ σ) (kpPair (kuVP σ) (kuVRoot σ)))) := by
  intro σ S a hw hg x tg b
  obtain ⟨y,sc,hx,hp,hr,hq⟩ := kuWalletPrem hw hg (by simp [rule_Script_path_reveal,kuWallet,kuVX,kuVP,kuVRoot,kuVQ,Fact.subst])
  simp only [kuEvalPairSafe,kuEvalSound hq x tg b,kuEvalSound hp x tg b,kuEvalSound hr x tg b]
  exact ⟨kuSafePubkey x y tg b sc,kuSafePoint x y tg b,kuHashSafe x _ tg b⟩

theorem kuSignOK : ∀ {σ : Subst} {S a : List Fact} {tr : List (List Fact)}, σ.valuation thy.sig → kuStateWF S → kuRulesGround rule_Key_path_sign σ a S → ∀ x (r q m : kuTerms) n, kuSK σ = .const (.fresh n) → n ≠ x → ¬ kuSM (tr ++ [a]) (kuSignAct (.const (.fresh x)) q.1 m.1) → ∀ b, kuSafe (kuEval x (kuTarget r.1 q.1 m.1) b (kuSig (kuVX σ) (kuVP σ) (kuVRoot σ) (kuVQ σ) (kuSMes σ) (kuSK σ))) := by
  intro σ S a tr hv hw hg x r q m n hn hnx hno b
  obtain ⟨y,sc,hx,hp,hr,hq⟩ := kuWalletPrem hw hg (by simp [rule_Key_path_sign,kuWallet,kuVX,kuVP,kuVRoot,kuVQ,Fact.subst])
  let tg := kuTarget r.1 q.1 m.1
  rw [hn]
  apply kuSafeSig x n tg b _ _ _ _ _ hnx
  · by_cases hy : y = x
    · right
      intro ht
      let hrd : kuTerms := ⟨kpSm (.const (.fresh n)) kpG, kuSmDom ⟨.const (.fresh n),⟨rfl,rfl⟩,by simp⟩⟩
      let q' : kuTerms := ⟨kuVQ σ,kuMsgValue σ hv ⟨"Q",.msg⟩ rfl⟩
      let m' : kuTerms := ⟨kuSMes σ,kuMsgValue σ hv ⟨"m",.pub⟩ rfl⟩
      obtain ⟨hq',hm'⟩ := kuChallengeMatch r q m hrd q' m' ht
      subst y
      apply hno
      apply kuActAppend (tr := []) hg (a := kuSignAct (kuVX σ) (kuVQ σ) (kuSMes σ))
      · exact (by simp [rule_Key_path_sign]; rfl)
      · exact kuFactList (.cons hx.symm (.cons hq' (.cons hm' .nil)))
    · left
      rw [kuEvalSound hx x tg b]
      exact kuFreshSafe x y tg b hy
  · rw [kuEvalSound hq x tg b]
    exact kuSafePubkey x y tg b sc
  · obtain ⟨nm,hm⟩ := kuPubValue σ hv ⟨"m",.pub⟩ rfl
    change kuSMes σ = _ at hm
    rw [hm]
    exact kuPubSafe x nm tg b

theorem kuFnSafe : ∀ {σ : Subst} {S a : List Fact} {f : FunctionSymbol}, kuRulesGround (MD.fn f) σ a S → ∀ x tg, (∀ g ∈ S, kuNetOK x tg g) → ∀ b, kuSafe (kuEval x tg b (.app f ((MD.args f.arity).map (Term.subst σ)))) := by
  intro σ S a f hg x tg h b
  rw [kuEvalApp]
  apply kuNumClosed
  intro a' ha'
  obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ha'
  obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hu
  have hh : (kFact v).subst σ ∈ ((MD.fn f).subst σ).prems := by
    simp only [MD.fn,Rule.subst_prems,Multiset.mem_map,Multiset.mem_coe]
    exact ⟨kFact v,List.mem_map_of_mem hv,rfl⟩
  exact kuPremNet hg x tg h _ hh (.inr (.inr rfl)) _ (by simp [Fact.subst,kFact]) b

theorem kuLiveNonce : ∀ {S S' : List Fact} {tr ns log ri r σ}, kuLog S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → r ∈ thy.protocol → ri.EqE thy.equations thy.sig (r.subst σ) → ∀ x, kuLive x S' ns (log ++ [(r,σ)]) → r ≠ rule_Create_output → frFact (.const (.fresh x)) ∉ (r.subst σ).prems := by
  intro S S' tr ns log ri r σ hl hs hr he x hLive hne hp
  obtain ⟨hp',hm⟩ := kuConsumePrem (kuLogWF hl) hs he x hp
  have hc := kuLogCap hl x
  have hpos := Multiset.count_pos.2 (Multiset.mem_coe.2 hm)
  unfold kuCap at hc
  have hns : Term.const (.fresh x) ∈ ns := by
    by_contra hn
    rw [if_neg hn] at hc
    omega
  have hnone := kuConsumed hs (kuNoFrStep hr he) hp' (by simpa [hns] using hc)
  rcases hLive with h|h|⟨σ',hm',hx⟩
  · exact h hns
  · exact hnone h
  · rcases List.mem_append.1 hm' with hh|hh
    · exact (kuLogResource hl x ⟨σ',hh,hx⟩).2 hm
    · exact hne (congrArg Prod.fst (List.mem_singleton.1 hh)).symm

theorem kuVerifySafe : ∀ {σ : Subst} {S a : List Fact}, kuRulesGround rule_Key_path_verify σ a S → ∀ x tg, (∀ f ∈ S, kuNetOK x tg f) → ∀ b, kuSafe (kuEval x tg b (kuVS σ)) := by
  intro σ S a hg x tg h b
  let p := kuVerifyPacket (kuVQ σ) (kuVM σ) (kuVR σ) (kuVS σ)
  have hp : kpIn p ∈ (rule_Key_path_verify.subst σ).prems := by simp [rule_Key_path_verify]; rfl
  have hh := kuPremNet hg x tg h (kpIn p) hp (.inl rfl) p (by simp [kpIn]) b
  exact ((kuEvalPairSafe _ _ _ _ _).1 (((kuEvalPairSafe _ _ _ _ _).1 (((kuEvalPairSafe _ _ _ _ _).1 hh).2)).2)).2

theorem kuSMMono : ∀ {tr tr' : List (List Fact)} {f g}, kuFE f g → kuSM tr g → kuSM (tr ++ tr') f := by
  intro tr tr' f g he h
  obtain ⟨a,ha,v,hv,hgv⟩ := h
  exact ⟨a,List.mem_append_left _ ha,v,hv,he.trans hgv⟩

theorem kuSatSM : ∀ {tr : List (List Fact)} {f : Fact} {i : String} {θ : Valuation thy.sig}, (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists tr) θ → kuSM tr (f.subst θ.1) := by
  intro tr f i θ h
  obtain ⟨n,_,a,ha,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
  exact ⟨a,List.mem_of_getElem? ha,g,hg,he⟩

theorem kuEqAdmissible : ∀ tr : List (List Fact), thy.Admissible (Trace.ofLists tr) → kuEqAll tr := by
  intro tr ha t u ht
  obtain ⟨acts,hm,g,hg,he⟩ := ht
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.1 hm
  have h := ha restriction_equality (by simp [thy])
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  let i : Dom thy.sig .temp := ⟨tp (n+1),⟨_,rfl⟩,by simp [tp]⟩
  change ∀ θ, restriction_equality.sat _ _ _ θ at h
  specialize h θ
  simp only [restriction_equality,Formula.sat] at h
  apply h t u i
  apply (Formula.sat_act _ _ _ _ _ _).2
  exact ⟨n,rfl,acts,hn,g,hg,he⟩

theorem kuSMRel : ∀ {tr : List (List Fact)} {f g}, kuFE f g → kuSM tr g → kuSM tr f := by
  intro tr f g h h'
  obtain ⟨a,ha,v,hv,he⟩ := h'
  exact ⟨a,ha,v,hv,h.trans he⟩

theorem kuSMAts : ∀ {tr : List (List Fact)} {f g : Fact} {θ : Valuation thy.sig} {i : String}, (∀ u : Dom thy.sig .temp, f.subst (θ.upd ⟨i,.temp⟩ u).1 = g) → kuSM tr g → ∃ u : Dom thy.sig .temp, (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists tr) (θ.upd ⟨i,.temp⟩ u) := by
  intro tr f g θ i h hh
  obtain ⟨a,ha,v,hv,he⟩ := hh
  obtain ⟨n,hn⟩ := List.mem_iff_getElem?.1 ha
  let u : Dom thy.sig .temp := ⟨tp (n+1),⟨_,rfl⟩,by simp [tp]⟩
  refine ⟨u,(Formula.sat_act _ _ _ _ _ _).2 ⟨n,by simp [u],a,hn,v,hv,?_⟩⟩
  rw [h]
  exact he

theorem kuConcsSafe : ∀ {S : List Fact} {tr : List (List Fact)} {a : List Fact} {ru : Rule} {σ : Subst}, ru ∈ thy.protocol → σ.valuation thy.sig → kuRulesGround ru σ a S → kuStateWF S → ∀ x (r q m : kuTerms), (∀ f ∈ S, kuNetOK x (kuTarget r.1 q.1 m.1) f) → (ru ≠ rule_Create_output → frFact (.const (.fresh x)) ∉ (ru.subst σ).prems) → ¬ kuSM (tr ++ [a]) (kuCompAct (.const (.fresh x))) → ¬ kuSM (tr ++ [a]) (kuSignAct (.const (.fresh x)) q.1 m.1) → ∀ f ∈ (ru.subst σ).concs, kuNetOK x (kuTarget r.1 q.1 m.1) f := by
  intro S tr a ru σ hru hv hg hw x r q m hsafe hnonce hnc hns f hf
  let tg := kuTarget r.1 q.1 m.1
  rcases kuRuleCases (Set.mem_union_left {freshRule} hru) with e|e|e|e|e|e|e|e|e|e|⟨u,hu,e⟩|e <;> subst ru <;>
    simp [rule_Create_output,rule_Compromise,rule_Key_path_sign,rule_Script_path_reveal,rule_Key_path_verify,rule_Script_path_verify,MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,freshRule] at hf
  · rcases hf with rfl|rfl
    · simp [kuNetOK,Fact.subst]
    · obtain ⟨y,hy⟩ := kuFreshValue σ hv ⟨"x",.fresh⟩ rfl
      change kuNetOK x tg (kpOut (kuPubkey (kuCK σ) (kuCS σ)))
      change kuCK σ = _ at hy
      rw [hy]
      exact kuNetSingle _ _ _ _ (fun b => kuSafePubkey x y tg b _)
  · subst f
    exact kuNetSingle _ _ _ _ (kuCompOK (tr := tr) hw hg x tg hnc)
  · subst f
    obtain ⟨n,hn⟩ := kuFreshValue σ hv ⟨"k",.fresh⟩ rfl
    have hn' : kuSK σ = .const (.fresh n) := hn
    have hnx : n ≠ x := by
      rintro rfl
      apply hnonce (by intro h; have hh := congrArg Rule.name h; simp [rule_Key_path_sign,rule_Create_output] at hh)
      simp [rule_Key_path_sign,Fact.subst,frFact,hn]
    exact kuNetSingle _ _ _ _ (kuSignOK hv hw hg x r q m n hn' hnx hns)
  · subst f
    exact kuNetSingle _ _ _ _ (kuRevealOK hw hg x tg)
  · subst f
    let u := σ ⟨"x.0",.msg⟩
    have he : kpOut u ∈ (MD.out.subst σ).prems := by simp [MD.out]; rfl
    apply kuNetSingle x tg _ u
    exact fun b => kuPremNet hg x tg hsafe _ he (.inr (.inl rfl)) u (by simp [kpOut]) b
  · subst f
    let u := σ ⟨"x.0",.msg⟩
    have he : kFact u ∈ (MD.inn.subst σ).prems := by simp [MD.inn]; rfl
    apply kuNetSingle x tg _ u
    exact fun b => kuPremNet hg x tg hsafe _ he (.inr (.inr rfl)) u (by simp [kFact]) b
  · subst f
    obtain ⟨n,hn⟩ := kuFreshValue σ hv ⟨"x.0",.fresh⟩ rfl
    have hnx : n ≠ x := by
      rintro rfl
      apply hnonce (by intro h; have hh := congrArg Rule.name h; simp [MD.fresh,rule_Create_output] at hh)
      simp only [MD.fresh, Rule.subst_prems,Multiset.map_singleton,Multiset.mem_singleton]
      change frFact (.const (.fresh n)) = frFact (σ ⟨"x.0",.fresh⟩)
      rw [hn]
    change kuNetOK x tg (kFact (σ ⟨"x.0",.fresh⟩))
    rw [hn]
    exact kuNetSingle _ _ _ _ (fun b => kuFreshSafe x n tg b hnx)
  · subst f
    obtain ⟨n,hn⟩ := kuPubValue σ hv ⟨"x.0",.pub⟩ rfl
    change kuNetOK x tg (kFact (σ ⟨"x.0",.pub⟩))
    rw [hn]
    exact kuNetSingle _ _ _ _ (fun b => kuPubSafe x n tg b)
  · subst f
    change kuNetOK x tg (kFact ((Term.app u (MD.args u.arity)).subst σ))
    rw [Term.subst_app']
    exact kuNetSingle _ _ _ _ (kuFnSafe hg x tg hsafe)
  · subst f
    simp [kuNetOK,frFact]

theorem kuSafeRun : ∀ {S tr ns log}, kuLog S tr ns log → ∀ x (r q m : kuTerms), ¬ kuSM tr (kuCompAct (.const (.fresh x))) → ¬ kuSM tr (kuSignAct (.const (.fresh x)) q.1 m.1) → kuLive x S ns log → (∀ f ∈ S, kuNetOK x (kuTarget r.1 q.1 m.1) f) ∧ ∀ σ : Subst, (rule_Key_path_verify,σ) ∈ log → ∀ b, kuSafe (kuEval x (kuTarget r.1 q.1 m.1) b (kuVS σ)) := by
  intro S tr ns log h x r q m
  let tg := kuTarget r.1 q.1 m.1
  induction h with
  | nil => simp
  | step ru σ a h hs hr hv he hg ih =>
    intro hc hk hl
    obtain ⟨hnet,hvs⟩ := ih (fun hp => hc (kuSMMono (Fact.EqE.refl _ _ _) hp)) (fun hp => hk (kuSMMono (Fact.EqE.refl _ _ _) hp)) (kuLiveStep h hs hr he x hl)
    constructor
    · intro f hf
      rcases kuSuccIn hs he f hf with hf|⟨g,hg',hef⟩
      · exact hnet f hf
      · exact kuNetTransport x tg hef.symm (kuConcsSafe hr hv hg (kuLogWF h) x r q m hnet (kuLiveNonce h hs hr he x hl) hc hk _ hg')
    · intro σ' hm
      rcases List.mem_append.1 hm with hm|hm
      · exact hvs σ' hm
      · cases List.mem_singleton.1 hm
        exact kuVerifySafe hg x tg hnet
  | fresh n h hn he ih =>
    intro hc hk hl
    obtain ⟨hnet,hvs⟩ := ih (fun hp => hc (kuSMMono (Fact.EqE.refl _ _ _) hp)) (fun hp => hk (kuSMMono (Fact.EqE.refl _ _ _) hp)) (kuLiveFresh hn he x hl)
    constructor
    · intro f hf
      have hf' := Multiset.mem_coe.2 hf
      rw [he,Multiset.mem_add,Multiset.mem_singleton] at hf'
      rcases hf' with hf'|rfl
      · exact hnet f (Multiset.mem_coe.1 hf')
      · simp [kuNetOK,frFact]
    · intro σ hm
      rcases List.mem_append.1 hm with hm|hm
      · exact hvs σ hm
      · have hh := congrArg (Rule.name ∘ Prod.fst) (List.mem_singleton.1 hm)
        simp [rule_Key_path_verify,freshRule,Function.comp_def] at hh

theorem kuTraceCore : ∀ {S tr ns log}, kuLog S tr ns log → kuEqAll tr → ∀ x q p root m : Term, kuSM tr (kuOutput x q p root) → kuSM tr (kuAcceptAct q m) → kuSM tr (kuSignAct x q m) ∨ kuSM tr (kuCompAct x) := by
  classical
  intro S tr ns log hl hEq x q p root m ho ha
  by_contra hno
  obtain ⟨n,sc,hrow,he⟩ := kuLogOutput hl rfl ho
  have hargs := he.2
  simp only [kuOutput,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
  obtain ⟨σ,hsv,hq,hm,hact⟩ := kuLogAccept hl ha
  have hv := (kuLogRows hl rule_Key_path_verify σ hsv).2
  let r' : kuTerms := ⟨kuVR σ,kuMsgValue σ hv ⟨"R",.msg⟩ rfl⟩
  let q' : kuTerms := ⟨kuVQ σ,kuMsgValue σ hv ⟨"Q",.msg⟩ rfl⟩
  let m' : kuTerms := ⟨kuVM σ,kuMsgValue σ hv ⟨"m",.msg⟩ rfl⟩
  let s' : kuTerms := ⟨kuVS σ,kuMsgValue σ hv ⟨"s",.msg⟩ rfl⟩
  have hec : ¬ kuSM tr (kuCompAct (.const (.fresh n))) := fun hc => hno (.inr (kuSMRel (kuFactList (.cons hargs.1 .nil)) hc))
  have hes : ¬ kuSM tr (kuSignAct (.const (.fresh n)) q'.1 m'.1) := fun hs => hno (.inl (kuSMRel (kuFactList (.cons hargs.1 (.cons hq (.cons hm .nil)))) hs))
  have hsafe := (kuSafeRun hl n r' q' m' hec hes (.inr (.inr hrow))).2 σ hsv
  have hh := kuVerifyDom hv
  have heq := hEq ⟨_,hh.1⟩ ⟨_,hh.2⟩ hact
  exact kuNoCheck n sc r' q' m' s' (hq.symm.trans hargs.2.1) heq hsafe

def sbAccept (q root : Term) : Fact := ⟨⟨"ScriptPathAccept",false,2⟩,[q,root]⟩

def sbCommit (p root : Term) : Term := kpPAdd p (kpSm (kpHash (kuTweakTerm p root)) kpG)

def sbTweakTag : kuTerms := ⟨kpPub "TapTweak",⟨rfl,rfl⟩,by simp [kpPub]⟩

def sbTweakArg (p r : kuTerms) : kuTerms :=
  let pr : kuTerms := ⟨kpPair p.1 r.1,kuPairDom p r⟩
  ⟨kpPair sbTweakTag.1 pr.1,kuPairDom sbTweakTag pr⟩

theorem sbDepthBound : ∀ p r t : kuTerms, kuTEval t.1 = kuTEval (sbTweakArg p r).1 → ∃ u : kuTerms, kuEE u.1 p.1 ∧ kuDepth u.1 = kuDepth t.1 := by
  intro p r t ht
  let pr : kuTerms := ⟨kpPair p.1 r.1,kuPairDom p r⟩
  have he : kuEE t.1 (sbTweakArg p r).1 := (kuTagReflect t (sbTweakArg p r)).1 ht
  let t' : kuTerms := ⟨kuSnd t.1,(kuFstDom t).2.2⟩
  let u : kuTerms := ⟨kuFst t'.1,⟨(kuFstDom t').1,(kuFstDom t').2.1⟩⟩
  have he' : kuEE t'.1 pr.1 := (kuProjEq (a := t) (b := sbTweakArg p r) he).2.trans (kuPairProj sbTweakTag pr).2
  refine ⟨u,(kuProjEq (a := t') (b := pr) he').1.trans (kuPairProj p r).1,?_⟩
  exact (kuDepthProject t'.1).1.trans (kuDepthProject t.1).2

theorem sbAcceptOrigin : ∀ {r : Rule} {σ : Subst} {g : Fact}, r ∈ thy.protocol ∪ {freshRule} → g ∈ (r.subst σ).acts → g.symbol.name = "ScriptPathAccept" → r = rule_Script_path_verify := by
  intro r σ g hr hg
  rcases kuRuleCases hr with e|e|e|e|e|e|e|e|e|e|⟨u,hu,e⟩|e <;> subst r <;>
    simp [rule_Create_output,rule_Compromise,rule_Key_path_sign,rule_Script_path_reveal,rule_Key_path_verify,rule_Script_path_verify,MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,freshRule] at hg
  all_goals try (subst g; simp [Fact.subst,kFact])
  all_goals rcases hg with rfl|rfl <;> simp [Fact.subst]

theorem sbEvalCommit : ∀ x tg b p r, kuEval x tg b (sbCommit p r) 0 false 0 = kuEval x tg b p 0 false 0 + @ite Int (tg (kuTEval (kuTweakTerm p r))) (Classical.propDecidable _) b 0 := by
  intro x tg b p r
  obtain ⟨hsm,_,hpadd,_,hh,hG⟩ := kuEvalOps x tg b
  simp only [sbCommit,hpadd,hsm,hh,hG,Int.mul_one]

theorem sbCommitBindOrdered : ∀ p r q s p₀ q₀ : kuTerms, kuEE p₀.1 p.1 → kuEE q₀.1 q.1 → (∀ u : kuTerms, kuEE u.1 q.1 → kuDepth q₀.1 ≤ kuDepth u.1) → kuDepth p₀.1 ≤ kuDepth q₀.1 → kuEE (sbCommit p.1 r.1) (sbCommit q.1 s.1) → kuEE r.1 s.1 := by
  classical
  intro p r q s p₀ q₀ hp hq hmin hle he
  let tg : kuTag → Prop := fun z => z = kuTEval (sbTweakArg q s).1
  have hdepth : ∀ t : kuTerms, tg (kuTEval t.1) → kuDepth q₀.1 ≤ kuDepth t.1 := by
    intro t ht
    obtain ⟨u,hu,hdu⟩ := sbDepthBound q s t ht
    exact hdu ▸ hmin u hu
  have hbitP : kuEval "" tg 0 p.1 = kuEval "" tg 1 p.1 :=
    (kuEvalSound hp "" tg 0).symm.trans ((kuBitsDepth "" tg _ hdepth p₀ hle).trans (kuEvalSound hp "" tg 1))
  have hbitQ : kuEval "" tg 0 q.1 = kuEval "" tg 1 q.1 :=
    (kuEvalSound hq "" tg 0).symm.trans ((kuBitsDepth "" tg _ hdepth q₀ le_rfl).trans (kuEvalSound hq "" tg 1))
  have atPoint (b : Int) := congrFun (congrFun (congrFun (kuEvalSound he "" tg b) (0:Int)) false) (0:Nat)
  have h0 := atPoint 0
  have h1 := atPoint 1
  rw [sbEvalCommit,sbEvalCommit] at h0 h1
  have hself : tg (kuTEval (kuTweakTerm q.1 s.1)) := rfl
  have ht : tg (kuTEval (kuTweakTerm p.1 r.1)) := by
    by_contra hn
    simp only [if_pos hself, if_neg hn, Int.add_zero] at h0 h1
    rw [← hbitP, ← hbitQ, h0] at h1
    omega
  have htt : kuEE (sbTweakArg p r).1 (sbTweakArg q s).1 := (kuTagReflect _ _).1 ht
  let pr : kuTerms := ⟨kpPair p.1 r.1,kuPairDom p r⟩
  let qs : kuTerms := ⟨kpPair q.1 s.1,kuPairDom q s⟩
  have hpr : kuEE pr.1 qs.1 := (kuPairEq sbTweakTag pr sbTweakTag qs htt).2
  exact (kuPairEq p r q s hpr).2

theorem sbRootDom : ∀ s : kuTerms, kuRoot s.1 ∈ TSort.msg.dom ∧ (kuRoot s.1).wellSorted thy.sig := by
  intro s
  have hs := s.2
  simp only [TSort.dom, Set.mem_setOf_eq,thy] at hs
  simp [kuRoot,kpPair,kpHash,kpPub,TSort.dom,Term.wellSorted,thy,hs]

theorem sbCommitDom : ∀ p r : kuTerms, (sbCommit p.1 r.1) ∈ TSort.msg.dom ∧ (sbCommit p.1 r.1).wellSorted thy.sig := by
  intro p r
  have hp := p.2
  have hr := (sbTweakArg p r).2
  change (kuTweakTerm p.1 r.1) ∈ TSort.msg.dom ∧ (kuTweakTerm p.1 r.1).wellSorted thy.sig at hr
  simp only [TSort.dom, Set.mem_setOf_eq,thy] at hp hr
  simp [sbCommit,kpPAdd,kpSm,kpHash,kpG,TSort.dom,Term.wellSorted,thy,hp,hr]

theorem sbLogOutput : ∀ {S tr ns log} {x q p root : Term}, kuLog S tr ns log → kuSM tr (kuOutput x q p root) → ∃ a b : kuTerms, kuEE q (sbCommit a.1 b.1) ∧ kuEE root b.1 := by
  intro S tr ns log x q p root hl hf
  obtain ⟨r,σ,hm,g,hg,hfg⟩ := (kuLogActs hl _).1 hf
  obtain ⟨hr,hv⟩ := kuLogRows hl r σ hm
  have hr' : r ∈ thy.protocol ∪ {freshRule} := by rcases hr with hr|rfl <;> first | exact Set.mem_union_left _ hr | exact Set.mem_union_right _ rfl
  have ho := (kuActsOrigin hr' hg).1 (congrArg FactSymbol.name hfg.1).symm
  subst r
  simp [rule_Create_output] at hg
  subst g
  let k : kuTerms := ⟨kuCK σ,kuMsgValue σ hv ⟨"x",.fresh⟩ rfl⟩
  let sc : kuTerms := ⟨kuCS σ,kuMsgValue σ hv ⟨"script",.pub⟩ rfl⟩
  let a : kuTerms := ⟨kuP k.1,kuSmDom k⟩
  let b : kuTerms := ⟨kuRoot sc.1,sbRootDom sc⟩
  have he := hfg.2
  change List.Forall₂ kuEE [x,q,p,root] [k.1,sbCommit a.1 b.1,a.1,b.1] at he
  simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at he
  exact ⟨a,b,he.2.1,he.2.2.2⟩

theorem sbCommitBinding : ∀ p r q s : kuTerms, kuEE (sbCommit p.1 r.1) (sbCommit q.1 s.1) → kuEE r.1 s.1 := by
  intro p r q s h
  obtain ⟨p₀,hp,hminp⟩ := kuMinDepth p
  obtain ⟨q₀,hq,hminq⟩ := kuMinDepth q
  rcases le_total (kuDepth p₀.1) (kuDepth q₀.1) with hle | hle
  · exact sbCommitBindOrdered p r q s p₀ q₀ hp hq hminq hle h
  · exact (sbCommitBindOrdered q s p r q₀ p₀ hq hp hminp hle h.symm).symm

theorem sbLogAccept : ∀ {S tr ns log} {q root : Term}, kuLog S tr ns log → kuEqAll tr → kuSM tr (sbAccept q root) → ∃ a b : kuTerms, kuEE q (sbCommit a.1 b.1) ∧ kuEE root b.1 := by
  intro S tr ns log q root hl hEq hf
  obtain ⟨r,σ,hm,g,hg,hfg⟩ := (kuLogActs hl _).1 hf
  obtain ⟨hr,hv⟩ := kuLogRows hl r σ hm
  have hr' : r ∈ thy.protocol ∪ {freshRule} := by rcases hr with hr|rfl <;> first | exact Set.mem_union_left _ hr | exact Set.mem_union_right _ rfl
  have ho := sbAcceptOrigin hr' hg (congrArg FactSymbol.name hfg.1).symm
  subst r
  simp [rule_Script_path_verify] at hg
  rcases hg with rfl|rfl
  · have h := congrArg FactSymbol.name hfg.1
    simp [sbAccept] at h
  · let a : kuTerms := ⟨kuVP σ,kuMsgValue σ hv ⟨"P",.msg⟩ rfl⟩
    let b : kuTerms := ⟨kuVRoot σ,kuMsgValue σ hv ⟨"root",.msg⟩ rfl⟩
    let c : kuTerms := ⟨kuVQ σ,kuMsgValue σ hv ⟨"Q",.msg⟩ rfl⟩
    let d : kuTerms := ⟨sbCommit a.1 b.1,sbCommitDom a b⟩
    have he := hfg.2
    change List.Forall₂ kuEE [q,root] [c.1,b.1] at he
    simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at he
    have hact : kuSM tr (kuEqAct c.1 d.1) := (kuLogActs hl _).2 ⟨rule_Script_path_verify,σ,hm,_,?_,Fact.EqE.refl _ _ _⟩
    · exact ⟨a,b,he.1.trans (hEq c d hact),he.2⟩
    · simp [rule_Script_path_verify]
      left
      rfl

theorem MSR_verified : thy.MSR := by
  refine ⟨msrRules_noFresh, msrRules_noFr, ?_⟩
  classical
  intro ρ hρ ρ' hEq t ht
  obtain ⟨r, hr, σ, hs, rfl⟩ := hρ
  by_contra hmissing
  obtain ⟨f₀, hf₀, ht₀, hFresh⟩ := ht ρ'.concs (FactMultiset.EqE.refl _ _ _)
  obtain ⟨n, rfl⟩ : ∃ n, t = Term.const (.fresh n) := by
    cases t with
    | var v => simp [Term.isFreshName] at hFresh
    | app f ts => simp [Term.isFreshName] at hFresh
    | const c => cases c <;> simp_all [Term.isFreshName, Const.sort]
  let d := n ++ "a"
  have hd : d ≠ n := by
    intro he
    have hl := congrArg String.length he
    simp [d, String.length_append] at hl
  have hclean : ∀ f ∈ ρ'.prems, Term.const (.fresh n) ∉ f.subTerms := by
    intro f hf hsub
    exact hmissing ⟨f, hf, hsub, rfl⟩
  have hv : ∀ v, msrBound r v → EqE thy.equations thy.sig (σ v) (msrErase n d (σ v)) := by
    intro v h
    rcases h with h | h
    · rw [msrPublic_erase n d hs v h]; exact .refl _
    · exact msrPremise_erase n d hEq.2.1 hclean v h
  let F : Fact → Fact := fun f => ⟨f.symbol, (f.args.map (Term.subst σ)).map (msrErase n d)⟩
  let C := r.concs.map F
  have hC : ((r.subst σ).concs).EqE thy.equations thy.sig C := by
    unfold C FactMultiset.EqE
    rw [Rule.subst_concs, Multiset.rel_map]
    apply Multiset.rel_refl_of_refl_on
    intro f hf
    refine ⟨rfl, ?_⟩
    change List.Forall₂ (EqE thy.equations thy.sig) (f.args.map (Term.subst σ)) ((f.args.map (Term.subst σ)).map (msrErase n d))
    rw [List.map_map]
    apply msrForall_mapBoth
    intro a ha
    have hb := msrConcs_ok r hr f hf a ha
    exact msrRename_local _ _ hs.2 hv a hb.1 hb.2
  obtain ⟨f, hf, hsub, _⟩ := ht C (hEq.2.2.2.symm.trans hC)
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hf
  obtain ⟨a, ha, ham⟩ := (msrArgSub_mem _ _).mp hsub
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  exact msrErase_clean n d u hd ham

theorem key_path_executable_verified : thy.ExistsTrace lemma_key_path_executable := by
  exact ⟨_, Trace.ofLists kpTrace, Theory.traces_of_run kpRun, kpAdmissible, kpWitnessFormula⟩

theorem script_path_executable_verified : thy.ExistsTrace lemma_script_path_executable := by
  exact ⟨_, _, Theory.traces_of_run spRun, spAdmissible, spWitnessFormula⟩

theorem key_path_unforgeable_verified : thy.AllTraces lemma_key_path_unforgeable := by
  intro n tr ht ha θ
  obtain ⟨S,t,ns,hr,he⟩ := (Theory.traces_iff_run thy tr).1 ht
  have hn : n = t.length := by simpa using congrArg List.length he
  subst n
  have ht' : tr = Trace.ofLists t := Vector.toList_inj.1 (he.trans (Trace.ofLists_toList t).symm)
  subst tr
  obtain ⟨log,hl⟩ := kuLogOfRun hr
  simp only [lemma_key_path_unforgeable, Formula.sat]
  intro x q p root m i j h
  let θ' := ((((((θ.upd ⟨"x",.msg⟩ x).upd ⟨"Q",.msg⟩ q).upd ⟨"P",.msg⟩ p).upd ⟨"root",.msg⟩ root).upd ⟨"m",.msg⟩ m).upd ⟨"i",.temp⟩ i).upd ⟨"j",.temp⟩ j
  have ho : kuSM t (kuOutput x.1 q.1 p.1 root.1) := kuSatSM (θ := θ') (i := "i") (f := kuOutput (.var ⟨"x",.msg⟩) (.var ⟨"Q",.msg⟩) (.var ⟨"P",.msg⟩) (.var ⟨"root",.msg⟩)) h.1
  have hac : kuSM t (kuAcceptAct q.1 m.1) := kuSatSM (θ := θ') (i := "j") (f := kuAcceptAct (.var ⟨"Q",.msg⟩) (.var ⟨"m",.msg⟩)) h.2
  rcases kuTraceCore hl (kuEqAdmissible t ha) _ _ _ _ _ ho hac with hs | hc
  · left
    exact kuSMAts (θ := θ') (i := "k") (f := kuSignAct (.var ⟨"x",.msg⟩) (.var ⟨"Q",.msg⟩) (.var ⟨"m",.msg⟩)) (fun _ => rfl) hs
  · right
    exact kuSMAts (θ := θ') (i := "k") (f := kuCompAct (.var ⟨"x",.msg⟩)) (fun _ => rfl) hc

theorem script_path_binding_verified : thy.AllTraces lemma_script_path_binding := by
  intro n tr ht ha θ
  obtain ⟨S,t,ns,hr,he⟩ := (Theory.traces_iff_run thy tr).1 ht
  have hn : n = t.length := by simpa using congrArg List.length he
  subst n
  have ht' : tr = Trace.ofLists t := Vector.toList_inj.1 (he.trans (Trace.ofLists_toList t).symm)
  subst tr
  obtain ⟨log,hl⟩ := kuLogOfRun hr
  simp only [lemma_script_path_binding, Formula.sat]
  intro x q p root root2 i j h
  let θ' := ((((((θ.upd ⟨"x",.msg⟩ x).upd ⟨"Q",.msg⟩ q).upd ⟨"P",.msg⟩ p).upd ⟨"root",.msg⟩ root).upd ⟨"root2",.msg⟩ root2).upd ⟨"i",.temp⟩ i).upd ⟨"j",.temp⟩ j
  have ho : kuSM t (kuOutput x.1 q.1 p.1 root.1) := kuSatSM (θ := θ') (i := "i") (f := kuOutput (.var ⟨"x",.msg⟩) (.var ⟨"Q",.msg⟩) (.var ⟨"P",.msg⟩) (.var ⟨"root",.msg⟩)) h.1
  have hac : kuSM t (sbAccept q.1 root2.1) := kuSatSM (θ := θ') (i := "j") (f := sbAccept (.var ⟨"Q",.msg⟩) (.var ⟨"root2",.msg⟩)) h.2
  obtain ⟨a,b,hab,hb⟩ := sbLogOutput hl ho
  obtain ⟨c,d,hcd,hd⟩ := sbLogAccept hl (kuEqAdmissible t ha) hac
  exact hd.trans ((sbCommitBinding c d a b (hcd.symm.trans hab)).trans hb.symm)

end LM_Taproot

#print axioms LM_Taproot.MSR_verified
#print axioms LM_Taproot.key_path_executable_verified
#print axioms LM_Taproot.script_path_executable_verified
#print axioms LM_Taproot.key_path_unforgeable_verified
#print axioms LM_Taproot.script_path_binding_verified
