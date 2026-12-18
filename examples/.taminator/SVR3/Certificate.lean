import TamarinLib
open TamarinLib

namespace LM_SVR3

/-- Tamarin rule:
  rule forward[color=#ffffff]:
      [ SCOut($sender, $receiver, msg) ]
    --[ Communication($sender, $receiver) ]->
      [ SCIn($sender, $receiver, msg), !SCKnows($sender, msg), !SCKnows($receiver, msg) ]
-/

def rule_forward : Rule where
  name := "forward"
  prems := ([⟨⟨"SCOut", false, 3⟩, [.var ⟨"sender", .pub⟩, .var ⟨"receiver", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Communication", false, 2⟩, [.var ⟨"sender", .pub⟩, .var ⟨"receiver", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"SCIn", false, 3⟩, [.var ⟨"sender", .pub⟩, .var ⟨"receiver", .pub⟩, .var ⟨"msg", .msg⟩]⟩,
     ⟨⟨"SCKnows", true, 2⟩, [.var ⟨"sender", .pub⟩, .var ⟨"msg", .msg⟩]⟩,
     ⟨⟨"SCKnows", true, 2⟩, [.var ⟨"receiver", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule eavesdrop_server[color=#e0afb5]:
      [ !SCKnows($server, msg), !Compromised($server) ]
    --[ AdversaryAction()
      , SourcesAdversaryRecv(msg) ]->
      [ Out(msg) ]
-/

def rule_eavesdrop_server : Rule where
  name := "eavesdrop_server"
  prems := ([⟨⟨"SCKnows", true, 2⟩, [.var ⟨"server", .pub⟩, .var ⟨"msg", .msg⟩]⟩,
     ⟨⟨"Compromised", true, 1⟩, [.var ⟨"server", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryAction", false, 0⟩, []⟩,
     ⟨⟨"SourcesAdversaryRecv", false, 1⟩, [.var ⟨"msg", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule impersonate_server[color=#e0afb5]:
      [ In(msg), !Compromised($server) ]
    --[ AdversaryAction() ]->
      [ SCOut($server, $client, msg) ]
-/

def rule_impersonate_server : Rule where
  name := "impersonate_server"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"msg", .msg⟩]⟩,
     ⟨⟨"Compromised", true, 1⟩, [.var ⟨"server", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryAction", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"SCOut", false, 3⟩, [.var ⟨"server", .pub⟩, .var ⟨"client", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule adversary_send[color=#e0afb5]:
      [ In(msg) ]
    --[ AdversaryAction() ]->
      [ SCOut('adv', $receiver, msg) ]
-/

def rule_adversary_send : Rule where
  name := "adversary_send"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"msg", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryAction", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"SCOut", false, 3⟩, [.const (.pub "adv"), .var ⟨"receiver", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule adversary_recv[color=#e0afb5]:
      [ SCIn($sender, 'adv', msg) ]
    --[ AdversaryAction()
      , SourcesAdversaryRecv(msg) ]->
      [ Out(msg) ]
-/

def rule_adversary_recv : Rule where
  name := "adversary_recv"
  prems := ([⟨⟨"SCIn", false, 3⟩, [.var ⟨"sender", .pub⟩, .const (.pub "adv"), .var ⟨"msg", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryAction", false, 0⟩, []⟩,
     ⟨⟨"SourcesAdversaryRecv", false, 1⟩, [.var ⟨"msg", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce:
      [ !HumanGenerated(~v), !BruteforceCandidate(t), !Bruteforce(~v, t) ]
    --[ AdversaryAction()
      , BruteforceAttack(~v, t) ]->
      [ Out(~v) ]
-/

def rule_bruteforce : Rule where
  name := "bruteforce"
  prems := ([⟨⟨"HumanGenerated", true, 1⟩, [.var ⟨"v", .fresh⟩]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.var ⟨"t", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"t", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryAction", false, 0⟩, []⟩,
     ⟨⟨"BruteforceAttack", false, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"t", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"v", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_hg:
      [ !HumanGenerated(~v) ]-->[ !Bruteforce(~v, ~v) ]
-/

def rule_bruteforce_hg : Rule where
  name := "bruteforce_hg"
  prems := ([⟨⟨"HumanGenerated", true, 1⟩, [.var ⟨"v", .fresh⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"v", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_pair:
      [ !Bruteforce(~v, x), !Bruteforce(~w, y) ]-->[ !Bruteforce(~v, <x, y>), !Bruteforce(~w, <x, y>) ]
-/

def rule_bruteforce_pair : Rule where
  name := "bruteforce_pair"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"x", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .var ⟨"y", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_pair_left:
      [ !Bruteforce(~v, x), In(y) ]-->[ !Bruteforce(~v, <x, y>) ]
-/

def rule_bruteforce_pair_left : Rule where
  name := "bruteforce_pair_left"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"x", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"y", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_pair_right:
      [ !In(x), !Bruteforce(~v, y) ]-->[ !Bruteforce(~v, <x, y>) ]
-/

def rule_bruteforce_pair_right : Rule where
  name := "bruteforce_pair_right"
  prems := ([⟨⟨"In", true, 1⟩, [.var ⟨"x", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"y", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_hash:
      [ !Bruteforce(~v, x) ]-->[ !Bruteforce(~v, h(x)) ]
-/

def rule_bruteforce_hash : Rule where
  name := "bruteforce_hash"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"x", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"h", 1⟩ [.var ⟨"x", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_senc:
      [ !Bruteforce(~v, m), !Bruteforce(~w, k) ]-->[ !Bruteforce(~v, senc(m, k)), !Bruteforce(~w, senc(m, k)) ]
-/

def rule_bruteforce_senc : Rule where
  name := "bruteforce_senc"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"senc", 2⟩ [.var ⟨"m", .msg⟩, .var ⟨"k", .msg⟩]]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .app ⟨"senc", 2⟩ [.var ⟨"m", .msg⟩, .var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_senc_left:
      [ !Bruteforce(~v, m), In(k) ]-->[ !Bruteforce(~v, senc(m, k)) ]
-/

def rule_bruteforce_senc_left : Rule where
  name := "bruteforce_senc_left"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"senc", 2⟩ [.var ⟨"m", .msg⟩, .var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_senc_right:
      [ In(m), !Bruteforce(~v, k) ]-->[ !Bruteforce(~v, senc(m, k)) ]
-/

def rule_bruteforce_senc_right : Rule where
  name := "bruteforce_senc_right"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"m", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"senc", 2⟩ [.var ⟨"m", .msg⟩, .var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_sign:
      [ !Bruteforce(~u, m), !Bruteforce(~v, r), !Bruteforce(~w, k) ]
    -->
      [ !Bruteforce(~u, revealSign(m, r, k)), !Bruteforce(~v, revealSign(m, r, k)), !Bruteforce(~w, revealSign(m, r, k)) ]
-/

def rule_bruteforce_sign : Rule where
  name := "bruteforce_sign"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"u", .fresh⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"r", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"u", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_sign_left_mid:
      [ !Bruteforce(~v, m), !Bruteforce(~w, r), In(k) ]
    -->
      [ !Bruteforce(~v, revealSign(m, r, k)), !Bruteforce(~w, revealSign(m, r, k)) ]
-/

def rule_bruteforce_sign_left_mid : Rule where
  name := "bruteforce_sign_left_mid"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .var ⟨"r", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_sign_left_right:
      [ !Bruteforce(~v, m), In(r), !Bruteforce(~w, k) ]
    -->
      [ !Bruteforce(~v, revealSign(m, r, k)), !Bruteforce(~w, revealSign(m, r, k)) ]
-/

def rule_bruteforce_sign_left_right : Rule where
  name := "bruteforce_sign_left_right"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"r", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_sign_mid_right:
      [ In(m), !Bruteforce(~v, r), !Bruteforce(~w, k) ]
    -->
      [ !Bruteforce(~v, revealSign(m, r, k)), !Bruteforce(~w, revealSign(m, r, k)) ]
-/

def rule_bruteforce_sign_mid_right : Rule where
  name := "bruteforce_sign_mid_right"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"m", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"r", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_sign_left:
      [ !Bruteforce(~v, m), In(r), In(k) ]-->[ !Bruteforce(~v, revealSign(m, r, k)) ]
-/

def rule_bruteforce_sign_left : Rule where
  name := "bruteforce_sign_left"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"r", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_sign_mid:
      [ In(m), !Bruteforce(~v, r), In(k) ]-->[ !Bruteforce(~v, revealSign(m, r, k)) ]
-/

def rule_bruteforce_sign_mid : Rule where
  name := "bruteforce_sign_mid"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"m", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"r", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_sign_right:
      [ In(m), In(r), !Bruteforce(~v, k) ]-->[ !Bruteforce(~v, revealSign(m, r, k)) ]
-/

def rule_bruteforce_sign_right : Rule where
  name := "bruteforce_sign_right"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"m", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"r", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_pk:
      [ !Bruteforce(~v, k) ]-->[ !Bruteforce(~v, pk(k)) ]
-/

def rule_bruteforce_pk : Rule where
  name := "bruteforce_pk"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"k", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_concat:
      [ !Bruteforce(~v, x), !Bruteforce(~w, y) ]-->[ !Bruteforce(~v, x ++ y), !Bruteforce(~w, x ++ y) ]
-/

def rule_bruteforce_concat : Rule where
  name := "bruteforce_concat"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"x", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .var ⟨"y", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"union", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .app ⟨"union", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_concat_left:
      [ !Bruteforce(~v, x), In(y) ]-->[ !Bruteforce(~v, x ++ y) ]
-/

def rule_bruteforce_concat_left : Rule where
  name := "bruteforce_concat_left"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"x", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"y", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"union", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_concat_right:
      [ In(x), !Bruteforce(~v, y) ]-->[ !Bruteforce(~v, x ++ y) ]
-/

def rule_bruteforce_concat_right : Rule where
  name := "bruteforce_concat_right"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"x", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"y", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"union", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_mul:
      [ In(f), !Bruteforce(~v, x) ]-->[ !Bruteforce(~v, x ^ f) ]
-/

def rule_bruteforce_mul : Rule where
  name := "bruteforce_mul"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"f", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"x", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"exp", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"f", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_kdf:
      [ !Bruteforce(~v, x), !Bruteforce(~w, y) ]-->[ !Bruteforce(~v, KDF(x, y)), !Bruteforce(~w, KDF(x, y)) ]
-/

def rule_bruteforce_kdf : Rule where
  name := "bruteforce_kdf"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"x", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .var ⟨"y", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"w", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_kdf_left:
      [ !Bruteforce(~v, x), In(y) ]-->[ !Bruteforce(~v, KDF(x, y))]
-/

def rule_bruteforce_kdf_left : Rule where
  name := "bruteforce_kdf_left"
  prems := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"x", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"y", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule bruteforce_kdf_right:
      [ In(x), !Bruteforce(~v, y) ]-->[ !Bruteforce(~v, KDF(x, y)) ]
-/

def rule_bruteforce_kdf_right : Rule where
  name := "bruteforce_kdf_right"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"x", .msg⟩]⟩,
     ⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .var ⟨"y", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Bruteforce", true, 2⟩, [.var ⟨"v", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule create_server:
      []
    --[
        NEQ($sid, 'adv')
      , !Server($sid) ]->
      [ !Server($sid) ]
-/

def rule_create_server : Rule where
  name := "create_server"
  prems := ([] : List Fact)
  acts := ([⟨⟨"NEQ", false, 2⟩, [.var ⟨"sid", .pub⟩, .const (.pub "adv")]⟩,
     ⟨⟨"Server", true, 1⟩, [.var ⟨"sid", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Server", true, 1⟩, [.var ⟨"sid", .pub⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule compromise_server[color=#d66f7c]:
      [ !Server($sid) ]
    --[ AdversaryAction()
      , !Compromised($sid) ]->
      [ !Compromised($sid) ]
-/

def rule_compromise_server : Rule where
  name := "compromise_server"
  prems := ([⟨⟨"Server", true, 1⟩, [.var ⟨"sid", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryAction", false, 0⟩, []⟩,
     ⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid", .pub⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule solve_dlog[no_derivcheck, color=#d66f7c]:
      [ !Factor(f) ]
    --[ AdversaryAction()
      , PQAdversaryAction() ]->
      [ Out(f) ]
-/

def rule_solve_dlog : Rule where
  name := "solve_dlog"
  prems := ([⟨⟨"Factor", true, 1⟩, [.var ⟨"f", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryAction", false, 0⟩, []⟩,
     ⟨⟨"PQAdversaryAction", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"f", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule solve_dlog_key[no_derivcheck, color=#d66f7c]:
      [ In(pk(sk)) ]
    --[ AdversaryAction()
      , PQAdversaryAction()
      , SourcesDLOG(sk) ]->
      [ Out(sk) ]
-/

def rule_solve_dlog_key : Rule where
  name := "solve_dlog_key"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"sk", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryAction", false, 0⟩, []⟩,
     ⟨⟨"PQAdversaryAction", false, 0⟩, []⟩,
     ⟨⟨"SourcesDLOG", false, 1⟩, [.var ⟨"sk", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"sk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule client_initialise[color=#77b58d]:
      [ Fr(~pw), Fr(~secret) ]
    --[
        NEQ($cid, 'adv')
      , !HumanGenerated(~pw) ]->
      [ Client_0($cid, ~pw, ~secret), !HumanGenerated(~pw) ]
-/

def rule_client_initialise : Rule where
  name := "client_initialise"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"pw", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"secret", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"NEQ", false, 2⟩, [.var ⟨"cid", .pub⟩, .const (.pub "adv")]⟩,
     ⟨⟨"HumanGenerated", true, 1⟩, [.var ⟨"pw", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Client_0", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩, .var ⟨"secret", .fresh⟩]⟩,
     ⟨⟨"HumanGenerated", true, 1⟩, [.var ⟨"pw", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule client_register[color=#77b58d]:
      let
          koprf = sadd(~koprf1, sadd(~koprf2, ~koprf3))
          s_enc = ~s_enc1 ++ ~s_enc2 ++ ~s_enc3
          kauth = h(<~pw, h(~pw) ^ koprf>)
          kenc = KDF(s_enc, kauth)
          ksign1 = KDF(kauth, '1')
          ksign2 = KDF(kauth, '2')
          ksign3 = KDF(kauth, '3')
          kvfy1 = pk(ksign1)
          kvfy2 = pk(ksign2)
          kvfy3 = pk(ksign3)
          encrypted_secret = senc(~secret, kenc)
      in
      [ Client_0($cid, ~pw, ~secret)
      , Fr(~koprf1), Fr(~koprf2), Fr(~koprf3)
      , Fr(~s_enc1), Fr(~s_enc2), Fr(~s_enc3)
      , !Server($sid1), !Server($sid2), !Server($sid3) ]
    --[ DISTINCT($sid1, $sid2, $sid3)
      , ClientRegister($cid, ~pw, ~secret)
      , SourceC(<$cid, ~koprf1, ~s_enc1, kvfy1>)
      , SourceC(<$cid, ~koprf2, ~s_enc2, kvfy2>)
      , SourceC(<$cid, ~koprf3, ~s_enc3, kvfy3>)
      , SourceC(~s_enc1), SourceC(~s_enc2), SourceC(~s_enc3)
      , SourceP(h(~pw))
      , SourceD(ksign1), SourceD(ksign2), SourceD(ksign3)
      , InvolvedServers(~pw, $sid1, $sid2, $sid3)
      , SencShare(~pw, ~s_enc1, $sid1)
      , SencShare(~pw, ~s_enc2, $sid2)
      , SencShare(~pw, ~s_enc3, $sid3)
      , Secret(~pw, 'pw', ~pw)
      , Secret(~pw, 'koprf', koprf)
      , Secret(~pw, 'kauth', kauth)
      , Secret(~pw, 'senc', s_enc)
      , Secret(~pw, 'kenc', kenc)
      , Secret(~pw, 'secret', ~secret) ]->
      [ Out(encrypted_secret)
      , !BruteforceCandidate(encrypted_secret)
      , !BruteforceCandidate(~secret)
      , !BruteforceCandidate(kenc)
      , SCOut($cid, $sid1, <$cid, ~koprf1, ~s_enc1, kvfy1>)
      , SCOut($cid, $sid2, <$cid, ~koprf2, ~s_enc2, kvfy2>)
      , SCOut($cid, $sid3, <$cid, ~koprf3, ~s_enc3, kvfy3>)
      , !BruteforceCandidate(kvfy1), !BruteforceCandidate(kvfy2), !BruteforceCandidate(kvfy3)
      , !Client_1($cid, ~pw)
      , !Factor(~koprf1), !Factor(~koprf2), !Factor(~koprf3)
      ]
-/

def rule_client_register : Rule where
  name := "client_register"
  prems := ([⟨⟨"Client_0", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩, .var ⟨"secret", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"koprf1", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"koprf2", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"koprf3", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"s_enc1", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"s_enc2", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"s_enc3", .fresh⟩]⟩,
     ⟨⟨"Server", true, 1⟩, [.var ⟨"sid1", .pub⟩]⟩,
     ⟨⟨"Server", true, 1⟩, [.var ⟨"sid2", .pub⟩]⟩,
     ⟨⟨"Server", true, 1⟩, [.var ⟨"sid3", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"DISTINCT", false, 3⟩, [.var ⟨"sid1", .pub⟩, .var ⟨"sid2", .pub⟩, .var ⟨"sid3", .pub⟩]⟩,
     ⟨⟨"ClientRegister", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩, .var ⟨"secret", .fresh⟩]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"s_enc1", .fresh⟩, .app ⟨"pk", 1⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "1")]]]]]]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"koprf2", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"s_enc2", .fresh⟩, .app ⟨"pk", 1⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "2")]]]]]]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"koprf3", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"s_enc3", .fresh⟩, .app ⟨"pk", 1⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "3")]]]]]]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.var ⟨"s_enc1", .fresh⟩]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.var ⟨"s_enc2", .fresh⟩]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.var ⟨"s_enc3", .fresh⟩]⟩,
     ⟨⟨"SourceP", false, 1⟩, [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩]]⟩,
     ⟨⟨"SourceD", false, 1⟩, [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "1")]]⟩,
     ⟨⟨"SourceD", false, 1⟩, [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "2")]]⟩,
     ⟨⟨"SourceD", false, 1⟩, [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "3")]]⟩,
     ⟨⟨"InvolvedServers", false, 4⟩, [.var ⟨"pw", .fresh⟩, .var ⟨"sid1", .pub⟩, .var ⟨"sid2", .pub⟩, .var ⟨"sid3", .pub⟩]⟩,
     ⟨⟨"SencShare", false, 3⟩, [.var ⟨"pw", .fresh⟩, .var ⟨"s_enc1", .fresh⟩, .var ⟨"sid1", .pub⟩]⟩,
     ⟨⟨"SencShare", false, 3⟩, [.var ⟨"pw", .fresh⟩, .var ⟨"s_enc2", .fresh⟩, .var ⟨"sid2", .pub⟩]⟩,
     ⟨⟨"SencShare", false, 3⟩, [.var ⟨"pw", .fresh⟩, .var ⟨"s_enc3", .fresh⟩, .var ⟨"sid3", .pub⟩]⟩,
     ⟨⟨"Secret", false, 3⟩, [.var ⟨"pw", .fresh⟩, .const (.pub "pw"), .var ⟨"pw", .fresh⟩]⟩,
     ⟨⟨"Secret", false, 3⟩, [.var ⟨"pw", .fresh⟩, .const (.pub "koprf"), .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]⟩,
     ⟨⟨"Secret", false, 3⟩, [.var ⟨"pw", .fresh⟩, .const (.pub "kauth"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]]]⟩,
     ⟨⟨"Secret", false, 3⟩, [.var ⟨"pw", .fresh⟩, .const (.pub "senc"), .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"s_enc1", .fresh⟩, .var ⟨"s_enc2", .fresh⟩], .var ⟨"s_enc3", .fresh⟩]]⟩,
     ⟨⟨"Secret", false, 3⟩, [.var ⟨"pw", .fresh⟩, .const (.pub "kenc"), .app ⟨"KDF", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"s_enc1", .fresh⟩, .var ⟨"s_enc2", .fresh⟩], .var ⟨"s_enc3", .fresh⟩], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]]]]⟩,
     ⟨⟨"Secret", false, 3⟩, [.var ⟨"pw", .fresh⟩, .const (.pub "secret"), .var ⟨"secret", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.var ⟨"secret", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"s_enc1", .fresh⟩, .var ⟨"s_enc2", .fresh⟩], .var ⟨"s_enc3", .fresh⟩], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]]]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"senc", 2⟩ [.var ⟨"secret", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"s_enc1", .fresh⟩, .var ⟨"s_enc2", .fresh⟩], .var ⟨"s_enc3", .fresh⟩], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]]]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.var ⟨"secret", .fresh⟩]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"KDF", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"s_enc1", .fresh⟩, .var ⟨"s_enc2", .fresh⟩], .var ⟨"s_enc3", .fresh⟩], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]]]]⟩,
     ⟨⟨"SCOut", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"sid1", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"s_enc1", .fresh⟩, .app ⟨"pk", 1⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "1")]]]]]]⟩,
     ⟨⟨"SCOut", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"sid2", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"koprf2", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"s_enc2", .fresh⟩, .app ⟨"pk", 1⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "2")]]]]]]⟩,
     ⟨⟨"SCOut", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"sid3", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"koprf3", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"s_enc3", .fresh⟩, .app ⟨"pk", 1⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "3")]]]]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"pk", 1⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "1")]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"pk", 1⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "2")]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"pk", 1⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .app ⟨"sadd", 2⟩ [.var ⟨"koprf1", .fresh⟩, .app ⟨"sadd", 2⟩ [.var ⟨"koprf2", .fresh⟩, .var ⟨"koprf3", .fresh⟩]]]]], .const (.pub "3")]]]⟩,
     ⟨⟨"Client_1", true, 2⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩]⟩,
     ⟨⟨"Factor", true, 1⟩, [.var ⟨"koprf1", .fresh⟩]⟩,
     ⟨⟨"Factor", true, 1⟩, [.var ⟨"koprf2", .fresh⟩]⟩,
     ⟨⟨"Factor", true, 1⟩, [.var ⟨"koprf3", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule server_register[color=#7793b5]:
      [ !Server($sid)
      , SCIn($client, $sid, <$cid, koprf_share, s_enc_share, kvfy>)
      ]
    --[ ServerAction() ]->
      [ !Server_1($sid, $cid, koprf_share, s_enc_share, kvfy) ]
-/

def rule_server_register : Rule where
  name := "server_register"
  prems := ([⟨⟨"Server", true, 1⟩, [.var ⟨"sid", .pub⟩]⟩,
     ⟨⟨"SCIn", false, 3⟩, [.var ⟨"client", .pub⟩, .var ⟨"sid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"koprf_share", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"s_enc_share", .msg⟩, .var ⟨"kvfy", .msg⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"ServerAction", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Server_1", true, 5⟩, [.var ⟨"sid", .pub⟩, .var ⟨"cid", .pub⟩, .var ⟨"koprf_share", .msg⟩, .var ⟨"s_enc_share", .msg⟩, .var ⟨"kvfy", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule client_reconstruct_phase1[color=#77b58d]:
      [ !Client_1($cid, ~pw)
      , Fr(~b)
      , !Server($sid1), !Server($sid2), !Server($sid3) ]
    --[ DISTINCT($sid1, $sid2, $sid3)
      , ClientReconstructPhase1($cid, ~pw)
      , BlindingFactor(~b)
      , KMul(h(~pw) ^ ~b)
      , SourceC(<$cid, h(~pw) ^ ~b>)
      , InvolvedServers(~pw, $sid1, $sid2, $sid3) ]->
      [ SCOut($cid, $sid1, <$cid, h(~pw) ^ ~b>)
      , SCOut($cid, $sid2, <$cid, h(~pw) ^ ~b>)
      , SCOut($cid, $sid3, <$cid, h(~pw) ^ ~b>)
      , !BruteforceCandidate(h(~pw) ^ ~b)
      , Client_2($cid, ~pw, $sid1, $sid2, $sid3, ~b)
      , !Factor(~b) ]
-/

def rule_client_reconstruct_phase1 : Rule where
  name := "client_reconstruct_phase1"
  prems := ([⟨⟨"Client_1", true, 2⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"b", .fresh⟩]⟩,
     ⟨⟨"Server", true, 1⟩, [.var ⟨"sid1", .pub⟩]⟩,
     ⟨⟨"Server", true, 1⟩, [.var ⟨"sid2", .pub⟩]⟩,
     ⟨⟨"Server", true, 1⟩, [.var ⟨"sid3", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"DISTINCT", false, 3⟩, [.var ⟨"sid1", .pub⟩, .var ⟨"sid2", .pub⟩, .var ⟨"sid3", .pub⟩]⟩,
     ⟨⟨"ClientReconstructPhase1", false, 2⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩]⟩,
     ⟨⟨"BlindingFactor", false, 1⟩, [.var ⟨"b", .fresh⟩]⟩,
     ⟨⟨"KMul", false, 1⟩, [.app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]⟩,
     ⟨⟨"InvolvedServers", false, 4⟩, [.var ⟨"pw", .fresh⟩, .var ⟨"sid1", .pub⟩, .var ⟨"sid2", .pub⟩, .var ⟨"sid3", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"SCOut", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"sid1", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]⟩,
     ⟨⟨"SCOut", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"sid2", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]⟩,
     ⟨⟨"SCOut", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"sid3", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]⟩,
     ⟨⟨"Client_2", false, 6⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩, .var ⟨"sid1", .pub⟩, .var ⟨"sid2", .pub⟩, .var ⟨"sid3", .pub⟩, .var ⟨"b", .fresh⟩]⟩,
     ⟨⟨"Factor", true, 1⟩, [.var ⟨"b", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule server_reconstruct_phase1[no_derivcheck, color=#7793b5]:
      [ !Server_1($sid, $cid, koprf_share, s_enc_share, kvfy)
      , SCIn($client, $sid, <$cid, bhpw>)
      ]
    --[ ServerAction()
      , ServerReconstructPhase1($sid)
      , KMul(bhpw ^ koprf_share)
      , SourceC(bhpw ^ koprf_share) ]->
      [ SCOut($sid, $client, bhpw ^ koprf_share)
      , Server_2($sid, $cid, s_enc_share, kvfy, bhpw) ]
-/

def rule_server_reconstruct_phase1 : Rule where
  name := "server_reconstruct_phase1"
  prems := ([⟨⟨"Server_1", true, 5⟩, [.var ⟨"sid", .pub⟩, .var ⟨"cid", .pub⟩, .var ⟨"koprf_share", .msg⟩, .var ⟨"s_enc_share", .msg⟩, .var ⟨"kvfy", .msg⟩]⟩,
     ⟨⟨"SCIn", false, 3⟩, [.var ⟨"client", .pub⟩, .var ⟨"sid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .var ⟨"bhpw", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"ServerAction", false, 0⟩, []⟩,
     ⟨⟨"ServerReconstructPhase1", false, 1⟩, [.var ⟨"sid", .pub⟩]⟩,
     ⟨⟨"KMul", false, 1⟩, [.app ⟨"exp", 2⟩ [.var ⟨"bhpw", .msg⟩, .var ⟨"koprf_share", .msg⟩]]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.app ⟨"exp", 2⟩ [.var ⟨"bhpw", .msg⟩, .var ⟨"koprf_share", .msg⟩]]⟩] : List Fact)
  concs := ([⟨⟨"SCOut", false, 3⟩, [.var ⟨"sid", .pub⟩, .var ⟨"client", .pub⟩, .app ⟨"exp", 2⟩ [.var ⟨"bhpw", .msg⟩, .var ⟨"koprf_share", .msg⟩]]⟩,
     ⟨⟨"Server_2", false, 5⟩, [.var ⟨"sid", .pub⟩, .var ⟨"cid", .pub⟩, .var ⟨"s_enc_share", .msg⟩, .var ⟨"kvfy", .msg⟩, .var ⟨"bhpw", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule client_reconstruct_phase2[no_derivcheck, color=#77b58d]:
      let
          kauth = h(<~pw, padd(z1, padd(z2, z3)) ^ inv(~b)>)
          ksign1 = KDF(kauth, '1')
          ksign2 = KDF(kauth, '2')
          ksign3 = KDF(kauth, '3')
          B = h(~pw) ^ ~b
          c1 = h(<$cid, $sid1, B>)
          c2 = h(<$cid, $sid2, B>)
          c3 = h(<$cid, $sid3, B>)
          sig1 = revealSign(c1, ~r1, ksign1)
          sig2 = revealSign(c2, ~r2, ksign2)
          sig3 = revealSign(c3, ~r3, ksign3)
      in
      [ Client_2($cid, ~pw, $sid1, $sid2, $sid3, ~b)
      , SCIn($sid1, $cid, z1)
      , SCIn($sid2, $cid, z2)
      , SCIn($sid3, $cid, z3)
      , Fr(~r1), Fr(~r2), Fr(~r3) ]
    --[ ClientReconstructPhase2($cid, ~pw)
      , Kauth($sid1, kauth)
      , Kauth($sid2, kauth)
      , Kauth($sid3, kauth)
      , SourceC(<sig1, pk(~r1)>), SourceC(<sig2, pk(~r2)>), SourceC(<sig3, pk(~r3)>)
      , SourceD(~r1), SourceD(~r2), SourceD(~r3) ]->
      [ SCOut($cid, $sid1, <sig1, pk(~r1)>)
      , SCOut($cid, $sid2, <sig2, pk(~r2)>)
      , SCOut($cid, $sid3, <sig3, pk(~r3)>)
      , !BruteforceCandidate(c1), !BruteforceCandidate(c2), !BruteforceCandidate(c3)
      , !BruteforceCandidate(<sig1, pk(~r1)>)
      , !BruteforceCandidate(<sig2, pk(~r2)>)
      , !BruteforceCandidate(<sig3, pk(~r3)>)
      , Client_3($cid, ~pw, kauth, $sid1, $sid2, $sid3) ]
-/

def rule_client_reconstruct_phase2 : Rule where
  name := "client_reconstruct_phase2"
  prems := ([⟨⟨"Client_2", false, 6⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩, .var ⟨"sid1", .pub⟩, .var ⟨"sid2", .pub⟩, .var ⟨"sid3", .pub⟩, .var ⟨"b", .fresh⟩]⟩,
     ⟨⟨"SCIn", false, 3⟩, [.var ⟨"sid1", .pub⟩, .var ⟨"cid", .pub⟩, .var ⟨"z1", .msg⟩]⟩,
     ⟨⟨"SCIn", false, 3⟩, [.var ⟨"sid2", .pub⟩, .var ⟨"cid", .pub⟩, .var ⟨"z2", .msg⟩]⟩,
     ⟨⟨"SCIn", false, 3⟩, [.var ⟨"sid3", .pub⟩, .var ⟨"cid", .pub⟩, .var ⟨"z3", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"r1", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"r2", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"r3", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"ClientReconstructPhase2", false, 2⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩]⟩,
     ⟨⟨"Kauth", false, 2⟩, [.var ⟨"sid1", .pub⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]]]⟩,
     ⟨⟨"Kauth", false, 2⟩, [.var ⟨"sid2", .pub⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]]]⟩,
     ⟨⟨"Kauth", false, 2⟩, [.var ⟨"sid3", .pub⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]]]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"revealSign", 3⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid1", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]], .var ⟨"r1", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]], .const (.pub "1")]], .app ⟨"pk", 1⟩ [.var ⟨"r1", .fresh⟩]]]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"revealSign", 3⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid2", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]], .var ⟨"r2", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]], .const (.pub "2")]], .app ⟨"pk", 1⟩ [.var ⟨"r2", .fresh⟩]]]⟩,
     ⟨⟨"SourceC", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"revealSign", 3⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid3", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]], .var ⟨"r3", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]], .const (.pub "3")]], .app ⟨"pk", 1⟩ [.var ⟨"r3", .fresh⟩]]]⟩,
     ⟨⟨"SourceD", false, 1⟩, [.var ⟨"r1", .fresh⟩]⟩,
     ⟨⟨"SourceD", false, 1⟩, [.var ⟨"r2", .fresh⟩]⟩,
     ⟨⟨"SourceD", false, 1⟩, [.var ⟨"r3", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"SCOut", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"sid1", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"revealSign", 3⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid1", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]], .var ⟨"r1", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]], .const (.pub "1")]], .app ⟨"pk", 1⟩ [.var ⟨"r1", .fresh⟩]]]⟩,
     ⟨⟨"SCOut", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"sid2", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"revealSign", 3⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid2", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]], .var ⟨"r2", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]], .const (.pub "2")]], .app ⟨"pk", 1⟩ [.var ⟨"r2", .fresh⟩]]]⟩,
     ⟨⟨"SCOut", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"sid3", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"revealSign", 3⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid3", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]], .var ⟨"r3", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]], .const (.pub "3")]], .app ⟨"pk", 1⟩ [.var ⟨"r3", .fresh⟩]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid1", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid2", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid3", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"revealSign", 3⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid1", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]], .var ⟨"r1", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]], .const (.pub "1")]], .app ⟨"pk", 1⟩ [.var ⟨"r1", .fresh⟩]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"revealSign", 3⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid2", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]], .var ⟨"r2", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]], .const (.pub "2")]], .app ⟨"pk", 1⟩ [.var ⟨"r2", .fresh⟩]]]⟩,
     ⟨⟨"BruteforceCandidate", true, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"revealSign", 3⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"cid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid3", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"pw", .fresh⟩], .var ⟨"b", .fresh⟩]]]], .var ⟨"r3", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]], .const (.pub "3")]], .app ⟨"pk", 1⟩ [.var ⟨"r3", .fresh⟩]]]⟩,
     ⟨⟨"Client_3", false, 6⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"pw", .fresh⟩, .app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"z1", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"z2", .msg⟩, .var ⟨"z3", .msg⟩]], .app ⟨"inv", 1⟩ [.var ⟨"b", .fresh⟩]]]], .var ⟨"sid1", .pub⟩, .var ⟨"sid2", .pub⟩, .var ⟨"sid3", .pub⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule server_reconstruct_phase2[color=#7793b5]:
      let
          c = h(<$client, $sid, bhpw>)
      in
      [ Server_2($sid, $cid, s_enc_share, kvfy, bhpw)
      , SCIn($client, $sid, <sig, R>)
      ]
    --[ REVEAL_VERIFY(sig, c, R, kvfy)
      , ServerAction() ]->
      [ SCOut($sid, $client, s_enc_share)
      ]
-/

def rule_server_reconstruct_phase2 : Rule where
  name := "server_reconstruct_phase2"
  prems := ([⟨⟨"Server_2", false, 5⟩, [.var ⟨"sid", .pub⟩, .var ⟨"cid", .pub⟩, .var ⟨"s_enc_share", .msg⟩, .var ⟨"kvfy", .msg⟩, .var ⟨"bhpw", .msg⟩]⟩,
     ⟨⟨"SCIn", false, 3⟩, [.var ⟨"client", .pub⟩, .var ⟨"sid", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sig", .msg⟩, .var ⟨"R", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"REVEAL_VERIFY", false, 4⟩, [.var ⟨"sig", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"client", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid", .pub⟩, .var ⟨"bhpw", .msg⟩]]], .var ⟨"R", .msg⟩, .var ⟨"kvfy", .msg⟩]⟩,
     ⟨⟨"ServerAction", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"SCOut", false, 3⟩, [.var ⟨"sid", .pub⟩, .var ⟨"client", .pub⟩, .var ⟨"s_enc_share", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule client_reconstruct_finish[color=#77b58d]:
      let
          s_enc = s_enc1 ++ s_enc2 ++ s_enc3
          kenc = KDF(s_enc, kauth)
          secret = sdec(encrypted_secret, kenc)
      in
      [ Client_3($cid, ~pw, kauth, $sid1, $sid2, $sid3)
      , SCIn($sid1, $cid, s_enc1)
      , SCIn($sid2, $cid, s_enc2)
      , SCIn($sid3, $cid, s_enc3)
      , In(encrypted_secret) ]
    --[ ClientReconstructFinish($cid, ~pw, secret) ]->
      []
-/

def rule_client_reconstruct_finish : Rule where
  name := "client_reconstruct_finish"
  prems := ([⟨⟨"Client_3", false, 6⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩, .var ⟨"kauth", .msg⟩, .var ⟨"sid1", .pub⟩, .var ⟨"sid2", .pub⟩, .var ⟨"sid3", .pub⟩]⟩,
     ⟨⟨"SCIn", false, 3⟩, [.var ⟨"sid1", .pub⟩, .var ⟨"cid", .pub⟩, .var ⟨"s_enc1", .msg⟩]⟩,
     ⟨⟨"SCIn", false, 3⟩, [.var ⟨"sid2", .pub⟩, .var ⟨"cid", .pub⟩, .var ⟨"s_enc2", .msg⟩]⟩,
     ⟨⟨"SCIn", false, 3⟩, [.var ⟨"sid3", .pub⟩, .var ⟨"cid", .pub⟩, .var ⟨"s_enc3", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"encrypted_secret", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"ClientReconstructFinish", false, 3⟩, [.var ⟨"cid", .pub⟩, .var ⟨"pw", .fresh⟩, .app ⟨"sdec", 2⟩ [.var ⟨"encrypted_secret", .msg⟩, .app ⟨"KDF", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"s_enc1", .msg⟩, .var ⟨"s_enc2", .msg⟩], .var ⟨"s_enc3", .msg⟩], .var ⟨"kauth", .msg⟩]]]⟩] : List Fact)
  concs := ([] : List Fact)

/-- restriction NEQ: "All x y #i. NEQ(x, y)@#i ==> not (x = y)" -/
def restriction_NEQ : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"y", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"NEQ", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i")
          (.not (.eq (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩))))))

/-- restriction DISTINCT: "All x y z #i. DISTINCT(x, y, z)@#i ==> not (x = y | x = z | y = z)" -/
def restriction_DISTINCT : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"y", .msg⟩ (
      .all ⟨"z", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"DISTINCT", false, 3⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]⟩ "i")
            (.not (.or
                (.or
                  (.eq (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩))
                  (.eq (.var ⟨"x", .msg⟩) (.var ⟨"z", .msg⟩)))
                (.eq (.var ⟨"y", .msg⟩) (.var ⟨"z", .msg⟩))))))))

/-- restriction REVEAL_VERIFY: "All sig c R kvfy #i. REVEAL_VERIFY(sig, c, R, kvfy)@#i ==> revealVerify(sig, c, R, kvfy) = true" -/
def restriction_REVEAL_VERIFY : Formula :=
  .all ⟨"sig", .msg⟩ (
    .all ⟨"c", .msg⟩ (
      .all ⟨"R", .msg⟩ (
        .all ⟨"kvfy", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.act ⟨⟨"REVEAL_VERIFY", false, 4⟩, [.var ⟨"sig", .msg⟩, .var ⟨"c", .msg⟩, .var ⟨"R", .msg⟩, .var ⟨"kvfy", .msg⟩]⟩ "i")
              (.eq (.app ⟨"revealVerify", 4⟩ [.var ⟨"sig", .msg⟩, .var ⟨"c", .msg⟩, .var ⟨"R", .msg⟩, .var ⟨"kvfy", .msg⟩]) (.app ⟨"true", 0⟩ [])))))))

/-- restriction communication_between_clients_and_servers: "All s r #i #j #k. Communication(s, r)@#i & !Server(s)@#j & !Server(r)@#k ==> F" -/
def restriction_communication_between_clients_and_servers : Formula :=
  .all ⟨"s", .msg⟩ (
    .all ⟨"r", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .all ⟨"j", .temp⟩ (
          .all ⟨"k", .temp⟩ (
            .not (.and
                (.and
                  (.act ⟨⟨"Communication", false, 2⟩, [.var ⟨"s", .msg⟩, .var ⟨"r", .msg⟩]⟩ "i")
                  (.act ⟨⟨"Server", true, 1⟩, [.var ⟨"s", .msg⟩]⟩ "j"))
                (.act ⟨⟨"Server", true, 1⟩, [.var ⟨"r", .msg⟩]⟩ "k")))))))

/-- restriction servers_offline: "All #i #j. PQAdversaryAction()@#i & ServerAction()@#j ==> #j < #i" -/
def restriction_servers_offline : Formula :=
  .all ⟨"i", .temp⟩ (
    .all ⟨"j", .temp⟩ (
      .imp
        (.and
          (.act ⟨⟨"PQAdversaryAction", false, 0⟩, []⟩ "i")
          (.act ⟨⟨"ServerAction", false, 0⟩, []⟩ "j"))
        (.tplt "j" "i")))

/-- lemma executability: exists-trace
  "not (Ex #i. AdversaryAction()@#i)
        &
        (All cid pw1 pw2 secret1 secret2 #i #j.
          ClientRegister(cid, pw1, secret1)@#i & ClientRegister(cid, pw2, secret2)@#j ==> #i = #j
        ) &
        (All cid pw1 pw2 #i #j. ClientReconstructPhase1(cid, pw1)@#i & ClientReconstructPhase1(cid, pw2)@#j ==> #i = #j)
        &
        (All sid #i #j. ServerReconstructPhase1(sid)@#i & ServerReconstructPhase1(sid)@#j ==> #i = #j)
        &
        (All id sid1 sid2 sid3 #i id2 sid4 sid5 sid6 #j.
          InvolvedServers(id, sid1, sid2, sid3)@#i & InvolvedServers(id2, sid4, sid5, sid6)@#j
            ==> id = id2 & sid1 = sid4 & sid2 = sid5 & sid3 = sid6
        ) &
        Ex cid pw secret #i #j #k #l.
        ( ClientRegister(cid, pw, secret)@#i
        & ClientReconstructPhase1(cid, pw)@#j
        & ClientReconstructPhase2(cid, pw)@#k
        & ClientReconstructFinish(cid, pw, secret)@#l
        )" -/
def lemma_executability : Formula :=
  .and
    (.and
      (.and
        (.and
          (.and
            (.not (.ex ⟨"i", .temp⟩ (
                .act ⟨⟨"AdversaryAction", false, 0⟩, []⟩ "i")))
            (.all ⟨"cid", .msg⟩ (
              .all ⟨"pw1", .msg⟩ (
                .all ⟨"pw2", .msg⟩ (
                  .all ⟨"secret1", .msg⟩ (
                    .all ⟨"secret2", .msg⟩ (
                      .all ⟨"i", .temp⟩ (
                        .all ⟨"j", .temp⟩ (
                          .imp
                            (.and
                              (.act ⟨⟨"ClientRegister", false, 3⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw1", .msg⟩, .var ⟨"secret1", .msg⟩]⟩ "i")
                              (.act ⟨⟨"ClientRegister", false, 3⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw2", .msg⟩, .var ⟨"secret2", .msg⟩]⟩ "j"))
                            (.tpeq "i" "j"))))))))))
          (.all ⟨"cid", .msg⟩ (
            .all ⟨"pw1", .msg⟩ (
              .all ⟨"pw2", .msg⟩ (
                .all ⟨"i", .temp⟩ (
                  .all ⟨"j", .temp⟩ (
                    .imp
                      (.and
                        (.act ⟨⟨"ClientReconstructPhase1", false, 2⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw1", .msg⟩]⟩ "i")
                        (.act ⟨⟨"ClientReconstructPhase1", false, 2⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw2", .msg⟩]⟩ "j"))
                      (.tpeq "i" "j"))))))))
        (.all ⟨"sid", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .all ⟨"j", .temp⟩ (
              .imp
                (.and
                  (.act ⟨⟨"ServerReconstructPhase1", false, 1⟩, [.var ⟨"sid", .msg⟩]⟩ "i")
                  (.act ⟨⟨"ServerReconstructPhase1", false, 1⟩, [.var ⟨"sid", .msg⟩]⟩ "j"))
                (.tpeq "i" "j"))))))
      (.all ⟨"id", .msg⟩ (
        .all ⟨"sid1", .msg⟩ (
          .all ⟨"sid2", .msg⟩ (
            .all ⟨"sid3", .msg⟩ (
              .all ⟨"i", .temp⟩ (
                .all ⟨"id2", .msg⟩ (
                  .all ⟨"sid4", .msg⟩ (
                    .all ⟨"sid5", .msg⟩ (
                      .all ⟨"sid6", .msg⟩ (
                        .all ⟨"j", .temp⟩ (
                          .imp
                            (.and
                              (.act ⟨⟨"InvolvedServers", false, 4⟩, [.var ⟨"id", .msg⟩, .var ⟨"sid1", .msg⟩, .var ⟨"sid2", .msg⟩, .var ⟨"sid3", .msg⟩]⟩ "i")
                              (.act ⟨⟨"InvolvedServers", false, 4⟩, [.var ⟨"id2", .msg⟩, .var ⟨"sid4", .msg⟩, .var ⟨"sid5", .msg⟩, .var ⟨"sid6", .msg⟩]⟩ "j"))
                            (.and
                              (.and
                                (.and
                                  (.eq (.var ⟨"id", .msg⟩) (.var ⟨"id2", .msg⟩))
                                  (.eq (.var ⟨"sid1", .msg⟩) (.var ⟨"sid4", .msg⟩)))
                                (.eq (.var ⟨"sid2", .msg⟩) (.var ⟨"sid5", .msg⟩)))
                              (.eq (.var ⟨"sid3", .msg⟩) (.var ⟨"sid6", .msg⟩)))))))))))))))
    (.ex ⟨"cid", .msg⟩ (
      .ex ⟨"pw", .msg⟩ (
        .ex ⟨"secret", .msg⟩ (
          .ex ⟨"i", .temp⟩ (
            .ex ⟨"j", .temp⟩ (
              .ex ⟨"k", .temp⟩ (
                .ex ⟨"l", .temp⟩ (
                  .and
                    (.and
                      (.and
                        (.act ⟨⟨"ClientRegister", false, 3⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw", .msg⟩, .var ⟨"secret", .msg⟩]⟩ "i")
                        (.act ⟨⟨"ClientReconstructPhase1", false, 2⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw", .msg⟩]⟩ "j"))
                      (.act ⟨⟨"ClientReconstructPhase2", false, 2⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw", .msg⟩]⟩ "k"))
                    (.act ⟨⟨"ClientReconstructFinish", false, 3⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw", .msg⟩, .var ⟨"secret", .msg⟩]⟩ "l")))))))))

/-- lemma post_quantum_attack: exists-trace
  "(All cid pw1 pw2 secret1 secret2 #i #j.
          ClientRegister(cid, pw1, secret1)@#i & ClientRegister(cid, pw2, secret2)@#j ==> #i = #j
        ) &
        (All cid pw1 pw2 #i #j. ClientReconstructPhase1(cid, pw1)@#i & ClientReconstructPhase1(cid, pw2)@#j ==> #i = #j)
        &
        (All id sid1 sid2 sid3 #i id2 sid4 sid5 sid6 #j.
          InvolvedServers(id, sid1, sid2, sid3)@#i & InvolvedServers(id2, sid4, sid5, sid6)@#j
            ==> id = id2 & sid1 = sid4 & sid2 = sid5 & sid3 = sid6
        ) &
        Ex id pw koprf kauth #i #j #k #l #m #n.
            Secret(id, 'pw', pw)@#i & K(pw)@#j
          & Secret(id, 'koprf', koprf)@#k & K(koprf)@#l
          & Secret(id, 'kauth', kauth)@#m & K(kauth)@#n
          & not (Ex sid1 sid2 sid3 #o #p #q #r.
              InvolvedServers(id, sid1, sid2, sid3)@#o
            & !Compromised(sid1)@#p & !Compromised(sid2)@#q & !Compromised(sid3)@#r
            )" -/
def lemma_post_quantum_attack : Formula :=
  .and
    (.and
      (.and
        (.all ⟨"cid", .msg⟩ (
          .all ⟨"pw1", .msg⟩ (
            .all ⟨"pw2", .msg⟩ (
              .all ⟨"secret1", .msg⟩ (
                .all ⟨"secret2", .msg⟩ (
                  .all ⟨"i", .temp⟩ (
                    .all ⟨"j", .temp⟩ (
                      .imp
                        (.and
                          (.act ⟨⟨"ClientRegister", false, 3⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw1", .msg⟩, .var ⟨"secret1", .msg⟩]⟩ "i")
                          (.act ⟨⟨"ClientRegister", false, 3⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw2", .msg⟩, .var ⟨"secret2", .msg⟩]⟩ "j"))
                        (.tpeq "i" "j")))))))))
        (.all ⟨"cid", .msg⟩ (
          .all ⟨"pw1", .msg⟩ (
            .all ⟨"pw2", .msg⟩ (
              .all ⟨"i", .temp⟩ (
                .all ⟨"j", .temp⟩ (
                  .imp
                    (.and
                      (.act ⟨⟨"ClientReconstructPhase1", false, 2⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw1", .msg⟩]⟩ "i")
                      (.act ⟨⟨"ClientReconstructPhase1", false, 2⟩, [.var ⟨"cid", .msg⟩, .var ⟨"pw2", .msg⟩]⟩ "j"))
                    (.tpeq "i" "j"))))))))
      (.all ⟨"id", .msg⟩ (
        .all ⟨"sid1", .msg⟩ (
          .all ⟨"sid2", .msg⟩ (
            .all ⟨"sid3", .msg⟩ (
              .all ⟨"i", .temp⟩ (
                .all ⟨"id2", .msg⟩ (
                  .all ⟨"sid4", .msg⟩ (
                    .all ⟨"sid5", .msg⟩ (
                      .all ⟨"sid6", .msg⟩ (
                        .all ⟨"j", .temp⟩ (
                          .imp
                            (.and
                              (.act ⟨⟨"InvolvedServers", false, 4⟩, [.var ⟨"id", .msg⟩, .var ⟨"sid1", .msg⟩, .var ⟨"sid2", .msg⟩, .var ⟨"sid3", .msg⟩]⟩ "i")
                              (.act ⟨⟨"InvolvedServers", false, 4⟩, [.var ⟨"id2", .msg⟩, .var ⟨"sid4", .msg⟩, .var ⟨"sid5", .msg⟩, .var ⟨"sid6", .msg⟩]⟩ "j"))
                            (.and
                              (.and
                                (.and
                                  (.eq (.var ⟨"id", .msg⟩) (.var ⟨"id2", .msg⟩))
                                  (.eq (.var ⟨"sid1", .msg⟩) (.var ⟨"sid4", .msg⟩)))
                                (.eq (.var ⟨"sid2", .msg⟩) (.var ⟨"sid5", .msg⟩)))
                              (.eq (.var ⟨"sid3", .msg⟩) (.var ⟨"sid6", .msg⟩)))))))))))))))
    (.ex ⟨"id", .msg⟩ (
      .ex ⟨"pw", .msg⟩ (
        .ex ⟨"koprf", .msg⟩ (
          .ex ⟨"kauth", .msg⟩ (
            .ex ⟨"i", .temp⟩ (
              .ex ⟨"j", .temp⟩ (
                .ex ⟨"k", .temp⟩ (
                  .ex ⟨"l", .temp⟩ (
                    .ex ⟨"m", .temp⟩ (
                      .ex ⟨"n", .temp⟩ (
                        .and
                          (.and
                            (.and
                              (.and
                                (.and
                                  (.and
                                    (.act ⟨⟨"Secret", false, 3⟩, [.var ⟨"id", .msg⟩, .const (.pub "pw"), .var ⟨"pw", .msg⟩]⟩ "i")
                                    (.act ⟨⟨"K", true, 1⟩, [.var ⟨"pw", .msg⟩]⟩ "j"))
                                  (.act ⟨⟨"Secret", false, 3⟩, [.var ⟨"id", .msg⟩, .const (.pub "koprf"), .var ⟨"koprf", .msg⟩]⟩ "k"))
                                (.act ⟨⟨"K", true, 1⟩, [.var ⟨"koprf", .msg⟩]⟩ "l"))
                              (.act ⟨⟨"Secret", false, 3⟩, [.var ⟨"id", .msg⟩, .const (.pub "kauth"), .var ⟨"kauth", .msg⟩]⟩ "m"))
                            (.act ⟨⟨"K", true, 1⟩, [.var ⟨"kauth", .msg⟩]⟩ "n"))
                          (.not (.ex ⟨"sid1", .msg⟩ (
                              .ex ⟨"sid2", .msg⟩ (
                                .ex ⟨"sid3", .msg⟩ (
                                  .ex ⟨"o", .temp⟩ (
                                    .ex ⟨"p", .temp⟩ (
                                      .ex ⟨"q", .temp⟩ (
                                        .ex ⟨"r", .temp⟩ (
                                          .and
                                            (.and
                                              (.and
                                                (.act ⟨⟨"InvolvedServers", false, 4⟩, [.var ⟨"id", .msg⟩, .var ⟨"sid1", .msg⟩, .var ⟨"sid2", .msg⟩, .var ⟨"sid3", .msg⟩]⟩ "o")
                                                (.act ⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid1", .msg⟩]⟩ "p"))
                                              (.act ⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid2", .msg⟩]⟩ "q"))
                                            (.act ⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid3", .msg⟩]⟩ "r")))))))))))))))))))))

/-- lemma pw_pre_quantum_secrecy: all-traces
  "All id pw #i. Secret(id, 'pw', pw)@#i
        ==> (not Ex #j. K(pw)@#j)
        | (Ex sid1 sid2 sid3 #j #k #l #m. InvolvedServers(id, sid1, sid2, sid3)@#j
            & !Compromised(sid1)@#k & !Compromised(sid2)@#l & !Compromised(sid3)@#m
          )
        | (Ex #j #k. K(pw)@#j & PQAdversaryAction()@#k & #k < #j)" -/
def lemma_pw_pre_quantum_secrecy : Formula :=
  .all ⟨"id", .msg⟩ (
    .all ⟨"pw", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Secret", false, 3⟩, [.var ⟨"id", .msg⟩, .const (.pub "pw"), .var ⟨"pw", .msg⟩]⟩ "i")
          (.or
            (.or
              (.not (.ex ⟨"j", .temp⟩ (
                  .act ⟨⟨"K", true, 1⟩, [.var ⟨"pw", .msg⟩]⟩ "j")))
              (.ex ⟨"sid1", .msg⟩ (
                .ex ⟨"sid2", .msg⟩ (
                  .ex ⟨"sid3", .msg⟩ (
                    .ex ⟨"j", .temp⟩ (
                      .ex ⟨"k", .temp⟩ (
                        .ex ⟨"l", .temp⟩ (
                          .ex ⟨"m", .temp⟩ (
                            .and
                              (.and
                                (.and
                                  (.act ⟨⟨"InvolvedServers", false, 4⟩, [.var ⟨"id", .msg⟩, .var ⟨"sid1", .msg⟩, .var ⟨"sid2", .msg⟩, .var ⟨"sid3", .msg⟩]⟩ "j")
                                  (.act ⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid1", .msg⟩]⟩ "k"))
                                (.act ⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid2", .msg⟩]⟩ "l"))
                              (.act ⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid3", .msg⟩]⟩ "m"))))))))))
            (.ex ⟨"j", .temp⟩ (
              .ex ⟨"k", .temp⟩ (
                .and
                  (.and
                    (.act ⟨⟨"K", true, 1⟩, [.var ⟨"pw", .msg⟩]⟩ "j")
                    (.act ⟨⟨"PQAdversaryAction", false, 0⟩, []⟩ "k"))
                  (.tplt "k" "j"))))))))

/-- lemma secrecy: all-traces
  "All id secret #i. Secret(id, 'secret', secret)@#i
        ==> (not Ex #j. K(secret)@#j)
        | (Ex sid1 sid2 sid3 #j #k #l #m. InvolvedServers(id, sid1, sid2, sid3)@#j
            & !Compromised(sid1)@#k & !Compromised(sid2)@#l & !Compromised(sid3)@#m
          )" -/
def lemma_secrecy : Formula :=
  .all ⟨"id", .msg⟩ (
    .all ⟨"secret", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Secret", false, 3⟩, [.var ⟨"id", .msg⟩, .const (.pub "secret"), .var ⟨"secret", .msg⟩]⟩ "i")
          (.or
            (.not (.ex ⟨"j", .temp⟩ (
                .act ⟨⟨"K", true, 1⟩, [.var ⟨"secret", .msg⟩]⟩ "j")))
            (.ex ⟨"sid1", .msg⟩ (
              .ex ⟨"sid2", .msg⟩ (
                .ex ⟨"sid3", .msg⟩ (
                  .ex ⟨"j", .temp⟩ (
                    .ex ⟨"k", .temp⟩ (
                      .ex ⟨"l", .temp⟩ (
                        .ex ⟨"m", .temp⟩ (
                          .and
                            (.and
                              (.and
                                (.act ⟨⟨"InvolvedServers", false, 4⟩, [.var ⟨"id", .msg⟩, .var ⟨"sid1", .msg⟩, .var ⟨"sid2", .msg⟩, .var ⟨"sid3", .msg⟩]⟩ "j")
                                (.act ⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid1", .msg⟩]⟩ "k"))
                              (.act ⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid2", .msg⟩]⟩ "l"))
                            (.act ⟨⟨"Compromised", true, 1⟩, [.var ⟨"sid3", .msg⟩]⟩ "m")))))))))))))

/-- theory SVR3 -/
def thy : Theory where
  name := "SVR3"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"h", 1⟩, ⟨"senc", 2⟩, ⟨"sdec", 2⟩, ⟨"union", 2⟩, ⟨"exp", 2⟩, ⟨"mult", 2⟩, ⟨"inv", 1⟩, ⟨"one", 0⟩, ⟨"DH_neutral", 0⟩, ⟨"KDF", 2⟩, ⟨"revealSign", 3⟩, ⟨"revealVerify", 4⟩, ⟨"getMessage", 1⟩, ⟨"pk", 1⟩, ⟨"true", 0⟩, ⟨"sadd", 2⟩, ⟨"padd", 2⟩, ⟨"pneg", 1⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"sdec", 2⟩ [.app ⟨"senc", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.1", .msg⟩]⟩,
    ⟨.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.1", .msg⟩]⟩,
    ⟨.app ⟨"mult", 2⟩ [.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"one", 0⟩ []], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"inv", 1⟩ [.var ⟨"x.1", .msg⟩]], .app ⟨"one", 0⟩ []⟩,
    ⟨.app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"one", 0⟩ []], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"exp", 2⟩ [.app ⟨"DH_neutral", 0⟩ [], .var ⟨"x.1", .msg⟩], .app ⟨"DH_neutral", 0⟩ []⟩,
    ⟨.app ⟨"revealVerify", 4⟩ [.app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"sk", .msg⟩], .var ⟨"m", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"r", .msg⟩], .app ⟨"pk", 1⟩ [.var ⟨"sk", .msg⟩]], .app ⟨"true", 0⟩ []⟩,
    ⟨.app ⟨"getMessage", 1⟩ [.app ⟨"revealSign", 3⟩ [.var ⟨"m", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"sk", .msg⟩]], .var ⟨"m", .msg⟩⟩,
    ⟨.app ⟨"sadd", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .app ⟨"sadd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"x", .msg⟩]⟩,
    ⟨.app ⟨"sadd", 2⟩ [.app ⟨"sadd", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .var ⟨"z", .msg⟩], .app ⟨"sadd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"sadd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]]⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"sadd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]], .app ⟨"sadd", 2⟩ [.app ⟨"mult", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .app ⟨"mult", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"z", .msg⟩]]⟩,
    ⟨.app ⟨"padd", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .app ⟨"padd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"x", .msg⟩]⟩,
    ⟨.app ⟨"padd", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .var ⟨"z", .msg⟩], .app ⟨"padd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"padd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]]⟩,
    ⟨.app ⟨"padd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"DH_neutral", 0⟩ []], .var ⟨"x", .msg⟩⟩,
    ⟨.app ⟨"padd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"pneg", 1⟩ [.var ⟨"x", .msg⟩]], .app ⟨"DH_neutral", 0⟩ []⟩,
    ⟨.app ⟨"exp", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"sadd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]], .app ⟨"padd", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .app ⟨"exp", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"z", .msg⟩]]⟩,
    ⟨.app ⟨"exp", 2⟩ [.app ⟨"padd", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .var ⟨"z", .msg⟩], .app ⟨"padd", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"z", .msg⟩], .app ⟨"exp", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]]⟩}
  rules := {rule_forward, rule_eavesdrop_server, rule_impersonate_server, rule_adversary_send, rule_adversary_recv, rule_bruteforce, rule_bruteforce_hg, rule_bruteforce_pair, rule_bruteforce_pair_left, rule_bruteforce_pair_right, rule_bruteforce_hash, rule_bruteforce_senc, rule_bruteforce_senc_left, rule_bruteforce_senc_right, rule_bruteforce_sign, rule_bruteforce_sign_left_mid, rule_bruteforce_sign_left_right, rule_bruteforce_sign_mid_right, rule_bruteforce_sign_left, rule_bruteforce_sign_mid, rule_bruteforce_sign_right, rule_bruteforce_pk, rule_bruteforce_concat, rule_bruteforce_concat_left, rule_bruteforce_concat_right, rule_bruteforce_mul, rule_bruteforce_kdf, rule_bruteforce_kdf_left, rule_bruteforce_kdf_right, rule_create_server, rule_compromise_server, rule_solve_dlog, rule_solve_dlog_key, rule_client_initialise, rule_client_register, rule_server_register, rule_client_reconstruct_phase1, rule_server_reconstruct_phase1, rule_client_reconstruct_phase2, rule_server_reconstruct_phase2, rule_client_reconstruct_finish}
  restrictions := {restriction_NEQ, restriction_DISTINCT, restriction_REVEAL_VERIFY, restriction_communication_between_clients_and_servers, restriction_servers_offline}
  lemmata := {.existsTrace "executability" lemma_executability, .existsTrace "post_quantum_attack" lemma_post_quantum_attack, .forallTrace "pw_pre_quantum_secrecy" lemma_pw_pre_quantum_secrecy, .forallTrace "secrecy" lemma_secrecy}

/-! ## Lemma library -/

def svrMsg (t : Term) : Prop := t.wellSorted thy.sig ∧ (t.sort ≼ .msg)

def svrRenameC (n : String) (c : Const) : Const :=
  if c = .fresh n then .fresh (n ++ "_") else c

def svrRename (n : String) : Term → Term
  | .const c => .const (svrRenameC n c)
  | .var v => .var v
  | .app f ts => .app f (ts.map (svrRename n))

def svrRenameF (n : String) (f : Fact) : Fact := ⟨f.symbol, f.args.map (svrRename n)⟩

abbrev svrEq := EqE thy.equations thy.sig

abbrev svrMTerm := {t : Term // svrMsg t}

def svrMSetoid : Setoid svrMTerm where
  r a b := svrEq a.1 b.1
  iseqv := ⟨fun a => .refl a.1, fun h => .symm h, fun h k => .trans h k⟩

def svrMQ := Quotient svrMSetoid

theorem svrRename_sort : ∀ n t, (svrRename n t).sort = t.sort := by
  intro n t
  cases t with
  | const c => cases c <;> simp [svrRename, svrRenameC] <;> split <;> rfl
  | var v => simp [svrRename]
  | app f ts => simp [svrRename]

theorem svrRename_subst : ∀ n (σ : Subst) t, svrRename n (t.subst σ) = (svrRename n t).subst (fun v => svrRename n (σ v)) := by
  intro n σ t
  refine Term.rec (motive_1 := fun t => svrRename n (t.subst σ) = (svrRename n t).subst (fun v => svrRename n (σ v))) (motive_2 := fun ts => (ts.map (Term.subst σ)).map (svrRename n) = (ts.map (svrRename n)).map (Term.subst (fun v => svrRename n (σ v)))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; simp [svrRename]
  · intro v; simp [svrRename]
  · intro f ts ih; simpa only [Term.subst_app', svrRename, Term.subst_app] using congrArg (Term.app f) ih
  · rfl
  · intro a as ha hs; simp only [List.map_cons, ha, hs]

theorem svrMsg_app : ∀ (f : FunctionSymbol) (ts : List Term), f ∈ thy.sig.symbols → f.arity = ts.length → (∀ t ∈ ts, svrMsg t) → svrMsg (.app f ts) := by
  intro f ts hf hn ht
  exact ⟨(Term.wellSorted_app ..).2 ⟨hf, hn, fun t h => ⟨(ht t h).2, (ht t h).1⟩⟩, rfl⟩

theorem svrMsg_subst : ∀ (σ : Subst), σ.wellSorted thy.sig → ∀ t, svrMsg t → svrMsg (t.subst σ) := by
  intro σ hσ t
  have hm : ∀ v : Var, v.sort ≼ .msg → (σ v).sort ≼ .msg := by
    intro v hv; have h := (hσ v).2
    cases e : (σ v).sort <;> cases e' : v.sort <;> simp_all [TSort.subsort]
  refine Term.rec (motive_1 := fun t => svrMsg t → svrMsg (t.subst σ)) (motive_2 := fun ts => ∀ t ∈ ts, svrMsg t → svrMsg (t.subst σ)) ?_ ?_ ?_ ?_ ?_ t
  · intro c h; exact h
  · intro v h; exact ⟨(hσ v).1, hm v h.2⟩
  · intro f ts ih h
    obtain ⟨hf, hn, ht⟩ := (Term.wellSorted_app ..).1 h.1
    rw [Term.subst_app']; refine svrMsg_app f _ hf (by simpa using hn) ?_
    intro a ha; obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha
    exact ih b hb ⟨(ht b hb).2, (ht b hb).1⟩
  · simp
  · intro a as ha hs b hb hw; rcases List.mem_cons.1 hb with (rfl | hb)
    · exact ha hw
    · exact hs b hb hw

theorem svrRename_ws : ∀ n t, t.wellSorted thy.sig → (svrRename n t).wellSorted thy.sig := by
  intro n t
  refine Term.rec (motive_1 := fun t => t.wellSorted thy.sig → (svrRename n t).wellSorted thy.sig) (motive_2 := fun ts => ∀ t ∈ ts, t.wellSorted thy.sig → (svrRename n t).wellSorted thy.sig) ?_ ?_ ?_ ?_ ?_ t
  · intro c _; simp [svrRename]
  · intro v _; simp [svrRename]
  · intro f ts ih h
    rw [svrRename, Term.wellSorted_app]
    obtain ⟨hf, hn, hs⟩ := (Term.wellSorted_app ..).1 h
    refine ⟨hf, by simpa using hn, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact ⟨by rw [svrRename_sort]; exact (hs b hb).1, ih b hb (hs b hb).2⟩
  · simp
  · intro a as ha hs b hb hw; rcases List.mem_cons.1 hb with (rfl | hb)
    · exact ha hw
    · exact hs b hb hw

theorem svrRename_clean : ∀ n t, (.const (.fresh n) : Term) ∉ (svrRename n t).subTerms := by
  intro n t
  refine Term.rec (motive_1 := fun t => (.const (.fresh n) : Term) ∉ (svrRename n t).subTerms) (motive_2 := fun ts => (.const (.fresh n) : Term) ∉ Term.argSubTerms (ts.map (svrRename n))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; have hn : n ≠ n ++ "_" := by intro h; have := congrArg String.length h; simp [String.length_append] at this
    simp [svrRename, svrRenameC, Term.subTerms]; split <;> simp_all [eq_comm]
  · intro v; simp [svrRename, Term.subTerms]
  · intro f ts ih; simpa [svrRename, Term.subTerms] using ih
  · simp [Term.argSubTerms]
  · intro a as ha hs; simp [Term.argSubTerms, ha, hs]

def svrVars : Term → List Var
  | .const _ => []
  | .var v => [v]
  | .app _ ts => ts.flatMap svrVars

def svrObs : Term → List Var
  | .var v => [v]
  | .app ⟨"pair", 2⟩ [a,b] => svrObs a ++ svrObs b
  | .app ⟨"pk", 1⟩ [a] => svrObs a
  | _ => []

def svrStable (r : Rule) : Prop :=
  (∀ f ∈ r.prems + r.acts + r.concs, ∀ t ∈ f.args, svrMsg t ∧ ∀ n, svrRename n t = t) ∧
  (∀ f ∈ r.concs, f.symbol.name ≠ "Fr") ∧
  (∀ f ∈ r.concs, ∀ t ∈ f.args, ∀ v ∈ svrVars t, v.sort = .pub ∨ ∃ p ∈ r.prems, ∃ u ∈ p.args, v ∈ svrObs u)

noncomputable def svrQrep (q : svrMQ) : svrMTerm := Classical.choose (Quotient.exists_rep q)

def svrTrue : svrMTerm := ⟨.app ⟨"true",0⟩ [], by exact svrMsg_app _ _ (by simp [thy]) rfl (by simp)⟩

def svrQmk (t : svrMTerm) : svrMQ := Quotient.mk svrMSetoid t

noncomputable def svrQfn (f : FunctionSymbol) (xs : List svrMQ) : svrMQ := by
  classical
  exact if h : f ∈ thy.sig.symbols ∧ f.arity = xs.length then
    svrQmk ⟨.app f (xs.map (fun x => (svrQrep x).1)), svrMsg_app f _ h.1 (by simpa using h.2) (by intro a ha; obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha; exact (svrQrep x).2)⟩
  else svrQmk svrTrue

noncomputable def svrQbase : Model where
  V := svrMQ
  const c := if h : (Term.const c).sort ≼ .msg then svrQmk ⟨.const c, ⟨by simp, h⟩⟩ else svrQmk svrTrue
  fn := svrQfn

noncomputable def svrQprobe : Model where
  V := svrMQ × svrMQ
  const c := (svrQbase.const c, svrQbase.const c)
  fn f xs := (svrQfn f (xs.map Prod.fst),
    if f.name = "pk" then (xs.head?.map Prod.fst).getD (svrQmk svrTrue)
    else if f.name = "revealVerify" then svrQmk svrTrue
    else svrQfn f (xs.map Prod.snd))

theorem svrQrep_eq : ∀ t : svrMTerm, svrEq (svrQrep (svrQmk t)).1 t.1 := by
  intro t
  apply Quotient.exact (s := svrMSetoid)
  exact Classical.choose_spec (Quotient.exists_rep (svrQmk t))

theorem svrRename_avoid : ∀ n t, (.const (.fresh n) : Term) ∉ t.subTerms → svrRename n t = t := by
  intro n t
  refine Term.rec (motive_1 := fun t => (.const (.fresh n) : Term) ∉ t.subTerms → svrRename n t = t) (motive_2 := fun ts => (.const (.fresh n) : Term) ∉ Term.argSubTerms ts → ts.map (svrRename n) = ts) ?_ ?_ ?_ ?_ ?_ t
  · intro c h; simp [svrRename, svrRenameC, Ne.symm (show Const.fresh n ≠ c by simpa [Term.subTerms] using h)]
  · intro v _; simp [svrRename]
  · intro f ts ih h; rw [svrRename, ih (fun k => h (Or.inr k))]
  · intro _; rfl
  · intro a as ha hs h
    simp only [List.map_cons, ha (fun k => h (Or.inl k)), hs (fun k => h (Or.inr k))]

theorem svrPair_proj : ∀ (a b c d : Term), svrMsg a → svrMsg b → svrMsg c → svrMsg d → svrEq (.app ⟨"pair", 2⟩ [a,b]) (.app ⟨"pair", 2⟩ [c,d]) → svrEq a c ∧ svrEq b d := by
  intro a b c d ha hb hc hd h
  have pw : ∀ x y, svrMsg x → svrMsg y → svrMsg (.app ⟨"pair", 2⟩ [x,y]) := by
    intro x y hx hy
    apply svrMsg_app _ _ (by simp [thy]) rfl
    intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption
  have v : ∀ x y, svrMsg x → svrMsg y → (Subst.ofList [(⟨"x.1", .msg⟩, x), (⟨"x.2", .msg⟩, y)]).wellSorted thy.sig := by
    intro x y hx hy
    apply Subst.wellSorted_ofList
    simp [hx.1, hx.2, hy.1, hy.2]
  constructor
  · let e : Equation := ⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩
    have ax : ∀ x y, svrMsg x → svrMsg y → svrEq (.app ⟨"fst",1⟩ [.app ⟨"pair",2⟩ [x,y]]) x := by
      intro x y hx hy
      have he := EqE.ax e _ (E := thy.equations) (by simp [thy, e]) (by simp [e, Equation.wellSorted, thy, Term.wellSorted]) (v x y hx hy)
      simpa [e, Var.mk.injEq] using he
    refine (EqE.symm (ax a b ha hb)).trans ((EqE.app ⟨"fst",1⟩ (.cons h .nil) ?_ ?_).trans (ax c d hc hd))
    · exact (svrMsg_app _ _ (by simp [thy]) rfl (by simpa using pw a b ha hb)).1
    · exact (svrMsg_app _ _ (by simp [thy]) rfl (by simpa using pw c d hc hd)).1
  · let e : Equation := ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩
    have ax : ∀ x y, svrMsg x → svrMsg y → svrEq (.app ⟨"snd",1⟩ [.app ⟨"pair",2⟩ [x,y]]) y := by
      intro x y hx hy
      have he := EqE.ax e _ (E := thy.equations) (by simp [thy, e]) (by simp [e, Equation.wellSorted, thy, Term.wellSorted]) (v x y hx hy)
      simpa [e, Var.mk.injEq] using he
    refine (EqE.symm (ax a b ha hb)).trans ((EqE.app ⟨"snd",1⟩ (.cons h .nil) ?_ ?_).trans (ax c d hc hd))
    · exact (svrMsg_app _ _ (by simp [thy]) rfl (by simpa using pw a b ha hb)).1
    · exact (svrMsg_app _ _ (by simp [thy]) rfl (by simpa using pw c d hc hd)).1

theorem svrQfn_eval : ∀ (f : FunctionSymbol) (xs : List svrMTerm) (hf : f ∈ thy.sig.symbols) (hn : f.arity = xs.length), svrQfn f (xs.map svrQmk) = svrQmk ⟨.app f (xs.map Subtype.val), svrMsg_app _ _ hf (by simpa using hn) (by intro a ha; obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha; exact x.2)⟩ := by
  intro f xs hf hn
  unfold svrQfn
  rw [dif_pos ⟨hf, by simpa using hn⟩]
  apply Quotient.sound (s := svrMSetoid)
  change svrEq (.app f ((xs.map svrQmk).map (fun x => (svrQrep x).1))) (.app f (xs.map Subtype.val))
  apply EqE.app
  · rw [List.map_map]
    clear hn
    induction xs with
    | nil => exact .nil
    | cons a as ih => exact .cons (svrQrep_eq a) ih
  · exact (svrMsg_app _ _ hf (by simpa using hn) (by intro a ha; obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha; exact (svrQrep x).2)).1
  · exact (svrMsg_app _ _ hf (by simpa using hn) (by intro a ha; obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha; exact x.2)).1

theorem svrRename_eq : ∀ n {t u}, svrEq t u → svrEq (svrRename n t) (svrRename n u) := by
  intro n t u h
  refine EqE.rec (motive_1 := fun t u _ => svrEq (svrRename n t) (svrRename n u)) (motive_2 := fun ts us _ => List.Forall₂ svrEq (ts.map (svrRename n)) (us.map (svrRename n))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro t; exact .refl _
  · intro _ _ _ ih; exact .symm ih
  · intro _ _ _ _ _ ih ih'; exact .trans ih ih'
  · intro f ts us _ hts hus ih
    rw [svrRename, svrRename]; exact .cong f ih (by simpa only [svrRename] using svrRename_ws n _ hts) (by simpa only [svrRename] using svrRename_ws n _ hus)
  · intro σ t u _ hw ih
    rw [svrRename_subst, svrRename_subst]; exact .subst ih (fun v => ⟨svrRename_ws n _ (hw v).1, by rw [svrRename_sort]; exact (hw v).2⟩)
  · intro e he hw
    have hh := EqE.eq e he hw
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> simpa only [svrRename, List.map_cons, List.map_nil] using hh
  · exact .nil
  · intro a b as bs _ _ ih ihs; exact .cons ih ihs

theorem svrStable_fn : ∀ f ∈ thy.sig.symbols, svrStable (MD.fn f) := by
  intro f hf
  have hv : ∀ t ∈ MD.args f.arity, ∃ v : Var, t = .var v ∧ v.sort = .msg := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    exact ⟨_, rfl, rfl⟩
  have hm : ∀ t ∈ MD.args f.arity, svrMsg t := by
    intro t ht; obtain ⟨v, rfl, h⟩ := hv t ht; simp [svrMsg, h]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp t ht
    simp [MD.fn, Multiset.mem_add] at hp
    rcases hp with ⟨u, hu, rfl⟩ | rfl
    · obtain ⟨v,rfl,hs⟩ := hv u hu
      have : t = .var v := by simpa [kFact] using ht
      subst t; exact ⟨hm _ hu, by simp [svrRename]⟩
    · have : t = .app f (MD.args f.arity) := by simpa [kFact] using ht
      subst t
      refine ⟨svrMsg_app _ _ hf (by simp [MD.args]) hm, ?_⟩
      intro n; rw [svrRename]; congr 1
      conv_rhs => rw [← List.map_id (MD.args f.arity)]
      apply List.map_congr_left
      intro u hu; obtain ⟨v,rfl,_⟩ := hv u hu; simp [svrRename]
  · simp [MD.fn, kFact]
  · intro p hp t ht v hv'
    have : p = kFact (.app f (MD.args f.arity)) := by simpa [MD.fn] using hp
    subst p
    have : t = .app f (MD.args f.arity) := by simpa [kFact] using ht
    subst t
    obtain ⟨u,hu,hvu⟩ := List.mem_flatMap.1 (by simpa only [svrVars] using hv')
    obtain ⟨w,rfl,_⟩ := hv u hu
    have : v = w := by simpa [svrVars] using hvu
    subst v
    right
    exact ⟨kFact (.var w), by simp [MD.fn]; exact ⟨_,hu,rfl⟩, .var w, by simp [kFact], by simp [svrObs]⟩

noncomputable def svrQclass (t : Term) : svrMQ := by
  classical
  exact if h : svrMsg t then svrQmk ⟨t,h⟩ else svrQmk svrTrue

noncomputable def svrQsub (ρ : Var → svrMQ) : Subst :=
  fun v => if v.sort = .msg then (svrQrep (ρ v)).1 else v.sort.default

theorem svrQsub_ws : ∀ ρ, (svrQsub ρ).wellSorted thy.sig := by
  intro ρ v
  unfold svrQsub
  split
  · rename_i h; exact ⟨(svrQrep (ρ v)).2.1, by rw [h]; exact (svrQrep (ρ v)).2.2⟩
  · exact ⟨TSort.default_wellSorted _ _, TSort.default_sort _⟩

theorem svrClean_fact : ∀ n f, (Term.const (.fresh n)) ∉ (svrRenameF n f).subTerms := by
  intro n f
  unfold Fact.subTerms svrRenameF
  change _ ∉ Term.argSubTerms (f.args.map (svrRename n))
  induction f.args with
  | nil => simp [Term.argSubTerms]
  | cons t ts ih => simpa [Term.argSubTerms, svrRename_clean] using ih

theorem svrStable_md : ∀ r ∈ thy.protocol, (r ∉ thy.rules) → svrStable r := by
  intro r hr hn
  rcases Theory.mem_allRules.1 hr with hp|h|h|h|h|⟨f,hf,rfl⟩
  · exact (hn hp).elim
  all_goals first | exact svrStable_fn _ hf | (subst r; simp [svrStable, MD.out, MD.inn, MD.fresh, MD.pub, kFact, frFact, MD.x, svrMsg, svrVars, svrObs, svrRename, TSort.subsort, Multiset.mem_add])

theorem svrPub_fixed : ∀ n (σ : Subst), σ.valuation thy.sig → ∀ v, v.sort = .pub → svrRename n (σ v) = σ v := by
  intro n σ hσ v hv
  have hg := hσ.1 v
  have hs := (hσ.2 v).2
  rw [hv] at hs
  cases e : σ v with
  | const c => cases c <;> simp_all [TSort.subsort, svrRename, svrRenameC]
  | var w => simp_all
  | app f ts => simp_all [TSort.subsort]

theorem svrNoFresh_fix : ∀ n f, (Term.const (.fresh n)) ∉ f.subTerms → svrRenameF n f = f := by
  intro n f h
  cases f with
  | mk sym ts =>
    suffices hh : ∀ ts : List Term, (.const (.fresh n) : Term) ∉ Term.argSubTerms ts → ts.map (svrRename n) = ts by
      exact congrArg (TamarinLib.Fact.mk sym) (hh ts h)
    intro ts ht
    induction ts with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, svrRename_avoid n a (fun k => ht (Or.inl k)), ih (fun k => ht (Or.inr k))]

theorem svrQbase_eval : ∀ (ρ : Var → svrQbase.V) (σ : Subst), σ.wellSorted thy.sig → ∀ t, svrMsg t → (∀ v ∈ svrVars t, ρ v = svrQclass (σ v)) → svrQbase.eval ρ t = svrQclass (t.subst σ) := by
  intro ρ σ hσ t
  refine Term.rec (motive_1 := fun t => svrMsg t → (∀ v ∈ svrVars t, ρ v = svrQclass (σ v)) → svrQbase.eval ρ t = svrQclass (t.subst σ)) (motive_2 := fun ts => ∀ t ∈ ts, svrMsg t → (∀ v ∈ svrVars t, ρ v = svrQclass (σ v)) → svrQbase.eval ρ t = svrQclass (t.subst σ)) ?_ ?_ ?_ ?_ ?_ t
  · intro c h _; change svrQbase.const c = svrQclass (.const c); simp only [svrQbase, svrQclass, dif_pos h.2, dif_pos h]
  · intro v _ h; exact h v (by simp [svrVars])
  · intro f ts ih h hv
    obtain ⟨hf, hn, ht⟩ := (Term.wellSorted_app ..).1 h.1
    let xs : List svrMTerm := ts.attach.map (fun a => ⟨a.1.subst σ, svrMsg_subst σ hσ a.1 ⟨(ht _ a.2).2, (ht _ a.2).1⟩⟩)
    have hx : xs.map Subtype.val = ts.map (Term.subst σ) := by simp [xs, List.map_map, Function.comp_def, List.attach_map_val]
    have hl : (xs.map Subtype.val).length = xs.length := List.length_map _
    have hlen : f.arity = xs.length := by rw [hx, List.length_map] at hl; omega
    have he : ts.map (svrQbase.eval ρ) = xs.map svrQmk := by
      rw [show xs.map svrQmk = ts.map (fun t => svrQclass (t.subst σ)) by
        simp only [xs, List.map_map]; rw [List.map_subtype (g := fun t => svrQclass (t.subst σ))] <;> first | rw [List.unattach_attach] | (intro a ha; symm; exact dif_pos (svrMsg_subst σ hσ a ⟨(ht a ha).2,(ht a ha).1⟩))]
      apply List.map_congr_left
      intro a ha
      exact ih a ha ⟨(ht a ha).2, (ht a ha).1⟩ (fun v hv' => hv v (by rw [svrVars]; exact List.mem_flatMap.2 ⟨a,ha,hv'⟩))
    change svrQfn f (svrQbase.evalList ρ ts) = _
    rw [Model.evalList_eq_map, he]
    rw [svrQfn_eval f xs hf hlen, svrQclass, dif_pos (svrMsg_subst σ hσ _ h)]
    apply congrArg svrQmk
    apply Subtype.ext
    simpa only [Term.subst_app'] using congrArg (Term.app f) hx
  · simp
  · intro a as ha hs b hb; rcases List.mem_cons.1 hb with (rfl | hb)
    · exact ha
    · exact hs b hb

theorem svrRename_fact_subst : ∀ n (σ : Subst) (f : TamarinLib.Fact), (∀ t ∈ f.args, svrRename n t = t) → svrRenameF n (f.subst σ) = f.subst (fun v => svrRename n (σ v)) := by
  intro n σ f h
  apply congrArg (TamarinLib.Fact.mk f.symbol)
  change (f.args.map (Term.subst σ)).map (svrRename n) = f.args.map (Term.subst (fun v => svrRename n (σ v)))
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_apply, svrRename_subst, h t ht]

theorem svrRename_feq : ∀ n {f g}, Fact.EqE thy.equations thy.sig f g → Fact.EqE thy.equations thy.sig (svrRenameF n f) (svrRenameF n g) := by
  intro n f g h
  refine ⟨h.1, ?_⟩
  change List.Forall₂ svrEq (f.args.map (svrRename n)) (g.args.map (svrRename n))
  refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 ?_)
  exact h.2.imp (fun a b => svrRename_eq n)

theorem svrVars_cong : ∀ (σ τ : Subst), σ.wellSorted thy.sig → τ.wellSorted thy.sig → ∀ t, svrMsg t → (∀ v ∈ svrVars t, svrEq (σ v) (τ v)) → svrEq (t.subst σ) (t.subst τ) := by
  intro σ τ hσ hτ t
  refine Term.rec (motive_1 := fun t => svrMsg t → (∀ v ∈ svrVars t, svrEq (σ v) (τ v)) → svrEq (t.subst σ) (t.subst τ)) (motive_2 := fun ts => (∀ t ∈ ts, svrMsg t) → (∀ v ∈ ts.flatMap svrVars, svrEq (σ v) (τ v)) → List.Forall₂ svrEq (ts.map (Term.subst σ)) (ts.map (Term.subst τ))) ?_ ?_ ?_ ?_ ?_ t
  · intro c _ _; exact .refl _
  · intro v _ h; exact h v (by simp [svrVars])
  · intro f ts ih hw hv
    have hsw := (svrMsg_subst σ hσ _ hw).1
    have htw := (svrMsg_subst τ hτ _ hw).1
    simp only [Term.subst_app'] at hsw htw ⊢
    exact EqE.app f (ih (fun t ht => ⟨((Term.wellSorted_app ..).1 hw.1 |>.2.2 t ht).2, ((Term.wellSorted_app ..).1 hw.1 |>.2.2 t ht).1⟩) (by simpa only [svrVars] using hv)) hsw htw
  · intro _ _; exact .nil
  · intro a as ha hs hw hv
    exact .cons (ha (hw a (by simp)) (fun v h => hv v (List.mem_flatMap.2 ⟨a, by simp, h⟩))) (hs (fun t ht => hw t (by simp [ht])) (fun v h => by obtain ⟨t,ht,hv'⟩ := List.mem_flatMap.1 h; exact hv v (List.mem_flatMap.2 ⟨t, by simp [ht], hv'⟩)))

theorem svrQprobe_fst : ∀ (ρ : Var → svrQprobe.V) t, (svrQprobe.eval ρ t).1 = svrQbase.eval (fun v => (ρ v).1) t := by
  intro ρ t
  refine Term.rec (motive_1 := fun t => (svrQprobe.eval ρ t).1 = svrQbase.eval (fun v => (ρ v).1) t) (motive_2 := fun ts => (ts.map (svrQprobe.eval ρ)).map Prod.fst = ts.map (svrQbase.eval (fun v => (ρ v).1))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih
    exact (congrArg (svrQfn f) ((congrArg (List.map Prod.fst) (Model.evalList_eq_map svrQprobe ρ ts)).trans (ih.trans (Model.evalList_eq_map svrQbase (fun v => (ρ v).1) ts).symm)))
  · rfl
  · intro a as ha hs; change (svrQprobe.eval ρ a).1 :: _ = _; rw [ha, hs]; rfl

theorem svrForall2_at : ∀ {xs ys : List Term}, List.Forall₂ svrEq xs ys → ∀ t ∈ xs, ∃ u ∈ ys, svrEq t u := by
  intro xs ys he
  induction he with
  | nil => simp
  | cons h hs ih =>
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨_, by simp, h⟩
    · obtain ⟨u,hu,he⟩ := ih t ht
      exact ⟨u, List.mem_cons_of_mem _ hu, he⟩

theorem svrQsub_val : ∀ (ρ : Var → svrMQ) v, v.sort = .msg → ρ v = svrQclass (svrQsub ρ v) := by
  intro ρ v hv
  rw [svrQsub, if_pos hv, svrQclass, dif_pos (svrQrep (ρ v)).2]
  exact (Classical.choose_spec (Quotient.exists_rep (ρ v))).symm

theorem svrSubterm_at : ∀ {t : Term} {ts : List Term}, t ∈ Term.argSubTerms ts → ∃ u ∈ ts, t ∈ u.subTerms := by
  intro t ts
  induction ts with
  | nil => simp [Term.argSubTerms]
  | cons a as ih =>
    intro h
    rcases (show t ∈ a.subTerms ∨ t ∈ Term.argSubTerms as from h) with h|h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨u,hu,h⟩ := ih h
      exact ⟨u,List.mem_cons_of_mem _ hu,h⟩

theorem svrQclass_eq : ∀ {a b}, svrMsg a → svrMsg b → (svrQclass a = svrQclass b ↔ svrEq a b) := by
  intro a b ha hb
  unfold svrQclass
  rw [dif_pos ha, dif_pos hb]
  exact ⟨fun h => Quotient.exact (s := svrMSetoid) (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) h, fun h => Quotient.sound (s := svrMSetoid) (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) h⟩

theorem svrObs_eq : (∀ a b, svrMsg a → svrMsg b → svrEq (.app ⟨"pk",1⟩ [a]) (.app ⟨"pk",1⟩ [b]) → svrEq a b) → ∀ (σ τ : Subst), σ.wellSorted thy.sig → τ.wellSorted thy.sig → ∀ t, svrMsg t → svrEq (t.subst σ) (t.subst τ) → ∀ v ∈ svrObs t, svrEq (σ v) (τ v) := by
  intro hpk σ τ hσ hτ t
  have hm : ∀ (f : FunctionSymbol) (ts : List Term), svrMsg (.app f ts) → ∀ x ∈ ts, svrMsg x := by
    intro f ts h x hx
    exact ⟨((Term.wellSorted_app ..).1 h.1 |>.2.2 x hx).2, ((Term.wellSorted_app ..).1 h.1 |>.2.2 x hx).1⟩
  induction t using svrObs.induct with
  | case1 w =>
    intro _ he v hv
    have : v = w := by simpa [svrObs] using hv
    subst v; exact he
  | case2 a b ia ib =>
    intro ht he v hv
    have ha : svrMsg a := hm _ _ ht a (by simp)
    have hb : svrMsg b := hm _ _ ht b (by simp)
    have hp := svrPair_proj _ _ _ _ (svrMsg_subst σ hσ _ ha) (svrMsg_subst σ hσ _ hb) (svrMsg_subst τ hτ _ ha) (svrMsg_subst τ hτ _ hb) (by simpa using he)
    rw [svrObs, List.mem_append] at hv
    exact hv.elim (ia ha hp.1 v) (ib hb hp.2 v)
  | case3 a ia =>
    intro ht he v hv
    have ha : svrMsg a := hm _ _ ht a (by simp)
    exact ia ha (hpk _ _ (svrMsg_subst σ hσ _ ha) (svrMsg_subst τ hτ _ ha) (by simpa using he)) v (by simpa only [svrObs] using hv)
  | case4 t h1 h2 h3 =>
    intro _ _ v hv
    rw [svrObs.eq_4 t h1 h2 h3] at hv
    exact (List.not_mem_nil hv).elim

theorem svrStable_msr12 : (∀ r ∈ thy.protocol, svrStable r) → MSR1 thy.protocol ∧ MSR2 thy.protocol := by
  intro h
  constructor
  · intro r hr f hf t ht
    cases t with
    | var v => rfl
    | app g ts => rfl
    | const c =>
      cases c with
      | pub x => rfl
      | time q => rfl
      | fresh n =>
        obtain ⟨u,hu,ht⟩ := svrSubterm_at ht
        have hc := svrRename_clean n u
        rw [(h r hr).1 f hf u hu |>.2 n] at hc
        exact (hc ht).elim
  · intro r hr x hx
    exact (h r hr).2.1 _ hx rfl

theorem svrFixed_prem : ∀ n (r r' : Rule) (σ : Subst), svrStable r → (r.subst σ).EqE thy.equations thy.sig r' → (∀ f ∈ r'.prems, (Term.const (.fresh n)) ∉ f.subTerms) → ∀ p ∈ r.prems, TamarinLib.Fact.EqE thy.equations thy.sig (p.subst σ) (p.subst (fun v => svrRename n (σ v))) := by
  intro n r r' σ hs he hn p hp
  obtain ⟨g,hg,hpg⟩ := he.2.1.mem (show p.subst σ ∈ (r.subst σ).prems by rw [Rule.subst_prems]; exact Multiset.mem_map_of_mem _ hp)
  have hh := svrRename_feq n hpg
  rw [svrNoFresh_fix n g (hn g hg), svrRename_fact_subst n σ p (fun t ht => (hs.1 p (by simp [hp]) t ht).2 n)] at hh
  exact hpg.trans hh.symm

theorem svrQprobe_sat_of : svrQbase.Satisfies thy.equations → svrQprobe.Satisfies thy.equations := by
  intro hb e he ρ
  apply Prod.ext
  · rw [svrQprobe_fst, svrQprobe_fst]; exact hb e he _
  · have hb' := hb e he (fun v => (ρ v).2)
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
    all_goals first | exact hb' | (change svrQmk svrTrue = svrQfn ⟨"true",0⟩ []; exact (svrQfn_eval _ [] (by simp [thy]) rfl).symm)

theorem svrQbase_sat_of : (∀ e ∈ thy.equations, e.wellSorted thy.sig ∧ svrMsg e.lhs ∧ svrMsg e.rhs ∧ ∀ v ∈ svrVars e.lhs ++ svrVars e.rhs, v.sort = .msg) → svrQbase.Satisfies thy.equations := by
  intro h e he ρ
  obtain ⟨hw,hl,hr,hv⟩ := h e he
  have e1 := svrQbase_eval ρ (svrQsub ρ) (svrQsub_ws ρ) _ hl (fun v h => svrQsub_val ρ v (hv v (List.mem_append_left _ h)))
  have e2 := svrQbase_eval ρ (svrQsub ρ) (svrQsub_ws ρ) _ hr (fun v h => svrQsub_val ρ v (hv v (List.mem_append_right _ h)))
  exact e1.trans ((svrQclass_eq (svrMsg_subst _ (svrQsub_ws ρ) _ hl) (svrMsg_subst _ (svrQsub_ws ρ) _ hr)).2 (EqE.ax _ _ he hw (svrQsub_ws ρ)) |>.trans e2.symm)

theorem svrPk_cancel_of : svrQprobe.Satisfies thy.equations → ∀ a b, svrMsg a → svrMsg b → svrEq (.app ⟨"pk",1⟩ [a]) (.app ⟨"pk",1⟩ [b]) → svrEq a b := by
  intro hs a b ha hb h
  let σ : Subst := Term.var
  have hσ : σ.wellSorted thy.sig := fun v => ⟨by simp [σ], by simp [σ]⟩
  let ρ : Var → svrQprobe.V := fun v => (svrQclass (.var v), svrQclass (.var v))
  have h' := congrArg Prod.snd (Model.eval_sound hs ρ h)
  change (svrQprobe.eval ρ a).1 = (svrQprobe.eval ρ b).1 at h'
  rw [svrQprobe_fst ρ a, svrQprobe_fst ρ b] at h'
  have he : ∀ t : Term, t.subst σ = t := by
    intro t
    refine Term.rec (motive_1 := fun t => t.subst σ = t) (motive_2 := fun ts => ts.map (Term.subst σ) = ts) ?_ ?_ ?_ ?_ ?_ t
    · intro c; rfl
    · intro v; rfl
    · intro f ts ih; simp only [Term.subst_app',ih]
    · rfl
    · intro a as ha ih; simp only [List.map_cons, ha, ih]
  have e1 := svrQbase_eval (fun v => (ρ v).1) σ hσ a ha (fun _ _ => rfl)
  have e2 := svrQbase_eval (fun v => (ρ v).1) σ hσ b hb (fun _ _ => rfl)
  rw [he a] at e1
  rw [he b] at e2
  exact (svrQclass_eq ha hb).1 (e1.symm.trans (h'.trans e2))

theorem svrStable_msr3 : (∀ a b, svrMsg a → svrMsg b → svrEq (.app ⟨"pk",1⟩ [a]) (.app ⟨"pk",1⟩ [b]) → svrEq a b) → (∀ r ∈ thy.protocol, svrStable r) → MSR3 thy.equations thy.sig thy.protocol := by
  classical
  intro hpk hs ρ hρ ρ' he t ht
  obtain ⟨f, hf, htf, hfresh⟩ := ht _ (FactMultiset.EqE.refl _ _ _)
  cases t with
  | var v => exact Bool.noConfusion hfresh
  | app f ts => exact Bool.noConfusion hfresh
  | const c =>
    cases c with
    | pub p => exact Bool.noConfusion hfresh
    | time q => exact Bool.noConfusion hfresh
    | fresh n =>
      by_contra! hn
      have hn' : ∀ f ∈ ρ'.prems, Term.const (.fresh n) ∉ f.subTerms := fun f hf ht => hn f hf ht rfl
      obtain ⟨r, hr, σ, hσ, rfl⟩ := hρ
      have hsr := hs r hr
      let τ : Subst := fun v => svrRename n (σ v)
      have hτ : τ.wellSorted thy.sig := fun v => ⟨svrRename_ws n _ (hσ.2 v).1, by dsimp only [τ]; rw [svrRename_sort]; exact (hσ.2 v).2⟩
      have hc : (r.subst σ).concs.EqE thy.equations thy.sig ((r.subst σ).concs.map (svrRenameF n)) := by
        rw [Rule.subst_concs, Multiset.map_map]
        apply Multiset.rel_map.2
        apply Multiset.rel_refl_of_refl_on
        intro f hf
        change TamarinLib.Fact.EqE thy.equations thy.sig (f.subst σ) (svrRenameF n (f.subst σ))
        rw [svrRename_fact_subst n σ f (fun t ht => (hsr.1 f (by simp [hf]) t ht).2 n)]
        refine ⟨rfl, ?_⟩
        simp only [Fact.subst_args]
        apply List.forall₂_map_left_iff.2
        apply List.forall₂_map_right_iff.2
        apply List.forall₂_same.2
        intro t htf
        apply svrVars_cong σ τ hσ.2 hτ t (hsr.1 f (by simp [hf]) t htf).1
        intro v hv
        rcases hsr.2.2 f hf t htf v hv with hvp | ⟨p,hp,u,hu,hobs⟩
        · exact EqE.of_eq (svrPub_fixed n σ hσ v hvp).symm
        · have hpeq := (svrFixed_prem n r ρ' σ hsr he hn' p hp).2
          have hu' : svrEq (u.subst σ) (u.subst τ) := List.forall₂_same.1 (List.forall₂_map_right_iff.1 (List.forall₂_map_left_iff.1 hpeq)) _ hu
          exact svrObs_eq hpk σ τ hσ.2 hτ u (hsr.1 p (by simp [hp]) u hu).1 hu' v hobs
      obtain ⟨g,hg,hg'⟩ := ht _ (he.2.2.2.symm.trans hc)
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.1 hg
      exact svrClean_fact n a hg'.1

structure ExSpec where
  r : Rule
  p : List Fact
  a : List Fact
  c : List Fact
  ep : (p : Multiset Fact) = r.prems
  ea : (a : Multiset Fact) = r.acts
  ec : (c : Multiset Fact) = r.concs

inductive ExCmd where
  | fresh (n : String)
  | fire (spec : ExSpec) (vals : List (Var × Term))

structure ExConf where
  st : List Fact
  tr : List (List Fact)
  ns : List Term

def exStart : ExConf := ⟨[], [], []⟩

def exLin (l : List Fact) : List Fact := l.filter (fun f => !f.symbol.persistent)

def exTmp (s : ExSpec) (l : List (Var × Term)) : Fact → Fact := Fact.subst (Subst.ofList l)

def exRest (q : ExConf) (s : ExSpec) (l : List (Var × Term)) : List Fact :=
  q.st.diff ((exLin s.p).map (exTmp s l))

def exNext (q : ExConf) : ExCmd → ExConf
  | .fresh n => ⟨q.st ++ [frFact (.const (.fresh n))], q.tr ++ [[]], .const (.fresh n) :: q.ns⟩
  | .fire s l => ⟨exRest q s l ++ s.c.map (exTmp s l), q.tr ++ [s.a.map (exTmp s l)], q.ns⟩

def exConfRun (q : ExConf) : Prop := Run thy.equations thy.sig thy.protocol q.st q.tr q.ns

def exCheck (q : ExConf) : ExCmd → Prop
  | .fresh n => .const (.fresh n) ∉ q.ns
  | .fire s l => s.r ∈ thy.protocol ∧ (∀ p ∈ l, p.2.isGround = true ∧ p.2.wellSorted thy.sig ∧ p.2.sort ≼ p.1.sort) ∧
    (q.st : Multiset Fact) = ↑((exLin s.p).map (exTmp s l) ++ exRest q s l) ∧
    (∀ p ∈ s.p, p.symbol.persistent = true → exTmp s l p ∈ q.st) ∧ ∀ f ∈ s.c, f.symbol.name ≠ "Fr"

def exP (s : String) : Term := .const (.pub s)
def exN (s : String) : Term := .const (.fresh s)
def exUn (s : String) (a : Term) : Term := .app ⟨s, 1⟩ [a]
def exBin (s : String) (a b : Term) : Term := .app ⟨s, 2⟩ [a,b]
def exV (s : String) (t : Term) : Var × Term := (⟨s, .msg⟩, t)
def exPV (s n : String) : Var × Term := (⟨s, .pub⟩, exP n)
def exNV (s n : String) : Var × Term := (⟨s, .fresh⟩, exN n)
def exA (sym : String) (b : Bool) (args : List Term) : Fact := ⟨⟨sym,b,args.length⟩,args⟩

def exFwd (s r : String) (m : Term) : ExCmd :=
  .fire ⟨rule_forward, _, _, _, rfl, rfl, rfl⟩ [exPV "sender" s, exPV "receiver" r, exV "msg" m]

def exCreate (s : String) : ExCmd := .fire ⟨rule_create_server, _, _, _, rfl, rfl, rfl⟩ [exPV "sid" s]

def exPwBase : Term := exUn "h" (exN "pw")
def exBlind : Term := exBin "exp" exPwBase (exN "b")
def exHash (a : Term) : Term := exUn "h" (exBin "pair" (exN "pw") a)
def exSc (k : String) : Term := exN ("k" ++ k)
def exSh (k : String) : Term := exN ("s" ++ k)
def exAuth : Term := exHash (exBin "exp" exPwBase (exBin "sadd" (exSc "1") (exBin "sadd" (exSc "2") (exSc "3"))))
def exRes (k : String) : Term := exBin "exp" exBlind (exSc k)
def exAuth' : Term := exHash (exBin "exp" (exBin "padd" (exRes "1") (exBin "padd" (exRes "2") (exRes "3"))) (exUn "inv" (exN "b")))
def exK (a : Term) (k : String) : Term := exBin "KDF" a (exP k)
def exVerifyKey (k : String) : Term := exUn "pk" (exK exAuth k)
def exPayload (k : String) : Term := exBin "pair" (exP "c") (exBin "pair" (exSc k) (exBin "pair" (exSh k) (exVerifyKey k)))
def exShares : Term := exBin "union" (exBin "union" (exSh "1") (exSh "2")) (exSh "3")
def exCipher : Term := exBin "senc" (exN "secret") (exBin "KDF" exShares exAuth)
def exPlain : Term := exBin "sdec" exCipher (exBin "KDF" exShares exAuth')
def exRequest : Term := exBin "pair" (exP "c") exBlind
def exServer (k : String) : String := "s" ++ k
def exChallenge (k : String) : Term := exUn "h" (exBin "pair" (exP "c") (exBin "pair" (exP (exServer k)) exBlind))
def exRand (k : String) : Term := exN ("r" ++ k)
def exR (k : String) : Term := exUn "pk" (exRand k)
def exSign (k : String) : Term := .app ⟨"revealSign",3⟩ [exChallenge k, exRand k, exK exAuth' k]
def exProofMsg (k : String) : Term := exBin "pair" (exSign k) (exR k)

def exClient : List (Var × Term) := [exPV "cid" "c", exNV "pw" "pw"]
def exServers : List (Var × Term) := [exPV "sid1" "s1", exPV "sid2" "s2", exPV "sid3" "s3"]
def exServerParams (k : String) : List (Var × Term) :=
  [exPV "sid" (exServer k), exPV "cid" "c", exPV "client" "c", exV "koprf_share" (exSc k), exV "s_enc_share" (exSh k), exV "kvfy" (exVerifyKey k), exV "bhpw" exBlind, exV "sig" (exSign k), exV "R" (exR k)]

def exRegS (k : String) : ExCmd := .fire ⟨rule_server_register, _, _, _, rfl, rfl, rfl⟩ (exServerParams k)
def exRecS1 (k : String) : ExCmd := .fire ⟨rule_server_reconstruct_phase1, _, _, _, rfl, rfl, rfl⟩ (exServerParams k)
def exRecS2 (k : String) : ExCmd := .fire ⟨rule_server_reconstruct_phase2, _, _, _, rfl, rfl, rfl⟩ (exServerParams k)

def exCmds : List ExCmd :=
  [exCreate "s1", exCreate "s2", exCreate "s3", .fresh "pw", .fresh "secret",
   .fire ⟨rule_client_initialise, _, _, _, rfl, rfl, rfl⟩ (exClient ++ [exNV "secret" "secret"]),
   .fresh "k1", .fresh "k2", .fresh "k3", .fresh "s1", .fresh "s2", .fresh "s3",
   .fire ⟨rule_client_register, _, _, _, rfl, rfl, rfl⟩ (exClient ++ exServers ++ [exNV "secret" "secret", exNV "koprf1" "k1", exNV "koprf2" "k2", exNV "koprf3" "k3", exNV "s_enc1" "s1", exNV "s_enc2" "s2", exNV "s_enc3" "s3"]),
   exFwd "c" "s1" (exPayload "1"), exRegS "1", exFwd "c" "s2" (exPayload "2"), exRegS "2", exFwd "c" "s3" (exPayload "3"), exRegS "3",
   .fresh "b", .fire ⟨rule_client_reconstruct_phase1, _, _, _, rfl, rfl, rfl⟩ (exClient ++ exServers ++ [exNV "b" "b"]),
   exFwd "c" "s1" exRequest, exRecS1 "1", exFwd "s1" "c" (exRes "1"),
   exFwd "c" "s2" exRequest, exRecS1 "2", exFwd "s2" "c" (exRes "2"),
   exFwd "c" "s3" exRequest, exRecS1 "3", exFwd "s3" "c" (exRes "3"),
   .fresh "r1", .fresh "r2", .fresh "r3",
   .fire ⟨rule_client_reconstruct_phase2, _, _, _, rfl, rfl, rfl⟩ (exClient ++ exServers ++ [exNV "b" "b", exNV "r1" "r1", exNV "r2" "r2", exNV "r3" "r3", exV "z1" (exRes "1"), exV "z2" (exRes "2"), exV "z3" (exRes "3")]),
   exFwd "c" "s1" (exProofMsg "1"), exRecS2 "1", exFwd "s1" "c" (exSh "1"),
   exFwd "c" "s2" (exProofMsg "2"), exRecS2 "2", exFwd "s2" "c" (exSh "2"),
   exFwd "c" "s3" (exProofMsg "3"), exRecS2 "3", exFwd "s3" "c" (exSh "3"),
   .fire ⟨MD.out, _, _, _, rfl, rfl, rfl⟩ [exV "x.0" exCipher],
   .fire ⟨MD.inn, _, _, _, rfl, rfl, rfl⟩ [exV "x.0" exCipher],
   .fire ⟨rule_client_reconstruct_finish, _, _, _, rfl, rfl, rfl⟩ (exClient ++ exServers ++ [exV "kauth" exAuth', exV "s_enc1" (exSh "1"), exV "s_enc2" (exSh "2"), exV "s_enc3" (exSh "3"), exV "encrypted_secret" exCipher])]

def exFinal : ExConf := exCmds.foldl exNext exStart
def exTrace : List (List Fact) := exFinal.tr

theorem exNext_run : ∀ q cmd, exConfRun q → exCheck q cmd → exConfRun (exNext q cmd) := by
  intro q cmd h hv
  cases cmd with
  | fresh n => exact Run.freshValue n h hv
  | fire s l =>
    rcases hv with ⟨hr,hv,hs,hp,hc⟩
    refine Run.step_exact s.r (Subst.ofList l) (exRest q s l) h hr (Subst.valuation_ofList _ hv) ?_ ?_ ?_ ?_ ?_
    · rw [← s.ep, lfacts, Multiset.filter_coe, Multiset.map_coe, Multiset.coe_add]
      exact hs
    · rw [← s.ep]; exact hp
    · rw [← s.ea, Multiset.map_coe]; rfl
    · rw [← s.ec, Multiset.map_coe, Multiset.coe_add]; rfl
    · rw [← s.ec]; exact hc

def exPos (x : Rat) : Rat := if 0 ≤ x then x + 1 else (1 - x)⁻¹
def exSigned (x : Rat) : Rat := if 1 ≤ x then x - 1 else 1 - x⁻¹
abbrev ExCarrier := Nat → Rat

def exPair (a b : ExCarrier) : ExCarrier := fun i => if i % 2 = 0 then a (i / 2) else b (i / 2)
def exFst (a : ExCarrier) : ExCarrier := fun i => a (2*i)
def exSnd (a : ExCarrier) : ExCarrier := fun i => a (2*i+1)
def exMFn : FunctionSymbol → List ExCarrier → ExCarrier
  | ⟨"fst", _⟩, [a] => exFst a
  | ⟨"snd", _⟩, [a] => exSnd a
  | ⟨"pair", _⟩, [a,b] => exPair a b
  | ⟨"senc", _⟩, [a,b] => exPair a b
  | ⟨"sdec", _⟩, [a,_] => exFst a
  | ⟨"revealSign", _⟩, [a,_,_] => a
  | ⟨"getMessage", _⟩, [a] => a
  | ⟨"padd", _⟩, [a,b] => fun i => a i + b i
  | ⟨"union", _⟩, [a,b] => fun i => a i + b i
  | ⟨"pneg", _⟩, [a] => fun i => -a i
  | ⟨"exp", _⟩, [a,b] => fun i => a i * exPos (b i)
  | ⟨"mult", _⟩, [a,b] => fun i => exSigned (exPos (a i) * exPos (b i))
  | ⟨"sadd", _⟩, [a,b] => fun i => exSigned (exPos (a i) + exPos (b i))
  | ⟨"inv", _⟩, [a] => fun i => exSigned (exPos (a i))⁻¹
  | _, _ => fun _ => 0

def exM : Model := ⟨ExCarrier, fun c _ => match c with
  | .pub "c" => 1
  | .pub "s1" => 2
  | .pub "s2" => 3
  | .pub "s3" => 4
  | _ => 0, exMFn⟩

def exHits (tr : List (List Fact)) (s : FactSymbol) : List (Fact × Nat) :=
  tr.zipIdx.flatMap fun (fs,i) => (fs.filter (fun f => f.symbol == s)).map (fun f => (f,i))

def exExecChecks : ExConf → List ExCmd → Prop
  | _, [] => True
  | q, c :: cs => exCheck q c ∧ exExecChecks (exNext q c) cs

theorem exRun_checks : ∀ cs q, exConfRun q → exExecChecks q cs → exConfRun (cs.foldl exNext q) := by
  intro cs
  induction cs with
  | nil => intro q h _; exact h
  | cons c cs ih => intro q h hc; exact ih _ (exNext_run _ _ h hc.1) hc.2

theorem exHits_at : ∀ tr f i, (f,i) ∈ exHits tr f.symbol ↔ ∃ fs, tr[i]? = some fs ∧ f ∈ fs := by
  intro tr f i
  simp only [exHits, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨fs,j⟩, h, g, ⟨hg, _⟩, he⟩
    cases he
    exact ⟨fs, List.mem_zipIdx_iff_getElem?.1 h, hg⟩
  · rintro ⟨fs,h,hf⟩
    exact ⟨(fs,i), List.mem_zipIdx_iff_getElem?.2 h, f, ⟨hf, by simp⟩, rfl⟩

theorem ex_inv_lt : ∀ {a : Rat}, 1 < a → a⁻¹ < 1 := by
  intro a h
  have hv := Rat.inv_pos.mpr (show 0 < a by grind)
  have hc := Rat.mul_inv_cancel (a := a) (show a ≠ 0 by grind)
  have hh := Rat.mul_lt_mul_of_pos_right h hv
  simpa [hc, Rat.one_mul] using hh

theorem ex_pos : ∀ a, 0 < exPos a := by
  intro a
  unfold exPos
  split
  · rename_i h
    have hh := (Rat.add_le_add_right (c := 1)).2 h
    grind [Rat.zero_add]
  · rename_i h
    have h' : a < 0 := Rat.not_le.mp h
    have hh := (Rat.add_lt_add_left (c := 1-a)).2 h'
    have hp : 0 < 1-a := by grind [Rat.sub_add_cancel, Rat.add_zero]
    exact Rat.inv_pos.mpr hp

theorem ex_lt_inv : ∀ {a : Rat}, 0 < a → a < 1 → 1 < a⁻¹ := by
  intro a h h'
  have hv := Rat.inv_pos.mpr h
  have hc := Rat.mul_inv_cancel (a := a) ((Rat.lt_iff_le_and_ne.mp h).2.symm)
  have hh := Rat.mul_lt_mul_of_pos_right h' hv
  simpa [hc, Rat.one_mul] using hh

theorem exAct_scan : ∀ tr f i θ, (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists tr) θ → ∃ g n, (g,n) ∈ exHits tr f.symbol ∧ θ.1 ⟨i,.temp⟩ = tp (n+1) ∧ Fact.EqE thy.equations thy.sig (f.subst θ.1) g := by
  intro tr f i θ h
  obtain ⟨n,ht,fs,hn,g,hg,he⟩ := (Formula.sat_act ..).mp h
  have hh : g.symbol = f.symbol := he.1.symm
  refine ⟨g,n,?_,ht,he⟩
  rw [← hh]
  exact (exHits_at _ _ _).2 ⟨fs,hn,hg⟩

theorem ex_pos_signed : ∀ {a : Rat}, 0 < a → exPos (exSigned a) = a := by
  intro a ha
  by_cases h : 1 ≤ a
  · have h₁ : 0 ≤ a-1 := by
      have hh := (Rat.add_le_add_right (c := -1)).2 h
      simpa [← Rat.sub_eq_add_neg, Rat.sub_self] using hh
    simp [exPos, exSigned, h, h₁, Rat.sub_add_cancel]
  · have hlt := Rat.not_le.mp h
    have hi := ex_lt_inv ha hlt
    have hh : 1 - a⁻¹ < 0 := by
      have hh := (Rat.add_lt_add_right (c := -(a⁻¹))).2 hi
      simpa [← Rat.sub_eq_add_neg, Rat.sub_self] using hh
    have he : 1 - (1 - a⁻¹) = a⁻¹ := by
      rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.add_comm, Rat.sub_add_cancel]
    simp [exPos, exSigned, h, Rat.not_le.mpr hh, he, Rat.inv_inv]

theorem ex_signed_pos : ∀ a : Rat, exSigned (exPos a) = a := by
  intro a
  by_cases h : 0 ≤ a
  · have he := (Rat.add_le_add_right (c := 1)).2 h
    rw [Rat.zero_add] at he
    simp [exPos, exSigned, h, he, Rat.add_sub_cancel]
  · have hlt := Rat.not_le.mp h
    have h' : 1 < 1-a := by
      have hh := (Rat.add_lt_add_left (c := 1-a)).2 hlt
      grind [Rat.sub_add_cancel, Rat.add_zero]
    have h'' := Rat.not_le.mpr (ex_inv_lt h')
    have he : 1 - (1 - a) = a := by
      rw [Rat.sub_eq_add_neg, Rat.neg_sub, Rat.add_comm, Rat.sub_add_cancel]
    simp [exPos, exSigned, h, h'', he, Rat.inv_inv]

theorem exAx : ∀ (e : Equation) (l : List (Var × Term)), e ∈ thy.equations → e.wellSorted thy.sig → (∀ p ∈ l, svrMsg p.2 ∧ p.1.sort = .msg) → svrEq (e.lhs.subst (Subst.ofList l)) (e.rhs.subst (Subst.ofList l)) := by
  intro e l he hw h
  refine EqE.ax e _ he hw (Subst.wellSorted_ofList _ ?_)
  intro p hp
  obtain ⟨hm, hs⟩ := h p hp
  rw [hs]
  exact hm

def exT (s : String) : Term := .var ⟨s,.msg⟩
def exOne : Term := .app ⟨"one",0⟩ []

def exMFn' (f : FunctionSymbol) (xs : List ExCarrier) : ExCarrier :=
  match xs with
  | [a] => if f.name = "fst" then exFst a else if f.name = "snd" then exSnd a else
      if f.name = "getMessage" then a else if f.name = "pneg" then fun i => -a i else
      if f.name = "inv" then fun i => exSigned (exPos (a i))⁻¹ else fun _ => 0
  | [a,b] => if f.name = "pair" ∨ f.name = "senc" then exPair a b else
      if f.name = "sdec" then exFst a else
      if f.name = "padd" ∨ f.name = "union" then fun i => a i + b i else
      if f.name = "exp" then fun i => a i * exPos (b i) else
      if f.name = "mult" then fun i => exSigned (exPos (a i) * exPos (b i)) else
      if f.name = "sadd" then fun i => exSigned (exPos (a i) + exPos (b i)) else fun _ => 0
  | [a,_,_] => if f.name = "revealSign" then a else fun _ => 0
  | _ => fun _ => 0

def exModel : Model := ⟨ExCarrier, exM.const, exMFn'⟩

theorem exExp_sadd : ∀ a b c, svrMsg a → svrMsg b → svrMsg c → svrEq (exBin "exp" a (exBin "sadd" b c)) (exBin "padd" (exBin "exp" a b) (exBin "exp" a c)) := by
  intro a b c ha hb hc
  exact exAx ⟨exBin "exp" (exT "x") (exBin "sadd" (exT "y") (exT "z")), exBin "padd" (exBin "exp" (exT "x") (exT "y")) (exBin "exp" (exT "x") (exT "z"))⟩ [exV "x" a, exV "y" b, exV "z" c] (by simp [exBin, exT, thy]) (by simp [exBin, exT, thy, Equation.wellSorted, Term.wellSorted, Term.sort, TSort.subsort]) (by simp [exV, ha,hb,hc])

theorem exExp_exp : ∀ a b c, svrMsg a → svrMsg b → svrMsg c → svrEq (exBin "exp" (exBin "exp" a b) c) (exBin "exp" a (exBin "mult" b c)) := by
  intro a b c ha hb hc
  exact exAx ⟨exBin "exp" (exBin "exp" (exT "x.1") (exT "x.2")) (exT "x.3"), exBin "exp" (exT "x.1") (exBin "mult" (exT "x.2") (exT "x.3"))⟩ [exV "x.1" a, exV "x.2" b, exV "x.3" c] (by simp [exBin, exT, thy]) (by simp [exBin, exT, thy, Equation.wellSorted, Term.wellSorted, Term.sort, TSort.subsort]) (by simp [exV, ha,hb,hc])

theorem exMult_eqs : (∀ a b, svrMsg a → svrMsg b → svrEq (exBin "mult" a b) (exBin "mult" b a)) ∧ (∀ a b c, svrMsg a → svrMsg b → svrMsg c → svrEq (exBin "mult" (exBin "mult" a b) c) (exBin "mult" a (exBin "mult" b c))) ∧ (∀ a, svrMsg a → svrEq (exBin "mult" a (exUn "inv" a)) exOne) ∧ (∀ a, svrMsg a → svrEq (exBin "mult" a exOne) a) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b ha hb
    refine exAx ⟨exBin "mult" (exT "x.1") (exT "x.2"), exBin "mult" (exT "x.2") (exT "x.1")⟩ [exV "x.1" a,exV "x.2" b] ?_ ?_ ?_
    · simp [exBin, exT, thy]
    · simp [exBin, exT, thy, Equation.wellSorted, Term.wellSorted]
    · simp [exV,ha,hb]
  · intro a b c ha hb hc
    refine exAx ⟨exBin "mult" (exBin "mult" (exT "x.1") (exT "x.2")) (exT "x.3"), exBin "mult" (exT "x.1") (exBin "mult" (exT "x.2") (exT "x.3"))⟩ [exV "x.1" a,exV "x.2" b,exV "x.3" c] ?_ ?_ ?_
    · simp [exBin, exT, thy]
    · simp [exBin, exT, thy, Equation.wellSorted, Term.wellSorted]
    · simp [exV,ha,hb,hc]
  · intro a ha
    refine exAx ⟨exBin "mult" (exT "x.1") (exUn "inv" (exT "x.1")), exOne⟩ [exV "x.1" a] ?_ ?_ ?_
    · simp [exBin, exUn, exOne, exT, thy]
    · simp [exBin, exUn, exOne, exT, thy, Equation.wellSorted, Term.wellSorted]
    · simp [exV,ha]
  · intro a ha
    refine exAx ⟨exBin "mult" (exT "x.1") exOne, exT "x.1"⟩ [exV "x.1" a] ?_ ?_ ?_
    · simp [exBin, exOne, exT, thy]
    · simp [exBin, exOne, exT, thy, Equation.wellSorted, Term.wellSorted]
    · simp [exV,ha]

theorem exDec : ∀ a k, svrMsg a → svrMsg k → svrEq (exBin "sdec" (exBin "senc" a k) k) a := by
  intro a k ha hk
  exact exAx ⟨exBin "sdec" (exBin "senc" (exT "x.1") (exT "x.2")) (exT "x.2"), exT "x.1"⟩ [exV "x.1" a, exV "x.2" k] (by simp [exBin, exT, thy]) (by simp [exBin, exT, thy, Equation.wellSorted, Term.wellSorted]) (by simp [exV, ha,hk])

theorem exVerify : ∀ a r k, svrMsg a → svrMsg r → svrMsg k → svrEq (.app ⟨"revealVerify",4⟩ [.app ⟨"revealSign",3⟩ [a,r,k],a,exUn "pk" r,exUn "pk" k]) (.app ⟨"true",0⟩ []) := by
  intro a r k ha hr hk
  exact exAx ⟨.app ⟨"revealVerify",4⟩ [.app ⟨"revealSign",3⟩ [exT "m",exT "r",exT "sk"], exT "m", exUn "pk" (exT "r"),exUn "pk" (exT "sk")], .app ⟨"true",0⟩ []⟩ [exV "m" a, exV "r" r, exV "sk" k] (by simp [exUn, exT, thy]) (by simp [exUn, exT, thy, Equation.wellSorted, Term.wellSorted]) (by simp [exV, ha,hr,hk])

theorem exCong : (∀ s a b, ⟨s,1⟩ ∈ thy.sig.symbols → svrMsg a → svrMsg b → svrEq a b → svrEq (exUn s a) (exUn s b)) ∧ (∀ s a b c d, ⟨s,2⟩ ∈ thy.sig.symbols → svrMsg a → svrMsg b → svrMsg c → svrMsg d → svrEq a c → svrEq b d → svrEq (exBin s a b) (exBin s c d)) := by
  constructor
  · intro s a b hs ha hb h
    apply EqE.app ⟨s,1⟩ (.cons h .nil) <;> simp [Term.wellSorted, hs, ha.1,ha.2,hb.1,hb.2]
  · intro s a b c d hs ha hb hc hd h k
    apply EqE.app ⟨s,2⟩ (.cons h (.cons k .nil)) <;> simp [Term.wellSorted, hs, ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]

theorem exModel_sat : exModel.Satisfies thy.equations := by
  set_option maxHeartbeats 6000000 in
    have hadd : ∀ a b, exPos (exSigned (exPos a + exPos b)) = exPos a + exPos b := by
      intro a b
      apply ex_pos_signed
      have h := (Rat.add_lt_add_right (c := exPos b)).2 (ex_pos a)
      have h' := ex_pos b
      grind [Rat.zero_add]
    have hm : ∀ a b, exPos (exSigned (exPos a * exPos b)) = exPos a * exPos b := fun a b => ex_pos_signed (Rat.mul_pos (ex_pos a) (ex_pos b))
    have hiv : ∀ a, exPos (exSigned (exPos a)⁻¹) = (exPos a)⁻¹ := fun a => ex_pos_signed (Rat.inv_pos.mpr (ex_pos a))
    have hi : ∀ a, exPos a * (exPos a)⁻¹ = 1 := fun a => Rat.mul_inv_cancel (a := exPos a) ((Rat.lt_iff_le_and_ne.mp (ex_pos a)).2.symm)
    have ho : exPos 0 = 1 := by simp [exPos, Rat.zero_add, Rat.le_refl]
    have hs : exSigned 1 = 0 := by rw [← ho, ex_signed_pos]
    intro e he ρ
    change Var → ExCarrier at ρ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    all_goals funext i
    all_goals simp [Model.eval_app, Model.eval_var, exModel, exMFn']
    all_goals try (simp only [exFst, exSnd, exPair]; split <;> first | (congr 1 <;> omega) | omega)
    all_goals try simp only [hm, hadd, hiv, ex_signed_pos, ho, hi, hs, Rat.mul_one, Rat.one_mul, Rat.zero_mul, Rat.add_zero, Rat.add_neg_cancel, Rat.mul_add, Rat.add_mul, Rat.mul_assoc, Rat.add_assoc]
    all_goals first | exact Rat.add_comm _ _ | exact congrArg exSigned (Rat.mul_comm _ _) | exact congrArg exSigned (Rat.add_comm _ _)

theorem exTrace_hits : (exHits exTrace ⟨"AdversaryAction",false,0⟩ = []) ∧ (exHits exTrace ⟨"PQAdversaryAction",false,0⟩ = []) ∧
(exHits exTrace ⟨"ClientRegister",false,3⟩ = [(exA "ClientRegister" false [exP "c",exN "pw",exN "secret"],12)]) ∧
(exHits exTrace ⟨"ClientReconstructPhase1",false,2⟩ = [(exA "ClientReconstructPhase1" false [exP "c",exN "pw"],20)]) ∧
(exHits exTrace ⟨"ServerReconstructPhase1",false,1⟩ = [(exA "ServerReconstructPhase1" false [exP "s1"],22),(exA "ServerReconstructPhase1" false [exP "s2"],25),(exA "ServerReconstructPhase1" false [exP "s3"],28)]) ∧
(exHits exTrace ⟨"InvolvedServers",false,4⟩ = [(exA "InvolvedServers" false [exN "pw",exP "s1",exP "s2",exP "s3"],12),(exA "InvolvedServers" false [exN "pw",exP "s1",exP "s2",exP "s3"],20)]) ∧
(exHits exTrace ⟨"ClientReconstructPhase2",false,2⟩ = [(exA "ClientReconstructPhase2" false [exP "c",exN "pw"],33)]) ∧
(exHits exTrace ⟨"ClientReconstructFinish",false,3⟩ = [(exA "ClientReconstructFinish" false [exP "c",exN "pw",exPlain],45)]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem exTrace_restr_hits : (exHits exTrace ⟨"NEQ",false,2⟩ = [(exA "NEQ" false [exP "s1",exP "adv"],0),(exA "NEQ" false [exP "s2",exP "adv"],1),(exA "NEQ" false [exP "s3",exP "adv"],2),(exA "NEQ" false [exP "c",exP "adv"],5)]) ∧
(exHits exTrace ⟨"DISTINCT",false,3⟩ = [(exA "DISTINCT" false [exP "s1",exP "s2",exP "s3"],12),(exA "DISTINCT" false [exP "s1",exP "s2",exP "s3"],20)]) ∧
(exHits exTrace ⟨"REVEAL_VERIFY",false,4⟩ = [(exA "REVEAL_VERIFY" false [exSign "1",exChallenge "1",exR "1",exVerifyKey "1"],35),(exA "REVEAL_VERIFY" false [exSign "2",exChallenge "2",exR "2",exVerifyKey "2"],38),(exA "REVEAL_VERIFY" false [exSign "3",exChallenge "3",exR "3",exVerifyKey "3"],41)]) ∧
(exHits exTrace ⟨"Server",true,1⟩ = [(exA "Server" true [exP "s1"],0),(exA "Server" true [exP "s2"],1),(exA "Server" true [exP "s3"],2)]) ∧
(∀ g i, (g,i) ∈ exHits exTrace ⟨"Communication",false,2⟩ → g.args.head? = some (exP "c") ∨ g.args[1]? = some (exP "c")) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro g i h
  change (g,i) ∈ [(exA "Communication" false [exP "c",exP "s1"],13),(exA "Communication" false [exP "c",exP "s2"],15),(exA "Communication" false [exP "c",exP "s3"],17),(exA "Communication" false [exP "c",exP "s1"],21),(exA "Communication" false [exP "s1",exP "c"],23),(exA "Communication" false [exP "c",exP "s2"],24),(exA "Communication" false [exP "s2",exP "c"],26),(exA "Communication" false [exP "c",exP "s3"],27),(exA "Communication" false [exP "s3",exP "c"],29),(exA "Communication" false [exP "c",exP "s1"],34),(exA "Communication" false [exP "s1",exP "c"],36),(exA "Communication" false [exP "c",exP "s2"],37),(exA "Communication" false [exP "s2",exP "c"],39),(exA "Communication" false [exP "c",exP "s3"],40),(exA "Communication" false [exP "s3",exP "c"],42)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩) <;> first | exact .inl rfl | exact .inr rfl

theorem exScan_intro : ∀ (f g : Fact) i θ n, (g,n) ∈ exHits exTrace g.symbol → θ.1 ⟨i,.temp⟩ = tp ((n:Rat)+1) → Fact.EqE thy.equations thy.sig (f.subst θ.1) g → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists exTrace) θ := by
  intro f g i θ n hm ht he
  obtain ⟨fs,h,hg⟩ := (exHits_at _ _ _).1 hm
  exact (Formula.sat_act ..).2 ⟨n,ht,fs,h,g,hg,he⟩

theorem exPublic_discr : ∀ n m : String, n ∈ ["adv","c","s1","s2","s3"] → m ∈ ["adv","c","s1","s2","s3"] → svrEq (exP n) (exP m) → n = m := by
  intro n m hn hm h
  have hv := congrFun (Model.eval_sound exModel_sat (fun _ _ => 0) h) 0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn hm
  rcases hn with rfl|rfl|rfl|rfl|rfl <;> rcases hm with rfl|rfl|rfl|rfl|rfl <;>
    first | rfl | (exfalso; exact (by decide : exModel.const (.pub _) 0 ≠ exModel.const (.pub _) 0) hv)

theorem exSingleton_act : ∀ (f : Fact) i θ g n, exHits exTrace f.symbol = [(g,n)] → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists exTrace) θ → θ.time i = (n : Rat) + 1 := by
  intro f i θ g n h ha
  obtain ⟨g',n',hm,ht,he⟩ := exAct_scan _ _ _ _ ha
  rw [h] at hm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hm)
  exact Valuation.time_of_eq ht

theorem exDistinct_ok : restriction_DISTINCT.holds thy.equations thy.sig (Trace.ofLists exTrace) := by
  unfold Formula.holds restriction_DISTINCT
  intro θ x y z i ha
  obtain ⟨g,n,hm,_,he⟩ := exAct_scan _ _ _ _ ha
  rw [exTrace_restr_hits.2.1] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  have hg : g = exA "DISTINCT" false [exP "s1", exP "s2", exP "s3"] := hm.elim And.left And.left
  subst g
  have h := he.2
  change List.Forall₂ svrEq [x.1,y.1,z.1] [exP "s1",exP "s2",exP "s3"] at h
  simp only [Forall2.cons_iff, Forall2.nil_iff, and_true] at h
  change ¬ ((svrEq x.1 y.1 ∨ svrEq x.1 z.1) ∨ svrEq y.1 z.1)
  rintro ((hxy|hxz)|hyz)
  · have hbad := exPublic_discr _ _ (by decide) (by decide) (h.1.symm.trans (hxy.trans h.2.1)); contradiction
  · have hbad := exPublic_discr _ _ (by decide) (by decide) (h.1.symm.trans (hxz.trans h.2.2)); contradiction
  · have hbad := exPublic_discr _ _ (by decide) (by decide) (h.2.1.symm.trans (hyz.trans h.2.2)); contradiction

theorem exOffline_ok : restriction_servers_offline.holds thy.equations thy.sig (Trace.ofLists exTrace) := by
  unfold Formula.holds restriction_servers_offline
  intro θ i j h
  have h1 : (Formula.act ⟨⟨"PQAdversaryAction",false,0⟩,[]⟩ "i").sat thy.equations thy.sig (Trace.ofLists exTrace) _ := h.1
  obtain ⟨g,n,hm,_,_⟩ := exAct_scan _ _ _ _ h1
  rw [exTrace_hits.2.1] at hm
  simp at hm

theorem exNeq_ok : restriction_NEQ.holds thy.equations thy.sig (Trace.ofLists exTrace) := by
  unfold Formula.holds restriction_NEQ
  intro θ x y i ha
  obtain ⟨g,n,hm,_,he⟩ := exAct_scan _ _ _ _ ha
  rw [exTrace_restr_hits.1] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  change ¬ svrEq x.1 y.1
  intro heq
  rcases hm with (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩) <;>
    (have h := he.2
     change List.Forall₂ svrEq [x.1,y.1] (exA _ _ _).args at h
     simp only [exA, Forall2.cons_iff, Forall2.nil_iff, and_true] at h
     have hbad := exPublic_discr _ _ (by decide) (by decide) (h.1.symm.trans (heq.trans h.2))
     contradiction)

theorem exServer1_unique : ∀ (u : Term) (i j : Nat) (g h : Fact), (g,i) ∈ exHits exTrace ⟨"ServerReconstructPhase1",false,1⟩ → (h,j) ∈ exHits exTrace ⟨"ServerReconstructPhase1",false,1⟩ → List.Forall₂ svrEq [u] g.args → List.Forall₂ svrEq [u] h.args → i = j := by
  intro u i j g h hg hh eu ev
  rw [exTrace_hits.2.2.2.2.1] at hg hh
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg hh
  rcases hg with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rcases hh with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  all_goals first | rfl | (simp only [exA, Forall2.cons_iff, Forall2.nil_iff, and_true] at eu ev; have hn := exPublic_discr _ _ (by decide) (by decide) (eu.symm.trans ev); contradiction)

theorem exServer_not_c : ∀ (u : Term) (g : Fact) n, (g,n) ∈ exHits exTrace ⟨"Server",true,1⟩ → List.Forall₂ svrEq [u] g.args → ¬ svrEq u (exP "c") := by
  intro u g n hm he hc
  rw [exTrace_restr_hits.2.2.2.1] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩) <;>
    (simp only [exA, Forall2.cons_iff, Forall2.nil_iff, and_true] at he
     have hn := exPublic_discr _ _ (by decide) (by decide) (he.symm.trans hc)
     contradiction)

theorem exCommunication_ok : restriction_communication_between_clients_and_servers.holds thy.equations thy.sig (Trace.ofLists exTrace) := by
  unfold Formula.holds restriction_communication_between_clients_and_servers
  intro θ s r i j k h
  obtain ⟨g,n,hm,_,he⟩ := exAct_scan _ _ _ _ h.1.1
  obtain ⟨gs,ns,hms,_,hes⟩ := exAct_scan _ _ _ _ h.1.2
  obtain ⟨gr,nr,hmr,_,her⟩ := exAct_scan _ _ _ _ h.2
  have hs : ¬ svrEq s.1 (exP "c") := exServer_not_c _ _ _ hms hes.2
  have hr : ¬ svrEq r.1 (exP "c") := exServer_not_c _ _ _ hmr her.2
  have hg := exTrace_restr_hits.2.2.2.2 g n hm
  have e : List.Forall₂ svrEq [s.1,r.1] g.args := he.2
  generalize g.args = xs at e hg
  cases e with
  | cons h1 e =>
    cases e with
    | cons h2 e =>
      cases e
      rcases hg with hg | hg
      · exact hs (h1.trans (EqE.of_eq (Option.some.inj hg)))
      · exact hr (h2.trans (EqE.of_eq (Option.some.inj hg)))

theorem exInvolved_eq : ∀ (g h : Fact) i j, (g,i) ∈ exHits exTrace ⟨"InvolvedServers",false,4⟩ → (h,j) ∈ exHits exTrace ⟨"InvolvedServers",false,4⟩ → g.args = h.args := by
  intro g h i j hg hh
  rw [exTrace_hits.2.2.2.2.2.1] at hg hh
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hg hh
  rw [hg.elim And.left And.left, hh.elim And.left And.left]

theorem exUnique_ok : ∀ θ : Valuation thy.sig, (match lemma_executability with | .and a _ => a | _ => .bot).sat thy.equations thy.sig (Trace.ofLists exTrace) θ := by
  intro θ
  unfold lemma_executability
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · rintro ⟨i,ha⟩
    obtain ⟨g,n,hm,_,_⟩ := exAct_scan _ _ _ _ ha
    rw [exTrace_hits.1] at hm
    simp at hm
  · intro cid pw1 pw2 s1 s2 i j h
    have hi := exSingleton_act _ _ _ _ _ exTrace_hits.2.2.1 h.1
    have hj := exSingleton_act _ _ _ _ _ exTrace_hits.2.2.1 h.2
    exact hi.trans hj.symm
  · intro cid pw1 pw2 i j h
    have hi := exSingleton_act _ _ _ _ _ exTrace_hits.2.2.2.1 h.1
    have hj := exSingleton_act _ _ _ _ _ exTrace_hits.2.2.2.1 h.2
    exact hi.trans hj.symm
  · intro sid i j h
    obtain ⟨g,n,hg,hi,e⟩ := exAct_scan _ _ _ _ h.1
    obtain ⟨f,m,hf,hj,e'⟩ := exAct_scan _ _ _ _ h.2
    have he := exServer1_unique sid.1 n m g f hg hf e.2 e'.2
    subst m
    exact (Valuation.time_of_eq hi).trans (Valuation.time_of_eq hj).symm
  · intro id s1 s2 s3 i id' s1' s2' s3' j h
    obtain ⟨g,n,hg,_,eg⟩ := exAct_scan _ _ _ _ h.1
    obtain ⟨f,m,hf,_,ef⟩ := exAct_scan _ _ _ _ h.2
    have heg : List.Forall₂ svrEq [id.1,s1.1,s2.1,s3.1] g.args := eg.2
    have hef : List.Forall₂ svrEq [id'.1,s1'.1,s2'.1,s3'.1] f.args := ef.2
    rw [exInvolved_eq _ _ _ _ hg hf] at heg
    rcases f with ⟨sym,args⟩
    change List.Forall₂ svrEq _ args at heg hef
    cases heg with
    | cons h1 hs =>
      cases hs with
      | cons h2 hs =>
        cases hs with
        | cons h3 hs =>
          cases hs with
          | cons h4 hnil =>
            cases hnil
            simp only [Forall2.cons_iff, Forall2.nil_iff, and_true] at hef
            exact ⟨⟨⟨h1.trans hef.1.symm, h2.trans hef.2.1.symm⟩, h3.trans hef.2.2.1.symm⟩, h4.trans hef.2.2.2.symm⟩

theorem exPlain_eq : svrEq exAuth' exAuth → svrEq exPlain (exN "secret") := by
  intro h
  let k := exBin "KDF" exShares exAuth
  let k' := exBin "KDF" exShares exAuth'
  have hk : svrEq k' k := by
    refine exCong.2 "KDF" exShares exAuth' exShares exAuth ?_ ?_ ?_ ?_ ?_ (EqE.refl _) h
    all_goals simp [svrMsg, exShares, exAuth, exAuth', exRes, exBlind, exPwBase, exHash, exSc, exSh, exN, exBin, exUn, Term.wellSorted, thy]
  refine EqE.trans (u := exBin "sdec" exCipher k) (exCong.2 "sdec" exCipher k' exCipher k ?_ ?_ ?_ ?_ ?_ (EqE.refl _) hk) (exDec (exN "secret") k ?_ ?_)
  all_goals simp [k,k',svrMsg, exCipher, exShares, exAuth, exAuth', exRes, exBlind, exPwBase, exHash, exSc, exSh, exN, exBin, exUn, Term.wellSorted, thy]

def exAt (n : Nat) : Dom thy.sig .temp := ⟨tp ((n : Rat) + 1), ⟨_,rfl⟩, by simp [tp]⟩
def exCidDom : Dom thy.sig .msg := ⟨exP "c", ⟨rfl,rfl⟩, by simp [exP]⟩
def exPwDom : Dom thy.sig .msg := ⟨exN "pw", ⟨rfl,rfl⟩, by simp [exN]⟩
def exSecretDom : Dom thy.sig .msg := ⟨exN "secret", ⟨rfl,rfl⟩, by simp [exN]⟩

theorem exBundle : exExecChecks exStart exCmds → (∀ θ, restriction_REVEAL_VERIFY.sat thy.equations thy.sig (Trace.ofLists exTrace) θ) → (∀ θ : Valuation thy.sig, (match lemma_executability with | .and _ a => a | _ => .bot).sat thy.equations thy.sig (Trace.ofLists exTrace) θ) → thy.ExistsTrace lemma_executability := by
  intro hrun hvr hfin
  have run : exConfRun exFinal := exRun_checks _ _ Run.nil hrun
  refine ⟨exTrace.length, Trace.ofLists exTrace, Theory.traces_of_run run, ?_, ?_⟩
  · intro f hf
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · exact exNeq_ok
    · exact exDistinct_ok
    · exact hvr
    · exact exCommunication_ok
    · exact exOffline_ok
  · intro θ
    exact ⟨exUnique_ok θ, hfin θ⟩

theorem exFinish_ok : svrEq exAuth' exAuth → ∀ θ : Valuation thy.sig, (match lemma_executability with | .and _ a => a | _ => .bot).sat thy.equations thy.sig (Trace.ofLists exTrace) θ := by
  intro h θ
  unfold lemma_executability
  refine ⟨exCidDom,exPwDom,exSecretDom,exAt 12,exAt 20,exAt 33,exAt 45,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩⟩
  · refine exScan_intro _ (exA "ClientRegister" false [exP "c",exN "pw",exN "secret"]) _ _ 12 ?_ rfl (Fact.EqE.refl _ _ _)
    rw [show (exA "ClientRegister" false [exP "c",exN "pw",exN "secret"]).symbol = ⟨"ClientRegister",false,3⟩ by rfl, exTrace_hits.2.2.1]
    exact List.mem_singleton_self _
  · refine exScan_intro _ (exA "ClientReconstructPhase1" false [exP "c",exN "pw"]) _ _ 20 ?_ rfl (Fact.EqE.refl _ _ _)
    rw [show (exA "ClientReconstructPhase1" false [exP "c",exN "pw"]).symbol = ⟨"ClientReconstructPhase1",false,2⟩ by rfl, exTrace_hits.2.2.2.1]
    exact List.mem_singleton_self _
  · refine exScan_intro _ (exA "ClientReconstructPhase2" false [exP "c",exN "pw"]) _ _ 33 ?_ rfl (Fact.EqE.refl _ _ _)
    rw [show (exA "ClientReconstructPhase2" false [exP "c",exN "pw"]).symbol = ⟨"ClientReconstructPhase2",false,2⟩ by rfl, exTrace_hits.2.2.2.2.2.2.1]
    exact List.mem_singleton_self _
  · refine exScan_intro _ (exA "ClientReconstructFinish" false [exP "c",exN "pw",exPlain]) _ _ 45 ?_ rfl ⟨rfl,.cons (EqE.refl _) (.cons (EqE.refl _) (.cons (exPlain_eq h).symm .nil))⟩
    rw [show (exA "ClientReconstructFinish" false [exP "c",exN "pw",exPlain]).symbol = ⟨"ClientReconstructFinish",false,3⟩ by rfl, exTrace_hits.2.2.2.2.2.2.2]
    exact List.mem_singleton_self _

theorem svrOffline_positions : ∀ (tr : List (List Fact)) (i j : Nat) (ai aj : List Fact), thy.Admissible (Trace.ofLists tr) → tr[i]? = some ai → tr[j]? = some aj → exA "PQAdversaryAction" false [] ∈ ai → exA "ServerAction" false [] ∈ aj → j < i := by
  intro tr i j ai aj had hi hj hpi hsj
  have hoff := had restriction_servers_offline (by simp [thy])
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  let η := (θ.upd ⟨"i", .temp⟩ (exAt i)).upd ⟨"j", .temp⟩ (exAt j)
  have hei : η.1 ⟨"i", .temp⟩ = tp ((i : Rat) + 1) := rfl
  have hej : η.1 ⟨"j", .temp⟩ = tp ((j : Rat) + 1) := rfl
  have hpi' : (Formula.act (exA "PQAdversaryAction" false []) "i").sat thy.equations thy.sig (Trace.ofLists tr) η := by
    rw [Formula.sat_act]
    exact ⟨i, hei, ai, hi, _, hpi, Fact.EqE.refl _ _ _⟩
  have hsj' : (Formula.act (exA "ServerAction" false []) "j").sat thy.equations thy.sig (Trace.ofLists tr) η := by
    rw [Formula.sat_act]
    exact ⟨j, hej, aj, hj, _, hsj, Fact.EqE.refl _ _ _⟩
  have ht : η.time "j" < η.time "i" := hoff θ (exAt i) (exAt j) ⟨hpi', hsj'⟩
  rw [Valuation.time_of_eq hej, Valuation.time_of_eq hei] at ht
  exact Rat.natCast_lt_natCast.mp (Rat.add_lt_add_right.mp ht)

theorem svrOffline_noJointAction : ∀ (tr : List (List Fact)) (i : Nat) (acts : List Fact), thy.Admissible (Trace.ofLists tr) → tr[i]? = some acts → exA "PQAdversaryAction" false [] ∈ acts → exA "ServerAction" false [] ∉ acts := by
  intro tr i acts had hi hp hs
  exact (Nat.lt_irrefl i) (svrOffline_positions tr i i acts acts had hi hi hp hs)

theorem svrOffline_noServerAtOrAfter : ∀ (tr : List (List Fact)) (i j : Nat) (ai aj : List Fact), thy.Admissible (Trace.ofLists tr) → tr[i]? = some ai → tr[j]? = some aj → exA "PQAdversaryAction" false [] ∈ ai → i ≤ j → exA "ServerAction" false [] ∉ aj := by
  intro tr i j ai aj had hi hj hp hle hs
  exact (Nat.not_lt_of_ge hle) (svrOffline_positions tr i j ai aj had hi hj hp hs)

theorem svrOffline_fromPositions : ∀ (tr : List (List Fact)), (∀ (i j : Nat) (ai aj : List Fact), tr[i]? = some ai → tr[j]? = some aj → exA "PQAdversaryAction" false [] ∈ ai → exA "ServerAction" false [] ∈ aj → j < i) → restriction_servers_offline.holds thy.equations thy.sig (Trace.ofLists tr) := by
  intro tr h θ u v
  let η := (θ.upd ⟨"i", .temp⟩ u).upd ⟨"j", .temp⟩ v
  change ((Formula.act (exA "PQAdversaryAction" false []) "i").sat thy.equations thy.sig (Trace.ofLists tr) η ∧ (Formula.act (exA "ServerAction" false []) "j").sat thy.equations thy.sig (Trace.ofLists tr) η) → η.time "j" < η.time "i"
  intro ⟨hp, hs⟩
  rw [Formula.sat_act] at hp hs
  obtain ⟨i, hi, ai, hai, gi, hgi, hei⟩ := hp
  obtain ⟨j, hj, aj, haj, gj, hgj, hej⟩ := hs
  have eq0 (s : String) (g : Fact) (he : Fact.EqE thy.equations thy.sig ((exA s false []).subst η.1) g) : g = exA s false [] := by
    cases g with
    | mk sym args =>
      obtain ⟨he1, he2⟩ := he
      change (exA s false []).symbol = sym at he1
      change List.Forall₂ _ [] args at he2
      cases he2
      cases he1
      rfl
  rw [eq0 _ _ hei] at hgi
  rw [eq0 _ _ hej] at hgj
  rw [Valuation.time_of_eq hi, Valuation.time_of_eq hj]
  exact Rat.add_lt_add_right.mpr (Rat.natCast_lt_natCast.mpr (h i j ai aj hai haj hgi hgj))

theorem svrOffline_iffPositions : ∀ (tr : List (List Fact)), restriction_servers_offline.holds thy.equations thy.sig (Trace.ofLists tr) ↔ (∀ (i j : Nat) (ai aj : List Fact), tr[i]? = some ai → tr[j]? = some aj → exA "PQAdversaryAction" false [] ∈ ai → exA "ServerAction" false [] ∈ aj → j < i) := by
  intro tr
  refine ⟨?_, svrOffline_fromPositions tr⟩
  intro hoff i j ai aj hi hj hp hs
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  let η := (θ.upd ⟨"i", .temp⟩ (exAt i)).upd ⟨"j", .temp⟩ (exAt j)
  have hei : η.1 ⟨"i", .temp⟩ = tp ((i : Rat) + 1) := rfl
  have hej : η.1 ⟨"j", .temp⟩ = tp ((j : Rat) + 1) := rfl
  have hpi : (Formula.act (exA "PQAdversaryAction" false []) "i").sat thy.equations thy.sig (Trace.ofLists tr) η := by
    rw [Formula.sat_act]
    exact ⟨i, hei, ai, hi, _, hp, Fact.EqE.refl _ _ _⟩
  have hsj : (Formula.act (exA "ServerAction" false []) "j").sat thy.equations thy.sig (Trace.ofLists tr) η := by
    rw [Formula.sat_act]
    exact ⟨j, hej, aj, hj, _, hs, Fact.EqE.refl _ _ _⟩
  have ht : η.time "j" < η.time "i" := hoff θ (exAt i) (exAt j) ⟨hpi, hsj⟩
  rw [Valuation.time_of_eq hej, Valuation.time_of_eq hei] at ht
  exact Rat.natCast_lt_natCast.mp (Rat.add_lt_add_right.mp ht)

theorem svrOffline_noPQ : ∀ (tr : List (List Fact)), (∀ a ∈ tr, exA "PQAdversaryAction" false [] ∉ a) → restriction_servers_offline.holds thy.equations thy.sig (Trace.ofLists tr) := by
  intro tr h
  apply (svrOffline_iffPositions tr).mpr
  intro i j ai aj hi hj hp hs
  exact (h ai (acts_mem_of_getElem? hi) hp).elim

theorem svrOffline_noServer : ∀ (tr : List (List Fact)), (∀ a ∈ tr, exA "ServerAction" false [] ∉ a) → restriction_servers_offline.holds thy.equations thy.sig (Trace.ofLists tr) := by
  intro tr h
  apply (svrOffline_iffPositions tr).mpr
  intro i j ai aj hi hj hp hs
  exact (h aj (acts_mem_of_getElem? hj) hs).elim

theorem svrOffline_prefix : ∀ (pre suf : List (List Fact)), restriction_servers_offline.holds thy.equations thy.sig (Trace.ofLists (pre ++ suf)) → restriction_servers_offline.holds thy.equations thy.sig (Trace.ofLists pre) := by
  intro pre suf h
  apply (svrOffline_iffPositions pre).mpr
  intro i j ai aj hi hj hp hs
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  apply (svrOffline_iffPositions (pre ++ suf)).mp h i j ai aj _ _ hp hs
  · rwa [List.getElem?_append_left hi']
  · rwa [List.getElem?_append_left hj']

theorem svrOffline_closedUnderPrefix : ∀ (pre suf : List (List Fact)), thy.Admissible (Trace.ofLists (pre ++ suf)) → restriction_servers_offline.holds thy.equations thy.sig (Trace.ofLists pre) := by
  intro pre suf h
  exact svrOffline_prefix pre suf (h restriction_servers_offline (by simp [thy]))

theorem svrOffline_rejectOrder : ∀ (tr : List (List Fact)), (∃ i j : Nat, ∃ ai aj : List Fact, tr[i]? = some ai ∧ tr[j]? = some aj ∧ exA "PQAdversaryAction" false [] ∈ ai ∧ exA "ServerAction" false [] ∈ aj ∧ i ≤ j) → ¬ thy.Admissible (Trace.ofLists tr) := by
  intro tr h had
  obtain ⟨i,j,ai,aj,hi,hj,hp,hs,hle⟩ := h
  exact svrOffline_noServerAtOrAfter tr i j ai aj had hi hj hp hle hs

theorem svrOffline_rejectExtension : ∀ (pre suf : List (List Fact)), ¬ restriction_servers_offline.holds thy.equations thy.sig (Trace.ofLists pre) → ¬ thy.Admissible (Trace.ofLists (pre ++ suf)) := by
  intro pre suf h had
  exact h (svrOffline_closedUnderPrefix pre suf had)

theorem svrOffline_rejectJointAction : ∀ (pre suf : List (List Fact)) (a : List Fact), exA "PQAdversaryAction" false [] ∈ a → exA "ServerAction" false [] ∈ a → ¬ thy.Admissible (Trace.ofLists (pre ++ (a :: suf))) := by
  intro pre suf a hp hs
  have h : (pre ++ (a :: suf))[pre.length]? = some a := by simp
  exact svrOffline_rejectOrder _ ⟨pre.length, pre.length, a, a, h, h, hp, hs, Nat.le_refl _⟩

theorem svrNoK_excludesWitness : ∀ (tr : List (List Fact)), (∀ a ∈ tr, ∀ f ∈ a, f.symbol.name ≠ "K") → ¬ lemma_post_quantum_attack.holds thy.equations thy.sig (Trace.ofLists tr) := by
  intro tr hno h
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  have hh := h θ
  simp only [lemma_post_quantum_attack, Formula.sat] at hh
  obtain ⟨id, pw, koprf, kauth, i, j, k, l, m, n, hok⟩ := hh.2
  obtain ⟨_, f, ⟨p, hp, htime, hf⟩, he⟩ := hok.1.1.1.1.1.2
  rw [Trace.ofLists_getElem] at hf
  exact hno tr[p] (List.getElem_mem hp) f (Multiset.mem_coe.mp hf) (congrArg FactSymbol.name he.1).symm

theorem svrOffline_finalServer_excludesPQ : ∀ (tr : List (List Fact)) (a : List Fact), thy.Admissible (Trace.ofLists (tr ++ [a])) → exA "ServerAction" false [] ∈ a → ∀ b ∈ tr ++ [a], exA "PQAdversaryAction" false [] ∉ b := by
  intro tr a had hs b hb hq
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  have ha : (tr ++ [a])[tr.length]? = some a := by simp
  have hlt := svrOffline_positions (tr ++ [a]) i tr.length b a had hi ha hq hs
  have hib := (List.getElem?_eq_some_iff.mp hi).choose
  simp at hib
  omega

theorem svrNoK_emptyTrace : ¬ lemma_post_quantum_attack.holds thy.equations thy.sig (Trace.ofLists []) := by
  apply svrNoK_excludesWitness
  simp

theorem svrOffline_rejectFinalServer : ∀ (tr : List (List Fact)) (a : List Fact), exA "ServerAction" false [] ∈ a → (∃ b ∈ tr, exA "PQAdversaryAction" false [] ∈ b) → ¬ thy.Admissible (Trace.ofLists (tr ++ [a])) := by
  intro tr a hs hp had
  obtain ⟨b, hb, hq⟩ := hp
  exact svrOffline_finalServer_excludesPQ tr a had hs b (List.mem_append_left _ hb) hq

def pqPrefix : List ExCmd := exCmds.take 13

def pqCmdFactor (i : String) : ExCmd :=
  .fire ⟨rule_solve_dlog, _, _, _, rfl, rfl, rfl⟩ [exV "f" (exSc i)]

def pqOut (t : Term) : ExCmd := .fire ⟨MD.out, _, _, _, rfl, rfl, rfl⟩ [exV "x.0" t]
def pqIn (t : Term) : ExCmd := .fire ⟨MD.inn, _, _, _, rfl, rfl, rfl⟩ [exV "x.0" t]
def pqPub (x : String) : ExCmd := .fire ⟨MD.pub, _, _, _, rfl, rfl, rfl⟩ [exPV "x.0" x]
def pqFun1 (s : String) (a : Term) : ExCmd :=
  .fire ⟨MD.fn ⟨s,1⟩, _, [], _, rfl, rfl, rfl⟩ [exV "x.0" a]
def pqFun2 (s : String) (a b : Term) : ExCmd :=
  .fire ⟨MD.fn ⟨s,2⟩, _, [], _, rfl, rfl, rfl⟩ [exV "x.0" a, exV "x.1" b]

def pqSum23 : Term := exBin "sadd" (exSc "2") (exSc "3")
def pqSum : Term := exBin "sadd" (exSc "1") pqSum23
def pqPoint : Term := exBin "exp" exPwBase pqSum
def pqPair : Term := exBin "pair" (exN "pw") pqPoint

def pqSuffix : List ExCmd :=
  [pqCmdFactor "1", pqOut (exSc "1"), pqCmdFactor "2", pqOut (exSc "2"), pqCmdFactor "3", pqOut (exSc "3"),
   pqFun2 "sadd" (exSc "2") (exSc "3"), pqFun2 "sadd" (exSc "1") pqSum23, pqIn pqSum,
   .fire ⟨rule_bruteforce_hg, _, _, _, rfl, rfl, rfl⟩ [exNV "v" "pw"],
   .fire ⟨rule_bruteforce_hash, _, _, _, rfl, rfl, rfl⟩ [exNV "v" "pw", exV "x" (exN "pw")],
   .fire ⟨rule_bruteforce_mul, _, _, _, rfl, rfl, rfl⟩ [exNV "v" "pw", exV "x" exPwBase, exV "f" pqSum],
   .fire ⟨rule_bruteforce_pair, _, _, _, rfl, rfl, rfl⟩ [exNV "v" "pw", exNV "w" "pw", exV "x" (exN "pw"), exV "y" pqPoint],
   .fire ⟨rule_bruteforce_hash, _, _, _, rfl, rfl, rfl⟩ [exNV "v" "pw", exV "x" pqPair],
   pqPub "1", pqIn (exP "1"),
   .fire ⟨rule_bruteforce_kdf_left, _, _, _, rfl, rfl, rfl⟩ [exNV "v" "pw", exV "x" exAuth, exV "y" (exP "1")],
   .fire ⟨rule_bruteforce_pk, _, _, _, rfl, rfl, rfl⟩ [exNV "v" "pw", exV "k" (exK exAuth "1")],
   .fire ⟨rule_bruteforce, _, _, _, rfl, rfl, rfl⟩ [exNV "v" "pw", exV "t" (exVerifyKey "1")],
   pqOut (exN "pw"), pqIn (exN "pw"),
   pqFun1 "h" (exN "pw"), pqFun2 "exp" exPwBase pqSum, pqFun2 "pair" (exN "pw") pqPoint,
   pqFun1 "h" pqPair, pqIn exAuth]

def pqCmds : List ExCmd := pqPrefix ++ pqSuffix
def pqFinal : ExConf := pqCmds.foldl exNext exStart
def pqTrace : List (List Fact) := pqFinal.tr

theorem pqPropHits : exHits pqTrace ⟨"ClientRegister",false,3⟩ = [(exA "ClientRegister" false [exP "c", exN "pw", exN "secret"],12)] ∧ exHits pqTrace ⟨"ClientReconstructPhase1",false,2⟩ = [] ∧ exHits pqTrace ⟨"InvolvedServers",false,4⟩ = [(exA "InvolvedServers" false [exN "pw",exP "s1",exP "s2",exP "s3"],12)] := by
    set_option maxRecDepth 4000 in
    set_option maxHeartbeats 2000000 in
    exact ⟨rfl,rfl,rfl⟩

theorem pqRestrHits : exHits pqTrace ⟨"NEQ",false,2⟩ = exHits exTrace ⟨"NEQ",false,2⟩ ∧ exHits pqTrace ⟨"DISTINCT",false,3⟩ = [(exA "DISTINCT" false [exP "s1",exP "s2",exP "s3"],12)] ∧ exHits pqTrace ⟨"REVEAL_VERIFY",false,4⟩ = [] ∧ exHits pqTrace ⟨"Communication",false,2⟩ = [] ∧ exHits pqTrace ⟨"ServerAction",false,0⟩ = [] ∧ exHits pqTrace ⟨"Compromised",true,1⟩ = [] := by
    set_option maxRecDepth 4000 in
    set_option maxHeartbeats 2000000 in
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pqUnique : ∀ θ : Valuation thy.sig, (match lemma_post_quantum_attack with | .and a _ => a | _ => .bot).sat thy.equations thy.sig (Trace.ofLists pqTrace) θ := by
    intro θ
    unfold lemma_post_quantum_attack
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro cid pw1 pw2 s1 s2 i j h
      obtain ⟨g,n,hg,hi,_⟩ := exAct_scan _ _ _ _ h.1
      obtain ⟨f,m,hf,hj,_⟩ := exAct_scan _ _ _ _ h.2
      rw [pqPropHits.1] at hg hf
      simp only [List.mem_singleton, Prod.mk.injEq] at hg hf
      rw [hg.2] at hi
      rw [hf.2] at hj
      exact (Valuation.time_of_eq hi).trans (Valuation.time_of_eq hj).symm
    · intro cid pw1 pw2 i j h
      obtain ⟨g,n,hm,_,_⟩ := exAct_scan _ _ _ _ h.1
      rw [pqPropHits.2.1] at hm
      simp at hm
    · intro id s1 s2 s3 i id' s1' s2' s3' j h
      obtain ⟨g,n,hg,_,eg⟩ := exAct_scan _ _ _ _ h.1
      obtain ⟨f,m,hf,_,ef⟩ := exAct_scan _ _ _ _ h.2
      rw [pqPropHits.2.2] at hg hf
      simp only [List.mem_singleton, Prod.mk.injEq] at hg hf
      rcases hg with ⟨rfl,_⟩
      rcases hf with ⟨rfl,_⟩
      have heg : List.Forall₂ svrEq [id.1,s1.1,s2.1,s3.1] [exN "pw",exP "s1",exP "s2",exP "s3"] := eg.2
      have hef : List.Forall₂ svrEq [id'.1,s1'.1,s2'.1,s3'.1] [exN "pw",exP "s1",exP "s2",exP "s3"] := ef.2
      simp only [Forall2.cons_iff, Forall2.nil_iff, and_true] at heg hef
      exact ⟨⟨⟨heg.1.trans hef.1.symm, heg.2.1.trans hef.2.1.symm⟩, heg.2.2.1.trans hef.2.2.1.symm⟩, heg.2.2.2.trans hef.2.2.2.symm⟩

theorem pqKnownHits : exHits pqTrace ⟨"K",true,1⟩ = [(exA "K" true [pqSum],21),(exA "K" true [exP "1"],28),(exA "K" true [exN "pw"],33),(exA "K" true [exAuth],38)] := by
  set_option maxHeartbeats 2000000 in
    set_option maxRecDepth 6000 in
    rfl

theorem pqScan_intro : ∀ (f g : Fact) i θ n, (g,n) ∈ exHits pqTrace g.symbol → θ.1 ⟨i,.temp⟩ = tp ((n:Rat)+1) → Fact.EqE thy.equations thy.sig (f.subst θ.1) g → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists pqTrace) θ := by
    intro f g i θ n hmem ht he
    obtain ⟨acts, ha, hg⟩ := (exHits_at _ _ _).1 hmem
    exact (Formula.sat_act _ _ _ _ _ _).2 ⟨n,ht,acts,ha,g,hg,he⟩

theorem pqSecretHits : ∀ label t, (label,t) ∈ [("pw",exN "pw"),("koprf",pqSum),("kauth",exAuth)] → (exA "Secret" false [exN "pw",exP label,t],12) ∈ exHits pqTrace ⟨"Secret",false,3⟩ := by
    intro label t hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

def pwOccurs (tr : List (List Fact)) (i : Nat) (f : Fact) : Prop :=
  ∃ a, tr[i]? = some a ∧ ∃ g ∈ a, Fact.EqE thy.equations thy.sig f g

def pwFact (id p : Term) : Fact := exA "Secret" false [id, exP "pw", p]
def pwPQ : Fact := exA "PQAdversaryAction" false []
def pwComp (s : Term) : Fact := exA "Compromised" true [s]
def pwInvolved (id s₁ s₂ s₃ : Term) : Fact := exA "InvolvedServers" false [id,s₁,s₂,s₃]

def pwCore : Prop :=
  ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns →
    thy.Admissible (Trace.ofLists tr) →
    ∀ (id p : Dom thy.sig .msg) i j,
      pwOccurs tr i (pwFact id.1 p.1) → pwOccurs tr j (kFact p.1) →
      (∀ k < j, ¬ pwOccurs tr k pwPQ) →
      ∃ (a b c : Dom thy.sig .msg) (w x y z : Nat),
        pwOccurs tr w (pwInvolved id.1 a.1 b.1 c.1) ∧
          pwOccurs tr x (pwComp a.1) ∧ pwOccurs tr y (pwComp b.1) ∧ pwOccurs tr z (pwComp c.1)

theorem pwCore_suffices : pwCore → thy.AllTraces lemma_pw_pre_quantum_secrecy := by
    intro core n tr hex had
    obtain ⟨S, ts, ns, run, he⟩ := (Theory.traces_iff_run _ _).1 hex
    have hlen : ts.length = n := by simpa using (congrArg List.length he).symm
    subst n
    have ht : tr = Trace.ofLists ts := by apply Vector.toList_inj.mp; exact he
    subst tr
    intro θ
    unfold lemma_pw_pre_quantum_secrecy
    simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_10]
    intro id p t hsec
    classical
    by_cases hk : ∃ j, pwOccurs ts j (kFact p.1)
    · obtain ⟨j,hj⟩ := hk
      rw [Formula.sat_act] at hsec
      obtain ⟨i,_,hi⟩ := hsec
      have hs : pwOccurs ts i (pwFact id.1 p.1) := hi
      by_cases hp : ∃ k < j, pwOccurs ts k pwPQ
      · obtain ⟨k,hlt,hk⟩ := hp
        right
        refine ⟨exAt j, exAt k, ⟨?_,?_⟩, ?_⟩
        · rw [Formula.sat_act]; exact ⟨j, rfl, hj⟩
        · rw [Formula.sat_act]; exact ⟨k, rfl, hk⟩
        · let η := ((((θ.upd ⟨"id", .msg⟩ id).upd ⟨"pw", .msg⟩ p).upd ⟨"i", .temp⟩ t).upd ⟨"j", .temp⟩ (exAt j)).upd ⟨"k", .temp⟩ (exAt k)
          change η.time "k" < η.time "j"
          have htk : η.time "k" = (k : Rat) + 1 := Valuation.time_of_eq rfl
          have htj : η.time "j" = (j : Rat) + 1 := Valuation.time_of_eq rfl
          rw [htk, htj]
          exact Rat.add_lt_add_right.mpr (Rat.natCast_lt_natCast.mpr hlt)
      · obtain ⟨a,b,c,w,x,y,z,hw,hx,hy,hz⟩ := core S ts ns run had id p i j hs hj (fun k hlt hpq => hp ⟨k,hlt,hpq⟩)
        left; right
        refine ⟨a,b,c,exAt w,exAt x,exAt y,exAt z,⟨⟨?_,?_⟩,?_⟩,?_⟩
        · rw [Formula.sat_act]; exact ⟨w, rfl, hw⟩
        · rw [Formula.sat_act]; exact ⟨x, rfl, hx⟩
        · rw [Formula.sat_act]; exact ⟨y, rfl, hy⟩
        · rw [Formula.sat_act]; exact ⟨z, rfl, hz⟩
    · left; left
      rintro ⟨t',h⟩
      rw [Formula.sat_act] at h
      obtain ⟨j,_,hj⟩ := h
      exact hk ⟨j,hj⟩

theorem pwStep_origin : ∀ S R S' (acts : List Fact), LStep thy.equations thy.sig thy.protocol S R S' → R.acts = (acts : Multiset Fact) → ∀ f, f ∈ acts → ∃ r ∈ thy.protocol, ∃ σ : Subst, σ.valuation thy.sig ∧ ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ ∀ g' ∈ r.acts, ∃ f' ∈ acts, Fact.EqE thy.equations thy.sig (g'.subst σ) f' := by
    intro S R S' acts hst hacts f hf
    obtain ⟨rr, ⟨r,hr,σ,hσ,rfl⟩, _, heq, _, _⟩ := hst
    have hf' : f ∈ (acts : Multiset Fact) := Multiset.mem_coe.2 hf
    rw [← hacts] at hf'
    obtain ⟨b,hb,hfb⟩ := heq.2.2.1.mem hf'
    have hb' : b ∈ r.acts.map (Fact.subst σ) := hb
    obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hb'
    have hpr : r ∈ thy.protocol := by
      rcases hr with hp | hp
      · exact hp
      · rw [Set.mem_singleton_iff] at hp
        subst r
        simp [freshRule] at hg
    refine ⟨r,hpr,σ,hσ,g,hg,hfb,?_⟩
    intro g' hg'
    have hm : g'.subst σ ∈ (r.subst σ).acts := Multiset.mem_map.2 ⟨_,hg',rfl⟩
    obtain ⟨f',hf',he⟩ := heq.2.2.1.symm.mem hm
    rw [hacts, Multiset.mem_coe] at hf'
    exact ⟨f',hf',he⟩

theorem pwOccurrence_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i f, pwOccurs tr i f → ∃ r ∈ thy.protocol, ∃ σ : Subst, σ.valuation thy.sig ∧ ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ ∀ g' ∈ r.acts, pwOccurs tr i (g'.subst σ) := by
    have aux : ∀ (tr : List (List Fact)) (i : Nat) (acts as : List Fact), ¬ i < tr.length → (tr ++ [acts])[i]? = some as → as = acts := by
      intro tr i acts as hh hi
      rw [List.getElem?_append_right (Nat.le_of_not_gt hh)] at hi
      cases hz : i - tr.length with
      | zero => simpa [hz] using hi.symm
      | succ n => simp [hz] at hi
    intro S tr ns h
    induction h with
    | nil => simp [pwOccurs]
    | step acts h hst hacts hnf ih =>
      rename_i st tr ns ri st'
      intro i f ⟨as,hi,a,ha,hfa⟩
      by_cases hh : i < tr.length
      · rw [List.getElem?_append_left hh] at hi
        obtain ⟨r,hr,σ,hσ,g,hg,he,hall⟩ := ih i f ⟨as,hi,a,ha,hfa⟩
        refine ⟨r,hr,σ,hσ,g,hg,he,?_⟩
        intro b hb
        obtain ⟨bs,hs,hb'⟩ := hall b hb
        exact ⟨bs, by rwa [List.getElem?_append_left hh], hb'⟩
      · have has := aux tr i acts as hh hi
        subst as
        obtain ⟨r,hr,σ,hσ,g,hg,he,hall⟩ := pwStep_origin _ _ _ _ hst hacts a ha
        refine ⟨r,hr,σ,hσ,g,hg,hfa.trans he,?_⟩
        intro b hb
        exact ⟨acts,hi,hall b hb⟩
    | fresh acts x h hst hacts hfx hns ih =>
      rename_i st tr ns ri st'
      intro i f ⟨as,hi,a,ha,hfa⟩
      by_cases hh : i < tr.length
      · rw [List.getElem?_append_left hh] at hi
        obtain ⟨r,hr,σ,hσ,g,hg,he,hall⟩ := ih i f ⟨as,hi,a,ha,hfa⟩
        refine ⟨r,hr,σ,hσ,g,hg,he,?_⟩
        intro b hb
        obtain ⟨bs,hs,hb'⟩ := hall b hb
        exact ⟨bs, by rwa [List.getElem?_append_left hh], hb'⟩
      · have has := aux tr i acts as hh hi
        subst as
        obtain ⟨r,hr,σ,hσ,g,hg,he,hall⟩ := pwStep_origin _ _ _ _ hst hacts a ha
        refine ⟨r,hr,σ,hσ,g,hg,hfa.trans he,?_⟩
        intro b hb
        exact ⟨acts,hi,hall b hb⟩

theorem pwModel_reconst : ∀ C : Const → ExCarrier, (Model.mk ExCarrier C exMFn').Satisfies thy.equations := by
    intro C e he ρ
    have h := exModel_sat e he ρ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact h

theorem pwSecret_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"Secret", false, 3⟩ → r = rule_client_register := by
    intro r hr g hg hs
    rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      repeat' rcases hp with hp | hp
      all_goals try subst r
      all_goals first | rfl | (exfalso; apply (show ∀ a ∈ _, a.symbol ≠ ⟨"Secret", false, 3⟩ from by decide) g hg hs)
    · simp [MD.out] at hg
    · simp [MD.inn] at hg
      subst g
      exact False.elim ((by decide : (kFact (MD.x 0)).symbol ≠ ⟨"Secret", false, 3⟩) hs)
    · simp [MD.fresh] at hg
    · simp [MD.pub] at hg
    · simp [MD.fn] at hg

theorem pwConst_inj : ∀ a b : Const, svrEq (.const a) (.const b) → a = b := by
    intro a b he
    classical
    let C : Const → ExCarrier := fun c _ => if c = a then 1 else 0
    have h := congrFun (Model.eval_sound (pwModel_reconst C) (fun _ _ => 0) he) 0
    change C a 0 = C b 0 at h
    by_cases hb : b = a
    · exact hb.symm
    · simp [C, hb] at h

theorem pwK_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"K", true, 1⟩ → r = MD.inn := by
    intro r hr g hg hs
    rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      repeat' rcases hp with hp | hp
      all_goals try subst r
      all_goals exfalso; apply (show ∀ a ∈ _, a.symbol ≠ ⟨"K", true, 1⟩ from by decide) g hg hs
    · simp [MD.out] at hg
    · rfl
    · simp [MD.fresh] at hg
    · simp [MD.pub] at hg
    · simp [MD.fn] at hg

theorem pwFresh_val : ∀ (σ : Subst), σ.valuation thy.sig → ∀ v : Var, v.sort = .fresh → ∃ n, σ v = exN n := by
    intro σ h v hv
    have hg := h.1 v
    have hs := (h.2 v).2
    rw [hv] at hs
    cases he : σ v with
    | const c => cases c <;> simp_all [Term.sort, TSort.subsort, exN]
    | var w => simp_all
    | app f ts => simp_all [TSort.subsort]

theorem pwSecret_labels : ∀ g ∈ rule_client_register.acts, g.symbol = ⟨"Secret",false,3⟩ → ∃ v k t : Term, g.args = [v,k,t] ∧ v = Term.var ⟨"pw", .fresh⟩ ∧ (k = exP "pw" → t = v) ∧ ∃ s : String, k = exP s := by
    intro g hg hs
    simp only [rule_client_register, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
    repeat' rcases hg with hg | hg
    all_goals try subst g
    all_goals simp at hs
    all_goals refine ⟨_,_,_,rfl,rfl,?_,⟨_,rfl⟩⟩
    all_goals first | (intro; rfl) | (intro h; simp [exP] at h)

theorem pwRegistration_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i id p, pwOccurs tr i (pwFact id p) → ∃ (n : String) (σ : Subst), σ.valuation thy.sig ∧ σ ⟨"pw", .fresh⟩ = exN n ∧ svrEq id (exN n) ∧ svrEq p (exN n) ∧ pwOccurs tr i (pwInvolved id (σ ⟨"sid1", .pub⟩) (σ ⟨"sid2", .pub⟩) (σ ⟨"sid3", .pub⟩)) := by
    intro S tr ns hr i id p ho
    obtain ⟨r, hmem, σ, hσ, g, hg, he, hall⟩ := pwOccurrence_origin S tr ns hr i _ ho
    have hsym : g.symbol = ⟨"Secret",false,3⟩ := he.1.symm
    have hreg := pwSecret_source r hmem g hg hsym
    subst r
    obtain ⟨v,k,t,ha,rfl,ht,s,rfl⟩ := pwSecret_labels g hg hsym
    have hrel := he.2
    change List.Forall₂ svrEq [id,exP "pw",p] (g.args.map (Term.subst σ)) at hrel
    rw [ha] at hrel
    simp only [List.map_cons, List.map_nil, Term.subst_var', Forall2.cons_iff, Forall2.nil_iff, and_true] at hrel
    have hk : "pw" = s := by
      have h := pwConst_inj (.pub "pw") (.pub s) hrel.2.1
      simpa using h
    subst s
    rw [ht rfl, Term.subst_var'] at hrel
    obtain ⟨n, hn⟩ := pwFresh_val σ hσ ⟨"pw", .fresh⟩ rfl
    rw [hn] at hrel
    refine ⟨n, σ, hσ, hn, hrel.1, hrel.2.2, ?_⟩
    let b : Fact := pwInvolved (.var ⟨"pw", .fresh⟩) (.var ⟨"sid1", .pub⟩) (.var ⟨"sid2", .pub⟩) (.var ⟨"sid3", .pub⟩)
    obtain ⟨bs,hbs,c,hc,hbc⟩ := hall b (by decide)
    refine ⟨bs,hbs,c,hc,Fact.EqE.trans ?_ hbc⟩
    refine ⟨rfl, ?_⟩
    have hi : svrEq id (σ ⟨"pw", .fresh⟩) := by rw [hn]; exact hrel.1
    exact .cons hi (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil)))

def pwRegisteredClaim : Prop :=
  ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns →
    thy.Admissible (Trace.ofLists tr) →
    ∀ (n : String) i j a b c,
      pwOccurs tr i (pwFact (exN n) (exN n)) →
      pwOccurs tr i (pwInvolved (exN n) (exP a) (exP b) (exP c)) →
      pwOccurs tr j (kFact (exN n)) →
      (∀ k ≤ j, ¬ pwOccurs tr k pwPQ) →
      ∃ x y z, pwOccurs tr x (pwComp (exP a)) ∧ pwOccurs tr y (pwComp (exP b)) ∧ pwOccurs tr z (pwComp (exP c))

theorem pwActions_compatible : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i f g, pwOccurs tr i f → pwOccurs tr i g → ∃ r ∈ thy.protocol, ∃ a ∈ r.acts, ∃ b ∈ r.acts, f.symbol = a.symbol ∧ g.symbol = b.symbol := by
    have step_compat : ∀ S ri S' (acts : List Fact), LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = (acts : Multiset Fact) → ∀ (a b : Fact), a ∈ acts → b ∈ acts → ∃ r ∈ thy.protocol, ∃ c ∈ r.acts, ∃ d ∈ r.acts, a.symbol = c.symbol ∧ b.symbol = d.symbol := by
      intro S ri S' acts hs ha a b hma hmb
      obtain ⟨r', ⟨r,hr,σ,hσ,rfl⟩, _, heq, _, _⟩ := hs
      have hp (z : Fact) (hz : z ∈ acts) : ∃ k ∈ r.acts, z.symbol = k.symbol := by
        have hz' : z ∈ ri.acts := by rw [ha,Multiset.mem_coe]; exact hz
        obtain ⟨l,hl,hzl⟩ := heq.2.2.1.mem hz'
        have hl' : l ∈ r.acts.map (Fact.subst σ) := hl
        obtain ⟨k,hk,rfl⟩ := Multiset.mem_map.1 hl'
        exact ⟨k,hk,hzl.1⟩
      obtain ⟨c,hc,hsc⟩ := hp a hma
      obtain ⟨d,hd,hsd⟩ := hp b hmb
      refine ⟨r,?_,c,hc,d,hd,hsc,hsd⟩
      rcases hr with hp' | hp'
      · exact hp'
      · rw [Set.mem_singleton_iff] at hp'
        subst r
        simp [freshRule] at hc
    have last : ∀ (tr : List (List Fact)) (i : Nat) (acts as : List Fact), ¬ i < tr.length → (tr ++ [acts])[i]? = some as → as = acts := by
      intro tr i acts as hh hi
      rw [List.getElem?_append_right (Nat.le_of_not_gt hh)] at hi
      cases hz : i - tr.length with
      | zero => simpa [hz] using hi.symm
      | succ n => simp [hz] at hi
    intro S tr ns h
    induction h with
    | nil => simp [pwOccurs]
    | step acts h hs ha hn ih =>
      rename_i st tr ns ri st'
      rintro i f g ⟨as,hi,a,hma,hfa⟩ ⟨bs,hj,b,hmb,hgb⟩
      have hab : as = bs := Option.some.inj (hi.symm.trans hj)
      subst bs
      by_cases hh : i < tr.length
      · rw [List.getElem?_append_left hh] at hi
        exact ih i f g ⟨as,hi,a,hma,hfa⟩ ⟨as,hi,b,hmb,hgb⟩
      · have he := last tr i acts as hh hi
        subst as
        obtain ⟨r,hr,c,hc,d,hd,hac,hbd⟩ := step_compat _ _ _ _ hs ha a b hma hmb
        exact ⟨r,hr,c,hc,d,hd,hfa.1.trans hac,hgb.1.trans hbd⟩
    | fresh acts x h hs ha hfx hn ih =>
      rename_i st tr ns ri st'
      rintro i f g ⟨as,hi,a,hma,hfa⟩ ⟨bs,hj,b,hmb,hgb⟩
      have hab : as = bs := Option.some.inj (hi.symm.trans hj)
      subst bs
      by_cases hh : i < tr.length
      · rw [List.getElem?_append_left hh] at hi
        exact ih i f g ⟨as,hi,a,hma,hfa⟩ ⟨as,hi,b,hmb,hgb⟩
      · have he := last tr i acts as hh hi
        subst as
        obtain ⟨r,hr,c,hc,d,hd,hac,hbd⟩ := step_compat _ _ _ _ hs ha a b hma hmb
        exact ⟨r,hr,c,hc,d,hd,hfa.1.trans hac,hgb.1.trans hbd⟩

theorem pwOccurs_transport : ∀ tr i (f g : Fact), Fact.EqE thy.equations thy.sig f g → pwOccurs tr i g → pwOccurs tr i f := by
    intro tr i f g he ⟨as,hi,b,hb,hgb⟩
    exact ⟨as,hi,b,hb,he.trans hgb⟩

theorem pwPub_val : ∀ (σ : Subst), σ.valuation thy.sig → ∀ v : Var, v.sort = .pub → ∃ n, σ v = exP n := by
    intro σ h v hv
    have hg := h.1 v
    have hs := (h.2 v).2
    rw [hv] at hs
    cases he : σ v with
    | const c => cases c <;> simp_all [Term.sort, TSort.subsort, exP]
    | var w => simp_all
    | app f ts => simp_all [TSort.subsort]

theorem pwK_no_simultaneous_PQ : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i p, pwOccurs tr i (kFact p) → ¬ pwOccurs tr i pwPQ := by
    intro S tr ns hr i p hk hp
    obtain ⟨r,hm,a,ha,b,hb,hsa,hsb⟩ := pwActions_compatible S tr ns hr i _ _ hk hp
    have he := pwK_source r hm a ha hsa.symm
    subst r
    simp [MD.inn] at hb
    subst b
    simp [pwPQ, exA, kFact] at hsb

theorem pwRegistered_suffices : pwRegisteredClaim → thy.AllTraces lemma_pw_pre_quantum_secrecy := by
    intro h
    apply pwCore_suffices
    intro S tr ns hr had id p i j hs hk hno
    obtain ⟨n,σ,hσ,_,hid,hp,hi⟩ := pwRegistration_origin S tr ns hr i id.1 p.1 hs
    obtain ⟨a,ha⟩ := pwPub_val σ hσ ⟨"sid1", .pub⟩ rfl
    obtain ⟨b,hb⟩ := pwPub_val σ hσ ⟨"sid2", .pub⟩ rfl
    obtain ⟨c,hc⟩ := pwPub_val σ hσ ⟨"sid3", .pub⟩ rfl
    rw [ha,hb,hc] at hi
    have hs' : pwOccurs tr i (pwFact (exN n) (exN n)) := pwOccurs_transport _ _ _ (pwFact id.1 p.1) ⟨rfl, .cons hid.symm (.cons (.refl _) (.cons hp.symm .nil))⟩ hs
    have hi' : pwOccurs tr i (pwInvolved (exN n) (exP a) (exP b) (exP c)) := pwOccurs_transport _ _ _ (pwInvolved id.1 (exP a) (exP b) (exP c)) ⟨rfl, .cons hid.symm (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil)))⟩ hi
    have hk' : pwOccurs tr j (kFact (exN n)) := pwOccurs_transport _ _ _ (kFact p.1) ⟨rfl, .cons hp.symm .nil⟩ hk
    have hno' : ∀ k ≤ j, ¬ pwOccurs tr k pwPQ := by
      intro k hle
      rcases Nat.eq_or_lt_of_le hle with h | hlt
      · subst k; exact pwK_no_simultaneous_PQ S tr ns hr j p.1 hk
      · exact hno k hlt
    obtain ⟨x,y,z,hx,hy,hz⟩ := h S tr ns hr had n i j a b c hs' hi' hk' hno'
    exact ⟨⟨exP a,⟨rfl,rfl⟩,by simp [exP]⟩,⟨exP b,⟨rfl,rfl⟩,by simp [exP]⟩,⟨exP c,⟨rfl,rfl⟩,by simp [exP]⟩,i,x,y,z,hi,hx,hy,hz⟩

theorem pwCore_necessary_all_occurrences : thy.AllTraces lemma_pw_pre_quantum_secrecy → ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → thy.Admissible (Trace.ofLists tr) → ∀ (id p : Dom thy.sig .msg) i j, pwOccurs tr i (pwFact id.1 p.1) → pwOccurs tr j (kFact p.1) → (∀ j', pwOccurs tr j' (kFact p.1) → ∀ k < j', ¬ pwOccurs tr k pwPQ) → ∃ (a b c : Dom thy.sig .msg) (w x y z : Nat), pwOccurs tr w (pwInvolved id.1 a.1 b.1 c.1) ∧ pwOccurs tr x (pwComp a.1) ∧ pwOccurs tr y (pwComp b.1) ∧ pwOccurs tr z (pwComp c.1) := by
    intro h S tr ns hr had id p i j hs hk hn
    let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
    have hφ := h _ (Trace.ofLists tr) (Theory.traces_of_run hr) had θ
    unfold lemma_pw_pre_quantum_secrecy at hφ
    simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_10] at hφ
    have hres := hφ id p (exAt i) (by rw [Formula.sat_act]; exact ⟨i,rfl,hs⟩)
    rcases hres with (hnot | hcomp) | hpq
    · apply False.elim
      apply hnot
      refine ⟨exAt j, ?_⟩
      rw [Formula.sat_act]
      exact ⟨j,rfl,hk⟩
    · obtain ⟨a,b,c,t₁,t₂,t₃,t₄,⟨⟨hw,hx⟩,hy⟩,hz⟩ := hcomp
      rw [Formula.sat_act] at hw hx hy hz
      obtain ⟨w,_,hw⟩ := hw
      obtain ⟨x,_,hx⟩ := hx
      obtain ⟨y,_,hy⟩ := hy
      obtain ⟨z,_,hz⟩ := hz
      exact ⟨a,b,c,w,x,y,z,hw,hx,hy,hz⟩
    · obtain ⟨t₁,t₂,⟨hk',hp⟩,hlt⟩ := hpq
      rw [Formula.sat_act] at hk' hp
      obtain ⟨j',htj,hk'⟩ := hk'
      obtain ⟨k,htk,hp⟩ := hp
      rw [Valuation.time_of_eq htj, Valuation.time_of_eq htk] at hlt
      exact False.elim (hn j' hk' k (Rat.natCast_lt_natCast.mp (Rat.add_lt_add_right.mp hlt)) hp)

def pwNoLaterWitnessCore : Prop :=
  ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns →
    thy.Admissible (Trace.ofLists tr) →
    ∀ (id p : Dom thy.sig .msg) i j,
      pwOccurs tr i (pwFact id.1 p.1) → pwOccurs tr j (kFact p.1) →
      (∀ j', pwOccurs tr j' (kFact p.1) → ∀ k < j', ¬ pwOccurs tr k pwPQ) →
      ∃ (a b c : Dom thy.sig .msg) (w x y z : Nat),
        pwOccurs tr w (pwInvolved id.1 a.1 b.1 c.1) ∧
          pwOccurs tr x (pwComp a.1) ∧ pwOccurs tr y (pwComp b.1) ∧ pwOccurs tr z (pwComp c.1)

theorem pwTrace_characterization : thy.AllTraces lemma_pw_pre_quantum_secrecy ↔ pwNoLaterWitnessCore := by
    refine ⟨pwCore_necessary_all_occurrences, ?_⟩
    intro core n tr hex had
    obtain ⟨S, ts, ns, run, he⟩ := (Theory.traces_iff_run _ _).1 hex
    have hlen : ts.length = n := by simpa using (congrArg List.length he).symm
    subst n
    have ht : tr = Trace.ofLists ts := by apply Vector.toList_inj.mp; exact he
    subst tr
    intro θ
    unfold lemma_pw_pre_quantum_secrecy
    simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_10]
    intro id p t hsec
    classical
    by_cases hk : ∃ j, pwOccurs ts j (kFact p.1)
    · obtain ⟨j,hj⟩ := hk
      rw [Formula.sat_act] at hsec
      obtain ⟨i,_,hi⟩ := hsec
      have hs : pwOccurs ts i (pwFact id.1 p.1) := hi
      by_cases hp : ∃ j' k, pwOccurs ts j' (kFact p.1) ∧ k < j' ∧ pwOccurs ts k pwPQ
      · obtain ⟨j',k,hj',hlt,hk⟩ := hp
        right
        refine ⟨exAt j', exAt k, ⟨?_,?_⟩, ?_⟩
        · rw [Formula.sat_act]; exact ⟨j', rfl, hj'⟩
        · rw [Formula.sat_act]; exact ⟨k, rfl, hk⟩
        · let η := ((((θ.upd ⟨"id", .msg⟩ id).upd ⟨"pw", .msg⟩ p).upd ⟨"i", .temp⟩ t).upd ⟨"j", .temp⟩ (exAt j')).upd ⟨"k", .temp⟩ (exAt k)
          change η.time "k" < η.time "j"
          have htk : η.time "k" = (k : Rat) + 1 := Valuation.time_of_eq rfl
          have htj : η.time "j" = (j' : Rat) + 1 := Valuation.time_of_eq rfl
          rw [htk, htj]
          exact Rat.add_lt_add_right.mpr (Rat.natCast_lt_natCast.mpr hlt)
      · obtain ⟨a,b,c,w,x,y,z,hw,hx,hy,hz⟩ := core S ts ns run had id p i j hs hj (fun j' hj' k hlt hpq => hp ⟨j',k,hj',hlt,hpq⟩)
        left; right
        refine ⟨a,b,c,exAt w,exAt x,exAt y,exAt z,⟨⟨?_,?_⟩,?_⟩,?_⟩
        · rw [Formula.sat_act]; exact ⟨w, rfl, hw⟩
        · rw [Formula.sat_act]; exact ⟨x, rfl, hx⟩
        · rw [Formula.sat_act]; exact ⟨y, rfl, hy⟩
        · rw [Formula.sat_act]; exact ⟨z, rfl, hz⟩
    · left; left
      rintro ⟨t',h⟩
      rw [Formula.sat_act] at h
      obtain ⟨j,_,hj⟩ := h
      exact hk ⟨j,hj⟩

theorem pwOccurs_append_left : ∀ (pre suf : List (List Fact)) i f, i < pre.length → (pwOccurs (pre ++ suf) i f ↔ pwOccurs pre i f) := by
  intro pre suf i f h
  unfold pwOccurs
  rw [List.getElem?_append_left h]

theorem pwRun_prefix : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ m, ∃ T ms, Run thy.equations thy.sig thy.protocol T (tr.take m) ms := by
  intro S tr ns h
  induction h with
  | nil => intro m; exact ⟨[], [], by simpa using (Run.nil (E := thy.equations) (sig := thy.sig) (R := thy.protocol))⟩
  | @step S tr ns r T acts prev hst ha hn ih =>
    intro m
    by_cases hm : m ≤ tr.length
    · rw [List.take_append_of_le_length hm]; exact ih m
    · have hlast : (tr ++ [acts]).length ≤ m := by simp; omega
      rw [List.take_of_length_le hlast]
      exact ⟨T, ns, Run.step acts prev hst ha hn⟩
  | @fresh S tr ns r T acts x prev hst ha hf hn ih =>
    intro m
    by_cases hm : m ≤ tr.length
    · rw [List.take_append_of_le_length hm]; exact ih m
    · have hlast : (tr ++ [acts]).length ≤ m := by simp; omega
      rw [List.take_of_length_le hlast]
      exact ⟨T, x :: ns, Run.fresh acts x prev hst ha hf hn⟩

theorem pwStep_ground_spec : ∀ S ri S', LStep thy.equations thy.sig thy.protocol S ri S' → ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ (∀ p ∈ r.prems, ∃ f ∈ S, Fact.EqE thy.equations thy.sig (p.subst σ) f) ∧ (∀ f ∈ S', f ∈ S ∨ ∃ g ∈ r.concs, Fact.EqE thy.equations thy.sig f (g.subst σ)) := by
  intro S ri S' h
  have hc := h
  obtain ⟨_,⟨r,hr,σ,hσ,rfl⟩,_,he,_,_,_,_⟩ := hc
  refine ⟨r,hr,σ,hσ,he,?_,?_⟩
  · intro p hp
    have hp' : p.subst σ ∈ (r.subst σ).prems := Multiset.mem_map_of_mem (Fact.subst σ) hp
    obtain ⟨f,hf,hrel⟩ := he.2.1.symm.mem hp'
    exact ⟨f,h.mem_prem hf,hrel⟩
  · intro f hf
    rcases h.mem_succ hf with ho | hn
    · exact .inl ho
    · obtain ⟨g,hg,hrel⟩ := he.2.2.2.mem hn
      obtain ⟨g',hg',rfl⟩ := Multiset.mem_map.mp hg
      exact .inr ⟨g',hg',hrel⟩

theorem pwPQFree_prefix : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ j, (∀ k ≤ j, ¬ pwOccurs tr k pwPQ) → ∃ T ms, Run thy.equations thy.sig thy.protocol T (tr.take (j+1)) ms ∧ ∀ k, ¬ pwOccurs (tr.take (j+1)) k pwPQ := by
  intro S tr ns h j hno
  obtain ⟨T,ms,hr⟩ := pwRun_prefix S tr ns h (j+1)
  refine ⟨T,ms,hr,?_⟩
  intro k hk
  unfold pwOccurs at hk
  obtain ⟨acts,hh,hg⟩ := hk
  rw [List.getElem?_take] at hh
  split at hh
  · exact hno k (by omega) ⟨acts,hh,hg⟩
  · contradiction

theorem pwNonFresh_concs : ∀ r ∈ thy.protocol, ∀ f ∈ r.concs, f.symbol.name ≠ "Fr" := by
  intro r hr
  by_cases h : r ∈ thy.rules
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide
  · exact (svrStable_md r hr h).2.1

theorem pwStep_protocol_or_fresh : ∀ S ri T, LStep thy.equations thy.sig thy.protocol S ri T → (∀ c ∈ ri.concs, c.symbol.name ≠ "Fr") ∨ ∃ n : String, ri = ⟨"Fresh", 0, 0, {frFact (exN n)}⟩ := by
  intro S ri T h
  obtain ⟨_,⟨r,hr,σ,hσ,rfl⟩,_,he,hh,_,_,_⟩ := h
  rcases hr with hp | hf
  · left
    intro c hc hname
    obtain ⟨g,hg,hrel⟩ := he.2.2.2.mem hc
    obtain ⟨g',hg',rfl⟩ := Multiset.mem_map.mp hg
    exact pwNonFresh_concs r hp g' hg' (congrArg FactSymbol.name hrel.1 ▸ hname)
  · have heq : r = freshRule := hf
    subst r
    obtain ⟨n,hn⟩ := pwFresh_val σ hσ ⟨"x", .fresh⟩ rfl
    right
    refine ⟨n, (hh ⟨freshRule, rfl, σ, hσ, rfl⟩).trans ?_⟩
    simp [Rule.subst, freshRule, Fact.subst, frFact, hn]

theorem pwStep_fresh_counts : ∀ S ri T, LStep thy.equations thy.sig thy.protocol S ri T → (∀ n : String, (T : Multiset Fact).count (frFact (exN n)) = (S : Multiset Fact).count (frFact (exN n)) - (lfacts ri.prems).count (frFact (exN n))) ∨ ∃ n : String, ri = ⟨"Fresh", 0, 0, {frFact (exN n)}⟩ ∧ (T : Multiset Fact) = (S : Multiset Fact) + {frFact (exN n)} := by
  intro S ri T h
  have hc := h
  obtain ⟨_,_,_,_,_,ht,_,_⟩ := hc
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at ht
  rcases pwStep_protocol_or_fresh S ri T h with hp | ⟨n,rfl⟩
  · left
    intro n
    rw [ht, Multiset.count_add, Multiset.count_sub, Multiset.count_eq_zero.2 (fun hmem => hp _ hmem rfl), Nat.add_zero]
  · right
    refine ⟨n,rfl,?_⟩
    simpa [lfacts] using ht

theorem pwSat_act_prefix : ∀ (pre suf : List (List Fact)) f s θ, (Formula.act f s).sat thy.equations thy.sig (Trace.ofLists pre) θ → (Formula.act f s).sat thy.equations thy.sig (Trace.ofLists (pre ++ suf)) θ := by
  intro pre suf f s θ h
  rw [Formula.sat_act] at h ⊢
  obtain ⟨k,hk,a,ha,g,hg,he⟩ := h
  have hlen := (List.getElem?_eq_some_iff.1 ha).1
  refine ⟨k,hk,a,?_,g,hg,he⟩
  simpa only [List.getElem?_append_left hlen] using ha

theorem pwAdmissible_prefix : ∀ (pre suf : List (List Fact)), thy.Admissible (Trace.ofLists (pre ++ suf)) → thy.Admissible (Trace.ofLists pre) := by
  intro pre suf had φ hφ
  have h := had φ hφ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl|rfl|rfl|rfl|rfl
  · simp only [restriction_NEQ, Formula.holds, Formula.sat] at h ⊢
    intro θ a b i hi
    exact h θ a b i (pwSat_act_prefix pre suf ⟨⟨"NEQ",false,2⟩,[exT "x",exT "y"]⟩ "i" _ hi)
  · simp only [restriction_DISTINCT, Formula.holds, Formula.sat] at h ⊢
    intro θ a b c i hi
    exact h θ a b c i (pwSat_act_prefix pre suf ⟨⟨"DISTINCT",false,3⟩,[exT "x",exT "y",exT "z"]⟩ "i" _ hi)
  · simp only [restriction_REVEAL_VERIFY, Formula.holds, Formula.sat] at h ⊢
    intro θ a b c d i hi
    exact h θ a b c d i (pwSat_act_prefix pre suf ⟨⟨"REVEAL_VERIFY",false,4⟩,[exT "sig",exT "c",exT "R",exT "kvfy"]⟩ "i" _ hi)
  · simp only [restriction_communication_between_clients_and_servers, Formula.holds, Formula.sat] at h ⊢
    intro θ s r i j k hh
    exact h θ s r i j k ⟨⟨pwSat_act_prefix pre suf ⟨⟨"Communication",false,2⟩,[exT "s",exT "r"]⟩ "i" _ hh.1.1, pwSat_act_prefix pre suf ⟨⟨"Server",true,1⟩,[exT "s"]⟩ "j" _ hh.1.2⟩, pwSat_act_prefix pre suf ⟨⟨"Server",true,1⟩,[exT "r"]⟩ "k" _ hh.2⟩
  · exact svrOffline_prefix pre suf h

theorem pwRun_fresh_count : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n : String, (S : Multiset Fact).count (frFact (exN n)) ≤ if exN n ∈ ns then 1 else 0 := by
  intro S tr ns h
  induction h with
  | nil => simp
  | @step S tr ns r T acts prev hst ha hn ih =>
    intro n
    rcases pwStep_fresh_counts S r T hst with hc | ⟨m,hr,ht⟩
    · rw [hc]; exact (Nat.sub_le ..).trans (ih n)
    · apply False.elim
      apply hn (exN m)
      rw [newFresh_iff, ht, Multiset.add_comm, Multiset.add_sub_cancel_right]
  | @fresh S tr ns r T acts x prev hst ha hx hn ih =>
    intro n
    rcases pwStep_protocol_or_fresh S r T hst with hp | ⟨m,hr⟩
    · exact (hst.not_newFresh hp _ hx).elim
    · rcases pwStep_fresh_counts S r T hst with hc | ⟨k,hk,ht⟩
      · rw [hr] at hc
        have hm := hc m
        obtain ⟨_,_,_,_,_,hT,_,_⟩ := hst
        rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact), hr] at hT
        simp [lfacts] at hT
        rw [hT,Multiset.count_add,Multiset.count_singleton_self] at hm
        omega
      · rw [hr] at hk
        have hmk : m = k := by simpa [frFact,exN] using congrArg Rule.concs hk
        subst k
        rw [newFresh_iff, ht, Multiset.add_comm, Multiset.add_sub_cancel_right] at hx
        have hxm : exN m = x := by simpa [frFact] using hx
        subst x
        rw [ht, Multiset.count_add, Multiset.count_singleton]
        by_cases he : n = m
        · subst n
          have h0 := ih m
          simp [hn] at h0
          simp [h0]
        · have hne : frFact (exN n) ≠ frFact (exN m) := by simpa [frFact,exN]
          have hn' : exN n ≠ exN m := by simpa [exN]
          simpa [hne,hn'] using ih n

theorem pwOccurs_sat : ∀ tr (s : FactSymbol) (l : List Term) (j : Nat) (θ : Valuation thy.sig) i, θ.1 ⟨i,.temp⟩ = tp ((j:Rat)+1) → pwOccurs tr j ⟨s,l.map (Term.subst θ.1)⟩ → (Formula.act ⟨s,l⟩ i).sat thy.equations thy.sig (Trace.ofLists tr) θ := by
  intro tr s l j θ i hi ho
  rw [Formula.sat_act]
  exact ⟨j, hi, ho⟩

theorem pwPQ_rules_excluded : ∀ S ri T (acts : List Fact) (r : Rule) σ, LStep thy.equations thy.sig thy.protocol S ri T → ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = (acts : Multiset Fact) → (¬ pwOccurs [acts] 0 pwPQ) → r ≠ rule_solve_dlog ∧ r ≠ rule_solve_dlog_key := by
  intro S ri T acts r σ hst he ha hno
  have hlem : pwPQ ∈ (r.subst σ).acts → False := by
    intro hp
    obtain ⟨f,hf,hrel⟩ := he.2.2.1.symm.mem hp
    apply hno
    refine ⟨acts,rfl,f,?_,hrel⟩
    exact Multiset.mem_coe.1 (ha ▸ hf)
  constructor
  · intro h; subst r
    apply hlem
    simp [rule_solve_dlog, pwPQ, exA, Fact.subst]
  · intro h; subst r
    apply hlem
    simp [rule_solve_dlog_key, pwPQ, exA, Fact.subst]

theorem pwRun_fragment_fresh : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, f.symbol.name = "Fr" → ∃ n : String, f = frFact (exN n) := by
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts prev hst ha hn ih =>
    intro f hf hfr
    rcases hst.mem_succ hf with ho | hc
    · exact ih f ho hfr
    · rcases pwStep_protocol_or_fresh _ _ _ hst with hp | ⟨m,hr⟩
      · exact (hp f hc hfr).elim
      · rw [hr] at hc
        exact ⟨m, Multiset.mem_singleton.1 hc⟩
  | fresh acts x prev hst ha hx hn ih =>
    intro f hf hfr
    rcases hst.mem_succ hf with ho | hc
    · exact ih f ho hfr
    · rcases pwStep_protocol_or_fresh _ _ _ hst with hp | ⟨m,hr⟩
      · exact (hp f hc hfr).elim
      · rw [hr] at hc
        exact ⟨m, Multiset.mem_singleton.1 hc⟩

theorem pwStep_fresh_prem_exact : ∀ S tr ns ri T (r : Rule) (σ : Subst) (n : String), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN n) ∈ (r.subst σ).prems → frFact (exN n) ∈ lfacts ri.prems := by
  intro S tr ns ri T r σ n hrun hst he hp
  obtain ⟨f,hf,e⟩ := he.2.1.symm.mem hp
  obtain ⟨m,rfl⟩ := pwRun_fragment_fresh S tr ns hrun f (hst.mem_prem hf) (congrArg FactSymbol.name e.1.symm)
  have hnm : svrEq (exN n) (exN m) := by simpa [frFact] using e.2
  have : n = m := by simpa using pwConst_inj (.fresh n) (.fresh m) hnm
  subst m
  exact Multiset.mem_filter.2 ⟨hf,rfl⟩

theorem pwConsumed_fresh : ∀ S tr ns ri T (r : Rule) (σ : Subst) (n : String), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN n) ∈ (r.subst σ).prems → exN n ∈ ns ∧ frFact (exN n) ∉ T := by
  intro S tr ns ri T r σ n hrun hst he hp
  have hl := pwStep_fresh_prem_exact S tr ns ri T r σ n hrun hst he hp
  have hS : frFact (exN n) ∈ S := hst.mem_prem (Multiset.mem_filter.1 hl).1
  have hpos : 0 < (S : Multiset Fact).count (frFact (exN n)) := Multiset.count_pos.2 (Multiset.mem_coe.2 hS)
  have hi := pwRun_fresh_count S tr ns hrun n
  have hns : exN n ∈ ns := by
    by_contra hh
    rw [if_neg hh] at hi
    omega
  refine ⟨hns,?_⟩
  rcases pwStep_fresh_counts S ri T hst with hh | ⟨m,hr,_⟩
  · have hq := hh n
    have hlpos := Multiset.count_pos.2 hl
    rw [if_pos hns] at hi
    intro hT
    have hTpos := Multiset.count_pos.2 (Multiset.mem_coe.2 hT)
    omega
  · rw [hr] at hl
    simpa [lfacts] using hl

theorem pwSpent_fresh_persists : ∀ S ri T (n : String) (ns : List Term), LStep thy.equations thy.sig thy.protocol S ri T → exN n ∈ ns → frFact (exN n) ∉ S → (∀ x, NewFresh (S : Multiset Fact) (T : Multiset Fact) x → x ∉ ns) → frFact (exN n) ∉ T := by
  intro S ri T n ns hst hn hs hh ht
  rcases pwStep_fresh_counts S ri T hst with h | ⟨m,hr,hT⟩
  · have hp := Multiset.count_pos.2 (Multiset.mem_coe.2 ht)
    rw [h n, Multiset.count_eq_zero.2 (fun hmem => hs (Multiset.mem_coe.1 hmem)), Nat.zero_sub] at hp
    omega
  · have hm : NewFresh (S : Multiset Fact) (T : Multiset Fact) (exN m) := by
      rw [newFresh_iff,hT,Multiset.add_comm,Multiset.add_sub_cancel_right]
    have ht' := Multiset.mem_coe.2 ht
    rw [hT,Multiset.mem_add] at ht'
    rcases ht' with ho | hnew
    · exact hs (Multiset.mem_coe.1 ho)
    · have heq := Multiset.mem_singleton.1 hnew
      have he : exN n = exN m := by simpa [frFact] using heq
      exact hh _ hm (he ▸ hn)

theorem pwAdmissible_take : ∀ (tr : List (List Fact)) m, thy.Admissible (Trace.ofLists tr) → thy.Admissible (Trace.ofLists (tr.take m)) := by
  intro tr m had
  apply pwAdmissible_prefix _ (tr.drop m)
  have h := congrArg (fun l : List (List Fact) => thy.Admissible (Trace.ofLists l)) (List.take_append_drop m tr)
  exact h.mpr had

theorem pwK_admissible_prefix : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → thy.Admissible (Trace.ofLists tr) → ∀ (j : Nat) (p : Term), pwOccurs tr j (kFact p) → (∀ k < j, ¬ pwOccurs tr k pwPQ) → ∃ T ms, Run thy.equations thy.sig thy.protocol T (tr.take (j+1)) ms ∧ thy.Admissible (Trace.ofLists (tr.take (j+1))) ∧ pwOccurs (tr.take (j+1)) j (kFact p) ∧ ∀ k, ¬ pwOccurs (tr.take (j+1)) k pwPQ := by
  intro S tr ns hr ha j p hk hno
  have hno' : ∀ k ≤ j, ¬ pwOccurs tr k pwPQ := by
    intro k hkj
    rcases Nat.eq_or_lt_of_le hkj with h | hl
    · rw [h]; exact pwK_no_simultaneous_PQ S tr ns hr j p hk
    · exact hno k hl
  obtain ⟨T,ms,ht,hnot⟩ := pwPQFree_prefix S tr ns hr j hno'
  refine ⟨T,ms,ht,pwAdmissible_take tr _ ha,?_,hnot⟩
  unfold pwOccurs at hk ⊢
  simpa only [List.getElem?_take, if_pos (Nat.lt_succ_self j)] using hk

theorem pwCommunication_not_both_servers : ∀ (tr : List (List Fact)), thy.Admissible (Trace.ofLists tr) → ∀ (s r : String) (i j k : Nat), pwOccurs tr i (exA "Communication" false [exP s,exP r]) → pwOccurs tr j (exA "Server" true [exP s]) → pwOccurs tr k (exA "Server" true [exP r]) → False := by
  intro tr ha s r i j k hcom hs hr
  have h := ha restriction_communication_between_clients_and_servers (by simp [thy])
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  let ds : Dom thy.sig .msg := ⟨exP s,⟨rfl,rfl⟩,by simp [exP]⟩
  let dr : Dom thy.sig .msg := ⟨exP r,⟨rfl,rfl⟩,by simp [exP]⟩
  have h' := h θ ds dr (exAt i) (exAt j) (exAt k)
  change ¬ ((_ ∧ _) ∧ _) at h'
  apply h'
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact pwOccurs_sat tr ⟨"Communication",false,2⟩ [exT "s",exT "r"] i _ "i" rfl hcom
  · exact pwOccurs_sat tr ⟨"Server",true,1⟩ [exT "s"] j _ "j" rfl hs
  · exact pwOccurs_sat tr ⟨"Server",true,1⟩ [exT "r"] k _ "k" rfl hr

theorem pwCompromise_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"Compromised",true,1⟩ → r = rule_compromise_server := by
  intro r hr g hg he
  rcases Theory.mem_allRules.mp hr with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    repeat' rcases h with h | h
    all_goals try subst r
    all_goals first | rfl | (exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"Compromised",true,1⟩ from by decide) g hg he)
  · simp [MD.out] at hg
  · simp [MD.inn] at hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem pwCompromise_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i t, pwOccurs tr i (pwComp t) → ∃ s : String, svrEq t (exP s) ∧ ∃ σ : Subst, σ.valuation thy.sig ∧ σ ⟨"sid",.pub⟩ = exP s ∧ pwOccurs tr i (exA "AdversaryAction" false []) := by
  intro S tr ns h i t ho
  obtain ⟨r,hr,σ,hσ,g,hg,he,hh⟩ := pwOccurrence_origin S tr ns h i (pwComp t) ho
  have hr' := pwCompromise_source r hr g hg he.1.symm
  subst r
  have hg' : g = exA "Compromised" true [.var ⟨"sid",.pub⟩] := by
    simp only [rule_compromise_server, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h
    · subst g
      have hn : "Compromised" = "AdversaryAction" := congrArg FactSymbol.name he.1
      contradiction
    · exact h
  subst g
  obtain ⟨s,hs⟩ := pwPub_val σ hσ ⟨"sid",.pub⟩ rfl
  refine ⟨s,?_,σ,hσ,hs,?_⟩
  · simpa [pwComp,exA,hs] using he.2
  · have hmem : exA "AdversaryAction" false [] ∈ rule_compromise_server.acts := by decide
    exact hh _ hmem

theorem pwComp_concs_source : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"Compromised",true,1⟩ → r = rule_compromise_server := by
  intro r hr g hg he
  rcases hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals first | rfl | (exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"Compromised",true,1⟩ from by decide) g hg he)
    · simp [MD.out] at hg; subst g; contradiction
    · simp [MD.inn] at hg; subst g; contradiction
    · simp [MD.fresh] at hg; subst g; contradiction
    · simp [MD.pub] at hg; subst g; contradiction
    · simp [MD.fn] at hg; subst g; have hh : "K" = "Compromised" := congrArg FactSymbol.name he; contradiction
  · have heq : r = freshRule := hf
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwCompState_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, f.symbol = ⟨"Compromised",true,1⟩ → ∃ j, pwOccurs tr j f := by
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts prev hst ha hn ih =>
    rename_i S tr ns ri T
    intro f hf hs
    obtain ⟨r,hr,σ,hσ,he,hpre,hsucc⟩ := pwStep_ground_spec _ _ _ hst
    rcases hsucc f hf with ho | ⟨g,hg,hef⟩
    · obtain ⟨j,acts',hget,hrel⟩ := ih f ho hs
      refine ⟨j,acts',?_,hrel⟩
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1]
    · have hr' := pwComp_concs_source r hr g hg (hef.1.symm.trans hs)
      subst r
      have hg' : g ∈ rule_compromise_server.acts := by
        have hgg : g = exA "Compromised" true [.var ⟨"sid",.pub⟩] := by simpa [rule_compromise_server,exA] using hg
        rw [hgg]
        decide
      obtain ⟨u,hu,hefu⟩ := he.2.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hg')
      refine ⟨tr.length,acts,?_,u,Multiset.mem_coe.1 (ha ▸ hu),hef.trans hefu⟩
      simp
  | fresh acts x prev hst ha hx hn ih =>
    rename_i S tr ns ri T
    intro f hf hs
    rcases hst.mem_succ hf with ho | hc
    · obtain ⟨j,acts',hget,hrel⟩ := ih f ho hs
      refine ⟨j,acts',?_,hrel⟩
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1]
    · rcases pwStep_protocol_or_fresh _ _ _ hst with hp | ⟨n,hr⟩
      · exact (hst.not_newFresh hp _ hx).elim
      · rw [hr] at hc
        have hh : f = frFact (exN n) := Multiset.mem_singleton.1 hc
        subst f
        have hb : "Fr" = "Compromised" := congrArg FactSymbol.name hs
        contradiction

theorem pwNoCompState : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ (sid : String), (∀ i, ¬ pwOccurs tr i (pwComp (exP sid))) → ∀ f ∈ S, ¬ Fact.EqE thy.equations thy.sig (pwComp (exP sid)) f := by
  intro S tr ns h sid hno f hf he
  obtain ⟨i,hi⟩ := pwCompState_origin S tr ns h f hf he.1.symm
  exact hno i (pwOccurs_transport tr i _ _ he hi)

theorem pwMissing_compromise : ∀ tr (a b c : String), (¬ ∃ x y z, pwOccurs tr x (pwComp (exP a)) ∧ pwOccurs tr y (pwComp (exP b)) ∧ pwOccurs tr z (pwComp (exP c))) → ∃ sid : String, sid ∈ [a,b,c] ∧ ∀ i, ¬ pwOccurs tr i (pwComp (exP sid)) := by
  classical
  intro tr a b c h
  by_cases ha : ∃ i, pwOccurs tr i (pwComp (exP a))
  · by_cases hb : ∃ i, pwOccurs tr i (pwComp (exP b))
    · refine ⟨c,by simp,?_⟩
      intro i hi
      obtain ⟨x,hx⟩ := ha
      obtain ⟨y,hy⟩ := hb
      exact h ⟨x,y,i,hx,hy,hi⟩
    · exact ⟨b,by simp,fun i hi => hb ⟨i,hi⟩⟩
  · exact ⟨a,by simp,fun i hi => ha ⟨i,hi⟩⟩

theorem pwNoComp_take : ∀ tr n sid, (∀ i, ¬ pwOccurs tr i (pwComp (exP sid))) → ∀ i, ¬ pwOccurs (tr.take n) i (pwComp (exP sid)) := by
  intro tr n sid h i hi
  obtain ⟨acts,hget,hmem⟩ := hi
  rw [List.getElem?_take] at hget
  split at hget
  · exact h i ⟨acts,hget,hmem⟩
  · contradiction

theorem pwNoComp_prefix_state : ∀ S tr ns full n sid, Run thy.equations thy.sig thy.protocol S tr ns → tr = full.take n → (∀ i, ¬ pwOccurs full i (pwComp (exP sid))) → ∀ f ∈ S, ¬ Fact.EqE thy.equations thy.sig (pwComp (exP sid)) f := by
  intro S tr ns full n sid h htr hno
  subst tr
  exact pwNoCompState S _ ns h sid (pwNoComp_take full n sid hno)

theorem pwSafe_eavesdrop_excluded : ∀ S tr ns ri T (σ : Subst) sid, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i (pwComp (exP sid))) → σ ⟨"server",.pub⟩ = exP sid → LStep thy.equations thy.sig thy.protocol S ri T → ¬ ri.EqE thy.equations thy.sig (rule_eavesdrop_server.subst σ) := by
  intro S tr ns ri T σ sid hr hno hs hst he
  have hp : pwComp (exP sid) ∈ (rule_eavesdrop_server.subst σ).prems := by
    simp [rule_eavesdrop_server,pwComp,exA,Fact.subst,hs]
  obtain ⟨f,hf,hef⟩ := he.2.1.symm.mem hp
  exact pwNoCompState S tr ns hr sid hno f (hst.mem_prem hf) hef

theorem pwSafe_impersonation_excluded : ∀ S tr ns ri T (σ : Subst) sid, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i (pwComp (exP sid))) → σ ⟨"server",.pub⟩ = exP sid → LStep thy.equations thy.sig thy.protocol S ri T → ¬ ri.EqE thy.equations thy.sig (rule_impersonate_server.subst σ) := by
  intro S tr ns ri T σ sid hr hno hs hst he
  have hp : pwComp (exP sid) ∈ (rule_impersonate_server.subst σ).prems := by
    simp [rule_impersonate_server,pwComp,exA,Fact.subst,hs]
  obtain ⟨f,hf,hef⟩ := he.2.1.symm.mem hp
  exact pwNoCompState S tr ns hr sid hno f (hst.mem_prem hf) hef

theorem pwNoComp_step_exclusions : ∀ S tr ns ri T (σ : Subst) sid, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i (pwComp (exP sid))) → σ ⟨"server",.pub⟩ = exP sid → LStep thy.equations thy.sig thy.protocol S ri T → ¬ ri.EqE thy.equations thy.sig (rule_eavesdrop_server.subst σ) ∧ ¬ ri.EqE thy.equations thy.sig (rule_impersonate_server.subst σ) := by
  intro S tr ns ri T σ sid hr hno hs hst
  exact ⟨pwSafe_eavesdrop_excluded S tr ns ri T σ sid hr hno hs hst, pwSafe_impersonation_excluded S tr ns ri T σ sid hr hno hs hst⟩

def pwHuman (t : Term) : Fact := exA "HumanGenerated" true [t]
def pwClient0 (c t s : Term) : Fact := exA "Client_0" false [c,t,s]
def pwNameSpent (S : List Fact) (ns : List Term) (n : String) : Prop := exN n ∈ ns ∧ frFact (exN n) ∉ S

theorem pwNameSpent_run_step : ∀ S tr ns ri T acts, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → ∀ n, pwNameSpent S ns n → (∀ x, NewFresh (S : Multiset Fact) (T : Multiset Fact) x → x ∉ ns) → pwNameSpent T ns n := by
  intro S tr ns ri T acts hrun hst ha n hn hx
  exact ⟨hn.1, pwSpent_fresh_persists S ri T n ns hst hn.1 hn.2 hx⟩

theorem pwState_Human_source : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"HumanGenerated",true,1⟩ → r = rule_client_initialise := by
  intro r hr g hg he
  rcases hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals first | rfl | (exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"HumanGenerated",true,1⟩ from by decide) g hg he)
    · simp [MD.out] at hg; subst g; contradiction
    · simp [MD.inn] at hg; subst g; contradiction
    · simp [MD.fresh] at hg; subst g; contradiction
    · simp [MD.pub] at hg; subst g; contradiction
    · simp [MD.fn] at hg; subst g; have hh : "K" = "HumanGenerated" := congrArg FactSymbol.name he; contradiction
  · have heq : r = freshRule := hf
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwHuman_generated_info : ∀ (σ : Subst) n g, σ.valuation thy.sig → g ∈ rule_client_initialise.concs → Fact.EqE thy.equations thy.sig (pwHuman (exN n)) (g.subst σ) → σ ⟨"pw",.fresh⟩ = exN n ∧ frFact (exN n) ∈ (rule_client_initialise.subst σ).prems := by
  intro σ n g hσ hg he
  simp [rule_client_initialise] at hg
  rcases hg with rfl | rfl
  · have h : "HumanGenerated" = "Client_0" := congrArg FactSymbol.name he.1
    contradiction
  · have heq : svrEq (exN n) (σ ⟨"pw", .fresh⟩) := (Forall2.cons_iff _).mp he.2 |>.1
    obtain ⟨m,hm⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
    rw [hm] at heq
    have hnm := pwConst_inj (.fresh n) (.fresh m) heq
    have heq' : σ ⟨"pw",.fresh⟩ = exN n := by rw [hm]; exact congrArg Term.const hnm.symm
    refine ⟨heq', ?_⟩
    have hh : frFact (.var ⟨"pw",.fresh⟩) ∈ rule_client_initialise.prems := by decide
    have hh' := Multiset.mem_map_of_mem (Fact.subst σ) hh
    change frFact (σ ⟨"pw",.fresh⟩) ∈ (rule_client_initialise.subst σ).prems at hh'
    simpa [heq'] using hh'

theorem pwHuman_state_spent : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n f, f ∈ S → Fact.EqE thy.equations thy.sig (pwHuman (exN n)) f → pwNameSpent S ns n := by
  intro S tr ns h
  induction h with
  | nil => simp
  | @step S tr ns ri T acts prev hst ha hn ih =>
    intro n f hf he
    obtain ⟨r,hr,σ,hσ,hrEq,_,hsucc⟩ := pwStep_ground_spec S ri T hst
    rcases hsucc f hf with h | ⟨g,hg,he'⟩
    · exact pwNameSpent_run_step S tr ns ri T acts prev hst ha n (ih n f h he) (fun x hx => (hn x hx).elim)
    · have hEq := he.trans he'
      have horig := pwState_Human_source r hr g hg hEq.1.symm
      subst r
      exact pwConsumed_fresh S tr ns ri T rule_client_initialise σ n prev hst hrEq (pwHuman_generated_info σ n g hσ hg hEq).2
  | @fresh S tr ns ri T acts x prev hst ha hx hn ih =>
    intro n f hf he
    rcases pwStep_fresh_counts S ri T hst with hc | ⟨m,hr,ht⟩
    · rcases pwStep_protocol_or_fresh S ri T hst with hp | ⟨m,hr⟩
      · exact (hst.not_newFresh hp x hx).elim
      · have hm := hc m
        obtain ⟨_,_,_,_,_,hT,_,_⟩ := hst
        rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact), hr] at hT
        simp [lfacts] at hT
        rw [hr] at hm
        simp [lfacts, hT, Multiset.count_add] at hm
    · have hx' := hx
      rw [newFresh_iff, ht, Multiset.add_comm, Multiset.add_sub_cancel_right] at hx'
      have heq : x = exN m := by simpa [frFact] using hx'.symm
      have hf' := Multiset.mem_coe.2 hf
      rw [ht, Multiset.mem_add, Multiset.mem_singleton] at hf'
      rcases hf' with ho | rfl
      · have hp := ih n f (Multiset.mem_coe.1 ho) he
        refine ⟨List.mem_cons_of_mem _ hp.1, pwSpent_fresh_persists S ri T n ns hst hp.1 hp.2 ?_⟩
        intro y hy
        rw [newFresh_iff, ht, Multiset.add_comm, Multiset.add_sub_cancel_right] at hy
        have hy' : y = exN m := by simpa [frFact] using hy.symm
        rwa [hy', ← heq]
      · have hn' : "HumanGenerated" = "Fr" := congrArg FactSymbol.name he.1
        contradiction

theorem pwClient0_source : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"Client_0",false,3⟩ → r = rule_client_initialise := by
  intro r hr g hg he
  rcases hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals first | rfl | (exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"Client_0",false,3⟩ from by decide) g hg he)
    · simp [MD.out] at hg; subst g; contradiction
    · simp [MD.inn] at hg; subst g; contradiction
    · simp [MD.fresh] at hg; subst g; contradiction
    · simp [MD.pub] at hg; subst g; contradiction
    · simp [MD.fn] at hg; subst g; have hh : "K" = "Client_0" := congrArg FactSymbol.name he; contradiction
  · have heq : r = freshRule := hf
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwOccurrence_pre_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i f, pwOccurs tr i f → ∃ (S₀ : List Fact) (ns₀ : List Term) (r : Rule) (σ : Subst) (g : Fact), Run thy.equations thy.sig thy.protocol S₀ (tr.take i) ns₀ ∧ r ∈ thy.protocol ∧ σ.valuation thy.sig ∧ g ∈ r.acts ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ (∀ p ∈ r.prems, ∃ u ∈ S₀, Fact.EqE thy.equations thy.sig (p.subst σ) u) := by
  have extract : ∀ S T ri (acts : List Fact) f, LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 f → ∃ (r : Rule) (σ : Subst) (g : Fact), r ∈ thy.protocol ∧ σ.valuation thy.sig ∧ g ∈ r.acts ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ (∀ p ∈ r.prems, ∃ u ∈ S, Fact.EqE thy.equations thy.sig (p.subst σ) u) := by
    intro S T ri acts f hst ha ⟨as,heq,u,hu,he⟩
    have has : as = acts := by simpa using heq.symm
    subst as
    obtain ⟨r,hr,σ,hσ,hEq,hpre,_⟩ := pwStep_ground_spec S ri T hst
    have hu' : u ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hu
    obtain ⟨g,hg,hug⟩ := hEq.2.2.1.mem hu'
    change g ∈ r.acts.map (Fact.subst σ) at hg
    obtain ⟨g,hga,rfl⟩ := Multiset.mem_map.1 hg
    refine ⟨r,σ,g,?_,hσ,hga,he.trans hug,hpre⟩
    rcases hr with hp | hf
    · exact hp
    · have hh : r = freshRule := hf
      subst r
      simpa [freshRule] using hga
  intro S tr ns h
  induction h with
  | nil => simp [pwOccurs]
  | @step S tr ns ri T acts prev hst ha hn ih =>
    intro i f ho
    by_cases hi : i < tr.length
    · obtain ⟨S₀,ns₀,r,σ,g,hpre,hh⟩ := ih i f ((pwOccurs_append_left tr [acts] i f hi).1 ho)
      refine ⟨S₀,ns₀,r,σ,g,?_,hh⟩
      rwa [List.take_append_of_le_length (Nat.le_of_lt hi)]
    · obtain ⟨as,has,hf⟩ := ho
      have hil := (List.getElem?_eq_some_iff.1 has).1
      simp at hil
      have hi' : i = tr.length := by omega
      subst i
      rw [List.getElem?_append_right (by omega)] at has
      obtain ⟨r,σ,g,hh⟩ := extract S T ri acts f hst ha ⟨as,by simpa using has,hf⟩
      refine ⟨S,ns,r,σ,g,?_,hh⟩
      simpa [List.take_append_of_le_length] using prev
  | @fresh S tr ns ri T acts x prev hst ha hx hn ih =>
    intro i f ho
    by_cases hi : i < tr.length
    · obtain ⟨S₀,ns₀,r,σ,g,hpre,hh⟩ := ih i f ((pwOccurs_append_left tr [acts] i f hi).1 ho)
      refine ⟨S₀,ns₀,r,σ,g,?_,hh⟩
      rwa [List.take_append_of_le_length (Nat.le_of_lt hi)]
    · obtain ⟨as,has,hf⟩ := ho
      have hil := (List.getElem?_eq_some_iff.1 has).1
      simp at hil
      have hi' : i = tr.length := by omega
      subst i
      rw [List.getElem?_append_right (by omega)] at has
      obtain ⟨r,σ,g,hh⟩ := extract S T ri acts f hst ha ⟨as,by simpa using has,hf⟩
      refine ⟨S,ns,r,σ,g,?_,hh⟩
      simpa [List.take_append_of_le_length] using prev

theorem pwClient0_human : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n u, u ∈ S → ∀ cid sec, Fact.EqE thy.equations thy.sig (pwClient0 cid (exN n) sec) u → ∃ j, pwOccurs tr j (pwHuman (exN n)) := by
  have missing : ∀ S T ri (acts : List Fact), LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → ∀ n u cid sec, u ∈ T → Fact.EqE thy.equations thy.sig (pwClient0 cid (exN n) sec) u → u ∈ S ∨ pwOccurs [acts] 0 (pwHuman (exN n)) := by
    intro S T ri acts hst ha n u cid sec hu he
    obtain ⟨r, hr, σ, hσ, hEq, _, hsucc⟩ := pwStep_ground_spec S ri T hst
    rcases hsucc u hu with ho | ⟨g,hg,hgEq⟩
    · exact .inl ho
    · right
      have he' := he.trans hgEq
      have hr' := pwClient0_source r hr g hg he'.1.symm
      subst r
      simp [rule_client_initialise] at hg
      rcases hg with rfl | rfl
      · have hrel : List.Forall₂ svrEq [cid,exN n,sec] [σ ⟨"cid",.pub⟩, σ ⟨"pw",.fresh⟩, σ ⟨"secret",.fresh⟩] := he'.2
        have hp : svrEq (exN n) (σ ⟨"pw",.fresh⟩) := (Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 hrel).2 |>.1
        let g : Fact := pwHuman (.var ⟨"pw",.fresh⟩)
        have hmem : g ∈ rule_client_initialise.acts := by decide
        obtain ⟨f,hf,hh⟩ := hEq.2.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hmem)
        rw [ha, Multiset.mem_coe] at hf
        have hp' : Fact.EqE thy.equations thy.sig (pwHuman (exN n)) (g.subst σ) := ⟨rfl,.cons hp .nil⟩
        exact ⟨acts,rfl,f,hf,hp'.trans hh⟩
      · have hh : "Client_0" = "HumanGenerated" := congrArg FactSymbol.name he'.1
        contradiction
  have join : ∀ tr acts n, ((∃ j, pwOccurs tr j (pwHuman (exN n))) ∨ pwOccurs [acts] 0 (pwHuman (exN n))) → ∃ j, pwOccurs (tr ++ [acts]) j (pwHuman (exN n)) := by
    intro tr acts n h
    rcases h with ⟨i,as,hi,hh⟩ | ⟨as,hi,hh⟩
    · refine ⟨i,as,?_,hh⟩
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1]
    · have heq : as = acts := by simpa using hi.symm
      subst as
      exact ⟨tr.length,acts,by simp,hh⟩
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts hp hst ha hn ih =>
    intro n u hu cid sec he
    apply join
    rcases missing _ _ _ acts hst ha n u cid sec hu he with h | h
    · exact .inl (ih n u h cid sec he)
    · exact .inr h
  | fresh acts x hp hst ha hx hn ih =>
    intro n u hu cid sec he
    apply join
    rcases missing _ _ _ acts hst ha n u cid sec hu he with h | h
    · exact .inl (ih n u h cid sec he)
    · exact .inr h

theorem pwRegister_before_human : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i n, pwOccurs tr i (pwFact (exN n) (exN n)) → ∃ j < i, pwOccurs tr j (pwHuman (exN n)) := by
  intro S tr ns hrun i n hsecret
  obtain ⟨st,ms,r,σ,g,hpre,hr,hσ,hg,he,hprem⟩ := pwOccurrence_pre_origin S tr ns hrun i _ hsecret
  have hsym : g.symbol = ⟨"Secret",false,3⟩ := he.1.symm
  have hreg := pwSecret_source r hr g hg hsym
  subst r
  obtain ⟨v,k,t,ha,rfl,ht,s,rfl⟩ := pwSecret_labels g hg hsym
  have hrel := he.2
  change List.Forall₂ svrEq [exN n,exP "pw",exN n] (g.args.map (Term.subst σ)) at hrel
  rw [ha] at hrel
  simp only [List.map_cons, List.map_nil, Term.subst_var', Forall2.cons_iff, Forall2.nil_iff, and_true] at hrel
  let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
  obtain ⟨u,hu,heq⟩ := hprem p (by decide)
  have hpow : Fact.EqE thy.equations thy.sig (pwClient0 (σ ⟨"cid",.pub⟩) (exN n) (σ ⟨"secret",.fresh⟩)) (p.subst σ) := ⟨rfl,.cons (.refl _) (.cons hrel.1 (.cons (.refl _) .nil))⟩
  obtain ⟨j,acts,hget,hact⟩ := pwClient0_human st (tr.take i) ms hpre n u hu _ _ (hpow.trans heq)
  have hj := (List.getElem?_eq_some_iff.1 hget).1
  simp only [List.length_take] at hj
  have hi : j < i := lt_of_lt_of_le hj (Nat.min_le_left ..)
  refine ⟨j,hi,acts,?_,hact⟩
  simpa [List.getElem?_take, hi] using hget

theorem pwKnowledge_prestate : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i t, pwOccurs tr i (kFact t) → ∃ S₀ ns₀, Run thy.equations thy.sig thy.protocol S₀ (tr.take i) ns₀ ∧ ∃ u ∈ S₀, Fact.EqE thy.equations thy.sig (kFact t) u := by
  intro S tr ns hrun i t hi
  obtain ⟨S₀,ns₀,r,σ,g,hpre,hr,hσ,hg,he,hprem⟩ := pwOccurrence_pre_origin S tr ns hrun i _ hi
  have hin := pwK_source r hr g hg he.1.symm
  subst r
  have hgp : g ∈ MD.inn.prems := by simpa [MD.inn] using hg
  obtain ⟨u,hu,he'⟩ := hprem g hgp
  exact ⟨S₀,ns₀,hpre,u,hu,he.trans he'⟩

def pwStateBarrier : Prop :=
  ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term),
    Run thy.equations thy.sig thy.protocol S tr ns →
    thy.Admissible (Trace.ofLists tr) →
    ∀ (n sid : String),
    (∀ j, ¬ pwOccurs tr j pwPQ) →
    (∀ j, ¬ pwOccurs tr j (pwComp (exP sid))) →
    (∃ (T : List Fact) (suffix : List (List Fact)) (ms : List Term) (i : Nat) (a b c : String),
      Run thy.equations thy.sig thy.protocol T (tr ++ suffix) ms ∧ thy.Admissible (Trace.ofLists (tr ++ suffix)) ∧
      (∀ j, ¬ pwOccurs (tr ++ suffix) j (pwComp (exP sid))) ∧
      pwOccurs (tr ++ suffix) i (pwFact (exN n) (exN n)) ∧
      pwOccurs (tr ++ suffix) i (pwInvolved (exN n) (exP a) (exP b) (exP c)) ∧
      sid ∈ [a,b,c]) →
    ∀ u ∈ S, ¬ Fact.EqE thy.equations thy.sig (kFact (exN n)) u

theorem pwStateBarrier_suffices : pwStateBarrier → thy.AllTraces lemma_pw_pre_quantum_secrecy := by
  intro barrier
  apply pwRegistered_suffices
  classical
  intro S tr ns hrun had n i j a b c hsecret hinvolved hknow hno
  by_contra hm
  obtain ⟨sid,hsid,hsafe⟩ := pwMissing_compromise tr a b c hm
  obtain ⟨st,ms,hpre,u,hu,he⟩ := pwKnowledge_prestate S tr ns hrun j _ hknow
  apply barrier st (tr.take j) ms hpre (pwAdmissible_take tr j had) n sid _ (pwNoComp_take tr j sid hsafe) _ u hu he
  · intro k hk
    obtain ⟨acts,hacts,hf⟩ := hk
    have hlt := (List.getElem?_eq_some_iff.1 hacts).1
    simp only [List.length_take] at hlt
    have hkj : k < j := lt_of_lt_of_le hlt (Nat.min_le_left j tr.length)
    exact hno k (Nat.le_of_lt hkj) ⟨acts, by simpa [List.getElem?_take, hkj] using hacts, hf⟩
  · refine ⟨S,tr.drop j,ns,i,a,b,c,?_⟩
    rw [List.take_append_drop]
    exact ⟨hrun,had,hsafe,hsecret,hinvolved,hsid⟩

def pwUnconstrained (s : String) : Prop := s ∈ (["h", "KDF", "pk"] : List String)
noncomputable def pwProjection (s : String) (j : Nat) : Model where
  V := svrMQ × svrMQ
  const c := (svrQbase.const c, svrQbase.const c)
  fn f xs := (svrQfn f (xs.map Prod.fst),
    if f.name = s then ((xs[j]?).map Prod.fst).getD (svrQmk svrTrue)
    else if f.name = "revealVerify" then svrQmk svrTrue
    else svrQfn f (xs.map Prod.snd))

theorem pwProjection_fst : ∀ s j (ρ : Var → (pwProjection s j).V) t, ((pwProjection s j).eval ρ t).1 = svrQbase.eval (fun v => (ρ v).1) t := by
  intro s j ρ t
  refine Term.rec (motive_1 := fun t => ((pwProjection s j).eval ρ t).1 = svrQbase.eval (fun v => (ρ v).1) t) (motive_2 := fun ts => (ts.map ((pwProjection s j).eval ρ)).map Prod.fst = ts.map (svrQbase.eval (fun v => (ρ v).1))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih
    exact (congrArg (svrQfn f) ((congrArg (List.map Prod.fst) (Model.evalList_eq_map (pwProjection s j) ρ ts)).trans (ih.trans (Model.evalList_eq_map svrQbase (fun v => (ρ v).1) ts).symm)))
  · rfl
  · intro a as ha hs; change ((pwProjection s j).eval ρ a).1 :: _ = _; rw [ha, hs]; rfl

theorem pwSpent_excludes_fresh_deduction : ∀ S tr ns ri T n (σ : Subst), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → pwNameSpent S ns n → σ ⟨"x.0",.fresh⟩ = exN n → ¬ ri.EqE thy.equations thy.sig (MD.fresh.subst σ) := by
  intro S tr ns ri T n σ hrun hstep hspent hval he
  have hp : frFact (exN n) ∈ (MD.fresh.subst σ).prems := by
    change frFact (exN n) ∈ ({frFact (σ ⟨"x.0",.fresh⟩)} : Multiset Fact)
    simp [hval]
  have h := pwStep_fresh_prem_exact S tr ns ri T MD.fresh σ n hrun hstep he hp
  exact hspent.2 (hstep.mem_prem (Multiset.mem_filter.1 h).1)

theorem pwRegistered_prestate_has_client : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i n, pwOccurs tr i (pwFact (exN n) (exN n)) → ∃ (st : List Fact) (ms : List Term) (cid sec : Term) (u : Fact), Run thy.equations thy.sig thy.protocol st (tr.take i) ms ∧ u ∈ st ∧ Fact.EqE thy.equations thy.sig (pwClient0 cid (exN n) sec) u := by
  intro S tr ns hrun i n hsecret
  obtain ⟨st,ms,r,σ,g,hpre,hr,hσ,hg,he,hprem⟩ := pwOccurrence_pre_origin S tr ns hrun i _ hsecret
  have hsym : g.symbol = ⟨"Secret",false,3⟩ := he.1.symm
  have hreg := pwSecret_source r hr g hg hsym
  subst r
  obtain ⟨v,k,t,ha,rfl,ht,s,rfl⟩ := pwSecret_labels g hg hsym
  have hrel := he.2
  change List.Forall₂ svrEq [exN n,exP "pw",exN n] (g.args.map (Term.subst σ)) at hrel
  rw [ha] at hrel
  simp only [List.map_cons, List.map_nil, Term.subst_var', Forall2.cons_iff, Forall2.nil_iff, and_true] at hrel
  let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
  obtain ⟨u,hu,heq⟩ := hprem p (by decide)
  have hpow : Fact.EqE thy.equations thy.sig (pwClient0 (σ ⟨"cid",.pub⟩) (exN n) (σ ⟨"secret",.fresh⟩)) (p.subst σ) := ⟨rfl,.cons (.refl _) (.cons hrel.1 (.cons (.refl _) .nil))⟩
  exact ⟨st,ms,_,_,u,hpre,hu,hpow.trans heq⟩

theorem pwProjection_sat_of : ∀ s j, pwUnconstrained s → svrQbase.Satisfies thy.equations → (pwProjection s j).Satisfies thy.equations := by
  intro s j hs hb e he ρ
  apply Prod.ext
  · rw [pwProjection_fst, pwProjection_fst]; exact hb e he _
  · have hb' := hb e he (fun v => (ρ v).2)
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
    all_goals rcases (show s = "h" ∨ s = "KDF" ∨ s = "pk" from by simpa [pwUnconstrained] using hs) with rfl|rfl|rfl
    all_goals first | exact hb' | (change svrQmk svrTrue = svrQfn ⟨"true",0⟩ []; exact (svrQfn_eval _ [] (by simp [thy]) rfl).symm)

theorem pwProjection_cancel : ∀ (f : FunctionSymbol) (as bs : List Term) (j : Nat), pwUnconstrained f.name → svrQbase.Satisfies thy.equations → (ha : j < as.length) → (hb : j < bs.length) → svrMsg (Term.app f as) → svrMsg (Term.app f bs) → svrEq (.app f as) (.app f bs) → svrEq (as[j]'ha) (bs[j]'hb) := by
  intro f as bs j hf hs ha hb hma hmb he
  let ρ : Var → (pwProjection f.name j).V := fun v => (svrQclass (.var v), svrQclass (.var v))
  let M := pwProjection f.name j
  have hm : M.Satisfies thy.equations := pwProjection_sat_of _ _ hf hs
  have h := congrArg Prod.snd (Model.eval_sound hm ρ he)
  have obs : ∀ (l : List Term) (hl : j < l.length), (M.eval ρ (.app f l)).2 = (M.eval ρ l[j]).1 := by
    intro l hl
    rw [Model.eval_app]
    change (if f.name = f.name then ((((l.map (M.eval ρ))[j]?).map Prod.fst).getD (svrQmk svrTrue)) else _) = _
    rw [if_pos rfl, List.getElem?_map, List.getElem?_eq_getElem hl]
    rfl
  rw [obs as ha, obs bs hb, pwProjection_fst, pwProjection_fst] at h
  have has := ((Term.wellSorted_app ..).1 hma.1).2.2 _ (List.getElem_mem ha)
  have hbs := ((Term.wellSorted_app ..).1 hmb.1).2.2 _ (List.getElem_mem hb)
  let σ : Subst := Term.var
  have hσ : σ.wellSorted thy.sig := fun v => ⟨by simp [σ], by simp [σ]⟩
  have hi : ∀ t : Term, t.subst σ = t := by
    intro t
    refine Term.rec (motive_1 := fun t => t.subst σ = t) (motive_2 := fun ts => ts.map (Term.subst σ) = ts) ?_ ?_ ?_ ?_ ?_ t
    · intro c; rfl
    · intro v; rfl
    · intro f ts ih; simp only [Term.subst_app',ih]
    · rfl
    · intro a as ha ih; simp only [List.map_cons, ha, ih]
  have ea := svrQbase_eval (fun v => (ρ v).1) σ hσ as[j] ⟨has.2,has.1⟩ (fun _ _ => rfl)
  have eb := svrQbase_eval (fun v => (ρ v).1) σ hσ bs[j] ⟨hbs.2,hbs.1⟩ (fun _ _ => rfl)
  rw [hi] at ea eb
  exact (svrQclass_eq ⟨has.2,has.1⟩ ⟨hbs.2,hbs.1⟩).1 (ea.symm.trans (h.trans eb))

def pwSigList : List FunctionSymbol := [⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"h", 1⟩, ⟨"senc", 2⟩, ⟨"sdec", 2⟩, ⟨"union", 2⟩, ⟨"exp", 2⟩, ⟨"mult", 2⟩, ⟨"inv", 1⟩, ⟨"one", 0⟩, ⟨"DH_neutral", 0⟩, ⟨"KDF", 2⟩, ⟨"revealSign", 3⟩, ⟨"revealVerify", 4⟩, ⟨"getMessage", 1⟩, ⟨"pk", 1⟩, ⟨"true", 0⟩, ⟨"sadd", 2⟩, ⟨"padd", 2⟩, ⟨"pneg", 1⟩]
def pwWf : Term → Bool
  | .var v => v.sort == .msg
  | .const c => c.sort ≼ .msg
  | .app f ts => decide (f ∈ pwSigList) && (f.arity == ts.length) && (ts.map (pwWf ·)).all id

theorem pwWf_sound : ∀ t, pwWf t = true → svrMsg t ∧ ∀ v ∈ svrVars t, v.sort = .msg := by
  have sym : ∀ f : FunctionSymbol, f ∈ pwSigList → f ∈ thy.sig.symbols := by
    intro f h
    simpa [pwSigList,thy] using h
  intro t
  refine Term.rec (motive_1 := fun t => pwWf t = true → svrMsg t ∧ ∀ v ∈ svrVars t, v.sort = .msg) (motive_2 := fun ts => ∀ t ∈ ts, pwWf t = true → svrMsg t ∧ ∀ v ∈ svrVars t, v.sort = .msg) ?_ ?_ ?_ ?_ ?_ t
  · intro c h
    exact ⟨⟨by simp,by simpa [pwWf] using h⟩, by simp [svrVars]⟩
  · intro v h
    have hv : v.sort = .msg := by simpa [pwWf] using h
    simp [svrVars,svrMsg,hv]
  · intro f ts ih h
    simp only [pwWf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_map, Function.comp_def, id_eq] at h
    have ht : ∀ t ∈ ts, pwWf t = true := by simpa only [List.all_eq_true] using h.2
    refine ⟨svrMsg_app f ts (sym f h.1.1) h.1.2 (fun t hm => (ih t hm (ht t hm)).1), ?_⟩
    intro v hv
    rw [svrVars] at hv
    obtain ⟨t, hm, hvm⟩ := List.mem_flatMap.1 hv
    exact (ih t hm (ht t hm)).2 v hvm
  · simp
  · intro t ts ih ihs u hu hw
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ih hw
    · exact ihs u hu hw

theorem pwBase_sat : svrQbase.Satisfies thy.equations := by
  have spec : ∀ e : Equation, pwWf e.lhs = true → pwWf e.rhs = true → e.lhs.sort = e.rhs.sort → e.wellSorted thy.sig ∧ svrMsg e.lhs ∧ svrMsg e.rhs ∧ ∀ v ∈ svrVars e.lhs ++ svrVars e.rhs, v.sort = .msg := by
    intro e hl hr hs
    obtain ⟨ha,hav⟩ := pwWf_sound _ hl
    obtain ⟨hb,hbv⟩ := pwWf_sound _ hr
    refine ⟨⟨ha.1,hb.1,hs⟩,ha,hb,?_⟩
    intro v hv
    exact (List.mem_append.1 hv).elim (hav v) (hbv v)
  apply svrQbase_sat_of
  intro e he
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> refine spec _ ?_ ?_ rfl <;> simp only [pwWf, List.map_cons, List.map_nil, List.all_cons, List.all_nil, List.length_cons, List.length_nil, id_eq] <;> decide

theorem pwEq_constructor_cancel : ∀ (f : FunctionSymbol) (as bs : List Term) (j : Nat), pwUnconstrained f.name → (ha : j < as.length) → (hb : j < bs.length) → svrMsg (Term.app f as) → svrMsg (Term.app f bs) → svrEq (.app f as) (.app f bs) → svrEq (as[j]'ha) (bs[j]'hb) := by
  intro f as bs j hf
  exact pwProjection_cancel f as bs j hf pwBase_sat

theorem pwServerConcs_source : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"Server",true,1⟩ → r = rule_create_server := by
  intro r hr g hg he
  rcases hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals first | rfl | (exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"Server",true,1⟩ from by decide) g hg he)
    · simp [MD.out] at hg; subst g; contradiction
    · simp [MD.inn] at hg; subst g; contradiction
    · simp [MD.fresh] at hg; subst g; contradiction
    · simp [MD.pub] at hg; subst g; contradiction
    · simp [MD.fn] at hg; subst g; have hh : "K" = "Server" := congrArg FactSymbol.name he; contradiction
  · have heq : r = freshRule := hf
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwServerState_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, f.symbol = ⟨"Server",true,1⟩ → ∃ j, pwOccurs tr j f := by
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts prev hst ha hn ih =>
    rename_i S tr ns ri T
    intro f hf hs
    obtain ⟨r,hr,σ,hσ,he,hpre,hsucc⟩ := pwStep_ground_spec _ _ _ hst
    rcases hsucc f hf with ho | ⟨g,hg,hef⟩
    · obtain ⟨j,acts',hget,hrel⟩ := ih f ho hs
      refine ⟨j,acts',?_,hrel⟩
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1]
    · have hr' := pwServerConcs_source r hr g hg (hef.1.symm.trans hs)
      subst r
      have hg' : g ∈ rule_create_server.acts := by
        have hgg : g = exA "Server" true [.var ⟨"sid",.pub⟩] := by simpa [rule_create_server,exA] using hg
        rw [hgg]
        decide
      obtain ⟨u,hu,hefu⟩ := he.2.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hg')
      exact ⟨tr.length,acts,by simp,u,Multiset.mem_coe.1 (ha ▸ hu),hef.trans hefu⟩
  | fresh acts x prev hst ha hx hn ih =>
    rename_i S tr ns ri T
    intro f hf hs
    rcases hst.mem_succ hf with ho | hc
    · obtain ⟨j,acts',hget,hrel⟩ := ih f ho hs
      refine ⟨j,acts',?_,hrel⟩
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1]
    · rcases pwStep_protocol_or_fresh _ _ _ hst with hp | ⟨n,hr⟩
      · exact (hst.not_newFresh hp _ hx).elim
      · rw [hr] at hc
        have hh : f = frFact (exN n) := Multiset.mem_singleton.1 hc
        subst f
        have hb : "Fr" = "Server" := congrArg FactSymbol.name hs
        contradiction

theorem pwCompromise_requires_creation : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i t, pwOccurs tr i (pwComp t) → ∃ j < i, pwOccurs tr j (exA "Server" true [t]) := by
  intro S tr ns hrun i t hact
  obtain ⟨st,ms,r,σ,g,hpre,hr,hσ,hg,he,hprem⟩ := pwOccurrence_pre_origin S tr ns hrun i _ hact
  have hc := pwCompromise_source r hr g hg he.1.symm
  subst r
  simp [rule_compromise_server] at hg
  rcases hg with rfl | rfl
  · have hn : "Compromised" = "AdversaryAction" := congrArg FactSymbol.name he.1
    contradiction
  · let p := exA "Server" true [.var ⟨"sid",.pub⟩]
    obtain ⟨u,hu,hrel⟩ := hprem p (by decide)
    have hep : Fact.EqE thy.equations thy.sig (exA "Server" true [t]) (p.subst σ) := ⟨rfl,he.2⟩
    obtain ⟨j,as,hget,hh⟩ := pwServerState_origin st (tr.take i) ms hpre u hu hrel.1.symm
    have hlt := (List.getElem?_eq_some_iff.1 hget).1
    simp only [List.length_take] at hlt
    have hj : j < i := lt_of_lt_of_le hlt (Nat.min_le_left ..)
    refine ⟨j,hj,as,?_,?_⟩
    · simpa [List.getElem?_take,hj] using hget
    · obtain ⟨w,hw,he'⟩ := hh
      exact ⟨w,hw,hep.trans (hrel.trans he')⟩

theorem pwCompromise_excludes_peer_channel : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → thy.Admissible (Trace.ofLists tr) → ∀ (s r : String) (i j k : Nat), pwOccurs tr i (exA "Communication" false [exP s,exP r]) → pwOccurs tr j (pwComp (exP s)) → pwOccurs tr k (exA "Server" true [exP r]) → False := by
  intro S tr ns hrun had s r i j k hcomm hcomp hsrv
  obtain ⟨j',hj',hs⟩ := pwCompromise_requires_creation S tr ns hrun j (exP s) hcomp
  exact pwCommunication_not_both_servers tr had s r i j' k hcomm hs hsrv

theorem pwAdmissible_neq : ∀ (tr : List (List Fact)), thy.Admissible (Trace.ofLists tr) → ∀ (a b : Dom thy.sig .msg) i, pwOccurs tr i (exA "NEQ" false [a.1,b.1]) → ¬ svrEq a.1 b.1 := by
  intro tr had a b i h
  have hneq := had restriction_NEQ (by simp [thy])
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  have h' := hneq θ a b (exAt i)
  change (Formula.act ⟨⟨"NEQ",false,2⟩,[exT "x",exT "y"]⟩ "i").sat thy.equations thy.sig (Trace.ofLists tr) _ → ¬ svrEq a.1 b.1 at h'
  apply h'
  exact pwOccurs_sat tr ⟨"NEQ",false,2⟩ [exT "x",exT "y"] i _ "i" rfl h

theorem pwServerActs_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"Server",true,1⟩ → r = rule_create_server := by
  intro r hr g hg hs
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    repeat' rcases hp with hp | hp
    all_goals try subst r
    all_goals first | rfl | (exfalso; apply (show ∀ a ∈ _, a.symbol ≠ ⟨"Server", true, 1⟩ from by decide) g hg hs)
  · simp [MD.out] at hg
  · simp [MD.inn] at hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem pwNoAdvServer : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → thy.Admissible (Trace.ofLists tr) → ∀ i, ¬ pwOccurs tr i (exA "Server" true [exP "adv"]) := by
  intro S tr ns hrun had i hs
  obtain ⟨r,hr,σ,hσ,g,hg,he,ha⟩ := pwOccurrence_origin S tr ns hrun i _ hs
  have hsrc := pwServerActs_source r hr g hg he.1.symm
  subst r
  simp [rule_create_server] at hg
  rcases hg with rfl | rfl
  · have hf : "Server" = "NEQ" := congrArg FactSymbol.name he.1
    contradiction
  · have he' : svrEq (exP "adv") (σ ⟨"sid",.pub⟩) := (Forall2.cons_iff _).1 he.2 |>.1
    let p : Fact := exA "NEQ" false [.var ⟨"sid",.pub⟩,exP "adv"]
    have hp := ha p (by decide)
    have ht : Fact.EqE thy.equations thy.sig (exA "NEQ" false [exP "adv",exP "adv"]) (p.subst σ) := ⟨rfl,.cons he' (.cons (.refl _) .nil)⟩
    let a : Dom thy.sig .msg := ⟨exP "adv",⟨rfl,rfl⟩,by simp [exP]⟩
    exact pwAdmissible_neq tr had a a i (pwOccurs_transport _ _ _ _ ht hp) (.refl _)

theorem pwInvolved_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"InvolvedServers",false,4⟩ → r = rule_client_register ∨ r = rule_client_reconstruct_phase1 := by
  intro r hr g hg hs
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    repeat' rcases hp with hp | hp
    all_goals try subst r
    all_goals first | exact .inl rfl | exact .inr rfl | (exfalso; apply (show ∀ a ∈ _, a.symbol ≠ ⟨"InvolvedServers", false, 4⟩ from by decide) g hg hs)
  · simp [MD.out] at hg
  · simp [MD.inn] at hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem pwInvolved_requires_creation : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i t a b c, pwOccurs tr i (pwInvolved t a b c) → ∀ s ∈ [a,b,c], ∃ j < i, pwOccurs tr j (exA "Server" true [s]) := by
  intro S tr ns hrun i t a b c hi s hs
  obtain ⟨st,ms,r,σ,g,hpre,hr,hσ,hg,he,hprem⟩ := pwOccurrence_pre_origin S tr ns hrun i _ hi
  have hor := pwInvolved_source r hr g hg he.1.symm
  let pg := pwInvolved (.var ⟨"pw",.fresh⟩) (.var ⟨"sid1",.pub⟩) (.var ⟨"sid2",.pub⟩) (.var ⟨"sid3",.pub⟩)
  have hgg : g = pg := by
    have hh : g.symbol = ⟨"InvolvedServers",false,4⟩ := he.1.symm
    rcases hor with rfl | rfl
    · simp [rule_client_register] at hg
      repeat' rcases hg with hg | hg
      all_goals first | rfl | (exfalso; exact (show _ ≠ _ from by decide) hh)
    · simp [rule_client_reconstruct_phase1] at hg
      repeat' rcases hg with hg | hg
      all_goals first | rfl | (exfalso; exact (show _ ≠ _ from by decide) hh)
  subst g
  have hh : List.Forall₂ svrEq [t,a,b,c] [σ ⟨"pw",.fresh⟩,σ ⟨"sid1",.pub⟩,σ ⟨"sid2",.pub⟩,σ ⟨"sid3",.pub⟩] := he.2
  simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at hh
  have serve : ∀ (v : Var), (exA "Server" true [.var v] ∈ r.prems) → svrEq s (σ v) → ∃ j < i, pwOccurs tr j (exA "Server" true [s]) := by
    intro v hp hv
    obtain ⟨u,hu,heq⟩ := hprem _ hp
    obtain ⟨j,as,hget,w,hw,he'⟩ := pwServerState_origin st (tr.take i) ms hpre u hu heq.1.symm
    have hb := (List.getElem?_eq_some_iff.1 hget).1
    simp only [List.length_take] at hb
    have hj : j < i := lt_of_lt_of_le hb (Nat.min_le_left ..)
    refine ⟨j,hj,as,by simpa [List.getElem?_take,hj] using hget,w,hw,?_⟩
    have heqw : Fact.EqE thy.equations thy.sig (exA "Server" true [s]) ((exA "Server" true [.var v]).subst σ) := ⟨rfl,.cons hv .nil⟩
    exact heqw.trans (heq.trans he')
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl
  · apply serve ⟨"sid1",.pub⟩ _ hh.2.1
    rcases hor with rfl | rfl <;> decide
  · apply serve ⟨"sid2",.pub⟩ _ hh.2.2.1
    rcases hor with rfl | rfl <;> decide
  · apply serve ⟨"sid3",.pub⟩ _ hh.2.2.2
    rcases hor with rfl | rfl <;> decide

theorem pwNoAdvInvolved : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → thy.Admissible (Trace.ofLists tr) → ∀ i t a b c, pwOccurs tr i (pwInvolved t a b c) → exP "adv" ∉ [a,b,c] := by
  intro S tr ns hrun had i t a b c h ho
  obtain ⟨j,_,hj⟩ := pwInvolved_requires_creation S tr ns hrun i t a b c h (exP "adv") ho
  exact pwNoAdvServer S tr ns hrun had j hj

theorem pwNoAdvCompromise : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → thy.Admissible (Trace.ofLists tr) → ∀ i, ¬ pwOccurs tr i (pwComp (exP "adv")) := by
  intro S tr ns hrun had i hi
  obtain ⟨j,_,hj⟩ := pwCompromise_requires_creation S tr ns hrun i (exP "adv") hi
  exact pwNoAdvServer S tr ns hrun had j hj

theorem pwCandidate_source : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"BruteforceCandidate",true,1⟩ → r = rule_client_register ∨ r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2 := by
  intro r hr g hg he
  rcases hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | (exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"BruteforceCandidate",true,1⟩ from by decide) g hg he)
    · simp [MD.out] at hg; subst g; contradiction
    · simp [MD.inn] at hg; subst g; contradiction
    · simp [MD.fresh] at hg; subst g; contradiction
    · simp [MD.pub] at hg; subst g; contradiction
    · simp [MD.fn] at hg; subst g; have hh : "K" = "BruteforceCandidate" := congrArg FactSymbol.name he; contradiction
  · have heq : r = freshRule := hf
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwCandidate_state_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, f.symbol = ⟨"BruteforceCandidate",true,1⟩ → ∃ (r : Rule) (σ : Subst) (g : Fact), (r = rule_client_register ∨ r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ ∃ j, ∀ a ∈ r.acts, pwOccurs tr j (a.subst σ) := by
  have step : ∀ S ri T tr (acts : List Fact), LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → ∀ f ∈ T, f.symbol = ⟨"BruteforceCandidate",true,1⟩ → f ∈ S ∨ ∃ (r : Rule) (σ : Subst) (g : Fact), (r = rule_client_register ∨ r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ ∃ j, ∀ a ∈ r.acts, pwOccurs (tr ++ [acts]) j (a.subst σ) := by
    intro S ri T tr acts hst ha f hf hs
    obtain ⟨r,hr,σ,hσ,hEq,hpre,hsucc⟩ := pwStep_ground_spec S ri T hst
    rcases hsucc f hf with ho | ⟨g,hg,hge⟩
    · exact .inl ho
    · right
      refine ⟨r,σ,g,pwCandidate_source r hr g hg (hge.1.symm.trans hs),hσ,hg,hge,tr.length,?_⟩
      intro a ha'
      obtain ⟨b,hb,he⟩ := hEq.2.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) ha')
      exact ⟨acts,by simp,b,Multiset.mem_coe.1 (ha ▸ hb),he⟩
  have next : ∀ tr (acts : List Fact) S T ri, LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → (∀ f ∈ S, f.symbol = ⟨"BruteforceCandidate",true,1⟩ → ∃ (r : Rule) (σ : Subst) (g : Fact), (r = rule_client_register ∨ r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ ∃ j, ∀ a ∈ r.acts, pwOccurs tr j (a.subst σ)) → ∀ f ∈ T, f.symbol = ⟨"BruteforceCandidate",true,1⟩ → ∃ (r : Rule) (σ : Subst) (g : Fact), (r = rule_client_register ∨ r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ ∃ j, ∀ a ∈ r.acts, pwOccurs (tr ++ [acts]) j (a.subst σ) := by
    intro tr acts S T ri hst ha ih f hf hs
    rcases step S ri T tr acts hst ha f hf hs with h | h
    · obtain ⟨r,σ,g,hr,hσ,hg,he,j,hh⟩ := ih f h hs
      refine ⟨r,σ,g,hr,hσ,hg,he,j,?_⟩
      intro a ha'
      obtain ⟨as,hget,heq⟩ := hh a ha'
      refine ⟨as,?_,heq⟩
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1]
    · exact h
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts prev hst ha hn ih => exact next _ acts _ _ _ hst ha ih
  | fresh acts x prev hst ha hf hn ih => exact next _ acts _ _ _ hst ha ih

theorem pwGuessEvent_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"BruteforceAttack",false,2⟩ → r = rule_bruteforce := by
  intro r hr g hg hs
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    repeat' rcases hp with hp | hp
    all_goals try subst r
    all_goals first | rfl | (exfalso; apply (show ∀ a ∈ _, a.symbol ≠ ⟨"BruteforceAttack", false, 2⟩ from by decide) g hg hs)
  · simp [MD.out] at hg
  · simp [MD.inn] at hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem pwGuessEvent_prestate : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i n t, pwOccurs tr i (exA "BruteforceAttack" false [exN n,t]) → ∃ (st : List Fact) (ms : List Term), Run thy.equations thy.sig thy.protocol st (tr.take i) ms ∧ (∃ u ∈ st, Fact.EqE thy.equations thy.sig (pwHuman (exN n)) u) ∧ (∃ u ∈ st, Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) u) ∧ (∃ u ∈ st, Fact.EqE thy.equations thy.sig (exA "Bruteforce" true [exN n,t]) u) := by
  intro S tr ns hrun i n t hi
  obtain ⟨st,ms,r,σ,g,hpre,hr,hσ,hg,he,hprem⟩ := pwOccurrence_pre_origin S tr ns hrun i _ hi
  have hsrc := pwGuessEvent_source r hr g hg he.1.symm
  subst r
  simp [rule_bruteforce] at hg
  rcases hg with rfl | rfl
  · have hbad : "BruteforceAttack" = "AdversaryAction" := congrArg FactSymbol.name he.1
    contradiction
  · have ht : List.Forall₂ svrEq [exN n,t] [σ ⟨"v",.fresh⟩,σ ⟨"t",.msg⟩] := he.2
    simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at ht
    refine ⟨st,ms,hpre,?_,?_,?_⟩
    · let p := pwHuman (.var ⟨"v",.fresh⟩)
      obtain ⟨u,hu,heq⟩ := hprem p (by decide)
      have hp : Fact.EqE thy.equations thy.sig (pwHuman (exN n)) (p.subst σ) := ⟨rfl,.cons ht.1 .nil⟩
      exact ⟨u,hu,hp.trans heq⟩
    · let p := exA "BruteforceCandidate" true [.var ⟨"t",.msg⟩]
      obtain ⟨u,hu,heq⟩ := hprem p (by decide)
      have hp : Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (p.subst σ) := ⟨rfl,.cons ht.2 .nil⟩
      exact ⟨u,hu,hp.trans heq⟩
    · let p := exA "Bruteforce" true [.var ⟨"v",.fresh⟩, .var ⟨"t",.msg⟩]
      obtain ⟨u,hu,heq⟩ := hprem p (by decide)
      have hp : Fact.EqE thy.equations thy.sig (exA "Bruteforce" true [exN n,t]) (p.subst σ) := ⟨rfl,.cons ht.1 (.cons ht.2 .nil)⟩
      exact ⟨u,hu,hp.trans heq⟩

theorem pwHumanAct_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"HumanGenerated",true,1⟩ → r = rule_client_initialise := by
  intro r hr g hg hs
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    repeat' rcases hp with hp | hp
    all_goals try subst r
    all_goals first | rfl | (exfalso; apply (show ∀ a ∈ _, a.symbol ≠ ⟨"HumanGenerated", true, 1⟩ from by decide) g hg hs)
  · simp [MD.out] at hg
  · simp [MD.inn] at hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem pwGuessEvent_candidate_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i n t, pwOccurs tr i (exA "BruteforceAttack" false [exN n,t]) → ∃ (r : Rule) (σ : Subst) (g : Fact) (j : Nat), j < i ∧ (r = rule_client_register ∨ r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) ∧ ∀ a ∈ r.acts, pwOccurs tr j (a.subst σ) := by
  intro S tr ns hrun i n t hi
  obtain ⟨st,ms,hpre,_,⟨f,hf,he⟩,_⟩ := pwGuessEvent_prestate S tr ns hrun i n t hi
  obtain ⟨r,σ,g,hr,hσ,hg,hfg,j,hj⟩ := pwCandidate_state_origin st (tr.take i) ms hpre f hf he.1.symm
  have has : ∃ a, a ∈ r.acts := by
    rcases hr with rfl | rfl | rfl
    · exact ⟨exA "DISTINCT" false [.var ⟨"sid1",.pub⟩,.var ⟨"sid2",.pub⟩,.var ⟨"sid3",.pub⟩], by decide⟩
    · exact ⟨exA "DISTINCT" false [.var ⟨"sid1",.pub⟩,.var ⟨"sid2",.pub⟩,.var ⟨"sid3",.pub⟩], by decide⟩
    · exact ⟨exA "ClientReconstructPhase2" false [.var ⟨"cid",.pub⟩,.var ⟨"pw",.fresh⟩], by decide⟩
  obtain ⟨a,ha⟩ := has
  obtain ⟨as,hget,_⟩ := hj a ha
  have hlt := (List.getElem?_eq_some_iff.1 hget).1
  simp only [List.length_take] at hlt
  have hj' : j < i := lt_of_lt_of_le hlt (Nat.min_le_left ..)
  refine ⟨r,σ,g,j,hj',hr,hσ,hg,he.trans hfg,?_⟩
  intro b hb
  obtain ⟨bs,hbs,hact⟩ := hj b hb
  exact ⟨bs,by simpa [List.getElem?_take,hj'] using hbs,hact⟩

theorem pwSCKnows_source : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"SCKnows",true,2⟩ → r = rule_forward := by
  intro r hr g hg he
  rcases hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals first | rfl | (exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"SCKnows",true,2⟩ from by decide) g hg he)
    · simp [MD.out] at hg; subst g; contradiction
    · simp [MD.inn] at hg; subst g; contradiction
    · simp [MD.fresh] at hg; subst g; contradiction
    · simp [MD.pub] at hg; subst g; contradiction
    · simp [MD.fn] at hg; subst g; have hh : "K" = "SCKnows" := congrArg FactSymbol.name he; contradiction
  · have heq : r = freshRule := hf
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwHuman_excludes_fresh_deduction : ∀ S tr ns ri T n (σ : Subst), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (pwHuman (exN n)) u) → σ ⟨"x.0",.fresh⟩ = exN n → ¬ ri.EqE thy.equations thy.sig (MD.fresh.subst σ) := by
  intro S tr ns ri T n σ hrun hstep ⟨u,hu,he⟩ hval
  have hspent := pwHuman_state_spent S tr ns hrun n u hu he
  exact pwSpent_excludes_fresh_deduction S tr ns ri T n σ hrun hstep hspent hval

theorem pwSCKnows_communication : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, ∀ (s m : Term), Fact.EqE thy.equations thy.sig (exA "SCKnows" true [s,m]) f → ∃ (j : Nat) (t : String), pwOccurs tr j (exA "Communication" false [s,exP t]) ∨ pwOccurs tr j (exA "Communication" false [exP t,s]) := by
  let claim := fun (S : List Fact) (tr : List (List Fact)) => ∀ f ∈ S, ∀ (s m : Term), Fact.EqE thy.equations thy.sig (exA "SCKnows" true [s,m]) f → ∃ (j : Nat) (t : String), pwOccurs tr j (exA "Communication" false [s,exP t]) ∨ pwOccurs tr j (exA "Communication" false [exP t,s])
  have extend : ∀ tr acts j f, pwOccurs tr j f → pwOccurs (tr ++ [acts]) j f := by
    intro tr acts j f ⟨a,ha,ho⟩
    exact ⟨a,by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 ha).1],ho⟩
  have step : ∀ S T ri tr (acts : List Fact), LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → claim S tr → claim T (tr ++ [acts]) := by
    intro S T ri tr acts hst ha ih f hf s m he
    obtain ⟨r,hr,σ,hσ,hEq,_,hnext⟩ := pwStep_ground_spec S ri T hst
    rcases hnext f hf with ho | ⟨g,hg,hfg⟩
    · obtain ⟨j,t,ht⟩ := ih f ho s m he
      exact ⟨j,t,ht.imp (extend tr acts j _) (extend tr acts j _)⟩
    · have hh := he.trans hfg
      have hsrc := pwSCKnows_source r hr g hg hh.1.symm
      subst r
      let a : Fact := exA "Communication" false [.var ⟨"sender",.pub⟩, .var ⟨"receiver",.pub⟩]
      have ha' : a ∈ rule_forward.acts := by decide
      obtain ⟨u,hu,heu⟩ := hEq.2.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) ha')
      rw [ha, Multiset.mem_coe] at hu
      simp [rule_forward] at hg
      rcases hg with rfl | rfl | rfl
      · have hbad : "SCKnows" = "SCIn" := congrArg FactSymbol.name hh.1
        contradiction
      · obtain ⟨t,ht⟩ := pwPub_val σ hσ ⟨"receiver",.pub⟩ rfl
        have hs : svrEq s (σ ⟨"sender",.pub⟩) := (Forall2.cons_iff _).1 hh.2 |>.1
        have hc : Fact.EqE thy.equations thy.sig (exA "Communication" false [s,exP t]) (a.subst σ) := ⟨rfl,.cons hs (.cons (EqE.of_eq ht.symm) .nil)⟩
        exact ⟨tr.length,t,.inl ⟨acts,by simp,u,hu,hc.trans heu⟩⟩
      · obtain ⟨t,ht⟩ := pwPub_val σ hσ ⟨"sender",.pub⟩ rfl
        have hs : svrEq s (σ ⟨"receiver",.pub⟩) := (Forall2.cons_iff _).1 hh.2 |>.1
        have hc : Fact.EqE thy.equations thy.sig (exA "Communication" false [exP t,s]) (a.subst σ) := ⟨rfl,.cons (EqE.of_eq ht.symm) (.cons hs .nil)⟩
        exact ⟨tr.length,t,.inr ⟨acts,by simp,u,hu,hc.trans heu⟩⟩
  intro S tr ns h
  change claim S tr
  induction h with
  | nil => simp [claim]
  | step acts prev hst ha hn ih => exact step _ _ _ _ acts hst ha ih
  | fresh acts x prev hst ha hf hn ih => exact step _ _ _ _ acts hst ha ih

theorem pwNoServerChannel_with_compromised : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → thy.Admissible (Trace.ofLists tr) → ∀ (s r : String) (j k : Nat), pwOccurs tr j (pwComp (exP s)) → pwOccurs tr k (exA "Server" true [exP r]) → ∀ i, ¬ (pwOccurs tr i (exA "Communication" false [exP s,exP r]) ∨ pwOccurs tr i (exA "Communication" false [exP r,exP s])) := by
  intro S tr ns hrun had s r j k hcomp hserver i hc
  obtain ⟨js,_,hs⟩ := pwCompromise_requires_creation S tr ns hrun j (exP s) hcomp
  rcases hc with h | h
  · exact pwCommunication_not_both_servers tr had s r i js k h hs hserver
  · exact pwCommunication_not_both_servers tr had r s i k js h hserver hs

theorem pwOut_source : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"Out",false,1⟩ → r = rule_client_register ∨ r = rule_eavesdrop_server ∨ r = rule_adversary_recv ∨ r = rule_bruteforce ∨ r = rule_solve_dlog ∨ r = rule_solve_dlog_key := by
  intro r hr g hg he
  rcases hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (.inl rfl))) | exact .inr (.inr (.inr (.inr (.inl rfl)))) | exact .inr (.inr (.inr (.inr (.inr rfl)))) | (exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"Out",false,1⟩ from by decide) g hg he)
    · simp [MD.out] at hg; subst g; contradiction
    · simp [MD.inn] at hg; subst g; contradiction
    · simp [MD.fresh] at hg; subst g; contradiction
    · simp [MD.pub] at hg; subst g; contradiction
    · simp [MD.fn] at hg; subst g; have hh : "K" = "Out" := congrArg FactSymbol.name he; contradiction
  · have heq : r = freshRule := hf
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwOut_state_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, f.symbol = ⟨"Out",false,1⟩ → ∃ (r : Rule) (σ : Subst) (g : Fact), (r = rule_client_register ∨ r = rule_eavesdrop_server ∨ r = rule_adversary_recv ∨ r = rule_bruteforce ∨ r = rule_solve_dlog ∨ r = rule_solve_dlog_key) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ ∃ j, ∀ a ∈ r.acts, pwOccurs tr j (a.subst σ) := by
  let prop := fun (S : List Fact) (tr : List (List Fact)) => ∀ f ∈ S, f.symbol = ⟨"Out",false,1⟩ → ∃ (r : Rule) (σ : Subst) (g : Fact), (r = rule_client_register ∨ r = rule_eavesdrop_server ∨ r = rule_adversary_recv ∨ r = rule_bruteforce ∨ r = rule_solve_dlog ∨ r = rule_solve_dlog_key) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ ∃ j, ∀ a ∈ r.acts, pwOccurs tr j (a.subst σ)
  have next : ∀ S ri T tr (acts : List Fact), LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → prop S tr → prop T (tr ++ [acts]) := by
    intro S ri T tr acts hst ha ih f hf hs
    obtain ⟨r,hr,σ,hσ,hEq,_,hsucc⟩ := pwStep_ground_spec S ri T hst
    rcases hsucc f hf with ho | ⟨g,hg,hge⟩
    · obtain ⟨r₀,σ₀,g₀,hr₀,hs₀,hg₀,he,j,hh⟩ := ih f ho hs
      refine ⟨r₀,σ₀,g₀,hr₀,hs₀,hg₀,he,j,?_⟩
      intro a ha'
      obtain ⟨as,hget,heq⟩ := hh a ha'
      refine ⟨as,?_,heq⟩
      rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1]
    · refine ⟨r,σ,g,pwOut_source r hr g hg (hge.1.symm.trans hs),hσ,hg,hge,tr.length,?_⟩
      intro a ha'
      obtain ⟨b,hb,he⟩ := hEq.2.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) ha')
      exact ⟨acts,by simp,b,Multiset.mem_coe.1 (ha ▸ hb),he⟩
  intro S tr ns h
  change prop S tr
  induction h with
  | nil => simp [prop]
  | step acts prev hst ha hn ih => exact next _ _ _ _ acts hst ha ih
  | fresh acts x prev hst ha hf hn ih => exact next _ _ _ _ acts hst ha ih

theorem pwOut_noPQ_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i pwPQ) → ∀ f ∈ S, f.symbol = ⟨"Out",false,1⟩ → ∃ (r : Rule) (σ : Subst) (g : Fact), (r = rule_client_register ∨ r = rule_eavesdrop_server ∨ r = rule_adversary_recv ∨ r = rule_bruteforce) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ ∃ j, ∀ a ∈ r.acts, pwOccurs tr j (a.subst σ) := by
  intro S tr ns hrun hn f hf hs
  obtain ⟨r,σ,g,hr,hσ,hg,he,j,hj⟩ := pwOut_state_origin S tr ns hrun f hf hs
  refine ⟨r,σ,g,?_,hσ,hg,he,j,hj⟩
  rcases hr with h | h | h | h | rfl | rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact (hn j (hj pwPQ (by decide))).elim
  · exact (hn j (hj pwPQ (by decide))).elim

theorem pwOut_noAdversary_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i (exA "AdversaryAction" false [])) → ∀ f ∈ S, f.symbol = ⟨"Out",false,1⟩ → ∃ (σ : Subst) (g : Fact), σ.valuation thy.sig ∧ g ∈ rule_client_register.concs ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ ∃ j, ∀ a ∈ rule_client_register.acts, pwOccurs tr j (a.subst σ) := by
  intro S tr ns hrun hn f hf hs
  obtain ⟨r,σ,g,hr,hσ,hg,he,j,hj⟩ := pwOut_state_origin S tr ns hrun f hf hs
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨σ,g,hσ,hg,he,j,hj⟩
  all_goals exact (hn j (hj (exA "AdversaryAction" false []) (by decide))).elim

theorem pwKnowledge_sources : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"K",true,1⟩ → r = MD.out ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, r = MD.fn f := by
  intro r hr g hg he
  rcases hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,hfn,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"K",true,1⟩ from by decide) g hg he
    · exact .inl rfl
    · simp [MD.inn] at hg; subst g; contradiction
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr ⟨fn,hfn,rfl⟩))
  · have heq : r = freshRule := hf
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwKnowledge_step_origin : ∀ S ri T, LStep thy.equations thy.sig thy.protocol S ri T → ∀ t f, f ∈ T → Fact.EqE thy.equations thy.sig (kFact t) f → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (kFact t) u) ∨ ∃ (r : Rule) (σ : Subst) (g : Fact), (r = MD.out ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ fn ∈ thy.sig.symbols, r = MD.fn fn) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig (kFact t) (g.subst σ) ∧ ∀ p ∈ r.prems, ∃ u ∈ S, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
  intro S ri T hst t f hf he
  obtain ⟨r,hr,σ,hσ,hEq,hpre,hsucc⟩ := pwStep_ground_spec S ri T hst
  rcases hsucc f hf with hold | ⟨g,hg,hfg⟩
  · exact .inl ⟨f,hold,he⟩
  · have hh := he.trans hfg
    exact .inr ⟨r,σ,g,pwKnowledge_sources r hr g hg hh.1.symm,hσ,hg,hh,hpre⟩

theorem pwFresh_not_public_deduction : ∀ (σ : Subst) (n : String) g, σ.valuation thy.sig → g ∈ MD.pub.concs → ¬ Fact.EqE thy.equations thy.sig (kFact (exN n)) (g.subst σ) := by
  intro σ n g hσ hg he
  simp [MD.pub] at hg
  subst g
  have hh : svrEq (exN n) (σ ⟨"x.0",.pub⟩) := (Forall2.cons_iff _).1 he.2 |>.1
  obtain ⟨p,hp⟩ := pwPub_val σ hσ ⟨"x.0",.pub⟩ rfl
  rw [hp] at hh
  have he' := pwConst_inj (.fresh n) (.pub p) hh
  contradiction

theorem pwKnowledge_step_after_spent : ∀ S tr ns ri T n, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → pwNameSpent S ns n → ∀ f ∈ T, Fact.EqE thy.equations thy.sig (kFact (exN n)) f → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (kFact (exN n)) u) ∨ ∃ (r : Rule) (σ : Subst) (g : Fact), (r = MD.out ∨ ∃ fn ∈ thy.sig.symbols, r = MD.fn fn) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig (kFact (exN n)) (g.subst σ) ∧ ∀ p ∈ r.prems, ∃ u ∈ S, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
  intro S tr ns ri T n hrun hst hspent f hf he
  obtain ⟨r,hr,σ,hσ,hEq,hpre,hsucc⟩ := pwStep_ground_spec S ri T hst
  rcases hsucc f hf with hold | ⟨g,hg,hfg⟩
  · exact .inl ⟨f,hold,he⟩
  · right
    have hh := he.trans hfg
    have src := pwKnowledge_sources r hr g hg hh.1.symm
    refine ⟨r,σ,g,?_,hσ,hg,hh,hpre⟩
    rcases src with rfl | rfl | rfl | hfn
    · exact .inl rfl
    · simp [MD.fresh] at hg
      subst g
      have harg : svrEq (exN n) (σ ⟨"x.0",.fresh⟩) := (Forall2.cons_iff _).1 hh.2 |>.1
      obtain ⟨m,hm⟩ := pwFresh_val σ hσ ⟨"x.0",.fresh⟩ rfl
      rw [hm] at harg
      have hnm := pwConst_inj (.fresh n) (.fresh m) harg
      have hv : σ ⟨"x.0",.fresh⟩ = exN n := hm.trans (congrArg Term.const hnm.symm)
      exact (pwSpent_excludes_fresh_deduction S tr ns ri T n σ hrun hst hspent hv hEq).elim
    · exact (pwFresh_not_public_deduction σ n g hσ hg hh).elim
    · exact .inr hfn

theorem pwRawFresh_not_hash_key : ∀ (f : FunctionSymbol) (l : List Term) n, pwUnconstrained f.name → ¬ svrEq (exN n) (.app f l) := by
  intro f l n hf he
  let C : Const → ExCarrier := fun _ _ => 1
  let M : Model := ⟨ExCarrier,C,exMFn'⟩
  let ρ : Var → M.V := fun _ _ => 0
  have h := congrFun (Model.eval_sound (M := M) (pwModel_reconst C) ρ he) 0
  have hez : ∀ xs : List ExCarrier, exMFn' f xs 0 = 0 := by
    intro xs
    rcases (show f.name = "h" ∨ f.name = "KDF" ∨ f.name = "pk" from by simpa [pwUnconstrained] using hf) with hn | hn | hn <;> rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩ <;> simp [exMFn', hn]
  change (1 : Rat) = (exMFn' f (M.evalList ρ l)) 0 at h
  rw [hez] at h
  exact (by decide : (1 : Rat) ≠ 0) h

theorem pwKnowledge_from_output_noPQ : ∀ S tr ns ri T (σ : Subst) n, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i pwPQ) → LStep thy.equations thy.sig thy.protocol S ri T → ri.EqE thy.equations thy.sig (MD.out.subst σ) → svrEq (exN n) (σ ⟨"x.0",.msg⟩) → ∃ (r : Rule) (τ : Subst) (g : Fact), (r = rule_client_register ∨ r = rule_eavesdrop_server ∨ r = rule_adversary_recv ∨ r = rule_bruteforce) ∧ τ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig (exA "Out" false [exN n]) (g.subst τ) ∧ ∃ j, ∀ a ∈ r.acts, pwOccurs tr j (a.subst τ) := by
  intro S tr ns ri T σ n hrun hno hst he hx
  let p : Fact := exA "Out" false [.var ⟨"x.0",.msg⟩]
  have hp : p ∈ MD.out.prems := by decide
  obtain ⟨u,hu,heq⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
  have heu : Fact.EqE thy.equations thy.sig (exA "Out" false [exN n]) (p.subst σ) := ⟨rfl,.cons hx .nil⟩
  have hu' := hst.mem_prem hu
  obtain ⟨r,τ,g,hr,hτ,hg,hh,j,hj⟩ := pwOut_noPQ_origin S tr ns hrun hno u hu' heq.1.symm
  exact ⟨r,τ,g,hr,hτ,hg,heu.trans (heq.trans hh),j,hj⟩

def pwCipherFn (f : FunctionSymbol) (xs : List ExCarrier) : ExCarrier :=
  if f.name = "senc" then
    match xs with
    | [a,_] => exPair a (fun _ => 0)
    | _ => fun _ => 0
  else exMFn' f xs

def pwCipherModel : Model := ⟨ExCarrier, fun _ _ => 1, pwCipherFn⟩

theorem pwCipherModel_sat : pwCipherModel.Satisfies thy.equations := by
  intro e he ρ
  let M : Model := ⟨ExCarrier, (fun _ _ => 1), exMFn'⟩
  have ho := (pwModel_reconst M.const) e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
  all_goals first | exact ho | (funext i; change exFst (exPair (ρ ⟨"x.1",.msg⟩) (fun _ => 0)) i = ρ ⟨"x.1",.msg⟩ i; simp [exFst,exPair])

theorem pwCipher_not_raw_fresh : ∀ a b n, ¬ svrEq (exN n) (exBin "senc" a b) := by
  intro a b n he
  let ρ : Var → pwCipherModel.V := fun _ _ => 0
  have h := congrFun (Model.eval_sound pwCipherModel_sat ρ he) 1
  change (1 : Rat) = 0 at h
  exact (by decide : (1 : Rat) ≠ 0) h

theorem pwRegistration_out_not_raw_fresh : ∀ (σ : Subst) n g, g ∈ rule_client_register.concs → ¬ Fact.EqE thy.equations thy.sig (exA "Out" false [exN n]) (g.subst σ) := by
  intro σ n g hg he
  have hh : g.symbol = (⟨"Out",false,1⟩ : FactSymbol) := he.1.symm
  simp [rule_client_register] at hg
  repeat' rcases hg with hg | hg
  all_goals first | (apply pwCipher_not_raw_fresh _ _ n; exact (Forall2.cons_iff _).1 he.2 |>.1) | exact (show _ ≠ _ from by decide) hh

theorem pwRawOutput_noPQ_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i pwPQ) → ∀ n f, f ∈ S → Fact.EqE thy.equations thy.sig (exA "Out" false [exN n]) f → ∃ (r : Rule) (σ : Subst) (g : Fact), (r = rule_eavesdrop_server ∨ r = rule_adversary_recv ∨ r = rule_bruteforce) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig (exA "Out" false [exN n]) (g.subst σ) ∧ ∃ j, ∀ a ∈ r.acts, pwOccurs tr j (a.subst σ) := by
  intro S tr ns hrun hn n f hf he
  obtain ⟨r,σ,g,hr,hσ,hg,hh,j,hj⟩ := pwOut_noPQ_origin S tr ns hrun hn f hf he.1.symm
  have hraw := he.trans hh
  refine ⟨r,σ,g,?_,hσ,hg,hraw,j,hj⟩
  rcases hr with rfl | h
  · exact (pwRegistration_out_not_raw_fresh σ n g hg hraw).elim
  · exact h

theorem pwRawOutput_requires_adversary : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n f, f ∈ S → Fact.EqE thy.equations thy.sig (exA "Out" false [exN n]) f → ∃ i, pwOccurs tr i (exA "AdversaryAction" false []) := by
  intro S tr ns hrun n f hf he
  obtain ⟨r,σ,g,hr,hσ,hg,hh,j,hj⟩ := pwOut_state_origin S tr ns hrun f hf he.1.symm
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (pwRegistration_out_not_raw_fresh σ n g hg (he.trans hh)).elim
  all_goals exact ⟨j,hj (exA "AdversaryAction" false []) (by decide)⟩

theorem pwRawOutput_guess_event : ∀ (tr : List (List Fact)) (σ : Subst) n g j, g ∈ rule_bruteforce.concs → Fact.EqE thy.equations thy.sig (exA "Out" false [exN n]) (g.subst σ) → (∀ a ∈ rule_bruteforce.acts, pwOccurs tr j (a.subst σ)) → ∃ t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) := by
  intro tr σ n g j hg he ha
  simp [rule_bruteforce] at hg
  subst g
  have hraw : svrEq (exN n) (σ ⟨"v",.fresh⟩) := (Forall2.cons_iff _).1 he.2 |>.1
  let p := exA "BruteforceAttack" false [.var ⟨"v",.fresh⟩,.var ⟨"t",.msg⟩]
  have hp : p ∈ rule_bruteforce.acts := by decide
  have hh : Fact.EqE thy.equations thy.sig (exA "BruteforceAttack" false [exN n,σ ⟨"t",.msg⟩]) (p.subst σ) := ⟨rfl,.cons hraw (.cons (.refl _) .nil)⟩
  exact ⟨_,pwOccurs_transport _ _ _ _ hh (ha p hp)⟩

theorem pwRawOutput_channel_or_guess : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i pwPQ) → ∀ n f, f ∈ S → Fact.EqE thy.equations thy.sig (exA "Out" false [exN n]) f → (∃ i, pwOccurs tr i (exA "SourcesAdversaryRecv" false [exN n])) ∨ ∃ i t, pwOccurs tr i (exA "BruteforceAttack" false [exN n,t]) := by
  intro S tr ns hrun hn n f hf he
  obtain ⟨r,σ,g,hr,hσ,hg,hh,j,hj⟩ := pwRawOutput_noPQ_origin S tr ns hrun hn n f hf he
  rcases hr with rfl | rfl | rfl
  · left
    simp [rule_eavesdrop_server] at hg
    subst g
    have hx : svrEq (exN n) (σ ⟨"msg",.msg⟩) := (Forall2.cons_iff _).1 hh.2 |>.1
    let p := exA "SourcesAdversaryRecv" false [.var ⟨"msg",.msg⟩]
    have hp : p ∈ rule_eavesdrop_server.acts := by decide
    have hfe : Fact.EqE thy.equations thy.sig (exA "SourcesAdversaryRecv" false [exN n]) (p.subst σ) := ⟨rfl,.cons hx .nil⟩
    exact ⟨j,pwOccurs_transport _ _ _ _ hfe (hj p hp)⟩
  · left
    simp [rule_adversary_recv] at hg
    subst g
    have hx : svrEq (exN n) (σ ⟨"msg",.msg⟩) := (Forall2.cons_iff _).1 hh.2 |>.1
    let p := exA "SourcesAdversaryRecv" false [.var ⟨"msg",.msg⟩]
    have hp : p ∈ rule_adversary_recv.acts := by decide
    have hfe : Fact.EqE thy.equations thy.sig (exA "SourcesAdversaryRecv" false [exN n]) (p.subst σ) := ⟨rfl,.cons hx .nil⟩
    exact ⟨j,pwOccurs_transport _ _ _ _ hfe (hj p hp)⟩
  · obtain ⟨t,ht⟩ := pwRawOutput_guess_event tr σ n g j hg hh hj
    exact .inr ⟨j,t,ht⟩

theorem pwStep_ground_actions : ∀ S ri T tr (acts : List Fact) (r : Rule) (σ : Subst), ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = (acts : Multiset Fact) → LStep thy.equations thy.sig thy.protocol S ri T → ∀ f ∈ r.acts, pwOccurs (tr ++ [acts]) tr.length (f.subst σ) := by
  intro S ri T tr acts r σ he ha hst f hf
  obtain ⟨u,hu,hfu⟩ := he.2.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hf)
  exact ⟨acts, by simp, u, Multiset.mem_coe.1 (ha ▸ hu), hfu⟩

theorem pwFreshPrem_count_le : ∀ S tr ns ri T (r : Rule) (σ : Subst) n, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → ri.EqE thy.equations thy.sig (r.subst σ) → (r.subst σ).prems.count (frFact (exN n)) ≤ (lfacts ri.prems).count (frFact (exN n)) := by
  intro S tr ns ri T r σ n hrun hst he
  let F := frFact (exN n)
  have H : Multiset.Rel (fun a b : Fact => b = F → a = F) ri.prems (r.subst σ).prems := he.2.1.mono (by
    intro a ha b hb hab heq
    subst b
    have ha' : a ∈ S := hst.mem_prem ha
    have hn : a.symbol.name = "Fr" := congrArg FactSymbol.name hab.1
    obtain ⟨m,rfl⟩ := pwRun_fragment_fresh S tr ns hrun a ha' hn
    have ee : svrEq (exN m) (exN n) := (Forall2.cons_iff _).1 hab.2 |>.1
    have hh := pwConst_inj (.fresh m) (.fresh n) ee
    cases hh
    rfl)
  have Hle : ∀ (u v : Multiset Fact), Multiset.Rel (fun a b : Fact => b = F → a = F) u v → v.count F ≤ u.count F := by
    intro u v h
    induction h with
    | zero => simp
    | @cons a b as bs hab hrel ih =>
      rw [Multiset.count_cons, Multiset.count_cons]
      by_cases hb : F = b
      · have ha : F = a := (hab hb.symm).symm
        simp only [if_pos ha, if_pos hb]
        exact Nat.add_le_add_right ih 1
      · simp only [hb,if_false,Nat.add_zero]
        exact ih.trans (Nat.le_add_right ..)
  change (r.subst σ).prems.count F ≤ (lfacts ri.prems).count F
  rw [lfacts, Multiset.count_filter, if_pos (by rfl : (!F.symbol.persistent) = true)]
  exact Hle _ _ H

theorem pwFreshPrem_count_at_most_one : ∀ S tr ns ri T (r : Rule) (σ : Subst) n, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → ri.EqE thy.equations thy.sig (r.subst σ) → (r.subst σ).prems.count (frFact (exN n)) ≤ 1 := by
  intro S tr ns ri T r σ n hrun hst he
  have hle := pwFreshPrem_count_le S tr ns ri T r σ n hrun hst he
  obtain ⟨_,_,_,_,_,_,hs,_⟩ := hst
  have hc := Multiset.le_iff_count.1 hs (frFact (exN n))
  have hb := pwRun_fresh_count S tr ns hrun n
  exact hle.trans (hc.trans (hb.trans (by split <;> decide)))

theorem pwInit_distinct_fresh : ∀ S tr ns ri T (σ : Subst), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → ri.EqE thy.equations thy.sig (rule_client_initialise.subst σ) → σ.valuation thy.sig → σ ⟨"pw",.fresh⟩ ≠ σ ⟨"secret",.fresh⟩ := by
  intro S tr ns ri T σ hrun hst he hσ h
  obtain ⟨n,hn⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  have hs : σ ⟨"secret",.fresh⟩ = exN n := h.symm.trans hn
  have hc := pwFreshPrem_count_at_most_one S tr ns ri T rule_client_initialise σ n hrun hst he
  change Multiset.count (frFact (exN n)) ([frFact (σ ⟨"pw",.fresh⟩),frFact (σ ⟨"secret",.fresh⟩)] : Multiset Fact) ≤ 1 at hc
  rw [hn,hs] at hc
  simp at hc

theorem pwClient0_distinct_names : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n cid f, f ∈ S → ¬ Fact.EqE thy.equations thy.sig (pwClient0 cid (exN n) (exN n)) f := by
  intro S tr ns h
  induction h with
  | nil => simp
  | @step S tr ns ri T acts prev hst ha hn ih =>
    intro n cid f hf he
    obtain ⟨r,hr,σ,hσ,hEq,_,hnext⟩ := pwStep_ground_spec S ri T hst
    rcases hnext f hf with ho | ⟨g,hg,hfg⟩
    · exact ih n cid f ho he
    · have hge := he.trans hfg
      have src := pwClient0_source r hr g hg hge.1.symm
      subst r
      simp [rule_client_initialise] at hg
      rcases hg with rfl | rfl
      · have hh : List.Forall₂ svrEq [cid,exN n,exN n] [σ ⟨"cid",.pub⟩,σ ⟨"pw",.fresh⟩,σ ⟨"secret",.fresh⟩] := hge.2
        simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at hh
        obtain ⟨p,hp⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
        obtain ⟨s,hs⟩ := pwFresh_val σ hσ ⟨"secret",.fresh⟩ rfl
        have hp' := hh.2.1
        have hs' := hh.2.2
        rw [hp] at hp'
        rw [hs] at hs'
        have eqp := pwConst_inj (.fresh n) (.fresh p) hp'
        have eqs := pwConst_inj (.fresh n) (.fresh s) hs'
        exact (pwInit_distinct_fresh S tr ns ri T σ prev hst hEq hσ) (hp.trans ((congrArg Term.const (eqp.symm.trans eqs)).trans hs.symm))
      · have hh : "Client_0" = "HumanGenerated" := congrArg FactSymbol.name hge.1
        contradiction
  | @fresh S tr ns ri T acts x prev hst ha hx hn ih =>
    intro n cid f hf he
    rcases hst.mem_succ hf with ho | hc
    · exact ih n cid f ho he
    · rcases pwStep_protocol_or_fresh S ri T hst with hp | ⟨m,hr⟩
      · exact (hst.not_newFresh hp x hx).elim
      · rw [hr] at hc
        have hh : f = frFact (exN m) := Multiset.mem_singleton.1 hc
        subst f
        have hb : "Client_0" = "Fr" := congrArg FactSymbol.name he.1
        contradiction

theorem pwRegistration_distinct_secret : ∀ S tr ns ri T (σ : Subst), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → ri.EqE thy.equations thy.sig (rule_client_register.subst σ) → σ.valuation thy.sig → σ ⟨"pw",.fresh⟩ ≠ σ ⟨"secret",.fresh⟩ := by
  intro S tr ns ri T σ hrun hst he hσ h
  obtain ⟨n,hn⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  have hs : σ ⟨"secret",.fresh⟩ = exN n := h.symm.trans hn
  let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
  have hp : p ∈ rule_client_register.prems := by decide
  obtain ⟨u,hu,heq⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
  apply pwClient0_distinct_names S tr ns hrun n (σ ⟨"cid",.pub⟩) u (hst.mem_prem hu)
  apply Fact.EqE.trans _ heq
  have hh : pwClient0 (σ ⟨"cid",.pub⟩) (exN n) (exN n) = p.subst σ := by
    change pwClient0 (σ ⟨"cid",.pub⟩) (exN n) (exN n) = pwClient0 (σ ⟨"cid",.pub⟩) (σ ⟨"pw",.fresh⟩) (σ ⟨"secret",.fresh⟩)
    rw [hn,hs]
  exact Fact.EqE.of_eq hh

theorem pwNoAdversary_blocks_raw_output_deduction : ∀ S tr ns ri T (σ : Subst) n, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i (exA "AdversaryAction" false [])) → LStep thy.equations thy.sig thy.protocol S ri T → ri.EqE thy.equations thy.sig (MD.out.subst σ) → ¬ svrEq (exN n) (σ ⟨"x.0",.msg⟩) := by
  intro S tr ns ri T σ n hrun hno hst he hx
  let p : Fact := exA "Out" false [.var ⟨"x.0",.msg⟩]
  have hp : p ∈ MD.out.prems := by decide
  obtain ⟨u,hu,heq⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
  have heu : Fact.EqE thy.equations thy.sig (exA "Out" false [exN n]) (p.subst σ) := ⟨rfl,.cons hx .nil⟩
  obtain ⟨i,hi⟩ := pwRawOutput_requires_adversary S tr ns hrun n u (hst.mem_prem hu) (heu.trans heq)
  exact hno i hi

theorem pwKnowledge_block_without_privileged_steps : ∀ S tr ns ri T n f, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i (exA "AdversaryAction" false [])) → LStep thy.equations thy.sig thy.protocol S ri T → pwNameSpent S ns n → f ∈ T → Fact.EqE thy.equations thy.sig (kFact (exN n)) f → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (kFact (exN n)) u) ∨ ∃ (fn : FunctionSymbol) (σ : Subst), fn ∈ thy.sig.symbols ∧ σ.valuation thy.sig ∧ svrEq (exN n) (.app fn ((MD.args fn.arity).map (Term.subst σ))) ∧ ∀ p ∈ (MD.fn fn).prems, ∃ u ∈ S, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
  intro S tr ns ri T n f hrun hno hst hspent hf he
  obtain ⟨r,hr,σ,hσ,hEq,hpre,hsucc⟩ := pwStep_ground_spec S ri T hst
  rcases hsucc f hf with hold | ⟨g,hg,hge⟩
  · exact .inl ⟨f,hold,he⟩
  · have hh := he.trans hge
    have src := pwKnowledge_sources r hr g hg hh.1.symm
    rcases src with rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
    · simp [MD.out] at hg
      subst g
      have harg : svrEq (exN n) (σ ⟨"x.0",.msg⟩) := (Forall2.cons_iff _).1 hh.2 |>.1
      exact (pwNoAdversary_blocks_raw_output_deduction S tr ns ri T σ n hrun hno hst hEq harg).elim
    · simp [MD.fresh] at hg
      subst g
      have harg : svrEq (exN n) (σ ⟨"x.0",.fresh⟩) := (Forall2.cons_iff _).1 hh.2 |>.1
      obtain ⟨m,hm⟩ := pwFresh_val σ hσ ⟨"x.0",.fresh⟩ rfl
      rw [hm] at harg
      have hnm := pwConst_inj (.fresh n) (.fresh m) harg
      have hv : σ ⟨"x.0",.fresh⟩ = exN n := hm.trans (congrArg Term.const hnm.symm)
      exact (pwSpent_excludes_fresh_deduction S tr ns ri T n σ hrun hst hspent hv hEq).elim
    · exact (pwFresh_not_public_deduction σ n g hσ hg hh).elim
    · simp [MD.fn] at hg
      subst g
      have harg := (Forall2.cons_iff _).1 hh.2 |>.1
      rw [Term.subst_app'] at harg
      exact .inr ⟨fn,σ,hfn,hσ,harg,hpre⟩

theorem pwKnowledge_constructor_after_spent_no_privileged : ∀ S tr ns ri T n f, Run thy.equations thy.sig thy.protocol S tr ns → (∀ i, ¬ pwOccurs tr i (exA "AdversaryAction" false [])) → LStep thy.equations thy.sig thy.protocol S ri T → pwNameSpent S ns n → f ∈ T → Fact.EqE thy.equations thy.sig (kFact (exN n)) f → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (kFact (exN n)) u) ∨ ∃ (fn : FunctionSymbol) (σ : Subst), fn ∈ thy.sig.symbols ∧ ¬ pwUnconstrained fn.name ∧ σ.valuation thy.sig ∧ svrEq (exN n) (.app fn ((MD.args fn.arity).map (Term.subst σ))) ∧ ∀ p ∈ (MD.fn fn).prems, ∃ u ∈ S, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
  intro S tr ns ri T n f hrun hno hst hspent hf he
  rcases pwKnowledge_block_without_privileged_steps S tr ns ri T n f hrun hno hst hspent hf he with h | ⟨fn,σ,hfn,hσ,heq,hp⟩
  · exact .inl h
  · refine .inr ⟨fn,σ,hfn,?_,hσ,heq,hp⟩
    intro hc
    exact pwRawFresh_not_hash_key fn _ n hc heq

def pwTransmissionBarrier : Prop :=
  ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term),
    Run thy.equations thy.sig thy.protocol S tr ns →
    thy.Admissible (Trace.ofLists tr) →
    ∀ (n sid : String) (i j : Nat) (a b c : String),
    pwOccurs tr i (pwFact (exN n) (exN n)) →
    pwOccurs tr i (pwInvolved (exN n) (exP a) (exP b) (exP c)) →
    sid ∈ [a,b,c] →
    (∀ k, ¬ pwOccurs tr k (pwComp (exP sid))) →
    (∀ k < j, ¬ pwOccurs tr k pwPQ) →
    ¬ pwOccurs tr j (kFact (exN n))

theorem pwTransmissionBarrier_suffices : pwTransmissionBarrier → thy.AllTraces lemma_pw_pre_quantum_secrecy := by
  intro hb
  apply pwRegistered_suffices
  classical
  intro S tr ns hrun had n i j a b c hsec hin hk hno
  by_contra hc
  obtain ⟨sid,hs,hn⟩ := pwMissing_compromise tr a b c hc
  exact hb S tr ns hrun had n sid i j a b c hsec hin hs hn (fun k hk' => hno k (Nat.le_of_lt hk')) hk

def pwAlignedInit : ExConf := pqPrefix.foldl exNext exStart
def pwOtherPrefix : List ExCmd := pqPrefix.take 4 ++ [.fire ⟨MD.fresh,_,_,_,rfl,rfl,rfl⟩ [exNV "x.0" "pw"]]
def pwOtherState : ExConf := pwOtherPrefix.foldl exNext exStart

theorem pwAligned_checks : exExecChecks exStart pqPrefix := by
  unfold pqPrefix
  simp only [exCmds, List.take_succ_cons, List.take_zero, exExecChecks]
  repeat' apply And.intro
  all_goals first
  | exact True.intro
  | (change _ ∈ thy.protocol; exact Theory.mem_allRules_of_mem (by simp [thy]))
  | (change ∀ p : Var × Term, _; simp [exClient,exServers,exPV,exNV,exP,exN,Term.wellSorted]; done)
  | (change _ ∉ _; decide)
  | decide

theorem pwOtherRun : exConfRun pwOtherState := by
  apply exRun_checks pwOtherPrefix exStart Run.nil
  unfold pwOtherPrefix pqPrefix
  simp only [exCmds, List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append, exExecChecks]
  repeat' apply And.intro
  all_goals first
  | exact True.intro
  | (change _ ∈ thy.protocol; first | exact Theory.md_mem_allRules (MD.fresh_mem _) | exact Theory.mem_allRules_of_mem (by simp [thy]))
  | (change ∀ p : Var × Term, _; simp [exPV,exNV,exP,exN,Term.wellSorted]; done)
  | (change _ ∉ _; decide)
  | decide

theorem pwEmpty_scan : ∀ tr (f : Fact), exHits tr f.symbol = [] → ∀ i, ¬ pwOccurs tr i f := by
  intro tr f hn i ⟨acts,hget,g,hg,he⟩
  have hh := (exHits_at tr g i).2 ⟨acts,hget,hg⟩
  rw [← he.1,hn] at hh
  simp at hh

theorem pwAligned_admissible : thy.Admissible (Trace.ofLists pwAlignedInit.tr) := by
  have heq : pwAlignedInit.tr = exTrace.take 13 := by decide
  have extend : ∀ f i θ, (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists pwAlignedInit.tr) θ → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists exTrace) θ := by
    intro f i θ ha
    have hh := pwSat_act_prefix pwAlignedInit.tr (exTrace.drop 13) f i θ ha
    rwa [heq,List.take_append_drop] at hh
  intro φ hφ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hφ
  rcases hφ with rfl|rfl|rfl|rfl|rfl
  · unfold Formula.holds restriction_NEQ
    intro θ a b i h
    exact exNeq_ok θ a b i (extend _ _ _ h)
  · unfold Formula.holds restriction_DISTINCT
    intro θ a b c i h
    exact exDistinct_ok θ a b c i (extend _ _ _ h)
  · unfold Formula.holds restriction_REVEAL_VERIFY
    intro θ a b c d i h
    obtain ⟨g,j,hm,_,he⟩ := exAct_scan _ _ _ _ h
    have hz : exHits pwAlignedInit.tr ⟨"REVEAL_VERIFY",false,4⟩ = [] := by decide
    change (g,j) ∈ exHits pwAlignedInit.tr ⟨"REVEAL_VERIFY",false,4⟩ at hm
    rw [hz] at hm
    simp at hm
  · unfold Formula.holds restriction_communication_between_clients_and_servers
    intro θ a b i j k hn
    obtain ⟨g,n,hm,_,he⟩ := exAct_scan _ _ _ _ hn.1.1
    have hz : exHits pwAlignedInit.tr ⟨"Communication",false,2⟩ = [] := by decide
    change (g,n) ∈ exHits pwAlignedInit.tr ⟨"Communication",false,2⟩ at hm
    rw [hz] at hm
    simp at hm
  · apply svrOffline_noServer
    intro a ha h
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 ha
    have hm := (exHits_at _ _ _).2 ⟨a,hj,h⟩
    change (_,j) ∈ exHits pwAlignedInit.tr ⟨"ServerAction",false,0⟩ at hm
    have hz : exHits pwAlignedInit.tr ⟨"ServerAction",false,0⟩ = [] := by decide
    rw [hz] at hm
    simp at hm

theorem pwStateBarrier_not_valid : ¬ pwStateBarrier := by
  intro hb
  have heq : pwOtherState.tr = pwAlignedInit.tr.take 5 := by decide
  have had : thy.Admissible (Trace.ofLists pwOtherState.tr) := by
    rw [heq]
    exact pwAdmissible_take _ _ pwAligned_admissible
  have hp := pwEmpty_scan pwOtherState.tr pwPQ (by decide)
  have hc := pwEmpty_scan pwOtherState.tr (pwComp (exP "s1")) (by decide)
  have hreg : ∃ (T : List Fact) (suffix : List (List Fact)) (ms : List Term) (i : Nat) (a b c : String), Run thy.equations thy.sig thy.protocol T (pwOtherState.tr ++ suffix) ms ∧ thy.Admissible (Trace.ofLists (pwOtherState.tr ++ suffix)) ∧ (∀ j, ¬ pwOccurs (pwOtherState.tr ++ suffix) j (pwComp (exP "s1"))) ∧ pwOccurs (pwOtherState.tr ++ suffix) i (pwFact (exN "pw") (exN "pw")) ∧ pwOccurs (pwOtherState.tr ++ suffix) i (pwInvolved (exN "pw") (exP a) (exP b) (exP c)) ∧ "s1" ∈ [a,b,c] := by
    refine ⟨pwAlignedInit.st,pwAlignedInit.tr.drop 5,pwAlignedInit.ns,12,"s1","s2","s3",?_⟩
    rw [heq,List.take_append_drop]
    refine ⟨exRun_checks pqPrefix exStart Run.nil pwAligned_checks,pwAligned_admissible,pwEmpty_scan _ _ (by decide),?_,?_,by decide⟩
    · let f := pwFact (exN "pw") (exN "pw")
      exact ⟨pwAlignedInit.tr[12],rfl,f,by decide,Fact.EqE.refl _ _ _⟩
    · let f := pwInvolved (exN "pw") (exP "s1") (exP "s2") (exP "s3")
      exact ⟨pwAlignedInit.tr[12],rfl,f,by decide,Fact.EqE.refl _ _ _⟩
  exact hb _ _ _ pwOtherRun had "pw" "s1" hp hc hreg (kFact (exN "pw")) (by decide) (Fact.EqE.refl _ _ _)

inductive pwExtends (S : List Fact) (tr : List (List Fact)) (ns : List Term) : List Fact → List (List Fact) → List Term → Prop where
  | same : pwExtends S tr ns S tr ns
  | step {U u us ri V} (acts : List Fact) :
      pwExtends S tr ns U u us → LStep thy.equations thy.sig thy.protocol U ri V →
      ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) →
      pwExtends S tr ns V (u ++ [acts]) us
  | fresh {U u us ri V} (acts : List Fact) (x : Term) :
      pwExtends S tr ns U u us → LStep thy.equations thy.sig thy.protocol U ri V →
      ri.acts = (acts : Multiset Fact) → NewFresh (U : Multiset Fact) (V : Multiset Fact) x → x ∉ us →
      pwExtends S tr ns V (u ++ [acts]) (x :: us)

def pwAlignedBarrier : Prop :=
  ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term),
    Run thy.equations thy.sig thy.protocol S tr ns →
    ∀ (T : List Fact) (full : List (List Fact)) (ms : List Term),
      pwExtends S tr ns T full ms → thy.Admissible (Trace.ofLists full) →
      ∀ (n sid : String) (i : Nat) (a b c : String),
        pwOccurs full i (pwFact (exN n) (exN n)) →
        pwOccurs full i (pwInvolved (exN n) (exP a) (exP b) (exP c)) →
        sid ∈ [a,b,c] → (∀ k, ¬ pwOccurs full k (pwComp (exP sid))) →
        (∀ k, ¬ pwOccurs tr k pwPQ) →
        ∀ f ∈ S, ¬ Fact.EqE thy.equations thy.sig (kFact (exN n)) f

theorem pwExtends_replay : ∀ S tr ns T full ms, pwExtends S tr ns T full ms → Run thy.equations thy.sig thy.protocol S tr ns → Run thy.equations thy.sig thy.protocol T full ms := by
  intro S tr ns T full ms hx hrun
  induction hx with
  | same => exact hrun
  | step acts prev hst ha hn ih => exact Run.step acts ih hst ha hn
  | fresh acts x prev hst ha hf hn ih => exact Run.fresh acts x ih hst ha hf hn

theorem pwK_step_has_knowledge : ∀ S ri T (acts : List Fact), LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → ∀ t, pwOccurs [acts] 0 (kFact t) → ∃ u ∈ S, Fact.EqE thy.equations thy.sig (kFact t) u := by
  intro S ri T acts hst ha t ⟨as,has,a,hma,he⟩
  have heq : as = acts := by simpa using has.symm
  subst as
  obtain ⟨r,hr,σ,hσ,heq,hpre,_⟩ := pwStep_ground_spec S ri T hst
  have hma' : a ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hma
  obtain ⟨f,hf,hag⟩ := heq.2.2.1.mem hma'
  change f ∈ r.acts.map (Fact.subst σ) at hf
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
  have hr' : r ∈ thy.protocol := by
    rcases hr with hp | hf
    · exact hp
    · have he' : r = freshRule := hf
      subst r
      simpa [freshRule] using hg
  have hi := pwK_source r hr' g hg (he.trans hag).1.symm
  subst r
  have hgp : g ∈ MD.inn.prems := by simpa [MD.inn] using hg
  obtain ⟨u,hu,he'⟩ := hpre g hgp
  exact ⟨u,hu,he.trans (hag.trans he')⟩

theorem pwK_aligned_prestate : ∀ T full ms, Run thy.equations thy.sig thy.protocol T full ms → ∀ i t, pwOccurs full i (kFact t) → ∃ (S : List Fact) (ns : List Term), Run thy.equations thy.sig thy.protocol S (full.take i) ns ∧ pwExtends S (full.take i) ns T full ms ∧ ∃ u ∈ S, Fact.EqE thy.equations thy.sig (kFact t) u := by
  have last : ∀ tr (acts : List Fact) i f, ¬ i < tr.length → pwOccurs (tr ++ [acts]) i f → i = tr.length ∧ pwOccurs [acts] 0 f := by
    intro tr acts i f hn ⟨as,has,hh⟩
    have hil := (List.getElem?_eq_some_iff.1 has).1
    simp at hil
    have hi : i = tr.length := by omega
    subst i
    rw [List.getElem?_append_right (by omega)] at has
    exact ⟨rfl,as,by simpa using has,hh⟩
  intro T full ms hrun
  induction hrun with
  | nil => simp [pwOccurs]
  | @step S tr ns ri T acts prev hst ha hn ih =>
    intro i t ho
    by_cases hi : i < tr.length
    · obtain ⟨s,ms,hprev,hext,hk⟩ := ih i t ((pwOccurs_append_left tr [acts] i _ hi).1 ho)
      rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
      exact ⟨s,ms,hprev,pwExtends.step acts hext hst ha hn,hk⟩
    · obtain ⟨rfl,hnew⟩ := last tr acts i _ hi ho
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact ⟨S,ns,prev,pwExtends.step acts pwExtends.same hst ha hn,pwK_step_has_knowledge _ _ _ acts hst ha t hnew⟩
  | @fresh S tr ns ri T acts x prev hst ha hx hn ih =>
    intro i t ho
    by_cases hi : i < tr.length
    · obtain ⟨s,ms,hprev,hext,hk⟩ := ih i t ((pwOccurs_append_left tr [acts] i _ hi).1 ho)
      rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
      exact ⟨s,ms,hprev,pwExtends.fresh acts x hext hst ha hx hn,hk⟩
    · obtain ⟨rfl,hnew⟩ := last tr acts i _ hi ho
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact ⟨S,ns,prev,pwExtends.fresh acts x pwExtends.same hst ha hx hn,pwK_step_has_knowledge _ _ _ acts hst ha t hnew⟩

theorem pwAlignedBarrier_suffices : pwAlignedBarrier → thy.AllTraces lemma_pw_pre_quantum_secrecy := by
  intro barrier
  apply pwTransmissionBarrier_suffices
  intro S tr ns hrun had n sid i j a b c hsec hin hmem hsafe hpq hk
  obtain ⟨pre,ms,hrunpre,hext,u,hu,he⟩ := pwK_aligned_prestate S tr ns hrun j (exN n) hk
  refine barrier pre (tr.take j) ms hrunpre S tr ns hext had n sid i a b c hsec hin hmem hsafe ?_ u hu he
  intro k hk'
  obtain ⟨acts,hacts,hf⟩ := hk'
  have hlt := (List.getElem?_eq_some_iff.1 hacts).1
  simp only [List.length_take] at hlt
  have hkj : k < j := lt_of_lt_of_le hlt (Nat.min_le_left j tr.length)
  exact hpq k hkj ⟨acts,by simpa [List.getElem?_take,hkj] using hacts,hf⟩

theorem pwExtends_spent : ∀ S tr ns T full ms, pwExtends S tr ns T full ms → ∀ n, pwNameSpent S ns n → pwNameSpent T ms n := by
  intro S tr ns T full ms h
  induction h with
  | same => exact fun _ h => h
  | step acts prev hst ha hn ih =>
    intro n hsp
    obtain ⟨hns,hfr⟩ := ih n hsp
    exact ⟨hns,pwSpent_fresh_persists _ _ _ n _ hst hns hfr (fun y hy => (hn y hy).elim)⟩
  | fresh acts x prev hst ha hx hn ih =>
    intro n hsp
    obtain ⟨hns,hfr⟩ := ih n hsp
    refine ⟨List.mem_cons_of_mem _ hns,pwSpent_fresh_persists _ _ _ n _ hst hns hfr ?_⟩
    intro y hy
    rw [newFresh_iff] at hx hy
    have hr := hy.symm.trans hx
    have hr' : y = x := by simpa [frFact] using hr
    rwa [hr']

theorem pwHuman_step_consumes : ∀ S tr ns ri T (acts : List Fact) n, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 (pwHuman (exN n)) → frFact (exN n) ∈ S ∧ pwNameSpent T ns n := by
  intro S tr ns ri T acts n hrun hst ha ⟨as,has,a,hma,he⟩
  have hsame : as = acts := by simpa using has.symm
  subst as
  obtain ⟨r,hr,σ,hσ,hEq,hpre,_⟩ := pwStep_ground_spec S ri T hst
  have hma' : a ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hma
  obtain ⟨b,hb,hab⟩ := hEq.2.2.1.mem hma'
  change b ∈ r.acts.map (Fact.subst σ) at hb
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hb
  have hr' : r ∈ thy.protocol := by
    rcases hr with hp | hf
    · exact hp
    · have h0 : r = freshRule := hf
      subst r
      simpa [freshRule] using hg
  have hrel := he.trans hab
  have hsrc := pwHumanAct_source r hr' g hg hrel.1.symm
  subst r
  have hg' : g ∈ rule_client_initialise.concs := by
    simp [rule_client_initialise] at hg
    rcases hg with rfl | rfl
    · have hne : "HumanGenerated" = "NEQ" := congrArg FactSymbol.name hrel.1
      contradiction
    · decide
  have hp := (pwHuman_generated_info σ n g hσ hg' hrel).2
  have hm := pwStep_fresh_prem_exact S tr ns ri T rule_client_initialise σ n hrun hst hEq hp
  exact ⟨hst.mem_prem (Multiset.mem_filter.1 hm).1,pwConsumed_fresh S tr ns ri T rule_client_initialise σ n hrun hst hEq hp⟩

theorem pwExtends_no_late_human_if_spent : ∀ S tr ns T full ms, pwExtends S tr ns T full ms → Run thy.equations thy.sig thy.protocol S tr ns → ∀ n, pwNameSpent S ns n → (∀ i, ¬ pwOccurs tr i (pwHuman (exN n))) → ∀ j, ¬ pwOccurs full j (pwHuman (exN n)) := by
  have excl : ∀ U u us ri V (acts : List Fact) n, Run thy.equations thy.sig thy.protocol U u us → LStep thy.equations thy.sig thy.protocol U ri V → ri.acts = (acts : Multiset Fact) → pwNameSpent U us n → (∀ i, ¬ pwOccurs u i (pwHuman (exN n))) → ∀ i, ¬ pwOccurs (u ++ [acts]) i (pwHuman (exN n)) := by
    intro U u us ri V acts n hrun hst ha hs ho i hh
    by_cases hi : i < u.length
    · exact ho i ((pwOccurs_append_left _ _ _ _ hi).1 hh)
    · obtain ⟨as,hget,hfa⟩ := hh
      have hlt := (List.getElem?_eq_some_iff.1 hget).1
      simp at hlt
      have hei : i = u.length := by omega
      subst i
      rw [List.getElem?_append_right (by omega)] at hget
      have hs' := pwHuman_step_consumes U u us ri V acts n hrun hst ha ⟨as,by simpa using hget,hfa⟩
      exact hs.2 hs'.1
  intro S tr ns T full ms h hrun n hspent hn
  induction h with
  | same => exact hn
  | step acts prev hst ha hf ih =>
    exact excl _ _ _ _ _ acts n (pwExtends_replay _ _ _ _ _ _ prev hrun) hst ha (pwExtends_spent _ _ _ _ _ _ prev n hspent) ih
  | fresh acts x prev hst ha hf hnf ih =>
    exact excl _ _ _ _ _ acts n (pwExtends_replay _ _ _ _ _ _ prev hrun) hst ha (pwExtends_spent _ _ _ _ _ _ prev n hspent) ih

theorem pwAligned_spent_before_registration : ∀ S tr ns T full ms, Run thy.equations thy.sig thy.protocol S tr ns → pwExtends S tr ns T full ms → ∀ n i, pwOccurs full i (pwFact (exN n) (exN n)) → pwNameSpent S ns n → ∃ j, pwOccurs tr j (pwHuman (exN n)) := by
  intro S tr ns T full ms hrun hext n i hreg hspent
  by_contra! hn
  have hr := pwExtends_replay S tr ns T full ms hext hrun
  obtain ⟨j,_,hj⟩ := pwRegister_before_human T full ms hr i n hreg
  exact pwExtends_no_late_human_if_spent S tr ns T full ms hext hrun n hspent hn j hj

theorem pwHuman_occurrence_spent : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i n, pwOccurs tr i (pwHuman (exN n)) → pwNameSpent S ns n := by
  have last : ∀ tr (acts : List Fact) i f, ¬ i < tr.length → pwOccurs (tr ++ [acts]) i f → pwOccurs [acts] 0 f := by
    intro tr acts i f hn ⟨as,has,hh⟩
    have hil := (List.getElem?_eq_some_iff.1 has).1
    simp at hil
    have hi : i = tr.length := by omega
    subst i
    rw [List.getElem?_append_right (by omega)] at has
    exact ⟨as,by simpa using has,hh⟩
  intro S tr ns hrun
  induction hrun with
  | nil => simp [pwOccurs]
  | @step S tr ns ri T acts prev hst ha hn ih =>
    intro i n ho
    by_cases hi : i < tr.length
    · have hsp := ih i n ((pwOccurs_append_left tr [acts] i _ hi).1 ho)
      exact pwExtends_spent S tr ns T (tr ++ [acts]) ns (pwExtends.step acts pwExtends.same hst ha hn) n hsp
    · exact (pwHuman_step_consumes S tr ns ri T acts n prev hst ha (last tr acts i _ hi ho)).2
  | @fresh S tr ns ri T acts x prev hst ha hx hn ih =>
    intro i n ho
    by_cases hi : i < tr.length
    · have hsp := ih i n ((pwOccurs_append_left tr [acts] i _ hi).1 ho)
      exact pwExtends_spent S tr ns T (tr ++ [acts]) (x :: ns) (pwExtends.fresh acts x pwExtends.same hst ha hx hn) n hsp
    · have hsp := (pwHuman_step_consumes S tr ns ri T acts n prev hst ha (last tr acts i _ hi ho)).2
      exact ⟨List.mem_cons_of_mem _ hsp.1,hsp.2⟩

theorem pwAligned_fresh_use_is_human : ∀ S tr ns ri U (acts : List Fact) (r : Rule) (σ : Subst) (n : String) T full ms i, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN n) ∈ (r.subst σ).prems → pwExtends U (tr ++ [acts]) ns T full ms → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwOccurs full i (pwFact (exN n) (exN n)) → pwOccurs [acts] 0 (pwHuman (exN n)) := by
  intro S tr ns ri U acts r σ n T full ms i hrun hst ha he hp hx hnf hreg
  have hmem := pwStep_fresh_prem_exact S tr ns ri U r σ n hrun hst he hp
  have hfr := hst.mem_prem (Multiset.mem_filter.1 hmem).1
  have hspent := pwConsumed_fresh S tr ns ri U r σ n hrun hst he hp
  have hrun' := Run.step acts hrun hst ha hnf
  obtain ⟨j,hj⟩ := pwAligned_spent_before_registration U (tr ++ [acts]) ns T full ms hrun' hx n i hreg hspent
  by_cases hj' : j < tr.length
  · have hh := (pwOccurs_append_left tr [acts] j _ hj').1 hj
    exact ((pwHuman_occurrence_spent S tr ns hrun j n hh).2 hfr).elim
  · obtain ⟨as,hget,hf⟩ := hj
    have hlt := (List.getElem?_eq_some_iff.1 hget).1
    simp at hlt
    have hi : j = tr.length := by omega
    subst j
    rw [List.getElem?_append_right (by omega)] at hget
    exact ⟨as,by simpa using hget,hf⟩

theorem pwAligned_no_fresh_deduction : ∀ S tr ns ri U (acts : List Fact) (σ : Subst) (n : String) T full ms i, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → σ ⟨"x.0",.fresh⟩ = exN n → pwExtends U (tr ++ [acts]) ns T full ms → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwOccurs full i (pwFact (exN n) (exN n)) → ¬ ri.EqE thy.equations thy.sig (MD.fresh.subst σ) := by
  intro S tr ns ri U acts σ n T full ms i hrun hst ha hσ hx hnf hreg hEq
  have hp : frFact (exN n) ∈ (MD.fresh.subst σ).prems := by
    change frFact (exN n) ∈ ({frFact (σ ⟨"x.0",.fresh⟩)} : Multiset Fact)
    simp [hσ]
  obtain ⟨as,has,a,ham,_⟩ := pwAligned_fresh_use_is_human S tr ns ri U acts MD.fresh σ n T full ms i hrun hst ha hEq hp hx hnf hreg
  have he : as = acts := by simpa using has.symm
  subst as
  have hmem : a ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 ham
  obtain ⟨b,hb,_⟩ := hEq.2.2.1.mem hmem
  change b ∈ (0 : Multiset Fact) at hb
  simpa using hb

theorem pwHuman_step_name : ∀ S ri T (acts : List Fact) n, LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 (pwHuman (exN n)) → ri.name = rule_client_initialise.name := by
  intro S ri T acts n hst ha ⟨as,has,a,hma,he⟩
  have hsame : as = acts := by simpa using has.symm
  subst as
  obtain ⟨r,hr,σ,hσ,hEq,hpre,_⟩ := pwStep_ground_spec S ri T hst
  have hma' : a ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hma
  obtain ⟨b,hb,hab⟩ := hEq.2.2.1.mem hma'
  change b ∈ r.acts.map (Fact.subst σ) at hb
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hb
  have hr' : r ∈ thy.protocol := by
    rcases hr with hp | hf
    · exact hp
    · have h0 : r = freshRule := hf
      subst r
      simpa [freshRule] using hg
  have hsrc := pwHumanAct_source r hr' g hg (he.trans hab).1.symm
  subst r
  exact hEq.1

theorem pwAligned_fresh_use_rule_name : ∀ S tr ns ri U (acts : List Fact) (r : Rule) (σ : Subst) (n : String) T full ms i, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN n) ∈ (r.subst σ).prems → pwExtends U (tr ++ [acts]) ns T full ms → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwOccurs full i (pwFact (exN n) (exN n)) → r.name = rule_client_initialise.name := by
  intro S tr ns ri U acts r σ n T full ms i hrun hst ha he hp hx hnf hreg
  have hh := pwAligned_fresh_use_is_human S tr ns ri U acts r σ n T full ms i hrun hst ha he hp hx hnf hreg
  exact he.1.symm.trans (pwHuman_step_name S ri U acts n hst ha hh)

def pwMaskVal (n : String) (b : Bool) : Const → ExCarrier := fun c _ => if b && decide (c = .fresh n) then 1 else 0
def pwMaskModel (n : String) (b : Bool) : Model := ⟨ExCarrier, pwMaskVal n b, exMFn'⟩
def pwMaskTerm (n : String) (t : Term) : Prop :=
  (pwMaskModel n false).eval (fun _ _ => 0) t = (pwMaskModel n true).eval (fun _ _ => 0) t
def pwMaskNames : List String := ["Out", "In", "K", "SCIn", "SCOut", "SCKnows", "Server_1", "Server_2"]
def pwMaskFact (n : String) (f : Fact) : Prop :=
  (f.symbol.name ∈ pwMaskNames → ∀ t ∈ f.args, pwMaskTerm n t) ∧
  (f.symbol.name = "Client_0" → ∀ t, f.args[2]? = some t → pwMaskTerm n t)

theorem pwMaskTerm_eq : ∀ n t u, svrEq t u → (pwMaskTerm n t ↔ pwMaskTerm n u) := by
  intro n t u he
  unfold pwMaskTerm
  have h₁ := Model.eval_sound (M := pwMaskModel n false) (pwModel_reconst (pwMaskVal n false)) (fun _ _ => (0 : Rat)) he
  have h₂ := Model.eval_sound (M := pwMaskModel n true) (pwModel_reconst (pwMaskVal n true)) (fun _ _ => (0 : Rat)) he
  rw [h₁,h₂]

theorem pwRaw_not_masked : ∀ n, ¬ pwMaskTerm n (exN n) := by
  intro n he
  have h := congrFun he 0
  change pwMaskVal n false (.fresh n) 0 = pwMaskVal n true (.fresh n) 0 at h
  simp [pwMaskVal] at h

theorem pwMaskConst : ∀ n c, c ≠ .fresh n → pwMaskTerm n (.const c) := by
  intro n c hc
  unfold pwMaskTerm
  simp only [Model.eval_const,pwMaskModel]
  funext i
  simp [pwMaskVal,hc]

theorem pwMaskPair_components : ∀ n a b, pwMaskTerm n (exBin "pair" a b) → pwMaskTerm n a ∧ pwMaskTerm n b := by
  intro n a b h
  unfold pwMaskTerm at *
  constructor
  · funext i
    have hi := congrFun h (2*i)
    change exPair _ _ (2*i) = exPair _ _ (2*i) at hi
    simpa [exPair] using hi
  · funext i
    have hi := congrFun h (2*i+1)
    change exPair _ _ (2*i+1) = exPair _ _ (2*i+1) at hi
    have hn : (2*i+1)/2 = i := by omega
    simpa [exPair,hn] using hi

theorem pwMaskTerm_app : ∀ n fn xs, (∀ x ∈ xs, pwMaskTerm n x) → pwMaskTerm n (.app fn xs) := by
  intro n fn xs h
  let z (b : Bool) : Var → (pwMaskModel n b).V := fun _ _ => 0
  change exMFn' fn ((pwMaskModel n false).evalList (z false) xs) = exMFn' fn ((pwMaskModel n true).evalList (z true) xs)
  exact (congrArg (exMFn' fn) (Model.evalList_eq_map (pwMaskModel n false) (z false) xs)).trans ((congrArg (exMFn' fn) (List.map_congr_left h)).trans (congrArg (exMFn' fn) (Model.evalList_eq_map (pwMaskModel n true) (z true) xs)).symm)

theorem pwMaskFact_transport : ∀ n f g, Fact.EqE thy.equations thy.sig f g → pwMaskFact n g → pwMaskFact n f := by
  have atIdx : ∀ (xs ys : List Term), List.Forall₂ svrEq xs ys → ∀ (i : Nat) t, xs[i]? = some t → ∃ u, ys[i]? = some u ∧ svrEq t u := by
    intro xs ys h
    induction h with
    | nil => intro i t hi; simp at hi
    | cons hrel htail ih =>
      intro i t hi
      cases i with
      | zero => simp at hi; subst t; exact ⟨_,rfl,hrel⟩
      | succ i => exact ih i t hi
  intro n f g he hg
  have hs := congrArg FactSymbol.name he.1
  constructor
  · intro hf a ha
    obtain ⟨b,hb,hr⟩ := svrForall2_at he.2 a ha
    exact (pwMaskTerm_eq n a b hr).2 (hg.1 (hs ▸ hf) b hb)
  · intro hf a ha
    obtain ⟨b,hb,hr⟩ := atIdx _ _ he.2 2 a ha
    exact (pwMaskTerm_eq n a b hr).2 (hg.2 (hs.symm.trans hf) b hb)

theorem pwMaskEnv_fresh : ∀ n (σ : Subst), σ.valuation thy.sig → ∀ v : Var, v.sort = .fresh → σ v ≠ exN n → pwMaskTerm n (σ v) := by
  intro n σ hσ v hv hn
  obtain ⟨s,hs⟩ := pwFresh_val σ hσ v hv
  rw [hs] at hn ⊢
  apply pwMaskConst
  intro h
  exact hn (congrArg Term.const h)

theorem pwMaskIrrelevant : ∀ n f, f.symbol.name ∉ pwMaskNames → f.symbol.name ≠ "Client_0" → pwMaskFact n f := by
  intro n f h₁ h₂
  exact ⟨fun h => (h₁ h).elim,fun h => (h₂ h).elim⟩

theorem pwMaskEnv_pub : ∀ n (σ : Subst), σ.valuation thy.sig → ∀ v : Var, v.sort = .pub → pwMaskTerm n (σ v) := by
  intro n σ hσ v hv
  obtain ⟨s,hs⟩ := pwPub_val σ hσ v hv
  rw [hs]
  exact pwMaskConst _ _ (by simp)

theorem pwMaskTerm_pk_hash_kdf : ∀ n (f : FunctionSymbol) l, pwUnconstrained f.name → pwMaskTerm n (.app f l) := by
  intro n f xs h
  have H : ∀ ys : List ExCarrier, exMFn' f ys = (fun _ => 0) := by
    intro ys
    rcases (show f.name = "h" ∨ f.name = "KDF" ∨ f.name = "pk" from by simpa [pwUnconstrained] using h) with hn|hn|hn <;> rcases ys with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩⟩ <;> simp [exMFn',hn]
  exact (H _).trans (H _).symm

theorem pwMaskFact_full : ∀ n f, f.symbol.name ∈ pwMaskNames → (pwMaskFact n f ↔ ∀ t ∈ f.args, pwMaskTerm n t) := by
  intro n f hn
  refine ⟨fun h => h.1 hn,fun h => ⟨fun _ => h,?_⟩⟩
  intro hc
  rw [hc] at hn
  exact (by decide : "Client_0" ∉ pwMaskNames) hn |>.elim

theorem pwMask_forward : ∀ n (σ : Subst), σ.valuation thy.sig → (∀ p ∈ rule_forward.prems, pwMaskFact n (p.subst σ)) → ∀ g ∈ rule_forward.concs, pwMaskFact n (g.subst σ) := by
  intro n σ hσ hp g hg
  let p := exA "SCOut" false [.var ⟨"sender",.pub⟩,.var ⟨"receiver",.pub⟩,.var ⟨"msg",.msg⟩]
  have hm : pwMaskTerm n (σ ⟨"msg",.msg⟩) := by
    have h := hp p (by decide)
    exact h.1 (by change "SCOut" ∈ pwMaskNames; decide) _ (by simp [p,exA])
  have hs := pwMaskEnv_pub n σ hσ ⟨"sender",.pub⟩ rfl
  have hr := pwMaskEnv_pub n σ hσ ⟨"receiver",.pub⟩ rfl
  simp [rule_forward] at hg
  rcases hg with rfl | rfl | rfl <;> apply (pwMaskFact_full n _ (by simp only [Fact.subst_symbol]; decide)).2 <;> simp [hm,hs,hr]

theorem pwMask_subst : ∀ n (σ : Subst) t, (∀ v ∈ svrVars t, pwMaskTerm n (σ v)) → (∀ c : Const, c ≠ .fresh n → pwMaskTerm n (.const c)) → (∀ c, Term.const c ∈ t.subTerms → c ≠ .fresh n) → pwMaskTerm n (t.subst σ) := by
  have memargs : ∀ (ts : List Term) t c, t ∈ ts → Term.const c ∈ t.subTerms → Term.const c ∈ Term.argSubTerms ts := by
    intro ts
    induction ts with
    | nil => simp
    | cons a as ih =>
      intro t c ht hc
      change Term.const c ∈ a.subTerms ∪ Term.argSubTerms as
      rcases List.mem_cons.1 ht with rfl | hm
      · exact .inl hc
      · exact .inr (ih t c hm hc)
  intro n σ t
  refine Term.rec (motive_1 := fun t => (∀ v ∈ svrVars t, pwMaskTerm n (σ v)) → (∀ c : Const, c ≠ .fresh n → pwMaskTerm n (.const c)) → (∀ c, Term.const c ∈ t.subTerms → c ≠ .fresh n) → pwMaskTerm n (t.subst σ)) (motive_2 := fun ts => ∀ u ∈ ts, (∀ v ∈ svrVars u, pwMaskTerm n (σ v)) → (∀ c : Const, c ≠ .fresh n → pwMaskTerm n (.const c)) → (∀ c, Term.const c ∈ u.subTerms → c ≠ .fresh n) → pwMaskTerm n (u.subst σ)) ?_ ?_ ?_ ?_ ?_ t
  · intro c _ hc hn; exact hc c (hn c (by simp [Term.subTerms]))
  · intro v hv _ _; exact hv v (by simp [svrVars])
  · intro f ts ih hv hc hn
    rw [Term.subst_app']
    apply pwMaskTerm_app
    intro u hu
    obtain ⟨s,hs,rfl⟩ := List.mem_map.1 hu
    rw [svrVars] at hv
    refine ih s hs (fun v hv' => hv v (List.mem_flatMap.2 ⟨s,hs,hv'⟩)) hc ?_
    intro c h
    exact hn c (.inr (memargs ts s c hs h))
  · simp
  · intro a as ih it u hu hv hc hn
    rcases List.mem_cons.1 hu with rfl|h
    · exact ih hv hc hn
    · exact it u h hv hc hn

theorem pwMask_init : ∀ n (σ : Subst), σ.valuation thy.sig → σ ⟨"secret",.fresh⟩ ≠ exN n → ∀ g ∈ rule_client_initialise.concs, pwMaskFact n (g.subst σ) := by
  intro n σ hσ hs g hg
  simp [rule_client_initialise] at hg
  rcases hg with rfl|rfl
  · have hm := pwMaskEnv_fresh n σ hσ ⟨"secret",.fresh⟩ rfl hs
    refine ⟨fun h => ((by decide : "Client_0" ∉ pwMaskNames) h).elim, ?_⟩
    intro _ t ht
    change some (σ ⟨"secret",.fresh⟩) = some t at ht
    rwa [← Option.some.inj ht]
  · exact pwMaskIrrelevant _ _ (by simp only [Fact.subst_symbol]; decide) (by simp only [Fact.subst_symbol]; decide)

theorem pwMask_client1 : ∀ n (σ : Subst), σ.valuation thy.sig → σ ⟨"b",.fresh⟩ ≠ exN n → ∀ g ∈ rule_client_reconstruct_phase1.concs, pwMaskFact n (g.subst σ) := by
  intro n σ hσ hb g hg
  have hbase : pwMaskTerm n (exUn "h" (σ ⟨"pw",.fresh⟩)) := pwMaskTerm_pk_hash_kdf n ⟨"h",1⟩ _ (by simp [pwUnconstrained])
  have hblind : pwMaskTerm n (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (σ ⟨"b",.fresh⟩)) := by
    apply pwMaskTerm_app
    simp [hbase,pwMaskEnv_fresh n σ hσ ⟨"b",.fresh⟩ rfl hb]
  have hcid := pwMaskEnv_pub n σ hσ ⟨"cid",.pub⟩ rfl
  have hpay : pwMaskTerm n (exBin "pair" (σ ⟨"cid",.pub⟩) (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (σ ⟨"b",.fresh⟩))) := by
    apply pwMaskTerm_app
    simp [hcid,hblind]
  simp [rule_client_reconstruct_phase1] at hg
  repeat' rcases hg with hg | hg
  all_goals first | exact pwMaskIrrelevant _ _ (by simp only [Fact.subst_symbol]; decide) (by simp only [Fact.subst_symbol]; decide) | (apply (pwMaskFact_full n _ (by simp only [Fact.subst_symbol]; decide)).2; simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var',Term.subst_app',List.mem_cons,List.not_mem_nil,or_false]; intro t h; rcases h with rfl|rfl|rfl)
  all_goals first | exact hcid | exact pwMaskEnv_pub n σ hσ _ rfl | exact hpay

theorem pwMask_client2 : ∀ n (σ : Subst), σ.valuation thy.sig → ∀ g ∈ rule_client_reconstruct_phase2.concs, pwMaskFact n (g.subst σ) := by
  intro n σ hσ g hg
  have hsig : ∀ a b c, pwMaskTerm n (.app ⟨"revealSign",3⟩ [exUn "h" a,b,c]) := by
    intro a b c
    exact pwMaskTerm_pk_hash_kdf n ⟨"h",1⟩ [a] (by simp [pwUnconstrained])
  have hpk : ∀ r, pwMaskTerm n (exUn "pk" r) := fun r => pwMaskTerm_pk_hash_kdf n ⟨"pk",1⟩ [r] (by simp [pwUnconstrained])
  have hpair : ∀ a b c r, pwMaskTerm n (exBin "pair" (.app ⟨"revealSign",3⟩ [exUn "h" a,b,c]) (exUn "pk" r)) := by
    intro a b c r
    apply pwMaskTerm_app
    simp [hsig,hpk]
  simp [rule_client_reconstruct_phase2] at hg
  repeat' rcases hg with hg | hg
  all_goals first | exact pwMaskIrrelevant _ _ (by simp only [Fact.subst_symbol]; decide) (by simp only [Fact.subst_symbol]; decide) | (apply (pwMaskFact_full n _ (by simp only [Fact.subst_symbol]; decide)).2; simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var',Term.subst_app',List.mem_cons,List.not_mem_nil,or_false]; intro t h; rcases h with rfl|rfl|rfl)
  all_goals first | exact pwMaskEnv_pub n σ hσ _ rfl | exact hpair _ _ _ _

theorem pwMask_prem_args : ∀ n (σ : Subst) (r : Rule), (∀ p ∈ r.prems, pwMaskFact n (p.subst σ)) → ∀ p ∈ r.prems, p.symbol.name ∈ pwMaskNames → ∀ t ∈ p.args, pwMaskTerm n (t.subst σ) := by
  intro n σ r hp p hm hs t ht
  exact (hp p hm).1 hs _ (List.mem_map_of_mem ht)

theorem pwMask_single : ∀ n (s : String) b t, s ∈ pwMaskNames → pwMaskTerm n t → pwMaskFact n (exA s b [t]) := by
  intro n s b t hs ht
  apply (pwMaskFact_full n _ hs).2
  intro u hu
  have he : u = t := List.mem_singleton.1 hu
  simpa [he] using ht

theorem pwFresh_use_target_name : ∀ S tr ns ri U (acts : List Fact) (r : Rule) (σ : Subst) (n : String) T full ms i (v : Var), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (.var v) ∈ r.prems → pwExtends U (tr ++ [acts]) ns T full ms → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwOccurs full i (pwFact (exN n) (exN n)) → r.name ≠ rule_client_initialise.name → σ v ≠ exN n := by
  intro S tr ns ri U acts r σ n T full ms i v hrun hst ha he hp hext hnf hreg hname hv
  apply hname
  apply pwAligned_fresh_use_rule_name S tr ns ri U acts r σ n T full ms i hrun hst ha he _ hext hnf hreg
  have hm := Multiset.mem_map_of_mem (Fact.subst σ) hp
  change frFact (σ v) ∈ (r.subst σ).prems at hm
  rwa [hv] at hm

theorem pwMask_network : ∀ n (σ : Subst) (r : Rule), (r = rule_eavesdrop_server ∨ r = rule_impersonate_server ∨ r = rule_adversary_send ∨ r = rule_adversary_recv) → σ.valuation thy.sig → (∀ p ∈ r.prems, pwMaskFact n (p.subst σ)) → ∀ g ∈ r.concs, pwMaskFact n (g.subst σ) := by
  intro n σ r hr hσ hp g hg
  have get : ∀ p ∈ r.prems, p.symbol.name ∈ pwMaskNames → Term.var ⟨"msg",.msg⟩ ∈ p.args → pwMaskTerm n (σ ⟨"msg",.msg⟩) := fun p hm hs ht => pwMask_prem_args n σ r hp p hm hs _ ht
  rcases hr with rfl|rfl|rfl|rfl
  · let p := exA "SCKnows" true [.var ⟨"server",.pub⟩,.var ⟨"msg",.msg⟩]
    have hm := get p (by decide) (by decide) (by decide)
    simp [rule_eavesdrop_server] at hg
    subst g
    exact pwMask_single n "Out" false _ (by decide) hm
  · let p := exA "In" false [.var ⟨"msg",.msg⟩]
    have hm := get p (by decide) (by decide) (by decide)
    simp [rule_impersonate_server] at hg
    subst g
    apply (pwMaskFact_full n _ (by simp only [Fact.subst_symbol]; decide)).2
    simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var',List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl|rfl|rfl
    · exact pwMaskEnv_pub n σ hσ _ rfl
    · exact pwMaskEnv_pub n σ hσ _ rfl
    · exact hm
  · let p := exA "In" false [.var ⟨"msg",.msg⟩]
    have hm := get p (by decide) (by decide) (by decide)
    simp [rule_adversary_send] at hg
    subst g
    apply (pwMaskFact_full n _ (by simp only [Fact.subst_symbol]; decide)).2
    simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var',Term.subst_const',List.mem_cons,List.not_mem_nil,or_false]
    intro t ht
    rcases ht with rfl|rfl|rfl
    · exact pwMaskConst n (.pub "adv") (by simp)
    · exact pwMaskEnv_pub n σ hσ _ rfl
    · exact hm
  · let p := exA "SCIn" false [.var ⟨"sender",.pub⟩,exP "adv",.var ⟨"msg",.msg⟩]
    have hm := get p (by decide) (by decide) (by decide)
    simp [rule_adversary_recv] at hg
    subst g
    exact pwMask_single n "Out" false _ (by decide) hm

theorem pwMask_md : ∀ n (σ : Subst) (r : Rule), (r = MD.out ∨ r = MD.inn ∨ r = MD.pub ∨ r = MD.fresh ∨ ∃ f, r = MD.fn f) → σ.valuation thy.sig → (r = MD.fresh → σ ⟨"x.0",.fresh⟩ ≠ exN n) → (∀ p ∈ r.prems, pwMaskFact n (p.subst σ)) → ∀ g ∈ r.concs, pwMaskFact n (g.subst σ) := by
  intro n σ r hr hσ hn hp g hg
  rcases hr with rfl|rfl|rfl|rfl|⟨f,rfl⟩
  · let p := exA "Out" false [.var ⟨"x.0",.msg⟩]
    have hh := pwMask_prem_args n σ MD.out hp p (by decide) (by decide) (.var ⟨"x.0",.msg⟩) (by decide)
    simp [MD.out] at hg
    subst g
    exact pwMask_single n "K" true _ (by decide) hh
  · let p := kFact (.var ⟨"x.0",.msg⟩)
    have hh := pwMask_prem_args n σ MD.inn hp p (by decide) (by decide) (.var ⟨"x.0",.msg⟩) (by decide)
    simp [MD.inn] at hg
    subst g
    exact pwMask_single n "In" false _ (by decide) hh
  · simp [MD.pub] at hg
    subst g
    exact pwMask_single n "K" true _ (by decide) (pwMaskEnv_pub n σ hσ _ rfl)
  · simp [MD.fresh] at hg
    subst g
    exact pwMask_single n "K" true _ (by decide) (pwMaskEnv_fresh n σ hσ _ rfl (hn rfl))
  · simp [MD.fn] at hg
    subst g
    apply pwMask_single n "K" true _ (by decide)
    rw [Term.subst_app']
    apply pwMaskTerm_app
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 ht
    have hv' : kFact v ∈ (MD.fn f).prems := Multiset.mem_coe.2 (List.mem_map_of_mem hv)
    exact pwMask_prem_args n σ (MD.fn f) hp (kFact v) hv' (by change "K" ∈ pwMaskNames; decide) v (by simp [kFact])

theorem pwMask_server2 : ∀ n (σ : Subst), σ.valuation thy.sig → (∀ p ∈ rule_server_reconstruct_phase2.prems, pwMaskFact n (p.subst σ)) → ∀ g ∈ rule_server_reconstruct_phase2.concs, pwMaskFact n (g.subst σ) := by
  intro n σ hσ hp g hg
  let v := fun x => Term.var ⟨x,.msg⟩
  let p := exA "Server_2" false [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,v "s_enc_share",v "kvfy",v "bhpw"]
  have hs := pwMask_prem_args n σ rule_server_reconstruct_phase2 hp p (by decide) (by decide) (v "s_enc_share") (by decide)
  simp [rule_server_reconstruct_phase2] at hg
  subst g
  apply (pwMaskFact_full n _ (by simp only [Fact.subst_symbol]; decide)).2
  simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var',List.mem_cons,List.not_mem_nil,or_false]
  intro t ht
  rcases ht with rfl|rfl|rfl
  all_goals first | exact hs | exact pwMaskEnv_pub n σ hσ _ rfl

theorem pwMask_server_register : ∀ n (σ : Subst), σ.valuation thy.sig → (∀ p ∈ rule_server_register.prems, pwMaskFact n (p.subst σ)) → ∀ g ∈ rule_server_register.concs, pwMaskFact n (g.subst σ) := by
  intro n σ hσ hp g hg
  let v := fun x => Term.var ⟨x,.msg⟩
  let payload := exBin "pair" (.var ⟨"cid",.pub⟩) (exBin "pair" (v "koprf_share") (exBin "pair" (v "s_enc_share") (v "kvfy")))
  let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,payload]
  have hh := pwMask_prem_args n σ rule_server_register hp p (by decide) (by decide) payload (by decide)
  have h : pwMaskTerm n (exBin "pair" (σ ⟨"cid",.pub⟩) (exBin "pair" (σ ⟨"koprf_share",.msg⟩) (exBin "pair" (σ ⟨"s_enc_share",.msg⟩) (σ ⟨"kvfy",.msg⟩)))) := hh
  obtain ⟨hc,hh⟩ := pwMaskPair_components n _ _ h
  obtain ⟨hk,hh⟩ := pwMaskPair_components n _ _ hh
  obtain ⟨hs,hv⟩ := pwMaskPair_components n _ _ hh
  simp [rule_server_register] at hg
  subst g
  apply (pwMaskFact_full n _ (by simp only [Fact.subst_symbol]; decide)).2
  simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var',List.mem_cons,List.not_mem_nil,or_false]
  intro t ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  all_goals first | assumption | exact pwMaskEnv_pub n σ hσ _ rfl

theorem pwMask_server1 : ∀ n (σ : Subst), σ.valuation thy.sig → (∀ p ∈ rule_server_reconstruct_phase1.prems, pwMaskFact n (p.subst σ)) → ∀ g ∈ rule_server_reconstruct_phase1.concs, pwMaskFact n (g.subst σ) := by
  intro n σ hσ hp g hg
  let v := fun x => Term.var ⟨x,.msg⟩
  let p := exA "Server_1" true [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,v "koprf_share",v "s_enc_share",v "kvfy"]
  let payload := exBin "pair" (.var ⟨"cid",.pub⟩) (v "bhpw")
  let q := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,payload]
  have hh := pwMask_prem_args n σ rule_server_reconstruct_phase1 hp q (by decide) (by decide) payload (by decide)
  have h : pwMaskTerm n (exBin "pair" (σ ⟨"cid",.pub⟩) (σ ⟨"bhpw",.msg⟩)) := hh
  obtain ⟨hc,hb⟩ := pwMaskPair_components n _ _ h
  have hk := pwMask_prem_args n σ rule_server_reconstruct_phase1 hp p (by decide) (by decide) (v "koprf_share") (by decide)
  have hs := pwMask_prem_args n σ rule_server_reconstruct_phase1 hp p (by decide) (by decide) (v "s_enc_share") (by decide)
  have hv := pwMask_prem_args n σ rule_server_reconstruct_phase1 hp p (by decide) (by decide) (v "kvfy") (by decide)
  have he : pwMaskTerm n (exBin "exp" (σ ⟨"bhpw",.msg⟩) (σ ⟨"koprf_share",.msg⟩)) := by
    apply pwMaskTerm_app
    change ∀ t ∈ [σ ⟨"bhpw",.msg⟩, σ ⟨"koprf_share",.msg⟩], pwMaskTerm n t
    have hk' : pwMaskTerm n (σ ⟨"koprf_share",.msg⟩) := hk
    simp [hb,hk']
  simp [rule_server_reconstruct_phase1] at hg
  rcases hg with rfl|rfl <;> apply (pwMaskFact_full n _ (by simp only [Fact.subst_symbol]; decide)).2 <;> simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var',Term.subst_app',List.mem_cons,List.not_mem_nil,or_false]
  · intro t ht; rcases ht with rfl|rfl|rfl
    all_goals first | exact he | exact pwMaskEnv_pub n σ hσ _ rfl
  · intro t ht; rcases ht with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact hc | exact hs | exact hv | exact hb | exact pwMaskEnv_pub n σ hσ _ rfl

theorem pwMask_register : ∀ n (σ : Subst), σ.valuation thy.sig → (∀ p ∈ rule_client_register.prems, pwMaskFact n (p.subst σ)) → (∀ v : Var, frFact (.var v) ∈ rule_client_register.prems → σ v ≠ exN n) → ∀ g ∈ rule_client_register.concs, pwMaskFact n (g.subst σ) := by
  intro n σ hσ hp hn g hg
  let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
  have hsec : pwMaskTerm n (σ ⟨"secret",.fresh⟩) := (hp p (by decide)).2 rfl _ rfl
  have hciph : ∀ a, pwMaskTerm n (exBin "senc" (σ ⟨"secret",.fresh⟩) (Term.app ⟨"KDF",2⟩ a)) := by
    intro a
    apply pwMaskTerm_app
    have hk := pwMaskTerm_pk_hash_kdf n ⟨"KDF",2⟩ a (by simp [pwUnconstrained])
    simp [hsec,hk]
  have hpkg : ∀ a, pwMaskTerm n (exUn "pk" a) := fun a => pwMaskTerm_pk_hash_kdf n ⟨"pk",1⟩ [a] (by simp [pwUnconstrained])
  have hj : ∀ c k s a, pwMaskTerm n c → pwMaskTerm n k → pwMaskTerm n s → pwMaskTerm n (exBin "pair" c (exBin "pair" k (exBin "pair" s (exUn "pk" a)))) := by
    intro c k s a hc hk hs
    apply pwMaskTerm_app
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro t (rfl|rfl)
    · exact hc
    · apply pwMaskTerm_app
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro t (rfl|rfl)
      · exact hk
      · apply pwMaskTerm_app
        simp [hs,hpkg]
  have hf : ∀ v : Var, v.sort = .fresh → frFact (.var v) ∈ rule_client_register.prems → pwMaskTerm n (σ v) := fun v hsort hmem => pwMaskEnv_fresh n σ hσ v hsort (hn _ hmem)
  simp [rule_client_register] at hg
  repeat' rcases hg with hg | hg
  all_goals first | exact pwMaskIrrelevant _ _ (by simp only [Fact.subst_symbol]; decide) (by simp only [Fact.subst_symbol]; decide) | (apply (pwMaskFact_full n _ (by simp only [Fact.subst_symbol]; decide)).2; simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var',Term.subst_app',Term.subst_const',List.mem_cons,List.not_mem_nil,or_false]; intro t h; rcases h with rfl|rfl|rfl)
  all_goals first | exact hciph _ | exact pwMaskEnv_pub n σ hσ _ rfl | (refine hj _ _ _ _ (pwMaskEnv_pub n σ hσ _ rfl) (hf _ rfl (by decide)) (hf _ rfl (by decide)))

theorem pwInit_secret_not_registered_pw : ∀ S tr ns ri U (acts : List Fact) (σ : Subst) (n : String) T full ms i, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (rule_client_initialise.subst σ) → σ.valuation thy.sig → pwExtends U (tr ++ [acts]) ns T full ms → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwOccurs full i (pwFact (exN n) (exN n)) → σ ⟨"secret",.fresh⟩ ≠ exN n := by
  intro S tr ns ri U acts σ n T full ms i hrun hst ha he hσ hx hnf hreg hn
  have hm : frFact (.var ⟨"secret",.fresh⟩) ∈ rule_client_initialise.prems := by decide
  have hp := Multiset.mem_map_of_mem (Fact.subst σ) hm
  change frFact (σ ⟨"secret",.fresh⟩) ∈ (rule_client_initialise.subst σ).prems at hp
  rw [hn] at hp
  obtain ⟨as,has,a,ham,hea⟩ := pwAligned_fresh_use_is_human S tr ns ri U acts rule_client_initialise σ n T full ms i hrun hst ha he hp hx hnf hreg
  have hs : as = acts := by simpa using has.symm
  subst as
  have ha' : a ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 ham
  obtain ⟨b,hb,heb⟩ := he.2.2.1.mem ha'
  change b ∈ rule_client_initialise.acts.map (Fact.subst σ) at hb
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hb
  have hgg := hea.trans heb
  have hg' : g ∈ rule_client_initialise.concs := by
    simp [rule_client_initialise] at hg
    rcases hg with rfl | rfl
    · have hbad : "HumanGenerated" = "NEQ" := congrArg FactSymbol.name hgg.1
      contradiction
    · decide
  have hwp := (pwHuman_generated_info σ n g hσ hg' hgg).1
  exact pwInit_distinct_fresh S tr ns ri U σ hrun hst he hσ (hwp.trans hn.symm)

theorem pwMask_guess_step : ∀ S tr ri U (acts : List Fact) (σ : Subst) n, LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (rule_bruteforce.subst σ) → σ.valuation thy.sig → (∀ i t, ¬ pwOccurs (tr ++ [acts]) i (exA "BruteforceAttack" false [exN n,t])) → ∀ g ∈ rule_bruteforce.concs, pwMaskFact n (g.subst σ) := by
  intro S tr ri U acts σ n hst ha he hσ hn g hg
  have hv : σ ⟨"v",.fresh⟩ ≠ exN n := by
    intro h
    let a := exA "BruteforceAttack" false [.var ⟨"v",.fresh⟩,.var ⟨"t",.msg⟩]
    have ha' : a ∈ rule_bruteforce.acts := by decide
    have hh := pwStep_ground_actions S ri U tr acts _ σ he ha hst a ha'
    have ht : a.subst σ = exA "BruteforceAttack" false [exN n,σ ⟨"t",.msg⟩] := by
      change exA "BruteforceAttack" false [σ ⟨"v",.fresh⟩,σ ⟨"t",.msg⟩] = _
      rw [h]
    exact hn _ _ (ht ▸ hh)
  simp [rule_bruteforce] at hg
  subst g
  exact pwMask_single n "Out" false _ (by decide) (pwMaskEnv_fresh n σ hσ _ rfl hv)

theorem pwMask_protocol_concs : ∀ (r : Rule) (σ : Subst) n, r ∈ thy.rules → σ.valuation thy.sig → (∀ p ∈ r.prems, pwMaskFact n (p.subst σ)) → (∀ v : Var, r.name ≠ rule_client_initialise.name → frFact (.var v) ∈ r.prems → σ v ≠ exN n) → (r = rule_client_initialise → σ ⟨"secret",.fresh⟩ ≠ exN n) → (∀ g ∈ r.concs, r = rule_bruteforce → pwMaskFact n (g.subst σ)) → pwPQ ∉ r.acts → ∀ g ∈ r.concs, pwMaskFact n (g.subst σ) := by
  set_option maxHeartbeats 6000000 in
    intro r σ n hr hσ hp hfr hi hb nonpq g hg
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals try subst r
    all_goals first
    | exact pwMask_forward n σ hσ hp g hg
    | exact pwMask_network n σ _ (by first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl))) hσ hp g hg
    | exact pwMask_init n σ hσ (hi rfl) g hg
    | exact pwMask_register n σ hσ hp (fun v hm => hfr v (by decide) hm) g hg
    | exact pwMask_client1 n σ hσ (hfr ⟨"b",.fresh⟩ (by decide) (by decide)) g hg
    | exact pwMask_client2 n σ hσ g hg
    | exact pwMask_server1 n σ hσ hp g hg
    | exact pwMask_server2 n σ hσ hp g hg
    | exact pwMask_server_register n σ hσ hp g hg
    | exact hb g hg rfl
    | (exfalso; exact nonpq (by decide))
    | exact pwMaskIrrelevant n _ (by rw [Fact.subst_symbol]; exact (show ∀ f ∈ _, f.symbol.name ∉ pwMaskNames from by decide) _ hg) (by rw [Fact.subst_symbol]; exact (show ∀ f ∈ _, f.symbol.name ≠ "Client_0" from by decide) _ hg)

theorem pwMask_step : ∀ S tr ns ri U (acts : List Fact) n T full ms i, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (tr ++ [acts]) ns T full ms → pwOccurs full i (pwFact (exN n) (exN n)) → (∀ j, ¬ pwOccurs (tr ++ [acts]) j pwPQ) → (∀ j t, ¬ pwOccurs (tr ++ [acts]) j (exA "BruteforceAttack" false [exN n,t])) → (∀ f ∈ S, pwMaskFact n f) → ∀ f ∈ U, pwMaskFact n f := by
  intro S tr ns ri U acts n T full ms i hrun hst ha hn hext hreg hno hguess hmask f hf
  obtain ⟨r,hr,σ,hσ,he,hp,hnext⟩ := pwStep_ground_spec S ri U hst
  rcases hnext f hf with hf | ⟨g,hg,hfg⟩
  · exact hmask f hf
  apply pwMaskFact_transport n f _ hfg
  have hp' : ∀ p ∈ r.prems, pwMaskFact n (p.subst σ) := by
    intro p hm
    obtain ⟨u,hu,heq⟩ := hp p hm
    exact pwMaskFact_transport n _ _ heq (hmask u hu)
  have hfr : ∀ v : Var, r.name ≠ rule_client_initialise.name → frFact (.var v) ∈ r.prems → σ v ≠ exN n := by
    intro v hna hm
    exact pwFresh_use_target_name S tr ns ri U acts r σ n T full ms i v hrun hst ha he hm hext hn hreg hna
  have hd : r = MD.fresh → σ ⟨"x.0",.fresh⟩ ≠ exN n := by
    intro hr'
    subst r
    exact hfr ⟨"x.0",.fresh⟩ (by decide) (by decide)
  rcases hr with hr | hr
  · rcases Theory.mem_allRules.1 hr with hr | rfl|rfl|rfl|rfl|⟨fn,hfn,rfl⟩
    · apply pwMask_protocol_concs r σ n hr hσ hp' hfr _ _ _ g hg
      · intro h; subst r; exact pwInit_secret_not_registered_pw S tr ns ri U acts σ n T full ms i hrun hst ha he hσ hext hn hreg
      · intro u hu h; subst r; exact pwMask_guess_step S tr ri U acts σ n hst ha he hσ hguess u hu
      · intro hm; exact hno tr.length (pwStep_ground_actions S ri U tr acts r σ he ha hst pwPQ hm)
    · exact pwMask_md n σ _ (.inl rfl) hσ hd hp' g hg
    · exact pwMask_md n σ _ (.inr (.inl rfl)) hσ hd hp' g hg
    · exact pwMask_md n σ _ (.inr (.inr (.inr (.inl rfl)))) hσ hd hp' g hg
    · exact pwMask_md n σ _ (.inr (.inr (.inl rfl))) hσ hd hp' g hg
    · exact pwMask_md n σ _ (.inr (.inr (.inr (.inr ⟨fn,rfl⟩)))) hσ hd hp' g hg
  · have hr' : r = freshRule := hr
    subst r
    simp [freshRule] at hg
    subst g
    exact pwMaskIrrelevant _ _ (by simp only [Fact.subst_symbol]; decide) (by simp only [Fact.subst_symbol]; decide)

theorem pwExtends_trans : ∀ S tr ns U u us T full ms, pwExtends S tr ns U u us → pwExtends U u us T full ms → pwExtends S tr ns T full ms := by
  intro S tr ns U u us T full ms h h'
  induction h' with
  | same => exact h
  | step acts prev hst ha hn ih => exact pwExtends.step acts ih hst ha hn
  | fresh acts x prev hst ha hf hn ih => exact pwExtends.fresh acts x ih hst ha hf hn

theorem pwMask_run : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ T full ms, pwExtends S tr ns T full ms → ∀ n i, pwOccurs full i (pwFact (exN n) (exN n)) → (∀ j, ¬ pwOccurs tr j pwPQ) → (∀ j t, ¬ pwOccurs tr j (exA "BruteforceAttack" false [exN n,t])) → ∀ f ∈ S, pwMaskFact n f := by
  have ext : ∀ tr (acts : List Fact) j f, pwOccurs tr j f → pwOccurs (tr ++ [acts]) j f := by
    intro tr acts j f ⟨a,ha,h⟩
    exact (pwOccurs_append_left tr [acts] j f (List.getElem?_eq_some_iff.1 ha).1).2 ⟨a,ha,h⟩
  intro S tr ns hr
  induction hr with
  | nil => simp
  | @step S tr ns ri U acts prev hst ha hn ih =>
    intro T full ms hx n i hreg hno hguess
    have h1 : pwExtends S tr ns U (tr ++ [acts]) ns := pwExtends.step acts pwExtends.same hst ha hn
    have hm := ih T full ms (pwExtends_trans _ _ _ _ _ _ _ _ _ h1 hx) n i hreg (fun j h => hno j (ext tr acts j _ h)) (fun j t h => hguess j t (ext tr acts j _ h))
    exact pwMask_step S tr ns ri U acts n T full ms i prev hst ha hn hx hreg hno hguess hm
  | @fresh S tr ns ri U acts x prev hst ha hx hns ih =>
    intro T full ms hxt n i hreg hno hguess f hf
    have h1 : pwExtends S tr ns U (tr ++ [acts]) (x :: ns) := pwExtends.fresh acts x pwExtends.same hst ha hx hns
    have hm := ih T full ms (pwExtends_trans _ _ _ _ _ _ _ _ _ h1 hxt) n i hreg (fun j h => hno j (ext tr acts j _ h)) (fun j t h => hguess j t (ext tr acts j _ h))
    rcases hst.mem_succ hf with h | h
    · exact hm f h
    · rcases pwStep_protocol_or_fresh S ri U hst with h | ⟨m,he⟩
      · exact (hst.not_newFresh h _ hx).elim
      · rw [he] at h
        have h' : f = frFact (exN m) := Multiset.mem_singleton.1 h
        subst f
        exact pwMaskIrrelevant _ _ (by change "Fr" ∉ pwMaskNames; decide) (by change "Fr" ≠ "Client_0"; decide)

theorem pwPrequantum_knowledge_requires_guess : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ T full ms, pwExtends S tr ns T full ms → ∀ n i, pwOccurs full i (pwFact (exN n) (exN n)) → (∀ j, ¬ pwOccurs tr j pwPQ) → (∃ f ∈ S, Fact.EqE thy.equations thy.sig (kFact (exN n)) f) → ∃ j t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) := by
  intro S tr ns hrun T full ms hext n i hreg hno ⟨f,hf,he⟩
  by_contra! hn
  have hmask := pwMask_run S tr ns hrun T full ms hext n i hreg hno hn f hf
  have h := pwMaskFact_transport n _ _ he hmask
  exact pwRaw_not_masked n (h.1 (by change "K" ∈ pwMaskNames; decide) _ (by simp [kFact]))

def pwGuessGate : Prop :=
  ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term),
    Run thy.equations thy.sig thy.protocol S tr ns →
    ∀ (T : List Fact) (full : List (List Fact)) (ms : List Term),
      pwExtends S tr ns T full ms → thy.Admissible (Trace.ofLists full) →
      ∀ (n sid : String) (i : Nat) (a b c : String),
        pwOccurs full i (pwFact (exN n) (exN n)) →
        pwOccurs full i (pwInvolved (exN n) (exP a) (exP b) (exP c)) →
        sid ∈ [a,b,c] → (∀ k, ¬ pwOccurs full k (pwComp (exP sid))) →
        (∀ k, ¬ pwOccurs tr k pwPQ) →
        ∀ j t, ¬ pwOccurs tr j (exA "BruteforceAttack" false [exN n,t])

theorem pwGuessGate_suffices : pwGuessGate → thy.AllTraces lemma_pw_pre_quantum_secrecy := by
  intro gate
  apply pwAlignedBarrier_suffices
  intro S tr ns hrun T full ms hext had n sid i a b c hreg hin hmem hc hno f hf he
  obtain ⟨j,t,hjt⟩ := pwPrequantum_knowledge_requires_guess S tr ns hrun T full ms hext n i hreg hno ⟨f,hf,he⟩
  exact gate S tr ns hrun T full ms hext had n sid i a b c hreg hin hmem hc hno j t hjt

theorem pwIn_concs_source : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"In",false,1⟩ → r = MD.inn := by
  intro r hr g hg he
  rcases hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"In",false,1⟩ from by decide) g hg he
    · simp [MD.out] at hg; subst g; contradiction
    · rfl
    · simp [MD.fresh] at hg; subst g; contradiction
    · simp [MD.pub] at hg; subst g; contradiction
    · simp [MD.fn] at hg; subst g; have hh : "K" = "In" := congrArg FactSymbol.name he; contradiction
  · have heq : r = freshRule := hf
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwIn_state_action : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, ∀ t, Fact.EqE thy.equations thy.sig (exA "In" false [t]) f → ∃ i, pwOccurs tr i (kFact t) := by
  let inv := fun (S : List Fact) (tr : List (List Fact)) => ∀ f ∈ S, ∀ t, Fact.EqE thy.equations thy.sig (exA "In" false [t]) f → ∃ i, pwOccurs tr i (kFact t)
  have step : ∀ S ri U tr (acts : List Fact), LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → inv S tr → inv U (tr ++ [acts]) := by
    intro S ri U tr acts hst ha ih f hf t he
    obtain ⟨r,hr,σ,hσ,heq,_,hnext⟩ := pwStep_ground_spec S ri U hst
    rcases hnext f hf with ho | ⟨g,hg,hfg⟩
    · obtain ⟨i,as,hget,hh⟩ := ih f ho t he
      exact ⟨i,as,by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1],hh⟩
    · have ht := he.trans hfg
      have hs := pwIn_concs_source r hr g hg ht.1.symm
      subst r
      simp [MD.inn] at hg
      subst g
      let a := kFact (.var ⟨"x.0",.msg⟩)
      have hm : a ∈ MD.inn.acts := by decide
      have hh := pwStep_ground_actions S ri U tr acts MD.inn σ heq ha hst a hm
      have hrel : Fact.EqE thy.equations thy.sig (kFact t) (a.subst σ) := ⟨rfl,ht.2⟩
      exact ⟨tr.length,pwOccurs_transport _ _ _ _ hrel hh⟩
  intro S tr ns hrun
  change inv S tr
  induction hrun with
  | nil => simp [inv]
  | step acts h hst ha hn ih => exact step _ _ _ _ acts hst ha ih
  | fresh acts x h hst ha hx hn ih => exact step _ _ _ _ acts hst ha ih

def pwGuessConstructors : List FunctionSymbol := [⟨"pair",2⟩,⟨"h",1⟩,⟨"senc",2⟩,⟨"revealSign",3⟩,⟨"pk",1⟩,⟨"union",2⟩,⟨"KDF",2⟩]
inductive pwGuessPath (n : String) (tr : List (List Fact)) : Term → Prop where
  | seed : pwGuessPath n tr (exN n)
  | construct {f : FunctionSymbol} {xs : List Term} {x : Term} :
      f ∈ pwGuessConstructors → x ∈ xs → pwGuessPath n tr x → pwGuessPath n tr (.app f xs)
  | exp {u v : Term} : pwGuessPath n tr u → (∃ j, pwOccurs tr j (kFact v)) → pwGuessPath n tr (exBin "exp" u v)
  | eq {u v : Term} : pwGuessPath n tr u → svrEq u v → pwGuessPath n tr v

theorem pwGuessPath_append : ∀ tr n t, pwGuessPath n tr t → ∀ suff, pwGuessPath n (tr ++ suff) t := by
  intro tr n t h
  induction h with
  | seed => exact fun _ => .seed
  | construct hf hm hp ih => exact fun suff => .construct hf hm (ih suff)
  | exp hp hk ih =>
    intro suff
    apply pwGuessPath.exp (ih suff)
    obtain ⟨j,acts,hget,hh⟩ := hk
    exact ⟨j,acts,by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1],hh⟩
  | eq hp he ih => exact fun suff => .eq (ih suff) he

def pwGuessFact (t u : Term) : Fact := exA "Bruteforce" true [t,u]
def pwGuessCase (r : Rule) (v : Var) (t : Term) : Prop :=
  t = .var v ∨
  (∃ (f : FunctionSymbol) (xs : List Term), t = .app f xs ∧ f ∈ pwGuessConstructors ∧ ∃ x ∈ xs, pwGuessFact (.var v) x ∈ r.prems) ∨
  ∃ (u w : Term), t = exBin "exp" u w ∧ pwGuessFact (.var v) u ∈ r.prems ∧ exA "In" false [w] ∈ r.prems

theorem pwGuessCase_sources : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"Bruteforce",true,2⟩ → ∃ (v : Var) (t : Term), g = pwGuessFact (.var v) t ∧ pwGuessCase r v t := by
  set_option maxHeartbeats 5000000 in
    intro r hr g hg he
    rcases hr with hp | hf
    · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
      · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        repeat' rcases h with h | h
        all_goals try subst r
        all_goals try (exfalso; exact (show ∀ f ∈ _, f.symbol ≠ ⟨"Bruteforce",true,2⟩ from by decide) g hg he)
        all_goals simp [rule_bruteforce_hg,rule_bruteforce_pair,rule_bruteforce_pair_left,rule_bruteforce_pair_right,rule_bruteforce_hash,rule_bruteforce_senc,rule_bruteforce_senc_left,rule_bruteforce_senc_right,rule_bruteforce_sign,rule_bruteforce_sign_left_mid,rule_bruteforce_sign_left_right,rule_bruteforce_sign_mid_right,rule_bruteforce_sign_left,rule_bruteforce_sign_mid,rule_bruteforce_sign_right,rule_bruteforce_pk,rule_bruteforce_concat,rule_bruteforce_concat_left,rule_bruteforce_concat_right,rule_bruteforce_mul,rule_bruteforce_kdf,rule_bruteforce_kdf_left,rule_bruteforce_kdf_right] at hg
        all_goals repeat' rcases hg with hg | hg
        all_goals try subst g
        all_goals refine ⟨_,_,rfl,?_⟩
        all_goals first
        | exact Or.inl rfl
        | (right; left; refine ⟨_,_,rfl,by decide,?_⟩; first | exact ⟨.var ⟨"x",.msg⟩,by decide,by decide⟩ | exact ⟨.var ⟨"y",.msg⟩,by decide,by decide⟩ | exact ⟨.var ⟨"m",.msg⟩,by decide,by decide⟩ | exact ⟨.var ⟨"r",.msg⟩,by decide,by decide⟩ | exact ⟨.var ⟨"k",.msg⟩,by decide,by decide⟩)
        | exact Or.inr (Or.inr ⟨_,_,rfl,by decide,by decide⟩)
      · simp [MD.out] at hg; subst g; contradiction
      · simp [MD.inn] at hg; subst g; contradiction
      · simp [MD.fresh] at hg; subst g; contradiction
      · simp [MD.pub] at hg; subst g; contradiction
      · simp [MD.fn] at hg; subst g; have hh : "K" = "Bruteforce" := congrArg FactSymbol.name he; contradiction
    · have heq : r = freshRule := hf
      subst r
      simp [freshRule] at hg
      subst g
      contradiction

theorem pwGuessPath_state : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) f → pwGuessPath n tr t := by
  let pred := fun (S : List Fact) (tr : List (List Fact)) => ∀ n t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) f → pwGuessPath n tr t
  have step : ∀ S ri U tr ns (acts : List Fact), Run thy.equations thy.sig thy.protocol S tr ns → pred S tr → LStep thy.equations thy.sig thy.protocol S ri U → pred U (tr ++ [acts]) := by
    intro S ri U tr ns acts hrun ih hst n t f hf he
    apply pwGuessPath_append tr n t _ [acts]
    obtain ⟨r,hr,σ,hσ,hEq,hp,hnext⟩ := pwStep_ground_spec S ri U hst
    rcases hnext f hf with ho | ⟨g,hg,heq⟩
    · exact ih n t f ho he
    · have hh := he.trans heq
      obtain ⟨v,u,rfl,hcase⟩ := pwGuessCase_sources r hr g hg hh.1.symm
      have hr' : List.Forall₂ svrEq [exN n,t] [σ v,u.subst σ] := hh.2
      simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at hr'
      apply pwGuessPath.eq _ hr'.2.symm
      have build : ∀ a, pwGuessFact (.var v) a ∈ r.prems → pwGuessPath n tr (a.subst σ) := by
        intro a hm
        obtain ⟨w,hw,heq⟩ := hp _ hm
        have ht : Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) (a.subst σ)) ((pwGuessFact (.var v) a).subst σ) := ⟨rfl,.cons hr'.1 (.cons (.refl _) .nil)⟩
        exact ih n _ w hw (ht.trans heq)
      rcases hcase with rfl | ⟨fn,xs,rfl,hfn,x,hx,hm⟩ | ⟨a,b,rfl,hm,hi⟩
      · exact pwGuessPath.eq .seed hr'.1
      · rw [Term.subst_app']
        exact pwGuessPath.construct hfn (List.mem_map_of_mem hx) (build x hm)
      · obtain ⟨w,hw,heq⟩ := hp _ hi
        exact pwGuessPath.exp (build a hm) (pwIn_state_action S tr ns hrun w hw (b.subst σ) heq)
  intro S tr ns hrun
  change pred S tr
  induction hrun with
  | nil => simp [pred]
  | step acts prev hst ha hn ih => exact step _ _ _ _ _ acts prev ih hst
  | fresh acts x prev hst ha hx hn ih => exact step _ _ _ _ _ acts prev ih hst

theorem pwGuessEvent_path : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i n t, pwOccurs tr i (exA "BruteforceAttack" false [exN n,t]) → pwGuessPath n (tr.take i) t := by
  intro S tr ns hrun i n t h
  obtain ⟨U,us,hr,_,_,u,hu,he⟩ := pwGuessEvent_prestate S tr ns hrun i n t h
  exact pwGuessPath_state U (tr.take i) us hr n t u hu he

def pwTaggedPair (a b : ExCarrier) : ExCarrier
  | 0 => (a 0).abs + (b 0).abs
  | i + 1 => exPair a b i
def pwTaggedFst (a : ExCarrier) : ExCarrier := fun i => a (2*i+1)
def pwTaggedSnd (a : ExCarrier) : ExCarrier := fun i => a (2*i+2)
def pwTaggedFn (f : FunctionSymbol) (xs : List ExCarrier) : ExCarrier :=
  match xs with
  | [a] => if f.name = "fst" then pwTaggedFst a else if f.name = "snd" then pwTaggedSnd a else if f.name = "getMessage" then pwTaggedFst a else if f.name = "h" ∨ f.name = "pk" then fun i => (a i).abs else exMFn' f xs
  | [a,b] => if f.name = "pair" ∨ f.name = "senc" then pwTaggedPair a b else if f.name = "sdec" then pwTaggedFst a else if f.name = "KDF" ∨ f.name = "union" then fun i => (a i).abs + (b i).abs else exMFn' f xs
  | [a,b,c] => if f.name = "revealSign" then pwTaggedPair a (pwTaggedPair b c) else exMFn' f xs
  | _ => exMFn' f xs
def pwTaggedModel (n : String) : Model := ⟨ExCarrier, pwMaskVal n true, pwTaggedFn⟩
def pwTaggedVal (n : String) (t : Term) : Rat := (pwTaggedModel n).eval (fun _ _ => 0) t 0

theorem pwTagged_sat : ∀ n, (pwTaggedModel n).Satisfies thy.equations := by
  intro n e he ρ
  let M : Model := ⟨ExCarrier, pwMaskVal n true, exMFn'⟩
  have ho := (pwModel_reconst M.const) e he ρ
  have fst : ∀ a b, pwTaggedFst (pwTaggedPair a b) = a := by
    intro a b
    funext i
    change exPair a b (2*i) = a i
    simp [exPair]
  have snd : ∀ a b, pwTaggedSnd (pwTaggedPair a b) = b := by
    intro a b
    funext i
    change exPair a b (2*i+1) = b i
    have hn : (2*i+1)/2 = i := by omega
    simp [exPair,hn]
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
  all_goals first | exact ho | exact fst _ _ | exact snd _ _ | rfl | (funext i; change (ρ ⟨"x.1",.msg⟩ i).abs + (ρ ⟨"x.2",.msg⟩ i).abs = _; rw [Rat.add_comm]; rfl) | (funext i; change ((ρ ⟨"x.1",.msg⟩ i).abs + (ρ ⟨"x.2",.msg⟩ i).abs).abs + (ρ ⟨"x.3",.msg⟩ i).abs = (ρ ⟨"x.1",.msg⟩ i).abs + ((ρ ⟨"x.2",.msg⟩ i).abs + (ρ ⟨"x.3",.msg⟩ i).abs).abs; rw [Rat.abs_of_nonneg (Rat.add_nonneg Rat.abs_nonneg Rat.abs_nonneg),Rat.abs_of_nonneg (Rat.add_nonneg Rat.abs_nonneg Rat.abs_nonneg),Rat.add_assoc])

def pwTagGuardFn (f : FunctionSymbol) (xs : List ExCarrier) : ExCarrier :=
  if f ∈ pwGuessConstructors ∧ f.arity ≠ xs.length then fun i => (xs.map (fun a => (a i).abs)).sum
  else pwTaggedFn f xs
def pwTagGuardModel (n : String) : Model := ⟨ExCarrier, pwMaskVal n true, pwTagGuardFn⟩
def pwTagGuardVal (n : String) (t : Term) : Rat := (pwTagGuardModel n).eval (fun _ _ => 0) t 0

theorem pwTagGuard_sat : ∀ n, (pwTagGuardModel n).Satisfies thy.equations := by
  intro n e he ρ
  have ho := pwTagged_sat n e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> exact ho

theorem pwRat_pos_add : ∀ x y : Rat, 0 < x → 0 ≤ y → 0 < x + y := by
  intro x y hx hy
  grind

theorem pwTagged_fn_positive : ∀ (f : FunctionSymbol) (xs : List ExCarrier) x, f ∈ pwGuessConstructors → f.arity = xs.length → x ∈ xs → 0 < x 0 → 0 < pwTaggedFn f xs 0 := by
  have posabs : ∀ x : Rat, 0 < x → 0 < x.abs := by intro x h; rwa [Rat.abs_of_nonneg (Rat.le_of_lt h)]
  have plus : ∀ x y : Rat, 0 < x → 0 < x.abs + y.abs := fun x y h => pwRat_pos_add _ _ (posabs x h) Rat.abs_nonneg
  intro f xs x hf hlen hx h
  simp only [pwGuessConstructors,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩ <;> simp at hlen
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals repeat' rcases hx with hx | hx
  all_goals simp [pwTaggedFn, pwTaggedPair] at *
  all_goals first | exact posabs _ h | exact plus _ _ h | (rw [Rat.add_comm]; exact plus _ _ h) | (rw [Rat.add_comm]; apply plus; first | exact plus _ _ h | (rw [Rat.add_comm]; exact plus _ _ h))

theorem pwTagGuard_fn_positive : ∀ (f : FunctionSymbol) (xs : List ExCarrier) x, f ∈ pwGuessConstructors → x ∈ xs → 0 < x 0 → 0 < pwTagGuardFn f xs 0 := by
  have sum : ∀ (xs : List ExCarrier) x, x ∈ xs → 0 < x 0 → 0 < (xs.map (fun a => (a 0).abs)).sum := by
    have nz : ∀ (xs : List ExCarrier), 0 ≤ (xs.map (fun a => (a 0).abs)).sum := by
      intro xs
      induction xs with
      | nil => decide
      | cons a as ih => exact Rat.add_nonneg Rat.abs_nonneg ih
    intro xs
    induction xs with
    | nil => simp
    | cons a as ih =>
      intro x hx h
      change 0 < (a 0).abs + (as.map (fun a => (a 0).abs)).sum
      rcases List.mem_cons.1 hx with rfl | hh
      · rw [Rat.abs_of_nonneg (Rat.le_of_lt h)]
        exact pwRat_pos_add _ _ h (nz as)
      · rw [Rat.add_comm]
        exact pwRat_pos_add _ _ (ih x hh h) Rat.abs_nonneg
  intro f xs x hf hx h
  unfold pwTagGuardFn
  by_cases hlen : f.arity = xs.length
  · rw [if_neg (fun q => q.2 hlen)]
    exact pwTagged_fn_positive f xs x hf hlen hx h
  · rw [if_pos ⟨hf,hlen⟩]
    exact sum xs x hx h

theorem pwGuessPath_tag_positive : ∀ n tr t, pwGuessPath n tr t → 0 < pwTagGuardVal n t := by
  intro n tr t h
  induction h with
  | seed =>
    change (0 : Rat) < (if true && decide (Const.fresh n = .fresh n) then 1 else 0)
    simpa using (by decide : (0 : Rat) < 1)
  | @construct f xs x hf hm hp ih =>
    let M := pwTagGuardModel n
    let ρ : Var → M.V := fun _ _ => 0
    have he : pwTagGuardVal n (.app f xs) = pwTagGuardFn f (xs.map (M.eval ρ)) 0 := congrFun (Model.eval_app M ρ f xs) 0
    rw [he]
    exact pwTagGuard_fn_positive f _ (M.eval ρ x) hf (List.mem_map_of_mem hm) ih
  | @exp u v _ _ ih =>
    change 0 < pwTagGuardVal n u * exPos (pwTagGuardVal n v)
    exact Rat.mul_pos ih (ex_pos _)
  | eq hp he ih =>
    have hh : pwTagGuardVal n _ = pwTagGuardVal n _ := congrFun (Model.eval_sound (pwTagGuard_sat n) (fun _ _ => (0 : Rat)) he) 0
    rwa [← hh]

theorem pwGuessPath_not_other_name : ∀ n m tr t, n ≠ m → pwGuessPath n tr t → ¬ svrEq t (exN m) := by
  intro n m tr t hn ht he
  have hp := pwGuessPath_tag_positive n tr (exN m) (.eq ht he)
  change (0 : Rat) < pwMaskVal n true (.fresh m) 0 at hp
  simp [pwMaskVal,Ne.symm hn] at hp

theorem pwAligned_origin_step : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i f, pwOccurs tr i f → ∃ (U V : List Fact) (vs ws : List Term) (ri : Rule) (acts : List Fact), Run thy.equations thy.sig thy.protocol U (tr.take i) vs ∧ LStep thy.equations thy.sig thy.protocol U ri V ∧ ri.acts = (acts : Multiset Fact) ∧ pwOccurs [acts] 0 f ∧ ((∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) ∧ ws = vs ∨ ∃ x, NewFresh (U : Multiset Fact) (V : Multiset Fact) x ∧ x ∉ vs ∧ ws = x :: vs) ∧ pwExtends V (tr.take i ++ [acts]) ws S tr ns := by
  have last : ∀ tr (acts : List Fact) i f, ¬ i < tr.length → pwOccurs (tr ++ [acts]) i f → i = tr.length ∧ pwOccurs [acts] 0 f := by
    intro tr acts i f hn ⟨as,has,hh⟩
    have hil := (List.getElem?_eq_some_iff.1 has).1
    simp at hil
    have hi : i = tr.length := by omega
    subst i
    rw [List.getElem?_append_right (by omega)] at has
    exact ⟨rfl,as,by simpa using has,hh⟩
  intro S tr ns h
  induction h with
  | nil => simp [pwOccurs]
  | @step S tr ns ri T acts prev hst ha hn ih =>
    intro i f ho
    by_cases hi : i < tr.length
    · obtain ⟨U,V,vs,ws,r,a,hprev,hstep,ha',hact,hfr,hext⟩ := ih i f ((pwOccurs_append_left tr [acts] i _ hi).1 ho)
      rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
      exact ⟨U,V,vs,ws,r,a,hprev,hstep,ha',hact,hfr,pwExtends.step acts hext hst ha hn⟩
    · obtain ⟨rfl,hnew⟩ := last tr acts i _ hi ho
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact ⟨S,T,ns,ns,ri,acts,prev,hst,ha,hnew,.inl ⟨hn,rfl⟩,.same⟩
  | @fresh S tr ns ri T acts x prev hst ha hx hn ih =>
    intro i f ho
    by_cases hi : i < tr.length
    · obtain ⟨U,V,vs,ws,r,a,hprev,hstep,ha',hact,hfr,hext⟩ := ih i f ((pwOccurs_append_left tr [acts] i _ hi).1 ho)
      rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
      exact ⟨U,V,vs,ws,r,a,hprev,hstep,ha',hact,hfr,pwExtends.fresh acts x hext hst ha hx hn⟩
    · obtain ⟨rfl,hnew⟩ := last tr acts i _ hi ho
      rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      exact ⟨S,T,ns,x :: ns,ri,acts,prev,hst,ha,hnew,.inr ⟨x,hx,hn,rfl⟩,.same⟩

theorem pwGuessPath_candidate_value : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i n t, pwOccurs tr i (exA "BruteforceAttack" false [exN n,t]) → ∃ (r : Rule) (σ : Subst) (g : Fact) (j : Nat) (u : Term), j < i ∧ (r = rule_client_register ∨ r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ g.symbol = ⟨"BruteforceCandidate",true,1⟩ ∧ (g.subst σ).args = [u] ∧ pwGuessPath n (tr.take i) u ∧ 0 < pwTagGuardVal n u ∧ ∀ a ∈ r.acts, pwOccurs tr j (a.subst σ) := by
  intro S tr ns hrun i n t h
  obtain ⟨r,σ,g,j,hji,hr,hσ,hg,he,ha⟩ := pwGuessEvent_candidate_origin S tr ns hrun i n t h
  have hsym : g.symbol = ⟨"BruteforceCandidate",true,1⟩ := he.1.symm
  have hlist : List.Forall₂ svrEq [t] (g.subst σ).args := he.2
  cases hargs : (g.subst σ).args with
  | nil => rw [hargs] at hlist; cases hlist
  | cons u us =>
    rw [hargs] at hlist
    cases us with
    | nil =>
      have heq : svrEq t u := (Forall2.cons_iff _).1 hlist |>.1
      have ht : pwGuessPath n (tr.take i) u := .eq (pwGuessEvent_path S tr ns hrun i n t h) heq
      exact ⟨r,σ,g,j,u,hji,hr,hσ,hg,hsym,hargs,ht,pwGuessPath_tag_positive n _ u ht,ha⟩
    | cons v vs =>
      have hbad := (Forall2.cons_iff _).1 hlist |>.2
      cases hbad

theorem pwFirstGuess_prefix : ∀ S tr ns n, Run thy.equations thy.sig thy.protocol S tr ns → (∃ j t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t])) → ∃ (j : Nat) (t : Term) (U : List Fact) (us : List Term), pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) ∧ Run thy.equations thy.sig thy.protocol U (tr.take j) us ∧ (∀ k v, ¬ pwOccurs (tr.take j) k (exA "BruteforceAttack" false [exN n,v])) ∧ (∃ f ∈ U, Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) f) := by
  classical
  intro S tr ns n hrun he
  let P := fun j => ∃ t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t])
  have minw : ∀ j, P j → ∃ k, P k ∧ ∀ l < k, ¬ P l := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      by_cases h : ∃ k < j, P k
      · obtain ⟨k,hk,hp⟩ := h
        exact ih k hk hp
      · exact ⟨j,hj,fun k hk hp => h ⟨k,hk,hp⟩⟩
  obtain ⟨j,hj⟩ := he
  obtain ⟨k,⟨t,ht⟩,hn⟩ := minw j hj
  obtain ⟨U,us,hr,_,_,hbf⟩ := pwGuessEvent_prestate S tr ns hrun k n t ht
  refine ⟨k,t,U,us,ht,hr,?_,hbf⟩
  intro l v ⟨as,has,hf⟩
  have hlt := (List.getElem?_eq_some_iff.1 has).1
  simp only [List.length_take] at hlt
  have hlk : l < k := lt_of_lt_of_le hlt (Nat.min_le_left ..)
  exact hn l hlk ⟨v,as,by simpa [List.getElem?_take,hlk] using has,hf⟩

theorem pwPrequantum_send_requires_guess : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n i j, pwOccurs tr i (pwFact (exN n) (exN n)) → pwOccurs tr j (kFact (exN n)) → (∀ k < j, ¬ pwOccurs tr k pwPQ) → ∃ k < j, ∃ t, pwOccurs tr k (exA "BruteforceAttack" false [exN n,t]) ∧ pwGuessPath n (tr.take k) t := by
  intro S tr ns hrun n i j hreg hk hpq
  obtain ⟨U,us,hu,hx,f,hf,he⟩ := pwK_aligned_prestate S tr ns hrun j _ hk
  have hbefore : ∀ k, (∃ acts, (tr.take j)[k]? = some acts) → k < j := by
    intro k ⟨as,has⟩
    have h := (List.getElem?_eq_some_iff.1 has).1
    simp only [List.length_take] at h
    exact lt_of_lt_of_le h (Nat.min_le_left ..)
  have hno : ∀ k, ¬ pwOccurs (tr.take j) k pwPQ := by
    intro k ⟨as,has,hr⟩
    have hkj := hbefore k ⟨as,has⟩
    exact hpq k hkj ⟨as,by simpa [List.getElem?_take,hkj] using has,hr⟩
  obtain ⟨k,t,as,has,hr⟩ := pwPrequantum_knowledge_requires_guess U (tr.take j) us hu S tr ns hx n i hreg hno ⟨f,hf,he⟩
  have hkj := hbefore k ⟨as,has⟩
  have hocc : pwOccurs tr k (exA "BruteforceAttack" false [exN n,t]) := ⟨as,by simpa [List.getElem?_take,hkj] using has,hr⟩
  exact ⟨k,hkj,t,hocc,pwGuessEvent_path S tr ns hrun k n t hocc⟩

theorem pwPhase1_guess_requires_target_argument : ∀ n tr (σ : Subst) g t, σ.valuation thy.sig → g ∈ rule_client_reconstruct_phase1.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) → pwGuessPath n tr t → σ ⟨"pw",.fresh⟩ = exN n ∨ σ ⟨"b",.fresh⟩ = exN n := by
  intro n tr σ g t hσ hg he hpath
  have hsym : g.symbol = (⟨"BruteforceCandidate",true,1⟩ : FactSymbol) := he.1.symm
  simp [rule_client_reconstruct_phase1] at hg
  repeat' rcases hg with hg | hg
  all_goals try (exfalso; exact (show _ ≠ _ from by decide) hsym)
  have heq : svrEq t (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (σ ⟨"b",.fresh⟩)) := (Forall2.cons_iff _).1 he.2 |>.1
  have hpos := pwGuessPath_tag_positive n tr _ (.eq hpath heq)
  left
  obtain ⟨p,hp⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  by_contra hn
  rw [hp] at hn hpos
  have hne : p ≠ n := fun h => hn (congrArg exN h)
  change (0 : Rat) < (pwMaskVal n true (.fresh p) 0).abs * exPos (pwTagGuardVal n (σ ⟨"b",.fresh⟩)) at hpos
  simp [pwMaskVal,hne] at hpos

theorem pwPhase1_guess_same_password : ∀ n tr (σ : Subst) g t, σ.valuation thy.sig → g ∈ rule_client_reconstruct_phase1.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) → pwGuessPath n tr t → σ ⟨"pw",.fresh⟩ = exN n := by
  intro n tr σ g t hσ hg he hpath
  have hsym : g.symbol = (⟨"BruteforceCandidate",true,1⟩ : FactSymbol) := he.1.symm
  simp [rule_client_reconstruct_phase1] at hg
  repeat' rcases hg with hg | hg
  all_goals try (exfalso; exact (show _ ≠ _ from by decide) hsym)
  have heq : svrEq t (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (σ ⟨"b",.fresh⟩)) := (Forall2.cons_iff _).1 he.2 |>.1
  have hpos := pwGuessPath_tag_positive n tr _ (.eq hpath heq)
  obtain ⟨p,hp⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  by_contra hn
  rw [hp] at hn hpos
  have hne : p ≠ n := fun h => hn (congrArg exN h)
  change (0 : Rat) < (pwMaskVal n true (.fresh p) 0).abs * exPos (pwTagGuardVal n (σ ⟨"b",.fresh⟩)) at hpos
  simp [pwMaskVal,hne] at hpos

theorem pwMask_blinded_password : ∀ n p b, pwMaskTerm n (exBin "exp" (exUn "h" p) b) := by
  intro n p b
  change (fun i => (0 : Rat) * exPos (((pwMaskModel n false).eval (fun _ _ => 0) b) i)) = (fun i => (0 : Rat) * exPos (((pwMaskModel n true).eval (fun _ _ => 0) b) i))
  funext i
  simp [Rat.zero_mul]

theorem pwGuessPath_tag_nonzero : ∀ n tr t u, pwGuessPath n tr t → svrEq t u → pwTagGuardVal n u ≠ 0 := by
  intro n tr t u hp he hz
  have hh := pwGuessPath_tag_positive n tr u (.eq hp he)
  rw [hz] at hh
  exact (by decide : ¬ (0 : Rat) < 0) hh

theorem pwTagFresh_zero : ∀ n (σ : Subst) (v : Var), σ.valuation thy.sig → v.sort = .fresh → σ v ≠ exN n → pwTagGuardVal n (σ v) = 0 := by
  intro n σ v hσ hsort hn
  obtain ⟨m,hm⟩ := pwFresh_val σ hσ v hsort
  have hm' : m ≠ n := fun he => hn (hm.trans (congrArg exN he))
  rw [hm]
  change pwMaskVal n true (.fresh m) 0 = 0
  simp [pwMaskVal,hm']

theorem pwAligned_client_secret_not_password : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ T full ms, pwExtends S tr ns T full ms → ∀ n i, pwOccurs full i (pwFact (exN n) (exN n)) → ∀ f ∈ S, ∀ c p, ¬ Fact.EqE thy.equations thy.sig (pwClient0 c p (exN n)) f := by
  intro S tr ns hrun
  induction hrun with
  | nil => simp
  | @step S tr ns ri U acts prev hst ha hn ih =>
    intro T full ms hx n i hreg f hf c p he
    have hx' := pwExtends_trans S tr ns U (tr ++ [acts]) ns T full ms (pwExtends.step acts pwExtends.same hst ha hn) hx
    obtain ⟨r,hr,σ,hσ,hEq,_,hnext⟩ := pwStep_ground_spec S ri U hst
    rcases hnext f hf with ho | ⟨g,hg,hfg⟩
    · exact ih T full ms hx' n i hreg f ho c p he
    · have hh := he.trans hfg
      have src := pwClient0_source r hr g hg hh.1.symm
      subst r
      have hno := pwInit_secret_not_registered_pw S tr ns ri U acts σ n T full ms i prev hst ha hEq hσ hx hn hreg
      simp [rule_client_initialise] at hg
      rcases hg with rfl | rfl
      · have hargs : List.Forall₂ svrEq [c,p,exN n] [σ ⟨"cid",.pub⟩,σ ⟨"pw",.fresh⟩,σ ⟨"secret",.fresh⟩] := hh.2
        simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
        obtain ⟨m,hm⟩ := pwFresh_val σ hσ ⟨"secret",.fresh⟩ rfl
        have hsm := hargs.2.2
        rw [hm] at hsm
        exact hno (hm.trans (congrArg Term.const (pwConst_inj _ _ hsm).symm))
      · have hbad : "Client_0" = "HumanGenerated" := congrArg FactSymbol.name hh.1
        contradiction
  | @fresh S tr ns ri U acts x prev hst ha hfresh hns ih =>
    intro T full ms hx n i hreg f hf c p he
    have hx' := pwExtends_trans S tr ns U (tr ++ [acts]) (x :: ns) T full ms (pwExtends.fresh acts x pwExtends.same hst ha hfresh hns) hx
    rcases hst.mem_succ hf with ho | hc
    · exact ih T full ms hx' n i hreg f ho c p he
    · rcases pwStep_protocol_or_fresh S ri U hst with hp | ⟨m,hr⟩
      · exact hst.not_newFresh hp x hfresh
      · rw [hr] at hc
        have hfe : f = frFact (exN m) := Multiset.mem_singleton.1 hc
        subst f
        have hbad : "Client_0" = "Fr" := congrArg FactSymbol.name he.1
        contradiction

def pwDualFn (f : FunctionSymbol) (xs : List (ExCarrier × ExCarrier)) : ExCarrier × ExCarrier :=
  (exMFn' f (xs.map Prod.fst),
    if f = ⟨"exp",2⟩ then
      match xs with
      | [a,b] => fun i => a.2 i * exPos (b.1 i)
      | _ => pwTaggedFn f (xs.map Prod.snd)
    else pwTaggedFn f (xs.map Prod.snd))
def pwDualModel (n b : String) (flip : Bool) : Model :=
  ⟨ExCarrier × ExCarrier, fun c => (pwMaskVal b flip c, pwMaskVal n true c), pwDualFn⟩
def pwDualTag (n b : String) (flip : Bool) (t : Term) : Rat :=
  ((pwDualModel n b flip).eval (fun _ => (fun _ => 0, fun _ => 0)) t).2 0

theorem pwDual_fst : ∀ n b flip (ρ : Var → (pwDualModel n b flip).V) t, ((pwDualModel n b flip).eval ρ t).1 = (pwMaskModel b flip).eval (fun v => (ρ v).1) t := by
  intro n b flip ρ t
  refine Term.rec (motive_1 := fun t => ((pwDualModel n b flip).eval ρ t).1 = (pwMaskModel b flip).eval (fun v => (ρ v).1) t) (motive_2 := fun ts => (ts.map ((pwDualModel n b flip).eval ρ)).map Prod.fst = ts.map ((pwMaskModel b flip).eval (fun v => (ρ v).1))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih
    exact (congrArg (exMFn' f) ((congrArg (List.map Prod.fst) (Model.evalList_eq_map (pwDualModel n b flip) ρ ts)).trans (ih.trans (Model.evalList_eq_map (pwMaskModel b flip) (fun v => (ρ v).1) ts).symm)))
  · rfl
  · intro a as ha hs; change ((pwDualModel n b flip).eval ρ a).1 :: _ = _; rw [ha, hs]; rfl

theorem pwDual_sat : ∀ n b flip, (pwDualModel n b flip).Satisfies thy.equations := by
  intro n b flip e he ρ
  have ht := pwTagged_sat n e he (fun v => (ρ v).2)
  apply Prod.ext
  · rw [pwDual_fst,pwDual_fst]; exact pwModel_reconst (pwMaskVal b flip) e he _
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
    all_goals try exact ht
    · funext i
      change (ρ ⟨"x.1",.msg⟩).2 i * exPos ((ρ ⟨"x.2",.msg⟩).1 i) * exPos ((ρ ⟨"x.3",.msg⟩).1 i) = (ρ ⟨"x.1",.msg⟩).2 i * exPos (exSigned (exPos ((ρ ⟨"x.2",.msg⟩).1 i) * exPos ((ρ ⟨"x.3",.msg⟩).1 i)))
      rw [ex_pos_signed (Rat.mul_pos (ex_pos _) (ex_pos _)),Rat.mul_assoc]
    · funext i
      change (0 : Rat) * exPos ((ρ ⟨"x.1",.msg⟩).1 i) = 0
      exact Rat.zero_mul _
    · funext i
      change (ρ ⟨"x",.msg⟩).2 i * exPos (exSigned (exPos ((ρ ⟨"y",.msg⟩).1 i) + exPos ((ρ ⟨"z",.msg⟩).1 i))) = (ρ ⟨"x",.msg⟩).2 i * exPos ((ρ ⟨"y",.msg⟩).1 i) + (ρ ⟨"x",.msg⟩).2 i * exPos ((ρ ⟨"z",.msg⟩).1 i)
      rw [ex_pos_signed (pwRat_pos_add _ _ (ex_pos _) (Rat.le_of_lt (ex_pos _))),Rat.mul_add]
    · funext i
      change ((ρ ⟨"x",.msg⟩).2 i + (ρ ⟨"y",.msg⟩).2 i) * exPos ((ρ ⟨"z",.msg⟩).1 i) = (ρ ⟨"x",.msg⟩).2 i * exPos ((ρ ⟨"z",.msg⟩).1 i) + (ρ ⟨"y",.msg⟩).2 i * exPos ((ρ ⟨"z",.msg⟩).1 i)
      exact Rat.add_mul ..

def pwShapePair (a b : ExCarrier) : ExCarrier
  | 0 => 0
  | i + 1 => exPair a b i
def pwShapeFn (f : FunctionSymbol) (xs : List ExCarrier) : ExCarrier :=
  match xs with
  | [a] => if f.name = "fst" then pwTaggedFst a else if f.name = "snd" then pwTaggedSnd a else if f.name = "getMessage" then pwTaggedFst a else if f.name = "h" then fun _ => 1 else exMFn' f xs
  | [a,b] => if f.name = "pair" ∨ f.name = "senc" then pwShapePair a b else if f.name = "sdec" then pwTaggedFst a else if f.name = "union" then fun _ => 0 else exMFn' f xs
  | [a,b,c] => if f.name = "revealSign" then pwShapePair a (pwShapePair b c) else exMFn' f xs
  | _ => exMFn' f xs
def pwShapeDualFn (f : FunctionSymbol) (xs : List (ExCarrier × ExCarrier)) : ExCarrier × ExCarrier :=
  (exMFn' f (xs.map Prod.fst),
    if f = ⟨"exp",2⟩ then
      match xs with
      | [a,b] => fun i => a.2 i * exPos (b.1 i)
      | _ => pwShapeFn f (xs.map Prod.snd)
    else pwShapeFn f (xs.map Prod.snd))
def pwShapeModel (b : String) (flip : Bool) : Model :=
  ⟨ExCarrier × ExCarrier, fun c => (pwMaskVal b flip c, fun _ => 0), pwShapeDualFn⟩
def pwShapeVal (b : String) (flip : Bool) (t : Term) : Rat :=
  ((pwShapeModel b flip).eval (fun _ => (fun _ => 0, fun _ => 0)) t).2 0

theorem pwShape_aux_sat : ∀ b flip, (Model.mk ExCarrier (pwMaskVal b flip) pwShapeFn).Satisfies thy.equations := by
  intro b flip e he ρ
  have ho := pwModel_reconst (pwMaskVal b flip) e he ρ
  have fst : ∀ a c, pwTaggedFst (pwShapePair a c) = a := by
    intro a c
    funext i
    change exPair a c (2*i) = a i
    simp [exPair]
  have snd : ∀ a c, pwTaggedSnd (pwShapePair a c) = c := by
    intro a c
    funext i
    change exPair a c (2*i+1) = c i
    have hn : (2*i+1)/2 = i := by omega
    simp [exPair,hn]
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
  all_goals first | exact ho | exact fst _ _ | exact snd _ _ | rfl

theorem pwShape_fst : ∀ b flip (ρ : Var → (pwShapeModel b flip).V) t, ((pwShapeModel b flip).eval ρ t).1 = (pwMaskModel b flip).eval (fun v => (ρ v).1) t := by
  intro b flip ρ t
  refine Term.rec (motive_1 := fun t => ((pwShapeModel b flip).eval ρ t).1 = (pwMaskModel b flip).eval (fun v => (ρ v).1) t) (motive_2 := fun ts => (ts.map ((pwShapeModel b flip).eval ρ)).map Prod.fst = ts.map ((pwMaskModel b flip).eval (fun v => (ρ v).1))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih
    exact (congrArg (exMFn' f) ((congrArg (List.map Prod.fst) (Model.evalList_eq_map (pwShapeModel b flip) ρ ts)).trans (ih.trans (Model.evalList_eq_map (pwMaskModel b flip) (fun v => (ρ v).1) ts).symm)))
  · rfl
  · intro a as ha hs; change ((pwShapeModel b flip).eval ρ a).1 :: _ = _; rw [ha, hs]; rfl

theorem pwShape_sat : ∀ b flip, (pwShapeModel b flip).Satisfies thy.equations := by
  intro b flip e he ρ
  have ht := pwShape_aux_sat b flip e he (fun v => (ρ v).2)
  apply Prod.ext
  · rw [pwShape_fst,pwShape_fst]; exact pwModel_reconst (pwMaskVal b flip) e he _
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
    all_goals try exact ht
    · funext i
      change (ρ ⟨"x.1",.msg⟩).2 i * exPos ((ρ ⟨"x.2",.msg⟩).1 i) * exPos ((ρ ⟨"x.3",.msg⟩).1 i) = (ρ ⟨"x.1",.msg⟩).2 i * exPos (exSigned (exPos ((ρ ⟨"x.2",.msg⟩).1 i) * exPos ((ρ ⟨"x.3",.msg⟩).1 i)))
      rw [ex_pos_signed (Rat.mul_pos (ex_pos _) (ex_pos _)),Rat.mul_assoc]
    · funext i
      change (0 : Rat) * exPos ((ρ ⟨"x.1",.msg⟩).1 i) = 0
      exact Rat.zero_mul _
    · funext i
      change (ρ ⟨"x",.msg⟩).2 i * exPos (exSigned (exPos ((ρ ⟨"y",.msg⟩).1 i) + exPos ((ρ ⟨"z",.msg⟩).1 i))) = (ρ ⟨"x",.msg⟩).2 i * exPos ((ρ ⟨"y",.msg⟩).1 i) + (ρ ⟨"x",.msg⟩).2 i * exPos ((ρ ⟨"z",.msg⟩).1 i)
      rw [ex_pos_signed (pwRat_pos_add _ _ (ex_pos _) (Rat.le_of_lt (ex_pos _))),Rat.mul_add]
    · funext i
      change ((ρ ⟨"x",.msg⟩).2 i + (ρ ⟨"y",.msg⟩).2 i) * exPos ((ρ ⟨"z",.msg⟩).1 i) = (ρ ⟨"x",.msg⟩).2 i * exPos ((ρ ⟨"z",.msg⟩).1 i) + (ρ ⟨"y",.msg⟩).2 i * exPos ((ρ ⟨"z",.msg⟩).1 i)
      exact Rat.add_mul ..

theorem pwShape_construct_const : ∀ (f : FunctionSymbol) (xs ys : List (ExCarrier × ExCarrier)), f ∈ pwGuessConstructors → xs.length = ys.length → (pwShapeDualFn f xs).2 0 = (pwShapeDualFn f ys).2 0 := by
  intro f xs ys hf hlen
  simp only [pwGuessConstructors,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩ <;>
    rcases ys with _ | ⟨e,_ | ⟨g,_ | ⟨h,_ | ⟨i,is⟩⟩⟩⟩ <;> simp at hlen <;> rfl

theorem pwGuessPath_shape_masked : ∀ b n tr t, (∀ j v, pwOccurs tr j (kFact v) → pwMaskTerm b v) → pwGuessPath n tr t → pwShapeVal b false t = pwShapeVal b true t := by
  intro b n tr t hs hp
  induction hp with
  | seed => rfl
  | @construct f xs x hf hm hp ih =>
    let M (flip : Bool) := pwShapeModel b flip
    let z (flip : Bool) : Var → (M flip).V := fun _ => (fun _ => 0, fun _ => 0)
    have ev (flip : Bool) : pwShapeVal b flip (.app f xs) = (pwShapeDualFn f (xs.map ((M flip).eval (z flip)))).2 0 := congrArg (fun a : ExCarrier × ExCarrier => a.2 0) (Model.eval_app (M flip) (z flip) f xs)
    rw [ev false,ev true]
    exact pwShape_construct_const f _ _ hf ((List.length_map _).trans (List.length_map _).symm)
  | @exp u v hp hk ih =>
    obtain ⟨j,hj⟩ := hk
    let M (flip : Bool) := pwShapeModel b flip
    let z (flip : Bool) : Var → (M flip).V := fun _ => (fun _ => 0, fun _ => 0)
    change pwShapeVal b false u * exPos (((M false).eval (z false) v).1 0) = pwShapeVal b true u * exPos (((M true).eval (z true) v).1 0)
    rw [ih]
    have vv (flip : Bool) := pwShape_fst b flip (z flip) v
    exact congrArg (fun h : ExCarrier => pwShapeVal b true u * exPos (h 0)) ((vv false).trans ((hs j v hj).trans (vv true).symm))
  | @eq u v hp he ih =>
    have h (flip : Bool) : pwShapeVal b flip u = pwShapeVal b flip v := congrArg (fun a : ExCarrier × ExCarrier => a.2 0) (Model.eval_sound (pwShape_sat b flip) (fun _ => (fun _ => 0, fun _ => 0)) he)
    exact (h false).symm.trans (ih.trans (h true))

theorem pwGuessPath_blind_requires_unmasked_send : ∀ n b tr p, pwGuessPath n tr (exBin "exp" (exUn "h" p) (exN b)) → ∃ j v, pwOccurs tr j (kFact v) ∧ ¬ pwMaskTerm b v := by
  intro n b tr p hp
  by_contra! hn
  have hh := pwGuessPath_shape_masked b n tr _ hn hp
  change (1 : Rat) * exPos (pwMaskVal b false (.fresh b) 0) = 1 * exPos (pwMaskVal b true (.fresh b) 0) at hh
  simp [pwMaskVal] at hh
  have hp' := congrArg exSigned hh
  rw [ex_signed_pos,ex_signed_pos] at hp'
  exact (by decide : (0 : Rat) ≠ 1) hp'

theorem pwPhase1_guess_requires_blind_dependent_traffic : ∀ n tr (σ : Subst) g t, σ.valuation thy.sig → g ∈ rule_client_reconstruct_phase1.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) → pwGuessPath n tr t → ∃ b j v, σ ⟨"b",.fresh⟩ = exN b ∧ pwOccurs tr j (kFact v) ∧ ¬ pwMaskTerm b v := by
  intro n tr σ g t hσ hg he hpath
  have hsym : g.symbol = (⟨"BruteforceCandidate",true,1⟩ : FactSymbol) := he.1.symm
  simp [rule_client_reconstruct_phase1] at hg
  repeat' rcases hg with hg | hg
  all_goals try (exfalso; exact (show _ ≠ _ from by decide) hsym)
  have heq : svrEq t (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (σ ⟨"b",.fresh⟩)) := (Forall2.cons_iff _).1 he.2 |>.1
  obtain ⟨b,hb⟩ := pwFresh_val σ hσ ⟨"b",.fresh⟩ rfl
  rw [hb] at heq
  obtain ⟨j,v,hj,hv⟩ := pwGuessPath_blind_requires_unmasked_send n b tr _ (.eq hpath heq)
  exact ⟨b,j,v,hb,hj,hv⟩

theorem pwShape_constructor_zero_or_one : ∀ (f : FunctionSymbol) (xs : List (ExCarrier × ExCarrier)), f ∈ pwGuessConstructors → (pwShapeDualFn f xs).2 0 = 0 ∨ (pwShapeDualFn f xs).2 0 = 1 := by
  intro f xs hf
  simp only [pwGuessConstructors,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl

def pwShapeScalar (b : String) (flip : Bool) (t : Term) : Rat := exPos ((pwMaskModel b flip).eval (fun _ _ => 0) t 0)

theorem pwGuessPath_shape_products : ∀ n tr t, pwGuessPath n tr t → (∀ b flip, pwShapeVal b flip t = 0) ∨ ∃ (vs : List Term), (∀ v ∈ vs, ∃ j, pwOccurs tr j (kFact v)) ∧ ∀ b flip, pwShapeVal b flip t = (vs.map (pwShapeScalar b flip)).prod := by
  intro n tr t h
  induction h with
  | seed => exact .inl fun _ _ => rfl
  | @construct f xs x hf hm hp ih =>
    let ev (b : String) (flip : Bool) := xs.map (fun u => (pwShapeModel b flip).eval (fun _ => (fun _ => 0,fun _ => 0)) u)
    have spec : ∀ b flip, pwShapeVal b flip (.app f xs) = (pwShapeDualFn f (ev b flip)).2 0 := by
      intro b flip
      exact congrArg (fun a : ExCarrier × ExCarrier => a.2 0) (Model.eval_app (pwShapeModel b flip) _ f xs)
    have same : ∀ b flip, pwShapeVal b flip (.app f xs) = (pwShapeDualFn f (ev "" false)).2 0 := by
      intro b flip
      rw [spec]
      exact pwShape_construct_const f _ _ hf ((List.length_map _).trans (List.length_map _).symm)
    rcases pwShape_constructor_zero_or_one f (ev "" false) hf with h0 | h1
    · exact .inl (fun b flip => (same b flip).trans h0)
    · exact .inr ⟨[],by simp,fun b flip => (same b flip).trans h1⟩
  | @exp u v hp hk ih =>
    have eval : ∀ b flip, pwShapeVal b flip (exBin "exp" u v) = pwShapeVal b flip u * pwShapeScalar b flip v := by
      intro b flip
      let z : Var → (pwShapeModel b flip).V := fun _ => (fun _ => 0,fun _ => 0)
      change pwShapeVal b flip u * exPos (((pwShapeModel b flip).eval z v).1 0) = _
      exact congrArg (fun a : ExCarrier => pwShapeVal b flip u * exPos (a 0)) (pwShape_fst b flip z v)
    rcases ih with h | ⟨vs,hl,hh⟩
    · exact .inl (fun b flip => by rw [eval,h,Rat.zero_mul])
    · right
      refine ⟨v :: vs,?_,?_⟩
      · intro w hw
        exact (List.mem_cons.1 hw).elim (fun h => h.symm ▸ hk) (hl w)
      · intro b flip
        rw [eval,hh]
        exact Rat.mul_comm _ _
  | @eq u v hp he ih =>
    have eqv : ∀ b flip, pwShapeVal b flip u = pwShapeVal b flip v := by
      intro b flip
      exact congrArg (fun a : ExCarrier × ExCarrier => a.2 0) (Model.eval_sound (pwShape_sat b flip) (fun _ => (fun _ => 0,fun _ => 0)) he)
    rcases ih with h | ⟨vs,hm,hh⟩
    · exact .inl (fun b flip => (eqv b flip).symm.trans (h b flip))
    · exact .inr ⟨vs,hm,fun b flip => (eqv b flip).symm.trans (hh b flip)⟩

theorem pwGuessPath_exp_hash_factors : ∀ n tr p z, pwGuessPath n tr (exBin "exp" (exUn "h" p) z) → ∃ (vs : List Term), (∀ v ∈ vs, ∃ j, pwOccurs tr j (kFact v)) ∧ ∀ b flip, pwShapeScalar b flip z = (vs.map (pwShapeScalar b flip)).prod := by
  intro n tr p z hp
  have ev : ∀ b flip, pwShapeVal b flip (exBin "exp" (exUn "h" p) z) = pwShapeScalar b flip z := by
    intro b flip
    let val : Var → (pwShapeModel b flip).V := fun _ => (fun _ => 0,fun _ => 0)
    change (1 : Rat) * exPos (((pwShapeModel b flip).eval val z).1 0) = _
    rw [Rat.one_mul]
    exact congrArg (fun a : ExCarrier => exPos (a 0)) (pwShape_fst b flip val z)
  rcases pwGuessPath_shape_products n tr _ hp with h | ⟨vs,hm,hh⟩
  · have h0 := (ev "" false).symm.trans (h "" false)
    have hp' : 0 < pwShapeScalar "" false z := ex_pos _
    rw [h0] at hp'
    exact False.elim ((by decide : ¬ (0 : Rat) < 0) hp')
  · exact ⟨vs,hm,fun b flip => (ev b flip).symm.trans (hh b flip)⟩

theorem pwBlindAct_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"BlindingFactor",false,1⟩ → r = rule_client_reconstruct_phase1 := by
  intro r hr g hg hs
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    repeat' rcases hp with hp | hp
    all_goals try subst r
    all_goals first | rfl | (exfalso; apply (show ∀ a ∈ _, a.symbol ≠ ⟨"BlindingFactor", false, 1⟩ from by decide) g hg hs)
  · simp [MD.out] at hg
  · simp [MD.inn] at hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

def pwBlindFact (b : Term) : Fact := exA "BlindingFactor" false [b]

theorem pwBlind_step_consumes : ∀ S tr ns ri T (acts : List Fact) n, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri T → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 (pwBlindFact (exN n)) → frFact (exN n) ∈ S ∧ pwNameSpent T ns n ∧ ri.name = rule_client_reconstruct_phase1.name := by
  intro S tr ns ri T acts n hrun hst ha ⟨as,has,a,hma,he⟩
  have hsame : as = acts := by simpa using has.symm
  subst as
  obtain ⟨r,hr,σ,hσ,hEq,hpre,_⟩ := pwStep_ground_spec S ri T hst
  have hma' : a ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hma
  obtain ⟨b,hb,hab⟩ := hEq.2.2.1.mem hma'
  change b ∈ r.acts.map (Fact.subst σ) at hb
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hb
  have hr' : r ∈ thy.protocol := by
    rcases hr with hp | hf
    · exact hp
    · have h0 : r = freshRule := hf
      subst r
      simpa [freshRule] using hg
  have hrel := he.trans hab
  have hsrc := pwBlindAct_source r hr' g hg hrel.1.symm
  subst r
  have hs : g.symbol.name = "BlindingFactor" := congrArg FactSymbol.name hrel.1.symm
  simp [rule_client_reconstruct_phase1] at hg
  repeat' rcases hg with hg|hg
  all_goals try (exfalso; exact (show _ ≠ _ from by decide) hs)
  have harg : svrEq (exN n) (σ ⟨"b",.fresh⟩) := (Forall2.cons_iff _).1 hrel.2 |>.1
  obtain ⟨m,hm⟩ := pwFresh_val σ hσ ⟨"b",.fresh⟩ rfl
  rw [hm] at harg
  have hb : σ ⟨"b",.fresh⟩ = exN n := hm.trans (congrArg Term.const (pwConst_inj _ _ harg).symm)
  have hum := Multiset.mem_map_of_mem (Fact.subst σ) (show frFact (.var ⟨"b",.fresh⟩) ∈ rule_client_reconstruct_phase1.prems from by decide)
  change frFact (σ ⟨"b",.fresh⟩) ∈ (rule_client_reconstruct_phase1.subst σ).prems at hum
  rw [hb] at hum
  have hp := pwStep_fresh_prem_exact S tr ns ri T _ σ n hrun hst hEq hum
  exact ⟨hst.mem_prem (Multiset.mem_filter.1 hp).1,pwConsumed_fresh S tr ns ri T _ σ n hrun hst hEq hum,hEq.1⟩

theorem pwBlind_occurrence_spent : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i n, pwOccurs tr i (pwBlindFact (exN n)) → pwNameSpent S ns n := by
  intro S tr ns hrun i n ho
  obtain ⟨U,V,vs,ws,ri,acts,hprev,hstep,ha,hact,hfr,hext⟩ := pwAligned_origin_step S tr ns hrun i _ ho
  have hsp := (pwBlind_step_consumes U (tr.take i) vs ri V acts n hprev hstep ha hact).2.1
  rcases hfr with ⟨hn,rfl⟩ | ⟨x,hx,hn,rfl⟩
  · exact pwExtends_spent _ _ _ _ _ _ hext n hsp
  · exact pwExtends_spent _ _ _ _ _ _ hext n ⟨List.mem_cons_of_mem x hsp.1,hsp.2⟩

theorem pwExtends_no_late_blind_if_spent : ∀ S tr ns T full ms, pwExtends S tr ns T full ms → Run thy.equations thy.sig thy.protocol S tr ns → ∀ n, pwNameSpent S ns n → (∀ i, ¬ pwOccurs tr i (pwBlindFact (exN n))) → ∀ j, ¬ pwOccurs full j (pwBlindFact (exN n)) := by
  have excl : ∀ U u us ri V (acts : List Fact) n, Run thy.equations thy.sig thy.protocol U u us → LStep thy.equations thy.sig thy.protocol U ri V → ri.acts = (acts : Multiset Fact) → pwNameSpent U us n → (∀ i, ¬ pwOccurs u i (pwBlindFact (exN n))) → ∀ i, ¬ pwOccurs (u ++ [acts]) i (pwBlindFact (exN n)) := by
    intro U u us ri V acts n hrun hst ha hs ho i hh
    by_cases hi : i < u.length
    · exact ho i ((pwOccurs_append_left _ _ _ _ hi).1 hh)
    · obtain ⟨as,hget,hfa⟩ := hh
      have hlt := (List.getElem?_eq_some_iff.1 hget).1
      simp at hlt
      have hei : i = u.length := by omega
      subst i
      rw [List.getElem?_append_right (by omega)] at hget
      have hs' := pwBlind_step_consumes U u us ri V acts n hrun hst ha ⟨as,by simpa using hget,hfa⟩
      exact hs.2 hs'.1
  intro S tr ns T full ms h hrun n hspent hn
  induction h with
  | same => exact hn
  | step acts prev hst ha hf ih =>
    exact excl _ _ _ _ _ acts n (pwExtends_replay _ _ _ _ _ _ prev hrun) hst ha (pwExtends_spent _ _ _ _ _ _ prev n hspent) ih
  | fresh acts x prev hst ha hf hnf ih =>
    exact excl _ _ _ _ _ acts n (pwExtends_replay _ _ _ _ _ _ prev hrun) hst ha (pwExtends_spent _ _ _ _ _ _ prev n hspent) ih

theorem pwBlind_fresh_use_rule_name : ∀ S tr ns ri U (acts : List Fact) (r : Rule) (σ : Subst) (n : String) T full ms i, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN n) ∈ (r.subst σ).prems → pwExtends U (tr ++ [acts]) ns T full ms → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwOccurs full i (pwBlindFact (exN n)) → r.name = rule_client_reconstruct_phase1.name := by
  intro S tr ns ri U acts r σ n T full ms i hrun hst ha he hp hx hnf hreg
  have hmem := pwStep_fresh_prem_exact S tr ns ri U r σ n hrun hst he hp
  have hfr := hst.mem_prem (Multiset.mem_filter.1 hmem).1
  have hspent := pwConsumed_fresh S tr ns ri U r σ n hrun hst he hp
  have hrun' := Run.step acts hrun hst ha hnf
  have ho : ∃ j, pwOccurs (tr ++ [acts]) j (pwBlindFact (exN n)) := by
    by_contra! hn
    exact pwExtends_no_late_blind_if_spent U (tr ++ [acts]) ns T full ms hx hrun' n hspent hn i hreg
  obtain ⟨j,hj⟩ := ho
  by_cases hj' : j < tr.length
  · have hh := (pwOccurs_append_left tr [acts] j _ hj').1 hj
    exact ((pwBlind_occurrence_spent S tr ns hrun j n hh).2 hfr).elim
  · obtain ⟨as,hget,hf⟩ := hj
    have hlt := (List.getElem?_eq_some_iff.1 hget).1
    simp at hlt
    have hi : j = tr.length := by omega
    subst j
    rw [List.getElem?_append_right (by omega)] at hget
    have hh := (pwBlind_step_consumes S tr ns ri U acts n hrun hst ha ⟨as,by simpa using hget,hf⟩).2.2
    exact he.1.symm.trans hh

theorem pwBlind_fresh_var_distinct : ∀ S tr ns ri U (acts : List Fact) (r : Rule) (σ : Subst) (n : String) T full ms i (v : Var), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (.var v) ∈ r.prems → pwExtends U (tr ++ [acts]) ns T full ms → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwOccurs full i (pwBlindFact (exN n)) → r.name ≠ rule_client_reconstruct_phase1.name → σ v ≠ exN n := by
  intro S tr ns ri U acts r σ n T full ms i v hrun hst ha he hp hx hn hreg hname hv
  apply hname
  apply pwBlind_fresh_use_rule_name S tr ns ri U acts r σ n T full ms i hrun hst ha he _ hx hn hreg
  have hm := Multiset.mem_map_of_mem (Fact.subst σ) hp
  change frFact (σ v) ∈ (r.subst σ).prems at hm
  rwa [hv] at hm

theorem pwHuman_ground_step_prem : ∀ (ri : Rule) (acts : List Fact) (r : Rule) (σ : Subst) n, ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = (acts : Multiset Fact) → r ∈ thy.protocol ∪ {freshRule} → σ.valuation thy.sig → pwOccurs [acts] 0 (pwHuman (exN n)) → frFact (exN n) ∈ (r.subst σ).prems := by
  intro ri acts r σ n he ha hr hσ ⟨as,has,a,ham,hea⟩
  have hh : as = acts := by simpa using has.symm
  subst as
  obtain ⟨b,hb,hab⟩ := he.2.2.1.mem (ha.symm ▸ Multiset.mem_coe.2 ham)
  change b ∈ r.acts.map (Fact.subst σ) at hb
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hb
  have hrel := hea.trans hab
  have hr' : r ∈ thy.protocol := by
    rcases hr with hp|hf
    · exact hp
    · have h : r = freshRule := hf
      subst r
      simpa [freshRule] using hg
  have hs := pwHumanAct_source r hr' g hg hrel.1.symm
  subst r
  have hg' : g ∈ rule_client_initialise.concs := by
    simp [rule_client_initialise] at hg
    rcases hg with rfl | rfl
    · have hn : "HumanGenerated" = "NEQ" := congrArg FactSymbol.name hrel.1
      contradiction
    · decide
  exact (pwHuman_generated_info σ n g hσ hg' hrel).2

theorem pwBlind_name_not_human : ∀ S tr ns T full ms, Run thy.equations thy.sig thy.protocol S tr ns → pwExtends S tr ns T full ms → ∀ n i, pwOccurs full i (pwBlindFact (exN n)) → ∀ j, ¬ pwOccurs tr j (pwHuman (exN n)) := by
  intro S tr ns T full ms hrun hext n i hblind j hhuman
  obtain ⟨U,V,vs,ws,r,acts,hprev,hst,ha,hact,hfr,hext'⟩ := pwAligned_origin_step S tr ns hrun j _ hhuman
  have hn := pwHuman_step_name U r V acts n hst ha hact
  rcases hfr with ⟨hnf,hw⟩ | ⟨x,hx,hx',hw⟩
  · subst ws
    obtain ⟨base,hr,σ,hσ,hEq,_,_⟩ := pwStep_ground_spec U r V hst
    have hprem := pwHuman_ground_step_prem r acts base σ n hEq ha hr hσ hact
    have hxt := pwExtends_trans _ _ _ _ _ _ _ _ _ hext' hext
    have hn' := pwBlind_fresh_use_rule_name U (tr.take j) vs r V acts base σ n T full ms i hprev hst ha hEq hprem hxt hnf hblind
    have hh : rule_client_initialise.name = rule_client_reconstruct_phase1.name := hn.symm.trans (hEq.1.trans hn')
    exact (by decide : rule_client_initialise.name ≠ rule_client_reconstruct_phase1.name) hh
  · rcases pwStep_protocol_or_fresh U r V hst with h | ⟨m,h⟩
    · exact hst.not_newFresh h x hx
    · rw [h] at hn
      exact (by decide : "Fresh" ≠ rule_client_initialise.name) hn

theorem pwExtends_trace_prefix : ∀ S tr ns T full ms, pwExtends S tr ns T full ms → ∃ suff, full = tr ++ suff := by
  intro S tr ns T full ms h
  induction h with
  | same => exact ⟨[], by simp⟩
  | step acts prev hst ha hn ih => obtain ⟨s,h⟩ := ih; exact ⟨s ++ [acts], by rw [h,List.append_assoc]⟩
  | fresh acts x prev hst ha hf hn ih => obtain ⟨s,h⟩ := ih; exact ⟨s ++ [acts], by rw [h,List.append_assoc]⟩

theorem pwHuman_state_action : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, ∀ n, Fact.EqE thy.equations thy.sig (pwHuman (exN n)) f → ∃ i, pwOccurs tr i (pwHuman (exN n)) := by
  let inv := fun (S : List Fact) (tr : List (List Fact)) => ∀ f ∈ S, ∀ n, Fact.EqE thy.equations thy.sig (pwHuman (exN n)) f → ∃ i, pwOccurs tr i (pwHuman (exN n))
  have step : ∀ S ri U tr (acts : List Fact), LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → inv S tr → inv U (tr ++ [acts]) := by
    intro S ri U tr acts hst ha ih f hf n he
    obtain ⟨r,hr,σ,hσ,heq,_,hnext⟩ := pwStep_ground_spec S ri U hst
    rcases hnext f hf with ho | ⟨g,hg,hfg⟩
    · obtain ⟨i,as,hget,hh⟩ := ih f ho n he
      exact ⟨i,as,by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1],hh⟩
    · have ht := he.trans hfg
      have hs := pwState_Human_source r hr g hg ht.1.symm
      subst r
      simp [rule_client_initialise] at hg
      rcases hg with rfl|rfl
      · have hh : "HumanGenerated" = "Client_0" := congrArg FactSymbol.name ht.1
        contradiction
      · let a := pwHuman (.var ⟨"pw",.fresh⟩)
        have hm : a ∈ rule_client_initialise.acts := by decide
        have hh := pwStep_ground_actions S ri U tr acts rule_client_initialise σ heq ha hst a hm
        exact ⟨tr.length,pwOccurs_transport _ _ _ _ ht hh⟩
  intro S tr ns hrun
  change inv S tr
  induction hrun with
  | nil => simp [inv]
  | step acts h hst ha hn ih => exact step _ _ _ _ acts hst ha ih
  | fresh acts x h hst ha hx hn ih => exact step _ _ _ _ acts hst ha ih

theorem pwGuess_possession_requires_human : ∀ S tr ns ri U (σ : Subst), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.EqE thy.equations thy.sig (rule_bruteforce.subst σ) → ∀ n, σ ⟨"v",.fresh⟩ = exN n → ∃ j, pwOccurs tr j (pwHuman (exN n)) := by
  intro S tr ns ri U σ hrun hst he n hv
  let p := pwHuman (.var ⟨"v",.fresh⟩)
  have hm : p ∈ rule_bruteforce.prems := by decide
  obtain ⟨f,hf,hpf⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hm)
  have hp : p.subst σ = pwHuman (exN n) := by change pwHuman (σ ⟨"v",.fresh⟩) = _; rw [hv]
  exact pwHuman_state_action S tr ns hrun f (hst.mem_prem hf) n (hp ▸ hpf)

theorem pwMask_client1_blind : ∀ n (σ : Subst), σ.valuation thy.sig → ∀ g ∈ rule_client_reconstruct_phase1.concs, pwMaskFact n (g.subst σ) := by
  intro n σ hσ g hg
  have hblind := pwMask_blinded_password n (σ ⟨"pw",.fresh⟩) (σ ⟨"b",.fresh⟩)
  have hcid := pwMaskEnv_pub n σ hσ ⟨"cid",.pub⟩ rfl
  have hpay : pwMaskTerm n (exBin "pair" (σ ⟨"cid",.pub⟩) (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (σ ⟨"b",.fresh⟩))) := by
    apply pwMaskTerm_app
    simp [hcid,hblind]
  simp [rule_client_reconstruct_phase1] at hg
  repeat' rcases hg with hg | hg
  all_goals first | exact pwMaskIrrelevant _ _ (by simp only [Fact.subst_symbol]; decide) (by simp only [Fact.subst_symbol]; decide) | (apply (pwMaskFact_full n _ (by simp only [Fact.subst_symbol]; decide)).2; simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var',Term.subst_app',List.mem_cons,List.not_mem_nil,or_false]; intro t h; rcases h with rfl|rfl|rfl)
  all_goals first | exact hcid | exact pwMaskEnv_pub n σ hσ _ rfl | exact hpay

theorem pwMask_protocol_blind_concs : ∀ (r : Rule) (σ : Subst) n, r ∈ thy.rules → σ.valuation thy.sig → (∀ p ∈ r.prems, pwMaskFact n (p.subst σ)) → (r = rule_client_register → ∀ v : Var, frFact (.var v) ∈ r.prems → σ v ≠ exN n) → (r = rule_client_initialise → σ ⟨"secret",.fresh⟩ ≠ exN n) → (∀ g ∈ r.concs, r = rule_bruteforce → pwMaskFact n (g.subst σ)) → pwPQ ∉ r.acts → ∀ g ∈ r.concs, pwMaskFact n (g.subst σ) := by
  set_option maxHeartbeats 6000000 in
    intro r σ n hr hσ hp hfr hi hb nonpq g hg
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals try subst r
    all_goals first
    | exact pwMask_forward n σ hσ hp g hg
    | exact pwMask_network n σ _ (by first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr rfl))) hσ hp g hg
    | exact pwMask_init n σ hσ (hi rfl) g hg
    | exact pwMask_register n σ hσ hp (hfr rfl) g hg
    | exact pwMask_client1_blind n σ hσ g hg
    | exact pwMask_client2 n σ hσ g hg
    | exact pwMask_server1 n σ hσ hp g hg
    | exact pwMask_server2 n σ hσ hp g hg
    | exact pwMask_server_register n σ hσ hp g hg
    | exact hb g hg rfl
    | (exfalso; exact nonpq (by decide))
    | exact pwMaskIrrelevant n _ (by rw [Fact.subst_symbol]; exact (show ∀ f ∈ _, f.symbol.name ∉ pwMaskNames from by decide) _ hg) (by rw [Fact.subst_symbol]; exact (show ∀ f ∈ _, f.symbol.name ≠ "Client_0" from by decide) _ hg)

theorem pwMask_blind_step : ∀ S tr ns ri U (acts : List Fact) n T full ms i, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (tr ++ [acts]) ns T full ms → pwOccurs full i (pwBlindFact (exN n)) → (∀ j, ¬ pwOccurs (tr ++ [acts]) j pwPQ) → (∀ f ∈ S, pwMaskFact n f) → ∀ f ∈ U, pwMaskFact n f := by
  intro S tr ns ri U acts n T full ms i hrun hst ha hn hext hreg hno hmask f hf
  obtain ⟨r,hr,σ,hσ,he,hp,hnext⟩ := pwStep_ground_spec S ri U hst
  rcases hnext f hf with hf | ⟨g,hg,hfg⟩
  · exact hmask f hf
  apply pwMaskFact_transport n f _ hfg
  have hp' : ∀ p ∈ r.prems, pwMaskFact n (p.subst σ) := by
    intro p hm
    obtain ⟨u,hu,heq⟩ := hp p hm
    exact pwMaskFact_transport n _ _ heq (hmask u hu)
  have hfr : ∀ v : Var, r.name ≠ rule_client_reconstruct_phase1.name → frFact (.var v) ∈ r.prems → σ v ≠ exN n := by
    intro v hna hm
    exact pwBlind_fresh_var_distinct S tr ns ri U acts r σ n T full ms i v hrun hst ha he hm hext hn hreg hna
  have hd : r = MD.fresh → σ ⟨"x.0",.fresh⟩ ≠ exN n := by
    intro hr'
    subst r
    exact hfr ⟨"x.0",.fresh⟩ (by decide) (by decide)
  rcases hr with hr | hr
  · rcases Theory.mem_allRules.1 hr with hr | rfl|rfl|rfl|rfl|⟨fn,hfn,rfl⟩
    · apply pwMask_protocol_blind_concs r σ n hr hσ hp' _ _ _ _ g hg
      · intro h v hm; subst r; exact hfr v (by decide) hm
      · intro h; subst r; exact hfr ⟨"secret",.fresh⟩ (by decide) (by decide)
      · intro u hu h; subst r
        have hv : σ ⟨"v",.fresh⟩ ≠ exN n := by
          intro hh
          obtain ⟨j,hj⟩ := pwGuess_possession_requires_human S tr ns ri U σ hrun hst he n hh
          have hhx : pwExtends S tr ns U (tr ++ [acts]) ns := pwExtends.step acts pwExtends.same hst ha hn
          exact pwBlind_name_not_human S tr ns T full ms hrun (pwExtends_trans _ _ _ _ _ _ _ _ _ hhx hext) n i hreg j hj
        simp [rule_bruteforce] at hu
        subst u
        exact pwMask_single n "Out" false _ (by decide) (pwMaskEnv_fresh n σ hσ _ rfl hv)
      · intro hm; exact hno tr.length (pwStep_ground_actions S ri U tr acts r σ he ha hst pwPQ hm)
    · exact pwMask_md n σ _ (.inl rfl) hσ hd hp' g hg
    · exact pwMask_md n σ _ (.inr (.inl rfl)) hσ hd hp' g hg
    · exact pwMask_md n σ _ (.inr (.inr (.inr (.inl rfl)))) hσ hd hp' g hg
    · exact pwMask_md n σ _ (.inr (.inr (.inl rfl))) hσ hd hp' g hg
    · exact pwMask_md n σ _ (.inr (.inr (.inr (.inr ⟨fn,rfl⟩)))) hσ hd hp' g hg
  · have hr' : r = freshRule := hr
    subst r
    simp [freshRule] at hg
    subst g
    exact pwMaskIrrelevant _ _ (by simp only [Fact.subst_symbol]; decide) (by simp only [Fact.subst_symbol]; decide)

theorem pwMask_blind_run : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ T full ms, pwExtends S tr ns T full ms → ∀ n i, pwOccurs full i (pwBlindFact (exN n)) → (∀ j, ¬ pwOccurs tr j pwPQ) → ∀ f ∈ S, pwMaskFact n f := by
  have ext : ∀ tr (acts : List Fact) j f, pwOccurs tr j f → pwOccurs (tr ++ [acts]) j f := by
    intro tr acts j f ⟨a,ha,h⟩
    exact (pwOccurs_append_left tr [acts] j f (List.getElem?_eq_some_iff.1 ha).1).2 ⟨a,ha,h⟩
  intro S tr ns hr
  induction hr with
  | nil => simp
  | @step S tr ns ri U acts prev hst ha hn ih =>
    intro T full ms hx n i hreg hno
    have h1 : pwExtends S tr ns U (tr ++ [acts]) ns := pwExtends.step acts pwExtends.same hst ha hn
    have hm := ih T full ms (pwExtends_trans _ _ _ _ _ _ _ _ _ h1 hx) n i hreg (fun j h => hno j (ext tr acts j _ h))
    exact pwMask_blind_step S tr ns ri U acts n T full ms i prev hst ha hn hx hreg hno hm
  | @fresh S tr ns ri U acts x prev hst ha hx hns ih =>
    intro T full ms hxt n i hreg hno f hf
    have h1 : pwExtends S tr ns U (tr ++ [acts]) (x :: ns) := pwExtends.fresh acts x pwExtends.same hst ha hx hns
    have hm := ih T full ms (pwExtends_trans _ _ _ _ _ _ _ _ _ h1 hxt) n i hreg (fun j h => hno j (ext tr acts j _ h))
    rcases hst.mem_succ hf with h | h
    · exact hm f h
    · rcases pwStep_protocol_or_fresh S ri U hst with h | ⟨m,he⟩
      · exact (hst.not_newFresh h _ hx).elim
      · rw [he] at h
        have h' : f = frFact (exN m) := Multiset.mem_singleton.1 h
        subst f
        exact pwMaskIrrelevant _ _ (by change "Fr" ∉ pwMaskNames; decide) (by change "Fr" ≠ "Client_0"; decide)

theorem pwBlind_all_sends_masked : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ T full ms, pwExtends S tr ns T full ms → ∀ n i, pwOccurs full i (pwBlindFact (exN n)) → (∀ j, ¬ pwOccurs tr j pwPQ) → ∀ j v, pwOccurs tr j (kFact v) → pwMaskTerm n v := by
  intro S tr ns hr T full ms hx n i hi hno j v hj
  obtain ⟨U,us,hu,he,f,hf,hfe⟩ := pwK_aligned_prestate S tr ns hr j v hj
  have hp : ∀ k, ¬ pwOccurs (tr.take j) k pwPQ := by
    intro k ⟨as,has,hact⟩
    have hlt := (List.getElem?_eq_some_iff.1 has).1
    simp only [List.length_take] at hlt
    have hk := lt_of_lt_of_le hlt (Nat.min_le_left j tr.length)
    exact hno k ⟨as,by simpa [List.getElem?_take,hk] using has,hact⟩
  have hmask := pwMask_blind_run U (tr.take j) us hu T full ms (pwExtends_trans _ _ _ _ _ _ _ _ _ he hx) n i hi hp f hf
  exact (pwMaskFact_transport n _ _ hfe hmask).1 (by change "K" ∈ pwMaskNames; decide) _ (by simp [kFact])

theorem pwPrequantum_no_phase1_matching : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → (∀ j, ¬ pwOccurs tr j pwPQ) → ∀ n (σ : Subst) g i t, σ.valuation thy.sig → g ∈ rule_client_reconstruct_phase1.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) → pwGuessPath n tr t → (∀ a ∈ rule_client_reconstruct_phase1.acts, pwOccurs tr i (a.subst σ)) → False := by
  intro S tr ns hr hno n σ g i t hσ hg he hp ha
  obtain ⟨b,j,v,hb,hj,hv⟩ := pwPhase1_guess_requires_blind_dependent_traffic n tr σ g t hσ hg he hp
  let a := pwBlindFact (.var ⟨"b",.fresh⟩)
  have hact := ha a (by decide)
  have h : a.subst σ = pwBlindFact (exN b) := by
    change pwBlindFact (σ ⟨"b",.fresh⟩) = pwBlindFact (exN b)
    rw [hb]
  exact hv (pwBlind_all_sends_masked S tr ns hr S tr ns pwExtends.same b i (h ▸ hact) hno j v hj)

theorem pwPrequantum_guess_not_phase1 : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → (∀ j, ¬ pwOccurs tr j pwPQ) → ∀ n i t, pwOccurs tr i (exA "BruteforceAttack" false [exN n,t]) → ∃ (r : Rule) (σ : Subst) (g : Fact) (j : Nat), j < i ∧ (r = rule_client_register ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) ∧ ∀ a ∈ r.acts, pwOccurs tr j (a.subst σ) := by
  intro S tr ns hrun hno n i t hi
  obtain ⟨r,σ,g,j,hji,hr,hσ,hg,he,ha⟩ := pwGuessEvent_candidate_origin S tr ns hrun i n t hi
  refine ⟨r,σ,g,j,hji,?_,hσ,hg,he,ha⟩
  rcases hr with h | rfl | h
  · exact .inl h
  · have hp := pwGuessPath_append (tr.take i) n t (pwGuessEvent_path S tr ns hrun i n t hi) (tr.drop i)
    rw [List.take_append_drop] at hp
    exact (pwPrequantum_no_phase1_matching S tr ns hrun hno n σ g j t hσ hg he hp ha).elim
  · exact .inr h

theorem pwPrequantum_send_registered_or_phase2_guess : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n i j, pwOccurs tr i (pwFact (exN n) (exN n)) → pwOccurs tr j (kFact (exN n)) → (∀ k < j, ¬ pwOccurs tr k pwPQ) → ∃ (k : Nat) (t : Term) (r : Rule) (σ : Subst) (g : Fact) (l : Nat), l < k ∧ k < j ∧ (r = rule_client_register ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) ∧ pwGuessPath n (tr.take k) t ∧ pwOccurs tr k (exA "BruteforceAttack" false [exN n,t]) := by
  intro S tr ns hrun n i j hreg hk hno
  obtain ⟨k,hkj,t,ht,hpath⟩ := pwPrequantum_send_requires_guess S tr ns hrun n i j hreg hk hno
  obtain ⟨U,us,hpre,hx,_,_,_⟩ := pwK_aligned_prestate S tr ns hrun j _ hk
  have takeocc : ∀ m f, m < j → (pwOccurs (tr.take j) m f ↔ pwOccurs tr m f) := by
    intro m f hm
    simp [pwOccurs,List.getElem?_take,hm]
  have hnp : ∀ m, ¬ pwOccurs (tr.take j) m pwPQ := by
    intro m ⟨a,ha,h⟩
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    simp only [List.length_take] at hlt
    have hm := lt_of_lt_of_le hlt (Nat.min_le_left j tr.length)
    exact hno m hm ((takeocc m pwPQ hm).1 ⟨a,ha,h⟩)
  obtain ⟨r,σ,g,l,hlk,hor,hσ,hg,he,_⟩ := pwPrequantum_guess_not_phase1 U (tr.take j) us hpre hnp n k t ((takeocc k _ hkj).2 ht)
  exact ⟨k,t,r,σ,g,l,hlk,hkj,hor,hσ,hg,he,hpath,ht⟩

theorem pwPrequantum_no_raw_blind_transmission : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n i j, pwOccurs tr i (pwBlindFact (exN n)) → (∀ k < j, ¬ pwOccurs tr k pwPQ) → ¬ pwOccurs tr j (kFact (exN n)) := by
  intro S tr ns hr n i j hb hp hk
  obtain ⟨U,us,hu,hx,f,hf,he⟩ := pwK_aligned_prestate S tr ns hr j _ hk
  have hp' : ∀ k, ¬ pwOccurs (tr.take j) k pwPQ := by
    intro k ⟨as,has,hh⟩
    have hlt := (List.getElem?_eq_some_iff.1 has).1
    simp only [List.length_take] at hlt
    have hj : k < j := lt_of_lt_of_le hlt (Nat.min_le_left ..)
    exact hp k hj ⟨as,by simpa [List.getElem?_take,hj] using has,hh⟩
  have hm := pwMask_blind_run U (tr.take j) us hu S tr ns hx n i hb hp' f hf
  have hm' := pwMaskFact_transport n _ _ he hm
  exact pwRaw_not_masked n (hm'.1 (by change "K" ∈ pwMaskNames; decide) _ (by simp [kFact]))

theorem pwClientRegisterAct_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"ClientRegister",false,3⟩ → r = rule_client_register := by
  intro r hr g hg hs
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    repeat' rcases hp with hp | hp
    all_goals try subst r
    all_goals first | rfl | (exfalso; exact (show ∀ f ∈ _, f.symbol ≠ ⟨"ClientRegister",false,3⟩ from by decide) g hg hs)
  · simp [MD.out] at hg
  · simp [MD.inn] at hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

abbrev pwGateMark := Nat → Rat × Rat
abbrev pwGateCarrier := (ExCarrier × ExCarrier) × pwGateMark
def pwGateOk (a : Rat × Rat) : Prop := a.1 = a.2 ∧ 0 < a.1
def pwGateFlag (b : Bool) : Rat × Rat := if b then (1,1) else (0,0)
def pwGateMerge (xs : List pwGateMark) : Rat × Rat := pwGateFlag (xs.any (fun a => (a 0).1 == (a 0).2 && decide (0 < (a 0).1)))
def pwGatePair (a b : pwGateMark) : pwGateMark
  | 0 => pwGateMerge [a,b]
  | i+1 => if i % 2 = 0 then a (i/2) else b (i/2)
def pwGateFst (a : pwGateMark) : pwGateMark := fun i => a (2*i+1)
def pwGateSnd (a : pwGateMark) : pwGateMark := fun i => a (2*i+2)
def pwGateMarkFn (f : FunctionSymbol) (xs : List pwGateMark) : pwGateMark :=
  match xs with
  | [a] => if f.name = "fst" ∨ f.name = "getMessage" then pwGateFst a else if f.name = "snd" then pwGateSnd a else if f.name = "pneg" then fun i => (-(a i).1, -(a i).2) else if f.name = "h" ∨ f.name = "pk" then fun _ => pwGateMerge [a] else fun _ => (0,0)
  | [a,b] => if f.name = "pair" ∨ f.name = "senc" then pwGatePair a b else if f.name = "sdec" then pwGateFst a else if f.name = "KDF" ∨ f.name = "union" then fun _ => pwGateMerge [a,b] else if f.name = "padd" then fun i => ((a i).1 + (b i).1, (a i).2 + (b i).2) else fun _ => (0,0)
  | [a,b,c] => if f.name = "revealSign" then pwGatePair a (pwGatePair b c) else fun _ => (0,0)
  | _ => fun _ => (0,0)
def pwGateFn (f : FunctionSymbol) (xs : List pwGateCarrier) : pwGateCarrier :=
  ((exMFn' f (xs.map fun q => q.1.1), exMFn' f (xs.map fun q => q.1.2)),
    if f = ⟨"exp",2⟩ then
      match xs with
      | [a,b] => fun i => ((a.2 i).1 * exPos (b.1.1 i), (a.2 i).2 * exPos (b.1.2 i))
      | _ => pwGateMarkFn f (xs.map Prod.snd)
    else if f ∈ pwGuessConstructors ∧ f.arity ≠ xs.length then fun _ => pwGateMerge (xs.map Prod.snd)
    else pwGateMarkFn f (xs.map Prod.snd))
def pwGateModel (n b : String) : Model :=
  ⟨pwGateCarrier, fun c => ((pwMaskVal b false c, pwMaskVal b true c), fun _ => pwGateFlag (decide (c = .fresh n))), pwGateFn⟩
def pwGateEval (n b : String) (t : Term) : pwGateCarrier :=
  (pwGateModel n b).eval (fun _ => ((fun _ => 0,fun _ => 0), fun _ => (0,0))) t

theorem pwGateMerge_iff : ∀ xs, pwGateOk (pwGateMerge xs) ↔ ∃ a ∈ xs, pwGateOk (a 0) := by
  intro xs
  unfold pwGateMerge
  have hh : ∀ b : Bool, pwGateOk (pwGateFlag b) ↔ b = true := by
    intro b; cases b <;> simp [pwGateOk,pwGateFlag] <;> decide
  rw [hh,List.any_eq_true]
  simp [pwGateOk]

theorem pwGateFlag_iff : ∀ b : Bool, pwGateOk (pwGateFlag b) ↔ b = true := by
  intro b
  cases b <;> simp [pwGateOk,pwGateFlag] <;> decide

theorem pwGateMerge_nested : ∀ (a b c : pwGateMark), pwGateMerge [(fun _ => pwGateMerge [a,b]),c] = pwGateMerge [a,(fun _ => pwGateMerge [b,c])] := by
  intro a b c
  let test := fun (q : Rat × Rat) => q.1 == q.2 && decide (0 < q.1)
  have ht : ∀ q : Rat × Rat, test q = true ↔ pwGateOk q := by intro q; simp [test,pwGateOk]
  have hf : ∀ b : Bool, test (pwGateFlag b) = b := by
    intro b; cases b <;> decide
  change pwGateFlag (test (pwGateFlag (test (a 0) || (test (b 0) || false))) || (test (c 0) || false)) = pwGateFlag (test (a 0) || (test (pwGateFlag (test (b 0) || (test (c 0) || false))) || false))
  simp [hf,Bool.or_assoc]

theorem pwGateProjection : ∀ n b (ρ : Var → (pwGateModel n b).V) t, ((pwGateModel n b).eval ρ t).1 = ((pwMaskModel b false).eval (fun v => (ρ v).1.1) t, (pwMaskModel b true).eval (fun v => (ρ v).1.2) t) := by
  intro n b ρ t
  refine Term.rec (motive_1 := fun t => ((pwGateModel n b).eval ρ t).1 = ((pwMaskModel b false).eval (fun v => (ρ v).1.1) t, (pwMaskModel b true).eval (fun v => (ρ v).1.2) t)) (motive_2 := fun xs => ((xs.map ((pwGateModel n b).eval ρ)).map Prod.fst) = (xs.map (fun t => ((pwMaskModel b false).eval (fun v => (ρ v).1.1) t, (pwMaskModel b true).eval (fun v => (ρ v).1.2) t)))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih
    let l := ts.map ((pwGateModel n b).eval ρ)
    have hh := congrArg (List.map Prod.fst) (Model.evalList_eq_map (pwGateModel n b) ρ ts)
    have h0 := Model.evalList_eq_map (pwMaskModel b false) (fun v => (ρ v).1.1) ts
    have h1 := Model.evalList_eq_map (pwMaskModel b true) (fun v => (ρ v).1.2) ts
    change (exMFn' f (((pwGateModel n b).evalList ρ ts).map (fun v => v.1.1)),exMFn' f (((pwGateModel n b).evalList ρ ts).map (fun v => v.1.2))) = (exMFn' f ((pwMaskModel b false).evalList (fun v => (ρ v).1.1) ts),exMFn' f ((pwMaskModel b true).evalList (fun v => (ρ v).1.2) ts))
    congr 1
    · apply congrArg (exMFn' f)
      exact ((List.map_map ..).symm.trans ((congrArg (List.map Prod.fst) (hh.trans ih)).trans (List.map_map ..))).trans h0.symm
    · apply congrArg (exMFn' f)
      exact ((List.map_map ..).symm.trans ((congrArg (List.map Prod.snd) (hh.trans ih)).trans (List.map_map ..))).trans h1.symm
  · rfl
  · intro a as ha hs; change ((pwGateModel n b).eval ρ a).1 :: _ = _; rw [ha, hs]; rfl

theorem pwGateMark_aux_sat : (Model.mk pwGateMark (fun _ _ => (0,0)) pwGateMarkFn).Satisfies thy.equations → True := by
  intro h
  trivial

def pwGateExpandedFn (f : FunctionSymbol) (xs : List pwGateCarrier) : pwGateCarrier :=
  if f.name = "mult" ∨ f.name = "sadd" ∨ f.name = "inv" then
    ((pwGateFn f xs).1, fun i => (exMFn' f (xs.map fun a j => (a.2 j).1) i, exMFn' f (xs.map fun a j => (a.2 j).2) i))
  else pwGateFn f xs
def pwGateExpandedModel (n b : String) : Model := ⟨pwGateCarrier, (pwGateModel n b).const, pwGateExpandedFn⟩
def pwGateExpandedEval (n b : String) (t : Term) : pwGateCarrier :=
  (pwGateExpandedModel n b).eval (fun _ => ((fun _ => 0,fun _ => 0), fun _ => (0,0))) t

theorem pwGateExpanded_projection : ∀ n b (ρ : Var → (pwGateExpandedModel n b).V) t, ((pwGateExpandedModel n b).eval ρ t).1 = ((pwMaskModel b false).eval (fun v => (ρ v).1.1) t, (pwMaskModel b true).eval (fun v => (ρ v).1.2) t) := by
  intro n b ρ t
  refine Term.rec (motive_1 := fun t => ((pwGateExpandedModel n b).eval ρ t).1 = ((pwMaskModel b false).eval (fun v => (ρ v).1.1) t, (pwMaskModel b true).eval (fun v => (ρ v).1.2) t)) (motive_2 := fun xs => ((xs.map ((pwGateExpandedModel n b).eval ρ)).map Prod.fst) = (xs.map (fun t => ((pwMaskModel b false).eval (fun v => (ρ v).1.1) t, (pwMaskModel b true).eval (fun v => (ρ v).1.2) t)))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih
    let zs := ((pwGateExpandedModel n b).evalList ρ ts)
    have pol : (pwGateExpandedFn f zs).1 = (pwGateFn f zs).1 := by simp only [pwGateExpandedFn]; split <;> rfl
    have hh := congrArg (List.map Prod.fst) (Model.evalList_eq_map (pwGateExpandedModel n b) ρ ts)
    have h0 := Model.evalList_eq_map (pwMaskModel b false) (fun v => (ρ v).1.1) ts
    have h1 := Model.evalList_eq_map (pwMaskModel b true) (fun v => (ρ v).1.2) ts
    change (pwGateExpandedFn f zs).1 = (exMFn' f ((pwMaskModel b false).evalList (fun v => (ρ v).1.1) ts),exMFn' f ((pwMaskModel b true).evalList (fun v => (ρ v).1.2) ts))
    rw [pol]
    change (exMFn' f (zs.map (fun v => v.1.1)),exMFn' f (zs.map (fun v => v.1.2))) = _
    congr 1
    · apply congrArg (exMFn' f)
      exact ((List.map_map ..).symm.trans ((congrArg (List.map Prod.fst) (hh.trans ih)).trans (List.map_map ..))).trans h0.symm
    · apply congrArg (exMFn' f)
      exact ((List.map_map ..).symm.trans ((congrArg (List.map Prod.snd) (hh.trans ih)).trans (List.map_map ..))).trans h1.symm
  · rfl
  · intro a as ha hs; change ((pwGateExpandedModel n b).eval ρ a).1 :: _ = _; rw [ha, hs]; rfl

theorem pwRegister_guess_possible_candidate_shapes : ∀ n tr (σ : Subst) g t, σ.valuation thy.sig → g ∈ rule_client_register.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) → pwGuessPath n tr t → (σ ⟨"pw",.fresh⟩ = exN n ∨ σ ⟨"secret",.fresh⟩ = exN n ∨ σ ⟨"s_enc1",.fresh⟩ = exN n ∨ σ ⟨"s_enc2",.fresh⟩ = exN n ∨ σ ⟨"s_enc3",.fresh⟩ = exN n) := by
  set_option maxHeartbeats 4000000 in
    intro n tr σ g t hσ hg he hp
    by_contra! h
    obtain ⟨hpw,hsec,hs₁,hs₂,hs₃⟩ := h
    have zv : ∀ v : Var, v.sort = .fresh → σ v ≠ exN n → pwTagGuardVal n (σ v) = 0 := fun v hv hn => pwTagFresh_zero _ _ _ hσ hv hn
    have zpw := zv ⟨"pw",.fresh⟩ rfl hpw
    have zsec := zv ⟨"secret",.fresh⟩ rfl hsec
    have zs₁ := zv ⟨"s_enc1",.fresh⟩ rfl hs₁
    have zs₂ := zv ⟨"s_enc2",.fresh⟩ rfl hs₂
    have zp₁ : pwTagGuardVal n (exP "1") = 0 := rfl
    have zp₂ : pwTagGuardVal n (exP "2") = 0 := rfl
    have zp₃ : pwTagGuardVal n (exP "3") = 0 := rfl
    have z0 : (0 : Rat).abs = 0 := Rat.abs_of_nonneg (by decide)
    have zapp : ∀ s a, pwTagGuardVal n (exUn s a) = (pwTagGuardVal n a).abs → pwTagGuardVal n a = 0 → pwTagGuardVal n (exUn s a) = 0 := by
      intro s a hv hz; rw [hv,hz,z0]
    have zexp : ∀ a b, pwTagGuardVal n a = 0 → pwTagGuardVal n (exBin "exp" a b) = 0 := by
      intro a b h
      change pwTagGuardVal n a * exPos (pwTagGuardVal n b) = 0
      rw [h,Rat.zero_mul]
    have zbin : ∀ s a b, pwTagGuardVal n (exBin s a b) = (pwTagGuardVal n a).abs + (pwTagGuardVal n b).abs → pwTagGuardVal n a = 0 → pwTagGuardVal n b = 0 → pwTagGuardVal n (exBin s a b) = 0 := by
      intro s a b hs ha hb; rw [hs,ha,hb,z0,Rat.zero_add]
    have zun := fun a b => zbin "union" a b rfl
    have zpair := fun a b => zbin "pair" a b rfl
    have zkdf := fun a b => zbin "KDF" a b rfl
    have zsenc := fun a b => zbin "senc" a b rfl
    have zh := fun a => zapp "h" a rfl
    have zpk := fun a => zapp "pk" a rfl
    have zka : ∀ s, pwTagGuardVal n (exUn "h" (exBin "pair" (σ ⟨"pw",.fresh⟩) (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) s))) = 0 := fun s => zh _ (zpair _ _ zpw (zexp _ _ (zh _ zpw)))
    have zsum := zun _ _ (zun _ _ zs₁ zs₂) (zv ⟨"s_enc3",.fresh⟩ rfl hs₃)
    have hsym : g.symbol = (⟨"BruteforceCandidate",true,1⟩ : FactSymbol) := he.1.symm
    simp [rule_client_register] at hg
    repeat' rcases hg with hg | hg
    all_goals try (exact (show _ ≠ _ from by decide) hsym)
    all_goals have harg := (Forall2.cons_iff _).1 he.2 |>.1
    all_goals apply pwGuessPath_tag_nonzero n tr t _ hp harg
    all_goals first | exact zsec | exact zsenc _ _ zsec (zkdf _ _ zsum (zka _)) | exact zkdf _ _ zsum (zka _) | exact zpk _ (zkdf _ _ (zka _) zp₁) | exact zpk _ (zkdf _ _ (zka _) zp₂) | exact zpk _ (zkdf _ _ (zka _) zp₃)

theorem pwAligned_ground_action_source : ∀ S ri U (acts : List Fact) f, LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 f → ∃ (r : Rule) (σ : Subst) (g : Fact), r ∈ thy.protocol ∧ σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ g ∈ r.acts ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) ∧ (∀ p ∈ r.prems, ∃ u ∈ S, Fact.EqE thy.equations thy.sig (p.subst σ) u) := by
  intro S ri U acts f hst ha ⟨as,has,a,ham,hea⟩
  have hh : as = acts := by simpa using has.symm
  subst as
  obtain ⟨r,hr,σ,hσ,hEq,hpre,_⟩ := pwStep_ground_spec S ri U hst
  obtain ⟨b,hb,hab⟩ := hEq.2.2.1.mem (ha.symm ▸ Multiset.mem_coe.2 ham)
  change b ∈ r.acts.map (Fact.subst σ) at hb
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hb
  refine ⟨r,σ,g,?_,hσ,hEq,hg,hea.trans hab,hpre⟩
  rcases hr with hp|hf
  · exact hp
  · have h : r = freshRule := hf
    subst r
    simpa [freshRule] using hg

theorem pwReg_action_arguments : ∀ (σ : Subst) (g : Fact) c p s, g ∈ rule_client_register.acts → Fact.EqE thy.equations thy.sig (exA "ClientRegister" false [c,p,s]) (g.subst σ) → svrEq c (σ ⟨"cid",.pub⟩) ∧ svrEq p (σ ⟨"pw",.fresh⟩) ∧ svrEq s (σ ⟨"secret",.fresh⟩) := by
  intro σ g c p s hg he
  have hsy : g.symbol = (⟨"ClientRegister",false,3⟩ : FactSymbol) := he.1.symm
  simp [rule_client_register] at hg
  repeat' rcases hg with hg | hg
  all_goals try (exfalso; exact (show _ ≠ _ from by decide) hsy)
  exact ⟨(Forall2.cons_iff _).1 he.2 |>.1,(Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 he.2 |>.2) |>.1,(Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 he.2 |>.2) |>.2) |>.1⟩

theorem pwSencShare_action_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"SencShare",false,3⟩ → r = rule_client_register := by
  intro r hr g hg hs
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    repeat' rcases hp with hp | hp
    all_goals try subst r
    all_goals first | rfl | (exfalso; exact (show ∀ f ∈ _, f.symbol ≠ ⟨"SencShare",false,3⟩ from by decide) g hg hs)
  · simp [MD.out] at hg
  · simp [MD.inn] at hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem pwSencShare_fresh_prem : ∀ (σ : Subst) (g : Fact) p d s, σ.valuation thy.sig → g ∈ rule_client_register.acts → Fact.EqE thy.equations thy.sig (exA "SencShare" false [p,d,s]) (g.subst σ) → ∃ v : Var, v.sort = .fresh ∧ frFact (.var v) ∈ rule_client_register.prems ∧ svrEq d (σ v) := by
  intro σ g p d s hσ hg he
  have hsym : g.symbol = (⟨"SencShare",false,3⟩ : FactSymbol) := he.1.symm
  simp [rule_client_register] at hg
  repeat' rcases hg with hg | hg
  all_goals try (exfalso; exact (show _ ≠ _ from by decide) hsym)
  all_goals first | exact ⟨⟨"s_enc1",.fresh⟩,rfl,by decide,(Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 he.2 |>.2) |>.1⟩ | exact ⟨⟨"s_enc2",.fresh⟩,rfl,by decide,(Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 he.2 |>.2) |>.1⟩ | exact ⟨⟨"s_enc3",.fresh⟩,rfl,by decide,(Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 he.2 |>.2) |>.1⟩

theorem pwNoSencShareUsesPassword : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ T full ms, pwExtends S tr ns T full ms → ∀ n i, pwOccurs full i (pwFact (exN n) (exN n)) → ∀ j p s, ¬ pwOccurs tr j (exA "SencShare" false [p,exN n,s]) := by
  intro S tr ns hrun T full ms hext n i hreg j p s ho
  obtain ⟨U,V,vs,ws,ri,acts,hprev,hstep,ha,hocc,hfresh,hx⟩ := pwAligned_origin_step S tr ns hrun j _ ho
  obtain ⟨r,τ,ag,hr,hτ,hEq,hag,hage,hpre⟩ := pwAligned_ground_action_source U ri V acts _ hstep ha hocc
  have hsrc := pwSencShare_action_source r hr ag hag hage.1.symm
  subst r
  obtain ⟨v,hv,hvm,hve⟩ := pwSencShare_fresh_prem τ ag p (exN n) s hτ hag hage
  have hnf := hstep.not_newFresh (fun u hu => by
    obtain ⟨w,hw,hrel⟩ := hEq.2.2.2.mem hu
    change w ∈ rule_client_register.concs.map (Fact.subst τ) at hw
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.1 hw
    have hh := pwNonFresh_concs _ hr q hq
    rwa [congrArg FactSymbol.name hrel.1])
  have hws : ws = vs := by
    rcases hfresh with ⟨_,h⟩ | ⟨x,hx,_,_⟩
    · exact h
    · exact (hnf x hx).elim
  subst ws
  have hxx := pwExtends_trans _ _ _ _ _ _ _ _ _ hx hext
  have hn := pwFresh_use_target_name U (tr.take j) vs ri V acts rule_client_register τ n T full ms i v hprev hstep ha hEq hvm hxx hnf hreg (by decide)
  obtain ⟨m,hm⟩ := pwFresh_val τ hτ v hv
  rw [hm] at hve
  exact hn (hm.trans (congrArg Term.const (pwConst_inj _ _ hve).symm))

theorem pwRegister_guess_same_password : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ T full ms, pwExtends S tr ns T full ms → ∀ n i, pwOccurs full i (pwFact (exN n) (exN n)) → ∀ (σ : Subst) g j t, σ.valuation thy.sig → g ∈ rule_client_register.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) → pwGuessPath n tr t → (∀ a ∈ rule_client_register.acts, pwOccurs tr j (a.subst σ)) → σ ⟨"pw",.fresh⟩ = exN n := by
  intro S tr ns hrun T full ms hext n i hreg σ g j t hσ hg he hpath hact
  let a := exA "ClientRegister" false [.var ⟨"cid",.pub⟩,.var ⟨"pw",.fresh⟩,.var ⟨"secret",.fresh⟩]
  have ha' := hact a (by decide)
  obtain ⟨U,V,vs,ws,ri,acts,hprev,hstep,ha,ho,hfresh,hx⟩ := pwAligned_origin_step S tr ns hrun j _ ha'
  obtain ⟨r,τ,ag,hr,hτ,hEq,hag,hage,hpre⟩ := pwAligned_ground_action_source U ri V acts _ hstep ha ho
  have hsrc := pwClientRegisterAct_source r hr ag hag hage.1.symm
  subst r
  have hnf := hstep.not_newFresh (fun u hu => by
    obtain ⟨v,hv,hrel⟩ := hEq.2.2.2.mem hu
    change v ∈ rule_client_register.concs.map (Fact.subst τ) at hv
    obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.1 hv
    have hh := pwNonFresh_concs _ hr q hq
    rwa [congrArg FactSymbol.name hrel.1])
  have hws : ws = vs := by
    rcases hfresh with ⟨_,h⟩ | ⟨x,hx,_,_⟩
    · exact h
    · exact (hnf x hx).elim
  subst ws
  have hxx := pwExtends_trans _ _ _ _ _ _ _ _ _ hx hext
  have hext' := pwExtends_trans U (tr.take j) vs V (tr.take j ++ [acts]) vs T full ms (pwExtends.step acts pwExtends.same hstep ha hnf) hxx
  have hsec_ne : τ ⟨"secret",.fresh⟩ ≠ exN n := by
    intro hs
    let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
    obtain ⟨u,hu,heq⟩ := hpre p (by decide)
    have hsub : p.subst τ = pwClient0 (τ ⟨"cid",.pub⟩) (τ ⟨"pw",.fresh⟩) (exN n) := by
      change pwClient0 (τ ⟨"cid",.pub⟩) (τ ⟨"pw",.fresh⟩) (τ ⟨"secret",.fresh⟩) = _
      rw [hs]
    exact pwAligned_client_secret_not_password U (tr.take j) vs hprev T full ms hext' n i hreg u hu _ _ (hsub ▸ heq)
  have hargs : svrEq (σ ⟨"cid",.pub⟩) (τ ⟨"cid",.pub⟩) ∧ svrEq (σ ⟨"pw",.fresh⟩) (τ ⟨"pw",.fresh⟩) ∧ svrEq (σ ⟨"secret",.fresh⟩) (τ ⟨"secret",.fresh⟩) := pwReg_action_arguments τ ag _ _ _ hag hage
  have hσsec : σ ⟨"secret",.fresh⟩ ≠ exN n := by
    intro hs
    obtain ⟨m,hm⟩ := pwFresh_val τ hτ ⟨"secret",.fresh⟩ rfl
    have hh := hargs.2.2
    rw [hs,hm] at hh
    exact hsec_ne (hm.trans (congrArg Term.const (pwConst_inj _ _ hh).symm))
  have shares : ∀ (v s : Var), exA "SencShare" false [.var ⟨"pw",.fresh⟩,.var v,.var s] ∈ rule_client_register.acts → σ v ≠ exN n := by
    intro v s hm hval
    have hp := hact _ hm
    change pwOccurs tr j (exA "SencShare" false [σ ⟨"pw",.fresh⟩,σ v, σ s]) at hp
    rw [hval] at hp
    exact pwNoSencShareUsesPassword S tr ns hrun T full ms hext n i hreg j _ _ hp
  rcases pwRegister_guess_possible_candidate_shapes n tr σ g t hσ hg he hpath with h|h|h|h|h
  · exact h
  · exact (hσsec h).elim
  · exact (shares ⟨"s_enc1",.fresh⟩ ⟨"sid1",.pub⟩ (by decide) h).elim
  · exact (shares ⟨"s_enc2",.fresh⟩ ⟨"sid2",.pub⟩ (by decide) h).elim
  · exact (shares ⟨"s_enc3",.fresh⟩ ⟨"sid3",.pub⟩ (by decide) h).elim

def pwLaneExp (a b : ExCarrier) : ExCarrier := fun i => a i * exPos (b (if i = 0 then 1 else i))
def pwLaneFn (f : FunctionSymbol) (xs : List ExCarrier) : ExCarrier :=
  if f = ⟨"exp",2⟩ then match xs with
    | [a,b] => pwLaneExp a b
    | _ => exMFn' f xs
  else exMFn' f xs
def pwLaneModel (C : Const → ExCarrier) : Model := ⟨ExCarrier,C,pwLaneFn⟩

theorem pwLane_sat : ∀ C : Const → ExCarrier, (pwLaneModel C).Satisfies thy.equations := by
  intro C e he ρ
  have orig := pwModel_reconst C e he ρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
  all_goals try exact orig
  · funext i
    let j := if i = 0 then 1 else i
    change (ρ ⟨"x.1",.msg⟩ i * exPos (ρ ⟨"x.2",.msg⟩ j)) * exPos (ρ ⟨"x.3",.msg⟩ j) = ρ ⟨"x.1",.msg⟩ i * exPos (exSigned (exPos (ρ ⟨"x.2",.msg⟩ j) * exPos (ρ ⟨"x.3",.msg⟩ j)))
    rw [ex_pos_signed (Rat.mul_pos (ex_pos _) (ex_pos _)),Rat.mul_assoc]
  · funext i
    exact Rat.zero_mul _
  · funext i
    let j := if i = 0 then 1 else i
    change ρ ⟨"x",.msg⟩ i * exPos (exSigned (exPos (ρ ⟨"y",.msg⟩ j) + exPos (ρ ⟨"z",.msg⟩ j))) = ρ ⟨"x",.msg⟩ i * exPos (ρ ⟨"y",.msg⟩ j) + ρ ⟨"x",.msg⟩ i * exPos (ρ ⟨"z",.msg⟩ j)
    rw [ex_pos_signed (pwRat_pos_add _ _ (ex_pos _) (Rat.le_of_lt (ex_pos _))),Rat.mul_add]
  · funext i
    exact Rat.add_mul ..

theorem pwLane_exp_component : ∀ X Y a b, (pwLaneModel X).eval (fun _ _ => 0) a = (pwLaneModel Y).eval (fun _ _ => 0) a → (∀ i, i ≠ 0 → (pwLaneModel X).eval (fun _ _ => 0) b i = (pwLaneModel Y).eval (fun _ _ => 0) b i) → (pwLaneModel X).eval (fun _ _ => 0) (exBin "exp" a b) = (pwLaneModel Y).eval (fun _ _ => 0) (exBin "exp" a b) := by
  intro X Y a b ha hb
  funext i
  let j := if i = 0 then 1 else i
  have hj : j ≠ 0 := by
    dsimp [j]
    split <;> simp_all
  change (pwLaneModel X).eval (fun _ _ => 0) a i * exPos ((pwLaneModel X).eval (fun _ _ => 0) b j) = (pwLaneModel Y).eval (fun _ _ => 0) a i * exPos ((pwLaneModel Y).eval (fun _ _ => 0) b j)
  rw [ha,hb j hj]

theorem pwClient0_requires_spent : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n f, f ∈ S → ∀ c s, Fact.EqE thy.equations thy.sig (pwClient0 c (exN n) s) f → pwNameSpent S ns n := by
  intro S tr ns hrun n f hf c s he
  obtain ⟨i,hi⟩ := pwClient0_human S tr ns hrun n f hf c s he
  exact pwHuman_occurrence_spent S tr ns hrun i n hi

def pwIndexedExp (φ : Nat → Nat) (a b : ExCarrier) : ExCarrier := fun i => a i * exPos (b (φ i))
def pwIndexedFn (φ : Nat → Nat) (f : FunctionSymbol) (xs : List ExCarrier) : ExCarrier :=
  if f = ⟨"exp",2⟩ then match xs with
    | [a,b] => pwIndexedExp φ a b
    | _ => exMFn' f xs
  else exMFn' f xs
def pwIndexedModel (φ : Nat → Nat) (C : Const → ExCarrier) : Model := ⟨ExCarrier,C,pwIndexedFn φ⟩

theorem pwIndexed_sat : ∀ (φ : Nat → Nat) (C : Const → ExCarrier), (pwIndexedModel φ C).Satisfies thy.equations := by
  intro φ C e he ρ
  have ho := pwModel_reconst C e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
  all_goals try exact ho
  · funext i
    change (ρ ⟨"x.1",.msg⟩ i * exPos (ρ ⟨"x.2",.msg⟩ (φ i))) * exPos (ρ ⟨"x.3",.msg⟩ (φ i)) = ρ ⟨"x.1",.msg⟩ i * exPos (exSigned (exPos (ρ ⟨"x.2",.msg⟩ (φ i)) * exPos (ρ ⟨"x.3",.msg⟩ (φ i))))
    rw [ex_pos_signed (Rat.mul_pos (ex_pos _) (ex_pos _)),Rat.mul_assoc]
  · funext i
    exact Rat.zero_mul _
  · funext i
    change ρ ⟨"x",.msg⟩ i * exPos (exSigned (exPos (ρ ⟨"y",.msg⟩ (φ i)) + exPos (ρ ⟨"z",.msg⟩ (φ i)))) = ρ ⟨"x",.msg⟩ i * exPos (ρ ⟨"y",.msg⟩ (φ i)) + ρ ⟨"x",.msg⟩ i * exPos (ρ ⟨"z",.msg⟩ (φ i))
    rw [ex_pos_signed (pwRat_pos_add _ _ (ex_pos _) (Rat.le_of_lt (ex_pos _))),Rat.mul_add]
  · funext i
    exact Rat.add_mul ..

theorem pwPrequantum_send_precise_guess_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n i j, pwOccurs tr i (pwFact (exN n) (exN n)) → pwOccurs tr j (kFact (exN n)) → (∀ k < j, ¬ pwOccurs tr k pwPQ) → ∃ (k : Nat) (t : Term) (r : Rule) (σ : Subst) (g : Fact) (l : Nat), l < k ∧ k < j ∧ ((r = rule_client_register ∧ σ ⟨"pw",.fresh⟩ = exN n) ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) ∧ pwGuessPath n (tr.take k) t ∧ pwOccurs tr k (exA "BruteforceAttack" false [exN n,t]) := by
  intro S tr ns hrun n i j hreg hk hno
  obtain ⟨k,hkj,t,ht,hpath⟩ := pwPrequantum_send_requires_guess S tr ns hrun n i j hreg hk hno
  obtain ⟨U,us,hpre,hx,_,_,_⟩ := pwK_aligned_prestate S tr ns hrun j _ hk
  have takeocc : ∀ m f, m < j → (pwOccurs (tr.take j) m f ↔ pwOccurs tr m f) := by
    intro m f hm
    simp [pwOccurs,List.getElem?_take,hm]
  have hnp : ∀ m, ¬ pwOccurs (tr.take j) m pwPQ := by
    intro m ⟨a,ha,h⟩
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    simp only [List.length_take] at hlt
    have hm := lt_of_lt_of_le hlt (Nat.min_le_left j tr.length)
    exact hno m hm ((takeocc m pwPQ hm).1 ⟨a,ha,h⟩)
  obtain ⟨r,σ,g,l,hlk,hor,hσ,hg,he,ha⟩ := pwPrequantum_guess_not_phase1 U (tr.take j) us hpre hnp n k t ((takeocc k _ hkj).2 ht)
  refine ⟨k,t,r,σ,g,l,hlk,hkj,?_,hσ,hg,he,hpath,ht⟩
  rcases hor with rfl | rfl
  · left
    refine ⟨rfl,pwRegister_guess_same_password U (tr.take j) us hpre S tr ns hx n i hreg σ g l t hσ hg he ?_ ha⟩
    have hk' : (tr.take j).take k = tr.take k := by rw [List.take_take,Nat.min_eq_left (Nat.le_of_lt hkj)]
    have hp := pwGuessPath_append ((tr.take j).take k) n t (hk'.symm ▸ hpath) ((tr.take j).drop k)
    rwa [List.take_append_drop] at hp
  · exact .inr rfl

theorem pwPrequantum_send_requires_matching_client_actions : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n i j, pwOccurs tr i (pwFact (exN n) (exN n)) → pwOccurs tr j (kFact (exN n)) → (∀ k < j, ¬ pwOccurs tr k pwPQ) → (∃ l < j, ∃ c s, pwOccurs tr l (exA "ClientRegister" false [c,exN n,s])) ∨ (∃ l < j, ∃ c p, pwOccurs tr l (exA "ClientReconstructPhase2" false [c,p])) := by
  intro S tr ns hrun n i j hreg hsend hno
  obtain ⟨k,hkj,t,hg,hpath⟩ := pwPrequantum_send_requires_guess S tr ns hrun n i j hreg hsend hno
  obtain ⟨U,us,hpre,hx,_,_,_⟩ := pwK_aligned_prestate S tr ns hrun j _ hsend
  have transfer : ∀ m f, m < j → (pwOccurs (tr.take j) m f ↔ pwOccurs tr m f) := by
    intro m f hm
    simp [pwOccurs,List.getElem?_take,hm]
  have hnp : ∀ m, ¬ pwOccurs (tr.take j) m pwPQ := by
    intro m ⟨a,ha,h⟩
    have hlt := (List.getElem?_eq_some_iff.1 ha).1
    simp only [List.length_take] at hlt
    have hm := lt_of_lt_of_le hlt (Nat.min_le_left j tr.length)
    exact hno m hm ((transfer m pwPQ hm).1 ⟨a,ha,h⟩)
  obtain ⟨r,σ,g,l,hlk,hor,hσ,hg,he,ha⟩ := pwPrequantum_guess_not_phase1 U (tr.take j) us hpre hnp n k t ((transfer k _ hkj).2 hg)
  have hlj := Nat.lt_trans hlk hkj
  rcases hor with rfl | rfl
  · left
    have hp : pwGuessPath n (tr.take j) t := by
      have hk' : (tr.take j).take k = tr.take k := by rw [List.take_take,Nat.min_eq_left (Nat.le_of_lt hkj)]
      have hp := pwGuessPath_append ((tr.take j).take k) n t (hk'.symm ▸ hpath) ((tr.take j).drop k)
      rwa [List.take_append_drop] at hp
    have hw := pwRegister_guess_same_password U (tr.take j) us hpre S tr ns hx n i hreg σ g l t hσ hg he hp ha
    let a := exA "ClientRegister" false [.var ⟨"cid",.pub⟩,.var ⟨"pw",.fresh⟩,.var ⟨"secret",.fresh⟩]
    have hh := (transfer l (a.subst σ) hlj).1 (ha a (by decide))
    change pwOccurs tr l (exA "ClientRegister" false [σ ⟨"cid",.pub⟩,σ ⟨"pw",.fresh⟩,σ ⟨"secret",.fresh⟩]) at hh
    rw [hw] at hh
    exact ⟨l,hlj,_,_,hh⟩
  · right
    let a := exA "ClientReconstructPhase2" false [.var ⟨"cid",.pub⟩,.var ⟨"pw",.fresh⟩]
    exact ⟨l,hlj,σ ⟨"cid",.pub⟩,σ ⟨"pw",.fresh⟩,(transfer l (a.subst σ) hlj).1 (ha a (by decide))⟩

def pwResidualGate (r₀ : Rule) : Prop :=
  ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns →
    ∀ T full ms, pwExtends S tr ns T full ms → thy.Admissible (Trace.ofLists full) →
      ∀ (n sid : String) (i : Nat) (a b c : String),
        pwOccurs full i (pwFact (exN n) (exN n)) →
        pwOccurs full i (pwInvolved (exN n) (exP a) (exP b) (exP c)) →
        sid ∈ [a,b,c] → (∀ k, ¬ pwOccurs full k (pwComp (exP sid))) →
        (∀ k, ¬ pwOccurs tr k pwPQ) →
        ∀ (σ : Subst) (g : Fact) (k j : Nat) (t : Term),
          k < j → σ.valuation thy.sig → g ∈ r₀.concs →
          (r₀ = rule_client_register → σ ⟨"pw", .fresh⟩ = exN n) →
          Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) →
          (∀ f ∈ r₀.acts, pwOccurs tr k (f.subst σ)) →
          pwGuessPath n (tr.take j) t →
          pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) → False

theorem pwResidualGates_suffice : pwResidualGate rule_client_register → pwResidualGate rule_client_reconstruct_phase2 → thy.AllTraces lemma_pw_pre_quantum_secrecy := by
  intro hReg hRec
  apply pwGuessGate_suffices
  intro S tr ns hr T full ms hx had n sid i a b c hse hin hs hcomp hno j t hguess
  have hp := pwGuessEvent_path S tr ns hr j n t hguess
  obtain ⟨r,σ,g,k,hkj,hor,hσ,hg,he,ha⟩ := pwPrequantum_guess_not_phase1 S tr ns hr hno n j t hguess
  rcases hor with rfl | rfl
  · have ht := pwGuessPath_append (tr.take j) n t hp (tr.drop j)
    rw [List.take_append_drop] at ht
    have hw := pwRegister_guess_same_password S tr ns hr T full ms hx n i hse σ g k t hσ hg he ht ha
    exact hReg S tr ns hr T full ms hx had n sid i a b c hse hin hs hcomp hno σ g k j t hkj hσ hg (fun _ => hw) he ha hp hguess
  · refine hRec S tr ns hr T full ms hx had n sid i a b c hse hin hs hcomp hno σ g k j t hkj hσ hg ?_ he ha hp hguess
    intro h
    have heq : "client_reconstruct_phase2" = "client_register" := congrArg Rule.name h
    contradiction

theorem pwOccurs_strict_bound : ∀ tr i f, pwOccurs tr i f → i < tr.length := by
  intro tr i f ⟨a,ha,_⟩
  exact (List.getElem?_eq_some_iff.1 ha).1

theorem pwGateExpanded_sat : ∀ n b, (pwGateExpandedModel n b).Satisfies thy.equations := by
  intro n b e he ρ
  apply Prod.ext
  · rw [pwGateExpanded_projection,pwGateExpanded_projection]
    exact Prod.ext (pwModel_reconst (pwMaskVal b false) e he _) (pwModel_reconst (pwMaskVal b true) e he _)
  · let m (s : String) := (ρ ⟨s,.msg⟩).2
    let q (s : String) := (ρ ⟨s,.msg⟩).1
    have fst : ∀ a c, pwGateFst (pwGatePair a c) = a := by
      intro a c; funext i; simp [pwGateFst,pwGatePair]
    have snd : ∀ a c, pwGateSnd (pwGatePair a c) = c := by
      intro a c; funext i
      have hh : 2*i+2 = (2*i+1)+1 := by omega
      have hd : (2*i+1)/2 = i := by omega
      rw [pwGateSnd,hh]; simp [pwGatePair,hd]
    have e0 : exPos 0 = 1 := by simp [exPos,Rat.zero_add]
    have e1 : exSigned 1 = 0 := by simp [exSigned]; grind
    have mulP : ∀ x y, 0 < exPos x * exPos y := fun _ _ => Rat.mul_pos (ex_pos _) (ex_pos _)
    have addP : ∀ x y, 0 < exPos x + exPos y := fun _ _ => pwRat_pos_add _ _ (ex_pos _) (Rat.le_of_lt (ex_pos _))
    have invP : ∀ x, 0 < (exPos x)⁻¹ := fun _ => Rat.inv_pos.2 (ex_pos _)
    have invE : ∀ x, exPos x * (exPos x)⁻¹ = 1 := fun _ => Rat.mul_inv_cancel _ (Rat.ne_of_gt (ex_pos _))
    have mulC : ∀ x y, exSigned (exPos x * exPos y) = exSigned (exPos y * exPos x) := by intro; intro; rw [Rat.mul_comm]
    have mulA : ∀ x y z, exSigned (exPos (exSigned (exPos x * exPos y)) * exPos z) = exSigned (exPos x * exPos (exSigned (exPos y * exPos z))) := by
      intro x y z; rw [ex_pos_signed (mulP x y),ex_pos_signed (mulP y z),Rat.mul_assoc]
    have mul1 : ∀ x, exSigned (exPos x * exPos 0) = x := by intro x; rw [e0,Rat.mul_one,ex_signed_pos]
    have mulI : ∀ x, exSigned (exPos x * exPos (exSigned (exPos x)⁻¹)) = 0 := by intro x; rw [ex_pos_signed (invP x),invE,e1]
    have expA : ∀ x y z : Rat, x * exPos y * exPos z = x * exPos (exSigned (exPos y * exPos z)) := by intro x y z; rw [ex_pos_signed (mulP y z),Rat.mul_assoc]
    have exp1 : ∀ x : Rat, x * exPos 0 = x := by intro x; rw [e0,Rat.mul_one]
    have addC : ∀ x y, exSigned (exPos x + exPos y) = exSigned (exPos y + exPos x) := by intro; intro; rw [Rat.add_comm]
    have addA : ∀ x y z, exSigned (exPos (exSigned (exPos x + exPos y)) + exPos z) = exSigned (exPos x + exPos (exSigned (exPos y + exPos z))) := by intro x y z; rw [ex_pos_signed (addP x y),ex_pos_signed (addP y z),Rat.add_assoc]
    have mulD : ∀ x y z, exSigned (exPos x * exPos (exSigned (exPos y + exPos z))) = exSigned (exPos (exSigned (exPos x * exPos y)) + exPos (exSigned (exPos x * exPos z))) := by intro x y z; rw [ex_pos_signed (addP y z),ex_pos_signed (mulP x y),ex_pos_signed (mulP x z),Rat.mul_add]
    have expD : ∀ x y z : Rat, x * exPos (exSigned (exPos y + exPos z)) = x * exPos y + x * exPos z := by intro x y z; rw [ex_pos_signed (addP y z),Rat.mul_add]
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
    · exact fst (m "x.1") (m "x.2")
    · exact snd (m "x.1") (m "x.2")
    · exact fst (m "x.1") (m "x.2")
    · change (fun _ => pwGateMerge [m "x.1",m "x.2"]) = (fun _ => pwGateMerge [m "x.2",m "x.1"])
      congr 1
      funext i
      simp only [pwGateMerge,List.any_cons,List.any_nil,Bool.or_false]
      rw [Bool.or_comm]
    · exact congrArg (fun v : Rat × Rat => fun _ : Nat => v) (pwGateMerge_nested (m "x.1") (m "x.2") (m "x.3"))
    · funext i; exact Prod.ext (mulC (m "x.1" i).1 (m "x.2" i).1) (mulC (m "x.1" i).2 (m "x.2" i).2)
    · funext i; exact Prod.ext (mulA (m "x.1" i).1 (m "x.2" i).1 (m "x.3" i).1) (mulA (m "x.1" i).2 (m "x.2" i).2 (m "x.3" i).2)
    · funext i; exact Prod.ext (mul1 (m "x.1" i).1) (mul1 (m "x.1" i).2)
    · funext i; exact Prod.ext (mulI (m "x.1" i).1) (mulI (m "x.1" i).2)
    · funext i; exact Prod.ext (expA (m "x.1" i).1 ((q "x.2").1 i) ((q "x.3").1 i)) (expA (m "x.1" i).2 ((q "x.2").2 i) ((q "x.3").2 i))
    · funext i; exact Prod.ext (exp1 (m "x.1" i).1) (exp1 (m "x.1" i).2)
    · funext i; exact Prod.ext (Rat.zero_mul (exPos ((q "x.1").1 i))) (Rat.zero_mul (exPos ((q "x.1").2 i)))
    · rfl
    · exact fst (m "m") (pwGatePair (m "r") (m "sk"))
    · funext i; exact Prod.ext (addC (m "x" i).1 (m "y" i).1) (addC (m "x" i).2 (m "y" i).2)
    · funext i; exact Prod.ext (addA (m "x" i).1 (m "y" i).1 (m "z" i).1) (addA (m "x" i).2 (m "y" i).2 (m "z" i).2)
    · funext i; exact Prod.ext (mulD (m "x" i).1 (m "y" i).1 (m "z" i).1) (mulD (m "x" i).2 (m "y" i).2 (m "z" i).2)
    · funext i; exact Prod.ext (Rat.add_comm (m "x" i).1 (m "y" i).1) (Rat.add_comm (m "x" i).2 (m "y" i).2)
    · funext i; exact Prod.ext (Rat.add_assoc (m "x" i).1 (m "y" i).1 (m "z" i).1) (Rat.add_assoc (m "x" i).2 (m "y" i).2 (m "z" i).2)
    · funext i; exact Prod.ext (Rat.add_zero (m "x" i).1) (Rat.add_zero (m "x" i).2)
    · funext i; exact Prod.ext (Rat.add_neg_cancel (m "x" i).1) (Rat.add_neg_cancel (m "x" i).2)
    · funext i; exact Prod.ext (expD (m "x" i).1 ((q "y").1 i) ((q "z").1 i)) (expD (m "x" i).2 ((q "y").2 i) ((q "z").2 i))
    · funext i; exact Prod.ext (Rat.add_mul (m "x" i).1 (m "y" i).1 (exPos ((q "z").1 i))) (Rat.add_mul (m "x" i).2 (m "y" i).2 (exPos ((q "z").2 i)))

theorem pwGateExpanded_constructor_good : ∀ (f : FunctionSymbol) (xs : List pwGateCarrier) x, f ∈ pwGuessConstructors → x ∈ xs → pwGateOk (x.2 0) → pwGateOk ((pwGateExpandedFn f xs).2 0) := by
  have merge : ∀ (xs : List pwGateMark) x, x ∈ xs → pwGateOk (x 0) → pwGateOk (pwGateMerge xs) := fun xs x hm hk => (pwGateMerge_iff xs).2 ⟨x,hm,hk⟩
  intro f xs x hf hx hk
  have hex : f ≠ ⟨"exp",2⟩ := by intro h; subst f; exact (by decide : (⟨"exp",2⟩ : FunctionSymbol) ∉ pwGuessConstructors) hf
  have hd : ¬ (f.name = "mult" ∨ f.name = "sadd" ∨ f.name = "inv") := by
    simp only [pwGuessConstructors,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  unfold pwGateExpandedFn pwGateFn
  rw [if_neg hd]
  simp only [hex,if_false]
  by_cases hlen : f.arity = xs.length
  · rw [if_neg (fun h => h.2 hlen)]
    simp only [pwGuessConstructors,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,ds⟩⟩⟩⟩ <;> simp at hlen
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    all_goals rcases hx with rfl | hx <;> try rcases hx with rfl | rfl
    all_goals simp only [List.map_cons,List.map_nil,pwGateMarkFn,FunctionSymbol.name, true_or,or_true,or_false, if_true,if_false, String.reduceEq, Prod.snd, pwGatePair]
    all_goals first | (apply merge _ x.2 <;> solve | simp | exact hk) | skip
    · exact merge _ (pwGatePair x.2 c.2) (by simp) (merge _ x.2 (by simp) hk)
    · exact merge _ (pwGatePair b.2 x.2) (by simp) (merge _ x.2 (by simp) hk)
  · rw [if_pos ⟨hf,hlen⟩]
    exact merge _ x.2 (List.mem_map_of_mem hx) hk

theorem pwGateGuess_good : ∀ n b tr t, (∀ j v, pwOccurs tr j (kFact v) → pwMaskTerm b v) → pwGuessPath n tr t → pwGateOk ((pwGateExpandedEval n b t).2 0) := by
  intro n b tr t hs hp
  induction hp with
  | seed =>
    change pwGateOk (pwGateFlag (decide (Const.fresh n = .fresh n)))
    exact (pwGateFlag_iff _).2 (by simp)
  | @construct f xs x hf hm hp ih =>
    have ev : pwGateExpandedEval n b (.app f xs) = pwGateExpandedFn f (xs.map (pwGateExpandedEval n b)) := Model.eval_app (pwGateExpandedModel n b) _ f xs
    rw [ev]
    exact pwGateExpanded_constructor_good f _ (pwGateExpandedEval n b x) hf (List.mem_map_of_mem hm) ih
  | @exp u v hp hk ih =>
    obtain ⟨j,hj⟩ := hk
    have h := hs j v hj
    have pv := pwGateExpanded_projection n b (fun _ => ((fun _ => 0, fun _ => 0), fun _ => (0,0))) v
    change (pwGateExpandedEval n b v).1 = _ at pv
    have h01 : (pwGateExpandedEval n b v).1.1 0 = (pwGateExpandedEval n b v).1.2 0 := by
      rw [pv]
      exact congrFun h 0
    change pwGateOk (((pwGateExpandedEval n b u).2 0).1 * exPos ((pwGateExpandedEval n b v).1.1 0), ((pwGateExpandedEval n b u).2 0).2 * exPos ((pwGateExpandedEval n b v).1.2 0))
    exact ⟨by rw [h01, ih.1], Rat.mul_pos ih.2 (ex_pos _)⟩
  | @eq u v hp he ih =>
    have h : pwGateExpandedEval n b u = pwGateExpandedEval n b v := Model.eval_sound (pwGateExpanded_sat n b) _ he
    rwa [← h]

theorem pwGateGuess_excludes_challenge : ∀ n b tr c s p, (∀ j v, pwOccurs tr j (kFact v) → pwMaskTerm b v) → ¬ pwGuessPath n tr (exUn "h" (exBin "pair" (exP c) (exBin "pair" (exP s) (exBin "exp" (exUn "h" (exN p)) (exN b))))) := by
  intro n b tr c s p hK h
  have good := pwGateGuess_good n b tr _ hK h
  let F := pwGateExpandedEval n b
  let P := fun (a d : Term) => exBin "pair" a d
  let x := exBin "exp" (exUn "h" (exN p)) (exN b)
  have pc : ¬ pwGateOk ((F (exP c)).2 0) := by change ¬ pwGateOk (pwGateFlag false); simp [pwGateFlag_iff]
  have ps : ¬ pwGateOk ((F (exP s)).2 0) := by change ¬ pwGateOk (pwGateFlag false); simp [pwGateFlag_iff]
  have bare : ∀ a, pwGateOk ((F (exUn "h" a)).2 0) → pwGateOk ((F a).2 0) := by
    intro a ha
    change pwGateOk (pwGateMerge [(F a).2]) at ha
    obtain ⟨v,hv,hv'⟩ := (pwGateMerge_iff _).1 ha
    simpa [List.mem_singleton.1 hv] using hv'
  have pair : ∀ a d, pwGateOk ((F (P a d)).2 0) → pwGateOk ((F a).2 0) ∨ pwGateOk ((F d).2 0) := by
    intro a d ha
    change pwGateOk (pwGateMerge [(F a).2,(F d).2]) at ha
    obtain ⟨v,hv,hv'⟩ := (pwGateMerge_iff _).1 ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact .inl hv'
    · exact .inr hv'
  have hx : pwGateOk ((F x).2 0) := ((pair _ _ (bare _ good)).resolve_left pc |> pair _ _).resolve_left ps
  let r := ((F (exUn "h" (exN p))).2 0).1
  have eqflag : ∀ k : Bool, (pwGateFlag k).1 = (pwGateFlag k).2 := by intro k; cases k <;> rfl
  have heq : ((F (exUn "h" (exN p))).2 0).1 = ((F (exUn "h" (exN p))).2 0).2 := eqflag _
  change r * exPos (pwMaskVal b false (.fresh b) 0) = ((F (exUn "h" (exN p))).2 0).2 * exPos (pwMaskVal b true (.fresh b) 0) ∧ 0 < r * exPos (pwMaskVal b false (.fresh b) 0) at hx
  rw [← heq] at hx
  simp [pwMaskVal] at hx
  have h0 : exPos 0 = 1 := by simp [exPos,Rat.zero_add]
  have h1 : exPos 1 = 2 := by unfold exPos; grind
  rw [h0,h1,Rat.mul_one] at hx
  grind

def pwChallengeTerm (c s p b : Term) : Term := exUn "h" (exBin "pair" c (exBin "pair" s (exBin "exp" (exUn "h" p) b)))
def pwClientTwo (c p a d e b : Term) : Fact := exA "Client_2" false [c,p,a,d,e,b]

theorem pwClientTwo_source : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"Client_2",false,6⟩ → r = rule_client_reconstruct_phase1 := by
  intro r hr g hg he
  rcases hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals first | rfl | (exfalso; apply (show ∀ f ∈ _, f.symbol ≠ ⟨"Client_2",false,6⟩ from by decide) g hg he)
    · simp [MD.out] at hg; subst g; contradiction
    · simp [MD.inn] at hg; subst g; contradiction
    · simp [MD.fresh] at hg; subst g; contradiction
    · simp [MD.pub] at hg; subst g; contradiction
    · simp [MD.fn] at hg; subst g; have hh : "K" = "Client_2" := congrArg FactSymbol.name he; contradiction
  · have heq : r = freshRule := hf
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwClientTwo_blind_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, ∀ c p a d e b, Fact.EqE thy.equations thy.sig (pwClientTwo c p a d e b) f → ∃ j, pwOccurs tr j (pwBlindFact b) := by
  let inv := fun (S : List Fact) (tr : List (List Fact)) => ∀ f ∈ S, ∀ c p a d e b, Fact.EqE thy.equations thy.sig (pwClientTwo c p a d e b) f → ∃ j, pwOccurs tr j (pwBlindFact b)
  have step : ∀ S ri U tr (acts : List Fact), LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → inv S tr → inv U (tr ++ [acts]) := by
    intro S ri U tr acts hst ha ih f hf c p a d e b he
    obtain ⟨r,hr,σ,hσ,hEq,_,hnext⟩ := pwStep_ground_spec S ri U hst
    rcases hnext f hf with ho | ⟨g,hg,hfg⟩
    · obtain ⟨i,as,hget,hh⟩ := ih f ho c p a d e b he
      exact ⟨i,as,by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1],hh⟩
    · have ht := he.trans hfg
      have hs := pwClientTwo_source r hr g hg ht.1.symm
      subst r
      have hsym := congrArg FactSymbol.name ht.1.symm
      change g.symbol.name = "Client_2" at hsym
      simp [rule_client_reconstruct_phase1] at hg
      repeat' rcases hg with hg | hg
      all_goals try (exfalso; exact (show _ ≠ _ from by decide) hsym)
      have hargs : List.Forall₂ svrEq [c,p,a,d,e,b] [σ ⟨"cid",.pub⟩,σ ⟨"pw",.fresh⟩,σ ⟨"sid1",.pub⟩,σ ⟨"sid2",.pub⟩,σ ⟨"sid3",.pub⟩,σ ⟨"b",.fresh⟩] := ht.2
      simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
      let v := pwBlindFact (.var ⟨"b",.fresh⟩)
      have hm : v ∈ rule_client_reconstruct_phase1.acts := by decide
      have hv := pwStep_ground_actions S ri U tr acts _ σ hEq ha hst v hm
      have he' : Fact.EqE thy.equations thy.sig (pwBlindFact b) (v.subst σ) := ⟨rfl,.cons hargs.2.2.2.2.2 .nil⟩
      exact ⟨tr.length,pwOccurs_transport _ _ _ _ he' hv⟩
  intro S tr ns hrun
  change inv S tr
  induction hrun with
  | nil => simp [inv]
  | step acts prev hst ha hn ih => exact step _ _ _ _ acts hst ha ih
  | fresh acts x prev hst ha hx hn ih => exact step _ _ _ _ acts hst ha ih

theorem pwReconstruct_second_step_challenge_not_guess : ∀ S tr ns ri U (acts : List Fact) (σ : Subst) T full ms, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (rule_client_reconstruct_phase2.subst σ) → σ.valuation thy.sig → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (tr ++ [acts]) ns T full ms → (∀ j, ¬ pwOccurs full j pwPQ) → ∀ n (v : Var), v.sort = .pub → ¬ pwGuessPath n full (pwChallengeTerm (σ ⟨"cid",.pub⟩) (σ v) (σ ⟨"pw",.fresh⟩) (σ ⟨"b",.fresh⟩)) := by
  intro S tr ns ri U acts σ T full ms hr hst ha he hσ hnf hx hno n v hv hp
  let p := pwClientTwo (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"sid1",.pub⟩) (.var ⟨"sid2",.pub⟩) (.var ⟨"sid3",.pub⟩) (.var ⟨"b",.fresh⟩)
  have hm : p ∈ rule_client_reconstruct_phase2.prems := by decide
  obtain ⟨f,hf,hfe⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hm)
  obtain ⟨b,hb⟩ := pwFresh_val σ hσ ⟨"b",.fresh⟩ rfl
  have hf' : Fact.EqE thy.equations thy.sig (pwClientTwo (σ ⟨"cid",.pub⟩) (σ ⟨"pw",.fresh⟩) (σ ⟨"sid1",.pub⟩) (σ ⟨"sid2",.pub⟩) (σ ⟨"sid3",.pub⟩) (exN b)) f := by
    rw [← hb]
    exact hfe
  obtain ⟨i,hi⟩ := pwClientTwo_blind_origin S tr ns hr f (hst.mem_prem hf) _ _ _ _ _ _ hf'
  have hxt : pwExtends S tr ns U (tr ++ [acts]) ns := pwExtends.step acts pwExtends.same hst ha hnf
  have hxt' := pwExtends_trans _ _ _ _ _ _ _ _ _ hxt hx
  obtain ⟨tail,htail⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hxt'
  have hif : pwOccurs full i (pwBlindFact (exN b)) := by
    obtain ⟨l,hl,ho⟩ := hi
    exact ⟨l,by rwa [htail,List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1],ho⟩
  have hr' := pwExtends_replay _ _ _ _ _ _ hxt' hr
  have hmask := pwBlind_all_sends_masked T full ms hr' T full ms pwExtends.same b i hif hno
  obtain ⟨c,hc⟩ := pwPub_val σ hσ ⟨"cid",.pub⟩ rfl
  obtain ⟨s,hs⟩ := pwPub_val σ hσ v hv
  obtain ⟨w,hw⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  rw [hc,hs,hw,hb] at hp
  exact pwGateGuess_excludes_challenge n b full c s w hmask hp

def pwRegAuth (σ : Subst) : Term :=
  let p := σ ⟨"pw",.fresh⟩
  let z := exBin "sadd" (σ ⟨"koprf1",.fresh⟩) (exBin "sadd" (σ ⟨"koprf2",.fresh⟩) (σ ⟨"koprf3",.fresh⟩))
  exUn "h" (exBin "pair" p (exBin "exp" (exUn "h" p) z))
def pwRegKenc (σ : Subst) : Term :=
  exBin "KDF" (exBin "union" (exBin "union" (σ ⟨"s_enc1",.fresh⟩) (σ ⟨"s_enc2",.fresh⟩)) (σ ⟨"s_enc3",.fresh⟩)) (pwRegAuth σ)
def pwRegCandidateTerms (σ : Subst) : List Term :=
  [exBin "senc" (σ ⟨"secret",.fresh⟩) (pwRegKenc σ), σ ⟨"secret",.fresh⟩, pwRegKenc σ,
   exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP "1")), exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP "2")), exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP "3"))]

theorem pwRegCandidate_terms_exact : ∀ (σ : Subst) g t, g ∈ rule_client_register.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) → ∃ u ∈ pwRegCandidateTerms σ, svrEq t u := by
  set_option maxHeartbeats 4000000 in
    intro σ g t hg he
    have hsym : g.symbol = (⟨"BruteforceCandidate",true,1⟩ : FactSymbol) := he.1.symm
    simp [rule_client_register] at hg
    repeat' rcases hg with hg | hg
    all_goals try (exfalso; exact (show _ ≠ _ from by decide) hsym)
    all_goals refine ⟨_,?_,(Forall2.cons_iff _).1 he.2 |>.1⟩
    all_goals simp only [pwRegCandidateTerms,List.mem_cons,List.not_mem_nil,or_false]
    all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (.inl rfl))) | exact .inr (.inr (.inr (.inr (.inl rfl)))) | exact .inr (.inr (.inr (.inr (.inr rfl))))

theorem pwRegistration_action_distinct_names : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i c n, ¬ pwOccurs tr i (exA "ClientRegister" false [c,exN n,exN n]) := by
  intro S tr ns hr i c n ho
  obtain ⟨U,V,vs,ws,ri,acts,hpre,hst,ha,hact,_,_⟩ := pwAligned_origin_step S tr ns hr i _ ho
  obtain ⟨r,σ,g,hr',hσ,hEq,hg,he,_⟩ := pwAligned_ground_action_source U ri V acts _ hst ha hact
  have hs := pwClientRegisterAct_source r hr' g hg he.1.symm
  subst r
  obtain ⟨_,hp,hs⟩ := pwReg_action_arguments σ g c (exN n) (exN n) hg he
  obtain ⟨p,hp'⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  obtain ⟨s,hs'⟩ := pwFresh_val σ hσ ⟨"secret",.fresh⟩ rfl
  rw [hp'] at hp
  rw [hs'] at hs
  have heq := (pwConst_inj (.fresh n) (.fresh p) hp).symm.trans (pwConst_inj (.fresh n) (.fresh s) hs)
  exact pwRegistration_distinct_secret U (tr.take i) vs ri V σ hpre hst hEq hσ (hp'.trans ((congrArg Term.const heq).trans hs'.symm))

theorem pwRegistered_candidate_not_plain_secret : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ (σ : Subst) n k, σ.valuation thy.sig → σ ⟨"pw",.fresh⟩ = exN n → (∀ a ∈ rule_client_register.acts, pwOccurs tr k (a.subst σ)) → ¬ pwGuessPath n tr (σ ⟨"secret",.fresh⟩) := by
  intro S tr ns hr σ n k hσ hn hacts hp
  obtain ⟨s,hs⟩ := pwFresh_val σ hσ ⟨"secret",.fresh⟩ rfl
  have hne : n ≠ s := by
    intro h
    subst s
    let a : Fact := exA "ClientRegister" false [.var ⟨"cid",.pub⟩,.var ⟨"pw",.fresh⟩,.var ⟨"secret",.fresh⟩]
    have ha := hacts a (by decide)
    change pwOccurs tr k (exA "ClientRegister" false [σ ⟨"cid",.pub⟩,σ ⟨"pw",.fresh⟩,σ ⟨"secret",.fresh⟩]) at ha
    rw [hn,hs] at ha
    exact pwRegistration_action_distinct_names S tr ns hr k _ n ha
  exact pwGuessPath_not_other_name n s tr _ hne hp (EqE.of_eq hs)

theorem pwRegister_guess_nontrivial_candidate : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ (σ : Subst) n k g t, σ.valuation thy.sig → σ ⟨"pw",.fresh⟩ = exN n → (∀ a ∈ rule_client_register.acts, pwOccurs tr k (a.subst σ)) → g ∈ rule_client_register.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) → pwGuessPath n tr t → svrEq t (exBin "senc" (σ ⟨"secret",.fresh⟩) (pwRegKenc σ)) ∨ svrEq t (pwRegKenc σ) ∨ ∃ d ∈ (["1","2","3"] : List String), svrEq t (exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP d))) := by
  intro S tr ns hr σ n k g t hσ hpn ha hg he hp
  obtain ⟨u,hu,heq⟩ := pwRegCandidate_terms_exact σ g t hg he
  simp only [pwRegCandidateTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl heq
  · exact (pwRegistered_candidate_not_plain_secret S tr ns hr σ n k hσ hpn ha (.eq hp heq)).elim
  · exact .inr (.inl heq)
  · exact .inr (.inr ⟨"1",by simp,heq⟩)
  · exact .inr (.inr ⟨"2",by simp,heq⟩)
  · exact .inr (.inr ⟨"3",by simp,heq⟩)

def pwPhaseTwoChallenge (σ : Subst) (v : String) : Term := pwChallengeTerm (σ ⟨"cid",.pub⟩) (σ ⟨v,.pub⟩) (σ ⟨"pw",.fresh⟩) (σ ⟨"b",.fresh⟩)
def pwPhaseTwoAuth (σ : Subst) : Term :=
  exUn "h" (exBin "pair" (σ ⟨"pw",.fresh⟩)
    (exBin "exp" (exBin "padd" (σ ⟨"z1",.msg⟩) (exBin "padd" (σ ⟨"z2",.msg⟩) (σ ⟨"z3",.msg⟩)))
      (exUn "inv" (σ ⟨"b",.fresh⟩))))
def pwPhaseTwoPayload (σ : Subst) (v r d : String) : Term :=
  exBin "pair" (.app ⟨"revealSign",3⟩ [pwPhaseTwoChallenge σ v, σ ⟨r,.fresh⟩, exBin "KDF" (pwPhaseTwoAuth σ) (exP d)]) (exUn "pk" (σ ⟨r,.fresh⟩))
def pwPhaseTwoCandidateTerms (σ : Subst) : List Term :=
  [pwPhaseTwoChallenge σ "sid1", pwPhaseTwoChallenge σ "sid2", pwPhaseTwoChallenge σ "sid3",
    pwPhaseTwoPayload σ "sid1" "r1" "1", pwPhaseTwoPayload σ "sid2" "r2" "2", pwPhaseTwoPayload σ "sid3" "r3" "3"]

theorem pwPhaseTwoCandidate_terms_exact : ∀ (σ : Subst) g t, g ∈ rule_client_reconstruct_phase2.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) → ∃ u ∈ pwPhaseTwoCandidateTerms σ, svrEq t u := by
  intro σ g t hg he
  have hsym : g.symbol = (⟨"BruteforceCandidate",true,1⟩ : FactSymbol) := he.1.symm
  simp [rule_client_reconstruct_phase2] at hg
  repeat' rcases hg with hg | hg
  all_goals try (exfalso; exact (show _ ≠ _ from by decide) hsym)
  all_goals refine ⟨_,?_,(Forall2.cons_iff _).1 he.2 |>.1⟩
  all_goals simp only [pwPhaseTwoCandidateTerms,List.mem_cons,List.not_mem_nil,or_false]
  all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (.inl rfl))) | exact .inr (.inr (.inr (.inr (.inl rfl)))) | exact .inr (.inr (.inr (.inr (.inr rfl))))

theorem pwGuessPath_registration_key_without_sends : ∀ n (σ : Subst) (tr : List (List Fact)) d, σ ⟨"pw",.fresh⟩ = exN n → pwGuessPath n tr (exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP d))) := by
  intro n σ tr d h
  let p := σ ⟨"pw",.fresh⟩
  let sum := exBin "sadd" (σ ⟨"koprf1",.fresh⟩) (exBin "sadd" (σ ⟨"koprf2",.fresh⟩) (σ ⟨"koprf3",.fresh⟩))
  let e := exBin "exp" (exUn "h" p) sum
  have hp : pwGuessPath n tr p := by dsimp only [p]; rw [h]; exact .seed
  have hp' : pwGuessPath n tr (exBin "pair" p e) := pwGuessPath.construct (f := ⟨"pair",2⟩) (xs := [p,e]) (x := p) (by decide) (by simp) hp
  have hh : pwGuessPath n tr (pwRegAuth σ) := pwGuessPath.construct (f := ⟨"h",1⟩) (xs := [exBin "pair" p e]) (by decide) (by simp) hp'
  have hk : pwGuessPath n tr (exBin "KDF" (pwRegAuth σ) (exP d)) := pwGuessPath.construct (f := ⟨"KDF",2⟩) (xs := [pwRegAuth σ,exP d]) (x := pwRegAuth σ) (by decide) (by simp) hh
  exact pwGuessPath.construct (f := ⟨"pk",1⟩) (xs := [exBin "KDF" (pwRegAuth σ) (exP d)]) (by decide) (by simp) hk

inductive pwGuessDerivation (tr : List (List Fact)) : Term → Term → Prop where
  | transition (r : Rule) (σ : Subst) (g : Fact) (v t : Term) :
      r ∈ thy.protocol ∪ {freshRule} → σ.valuation thy.sig → g ∈ r.concs →
      Fact.EqE thy.equations thy.sig (pwGuessFact v t) (g.subst σ) →
      (∀ p ∈ r.prems, ∀ v' t', (p.subst σ) = pwGuessFact v' t' → pwGuessDerivation tr v' t') →
      (∀ p ∈ r.prems, ∀ t', (p.subst σ) = exA "In" false [t'] → ∃ j, pwOccurs tr j (kFact t')) →
      (∀ p ∈ r.prems, ∀ t', (p.subst σ) = exA "In" true [t'] → False) →
      pwGuessDerivation tr v t

theorem pwGuessDerivation_append : ∀ tr v t, pwGuessDerivation tr v t → ∀ suff, pwGuessDerivation (tr ++ suff) v t := by
  intro tr v t h
  induction h with
  | transition r σ g v t hr hσ hg he hd hs hn ih =>
    intro suff
    refine .transition r σ g v t hr hσ hg he (fun p hp v' t' heq => ih p hp v' t' heq suff) ?_ hn
    intro p hp t' heq
    obtain ⟨i,as,hget,hact⟩ := hs p hp t' heq
    exact ⟨i,as,by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hget).1],hact⟩

theorem pwNoPersistentIn : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, f.symbol ≠ ⟨"In",true,1⟩ := by
  have no : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol ≠ ⟨"In",true,1⟩ := by
    intro r hr g hg he
    rcases hr with hp | hf
    · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
      · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
        repeat' rcases h with h|h
        all_goals try subst r
        all_goals exact (show ∀ a ∈ _, a.symbol ≠ ⟨"In",true,1⟩ from by decide) g hg he
      · simp [MD.out] at hg; subst g; contradiction
      · simp [MD.inn] at hg; subst g; contradiction
      · simp [MD.fresh] at hg; subst g; contradiction
      · simp [MD.pub] at hg; subst g; contradiction
      · simp [MD.fn] at hg; subst g; have hh : "K" = "In" := congrArg FactSymbol.name he; contradiction
    · have heq : r = freshRule := hf
      subst r
      simp [freshRule] at hg
      subst g
      contradiction
  have step : ∀ S T ri, LStep thy.equations thy.sig thy.protocol S ri T → (∀ f ∈ S, f.symbol ≠ ⟨"In",true,1⟩) → ∀ f ∈ T, f.symbol ≠ ⟨"In",true,1⟩ := by
    intro S T ri hs ih f hf he
    obtain ⟨r,hr,σ,hσ,hEq,_,hnext⟩ := pwStep_ground_spec S ri T hs
    rcases hnext f hf with ho | ⟨g,hg,hfg⟩
    · exact ih f ho he
    · exact no r hr g hg (hfg.1.symm.trans he)
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts prev hs ha hn ih => exact step _ _ _ hs ih
  | fresh acts x prev hs ha hx hn ih => exact step _ _ _ hs ih

theorem pwGuessDerivation_state : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ v t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact v t) f → pwGuessDerivation tr v t := by
  let pred := fun (S : List Fact) (tr : List (List Fact)) => ∀ v t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact v t) f → pwGuessDerivation tr v t
  have step : ∀ S ri U tr ns (acts : List Fact), Run thy.equations thy.sig thy.protocol S tr ns → pred S tr → LStep thy.equations thy.sig thy.protocol S ri U → pred U (tr ++ [acts]) := by
    intro S ri U tr ns acts hrun ih hst v t f hf he
    apply pwGuessDerivation_append tr v t _ [acts]
    obtain ⟨r,hr,σ,hσ,hEq,hpre,hnext⟩ := pwStep_ground_spec S ri U hst
    rcases hnext f hf with ho | ⟨g,hg,hfg⟩
    · exact ih v t f ho he
    · refine .transition r σ g v t hr hσ hg (he.trans hfg) ?_ ?_ ?_
      · intro p hp v' t' h
        obtain ⟨u,hu,he'⟩ := hpre p hp
        rw [h] at he'
        exact ih v' t' u hu he'
      · intro p hp t' h
        obtain ⟨u,hu,he'⟩ := hpre p hp
        rw [h] at he'
        exact pwIn_state_action S tr ns hrun u hu t' he'
      · intro p hp t' h
        obtain ⟨u,hu,he'⟩ := hpre p hp
        rw [h] at he'
        exact pwNoPersistentIn S tr ns hrun u hu he'.1.symm
  intro S tr ns hrun
  change pred S tr
  induction hrun with
  | nil => simp [pred]
  | step acts prev hst ha hn ih => exact step _ _ _ _ _ acts prev ih hst
  | fresh acts x prev hst ha hx hn ih => exact step _ _ _ _ _ acts prev ih hst

theorem pwGuessEvent_derivation : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i n t, pwOccurs tr i (exA "BruteforceAttack" false [exN n,t]) → pwGuessDerivation (tr.take i) (exN n) t := by
  intro S tr ns hrun i n t h
  obtain ⟨U,us,hr,_,_,u,hu,he⟩ := pwGuessEvent_prestate S tr ns hrun i n t h
  exact pwGuessDerivation_state U (tr.take i) us hr (exN n) t u hu he

theorem pwCandidate_state_origin_aligned : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, f.symbol = ⟨"BruteforceCandidate",true,1⟩ → ∃ (U V : List Fact) (pre : List (List Fact)) (vs : List Term) (ri r : Rule) (acts : List Fact) (σ : Subst) (g : Fact), Run thy.equations thy.sig thy.protocol U pre vs ∧ LStep thy.equations thy.sig thy.protocol U ri V ∧ ri.acts = (acts : Multiset Fact) ∧ (∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) ∧ pwExtends V (pre ++ [acts]) vs S tr ns ∧ (r = rule_client_register ∨ r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig f (g.subst σ) := by
  intro S tr ns h
  induction h with
  | nil => simp
  | @step S tr ns ri T acts prev hst ha hn ih =>
    intro f hf hs
    obtain ⟨r,hr,σ,hσ,he,_,hnxt⟩ := pwStep_ground_spec S ri T hst
    rcases hnxt f hf with ho | ⟨g,hg,hfg⟩
    · obtain ⟨U,V,pre,vs,ri',r₀,as,τ,g,hpr,hst',ha',hn',hx,hor,hτ,he',hg,hfg⟩ := ih f ho hs
      exact ⟨U,V,pre,vs,ri',r₀,as,τ,g,hpr,hst',ha',hn',pwExtends.step acts hx hst ha hn,hor,hτ,he',hg,hfg⟩
    · exact ⟨S,T,tr,ns,ri,r,acts,σ,g,prev,hst,ha,hn,.same,pwCandidate_source r hr g hg (hfg.1.symm.trans hs),hσ,he,hg,hfg⟩
  | @fresh S tr ns ri T acts x prev hst ha hx hn ih =>
    intro f hf hs
    rcases hst.mem_succ hf with ho | hc
    · obtain ⟨U,V,pre,vs,ri',r₀,as,τ,g,hpr,hst',ha',hn',hx',hor,hτ,he',hg,hfg⟩ := ih f ho hs
      exact ⟨U,V,pre,vs,ri',r₀,as,τ,g,hpr,hst',ha',hn',pwExtends.fresh acts x hx' hst ha hx hn,hor,hτ,he',hg,hfg⟩
    · rcases pwStep_protocol_or_fresh S ri T hst with hp | ⟨m,he⟩
      · exact (hst.not_newFresh hp x hx).elim
      · rw [he] at hc
        have hh : f = frFact (exN m) := Multiset.mem_singleton.1 hc
        subst f
        have hbad : "Fr" = "BruteforceCandidate" := congrArg FactSymbol.name hs
        contradiction

theorem pwGuessEvent_aligned_candidate : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ j n t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) → ∃ (U V : List Fact) (pre : List (List Fact)) (vs : List Term) (ri r : Rule) (acts : List Fact) (σ : Subst) (g : Fact) (W : List Fact) (ws : List Term), Run thy.equations thy.sig thy.protocol U pre vs ∧ LStep thy.equations thy.sig thy.protocol U ri V ∧ ri.acts = (acts : Multiset Fact) ∧ (∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) ∧ pwExtends V (pre ++ [acts]) vs W (tr.take j) ws ∧ (r = rule_client_register ∨ r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2) ∧ σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) := by
  intro S tr ns hr j n t h
  obtain ⟨W,ws,hw,_,⟨f,hf,he⟩,_⟩ := pwGuessEvent_prestate S tr ns hr j n t h
  obtain ⟨U,V,pre,vs,ri,r,acts,σ,g,hprev,hst,ha,hn,hx,hor,hσ,hEq,hg,hfg⟩ := pwCandidate_state_origin_aligned W (tr.take j) ws hw f hf he.1.symm
  exact ⟨U,V,pre,vs,ri,r,acts,σ,g,W,ws,hprev,hst,ha,hn,hx,hor,hσ,hEq,hg,he.trans hfg⟩

theorem pwGuessEvent_not_phase2_challenge : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → (∀ j, ¬ pwOccurs tr j pwPQ) → ∀ j n t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) → ∃ (U V : List Fact) (pre : List (List Fact)) (vs : List Term) (ri r : Rule) (acts : List Fact) (σ : Subst) (g : Fact), Run thy.equations thy.sig thy.protocol U pre vs ∧ LStep thy.equations thy.sig thy.protocol U ri V ∧ ri.acts = (acts : Multiset Fact) ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ σ.valuation thy.sig ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) ∧ (r = rule_client_register ∨ (r = rule_client_reconstruct_phase2 ∧ ∃ u ∈ [pwPhaseTwoPayload σ "sid1" "r1" "1",pwPhaseTwoPayload σ "sid2" "r2" "2",pwPhaseTwoPayload σ "sid3" "r3" "3"], svrEq t u)) := by
  intro S tr ns hrun hno j n t hj
  obtain ⟨U,V,pre,vs,ri,r,acts,σ,g,W,ws,hpr,hst,ha,hn,hx,hor,hσ,hEq,hg,he⟩ := pwGuessEvent_aligned_candidate S tr ns hrun j n t hj
  have hp := pwGuessEvent_path S tr ns hrun j n t hj
  have hpre := pwRun_prefix S tr ns hrun j
  obtain ⟨_,_,hrpre⟩ := hpre
  have hnp : ∀ k, ¬ pwOccurs (tr.take j) k pwPQ := by
    intro k ho
    obtain ⟨as,has,hact⟩ := ho
    have hk := (List.getElem?_eq_some_iff.1 has).1
    simp only [List.length_take] at hk
    have hkj := lt_of_lt_of_le hk (Nat.min_le_left j tr.length)
    exact hno k ⟨as,by simpa [List.getElem?_take,hkj] using has,hact⟩
  refine ⟨U,V,pre,vs,ri,r,acts,σ,g,hpr,hst,ha,hEq,hσ,hg,he,?_⟩
  rcases hor with rfl|rfl|rfl
  · exact .inl rfl
  · exfalso
    have hrun' := pwExtends_replay V (pre ++ [acts]) vs W (tr.take j) ws hx (Run.step acts hpr hst ha hn)
    obtain ⟨suffix,hext⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hx
    apply pwPrequantum_no_phase1_matching W (tr.take j) ws hrun' hnp n σ g pre.length t hσ hg he hp
    intro a haa
    have ho := pwStep_ground_actions U ri V pre acts rule_client_reconstruct_phase1 σ hEq ha hst a haa
    obtain ⟨as,has,hact⟩ := ho
    exact ⟨as,by rwa [hext,List.getElem?_append_left (List.getElem?_eq_some_iff.1 has).1],hact⟩
  · obtain ⟨u,hu,htu⟩ := pwPhaseTwoCandidate_terms_exact σ g t hg he
    have noChallenge : ∀ v : String, ¬ svrEq t (pwPhaseTwoChallenge σ v) := by
      intro v hev
      exact pwReconstruct_second_step_challenge_not_guess U pre vs ri V acts σ W (tr.take j) ws hpr hst ha hEq hσ hn hx hnp n ⟨v,.pub⟩ rfl (.eq hp hev)
    refine .inr ⟨rfl,u,?_,htu⟩
    simp only [pwPhaseTwoCandidateTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (noChallenge "sid1" htu).elim
    · exact (noChallenge "sid2" htu).elim
    · exact (noChallenge "sid3" htu).elim
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem pwGuessCase_all_inputs : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"Bruteforce",true,2⟩ → ∃ (v : Var) (t : Term), g = pwGuessFact (.var v) t ∧ ((t = .var v ∧ pwHuman (.var v) ∈ r.prems) ∨ ∃ (fn : FunctionSymbol) (xs : List Term), t = .app fn xs ∧ (∀ a ∈ xs, (∃ w : Var, pwGuessFact (.var w) a ∈ r.prems) ∨ exA "In" false [a] ∈ r.prems ∨ exA "In" true [a] ∈ r.prems)) := by
  set_option maxHeartbeats 5000000 in
    intro r hr g hg he
    rcases hr with hp | hf
    · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
      · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        repeat' rcases h with h | h
        all_goals try subst r
        all_goals try (exfalso; exact (show ∀ f ∈ _, f.symbol ≠ ⟨"Bruteforce",true,2⟩ from by decide) g hg he)
        all_goals simp [rule_bruteforce_hg,rule_bruteforce_pair,rule_bruteforce_pair_left,rule_bruteforce_pair_right,rule_bruteforce_hash,rule_bruteforce_senc,rule_bruteforce_senc_left,rule_bruteforce_senc_right,rule_bruteforce_sign,rule_bruteforce_sign_left_mid,rule_bruteforce_sign_left_right,rule_bruteforce_sign_mid_right,rule_bruteforce_sign_left,rule_bruteforce_sign_mid,rule_bruteforce_sign_right,rule_bruteforce_pk,rule_bruteforce_concat,rule_bruteforce_concat_left,rule_bruteforce_concat_right,rule_bruteforce_mul,rule_bruteforce_kdf,rule_bruteforce_kdf_left,rule_bruteforce_kdf_right] at hg
        all_goals repeat' rcases hg with hg | hg
        all_goals try subst g
        all_goals refine ⟨_,_,rfl,?_⟩
        all_goals first | exact .inl ⟨rfl,by decide⟩ | (right; refine ⟨_,_,rfl,?_⟩; intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha; repeat' rcases ha with ha | ha; try subst a)
        all_goals first | exact .inl ⟨⟨"u",.fresh⟩,by decide⟩ | exact .inl ⟨⟨"v",.fresh⟩,by decide⟩ | exact .inl ⟨⟨"w",.fresh⟩,by decide⟩ | exact .inr (.inl (by decide)) | exact .inr (.inr (by decide))
      · simp [MD.out] at hg; subst g; contradiction
      · simp [MD.inn] at hg; subst g; contradiction
      · simp [MD.fresh] at hg; subst g; contradiction
      · simp [MD.pub] at hg; subst g; contradiction
      · simp [MD.fn] at hg; subst g; have hh : "K" = "Bruteforce" := congrArg FactSymbol.name he; contradiction
    · have heq : r = freshRule := hf
      subst r
      simp [freshRule] at hg
      subst g
      contradiction

theorem pwGuessSeed_fresh : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ v : Var, pwGuessFact (.var v) (.var v) ∈ r.concs → v.sort = .fresh := by
  set_option maxHeartbeats 2000000 in
    intro r hr v hv
    have h : (pwGuessFact (.var v) (.var v)).symbol = ⟨"Bruteforce",true,2⟩ := rfl
    rcases hr with hp | hf
    · rcases Theory.mem_allRules.mp hp with hh|rfl|rfl|rfl|rfl|⟨fn,_,rfl⟩
      · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hh
        repeat' rcases hh with hh | hh
        all_goals try subst r
        all_goals try (exfalso; exact (show ∀ f ∈ _, f.symbol ≠ ⟨"Bruteforce",true,2⟩ from by decide) _ hv h)
        all_goals simp [pwGuessFact,exA,rule_bruteforce_hg,rule_bruteforce_pair,rule_bruteforce_pair_left,rule_bruteforce_pair_right,rule_bruteforce_hash,rule_bruteforce_senc,rule_bruteforce_senc_left,rule_bruteforce_senc_right,rule_bruteforce_sign,rule_bruteforce_sign_left_mid,rule_bruteforce_sign_left_right,rule_bruteforce_sign_mid_right,rule_bruteforce_sign_left,rule_bruteforce_sign_mid,rule_bruteforce_sign_right,rule_bruteforce_pk,rule_bruteforce_concat,rule_bruteforce_concat_left,rule_bruteforce_concat_right,rule_bruteforce_mul,rule_bruteforce_kdf,rule_bruteforce_kdf_left,rule_bruteforce_kdf_right] at hv
        all_goals try rcases hv with rfl
        all_goals rfl
      · simpa [MD.out,pwGuessFact,exA,kFact] using hv
      · simpa [MD.inn,pwGuessFact,exA] using hv
      · simpa [MD.fresh,pwGuessFact,exA,kFact] using hv
      · simpa [MD.pub,pwGuessFact,exA,kFact] using hv
      · simpa [MD.fn,pwGuessFact,exA,kFact] using hv
    · have h' : r = freshRule := hf
      subst r
      simpa [freshRule,pwGuessFact,exA,frFact] using hv

theorem pwGuessEvent_all_inputs_closed : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ (P : Term → Prop), (∀ u v, svrEq u v → P u → P v) → (∀ fn xs, (∀ a ∈ xs, P a) → P (.app fn xs)) → (∀ j t, pwOccurs tr j (kFact t) → P t) → (∀ j t, pwOccurs tr j (pwHuman t) → P t) → ∀ j n t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) → P t := by
  intro S tr ns hrun P heq happ hK hHuman
  have inv : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → (∀ j t, pwOccurs tr j (kFact t) → P t) → (∀ j t, pwOccurs tr j (pwHuman t) → P t) → ∀ v t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact v t) f → P t := by
    have step : ∀ S tr ns ri U (acts : List Fact), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → (∀ j t, pwOccurs (tr ++ [acts]) j (kFact t) → P t) → (∀ j t, pwOccurs (tr ++ [acts]) j (pwHuman t) → P t) → ((∀ j t, pwOccurs tr j (kFact t) → P t) → (∀ j t, pwOccurs tr j (pwHuman t) → P t) → ∀ v t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact v t) f → P t) → ∀ v t f, f ∈ U → Fact.EqE thy.equations thy.sig (pwGuessFact v t) f → P t := by
      intro S tr ns ri U acts hp hs hK hHuman ih v t f hf hff
      have lift : ∀ j f, pwOccurs tr j f → pwOccurs (tr ++ [acts]) j f := by
        intro j f ho
        exact (pwOccurs_append_left tr [acts] j f (pwOccurs_strict_bound tr j f ho)).2 ho
      have hKi : ∀ j t, pwOccurs tr j (kFact t) → P t := fun j t h => hK j t (lift j _ h)
      have hHi : ∀ j t, pwOccurs tr j (pwHuman t) → P t := fun j t h => hHuman j t (lift j _ h)
      obtain ⟨r,hr,σ,hσ,hEq,hpre,hnext⟩ := pwStep_ground_spec S ri U hs
      rcases hnext f hf with ho | ⟨g,hg,hfg⟩
      · exact ih hKi hHi v t f ho hff
      · have hh := hff.trans hfg
        obtain ⟨w,u,rfl,hcase⟩ := pwGuessCase_all_inputs r hr g hg hh.1.symm
        have htu : List.Forall₂ svrEq [v,t] [σ w,u.subst σ] := hh.2
        have harg := (Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 htu).2 |>.1
        apply heq _ _ harg.symm
        rcases hcase with ⟨rfl,hmem⟩ | ⟨fn,xs,rfl,hmem⟩
        · obtain ⟨m,hm,h⟩ := hpre _ hmem
          have hv := pwGuessSeed_fresh r hr w hg
          obtain ⟨c,hc⟩ := pwFresh_val σ hσ w hv
          change P (σ w)
          rw [hc]
          have h' : Fact.EqE thy.equations thy.sig (pwHuman (exN c)) m := by
            rw [← hc]
            exact h
          obtain ⟨j,hj⟩ := pwHuman_state_action S tr ns hp m hm c h'
          exact hHi j _ hj
        · rw [Term.subst_app']
          apply happ
          intro a ha
          obtain ⟨x,hx,rfl⟩ := List.mem_map.1 ha
          rcases hmem x hx with ⟨z,hz⟩ | h | h
          · obtain ⟨m,hm,he⟩ := hpre _ hz
            exact ih hKi hHi (σ z) (x.subst σ) m hm he
          · obtain ⟨m,hm,he⟩ := hpre _ h
            obtain ⟨j,hj⟩ := pwIn_state_action S tr ns hp m hm (x.subst σ) he
            exact hKi j _ hj
          · obtain ⟨m,hm,he⟩ := hpre _ h
            exact (pwNoPersistentIn S tr ns hp m hm he.1.symm).elim
    intro U pre us hu
    induction hu with
    | nil => simp
    | step acts prev hs ha hn ih => intro hk hh; exact step _ _ _ _ _ acts prev hs hk hh ih
    | fresh acts x prev hs ha hx hn ih => intro hk hh; exact step _ _ _ _ _ acts prev hs hk hh ih
  intro j n t hg
  obtain ⟨U,us,hu,_,_,f,hf,hfe⟩ := pwGuessEvent_prestate S tr ns hrun j n t hg
  have lift : ∀ k f, pwOccurs (tr.take j) k f → pwOccurs tr k f := by
    intro k f ho
    have hb := pwOccurs_strict_bound _ _ _ ho
    rw [List.length_take] at hb
    obtain ⟨as,has,hh⟩ := ho
    exact ⟨as,by simpa [List.getElem?_take,lt_of_lt_of_le hb (Nat.min_le_left ..)] using has,hh⟩
  exact inv U (tr.take j) us hu (fun k t h => hK k t (lift k _ h)) (fun k t h => hHuman k t (lift k _ h)) _ _ f hf hfe

theorem pwGuessEvent_remaining_shapes : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ T full ms, pwExtends S tr ns T full ms → ∀ n i j t, pwOccurs full i (pwFact (exN n) (exN n)) → (∀ k, ¬ pwOccurs tr k pwPQ) → pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) → (∃ (σ : Subst), σ.valuation thy.sig ∧ σ ⟨"pw",.fresh⟩ = exN n ∧ (svrEq t (exBin "senc" (σ ⟨"secret",.fresh⟩) (pwRegKenc σ)) ∨ svrEq t (pwRegKenc σ) ∨ ∃ d ∈ (["1","2","3"] : List String), svrEq t (exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP d))))) ∨ ∃ (σ : Subst), σ.valuation thy.sig ∧ ∃ u ∈ [pwPhaseTwoPayload σ "sid1" "r1" "1",pwPhaseTwoPayload σ "sid2" "r2" "2",pwPhaseTwoPayload σ "sid3" "r3" "3"], svrEq t u := by
  intro S tr ns hr T full ms hx n i j t hse hno hguess
  obtain ⟨U,V,pre,vs,ri,r,acts,σ,g,W,ws,hpr,hst,ha,hn,hxt,hor,hσ,hEq,hg,he⟩ := pwGuessEvent_aligned_candidate S tr ns hr j n t hguess
  have hp := pwGuessEvent_path S tr ns hr j n t hguess
  have hh := pwGuessPath_append (tr.take j) n t hp (tr.drop j)
  rw [List.take_append_drop] at hh
  have ht : ∀ k f, pwOccurs (tr.take j) k f → pwOccurs tr k f := by
    intro k f ho
    have hk := pwOccurs_strict_bound _ _ _ ho
    rw [List.length_take] at hk
    obtain ⟨as,has,hact⟩ := ho
    exact ⟨as,by simpa [List.getElem?_take,lt_of_lt_of_le hk (Nat.min_le_left ..)] using has,hact⟩
  have hnp : ∀ k, ¬ pwOccurs (tr.take j) k pwPQ := fun k h => hno k (ht k _ h)
  have hacts : ∀ f ∈ r.acts, pwOccurs tr pre.length (f.subst σ) := by
    obtain ⟨suffix,hext⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hxt
    intro f hf
    obtain ⟨as,has,hact⟩ := pwStep_ground_actions U ri V pre acts r σ hEq ha hst f hf
    apply ht
    exact ⟨as,by rwa [hext,List.getElem?_append_left (List.getElem?_eq_some_iff.1 has).1],hact⟩
  rcases hor with rfl|rfl|rfl
  · have hsame := pwRegister_guess_same_password S tr ns hr T full ms hx n i hse σ g pre.length t hσ hg he hh hacts
    exact .inl ⟨σ,hσ,hsame,pwRegister_guess_nontrivial_candidate S tr ns hr σ n pre.length g t hσ hsame hacts hg he hh⟩
  · exact (pwPrequantum_no_phase1_matching S tr ns hr hno n σ g pre.length t hσ hg he hh hacts).elim
  · obtain ⟨u,hu,htu⟩ := pwPhaseTwoCandidate_terms_exact σ g t hg he
    have noChallenge : ∀ v : String, ¬ svrEq t (pwPhaseTwoChallenge σ v) := by
      intro v hev
      exact pwReconstruct_second_step_challenge_not_guess U pre vs ri V acts σ W (tr.take j) ws hpr hst ha hEq hσ hn hxt hnp n ⟨v,.pub⟩ rfl (.eq hp hev)
    refine .inr ⟨σ,hσ,u,?_,htu⟩
    simp only [pwPhaseTwoCandidateTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (noChallenge "sid1" htu).elim
    · exact (noChallenge "sid2" htu).elim
    · exact (noChallenge "sid3" htu).elim
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem pwPrequantum_transmission_remaining_shapes : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n i j, pwOccurs tr i (pwFact (exN n) (exN n)) → pwOccurs tr j (kFact (exN n)) → (∀ k < j, ¬ pwOccurs tr k pwPQ) → ∃ (k : Nat) (t : Term), k < j ∧ pwOccurs tr k (exA "BruteforceAttack" false [exN n,t]) ∧ ((∃ (σ : Subst), σ.valuation thy.sig ∧ σ ⟨"pw",.fresh⟩ = exN n ∧ (svrEq t (exBin "senc" (σ ⟨"secret",.fresh⟩) (pwRegKenc σ)) ∨ svrEq t (pwRegKenc σ) ∨ ∃ d ∈ (["1","2","3"] : List String), svrEq t (exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP d))))) ∨ ∃ (σ : Subst), σ.valuation thy.sig ∧ ∃ u ∈ [pwPhaseTwoPayload σ "sid1" "r1" "1",pwPhaseTwoPayload σ "sid2" "r2" "2",pwPhaseTwoPayload σ "sid3" "r3" "3"], svrEq t u) := by
  intro S tr ns hr n i j hse hk hno
  obtain ⟨U,us,hu,hx,f,hf,he⟩ := pwK_aligned_prestate S tr ns hr j _ hk
  have lift : ∀ k f, pwOccurs (tr.take j) k f → k < j ∧ pwOccurs tr k f := by
    intro k f ho
    have hb := pwOccurs_strict_bound _ _ _ ho
    rw [List.length_take] at hb
    have hb' := lt_of_lt_of_le hb (Nat.min_le_left j tr.length)
    obtain ⟨as,has,hh⟩ := ho
    exact ⟨hb',as,by simpa [List.getElem?_take,hb'] using has,hh⟩
  have hnp : ∀ k, ¬ pwOccurs (tr.take j) k pwPQ := fun k h => hno k (lift k _ h).1 (lift k _ h).2
  obtain ⟨k,t,ho⟩ := pwPrequantum_knowledge_requires_guess U (tr.take j) us hu S tr ns hx n i hse hnp ⟨f,hf,he⟩
  exact ⟨k,t,(lift k _ ho).1,(lift k _ ho).2,pwGuessEvent_remaining_shapes U (tr.take j) us hu S tr ns hx n i k t hse hnp ho⟩

theorem pwGuessEvent_masked_inputs : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ b : String, (∀ j v, pwOccurs tr j (kFact v) → pwMaskTerm b v) → (∀ j v, pwOccurs tr j (pwHuman v) → pwMaskTerm b v) → ∀ j n t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) → pwMaskTerm b t := by
  intro S tr ns hrun b hk hh
  exact pwGuessEvent_all_inputs_closed S tr ns hrun (pwMaskTerm b) (fun u v he => (pwMaskTerm_eq b u v he).1) (pwMaskTerm_app b) hk hh

theorem pwGuessInputs_in_state : ∀ (P : Term → Prop), (∀ u v, svrEq u v → P u → P v) → (∀ fn xs, (∀ a ∈ xs, P a) → P (.app fn xs)) → ∀ S pre ns, Run thy.equations thy.sig thy.protocol S pre ns → (∀ k u, (pwOccurs pre k (kFact u) ∨ pwOccurs pre k (pwHuman u)) → P u) → ∀ v t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact v t) f → P t := by
  intro P heq happ
  have next : ∀ S pre ns U ri (acts : List Fact), Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ri U → ((∀ k u, (pwOccurs pre k (kFact u) ∨ pwOccurs pre k (pwHuman u)) → P u) → ∀ v t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact v t) f → P t) → (∀ k u, (pwOccurs (pre ++ [acts]) k (kFact u) ∨ pwOccurs (pre ++ [acts]) k (pwHuman u)) → P u) → ∀ v t f, f ∈ U → Fact.EqE thy.equations thy.sig (pwGuessFact v t) f → P t := by
    intro S pre ns U ri acts hpr hstep ih hnew v t f hf he
    have lift : ∀ k g, pwOccurs pre k g → pwOccurs (pre ++ [acts]) k g := fun k g ho => (pwOccurs_append_left pre [acts] k g (pwOccurs_strict_bound pre k g ho)).2 ho
    have hin : ∀ k u, (pwOccurs pre k (kFact u) ∨ pwOccurs pre k (pwHuman u)) → P u := fun k u h => hnew k u (h.imp (lift k _) (lift k _))
    obtain ⟨r,hr,σ,hσ,_,hpre,hnext⟩ := pwStep_ground_spec S ri U hstep
    rcases hnext f hf with hold | ⟨g,hg,hfg⟩
    · exact ih hin v t f hold he
    · have hh := he.trans hfg
      obtain ⟨w,u,rfl,hcase⟩ := pwGuessCase_all_inputs r hr g hg hh.1.symm
      have he' : List.Forall₂ svrEq [v,t] [σ w,u.subst σ] := hh.2
      have hu := (Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 he').2 |>.1
      apply heq _ _ hu.symm
      rcases hcase with ⟨rfl,hm⟩ | ⟨fn,xs,rfl,hm⟩
      · obtain ⟨m,hms,hrel⟩ := hpre _ hm
        obtain ⟨c,hc⟩ := pwFresh_val σ hσ w (pwGuessSeed_fresh r hr w hg)
        change P (σ w)
        rw [hc]
        have h' : Fact.EqE thy.equations thy.sig (pwHuman (exN c)) m := by rw [← hc]; exact hrel
        obtain ⟨j,hj⟩ := pwHuman_state_action S pre ns hpr m hms c h'
        exact hin j _ (.inr hj)
      · rw [Term.subst_app']
        apply happ
        intro a ha
        obtain ⟨x,hx,rfl⟩ := List.mem_map.1 ha
        rcases hm x hx with ⟨z,hz⟩ | h | h
        · obtain ⟨m,hms,hrel⟩ := hpre _ hz
          exact ih hin (σ z) (x.subst σ) m hms hrel
        · obtain ⟨m,hms,hrel⟩ := hpre _ h
          obtain ⟨j,hj⟩ := pwIn_state_action S pre ns hpr m hms (x.subst σ) hrel
          exact hin j _ (.inl hj)
        · obtain ⟨m,hms,hrel⟩ := hpre _ h
          exact (pwNoPersistentIn S pre ns hpr m hms hrel.1.symm).elim
  intro U pre us hu
  induction hu with
  | nil => simp
  | step acts prev hs ha hn ih => exact next _ _ _ _ _ acts prev hs ih
  | fresh acts x prev hs ha hx hn ih => exact next _ _ _ _ _ acts prev hs ih

theorem pwGuessEvent_depends_on_input : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ b n j t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) → ¬ pwMaskTerm b t → ∃ k < j, ∃ u, ¬ pwMaskTerm b u ∧ (pwOccurs tr k (kFact u) ∨ pwOccurs tr k (pwHuman u)) := by
  intro S tr ns hrun b n j t hg hn
  by_contra! h
  obtain ⟨U,us,hu,_,_,f,hf,hfe⟩ := pwGuessEvent_prestate S tr ns hrun j n t hg
  apply hn
  apply pwGuessInputs_in_state (pwMaskTerm b) (fun u v he => (pwMaskTerm_eq b u v he).1) (pwMaskTerm_app b) U (tr.take j) us hu _ (exN n) t f hf hfe
  intro k u ho
  have lift : ∀ g, pwOccurs (tr.take j) k g → k < j ∧ pwOccurs tr k g := by
    intro g hoff
    have hb := pwOccurs_strict_bound _ _ _ hoff
    rw [List.length_take] at hb
    have hb' := lt_of_lt_of_le hb (Nat.min_le_left ..)
    obtain ⟨as,has,hh⟩ := hoff
    exact ⟨hb',as,by simpa [List.getElem?_take,hb'] using has,hh⟩
  by_contra hmask
  rcases ho with ho|ho
  · obtain ⟨hk,hk'⟩ := lift _ ho; exact (h k hk u hmask).1 hk'
  · obtain ⟨hk,hk'⟩ := lift _ ho; exact (h k hk u hmask).2 hk'

theorem pwGuessEvent_no_unmasked_value : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ b n j t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) → (∀ k < j, ∀ u, pwOccurs tr k (kFact u) → pwMaskTerm b u) → (∀ k < j, ∀ u, pwOccurs tr k (pwHuman u) → pwMaskTerm b u) → ∀ v, svrEq t v → pwMaskTerm b v := by
  intro S tr ns hr b n j t hg hK hH v he
  apply (pwMaskTerm_eq b t v he).1
  by_contra hn
  obtain ⟨k,hk,u,hu,h⟩ := pwGuessEvent_depends_on_input S tr ns hr b n j t hg hn
  exact hu (h.elim (hK k hk u) (hH k hk u))

def pwPrivateRand (n : String) (S : List Fact) (tr : List (List Fact)) : Prop :=
  (∀ f ∈ S, pwMaskFact n f) ∧
  (∀ i v, pwOccurs tr i (kFact v) → pwMaskTerm n v) ∧
  (∀ i, ¬ pwOccurs tr i (pwHuman (exN n)))

theorem pwLift_occurs_extends : ∀ S tr ns T full ms, pwExtends S tr ns T full ms → ∀ i f, pwOccurs tr i f → pwOccurs full i f := by
  intro S tr ns T full ms he i f ho
  obtain ⟨s,rfl⟩ := pwExtends_trace_prefix S tr ns T full ms he
  exact (pwOccurs_append_left tr s i f (pwOccurs_strict_bound tr i f ho)).2 ho

theorem pwOccurs_snoc_cases : ∀ tr (acts : List Fact) i f, pwOccurs (tr ++ [acts]) i f → pwOccurs tr i f ∨ (i = tr.length ∧ pwOccurs [acts] 0 f) := by
  intro tr acts i f h
  by_cases hi : i < tr.length
  · exact .inl ((pwOccurs_append_left tr [acts] i f hi).1 h)
  · right
    have hb := pwOccurs_strict_bound _ _ _ h
    simp at hb
    have he : i = tr.length := by omega
    subst i
    obtain ⟨a,ha,hh⟩ := h
    rw [List.getElem?_append_right (by omega)] at ha
    exact ⟨rfl,a,by simpa using ha,hh⟩

theorem pwSpent_no_matching_prem : ∀ S tr ns ri U (r : Rule) (σ : Subst) n, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.EqE thy.equations thy.sig (r.subst σ) → pwNameSpent S ns n → ∀ v, frFact (.var v) ∈ r.prems → σ v ≠ exN n := by
  intro S tr ns ri U r σ n hr hs he hn v hv h
  have hm := Multiset.mem_map_of_mem (Fact.subst σ) hv
  change frFact (σ v) ∈ (r.subst σ).prems at hm
  rw [h] at hm
  have hf := pwStep_fresh_prem_exact S tr ns ri U r σ n hr hs he hm
  exact hn.2 (hs.mem_prem (Multiset.mem_filter.1 hf).1)

theorem pwUnspent_next_no_matching_prem : ∀ S tr ns ri U (r : Rule) (σ : Subst) n, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.EqE thy.equations thy.sig (r.subst σ) → ¬ pwNameSpent U ns n → ∀ v, frFact (.var v) ∈ r.prems → σ v ≠ exN n := by
  intro S tr ns ri U r σ n hr hs he hn v hv h
  have hm := Multiset.mem_map_of_mem (Fact.subst σ) hv
  change frFact (σ v) ∈ (r.subst σ).prems at hm
  rw [h] at hm
  exact hn (pwConsumed_fresh S tr ns ri U r σ n hr hs he hm)

theorem pwPrivateRand_step : ∀ S tr ns ri U (acts : List Fact) n, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ (r : Rule) (σ : Subst), ri.EqE thy.equations thy.sig (r.subst σ) → r ≠ rule_client_reconstruct_phase2 → frFact (exN n) ∉ (r.subst σ).prems) → (∀ i, ¬ pwOccurs (tr ++ [acts]) i pwPQ) → pwPrivateRand n S tr → pwPrivateRand n U (tr ++ [acts]) := by
  intro S tr ns ri U acts n hrun hst ha hframe hno hpriv
  obtain ⟨r,hr,σ,hσ,he,hp,hnext⟩ := pwStep_ground_spec S ri U hst
  have hfr : ∀ v : Var, r ≠ rule_client_reconstruct_phase2 → frFact (.var v) ∈ r.prems → σ v ≠ exN n := by
    intro v hr' hv hv'
    apply hframe r σ he hr'
    have hm := Multiset.mem_map_of_mem (Fact.subst σ) hv
    change frFact (σ v) ∈ (r.subst σ).prems at hm
    simpa only [hv'] using hm
  refine ⟨?_,?_,?_⟩
  · intro f hf
    rcases hnext f hf with hf | ⟨g,hg,hfg⟩
    · exact hpriv.1 f hf
    apply pwMaskFact_transport n f _ hfg
    have hp' : ∀ p ∈ r.prems, pwMaskFact n (p.subst σ) := by
      intro p hm
      obtain ⟨u,hu,heq⟩ := hp p hm
      exact pwMaskFact_transport n _ _ heq (hpriv.1 u hu)
    have hd : r = MD.fresh → σ ⟨"x.0",.fresh⟩ ≠ exN n := by
      intro hr'
      subst r
      exact hfr ⟨"x.0",.fresh⟩ (by intro h; have := congrArg Rule.name h; contradiction) (by decide)
    rcases hr with hr | hr
    · rcases Theory.mem_allRules.1 hr with hr | rfl|rfl|rfl|rfl|⟨fn,hfn,rfl⟩
      · apply pwMask_protocol_blind_concs r σ n hr hσ hp' _ _ _ _ g hg
        · intro h v hm; subst r; exact hfr v (by intro h; have := congrArg Rule.name h; contradiction) hm
        · intro h; subst r; exact hfr ⟨"secret",.fresh⟩ (by intro h; have := congrArg Rule.name h; contradiction) (by decide)
        · intro u hu h; subst r
          have hv : σ ⟨"v",.fresh⟩ ≠ exN n := by
            intro hh
            obtain ⟨j,hj⟩ := pwGuess_possession_requires_human S tr ns ri U σ hrun hst he n hh
            exact hpriv.2.2 j hj
          simp [rule_bruteforce] at hu
          subst u
          exact pwMask_single n "Out" false _ (by decide) (pwMaskEnv_fresh n σ hσ _ rfl hv)
        · intro hm; exact hno tr.length (pwStep_ground_actions S ri U tr acts r σ he ha hst pwPQ hm)
      · exact pwMask_md n σ _ (.inl rfl) hσ hd hp' g hg
      · exact pwMask_md n σ _ (.inr (.inl rfl)) hσ hd hp' g hg
      · exact pwMask_md n σ _ (.inr (.inr (.inr (.inl rfl)))) hσ hd hp' g hg
      · exact pwMask_md n σ _ (.inr (.inr (.inl rfl))) hσ hd hp' g hg
      · exact pwMask_md n σ _ (.inr (.inr (.inr (.inr ⟨fn,rfl⟩)))) hσ hd hp' g hg
    · have hr' : r = freshRule := hr
      subst r
      simp [freshRule] at hg
      subst g
      exact pwMaskIrrelevant _ _ (by simp only [Fact.subst_symbol]; decide) (by simp only [Fact.subst_symbol]; decide)
  · intro i v ho
    rcases pwOccurs_snoc_cases tr acts i _ ho with h | ⟨_,h⟩
    · exact hpriv.2.1 i v h
    · obtain ⟨u,hu,heq⟩ := pwK_step_has_knowledge S ri U acts hst ha v h
      exact (pwMaskFact_transport n _ _ heq (hpriv.1 u hu)).1 (by change "K" ∈ pwMaskNames; decide) v (by simp [kFact])
  · intro i ho
    rcases pwOccurs_snoc_cases tr acts i _ ho with h | ⟨_,h⟩
    · exact hpriv.2.2 i h
    have hname := pwHuman_step_name S ri U acts n hst ha h
    exact hframe r σ he (by intro hh; subst r; exact (by decide : rule_client_reconstruct_phase2.name ≠ rule_client_initialise.name) (he.1.symm.trans hname)) (pwHuman_ground_step_prem ri acts r σ n he ha hr hσ h)

theorem pwPrivateRand_empty : ∀ n, pwPrivateRand n [] [] := by
  intro n
  refine ⟨by simp,?_,?_⟩
  · intro i v h; exact (Nat.not_lt_zero i (pwOccurs_strict_bound _ i _ h)).elim
  · intro i h; exact Nat.not_lt_zero i (pwOccurs_strict_bound _ i _ h)

theorem pwOccurs_append_intro : ∀ pre suf i f, pwOccurs pre i f → pwOccurs (pre ++ suf) i f := by
  intro pre suf i f h
  exact (pwOccurs_append_left pre suf i f (pwOccurs_strict_bound pre i f h)).2 h

abbrev pwRandCarrier := ExCarrier × ExCarrier × ExCarrier

def pwRandTagFn (f : FunctionSymbol) (xs : List pwRandCarrier) : ExCarrier :=
  let z := pwTagGuardFn f (xs.map fun x => x.2.2)
  match xs with
  | [a] => if f = ⟨"pk",1⟩ ∧ a.1 0 ≠ a.2.1 0 then fun _ => 0 else z
  | [_,a,_] => if f = ⟨"revealSign",3⟩ ∧ a.1 0 ≠ a.2.1 0 then fun i => if i = 0 then 0 else z i else z
  | _ => z

def pwRandModel (n b : String) : Model :=
  ⟨pwRandCarrier, fun c => (pwMaskVal b false c, pwMaskVal b true c, pwMaskVal n true c),
   fun f xs => (exMFn' f (xs.map Prod.fst), exMFn' f (xs.map fun x => x.2.1), pwRandTagFn f xs)⟩

def pwRandEval (n b : String) (t : Term) : pwRandCarrier := (pwRandModel n b).eval (fun _ => ((fun _ => 0), (fun _ => 0), (fun _ => 0))) t

def pwRandPos (n b : String) (t : Term) : Prop := 0 < (pwRandEval n b t).2.2 0

theorem pwPrivateRand_fresh : ∀ S ri U (tr : List (List Fact)) (acts : List Fact) x n, LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → NewFresh (S : Multiset Fact) (U : Multiset Fact) x → pwPrivateRand n S tr → pwPrivateRand n U (tr ++ [acts]) := by
  intro S ri U tr acts x n hst ha hx hi
  rcases pwStep_protocol_or_fresh S ri U hst with hn | ⟨m,he⟩
  · exact (hst.not_newFresh hn x hx).elim
  have ha0 : acts = [] := by
    rw [he] at ha
    exact (Multiset.coe_eq_zero _).1 ha.symm
  subst acts
  refine ⟨?_,?_,?_⟩
  · intro f hf
    rcases hst.mem_succ hf with ho | hn
    · exact hi.1 f ho
    · rw [he] at hn
      have he' : f = frFact (exN m) := Multiset.mem_singleton.1 hn
      subst f
      exact pwMaskIrrelevant _ _ (by change "Fr" ∉ pwMaskNames; decide) (by change "Fr" ≠ "Client_0"; decide)
  · intro j v hv
    rcases pwOccurs_snoc_cases tr [] j _ hv with h | ⟨_,a,ha,h⟩
    · exact hi.2.1 j v h
    · have h' : a = [] := by simpa using ha.symm
      simp [h'] at h
  · intro j hv
    rcases pwOccurs_snoc_cases tr [] j _ hv with h | ⟨_,a,ha,h⟩
    · exact hi.2.2 j h
    · have h' : a = [] := by simpa using ha.symm
      simp [h'] at h

theorem pwPrivateRand_before_spend : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n, ¬ pwNameSpent S ns n → (∀ j, ¬ pwOccurs tr j pwPQ) → pwPrivateRand n S tr := by
  intro S tr ns hr
  induction hr with
  | nil => exact fun n _ _ => pwPrivateRand_empty n
  | @step S tr ns ri U acts hp hst ha hn ih =>
    intro n hsp hq
    have hp' : ¬ pwNameSpent S ns n := fun hs => hsp (pwExtends_spent S tr ns U (tr ++ [acts]) ns (.step acts .same hst ha hn) n hs)
    refine pwPrivateRand_step S tr ns ri U acts n hp hst ha ?_ hq (ih n hp' (fun j h => hq j (pwOccurs_append_intro _ _ _ _ h)))
    intro r σ he _ hm
    exact hsp (pwConsumed_fresh S tr ns ri U r σ n hp hst he hm)
  | @fresh S tr ns ri U acts x hp hst ha hx hn ih =>
    intro n hsp hq
    have hp' : ¬ pwNameSpent S ns n := fun hs => hsp (pwExtends_spent S tr ns U (tr ++ [acts]) (x::ns) (.fresh acts x .same hst ha hx hn) n hs)
    exact pwPrivateRand_fresh S ri U tr acts x n hst ha hx (ih n hp' (fun j h => hq j (pwOccurs_append_intro _ _ _ _ h)))

theorem pwPrivateRand_after_spend : ∀ S tr ns U full ms, pwExtends S tr ns U full ms → Run thy.equations thy.sig thy.protocol S tr ns → ∀ n, pwNameSpent S ns n → pwPrivateRand n S tr → (∀ j, ¬ pwOccurs full j pwPQ) → pwPrivateRand n U full := by
  intro S tr ns U full ms he hr n hsp hpriv
  induction he with
  | same => exact fun _ => hpriv
  | @step V pre vs ri W acts he hst ha hn ih =>
    intro hq
    have hp := pwExtends_replay S tr ns V pre vs he hr
    have hs := pwExtends_spent S tr ns V pre vs he n hsp
    refine pwPrivateRand_step V pre vs ri W acts n hp hst ha ?_ hq (ih (fun j h => hq j (pwOccurs_append_intro _ _ _ _ h)))
    intro r σ hEq _ hm
    have hf := pwStep_fresh_prem_exact V pre vs ri W r σ n hp hst hEq hm
    exact hs.2 (hst.mem_prem (Multiset.mem_filter.1 hf).1)
  | @fresh V pre vs ri W acts x he hst ha hx hn ih =>
    intro hq
    exact pwPrivateRand_fresh V ri W pre acts x n hst ha hx (ih (fun j h => hq j (pwOccurs_append_intro _ _ _ _ h)))

theorem pwPrivateRand_chosen_phase2 : ∀ S tr ns ri U (acts : List Fact) (σ : Subst) n, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (rule_client_reconstruct_phase2.subst σ) → σ.valuation thy.sig → pwPrivateRand n S tr → pwPrivateRand n U (tr ++ [acts]) := by
  intro S tr ns ri U acts σ n hr hs ha he hσ hi
  have no : ∀ f, f.symbol.name = "K" ∨ f.symbol.name = "HumanGenerated" → ¬ pwOccurs [acts] 0 f := by
    intro f h ⟨a,ha',g,hg,hfg⟩
    have hh : acts = a := by simpa using ha'
    subst a
    have hg' : g ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hg
    obtain ⟨g',hg',hgg⟩ := he.2.2.1.mem hg'
    rw [Rule.subst_acts] at hg'
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.1 hg'
    have hna := congrArg FactSymbol.name (hfg.1.trans hgg.1)
    change f.symbol.name = p.symbol.name at hna
    have hb : ∀ p ∈ rule_client_reconstruct_phase2.acts, p.symbol.name ≠ "K" ∧ p.symbol.name ≠ "HumanGenerated" := by decide
    rw [hna] at h
    exact h.elim (hb p hp).1 (hb p hp).2
  refine ⟨?_,?_,?_⟩
  · intro f hf
    rcases hs.mem_succ hf with h | h
    · exact hi.1 f h
    · obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem h
      rw [Rule.subst_concs] at hg
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.1 hg
      exact pwMaskFact_transport n _ _ hfg (pwMask_client2 n σ hσ p hp)
  · intro i v hv
    rcases pwOccurs_snoc_cases tr acts i _ hv with h | ⟨_,h⟩
    · exact hi.2.1 i v h
    · exact (no _ (.inl rfl) h).elim
  · intro i hv
    rcases pwOccurs_snoc_cases tr acts i _ hv with h | ⟨_,h⟩
    · exact hi.2.2 i h
    · exact no _ (.inr rfl) h

theorem pwRand_projection : ∀ n b (ρ : Var → (pwRandModel n b).V) t, ((pwRandModel n b).eval ρ t).1 = (pwMaskModel b false).eval (fun v => (ρ v).1) t ∧ ((pwRandModel n b).eval ρ t).2.1 = (pwMaskModel b true).eval (fun v => (ρ v).2.1) t := by
  intro n b ρ
  let rec aux (t : Term) : ((pwRandModel n b).eval ρ t).1 = (pwMaskModel b false).eval (fun v => (ρ v).1) t ∧ ((pwRandModel n b).eval ρ t).2.1 = (pwMaskModel b true).eval (fun v => (ρ v).2.1) t := by
    cases t with
    | var v => exact ⟨rfl,rfl⟩
    | const c => exact ⟨rfl,rfl⟩
    | app f ts =>
      let ev : Term → pwRandCarrier := (pwRandModel n b).eval ρ
      let ea : Term → ExCarrier := (pwMaskModel b false).eval (fun v => (ρ v).1)
      let eb : Term → ExCarrier := (pwMaskModel b true).eval (fun v => (ρ v).2.1)
      constructor
      · rw [Model.eval_app (pwRandModel n b) ρ, Model.eval_app (pwMaskModel b false) (fun v => (ρ v).1)]
        change exMFn' f ((ts.map ev).map Prod.fst) = exMFn' f (ts.map ea)
        rw [List.map_map]; apply congrArg (exMFn' f)
        apply List.map_congr_left
        intro t ht
        have hlt := List.sizeOf_lt_of_mem ht
        exact (aux t).1
      · rw [Model.eval_app (pwRandModel n b) ρ, Model.eval_app (pwMaskModel b true) (fun v => (ρ v).2.1)]
        change exMFn' f ((ts.map ev).map (fun x => x.2.1)) = exMFn' f (ts.map eb)
        rw [List.map_map]; apply congrArg (exMFn' f)
        apply List.map_congr_left
        intro t ht
        have hlt := List.sizeOf_lt_of_mem ht
        exact (aux t).2
  termination_by sizeOf t
  decreasing_by all_goals simp_wf; omega
  exact aux

theorem pwPrivateRand_from_phase2 : ∀ S tr ns ri U (acts : List Fact) (σ : Subst) n T full ms, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (rule_client_reconstruct_phase2.subst σ) → σ.valuation thy.sig → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (tr ++ [acts]) ns T full ms → frFact (exN n) ∈ (rule_client_reconstruct_phase2.subst σ).prems → (∀ j, ¬ pwOccurs full j pwPQ) → pwPrivateRand n T full := by
  intro S tr ns ri U acts σ n T full ms hr hs ha he hσ hn hx hfr hq
  have hg := pwLift_occurs_extends _ _ _ _ _ _ hx
  have hf := pwStep_fresh_prem_exact S tr ns ri U _ σ n hr hs he hfr
  have hF := hs.mem_prem (Multiset.mem_filter.1 hf).1
  have hm := pwPrivateRand_before_spend S tr ns hr n (fun h => h.2 hF) (fun j h => hq j (hg j _ (pwOccurs_append_intro _ _ _ _ h)))
  exact pwPrivateRand_after_spend _ _ _ _ _ _ hx (Run.step acts hr hs ha hn) n (pwConsumed_fresh S tr ns ri U _ σ n hr hs he hfr) (pwPrivateRand_chosen_phase2 S tr ns ri U acts σ n hr hs ha he hσ hm) hq

theorem pwRand_mask_same : ∀ n b t, pwMaskTerm b t → (pwRandEval n b t).1 0 = (pwRandEval n b t).2.1 0 := by
  intro n b t h
  have he := pwRand_projection n b (fun _ => ((fun _ => 0),(fun _ => 0),(fun _ => 0))) t
  exact congrFun (he.1.trans (h.trans he.2.symm)) 0

theorem pwRand_fn_positive : ∀ (f : FunctionSymbol) (xs : List pwRandCarrier) x, f ∈ pwGuessConstructors → (∀ a ∈ xs, a.1 0 = a.2.1 0) → x ∈ xs → 0 < x.2.2 0 → 0 < pwRandTagFn f xs 0 := by
  intro f xs x hf ha hx hp
  have ht := pwTagGuard_fn_positive f (xs.map fun a => a.2.2) x.2.2 hf (List.mem_map_of_mem hx) hp
  unfold pwRandTagFn
  split
  · rename_i a
    have hh := ha a (by simp)
    simpa [hh] using ht
  · rename_i m a k
    have hh := ha a (by simp)
    simpa [hh] using ht
  · exact ht

theorem pwRand_sat : ∀ n b, (pwRandModel n b).Satisfies thy.equations := by
  intro n b e he ρ
  have aux : ∀ (a b c : pwRandCarrier), pwTaggedFst (pwRandTagFn ⟨"revealSign",3⟩ [a,b,c]) = a.2.2 := by
    intro a b c
    funext i
    have hne : 2*i+1 ≠ 0 := by omega
    have hh : pwTaggedPair a.2.2 (pwTaggedPair b.2.2 c.2.2) (2*i+1) = a.2.2 i := by
      change exPair a.2.2 (pwTaggedPair b.2.2 c.2.2) (2*i) = a.2.2 i
      simp [exPair]
    change (if (FunctionSymbol.mk "revealSign" 3 = ⟨"revealSign",3⟩ ∧ b.1 0 ≠ b.2.1 0) then (fun j => if j = 0 then 0 else pwTaggedPair a.2.2 (pwTaggedPair b.2.2 c.2.2) j) else pwTaggedPair a.2.2 (pwTaggedPair b.2.2 c.2.2)) (2*i+1) = a.2.2 i
    split <;> simpa only [if_neg hne] using hh
  have ht := pwTagGuard_sat n e he (fun v => (ρ v).2.2)
  have ha := pwModel_reconst (pwMaskVal b false) e he (fun v => (ρ v).1)
  have hb := pwModel_reconst (pwMaskVal b true) e he (fun v => (ρ v).2.1)
  apply Prod.ext
  · rw [(pwRand_projection n b ρ e.lhs).1,(pwRand_projection n b ρ e.rhs).1]; exact ha
  · apply Prod.ext
    · rw [(pwRand_projection n b ρ e.lhs).2,(pwRand_projection n b ρ e.rhs).2]; exact hb
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
      all_goals first | exact ht | rfl | exact aux _ _ _

theorem pwRand_pos_eq : ∀ n b t u, svrEq t u → (pwRandPos n b t ↔ pwRandPos n b u) := by
  intro n b t u h
  have he : pwRandEval n b t = pwRandEval n b u := Model.eval_sound (pwRand_sat n b) _ h
  unfold pwRandPos
  rw [he]

theorem pwPrivateRand_inputs : ∀ S tr ns n, Run thy.equations thy.sig thy.protocol S tr ns → pwPrivateRand n S tr → ∀ j u, (pwOccurs tr j (kFact u) ∨ pwOccurs tr j (pwHuman u)) → pwMaskTerm n u := by
  intro S tr ns n hr hp j u h
  rcases h with h | h
  · exact hp.2.1 j u h
  · obtain ⟨a,ha,σ,hσ,g,hg,he,_⟩ := pwOccurrence_origin S tr ns hr j _ h
    have hh := pwHumanAct_source a ha g hg he.1.symm
    subst a
    have hgg : g = pwHuman (.var ⟨"pw",.fresh⟩) := by
      simp [rule_client_initialise] at hg
      rcases hg with rfl | rfl
      · have hsym : "HumanGenerated" = "NEQ" := congrArg FactSymbol.name he.1
        contradiction
      · rfl
    subst g
    have hu : svrEq u (σ ⟨"pw",.fresh⟩) := (Forall2.cons_iff _).1 he.2 |>.1
    apply (pwMaskTerm_eq n _ _ hu).2
    apply pwMaskEnv_fresh n σ hσ _ rfl
    intro hEq
    rw [hEq] at hu
    have hfg : Fact.EqE thy.equations thy.sig (pwHuman (exN n)) (pwHuman u) := ⟨rfl,.cons hu.symm .nil⟩
    exact hp.2.2 j (pwOccurs_transport tr j _ _ hfg h)

theorem pwRand_payload_zero : ∀ n b (σ : Subst) v r d, σ ⟨r,.fresh⟩ = exN b → ¬ pwRandPos n b (pwPhaseTwoPayload σ v r d) := by
  intro n b σ v r d hr
  have hne : (pwRandEval n b (exN b)).1 0 ≠ (pwRandEval n b (exN b)).2.1 0 := by
    change (0 : Rat) ≠ (if true && decide (Const.fresh b = .fresh b) then 1 else 0)
    simp
  have hpk : (pwRandEval n b (exUn "pk" (exN b))).2.2 0 = 0 := by
    change pwRandTagFn ⟨"pk",1⟩ [pwRandEval n b (exN b)] 0 = 0
    simp [pwRandTagFn,hne]
  have hs : ∀ a c, (pwRandEval n b (.app ⟨"revealSign",3⟩ [a,exN b,c])).2.2 0 = 0 := by
    intro a c
    change pwRandTagFn ⟨"revealSign",3⟩ [pwRandEval n b a,pwRandEval n b (exN b),pwRandEval n b c] 0 = 0
    simp [pwRandTagFn,hne]
  let a := pwPhaseTwoChallenge σ v
  let c := exBin "KDF" (pwPhaseTwoAuth σ) (exP d)
  change ¬ 0 < (pwRandEval n b (exBin "pair" (.app ⟨"revealSign",3⟩ [a, σ ⟨r,.fresh⟩,c]) (exUn "pk" (σ ⟨r,.fresh⟩)))).2.2 0
  rw [hr]
  change ¬ 0 < ((pwRandEval n b (.app ⟨"revealSign",3⟩ [a,exN b,c])).2.2 0).abs + ((pwRandEval n b (exUn "pk" (exN b))).2.2 0).abs
  rw [hs a c,hpk,Rat.abs_of_nonneg (show (0:Rat) ≤ 0 from Rat.le_refl),Rat.add_zero]
  exact Rat.lt_irrefl

theorem pwRand_guess_pos_state : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n b, (∀ j u, (pwOccurs tr j (kFact u) ∨ pwOccurs tr j (pwHuman u)) → pwMaskTerm b u) → ∀ t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) f → pwRandPos n b t := by
  let pred := fun (S : List Fact) (tr : List (List Fact)) => ∀ n b, (∀ j u, (pwOccurs tr j (kFact u) ∨ pwOccurs tr j (pwHuman u)) → pwMaskTerm b u) → ∀ t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) f → pwRandPos n b t
  have step : ∀ S ri U tr ns (acts : List Fact), Run thy.equations thy.sig thy.protocol S tr ns → pred S tr → LStep thy.equations thy.sig thy.protocol S ri U → pred U (tr ++ [acts]) := by
    intro S ri U tr ns acts hrun ih hst n b hall t f hf he
    have hin : ∀ j u, (pwOccurs tr j (kFact u) ∨ pwOccurs tr j (pwHuman u)) → pwMaskTerm b u := fun j u h => hall j u (h.imp (pwOccurs_append_intro tr [acts] j _) (pwOccurs_append_intro tr [acts] j _))
    obtain ⟨r,hr,σ,hσ,hEq,hp,hnext⟩ := pwStep_ground_spec S ri U hst
    rcases hnext f hf with ho | ⟨g,hg,heq⟩
    · exact ih n b hin t f ho he
    · have hh := he.trans heq
      obtain ⟨v,u,hgu,hcase⟩ := pwGuessCase_sources r hr g hg hh.1.symm
      obtain ⟨v',u',hgu',hargs⟩ := pwGuessCase_all_inputs r hr g hg hh.1.symm
      have hvu : v = v' ∧ u = u' := by
        have := congrArg Fact.args (hgu.symm.trans hgu')
        simpa [pwGuessFact,exA] using this
      rcases hvu with ⟨rfl,rfl⟩
      subst g
      have hr' : List.Forall₂ svrEq [exN n,t] [σ v,u.subst σ] := hh.2
      simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at hr'
      apply (pwRand_pos_eq n b _ _ hr'.2).2
      have build : ∀ a, pwGuessFact (.var v) a ∈ r.prems → pwRandPos n b (a.subst σ) := by
        intro a hm
        obtain ⟨w,hw,heq⟩ := hp _ hm
        have ht : Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) (a.subst σ)) ((pwGuessFact (.var v) a).subst σ) := ⟨rfl,.cons hr'.1 (.cons (.refl _) .nil)⟩
        exact ih n b hin _ w hw (ht.trans heq)
      rcases hcase with rfl | ⟨fn,xs,rfl,hfn,x,hx,hm⟩ | ⟨x,y,rfl,hm,hy⟩
      · apply (pwRand_pos_eq n b _ _ hr'.1).1
        change (0 : Rat) < (if true && decide (Const.fresh n = .fresh n) then 1 else 0)
        simpa using (by decide : (0 : Rat) < 1)
      · obtain ⟨hbad,_⟩ | ⟨fn',xs',heq,hx'⟩ := hargs
        · cases hbad
        have he' := Term.app.inj heq
        rcases he' with ⟨rfl,rfl⟩
        have hmask : ∀ a ∈ xs, pwMaskTerm b (a.subst σ) := by
          intro a ha
          rcases hx' a ha with ⟨w,hw⟩ | h | h
          · obtain ⟨m,hms,hrel⟩ := hp _ hw
            exact pwGuessInputs_in_state (pwMaskTerm b) (fun u v he h => (pwMaskTerm_eq b u v he).1 h) (pwMaskTerm_app b) S tr ns hrun hin (σ w) (a.subst σ) m hms hrel
          · obtain ⟨m,hms,hrel⟩ := hp _ h
            obtain ⟨j,hj⟩ := pwIn_state_action S tr ns hrun m hms (a.subst σ) hrel
            exact hin j _ (.inl hj)
          · obtain ⟨m,hms,hrel⟩ := hp _ h
            exact (pwNoPersistentIn S tr ns hrun m hms hrel.1.symm).elim
        rw [Term.subst_app']
        have heval : (pwRandEval n b (.app fn (xs.map (Term.subst σ)))).2.2 = pwRandTagFn fn ((xs.map (Term.subst σ)).map (pwRandEval n b)) := by
          exact congrArg (fun x : pwRandCarrier => x.2.2) (Model.eval_app (pwRandModel n b) _ fn _)
        unfold pwRandPos
        rw [heval]
        apply pwRand_fn_positive fn _ (pwRandEval n b (x.subst σ)) hfn _ (List.mem_map_of_mem (List.mem_map_of_mem hx)) (build x hm)
        intro a ha
        rw [List.map_map] at ha
        obtain ⟨y,hy,rfl⟩ := List.mem_map.1 ha
        exact pwRand_mask_same n b _ (hmask y hy)
      · change 0 < (pwRandEval n b (x.subst σ)).2.2 0 * exPos ((pwRandEval n b (y.subst σ)).2.2 0)
        exact Rat.mul_pos (build x hm) (ex_pos _)
  intro S tr ns hrun
  change pred S tr
  induction hrun with
  | nil => simp [pred]
  | step acts prev hst ha hn ih => exact step _ _ _ _ _ acts prev ih hst
  | fresh acts x prev hst ha hx hn ih => exact step _ _ _ _ _ acts prev ih hst

theorem pwPrequantum_guess_aligned_registration : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → (∀ j, ¬ pwOccurs tr j pwPQ) → ∀ j n t, pwOccurs tr j (exA "BruteforceAttack" false [exN n,t]) → ∃ (U V : List Fact) (pre : List (List Fact)) (vs : List Term) (ri : Rule) (acts : List Fact) (σ : Subst) (g : Fact) (W : List Fact) (ws : List Term), Run thy.equations thy.sig thy.protocol U pre vs ∧ LStep thy.equations thy.sig thy.protocol U ri V ∧ ri.acts = (acts : Multiset Fact) ∧ (∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) ∧ pwExtends V (pre ++ [acts]) vs W (tr.take j) ws ∧ σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (rule_client_register.subst σ) ∧ g ∈ rule_client_register.concs ∧ Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) := by
  intro S tr ns hrun hno j n t hj
  obtain ⟨W,ws,hw,_,⟨f,hf,he⟩,⟨p,hp,hpt⟩⟩ := pwGuessEvent_prestate S tr ns hrun j n t hj
  obtain ⟨U,V,pre,vs,ri,r,acts,σ,g,hpr,hst,ha,hn,hx,hor,hσ,hEq,hg,hfg⟩ := pwCandidate_state_origin_aligned W (tr.take j) ws hw f hf he.1.symm
  have he' := he.trans hfg
  have hpath := pwGuessEvent_path S tr ns hrun j n t hj
  have hnp : ∀ k, ¬ pwOccurs (tr.take j) k pwPQ := by
    intro k ⟨as,has,hact⟩
    have hk := (List.getElem?_eq_some_iff.1 has).1
    simp only [List.length_take] at hk
    have hkj := lt_of_lt_of_le hk (Nat.min_le_left j tr.length)
    exact hno k ⟨as,by simpa [List.getElem?_take,hkj] using has,hact⟩
  rcases hor with rfl|rfl|rfl
  · exact ⟨U,V,pre,vs,ri,acts,σ,g,W,ws,hpr,hst,ha,hn,hx,hσ,hEq,hg,he'⟩
  · exfalso
    apply pwPrequantum_no_phase1_matching W (tr.take j) ws hw hnp n σ g pre.length t hσ hg he' hpath
    intro a haa
    exact pwLift_occurs_extends _ _ _ _ _ _ hx _ _ (pwStep_ground_actions U ri V pre acts rule_client_reconstruct_phase1 σ hEq ha hst a haa)
  · exfalso
    obtain ⟨u,hu,htu⟩ := pwPhaseTwoCandidate_terms_exact σ g t hg he'
    have noChallenge : ∀ v : String, ¬ svrEq t (pwPhaseTwoChallenge σ v) := by
      intro v hev
      exact pwReconstruct_second_step_challenge_not_guess U pre vs ri V acts σ W (tr.take j) ws hpr hst ha hEq hσ hn hx hnp n ⟨v,.pub⟩ rfl (.eq hpath hev)
    have noPayload : ∀ v r d : String, frFact (.var ⟨r,.fresh⟩) ∈ rule_client_reconstruct_phase2.prems → ¬ svrEq t (pwPhaseTwoPayload σ v r d) := by
      intro v r d hm heq
      obtain ⟨b,hb⟩ := pwFresh_val σ hσ ⟨r,.fresh⟩ rfl
      have hm' := Multiset.mem_map_of_mem (Fact.subst σ) hm
      change frFact (σ ⟨r,.fresh⟩) ∈ (rule_client_reconstruct_phase2.subst σ).prems at hm'
      rw [hb] at hm'
      have hPriv := pwPrivateRand_from_phase2 U pre vs ri V acts σ b W (tr.take j) ws hpr hst ha hEq hσ hn hx hm' hnp
      have hpos := pwRand_guess_pos_state W (tr.take j) ws hw n b (pwPrivateRand_inputs W (tr.take j) ws b hw hPriv) t p hp hpt
      exact pwRand_payload_zero n b σ v r d hb ((pwRand_pos_eq n b _ _ heq).1 hpos)
    simp only [pwPhaseTwoCandidateTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact noChallenge "sid1" htu
    · exact noChallenge "sid2" htu
    · exact noChallenge "sid3" htu
    · exact noPayload "sid1" "r1" "1" (by decide) htu
    · exact noPayload "sid2" "r2" "2" (by decide) htu
    · exact noPayload "sid3" "r3" "3" (by decide) htu

def pwIsClientZero (n : String) (f : Fact) : Prop :=
  ∃ cid sec, Fact.EqE thy.equations thy.sig (pwClient0 cid (exN n) sec) f

noncomputable def pwClientZeroCount (n : String) (s : Multiset Fact) : Nat := by
  classical
  exact s.countP (pwIsClientZero n)

def pwClientHasRegistered (n : String) (tr : List (List Fact)) : Prop := ∃ i, pwOccurs tr i (pwFact (exN n) (exN n))

theorem pwRegistrationGate_suffices : pwResidualGate rule_client_register → thy.AllTraces lemma_pw_pre_quantum_secrecy := by
  intro hReg
  apply pwGuessGate_suffices
  intro S tr ns hr T full ms hx had n sid i a b c hse hin hs hcomp hno j t hguess
  have hp := pwGuessEvent_path S tr ns hr j n t hguess
  obtain ⟨U,V,pre,vs,ri,acts,σ,g,W,ws,hpr,hst,ha,hn,hx',hσ,hEq,hg,he⟩ := pwPrequantum_guess_aligned_registration S tr ns hr hno j n t hguess
  have hacts : ∀ f ∈ rule_client_register.acts, pwOccurs tr pre.length (f.subst σ) := by
    intro f hf
    have ho := pwLift_occurs_extends _ _ _ _ _ _ hx' _ _ (pwStep_ground_actions U ri V pre acts rule_client_register σ hEq ha hst f hf)
    rw [← List.take_append_drop j tr]
    exact pwOccurs_append_intro _ _ _ _ ho
  have hkj : pre.length < j := by
    obtain ⟨f,hf⟩ : ∃ f, f ∈ rule_client_register.acts := ⟨pwFact (.var ⟨"pw",.fresh⟩) (.var ⟨"pw",.fresh⟩), by decide⟩
    have ho := pwLift_occurs_extends _ _ _ _ _ _ hx' _ _ (pwStep_ground_actions U ri V pre acts rule_client_register σ hEq ha hst f hf)
    have hlt := pwOccurs_strict_bound _ _ _ ho
    simpa only [List.length_take] using lt_of_lt_of_le (by simpa only [List.length_take] using hlt) (Nat.min_le_left j tr.length)
  have ht := pwGuessPath_append (tr.take j) n t hp (tr.drop j)
  rw [List.take_append_drop] at ht
  have hw := pwRegister_guess_same_password S tr ns hr T full ms hx n i hse σ g pre.length t hσ hg he ht hacts
  exact hReg S tr ns hr T full ms hx had n sid i a b c hse hin hs hcomp hno σ g pre.length j t hkj hσ hg (fun _ => hw) he hacts hp hguess

theorem pwClientZeroCount_pos : ∀ n s, 0 < pwClientZeroCount n s ↔ ∃ f ∈ s, pwIsClientZero n f := by
  intro n s
  classical
  exact Multiset.countP_pos

theorem pwClientZeroCount_zero : ∀ n s, pwClientZeroCount n s = 0 ↔ ∀ f ∈ s, ¬ pwIsClientZero n f := by
  intro n s
  classical
  exact Multiset.countP_eq_zero

theorem pwClientZeroCount_step : ∀ S ri U n, LStep thy.equations thy.sig thy.protocol S ri U → pwClientZeroCount n (U : Multiset Fact) = pwClientZeroCount n (S : Multiset Fact) - pwClientZeroCount n (lfacts ri.prems) + pwClientZeroCount n ri.concs := by
  intro S ri U n hst
  classical
  obtain ⟨_,_,_,_,_,hS,hl,_⟩ := hst
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hS
  unfold pwClientZeroCount
  rw [hS,Multiset.countP_add,Multiset.countP_sub hl]

theorem pwClientZero_eq : ∀ n f g, Fact.EqE thy.equations thy.sig f g → (pwIsClientZero n f ↔ pwIsClientZero n g) := by
  intro n f g h
  constructor
  · rintro ⟨c,s,he⟩; exact ⟨c,s,he.trans h⟩
  · rintro ⟨c,s,he⟩; exact ⟨c,s,he.trans h.symm⟩

theorem pwNoClientZero_if_Fr : ∀ S tr ns n, Run thy.equations thy.sig thy.protocol S tr ns → frFact (exN n) ∈ S → pwClientZeroCount n (S : Multiset Fact) = 0 ∧ ¬ pwClientHasRegistered n tr := by
  intro S tr ns n hr hf
  constructor
  · apply (pwClientZeroCount_zero _ _).2
    rintro f hf' ⟨c,s,he⟩
    exact (pwClient0_requires_spent S tr ns hr n f (Multiset.mem_coe.1 hf') c s he).2 hf
  · rintro ⟨i,hi⟩
    obtain ⟨j,_,hj⟩ := pwRegister_before_human S tr ns hr i n hi
    exact (pwHuman_occurrence_spent S tr ns hr j n hj).2 hf

theorem pwClientZeroCount_eq : ∀ n (A B : Multiset Fact), FactMultiset.EqE thy.equations thy.sig A B → pwClientZeroCount n A = pwClientZeroCount n B := by
  intro n A B h
  classical
  unfold pwClientZeroCount
  change Multiset.Rel (Fact.EqE thy.equations thy.sig) A B at h
  induction h with
  | zero => rfl
  | @cons a b as bs he h ih =>
    have hh := pwClientZero_eq n a b he
    rw [Multiset.countP_cons,Multiset.countP_cons,ih]
    by_cases hp : pwIsClientZero n a
    · simp [hp,hh.1 hp]
    · have hb : ¬ pwIsClientZero n b := fun h' => hp (hh.2 h')
      simp [hp,hb]

theorem pwSecret_ground_step_exact : ∀ S ri U (acts : List Fact) n, LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 (pwFact (exN n) (exN n)) → ∃ σ : Subst, σ.valuation thy.sig ∧ σ ⟨"pw",.fresh⟩ = exN n ∧ ri.EqE thy.equations thy.sig (rule_client_register.subst σ) := by
  intro S ri U acts n hst ha ho
  obtain ⟨r,σ,g,hr,hσ,he,hg,hrel,_⟩ := pwAligned_ground_action_source S ri U acts _ hst ha ho
  have hsrc := pwSecret_source r hr g hg hrel.1.symm
  subst r
  obtain ⟨v,k,t,haa,rfl,ht,hk⟩ := pwSecret_labels g hg hrel.1.symm
  have hre := hrel.2
  rw [Fact.subst_args, haa] at hre
  have hval : svrEq (exN n) (σ ⟨"pw",.fresh⟩) := (Forall2.cons_iff _).1 hre |>.1
  obtain ⟨m,hm⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  rw [hm] at hval
  exact ⟨σ,hσ,hm.trans (congrArg Term.const (pwConst_inj _ _ hval).symm),he⟩

theorem pwClientZeroCount_concs : ∀ S tr ns ri U n, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → 0 < pwClientZeroCount n ri.concs → frFact (exN n) ∈ S ∧ pwClientZeroCount n ri.concs ≤ 1 ∧ ri.name = rule_client_initialise.name := by
  intro S tr ns ri U n hrun hst hp
  obtain ⟨f,hf,c,s,hrel⟩ := (pwClientZeroCount_pos _ _).1 hp
  obtain ⟨r,hr,σ,hσ,he,_,_⟩ := pwStep_ground_spec S ri U hst
  obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem hf
  rw [Rule.subst_concs] at hg
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.1 hg
  have h' := hrel.trans hfg
  have hr' := pwClient0_source r hr p hp h'.1.symm
  subst r
  have h0 : p = pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩) := by
    simp [rule_client_initialise] at hp
    rcases hp with rfl|rfl
    · rfl
    · have hb : "Client_0" = "HumanGenerated" := congrArg FactSymbol.name h'.1
      contradiction
  subst p
  have hval : svrEq (exN n) (σ ⟨"pw",.fresh⟩) := (Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 h'.2).2 |>.1
  obtain ⟨m,hm⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  rw [hm] at hval
  have hb : σ ⟨"pw",.fresh⟩ = exN n := hm.trans (congrArg Term.const (pwConst_inj _ _ hval).symm)
  have hfr := Multiset.mem_map_of_mem (Fact.subst σ) (show frFact (.var ⟨"pw",.fresh⟩) ∈ rule_client_initialise.prems by decide)
  change frFact (σ ⟨"pw",.fresh⟩) ∈ (rule_client_initialise.subst σ).prems at hfr
  rw [hb] at hfr
  have hprem := pwStep_fresh_prem_exact S tr ns ri U rule_client_initialise σ n hrun hst he hfr
  refine ⟨hst.mem_prem (Multiset.mem_filter.1 hprem).1,?_,he.1⟩
  classical
  rw [pwClientZeroCount_eq n _ _ he.2.2.2]
  unfold pwClientZeroCount
  let a := (pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)).subst σ
  let b := (pwHuman (.var ⟨"pw",.fresh⟩)).subst σ
  change (a ::ₘ b ::ₘ (0 : Multiset Fact)).countP (pwIsClientZero n) ≤ 1
  have hb' : ¬ pwIsClientZero n b := by
    rintro ⟨c,s,h⟩
    have hb : "Client_0" = "HumanGenerated" := congrArg FactSymbol.name h.1
    contradiction
  rw [Multiset.countP_cons,Multiset.countP_cons_of_neg _ hb',Multiset.countP_zero]
  split <;> decide

theorem pwClientZeroCount_register_prem : ∀ S ri U (acts : List Fact) n, LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 (pwFact (exN n) (exN n)) → 0 < pwClientZeroCount n (lfacts ri.prems) ∧ 0 < pwClientZeroCount n (S : Multiset Fact) ∧ ri.name = rule_client_register.name := by
  intro S ri U acts n hst ha ho
  obtain ⟨σ,hσ,hv,he⟩ := pwSecret_ground_step_exact S ri U acts n hst ha ho
  let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
  have hp : p ∈ rule_client_register.prems := by decide
  have hmp := Multiset.mem_map_of_mem (Fact.subst σ) hp
  obtain ⟨f,hf,hfe⟩ := he.2.1.symm.mem hmp
  have hps : p.subst σ = pwClient0 (σ ⟨"cid",.pub⟩) (exN n) (σ ⟨"secret",.fresh⟩) := by
    change pwClient0 (σ ⟨"cid",.pub⟩) (σ ⟨"pw",.fresh⟩) (σ ⟨"secret",.fresh⟩) = _
    rw [hv]
  have hf0 : pwIsClientZero n f := ⟨_,_,hps ▸ hfe⟩
  have hfl : f ∈ lfacts ri.prems := Multiset.mem_filter.2 ⟨hf,by rw [← hfe.1]; rfl⟩
  exact ⟨(pwClientZeroCount_pos _ _).2 ⟨f,hfl,hf0⟩,(pwClientZeroCount_pos _ _).2 ⟨f,Multiset.mem_coe.2 (hst.mem_prem hf),hf0⟩,he.1⟩

theorem pwClientZero_registration_invariant : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ n, pwClientZeroCount n (S : Multiset Fact) ≤ 1 ∧ (pwClientHasRegistered n tr → pwClientZeroCount n (S : Multiset Fact) = 0) ∧ (∀ i j, pwOccurs tr i (pwFact (exN n) (exN n)) → pwOccurs tr j (pwFact (exN n) (exN n)) → i = j) := by
  let P := fun (S : List Fact) (tr : List (List Fact)) => ∀ n, pwClientZeroCount n (S : Multiset Fact) ≤ 1 ∧ (pwClientHasRegistered n tr → pwClientZeroCount n (S : Multiset Fact) = 0) ∧ (∀ i j, pwOccurs tr i (pwFact (exN n) (exN n)) → pwOccurs tr j (pwFact (exN n) (exN n)) → i = j)
  have step : ∀ S tr ns ri U (acts : List Fact), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → P S tr → P U (tr ++ [acts]) := by
    intro S tr ns ri U acts hr hs ha ih n
    obtain ⟨hp,hreg,hu⟩ := ih n
    have heq := pwClientZeroCount_step S ri U n hs
    have hn : pwClientHasRegistered n tr → pwClientZeroCount n ri.concs = 0 := by
      intro h
      by_contra! hpos
      exact (pwNoClientZero_if_Fr S tr ns n hr (pwClientZeroCount_concs S tr ns ri U n hr hs (Nat.pos_of_ne_zero hpos)).1).2 h
    have hnew : pwOccurs [acts] 0 (pwFact (exN n) (exN n)) → ¬ pwClientHasRegistered n tr ∧ pwClientZeroCount n (U : Multiset Fact) = 0 := by
      intro hh
      obtain ⟨hcnt,hc,hnm⟩ := pwClientZeroCount_register_prem S ri U acts n hs ha hh
      have hz : pwClientZeroCount n ri.concs = 0 := by
        by_contra! hpos
        have ha := (pwClientZeroCount_concs S tr ns ri U n hr hs (Nat.pos_of_ne_zero hpos)).2.2
        exact (by decide : rule_client_register.name ≠ rule_client_initialise.name) (hnm.symm.trans ha)
      refine ⟨fun h => ?_,?_⟩
      · have := hreg h; omega
      · omega
    refine ⟨?_,?_,?_⟩
    · by_cases hpos : 0 < pwClientZeroCount n ri.concs
      · obtain ⟨hf,h1,_⟩ := pwClientZeroCount_concs S tr ns ri U n hr hs hpos
        have hz := (pwNoClientZero_if_Fr S tr ns n hr hf).1
        omega
      · omega
    · rintro ⟨i,h⟩
      rcases pwOccurs_snoc_cases tr acts i _ h with h | ⟨_,h⟩
      · have hh : pwClientHasRegistered n tr := ⟨i,h⟩
        have hh1 := hn hh
        have hh2 := hreg hh
        omega
      · exact (hnew h).2
    · intro i j hi hj
      rcases pwOccurs_snoc_cases tr acts i _ hi with hi | ⟨hi,h0⟩ <;> rcases pwOccurs_snoc_cases tr acts j _ hj with hj | ⟨hj,h1⟩
      · exact hu i j hi hj
      · exact ((hnew h1).1 ⟨i,hi⟩).elim
      · exact ((hnew h0).1 ⟨j,hj⟩).elim
      · exact hi.trans hj.symm
  intro S tr ns hr
  change P S tr
  induction hr with
  | nil =>
    intro n
    have hz := (pwClientZeroCount_zero n (([] : List Fact) : Multiset Fact)).2 (by simp)
    refine ⟨hz.le.trans (Nat.zero_le 1),fun _ => hz,?_⟩
    intro i j hi hj
    exact (Nat.not_lt_zero i (pwOccurs_strict_bound _ i _ hi)).elim
  | step acts prev hs ha _ ih => exact step _ _ _ _ _ acts prev hs ha ih
  | fresh acts x prev hs ha _ _ ih => exact step _ _ _ _ _ acts prev hs ha ih

theorem pwAction_fixed_instance : ∀ (ri r : Rule) (σ : Subst) (acts : List Fact) f, ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 f → ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ) := by
  intro ri r σ acts f he ha ⟨as,hs,g,hg,hfg⟩
  have hh : as = acts := by simpa using hs.symm
  subst as
  have hm : g ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hg
  obtain ⟨g',hg',he'⟩ := he.2.2.1.mem hm
  rw [Rule.subst_acts] at hg'
  obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.1 hg'
  exact ⟨p,hp,hfg.trans he'⟩

theorem pwRegistration_fixed_involved : ∀ (ri : Rule) (σ : Subst) (acts : List Fact) n a b c, ri.EqE thy.equations thy.sig (rule_client_register.subst σ) → ri.acts = (acts : Multiset Fact) → σ.valuation thy.sig → pwOccurs [acts] 0 (pwInvolved (exN n) (exP a) (exP b) (exP c)) → σ ⟨"sid1",.pub⟩ = exP a ∧ σ ⟨"sid2",.pub⟩ = exP b ∧ σ ⟨"sid3",.pub⟩ = exP c := by
  intro ri σ acts n a b c he ha hσ ho
  obtain ⟨g,hg,h⟩ := pwAction_fixed_instance ri _ σ acts _ he ha ho
  let f := pwInvolved (.var ⟨"pw",.fresh⟩) (.var ⟨"sid1",.pub⟩) (.var ⟨"sid2",.pub⟩) (.var ⟨"sid3",.pub⟩)
  have hshape : ∀ g ∈ rule_client_register.acts, g.symbol.name = "InvolvedServers" → g = f := by decide
  have hg' : g.symbol.name = "InvolvedServers" := (congrArg FactSymbol.name h.1).symm
  have he' : g = f := hshape g hg hg'
  subst g
  have hs : List.Forall₂ svrEq [exN n,exP a,exP b,exP c] [σ ⟨"pw",.fresh⟩,σ ⟨"sid1",.pub⟩,σ ⟨"sid2",.pub⟩,σ ⟨"sid3",.pub⟩] := h.2
  simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at hs
  have pub : ∀ v s, v.sort = .pub → svrEq (exP s) (σ v) → σ v = exP s := by
    intro v s hv hh
    obtain ⟨x,hx⟩ := pwPub_val σ hσ v hv
    rw [hx] at hh
    exact hx.trans (congrArg Term.const (pwConst_inj _ _ hh).symm)
  exact ⟨pub _ _ rfl hs.2.1,pub _ _ rfl hs.2.2.1,pub _ _ rfl hs.2.2.2⟩

theorem pwGuessEvent_aligned_prestate : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i n t, pwOccurs tr i (exA "BruteforceAttack" false [exN n,t]) → ∃ (W : List Fact) (ws : List Term), Run thy.equations thy.sig thy.protocol W (tr.take i) ws ∧ pwExtends W (tr.take i) ws S tr ns ∧ (∃ f ∈ W, Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) f) ∧ (∃ f ∈ W, Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) f) := by
  intro S tr ns hr i n t hi
  obtain ⟨U,V,vs,ws,ri,acts,hprev,hst,ha,hact,hf,hx⟩ := pwAligned_origin_step S tr ns hr i _ hi
  have ex : pwExtends U (tr.take i) vs V (tr.take i ++ [acts]) ws := by
    rcases hf with ⟨hn,rfl⟩ | ⟨x,hn,hx',rfl⟩
    · exact .step acts .same hst ha hn
    · exact .fresh acts x .same hst ha hn hx'
  refine ⟨U,vs,hprev,pwExtends_trans _ _ _ _ _ _ _ _ _ ex hx,?_⟩
  obtain ⟨r,σ,g,hrr,hσ,heq,hg,hrel,hpre⟩ := pwAligned_ground_action_source U ri V acts _ hst ha hact
  have hsrc := pwGuessEvent_source r hrr g hg hrel.1.symm
  subst r
  let v := Term.var ⟨"v",.fresh⟩
  let tv := Term.var ⟨"t",.msg⟩
  have hshape : g = exA "BruteforceAttack" false [v,tv] := by
    simp [rule_bruteforce] at hg
    rcases hg with rfl|rfl
    · have hh : "BruteforceAttack" = "AdversaryAction" := congrArg FactSymbol.name hrel.1
      contradiction
    · rfl
  subst g
  have har : List.Forall₂ svrEq [exN n,t] [v.subst σ,tv.subst σ] := hrel.2
  simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at har
  obtain ⟨fc,hfc,hec⟩ := hpre (exA "BruteforceCandidate" true [tv]) (by decide)
  obtain ⟨fb,hfb,heb⟩ := hpre (pwGuessFact v tv) (by decide)
  exact ⟨⟨fc,hfc,(show Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) ((exA "BruteforceCandidate" true [tv]).subst σ) from ⟨rfl,.cons har.2 .nil⟩).trans hec⟩,⟨fb,hfb,(show Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) ((pwGuessFact v tv).subst σ) from ⟨rfl,.cons har.1 (.cons har.2 .nil)⟩).trans heb⟩⟩

theorem pwGuessState_aligned_registration : ∀ W tr ws, Run thy.equations thy.sig thy.protocol W tr ws → (∀ j, ¬ pwOccurs tr j pwPQ) → ∀ n t fc fb, fc ∈ W → fb ∈ W → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) fc → Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) fb → ∃ (U V : List Fact) (pre : List (List Fact)) (vs : List Term) (ri : Rule) (acts : List Fact) (σ : Subst) (g : Fact), Run thy.equations thy.sig thy.protocol U pre vs ∧ LStep thy.equations thy.sig thy.protocol U ri V ∧ ri.acts = (acts : Multiset Fact) ∧ (∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) ∧ pwExtends V (pre ++ [acts]) vs W tr ws ∧ σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (rule_client_register.subst σ) ∧ g ∈ rule_client_register.concs ∧ Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) := by
  intro W tr ws hw hnp n t fc fb hfc hfb he hpt
  obtain ⟨U,V,pre,vs,ri,r,acts,σ,g,hpr,hst,ha,hn,hx,hor,hσ,hEq,hg,hfg⟩ := pwCandidate_state_origin_aligned W tr ws hw fc hfc he.1.symm
  have he' := he.trans hfg
  have hpath := pwGuessPath_state W tr ws hw n t fb hfb hpt
  rcases hor with rfl|rfl|rfl
  · exact ⟨U,V,pre,vs,ri,acts,σ,g,hpr,hst,ha,hn,hx,hσ,hEq,hg,he'⟩
  · exfalso
    apply pwPrequantum_no_phase1_matching W tr ws hw hnp n σ g pre.length t hσ hg he' hpath
    intro a haa
    exact pwLift_occurs_extends _ _ _ _ _ _ hx _ _ (pwStep_ground_actions U ri V pre acts rule_client_reconstruct_phase1 σ hEq ha hst a haa)
  · exfalso
    obtain ⟨u,hu,htu⟩ := pwPhaseTwoCandidate_terms_exact σ g t hg he'
    have noChallenge : ∀ v : String, ¬ svrEq t (pwPhaseTwoChallenge σ v) := by
      intro v hev
      exact pwReconstruct_second_step_challenge_not_guess U pre vs ri V acts σ W tr ws hpr hst ha hEq hσ hn hx hnp n ⟨v,.pub⟩ rfl (.eq hpath hev)
    have noPayload : ∀ v r d : String, frFact (.var ⟨r,.fresh⟩) ∈ rule_client_reconstruct_phase2.prems → ¬ svrEq t (pwPhaseTwoPayload σ v r d) := by
      intro v r d hm heq
      obtain ⟨b,hb⟩ := pwFresh_val σ hσ ⟨r,.fresh⟩ rfl
      have hm' := Multiset.mem_map_of_mem (Fact.subst σ) hm
      change frFact (σ ⟨r,.fresh⟩) ∈ (rule_client_reconstruct_phase2.subst σ).prems at hm'
      rw [hb] at hm'
      have hPriv := pwPrivateRand_from_phase2 U pre vs ri V acts σ b W tr ws hpr hst ha hEq hσ hn hx hm' hnp
      have hpos := pwRand_guess_pos_state W tr ws hw n b (pwPrivateRand_inputs W tr ws b hw hPriv) t fb hfb hpt
      exact pwRand_payload_zero n b σ v r d hb ((pwRand_pos_eq n b _ _ heq).1 hpos)
    simp only [pwPhaseTwoCandidateTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact noChallenge "sid1" htu
    · exact noChallenge "sid2" htu
    · exact noChallenge "sid3" htu
    · exact noPayload "sid1" "r1" "1" (by decide) htu
    · exact noPayload "sid2" "r2" "2" (by decide) htu
    · exact noPayload "sid3" "r3" "3" (by decide) htu

def pwProtectedRegistrationGate : Prop :=
  ∀ (U V W T : List Fact) (pre tr full : List (List Fact)) (vs ws ms : List Term)
      (ri : Rule) (acts : List Fact) (σ : Subst) (sid n : String) (g : Fact) (t : Term),
    Run thy.equations thy.sig thy.protocol U pre vs →
    LStep thy.equations thy.sig thy.protocol U ri V → ri.acts = (acts : Multiset Fact) →
    (∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) →
    pwExtends V (pre ++ [acts]) vs W tr ws → pwExtends W tr ws T full ms →
    thy.Admissible (Trace.ofLists full) → (∀ k, ¬ pwOccurs full k (pwComp (exP sid))) →
    (∀ k, ¬ pwOccurs tr k pwPQ) →
    σ.valuation thy.sig → ri.EqE thy.equations thy.sig (rule_client_register.subst σ) →
    σ ⟨"pw",.fresh⟩ = exN n → exP sid ∈ [σ ⟨"sid1",.pub⟩,σ ⟨"sid2",.pub⟩,σ ⟨"sid3",.pub⟩] →
    g ∈ rule_client_register.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) →
    ∀ fb ∈ W, Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) fb → False

theorem pwProtectedRegistrationGate_suffices : pwProtectedRegistrationGate → thy.AllTraces lemma_pw_pre_quantum_secrecy := by
  intro hgate
  apply pwGuessGate_suffices
  intro S tr ns hr T full ms hx had n sid i a b c hse hin hsid hcomp hno j t hguess
  obtain ⟨W,ws,hw,hwx,⟨fc,hfc,hec⟩,⟨fb,hfb,heb⟩⟩ := pwGuessEvent_aligned_prestate S tr ns hr j n t hguess
  have hnp : ∀ k, ¬ pwOccurs (tr.take j) k pwPQ := fun k h => hno k (pwLift_occurs_extends _ _ _ _ _ _ hwx k _ h)
  obtain ⟨U,V,pre,vs,ri,acts,σ,g,hpr,hst,ha,hn,hcand,hσ,hEq,hg,hmatch⟩ := pwGuessState_aligned_registration W (tr.take j) ws hw hnp n t fc fb hfc hfb hec heb
  have hWF := pwExtends_trans _ _ _ _ _ _ _ _ _ hwx hx
  have hVF := pwExtends_trans _ _ _ _ _ _ _ _ _ hcand hWF
  have hacts : ∀ f ∈ rule_client_register.acts, pwOccurs (tr.take j) pre.length (f.subst σ) := fun f hf => pwLift_occurs_extends _ _ _ _ _ _ hcand _ _ (pwStep_ground_actions U ri V pre acts rule_client_register σ hEq ha hst f hf)
  have hpath := pwGuessPath_state W (tr.take j) ws hw n t fb hfb heb
  have hval := pwRegister_guess_same_password W (tr.take j) ws hw T full ms hWF n i hse σ g pre.length t hσ hg hmatch hpath hacts
  let pf := pwFact (.var ⟨"pw",.fresh⟩) (.var ⟨"pw",.fresh⟩)
  have hp : pf ∈ rule_client_register.acts := by decide
  have hp' : pf.subst σ = pwFact (exN n) (exN n) := by
    change pwFact (σ ⟨"pw",.fresh⟩) (σ ⟨"pw",.fresh⟩) = _
    rw [hval]
  have hactual := pwLift_occurs_extends _ _ _ _ _ _ hWF _ _ (hacts pf hp)
  rw [hp'] at hactual
  have hrunfull := pwExtends_replay S tr ns T full ms hx hr
  have hid := (pwClientZero_registration_invariant T full ms hrunfull n).2.2 i pre.length hse hactual
  rw [hid] at hin
  have hin' : pwOccurs [acts] 0 (pwInvolved (exN n) (exP a) (exP b) (exP c)) := by
    obtain ⟨s,he⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hVF
    rw [he] at hin
    have hl : pre.length < (pre ++ [acts]).length := by simp
    have hm := (pwOccurs_append_left _ _ _ _ hl).1 hin
    rcases pwOccurs_snoc_cases _ _ _ _ hm with h | h
    · exact (Nat.lt_irrefl _ (pwOccurs_strict_bound _ _ _ h)).elim
    · exact h.2
  obtain ⟨h1,h2,h3⟩ := pwRegistration_fixed_involved ri σ acts n a b c hEq ha hσ hin'
  have hmem : exP sid ∈ [σ ⟨"sid1",.pub⟩,σ ⟨"sid2",.pub⟩,σ ⟨"sid3",.pub⟩] := by
    rw [h1,h2,h3]
    exact List.mem_map_of_mem hsid
  exact hgate U V W T pre (tr.take j) full vs ws ms ri acts σ sid n g t hpr hst ha hn hcand hWF had hcomp hnp hσ hEq hval hmem hg hmatch fb hfb heb

def pwMixScalar (a b : Rat) (v : Rat × Rat) : Rat × Rat :=
  let u := a * (v.1 + v.2)
  let w := b * (v.1 + 2 * v.2)
  (2 * u - w, w - u)

def pwMixAdd (u v : Rat × Rat) : Rat × Rat := (u.1 + v.1,u.2 + v.2)

def pwMixNeg (u : Rat × Rat) : Rat × Rat := (-u.1,-u.2)

theorem pwMixScalar_one : ∀ v, pwMixScalar 1 1 v = v := by
  intro v
  apply Prod.ext <;> simp only [pwMixScalar] <;> grind

theorem pwMixScalar_add : ∀ a b c d v, pwMixScalar (a+c) (b+d) v = pwMixAdd (pwMixScalar a b v) (pwMixScalar c d v) := by
  intro a b c d v
  apply Prod.ext <;> simp only [pwMixScalar,pwMixAdd] <;> grind

theorem pwMixScalar_padd : ∀ a b v w, pwMixScalar a b (pwMixAdd v w) = pwMixAdd (pwMixScalar a b v) (pwMixScalar a b w) := by
  intro a b v w
  apply Prod.ext <;> simp only [pwMixScalar,pwMixAdd] <;> grind

theorem pwMixScalar_mult : ∀ a b c d v, pwMixScalar c d (pwMixScalar a b v) = pwMixScalar (a*c) (b*d) v := by
  intro a b c d v
  apply Prod.ext <;> simp only [pwMixScalar] <;> grind

theorem pwMixScalar_common : ∀ a v, (pwMixScalar a a v).1 = a * v.1 := by
  intro a v
  simp only [pwMixScalar]
  grind

theorem pwMixScalar_blinded : ∀ a v, (pwMixScalar a (2*a) (v,0)).1 = 0 := by
  intro a v
  simp only [pwMixScalar]
  grind

def pwScalarTrackFn (f : FunctionSymbol) (xs : List (ExCarrier × ExCarrier)) : ExCarrier × ExCarrier :=
  (exMFn' f (xs.map Prod.fst),
    if f = ⟨"exp",2⟩ then
      match xs with
      | [a,b] => fun i => a.2 i * exPos (b.1 i)
      | _ => exMFn' f (xs.map Prod.snd)
    else exMFn' f (xs.map Prod.snd))

def pwScalarTrackModel (C : Const → ExCarrier) : Model :=
  ⟨ExCarrier × ExCarrier, fun c => (fun _ => 0, C c), pwScalarTrackFn⟩

def pwScalarTrackEval (C : Const → ExCarrier) (t : Term) : ExCarrier × ExCarrier :=
  (pwScalarTrackModel C).eval (fun _ => (fun _ => 0, fun _ => 0)) t

def pwScalarMask (C D : Const → ExCarrier) (t : Term) : Prop :=
  (pwScalarTrackEval C t).2 = (pwScalarTrackEval D t).2

theorem pwScalarTrack_projection : ∀ C (ρ : Var → (pwScalarTrackModel C).V) t, ((pwScalarTrackModel C).eval ρ t).1 = (pwMaskModel "" false).eval (fun v => (ρ v).1) t := by
  intro C ρ t
  refine Term.rec (motive_1 := fun t => ((pwScalarTrackModel C).eval ρ t).1 = (pwMaskModel "" false).eval (fun v => (ρ v).1) t) (motive_2 := fun ts => (ts.map ((pwScalarTrackModel C).eval ρ)).map Prod.fst = ts.map ((pwMaskModel "" false).eval (fun v => (ρ v).1))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih
    exact (congrArg (exMFn' f) ((congrArg (List.map Prod.fst) (Model.evalList_eq_map (pwScalarTrackModel C) ρ ts)).trans (ih.trans (Model.evalList_eq_map (pwMaskModel "" false) (fun v => (ρ v).1) ts).symm)))
  · rfl
  · intro a as ha hs; change ((pwScalarTrackModel C).eval ρ a).1 :: _ = _; rw [ha, hs]; rfl

theorem pwScalarTrack_sat : ∀ C, (pwScalarTrackModel C).Satisfies thy.equations := by
  intro C e he ρ
  have ht := pwModel_reconst C e he (fun v => (ρ v).2)
  apply Prod.ext
  · rw [pwScalarTrack_projection,pwScalarTrack_projection]; exact pwModel_reconst (pwMaskVal "" false) e he _
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
    all_goals try exact ht
    · funext i
      change (ρ ⟨"x.1",.msg⟩).2 i * exPos ((ρ ⟨"x.2",.msg⟩).1 i) * exPos ((ρ ⟨"x.3",.msg⟩).1 i) = (ρ ⟨"x.1",.msg⟩).2 i * exPos (exSigned (exPos ((ρ ⟨"x.2",.msg⟩).1 i) * exPos ((ρ ⟨"x.3",.msg⟩).1 i)))
      rw [ex_pos_signed (Rat.mul_pos (ex_pos _) (ex_pos _)),Rat.mul_assoc]
    · funext i
      change (0 : Rat) * exPos ((ρ ⟨"x.1",.msg⟩).1 i) = 0
      exact Rat.zero_mul _
    · funext i
      change (ρ ⟨"x",.msg⟩).2 i * exPos (exSigned (exPos ((ρ ⟨"y",.msg⟩).1 i) + exPos ((ρ ⟨"z",.msg⟩).1 i))) = (ρ ⟨"x",.msg⟩).2 i * exPos ((ρ ⟨"y",.msg⟩).1 i) + (ρ ⟨"x",.msg⟩).2 i * exPos ((ρ ⟨"z",.msg⟩).1 i)
      rw [ex_pos_signed (pwRat_pos_add _ _ (ex_pos _) (Rat.le_of_lt (ex_pos _))),Rat.mul_add]
    · funext i
      change ((ρ ⟨"x",.msg⟩).2 i + (ρ ⟨"y",.msg⟩).2 i) * exPos ((ρ ⟨"z",.msg⟩).1 i) = (ρ ⟨"x",.msg⟩).2 i * exPos ((ρ ⟨"z",.msg⟩).1 i) + (ρ ⟨"y",.msg⟩).2 i * exPos ((ρ ⟨"z",.msg⟩).1 i)
      exact Rat.add_mul ..

theorem pwScalarMask_eq : ∀ C D t u, svrEq t u → (pwScalarMask C D t ↔ pwScalarMask C D u) := by
  intro C D t u h
  have hC : pwScalarTrackEval C t = pwScalarTrackEval C u := Model.eval_sound (pwScalarTrack_sat C) _ h
  have hD : pwScalarTrackEval D t = pwScalarTrackEval D u := Model.eval_sound (pwScalarTrack_sat D) _ h
  unfold pwScalarMask
  rw [hC,hD]

theorem pwScalarTrack_same_fst : ∀ C D t, (pwScalarTrackEval C t).1 = (pwScalarTrackEval D t).1 := by
  intro C D t
  exact (pwScalarTrack_projection C (fun _ => (fun _ => 0,fun _ => 0)) t).trans (pwScalarTrack_projection D (fun _ => (fun _ => 0,fun _ => 0)) t).symm

theorem pwScalarMask_reveal_message : ∀ C D a b c, pwScalarMask C D a → pwScalarMask C D (.app ⟨"revealSign",3⟩ [a,b,c]) := by
  intro C D a b c h
  exact h

theorem pwScalarMask_app : ∀ C D (fn : FunctionSymbol) xs, (∀ a ∈ xs, pwScalarMask C D a) → pwScalarMask C D (.app fn xs) := by
  intro C D fn xs h
  have hh : xs.map (pwScalarTrackEval C) = xs.map (pwScalarTrackEval D) := by
    apply List.map_congr_left
    intro a ha
    exact Prod.ext (pwScalarTrack_same_fst C D a) (h a ha)
  have hx : ∀ X, pwScalarTrackEval X (.app fn xs) = pwScalarTrackFn fn (xs.map (pwScalarTrackEval X)) := by
    intro X
    exact Model.eval_app (pwScalarTrackModel X) _ fn xs
  unfold pwScalarMask
  rw [hx,hx,hh]

theorem pwScalarMask_exp : ∀ C D a b, pwScalarMask C D a → pwScalarMask C D (exBin "exp" a b) := by
  intro C D a b h
  change (fun i => (pwScalarTrackEval C a).2 i * exPos ((pwScalarTrackEval C b).1 i)) = (fun i => (pwScalarTrackEval D a).2 i * exPos ((pwScalarTrackEval D b).1 i))
  apply funext
  intro i
  rw [congrFun h i, congrFun (pwScalarTrack_same_fst C D b) i]

theorem pwScalarMask_unconstrained : ∀ C D (f : FunctionSymbol) l, pwUnconstrained f.name → pwScalarMask C D (.app f l) := by
  intro C D f l hf
  simp [pwUnconstrained] at hf
  have aux : ∀ (ls : List (ExCarrier × ExCarrier)), (pwScalarTrackFn f ls).2 = fun _ => 0 := by
    intro ls
    rcases hf with hf|hf|hf <;> have hne : f ≠ ⟨"exp",2⟩ := by intro h; simp [h] at hf
    all_goals
      unfold pwScalarTrackFn
      rw [if_neg hne]
      have haux : ∀ (xs : List ExCarrier), exMFn' f xs = fun _ => 0 := by
        intro xs
        cases xs with
        | nil => rfl
        | cons a xs =>
          cases xs with
          | nil => simp [exMFn',hf]
          | cons b xs =>
            cases xs with
            | nil => simp [exMFn',hf]
            | cons c xs => cases xs <;> simp [exMFn',hf]
      exact haux _
  show (pwScalarTrackEval C (.app f l)).2 = (pwScalarTrackEval D (.app f l)).2
  have he : ∀ X, (pwScalarTrackEval X (.app f l)).2 = (fun _ => (0 : Rat)) := fun X => aux ((pwScalarTrackModel X).evalList (fun _ => (fun _ => 0,fun _ => 0)) l)
  exact (he C).trans (he D).symm

theorem pwNoPriorGuess_masked_knowledge : ∀ W tr ws T full ms, Run thy.equations thy.sig thy.protocol W tr ws → pwExtends W tr ws T full ms → ∀ n i, pwOccurs full i (pwFact (exN n) (exN n)) → (∀ j, ¬ pwOccurs tr j pwPQ) → (∀ j v, ¬ pwOccurs tr j (exA "BruteforceAttack" false [exN n,v])) → ∀ j v, pwOccurs tr j (kFact v) → pwMaskTerm n v := by
  intro W tr ws T full ms hw hx n i hreg hpq hguess j v hk
  obtain ⟨U,us,hr,he,u,hu,hu'⟩ := pwK_aligned_prestate W tr ws hw j v hk
  have he' := pwExtends_trans _ _ _ _ _ _ _ _ _ he hx
  have h := pwMask_run U (tr.take j) us hr T full ms he' n i hreg (fun k h => hpq k (pwLift_occurs_extends _ _ _ _ _ _ he k _ h)) (fun k v h => hguess k v (pwLift_occurs_extends _ _ _ _ _ _ he k _ h)) u hu
  exact (pwMaskFact_transport n _ _ hu' h).1 (by change "K" ∈ pwMaskNames; decide) v (by simp [kFact])

def pwProtectedRegistrationFirstGate : Prop :=
  ∀ (U V W T : List Fact) (pre tr full : List (List Fact)) (vs ws ms : List Term)
      (ri : Rule) (acts : List Fact) (σ : Subst) (sid n : String) (g : Fact) (t : Term),
    Run thy.equations thy.sig thy.protocol U pre vs →
    LStep thy.equations thy.sig thy.protocol U ri V → ri.acts = (acts : Multiset Fact) →
    (∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) →
    pwExtends V (pre ++ [acts]) vs W tr ws → pwExtends W tr ws T full ms →
    thy.Admissible (Trace.ofLists full) → (∀ k, ¬ pwOccurs full k (pwComp (exP sid))) →
    (∀ k, ¬ pwOccurs tr k pwPQ) →
    (∀ k v, ¬ pwOccurs tr k (exA "BruteforceAttack" false [exN n,v])) →
    (∀ k v, pwOccurs tr k (kFact v) → pwMaskTerm n v) →
    σ.valuation thy.sig → ri.EqE thy.equations thy.sig (rule_client_register.subst σ) →
    σ ⟨"pw",.fresh⟩ = exN n → exP sid ∈ [σ ⟨"sid1",.pub⟩,σ ⟨"sid2",.pub⟩,σ ⟨"sid3",.pub⟩] →
    g ∈ rule_client_register.concs → Fact.EqE thy.equations thy.sig (exA "BruteforceCandidate" true [t]) (g.subst σ) →
    ∀ fb ∈ W, Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) fb → False

theorem pwProtectedRegistrationFirstGate_suffices : pwProtectedRegistrationFirstGate → thy.AllTraces lemma_pw_pre_quantum_secrecy := by
  intro hgate
  apply pwGuessGate_suffices
  intro S tr ns hr T full ms hx had n sid i a b c hse hin hsid hcomp hno j0 t0 hguess0
  obtain ⟨j,t,X,xs,hguess,_,hfirst,_⟩ := pwFirstGuess_prefix S tr ns n hr ⟨j0,t0,hguess0⟩
  obtain ⟨W,ws,hw,hwx,⟨fc,hfc,hec⟩,⟨fb,hfb,heb⟩⟩ := pwGuessEvent_aligned_prestate S tr ns hr j n t hguess
  have hnp : ∀ k, ¬ pwOccurs (tr.take j) k pwPQ := fun k h => hno k (pwLift_occurs_extends _ _ _ _ _ _ hwx k _ h)
  obtain ⟨U,V,pre,vs,ri,acts,σ,g,hpr,hst,ha,hn,hcand,hσ,hEq,hg,hmatch⟩ := pwGuessState_aligned_registration W (tr.take j) ws hw hnp n t fc fb hfc hfb hec heb
  have hWF := pwExtends_trans _ _ _ _ _ _ _ _ _ hwx hx
  have hVF := pwExtends_trans _ _ _ _ _ _ _ _ _ hcand hWF
  have hmask := pwNoPriorGuess_masked_knowledge W (tr.take j) ws T full ms hw hWF n i hse hnp hfirst
  have hacts : ∀ f ∈ rule_client_register.acts, pwOccurs (tr.take j) pre.length (f.subst σ) := fun f hf => pwLift_occurs_extends _ _ _ _ _ _ hcand _ _ (pwStep_ground_actions U ri V pre acts rule_client_register σ hEq ha hst f hf)
  have hpath := pwGuessPath_state W (tr.take j) ws hw n t fb hfb heb
  have hval := pwRegister_guess_same_password W (tr.take j) ws hw T full ms hWF n i hse σ g pre.length t hσ hg hmatch hpath hacts
  let pf := pwFact (.var ⟨"pw",.fresh⟩) (.var ⟨"pw",.fresh⟩)
  have hp : pf ∈ rule_client_register.acts := by decide
  have hp' : pf.subst σ = pwFact (exN n) (exN n) := by
    change pwFact (σ ⟨"pw",.fresh⟩) (σ ⟨"pw",.fresh⟩) = _
    rw [hval]
  have hactual := pwLift_occurs_extends _ _ _ _ _ _ hWF _ _ (hacts pf hp)
  rw [hp'] at hactual
  have hrunfull := pwExtends_replay S tr ns T full ms hx hr
  have hid := (pwClientZero_registration_invariant T full ms hrunfull n).2.2 i pre.length hse hactual
  rw [hid] at hin
  have hin' : pwOccurs [acts] 0 (pwInvolved (exN n) (exP a) (exP b) (exP c)) := by
    obtain ⟨s,he⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hVF
    rw [he] at hin
    have hl : pre.length < (pre ++ [acts]).length := by simp
    have hm := (pwOccurs_append_left _ _ _ _ hl).1 hin
    rcases pwOccurs_snoc_cases _ _ _ _ hm with h | h
    · exact (Nat.lt_irrefl _ (pwOccurs_strict_bound _ _ _ h)).elim
    · exact h.2
  obtain ⟨h1,h2,h3⟩ := pwRegistration_fixed_involved ri σ acts n a b c hEq ha hσ hin'
  have hmem : exP sid ∈ [σ ⟨"sid1",.pub⟩,σ ⟨"sid2",.pub⟩,σ ⟨"sid3",.pub⟩] := by
    rw [h1,h2,h3]
    exact List.mem_map_of_mem hsid
  exact hgate U V W T pre (tr.take j) full vs ws ms ri acts σ sid n g t hpr hst ha hn hcand hWF had hcomp hnp hfirst hmask hσ hEq hval hmem hg hmatch fb hfb heb

theorem pwProtectedRegistration_oprf_fresh : ∀ (σ : Subst) (sid : String), σ.valuation thy.sig → exP sid ∈ [σ ⟨"sid1",.pub⟩,σ ⟨"sid2",.pub⟩,σ ⟨"sid3",.pub⟩] → ∃ (d b : String), (d = "1" ∨ d = "2" ∨ d = "3") ∧ σ ⟨"sid" ++ d,.pub⟩ = exP sid ∧ σ ⟨"koprf" ++ d,.fresh⟩ = exN b ∧ frFact (exN b) ∈ (rule_client_register.subst σ).prems := by
  intro σ sid hσ hsid
  have mk : ∀ d : String, (d = "1" ∨ d = "2" ∨ d = "3") → σ ⟨"sid" ++ d,.pub⟩ = exP sid → ∃ b, σ ⟨"koprf" ++ d,.fresh⟩ = exN b ∧ frFact (exN b) ∈ (rule_client_register.subst σ).prems := by
    intro d hd _
    obtain ⟨b,hb⟩ := pwFresh_val σ hσ ⟨"koprf" ++ d,.fresh⟩ rfl
    have hp : frFact (.var ⟨"koprf" ++ d,.fresh⟩) ∈ rule_client_register.prems := by
      rcases hd with rfl|rfl|rfl <;> decide
    have hm := Multiset.mem_map_of_mem (Fact.subst σ) hp
    change frFact (σ ⟨"koprf" ++ d,.fresh⟩) ∈ (rule_client_register.subst σ).prems at hm
    rw [hb] at hm
    exact ⟨b,hb,hm⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hsid
  rcases hsid with ha|ha|ha
  · obtain ⟨b,hb,hf⟩ := mk "1" (.inl rfl) ha.symm
    exact ⟨"1",b,.inl rfl,ha.symm,hb,hf⟩
  · obtain ⟨b,hb,hf⟩ := mk "2" (.inr (.inl rfl)) ha.symm
    exact ⟨"2",b,.inr (.inl rfl),ha.symm,hb,hf⟩
  · obtain ⟨b,hb,hf⟩ := mk "3" (.inr (.inr rfl)) ha.symm
    exact ⟨"3",b,.inr (.inr rfl),ha.symm,hb,hf⟩

theorem pwScalarMask_pair_iff : ∀ C D a b, pwScalarMask C D (exBin "pair" a b) ↔ pwScalarMask C D a ∧ pwScalarMask C D b := by
  intro C D a b
  constructor
  · intro h
    have hh : exPair (pwScalarTrackEval C a).2 (pwScalarTrackEval C b).2 = exPair (pwScalarTrackEval D a).2 (pwScalarTrackEval D b).2 := h
    constructor
    · funext i
      have hi := congrFun hh (2*i)
      simpa [exPair] using hi
    · funext i
      have hi := congrFun hh (2*i+1)
      have hd : (2*i+1)/2 = i := by omega
      simpa [exPair,hd] using hi
  · rintro ⟨ha,hb⟩
    apply pwScalarMask_app
    change ∀ t ∈ [a,b], pwScalarMask C D t
    simp [ha,hb]

theorem pwScalarMask_blind_point : ∀ C D p b, pwScalarMask C D (exBin "exp" (exUn "h" p) b) := by
  intro C D p b
  exact pwScalarMask_exp C D _ b (pwScalarMask_unconstrained C D ⟨"h",1⟩ [p] (by simp [pwUnconstrained]))

def pwScalarClean (b : String) : Term → Prop := pwScalarMask (pwMaskVal b false) (pwMaskVal b true)

def pwScalarServer (full : List (List Fact)) (u : Term) : Prop := ∃ j, pwOccurs full j (exA "Server" true [u])

def pwScalarClient (full : List (List Fact)) (u : Term) : Prop := ¬ pwScalarServer full u ∧ ¬ svrEq u (exP "adv")

def pwScalarNoComp (full : List (List Fact)) (u : Term) : Prop := ∀ j, ¬ pwOccurs full j (pwComp u)

def pwScalarRegShape (b : String) (m : Term) : Prop :=
  ∃ c d e k : Term, svrEq m (exBin "pair" c (exBin "pair" d (exBin "pair" e k))) ∧
    pwScalarClean b c ∧ pwScalarClean b e ∧ pwScalarClean b k

def pwScalarRoute (b : String) (full : List (List Fact)) (s : String) (sender receiver m : Term) : Prop :=
  (pwScalarClean b m) ∨
  (svrEq receiver (exP s) ∧ ¬ svrEq sender (exP "adv") ∧ pwScalarRegShape b m) ∨
  (svrEq sender (exP s) ∧ pwScalarClient full receiver)

def pwScalarShape (b : String) (full : List (List Fact)) (s : String) (sym : FactSymbol) (args : List Term) : Prop :=
  match sym.name, args with
  | "Out", [m] | "In", [m] | "K", [m] => pwScalarClean b m
  | "SCOut", [u,v,m] | "SCIn", [u,v,m] => pwScalarRoute b full s u v m
  | "SCKnows", [u,m] => pwScalarClean b m ∨ pwScalarNoComp full u
  | "Server_1", [_,_,_,e,_] | "Server_2", [_,_,e,_,_] => pwScalarClean b e
  | "Client_0", [_,_,sec] => pwScalarClean b sec
  | _, _ => True

def pwScalarFact (b : String) (full : List (List Fact)) (s : String) (f : Fact) : Prop :=
  ∀ xs, List.Forall₂ svrEq f.args xs → pwScalarShape b full s f.symbol xs

def pwScalarState (b : String) (full : List (List Fact)) (s : String) (S : List Fact) (tr : List (List Fact)) : Prop :=
  (∀ f ∈ S, pwScalarFact b full s f) ∧
  (∀ i m, pwOccurs tr i (kFact m) → pwScalarClean b m) ∧
  (∀ i, ¬ pwOccurs tr i (pwHuman (exN b)))

theorem pwScalarClean_eq : ∀ b t u, svrEq t u → (pwScalarClean b t ↔ pwScalarClean b u) := by
  intro b t u h
  exact pwScalarMask_eq _ _ _ _ h

theorem pwScalarClean_app : ∀ b fn xs, (∀ a ∈ xs, pwScalarClean b a) → pwScalarClean b (.app fn xs) := by
  intro b fn xs h
  exact pwScalarMask_app _ _ _ _ h

theorem pwScalarFact_transport : ∀ b full s f g, Fact.EqE thy.equations thy.sig f g → pwScalarFact b full s g → pwScalarFact b full s f := by
  intro b full s f g h hg xs he
  rw [h.1]
  have htr := (Fact.EqE.trans h.symm (show Fact.EqE thy.equations thy.sig f ⟨f.symbol,xs⟩ from ⟨rfl,he⟩)).2
  exact hg xs htr

theorem pwScalarClean_const : ∀ b c, c ≠ .fresh b → pwScalarClean b (.const c) := by
  intro b c hc
  change (fun _ : Nat => if false && decide (c = .fresh b) then (1:Rat) else 0) = (fun _ : Nat => if true && decide (c = .fresh b) then (1:Rat) else 0)
  simp [hc]

theorem pwScalarServer_eq : ∀ full u v, svrEq u v → (pwScalarServer full u ↔ pwScalarServer full v) := by
  intro full u v he
  have h : Fact.EqE thy.equations thy.sig (exA "Server" true [u]) (exA "Server" true [v]) := ⟨rfl,.cons he .nil⟩
  exact ⟨fun ⟨i,hi⟩ => ⟨i,pwOccurs_transport _ _ _ _ h.symm hi⟩,fun ⟨i,hi⟩ => ⟨i,pwOccurs_transport _ _ _ _ h hi⟩⟩

theorem pwScalarNoComp_eq : ∀ full u v, svrEq u v → (pwScalarNoComp full u ↔ pwScalarNoComp full v) := by
  intro full u v he
  have h : Fact.EqE thy.equations thy.sig (pwComp u) (pwComp v) := ⟨rfl,.cons he .nil⟩
  exact ⟨fun hu i hi => hu i (pwOccurs_transport _ _ _ _ h hi),fun hv i hi => hv i (pwOccurs_transport _ _ _ _ h.symm hi)⟩

theorem pwScalarClean_pair : ∀ b x y, pwScalarClean b (exBin "pair" x y) ↔ pwScalarClean b x ∧ pwScalarClean b y := by
  intro b x y; exact pwScalarMask_pair_iff _ _ _ _

theorem pwScalarRoute_eq : ∀ b full s u v m u' v' m', svrEq u u' → svrEq v v' → svrEq m m' → (pwScalarRoute b full s u v m ↔ pwScalarRoute b full s u' v' m') := by
  intro b full s u v m u' v' m' hu hv hm
  have one : ∀ u v m u' v' m', svrEq u u' → svrEq v v' → svrEq m m' → pwScalarRoute b full s u v m → pwScalarRoute b full s u' v' m' := by
    intro u v m u' v' m' hu hv hm hh
    rcases hh with h|⟨hr,hn,c,d,e,k,hp,hc,he,hk⟩|⟨hs,hw,hn⟩
    · exact .inl ((pwScalarClean_eq b _ _ hm).1 h)
    · exact .inr (.inl ⟨hv.symm.trans hr,fun h => hn (hu.trans h),c,d,e,k,hm.symm.trans hp,hc,he,hk⟩)
    · exact .inr (.inr ⟨hu.symm.trans hs,fun h => hw ((pwScalarServer_eq full _ _ hv).2 h),fun h => hn (hv.trans h)⟩)
  exact ⟨one _ _ _ _ _ _ hu hv hm,one _ _ _ _ _ _ hu.symm hv.symm hm.symm⟩

theorem pwScalarServerState : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ (T : List Fact) full ms, pwExtends S tr ns T full ms → ∀ f ∈ S, ∀ u, Fact.EqE thy.equations thy.sig (exA "Server" true [u]) f → pwScalarServer full u := by
  intro S tr ns hr T full ms hx f hf u he
  obtain ⟨i,hi⟩ := pwServerState_origin S tr ns hr f hf he.1.symm
  exact ⟨i,pwLift_occurs_extends _ _ _ _ _ _ hx i _ (pwOccurs_transport tr i _ _ he hi)⟩

theorem pwScalarCompState : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ (T : List Fact) full ms, pwExtends S tr ns T full ms → ∀ f ∈ S, ∀ u, Fact.EqE thy.equations thy.sig (pwComp u) f → ∃ i, pwOccurs full i (pwComp u) := by
  intro S tr ns hr T full ms hx f hf u he
  obtain ⟨i,hi⟩ := pwCompState_origin S tr ns hr f hf he.1.symm
  exact ⟨i,pwLift_occurs_extends _ _ _ _ _ _ hx i _ (pwOccurs_transport tr i _ _ he hi)⟩

theorem pwScalarComp_server : ∀ S full ms, Run thy.equations thy.sig thy.protocol S full ms → ∀ u, ¬ pwScalarServer full u → pwScalarNoComp full u := by
  intro S full ms hr u hn i hi
  obtain ⟨j,_,hj⟩ := pwCompromise_requires_creation S full ms hr i u hi
  exact hn ⟨j,hj⟩

theorem pwScalarFresh_value : ∀ b (σ : Subst) v, σ.valuation thy.sig → v.sort = .fresh → σ v ≠ exN b → pwScalarClean b (σ v) := by
  intro b σ v hσ hv hn
  obtain ⟨a,ha⟩ := pwFresh_val σ hσ v hv
  rw [ha] at hn ⊢
  exact pwScalarClean_const b _ (fun h => hn (congrArg Term.const h))

theorem pwScalarPub_value : ∀ b (σ : Subst) v, σ.valuation thy.sig → v.sort = .pub → pwScalarClean b (σ v) := by
  intro b σ v hσ hv
  obtain ⟨a,ha⟩ := pwPub_val σ hσ v hv
  rw [ha]
  exact pwScalarClean_const b _ (by intro h; cases h)

theorem pwScalarNetwork_adversary_receiver : ∀ b full s m, s ≠ "adv" → pwScalarRoute b full s (exP "adv") m (exP "adv") → pwScalarClean b (exP "adv") := by
  intro b full s m hs _
  exact pwScalarClean_const b _ (by intro h; cases h)

def pwRegSide (r : Rule) (σ : Subst) (s b : String) : Prop :=
  ∀ d : String, (d = "1" ∨ d = "2" ∨ d = "3") → σ ⟨"koprf" ++ d,.fresh⟩ = exN b → σ ⟨"sid" ++ d,.pub⟩ = exP s

def pwScalarServerTag (full : List (List Fact)) (f : Fact) : Prop :=
  f.symbol.name = "Server_1" → ∀ u, (∃ xs, List.Forall₂ svrEq f.args (u :: xs)) → pwScalarServer full u

def pwScalarCID (full : List (List Fact)) (f : Fact) : Prop :=
  f.symbol.name = "Client_0" → ∀ u, (∃ xs, List.Forall₂ svrEq f.args (u :: xs)) → ¬ svrEq u (exP "adv")

theorem pwScalarServerExclusion : ∀ S full ms, Run thy.equations thy.sig thy.protocol S full ms → thy.Admissible (Trace.ofLists full) → ∀ (σ : Subst) (u v : Var) i, σ.valuation thy.sig → u.sort = .pub → v.sort = .pub → pwOccurs full i (exA "Communication" false [σ u,σ v]) → pwScalarServer full (σ v) → ¬ pwScalarServer full (σ u) := by
  intro S full ms hr had σ u v i hσ hu hv hcomm ⟨k,hk⟩ ⟨j,hj⟩
  obtain ⟨a,ha⟩ := pwPub_val σ hσ u hu
  obtain ⟨b,hb⟩ := pwPub_val σ hσ v hv
  rw [ha,hb] at hcomm
  rw [ha] at hj
  rw [hb] at hk
  exact pwCommunication_not_both_servers full had a b i j k hcomm hj hk

theorem pwScalarRegShape_clean_share : ∀ b c d e k, pwScalarRegShape b (exBin "pair" c (exBin "pair" d (exBin "pair" e k))) → pwScalarClean b e := by
  intro b c d e k ⟨c',d',e',k',he,_,hee,_⟩
  let a := exBin "pair" c (exBin "pair" d (exBin "pair" e k))
  let a' := exBin "pair" c' (exBin "pair" d' (exBin "pair" e' k'))
  have eqv : ∀ C, (pwScalarTrackEval C e).2 = (pwScalarTrackEval C e').2 := by
    intro C
    have he' : pwScalarTrackEval C a = pwScalarTrackEval C a' := Model.eval_sound (pwScalarTrack_sat C) _ he
    funext i
    have hh := congrArg (fun x : ExCarrier × ExCarrier => x.2 (8*i+3)) he'
    change exPair _ (exPair _ (exPair (pwScalarTrackEval C e).2 _)) (8*i+3) = exPair _ (exPair _ (exPair (pwScalarTrackEval C e').2 _)) (8*i+3) at hh
    have h1 : (8*i+3)%2 = 1 := by omega
    have h2 : (8*i+3)/2 = 4*i+1 := by omega
    have h3 : (4*i+1)%2 = 1 := by omega
    have h4 : (4*i+1)/2 = 2*i := by omega
    simp [exPair,h1,h2,h3,h4] at hh
    exact hh
  exact (eqv (pwMaskVal b false)).trans (hee.trans (eqv (pwMaskVal b true)).symm)

theorem pwScalarPrem_facts : ∀ S tr ri U b full s (r : Rule) (σ : Subst), LStep thy.equations thy.sig thy.protocol S ri U → ri.EqE thy.equations thy.sig (r.subst σ) → pwScalarState b full s S tr → ∀ p ∈ r.prems, pwScalarShape b full s p.symbol (p.args.map (Term.subst σ)) := by
  intro S tr ri U b full s r σ hs he hstate p hp
  obtain ⟨f,hf,hpf⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
  exact pwScalarFact_transport b full s _ _ hpf (hstate.1 f (hs.mem_prem hf)) _ (Fact.EqE.refl _ _ (p.subst σ)).2

theorem pwScalarFact_intro : ∀ b full s sym args, pwScalarShape b full s sym args → pwScalarFact b full s ⟨sym,args⟩ := by
  intro b full s sym args hp xs h
  rcases sym with ⟨nm,p,k⟩
  change pwScalarShape b full s ⟨nm,p,k⟩ xs
  by_cases h0 : nm = "Out" ∨ nm = "In" ∨ nm = "K"
  · rcases h0 with rfl|rfl|rfl <;> cases h <;> try trivial
    all_goals rename_i h; cases h <;> first | exact (pwScalarClean_eq b _ _ ‹_›).1 hp | trivial
  by_cases h1 : nm = "SCIn" ∨ nm = "SCOut"
  · rcases h1 with rfl|rfl <;> cases h <;> try trivial
    all_goals
      rename_i h
      cases h <;> try trivial
      rename_i h
      cases h <;> try trivial
      rename_i h
      cases h <;> first | (apply (pwScalarRoute_eq b full s _ _ _ _ _ _ ‹_› ‹_› ‹_›).1 hp) | trivial
  by_cases h2 : nm = "SCKnows"
  · subst nm
    cases h <;> try trivial
    rename_i h
    cases h <;> try trivial
    rename_i h
    cases h <;> try trivial
    exact hp.imp (fun h => (pwScalarClean_eq b _ _ ‹_›).1 h) (fun h => (pwScalarNoComp_eq full _ _ ‹_›).1 h)
  by_cases h3 : nm = "Server_1" ∨ nm = "Server_2" ∨ nm = "Client_0"
  · rcases h3 with rfl|rfl|rfl <;> cases h <;> try trivial
    all_goals
      repeat first | (assumption) | (exact (pwScalarClean_eq b _ _ ‹_›).1 hp) | (trivial) | (rename_i hh; cases hh)
  · have ho := not_or.mp h0
    have hs := not_or.mp h1
    have ht := not_or.mp h3
    simp [pwScalarShape,ho.1,(not_or.mp ho.2).1,(not_or.mp ho.2).2,hs.1,hs.2,h2,ht.1,(not_or.mp ht.2).1,(not_or.mp ht.2).2]

def pwScope (full : List (List Fact)) (s : String) : Prop :=
  pwScalarServer full (exP s) ∧ s ≠ "adv" ∧ pwScalarNoComp full (exP s)

def pwScalarCoreState (b : String) (full : List (List Fact)) (s : String) (S : List Fact) (tr : List (List Fact)) : Prop :=
  pwScalarState b full s S tr ∧ ∀ f ∈ S, pwScalarServerTag full f ∧ pwScalarCID full f

theorem pwScalarTags_intro : ∀ full sym a ars, (sym.name = "Server_1" → pwScalarServer full a) → (sym.name = "Client_0" → ¬ svrEq a (exP "adv")) → pwScalarServerTag full ⟨sym,a::ars⟩ ∧ pwScalarCID full ⟨sym,a::ars⟩ := by
  intro full sym a ars hs hc
  constructor
  · rintro h u ⟨xs,hu⟩
    exact (pwScalarServer_eq full _ _ ((Forall2.cons_iff _).1 hu).1).1 (hs h)
  · rintro h u ⟨xs,hu⟩ he
    exact hc h (((Forall2.cons_iff _).1 hu).1.trans he)

theorem pwScalarTags_trivial : ∀ full f, f.symbol.name ≠ "Server_1" → f.symbol.name ≠ "Client_0" → pwScalarServerTag full f ∧ pwScalarCID full f := by
  intro full f hs hc
  exact ⟨fun h => (hs h).elim,fun h => (hc h).elim⟩

theorem pwScalarTags_transport : ∀ full f g, Fact.EqE thy.equations thy.sig f g → (pwScalarServerTag full g ∧ pwScalarCID full g) → pwScalarServerTag full f ∧ pwScalarCID full f := by
  intro full f g he hg
  have mf : ∀ u xs, List.Forall₂ svrEq f.args (u::xs) → List.Forall₂ svrEq g.args (u::xs) := by
    intro u xs h
    exact (he.symm.trans (show Fact.EqE thy.equations thy.sig f ⟨f.symbol,u::xs⟩ from ⟨rfl,h⟩)).2
  have nm : f.symbol.name = g.symbol.name := congrArg FactSymbol.name he.1
  refine ⟨?_,?_⟩
  · rintro h u ⟨xs,hxs⟩
    exact hg.1 (nm.symm.trans h) u ⟨xs,mf u xs hxs⟩
  · rintro h u ⟨xs,hxs⟩
    exact hg.2 (nm.symm.trans h) u ⟨xs,mf u xs hxs⟩

theorem pwScalarNEQ_cid : ∀ full i (σ : Subst), thy.Admissible (Trace.ofLists full) → σ.valuation thy.sig → pwOccurs full i (exA "NEQ" false [σ ⟨"cid",.pub⟩,exP "adv"]) → ¬ svrEq (σ ⟨"cid",.pub⟩) (exP "adv") := by
  intro full i σ had hσ hi
  obtain ⟨c,hc⟩ := pwPub_val σ hσ ⟨"cid",.pub⟩ rfl
  rw [hc] at hi ⊢
  let d (c : String) : Dom thy.sig .msg := ⟨exP c,⟨rfl,rfl⟩,by simp [exP]⟩
  exact pwAdmissible_neq full had (d c) (d "adv") i hi

theorem pwScalarForward_shape : ∀ T full ms, Run thy.equations thy.sig thy.protocol T full ms → thy.Admissible (Trace.ofLists full) → ∀ b s (σ : Subst) i, pwScope full s → σ.valuation thy.sig → pwOccurs full i (exA "Communication" false [σ ⟨"sender",.pub⟩,σ ⟨"receiver",.pub⟩]) → pwScalarRoute b full s (σ ⟨"sender",.pub⟩) (σ ⟨"receiver",.pub⟩) (σ ⟨"msg",.msg⟩) → ∀ g ∈ rule_forward.concs, pwScalarShape b full s g.symbol (g.args.map (Term.subst σ)) := by
  intro T full ms hr had b s σ i hsc hσ hcom hm g hg
  have hn : pwScalarClean b (σ ⟨"msg",.msg⟩) ∨ (pwScalarNoComp full (σ ⟨"sender",.pub⟩) ∧ pwScalarNoComp full (σ ⟨"receiver",.pub⟩)) := by
    rcases hm with h|⟨hv,_,_⟩|⟨hu,hv,_⟩
    · exact .inl h
    · have hServ := (pwScalarServer_eq full _ _ hv).2 hsc.1
      have hNot := pwScalarServerExclusion T full ms hr had σ ⟨"sender",.pub⟩ ⟨"receiver",.pub⟩ i hσ rfl rfl hcom hServ
      exact .inr ⟨pwScalarComp_server T full ms hr _ hNot,(pwScalarNoComp_eq full _ _ hv).2 hsc.2.2⟩
    · exact .inr ⟨(pwScalarNoComp_eq full _ _ hu).2 hsc.2.2,pwScalarComp_server T full ms hr _ hv⟩
  simp [rule_forward] at hg
  rcases hg with rfl|rfl|rfl
  · exact hm
  · exact hn.imp id And.left
  · exact hn.imp id And.right

theorem pwScalarServer_phase2_shape : ∀ full s b (σ : Subst), (∀ p ∈ rule_server_reconstruct_phase2.prems, pwScalarShape b full s p.symbol (p.args.map (Term.subst σ))) → ∀ g ∈ rule_server_reconstruct_phase2.concs, pwScalarShape b full s g.symbol (g.args.map (Term.subst σ)) := by
  intro full s b σ hp g hg
  let old := exA "Server_2" false [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩,.var ⟨"bhpw",.msg⟩]
  have hshare : pwScalarClean b (σ ⟨"s_enc_share",.msg⟩) := hp old (by decide)
  simp [rule_server_reconstruct_phase2] at hg
  subst g
  exact Or.inl hshare

theorem pwScalarServer_register_shape : ∀ full s b (σ : Subst), pwScalarServer full (σ ⟨"sid",.pub⟩) → (∀ p ∈ rule_server_register.prems, pwScalarShape b full s p.symbol (p.args.map (Term.subst σ))) → ∀ g ∈ rule_server_register.concs, pwScalarShape b full s g.symbol (g.args.map (Term.subst σ)) ∧ pwScalarServerTag full (g.subst σ) ∧ pwScalarCID full (g.subst σ) := by
  intro full s b σ hs hp g hg
  let m := exBin "pair" (σ ⟨"cid",.pub⟩) (exBin "pair" (σ ⟨"koprf_share",.msg⟩) (exBin "pair" (σ ⟨"s_enc_share",.msg⟩) (σ ⟨"kvfy",.msg⟩)))
  let prem := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"cid",.pub⟩) (exBin "pair" (.var ⟨"koprf_share",.msg⟩) (exBin "pair" (.var ⟨"s_enc_share",.msg⟩) (.var ⟨"kvfy",.msg⟩)))]
  have hroute : pwScalarRoute b full s (σ ⟨"client",.pub⟩) (σ ⟨"sid",.pub⟩) m := hp prem (by decide)
  have hshare : pwScalarClean b (σ ⟨"s_enc_share",.msg⟩) := by
    rcases hroute with hm | ⟨_,_,hm⟩ | ⟨_,hn,_⟩
    · exact ((pwScalarClean_pair b _ _).1 ((pwScalarClean_pair b _ _).1 ((pwScalarClean_pair b _ _).1 hm).2).2).1
    · exact pwScalarRegShape_clean_share b _ _ _ _ hm
    · exact (hn hs).elim
  simp [rule_server_register] at hg
  subst g
  exact ⟨hshare,pwScalarTags_intro full _ (σ ⟨"sid",.pub⟩) _ (fun _ => hs) (by intro hh; contradiction)⟩

theorem pwScalarServer_phase1_shape : ∀ full s b (σ : Subst), pwScalarServer full (σ ⟨"sid",.pub⟩) → (¬ pwScalarServer full (σ ⟨"client",.pub⟩) ∨ ¬ svrEq (σ ⟨"sid",.pub⟩) (exP s)) → (∀ p ∈ rule_server_reconstruct_phase1.prems, pwScalarShape b full s p.symbol (p.args.map (Term.subst σ))) → ∀ g ∈ rule_server_reconstruct_phase1.concs, pwScalarShape b full s g.symbol (g.args.map (Term.subst σ)) := by
  intro full s b σ hs hc hp g hg
  let prem := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"cid",.pub⟩) (.var ⟨"bhpw",.msg⟩)]
  let old := exA "Server_1" true [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"koprf_share",.msg⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩]
  have hroute : pwScalarRoute b full s (σ ⟨"client",.pub⟩) (σ ⟨"sid",.pub⟩) (exBin "pair" (σ ⟨"cid",.pub⟩) (σ ⟨"bhpw",.msg⟩)) := hp prem (by decide)
  have hshare : pwScalarClean b (σ ⟨"s_enc_share",.msg⟩) := hp old (by decide)
  simp [rule_server_reconstruct_phase1] at hg
  rcases hg with rfl|rfl
  · change pwScalarRoute b full s (σ ⟨"sid",.pub⟩) (σ ⟨"client",.pub⟩) (exBin "exp" (σ ⟨"bhpw",.msg⟩) (σ ⟨"koprf_share",.msg⟩))
    rcases hroute with hm | ⟨hv,hn,_⟩ | ⟨_,hn,_⟩
    · exact .inl (pwScalarMask_exp _ _ _ _ ((pwScalarClean_pair b _ _).1 hm).2)
    · exact .inr (.inr ⟨hv,hc.resolve_right (by simp [hv]),hn⟩)
    · exact (hn hs).elim
  · exact hshare

theorem pwScalarComm_eq : ∀ full i u v u' v', svrEq u u' → svrEq v v' → (pwOccurs full i (exA "Communication" false [u,v]) ↔ pwOccurs full i (exA "Communication" false [u',v'])) := by
  intro full i u v u' v' hu hv
  have h : Fact.EqE thy.equations thy.sig (exA "Communication" false [u,v]) (exA "Communication" false [u',v']) := ⟨rfl,.cons hu (.cons hv .nil)⟩
  exact ⟨pwOccurs_transport _ _ _ _ h.symm,pwOccurs_transport _ _ _ _ h⟩

theorem pwScalarClean_h_pk_kdf : ∀ b, (∀ x, pwScalarClean b (exUn "h" x)) ∧ (∀ x, pwScalarClean b (exUn "pk" x)) ∧ (∀ x y, pwScalarClean b (exBin "KDF" x y)) := by
  intro b
  exact ⟨fun x => pwScalarMask_unconstrained _ _ ⟨"h",1⟩ [x] (by simp [pwUnconstrained]),fun x => pwScalarMask_unconstrained _ _ ⟨"pk",1⟩ [x] (by simp [pwUnconstrained]),fun x y => pwScalarMask_unconstrained _ _ ⟨"KDF",2⟩ [x,y] (by simp [pwUnconstrained])⟩

theorem pwScalarSCIn_source : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol = ⟨"SCIn",false,3⟩ → r = rule_forward := by
  intro r hr g hg h
  rcases hr with hr|hr
  · rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨fn,hfn,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | rfl | (exfalso; exact (show ∀ f ∈ _, f.symbol ≠ ⟨"SCIn",false,3⟩ by decide) g hg h)
    · simp [MD.out] at hg; subst g; contradiction
    · simp [MD.inn] at hg; subst g; contradiction
    · simp [MD.fresh] at hg; subst g; contradiction
    · simp [MD.pub] at hg; subst g; contradiction
    · simp [MD.fn] at hg; subst g
      have hh : "K" = "SCIn" := congrArg FactSymbol.name h
      contradiction
  · have h' : r = freshRule := hr
    subst r
    simp [freshRule] at hg
    subst g
    contradiction

theorem pwScalarSCIn_origin : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, ∀ u v m, Fact.EqE thy.equations thy.sig (exA "SCIn" false [u,v,m]) f → ∃ j, pwOccurs tr j (exA "Communication" false [u,v]) := by
  let P := fun (S : List Fact) (tr : List (List Fact)) => ∀ f ∈ S, ∀ u v m, Fact.EqE thy.equations thy.sig (exA "SCIn" false [u,v,m]) f → ∃ j, pwOccurs tr j (exA "Communication" false [u,v])
  have step : ∀ S tr ri U (acts : List Fact), LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → P S tr → P U (tr ++ [acts]) := by
    intro S tr ri U acts hs ha ih f hf u v m hfe
    obtain ⟨r,hr,σ,hσ,he,hp,hn⟩ := pwStep_ground_spec S ri U hs
    rcases hn f hf with h|⟨g,hg,h⟩
    · obtain ⟨j,hj⟩ := ih f h u v m hfe
      exact ⟨j,pwOccurs_append_intro _ _ _ _ hj⟩
    have hfg := hfe.trans h
    have hsrc := pwScalarSCIn_source r hr g hg hfg.1.symm
    subst r
    let s := Term.var ⟨"sender",.pub⟩
    let t := Term.var ⟨"receiver",.pub⟩
    let x := Term.var ⟨"msg",.msg⟩
    have hh : g = exA "SCIn" false [s,t,x] := by
      simp [rule_forward] at hg
      rcases hg with rfl|rfl|rfl
      · rfl
      all_goals have h : "SCIn" = "SCKnows" := congrArg FactSymbol.name hfg.1; contradiction
    subst g
    have har : List.Forall₂ svrEq [u,v,m] [s.subst σ,t.subst σ,x.subst σ] := hfg.2
    simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at har
    let act := exA "Communication" false [s,t]
    have ho := pwStep_ground_actions S ri U tr acts rule_forward σ he ha hs act (by decide)
    exact ⟨tr.length,(pwScalarComm_eq _ _ _ _ _ _ har.1 har.2.1).2 ho⟩
  intro S tr ns hr
  change P S tr
  induction hr with
  | nil => simp [P]
  | step a _ hs ha _ ih => exact step _ _ _ _ a hs ha ih
  | fresh a _ _ hs ha _ _ ih => exact step _ _ _ _ a hs ha ih

def pwScalarRuleShape (b : String) (full : List (List Fact)) (s : String) (r : Rule) (σ : Subst) : Prop :=
  ∀ g ∈ r.concs, pwScalarShape b full s g.symbol (g.args.map (Term.subst σ)) ∧
    pwScalarServerTag full (g.subst σ) ∧ pwScalarCID full (g.subst σ)

theorem pwScalarShape_trivial : ∀ b full s (f : Fact), f.symbol.name ∉ (["Out","In","K","SCOut","SCIn","SCKnows","Server_1","Server_2","Client_0"] : List String) → pwScalarShape b full s f.symbol f.args := by
  intro b full s f h
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  simp [pwScalarShape,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2]

theorem pwScalarRuleNetwork : ∀ b full s (r : Rule) (σ : Subst), (r = rule_eavesdrop_server ∨ r = rule_impersonate_server ∨ r = rule_adversary_send ∨ r = rule_adversary_recv) → pwScope full s → (∀ p ∈ r.prems, pwScalarShape b full s p.symbol (p.args.map (Term.subst σ))) → (r = rule_eavesdrop_server → ∃ i, pwOccurs full i (pwComp (σ ⟨"server",.pub⟩))) → pwScalarRuleShape b full s r σ := by
  intro b full s r σ hr hscope hp hcomp g hg
  rcases hr with rfl|rfl|rfl|rfl
  · simp [rule_eavesdrop_server] at hg; subst g
    refine ⟨?_,pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
    have hm : pwScalarClean b (σ ⟨"msg",.msg⟩) ∨ pwScalarNoComp full (σ ⟨"server",.pub⟩) := hp (exA "SCKnows" true [.var ⟨"server",.pub⟩,.var ⟨"msg",.msg⟩]) (by decide)
    obtain ⟨i,hi⟩ := hcomp rfl
    exact hm.resolve_right (fun nh => nh i hi)
  · simp [rule_impersonate_server] at hg; subst g
    exact ⟨.inl (hp (exA "In" false [.var ⟨"msg",.msg⟩]) (by decide)),pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
  · simp [rule_adversary_send] at hg; subst g
    exact ⟨.inl (hp (exA "In" false [.var ⟨"msg",.msg⟩]) (by decide)),pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
  · simp [rule_adversary_recv] at hg; subst g
    refine ⟨?_,pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
    have hm : pwScalarRoute b full s (σ ⟨"sender",.pub⟩) (exP "adv") (σ ⟨"msg",.msg⟩) := hp (exA "SCIn" false [.var ⟨"sender",.pub⟩,exP "adv",.var ⟨"msg",.msg⟩]) (by decide)
    rcases hm with h|⟨he,_,_⟩|⟨_,_,he⟩
    · exact h
    · exact (hscope.2.1 (by injection (pwConst_inj _ _ he).symm)).elim
    · exact (he (.refl _)).elim

theorem pwScalarClient_reconstruct_shape : ∀ b full s (r : Rule) (σ : Subst), σ.valuation thy.sig → r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2 → pwScalarRuleShape b full s r σ := by
  intro b full s r σ hσ hr
  obtain ⟨hh,hpk,hkdf⟩ := pwScalarClean_h_pk_kdf b
  have hblind := fun p x => pwScalarMask_blind_point (pwMaskVal b false) (pwMaskVal b true) p x
  have hm : ∀ c p x, pwScalarClean b c → pwScalarClean b (exBin "pair" c (exBin "exp" (exUn "h" p) x)) := fun c p x hc => (pwScalarClean_pair b _ _).2 ⟨hc,hblind p x⟩
  rcases hr with rfl|rfl
  · intro g hg
    simp [rule_client_reconstruct_phase1] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨?_,pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
    all_goals first | trivial | (apply Or.inl; apply hm; exact pwScalarPub_value b σ _ hσ rfl)
  · intro g hg
    simp [rule_client_reconstruct_phase2] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨?_,pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
    all_goals first | trivial | (apply Or.inl; apply (pwScalarClean_pair b _ _).2; exact ⟨pwScalarMask_reveal_message _ _ _ _ _ (hh _),hpk _⟩)

theorem pwScalarRegister_fresh_slots : ∀ U pre vs ri V (σ : Subst) b (i j : String), Run thy.equations thy.sig thy.protocol U pre vs → LStep thy.equations thy.sig thy.protocol U ri V → ri.EqE thy.equations thy.sig (rule_client_register.subst σ) → i ∈ (["koprf1","koprf2","koprf3","s_enc1","s_enc2","s_enc3"] : List String) → j ∈ (["koprf1","koprf2","koprf3","s_enc1","s_enc2","s_enc3"] : List String) → σ ⟨i,.fresh⟩ = exN b → σ ⟨j,.fresh⟩ = exN b → i = j := by
  intro U pre vs ri V σ b i j hr hs he hi hj h1 h2
  have hcnt := pwFreshPrem_count_at_most_one U pre vs ri V rule_client_register σ b hr hs he
  let L := ["koprf1","koprf2","koprf3","s_enc1","s_enc2","s_enc3"]
  let fs := L.map (fun i => frFact (σ ⟨i,.fresh⟩))
  have hf : fs.Sublist ([pwClient0 (σ ⟨"cid",.pub⟩) (σ ⟨"pw",.fresh⟩) (σ ⟨"secret",.fresh⟩)] ++ fs ++ [exA "Server" true [σ ⟨"sid1",.pub⟩],exA "Server" true [σ ⟨"sid2",.pub⟩],exA "Server" true [σ ⟨"sid3",.pub⟩]]) := by
    exact (List.sublist_append_left _ _).cons _
  have hm : (fs : Multiset Fact) ≤ (rule_client_register.subst σ).prems := Multiset.coe_le.2 hf.subperm
  have hcs := (Multiset.count_le_of_le (frFact (exN b)) hm).trans hcnt
  by_contra hn
  have hp : [i,j].Subperm L := by
    have nd : [i,j].Nodup := by simp [hn]
    apply nd.subperm
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> assumption
  have H : (([frFact (σ ⟨i,.fresh⟩),frFact (σ ⟨j,.fresh⟩)] : List Fact) : Multiset Fact) ≤ (fs : Multiset Fact) := Multiset.map_le_map (f := fun i => frFact (σ ⟨i,.fresh⟩)) (Multiset.coe_le.2 hp)
  have hbad := (Multiset.count_le_of_le (frFact (exN b)) H).trans hcs
  simp [h1,h2] at hbad

theorem pwScalarRegister_shape : ∀ b full s (σ : Subst), σ.valuation thy.sig → pwRegSide rule_client_register σ s b → (∀ d : String, (d = "1" ∨ d = "2" ∨ d = "3") → σ ⟨"s_enc" ++ d,.fresh⟩ ≠ exN b) → ¬ svrEq (σ ⟨"cid",.pub⟩) (exP "adv") → pwScalarClean b (σ ⟨"secret",.fresh⟩) → pwScalarRuleShape b full s rule_client_register σ := by
  set_option maxHeartbeats 3000000 in
    intro b full s σ hσ hside hsenc hcid hsecret g hg
    obtain ⟨hh,hpk,hkdf⟩ := pwScalarClean_h_pk_kdf b
    let key (d : String) := exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP d))
    let payload (d : String) := exBin "pair" (σ ⟨"cid",.pub⟩) (exBin "pair" (σ ⟨"koprf" ++ d,.fresh⟩) (exBin "pair" (σ ⟨"s_enc" ++ d,.fresh⟩) (key d)))
    have hp : ∀ d : String, (d = "1" ∨ d = "2" ∨ d = "3") → pwScalarRoute b full s (σ ⟨"cid",.pub⟩) (σ ⟨"sid" ++ d,.pub⟩) (payload d) := by
      intro d hd
      have hc := pwScalarPub_value b σ ⟨"cid",.pub⟩ hσ rfl
      have he := pwScalarFresh_value b σ ⟨"s_enc" ++ d,.fresh⟩ hσ rfl (hsenc d hd)
      have hk := hpk (exBin "KDF" (pwRegAuth σ) (exP d))
      by_cases ho : σ ⟨"koprf" ++ d,.fresh⟩ = exN b
      · exact .inr (.inl ⟨EqE.of_eq (hside d hd ho),hcid,_,_,_,_,.refl _,hc,he,hk⟩)
      · have hd' := pwScalarFresh_value b σ ⟨"koprf" ++ d,.fresh⟩ hσ rfl ho
        exact .inl ((pwScalarClean_pair b _ _).2 ⟨hc,(pwScalarClean_pair b _ _).2 ⟨hd',(pwScalarClean_pair b _ _).2 ⟨he,hk⟩⟩⟩)
    simp only [rule_client_register,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals refine ⟨?_,pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
    · change pwScalarClean b (exBin "senc" (σ ⟨"secret",.fresh⟩) (pwRegKenc σ))
      apply pwScalarClean_app
      change ∀ x ∈ [σ ⟨"secret",.fresh⟩,pwRegKenc σ], pwScalarClean b x
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro x (rfl|rfl)
      · exact hsecret
      · exact hkdf _ _
    · trivial
    · trivial
    · trivial
    · exact hp "1" (.inl rfl)
    · exact hp "2" (.inr (.inl rfl))
    · exact hp "3" (.inr (.inr rfl))
    all_goals trivial

theorem pwScalarRuleMD : ∀ b full s (r : Rule) (σ : Subst), (r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f, r = MD.fn f) → σ.valuation thy.sig → (r = MD.fresh → σ ⟨"x.0",.fresh⟩ ≠ exN b) → (∀ p ∈ r.prems, pwScalarShape b full s p.symbol (p.args.map (Term.subst σ))) → pwScalarRuleShape b full s r σ := by
  intro b full s r σ hr hσ hfr hp g hg
  rcases hr with rfl|rfl|rfl|rfl|⟨f,rfl⟩
  · simp [MD.out] at hg; subst g
    exact ⟨hp (exA "Out" false [MD.x 0]) (by decide),pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
  · simp [MD.inn] at hg; subst g
    exact ⟨hp (kFact (MD.x 0)) (by decide),pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
  · simp [MD.fresh] at hg; subst g
    exact ⟨pwScalarFresh_value b σ _ hσ rfl (hfr rfl),pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
  · simp [MD.pub] at hg; subst g
    exact ⟨pwScalarPub_value b σ _ hσ rfl,pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
  · simp [MD.fn] at hg; subst g
    have hn : (kFact (.app f (MD.args f.arity))).symbol.name = "K" := rfl
    refine ⟨?_,pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol,hn]; decide) (by rw [Fact.subst_symbol,hn]; decide)⟩
    change pwScalarClean b ((Term.app f (MD.args f.arity)).subst σ)
    rw [Term.subst_app']
    apply pwScalarClean_app
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 ht
    apply hp (kFact a)
    change kFact a ∈ ((MD.args f.arity).map kFact : Multiset Fact)
    exact Multiset.mem_coe.2 (List.mem_map_of_mem ha)

theorem pwScalarProtocolRuleShape : ∀ b full s (r : Rule) (σ : Subst), r ∈ thy.rules → σ.valuation thy.sig → (r = rule_forward → pwScalarRuleShape b full s r σ) → ((r = rule_eavesdrop_server ∨ r = rule_impersonate_server ∨ r = rule_adversary_send ∨ r = rule_adversary_recv) → pwScalarRuleShape b full s r σ) → (r = rule_server_register → pwScalarRuleShape b full s r σ) → (r = rule_server_reconstruct_phase1 → pwScalarRuleShape b full s r σ) → (r = rule_server_reconstruct_phase2 → pwScalarRuleShape b full s r σ) → (r = rule_client_initialise → pwScalarRuleShape b full s r σ) → (r = rule_client_register → pwScalarRuleShape b full s r σ) → (r = rule_bruteforce → pwScalarRuleShape b full s r σ) → pwPQ ∉ r.acts → pwScalarRuleShape b full s r σ := by
  intro b full s r σ hr hσ hf hnet hsr hs1 hs2 hci hcr hb hno
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact hf rfl | exact hnet (.inl rfl) | exact hnet (.inr (.inl rfl)) | exact hnet (.inr (.inr (.inl rfl))) | exact hnet (.inr (.inr (.inr rfl))) | exact hsr rfl | exact hs1 rfl | exact hs2 rfl | exact hci rfl | exact hcr rfl | exact hb rfl | exact pwScalarClient_reconstruct_shape b full s _ σ hσ (.inl rfl) | exact pwScalarClient_reconstruct_shape b full s _ σ hσ (.inr rfl) | exact (hno (by decide)).elim | skip
  all_goals
    intro g hg
    refine ⟨pwScalarShape_trivial b full s (g.subst σ) ?_,pwScalarTags_trivial _ _ ?_ ?_⟩ <;> rw [Fact.subst_symbol] <;> revert g <;> decide

def pwScalarFrame (ri : Rule) (s b : String) : Prop :=
  ∀ (r : Rule) (σ : Subst), ri.EqE thy.equations thy.sig (r.subst σ) →
    (r ≠ rule_client_register → frFact (exN b) ∉ (r.subst σ).prems) ∧
    (r = rule_client_register → pwRegSide r σ s b ∧ ∀ d : String, (d = "1" ∨ d = "2" ∨ d = "3") → σ ⟨"s_enc" ++ d,.fresh⟩ ≠ exN b)

theorem pwScalarRuleShape_general : ∀ S pre vs ri U (acts : List Fact) T full ms s b (r : Rule) (σ : Subst), Run thy.equations thy.sig thy.protocol S pre vs → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∃ suff, full = (pre ++ [acts]) ++ suff) → pwExtends S pre vs T full ms → thy.Admissible (Trace.ofLists full) → pwScope full s → pwScalarFrame ri s b → pwScalarCoreState b full s S pre → (∀ i, ¬ pwOccurs (pre ++ [acts]) i pwPQ) → r ∈ thy.protocol ∪ {freshRule} → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → pwScalarRuleShape b full s r σ := by
  intro S pre vs ri U acts T full ms s b r σ hr hs ha htrace hx had hscope hframe hi hno hrr hσ he
  have hfull := pwExtends_replay _ _ _ _ _ _ hx hr
  have hp := pwScalarPrem_facts S pre ri U b full s r σ hs he hi.1
  have hprem : ∀ p ∈ r.prems, ∃ f ∈ S, Fact.EqE thy.equations thy.sig (p.subst σ) f := by
    intro p hp
    obtain ⟨f,hf,he⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
    exact ⟨f,hs.mem_prem hf,he⟩
  have htag : ∀ p ∈ r.prems, pwScalarServerTag full (p.subst σ) ∧ pwScalarCID full (p.subst σ) := by
    intro p hm
    obtain ⟨f,hf,hfe⟩ := hprem p hm
    exact pwScalarTags_transport full _ _ hfe (hi.2 f hf)
  have next : ∀ p ∈ r.acts, pwOccurs full pre.length (p.subst σ) := by
    intro p hm
    obtain ⟨s,rs⟩ := htrace
    rw [rs]
    exact pwOccurs_append_intro _ _ _ _ (pwStep_ground_actions S ri U pre acts r σ he ha hs p hm)
  have fr : ∀ v, r ≠ rule_client_register → frFact (.var v) ∈ r.prems → σ v ≠ exN b := by
    intro v hn hv hb
    have hm := Multiset.mem_map_of_mem (Fact.subst σ) hv
    change frFact (σ v) ∈ (r.subst σ).prems at hm
    rw [hb] at hm
    exact (hframe r σ he).1 hn hm
  rcases hrr with hrr|hrr
  · rcases Theory.mem_allRules.1 hrr with hrr|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
    · refine pwScalarProtocolRuleShape b full s r σ hrr hσ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro h; subst r
        intro g hg
        refine ⟨pwScalarForward_shape T full ms hfull had b s σ pre.length hscope hσ (next (exA "Communication" false [.var ⟨"sender",.pub⟩,.var ⟨"receiver",.pub⟩]) (by decide)) (hp (exA "SCOut" false [.var ⟨"sender",.pub⟩,.var ⟨"receiver",.pub⟩,.var ⟨"msg",.msg⟩]) (by decide)) g hg,?_⟩
        apply pwScalarTags_trivial <;> rw [Fact.subst_symbol] <;> revert g <;> decide
      · intro h
        refine pwScalarRuleNetwork b full s r σ h hscope hp ?_
        intro h; subst r
        obtain ⟨f,hf,hf'⟩ := hprem (pwComp (.var ⟨"server",.pub⟩)) (by decide)
        exact pwScalarCompState S pre vs hr T full ms hx f hf _ hf'
      · intro h; subst r
        obtain ⟨f,hf,hf'⟩ := hprem (exA "Server" true [.var ⟨"sid",.pub⟩]) (by decide)
        exact pwScalarServer_register_shape full s b σ (pwScalarServerState S pre vs hr T full ms hx f hf _ hf') hp
      · intro h; subst r
        let q := exA "Server_1" true [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"koprf_share",.msg⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩]
        have hq : q ∈ rule_server_reconstruct_phase1.prems := by decide
        have hS := (htag q hq).1 rfl (σ ⟨"sid",.pub⟩) ⟨_,(Fact.EqE.refl _ _ (q.subst σ)).2⟩
        let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"cid",.pub⟩) (.var ⟨"bhpw",.msg⟩)]
        obtain ⟨f,hf,hfe⟩ := hprem p (by decide)
        obtain ⟨j,hj⟩ := pwScalarSCIn_origin S pre vs hr f hf (σ ⟨"client",.pub⟩) (σ ⟨"sid",.pub⟩) (exBin "pair" (σ ⟨"cid",.pub⟩) (σ ⟨"bhpw",.msg⟩)) hfe
        have hnot := pwScalarServerExclusion T full ms hfull had σ ⟨"client",.pub⟩ ⟨"sid",.pub⟩ j hσ rfl rfl (pwLift_occurs_extends _ _ _ _ _ _ hx j _ hj) hS
        intro g hg
        refine ⟨pwScalarServer_phase1_shape full s b σ hS (.inl hnot) hp g hg,?_⟩
        apply pwScalarTags_trivial <;> rw [Fact.subst_symbol] <;> revert g <;> decide
      · intro h; subst r
        intro g hg
        refine ⟨pwScalarServer_phase2_shape full s b σ hp g hg,?_⟩
        apply pwScalarTags_trivial <;> rw [Fact.subst_symbol] <;> revert g <;> decide
      · intro h; subst r
        have hneq := pwScalarNEQ_cid full pre.length σ had hσ (next (exA "NEQ" false [.var ⟨"cid",.pub⟩,exP "adv"]) (by decide))
        have hc := pwScalarFresh_value b σ ⟨"secret",.fresh⟩ hσ rfl (fr _ (fun h => (by decide : rule_client_initialise.name ≠ rule_client_register.name) (congrArg Rule.name h)) (by decide))
        intro g hg
        simp [rule_client_initialise] at hg
        rcases hg with rfl|rfl
        · exact ⟨hc,pwScalarTags_intro full _ (σ ⟨"cid",.pub⟩) _ (by intro h; contradiction) (fun _ => hneq)⟩
        · exact ⟨trivial,pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
      · intro h; subst r
        obtain ⟨hside,hsenc⟩ := (hframe _ σ he).2 rfl
        let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
        have hm : p ∈ rule_client_register.prems := by decide
        exact pwScalarRegister_shape b full s σ hσ hside hsenc ((htag p hm).2 rfl (σ ⟨"cid",.pub⟩) ⟨_,(Fact.EqE.refl _ _ (p.subst σ)).2⟩) (hp p hm)
      · intro h; subst r
        have hv : σ ⟨"v",.fresh⟩ ≠ exN b := by
          intro hh
          obtain ⟨j,hj⟩ := pwGuess_possession_requires_human S pre vs ri U σ hr hs he b hh
          exact hi.1.2.2 j hj
        intro g hg
        simp [rule_bruteforce] at hg
        subst g
        exact ⟨pwScalarFresh_value b σ _ hσ rfl hv,pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩
      · intro hm
        exact hno pre.length (pwStep_ground_actions S ri U pre acts r σ he ha hs pwPQ hm)
    · exact pwScalarRuleMD b full s _ σ (.inl rfl) hσ (fun h => ((by decide : MD.out.name ≠ MD.fresh.name) (congrArg Rule.name h)).elim) hp
    · exact pwScalarRuleMD b full s _ σ (.inr (.inl rfl)) hσ (fun h => ((by decide : MD.inn.name ≠ MD.fresh.name) (congrArg Rule.name h)).elim) hp
    · exact pwScalarRuleMD b full s _ σ (.inr (.inr (.inl rfl))) hσ (fun _ => fr _ (fun h => (by decide : MD.fresh.name ≠ rule_client_register.name) (congrArg Rule.name h)) (by decide)) hp
    · exact pwScalarRuleMD b full s _ σ (.inr (.inr (.inr (.inl rfl)))) hσ (fun h => ((by decide : MD.pub.name ≠ MD.fresh.name) (congrArg Rule.name h)).elim) hp
    · refine pwScalarRuleMD b full s _ σ (.inr (.inr (.inr (.inr ⟨f,rfl⟩)))) hσ ?_ hp
      intro h
      have hh : frFact (MD.x 0 .fresh) ∈ (MD.fn f).prems := h.symm ▸ (show frFact (MD.x 0 .fresh) ∈ MD.fresh.prems by decide)
      change frFact (MD.x 0 .fresh) ∈ (((MD.args f.arity).map kFact : List Fact) : Multiset Fact) at hh
      obtain ⟨a,ha,heq⟩ := List.mem_map.1 (Multiset.mem_coe.1 hh)
      have hbad : "K" = "Fr" := congrArg (fun f : Fact => f.symbol.name) heq
      contradiction
  · have h : r = freshRule := hrr
    subst r
    intro g hg
    simp [freshRule] at hg
    subst g
    exact ⟨trivial,pwScalarTags_trivial _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)⟩

theorem pwScalarState_advance : ∀ S pre ri U (acts : List Fact) b full s (r : Rule) (σ : Subst), LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (r.subst σ) → (¬ pwOccurs [acts] 0 (pwHuman (exN b))) → pwScalarRuleShape b full s r σ → pwScalarCoreState b full s S pre → pwScalarCoreState b full s U (pre ++ [acts]) := by
  intro S pre ri U acts b full s r σ hs ha he hnew hshape hi
  have hnext : ∀ f ∈ U, pwScalarFact b full s f ∧ pwScalarServerTag full f ∧ pwScalarCID full f := by
    intro f hf
    rcases hs.mem_succ hf with ho|hn
    · exact ⟨hi.1.1 f ho,hi.2 f ho⟩
    · obtain ⟨p,hp,hf⟩ := he.2.2.2.mem hn
      rw [Rule.subst_concs] at hp
      obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hp
      obtain ⟨hc,ht⟩ := hshape g hg
      exact ⟨pwScalarFact_transport b full s _ _ hf (pwScalarFact_intro b full s _ _ hc),pwScalarTags_transport full _ _ hf ht⟩
  refine ⟨⟨fun f hf => (hnext f hf).1,?_,?_⟩,fun f hf => (hnext f hf).2⟩
  · intro j m hj
    rcases pwOccurs_snoc_cases pre acts j _ hj with ho|⟨_,hn⟩
    · exact hi.1.2.1 j m ho
    · obtain ⟨f,hf,he⟩ := pwK_step_has_knowledge S ri U acts hs ha m hn
      exact pwScalarFact_transport b full s _ _ he (hi.1.1 f hf) [m] (.cons (.refl _) .nil)
  · intro j hj
    rcases pwOccurs_snoc_cases pre acts j _ hj with ho|⟨_,hn⟩
    · exact hi.1.2.2 j ho
    · exact hnew hn

theorem pwScalarFrame_of_no_prem : ∀ ri s b, (∀ (r : Rule) (σ : Subst), ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN b) ∉ (r.subst σ).prems) → pwScalarFrame ri s b := by
  intro ri s b hf r σ he
  refine ⟨fun _ => hf r σ he,?_⟩
  intro h; subst r
  have distinct : ∀ (name : String), frFact (.var ⟨name,.fresh⟩) ∈ rule_client_register.prems → σ ⟨name,.fresh⟩ ≠ exN b := by
    intro name hm hv
    have h := Multiset.mem_map_of_mem (Fact.subst σ) hm
    change frFact (σ ⟨name,.fresh⟩) ∈ (rule_client_register.subst σ).prems at h
    rw [hv] at h
    exact hf rule_client_register σ he h
  refine ⟨?_,?_⟩
  · intro d hd hv
    exact (distinct ("koprf"++d) (by rcases hd with rfl|rfl|rfl <;> decide) hv).elim
  · intro d hd
    exact distinct ("s_enc"++d) (by rcases hd with rfl|rfl|rfl <;> decide)

theorem pwScalarCore_step : ∀ S pre vs ri U (acts : List Fact) T full ms s b, Run thy.equations thy.sig thy.protocol S pre vs → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∃ suff, full = (pre ++ [acts]) ++ suff) → pwExtends S pre vs T full ms → thy.Admissible (Trace.ofLists full) → pwScope full s → (∀ (r : Rule) (σ : Subst), ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN b) ∉ (r.subst σ).prems) → pwScalarCoreState b full s S pre → (∀ i, ¬ pwOccurs (pre ++ [acts]) i pwPQ) → pwScalarCoreState b full s U (pre ++ [acts]) := by
  intro S pre vs ri U acts T full ms s b hr hs ha ht hx had hscope hfr hi hno
  obtain ⟨r,hr',σ,hσ,he,_,_⟩ := pwStep_ground_spec S ri U hs
  refine pwScalarState_advance S pre ri U acts b full s r σ hs ha he ?_ ?_ hi
  · intro h
    exact hfr r σ he (pwHuman_ground_step_prem ri acts r σ b he ha hr' hσ h)
  · exact pwScalarRuleShape_general S pre vs ri U acts T full ms s b r σ hr hs ha ht hx had hscope (pwScalarFrame_of_no_prem ri s b hfr) hi hno hr' hσ he

theorem pwScalarCore_after_spend : ∀ S pre vs U tr ws, pwExtends S pre vs U tr ws → Run thy.equations thy.sig thy.protocol S pre vs → ∀ T full ms, pwExtends U tr ws T full ms → thy.Admissible (Trace.ofLists full) → ∀ s b, pwScope full s → pwNameSpent S vs b → pwScalarCoreState b full s S pre → (∀ i, ¬ pwOccurs tr i pwPQ) → pwScalarCoreState b full s U tr := by
  intro S pre vs U tr ws hx hr
  induction hx with
  | same => exact fun T full ms hx had s b hsc hsp hcore hno => hcore
  | @step V p v ri W acts hx hst ha hn ih =>
    intro T full ms hx' had s b hscope hsp hcore hno
    have hOne : pwExtends V p v W (p ++ [acts]) v := .step acts .same hst ha hn
    have hBefore := pwExtends_trans _ _ _ _ _ _ _ _ _ hOne hx'
    have hrun := pwExtends_replay _ _ _ _ _ _ hx hr
    have hi := ih T full ms hBefore had s b hscope hsp hcore (fun i h => hno i (pwOccurs_append_intro _ _ _ _ h))
    have spent := pwExtends_spent _ _ _ _ _ _ hx b hsp
    apply pwScalarCore_step V p v ri W acts T full ms s b hrun hst ha (pwExtends_trace_prefix _ _ _ _ _ _ hx') hBefore had hscope _ hi hno
    intro r σ he h
    have hm := pwStep_fresh_prem_exact V p v ri W r σ b hrun hst he h
    exact spent.2 (hst.mem_prem (Multiset.mem_filter.1 hm).1)
  | @fresh V p v ri W acts x hx hst ha hf hn ih =>
    intro T full ms hx' had s b hscope hsp hcore hno
    have hOne : pwExtends V p v W (p ++ [acts]) (x::v) := .fresh acts x .same hst ha hf hn
    have hBefore := pwExtends_trans _ _ _ _ _ _ _ _ _ hOne hx'
    have hrun := pwExtends_replay _ _ _ _ _ _ hx hr
    have hi := ih T full ms hBefore had s b hscope hsp hcore (fun i h => hno i (pwOccurs_append_intro _ _ _ _ h))
    have spent := pwExtends_spent _ _ _ _ _ _ hx b hsp
    apply pwScalarCore_step V p v ri W acts T full ms s b hrun hst ha (pwExtends_trace_prefix _ _ _ _ _ _ hx') hBefore had hscope _ hi hno
    intro r σ he h
    have hm := pwStep_fresh_prem_exact V p v ri W r σ b hrun hst he h
    exact spent.2 (hst.mem_prem (Multiset.mem_filter.1 hm).1)

theorem pwScalarCore_before_spend : ∀ S pre vs, Run thy.equations thy.sig thy.protocol S pre vs → ∀ T full ms, pwExtends S pre vs T full ms → thy.Admissible (Trace.ofLists full) → ∀ s b, pwScope full s → ¬ pwNameSpent S vs b → (∀ i, ¬ pwOccurs pre i pwPQ) → pwScalarCoreState b full s S pre := by
  intro S pre vs hr
  induction hr with
  | nil =>
    intro T full ms hx had s b hs hsp hpq
    have none : ∀ i f, ¬ pwOccurs [] i f := fun i f h => Nat.not_lt_zero i (pwOccurs_strict_bound [] i f h)
    exact ⟨⟨by simp,fun i m h => (none i _ h).elim,fun i => none i _⟩,by simp⟩
  | @step S pre vs ri U acts hrun hs ha hn ih =>
    intro T full ms hx had s b hscope hsp hpq
    have hOne : pwExtends S pre vs U (pre ++ [acts]) vs := .step acts .same hs ha hn
    have hBefore := pwExtends_trans _ _ _ _ _ _ _ _ _ hOne hx
    have hi := ih T full ms hBefore had s b hscope (fun h => hsp (pwExtends_spent _ _ _ _ _ _ hOne b h)) (fun i h => hpq i (pwOccurs_append_intro _ _ _ _ h))
    exact pwScalarCore_step S pre vs ri U acts T full ms s b hrun hs ha (pwExtends_trace_prefix _ _ _ _ _ _ hx) hBefore had hscope (fun r σ he h => hsp (pwConsumed_fresh S pre vs ri U r σ b hrun hs he h)) hi hpq
  | @fresh S pre vs ri U acts x hrun hs ha hf hn ih =>
    intro T full ms hx had s b hscope hsp hpq
    have hOne : pwExtends S pre vs U (pre ++ [acts]) (x::vs) := .fresh acts x .same hs ha hf hn
    have hBefore := pwExtends_trans _ _ _ _ _ _ _ _ _ hOne hx
    have hi := ih T full ms hBefore had s b hscope (fun h => hsp (pwExtends_spent _ _ _ _ _ _ hOne b h)) (fun i h => hpq i (pwOccurs_append_intro _ _ _ _ h))
    apply pwScalarCore_step S pre vs ri U acts T full ms s b hrun hs ha (pwExtends_trace_prefix _ _ _ _ _ _ hx) hBefore had hscope _ hi hpq
    intro r σ he h
    obtain ⟨h1,h2⟩ := pwConsumed_fresh S pre vs ri U r σ b hrun hs he h
    exact hsp ⟨List.mem_cons_of_mem _ h1,h2⟩

theorem pwScalarCore_from_registration : ∀ U V W T pre tr full vs ws ms ri (acts : List Fact) (σ : Subst) s b (d : String), Run thy.equations thy.sig thy.protocol U pre vs → LStep thy.equations thy.sig thy.protocol U ri V → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) → pwExtends V (pre ++ [acts]) vs W tr ws → pwExtends W tr ws T full ms → thy.Admissible (Trace.ofLists full) → pwScalarNoComp full (exP s) → (∀ i, ¬ pwOccurs tr i pwPQ) → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (rule_client_register.subst σ) → (d = "1" ∨ d = "2" ∨ d = "3") → σ ⟨"sid" ++ d,.pub⟩ = exP s → σ ⟨"koprf" ++ d,.fresh⟩ = exN b → frFact (exN b) ∈ (rule_client_register.subst σ).prems → pwScalarCoreState b full s W tr := by
  intro U V W T pre tr full vs ws ms ri acts σ s b d hr hs ha hn hvw hwt had hsafe hno hσ he hd hsid hb hfr
  have hOne : pwExtends U pre vs V (pre ++ [acts]) vs := .step acts .same hs ha hn
  have hVF := pwExtends_trans _ _ _ _ _ _ _ _ _ hvw hwt
  have hUF := pwExtends_trans _ _ _ _ _ _ _ _ _ hOne hVF
  have hfull := pwExtends_replay _ _ _ _ _ _ hUF hr
  have hServ : pwScalarServer full (exP s) := by
    let p := exA "Server" true [.var ⟨"sid" ++ d,.pub⟩]
    have hm : p ∈ rule_client_register.prems := by rcases hd with rfl|rfl|rfl <;> decide
    obtain ⟨f,hf,hfe⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hm)
    have ho := pwScalarServerState U pre vs hr T full ms hUF f (hs.mem_prem hf) (σ ⟨"sid" ++ d,.pub⟩) hfe
    rwa [hsid] at ho
  have hsadv : s ≠ "adv" := by
    intro h; subst s
    obtain ⟨j,hj⟩ := hServ
    exact pwNoAdvServer T full ms hfull had j hj
  have hscope : pwScope full s := ⟨hServ,hsadv,hsafe⟩
  have hfh := pwStep_fresh_prem_exact U pre vs ri V _ σ b hr hs he hfr
  have hnot : ¬ pwNameSpent U vs b := fun h => h.2 (hs.mem_prem (Multiset.mem_filter.1 hfh).1)
  have hpre := pwScalarCore_before_spend U pre vs hr T full ms hUF had s b hscope hnot (fun j h => hno j (pwLift_occurs_extends _ _ _ _ _ _ hvw j _ (pwOccurs_append_intro _ _ _ _ h)))
  have slot : ∀ j : String, j ∈ (["koprf1","koprf2","koprf3","s_enc1","s_enc2","s_enc3"] : List String) → σ ⟨j,.fresh⟩ = exN b → "koprf" ++ d = j := by
    intro j hj hbj
    exact pwScalarRegister_fresh_slots U pre vs ri V σ b _ _ hr hs he (by rcases hd with rfl|rfl|rfl <;> decide) hj hb hbj
  have hside : pwRegSide rule_client_register σ s b := by
    intro j hj hbj
    have hh := slot ("koprf"++j) (by rcases hj with rfl|rfl|rfl <;> decide) hbj
    have h' : d = j := by
      rcases hd with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> first | rfl | contradiction
    rwa [← h']
  have hse : ∀ j : String, (j="1" ∨ j="2" ∨ j="3") → σ ⟨"s_enc"++j,.fresh⟩ ≠ exN b := by
    intro j hj hh
    have heq := slot ("s_enc"++j) (by rcases hj with rfl|rfl|rfl <;> decide) hh
    rcases hd with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> contradiction
  let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
  have hp : p ∈ rule_client_register.prems := by decide
  obtain ⟨f,hf,hfp⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
  have htags := pwScalarTags_transport full _ _ hfp (hpre.2 f (hs.mem_prem hf))
  have hcid := htags.2 rfl (σ ⟨"cid",.pub⟩) ⟨_,(Fact.EqE.refl _ _ (p.subst σ)).2⟩
  have hsec := pwScalarPrem_facts U pre ri V b full s _ σ hs he hpre.1 p hp
  have hshape := pwScalarRegister_shape b full s σ hσ hside hse hcid hsec
  have hnew : ¬ pwOccurs [acts] 0 (pwHuman (exN b)) := by
    intro hh
    exact (by decide : rule_client_register.name ≠ rule_client_initialise.name) (he.1.symm.trans (pwHuman_step_name U ri V acts b hs ha hh))
  have hi := pwScalarState_advance U pre ri V acts b full s _ σ hs ha he hnew hshape hpre
  exact pwScalarCore_after_spend _ _ _ _ _ _ hvw (Run.step acts hr hs ha hn) _ _ _ hwt had s b hscope (pwConsumed_fresh U pre vs ri V _ σ b hr hs he hfr) hi hno

def pwUniformFact (P : Term → Prop) (f : Fact) : Prop :=
  (f.symbol.name ∈ pwMaskNames → ∀ t ∈ f.args, P t) ∧ (f.symbol.name = "Client_0" → ∀ t, f.args[2]? = some t → P t)

def pwUniformReady (P : Term → Prop) : Prop :=
  (∀ a b, svrEq a b → (P a ↔ P b)) ∧
  (∀ fn xs, (∀ a ∈ xs, P a) → P (.app fn xs)) ∧
  (∀ a b, P (exBin "pair" a b) → P a ∧ P b)

def pwUniformPrem (P : Term → Prop) (r : Rule) (σ : Subst) := ∀ p ∈ r.prems, pwUniformFact P (p.subst σ)

def pwUniformConc (P : Term → Prop) (r : Rule) (σ : Subst) := ∀ g ∈ r.concs, pwUniformFact P (g.subst σ)

def pwUniformProtected (P : Term → Prop) (σ : Subst) : Prop :=
  (∀ d : String, d = "1" ∨ d = "2" ∨ d = "3" → P (σ ⟨"koprf" ++ d,.fresh⟩) ∧ P (σ ⟨"s_enc" ++ d,.fresh⟩))

def pwUniformReg (P : Term → Prop) (σ : Subst) : Prop :=
  P (exBin "senc" (σ ⟨"secret",.fresh⟩) (pwRegKenc σ)) ∧
  (∀ d : String, d = "1" ∨ d = "2" ∨ d = "3" → P (exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP d))))

def pwUniformClientOne (P : Term → Prop) (σ : Subst) : Prop := P (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (σ ⟨"b",.fresh⟩))
def pwUniformClientTwo (P : Term → Prop) (σ : Subst) : Prop :=
  P (pwPhaseTwoPayload σ "sid1" "r1" "1") ∧ P (pwPhaseTwoPayload σ "sid2" "r2" "2") ∧ P (pwPhaseTwoPayload σ "sid3" "r3" "3")

theorem pwUniformFact_transport : ∀ P, (∀ u v, svrEq u v → (P u ↔ P v)) → ∀ f g, Fact.EqE thy.equations thy.sig f g → pwUniformFact P g → pwUniformFact P f := by
  intro P hP f g he hg
  constructor
  · intro hs t ht
    obtain ⟨u,hu,htu⟩ := svrForall2_at he.2 t ht
    exact (hP _ _ htu).2 (hg.1 (by simpa only [he.1] using hs) u hu)
  · intro hnm t ht
    have hol : ∀ {xs ys : List Term} (i : Nat), List.Forall₂ svrEq xs ys → ∀ t, xs[i]? = some t → ∃ u, ys[i]? = some u ∧ svrEq t u := by
      intro xs ys i h
      induction h generalizing i with
      | nil => simp
      | @cons a b xs ys hab htail ih =>
        cases i with
        | zero =>
          intro t ht
          have ht' : a = t := by simpa using ht
          subst t
          exact ⟨b,rfl,hab⟩
        | succ j => intro t ht; exact ih j t (by simpa using ht)
    obtain ⟨u,hu,htu⟩ := hol 2 he.2 t ht
    exact (hP _ _ htu).2 (hg.2 (by simpa only [he.1] using hnm) u hu)

theorem pwUniform_triv : ∀ P f, f.symbol.name ∉ pwMaskNames → f.symbol.name ≠ "Client_0" → pwUniformFact P f := by
  intro P f h h'
  exact ⟨fun h1 => (h h1).elim,fun h1 => (h' h1).elim⟩

theorem pwUniform_pair : ∀ P, pwUniformReady P → ∀ a b, (P (exBin "pair" a b) ↔ P a ∧ P b) := by
  intro P hr a b
  refine ⟨hr.2.2 a b,?_⟩
  rintro ⟨ha,hb⟩
  apply hr.2.1
  change ∀ t ∈ [a,b], P t
  simp [ha,hb]

theorem pwUniform_forward : ∀ P (σ : Subst), pwUniformPrem P rule_forward σ → pwUniformConc P rule_forward σ := by
  intro P σ h g hg
  let p := exA "SCOut" false [.var ⟨"sender",.pub⟩,.var ⟨"receiver",.pub⟩,.var ⟨"msg",.msg⟩]
  have hp := (h p (by decide)).1 (by change "SCOut" ∈ pwMaskNames; decide)
  simp [rule_forward] at hg
  rcases hg with rfl|rfl|rfl <;> constructor
  all_goals first | (intro h; have hh : "SCIn" = "Client_0" := h; contradiction) | (intro h; have hh : "SCKnows" = "Client_0" := h; contradiction) | (intro _ t ht; apply hp t; change t ∈ [σ ⟨"sender",.pub⟩,σ ⟨"receiver",.pub⟩,σ ⟨"msg",.msg⟩]; simp [Fact.subst,exA] at ht; simp; tauto)

theorem pwUniform_members_inst : ∀ P (σ : Subst) (f : Fact), (∀ t ∈ f.args, P (t.subst σ)) → f.symbol.name ≠ "Client_0" → pwUniformFact P (f.subst σ) := by
  intro P σ f hm hn
  refine ⟨?_,fun h => (hn h).elim⟩
  intro _ t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.1 ht
  exact hm a ha

theorem pwUniform_prem_args : ∀ P r (σ : Subst), pwUniformPrem P r σ → ∀ p ∈ r.prems, p.symbol.name ∈ pwMaskNames → ∀ a ∈ p.args, P (a.subst σ) := by
  intro P r σ hp p hm hnm a ha
  exact (hp p hm).1 hnm _ (List.mem_map_of_mem ha)

theorem pwUniform_server_cases : ∀ P (r : Rule) (σ : Subst), pwUniformReady P → (r = rule_server_register ∨ r = rule_server_reconstruct_phase1 ∨ r = rule_server_reconstruct_phase2) → (∀ c d, P c → P (exBin "exp" c d)) → pwUniformPrem P r σ → pwUniformConc P r σ := by
  intro P r σ hReady hcase hexp hp
  have harg := pwUniform_prem_args P r σ hp
  have hpairs := pwUniform_pair P hReady
  rcases hcase with rfl|rfl|rfl
  · let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"cid",.pub⟩) (exBin "pair" (.var ⟨"koprf_share",.msg⟩) (exBin "pair" (.var ⟨"s_enc_share",.msg⟩) (.var ⟨"kvfy",.msg⟩)))]
    have hp' : p ∈ rule_server_register.prems := by decide
    have hs := harg p hp' (by change "SCIn" ∈ pwMaskNames; decide)
    have h3 := hs (p.args[2]'(by decide)) (by decide)
    have h0 := hs (p.args[1]'(by decide)) (by decide)
    obtain ⟨h1,hr⟩ := (hpairs _ _).1 h3
    obtain ⟨h2,hr⟩ := (hpairs _ _).1 hr
    obtain ⟨h3,h4⟩ := (hpairs _ _).1 hr
    intro g hg
    simp [rule_server_register] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> assumption
  · let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"cid",.pub⟩) (.var ⟨"bhpw",.msg⟩)]
    let q := exA "Server_1" true [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"koprf_share",.msg⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩]
    have s := harg p (by decide) (by change "SCIn" ∈ pwMaskNames; decide)
    have v := harg q (by decide) (by change "Server_1" ∈ pwMaskNames; decide)
    have hclient := s (.var ⟨"client",.pub⟩) (by decide)
    have hb := ((hpairs _ _).1 (s (p.args[2]'(by decide)) (by decide))).2
    have hz := hexp _ (σ ⟨"koprf_share",.msg⟩) hb
    intro g hg
    simp [rule_server_reconstruct_phase1] at hg
    rcases hg with rfl|rfl
    all_goals apply pwUniform_members_inst P σ _ _ (by decide); intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    · rcases ha with rfl|rfl|rfl
      · exact v _ (by decide)
      · exact hclient
      · exact hz
    · rcases ha with rfl|rfl|rfl|rfl|rfl
      all_goals first | exact hb | exact v _ (by decide)
  · let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"sig",.msg⟩) (.var ⟨"R",.msg⟩)]
    let q := exA "Server_2" false [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩,.var ⟨"bhpw",.msg⟩]
    have s := harg p (by decide) (by change "SCIn" ∈ pwMaskNames; decide)
    have v := harg q (by decide) (by change "Server_2" ∈ pwMaskNames; decide)
    intro g hg
    simp [rule_server_reconstruct_phase2] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact v _ (by decide)
    · exact s _ (by decide)
    · exact v _ (by decide)

theorem pwUniform_md_cases : ∀ P (r : Rule) (σ : Subst), pwUniformReady P → (r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f, r = MD.fn f) → (r = MD.fresh → P (σ ⟨"x.0",.fresh⟩)) → (r = MD.pub → P (σ ⟨"x.0",.pub⟩)) → pwUniformPrem P r σ → pwUniformConc P r σ := by
  intro P r σ hReady hr hf hpub hp g hg
  have h := pwUniform_prem_args P r σ hp
  rcases hr with rfl|rfl|rfl|rfl|⟨f,rfl⟩
  · simp [MD.out] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha; have hh : a = MD.x 0 := List.mem_singleton.1 ha; subst a
    exact h (exA "Out" false [MD.x 0]) (by decide) (by decide) _ (by decide)
  · simp [MD.inn] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha; have hh : a = MD.x 0 := List.mem_singleton.1 ha; subst a
    exact h (kFact (MD.x 0)) (by decide) (by decide) _ (by decide)
  · simp [MD.fresh] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha; have hh : a = MD.x 0 .fresh := List.mem_singleton.1 ha; subst a
    exact hf rfl
  · simp [MD.pub] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha; have hh : a = MD.x 0 .pub := List.mem_singleton.1 ha; subst a
    exact hpub rfl
  · simp [MD.fn] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by change "K" ≠ "Client_0"; decide)
    intro a ha; have hh : a = .app f (MD.args f.arity) := List.mem_singleton.1 ha; subst a
    rw [Term.subst_app']
    apply hReady.2.1
    intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.1 ha
    apply h (kFact q) _ (by change "K" ∈ pwMaskNames; decide) q (by simp [kFact])
    exact Multiset.mem_coe.2 (List.mem_map_of_mem hq)

theorem pwUniform_reconstruction_cases : ∀ P (r : Rule) (σ : Subst), pwUniformReady P → (r = rule_client_reconstruct_phase1 ∨ r = rule_client_reconstruct_phase2) → (∀ v, v.sort = .pub → P (σ v)) → (r = rule_client_reconstruct_phase1 → pwUniformClientOne P σ) → (r = rule_client_reconstruct_phase2 → pwUniformClientTwo P σ) → pwUniformConc P r σ := by
  intro P r σ hReady hr hpub hc1 hc2 g hg
  rcases hr with rfl|rfl
  · have h1 := hc1 rfl
    have hC : ∀ sid, P (σ ⟨sid,.pub⟩) := fun _ => hpub _ rfl
    have hB : P (exBin "pair" (σ ⟨"cid",.pub⟩) (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (σ ⟨"b",.fresh⟩))) := (pwUniform_pair P hReady _ _).2 ⟨hC _,h1⟩
    simp [rule_client_reconstruct_phase1] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact pwUniform_triv _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide) | skip
    all_goals apply pwUniform_members_inst P σ _ _ (by decide); intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha; rcases ha with rfl|rfl|rfl; exact hC _; exact hC _; exact hB
  · obtain ⟨h1,h2,h3⟩ := hc2 rfl
    have hC : ∀ sid, P (σ ⟨sid,.pub⟩) := fun _ => hpub _ rfl
    simp [rule_client_reconstruct_phase2] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact pwUniform_triv _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide) | skip
    all_goals apply pwUniform_members_inst P σ _ _ (by decide); intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha; rcases ha with rfl|rfl|rfl; exact hC _; exact hC _; first | exact h1 | exact h2 | exact h3

abbrev pwMark4 := (Rat × Rat) × (Rat × Rat)
abbrev pwMarkVec := Nat → pwMark4
abbrev pwMixLow := (ExCarrier × ExCarrier) × (ExCarrier × ExCarrier)
abbrev pwMixValue := (ExCarrier × pwMixLow) × pwMarkVec

def pwMarkZip (f : Rat → Rat → Rat) (v w : pwMark4) : pwMark4 :=
  ((f v.1.1 w.1.1,f v.1.2 w.1.2),(f v.2.1 w.2.1,f v.2.2 w.2.2))
def pwMarkMap (f : Rat → Rat) (v : pwMark4) : pwMark4 := ((f v.1.1,f v.1.2),(f v.2.1,f v.2.2))
def pwMarkZero : pwMark4 := ((0,0),(0,0))
def pwMarkOne : pwMark4 := ((1,0),(1,0))
def pwMarkSame (v : pwMark4) : Prop := v.1.1 = v.2.1
def pwMarkNoTag (v : pwMark4) : Prop := v.1.1 = 0 ∧ v.2.1 = 0
def pwMarkGood (v : pwMark4) : Prop := pwMarkSame v ∧ 0 < v.1.1

def pwMarkCombine (xs : List pwMarkVec) : pwMark4 :=
  if xs.all (fun a => decide ((a 0).1.1 = (a 0).2.1)) then
    ((if xs.any (fun a => decide ((a 0).1.1 ≠ 0)) then 1 else 0,0),
     (if xs.any (fun a => decide ((a 0).2.1 ≠ 0)) then 1 else 0,0))
  else pwMarkZero

def pwMarkPair (a b : pwMarkVec) : pwMarkVec
  | 0 => pwMarkCombine [a,b]
  | i+1 => if i%2 = 0 then a (i/2) else b (i/2)

def pwMarkFst (a : pwMarkVec) : pwMarkVec := fun i => a (2*i+1)
def pwMarkSnd (a : pwMarkVec) : pwMarkVec := fun i => a (2*i+2)

def pwMixTagFn (f : FunctionSymbol) (xs : List pwMixValue) : pwMarkVec :=
  let raw := xs.map Prod.snd
  match xs with
  | [a] => if f.name = "fst" ∨ f.name = "getMessage" then pwMarkFst a.2
      else if f.name = "snd" then pwMarkSnd a.2
      else if f.name = "inv" ∨ f.name = "pneg" then fun i => pwMarkMap Neg.neg (a.2 i)
      else if f.name = "h" then fun _ => pwMarkCombine raw
      else if f.name = "pk" ∧ a.1.2.1.1 0 = a.1.2.1.2 0 then fun _ => pwMarkCombine raw
      else fun _ => pwMarkZero
  | [a,b] => if f.name = "exp" then fun i => (pwMixScalar (exPos (b.1.2.1.1 i)) (exPos (b.1.2.1.2 i)) (a.2 i).1,
                      pwMixScalar (exPos (b.1.2.2.1 i)) (exPos (b.1.2.2.2 i)) (a.2 i).2)
      else if f.name = "pair" ∨ f.name = "senc" then pwMarkPair a.2 b.2
      else if f.name = "sdec" then pwMarkFst a.2
      else if f.name = "padd" ∨ f.name = "mult" then fun i => pwMarkZip (· + ·) (a.2 i) (b.2 i)
      else if f.name = "sadd" then fun i => pwMarkZip max (a.2 i) (b.2 i)
      else if f.name = "union" then fun i => pwMarkZip (fun x y => x.abs + y.abs) (a.2 i) (b.2 i)
      else if f.name = "KDF" then fun _ => pwMarkCombine raw
      else fun _ => pwMarkZero
  | [a,b,c] => if f.name = "revealSign" then fun i => if i = 0 then (if b.1.2.1.1 0 = b.1.2.1.2 0 then pwMarkCombine [a.2,b.2,c.2] else pwMarkZero) else pwMarkPair a.2 (fun _ => pwMarkZero) i
      else fun _ => pwMarkZero
  | _ => if f ∈ pwGuessConstructors ∧ f.arity ≠ xs.length then fun _ => pwMarkCombine raw else fun _ => pwMarkZero

def pwMixLowFn (f : FunctionSymbol) (xs : List pwMixValue) : pwMixLow :=
  (((pwScalarTrackFn f (xs.map fun z => (z.1.1,z.1.2.1.1))).2,
    (pwScalarTrackFn f (xs.map fun z => (z.1.1,z.1.2.1.2))).2),
   ((pwScalarTrackFn f (xs.map fun z => (z.1.1,z.1.2.2.1))).2,
    (pwScalarTrackFn f (xs.map fun z => (z.1.1,z.1.2.2.2))).2))

def pwMixModel (C D E F : Const → ExCarrier) (n : String) : Model :=
  ⟨pwMixValue, fun c => ((fun _ => 0,((C c,D c),(E c,F c))),fun _ => if c = .fresh n then pwMarkOne else pwMarkZero),
   fun f xs => ((exMFn' f (xs.map fun z => z.1.1),pwMixLowFn f xs),pwMixTagFn f xs)⟩

def pwMixProject (i j : Bool) (z : pwMixValue) : ExCarrier × ExCarrier :=
  (z.1.1, let w := if i then z.1.2.2 else z.1.2.1; if j then w.2 else w.1)

def pwMixConst (C D E F : Const → ExCarrier) (i j : Bool) : Const → ExCarrier :=
  if i then (if j then F else E) else (if j then D else C)

theorem pwScalarClean_human : ∀ W tr ws b full s, Run thy.equations thy.sig thy.protocol W tr ws → pwScalarCoreState b full s W tr → ∀ j v, pwOccurs tr j (pwHuman v) → pwScalarClean b v := by
  intro W tr ws b full s hw hi j v ho
  obtain ⟨r,hr,σ,hσ,g,hg,he,_⟩ := pwOccurrence_origin W tr ws hw j _ ho
  have hsrc := pwHumanAct_source r hr g hg he.1.symm
  subst r
  simp [rule_client_initialise] at hg
  rcases hg with rfl|rfl
  · have hbad : "HumanGenerated" = "NEQ" := congrArg FactSymbol.name he.1
    contradiction
  · have hv : svrEq v (σ ⟨"pw",.fresh⟩) := ((Forall2.cons_iff _).1 he.2).1
    apply (pwScalarClean_eq b _ _ hv).2
    apply pwScalarFresh_value b σ _ hσ rfl
    intro h
    rw [h] at hv
    have he' : Fact.EqE thy.equations thy.sig (pwHuman (exN b)) (pwHuman v) := ⟨rfl,.cons hv.symm .nil⟩
    exact hi.1.2.2 j (pwOccurs_transport _ _ _ _ he' ho)

def pwBlindSet (full : List (List Fact)) (b : String) : Prop := ∃ i, pwOccurs full i (pwBlindFact (exN b))

noncomputable def pwBlindVals (full : List (List Fact)) (C : Const → ExCarrier) : Const → ExCarrier := by
  classical
  exact fun c => match c with
    | .fresh b => if pwBlindSet full b then fun _ => 1 else C c
    | _ => C c

def pwBlindClean (full : List (List Fact)) (C : Const → ExCarrier) : Term → Prop := pwScalarMask C (pwBlindVals full C)

theorem pwBlindClean_fresh : ∀ full C (σ : Subst) v, σ.valuation thy.sig → v.sort = .fresh → (∀ b, σ v = exN b → ¬ pwBlindSet full b) → pwBlindClean full C (σ v) := by
  intro full C σ v hσ hv h
  obtain ⟨b,hb⟩ := pwFresh_val σ hσ v hv
  rw [hb]
  change C (.fresh b) = pwBlindVals full C (.fresh b)
  simp [pwBlindVals,h b hb]

theorem pwOprf_not_blinding_name : ∀ U V T pre full vs ms ri (acts : List Fact) (σ : Subst) b, Run thy.equations thy.sig thy.protocol U pre vs → LStep thy.equations thy.sig thy.protocol U ri V → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) → pwExtends V (pre ++ [acts]) vs T full ms → ri.EqE thy.equations thy.sig (rule_client_register.subst σ) → frFact (exN b) ∈ (rule_client_register.subst σ).prems → ¬ pwBlindSet full b := by
  intro U V T pre full vs ms ri acts σ b hr hs ha hn hx he hf ⟨i,hi⟩
  have hn' := pwBlind_fresh_use_rule_name U pre vs ri V acts rule_client_register σ b T full ms i hr hs ha he hf hx hn hi
  exact (by decide : rule_client_register.name ≠ rule_client_reconstruct_phase1.name) hn'

theorem pwBlindClean_ready : ∀ full C, pwUniformReady (pwBlindClean full C) ∧ (∀ c, (∀ b, c = .fresh b → ¬ pwBlindSet full b) → pwBlindClean full C (.const c)) ∧ (∀ a b, pwBlindClean full C a → pwBlindClean full C (exBin "exp" a b)) := by
  intro full C
  let D := pwBlindVals full C
  refine ⟨⟨pwScalarMask_eq C D,pwScalarMask_app C D,fun a b => (pwScalarMask_pair_iff C D a b).1⟩,?_,pwScalarMask_exp C D⟩
  intro c hc
  change C c = pwBlindVals full C c
  cases c with
  | fresh b => simp [pwBlindVals,hc b rfl]
  | pub s => simp [pwBlindVals]
  | time q => simp [pwBlindVals]

theorem pwUniform_register_case : ∀ P (σ : Subst), pwUniformReady P → (∀ v, v.sort = .pub → P (σ v)) → pwUniformProtected P σ → pwUniformReg P σ → pwUniformConc P rule_client_register σ := by
  set_option maxHeartbeats 3000000 in
    intro P σ hR hp hF hK g hg
    let pay (d : String) := exBin "pair" (σ ⟨"cid",.pub⟩) (exBin "pair" (σ ⟨"koprf" ++ d,.fresh⟩) (exBin "pair" (σ ⟨"s_enc" ++ d,.fresh⟩) (exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP d)))))
    have hpay : ∀ d : String, d = "1" ∨ d = "2" ∨ d = "3" → P (pay d) := by
      intro d hd
      exact (pwUniform_pair P hR _ _).2 ⟨hp _ rfl,(pwUniform_pair P hR _ _).2 ⟨(hF d hd).1,(pwUniform_pair P hR _ _).2 ⟨(hF d hd).2,hK.2 d hd⟩⟩⟩
    simp only [rule_client_register,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | (exact pwUniform_triv _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)) | skip
    · refine pwUniform_members_inst P σ _ ?_ (by decide)
      intro a ha
      have hh : a = _ := List.mem_singleton.1 ha
      subst a
      exact hK.1
    all_goals
      refine pwUniform_members_inst P σ _ ?_ (by decide)
      intro a ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl
      · exact hp _ rfl
      · exact hp _ rfl
      · first | exact hpay "1" (.inl rfl) | exact hpay "2" (.inr (.inl rfl)) | exact hpay "3" (.inr (.inr rfl))

theorem pwUniform_network_cases : ∀ P (r : Rule) (σ : Subst), (r = rule_eavesdrop_server ∨ r = rule_impersonate_server ∨ r = rule_adversary_send ∨ r = rule_adversary_recv) → (∀ v, v.sort = .pub → P (σ v)) → P (exP "adv") → pwUniformPrem P r σ → pwUniformConc P r σ := by
  intro P r σ hr hpub had hp g hg
  have h := pwUniform_prem_args P r σ hp
  rcases hr with rfl|rfl|rfl|rfl
  · simp [rule_eavesdrop_server] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha
    have hh : a = .var ⟨"msg",.msg⟩ := List.mem_singleton.1 ha
    subst a
    exact h (exA "SCKnows" true [.var ⟨"server",.pub⟩,.var ⟨"msg",.msg⟩]) (by decide) (by decide) _ (by decide)
  · simp [rule_impersonate_server] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact hpub _ rfl
    · exact hpub _ rfl
    · exact h (exA "In" false [.var ⟨"msg",.msg⟩]) (by decide) (by decide) _ (by decide)
  · simp [rule_adversary_send] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact had
    · exact hpub _ rfl
    · exact h (exA "In" false [.var ⟨"msg",.msg⟩]) (by decide) (by decide) _ (by decide)
  · simp [rule_adversary_recv] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha
    have hh : a = .var ⟨"msg",.msg⟩ := List.mem_singleton.1 ha
    subst a
    exact h (exA "SCIn" false [.var ⟨"sender",.pub⟩,exP "adv",.var ⟨"msg",.msg⟩]) (by decide) (by decide) _ (by decide)

theorem pwUniform_protocol_cases : ∀ P (r : Rule) (σ : Subst), r ∈ thy.rules → pwUniformReady P → (∀ v, v.sort = .pub → P (σ v)) → P (exP "adv") → (∀ a b, P a → P (exBin "exp" a b)) → (r = rule_client_initialise → P (σ ⟨"secret",.fresh⟩)) → (r = rule_bruteforce → P (σ ⟨"v",.fresh⟩)) → (r = rule_client_register → pwUniformProtected P σ ∧ pwUniformReg P σ) → (r = rule_client_reconstruct_phase1 → pwUniformClientOne P σ) → (r = rule_client_reconstruct_phase2 → pwUniformClientTwo P σ) → pwPQ ∉ r.acts → pwUniformPrem P r σ → pwUniformConc P r σ := by
  intro P r σ hr hR hp had he hi hb hreg h1 h2 hn hpre
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact pwUniform_forward P σ hpre | exact pwUniform_network_cases P _ σ (.inl rfl) hp had hpre | exact pwUniform_network_cases P _ σ (.inr (.inl rfl)) hp had hpre | exact pwUniform_network_cases P _ σ (.inr (.inr (.inl rfl))) hp had hpre | exact pwUniform_network_cases P _ σ (.inr (.inr (.inr rfl))) hp had hpre | exact pwUniform_server_cases P _ σ hR (.inl rfl) he hpre | exact pwUniform_server_cases P _ σ hR (.inr (.inl rfl)) he hpre | exact pwUniform_server_cases P _ σ hR (.inr (.inr rfl)) he hpre | exact pwUniform_reconstruction_cases P _ σ hR (.inl rfl) hp h1 h2 | exact pwUniform_reconstruction_cases P _ σ hR (.inr rfl) hp h1 h2 | exact pwUniform_register_case P σ hR hp (hreg rfl).1 (hreg rfl).2 | exact (hn (by decide)).elim | skip
  all_goals first | (show pwUniformConc P rule_client_initialise σ; intro g hg; simp [rule_client_initialise] at hg; rcases hg with rfl|rfl; exact ⟨fun h => (by decide : "Client_0" ∉ pwMaskNames) h |>.elim,fun _ t ht => by have hh : σ ⟨"secret",.fresh⟩ = t := Option.some.inj ht; rw [← hh]; exact hi rfl⟩; exact pwUniform_triv _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)) | (show pwUniformConc P rule_bruteforce σ; intro g hg; simp [rule_bruteforce] at hg; subst g; apply pwUniform_members_inst P σ _ _ (by decide); intro a ha; have hh : a = .var ⟨"v",.fresh⟩ := List.mem_singleton.1 ha; subst a; exact hb rfl) | skip
  all_goals
    intro g hg
    apply pwUniform_triv <;> rw [Fact.subst_symbol] <;> revert g <;> decide

theorem pwMix_project_eval : ∀ C D E F n i j (ρ : Var → (pwMixModel C D E F n).V) t, pwMixProject i j ((pwMixModel C D E F n).eval ρ t) = (pwScalarTrackModel (pwMixConst C D E F i j)).eval (fun v => pwMixProject i j (ρ v)) t := by
  intro C D E F n i j ρ t
  have hc : ∀ c, pwMixProject i j ((pwMixModel C D E F n).const c) = (pwScalarTrackModel (pwMixConst C D E F i j)).const c := by intro c; cases i <;> cases j <;> rfl
  have hf : ∀ f (xs : List pwMixValue), pwMixProject i j ((pwMixModel C D E F n).fn f xs) = (pwScalarTrackModel (pwMixConst C D E F i j)).fn f (xs.map (pwMixProject i j)) := by
    intro f xs
    cases i <;> cases j <;> apply Prod.ext
    all_goals first | rfl | simp only [pwMixProject,pwMixModel,pwScalarTrackModel,pwScalarTrackFn,List.map_map,Function.comp_def]
  let M := pwMixModel C D E F n
  let P := pwMixProject i j
  let N := pwScalarTrackModel (pwMixConst C D E F i j)
  change P (M.eval ρ t) = N.eval (P ∘ ρ) t
  refine Term.rec (motive_1 := fun t => P (M.eval ρ t) = N.eval (P ∘ ρ) t) (motive_2 := fun ts => (M.evalList ρ ts).map P = N.evalList (P ∘ ρ) ts) ?_ ?_ ?_ ?_ ?_ t
  · exact hc
  · intro v; rfl
  · intro f ts ih
    change P (M.fn f (M.evalList ρ ts)) = N.fn f (N.evalList (P ∘ ρ) ts)
    exact (hf f _).trans (congrArg (N.fn f) ih)
  · rfl
  · intro a as ha hs; exact congrArg₂ List.cons ha hs

theorem pwBlindClean_run_uniform : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ T full ms, pwExtends S tr ns T full ms → (∀ j, ¬ pwOccurs tr j pwPQ) → ∀ C, (∀ f ∈ S, pwUniformFact (pwBlindClean full C) f) ∧ (∀ j u, pwOccurs tr j (kFact u) → pwBlindClean full C u) := by
  let P := fun (full : List (List Fact)) (C : Const → ExCarrier) => pwBlindClean full C
  have step : ∀ S tr ns ri U (acts : List Fact) T full ms, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (tr ++ [acts]) ns T full ms → (∀ j, ¬ pwOccurs (tr ++ [acts]) j pwPQ) → ∀ C, ((∀ f ∈ S, pwUniformFact (P full C) f) ∧ (∀ j u, pwOccurs tr j (kFact u) → P full C u)) → (∀ f ∈ U, pwUniformFact (P full C) f) ∧ (∀ j u, pwOccurs (tr ++ [acts]) j (kFact u) → P full C u) := by
    intro S tr ns ri U acts T full ms hr hs ha hn hx hno C hi
    obtain ⟨ready,cst,expc⟩ := pwBlindClean_ready full C
    obtain ⟨r,hr',σ,hσ,he,hpre,hnext⟩ := pwStep_ground_spec S ri U hs
    have hP : pwUniformPrem (P full C) r σ := by
      intro p hp
      obtain ⟨f,hf,hp'⟩ := hpre p hp
      exact pwUniformFact_transport _ ready.1 _ _ hp' (hi.1 f hf)
    have hpub : ∀ v, v.sort = .pub → P full C (σ v) := by
      intro v hv
      obtain ⟨c,hc⟩ := pwPub_val σ hσ v hv
      rw [hc]
      exact cst _ (by intro b h; cases h)
    have hF : ∀ v : Var, v.sort = .fresh → r.name ≠ rule_client_reconstruct_phase1.name → frFact (.var v) ∈ r.prems → P full C (σ v) := by
      intro v hv hname hm
      apply pwBlindClean_fresh full C σ v hσ hv
      rintro b hb ⟨i,hi⟩
      exact pwBlind_fresh_var_distinct S tr ns ri U acts r σ b T full ms i v hr hs ha he hm hx hn hi hname hb
    have hBlind := pwBlind_name_not_human S tr ns T full ms hr (pwExtends_trans _ _ _ _ _ _ _ _ _ (.step acts .same hs ha hn) hx)
    have hUn : ∀ (f : FunctionSymbol) l, pwUnconstrained f.name → P full C (.app f l) := fun f l h => pwScalarMask_unconstrained C (pwBlindVals full C) f l h
    have hash : ∀ a, P full C (exUn "h" a) := fun a => hUn ⟨"h",1⟩ [a] (by simp [pwUnconstrained])
    have pk : ∀ a, P full C (exUn "pk" a) := fun a => hUn ⟨"pk",1⟩ [a] (by simp [pwUnconstrained])
    have kdf : ∀ a b, P full C (exBin "KDF" a b) := fun a b => hUn ⟨"KDF",2⟩ [a,b] (by simp [pwUnconstrained])
    have hC : pwUniformConc (P full C) r σ := by
      rcases hr' with hr'|hr'
      · rcases Theory.mem_allRules.1 hr' with hr'|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
        · refine pwUniform_protocol_cases _ r σ hr' ready hpub (cst _ (by intro b h; cases h)) expc ?_ ?_ ?_ ?_ ?_ ?_ hP
          · intro h; subst r; exact hF _ rfl (by decide) (by decide)
          · intro h; subst r
            apply pwBlindClean_fresh full C σ _ hσ rfl
            rintro b hb ⟨i,hi⟩
            obtain ⟨j,hj⟩ := pwGuess_possession_requires_human S tr ns ri U σ hr hs he b hb
            exact hBlind b i hi j hj
          · intro h; subst r
            refine ⟨?_,?_,?_⟩
            · intro d hd
              constructor
              · exact hF _ rfl (by decide) (by rcases hd with rfl|rfl|rfl <;> decide)
              · exact hF _ rfl (by decide) (by rcases hd with rfl|rfl|rfl <;> decide)
            · let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
              have hsec : P full C (σ ⟨"secret",.fresh⟩) := (hP p (by decide)).2 rfl _ rfl
              apply ready.2.1
              change ∀ a ∈ [σ ⟨"secret",.fresh⟩,pwRegKenc σ], P full C a
              simp only [List.mem_cons,List.not_mem_nil,or_false]
              rintro a (rfl|rfl)
              · exact hsec
              · exact kdf _ _
            · intro d _; exact pk _
          · intro _; exact expc _ _ (hash _)
          · intro _
            have pay : ∀ v r d, P full C (pwPhaseTwoPayload σ v r d) := fun v r d => (pwUniform_pair _ ready _ _).2 ⟨pwScalarMask_reveal_message C (pwBlindVals full C) _ _ _ (hash _),pk _⟩
            exact ⟨pay _ _ _,pay _ _ _,pay _ _ _⟩
          · intro hm; exact hno tr.length (pwStep_ground_actions S ri U tr acts r σ he ha hs pwPQ hm)
        · exact pwUniform_md_cases _ MD.out σ ready (.inl rfl) (fun h => ((by decide : MD.out.name ≠ MD.fresh.name) (congrArg Rule.name h)).elim) (fun _ => hpub _ rfl) hP
        · exact pwUniform_md_cases _ MD.inn σ ready (.inr (.inl rfl)) (fun h => ((by decide : MD.inn.name ≠ MD.fresh.name) (congrArg Rule.name h)).elim) (fun _ => hpub _ rfl) hP
        · exact pwUniform_md_cases _ MD.fresh σ ready (.inr (.inr (.inl rfl))) (fun _ => hF _ rfl (by decide) (by decide)) (fun _ => hpub _ rfl) hP
        · exact pwUniform_md_cases _ MD.pub σ ready (.inr (.inr (.inr (.inl rfl)))) (fun h => ((by decide : MD.pub.name ≠ MD.fresh.name) (congrArg Rule.name h)).elim) (fun _ => hpub _ rfl) hP
        · apply pwUniform_md_cases _ (MD.fn f) σ ready (.inr (.inr (.inr (.inr ⟨f,rfl⟩)))) _ (fun _ => hpub _ rfl) hP
          intro h
          have hh : frFact (MD.x 0 .fresh) ∈ (MD.fn f).prems := h.symm ▸ (show frFact (MD.x 0 .fresh) ∈ MD.fresh.prems by decide)
          change frFact (MD.x 0 .fresh) ∈ (((MD.args f.arity).map kFact : List Fact) : Multiset Fact) at hh
          obtain ⟨a,ha,heq⟩ := List.mem_map.1 (Multiset.mem_coe.1 hh)
          have hbad : "K" = "Fr" := congrArg (fun f : Fact => f.symbol.name) heq
          contradiction
      · have h : r = freshRule := hr'
        subst r
        intro g hg
        simp [freshRule] at hg; subst g
        exact pwUniform_triv _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)
    refine ⟨?_,?_⟩
    · intro f hf
      rcases hnext f hf with ho|⟨g,hg,hh⟩
      · exact hi.1 f ho
      · exact pwUniformFact_transport _ ready.1 _ _ hh (hC g hg)
    · intro j u hj
      rcases pwOccurs_snoc_cases tr acts j _ hj with ho|⟨_,ho⟩
      · exact hi.2 j u ho
      · obtain ⟨f,hf,hfe⟩ := pwK_step_has_knowledge S ri U acts hs ha u ho
        exact (pwUniformFact_transport _ ready.1 _ _ hfe (hi.1 f hf)).1 (by change "K" ∈ pwMaskNames; decide) u (by simp [kFact])
  intro S tr ns hr
  induction hr with
  | nil =>
    intro T full ms hx hno C
    exact ⟨by simp,fun j u h => (Nat.not_lt_zero j (pwOccurs_strict_bound _ _ _ h)).elim⟩
  | @step S tr ns ri U acts hr hs ha hn ih =>
    intro T full ms hx hno C
    have hOne : pwExtends S tr ns U (tr ++ [acts]) ns := .step acts .same hs ha hn
    exact step S tr ns ri U acts T full ms hr hs ha hn hx hno C (ih T full ms (pwExtends_trans _ _ _ _ _ _ _ _ _ hOne hx) (fun j h => hno j (pwOccurs_append_intro _ _ _ _ h)) C)
  | @fresh S tr ns ri U acts x hr hs ha hf hn ih =>
    intro T full ms hx hno C
    have hOne : pwExtends S tr ns U (tr ++ [acts]) (x::ns) := .fresh acts x .same hs ha hf hn
    have hI := ih T full ms (pwExtends_trans _ _ _ _ _ _ _ _ _ hOne hx) (fun j h => hno j (pwOccurs_append_intro _ _ _ _ h)) C
    rcases pwStep_protocol_or_fresh S ri U hs with hbad|⟨m,hm⟩
    · exact (hs.not_newFresh hbad x hf).elim
    have ha0 : acts = [] := by rw [hm] at ha; exact (Multiset.coe_eq_zero _).1 ha.symm
    subst acts
    refine ⟨?_,?_⟩
    · intro f hf
      rcases hs.mem_succ hf with h|h
      · exact hI.1 f h
      · rw [hm] at h
        have he : f = frFact (exN m) := Multiset.mem_singleton.1 h
        subst f
        exact pwUniform_triv _ _ (by change "Fr" ∉ pwMaskNames; decide) (by change "Fr" ≠ "Client_0"; decide)
    · intro j u hj
      rcases pwOccurs_snoc_cases tr [] j _ hj with h|⟨_,a,ha,h⟩
      · exact hI.2 j u h
      · have he : a = [] := by simpa using ha.symm
        simp [he] at h

def pwRandEvent (b : String) : Fact := exA "SourceD" false [exN b]
def pwRandSet (tr : List (List Fact)) (b : String) : Prop := ∃ i, pwOccurs tr i (pwRandEvent b)

theorem pwRandEvent_source : ∀ r ∈ thy.protocol, ∀ g ∈ r.acts, g.symbol = ⟨"SourceD",false,1⟩ → r = rule_client_register ∨ r = rule_client_reconstruct_phase2 := by
  intro r hr g hg h
  rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact .inl rfl | exact .inr rfl | (exfalso; exact (show ∀ f ∈ _, f.symbol ≠ ⟨"SourceD",false,1⟩ by decide) g hg h)
  · simp [MD.out] at hg
  · simp [MD.inn] at hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem pwRandEvent_aligned : ∀ W tr ws, Run thy.equations thy.sig thy.protocol W tr ws → ∀ i b, pwOccurs tr i (pwRandEvent b) → ∃ (U V : List Fact) (pre : List (List Fact)) (vs : List Term) (ri : Rule) (acts : List Fact) (σ : Subst), Run thy.equations thy.sig thy.protocol U pre vs ∧ LStep thy.equations thy.sig thy.protocol U ri V ∧ ri.acts = (acts : Multiset Fact) ∧ (∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x) ∧ pwExtends V (pre ++ [acts]) vs W tr ws ∧ ri.EqE thy.equations thy.sig (rule_client_reconstruct_phase2.subst σ) ∧ σ.valuation thy.sig ∧ frFact (exN b) ∈ (rule_client_reconstruct_phase2.subst σ).prems := by
  intro W tr ws hr i b ho
  obtain ⟨U,V,vs,zs,ri,acts,hpre,hs,ha,hact,hFr,hx⟩ := pwAligned_origin_step W tr ws hr i _ ho
  obtain ⟨r,σ,g,hrr,hσ,he,hg,hrel,_⟩ := pwAligned_ground_action_source U ri V acts _ hs ha hact
  have hnf := hs.not_newFresh (fun c hc => by
    obtain ⟨p,hp,hpc⟩ := he.2.2.2.mem hc
    rw [Rule.subst_concs] at hp
    obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.1 hp
    rw [hpc.1,Fact.subst_symbol]
    exact pwNonFresh_concs r hrr f hf)
  have hzs : zs = vs := by
    rcases hFr with ⟨_,h⟩|⟨x,hx,_,_⟩
    · exact h
    · exact (hnf x hx).elim
  subst zs
  have hsrc := pwRandEvent_source r hrr g hg hrel.1.symm
  rcases hsrc with rfl|rfl
  · exfalso
    have hh : ∀ g ∈ rule_client_register.acts, g.symbol = ⟨"SourceD",false,1⟩ → ∃ args, g.args = [.app ⟨"KDF",2⟩ args] := by
      intro g hg hs
      simp only [rule_client_register,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨args,harg⟩ := hh g hg hrel.1.symm
    have hE := hrel.2
    rw [Fact.subst_args,harg] at hE
    exact pwRawFresh_not_hash_key ⟨"KDF",2⟩ _ b (by simp [pwUnconstrained]) ((Forall2.cons_iff _).1 hE).1
  · have hh : ∀ g ∈ rule_client_reconstruct_phase2.acts, g.symbol = ⟨"SourceD",false,1⟩ → ∃ v : Var, g.args = [.var v] ∧ v.sort = .fresh ∧ frFact (.var v) ∈ rule_client_reconstruct_phase2.prems := by
      intro g hg hs
      simp only [rule_client_reconstruct_phase2,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | contradiction | exact ⟨_,rfl,rfl,by decide⟩
    obtain ⟨v,harg,hv,hfr⟩ := hh g hg hrel.1.symm
    have hE := hrel.2
    rw [Fact.subst_args,harg] at hE
    have hV : svrEq (exN b) (σ v) := ((Forall2.cons_iff _).1 hE).1
    obtain ⟨b',hb'⟩ := pwFresh_val σ hσ v hv
    rw [hb'] at hV
    have hval := hb'.trans (congrArg Term.const (pwConst_inj _ _ hV).symm)
    have hM := Multiset.mem_map_of_mem (Fact.subst σ) hfr
    change frFact (σ v) ∈ (rule_client_reconstruct_phase2.subst σ).prems at hM
    rw [hval] at hM
    exact ⟨U,V,tr.take i,vs,ri,acts,σ,hpre,hs,ha,hnf,hx,he,hσ,hM⟩

theorem pwRandSet_private : ∀ W tr ws, Run thy.equations thy.sig thy.protocol W tr ws → (∀ i, ¬ pwOccurs tr i pwPQ) → ∀ b, pwRandSet tr b → pwPrivateRand b W tr := by
  intro W tr ws hr hno b ⟨i,hi⟩
  obtain ⟨U,V,pre,vs,ri,acts,σ,hpre,hs,ha,hnf,hx,he,hσ,hfr⟩ := pwRandEvent_aligned W tr ws hr i b hi
  exact pwPrivateRand_from_phase2 U pre vs ri V acts σ b W tr ws hpre hs ha he hσ hnf hx hfr hno

theorem pwMark_rat_union : ∀ a b c : Rat, (a.abs+b.abs).abs+c.abs = a.abs+(b.abs+c.abs).abs := by
  intro a b c
  have h : ∀ x : Rat, 0 ≤ x.abs := by intro x; exact Rat.abs_nonneg
  rw [Rat.abs_of_nonneg (Rat.add_nonneg (h a) (h b)),Rat.abs_of_nonneg (Rat.add_nonneg (h b) (h c)),Rat.add_assoc]

theorem pwMixScalar_zero : ∀ a b, pwMixScalar a b (0,0) = (0,0) := by
  intro a b; apply Prod.ext <;> simp only [pwMixScalar] <;> grind

theorem pwMarkPair_projection : ∀ a b, pwMarkFst (pwMarkPair a b) = a ∧ pwMarkSnd (pwMarkPair a b) = b := by
  intro a b
  constructor
  · funext i
    change (if (2*i)%2 = 0 then a ((2*i)/2) else b ((2*i)/2)) = a i
    simp
  · funext i
    change (if (2*i+1)%2 = 0 then a ((2*i+1)/2) else b ((2*i+1)/2)) = b i
    have hi : (2*i+1)/2=i := by omega
    have hj : (2*i+1)%2 ≠ 0 := by omega
    rw [if_neg hj,hi]

theorem pwMark_rat_tropical : ∀ a b c : Rat, max a b + c = max (a+c) (b+c) := by
  intro a b c
  simp only [Rat.max_def,Rat.add_le_add_right]
  split <;> rfl

theorem pwMark_rat_max_comm : ∀ a b : Rat, max a b = max b a := by
  intro a b
  simp only [Rat.max_def]
  by_cases h : a ≤ b <;> by_cases h' : b ≤ a <;> simp [h,h'] <;> grind [Rat.le_total, Rat.le_antisymm]

theorem pwMark_rat_max_assoc : ∀ a b c : Rat, max (max a b) c = max a (max b c) := by
  intro a b c
  simp only [Rat.max_def]
  repeat' split <;> grind [Rat.le_total,Rat.le_trans,Rat.le_antisymm]

theorem pwMixLower_sound : ∀ C D E F n e, e ∈ thy.equations → ∀ (ρ : Var → (pwMixModel C D E F n).V), ((pwMixModel C D E F n).eval ρ e.lhs).1 = ((pwMixModel C D E F n).eval ρ e.rhs).1 := by
  intro C D E F n e he ρ
  have h : ∀ i j, pwMixProject i j ((pwMixModel C D E F n).eval ρ e.lhs) = pwMixProject i j ((pwMixModel C D E F n).eval ρ e.rhs) := by
    intro i j
    rw [pwMix_project_eval,pwMix_project_eval]
    exact pwScalarTrack_sat (pwMixConst C D E F i j) e he _
  have p0 := congrArg (fun z : ExCarrier × ExCarrier => z.1) (h false false)
  have p1 := congrArg (fun z : ExCarrier × ExCarrier => z.2) (h false false)
  have p2 := congrArg (fun z : ExCarrier × ExCarrier => z.2) (h false true)
  have p3 := congrArg (fun z : ExCarrier × ExCarrier => z.2) (h true false)
  have p4 := congrArg (fun z : ExCarrier × ExCarrier => z.2) (h true true)
  exact Prod.ext p0 (Prod.ext (Prod.ext p1 p2) (Prod.ext p3 p4))

theorem pwMix_tag_sat : ∀ C D E F n e, e ∈ thy.equations → ∀ (ρ : Var → (pwMixModel C D E F n).V), ((pwMixModel C D E F n).eval ρ e.lhs).2 = ((pwMixModel C D E F n).eval ρ e.rhs).2 := by
  set_option maxHeartbeats 2200000 in
    intro C D E F n e he ρ
    have hone : exPos 0 = 1 := by unfold exPos; split <;> grind
    have tropical (x y z : Rat) : x + max y z = max (x+y) (x+z) := by
      calc
        _ = max y z + x := Rat.add_comm ..
        _ = max (y+x) (z+x) := pwMark_rat_tropical ..
        _ = _ := congrArg₂ max (Rat.add_comm ..) (Rat.add_comm ..)
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
    · exact (pwMarkPair_projection _ _).1
    · exact (pwMarkPair_projection _ _).2
    · exact (pwMarkPair_projection _ _).1
    · funext i
      change pwMarkZip (fun x y => x.abs + y.abs) _ _ = pwMarkZip (fun x y => x.abs + y.abs) _ _
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip] <;> apply Rat.add_comm
    · funext i
      change pwMarkZip (fun x y => x.abs + y.abs) (pwMarkZip (fun x y => x.abs + y.abs) _ _) _ = pwMarkZip (fun x y => x.abs + y.abs) _ (pwMarkZip (fun x y => x.abs + y.abs) _ _)
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip] <;> apply pwMark_rat_union
    · funext i
      change pwMarkZip (· + ·) _ _ = pwMarkZip (· + ·) _ _
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip] <;> apply Rat.add_comm
    · funext i
      change pwMarkZip (· + ·) (pwMarkZip (· + ·) _ _) _ = pwMarkZip (· + ·) _ (pwMarkZip (· + ·) _ _)
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip] <;> apply Rat.add_assoc
    · funext i
      change pwMarkZip (· + ·) _ pwMarkZero = _
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip,pwMarkZero] <;> apply Rat.add_zero
    · funext i
      change pwMarkZip (· + ·) ((ρ ⟨"x.1",.msg⟩).2 i) (pwMarkMap Neg.neg ((ρ ⟨"x.1",.msg⟩).2 i)) = pwMarkZero
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip,pwMarkMap,pwMarkZero] <;> grind
    · funext i
      let a := ρ ⟨"x.1",.msg⟩
      let b := ρ ⟨"x.2",.msg⟩
      let c := ρ ⟨"x.3",.msg⟩
      change (pwMixScalar (exPos (c.1.2.1.1 i)) (exPos (c.1.2.1.2 i)) (pwMixScalar (exPos (b.1.2.1.1 i)) (exPos (b.1.2.1.2 i)) (a.2 i).1),pwMixScalar (exPos (c.1.2.2.1 i)) (exPos (c.1.2.2.2 i)) (pwMixScalar (exPos (b.1.2.2.1 i)) (exPos (b.1.2.2.2 i)) (a.2 i).2)) = _
      rw [pwMixScalar_mult,pwMixScalar_mult]
      have hp (p q : Rat) : exPos (exSigned (exPos p * exPos q)) = exPos p * exPos q := ex_pos_signed (Rat.mul_pos (ex_pos _) (ex_pos _))
      apply Prod.ext <;> (show pwMixScalar _ _ _ = pwMixScalar (exPos (exSigned (_ * _))) (exPos (exSigned (_ * _))) _; rw [hp,hp]; rfl)
    · funext i
      change (pwMixScalar (exPos 0) (exPos 0) _ , pwMixScalar (exPos 0) (exPos 0) _) = _
      rw [hone,pwMixScalar_one,pwMixScalar_one]
    · funext i
      change (pwMixScalar _ _ (0,0),pwMixScalar _ _ (0,0)) = pwMarkZero
      rw [pwMixScalar_zero,pwMixScalar_zero]; rfl
    · rfl
    · funext i
      let a := ρ ⟨"m",.msg⟩
      let b := ρ ⟨"r",.msg⟩
      let c := ρ ⟨"sk",.msg⟩
      change (if 2*i+1 = 0 then (if b.1.2.1.1 0 = b.1.2.1.2 0 then pwMarkCombine [a.2,b.2,c.2] else pwMarkZero) else pwMarkPair a.2 (fun _ => pwMarkZero) (2*i+1)) = a.2 i
      rw [if_neg (show 2*i+1 ≠ 0 by omega)]
      exact congrFun (pwMarkPair_projection _ _).1 i
    · funext i
      change pwMarkZip max _ _ = pwMarkZip max _ _
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip] <;> apply pwMark_rat_max_comm
    · funext i
      change pwMarkZip max (pwMarkZip max _ _) _ = pwMarkZip max _ (pwMarkZip max _ _)
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip] <;> apply pwMark_rat_max_assoc
    · funext i
      change pwMarkZip (· + ·) _ (pwMarkZip max _ _) = pwMarkZip max (pwMarkZip (· + ·) _ _) (pwMarkZip (· + ·) _ _)
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip] <;> apply tropical
    · funext i
      change pwMarkZip (· + ·) _ _ = pwMarkZip (· + ·) _ _
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip] <;> apply Rat.add_comm
    · funext i
      change pwMarkZip (· + ·) (pwMarkZip (· + ·) _ _) _ = pwMarkZip (· + ·) _ (pwMarkZip (· + ·) _ _)
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip] <;> apply Rat.add_assoc
    · funext i
      change pwMarkZip (· + ·) _ pwMarkZero = _
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip,pwMarkZero] <;> apply Rat.add_zero
    · funext i
      change pwMarkZip (· + ·) ((ρ ⟨"x",.msg⟩).2 i) (pwMarkMap Neg.neg ((ρ ⟨"x",.msg⟩).2 i)) = pwMarkZero
      apply Prod.ext <;> apply Prod.ext <;> simp only [pwMarkZip,pwMarkMap,pwMarkZero] <;> grind
    · funext i
      have hp (p q : Rat) : exPos (exSigned (exPos p + exPos q)) = exPos p + exPos q := ex_pos_signed (pwRat_pos_add _ _ (ex_pos _) (Rat.le_of_lt (ex_pos _)))
      apply Prod.ext <;> (show pwMixScalar (exPos (exSigned (_ + _))) (exPos (exSigned (_ + _))) _ = pwMixAdd (pwMixScalar _ _ _) (pwMixScalar _ _ _); rw [hp,hp]; apply pwMixScalar_add)
    · funext i
      apply Prod.ext <;> (show pwMixScalar _ _ (pwMixAdd _ _) = pwMixAdd (pwMixScalar _ _ _) (pwMixScalar _ _ _); apply pwMixScalar_padd)

def pwMixRead (C D E F : Const → ExCarrier) (n : String) (t : Term) : pwMixValue :=
  (pwMixModel C D E F n).eval (fun _ => ((fun _ => 0,((fun _ => 0,fun _ => 0),(fun _ => 0,fun _ => 0))),fun _ => pwMarkZero)) t

def pwMarkDark (a : pwMarkVec) : Prop := ∀ i, pwMarkNoTag (a i)

noncomputable def pwRandVals (tr : List (List Fact)) : Const → ExCarrier := by
  classical
  exact fun c _ => match c with
  | .fresh b => if pwRandSet tr b then 1 else 0
  | _ => 0

abbrev pwWideValue := pwMixValue × (ExCarrier × ExCarrier)

def pwWideFn (f : FunctionSymbol) (xs : List pwWideValue) : pwWideValue :=
  let ys := xs.map Prod.fst
  let mz := ((exMFn' f (ys.map fun z => z.1.1), pwMixLowFn f ys),pwMixTagFn f ys)
  let modtag := match xs with
    | [_,b,_] => if f.name = "revealSign" ∧ b.2.1 0 ≠ b.2.2 0 then
                    fun i => if i = 0 then pwMarkZero else mz.2 i
                  else mz.2
    | _ => mz.2
  ((mz.1,modtag), (exMFn' f (xs.map fun v => v.2.1),exMFn' f (xs.map fun v => v.2.2)))

def pwWideModel (C D E F R : Const → ExCarrier) (n : String) : Model :=
  ⟨pwWideValue, fun c => ((pwMixModel C D E F n).const c,(fun _ => 0,R c)), pwWideFn⟩

def pwWideRead (C D E F R : Const → ExCarrier) (n : String) (t : Term) : pwWideValue :=
  (pwWideModel C D E F R n).eval (fun _ => (((fun _ => 0,((fun _ => 0,fun _ => 0),(fun _ => 0,fun _ => 0))),fun _ => pwMarkZero),(fun _ => 0,fun _ => 0))) t

theorem pwMix_full_sat : ∀ C D E F n, (pwMixModel C D E F n).Satisfies thy.equations := by
  intro C D E F n e he ρ
  exact Prod.ext (pwMixLower_sound C D E F n e he ρ) (pwMix_tag_sat C D E F n e he ρ)

def pwWideProject (k : Bool) (z : pwWideValue) : ExCarrier := if k then z.2.2 else z.2.1

def pwWideC (R : Const → ExCarrier) (k : Bool) : Const → ExCarrier := if k then R else fun _ _ => 0

noncomputable def pwRegMixModel (tr full : List (List Fact)) (n b : String) : Model :=
  pwWideModel (pwMaskVal b false) (pwBlindVals full (pwMaskVal b false)) (pwMaskVal b true) (pwBlindVals full (pwMaskVal b true)) (pwRandVals tr) n

noncomputable def pwRegMixVal (tr full : List (List Fact)) (n b : String) (t : Term) : pwWideValue :=
  pwWideRead (pwMaskVal b false) (pwBlindVals full (pwMaskVal b false)) (pwMaskVal b true) (pwBlindVals full (pwMaskVal b true)) (pwRandVals tr) n t

theorem pwWide_project_eval : ∀ C D E F R n k (ρ : Var → (pwWideModel C D E F R n).V) t, pwWideProject k ((pwWideModel C D E F R n).eval ρ t) = (Model.mk ExCarrier (pwWideC R k) exMFn').eval (fun v => pwWideProject k (ρ v)) t := by
  intro C D E F R n k ρ t
  let M := pwWideModel C D E F R n
  let N := Model.mk ExCarrier (pwWideC R k) exMFn'
  let P := pwWideProject k
  have h : ∀ f (xs : List pwWideValue), P (M.fn f xs) = N.fn f (xs.map P) := by
    intro f xs
    cases k <;> rfl
  refine Term.rec (motive_1 := fun t => P (M.eval ρ t) = N.eval (P ∘ ρ) t) (motive_2 := fun ts => (M.evalList ρ ts).map P = N.evalList (P ∘ ρ) ts) ?_ ?_ ?_ ?_ ?_ t
  · intro c; cases k <;> rfl
  · intro v; rfl
  · intro f ts ih
    exact (h f _).trans (congrArg (N.fn f) ih)
  · rfl
  · intro a as ha hs; exact congrArg₂ List.cons ha hs

theorem pwWide_lower_eval : ∀ C D E F R n i j (ρ : Var → (pwWideModel C D E F R n).V) t, pwMixProject i j ((pwWideModel C D E F R n).eval ρ t).1 = (pwScalarTrackModel (pwMixConst C D E F i j)).eval (fun v => pwMixProject i j (ρ v).1) t := by
  intro C D E F R n i j ρ t
  let M := pwWideModel C D E F R n
  let N := pwScalarTrackModel (pwMixConst C D E F i j)
  let P := fun z : pwWideValue => pwMixProject i j z.1
  have h : ∀ f (xs : List pwWideValue), P (M.fn f xs) = N.fn f (xs.map P) := by
    intro f xs
    cases i <;> cases j <;> apply Prod.ext
    all_goals simp [P,M,N,pwWideModel,pwWideFn,pwMixProject,pwScalarTrackModel,pwScalarTrackFn,pwMixLowFn,List.map_map,Function.comp_def]
  refine Term.rec (motive_1 := fun t => P (M.eval ρ t) = N.eval (P ∘ ρ) t) (motive_2 := fun ts => (M.evalList ρ ts).map P = N.evalList (P ∘ ρ) ts) ?_ ?_ ?_ ?_ ?_ t
  · intro c; cases i <;> cases j <;> rfl
  · intro v; rfl
  · intro f ts ih; exact (h f _).trans (congrArg (N.fn f) ih)
  · rfl
  · intro a as ha hs; exact congrArg₂ List.cons ha hs

theorem pwWide_sat : ∀ C D E F R n, (pwWideModel C D E F R n).Satisfies thy.equations := by
  set_option maxHeartbeats 2000000 in
    intro C D E F R n e he ρ
    have hm := pwMix_full_sat C D E F n e he (fun v => (ρ v).1)
    have hl := pwModel_reconst (fun _ _ => 0) e he (fun v => (ρ v).2.1)
    have hr := pwModel_reconst R e he (fun v => (ρ v).2.2)
    apply Prod.ext
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
      rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
      all_goals first | exact hm | rfl | skip
      apply Prod.ext
      · rfl
      · funext i
        let a : pwWideValue := ρ ⟨"m",.msg⟩
        let b : pwWideValue := ρ ⟨"r",.msg⟩
        let c : pwWideValue := ρ ⟨"sk",.msg⟩
        change (if ("revealSign" = "revealSign" ∧ b.2.1 0 ≠ b.2.2 0) then (fun i => if i = 0 then pwMarkZero else pwMixTagFn ⟨"revealSign",3⟩ [a.1,b.1,c.1] i) else pwMixTagFn ⟨"revealSign",3⟩ [a.1,b.1,c.1]) (2*i+1) = a.1.2 i
        have hn : 2*i+1 ≠ 0 := by omega
        have ht : pwMixTagFn ⟨"revealSign",3⟩ [a.1,b.1,c.1] (2*i+1) = a.1.2 i := congrFun (congrArg (fun z : pwMixValue => z.2) hm) i
        split
        · change (if 2*i+1 = 0 then pwMarkZero else pwMixTagFn ⟨"revealSign",3⟩ [a.1,b.1,c.1] (2*i+1)) = a.1.2 i
          rw [if_neg hn]; exact ht
        · exact ht
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
      rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> exact Prod.ext hl hr

noncomputable def pwRegMixDark (tr full : List (List Fact)) (n b : String) (t : Term) : Prop := pwMarkDark (pwRegMixVal tr full n b t).1.2

def pwMarkEqWorlds (a : pwMarkVec) : Prop := ∀ i, (a i).1 = (a i).2

def pwMixLowAll (z : pwWideValue) : Prop := z.1.1.2.1.1 = z.1.1.2.1.2 ∧ z.1.1.2.1.1 = z.1.1.2.2.1 ∧ z.1.1.2.1.1 = z.1.1.2.2.2

def pwMixBalanced (z : pwWideValue) : Prop := pwMixLowAll z ∧ pwMarkEqWorlds z.1.2 ∧ z.2.1 = z.2.2

theorem pwRegMix_Eq : ∀ tr full n b t u, svrEq t u → pwRegMixVal tr full n b t = pwRegMixVal tr full n b u := by
  intro tr full n b t u h
  exact Model.eval_sound (pwWide_sat _ _ _ _ _ _) _ h

theorem pwMarkCombine_positive : ∀ xs, (∀ a ∈ xs, pwMarkSame (a 0)) → ∀ a ∈ xs, pwMarkGood (a 0) → pwMarkGood (pwMarkCombine xs) := by
  intro xs h a ha hg
  have hh : xs.all (fun a => decide ((a 0).1.1 = (a 0).2.1)) = true := List.all_eq_true.2 (fun a ha => decide_eq_true (h a ha))
  have h1 : xs.any (fun a => decide ((a 0).1.1 ≠ 0)) = true := List.any_eq_true.2 ⟨a,ha,decide_eq_true (Rat.ne_of_gt hg.2)⟩
  have h2 : xs.any (fun a => decide ((a 0).2.1 ≠ 0)) = true := List.any_eq_true.2 ⟨a,ha,decide_eq_true (hg.1 ▸ Rat.ne_of_gt hg.2)⟩
  unfold pwMarkCombine
  rw [hh,h1,h2]
  exact ⟨rfl,by decide⟩

theorem pwMarkCombine_dark : ∀ xs, (∀ a ∈ xs, pwMarkNoTag (a 0)) → pwMarkCombine xs = pwMarkZero := by
  intro xs h
  unfold pwMarkCombine
  split <;> simp [pwMarkZero]
  exact ⟨fun a ha => (h a ha).1,fun a ha => (h a ha).2⟩

theorem pwWide_dark_fn : ∀ f xs, (∀ a ∈ xs, pwMarkDark a.1.2) → (∀ a ∈ xs, a.1.1.2.1.1 = a.1.1.2.1.2 ∧ a.1.1.2.2.1 = a.1.1.2.2.2) → pwMarkDark (pwWideFn f xs).1.2 := by
  intro f xs h H
  have hz : pwMarkDark (fun _ => pwMarkZero) := fun _ => ⟨rfl,rfl⟩
  have hpair : ∀ a b, pwMarkDark a → pwMarkDark b → pwMarkDark (pwMarkPair a b) := by
    intro a b ha hb i
    cases i with
    | zero => change pwMarkNoTag (pwMarkCombine [a,b]); rw [pwMarkCombine_dark _ (by intro c hc; simp only [List.mem_cons,List.not_mem_nil,or_false] at hc; rcases hc with rfl|rfl; exact ha 0; exact hb 0)]; exact hz 0
    | succ i => change pwMarkNoTag (if i%2=0 then a (i/2) else b (i/2)); split; exact ha _; exact hb _
  have hc : pwMarkCombine (xs.map fun z => z.1.2) = pwMarkZero := by
    apply pwMarkCombine_dark
    intro a ha; obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ha; exact h u hu 0
  cases xs with
  | nil =>
    simp [pwWideFn,pwMixTagFn]
    split <;> exact hz
  | cons a xs =>
    have ha := h a (by simp)
    cases xs with
    | nil =>
      simp only [pwWideFn,pwMixTagFn,List.map_cons,List.map_nil,Prod.fst,Prod.snd,List.map_map,Function.comp_def] at hc ⊢
      rw [hc]
      repeat' split
      all_goals first | exact hz | exact fun i => ha _ | (intro i; have hh := ha i; simp [pwMarkNoTag,pwMarkMap] at hh ⊢; rw [hh.1,hh.2]; exact ⟨Rat.neg_zero,Rat.neg_zero⟩)
    | cons b xs =>
      have hb := h b (by simp)
      have hB := H b (by simp)
      cases xs with
      | nil =>
        simp only [pwWideFn,pwMixTagFn,List.map_cons,List.map_nil,Prod.fst,Prod.snd,List.map_map,Function.comp_def] at hc ⊢
        rw [hc]
        repeat' split
        all_goals first | exact hz | exact hpair _ _ ha hb | exact fun i => ha _ | skip
        · intro i
          have h1 := congrFun hB.1 i
          have h2 := congrFun hB.2 i
          unfold pwMarkNoTag
          dsimp only
          rw [← h1,← h2,pwMixScalar_common,pwMixScalar_common,(ha i).1,(ha i).2,Rat.mul_zero,Rat.mul_zero]
          exact ⟨rfl,rfl⟩
        all_goals intro i; have h1 := ha i; have h2 := hb i; simp only [pwMarkNoTag] at h1 h2 ⊢; simp [pwMarkZip,h1.1,h1.2,h2.1,h2.2,Rat.max_def,Rat.abs_of_nonneg,Rat.add_zero]
      | cons c xs =>
        cases xs with
        | nil =>
          have hz' : pwMarkDark (pwMarkPair a.1.2 (fun _ => pwMarkZero)) := hpair _ _ ha hz
          simp only [pwWideFn,pwMixTagFn,List.map_cons,List.map_nil,Prod.fst,Prod.snd] at hc ⊢
          rw [hc]
          intro i
          by_cases hsig : f.name = "revealSign"
          · by_cases hi : i = 0 <;> by_cases he : b.2.1 0 = b.2.2 0 <;> by_cases he' : b.1.1.2.1.1 0 = b.1.1.2.1.2 0 <;> simp [hsig,hi,he,he'] <;> first | exact hz i | exact hz 0 | exact hz' i
          · simpa [hsig] using hz i
        | cons d xs =>
          simp only [pwWideFn,pwMixTagFn,List.map_cons,List.map_nil,Prod.fst,Prod.snd,List.map_map,Function.comp_def] at hc ⊢
          rw [hc]
          split <;> exact hz

def pwMixBlindsEqual (z : pwWideValue) : Prop := z.1.1.2.1.1 = z.1.1.2.1.2 ∧ z.1.1.2.2.1 = z.1.1.2.2.2

def pwRegMixClean (tr full : List (List Fact)) (n b : String) (t : Term) : Prop := pwMixBlindsEqual (pwRegMixVal tr full n b t) ∧ pwRegMixDark tr full n b t

def pwMixTopBalanced (z : pwWideValue) : Prop := pwMixLowAll z ∧ pwMarkSame (z.1.2 0) ∧ z.2.1 = z.2.2

theorem pwRegMix_clean_app : ∀ tr full n b fn xs, (∀ a ∈ xs, pwRegMixClean tr full n b a) → pwRegMixClean tr full n b (.app fn xs) := by
  intro tr full n b fn xs h
  let val := pwRegMixVal tr full n b
  have project : ∀ i j t, pwMixProject i j (val t).1 = pwScalarTrackEval (pwMixConst (pwMaskVal b false) (pwBlindVals full (pwMaskVal b false)) (pwMaskVal b true) (pwBlindVals full (pwMaskVal b true)) i j) t := by
    intro i j t
    have h := pwWide_lower_eval (pwMaskVal b false) (pwBlindVals full (pwMaskVal b false)) (pwMaskVal b true) (pwBlindVals full (pwMaskVal b true)) (pwRandVals tr) n i j (fun _ => (((fun _ => 0,((fun _ => 0,fun _ => 0),(fun _ => 0,fun _ => 0))),fun _ => pwMarkZero),(fun _ => 0,fun _ => 0))) t
    cases i <;> cases j <;> exact h
  have e := fun i j t => congrArg (fun x : ExCarrier × ExCarrier => x.2) (project i j t)
  have app : val (.app fn xs) = pwWideFn fn (xs.map val) := Model.eval_app (pwRegMixModel tr full n b) _ fn xs
  constructor
  · constructor
    · have H : pwBlindClean full (pwMaskVal b false) (.app fn xs) := by
        apply (pwBlindClean_ready _ _).1.2.1
        intro a ha
        exact (e false false a).symm.trans ((h a ha).1.1.trans (e false true a))
      exact (e false false _).trans (H.trans (e false true _).symm)
    · have H : pwBlindClean full (pwMaskVal b true) (.app fn xs) := by
        apply (pwBlindClean_ready _ _).1.2.1
        intro a ha
        exact (e true false a).symm.trans ((h a ha).1.2.trans (e true true a))
      exact (e true false _).trans (H.trans (e true true _).symm)
  · change pwMarkDark (val (.app fn xs)).1.2
    rw [app]
    apply pwWide_dark_fn
    · intro a ha; obtain ⟨q,hq,rfl⟩ := List.mem_map.1 ha; exact (h q hq).2
    · intro a ha; obtain ⟨q,hq,rfl⟩ := List.mem_map.1 ha; exact (h q hq).1

theorem pwRegMix_lower_equal : ∀ tr full n b t i j, pwMixProject i j (pwRegMixVal tr full n b t).1 = pwScalarTrackEval (pwMixConst (pwMaskVal b false) (pwBlindVals full (pwMaskVal b false)) (pwMaskVal b true) (pwBlindVals full (pwMaskVal b true)) i j) t := by
  intro tr full n b t i j
  have h := pwWide_lower_eval (pwMaskVal b false) (pwBlindVals full (pwMaskVal b false)) (pwMaskVal b true) (pwBlindVals full (pwMaskVal b true)) (pwRandVals tr) n i j (fun _ => (((fun _ => 0,((fun _ => 0,fun _ => 0),(fun _ => 0,fun _ => 0))),fun _ => pwMarkZero),(fun _ => 0,fun _ => 0))) t
  cases i <;> cases j <;> exact h

theorem pwRegMix_exp_clean_aux : ∀ tr full n b u v, pwRegMixClean tr full n b u → pwBlindClean full (pwMaskVal b false) v → pwBlindClean full (pwMaskVal b true) v → pwRegMixClean tr full n b (exBin "exp" u v) := by
  intro tr full n b u v hu h1 h2
  have e := fun (i j : Bool) t => congrArg (fun x : ExCarrier × ExCarrier => x.2) (pwRegMix_lower_equal tr full n b t i j)
  have a : pwBlindClean full (pwMaskVal b false) u := (e false false _).symm.trans (hu.1.1.trans (e false true _))
  have c : pwBlindClean full (pwMaskVal b true) u := (e true false _).symm.trans (hu.1.2.trans (e true true _))
  have A := (pwBlindClean_ready full (pwMaskVal b false)).2.2 u v a
  have C := (pwBlindClean_ready full (pwMaskVal b true)).2.2 u v c
  refine ⟨⟨(e false false _).trans (A.trans (e false true _).symm),(e true false _).trans (C.trans (e true true _).symm)⟩,?_⟩
  intro i
  let au := pwRegMixVal tr full n b u
  let av := pwRegMixVal tr full n b v
  have hf : av.1.1.2.1.1 = av.1.1.2.1.2 := (e false false _).trans (h1.trans (e false true _).symm)
  have ht : av.1.1.2.2.1 = av.1.1.2.2.2 := (e true false _).trans (h2.trans (e true true _).symm)
  change pwMarkNoTag (pwMixScalar (exPos (av.1.1.2.1.1 i)) (exPos (av.1.1.2.1.2 i)) (au.1.2 i).1,pwMixScalar (exPos (av.1.1.2.2.1 i)) (exPos (av.1.1.2.2.2 i)) (au.1.2 i).2)
  unfold pwMarkNoTag
  dsimp only
  rw [← hf,← ht,pwMixScalar_common,pwMixScalar_common,(hu.2 i).1,(hu.2 i).2,Rat.mul_zero,Rat.mul_zero]
  exact ⟨rfl,rfl⟩

theorem pwRegMix_clean_ready : ∀ tr full n b, pwUniformReady (pwRegMixClean tr full n b) := by
  intro tr full n b
  refine ⟨?_,pwRegMix_clean_app tr full n b,?_⟩
  · intro a c he
    change (pwMixBlindsEqual _ ∧ pwMarkDark _) ↔ (pwMixBlindsEqual _ ∧ pwMarkDark _)
    rw [pwRegMix_Eq _ _ _ _ _ _ he]
  · intro a c h
    let p := exBin "pair" a c
    have scale : ∀ C D, pwScalarMask C D p → pwScalarMask C D a ∧ pwScalarMask C D c := fun C D => (pwScalarMask_pair_iff C D a c).1
    have e := fun (i j : Bool) t => congrArg (fun x : ExCarrier × ExCarrier => x.2) (pwRegMix_lower_equal tr full n b t i j)
    have H1 := scale (pwMaskVal b false) (pwBlindVals full (pwMaskVal b false)) ((e false false p).symm.trans (h.1.1.trans (e false true p)))
    have H2 := scale (pwMaskVal b true) (pwBlindVals full (pwMaskVal b true)) ((e true false p).symm.trans (h.1.2.trans (e true true p)))
    have d : pwMarkDark (pwMarkPair (pwRegMixVal tr full n b a).1.2 (pwRegMixVal tr full n b c).1.2) := h.2
    have hpa := (pwMarkPair_projection (pwRegMixVal tr full n b a).1.2 (pwRegMixVal tr full n b c).1.2)
    refine ⟨⟨⟨(e false false a).trans (H1.1.trans (e false true a).symm),(e true false a).trans (H2.1.trans (e true true a).symm)⟩,?_⟩,⟨⟨(e false false c).trans (H1.2.trans (e false true c).symm),(e true false c).trans (H2.2.trans (e true true c).symm)⟩,?_⟩⟩
    · intro i; exact (congrFun hpa.1 i) ▸ d (2*i+1)
    · intro i; exact (congrFun hpa.2 i) ▸ d (2*i+2)

def pwSignShapeFn (f : FunctionSymbol) (xs : List ExCarrier) : ExCarrier :=
  if f = ⟨"revealSign",3⟩ then
    match xs with
    | [a,b,c] => fun i => if i = 0 then 1 else pwTaggedPair a (pwTaggedPair b c) i
    | _ => pwTagGuardFn f xs
  else pwTagGuardFn f xs

def pwSignShapeModel : Model := ⟨ExCarrier,fun _ _ => 0,pwSignShapeFn⟩
def pwSignShapeVal (t : Term) : ExCarrier := pwSignShapeModel.eval (fun _ _ => 0) t

def pwRegMixGuess (tr full : List (List Fact)) (n b : String) (u : Term) : Prop :=
  pwMarkGood ((pwRegMixVal tr full n b u).1.2 0) ∨ 0 < pwSignShapeVal u 0

theorem pwRegMix_app_eval : ∀ tr full n b f xs, pwRegMixVal tr full n b (.app f xs) = pwWideFn f (xs.map (pwRegMixVal tr full n b)) := by
  intro tr full n b f xs
  exact Model.eval_app (pwRegMixModel tr full n b) _ f xs

theorem pwSignShape_fn_positive : ∀ f (xs : List ExCarrier) x, f ∈ pwGuessConstructors → x ∈ xs → 0 < x 0 → 0 < pwSignShapeFn f xs 0 := by
  intro f xs x hf hx hp
  have H := pwTagGuard_fn_positive f xs x hf hx hp
  unfold pwSignShapeFn
  split
  · cases xs with
    | nil => simp at hx
    | cons a xs =>
      cases xs with
      | nil => exact H
      | cons b xs =>
        cases xs with
        | nil => exact H
        | cons c xs =>
          cases xs with
          | nil => exact (by decide : (0:Rat)<1)
          | cons d xs => exact H
  · exact H

theorem pwSignShape_app_eval : ∀ f xs, pwSignShapeVal (.app f xs) = pwSignShapeFn f (xs.map pwSignShapeVal) := by
  intro f xs
  exact Model.eval_app pwSignShapeModel _ f xs

theorem pwRegMix_blinds_of_clean : ∀ tr full n b t, pwBlindClean full (pwMaskVal b false) t → pwBlindClean full (pwMaskVal b true) t → pwMixBlindsEqual (pwRegMixVal tr full n b t) := by
  intro tr full n b t hf ht
  have e := fun (i j : Bool) => congrArg (fun x : ExCarrier × ExCarrier => x.2) (pwRegMix_lower_equal tr full n b t i j)
  exact ⟨(e false false).trans (hf.trans (e false true).symm),(e true false).trans (ht.trans (e true true).symm)⟩

theorem pwRegMix_clean_const : ∀ tr full n b c, c ≠ .fresh n → (∀ m, c = .fresh m → ¬ pwBlindSet full m) → pwRegMixClean tr full n b (.const c) := by
  intro tr full n b c hn hb
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (pwBlindClean_ready full (pwMaskVal b false)).2.1 c hb
  · exact (pwBlindClean_ready full (pwMaskVal b true)).2.1 c hb
  · intro i
    change pwMarkNoTag (if c = .fresh n then pwMarkOne else pwMarkZero)
    rw [if_neg hn]
    exact ⟨rfl,rfl⟩

theorem pwSignShape_sat : pwSignShapeModel.Satisfies thy.equations := by
  intro e he ρ
  have h := pwTagGuard_sat "" e he ρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst e
  all_goals first | exact h | rfl

theorem pwRegMix_const_tag : ∀ tr full n b c, (pwRegMixVal tr full n b (.const c)).1.2 = fun _ => if c = .fresh n then pwMarkOne else pwMarkZero := by
  intros; rfl

theorem pwRegMix_const_blind_amp : ∀ tr full n b v, pwBlindSet full v → ¬ pwBlindSet full b → ∀ i, let z := pwRegMixVal tr full n b (exN v); exPos (z.1.1.2.1.1 i) = 1 ∧ exPos (z.1.1.2.1.2 i) = 2 ∧ exPos (z.1.1.2.2.1 i) = 1 ∧ exPos (z.1.1.2.2.2 i) = 2 := by
  intro tr full n b v hv hb i
  have hn : v ≠ b := fun h => hb (h ▸ hv)
  change exPos (pwMaskVal b false (.fresh v) i) = 1 ∧ exPos (pwBlindVals full (pwMaskVal b false) (.fresh v) i) = 2 ∧ exPos (pwMaskVal b true (.fresh v) i) = 1 ∧ exPos (pwBlindVals full (pwMaskVal b true) (.fresh v) i) = 2
  simp [pwMaskVal,pwBlindVals,hv,hn,exPos]
  all_goals grind

theorem pwRegMix_hash_fresh_tag : ∀ tr full n b p, (pwRegMixVal tr full n b (exUn "h" (exN p))).1.2 = fun _ => if p = n then pwMarkOne else pwMarkZero := by
  intro tr full n b p
  let val := pwRegMixVal tr full n b
  change (fun _ : Nat => pwMarkCombine [(val (exN p)).1.2]) = _
  by_cases hp : p = n
  · subst p
    have h : (val (exN n)).1.2 = (fun _ => pwMarkOne) := by rw [show (val (exN n)).1.2 = _ from pwRegMix_const_tag tr full n b (.fresh n)]; simp
    rw [h,if_pos rfl]
    rfl
  · have h : (val (exN p)).1.2 = (fun _ => pwMarkZero) := by rw [show (val (exN p)).1.2 = _ from pwRegMix_const_tag tr full n b (.fresh p)]; simp [hp]
    rw [h,if_neg hp]
    rfl

theorem pwRegMix_blinded_clean : ∀ tr full n b p v, pwBlindSet full v → ¬ pwBlindSet full b → pwRegMixClean tr full n b (exBin "exp" (exUn "h" (exN p)) (exN v)) := by
  intro tr full n b p v hv hb
  let z := exBin "exp" (exUn "h" (exN p)) (exN v)
  refine ⟨pwRegMix_blinds_of_clean tr full n b z (pwScalarMask_blind_point _ _ _ _) (pwScalarMask_blind_point _ _ _ _),?_⟩
  intro i
  obtain ⟨h1,h2,h3,h4⟩ := pwRegMix_const_blind_amp tr full n b v hv hb i
  let a := pwRegMixVal tr full n b (exUn "h" (exN p))
  let x := pwRegMixVal tr full n b (exN v)
  change pwMarkNoTag (pwMixScalar (exPos (x.1.1.2.1.1 i)) (exPos (x.1.1.2.1.2 i)) (a.1.2 i).1,pwMixScalar (exPos (x.1.1.2.2.1 i)) (exPos (x.1.1.2.2.2 i)) (a.1.2 i).2)
  change exPos (x.1.1.2.1.1 i) = _ at h1
  change exPos (x.1.1.2.1.2 i) = _ at h2
  change exPos (x.1.1.2.2.1 i) = _ at h3
  change exPos (x.1.1.2.2.2 i) = _ at h4
  rw [h1,h2,h3,h4]
  have ht := congrFun (pwRegMix_hash_fresh_tag tr full n b p) i
  change a.1.2 i = _ at ht
  rw [ht]
  split
  · exact ⟨by change (pwMixScalar 1 2 (1,0)).1 = 0; grind [pwMixScalar],by change (pwMixScalar 1 2 (1,0)).1 = 0; grind [pwMixScalar]⟩
  · rw [show (pwMarkZero).1 = ((0,0) : Rat × Rat) from rfl,show (pwMarkZero).2 = ((0,0) : Rat × Rat) from rfl,pwMixScalar_zero]
    exact ⟨rfl,rfl⟩

theorem pwRegMix_clean_pub : ∀ tr full n b (σ : Subst) v, σ.valuation thy.sig → v.sort = .pub → pwRegMixClean tr full n b (σ v) := by
  intro tr full n b σ v hσ hv
  obtain ⟨a,ha⟩ := pwPub_val σ hσ v hv
  rw [ha]
  exact pwRegMix_clean_const tr full n b _ (by intro h; cases h) (by intro m h; cases h)

theorem pwRegMix_noblind_human_const : ∀ S tr ns T full ms, Run thy.equations thy.sig thy.protocol S tr ns → pwExtends S tr ns T full ms → ∀ b, pwBlindSet full b → ¬ ∃ j, pwOccurs tr j (pwHuman (exN b)) := by
  intro S tr ns T full ms hr he b ⟨i,hi⟩ ⟨j,hj⟩
  exact pwBlind_name_not_human S tr ns T full ms hr he b i hi j hj

theorem pwRegAuth_fact : ∀ (σ : Subst), ∃ g ∈ rule_client_register.acts, g.subst σ = exA "Secret" false [σ ⟨"pw",.fresh⟩,exP "kauth",pwRegAuth σ] := by
  intro σ
  let p := Subst.ofList []
  refine ⟨exA "Secret" false [.var ⟨"pw",.fresh⟩,exP "kauth",pwRegAuth (fun v => .var v)],by decide,rfl⟩

theorem pwUniform_server_cases_both : ∀ P (r : Rule) (σ : Subst), pwUniformReady P → (r = rule_server_register ∨ r = rule_server_reconstruct_phase1 ∨ r = rule_server_reconstruct_phase2) → (∀ c d, P c → P d → P (exBin "exp" c d)) → pwUniformPrem P r σ → pwUniformConc P r σ := by
  intro P r σ hReady hcase hexp hp
  have harg := pwUniform_prem_args P r σ hp
  have hpairs := pwUniform_pair P hReady
  rcases hcase with rfl|rfl|rfl
  · let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"cid",.pub⟩) (exBin "pair" (.var ⟨"koprf_share",.msg⟩) (exBin "pair" (.var ⟨"s_enc_share",.msg⟩) (.var ⟨"kvfy",.msg⟩)))]
    have hp' : p ∈ rule_server_register.prems := by decide
    have hs := harg p hp' (by change "SCIn" ∈ pwMaskNames; decide)
    have h3 := hs (p.args[2]'(by decide)) (by decide)
    have h0 := hs (p.args[1]'(by decide)) (by decide)
    obtain ⟨h1,hr⟩ := (hpairs _ _).1 h3
    obtain ⟨h2,hr⟩ := (hpairs _ _).1 hr
    obtain ⟨h3,h4⟩ := (hpairs _ _).1 hr
    intro g hg
    simp [rule_server_register] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> assumption
  · let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"cid",.pub⟩) (.var ⟨"bhpw",.msg⟩)]
    let q := exA "Server_1" true [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"koprf_share",.msg⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩]
    have s := harg p (by decide) (by change "SCIn" ∈ pwMaskNames; decide)
    have v := harg q (by decide) (by change "Server_1" ∈ pwMaskNames; decide)
    have hclient := s (.var ⟨"client",.pub⟩) (by decide)
    have hb := ((hpairs _ _).1 (s (p.args[2]'(by decide)) (by decide))).2
    have hz := hexp _ (σ ⟨"koprf_share",.msg⟩) hb (v (.var ⟨"koprf_share",.msg⟩) (by decide))
    intro g hg
    simp [rule_server_reconstruct_phase1] at hg
    rcases hg with rfl|rfl
    all_goals apply pwUniform_members_inst P σ _ _ (by decide); intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    · rcases ha with rfl|rfl|rfl
      · exact v _ (by decide)
      · exact hclient
      · exact hz
    · rcases ha with rfl|rfl|rfl|rfl|rfl
      all_goals first | exact hb | exact v _ (by decide)
  · let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"sig",.msg⟩) (.var ⟨"R",.msg⟩)]
    let q := exA "Server_2" false [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩,.var ⟨"bhpw",.msg⟩]
    have s := harg p (by decide) (by change "SCIn" ∈ pwMaskNames; decide)
    have v := harg q (by decide) (by change "Server_2" ∈ pwMaskNames; decide)
    intro g hg
    simp [rule_server_reconstruct_phase2] at hg; subst g
    apply pwUniform_members_inst P σ _ _ (by decide)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact v _ (by decide)
    · exact s _ (by decide)
    · exact v _ (by decide)

theorem pwRegAuth_unique_at : ∀ W tr ws, Run thy.equations thy.sig thy.protocol W tr ws → ∀ i n u v, pwOccurs tr i (exA "Secret" false [exN n,exP "kauth",u]) → pwOccurs tr i (exA "Secret" false [exN n,exP "kauth",v]) → svrEq u v := by
  intro W tr ws hr i n u v hu hv
  obtain ⟨U,V,vs,zs,ri,acts,hpre,hs,ha,hact,hFr,hx⟩ := pwAligned_origin_step W tr ws hr i _ hu
  have hv' : pwOccurs [acts] 0 (exA "Secret" false [exN n,exP "kauth",v]) := by
    obtain ⟨suf,he⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hx
    let p := tr.take i
    have hi := pwOccurs_strict_bound _ _ _ hu
    have hlen : p.length = i := by simp [p,List.length_take,Nat.min_eq_left (Nat.le_of_lt hi)]
    have hv'' : pwOccurs (p ++ [acts] ++ suf) p.length (exA "Secret" false [exN n,exP "kauth",v]) := by
      rw [hlen,← he]; exact hv
    have ho := (pwOccurs_append_left (p ++ [acts]) suf p.length _ (by simp)).1 hv''
    exact (pwOccurs_snoc_cases _ _ _ _ ho).resolve_left (fun h => Nat.lt_irrefl _ (pwOccurs_strict_bound _ _ _ h)) |>.2
  obtain ⟨r,σ,g,hr',hσ,he,hg,hfu,_⟩ := pwAligned_ground_action_source U ri V acts _ hs ha hact
  have rr := pwSecret_source r hr' g hg hfu.1.symm
  subst r
  have tag : ∀ f ∈ rule_client_register.acts, ∀ x, Fact.EqE thy.equations thy.sig (exA "Secret" false [exN n,exP "kauth",x]) (f.subst σ) → svrEq x (pwRegAuth σ) := by
    intro f hf x h
    obtain ⟨a,k,t,hargs,ha,ht,hk⟩ := pwSecret_labels f hf h.1.symm
    have hargs' := h.2
    rw [Fact.subst_args,hargs] at hargs'
    have hk' : svrEq (exP "kauth") (k.subst σ) := ((Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 hargs').2).1
    obtain ⟨s,rfl⟩ := hk
    have hks : s = "kauth" := by have h := pwConst_inj (.pub "kauth") (.pub s) hk'; injection h with hn; exact hn.symm
    subst s
    have sh : ∀ f ∈ rule_client_register.acts, f.symbol = ⟨"Secret",false,3⟩ → f.args[1]? = some (exP "kauth") → f.args[2]? = some (pwRegAuth (fun v => .var v)) := by
      intro f hf hs hk
      simp only [rule_client_register,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | contradiction | rfl
    have ht' := sh f hf h.1.symm (by rw [hargs]; rfl)
    rw [hargs] at ht'
    have e : t = pwRegAuth (fun v => .var v) := Option.some.inj ht'
    have he' : svrEq x (t.subst σ) := ((Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 hargs').2).2).1
    rw [e] at he'
    exact he'
  obtain ⟨g',hg',hv''⟩ := pwAction_fixed_instance ri _ σ acts _ he ha hv'
  exact (tag g hg u hfu).trans (tag g' hg' v hv'').symm

theorem pwRegMix_challenge_clean : ∀ tr full n b c s p v, pwRegMixClean tr full n b c → pwRegMixClean tr full n b s → pwBlindSet full v → ¬ pwBlindSet full b → pwRegMixClean tr full n b (pwChallengeTerm c s (exN p) (exN v)) := by
  intro tr full n b c s p v hc hs hv hb
  let P := pwRegMixClean tr full n b
  have ready := pwRegMix_clean_ready tr full n b
  have hB := pwRegMix_blinded_clean tr full n b p v hv hb
  let x := exBin "pair" c (exBin "pair" s (exBin "exp" (exUn "h" (exN p)) (exN v)))
  have hX : P x := (pwUniform_pair P ready _ _).2 ⟨hc,(pwUniform_pair P ready _ _).2 ⟨hs,hB⟩⟩
  apply pwRegMix_clean_app
  change ∀ a ∈ [x], P a
  simpa using hX

theorem pwMixFresh_clean_at : ∀ tr full n b (σ : Subst) v, σ.valuation thy.sig → v.sort = .fresh → σ v ≠ exN n → (∀ m, σ v = exN m → ¬ pwBlindSet full m) → pwRegMixClean tr full n b (σ v) := by
  intro tr full n b σ v hσ hv hn hb
  obtain ⟨k,hk⟩ := pwFresh_val σ hσ v hv
  rw [hk]
  exact pwRegMix_clean_const tr full n b _ (fun h => hn (hk.trans (congrArg Term.const h))) (fun m h => hb m (hk.trans (congrArg Term.const h)))

theorem pwMixShare_amp : ∀ tr full n b k, ¬ pwBlindSet full k → let z := pwRegMixVal tr full n b (exN k); exPos (z.1.1.2.1.1 0) = 1 ∧ exPos (z.1.1.2.1.2 0) = 1 ∧ exPos (z.1.1.2.2.1 0) = (if k = b then 2 else 1) ∧ exPos (z.1.1.2.2.2 0) = (if k = b then 2 else 1) := by
  intro tr full n b k hk
  have hD : pwBlindVals full (pwMaskVal b false) (.fresh k) = pwMaskVal b false (.fresh k) := by simp [pwBlindVals,hk]
  have hF : pwBlindVals full (pwMaskVal b true) (.fresh k) = pwMaskVal b true (.fresh k) := by simp [pwBlindVals,hk]
  change exPos (pwMaskVal b false (.fresh k) 0) = 1 ∧ exPos (pwBlindVals full (pwMaskVal b false) (.fresh k) 0) = 1 ∧ exPos (pwMaskVal b true (.fresh k) 0) = _ ∧ exPos (pwBlindVals full (pwMaskVal b true) (.fresh k) 0) = _
  rw [hD,hF]
  have h0 : exPos 0 = 1 := by simp [exPos]; grind
  have h1 : exPos 1 = 2 := by simp [exPos]; grind
  by_cases h : k = b <;> simp [pwMaskVal,h,h0,h1]

theorem pwMixAuth_dark : ∀ tr full n b (σ : Subst), σ.valuation thy.sig → (∀ d : String, d = "1" ∨ d = "2" ∨ d = "3" → ∃ k, σ ⟨"koprf"++d,.fresh⟩ = exN k ∧ ¬ pwBlindSet full k) → (σ ⟨"pw",.fresh⟩ = exN n → ∃ d : String, (d = "1" ∨ d = "2" ∨ d = "3") ∧ σ ⟨"koprf"++d,.fresh⟩ = exN b) → pwRegMixClean tr full n b (pwRegAuth σ) := by
  intro tr full n b σ hσ hk htarget
  let v := pwRegMixVal tr full n b
  refine ⟨pwRegMix_blinds_of_clean tr full n b _ (pwScalarMask_unconstrained _ _ ⟨"h",1⟩ [_] (by simp [pwUnconstrained])) (pwScalarMask_unconstrained _ _ ⟨"h",1⟩ [_] (by simp [pwUnconstrained])),?_⟩
  obtain ⟨p,hp⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  obtain ⟨a,ha,hba⟩ := hk "1" (.inl rfl)
  obtain ⟨c,hc,hbc⟩ := hk "2" (.inr (.inl rfl))
  obtain ⟨d,hd,hbd⟩ := hk "3" (.inr (.inr rfl))
  change σ ⟨"koprf1",.fresh⟩ = _ at ha
  change σ ⟨"koprf2",.fresh⟩ = _ at hc
  change σ ⟨"koprf3",.fresh⟩ = _ at hd
  unfold pwRegAuth
  simp only [hp,ha,hc,hd]
  let z := exBin "sadd" (exN a) (exBin "sadd" (exN c) (exN d))
  let pt := exBin "exp" (exUn "h" (exN p)) z
  let q := exBin "pair" (exN p) pt
  have sumP (x y : Rat) : exPos (exSigned (exPos x + exPos y)) = exPos x + exPos y := ex_pos_signed (pwRat_pos_add _ _ (ex_pos _) (Rat.le_of_lt (ex_pos _)))
  obtain ⟨a1,a2,a3,a4⟩ := pwMixShare_amp tr full n b a hba
  obtain ⟨c1,c2,c3,c4⟩ := pwMixShare_amp tr full n b c hbc
  obtain ⟨d1,d2,d3,d4⟩ := pwMixShare_amp tr full n b d hbd
  let K : Rat := (if a = b then 2 else 1) + ((if c = b then 2 else 1) + (if d = b then 2 else 1))
  have l1 : exPos ((v z).1.1.2.1.1 0) = (1+(1+1):Rat) := by
    change exPos (exSigned (exPos ((v (exN a)).1.1.2.1.1 0) + exPos (exSigned (exPos ((v (exN c)).1.1.2.1.1 0) + exPos ((v (exN d)).1.1.2.1.1 0))))) = _
    rw [sumP,sumP,a1,c1,d1]
  have l2 : exPos ((v z).1.1.2.1.2 0) = (1+(1+1):Rat) := by
    change exPos (exSigned (exPos ((v (exN a)).1.1.2.1.2 0) + exPos (exSigned (exPos ((v (exN c)).1.1.2.1.2 0) + exPos ((v (exN d)).1.1.2.1.2 0))))) = _
    rw [sumP,sumP,a2,c2,d2]
  have l3 : exPos ((v z).1.1.2.2.1 0) = K := by
    change exPos (exSigned (exPos ((v (exN a)).1.1.2.2.1 0) + exPos (exSigned (exPos ((v (exN c)).1.1.2.2.1 0) + exPos ((v (exN d)).1.1.2.2.1 0))))) = _
    rw [sumP,sumP,a3,c3,d3]
  have l4 : exPos ((v z).1.1.2.2.2 0) = K := by
    change exPos (exSigned (exPos ((v (exN a)).1.1.2.2.2 0) + exPos (exSigned (exPos ((v (exN c)).1.1.2.2.2 0) + exPos ((v (exN d)).1.1.2.2.2 0))))) = _
    rw [sumP,sumP,a4,c4,d4]
  have Hq : (v (exUn "h" (exN p))).1.2 0 = (if p = n then pwMarkOne else pwMarkZero) := congrFun (pwRegMix_hash_fresh_tag tr full n b p) 0
  have Hc : (v (exN p)).1.2 0 = (if p = n then pwMarkOne else pwMarkZero) := by
    simpa [v,exN] using congrFun (pwRegMix_const_tag tr full n b (.fresh p)) 0
  have Hpt : (v pt).1.2 0 = (pwMixScalar (1+(1+1)) (1+(1+1)) (if p = n then pwMarkOne else pwMarkZero).1,pwMixScalar K K (if p = n then pwMarkOne else pwMarkZero).2) := by
    change (pwMixScalar (exPos ((v z).1.1.2.1.1 0)) (exPos ((v z).1.1.2.1.2 0)) ((v (exUn "h" (exN p))).1.2 0).1,pwMixScalar (exPos ((v z).1.1.2.2.1 0)) (exPos ((v z).1.1.2.2.2 0)) ((v (exUn "h" (exN p))).1.2 0).2) = _
    rw [l1,l2,l3,l4,Hq]
  have qzero : (v q).1.2 0 = pwMarkZero := by
    change pwMarkCombine [(v (exN p)).1.2,(v pt).1.2] = pwMarkZero
    by_cases hn : p=n
    · obtain ⟨k,hk,hbk⟩ := htarget (hp.trans (congrArg exN hn))
      have hsome : a=b ∨ c=b ∨ d=b := by
        rcases hk with rfl|rfl|rfl
        · exact .inl (by simpa [exN] using ha.symm.trans hbk)
        · exact .inr (.inl (by simpa [exN] using hc.symm.trans hbk))
        · exact .inr (.inr (by simpa [exN] using hd.symm.trans hbk))
      have hK : (1+(1+1):Rat) ≠ K := by
        dsimp [K]
        split <;> split <;> split <;> grind
      have hpne : ((v pt).1.2 0).1.1 ≠ ((v pt).1.2 0).2.1 := by
        rw [Hpt,if_pos hn]
        change (pwMixScalar (1+(1+1)) (1+(1+1)) (1,0)).1 ≠ (pwMixScalar K K (1,0)).1
        rw [pwMixScalar_common,pwMixScalar_common,Rat.mul_one,Rat.mul_one]
        exact hK
      simp [pwMarkCombine,hpne]
    · apply pwMarkCombine_dark
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro m (rfl|rfl)
      · rw [Hc,if_neg hn]; exact ⟨rfl,rfl⟩
      · rw [Hpt,if_neg hn]
        change pwMarkNoTag (pwMixScalar _ _ (0,0),pwMixScalar _ _ (0,0))
        rw [pwMixScalar_zero,pwMixScalar_zero]; exact ⟨rfl,rfl⟩
  intro i
  change pwMarkNoTag (pwMarkCombine [(v q).1.2])
  rw [pwMarkCombine_dark _ (by intro x hx; rw [List.mem_singleton.1 hx,qzero]; exact ⟨rfl,rfl⟩)]
  exact ⟨rfl,rfl⟩

theorem pwMixAuth_other_dark : ∀ tr full n b (σ : Subst), σ.valuation thy.sig → σ ⟨"pw",.fresh⟩ ≠ exN n → pwRegMixClean tr full n b (pwRegAuth σ) := by
  intro tr full n b σ hσ hn
  let v := pwRegMixVal tr full n b
  let p := σ ⟨"pw",.fresh⟩
  let z := exBin "sadd" (σ ⟨"koprf1",.fresh⟩) (exBin "sadd" (σ ⟨"koprf2",.fresh⟩) (σ ⟨"koprf3",.fresh⟩))
  let pt := exBin "exp" (exUn "h" p) z
  let q := exBin "pair" p pt
  obtain ⟨n',hn'⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  have hnn : n' ≠ n := fun h => hn (hn'.trans (congrArg exN h))
  have zp : (v p).1.2 0 = pwMarkZero := by
    change p = exN n' at hn'
    rw [hn']; simpa [v,exN,hnn] using congrFun (pwRegMix_const_tag tr full n b (.fresh n')) 0
  have zh : (v (exUn "h" p)).1.2 0 = pwMarkZero := by
    change p = exN n' at hn'
    rw [hn']; simpa [v,hnn] using congrFun (pwRegMix_hash_fresh_tag tr full n b n') 0
  have hpt : (v pt).1.2 0 = pwMarkZero := by
    change (pwMixScalar _ _ ((v (exUn "h" p)).1.2 0).1,pwMixScalar _ _ ((v (exUn "h" p)).1.2 0).2) = _
    rw [zh]
    change (pwMixScalar _ _ (0,0),pwMixScalar _ _ (0,0)) = _
    rw [pwMixScalar_zero,pwMixScalar_zero]; rfl
  have hq : (v q).1.2 0 = pwMarkZero := by
    change pwMarkCombine [(v p).1.2,(v pt).1.2] = _
    apply pwMarkCombine_dark
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro w (rfl|rfl)
    · rw [zp]; exact ⟨rfl,rfl⟩
    · rw [hpt]; exact ⟨rfl,rfl⟩
  refine ⟨pwRegMix_blinds_of_clean tr full n b _ (pwScalarMask_unconstrained _ _ ⟨"h",1⟩ [q] (by simp [pwUnconstrained])) (pwScalarMask_unconstrained _ _ ⟨"h",1⟩ [q] (by simp [pwUnconstrained])),?_⟩
  intro i
  change pwMarkNoTag (pwMarkCombine [(v q).1.2])
  rw [pwMarkCombine_dark _ (by intro w hw; rw [List.mem_singleton.1 hw,hq]; exact ⟨rfl,rfl⟩)]
  exact ⟨rfl,rfl⟩

theorem pwMix_position_blind : ∀ S pre vs ri U (σ : Subst), Run thy.equations thy.sig thy.protocol S pre vs → LStep thy.equations thy.sig thy.protocol S ri U → ri.EqE thy.equations thy.sig (rule_client_reconstruct_phase2.subst σ) → ∃ i, pwOccurs pre i (pwBlindFact (σ ⟨"b",.fresh⟩)) := by
  intro S pre vs ri U σ hr hs he
  let p := pwClientTwo (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"sid1",.pub⟩) (.var ⟨"sid2",.pub⟩) (.var ⟨"sid3",.pub⟩) (.var ⟨"b",.fresh⟩)
  have hp : p ∈ rule_client_reconstruct_phase2.prems := by decide
  obtain ⟨f,hf,hpf⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
  exact pwClientTwo_blind_origin S pre vs hr f (hs.mem_prem hf) (σ ⟨"cid",.pub⟩) (σ ⟨"pw",.fresh⟩) (σ ⟨"sid1",.pub⟩) (σ ⟨"sid2",.pub⟩) (σ ⟨"sid3",.pub⟩) (σ ⟨"b",.fresh⟩) hpf

theorem pwRegMix_payload_clean : ∀ tr full n b ch a k, pwRegMixClean tr full n b ch → pwRegMixClean tr full n b (exN a) → pwRandSet tr a → pwRegMixClean tr full n b (exBin "pair" (.app ⟨"revealSign",3⟩ [ch,exN a,k]) (exUn "pk" (exN a))) := by
  intro tr full n b ch a k hc ha hr
  let P := pwRegMixClean tr full n b
  let w := pwRegMixVal tr full n b
  apply (pwUniform_pair P (pwRegMix_clean_ready ..) _ _).2
  refine ⟨?_,pwRegMix_clean_app _ _ _ _ ⟨"pk",1⟩ [exN a] (by simpa using ha)⟩
  let t := Term.app ⟨"revealSign",3⟩ [ch,exN a,k]
  have u : pwMixBlindsEqual (w t) := hc.1
  refine ⟨u,?_⟩
  have hne : (w (exN a)).2.1 0 ≠ (w (exN a)).2.2 0 := by
    change (0 : Rat) ≠ pwRandVals tr (.fresh a) 0
    simp [pwRandVals,hr]
  intro i
  change pwMarkNoTag ((if ("revealSign" = "revealSign" ∧ (w (exN a)).2.1 0 ≠ (w (exN a)).2.2 0) then fun i => if i = 0 then pwMarkZero else pwMixTagFn ⟨"revealSign",3⟩ [(w ch).1,(w (exN a)).1,(w k).1] i else _) i)
  rw [if_pos ⟨rfl,hne⟩]
  cases i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i =>
    change pwMarkNoTag (if i%2 = 0 then (w ch).1.2 (i/2) else pwMarkZero)
    split
    · exact hc.2 _
    · exact ⟨rfl,rfl⟩

theorem pwUniform_protocol_cases_both : ∀ P (r : Rule) (σ : Subst), r ∈ thy.rules → pwUniformReady P → (∀ v, v.sort = .pub → P (σ v)) → P (exP "adv") → (∀ a b, P a → P b → P (exBin "exp" a b)) → (r = rule_client_initialise → P (σ ⟨"secret",.fresh⟩)) → (r = rule_bruteforce → P (σ ⟨"v",.fresh⟩)) → (r = rule_client_register → pwUniformProtected P σ ∧ pwUniformReg P σ) → (r = rule_client_reconstruct_phase1 → pwUniformClientOne P σ) → (r = rule_client_reconstruct_phase2 → pwUniformClientTwo P σ) → pwPQ ∉ r.acts → pwUniformPrem P r σ → pwUniformConc P r σ := by
  intro P r σ hr hR hp had he hi hb hreg h1 h2 hn hpre
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact pwUniform_forward P σ hpre | exact pwUniform_network_cases P _ σ (.inl rfl) hp had hpre | exact pwUniform_network_cases P _ σ (.inr (.inl rfl)) hp had hpre | exact pwUniform_network_cases P _ σ (.inr (.inr (.inl rfl))) hp had hpre | exact pwUniform_network_cases P _ σ (.inr (.inr (.inr rfl))) hp had hpre | exact pwUniform_server_cases_both P _ σ hR (.inl rfl) he hpre | exact pwUniform_server_cases_both P _ σ hR (.inr (.inl rfl)) he hpre | exact pwUniform_server_cases_both P _ σ hR (.inr (.inr rfl)) he hpre | exact pwUniform_reconstruction_cases P _ σ hR (.inl rfl) hp h1 h2 | exact pwUniform_reconstruction_cases P _ σ hR (.inr rfl) hp h1 h2 | exact pwUniform_register_case P σ hR hp (hreg rfl).1 (hreg rfl).2 | exact (hn (by decide)).elim | skip
  all_goals first | (show pwUniformConc P rule_client_initialise σ; intro g hg; simp [rule_client_initialise] at hg; rcases hg with rfl|rfl; exact ⟨fun h => (by decide : "Client_0" ∉ pwMaskNames) h |>.elim,fun _ t ht => by have hh : σ ⟨"secret",.fresh⟩ = t := Option.some.inj ht; rw [← hh]; exact hi rfl⟩; exact pwUniform_triv _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)) | (show pwUniformConc P rule_bruteforce σ; intro g hg; simp [rule_bruteforce] at hg; subst g; apply pwUniform_members_inst P σ _ _ (by decide); intro a ha; have hh : a = .var ⟨"v",.fresh⟩ := List.mem_singleton.1 ha; subst a; exact hb rfl) | skip
  all_goals
    intro g hg
    apply pwUniform_triv <;> rw [Fact.subst_symbol] <;> revert g <;> decide

def pwMixAuthCertificate (full : List (List Fact)) (n : String) (A : Term) : Prop := ∃ i, pwOccurs full i (pwFact (exN n) (exN n)) ∧ pwOccurs full i (exA "Secret" false [exN n,exP "kauth",A])

def pwMixMarkState (full : List (List Fact)) (n b : String) (S : List Fact) (tr : List (List Fact)) : Prop :=
  (∀ f ∈ S, pwUniformFact (pwRegMixClean full full n b) f) ∧ (∀ j u, pwOccurs tr j (kFact u) → pwRegMixClean full full n b u)

theorem pwMix_auth_certificate_of_step : ∀ S pre ri U (acts : List Fact) suf (σ : Subst) n, LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (rule_client_register.subst σ) → σ ⟨"pw",.fresh⟩ = exN n → pwMixAuthCertificate ((pre ++ [acts]) ++ suf) n (pwRegAuth σ) := by
  intro S pre ri U acts suf σ n hs ha he hn
  refine ⟨pre.length,?_,?_⟩
  · let p := pwFact (.var ⟨"pw",.fresh⟩) (.var ⟨"pw",.fresh⟩)
    have hh := pwStep_ground_actions S ri U pre acts _ σ he ha hs p (by decide)
    have h : p.subst σ = pwFact (exN n) (exN n) := by change pwFact (σ ⟨"pw",.fresh⟩) (σ ⟨"pw",.fresh⟩) = _; rw [hn]
    rw [h] at hh
    exact pwOccurs_append_intro _ _ _ _ hh
  · obtain ⟨g,hg,he'⟩ := pwRegAuth_fact σ
    have hh := pwStep_ground_actions S ri U pre acts _ σ he ha hs g hg
    rw [he',hn] at hh
    exact pwOccurs_append_intro _ _ _ _ hh

theorem pwRand_ground_prem : ∀ (ri r : Rule) (σ : Subst) (acts : List Fact) b, r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 (pwRandEvent b) → r = rule_client_reconstruct_phase2 ∧ frFact (exN b) ∈ (r.subst σ).prems := by
  intro ri r σ acts b hrr hσ he ha hact
  obtain ⟨g,hg,hrel⟩ := pwAction_fixed_instance ri r σ acts _ he ha hact
  have hsrc := pwRandEvent_source r hrr g hg hrel.1.symm
  rcases hsrc with rfl|rfl
  · exfalso
    have hh : ∀ g ∈ rule_client_register.acts, g.symbol = ⟨"SourceD",false,1⟩ → ∃ args, g.args = [.app ⟨"KDF",2⟩ args] := by
      intro g hg hs
      simp only [rule_client_register,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | contradiction | exact ⟨_,rfl⟩
    obtain ⟨args,harg⟩ := hh g hg hrel.1.symm
    have hE := hrel.2
    rw [Fact.subst_args,harg] at hE
    exact pwRawFresh_not_hash_key ⟨"KDF",2⟩ _ b (by simp [pwUnconstrained]) ((Forall2.cons_iff _).1 hE).1
  · have hh : ∀ g ∈ rule_client_reconstruct_phase2.acts, g.symbol = ⟨"SourceD",false,1⟩ → ∃ v : Var, g.args = [.var v] ∧ v.sort = .fresh ∧ frFact (.var v) ∈ rule_client_reconstruct_phase2.prems := by
      intro g hg hs
      simp only [rule_client_reconstruct_phase2,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | contradiction | exact ⟨_,rfl,rfl,by decide⟩
    obtain ⟨v,harg,hv,hfr⟩ := hh g hg hrel.1.symm
    have hE := hrel.2
    rw [Fact.subst_args,harg] at hE
    have hV : svrEq (exN b) (σ v) := ((Forall2.cons_iff _).1 hE).1
    obtain ⟨b',hb'⟩ := pwFresh_val σ hσ v hv
    rw [hb'] at hV
    have hval := hb'.trans (congrArg Term.const (pwConst_inj _ _ hV).symm)
    have hM := Multiset.mem_map_of_mem (Fact.subst σ) hfr
    change frFact (σ v) ∈ (rule_client_reconstruct_phase2.subst σ).prems at hM
    rw [hval] at hM
    exact ⟨rfl,hM⟩

theorem pwRand_step_info : ∀ S tr ns ri U (acts : List Fact) b, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 (pwRandEvent b) → frFact (exN b) ∈ S ∧ pwNameSpent U ns b ∧ ri.name = rule_client_reconstruct_phase2.name := by
  intro S tr ns ri U acts b hr hs ha ho
  obtain ⟨r,σ,g,hr',hσ,he,_,_,_⟩ := pwAligned_ground_action_source S ri U acts _ hs ha ho
  obtain ⟨rfl,hf⟩ := pwRand_ground_prem ri r σ acts b hr' hσ he ha ho
  have hf' := pwStep_fresh_prem_exact S tr ns ri U _ σ b hr hs he hf
  exact ⟨hs.mem_prem (Multiset.mem_filter.1 hf').1,pwConsumed_fresh S tr ns ri U _ σ b hr hs he hf,he.1⟩

theorem pwRandSet_spent : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ b, pwRandSet tr b → pwNameSpent S ns b := by
  intro S tr ns hr b ⟨i,hi⟩
  obtain ⟨U,V,pre,vs,ri,acts,σ,hpr,hs,ha,hn,hx,he,hσ,hfr⟩ := pwRandEvent_aligned S tr ns hr i b hi
  exact pwExtends_spent _ _ _ _ _ _ hx b (pwConsumed_fresh _ _ _ _ _ _ _ _ hpr hs he hfr)

theorem pwRandSet_no_late : ∀ S tr ns T full ms, pwExtends S tr ns T full ms → Run thy.equations thy.sig thy.protocol S tr ns → ∀ b, pwNameSpent S ns b → ¬ pwRandSet tr b → ¬ pwRandSet full b := by
  intro S tr ns T full ms hx hr b hsp hno
  have step : ∀ V p vs ri U (acts : List Fact), Run thy.equations thy.sig thy.protocol V p vs → LStep thy.equations thy.sig thy.protocol V ri U → ri.acts = (acts : Multiset Fact) → pwNameSpent V vs b → ¬ pwRandSet p b → ¬ pwRandSet (p ++ [acts]) b := by
    rintro V p vs ri U acts hpr hs ha hsp hn ⟨i,hi⟩
    rcases pwOccurs_snoc_cases _ _ _ _ hi with h|⟨_,h⟩
    · exact hn ⟨i,h⟩
    · exact hsp.2 (pwRand_step_info V p vs ri U acts b hpr hs ha h).1
  induction hx with
  | same => exact hno
  | step acts hx hs ha hn ih => exact step _ _ _ _ _ acts (pwExtends_replay _ _ _ _ _ _ hx hr) hs ha (pwExtends_spent _ _ _ _ _ _ hx b hsp) ih
  | fresh acts x hx hs ha hf hn ih => exact step _ _ _ _ _ acts (pwExtends_replay _ _ _ _ _ _ hx hr) hs ha (pwExtends_spent _ _ _ _ _ _ hx b hsp) ih

theorem pwRand_fresh_use_rule : ∀ S pre vs ri U (acts : List Fact) (r : Rule) (σ : Subst) b T full ms, Run thy.equations thy.sig thy.protocol S pre vs → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (pre ++ [acts]) vs T full ms → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN b) ∈ (r.subst σ).prems → pwRandSet full b → r.name = rule_client_reconstruct_phase2.name := by
  intro S pre vs ri U acts r σ b T full ms hr hs ha hn hx he hp hR
  have hmem := pwStep_fresh_prem_exact S pre vs ri U r σ b hr hs he hp
  have hfr := hs.mem_prem (Multiset.mem_filter.1 hmem).1
  have hsp := pwConsumed_fresh S pre vs ri U r σ b hr hs he hp
  have hR' : pwRandSet (pre ++ [acts]) b := by
    by_contra hn'
    exact pwRandSet_no_late _ _ _ _ _ _ hx (Run.step acts hr hs ha hn) b hsp hn' hR
  obtain ⟨i,hi⟩ := hR'
  rcases pwOccurs_snoc_cases _ _ _ _ hi with h|⟨_,h⟩
  · exact ((pwRandSet_spent S pre vs hr b ⟨i,h⟩).2 hfr).elim
  · exact he.1.symm.trans (pwRand_step_info S pre vs ri U acts b hr hs ha h).2.2

theorem pwRandSet_not_human : ∀ S pre vs, Run thy.equations thy.sig thy.protocol S pre vs → ∀ T full ms, pwExtends S pre vs T full ms → ∀ b, pwRandSet full b → ∀ i, ¬ pwOccurs pre i (pwHuman (exN b)) := by
  intro S pre vs hr T full ms hx b hR i hi
  obtain ⟨U,V,us,ws,ri,acts,hprev,hstep,ha,hact,hFr,hex⟩ := pwAligned_origin_step S pre vs hr i _ hi
  obtain ⟨r,σ,g,hrr,hσ,he,hg,hg',_⟩ := pwAligned_ground_action_source U ri V acts _ hstep ha hact
  have hn : ∀ x, ¬ NewFresh (U : Multiset Fact) (V : Multiset Fact) x := hstep.not_newFresh (fun c hc => by
    obtain ⟨p,hp,hpc⟩ := he.2.2.2.mem hc
    rw [Rule.subst_concs] at hp
    obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.1 hp
    rw [hpc.1,Fact.subst_symbol]
    exact pwNonFresh_concs r hrr f hf)
  have hw : ws = us := by
    rcases hFr with ⟨_,h⟩|⟨x,hx,_,_⟩
    · exact h
    · exact (hn x hx).elim
  subst ws
  have hsp := pwHuman_ground_step_prem ri acts r σ b he ha (.inl hrr) hσ hact
  have hsr := pwHumanAct_source r hrr g hg hg'.1.symm
  subst r
  have h := pwRand_fresh_use_rule U (pre.take i) us ri V acts _ σ b T full ms hprev hstep ha hn (pwExtends_trans _ _ _ _ _ _ _ _ _ hex hx) he hsp hR
  exact (by decide : rule_client_initialise.name ≠ rule_client_reconstruct_phase2.name) h

noncomputable def pwRandMaskModel (full : List (List Fact)) : Model := ⟨ExCarrier,pwRandVals full,exMFn'⟩

def pwRandMaskAll (full : List (List Fact)) (t : Term) : Prop := (pwMaskModel "" false).eval (fun _ _ => 0) t = (pwRandMaskModel full).eval (fun _ _ => 0) t

def pwUniformRunState (P : Term → Prop) (S : List Fact) (tr : List (List Fact)) : Prop := (∀ f ∈ S, pwUniformFact P f) ∧ ∀ j u, pwOccurs tr j (kFact u) → P u

theorem pwRandMaskAll_ready : ∀ full, pwUniformReady (pwRandMaskAll full) ∧ (∀ c, (∀ a, c = .fresh a → ¬ pwRandSet full a) → pwRandMaskAll full (.const c)) := by
  intro full
  let A := pwMaskModel "" false
  let B := pwRandMaskModel full
  let ea := A.eval (fun _ _ => 0)
  let eb := B.eval (fun _ _ => 0)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro t u he
    have h1 : ea t = ea u := Model.eval_sound (pwModel_reconst (pwMaskVal "" false)) _ he
    have h2 : eb t = eb u := Model.eval_sound (pwModel_reconst (pwRandVals full)) _ he
    change (ea t = eb t) ↔ (ea u = eb u)
    rw [h1,h2]
  · intro fn xs h
    have ha : ea (.app fn xs) = exMFn' fn (xs.map ea) := Model.eval_app A _ fn _
    have hb : eb (.app fn xs) = exMFn' fn (xs.map eb) := Model.eval_app B _ fn _
    change ea (.app fn xs) = eb (.app fn xs)
    rw [ha,hb]
    exact congrArg (exMFn' fn) (List.map_congr_left h)
  · intro a b he
    have h' : exPair (ea a) (ea b) = exPair (eb a) (eb b) := he
    constructor
    · funext i
      simpa [exPair] using congrFun h' (2*i)
    · funext i
      have hd : (2*i+1)/2 = i := by omega
      simpa [exPair,hd] using congrFun h' (2*i+1)
  · intro c h
    change (fun _ : Nat => (0:Rat)) = pwRandVals full c
    cases c with
    | fresh b => funext i; change (0:Rat) = pwRandVals full (.fresh b) i; simp [pwRandVals,h b rfl]
    | pub s => rfl
    | time q => rfl

theorem pwUniform_advance : ∀ P S pre ri U (acts : List Fact) (r : Rule) (σ : Subst), pwUniformReady P → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (r.subst σ) → pwUniformConc P r σ → pwUniformRunState P S pre → pwUniformRunState P U (pre ++ [acts]) := by
  intro P S pre ri U acts r σ hR hs ha he hc hi
  refine ⟨?_,?_⟩
  · intro f hf
    rcases hs.mem_succ hf with hp|hp
    · exact hi.1 f hp
    · obtain ⟨u,hu,hfu⟩ := he.2.2.2.mem hp
      rw [Rule.subst_concs] at hu
      obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hu
      exact pwUniformFact_transport P hR.1 _ _ hfu (hc g hg)
  · intro i u hu
    rcases pwOccurs_snoc_cases _ _ _ _ hu with h|⟨_,h⟩
    · exact hi.2 i u h
    · obtain ⟨f,hf,he⟩ := pwK_step_has_knowledge S ri U acts hs ha u h
      exact (pwUniformFact_transport P hR.1 _ _ he (hi.1 f hf)).1 (by change "K" ∈ pwMaskNames; decide) u (by simp [kFact])

theorem pwMixCert_unique : ∀ T full ms n a b, Run thy.equations thy.sig thy.protocol T full ms → pwMixAuthCertificate full n a → pwMixAuthCertificate full n b → svrEq a b := by
  intro T full ms n a b hr ha hb
  obtain ⟨i,hi,hA⟩ := ha
  obtain ⟨j,hj,hB⟩ := hb
  rw [(pwClientZero_registration_invariant T full ms hr n).2.2 i j hi hj] at hA
  exact pwRegAuth_unique_at T full ms hr j n a b hA hB

theorem pwMixMark_step : ∀ S pre ns ri U (acts : List Fact) T full ms n b i A, Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (pre ++ [acts]) ns T full ms → pwOccurs full i (pwFact (exN n) (exN n)) → ¬ pwBlindSet full b → pwMixAuthCertificate full n A → pwRegMixClean full full n b A → (∀ j, ¬ pwOccurs (pre ++ [acts]) j pwPQ) → (∀ j t, ¬ pwOccurs (pre ++ [acts]) j (exA "BruteforceAttack" false [exN n,t])) → pwMixMarkState full n b S pre → pwMixMarkState full n b U (pre ++ [acts]) := by
  intro S pre ns ri U acts T full ms n b i A hr hs ha hn hx hreg hb hcert hAc hno hguess hi
  let P := pwRegMixClean full full n b
  have ready : pwUniformReady P := pwRegMix_clean_ready ..
  have hOne : pwExtends S pre ns U (pre ++ [acts]) ns := .step acts .same hs ha hn
  have hExt := pwExtends_trans _ _ _ _ _ _ _ _ _ hOne hx
  have hfull := pwExtends_replay _ _ _ _ _ _ hExt hr
  obtain ⟨r,hr',σ,hσ,he,hpr,_⟩ := pwStep_ground_spec S ri U hs
  have hp : pwUniformPrem P r σ := by
    intro p hm
    obtain ⟨f,hf,heq⟩ := hpr p hm
    exact pwUniformFact_transport P ready.1 _ _ heq (hi.1 f hf)
  have pub : ∀ v, v.sort = .pub → P (σ v) := fun v => pwRegMix_clean_pub _ _ _ _ σ v hσ
  have notBlind : ∀ v : Var, r.name ≠ rule_client_reconstruct_phase1.name → frFact (.var v) ∈ r.prems → ∀ m, σ v = exN m → ¬ pwBlindSet full m := by
    rintro v hname hm m hv ⟨j,hj⟩
    exact pwBlind_fresh_var_distinct S pre ns ri U acts r σ m T full ms j v hr hs ha he hm hx hn hj hname hv
  have fr : ∀ v : Var, v.sort = .fresh → r.name ≠ rule_client_initialise.name → r.name ≠ rule_client_reconstruct_phase1.name → frFact (.var v) ∈ r.prems → P (σ v) := by
    intro v hv h1 h2 hm
    exact pwMixFresh_clean_at _ _ _ _ σ v hσ hv (pwFresh_use_target_name S pre ns ri U acts r σ n T full ms i v hr hs ha he hm hx hn hreg h1) (notBlind v h2 hm)
  have pc : ∀ c : String, P (exP c) := fun c => pwRegMix_clean_const _ _ _ _ (.pub c) (by intro h; cases h) (by intro k h; cases h)
  have bin (fn : String) (a d : Term) (h1 : P a) (h2 : P d) : P (exBin fn a d) := ready.2.1 ⟨fn,2⟩ [a,d] (by simp [h1,h2])
  have hpw : ∀ v : String, v = "r1" ∨ v = "r2" ∨ v = "r3" → r = rule_client_reconstruct_phase2 → ∃ a, σ ⟨v,.fresh⟩ = exN a ∧ P (exN a) ∧ pwRandSet full a := by
    intro v hv heq; subst r
    obtain ⟨a,hv'⟩ := pwFresh_val σ hσ ⟨v,.fresh⟩ rfl
    have hm : frFact (.var ⟨v,.fresh⟩) ∈ rule_client_reconstruct_phase2.prems := by rcases hv with rfl|rfl|rfl <;> decide
    refine ⟨a,hv',hv' ▸ fr _ rfl (by decide) (by decide) hm, pre.length,?_⟩
    let z := exA "SourceD" false [.var ⟨v,.fresh⟩]
    have hz : z ∈ rule_client_reconstruct_phase2.acts := by rcases hv with rfl|rfl|rfl <;> decide
    have hh := pwLift_occurs_extends _ _ _ _ _ _ hx _ _ (pwStep_ground_actions S ri U pre acts _ σ he ha hs z hz)
    change pwOccurs full pre.length (exA "SourceD" false [σ ⟨v,.fresh⟩]) at hh
    rwa [hv'] at hh
  refine pwUniform_advance P S pre ri U acts r σ ready hs ha he ?_ hi
  rcases hr' with hr'|hr'
  · rcases Theory.mem_allRules.1 hr' with hr'|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
    · refine pwUniform_protocol_cases_both P r σ hr' ready pub (pc _) (bin "exp") ?_ ?_ ?_ ?_ ?_ ?_ hp
      · intro h; subst r
        exact pwMixFresh_clean_at _ _ _ _ σ _ hσ rfl (pwInit_secret_not_registered_pw S pre ns ri U acts σ n T full ms i hr hs ha he hσ hx hn hreg) (notBlind _ (by decide) (by decide))
      · intro h; subst r
        apply pwMixFresh_clean_at _ _ _ _ σ _ hσ rfl
        · intro hv
          let z := exA "BruteforceAttack" false [.var ⟨"v",.fresh⟩,.var ⟨"t",.msg⟩]
          have hz : z ∈ rule_bruteforce.acts := by decide
          have hh := pwStep_ground_actions S ri U pre acts _ σ he ha hs z hz
          change pwOccurs (pre ++ [acts]) pre.length (exA "BruteforceAttack" false [σ ⟨"v",.fresh⟩,σ ⟨"t",.msg⟩]) at hh
          rw [hv] at hh
          exact hguess _ _ hh
        · intro k hk hb'
          obtain ⟨j,hj⟩ := pwGuess_possession_requires_human S pre ns ri U σ hr hs he k hk
          exact pwRegMix_noblind_human_const _ _ _ _ _ _ hr hExt k hb' ⟨j,hj⟩
      · intro h; subst r
        have au : P (pwRegAuth σ) := by
          by_cases hn' : σ ⟨"pw",.fresh⟩ = exN n
          · obtain ⟨s,hs'⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hx
            have hc := pwMix_auth_certificate_of_step S pre ri U acts s σ n hs ha he hn'
            rw [← hs'] at hc
            exact (ready.1 _ _ (pwMixCert_unique T full ms n _ _ hfull hc hcert)).2 hAc
          · exact pwMixAuth_other_dark _ _ _ _ σ hσ hn'
        have prot : pwUniformProtected P σ := by
          intro d hd
          constructor <;> (apply fr _ rfl (by decide) (by decide); rcases hd with rfl|rfl|rfl <;> decide)
        have key : P (pwRegKenc σ) := by
          exact bin "KDF" _ _ (bin "union" _ _ (bin "union" _ _ (prot "1" (.inl rfl)).2 (prot "2" (.inr (.inl rfl))).2) (prot "3" (.inr (.inr rfl))).2) au
        refine ⟨prot,?_,?_⟩
        · let z := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
          exact bin "senc" _ _ ((hp z (by decide)).2 rfl _ rfl) key
        · intro d hd
          exact ready.2.1 ⟨"pk",1⟩ [_] (by simpa only [List.mem_singleton,forall_eq] using bin "KDF" _ _ au (pc d))
      · intro h; subst r
        obtain ⟨v,hv⟩ := pwFresh_val σ hσ ⟨"b",.fresh⟩ rfl
        obtain ⟨p,hp'⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
        have hm : exA "BlindingFactor" false [.var ⟨"b",.fresh⟩] ∈ rule_client_reconstruct_phase1.acts := by decide
        have hh := pwLift_occurs_extends _ _ _ _ _ _ hx _ _ (pwStep_ground_actions S ri U pre acts _ σ he ha hs _ hm)
        change pwOccurs full pre.length (pwBlindFact (σ ⟨"b",.fresh⟩)) at hh
        rw [hv] at hh
        unfold pwUniformClientOne
        rw [hv,hp']
        exact pwRegMix_blinded_clean _ _ _ _ _ _ ⟨_,hh⟩ hb
      · intro h; subst r
        obtain ⟨v,hv⟩ := pwFresh_val σ hσ ⟨"b",.fresh⟩ rfl
        obtain ⟨p,hp'⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
        obtain ⟨j,hj⟩ := pwMix_position_blind S pre ns ri U σ hr hs he
        rw [hv] at hj
        have hb' : pwBlindSet full v := ⟨j,pwLift_occurs_extends _ _ _ _ _ _ hExt _ _ hj⟩
        have pay : ∀ v' r' d, r' = "r1" ∨ r' = "r2" ∨ r' = "r3" → P (pwPhaseTwoPayload σ v' r' d) := by
          intro v' r' d hd
          obtain ⟨a,hra,hac,har⟩ := hpw r' hd rfl
          have hc : P (pwPhaseTwoChallenge σ v') := by
            unfold pwPhaseTwoChallenge
            rw [hv,hp']
            exact pwRegMix_challenge_clean _ _ _ _ _ _ _ _ (pub _ rfl) (pub _ rfl) hb' hb
          unfold pwPhaseTwoPayload
          rw [hra]
          exact pwRegMix_payload_clean _ _ _ _ _ a _ hc hac har
        exact ⟨pay _ _ _ (.inl rfl),pay _ _ _ (.inr (.inl rfl)),pay _ _ _ (.inr (.inr rfl))⟩
      · intro hm; exact hno pre.length (pwStep_ground_actions S ri U pre acts r σ he ha hs pwPQ hm)
    · exact pwUniform_md_cases P MD.out σ ready (.inl rfl) (fun h => ((by decide : MD.out.name ≠ MD.fresh.name) (congrArg Rule.name h)).elim) (fun _ => pub _ rfl) hp
    · exact pwUniform_md_cases P MD.inn σ ready (.inr (.inl rfl)) (fun h => ((by decide : MD.inn.name ≠ MD.fresh.name) (congrArg Rule.name h)).elim) (fun _ => pub _ rfl) hp
    · exact pwUniform_md_cases P MD.fresh σ ready (.inr (.inr (.inl rfl))) (fun _ => fr _ rfl (by decide) (by decide) (by decide)) (fun _ => pub _ rfl) hp
    · exact pwUniform_md_cases P MD.pub σ ready (.inr (.inr (.inr (.inl rfl)))) (fun h => ((by decide : MD.pub.name ≠ MD.fresh.name) (congrArg Rule.name h)).elim) (fun _ => pub _ rfl) hp
    · apply pwUniform_md_cases P (MD.fn f) σ ready (.inr (.inr (.inr (.inr ⟨f,rfl⟩)))) _ (fun _ => pub _ rfl) hp
      intro h
      have hh : frFact (MD.x 0 .fresh) ∈ (MD.fn f).prems := h.symm ▸ (show frFact (MD.x 0 .fresh) ∈ MD.fresh.prems by decide)
      change frFact (MD.x 0 .fresh) ∈ (((MD.args f.arity).map kFact : List Fact) : Multiset Fact) at hh
      obtain ⟨a,ha,heq⟩ := List.mem_map.1 (Multiset.mem_coe.1 hh)
      have hbad : "K" = "Fr" := congrArg (fun f : Fact => f.symbol.name) heq
      contradiction
  · have h : r = freshRule := hr'
    subst r
    intro g hg
    simp [freshRule] at hg; subst g
    exact pwUniform_triv _ _ (by rw [Fact.subst_symbol]; decide) (by rw [Fact.subst_symbol]; decide)

theorem pwMixMark_run : ∀ S pre ns, Run thy.equations thy.sig thy.protocol S pre ns → ∀ T full ms, pwExtends S pre ns T full ms → ∀ n b i A, pwOccurs full i (pwFact (exN n) (exN n)) → ¬ pwBlindSet full b → pwMixAuthCertificate full n A → pwRegMixClean full full n b A → (∀ j, ¬ pwOccurs pre j pwPQ) → (∀ j t, ¬ pwOccurs pre j (exA "BruteforceAttack" false [exN n,t])) → pwMixMarkState full n b S pre := by
  intro S pre ns hr
  induction hr with
  | nil =>
    intro T full ms hx n b i A hreg hb hc hA hno hg
    exact ⟨by simp,fun j v h => (Nat.not_lt_zero j (pwOccurs_strict_bound _ _ _ h)).elim⟩
  | @step S tr ns ri U acts hr hs ha hn ih =>
    intro T full ms hx n b i A hreg hb hc hA hno hg
    have hx' := pwExtends_trans _ _ _ _ _ _ _ _ _ (.step acts .same hs ha hn) hx
    exact pwMixMark_step S tr ns ri U acts T full ms n b i A hr hs ha hn hx hreg hb hc hA hno hg (ih T full ms hx' n b i A hreg hb hc hA (fun j h => hno j (pwOccurs_append_intro _ _ _ _ h)) (fun j t h => hg j t (pwOccurs_append_intro _ _ _ _ h)))
  | @fresh S tr ns ri U acts x hr hs ha hf hn ih =>
    intro T full ms hx n b i A hreg hb hc hA hno hg
    have hx' := pwExtends_trans _ _ _ _ _ _ _ _ _ (.fresh acts x .same hs ha hf hn) hx
    have hI := ih T full ms hx' n b i A hreg hb hc hA (fun j h => hno j (pwOccurs_append_intro _ _ _ _ h)) (fun j t h => hg j t (pwOccurs_append_intro _ _ _ _ h))
    rcases pwStep_protocol_or_fresh S ri U hs with hbad|⟨m,hm⟩
    · exact (hs.not_newFresh hbad x hf).elim
    have ha0 : acts = [] := by rw [hm] at ha; exact (Multiset.coe_eq_zero _).1 ha.symm
    subst acts
    refine ⟨?_,?_⟩
    · intro f hf
      rcases hs.mem_succ hf with h|h
      · exact hI.1 f h
      · rw [hm] at h
        have he : f = frFact (exN m) := Multiset.mem_singleton.1 h
        subst f
        exact pwUniform_triv _ _ (by change "Fr" ∉ pwMaskNames; decide) (by change "Fr" ≠ "Client_0"; decide)
    · intro j u hj
      rcases pwOccurs_snoc_cases tr [] j _ hj with h|⟨_,a,ha,h⟩
      · exact hI.2 j u h
      · have he : a = [] := by simpa using ha.symm
        simp [he] at h

def pwMixAlignedVal (z : pwWideValue) : Prop := pwMixLowAll z ∧ pwMarkEqWorlds z.1.2
noncomputable def pwMixAligned (full : List (List Fact)) (n b : String) (t : Term) : Prop := pwMixAlignedVal (pwRegMixVal full full n b t)

theorem pwMixCombine_worlds : ∀ xs, (pwMarkCombine xs).1 = (pwMarkCombine xs).2 := by
  intro xs
  unfold pwMarkCombine
  split
  · rename_i h
    have he : ∀ a ∈ xs, (a 0).1.1 = (a 0).2.1 := by simpa only [List.all_eq_true,decide_eq_true_eq] using h
    have hh : (∃ x ∈ xs, (x 0).1.1 ≠ 0) ↔ (∃ x ∈ xs, (x 0).2.1 ≠ 0) := by
      constructor <;> rintro ⟨a,ha,hz⟩ <;> exact ⟨a,ha, by simpa only [he a ha] using hz⟩
    simpa only [List.any_eq_true,decide_eq_true_eq,Prod.mk.injEq,and_true,hh]
  · rfl

theorem pwGuess_ctor_length : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, ∀ v fn xs, g = pwGuessFact (.var v) (.app fn xs) → fn.arity = xs.length := by
  intro r hr g hg v fn xs he
  subst g
  let gg := pwGuessFact (.var v) (.app fn xs)
  change gg ∈ r.concs at hg
  rcases hr with hp|hf
  · rcases Theory.mem_allRules.mp hp with h|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals try subst r
      all_goals try (exfalso; exact (show ∀ f ∈ _, f.symbol ≠ ⟨"Bruteforce",true,2⟩ from by decide) gg hg rfl)
      all_goals simp [rule_bruteforce_hg,rule_bruteforce_pair,rule_bruteforce_pair_left,rule_bruteforce_pair_right,rule_bruteforce_hash,rule_bruteforce_senc,rule_bruteforce_senc_left,rule_bruteforce_senc_right,rule_bruteforce_sign,rule_bruteforce_sign_left_mid,rule_bruteforce_sign_left_right,rule_bruteforce_sign_mid_right,rule_bruteforce_sign_left,rule_bruteforce_sign_mid,rule_bruteforce_sign_right,rule_bruteforce_pk,rule_bruteforce_concat,rule_bruteforce_concat_left,rule_bruteforce_concat_right,rule_bruteforce_mul,rule_bruteforce_kdf,rule_bruteforce_kdf_left,rule_bruteforce_kdf_right,gg,pwGuessFact,exA] at hg
      all_goals grind
    · simp [MD.out,gg,pwGuessFact,exA,kFact] at hg
    · simp [MD.inn,gg,pwGuessFact,exA,kFact] at hg
    · simp [MD.fresh,gg,pwGuessFact,exA,kFact] at hg
    · simp [MD.pub,gg,pwGuessFact,exA,kFact] at hg
    · simp [MD.fn,gg,pwGuessFact,exA,kFact] at hg
  · have hh : r = freshRule := hf
    subst r
    simp [freshRule,gg,pwGuessFact,exA,frFact] at hg

def pwMixAgree (z : pwWideValue) : Prop := pwMixLowAll z ∧ ∀ i, pwMarkSame (z.1.2 i)
noncomputable def pwMixAgreeTerm (full : List (List Fact)) (n b : String) (t : Term) : Prop := pwMixAgree (pwRegMixVal full full n b t)

theorem pwMixAgree_of_clean : ∀ full n b t, pwRegMixClean full full n b t → pwScalarClean b t → pwMixAgreeTerm full n b t := by
  intro full n b t h hsc
  let z := pwRegMixVal full full n b t
  have h0 := congrArg Prod.snd (pwRegMix_lower_equal full full n b t false false)
  have h1 := congrArg Prod.snd (pwRegMix_lower_equal full full n b t true false)
  have e : z.1.1.2.1.1 = z.1.1.2.2.1 := h0.trans (hsc.trans h1.symm)
  exact ⟨⟨h.1.1,e,e.trans h.1.2⟩,fun i => (h.2 i).1.trans (h.2 i).2.symm⟩

theorem pwMixGuess_exp : ∀ full n b u v, pwMixAgreeTerm full n b v → pwRegMixGuess full full n b u → pwRegMixGuess full full n b (exBin "exp" u v) := by
  intro full n b u v hv hu
  rcases hu with hu|hu
  · left
    let X := pwRegMixVal full full n b u
    let Y := pwRegMixVal full full n b v
    have e1 := congrFun hv.1.1 0
    have e2 := congrFun hv.1.2.1 0
    have e3 := congrFun hv.1.2.2 0
    change Y.1.1.2.1.1 0 = Y.1.1.2.1.2 0 at e1
    change Y.1.1.2.1.1 0 = Y.1.1.2.2.1 0 at e2
    change Y.1.1.2.1.1 0 = Y.1.1.2.2.2 0 at e3
    change pwMarkGood (pwMixScalar (exPos (Y.1.1.2.1.1 0)) (exPos (Y.1.1.2.1.2 0)) (X.1.2 0).1, pwMixScalar (exPos (Y.1.1.2.2.1 0)) (exPos (Y.1.1.2.2.2 0)) (X.1.2 0).2)
    have he : (X.1.2 0).1.1 = (X.1.2 0).2.1 := hu.1
    simp only [← e1,← e2,← e3,pwMarkGood,pwMarkSame,pwMixScalar_common,← he,true_and]
    exact Rat.mul_pos (ex_pos _) hu.2
  · right
    change 0 < pwSignShapeVal u 0 * exPos (pwSignShapeVal v 0)
    exact Rat.mul_pos hu (ex_pos _)

theorem pwMixAgree_fn : ∀ f xs, (∀ x ∈ xs, pwMixAgree x) → pwMixAgree (pwWideFn f xs) := by
  intro f xs h
  constructor
  · have e1 : xs.map (fun x : pwWideValue => (x.1.1.1,x.1.1.2.1.1)) = xs.map (fun x : pwWideValue => (x.1.1.1,x.1.1.2.1.2)) := List.map_congr_left (fun x hx => congrArg (Prod.mk x.1.1.1) (h x hx).1.1)
    have e2 : xs.map (fun x : pwWideValue => (x.1.1.1,x.1.1.2.1.1)) = xs.map (fun x : pwWideValue => (x.1.1.1,x.1.1.2.2.1)) := List.map_congr_left (fun x hx => congrArg (Prod.mk x.1.1.1) (h x hx).1.2.1)
    have e3 : xs.map (fun x : pwWideValue => (x.1.1.1,x.1.1.2.1.1)) = xs.map (fun x : pwWideValue => (x.1.1.1,x.1.1.2.2.2)) := List.map_congr_left (fun x hx => congrArg (Prod.mk x.1.1.1) (h x hx).1.2.2)
    simp only [pwMixLowAll,pwWideFn,pwMixLowFn,List.map_map,Function.comp_def,← e1,← e2,← e3,and_self]
  · have same : ∀ as, pwMarkSame (pwMarkCombine as) := fun as => congrArg Prod.fst (pwMixCombine_worlds as)
    have z : ∀ i : Nat, pwMarkSame ((fun _ => pwMarkZero) i) := fun _ => rfl
    have pp : ∀ a b, (∀ i, pwMarkSame (a i)) → (∀ i, pwMarkSame (b i)) → ∀ i, pwMarkSame (pwMarkPair a b i) := by
      intro a b ha hb i
      cases i with
      | zero => exact same _
      | succ i => change pwMarkSame (if i%2=0 then a (i/2) else b (i/2)); split <;> first | exact ha _ | exact hb _
    cases xs with
    | nil => simp only [pwWideFn,pwMixTagFn,List.map_nil]; split <;> first | exact z | exact fun _ => same _
    | cons a xs =>
      have ha := (h a (by simp)).2
      cases xs with
      | nil =>
        simp only [pwWideFn,pwMixTagFn,List.map_cons,List.map_nil,Prod.fst,Prod.snd]
        repeat' split
        all_goals first | exact z | exact fun _ => same _ | exact fun i => ha _ | (intro i; have ht := ha i; simp only [pwMarkSame,pwMarkMap] at ht ⊢; rw [ht])
      | cons b xs =>
        have hb := (h b (by simp)).2
        have hbl := (h b (by simp)).1
        cases xs with
        | nil =>
          simp only [pwWideFn,pwMixTagFn,List.map_cons,List.map_nil,Prod.fst,Prod.snd]
          repeat' split
          all_goals first | exact z | exact fun _ => same _ | exact pp _ _ ha hb | exact fun i => ha _ | skip
          · intro i
            have ht := ha i
            simp only [pwMarkSame] at ht ⊢
            simp only [← congrFun hbl.2.1 i,← congrFun hbl.1 i,← congrFun hbl.2.2 i,pwMixScalar_common,ht]
          all_goals intro i; have h1 := ha i; have h2 := hb i; simp only [pwMarkSame] at h1 h2 ⊢; simp only [pwMarkZip,h1,h2]
        | cons c xs =>
          cases xs with
          | nil =>
            simp only [pwWideFn,pwMixTagFn,List.map_cons,List.map_nil,Prod.fst,Prod.snd]
            intro i
            by_cases hi : i = 0
            all_goals repeat' split
            all_goals dsimp only
            all_goals try simp only [hi,if_true,if_false]
            all_goals first | rfl | exact same _ | exact pp _ _ ha z _
          | cons d xs =>
            simp only [pwWideFn,pwMixTagFn,List.map_cons,List.map_nil,Prod.fst,Prod.snd]
            split <;> first | exact z | exact fun _ => same _

theorem pwMixGuess_eq : ∀ full n b u v, svrEq u v → (pwRegMixGuess full full n b u ↔ pwRegMixGuess full full n b v) := by
  intro full n b u v h
  unfold pwRegMixGuess
  rw [pwRegMix_Eq _ _ _ _ _ _ h]
  have h' : pwSignShapeVal u = pwSignShapeVal v := Model.eval_sound pwSignShape_sat _ h
  rw [h']

theorem pwMixGuess_seed : ∀ full n b, pwRegMixGuess full full n b (exN n) := by
  intro full n b
  left
  rw [show exN n = .const (.fresh n) by rfl,pwRegMix_const_tag,if_pos rfl]
  exact ⟨rfl,by decide⟩

theorem pwMixAgree_human : ∀ W tr ws T full ms n b s, Run thy.equations thy.sig thy.protocol W tr ws → pwExtends W tr ws T full ms → pwScalarCoreState b full s W tr → ∀ j t, pwOccurs tr j (pwHuman t) → pwMixAgreeTerm full n b t := by
  intro W tr ws T full ms n b s hr hx hi j t ht
  obtain ⟨r,hr',σ,hσ,g,hg,he,_⟩ := pwOccurrence_origin W tr ws hr j (pwHuman t) ht
  have heR := pwHumanAct_source r hr' g hg he.1.symm
  subst r
  have hgg : g = pwHuman (.var ⟨"pw",.fresh⟩) := by
    simp [rule_client_initialise] at hg
    rcases hg with rfl|rfl
    · have hh : "HumanGenerated" = "NEQ" := congrArg FactSymbol.name he.1; contradiction
    · rfl
  subst g
  have hEq : svrEq t (σ ⟨"pw",.fresh⟩) := (Forall2.cons_iff _).1 he.2 |>.1
  obtain ⟨a,ha⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  rw [ha] at hEq
  have hu := pwOccurs_transport tr j (pwHuman (exN a)) (pwHuman t) ⟨rfl,.cons hEq.symm .nil⟩ ht
  have han : ¬ pwBlindSet full a := fun h => pwRegMix_noblind_human_const _ _ _ _ _ _ hr hx a h ⟨j,hu⟩
  unfold pwMixAgreeTerm
  rw [pwRegMix_Eq full full n b _ _ hEq]
  constructor
  · have clean := (pwBlindClean_ready full (pwMaskVal b false)).2.1 (.fresh a) (by intro k h; cases h; exact han)
    have clean' := (pwBlindClean_ready full (pwMaskVal b true)).2.1 (.fresh a) (by intro k h; cases h; exact han)
    have HB := pwRegMix_blinds_of_clean full full n b (exN a) clean clean'
    have h0 := congrArg Prod.snd (pwRegMix_lower_equal full full n b (exN a) false false)
    have h1 := congrArg Prod.snd (pwRegMix_lower_equal full full n b (exN a) true false)
    have e := h0.trans ((pwScalarClean_human W tr ws b full s hr hi j _ hu).trans h1.symm)
    exact ⟨HB.1,e,e.trans HB.2⟩
  · intro k
    rw [show exN a = .const (.fresh a) by rfl,pwRegMix_const_tag]
    split <;> rfl

theorem pwMixReg_candidates_clean : ∀ full n b (σ : Subst), pwRegMixClean full full n b (pwRegAuth σ) → pwRegMixClean full full n b (σ ⟨"secret",.fresh⟩) → (∀ d : String, d = "1" ∨ d = "2" ∨ d = "3" → pwRegMixClean full full n b (σ ⟨"s_enc" ++ d,.fresh⟩)) → ∀ u ∈ pwRegCandidateTerms σ, pwRegMixClean full full n b u := by
  intro full n b σ ha hs hsh u hu
  let P := pwRegMixClean full full n b
  have ready : pwUniformReady P := pwRegMix_clean_ready ..
  have pc : ∀ c : String, P (exP c) := fun c => pwRegMix_clean_const _ _ _ _ (.pub c) (by intro h; cases h) (by intro k h; cases h)
  have bin (fn : String) (a d : Term) (h1 : P a) (h2 : P d) : P (exBin fn a d) := ready.2.1 ⟨fn,2⟩ [a,d] (by simp [h1,h2])
  have hk : P (pwRegKenc σ) := bin "KDF" _ _ (bin "union" _ _ (bin "union" _ _ (hsh "1" (.inl rfl)) (hsh "2" (.inr (.inl rfl)))) (hsh "3" (.inr (.inr rfl)))) ha
  have hp (d : String) : P (exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP d))) := ready.2.1 ⟨"pk",1⟩ [_] (by simpa only [List.mem_singleton, forall_eq] using bin "KDF" _ _ ha (pc d))
  simp only [pwRegCandidateTerms,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bin "senc" _ _ hs hk
  · exact hs
  · exact hk
  · exact hp _
  · exact hp _
  · exact hp _

theorem pwMixGuess_ctor : ∀ full n b f xs x, f ∈ pwGuessConstructors → f.arity = xs.length → (∀ a ∈ xs, pwMixAgreeTerm full n b a) → x ∈ xs → pwRegMixGuess full full n b x → pwRegMixGuess full full n b (.app f xs) := by
  intro full n b f xs x hf hl hal hx h
  rcases h with hp|hp
  swap
  · right
    rw [pwSignShape_app_eval]
    exact pwSignShape_fn_positive f _ _ hf (List.mem_map_of_mem hx) hp
  let V := pwRegMixVal full full n b
  have comb : pwMarkGood (pwMarkCombine (xs.map fun t => (V t).1.2)) := by
    refine pwMarkCombine_positive (xs.map fun t => (V t).1.2) ?_ (V x).1.2 (List.mem_map.2 ⟨x,hx,rfl⟩) hp
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ha
    exact (hal u hu).2 0
  have hl1 : ∀ (ys : List Term), 1 = ys.length → ∃ a, ys = [a] := fun ys h => List.length_eq_one_iff.mp h.symm
  have hl2 : ∀ (ys : List Term), 2 = ys.length → ∃ a c, ys = [a,c] := by
    intro ys h
    obtain ⟨a,l,rfl,hh⟩ := List.length_eq_succ_iff.mp h.symm
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hh
    exact ⟨a,c,rfl⟩
  have hl3 : ∀ (ys : List Term), 3 = ys.length → ∃ a c d, ys = [a,c,d] := by
    intro ys h
    obtain ⟨a,l,rfl,hh⟩ := List.length_eq_succ_iff.mp h.symm
    obtain ⟨c,d,rfl⟩ := hl2 l hh.symm
    exact ⟨a,c,d,rfl⟩
  simp only [pwGuessConstructors,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with hf|hf|hf|hf|hf|hf|hf <;> subst f
  · obtain ⟨a,c,rfl⟩ := hl2 _ hl
    exact .inl comb
  · obtain ⟨a,rfl⟩ := hl1 _ hl
    exact .inl comb
  · obtain ⟨a,c,rfl⟩ := hl2 _ hl
    exact .inl comb
  · obtain ⟨a,c,d,rfl⟩ := hl3 _ hl
    right
    change (0 : Rat) < 1
    decide
  · obtain ⟨a,rfl⟩ := hl1 _ hl
    left
    have he := congrFun (hal a (by simp)).1.1 0
    change (V a).1.1.2.1.1 0 = (V a).1.1.2.1.2 0 at he
    change pwMarkGood ((if "pk" = "pk" ∧ (V a).1.1.2.1.1 0 = (V a).1.1.2.1.2 0 then fun _ : Nat => pwMarkCombine [(V a).1.2] else fun _ : Nat => pwMarkZero) 0)
    rw [if_pos ⟨rfl,he⟩]
    exact comb
  · obtain ⟨a,c,rfl⟩ := hl2 _ hl
    left
    have eqA := (hal a (by simp)).2 0
    have eqC := (hal c (by simp)).2 0
    change pwMarkGood (pwMarkZip (fun x y => x.abs + y.abs) ((V a).1.2 0) ((V c).1.2 0))
    constructor
    · simp only [pwMarkSame,pwMarkZip] at eqA eqC ⊢
      rw [eqA,eqC]
    · change 0 < ((V a).1.2 0).1.1.abs + ((V c).1.2 0).1.1.abs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · rw [Rat.abs_of_nonneg (Rat.le_of_lt hp.2)]
        exact pwRat_pos_add _ _ hp.2 Rat.abs_nonneg
      · rw [Rat.abs_of_nonneg (Rat.le_of_lt hp.2),Rat.add_comm]
        exact pwRat_pos_add _ _ hp.2 Rat.abs_nonneg
  · obtain ⟨a,c,rfl⟩ := hl2 _ hl
    exact .inl comb

theorem pwSignShape_reg_zero : ∀ (σ : Subst), σ.valuation thy.sig → ∀ t ∈ pwRegCandidateTerms σ, pwSignShapeVal t 0 = 0 := by
  intro σ hσ t ht
  obtain ⟨p,hp⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  obtain ⟨s,hs⟩ := pwFresh_val σ hσ ⟨"secret",.fresh⟩ rfl
  obtain ⟨a,ha⟩ := pwFresh_val σ hσ ⟨"koprf1",.fresh⟩ rfl
  obtain ⟨b,hb⟩ := pwFresh_val σ hσ ⟨"koprf2",.fresh⟩ rfl
  obtain ⟨c,hc⟩ := pwFresh_val σ hσ ⟨"koprf3",.fresh⟩ rfl
  obtain ⟨d,hd⟩ := pwFresh_val σ hσ ⟨"s_enc1",.fresh⟩ rfl
  obtain ⟨e,he⟩ := pwFresh_val σ hσ ⟨"s_enc2",.fresh⟩ rfl
  obtain ⟨f,hf⟩ := pwFresh_val σ hσ ⟨"s_enc3",.fresh⟩ rfl
  have az : (0 : Rat).abs = 0 := Rat.abs_of_nonneg Rat.le_refl
  have u0 : ∀ x y, pwSignShapeVal x 0 = 0 → pwSignShapeVal y 0 = 0 → pwSignShapeVal (exBin "union" x y) 0 = 0 := by
    intro x y hx hy
    change (pwSignShapeVal x 0).abs + (pwSignShapeVal y 0).abs = 0
    rw [hx,hy,az,Rat.add_zero]
  have h0 : ∀ x, pwSignShapeVal x 0 = 0 → pwSignShapeVal (exUn "h" x) 0 = 0 := by
    intro x hx
    change (pwSignShapeVal x 0).abs = 0
    rw [hx,az]
  have k0 : ∀ x y, pwSignShapeVal x 0 = 0 → pwSignShapeVal y 0 = 0 → pwSignShapeVal (exBin "KDF" x y) 0 = 0 := u0
  have pair0 : ∀ x y, pwSignShapeVal x 0 = 0 → pwSignShapeVal y 0 = 0 → pwSignShapeVal (exBin "pair" x y) 0 = 0 := u0
  have enc0 : ∀ x y, pwSignShapeVal x 0 = 0 → pwSignShapeVal y 0 = 0 → pwSignShapeVal (exBin "senc" x y) 0 = 0 := u0
  have pk0 : ∀ x, pwSignShapeVal x 0 = 0 → pwSignShapeVal (exUn "pk" x) 0 = 0 := h0
  have exp0 : ∀ x y, pwSignShapeVal x 0 = 0 → pwSignShapeVal (exBin "exp" x y) 0 = 0 := by
    intro x y hx
    change pwSignShapeVal x 0 * exPos (pwSignShapeVal y 0) = 0
    rw [hx,Rat.zero_mul]
  simp only [pwRegCandidateTerms,pwRegKenc,pwRegAuth,hp,hs,ha,hb,hc,hd,he,hf,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> (repeat' first | rfl | apply u0 | apply h0 | apply k0 | apply pk0 | apply enc0 | apply pair0 | apply exp0)

theorem pwMixGuess_state : ∀ W tr ws, Run thy.equations thy.sig thy.protocol W tr ws → ∀ full n b, (∀ j u, (pwOccurs tr j (kFact u) ∨ pwOccurs tr j (pwHuman u)) → pwMixAgreeTerm full n b u) → ∀ t f, f ∈ W → Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) f → pwRegMixGuess full full n b t := by
  intro W tr ws hr full n b
  let P := pwMixAgreeTerm full n b
  have heq : ∀ u v, svrEq u v → P u → P v := by
    intro u v he hu
    unfold P pwMixAgreeTerm at hu ⊢
    rw [← pwRegMix_Eq _ _ _ _ _ _ he]; exact hu
  have happ : ∀ fn xs, (∀ a ∈ xs, P a) → P (.app fn xs) := by
    intro fn xs h
    unfold P pwMixAgreeTerm
    rw [pwRegMix_app_eval]
    apply pwMixAgree_fn
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ha
    exact h u hu
  let Q := pwRegMixGuess full full n b
  let pred := fun (S : List Fact) (pre : List (List Fact)) => (∀ j u, (pwOccurs pre j (kFact u) ∨ pwOccurs pre j (pwHuman u)) → P u) → ∀ t f, f ∈ S → Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) t) f → Q t
  have step : ∀ S ri U pre ns (acts : List Fact), Run thy.equations thy.sig thy.protocol S pre ns → pred S pre → LStep thy.equations thy.sig thy.protocol S ri U → pred U (pre ++ [acts]) := by
    intro S ri U pre ns acts hrun ih hst hall t f hf he
    have hin : ∀ j u, (pwOccurs pre j (kFact u) ∨ pwOccurs pre j (pwHuman u)) → P u := fun j u h => hall j u (h.imp (pwOccurs_append_intro pre [acts] j _) (pwOccurs_append_intro pre [acts] j _))
    obtain ⟨r,hr',σ,hσ,hEq,hp,hnext⟩ := pwStep_ground_spec S ri U hst
    rcases hnext f hf with ho | ⟨g,hg,heqg⟩
    · exact ih hin t f ho he
    have hh := he.trans heqg
    obtain ⟨v,u,hgu,hcase⟩ := pwGuessCase_sources r hr' g hg hh.1.symm
    obtain ⟨v',u',hgu',hargs⟩ := pwGuessCase_all_inputs r hr' g hg hh.1.symm
    have hvu : v = v' ∧ u = u' := by
      have h := congrArg Fact.args (hgu.symm.trans hgu')
      simpa [pwGuessFact,exA] using h
    rcases hvu with ⟨rfl,rfl⟩
    subst g
    have hr'' : List.Forall₂ svrEq [exN n,t] [σ v,u.subst σ] := hh.2
    simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at hr''
    apply (pwMixGuess_eq full n b _ _ hr''.2).2
    have build : ∀ a, pwGuessFact (.var v) a ∈ r.prems → Q (a.subst σ) := by
      intro a hm
      obtain ⟨w,hw,heq⟩ := hp _ hm
      have ht : Fact.EqE thy.equations thy.sig (pwGuessFact (exN n) (a.subst σ)) ((pwGuessFact (.var v) a).subst σ) := ⟨rfl,.cons hr''.1 (.cons (.refl _) .nil)⟩
      exact ih hin _ w hw (ht.trans heq)
    rcases hcase with rfl | ⟨fn,xs,rfl,hfn,x,hx,hm⟩ | ⟨x,y,rfl,hm,hy⟩
    · exact (pwMixGuess_eq full n b _ _ hr''.1).1 (pwMixGuess_seed full n b)
    · obtain ⟨hbad',_⟩ | ⟨fn',xs',he',hx'⟩ := hargs
      · cases hbad'
      rcases Term.app.inj he' with ⟨rfl,rfl⟩
      have hal : ∀ a ∈ xs, P (a.subst σ) := by
        intro a ha
        rcases hx' a ha with ⟨w,hw⟩ | h | h
        · obtain ⟨m,hms,hrel⟩ := hp _ hw
          exact pwGuessInputs_in_state P heq happ S pre ns hrun hin (σ w) (a.subst σ) m hms hrel
        · obtain ⟨m,hms,hrel⟩ := hp _ h
          obtain ⟨j,hj⟩ := pwIn_state_action S pre ns hrun m hms (a.subst σ) hrel
          exact hin j _ (.inl hj)
        · obtain ⟨m,hms,hrel⟩ := hp _ h
          exact (pwNoPersistentIn S pre ns hrun m hms hrel.1.symm).elim
      rw [Term.subst_app']
      refine pwMixGuess_ctor full n b fn (xs.map (Term.subst σ)) (x.subst σ) hfn ?_ ?_ (List.mem_map_of_mem hx) (build x hm)
      · rw [List.length_map]
        exact pwGuess_ctor_length r hr' _ hg v fn xs rfl
      · intro a ha
        obtain ⟨y,hy,rfl⟩ := List.mem_map.1 ha
        exact hal y hy
    · obtain ⟨m,hms,hrel⟩ := hp _ hy
      obtain ⟨j,hj⟩ := pwIn_state_action S pre ns hrun m hms (y.subst σ) hrel
      exact pwMixGuess_exp full n b (x.subst σ) (y.subst σ) (hin j _ (.inl hj)) (build x hm)
  change pred W tr
  induction hr with
  | nil => intro _ _ _ hf; cases hf
  | step acts prev hs ha hn ih => exact step _ _ _ _ _ acts prev ih hs
  | fresh acts x prev hs ha hx hn ih => exact step _ _ _ _ _ acts prev ih hs

def secFact (id t : Term) : Fact := exA "Secret" false [id, exP "secret", t]

def secScoped : Prop := ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → thy.Admissible (Trace.ofLists tr) → ∀ (σ : Subst) (i j : Nat) (sid : String), σ.valuation thy.sig → pwOccurs tr i (secFact (σ ⟨"pw",.fresh⟩) (σ ⟨"secret",.fresh⟩)) → pwOccurs tr i (pwInvolved (σ ⟨"pw",.fresh⟩) (σ ⟨"sid1",.pub⟩) (σ ⟨"sid2",.pub⟩) (σ ⟨"sid3",.pub⟩)) → exP sid ∈ [σ ⟨"sid1",.pub⟩, σ ⟨"sid2",.pub⟩, σ ⟨"sid3",.pub⟩] → pwScalarNoComp tr (exP sid) → ¬ pwOccurs tr j (kFact (σ ⟨"secret",.fresh⟩))

theorem secLabel_exact : ∀ g ∈ rule_client_register.acts, g.symbol = ⟨"Secret",false,3⟩ → ∀ σ : Subst, svrEq (exP "secret") ((g.subst σ).args[1]?.getD (exP "secret")) → g = secFact (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩) := by
  intro g hg hs σ he
  simp only [rule_client_register,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  repeat' rcases hg with rfl | hg
  all_goals first | contradiction | exact rfl | skip
  all_goals
    have h := pwConst_inj _ _ he
    contradiction

theorem secLabel_match : ∀ (σ : Subst) g id t, g ∈ rule_client_register.acts → Fact.EqE thy.equations thy.sig (secFact id t) (g.subst σ) → g = secFact (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩) ∧ svrEq id (σ ⟨"pw",.fresh⟩) ∧ svrEq t (σ ⟨"secret",.fresh⟩) := by
  intro σ g id t hg he
  have h := he.2
  change List.Forall₂ svrEq [id, exP "secret", t] (g.subst σ).args at h
  cases ha : (g.subst σ).args with
  | nil => rw [ha] at h; cases h
  | cons a as =>
    rw [ha] at h
    cases hb : as with
    | nil => rw [hb] at h; exact False.elim ((Forall2.cons_nil_iff _).1 ((Forall2.cons_iff _).1 h).2)
    | cons b bs =>
      rw [hb] at h
      have hs : svrEq (exP "secret") ((g.subst σ).args[1]?.getD (exP "secret")) := by rw [ha,hb]; exact ((Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 h).2).1
      have H := secLabel_exact g hg he.1.symm σ hs
      subst g
      have ht := he.2
      change List.Forall₂ svrEq [id, exP "secret", t] [σ ⟨"pw",.fresh⟩, exP "secret",σ ⟨"secret",.fresh⟩] at ht
      simp only [Forall2.cons_iff, Forall2.nil_iff, and_true] at ht
      exact ⟨rfl,ht.1,ht.2.2⟩

theorem secScoped_suffices : secScoped → thy.AllTraces lemma_secrecy := by
  intro core n tr hex had
  obtain ⟨S, ts, ns, run, he⟩ := (Theory.traces_iff_run _ _).1 hex
  have hlen : ts.length = n := by simpa using (congrArg List.length he).symm
  subst n
  have ht : tr = Trace.ofLists ts := by apply Vector.toList_inj.mp; exact he
  subst tr
  intro θ
  unfold lemma_secrecy
  simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_10]
  intro id p t hsec
  classical
  by_cases hk : ∃ j, pwOccurs ts j (kFact p.1)
  · obtain ⟨j,hj⟩ := hk
    rw [Formula.sat_act] at hsec
    obtain ⟨i,_,hi⟩ := hsec
    have hs : pwOccurs ts i (secFact id.1 p.1) := hi
    obtain ⟨r,hr,σ,hσ,g,hg,he,hall⟩ := pwOccurrence_origin S ts ns run i _ hs
    have hsrc := pwSecret_source r hr g hg he.1.symm
    subst r
    obtain ⟨rfl,hid,hsec⟩ := secLabel_match σ g id.1 p.1 hg he
    let a := σ ⟨"sid1",.pub⟩
    let b := σ ⟨"sid2",.pub⟩
    let c := σ ⟨"sid3",.pub⟩
    obtain ⟨a',ha'⟩ := pwPub_val σ hσ ⟨"sid1",.pub⟩ rfl
    obtain ⟨b',hb'⟩ := pwPub_val σ hσ ⟨"sid2",.pub⟩ rfl
    obtain ⟨c',hc'⟩ := pwPub_val σ hσ ⟨"sid3",.pub⟩ rfl
    let v := pwInvolved (.var ⟨"pw",.fresh⟩) (.var ⟨"sid1",.pub⟩) (.var ⟨"sid2",.pub⟩) (.var ⟨"sid3",.pub⟩)
    have hv : pwOccurs ts i (pwInvolved (σ ⟨"pw",.fresh⟩) a b c) := hall v (by decide)
    have hi' : pwOccurs ts i (secFact (σ ⟨"pw",.fresh⟩) (σ ⟨"secret",.fresh⟩)) := hall _ hg
    have hj' : pwOccurs ts j (kFact (σ ⟨"secret",.fresh⟩)) := by
      obtain ⟨as,has,u,hu,hrel⟩ := hj
      exact ⟨as,has,u,hu,Fact.EqE.trans (g := kFact p.1) ⟨rfl,.cons hsec.symm .nil⟩ hrel⟩
    have hcomp : ∃ x y z, pwOccurs ts x (pwComp (exP a')) ∧ pwOccurs ts y (pwComp (exP b')) ∧ pwOccurs ts z (pwComp (exP c')) := by
      by_contra hn
      obtain ⟨sid,hmem,hno⟩ := pwMissing_compromise ts a' b' c' hn
      have hmem' : exP sid ∈ [a,b,c] := by
        change exP sid ∈ [σ _,σ _,σ _]
        rw [ha',hb',hc']
        exact List.mem_map_of_mem hmem
      exact core S ts ns run had σ i j sid hσ hi' hv hmem' hno hj'
    obtain ⟨x,y,z,hx,hy,hz⟩ := hcomp
    have hv' : pwOccurs ts i (pwInvolved id.1 (exP a') (exP b') (exP c')) := by
      obtain ⟨as,has,u,hu,hrel⟩ := hv
      refine ⟨as,has,u,hu,Fact.EqE.trans (g := pwInvolved (σ ⟨"pw",.fresh⟩) a b c) ⟨rfl,?_⟩ hrel⟩
      change List.Forall₂ svrEq [id.1,exP a',exP b',exP c'] [σ ⟨"pw",.fresh⟩,σ ⟨"sid1",.pub⟩,σ ⟨"sid2",.pub⟩,σ ⟨"sid3",.pub⟩]
      rw [ha',hb',hc']
      exact .cons hid (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil)))
    right
    refine ⟨⟨exP a',⟨rfl,rfl⟩,by simp [exP]⟩, ⟨exP b',⟨rfl,rfl⟩,by simp [exP]⟩, ⟨exP c',⟨rfl,rfl⟩,by simp [exP]⟩, exAt i, exAt x, exAt y, exAt z, ⟨⟨?_,?_⟩,?_⟩, ?_⟩
    · rw [Formula.sat_act]; exact ⟨i,rfl,hv'⟩
    · rw [Formula.sat_act]; exact ⟨x,rfl,hx⟩
    · rw [Formula.sat_act]; exact ⟨y,rfl,hy⟩
    · rw [Formula.sat_act]; exact ⟨z,rfl,hz⟩
  · left
    rintro ⟨t',h⟩
    rw [Formula.sat_act] at h
    obtain ⟨j,_,hj⟩ := h
    exact hk ⟨j,hj⟩

abbrev secSigCarrier := ExCarrier × ExCarrier × ExCarrier × ExCarrier

def secZero : ExCarrier := fun _ => 0

def secRawTag (p : Bool) : ExCarrier := fun i => if p ∧ i = 0 then 1 else 0

def secTagPair (a b : ExCarrier) : ExCarrier
  | 0 => 0
  | i+1 => exPair a b i

def secEmbed (a : ExCarrier) (r : Rat) : ExCarrier
  | 0 => r
  | i+1 => exPair a secZero i

def secAuthFn (f : FunctionSymbol) (xs : List ExCarrier) : ExCarrier :=
  match xs with
  | [a] => if f.name = "fst" then pwTaggedFst a else if f.name = "snd" then pwTaggedSnd a else
      if f.name = "h" then fun _ => a 1 else if f.name = "getMessage" then a else exMFn' f xs
  | [a,b] => if f.name = "pair" then secTagPair a b else if f.name = "senc" then secTagPair a secZero else
      if f.name = "sdec" then pwTaggedFst a else if f.name = "KDF" then a else exMFn' f xs
  | _ => exMFn' f xs

def secSigMark (key msg : ExCarrier) : Rat := if key 0 ≠ 0 ∧ msg 0 = 1 then 1 else 0

def secSigFn (f : FunctionSymbol) (xs : List secSigCarrier) : secSigCarrier :=
  let as := xs.map Prod.fst
  let bs := xs.map (fun z => z.2.1)
  let cs := xs.map (fun z => z.2.2.1)
  let ds := xs.map (fun z => z.2.2.2)
  (secAuthFn f as,
   (match xs with | [a] => if f.name = "pk" then a.1 else secAuthFn f bs | _ => secAuthFn f bs),
   (match xs with
    | [a] => if f.name = "getMessage" then pwTaggedFst a.2.2.1 else secAuthFn f cs
    | [m,_,k] => if f.name = "revealSign" then secEmbed m.2.2.1 (secSigMark k.1 m.2.1) else secAuthFn f cs
    | _ => secAuthFn f cs),
   (match xs with
    | [s,m,_,k] => if f.name = "revealVerify" then (if s.2.2.1 0 = secSigMark k.2.1 m.2.1 then secZero else fun _ => 1) else secAuthFn f ds
    | _ => secAuthFn f ds))

def secSigModel (n : String) : Model :=
  ⟨secSigCarrier, fun c => (secRawTag (decide (c = .fresh n)),secRawTag (decide (c = .pub "adv")),secZero,secZero), secSigFn⟩

def secSigEval (n : String) (t : Term) : secSigCarrier := (secSigModel n).eval (fun _ => (secZero,secZero,secZero,secZero)) t

def secSigClean (n : String) (t : Term) : Prop := (secSigEval n t).1 = secZero ∧ (secSigEval n t).2.2.1 = secZero

abbrev secAuthValue := ExCarrier × ExCarrier
abbrev secGateValue := secAuthValue × ExCarrier × (ExCarrier × ExCarrier) × ExCarrier

def secGateNeeds (a : secAuthValue) (p : ExCarrier) : Prop := a.1 0 ≠ a.2 0 ∧ p 0 = 1

def secGateFn (f : FunctionSymbol) (xs : List secGateValue) : secGateValue :=
  ((secAuthFn f (xs.map fun z => z.1.1),secAuthFn f (xs.map fun z => z.1.2)),
   (match xs with | [a] => if f.name = "pk" then fun i => if a.1.1 i = a.1.2 i then 0 else 1 else secAuthFn f (xs.map fun z => z.2.1) | _ => secAuthFn f (xs.map fun z => z.2.1)),
   (match xs with
    | [a] => if f.name = "getMessage" then (pwTaggedFst a.2.2.1.1,pwTaggedFst a.2.2.1.2) else (secAuthFn f (xs.map fun z => z.2.2.1.1),secAuthFn f (xs.map fun z => z.2.2.1.2))
    | [m,_,k] => if f.name = "revealSign" then (secEmbed m.2.2.1.1 0,secEmbed m.2.2.1.2 (if k.1.1 0 ≠ k.1.2 0 ∧ m.2.1 0 = 1 then 1 else 0)) else (secAuthFn f (xs.map fun z => z.2.2.1.1),secAuthFn f (xs.map fun z => z.2.2.1.2))
    | _ => (secAuthFn f (xs.map fun z => z.2.2.1.1),secAuthFn f (xs.map fun z => z.2.2.1.2))),
   (match xs with
    | [s,m,_,k] => if f.name = "revealVerify" then (if k.2.1 0 = 1 ∧ m.2.1 0 = 1 ∧ s.2.2.1.1 0 = s.2.2.1.2 0 then fun _ => 1 else secZero) else secAuthFn f (xs.map fun z => z.2.2.2)
    | _ => secAuthFn f (xs.map fun z => z.2.2.2)))

def secGateModel (n : String) : Model :=
  ⟨secGateValue, fun c => ((secZero,secRawTag (decide (c = .fresh n))),secRawTag (decide (c = .pub "adv")),(secZero,secZero),secZero), secGateFn⟩
def secGateEval (n : String) (t : Term) : secGateValue := (secGateModel n).eval (fun _ => ((secZero,secZero),secZero,(secZero,secZero),secZero)) t

def secGateClean (n : String) (t : Term) : Prop := (secGateEval n t).1.1 = (secGateEval n t).1.2 ∧ (secGateEval n t).2.2.1.1 = (secGateEval n t).2.2.1.2

def secAuthModel (C : Const → ExCarrier) : Model := ⟨ExCarrier,C,secAuthFn⟩

theorem secTagPair_fst : ∀ a b, pwTaggedFst (secTagPair a b) = a := by
  intro a b; funext i; change exPair a b (2*i) = a i; simp [exPair]

theorem secTagPair_snd : ∀ a b, pwTaggedSnd (secTagPair a b) = b := by
  intro a b; funext i; change exPair a b (2*i+1) = b i
  have hn : (2*i+1)/2 = i := by omega
  simp [exPair,hn]

theorem secEmbed_fst : ∀ a r, pwTaggedFst (secEmbed a r) = a := by
  intro a r; funext i; change exPair a secZero (2*i) = a i; simp [exPair]

theorem secAuthModel_sat : ∀ C, (secAuthModel C).Satisfies thy.equations := by
  intro C e he ρ
  have h0 := pwModel_reconst C e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
  all_goals first | exact h0 | exact secTagPair_fst _ _ | exact secTagPair_snd _ _ | rfl

theorem secGate_sat_auth : ∀ n e, e ∈ thy.equations → ∀ ρ : Var → secGateValue, ((secGateModel n).eval ρ e.lhs).1 = ((secGateModel n).eval ρ e.rhs).1 := by
  intro n e he ρ
  have h1 := secAuthModel_sat (fun _ => secZero) e he (fun v => (ρ v).1.1)
  have h2 := secAuthModel_sat (fun _ => secZero) e he (fun v => (ρ v).1.2)
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> exact Prod.ext h1 h2

theorem secGate_sat_probe : ∀ n e, e ∈ thy.equations → ∀ ρ : Var → secGateValue, ((secGateModel n).eval ρ e.lhs).2.1 = ((secGateModel n).eval ρ e.rhs).2.1 := by
  intro n e he ρ
  have h := secAuthModel_sat (fun _ => secZero) e he (fun v => (ρ v).2.1)
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> first | exact h | rfl

theorem secGate_sat_verify : ∀ n e, e ∈ thy.equations → ∀ ρ : Var → secGateValue, ((secGateModel n).eval ρ e.lhs).2.2.2 = ((secGateModel n).eval ρ e.rhs).2.2.2 := by
  intro n e he ρ
  have h := secAuthModel_sat (fun _ => secZero) e he (fun v => (ρ v).2.2.2)
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
  all_goals first | exact h | rfl | skip
  let k := ρ ⟨"sk",.msg⟩
  let m := ρ ⟨"m",.msg⟩
  change (if (if k.1.1 0 = k.1.2 0 then (0:Rat) else 1) = 1 ∧ m.2.1 0 = 1 ∧ (0:Rat) = (if k.1.1 0 ≠ k.1.2 0 ∧ m.2.1 0 = 1 then 1 else 0) then fun _ => 1 else secZero) = secZero
  by_cases hK : k.1.1 0 = k.1.2 0 <;> by_cases hM : m.2.1 0 = 1 <;> simp [hK,hM]

theorem secGate_sat_signature : ∀ n e, e ∈ thy.equations → ∀ ρ : Var → secGateValue, ((secGateModel n).eval ρ e.lhs).2.2.1 = ((secGateModel n).eval ρ e.rhs).2.2.1 := by
  intro n e he ρ
  have h1 := secAuthModel_sat (fun _ => secZero) e he (fun v => (ρ v).2.2.1.1)
  have h2 := secAuthModel_sat (fun _ => secZero) e he (fun v => (ρ v).2.2.1.2)
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e
  all_goals first | exact Prod.ext h1 h2 | rfl | skip
  let m := ρ ⟨"m",.msg⟩
  let k := ρ ⟨"sk",.msg⟩
  exact Prod.ext (secEmbed_fst m.2.2.1.1 0) (secEmbed_fst m.2.2.1.2 (if k.1.1 0 ≠ k.1.2 0 ∧ m.2.1 0 = 1 then 1 else 0))

theorem secGate_sat : ∀ n, (secGateModel n).Satisfies thy.equations := by
  intro n e he ρ
  exact Prod.ext (secGate_sat_auth n e he ρ) (Prod.ext (secGate_sat_probe n e he ρ) (Prod.ext (secGate_sat_signature n e he ρ) (secGate_sat_verify n e he ρ)))

theorem secGate_clean_eq : ∀ n a b, svrEq a b → (secGateClean n a ↔ secGateClean n b) := by
  intro n a b h
  have h1 : secGateEval n a = secGateEval n b := Model.eval_sound (secGate_sat n) _ h
  unfold secGateClean; rw [h1]

theorem secGate_own_key : ∀ n a d, (secGateEval n (exUn "pk" (exBin "KDF" (exUn "h" (exBin "pair" (exN n) a)) d))).2.1 0 = 1 := by
  intro n a d
  change (if secTagPair ((secGateEval n (exN n)).1.1) ((secGateEval n a).1.1) 1 = secTagPair ((secGateEval n (exN n)).1.2) ((secGateEval n a).1.2) 1 then (0:Rat) else 1) = 1
  simp [secTagPair,exPair,secGateEval, secGateModel,secRawTag,exN,secZero]

theorem secGate_challenge_probe : ∀ n c s b, (secGateEval n (exUn "h" (exBin "pair" (exP c) (exBin "pair" s b)))).2.1 0 = if c = "adv" then 1 else 0 := by
  intro n c s b
  change secTagPair (secRawTag (decide (Const.pub c = .pub "adv"))) ((secGateEval n (exBin "pair" s b)).2.1) 1 = _
  simp [secTagPair,exPair,secRawTag]

theorem secGate_verify_barrier : ∀ n sig c r k, secGateClean n sig → (secGateEval n c).2.1 0 = 1 → (secGateEval n k).2.1 0 = 1 → ¬ svrEq (.app ⟨"revealVerify",4⟩ [sig,c,r,k]) (.app ⟨"true",0⟩ []) := by
  intro n sig c r k hs hc hk he
  have h : secGateEval n (.app ⟨"revealVerify",4⟩ [sig,c,r,k]) = secGateEval n (.app ⟨"true",0⟩ []) := Model.eval_sound (secGate_sat n) _ he
  have h0 := congrArg (fun z : secGateValue => z.2.2.2) h
  change (if (secGateEval n k).2.1 0 = 1 ∧ (secGateEval n c).2.1 0 = 1 ∧ (secGateEval n sig).2.2.1.1 0 = (secGateEval n sig).2.2.1.2 0 then (fun _ => (1:Rat)) else secZero) = secZero at h0
  rw [if_pos ⟨hk,hc,congrFun hs.2 0⟩] at h0
  exact (by decide : (1:Rat) ≠ 0) (congrFun h0 0)

theorem secGate_eval_app : ∀ n f xs, secGateEval n (.app f xs) = secGateFn f (xs.map (secGateEval n)) := by
  intro n f xs
  exact Model.eval_app (secGateModel n) _ f xs

theorem secGate_clean_app : ∀ n f xs, (∀ a ∈ xs, secGateClean n a) → secGateClean n (.app f xs) := by
  intro n f xs h
  have ha : ((xs.map (secGateEval n)).map (fun z => z.1.1)) = ((xs.map (secGateEval n)).map (fun z => z.1.2)) := by simp only [List.map_map]; exact List.map_congr_left (fun a ha => (h a ha).1)
  have hb : ((xs.map (secGateEval n)).map (fun z => z.2.2.1.1)) = ((xs.map (secGateEval n)).map (fun z => z.2.2.1.2)) := by simp only [List.map_map]; exact List.map_congr_left (fun a ha => (h a ha).2)
  unfold secGateClean
  rw [secGate_eval_app]
  constructor
  · exact congrArg (secAuthFn f) ha
  · cases xs with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil =>
        have h1 := (h a (by simp)).2
        simp only [List.map_cons,List.map_nil,secGateFn]
        rw [h1]
        split <;> rfl
      | cons b xs =>
        cases xs with
        | nil => exact congrArg (secAuthFn f) hb
        | cons c xs =>
          cases xs with
          | nil =>
            have h2 := (h a (by simp)).2
            have hc := congrFun (h c (by simp)).1 0
            simp only [List.map_cons,List.map_nil,secGateFn]
            split
            · simp [h2,hc]
            · exact congrArg (secAuthFn f) hb
          | cons d xs => exact congrArg (secAuthFn f) hb

theorem secGate_clean_ready : ∀ n, pwUniformReady (secGateClean n) := by
  intro n
  refine ⟨secGate_clean_eq n,secGate_clean_app n,?_⟩
  intro a b h
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have h1 := congrArg pwTaggedFst h.1
    change pwTaggedFst (secTagPair _ _) = pwTaggedFst (secTagPair _ _) at h1
    rw [secTagPair_fst,secTagPair_fst] at h1
    exact h1
  · have h1 := congrArg pwTaggedFst h.2
    change pwTaggedFst (secTagPair _ _) = pwTaggedFst (secTagPair _ _) at h1
    rw [secTagPair_fst,secTagPair_fst] at h1
    exact h1
  · have h1 := congrArg pwTaggedSnd h.1
    change pwTaggedSnd (secTagPair _ _) = pwTaggedSnd (secTagPair _ _) at h1
    rw [secTagPair_snd,secTagPair_snd] at h1
    exact h1
  · have h1 := congrArg pwTaggedSnd h.2
    change pwTaggedSnd (secTagPair _ _) = pwTaggedSnd (secTagPair _ _) at h1
    rw [secTagPair_snd,secTagPair_snd] at h1
    exact h1

theorem secGate_const : ∀ n c, c ≠ .fresh n → secGateClean n (.const c) := by
  intro n c hc
  refine ⟨?_,rfl⟩
  funext i
  change 0 = secRawTag (decide (c = .fresh n)) i
  simp [hc, secRawTag]

theorem secGate_hash_fresh : ∀ n p, secGateClean n (exUn "h" (exN p)) := by
  intro n p
  refine ⟨?_,rfl⟩
  funext i
  change (0:Rat) = secRawTag (decide (Const.fresh p = .fresh n)) 1
  simp [secRawTag]

theorem secGate_pk : ∀ n a, secGateClean n (exUn "pk" a) := by
  intro n a; exact ⟨rfl,rfl⟩

theorem secGate_cipher : ∀ n a b, secGateClean n a → secGateClean n (exBin "senc" a b) := by
  intro n a b h
  exact ⟨congrArg (fun v => secTagPair v secZero) h.1,congrArg (fun v => secTagPair v secZero) h.2⟩

theorem secGate_sign_other_client : ∀ n m a k, secGateClean n m → (secGateEval n m).2.1 0 ≠ 1 → secGateClean n (.app ⟨"revealSign",3⟩ [m,a,k]) := by
  intro n m a k h hc
  refine ⟨h.1,?_⟩
  change secEmbed (secGateEval n m).2.2.1.1 0 = secEmbed (secGateEval n m).2.2.1.2 (if (secGateEval n k).1.1 0 ≠ (secGateEval n k).1.2 0 ∧ (secGateEval n m).2.1 0 = 1 then 1 else 0)
  rw [h.2, if_neg (fun z => hc z.2)]

theorem secGuessRegistration : pwProtectedRegistrationFirstGate := by
  intro U V W T pre tr full vs ws ms ri acts σ sid n g t hpre hst ha hn hVW hWT had hcomp hno hfirst hmask hσ hEq hpw hsid hg hmatch fb hfb heb
  obtain ⟨d,b,hd,hs,hb,hFr⟩ := pwProtectedRegistration_oprf_fresh σ sid hσ hsid
  have hVW' : pwExtends U pre vs W tr ws := pwExtends_trans _ _ _ _ _ _ _ _ _ (.step acts .same hst ha hn) hVW
  have hVF : pwExtends V (pre ++ [acts]) vs T full ms := pwExtends_trans _ _ _ _ _ _ _ _ _ hVW hWT
  have hUF : pwExtends U pre vs T full ms := pwExtends_trans _ _ _ _ _ _ _ _ _ hVW' hWT
  have hbNot := pwOprf_not_blinding_name U V T pre full vs ms ri acts σ b hpre hst ha hn hVF hEq hFr
  obtain ⟨suf,hfull⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hVF
  have cert : pwMixAuthCertificate full n (pwRegAuth σ) := by
    rw [hfull]
    exact pwMix_auth_certificate_of_step U pre ri V acts suf σ n hst ha hEq hpw
  have hcert := cert
  obtain ⟨i,hi,_⟩ := hcert
  have hFresh : ∀ (a : String), a = "1" ∨ a = "2" ∨ a = "3" → ∀ (s : String), s = "koprf" ∨ s = "s_enc" → frFact (.var ⟨s ++ a,.fresh⟩) ∈ rule_client_register.prems := by
    intro a h s k
    rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl <;> decide
  have hBlind : ∀ v : Var, frFact (.var v) ∈ rule_client_register.prems → ∀ m, σ v = exN m → ¬ pwBlindSet full m := by
    intro v hv m hm
    have hh := Multiset.mem_map_of_mem (Fact.subst σ) hv
    change frFact (σ v) ∈ (rule_client_register.subst σ).prems at hh
    rw [hm] at hh
    exact pwOprf_not_blinding_name U V T pre full vs ms ri acts σ m hpre hst ha hn hVF hEq hh
  have hAuth : pwRegMixClean full full n b (pwRegAuth σ) := by
    apply pwMixAuth_dark _ _ _ _ _ hσ _ (fun _ => ⟨d,hd,hb⟩)
    intro a h
    obtain ⟨m,hm⟩ := pwFresh_val σ hσ ⟨"koprf"++a,.fresh⟩ rfl
    exact ⟨m,hm,hBlind _ (hFresh a h _ (.inl rfl)) m hm⟩
  have hsc := pwScalarCore_from_registration U V W T pre tr full vs ws ms ri acts σ sid b d hpre hst ha hn hVW hWT had hcomp hno hσ hEq hd hs hb hFr
  have hW := pwExtends_replay U pre vs W tr ws hVW' hpre
  have hMix := pwMixMark_run W tr ws hW T full ms hWT n b i (pwRegAuth σ) hi hbNot cert hAuth hno hfirst
  have hMixPre := pwMixMark_run U pre vs hpre T full ms hUF n b i (pwRegAuth σ) hi hbNot cert hAuth (fun j h => hno j (pwLift_occurs_extends _ _ _ _ _ _ hVW' j _ h)) (fun j v h => hfirst j v (pwLift_occurs_extends _ _ _ _ _ _ hVW' j _ h))
  have hSec : pwRegMixClean full full n b (σ ⟨"secret",.fresh⟩) := by
    let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
    have hp : p ∈ rule_client_register.prems := by decide
    have hmp : p.subst σ ∈ (rule_client_register.subst σ).prems := Multiset.mem_map_of_mem _ hp
    obtain ⟨u,hu,he⟩ := hEq.2.1.symm.mem hmp
    have hU := hst.mem_prem hu
    exact (pwUniformFact_transport _ (pwRegMix_clean_ready full full n b).1 _ _ he (hMixPre.1 u hU)).2 rfl _ rfl
  have hShare : ∀ a : String, a = "1" ∨ a = "2" ∨ a = "3" → pwRegMixClean full full n b (σ ⟨"s_enc" ++ a,.fresh⟩) := by
    intro a h
    have hh := hFresh a h _ (.inr rfl)
    exact pwMixFresh_clean_at _ _ _ _ σ _ hσ rfl (pwFresh_use_target_name U pre vs ri V acts rule_client_register σ n T full ms i _ hpre hst ha hEq hh hVF hn hi (by decide)) (hBlind _ hh)
  have hAgree : ∀ j u, (pwOccurs tr j (kFact u) ∨ pwOccurs tr j (pwHuman u)) → pwMixAgreeTerm full n b u := by
    intro j u h
    rcases h with h|h
    · exact pwMixAgree_of_clean _ _ _ _ (hMix.2 j u h) (hsc.1.2.1 j u h)
    · exact pwMixAgree_human W tr ws T full ms n b sid hW hWT hsc j u h
  have hG := pwMixGuess_state W tr ws hW full n b hAgree t fb hfb heb
  obtain ⟨u,hu,heu⟩ := pwRegCandidate_terms_exact σ g t hg hmatch
  have hBad := (pwMixGuess_eq full n b t u heu).1 hG
  have hClean := pwMixReg_candidates_clean full n b σ hAuth hSec hShare u hu
  rcases hBad with h|h
  · have h0 := (hClean.2 0).1
    have hp := h.2
    change 0 < ((pwRegMixVal full full n b u).1.2 0).1.1 at hp
    rw [h0] at hp
    exact Rat.lt_irrefl hp
  · rw [pwSignShape_reg_zero σ hσ u hu] at h
    exact Rat.lt_irrefl h

theorem secPrequantumGuessGate : pwGuessGate := by
  intro S tr ns hr T full ms hx had n sid i a b c hse hin hsid hcomp hno j0 t0 hguess0
  obtain ⟨j,t,X,xs,hguess,_,hfirst,_⟩ := pwFirstGuess_prefix S tr ns n hr ⟨j0,t0,hguess0⟩
  obtain ⟨W,ws,hw,hwx,⟨fc,hfc,hec⟩,⟨fb,hfb,heb⟩⟩ := pwGuessEvent_aligned_prestate S tr ns hr j n t hguess
  have hnp : ∀ k, ¬ pwOccurs (tr.take j) k pwPQ := fun k h => hno k (pwLift_occurs_extends _ _ _ _ _ _ hwx k _ h)
  obtain ⟨U,V,pre,vs,ri,acts,σ,g,hpr,hst,ha,hn,hcand,hσ,hEq,hg,hmatch⟩ := pwGuessState_aligned_registration W (tr.take j) ws hw hnp n t fc fb hfc hfb hec heb
  have hWF := pwExtends_trans _ _ _ _ _ _ _ _ _ hwx hx
  have hVF := pwExtends_trans _ _ _ _ _ _ _ _ _ hcand hWF
  have hmask := pwNoPriorGuess_masked_knowledge W (tr.take j) ws T full ms hw hWF n i hse hnp hfirst
  have hacts : ∀ f ∈ rule_client_register.acts, pwOccurs (tr.take j) pre.length (f.subst σ) := fun f hf => pwLift_occurs_extends _ _ _ _ _ _ hcand _ _ (pwStep_ground_actions U ri V pre acts rule_client_register σ hEq ha hst f hf)
  have hpath := pwGuessPath_state W (tr.take j) ws hw n t fb hfb heb
  have hval := pwRegister_guess_same_password W (tr.take j) ws hw T full ms hWF n i hse σ g pre.length t hσ hg hmatch hpath hacts
  let pf := pwFact (.var ⟨"pw",.fresh⟩) (.var ⟨"pw",.fresh⟩)
  have hp : pf ∈ rule_client_register.acts := by decide
  have hp' : pf.subst σ = pwFact (exN n) (exN n) := by
    change pwFact (σ ⟨"pw",.fresh⟩) (σ ⟨"pw",.fresh⟩) = _
    rw [hval]
  have hactual := pwLift_occurs_extends _ _ _ _ _ _ hWF _ _ (hacts pf hp)
  rw [hp'] at hactual
  have hrunfull := pwExtends_replay S tr ns T full ms hx hr
  have hid := (pwClientZero_registration_invariant T full ms hrunfull n).2.2 i pre.length hse hactual
  rw [hid] at hin
  have hin' : pwOccurs [acts] 0 (pwInvolved (exN n) (exP a) (exP b) (exP c)) := by
    obtain ⟨s,he⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hVF
    rw [he] at hin
    have hl : pre.length < (pre ++ [acts]).length := by simp
    have hm := (pwOccurs_append_left _ _ _ _ hl).1 hin
    rcases pwOccurs_snoc_cases _ _ _ _ hm with h | h
    · exact (Nat.lt_irrefl _ (pwOccurs_strict_bound _ _ _ h)).elim
    · exact h.2
  obtain ⟨h1,h2,h3⟩ := pwRegistration_fixed_involved ri σ acts n a b c hEq ha hσ hin'
  have hmem : exP sid ∈ [σ ⟨"sid1",.pub⟩,σ ⟨"sid2",.pub⟩,σ ⟨"sid3",.pub⟩] := by
    rw [h1,h2,h3]
    exact List.mem_map_of_mem hsid
  exact secGuessRegistration U V W T pre (tr.take j) full vs ws ms ri acts σ sid n g t hpr hst ha hn hcand hWF had hcomp hnp hfirst hmask hσ hEq hval hmem hg hmatch fb hfb heb

def secClientID (full : List (List Fact)) (f : Fact) : Prop :=
  f.symbol.name ∈ (["Client_0","Client_1","Client_2"] : List String) → ∀ u xs, List.Forall₂ svrEq f.args (u :: xs) → ¬ svrEq u (exP "adv")

theorem secClientID_transport : ∀ full f g, Fact.EqE thy.equations thy.sig f g → secClientID full g → secClientID full f := by
  intro full f g he h hn u xs hx
  have hh : Fact.EqE thy.equations thy.sig f ⟨f.symbol,u::xs⟩ := ⟨rfl,hx⟩
  exact h ((congrArg FactSymbol.name he.1) ▸ hn) u xs (he.symm.trans hh).2

theorem secClientID_sources : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ g ∈ r.concs, g.symbol.name ∈ (["Client_0","Client_1","Client_2"] : List String) → (∃ xs, g.args = .var ⟨"cid",.pub⟩ :: xs) ∧ (r = rule_client_initialise ∨ ∃ p ∈ r.prems, p.symbol.name ∈ (["Client_0","Client_1","Client_2"] : List String) ∧ ∃ xs, p.args = .var ⟨"cid",.pub⟩ :: xs) := by
  intro r hr g hg hs
  have triv : (∀ f ∈ r.concs, f.symbol.name ∉ (["Client_0","Client_1","Client_2"] : List String)) → False := fun h => h g hg hs
  rcases hr with hr|hr
  · rcases Theory.mem_allRules.1 hr with hh|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hh
      repeat' rcases hh with hh | hh
      all_goals try subst r
      all_goals try (exfalso; apply triv; decide)
      · simp only [rule_client_initialise,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl|rfl
        · exact ⟨⟨_,rfl⟩,.inl rfl⟩
        · contradiction
      · have ht : ∀ f ∈ rule_client_register.concs, f.symbol.name ∈ (["Client_0","Client_1","Client_2"] : List String) → f = exA "Client_1" true [.var ⟨"cid",.pub⟩,.var ⟨"pw",.fresh⟩] := by decide
        rw [ht _ hg hs]
        exact ⟨⟨_,rfl⟩,.inr ⟨pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩),by decide,by decide,_,rfl⟩⟩
      · have ht : ∀ f ∈ rule_client_reconstruct_phase1.concs, f.symbol.name ∈ (["Client_0","Client_1","Client_2"] : List String) → f = pwClientTwo (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"sid1",.pub⟩) (.var ⟨"sid2",.pub⟩) (.var ⟨"sid3",.pub⟩) (.var ⟨"b",.fresh⟩) := by decide
        rw [ht _ hg hs]
        exact ⟨⟨_,rfl⟩,.inr ⟨exA "Client_1" true [.var ⟨"cid",.pub⟩,.var ⟨"pw",.fresh⟩],by decide,by decide,_,rfl⟩⟩
    all_goals try (exfalso; apply triv; decide)
    · exfalso; apply triv; simp [MD.fn,kFact]
  · have hh : r = freshRule := hr
    subst r
    exfalso; exact triv (by decide)

theorem secClientID_step : ∀ S pre ri U (acts : List Fact) full, thy.Admissible (Trace.ofLists full) → (∃ tail, full = (pre ++ [acts]) ++ tail) → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ f ∈ S, secClientID full f) → ∀ f ∈ U, secClientID full f := by
  intro S pre ri U acts full had ⟨tail,ht⟩ hst ha ih f hf
  obtain ⟨r,hr,σ,hσ,he,hp,hnext⟩ := pwStep_ground_spec S ri U hst
  rcases hnext f hf with hf|⟨g,hg,hfg⟩
  · exact ih f hf
  apply secClientID_transport _ _ _ hfg
  intro ht' u xs hu
  obtain ⟨⟨ys,hy⟩,hs⟩ := secClientID_sources r hr g hg ht'
  rw [Fact.subst_args,hy,List.map_cons,Term.subst_var'] at hu
  have hcid := ((Forall2.cons_iff _).1 hu).1
  have neq : ¬ svrEq (σ ⟨"cid",.pub⟩) (exP "adv") := by
    rcases hs with rfl|⟨p,hpm,hpn,zs,hz⟩
    · apply pwScalarNEQ_cid full pre.length σ had hσ
      let v := exA "NEQ" false [.var ⟨"cid",.pub⟩,exP "adv"]
      have ha' : pwOccurs (pre ++ [acts]) pre.length (v.subst σ) := pwStep_ground_actions _ _ _ _ _ _ _ he ha hst v (by decide)
      rw [ht]; exact pwOccurs_append_intro _ _ _ _ ha'
    · obtain ⟨q,hq,heq⟩ := hp p hpm
      have hid := secClientID_transport _ _ _ heq (ih q hq)
      apply hid hpn (σ ⟨"cid",.pub⟩) (zs.map (Term.subst σ))
      have hq' := (Fact.EqE.refl thy.equations thy.sig (p.subst σ)).2
      rw [Fact.subst_args,hz] at hq' ⊢
      exact hq'
  intro bad
  exact neq (.trans hcid bad)

theorem secGate_blinded : ∀ n p b, secGateClean n (exBin "exp" (exUn "h" (exN p)) b) := by
  intro n p b
  have hx : (secGateEval n (exUn "h" (exN p))).1.2 = secZero := by
    funext i
    change secRawTag (decide (Const.fresh p = .fresh n)) 1 = 0
    simp [secRawTag]
  refine ⟨?_,?_⟩
  · funext i
    change 0 * exPos ((secGateEval n b).1.1 i) = (secGateEval n (exUn "h" (exN p))).1.2 i * exPos ((secGateEval n b).1.2 i)
    rw [hx]; exact (Rat.zero_mul _).trans (Rat.zero_mul _).symm
  · funext i
    change 0 * exPos ((secGateEval n b).2.2.1.1 i) = 0 * exPos ((secGateEval n b).2.2.1.2 i)
    simp [Rat.zero_mul]

theorem secGate_step : ∀ S pre ns ri U (acts : List Fact) T full ms n i, Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (pre ++ [acts]) ns T full ms → pwOccurs full i (pwFact (exN n) (exN n)) → (∀ j, ¬ pwOccurs (pre ++ [acts]) j pwPQ) → (∀ j t, ¬ pwOccurs (pre ++ [acts]) j (exA "BruteforceAttack" false [exN n,t])) → (∀ f ∈ S, secClientID full f) → pwUniformRunState (secGateClean n) S pre → pwUniformRunState (secGateClean n) U (pre ++ [acts]) := by
  intro S pre ns ri U acts T full ms n i hr hs ha hn hx hreg hno hguess hcid hi
  let P := secGateClean n
  have ready : pwUniformReady P := secGate_clean_ready n
  obtain ⟨r,hr',σ,hσ,he,hpr,_⟩ := pwStep_ground_spec S ri U hs
  have hp : pwUniformPrem P r σ := by
    intro p hm
    obtain ⟨f,hf,heq⟩ := hpr p hm
    exact pwUniformFact_transport P ready.1 _ _ heq (hi.1 f hf)
  have pub : ∀ v, v.sort = .pub → P (σ v) := by
    intro v hv
    obtain ⟨p,hp⟩ := pwPub_val σ hσ v hv
    rw [hp]
    exact secGate_const n (.pub p) (by intro h; cases h)
  have cleanFr : ∀ v, v.sort = .fresh → σ v ≠ exN n → P (σ v) := by
    intro v hv hv'
    obtain ⟨p,hp⟩ := pwFresh_val σ hσ v hv
    rw [hp]
    exact secGate_const n (.fresh p) (fun h => hv' (hp.trans (congrArg Term.const h)))
  have fr : ∀ v : Var, v.sort = .fresh → r.name ≠ rule_client_initialise.name → frFact (.var v) ∈ r.prems → P (σ v) := by
    intro v hv h1 hm
    exact cleanFr v hv (pwFresh_use_target_name S pre ns ri U acts r σ n T full ms i v hr hs ha he hm hx hn hreg h1)
  have bin (fn : String) (a d : Term) (h1 : P a) (h2 : P d) : P (exBin fn a d) := ready.2.1 ⟨fn,2⟩ [a,d] (by simp [h1,h2])
  have hash (a : Term) (h : P a) : P (exUn "h" a) := ready.2.1 ⟨"h",1⟩ [a] (by simp [h])
  have blind : pwUniformClientOne P σ := by
    obtain ⟨p,hpv⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
    unfold pwUniformClientOne
    rw [hpv]
    exact secGate_blinded n p _
  have md (hm : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f, r = MD.fn f) : pwUniformConc P r σ := by
    apply pwUniform_md_cases P _ σ ready hm _ (fun _ => pub _ rfl) hp
    intro h; subst r; exact fr _ rfl (by decide) (by decide)
  refine pwUniform_advance P S pre ri U acts r σ ready hs ha he ?_ hi
  rcases hr' with hr'|hr'
  · rcases Theory.mem_allRules.1 hr' with hr'|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
    · refine pwUniform_protocol_cases_both P r σ hr' ready pub (secGate_const _ (.pub "adv") (by intro h; cases h)) (bin "exp") ?_ ?_ ?_ ?_ ?_ ?_ hp
      · intro h; subst r
        exact cleanFr _ rfl (pwInit_secret_not_registered_pw S pre ns ri U acts σ n T full ms i hr hs ha he hσ hx hn hreg)
      · intro h; subst r
        apply cleanFr _ rfl
        intro hv
        let z := exA "BruteforceAttack" false [.var ⟨"v",.fresh⟩,.var ⟨"t",.msg⟩]
        have hh := pwStep_ground_actions S ri U pre acts _ σ he ha hs z (by decide)
        change pwOccurs (pre ++ [acts]) pre.length (exA "BruteforceAttack" false [σ ⟨"v",.fresh⟩,σ ⟨"t",.msg⟩]) at hh
        rw [hv] at hh
        exact hguess _ _ hh
      · intro h; subst r
        refine ⟨?_,?_,fun d _ => secGate_pk n _⟩
        · intro d hd
          constructor <;> (apply fr _ rfl (by decide); rcases hd with rfl|rfl|rfl <;> decide)
        · let z := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
          exact secGate_cipher n _ _ ((hp z (by decide)).2 rfl _ rfl)
      · exact fun _ => blind
      · intro h; subst r
        let z := pwClientTwo (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"sid1",.pub⟩) (.var ⟨"sid2",.pub⟩) (.var ⟨"sid3",.pub⟩) (.var ⟨"b",.fresh⟩)
        obtain ⟨u,hu,heu⟩ := hpr z (by decide)
        have hc0 := secClientID_transport _ _ _ heu (hcid u hu)
        obtain ⟨c,hc⟩ := pwPub_val σ hσ ⟨"cid",.pub⟩ rfl
        have hneq : c ≠ "adv" := by
          intro hh
          apply hc0 (by change "Client_2" ∈ _; decide) (σ ⟨"cid",.pub⟩) _ (Fact.EqE.refl _ _ (z.subst σ)).2
          rw [hc,hh]; exact .refl _
        have pay : ∀ v r d, P (pwPhaseTwoPayload σ v r d) := by
          intro v r d
          unfold pwPhaseTwoPayload
          refine bin "pair" _ _ (secGate_sign_other_client n _ _ _ ?_ ?_) (secGate_pk n _)
          · exact hash _ (bin "pair" _ _ (pub _ rfl) (bin "pair" _ _ (pub _ rfl) blind))
          · unfold pwPhaseTwoChallenge pwChallengeTerm
            rw [hc,secGate_challenge_probe,if_neg hneq]
            decide
        exact ⟨pay _ _ _,pay _ _ _,pay _ _ _⟩
      · intro hm; exact hno pre.length (pwStep_ground_actions S ri U pre acts r σ he ha hs pwPQ hm)
    · exact md (.inl rfl)
    · exact md (.inr (.inl rfl))
    · exact md (.inr (.inr (.inl rfl)))
    · exact md (.inr (.inr (.inr (.inl rfl))))
    · exact md (.inr (.inr (.inr (.inr ⟨f,rfl⟩))))
  · have h : r = freshRule := hr'
    subst r
    intro g hg
    simp [freshRule] at hg
    subst g
    exact pwUniform_triv P _ (by change "Fr" ∉ pwMaskNames; decide) (by change "Fr" ≠ "Client_0"; decide)

theorem secGate_run : ∀ S pre ns, Run thy.equations thy.sig thy.protocol S pre ns → ∀ T full ms, pwExtends S pre ns T full ms → thy.Admissible (Trace.ofLists full) → ∀ n i, pwOccurs full i (pwFact (exN n) (exN n)) → (∀ j, ¬ pwOccurs pre j pwPQ) → (∀ j t, ¬ pwOccurs pre j (exA "BruteforceAttack" false [exN n,t])) → (∀ f ∈ S, secClientID full f) ∧ pwUniformRunState (secGateClean n) S pre := by
  intro S pre ns hr
  induction hr with
  | nil =>
    intro T full ms hx had n i hreg hno hg
    simp [pwUniformRunState,pwOccurs]
  | @step S pre ns ri U acts hr hs ha hn ih =>
    intro T full ms hx had n i hreg hno hg
    have ext : pwExtends S pre ns T full ms := pwExtends_trans _ _ _ _ _ _ _ _ _ (.step acts .same hs ha hn) hx
    obtain ⟨hc,hu⟩ := ih T full ms ext had n i hreg (fun j h => hno j (pwOccurs_append_intro _ _ _ _ h)) (fun j t h => hg j t (pwOccurs_append_intro _ _ _ _ h))
    exact ⟨secClientID_step _ _ _ _ _ _ had (pwExtends_trace_prefix _ _ _ _ _ _ hx) hs ha hc,secGate_step _ _ _ _ _ _ _ _ _ _ _ hr hs ha hn hx hreg hno hg hc hu⟩
  | @fresh S pre ns ri U acts x hr hs ha hf hnx ih =>
    intro T full ms hx had n i hreg hno hg
    have ext : pwExtends S pre ns T full ms := pwExtends_trans _ _ _ _ _ _ _ _ _ (.fresh acts x .same hs ha hf hnx) hx
    obtain ⟨hc,hu⟩ := ih T full ms ext had n i hreg (fun j h => hno j (pwOccurs_append_intro _ _ _ _ h)) (fun j t h => hg j t (pwOccurs_append_intro _ _ _ _ h))
    refine ⟨secClientID_step _ _ _ _ _ _ had (pwExtends_trace_prefix _ _ _ _ _ _ hx) hs ha hc, ?_⟩
    have fr := pwStep_protocol_or_fresh S ri U hs
    rcases fr with hn|⟨q,rfl⟩
    · exact (hs.not_newFresh hn _ hf).elim
    have hnil : acts = [] := by simpa using ha.symm
    subst acts
    constructor
    · intro f hf
      rcases hs.mem_succ hf with hf|hf
      · exact hu.1 f hf
      · have hff : f = frFact (exN q) := by simpa using hf
        subst f
        exact pwUniform_triv _ _ (by change "Fr" ∉ pwMaskNames; decide) (by change "Fr" ≠ "Client_0"; decide)
    · intro j v hv
      rcases pwOccurs_snoc_cases _ _ _ _ hv with ha'|ha'
      · exact hu.2 j v ha'
      · exact (by simpa [pwOccurs] using ha'.2 : False).elim

def secSealFn (f : FunctionSymbol) (xs : List ExCarrier) : ExCarrier :=
  match xs with
  | [a] => if f.name = "pk" then a else if f.name = "h" then secZero else secAuthFn f xs
  | [a,b] => if f.name = "senc" then secTagPair (fun i => a i - b i) secZero
      else if f.name = "sdec" then fun i => pwTaggedFst a i + b i else secAuthFn f xs
  | _ => secAuthFn f xs

def secSealModel (a b : String) (flip : Bool) : Model :=
  ⟨ExCarrier, fun c _ => if flip ∧ (c = .fresh a ∨ c = .fresh b) then 1 else 0, secSealFn⟩
def secSealEval (a b : String) (flip : Bool) (t : Term) : ExCarrier := (secSealModel a b flip).eval (fun _ => secZero) t
def secSealClean (a b : String) (t : Term) : Prop := secSealEval a b false t = secSealEval a b true t

def secRegPacket (c o e k : Term) : Term := exBin "pair" c (exBin "pair" o (exBin "pair" e k))
def secRegKey (σ : Subst) (d : String) : Term := exUn "pk" (exBin "KDF" (pwRegAuth σ) (exP d))

def secSealRoute (a b n : String) (full : List (List Fact)) (s : String) (u v m : Term) : Prop :=
  secSealClean a b m ∨
    (svrEq v (exP s) ∧ ¬ svrEq u (exP "adv") ∧ ∃ c o e k, svrEq m (secRegPacket c o e k) ∧ secSealClean a b c ∧ secSealClean a b o ∧ secSealClean a b k ∧ (secGateEval n k).2.1 0 = 1) ∨
    (svrEq u (exP s) ∧ pwScalarClient full v)

def secSealShape (a b n : String) (full : List (List Fact)) (s : String) (σ₀ : Subst) (sym : FactSymbol) (xs : List Term) : Prop :=
  let P := secSealClean a b
  let reserve := fun u e k => P e ∨ (svrEq u (exP s) ∧ (secGateEval n k).2.1 0 = 1)
  match sym.name,xs with
  | "Out", [m] | "In", [m] | "K", [m] | "HumanGenerated", [m] | "Factor", [m] => P m
  | "SCOut", [u,v,m] | "SCIn", [u,v,m] => secSealRoute a b n full s u v m
  | "SCKnows", [u,m] => P m ∨ pwScalarNoComp full u
  | "Server_1", [u,_,o,e,k] => pwScalarServer full u ∧ P o ∧ P k ∧ reserve u e k
  | "Server_2", [u,_,e,k,_] => pwScalarServer full u ∧ P k ∧ reserve u e k
  | "Client_0", [c,p,m] => P m ∨ (svrEq c (σ₀ ⟨"cid",.pub⟩) ∧ svrEq p (exN n) ∧ svrEq m (exN a))
  | _, _ => True

def secSealFact (a b n : String) (full : List (List Fact)) (s : String) (σ₀ : Subst) (f : Fact) : Prop :=
  ∀ xs, List.Forall₂ svrEq f.args xs → secSealShape a b n full s σ₀ f.symbol xs

theorem secSeal_sat : ∀ a b k, (secSealModel a b k).Satisfies thy.equations := by
  intro a b k e he ρ
  have h := secAuthModel_sat (fun _ => secZero) e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  repeat' rcases he with he | he
  all_goals try subst e
  all_goals first | exact h | skip
  funext i
  change pwTaggedFst (secTagPair (fun i => ρ ⟨"x.1",.msg⟩ i - ρ ⟨"x.2",.msg⟩ i) secZero) i + ρ ⟨"x.2",.msg⟩ i = ρ ⟨"x.1",.msg⟩ i
  rw [secTagPair_fst]
  exact Rat.sub_add_cancel

theorem secSeal_const : ∀ a b c, c ≠ .fresh a → c ≠ .fresh b → secSealClean a b (.const c) := by
  intro a b c ha hb
  funext i
  change (0:Rat) = if true ∧ (c = .fresh a ∨ c = .fresh b) then 1 else 0
  simp [ha,hb]

theorem secSeal_raw : ∀ a b, ¬ secSealClean a b (exN a) := by
  intro a b h
  have h0 := congrFun h 0
  change (0:Rat) = (if true ∧ (Const.fresh a = .fresh a ∨ Const.fresh a = .fresh b) then 1 else 0) at h0
  simp at h0

theorem secSeal_hash : ∀ a b t, secSealClean a b (exUn "h" t) := by
  intro a b t; exact rfl

theorem secSeal_unpk : ∀ a b t, secSealClean a b (exUn "pk" t) → secSealClean a b t := by
  intro a b t h; exact h

theorem secSeal_clean_ready : ∀ a b, pwUniformReady (secSealClean a b) := by
  intro a b
  refine ⟨?_,?_,?_⟩
  · intro u v he
    have h0 : secSealEval a b false u = secSealEval a b false v := Model.eval_sound (secSeal_sat a b false) _ he
    have h1 : secSealEval a b true u = secSealEval a b true v := Model.eval_sound (secSeal_sat a b true) _ he
    unfold secSealClean; rw [h0,h1]
  · intro f xs h
    change secSealEval a b false (.app f xs) = secSealEval a b true (.app f xs)
    have ev (k : Bool) : secSealEval a b k (.app f xs) = secSealFn f (xs.map (secSealEval a b k)) := Model.eval_app (secSealModel a b k) _ f xs
    rw [ev,ev]
    exact congrArg (secSealFn f) (List.map_congr_left h)
  · intro u v h
    have h0 := congrArg pwTaggedFst h
    have h1 := congrArg pwTaggedSnd h
    change pwTaggedFst (secTagPair (secSealEval a b false u) (secSealEval a b false v)) = pwTaggedFst (secTagPair (secSealEval a b true u) (secSealEval a b true v)) at h0
    change pwTaggedSnd (secTagPair (secSealEval a b false u) (secSealEval a b false v)) = pwTaggedSnd (secTagPair (secSealEval a b true u) (secSealEval a b true v)) at h1
    rw [secTagPair_fst,secTagPair_fst] at h0
    rw [secTagPair_snd,secTagPair_snd] at h1
    exact ⟨h0,h1⟩

theorem secSeal_reg_key : ∀ a b σ d, secSealClean a b (secRegKey σ d) := by
  intro a b σ d
  change secSealClean a b (exUn "h" (exBin "pair" (σ ⟨"pw",.fresh⟩) (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (exBin "sadd" (σ ⟨"koprf1",.fresh⟩) (exBin "sadd" (σ ⟨"koprf2",.fresh⟩) (σ ⟨"koprf3",.fresh⟩))))))
  exact secSeal_hash a b _

theorem secReveal_admissible : ∀ full (a c r k : Dom thy.sig .msg) j, thy.Admissible (Trace.ofLists full) → pwOccurs full j (exA "REVEAL_VERIFY" false [a.1,c.1,r.1,k.1]) → svrEq (.app ⟨"revealVerify",4⟩ [a.1,c.1,r.1,k.1]) (.app ⟨"true",0⟩ []) := by
  intro full a c r k j had ho
  have hR := had restriction_REVEAL_VERIFY (by simp [thy])
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  have h' := hR θ a c r k (exAt j)
  change (Formula.act ⟨⟨"REVEAL_VERIFY",false,4⟩,[exT "sig",exT "c",exT "R",exT "kvfy"]⟩ "i").sat thy.equations thy.sig (Trace.ofLists full) _ → svrEq (.app ⟨"revealVerify",4⟩ [a.1,c.1,r.1,k.1]) (.app ⟨"true",0⟩ []) at h'
  apply h'
  exact pwOccurs_sat full ⟨"REVEAL_VERIFY",false,4⟩ [exT "sig",exT "c",exT "R",exT "kvfy"] j _ "i" rfl ho

theorem secNoPQ_before_server : ∀ full pre j, thy.Admissible (Trace.ofLists full) → (∃ tail, full = pre ++ tail) → pre.length ≤ j → pwOccurs full j (exA "ServerAction" false []) → ∀ i, ¬ pwOccurs pre i pwPQ := by
  intro full pre j had ⟨tail,ht⟩ hj ⟨aj,haj,g,hg,he⟩ i hi
  have hi' := pwOccurs_strict_bound _ _ _ hi
  have hi'' : pwOccurs full i pwPQ := ht.symm ▸ pwOccurs_append_intro _ tail _ _ hi
  obtain ⟨ai,hai,f,hf,hfe⟩ := hi''
  have hz : ∀ u v : Fact, u.args = [] → Fact.EqE thy.equations thy.sig u v → u = v := by
    intro u v hu h
    cases u with
    | mk a us =>
      cases v with
      | mk b vs =>
        obtain ⟨hs,hl⟩ := h
        change a = b at hs; subst b
        change us = [] at hu; subst us
        cases hl; rfl
  have h1 : pwPQ ∈ ai := (hz _ _ rfl hfe).symm ▸ hf
  have h2 : exA "ServerAction" false [] ∈ aj := (hz _ _ rfl he).symm ▸ hg
  have H := svrOffline_positions full i j ai aj had hai haj h1 h2
  omega

def secScope (full : List (List Fact)) (n sid : String) : Prop := ∃ a b c : String, ∃ i : Nat,
  pwOccurs full i (pwFact (exN n) (exN n)) ∧ pwOccurs full i (pwInvolved (exN n) (exP a) (exP b) (exP c)) ∧
  sid ∈ [a,b,c] ∧ pwScalarNoComp full (exP sid)

def secVerifyChallenge (σ : Subst) : Term := exUn "h" (exBin "pair" (σ ⟨"client",.pub⟩) (exBin "pair" (σ ⟨"sid",.pub⟩) (σ ⟨"bhpw",.msg⟩)))

theorem secVerify_not_adv : ∀ S pre ns ri U (acts : List Fact) T full ms n sid (σ : Subst), Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (pre ++ [acts]) ns T full ms → thy.Admissible (Trace.ofLists full) → secScope full n sid → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (rule_server_reconstruct_phase2.subst σ) → (secGateEval n (σ ⟨"kvfy",.msg⟩)).2.1 0 = 1 → ¬ svrEq (σ ⟨"client",.pub⟩) (exP "adv") := by
  rintro S pre ns ri U acts T full ms n sid σ hr hs ha hn hx had ⟨a,b,c,i,hi,hin,hmem,hcomp⟩ hσ he hkey hbad
  have ext : pwExtends S pre ns T full ms := pwExtends_trans _ _ _ _ _ _ _ _ _ (.step acts .same hs ha hn) hx
  have lift : ∀ f ∈ rule_server_reconstruct_phase2.acts, pwOccurs full pre.length (f.subst σ) := fun f hf => pwLift_occurs_extends _ _ _ _ _ _ hx _ _ (pwStep_ground_actions _ _ _ _ _ _ _ he ha hs f hf)
  have hserver : pwOccurs full pre.length (exA "ServerAction" false []) := lift (exA "ServerAction" false []) (by decide)
  have nopq := secNoPQ_before_server full pre pre.length had (pwExtends_trace_prefix _ _ _ _ _ _ ext) (Nat.le_refl _) hserver
  have nog := secPrequantumGuessGate S pre ns hr T full ms ext had n sid i a b c hi hin hmem hcomp nopq
  have inv := (secGate_run S pre ns hr T full ms ext had n i hi nopq nog).2.1
  let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"sig",.msg⟩) (.var ⟨"R",.msg⟩)]
  have hp : p.subst σ ∈ (rule_server_reconstruct_phase2.subst σ).prems := Multiset.mem_map_of_mem _ (by decide : p ∈ rule_server_reconstruct_phase2.prems)
  obtain ⟨f,hf,hfe⟩ := he.2.1.symm.mem hp
  have hP := pwUniformFact_transport _ (secGate_clean_eq n) _ _ hfe (inv _ (hs.mem_prem hf))
  have hp' : secGateClean n (exBin "pair" (σ ⟨"sig",.msg⟩) (σ ⟨"R",.msg⟩)) := hP.1 (by change "SCIn" ∈ pwMaskNames; decide) _ (by simp [p,exA,exBin])
  have hsig := ((secGate_clean_ready n).2.2 _ _ hp').1
  obtain ⟨cl,hcl⟩ := pwPub_val σ hσ ⟨"client",.pub⟩ rfl
  have hcl' : cl = "adv" := by rw [hcl] at hbad; have H := pwConst_inj _ _ hbad; injection H
  have hclient : σ ⟨"client",.pub⟩ = exP "adv" := hcl.trans (congrArg exP hcl')
  have hprobe : (secGateEval n (secVerifyChallenge σ)).2.1 0 = 1 := by
    unfold secVerifyChallenge
    rw [hclient,secGate_challenge_probe,if_pos rfl]
  let msg (v : String) : Dom thy.sig .msg := ⟨σ ⟨v,.msg⟩,⟨(hσ.2 ⟨v,.msg⟩).2,hσ.1 ⟨v,.msg⟩⟩,(hσ.2 ⟨v,.msg⟩).1⟩
  let w := exUn "h" (exBin "pair" (.var ⟨"client",.pub⟩) (exBin "pair" (.var ⟨"sid",.pub⟩) (.var ⟨"bhpw",.msg⟩)))
  have wmsg : svrMsg (w.subst σ) := svrMsg_subst _ hσ.2 _ (by simp [w,svrMsg,exUn,exBin,Term.wellSorted,thy])
  let dc : Dom thy.sig .msg := ⟨w.subst σ,⟨wmsg.2,Term.ground_subst hσ.1 w⟩,wmsg.1⟩
  let f := exA "REVEAL_VERIFY" false [.var ⟨"sig",.msg⟩,w,.var ⟨"R",.msg⟩,.var ⟨"kvfy",.msg⟩]
  have ho : pwOccurs full pre.length (exA "REVEAL_VERIFY" false [(msg "sig").1,dc.1,(msg "R").1,(msg "kvfy").1]) := lift f (by decide)
  exact secGate_verify_barrier n _ _ _ _ hsig hprobe hkey (secReveal_admissible full (msg "sig") dc (msg "R") (msg "kvfy") pre.length had ho)

theorem secSealRoute_eq : ∀ a b n full s u v m u' v' m', svrEq u u' → svrEq v v' → svrEq m m' → (secSealRoute a b n full s u v m ↔ secSealRoute a b n full s u' v' m') := by
  intro a b n full s u v m u' v' m' hu hv hm
  have imp : ∀ u v m u' v' m', svrEq u u' → svrEq v v' → svrEq m m' → secSealRoute a b n full s u v m → secSealRoute a b n full s u' v' m' := by
    intro u v m u' v' m' hu hv hm h
    rcases h with h | ⟨h1,h2,c,o,e,k,h3,h4,h5,h6,h7⟩ | ⟨h1,h2,h3⟩
    · exact .inl ((secSeal_clean_ready a b).1 _ _ hm |>.1 h)
    · exact .inr (.inl ⟨hv.symm.trans h1,fun h => h2 (hu.trans h),c,o,e,k,hm.symm.trans h3,h4,h5,h6,h7⟩)
    · exact .inr (.inr ⟨hu.symm.trans h1,fun h => h2 ((pwScalarServer_eq full _ _ hv).2 h),fun h => h3 (hv.trans h)⟩)
  exact ⟨imp _ _ _ _ _ _ hu hv hm,imp _ _ _ _ _ _ hu.symm hv.symm hm.symm⟩

theorem secSealFact_intro : ∀ a b n full s σ sym args, secSealShape a b n full s σ sym args → secSealFact a b n full s σ ⟨sym,args⟩ := by
  intro a b n full s σ sym args hp xs h
  rcases sym with ⟨nm,p,k⟩
  change secSealShape a b n full s σ ⟨nm,p,k⟩ xs
  have ce := (secSeal_clean_ready a b).1
  have gt : ∀ x y, svrEq x y → ((secGateEval n x).2.1 0 = 1 → (secGateEval n y).2.1 0 = 1) := by
    intro x y he
    have he' : secGateEval n x = secGateEval n y := Model.eval_sound (secGate_sat n) _ he
    rw [he']; exact id
  by_cases h0 : nm = "Out" ∨ nm = "In" ∨ nm = "K" ∨ nm = "HumanGenerated" ∨ nm = "Factor"
  · rcases h0 with rfl|rfl|rfl|rfl|rfl <;> cases h <;> try trivial
    all_goals rename_i h; cases h <;> first | exact (ce _ _ ‹_›).1 hp | trivial
  by_cases h1 : nm = "SCIn" ∨ nm = "SCOut"
  · rcases h1 with rfl|rfl <;> cases h <;> try trivial
    all_goals
      rename_i h; cases h <;> try trivial
      rename_i h; cases h <;> try trivial
      rename_i h; cases h <;> first | exact (secSealRoute_eq a b n full s _ _ _ _ _ _ ‹_› ‹_› ‹_›).1 hp | trivial
  by_cases h2 : nm = "SCKnows"
  · subst nm
    cases h <;> try trivial
    rename_i h; cases h <;> try trivial
    rename_i h; cases h <;> try trivial
    exact hp.imp (fun h => (ce _ _ ‹_›).1 h) (fun h => (pwScalarNoComp_eq full _ _ ‹_›).1 h)
  by_cases h3 : nm = "Server_1" ∨ nm = "Server_2" ∨ nm = "Client_0"
  · have res : ∀ u u' e e' k k', svrEq u u' → svrEq e e' → svrEq k k' → (secSealClean a b e ∨ (svrEq u (exP s) ∧ (secGateEval n k).2.1 0 = 1)) → (secSealClean a b e' ∨ (svrEq u' (exP s) ∧ (secGateEval n k').2.1 0 = 1)) := by
      intro u u' e e' k k' hU hE hK hs
      exact hs.imp ((ce _ _ hE).1) (fun ⟨h,h'⟩ => ⟨hU.symm.trans h,gt _ _ hK h'⟩)
    rcases h3 with rfl|rfl|rfl <;> cases h <;> try trivial
    · iterate 5 (rename_i h; cases h <;> try trivial)
      exact ⟨(pwScalarServer_eq full _ _ ‹_›).1 hp.1,(ce _ _ ‹_›).1 hp.2.1,(ce _ _ ‹_›).1 hp.2.2.1,res _ _ _ _ _ _ ‹_› ‹_› ‹_› hp.2.2.2⟩
    · iterate 5 (rename_i h; cases h <;> try trivial)
      exact ⟨(pwScalarServer_eq full _ _ ‹_›).1 hp.1,(ce _ _ ‹_›).1 hp.2.1,res _ _ _ _ _ _ ‹_› ‹_› ‹_› hp.2.2⟩
    · iterate 3 (rename_i h; cases h <;> try trivial)
      exact hp.imp (fun hz => (ce _ _ ‹_›).1 hz) (fun ⟨x,y,z⟩ => ⟨EqE.trans (EqE.symm ‹_›) x,EqE.trans (EqE.symm ‹_›) y,EqE.trans (EqE.symm ‹_›) z⟩)
  · push_neg at h0 h1 h3
    simp [secSealShape,h0.1,h0.2.1,h0.2.2.1,h0.2.2.2.1,h0.2.2.2.2,h1.1,h1.2,h2,h3.1,h3.2.1,h3.2.2]

def secSealState (a b n : String) (full : List (List Fact)) (s : String) (σ₀ : Subst) (S : List Fact) (pre : List (List Fact)) : Prop :=
  (∀ f ∈ S, secSealFact a b n full s σ₀ f) ∧ ∀ j m, pwOccurs pre j (kFact m) → secSealClean a b m

def secSealPrem (a b n : String) (full : List (List Fact)) (s : String) (σ₀ : Subst) (r : Rule) (σ : Subst) : Prop :=
  ∀ g ∈ r.prems, secSealShape a b n full s σ₀ g.symbol (g.args.map (Term.subst σ))

def secSealConc (a b n : String) (full : List (List Fact)) (s : String) (σ₀ : Subst) (r : Rule) (σ : Subst) : Prop :=
  ∀ g ∈ r.concs, secSealShape a b n full s σ₀ g.symbol (g.args.map (Term.subst σ))

def secSealNames := (["Out","In","K","HumanGenerated","Factor","SCOut","SCIn","SCKnows","Server_1","Server_2","Client_0"] : List String)

theorem secSealFact_transport : ∀ a b n full s σ f g, Fact.EqE thy.equations thy.sig f g → secSealFact a b n full s σ g → secSealFact a b n full s σ f := by
  intro a b n full s σ f g h hg xs he
  rw [h.1]
  exact hg xs (h.symm.trans (show Fact.EqE thy.equations thy.sig f ⟨f.symbol,xs⟩ from ⟨rfl,he⟩)).2

theorem secSealShape_triv : ∀ a b n full s σ sym xs, sym.name ∉ secSealNames → secSealShape a b n full s σ sym xs := by
  intro a b n full s σ sym xs h
  simp only [secSealNames,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  simp [secSealShape,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2]

theorem secSeal_advance : ∀ a b n full s τ S pre ri U (acts : List Fact) (r : Rule) (σ : Subst), LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ri.EqE thy.equations thy.sig (r.subst σ) → secSealConc a b n full s τ r σ → secSealState a b n full s τ S pre → secSealState a b n full s τ U (pre ++ [acts]) := by
  intro a b n full s τ S pre ri U acts r σ hs ha he hc hi
  refine ⟨?_,?_⟩
  · intro f hf
    rcases hs.mem_succ hf with hp|hp
    · exact hi.1 f hp
    · obtain ⟨u,hu,hfu⟩ := he.2.2.2.mem hp
      rw [Rule.subst_concs] at hu
      obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hu
      exact secSealFact_transport _ _ _ _ _ _ _ _ hfu (secSealFact_intro _ _ _ _ _ _ _ _ (hc g hg))
  · intro i u hu
    rcases pwOccurs_snoc_cases _ _ _ _ hu with h|⟨_,h⟩
    · exact hi.2 i u h
    · obtain ⟨f,hf,he⟩ := pwK_step_has_knowledge S ri U acts hs ha u h
      exact secSealFact_transport _ _ _ _ _ _ _ _ he (hi.1 f hf) [u] (.cons (.refl _) .nil)

theorem secSealMD : ∀ a b n full s τ (r : Rule) (σ : Subst), (r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f, r = MD.fn f) → σ.valuation thy.sig → (r = MD.fresh → secSealClean a b (σ ⟨"x.0",.fresh⟩)) → secSealPrem a b n full s τ r σ → secSealConc a b n full s τ r σ := by
  intro a b n full s τ r σ hr hσ hfr hp g hg
  rcases hr with rfl|rfl|rfl|rfl|⟨f,rfl⟩
  · simp [MD.out] at hg; subst g
    exact hp (exA "Out" false [MD.x 0]) (by decide)
  · simp [MD.inn] at hg; subst g
    exact hp (kFact (MD.x 0)) (by decide)
  · simp [MD.fresh] at hg; subst g
    exact hfr rfl
  · simp [MD.pub] at hg; subst g
    obtain ⟨p,hp⟩ := pwPub_val σ hσ ⟨"x.0",.pub⟩ rfl
    change secSealClean a b (σ ⟨"x.0",.pub⟩)
    rw [hp]; exact secSeal_const _ _ _ (by intro h; cases h) (by intro h; cases h)
  · simp [MD.fn] at hg; subst g
    change secSealClean a b ((Term.app f (MD.args f.arity)).subst σ)
    rw [Term.subst_app']
    apply (secSeal_clean_ready a b).2.1
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ht
    apply hp (kFact u)
    exact Multiset.mem_coe.2 (List.mem_map_of_mem hu)

theorem secSealNetwork : ∀ a b n full s τ (r : Rule) (σ : Subst), (r = rule_eavesdrop_server ∨ r = rule_impersonate_server ∨ r = rule_adversary_send ∨ r = rule_adversary_recv) → pwScope full s → secSealPrem a b n full s τ r σ → (r = rule_eavesdrop_server → ∃ i, pwOccurs full i (pwComp (σ ⟨"server",.pub⟩))) → secSealConc a b n full s τ r σ := by
  intro a b n full s τ r σ hr hscope hp hcomp g hg
  rcases hr with rfl|rfl|rfl|rfl
  · simp [rule_eavesdrop_server] at hg; subst g
    have hm : secSealClean a b (σ ⟨"msg",.msg⟩) ∨ pwScalarNoComp full (σ ⟨"server",.pub⟩) := hp (exA "SCKnows" true [.var ⟨"server",.pub⟩,.var ⟨"msg",.msg⟩]) (by decide)
    obtain ⟨i,hi⟩ := hcomp rfl
    exact hm.resolve_right (fun nh => nh i hi)
  · simp [rule_impersonate_server] at hg; subst g
    exact .inl (hp (exA "In" false [.var ⟨"msg",.msg⟩]) (by decide))
  · simp [rule_adversary_send] at hg; subst g
    exact .inl (hp (exA "In" false [.var ⟨"msg",.msg⟩]) (by decide))
  · simp [rule_adversary_recv] at hg; subst g
    have hm : secSealRoute a b n full s (σ ⟨"sender",.pub⟩) (exP "adv") (σ ⟨"msg",.msg⟩) := hp (exA "SCIn" false [.var ⟨"sender",.pub⟩,exP "adv",.var ⟨"msg",.msg⟩]) (by decide)
    rcases hm with h|⟨he,_,_⟩|⟨_,_,he⟩
    · exact h
    · exact (hscope.2.1 (by injection (pwConst_inj _ _ he).symm)).elim
    · exact (he (.refl _)).elim

theorem secSealForward : ∀ T full ms, Run thy.equations thy.sig thy.protocol T full ms → thy.Admissible (Trace.ofLists full) → ∀ a b n s τ (σ : Subst) i, pwScope full s → σ.valuation thy.sig → pwOccurs full i (exA "Communication" false [σ ⟨"sender",.pub⟩,σ ⟨"receiver",.pub⟩]) → secSealPrem a b n full s τ rule_forward σ → secSealConc a b n full s τ rule_forward σ := by
  intro T full ms hrun had a b n s τ σ i hsc hσ hcom hp g hg
  have hm : secSealRoute a b n full s (σ ⟨"sender",.pub⟩) (σ ⟨"receiver",.pub⟩) (σ ⟨"msg",.msg⟩) := hp (exA "SCOut" false [.var ⟨"sender",.pub⟩,.var ⟨"receiver",.pub⟩,.var ⟨"msg",.msg⟩]) (by decide)
  have hn : secSealClean a b (σ ⟨"msg",.msg⟩) ∨ (pwScalarNoComp full (σ ⟨"sender",.pub⟩) ∧ pwScalarNoComp full (σ ⟨"receiver",.pub⟩)) := by
    rcases hm with h|⟨hv,_,_⟩|⟨hu,hv,_⟩
    · exact .inl h
    · have hServ := (pwScalarServer_eq full _ _ hv).2 hsc.1
      have hNot := pwScalarServerExclusion T full ms hrun had σ ⟨"sender",.pub⟩ ⟨"receiver",.pub⟩ i hσ rfl rfl hcom hServ
      exact .inr ⟨pwScalarComp_server T full ms hrun _ hNot,(pwScalarNoComp_eq full _ _ hv).2 hsc.2.2⟩
    · exact .inr ⟨(pwScalarNoComp_eq full _ _ hu).2 hsc.2.2,pwScalarComp_server T full ms hrun _ hv⟩
  simp [rule_forward] at hg
  rcases hg with rfl|rfl|rfl
  · exact hm
  · exact hn.imp id And.left
  · exact hn.imp id And.right

theorem secSealRegPacket_parts : ∀ a b n c o e k c' o' e' k', svrEq (secRegPacket c o e k) (secRegPacket c' o' e' k') → (secSealClean a b o' → secSealClean a b o) ∧ (secSealClean a b k' → secSealClean a b k) ∧ ((secGateEval n k').2.1 0 = 1 → (secGateEval n k).2.1 0 = 1) := by
  intro a b n c o e k c' o' e' k' h
  let P (a b c d : ExCarrier) := secTagPair a (secTagPair b (secTagPair c d))
  have parts (a b c d a' b' c' d' : ExCarrier) (h : P a b c d = P a' b' c' d') : b = b' ∧ d = d' := by
    constructor
    · have hh := congrArg (fun x => pwTaggedFst (pwTaggedSnd x)) h
      simpa only [P,secTagPair_fst,secTagPair_snd] using hh
    · have hh := congrArg (fun x => pwTaggedSnd (pwTaggedSnd (pwTaggedSnd x))) h
      simpa only [P,secTagPair_snd] using hh
  let ev (p : Bool) := secSealEval a b p
  have eqs (p : Bool) : ev p o = ev p o' ∧ ev p k = ev p k' := by
    have h1 : ev p (secRegPacket c o e k) = ev p (secRegPacket c' o' e' k') := Model.eval_sound (secSeal_sat a b p) _ h
    exact parts (ev p c) (ev p o) (ev p e) (ev p k) (ev p c') (ev p o') (ev p e') (ev p k') h1
  refine ⟨fun H => (eqs false).1.trans (H.trans (eqs true).1.symm),fun H => (eqs false).2.trans (H.trans (eqs true).2.symm),?_⟩
  let q (t : Term) := (secGateEval n t).2.1
  have A : secGateEval n (secRegPacket c o e k) = secGateEval n (secRegPacket c' o' e' k') := Model.eval_sound (secGate_sat n) _ h
  have eqk : q k = q k' := (parts (q c) (q o) (q e) (q k) (q c') (q o') (q e') (q k') (congrArg (fun x : secGateValue => x.2.1) A)).2
  change (q k' 0 = 1 → q k 0 = 1)
  rw [eqk]; exact id

theorem secSealServerRegister : ∀ a b n full s τ (σ : Subst), pwScalarServer full (σ ⟨"sid",.pub⟩) → secSealPrem a b n full s τ rule_server_register σ → secSealConc a b n full s τ rule_server_register σ := by
  intro a b n full s τ σ hs hp g hg
  let M := secRegPacket (σ ⟨"cid",.pub⟩) (σ ⟨"koprf_share",.msg⟩) (σ ⟨"s_enc_share",.msg⟩) (σ ⟨"kvfy",.msg⟩)
  let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,secRegPacket (.var ⟨"cid",.pub⟩) (.var ⟨"koprf_share",.msg⟩) (.var ⟨"s_enc_share",.msg⟩) (.var ⟨"kvfy",.msg⟩)]
  have ht : secSealRoute a b n full s (σ ⟨"client",.pub⟩) (σ ⟨"sid",.pub⟩) M := hp p (by decide)
  simp [rule_server_register] at hg; subst g
  refine ⟨hs,?_⟩
  rcases ht with ht | ⟨hd,_,c,o,e,k,hm,_,ho,hk,hkey⟩ | ⟨_,hn,_⟩
  · have pr := (secSeal_clean_ready a b).2.2
    obtain ⟨ho,hr⟩ := pr _ _ (pr _ _ ht).2
    exact ⟨ho, (pr _ _ hr).2, .inl (pr _ _ hr).1⟩
  · have h := secSealRegPacket_parts a b n _ _ _ _ c o e k hm
    exact ⟨h.1 ho,h.2.1 hk,.inr ⟨hd,h.2.2 hkey⟩⟩
  · exact (hn hs).elim

theorem secSealServerTwo : ∀ a b n full s τ (σ : Subst), (¬ pwScalarServer full (σ ⟨"client",.pub⟩)) → ((secGateEval n (σ ⟨"kvfy",.msg⟩)).2.1 0 = 1 → ¬ svrEq (σ ⟨"client",.pub⟩) (exP "adv")) → secSealPrem a b n full s τ rule_server_reconstruct_phase2 σ → secSealConc a b n full s τ rule_server_reconstruct_phase2 σ := by
  intro a b n full s τ σ hc hv hp g hg
  let q := exA "Server_2" false [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩,.var ⟨"bhpw",.msg⟩]
  have hq : pwScalarServer full (σ ⟨"sid",.pub⟩) ∧ secSealClean a b (σ ⟨"kvfy",.msg⟩) ∧ (secSealClean a b (σ ⟨"s_enc_share",.msg⟩) ∨ (svrEq (σ ⟨"sid",.pub⟩) (exP s) ∧ (secGateEval n (σ ⟨"kvfy",.msg⟩)).2.1 0 = 1)) := hp q (by decide)
  simp [rule_server_reconstruct_phase2] at hg; subst g
  rcases hq.2.2 with h|⟨h,h'⟩
  · exact .inl h
  · exact .inr (.inr ⟨h,hc,hv h'⟩)

theorem secSealServerOne : ∀ a b n full s τ (σ : Subst), (¬ pwScalarServer full (σ ⟨"client",.pub⟩)) → secSealPrem a b n full s τ rule_server_reconstruct_phase1 σ → secSealConc a b n full s τ rule_server_reconstruct_phase1 σ := by
  intro a b n full s τ σ hc hp g hg
  let p := exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,exBin "pair" (.var ⟨"cid",.pub⟩) (.var ⟨"bhpw",.msg⟩)]
  let q := exA "Server_1" true [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"koprf_share",.msg⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩]
  have hin : secSealRoute a b n full s (σ ⟨"client",.pub⟩) (σ ⟨"sid",.pub⟩) (exBin "pair" (σ ⟨"cid",.pub⟩) (σ ⟨"bhpw",.msg⟩)) := hp p (by decide)
  have hq : pwScalarServer full (σ ⟨"sid",.pub⟩) ∧ secSealClean a b (σ ⟨"koprf_share",.msg⟩) ∧ secSealClean a b (σ ⟨"kvfy",.msg⟩) ∧ (secSealClean a b (σ ⟨"s_enc_share",.msg⟩) ∨ (svrEq (σ ⟨"sid",.pub⟩) (exP s) ∧ (secGateEval n (σ ⟨"kvfy",.msg⟩)).2.1 0 = 1)) := hp q (by decide)
  simp [rule_server_reconstruct_phase1] at hg
  rcases hg with rfl|rfl
  · rcases hin with hm|⟨hs,hn,_⟩|⟨_,hn,_⟩
    · apply Or.inl
      have hx := ((secSeal_clean_ready a b).2.2 _ _ hm).2
      exact (secSeal_clean_ready a b).2.1 ⟨"exp",2⟩ [σ ⟨"bhpw",.msg⟩,σ ⟨"koprf_share",.msg⟩] (by simp [hx,hq.2.1])
    · exact .inr (.inr ⟨hs,hc,hn⟩)
    · exact (hn hq.1).elim
  · exact ⟨hq.1,hq.2.2.1,hq.2.2.2⟩

def secFreshEvent (b : String) (f : Fact) : Prop :=
  ∀ S tr ns ri U (acts : List Fact), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 f → frFact (exN b) ∈ S ∧ pwNameSpent U ns b

theorem secFreshEvent_share : ∀ n b s, secFreshEvent b (exA "SencShare" false [exN n,exN b,exP s]) := by
  intro n b s S tr ns ri U acts hr hs ha ho
  obtain ⟨r,σ,g,hpr,hσ,he,hg,hfe,_⟩ := pwAligned_ground_action_source S ri U acts _ hs ha ho
  have hh := pwSencShare_action_source r hpr g hg hfe.1.symm
  subst r
  obtain ⟨v,hv,hpm,hve⟩ := pwSencShare_fresh_prem σ g (exN n) (exN b) (exP s) hσ hg hfe
  obtain ⟨m,hm⟩ := pwFresh_val σ hσ v hv
  rw [hm] at hve
  have hv' : σ v = exN b := hm.trans (congrArg Term.const (pwConst_inj _ _ hve).symm)
  have hf := Multiset.mem_map_of_mem (Fact.subst σ) hpm
  change frFact (σ v) ∈ (rule_client_register.subst σ).prems at hf
  rw [hv'] at hf
  exact ⟨hs.mem_prem (Multiset.mem_filter.1 (pwStep_fresh_prem_exact S tr ns ri U _ σ b hr hs he hf)).1,pwConsumed_fresh S tr ns ri U _ σ b hr hs he hf⟩

theorem secFreshEvent_noLate : ∀ S tr ns T full ms, pwExtends S tr ns T full ms → Run thy.equations thy.sig thy.protocol S tr ns → ∀ b f, secFreshEvent b f → pwNameSpent S ns b → (∀ i, ¬ pwOccurs tr i f) → ∀ i, ¬ pwOccurs full i f := by
  intro S tr ns T full ms hx hrun b f he hb hnone
  have step : ∀ U pre us ri V (acts : List Fact), pwExtends S tr ns U pre us → LStep thy.equations thy.sig thy.protocol U ri V → ri.acts = (acts : Multiset Fact) → (∀ i, ¬ pwOccurs pre i f) → ∀ i, ¬ pwOccurs (pre ++ [acts]) i f := by
    intro U pre us ri V acts hx hs ha hi i h
    rcases pwOccurs_snoc_cases _ _ _ _ h with h|⟨_,h⟩
    · exact hi i h
    · exact (pwExtends_spent _ _ _ _ _ _ hx b hb).2 (he U pre us ri V acts (pwExtends_replay _ _ _ _ _ _ hx hrun) hs ha h).1
  induction hx with
  | same => exact hnone
  | step acts hx hs ha hn ih => exact step _ _ _ _ _ acts hx hs ha ih
  | fresh acts x hx hs ha hf hn ih => exact step _ _ _ _ _ acts hx hs ha ih

theorem secFreshEvent_spent : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ b f, secFreshEvent b f → (∃ i, pwOccurs tr i f) → pwNameSpent S ns b := by
  intro S tr ns hr
  induction hr with
  | nil => simp [pwOccurs]
  | @step S tr ns ri U acts hr hs ha hn ih =>
    rintro b f h ⟨i,hi⟩
    rcases pwOccurs_snoc_cases _ _ _ _ hi with hi|⟨_,hi⟩
    · exact pwExtends_spent S tr ns U (tr ++ [acts]) ns (.step acts .same hs ha hn) b (ih b f h ⟨i,hi⟩)
    · exact (h S tr ns ri U acts hr hs ha hi).2
  | @fresh S tr ns ri U acts x hr hs ha hf hn ih =>
    rintro b f h ⟨i,hi⟩
    rcases pwOccurs_snoc_cases _ _ _ _ hi with hi|⟨_,hi⟩
    · exact pwExtends_spent S tr ns U (tr ++ [acts]) (x :: ns) (.fresh acts x .same hs ha hf hn) b (ih b f h ⟨i,hi⟩)
    · have hh := (h S tr ns ri U acts hr hs ha hi).2
      exact ⟨List.mem_cons_of_mem _ hh.1,hh.2⟩

theorem secFreshEvent_bound : ∀ S tr ns T full ms, pwExtends S tr ns T full ms → Run thy.equations thy.sig thy.protocol S tr ns → ∀ b f, secFreshEvent b f → pwNameSpent S ns b → ∀ i, pwOccurs full i f → i < tr.length := by
  intro S tr ns T full ms hx hrun b f he hb
  have step : ∀ U pre us ri V (acts : List Fact), pwExtends S tr ns U pre us → LStep thy.equations thy.sig thy.protocol U ri V → ri.acts = (acts : Multiset Fact) → (∀ i, pwOccurs pre i f → i < tr.length) → ∀ i, pwOccurs (pre ++ [acts]) i f → i < tr.length := by
    intro U pre us ri V acts hx hs ha hi i h
    rcases pwOccurs_snoc_cases _ _ _ _ h with h|⟨_,h⟩
    · exact hi i h
    · exact ((pwExtends_spent _ _ _ _ _ _ hx b hb).2 (he U pre us ri V acts (pwExtends_replay _ _ _ _ _ _ hx hrun) hs ha h).1).elim
  induction hx with
  | same => exact fun i h => pwOccurs_strict_bound _ _ _ h
  | step acts hx hs ha hn ih => exact step _ _ _ _ _ acts hx hs ha ih
  | fresh acts x hx hs ha hf hn ih => exact step _ _ _ _ _ acts hx hs ha ih

theorem secFreshEvent_use_index : ∀ S pre ns ri U (acts : List Fact) T full ms (r : Rule) (σ : Subst) b f i, Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (pre ++ [acts]) ns T full ms → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN b) ∈ (r.subst σ).prems → secFreshEvent b f → pwOccurs full i f → i = pre.length ∧ pwOccurs [acts] 0 f := by
  intro S pre ns ri U acts T full ms r σ b f i hr hs ha hn hx he hb hf hi
  have hFr := hs.mem_prem (Multiset.mem_filter.1 (pwStep_fresh_prem_exact S pre ns ri U r σ b hr hs he hb)).1
  have hspent := pwConsumed_fresh S pre ns ri U r σ b hr hs he hb
  have hbnd := secFreshEvent_bound U (pre ++ [acts]) ns T full ms hx (.step acts hr hs ha hn) b f hf hspent i hi
  obtain ⟨tail,ht⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hx
  rw [ht] at hi
  rcases pwOccurs_snoc_cases _ _ _ _ ((pwOccurs_append_left _ _ _ _ hbnd).1 hi) with hz|hz
  · exact ((secFreshEvent_spent S pre ns hr b f hf ⟨i,hz⟩).2 hFr).elim
  · exact hz

theorem secClientReg_match : ∀ (σ : Subst) g c p a, g ∈ rule_client_register.acts → Fact.EqE thy.equations thy.sig (exA "ClientRegister" false [c,p,a]) (g.subst σ) → svrEq c (σ ⟨"cid",.pub⟩) ∧ svrEq p (σ ⟨"pw",.fresh⟩) ∧ svrEq a (σ ⟨"secret",.fresh⟩) := by
  intro σ g c p a hg he
  have h : ∀ g ∈ rule_client_register.acts, g.symbol = ⟨"ClientRegister",false,3⟩ → g = exA "ClientRegister" false [.var ⟨"cid",.pub⟩,.var ⟨"pw",.fresh⟩,.var ⟨"secret",.fresh⟩] := by decide
  rw [h g hg he.1.symm] at he
  have h' := he.2
  change List.Forall₂ svrEq [c,p,a] [σ ⟨"cid",.pub⟩,σ ⟨"pw",.fresh⟩,σ ⟨"secret",.fresh⟩] at h'
  simpa only [Forall2.cons_iff,Forall2.nil_iff,and_true] using h'

def secCredit (c : Term) (n a : String) (f : Fact) : Prop := Fact.EqE thy.equations thy.sig (pwClient0 c (exN n) (exN a)) f

def secRegAct (c : Term) (n a : String) : Fact := exA "ClientRegister" false [c,exN n,exN a]

def secShareAct (n b s : String) : Fact := exA "SencShare" false [exN n,exN b,exP s]

theorem secCredit_reg : ∀ S ri U (acts : List Fact) c n a, LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → pwOccurs [acts] 0 (secRegAct c n a) → ∃ f ∈ S, secCredit c n a f := by
  intro S ri U acts c n a hs ha ho
  obtain ⟨r,σ,g,hr,hσ,he,hg,hfe,hp⟩ := pwAligned_ground_action_source S ri U acts _ hs ha ho
  have h := pwClientRegisterAct_source r hr g hg hfe.1.symm
  subst r
  obtain ⟨hc,hn,hh⟩ := secClientReg_match σ g c (exN n) (exN a) hg hfe
  let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
  obtain ⟨u,hu,heq⟩ := hp p (by decide)
  exact ⟨u,hu,Fact.EqE.trans (g := p.subst σ) ⟨rfl,.cons hc (.cons hn (.cons hh .nil))⟩ heq⟩

theorem secFresh_eq : ∀ (σ : Subst) v a, σ.valuation thy.sig → v.sort = .fresh → svrEq (exN a) (σ v) → σ v = exN a := by
  intro σ v a hσ hv h
  obtain ⟨m,hm⟩ := pwFresh_val σ hσ v hv
  rw [hm] at h ⊢
  exact congrArg Term.const (pwConst_inj _ _ h).symm

theorem secPub_eq : ∀ (σ : Subst) v a, σ.valuation thy.sig → v.sort = .pub → svrEq (exP a) (σ v) → σ v = exP a := by
  intro σ v a hσ hv h
  obtain ⟨m,hm⟩ := pwPub_val σ hσ v hv
  rw [hm] at h ⊢
  exact congrArg Term.const (pwConst_inj _ _ h).symm

theorem secCredit_create : ∀ (r : Rule) (σ : Subst) g c n a, r ∈ thy.protocol ∪ {freshRule} → σ.valuation thy.sig → g ∈ r.concs → secCredit c n a (g.subst σ) → r = rule_client_initialise ∧ svrEq c (σ ⟨"cid",.pub⟩) ∧ σ ⟨"pw",.fresh⟩ = exN n ∧ σ ⟨"secret",.fresh⟩ = exN a := by
  intro r σ g c n a hr hσ hg he
  have h := pwClient0_source r hr g hg he.1.symm
  subst r
  have h : ∀ g ∈ rule_client_initialise.concs, g.symbol = ⟨"Client_0",false,3⟩ → g = pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩) := by decide
  rw [h g hg he.1.symm] at he
  have h' := he.2
  change List.Forall₂ svrEq [c,exN n,exN a] [σ ⟨"cid",.pub⟩,σ ⟨"pw",.fresh⟩,σ ⟨"secret",.fresh⟩] at h'
  simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at h'
  exact ⟨rfl,h'.1,secFresh_eq _ _ _ hσ rfl h'.2.1,secFresh_eq _ _ _ hσ rfl h'.2.2⟩

theorem secCredit_future : ∀ S tr ns T full ms, pwExtends S tr ns T full ms → Run thy.equations thy.sig thy.protocol S tr ns → ∀ c n a, pwNameSpent S ns a → (∀ f ∈ S, ¬ secCredit c n a f) → (∀ i, ¬ pwOccurs tr i (secRegAct c n a)) → ∀ i, ¬ pwOccurs full i (secRegAct c n a) := by
  intro S tr ns T full ms hx hr c n a hspent h0 h1
  have step : ∀ U pre us ri V (acts : List Fact), pwExtends S tr ns U pre us → LStep thy.equations thy.sig thy.protocol U ri V → ri.acts = (acts : Multiset Fact) → ((∀ f ∈ U, ¬ secCredit c n a f) ∧ (∀ i, ¬ pwOccurs pre i (secRegAct c n a))) → (∀ f ∈ V, ¬ secCredit c n a f) ∧ (∀ i, ¬ pwOccurs (pre ++ [acts]) i (secRegAct c n a)) := by
    intro U pre us ri V acts hx hs ha ih
    constructor
    · intro f hf he
      obtain ⟨r,hr',σ,hσ,heq,_,hn⟩ := pwStep_ground_spec U ri V hs
      rcases hn f hf with hf|⟨g,hg,hfg⟩
      · exact ih.1 f hf he
      · obtain ⟨rfl,_,_,hv⟩ := secCredit_create r σ g c n a hr' hσ hg (he.trans hfg)
        have hh := Multiset.mem_map_of_mem (Fact.subst σ) (by decide : frFact (.var ⟨"secret",.fresh⟩) ∈ rule_client_initialise.prems)
        change frFact (σ ⟨"secret",.fresh⟩) ∈ _ at hh
        rw [hv] at hh
        have hp := pwStep_fresh_prem_exact U pre us ri V _ σ a (pwExtends_replay _ _ _ _ _ _ hx hr) hs heq hh
        exact (pwExtends_spent _ _ _ _ _ _ hx a hspent).2 (hs.mem_prem (Multiset.mem_filter.1 hp).1)
    · intro i hi
      rcases pwOccurs_snoc_cases _ _ _ _ hi with hi|⟨_,hi⟩
      · exact ih.2 i hi
      · obtain ⟨f,hf,he⟩ := secCredit_reg U ri V acts c n a hs ha hi
        exact ih.1 f hf he
  have H : (∀ f ∈ T, ¬ secCredit c n a f) ∧ ∀ i, ¬ pwOccurs full i (secRegAct c n a) := by
    induction hx with
    | same => exact ⟨h0,h1⟩
    | step acts hx hs ha hn ih => exact step _ _ _ _ _ acts hx hs ha ih
    | fresh acts x hx hs ha hf hn ih => exact step _ _ _ _ _ acts hx hs ha ih
  exact H.2

theorem secCredit_spent : ∀ S tr ns, Run thy.equations thy.sig thy.protocol S tr ns → ∀ c n a, ((∃ f ∈ S, secCredit c n a f) ∨ (∃ i, pwOccurs tr i (secRegAct c n a))) → pwNameSpent S ns a := by
  intro S tr ns hr
  have step : ∀ S tr ns ri U (acts : List Fact), Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → ∀ c n a, (((∃ f ∈ S, secCredit c n a f) ∨ (∃ i, pwOccurs tr i (secRegAct c n a))) → pwNameSpent U ns a) → ((∃ f ∈ U, secCredit c n a f) ∨ (∃ i, pwOccurs (tr ++ [acts]) i (secRegAct c n a))) → pwNameSpent U ns a := by
    intro S tr ns ri U acts hr hs ha c n a ih h
    rcases h with ⟨f,hf,he⟩|⟨i,hi⟩
    · obtain ⟨r,hr',σ,hσ,heq,_,hn⟩ := pwStep_ground_spec S ri U hs
      rcases hn f hf with hf|⟨g,hg,hfg⟩
      · exact ih (.inl ⟨f,hf,he⟩)
      · obtain ⟨rfl,_,_,hv⟩ := secCredit_create r σ g c n a hr' hσ hg (he.trans hfg)
        have hh := Multiset.mem_map_of_mem (Fact.subst σ) (by decide : frFact (.var ⟨"secret",.fresh⟩) ∈ rule_client_initialise.prems)
        change frFact (σ ⟨"secret",.fresh⟩) ∈ _ at hh
        rw [hv] at hh
        exact pwConsumed_fresh S tr ns ri U _ σ a hr hs heq hh
    · rcases pwOccurs_snoc_cases _ _ _ _ hi with hi|⟨_,hi⟩
      · exact ih (.inr ⟨i,hi⟩)
      · exact ih (.inl (secCredit_reg S ri U acts c n a hs ha hi))
  induction hr with
  | nil => simp [pwOccurs]
  | @step S tr ns ri U acts hr hs ha hn ih =>
    intro c n a
    apply step S tr ns ri U acts hr hs ha c n a
    exact fun h => pwExtends_spent S tr ns U (tr ++ [acts]) ns (.step acts .same hs ha hn) a (ih c n a h)
  | @fresh S tr ns ri U acts x hr hs ha hf hn ih =>
    intro c n a h
    have ho := pwStep_protocol_or_fresh S ri U hs
    rcases ho with hnf|⟨m,rfl⟩
    · exact (hs.not_newFresh hnf _ hf).elim
    have hback : (∃ f ∈ S, secCredit c n a f) ∨ ∃ i, pwOccurs tr i (secRegAct c n a) := by
      rcases h with ⟨f,hf,hfe⟩|⟨i,hi⟩
      · rcases hs.mem_succ hf with hf|hf
        · exact .inl ⟨f,hf,hfe⟩
        · have he : f = frFact (exN m) := by simpa using hf
          subst f
          exact False.elim ((by decide : "Client_0" ≠ "Fr") (congrArg FactSymbol.name hfe.1))
      · rcases pwOccurs_snoc_cases _ _ _ _ hi with hi|⟨_,hi⟩
        · exact .inr ⟨i,hi⟩
        · exact .inl (secCredit_reg S _ U acts c n a hs ha hi)
    exact pwExtends_spent S tr ns U (tr ++ [acts]) (x::ns) (.fresh acts x .same hs ha hf hn) a (ih c n a hback)

theorem secUsesA : ∀ S pre ns ri U (acts : List Fact) T full ms (r : Rule) (σ : Subst) c n a i, Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (pre ++ [acts]) ns T full ms → r ∈ thy.protocol ∪ {freshRule} → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN a) ∈ (r.subst σ).prems → pwOccurs full i (secRegAct c n a) → r = rule_client_initialise ∧ svrEq c (σ ⟨"cid",.pub⟩) ∧ σ ⟨"pw",.fresh⟩ = exN n ∧ σ ⟨"secret",.fresh⟩ = exN a := by
  intro S pre ns ri U acts T full ms r σ c n a i hr hs ha hn hx hpr hσ he hf hi
  have hFr := hs.mem_prem (Multiset.mem_filter.1 (pwStep_fresh_prem_exact S pre ns ri U r σ a hr hs he hf)).1
  have hspent := pwConsumed_fresh S pre ns ri U r σ a hr hs he hf
  have noPre : ¬ ((∃ f ∈ S, secCredit c n a f) ∨ (∃ j, pwOccurs pre j (secRegAct c n a))) := fun H => (secCredit_spent S pre ns hr c n a H).2 hFr
  have noPost : ∀ j, ¬ pwOccurs (pre ++ [acts]) j (secRegAct c n a) := by
    intro j hj
    rcases pwOccurs_snoc_cases _ _ _ _ hj with H|⟨_,H⟩
    · exact noPre (.inr ⟨j,H⟩)
    · exact noPre (.inl (secCredit_reg _ _ _ _ _ _ _ hs ha H))
  have hex : ∃ f ∈ U, secCredit c n a f := by
    classical
    by_contra! hh
    exact secCredit_future U (pre ++ [acts]) ns T full ms hx (.step acts hr hs ha hn) c n a hspent hh noPost i hi
  obtain ⟨f,hf,hff⟩ := hex
  rcases hs.mem_succ hf with h|h
  · exact (noPre (.inl ⟨f,h,hff⟩)).elim
  · obtain ⟨g,hg,hrel⟩ := he.2.2.2.mem h
    rw [Rule.subst_concs] at hg
    obtain ⟨g',hg',rfl⟩ := Multiset.mem_map.1 hg
    exact secCredit_create _ _ _ _ _ _ hpr hσ hg' (hff.trans hrel)

def secCtx (full : List (List Fact)) (a b n s : String) (τ : Subst) (i : Nat) : Prop :=
  secScope full n s ∧ pwScope full s ∧ pwOccurs full i (secRegAct (τ ⟨"cid",.pub⟩) n a) ∧
  pwOccurs full i (pwFact (exN n) (exN n)) ∧ pwOccurs full i (secShareAct n b s)

def secSlot (d : String) : Prop := d = "1" ∨ d = "2" ∨ d = "3"

theorem secShare_match : ∀ (σ : Subst) g n b s, σ.valuation thy.sig → g ∈ rule_client_register.acts → Fact.EqE thy.equations thy.sig (secShareAct n b s) (g.subst σ) → ∃ d, secSlot d ∧ σ ⟨"s_enc"++d,.fresh⟩ = exN b ∧ σ ⟨"sid"++d,.pub⟩ = exP s := by
  intro σ g n b s hσ hg he
  let v (d : String) := exA "SencShare" false [.var ⟨"pw",.fresh⟩,.var ⟨"s_enc"++d,.fresh⟩,.var ⟨"sid"++d,.pub⟩]
  have h : ∀ g ∈ rule_client_register.acts, g.symbol = ⟨"SencShare",false,3⟩ → g = v "1" ∨ g = v "2" ∨ g = v "3" := by decide +revert
  obtain ⟨d,hd,rfl⟩ : ∃ d, secSlot d ∧ g = v d := by
    rcases h g hg he.1.symm with h|h|h
    · exact ⟨"1",.inl rfl,h⟩
    · exact ⟨"2",.inr (.inl rfl),h⟩
    · exact ⟨"3",.inr (.inr rfl),h⟩
  have hh := he.2
  change List.Forall₂ svrEq [exN n,exN b,exP s] [σ ⟨"pw",.fresh⟩,σ ⟨"s_enc"++d,.fresh⟩,σ ⟨"sid"++d,.pub⟩] at hh
  simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at hh
  exact ⟨d,hd,secFresh_eq _ _ _ hσ rfl hh.2.1,secPub_eq _ _ _ hσ rfl hh.2.2⟩

theorem secAction_prefix : ∀ (pre acts : List (List Fact)) j f, pwOccurs (pre ++ acts) j f → j < pre.length → pwOccurs pre j f := by
  intro pre acts j f h hj; exact (pwOccurs_append_left _ _ _ _ hj).1 h

theorem secAtStep : ∀ (pre : List (List Fact)) (acts : List Fact) tail f, pwOccurs ((pre ++ [acts]) ++ tail) pre.length f → pwOccurs [acts] 0 f := by
  intro pre acts tail f h
  have h' := secAction_prefix (pre ++ [acts]) tail _ _ h (by simp)
  rcases pwOccurs_snoc_cases _ _ _ _ h' with h'|h'
  · exact (Nat.lt_irrefl _ (pwOccurs_strict_bound _ _ _ h')).elim
  · exact h'.2

theorem secUsesB : ∀ S pre ns ri U (acts : List Fact) T full ms (r : Rule) (σ : Subst) n b s i, Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (pre ++ [acts]) ns T full ms → r ∈ thy.protocol ∪ {freshRule} → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (exN b) ∈ (r.subst σ).prems → pwOccurs full i (secShareAct n b s) → r = rule_client_register ∧ i = pre.length := by
  intro S pre ns ri U acts T full ms r σ n b s i hr hs ha hn hx hpr hσ he hf hi
  obtain ⟨hj,ho⟩ := secFreshEvent_use_index S pre ns ri U acts T full ms r σ b _ i hr hs ha hn hx he hf (secFreshEvent_share n b s) hi
  obtain ⟨g,hg,hrel⟩ := pwAction_fixed_instance ri r σ acts _ he ha ho
  rcases hpr with hpr|hpr
  · exact ⟨pwSencShare_action_source r hpr g hg hrel.1.symm,hj⟩
  · have h : r = freshRule := hpr
    subst r
    simp [freshRule] at hg

theorem secSeal_fresh_val : ∀ a b (σ : Subst) v, σ.valuation thy.sig → v.sort = .fresh → σ v ≠ exN a → σ v ≠ exN b → secSealClean a b (σ v) := by
  intro a b σ v hσ hv ha hb
  obtain ⟨m,hm⟩ := pwFresh_val σ hσ v hv
  rw [hm]
  exact secSeal_const a b (.fresh m) (fun h => ha (hm.trans (congrArg Term.const h))) (fun h => hb (hm.trans (congrArg Term.const h)))

theorem secSeal_pub_val : ∀ a b (σ : Subst) v, σ.valuation thy.sig → v.sort = .pub → secSealClean a b (σ v) := by
  intro a b σ v hσ hv
  obtain ⟨m,hm⟩ := pwPub_val σ hσ v hv
  rw [hm]
  exact secSeal_const a b (.pub m) (by intro h; cases h) (by intro h; cases h)

theorem secSeal_cipher_cancel : ∀ a b (σ : Subst) d, secSlot d → σ ⟨"secret",.fresh⟩ = exN a → σ ⟨"s_enc"++d,.fresh⟩ = exN b → (∀ e, secSlot e → e ≠ d → secSealClean a b (σ ⟨"s_enc"++e,.fresh⟩)) → secSealClean a b (exBin "senc" (σ ⟨"secret",.fresh⟩) (pwRegKenc σ)) := by
  intro a b σ d hd hsec hslot hs
  have hit (k : Bool) (x : String) (hx : x = a ∨ x = b) (i : Nat) : secSealEval a b k (exN x) i = if k then 1 else 0 := by
    change (if k = true ∧ (Const.fresh x = .fresh a ∨ Const.fresh x = .fresh b) then (1:Rat) else 0) = _
    simp [hx]
  let ev := secSealEval a b
  have eq0 (k : Bool) (i : Nat) : ev k (pwRegKenc σ) i = ev k (σ ⟨"s_enc1",.fresh⟩) i + ev k (σ ⟨"s_enc2",.fresh⟩) i + ev k (σ ⟨"s_enc3",.fresh⟩) i := rfl
  change secTagPair (fun i => ev false (σ ⟨"secret",.fresh⟩) i - ev false (pwRegKenc σ) i) secZero = secTagPair (fun i => ev true (σ ⟨"secret",.fresh⟩) i - ev true (pwRegKenc σ) i) secZero
  congr 1
  funext i
  rw [hsec,eq0,eq0]
  change ev false (exN a) i - _ = ev true (exN a) i - _
  have h0 : ev false (exN a) i = 0 := hit false a (.inl rfl) i
  have h1 : ev true (exN a) i = 1 := hit true a (.inl rfl) i
  have hb0 : ev false (exN b) i = 0 := hit false b (.inr rfl) i
  have hb1 : ev true (exN b) i = 1 := hit true b (.inr rfl) i
  rw [h0,h1]
  have share (e : String) (he : secSlot e) (hn : e ≠ d) : ev false (σ ⟨"s_enc"++e,.fresh⟩) i = ev true (σ ⟨"s_enc"++e,.fresh⟩) i := congrFun (hs e he hn) i
  rcases hd with h|h|h <;> subst d
  · change σ ⟨"s_enc1",.fresh⟩ = exN b at hslot
    have h2 := share "2" (.inr (.inl rfl)) (by decide)
    have h3 := share "3" (.inr (.inr rfl)) (by decide)
    rw [hslot,hb0,hb1]
    rw [show ev false (σ ⟨"s_enc2",.fresh⟩) i = _ from h2,show ev false (σ ⟨"s_enc3",.fresh⟩) i = _ from h3]
    grind [Rat.sub_eq_add_neg,Rat.add_assoc,Rat.add_comm,Rat.neg_add]
  · change σ ⟨"s_enc2",.fresh⟩ = exN b at hslot
    have h2 := share "1" (.inl rfl) (by decide)
    have h3 := share "3" (.inr (.inr rfl)) (by decide)
    rw [hslot,hb0,hb1]
    rw [show ev false (σ ⟨"s_enc1",.fresh⟩) i = _ from h2,show ev false (σ ⟨"s_enc3",.fresh⟩) i = _ from h3]
    grind [Rat.sub_eq_add_neg,Rat.add_assoc,Rat.add_comm,Rat.neg_add]
  · change σ ⟨"s_enc3",.fresh⟩ = exN b at hslot
    have h2 := share "1" (.inl rfl) (by decide)
    have h3 := share "2" (.inr (.inl rfl)) (by decide)
    rw [hslot,hb0,hb1]
    rw [show ev false (σ ⟨"s_enc1",.fresh⟩) i = _ from h2,show ev false (σ ⟨"s_enc2",.fresh⟩) i = _ from h3]
    grind [Rat.sub_eq_add_neg,Rat.add_assoc,Rat.add_comm,Rat.neg_add]

theorem secSealRegister : ∀ a b n full s τ (σ : Subst), σ.valuation thy.sig → ¬ svrEq (σ ⟨"cid",.pub⟩) (exP "adv") → (∀ d, secSlot d → secSealClean a b (σ ⟨"koprf"++d,.fresh⟩)) → (∀ d, secSlot d → secSealClean a b (σ ⟨"s_enc"++d,.fresh⟩) ∨ (σ ⟨"sid"++d,.pub⟩ = exP s ∧ σ ⟨"pw",.fresh⟩ = exN n)) → secSealClean a b (exBin "senc" (σ ⟨"secret",.fresh⟩) (pwRegKenc σ)) → secSealConc a b n full s τ rule_client_register σ := by
  intro a b n full s τ σ hσ hcid ho hs hCipher
  have p := secSeal_pub_val a b σ
  have ready := (secSeal_clean_ready a b).2.1
  have bin (f : String) (a' b' : Term) (h1 : secSealClean a b a') (h2 : secSealClean a b b') := ready ⟨f,2⟩ [a',b'] (by simp [h1,h2])
  have packet (d : String) (hd : secSlot d) : secSealRoute a b n full s (σ ⟨"cid",.pub⟩) (σ ⟨"sid"++d,.pub⟩) (secRegPacket (σ ⟨"cid",.pub⟩) (σ ⟨"koprf"++d,.fresh⟩) (σ ⟨"s_enc"++d,.fresh⟩) (secRegKey σ d)) := by
    rcases hs d hd with h|⟨hv,hn⟩
    · exact .inl (bin "pair" _ _ (p _ hσ rfl) (bin "pair" _ _ (ho d hd) (bin "pair" _ _ h (secSeal_reg_key a b σ d))))
    · refine .inr (.inl ⟨EqE.of_eq hv,hcid,_,_,_,_,.refl _,p _ hσ rfl,ho d hd,secSeal_reg_key a b σ d,?_⟩)
      unfold secRegKey pwRegAuth
      rw [hn]
      exact secGate_own_key n _ _
  intro g hg
  simp only [rule_client_register,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  repeat' rcases hg with rfl|hg
  all_goals try exact secSealShape_triv _ _ _ _ _ _ _ _ (by decide)
  all_goals first | exact hCipher | exact ho "1" (.inl rfl) | exact ho "2" (.inr (.inl rfl)) | exact ho "3" (.inr (.inr rfl)) | exact packet "1" (.inl rfl) | exact packet "2" (.inr (.inl rfl)) | exact packet "3" (.inr (.inr rfl))

theorem secRegAt : ∀ S pre ri U (acts : List Fact) T full ms a b n s τ i (σ : Subst), LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → pwExtends U (pre ++ [acts]) ms T full ms ∨ True → (∃ tail, full = (pre ++ [acts]) ++ tail) → secCtx full a b n s τ i → i = pre.length → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (rule_client_register.subst σ) → σ ⟨"pw",.fresh⟩ = exN n ∧ σ ⟨"secret",.fresh⟩ = exN a ∧ ∃ d, secSlot d ∧ σ ⟨"s_enc"++d,.fresh⟩ = exN b ∧ σ ⟨"sid"++d,.pub⟩ = exP s := by
  intro S pre ri U acts T full ms a b n s τ i σ hs ha _ ⟨tail,ht⟩ ctx hj hσ he
  subst i
  have hR := ctx.2.2.1
  have hB := ctx.2.2.2.2
  rw [ht] at hR hB
  obtain ⟨g,hg,hf⟩ := pwAction_fixed_instance ri _ σ acts _ he ha (secAtStep pre acts tail _ hR)
  obtain ⟨_,hp,ha'⟩ := secClientReg_match σ g _ _ _ hg hf
  obtain ⟨g',hg',hf'⟩ := pwAction_fixed_instance ri _ σ acts _ he ha (secAtStep pre acts tail _ hB)
  exact ⟨secFresh_eq _ _ _ hσ rfl hp,secFresh_eq _ _ _ hσ rfl ha',secShare_match σ g' n b s hσ hg' hf'⟩

theorem secSeal_register_step : ∀ S pre ns ri U (acts : List Fact) T full ms a b n s τ i (σ : Subst), Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (pre ++ [acts]) ns T full ms → secCtx full a b n s τ i → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (rule_client_register.subst σ) → ¬ svrEq (σ ⟨"cid",.pub⟩) (exP "adv") → secSealPrem a b n full s τ rule_client_register σ → secSealConc a b n full s τ rule_client_register σ := by
  intro S pre ns ri U acts T full ms a b n s τ i σ hr hs ha hn hx ctx hσ he hc hp
  have hprotocol : rule_client_register ∈ thy.protocol ∪ {freshRule} := .inl (Theory.mem_allRules_of_mem (by simp [thy]))
  have hFr (v : Var) (hv : frFact (.var v) ∈ rule_client_register.prems) : frFact (σ v) ∈ (rule_client_register.subst σ).prems := Multiset.mem_map_of_mem (Fact.subst σ) hv
  have noa (v : Var) (hv : frFact (.var v) ∈ rule_client_register.prems) : σ v ≠ exN a := by
    intro h
    have hh := hFr v hv
    rw [h] at hh
    have H := (secUsesA S pre ns ri U acts T full ms _ σ _ n a i hr hs ha hn hx hprotocol hσ he hh ctx.2.2.1).1
    exact (by decide : "client_register" ≠ "client_initialise") (congrArg Rule.name H)
  have atb (v : Var) (hv : frFact (.var v) ∈ rule_client_register.prems) : σ v = exN b → i = pre.length := by
    intro h
    have hh := hFr v hv
    rw [h] at hh
    exact (secUsesB S pre ns ri U acts T full ms _ σ n b s i hr hs ha hn hx hprotocol hσ he hh ctx.2.2.2.2).2
  have reg : i = pre.length → σ ⟨"pw",.fresh⟩ = exN n ∧ σ ⟨"secret",.fresh⟩ = exN a ∧ ∃ d, secSlot d ∧ σ ⟨"s_enc"++d,.fresh⟩ = exN b ∧ σ ⟨"sid"++d,.pub⟩ = exP s := fun hh => secRegAt S pre ri U acts T full ms a b n s τ i σ hs ha (.inr trivial) (pwExtends_trace_prefix _ _ _ _ _ _ hx) ctx hh hσ he
  have memO (d : String) (hd : secSlot d) : frFact (.var ⟨"koprf"++d,.fresh⟩) ∈ rule_client_register.prems := by rcases hd with rfl|rfl|rfl <;> decide
  have memE (d : String) (hd : secSlot d) : frFact (.var ⟨"s_enc"++d,.fresh⟩) ∈ rule_client_register.prems := by rcases hd with rfl|rfl|rfl <;> decide
  have enc (d : String) (hd : secSlot d) : "s_enc"++d ∈ (["koprf1","koprf2","koprf3","s_enc1","s_enc2","s_enc3"] : List String) := by rcases hd with rfl|rfl|rfl <;> decide
  have opr (d : String) (hd : secSlot d) : "koprf"++d ∈ (["koprf1","koprf2","koprf3","s_enc1","s_enc2","s_enc3"] : List String) := by rcases hd with rfl|rfl|rfl <;> decide
  have ho (d : String) (hd : secSlot d) : secSealClean a b (σ ⟨"koprf"++d,.fresh⟩) := by
    apply secSeal_fresh_val a b σ _ hσ rfl (noa _ (memO d hd))
    intro h
    obtain ⟨_,_,e,he',heB,_⟩ := reg (atb _ (memO d hd) h)
    have H := pwScalarRegister_fresh_slots S pre ns ri U σ b _ _ hr hs he (opr d hd) (enc e he') h heB
    rcases hd with rfl|rfl|rfl <;> rcases he' with rfl|rfl|rfl <;> contradiction
  have apart (d e : String) (hd : secSlot d) (he' : secSlot e) (h : σ ⟨"s_enc"++d,.fresh⟩ = exN b) (h' : σ ⟨"s_enc"++e,.fresh⟩ = exN b) : d = e := by
    have H := pwScalarRegister_fresh_slots S pre ns ri U σ b _ _ hr hs he (enc d hd) (enc e he') h h'
    rcases hd with rfl|rfl|rfl <;> rcases he' with rfl|rfl|rfl <;> first | rfl | contradiction
  apply secSealRegister a b n full s τ σ hσ hc ho
  · intro d hd
    by_cases hb : σ ⟨"s_enc"++d,.fresh⟩ = exN b
    · obtain ⟨hpn,_,e,he',heB,heSid⟩ := reg (atb _ (memE d hd) hb)
      have h := apart d e hd he' hb heB
      exact .inr ⟨h.symm ▸ heSid,hpn⟩
    · exact .inl (secSeal_fresh_val a b σ _ hσ rfl (noa _ (memE d hd)) hb)
  · by_cases hj : i = pre.length
    · obtain ⟨_,hsec,d,hd,hb,_⟩ := reg hj
      exact secSeal_cipher_cancel a b σ d hd hsec hb (fun e hE hne => secSeal_fresh_val a b σ _ hσ rfl (noa _ (memE e hE)) (fun hv => hne (apart e d hE hd hv hb)))
    · let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
      have hP : secSealClean a b (σ ⟨"secret",.fresh⟩) ∨ (svrEq (σ ⟨"cid",.pub⟩) (τ ⟨"cid",.pub⟩) ∧ svrEq (σ ⟨"pw",.fresh⟩) (exN n) ∧ svrEq (σ ⟨"secret",.fresh⟩) (exN a)) := hp p (by decide)
      have hSec : secSealClean a b (σ ⟨"secret",.fresh⟩) := by
        rcases hP with h|⟨_,hn',_⟩
        · exact h
        exfalso; apply hj
        have hP := secFresh_eq σ _ n hσ rfl hn'.symm
        let f := pwFact (.var ⟨"pw",.fresh⟩) (.var ⟨"pw",.fresh⟩)
        have hh := pwLift_occurs_extends _ _ _ _ _ _ hx _ _ (pwStep_ground_actions _ _ _ _ _ _ _ he ha hs f (by decide))
        change pwOccurs full pre.length (pwFact (σ ⟨"pw",.fresh⟩) (σ ⟨"pw",.fresh⟩)) at hh
        rw [hP] at hh
        exact (pwClientZero_registration_invariant T full ms (pwExtends_replay _ _ _ _ _ _ hx (.step acts hr hs ha hn)) n).2.2 i pre.length ctx.2.2.2.1 hh
      have hShares (d : String) (hd : secSlot d) : secSealClean a b (σ ⟨"s_enc"++d,.fresh⟩) := secSeal_fresh_val a b σ _ hσ rfl (noa _ (memE d hd)) (fun hb => hj (atb _ (memE d hd) hb))
      have ready := (secSeal_clean_ready a b).2.1
      have bin (f : String) (x y : Term) (hx : secSealClean a b x) (hy : secSealClean a b y) := ready ⟨f,2⟩ [x,y] (by simp [hx,hy])
      exact bin "senc" _ _ hSec (bin "KDF" _ _ (bin "union" _ _ (bin "union" _ _ (hShares "1" (.inl rfl)) (hShares "2" (.inr (.inl rfl)))) (hShares "3" (.inr (.inr rfl)))) (secSeal_hash a b _))

theorem secSealClientInit : ∀ a b n full s τ (σ : Subst), secSealClean a b (σ ⟨"pw",.fresh⟩) → (secSealClean a b (σ ⟨"secret",.fresh⟩) ∨ (svrEq (σ ⟨"cid",.pub⟩) (τ ⟨"cid",.pub⟩) ∧ svrEq (σ ⟨"pw",.fresh⟩) (exN n) ∧ svrEq (σ ⟨"secret",.fresh⟩) (exN a))) → secSealConc a b n full s τ rule_client_initialise σ := by
  intro a b n full s τ σ hp hs g hg
  simp [rule_client_initialise] at hg
  rcases hg with rfl|rfl
  · exact hs
  · exact hp

theorem secSealClientOne : ∀ a b n full s τ (σ : Subst), σ.valuation thy.sig → secSealClean a b (σ ⟨"b",.fresh⟩) → secSealConc a b n full s τ rule_client_reconstruct_phase1 σ := by
  intro a b n full s τ σ hσ hb g hg
  have app := (secSeal_clean_ready a b).2.1
  have h1 : secSealClean a b (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (σ ⟨"b",.fresh⟩)) := app ⟨"exp",2⟩ _ (by simp [hb,secSeal_hash])
  have hc := secSeal_pub_val a b σ ⟨"cid",.pub⟩ hσ rfl
  have h2 : secSealClean a b (exBin "pair" (σ ⟨"cid",.pub⟩) (exBin "exp" (exUn "h" (σ ⟨"pw",.fresh⟩)) (σ ⟨"b",.fresh⟩))) := app ⟨"pair",2⟩ _ (by simp [h1,hc])
  simp only [rule_client_reconstruct_phase1,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  repeat' rcases hg with rfl|hg
  all_goals first | exact secSealShape_triv _ _ _ _ _ _ _ _ (by decide) | exact .inl h2 | exact hb

theorem secSealPayload : ∀ a b (σ : Subst) v r d, secSealClean a b (σ ⟨r,.fresh⟩) → secSealClean a b (pwPhaseTwoPayload σ v r d) := by
  intro a b σ v r d hr
  unfold pwPhaseTwoPayload
  have app := (secSeal_clean_ready a b).2.1
  have hKey : secSealClean a b (exBin "KDF" (pwPhaseTwoAuth σ) (exP d)) := by
    change secSealClean a b (pwPhaseTwoAuth σ)
    exact secSeal_hash a b _
  have hMsg : secSealClean a b (pwPhaseTwoChallenge σ v) := secSeal_hash a b _
  have hSign : secSealClean a b (.app ⟨"revealSign",3⟩ [pwPhaseTwoChallenge σ v, σ ⟨r,.fresh⟩,exBin "KDF" (pwPhaseTwoAuth σ) (exP d)]) := app ⟨"revealSign",3⟩ _ (by simp [hMsg,hr,hKey])
  have hPK : secSealClean a b (exUn "pk" (σ ⟨r,.fresh⟩)) := app ⟨"pk",1⟩ _ (by simp [hr])
  exact app ⟨"pair",2⟩ _ (by simp [hSign,hPK])

theorem secSealClientTwo : ∀ a b n full s τ (σ : Subst), (∀ d, secSlot d → secSealClean a b (σ ⟨"r"++d,.fresh⟩)) → secSealConc a b n full s τ rule_client_reconstruct_phase2 σ := by
  intro a b n full s τ σ hr g hg
  simp only [rule_client_reconstruct_phase2,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  repeat' rcases hg with rfl|hg
  · exact .inl (secSealPayload a b σ "sid1" "r1" "1" (hr "1" (.inl rfl)))
  · exact .inl (secSealPayload a b σ "sid2" "r2" "2" (hr "2" (.inr (.inl rfl))))
  · exact .inl (secSealPayload a b σ "sid3" "r3" "3" (hr "3" (.inr (.inr rfl))))
  all_goals exact secSealShape_triv _ _ _ _ _ _ _ _ (by decide)

theorem secSealConc_triv : ∀ a b n full s τ (r : Rule) (σ : Subst), (∀ g ∈ r.concs, g.symbol.name ∉ secSealNames) → secSealConc a b n full s τ r σ := by
  intro a b n full s τ r σ h g hg
  exact secSealShape_triv _ _ _ _ _ _ _ _ (h g hg)

theorem secSeal_step : ∀ S pre ns ri U (acts : List Fact) T full ms a b n s τ i, Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ri U → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh (S : Multiset Fact) (U : Multiset Fact) x) → pwExtends U (pre ++ [acts]) ns T full ms → thy.Admissible (Trace.ofLists full) → secCtx full a b n s τ i → (∀ f ∈ S, secClientID full f) → secSealState a b n full s τ S pre → secSealState a b n full s τ U (pre ++ [acts]) := by
  set_option maxHeartbeats 2000000 in
    intro S pre ns ri U acts T full ms a b n s τ i hr hs ha hn hx had ctx hcid hi
    have ext : pwExtends S pre ns T full ms := pwExtends_trans _ _ _ _ _ _ _ _ _ (.step acts .same hs ha hn) hx
    have runT := pwExtends_replay _ _ _ _ _ _ ext hr
    obtain ⟨r,hpr,σ,hσ,he,hm,_⟩ := pwStep_ground_spec S ri U hs
    have hp : secSealPrem a b n full s τ r σ := by
      intro g hg
      obtain ⟨f,hf,hfe⟩ := hm g hg
      exact secSealFact_transport _ _ _ _ _ _ _ _ hfe (hi.1 f hf) _ (Fact.EqE.refl _ _ (g.subst σ)).2
    have freshmap (v : Var) (hv : frFact (.var v) ∈ r.prems) : frFact (σ v) ∈ (r.subst σ).prems := Multiset.mem_map_of_mem (Fact.subst σ) hv
    have useA (v : Var) (hv : frFact (.var v) ∈ r.prems) (hv' : σ v = exN a) := secUsesA S pre ns ri U acts T full ms r σ _ n a i hr hs ha hn hx hpr hσ he (hv' ▸ freshmap v hv) ctx.2.2.1
    have useB (v : Var) (hv : frFact (.var v) ∈ r.prems) (hv' : σ v = exN b) := secUsesB S pre ns ri U acts T full ms r σ n b s i hr hs ha hn hx hpr hσ he (hv' ▸ freshmap v hv) ctx.2.2.2.2
    have fclean (v : Var) (hv : v.sort = .fresh) (hA : r ≠ rule_client_initialise) (hB : r ≠ rule_client_register) (hfr : frFact (.var v) ∈ r.prems) : secSealClean a b (σ v) := secSeal_fresh_val a b σ v hσ hv (fun h => hA (useA v hfr h).1) (fun h => hB (useB v hfr h).1)
    have lift (f : Fact) (hf : f ∈ r.acts) := pwLift_occurs_extends _ _ _ _ _ _ hx _ _ (pwStep_ground_actions _ _ _ _ _ _ _ he ha hs f hf)
    have serv (h : exA "Server" true [.var ⟨"sid",.pub⟩] ∈ r.prems) : pwScalarServer full (σ ⟨"sid",.pub⟩) := by
      obtain ⟨f,hf,hrel⟩ := hm _ h
      exact pwScalarServerState S pre ns hr T full ms ext f hf _ hrel
    have noServ (m : Term) (hm' : exA "SCIn" false [.var ⟨"client",.pub⟩,.var ⟨"sid",.pub⟩,m] ∈ r.prems) (hServ : pwScalarServer full (σ ⟨"sid",.pub⟩)) : ¬ pwScalarServer full (σ ⟨"client",.pub⟩) := by
      obtain ⟨f,hf,hrel⟩ := hm _ hm'
      obtain ⟨j,hj⟩ := pwScalarSCIn_origin S pre ns hr f hf (σ ⟨"client",.pub⟩) (σ ⟨"sid",.pub⟩) (m.subst σ) hrel
      exact pwScalarServerExclusion T full ms runT had σ ⟨"client",.pub⟩ ⟨"sid",.pub⟩ j hσ rfl rfl (pwLift_occurs_extends _ _ _ _ _ _ ext j _ hj) hServ
    have md (hd : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f, r = MD.fn f) : secSealConc a b n full s τ r σ := by
      apply secSealMD _ _ _ _ _ _ _ _ hd hσ _ hp
      intro h; subst r
      exact fclean _ rfl (by intro h; exact (by decide : "MD_Fresh" ≠ "client_initialise") (congrArg Rule.name h)) (by intro h; exact (by decide : "MD_Fresh" ≠ "client_register") (congrArg Rule.name h)) (by decide)
    have net (h : r = rule_eavesdrop_server ∨ r = rule_impersonate_server ∨ r = rule_adversary_send ∨ r = rule_adversary_recv) : secSealConc a b n full s τ r σ := by
      apply secSealNetwork _ _ _ _ _ _ _ _ h ctx.2.1 hp
      intro hh; subst r
      obtain ⟨u,hu,hrel⟩ := hm (pwComp (.var ⟨"server",.pub⟩)) (by decide)
      exact pwScalarCompState S pre ns hr T full ms ext u hu _ hrel
    refine secSeal_advance a b n full s τ S pre ri U acts r σ hs ha he ?_ hi
    rcases hpr with hpr' | hpr'
    · rcases Theory.mem_allRules.1 hpr' with hR|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
      · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hR
        repeat' rcases hR with hR|hR
        all_goals try subst r
        all_goals try exact secSealConc_triv _ _ _ _ _ _ _ _ (by decide)
        · exact secSealForward T full ms runT had a b n s τ σ pre.length ctx.2.1 hσ (lift (exA "Communication" false [.var ⟨"sender",.pub⟩,.var ⟨"receiver",.pub⟩]) (by decide)) hp
        · exact net (.inl rfl)
        · exact net (.inr (.inl rfl))
        · exact net (.inr (.inr (.inl rfl)))
        · exact net (.inr (.inr (.inr rfl)))
        · intro g hg
          simp [rule_bruteforce] at hg; subst g
          exact hp (pwHuman (.var ⟨"v",.fresh⟩)) (by decide)
        · intro g hg
          simp [rule_solve_dlog] at hg; subst g
          exact hp (exA "Factor" true [.var ⟨"f",.msg⟩]) (by decide)
        · intro g hg
          simp [rule_solve_dlog_key] at hg; subst g
          exact secSeal_unpk a b _ (hp (exA "In" false [exUn "pk" (.var ⟨"sk",.msg⟩)]) (by decide))
        · apply secSealClientInit
          · apply secSeal_fresh_val a b σ _ hσ rfl
            · intro h
              have H := useA ⟨"pw",.fresh⟩ (by decide) h
              exact pwInit_distinct_fresh S pre ns ri U σ hr hs he hσ (h.trans H.2.2.2.symm)
            · intro h
              have H := useB ⟨"pw",.fresh⟩ (by decide) h
              exact (by decide : "client_initialise" ≠ "client_register") (congrArg Rule.name H.1)
          · by_cases h : σ ⟨"secret",.fresh⟩ = exN a
            · have H := useA ⟨"secret",.fresh⟩ (by decide) h
              exact .inr ⟨H.2.1.symm,EqE.of_eq H.2.2.1,EqE.of_eq h⟩
            · apply Or.inl
              apply secSeal_fresh_val a b σ _ hσ rfl h
              intro h'
              have H := useB ⟨"secret",.fresh⟩ (by decide) h'
              exact (by decide : "client_initialise" ≠ "client_register") (congrArg Rule.name H.1)
        · apply secSeal_register_step S pre ns ri U acts T full ms a b n s τ i σ hr hs ha hn hx ctx hσ he _ hp
          let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
          obtain ⟨f,hf,hrel⟩ := hm p (by decide)
          exact secClientID_transport _ _ _ hrel (hcid f hf) (by change "Client_0" ∈ _; decide) _ _ (Fact.EqE.refl _ _ (p.subst σ)).2
        · exact secSealServerRegister a b n full s τ σ (serv (by decide)) hp
        · apply secSealClientOne _ _ _ _ _ _ _ hσ
          exact fclean _ rfl (by intro h; exact (by decide : "client_reconstruct_phase1" ≠ "client_initialise") (congrArg Rule.name h)) (by intro h; exact (by decide : "client_reconstruct_phase1" ≠ "client_register") (congrArg Rule.name h)) (by decide)
        · apply secSealServerOne _ _ _ _ _ _ _ _ hp
          have hServ : pwScalarServer full (σ ⟨"sid",.pub⟩) := (hp (exA "Server_1" true [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"koprf_share",.msg⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩]) (by decide)).1
          exact noServ (exBin "pair" (.var ⟨"cid",.pub⟩) (.var ⟨"bhpw",.msg⟩)) (by decide) hServ
        · apply secSealClientTwo
          intro d hd
          apply fclean _ rfl (by intro h; exact (by decide : "client_reconstruct_phase2" ≠ "client_initialise") (congrArg Rule.name h)) (by intro h; exact (by decide : "client_reconstruct_phase2" ≠ "client_register") (congrArg Rule.name h))
          rcases hd with rfl|rfl|rfl <;> decide
        · apply secSealServerTwo _ _ _ _ _ _ _ _ (secVerify_not_adv S pre ns ri U acts T full ms n s σ hr hs ha hn hx had ctx.1 hσ he) hp
          have hServ : pwScalarServer full (σ ⟨"sid",.pub⟩) := (hp (exA "Server_2" false [.var ⟨"sid",.pub⟩,.var ⟨"cid",.pub⟩,.var ⟨"s_enc_share",.msg⟩,.var ⟨"kvfy",.msg⟩,.var ⟨"bhpw",.msg⟩]) (by decide)).1
          exact noServ (exBin "pair" (.var ⟨"sig",.msg⟩) (.var ⟨"R",.msg⟩)) (by decide) hServ
      · exact md (.inl rfl)
      · exact md (.inr (.inl rfl))
      · exact md (.inr (.inr (.inl rfl)))
      · exact md (.inr (.inr (.inr (.inl rfl))))
      · exact md (.inr (.inr (.inr (.inr ⟨f,rfl⟩))))
    · have h : r = freshRule := hpr'
      subst r
      exact secSealConc_triv _ _ _ _ _ _ _ _ (by decide)

theorem secSeal_run : ∀ S pre ns, Run thy.equations thy.sig thy.protocol S pre ns → ∀ T full ms, pwExtends S pre ns T full ms → thy.Admissible (Trace.ofLists full) → ∀ a b n s τ i, secCtx full a b n s τ i → (∀ f ∈ S, secClientID full f) ∧ secSealState a b n full s τ S pre := by
  intro S pre ns hr
  induction hr with
  | nil =>
    intro T full ms hx had a b n s τ i ctx
    simp [secSealState,pwOccurs]
  | @step S pre ns ri U acts hr hs ha hn ih =>
    intro T full ms hx had a b n s τ i ctx
    have ext : pwExtends S pre ns T full ms := pwExtends_trans _ _ _ _ _ _ _ _ _ (.step acts .same hs ha hn) hx
    obtain ⟨hc,hi⟩ := ih T full ms ext had a b n s τ i ctx
    exact ⟨secClientID_step _ _ _ _ _ _ had (pwExtends_trace_prefix _ _ _ _ _ _ hx) hs ha hc,secSeal_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hs ha hn hx had ctx hc hi⟩
  | @fresh S pre ns ri U acts x hr hs ha hf hnx ih =>
    intro T full ms hx had a b n s τ i ctx
    have ext : pwExtends S pre ns T full ms := pwExtends_trans _ _ _ _ _ _ _ _ _ (.fresh acts x .same hs ha hf hnx) hx
    obtain ⟨hc,hi⟩ := ih T full ms ext had a b n s τ i ctx
    refine ⟨secClientID_step _ _ _ _ _ _ had (pwExtends_trace_prefix _ _ _ _ _ _ hx) hs ha hc, ?_⟩
    have fr := pwStep_protocol_or_fresh S ri U hs
    rcases fr with hn|⟨q,rfl⟩
    · exact (hs.not_newFresh hn _ hf).elim
    have hnil : acts = [] := by simpa using ha.symm
    subst acts
    constructor
    · intro f hf
      rcases hs.mem_succ hf with hf|hf
      · exact hi.1 f hf
      · have hff : f = frFact (exN q) := by simpa using hf
        subst f
        intro xs h
        exact secSealShape_triv _ _ _ _ _ _ _ _ (by change "Fr" ∉ secSealNames; decide)
    · intro j v hv
      rcases pwOccurs_snoc_cases _ _ _ _ hv with ha'|ha'
      · exact hi.2 j v ha'
      · exact (by simpa [pwOccurs] using ha'.2 : False).elim

namespace MSR_verified_aux
set_option maxHeartbeats 12000000
set_option maxRecDepth 4000

theorem svrCheckedEquations : ∀ e ∈ thy.equations, e.wellSorted thy.sig ∧ svrMsg e.lhs ∧ svrMsg e.rhs ∧ ∀ v ∈ svrVars e.lhs ++ svrVars e.rhs, v.sort = .msg := by
  intro e he
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> simp [Equation.wellSorted, svrMsg, svrVars, thy, Term.wellSorted]

theorem svrCheckedProtocol : ∀ r ∈ thy.rules, svrStable r := by
  intro r hr
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> simp (config := {decide := true}) [svrStable, rule_forward, rule_eavesdrop_server, rule_impersonate_server, rule_adversary_send, rule_adversary_recv, rule_bruteforce, rule_bruteforce_hg, rule_bruteforce_pair, rule_bruteforce_pair_left, rule_bruteforce_pair_right, rule_bruteforce_hash, rule_bruteforce_senc, rule_bruteforce_senc_left, rule_bruteforce_senc_right, rule_bruteforce_sign, rule_bruteforce_sign_left_mid, rule_bruteforce_sign_left_right, rule_bruteforce_sign_mid_right, rule_bruteforce_sign_left, rule_bruteforce_sign_mid, rule_bruteforce_sign_right, rule_bruteforce_pk, rule_bruteforce_concat, rule_bruteforce_concat_left, rule_bruteforce_concat_right, rule_bruteforce_mul, rule_bruteforce_kdf, rule_bruteforce_kdf_left, rule_bruteforce_kdf_right, rule_create_server, rule_compromise_server, rule_solve_dlog, rule_solve_dlog_key, rule_client_initialise, rule_client_register, rule_server_register, rule_client_reconstruct_phase1, rule_server_reconstruct_phase1, rule_client_reconstruct_phase2, rule_server_reconstruct_phase2, rule_client_reconstruct_finish, List.forall_mem_cons, List.exists_mem_cons, svrObs, svrVars, svrMsg, svrRename, svrRenameC, thy, Term.wellSorted, TSort.subsort, Var.mk.injEq, or_imp, forall_and, or_and_right, exists_or]
end MSR_verified_aux

open MSR_verified_aux in
theorem MSR_verified : thy.MSR := by
  classical
  have hs : ∀ r ∈ thy.protocol, svrStable r := by
    intro r hr
    by_cases hp : r ∈ thy.rules
    · exact svrCheckedProtocol r hp
    · exact svrStable_md r hr hp
  have hp := svrPk_cancel_of (svrQprobe_sat_of (svrQbase_sat_of svrCheckedEquations))
  obtain ⟨h1,h2⟩ := svrStable_msr12 hs
  exact ⟨h1,h2,svrStable_msr3 hp hs⟩

namespace executability_verified_aux
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

theorem exConcreteChecks : exExecChecks exStart exCmds := by
  unfold exCmds
  simp only [exExecChecks]
  repeat' apply And.intro
  all_goals first
  | exact True.intro
  | (change _ ∈ thy.protocol; first | exact Theory.md_mem_allRules (MD.out_mem _) | exact Theory.md_mem_allRules (MD.inn_mem _) | exact Theory.mem_allRules_of_mem (by simp [thy]))
  | (change ∀ p : Var × Term, _; simp [exClient, exServers, exServerParams, exPV, exNV, exV, exServer, exProofMsg, exSign, exChallenge, exR, exK, exRand, exVerifyKey, exAuth', exAuth, exRes, exBlind, exHash, exSc, exSh, exPwBase, exPayload, exCipher, exShares, exRequest, exUn, exBin, exP, exN, Term.wellSorted, thy]; done)
  | (change _ ∉ _; decide)
  | decide

theorem exAuth_eq : svrEq exAuth' exAuth := by
  let b := exN "b"
  let base := exPwBase
  let s := exBin "sadd" (exSc "2") (exSc "3")
  let u := exBin "sadd" (exSc "1") s
  let ib := exUn "inv" b
  let mm := exBin "mult"
  let ee := exBin "exp"
  let pp := exBin "padd"
  let z := pp (exRes "1") (pp (exRes "2") (exRes "3"))
  have hcombine : svrEq z (ee exBlind u) := by
    apply EqE.symm
    refine EqE.trans (u := pp (exRes "1") (ee exBlind s)) (exExp_sadd exBlind (exSc "1") s ?_ ?_ ?_) ?_
    · simp [svrMsg, exBlind, exPwBase, exN, exUn, exBin, Term.wellSorted, thy]
    · simp [svrMsg, exSc, exN]
    · simp [s,svrMsg, exSc, exN,exBin,Term.wellSorted,thy]
    · refine exCong.2 "padd" (exRes "1") (ee exBlind s) (exRes "1") (pp (exRes "2") (exRes "3")) ?_ ?_ ?_ ?_ ?_ (EqE.refl _) (exExp_sadd exBlind (exSc "2") (exSc "3") ?_ ?_ ?_)
      all_goals simp [s, ee, pp, svrMsg, exRes, exBlind, exPwBase, exN, exSc, exUn, exBin, Term.wellSorted, thy]
  have hcancel : svrEq (mm (mm b u) ib) u := by
    refine EqE.trans (u := mm (mm u b) ib) ?_ (EqE.trans (u := mm u (mm b ib)) ?_ (EqE.trans (u := mm u exOne) ?_ ?_))
    · refine exCong.2 "mult" (mm b u) ib (mm u b) ib ?_ ?_ ?_ ?_ ?_ (exMult_eqs.1 b u ?_ ?_) (EqE.refl _)
      all_goals simp [mm,ib,b,u,s,svrMsg,exBin,exUn,exSc,exN,Term.wellSorted,thy]
    · apply exMult_eqs.2.1 <;> simp [ib,b,u,s,svrMsg,exBin,exUn,exSc,exN,Term.wellSorted,thy]
    · refine exCong.2 "mult" u (mm b ib) u exOne ?_ ?_ ?_ ?_ ?_ (EqE.refl _) (exMult_eqs.2.2.1 b ?_)
      all_goals simp [mm,ib,b,u,s,svrMsg,exBin,exUn,exOne,exSc,exN,Term.wellSorted,thy]
    · apply exMult_eqs.2.2.2 <;> simp [u,s,svrMsg,exBin,exSc,exN,Term.wellSorted,thy]
  have hexp : svrEq (ee z ib) (ee base u) := by
    refine EqE.trans (u := ee (ee exBlind u) ib) ?_ (EqE.trans (u := ee (ee base (mm b u)) ib) ?_ (EqE.trans (u := ee base (mm (mm b u) ib)) ?_ ?_))
    · refine exCong.2 "exp" z ib (ee exBlind u) ib ?_ ?_ ?_ ?_ ?_ hcombine (EqE.refl _)
      all_goals simp [z,ee,pp,ib,b,u,s,svrMsg,exRes,exBlind,exPwBase,exBin,exUn,exSc,exN,Term.wellSorted,thy]
    · refine exCong.2 "exp" (ee exBlind u) ib (ee base (mm b u)) ib ?_ ?_ ?_ ?_ ?_ (exExp_exp base b u ?_ ?_ ?_) (EqE.refl _)
      all_goals simp [ee,mm,ib,b,base,u,s,svrMsg,exBlind,exPwBase,exBin,exUn,exSc,exN,Term.wellSorted,thy]
    · apply exExp_exp <;> simp [ee,mm,ib,b,base,u,s,svrMsg,exBlind,exPwBase,exBin,exUn,exSc,exN,Term.wellSorted,thy]
    · refine exCong.2 "exp" base (mm (mm b u) ib) base u ?_ ?_ ?_ ?_ ?_ (EqE.refl _) hcancel
      all_goals simp [mm,ib,b,base,u,s,svrMsg,exPwBase,exBin,exUn,exSc,exN,Term.wellSorted,thy]
  refine exCong.1 "h" (exBin "pair" (exN "pw") (ee z ib)) (exBin "pair" (exN "pw") (ee base u)) ?_ ?_ ?_ (exCong.2 "pair" (exN "pw") (ee z ib) (exN "pw") (ee base u) ?_ ?_ ?_ ?_ ?_ (EqE.refl _) hexp)
  all_goals simp [z,ee,pp,ib,b,base,u,s,svrMsg,exRes,exBlind,exPwBase,exBin,exUn,exSc,exN,Term.wellSorted,thy]

theorem exVerify_at (k : String) (a b c d : Term) (ha : svrMsg a) (hb : svrMsg b) (hc : svrMsg c) (hd : svrMsg d) (he : List.Forall₂ svrEq [a,b,c,d] [exSign k,exChallenge k,exR k,exVerifyKey k]) : svrEq (.app ⟨"revealVerify",4⟩ [a,b,c,d]) (.app ⟨"true",0⟩ []) := by
  have hk : svrEq (exK exAuth k) (exK exAuth' k) := by
    refine exCong.2 "KDF" exAuth (exP k) exAuth' (exP k) ?_ ?_ ?_ ?_ ?_ exAuth_eq.symm (EqE.refl _)
    all_goals simp [svrMsg, exAuth, exAuth', exRes, exBlind, exPwBase, exHash, exSc, exN, exP, exBin, exUn, Term.wellSorted, thy]
  have hp : svrEq (exVerifyKey k) (exUn "pk" (exK exAuth' k)) := by
    refine exCong.1 "pk" (exK exAuth k) (exK exAuth' k) ?_ ?_ ?_ hk
    all_goals simp [svrMsg, exK, exAuth, exAuth', exRes, exBlind, exPwBase, exHash, exSc, exN, exP, exBin, exUn, Term.wellSorted, thy]
  simp only [Forall2.cons_iff, Forall2.nil_iff, and_true] at he
  refine EqE.trans (u := .app ⟨"revealVerify",4⟩ [exSign k,exChallenge k,exR k,exUn "pk" (exK exAuth' k)]) (EqE.app _ (.cons he.1 (.cons he.2.1 (.cons he.2.2.1 (.cons (he.2.2.2.trans hp) .nil)))) ?_ ?_) (exVerify (exChallenge k) (exRand k) (exK exAuth' k) ?_ ?_ ?_)
  · exact (svrMsg_app _ _ (by simp [thy]) rfl (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl|rfl|rfl|rfl <;> assumption)).1
  all_goals simp [svrMsg, exSign, exChallenge, exR, exRand, exServer, exK, exAuth', exRes, exBlind, exPwBase, exHash, exSc, exN, exP, exBin, exUn, Term.wellSorted, thy]

theorem exReveal_ok : restriction_REVEAL_VERIFY.holds thy.equations thy.sig (Trace.ofLists exTrace) := by
  unfold Formula.holds restriction_REVEAL_VERIFY
  intro θ a b c d i h
  obtain ⟨g,n,hm,_,he⟩ := exAct_scan _ _ _ _ h
  rw [exTrace_restr_hits.2.2.1] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  change svrEq (.app ⟨"revealVerify",4⟩ [a.1,b.1,c.1,d.1]) (.app ⟨"true",0⟩ [])
  rcases hm with (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩) <;>
    exact exVerify_at _ _ _ _ _ ⟨a.2.2,a.2.1.1⟩ ⟨b.2.2,b.2.1.1⟩ ⟨c.2.2,c.2.1.1⟩ ⟨d.2.2,d.2.1.1⟩ he.2
end executability_verified_aux

open executability_verified_aux in
theorem executability_verified : thy.ExistsTrace lemma_executability := by
  exact exBundle exConcreteChecks exReveal_ok (exFinish_ok exAuth_eq)

namespace post_quantum_attack_verified_aux
set_option maxHeartbeats 15000000
set_option maxRecDepth 6000

theorem pqValidatedChecks : exExecChecks exStart pqCmds := by
  unfold pqCmds pqPrefix pqSuffix
  simp only [exCmds, List.take_succ_cons, List.take_zero, List.nil_append, List.cons_append]
  simp only [exExecChecks]
  repeat' apply And.intro
  all_goals first
  | exact True.intro
  | (change _ ∈ thy.protocol; first | exact Theory.md_mem_allRules (MD.out_mem _) | exact Theory.md_mem_allRules (MD.inn_mem _) | exact Theory.md_mem_allRules (MD.pub_mem _) | exact Theory.md_mem_allRules (MD.fn_mem (by simp [thy])) | exact Theory.mem_allRules_of_mem (by simp [thy]))
  | (change ∀ p : Var × Term, _; simp [pqSum, pqSum23, pqPoint, pqPair, exClient, exServers, exPV, exNV, exV, exVerifyKey, exK, exAuth, exHash, exSc, exPwBase, exUn, exBin, exP, exN, Term.wellSorted, thy]; done)
  | (change _ ∉ _; decide)
  | decide

theorem pqValidatedRestrictions : thy.Admissible (Trace.ofLists pqTrace) := by
  intro f hf
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · unfold Formula.holds restriction_NEQ
    intro θ x y i ha
    obtain ⟨g,n,hm,ht,he⟩ := exAct_scan _ _ _ _ ha
    rw [pqRestrHits.1] at hm
    apply exNeq_ok θ x y i
    exact exScan_intro _ g _ _ n (he.1 ▸ hm) ht he
  · unfold Formula.holds restriction_DISTINCT
    intro θ x y z i ha
    obtain ⟨g,n,hm,ht,he⟩ := exAct_scan _ _ _ _ ha
    rw [pqRestrHits.2.1] at hm
    simp only [List.mem_singleton, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩
    apply exDistinct_ok θ x y z i
    refine exScan_intro _ _ _ _ 12 ?_ ht he
    change (_,12) ∈ exHits exTrace ⟨"DISTINCT",false,3⟩
    rw [exTrace_restr_hits.2.1]
    simp
  · unfold Formula.holds restriction_REVEAL_VERIFY
    intro θ a b c d i h
    obtain ⟨g,n,hm,_,_⟩ := exAct_scan _ _ _ _ h
    rw [pqRestrHits.2.2.1] at hm
    simp at hm
  · unfold Formula.holds restriction_communication_between_clients_and_servers
    intro θ s r i j k h
    obtain ⟨g,n,hm,_,_⟩ := exAct_scan _ _ _ _ h.1.1
    rw [pqRestrHits.2.2.2.1] at hm
    simp at hm
  · apply svrOffline_noServer
    intro a ha h
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 ha
    have hm := (exHits_at _ _ _).2 ⟨a,hi,h⟩
    change (_,i) ∈ exHits pqTrace ⟨"ServerAction",false,0⟩ at hm
    rw [pqRestrHits.2.2.2.2.1] at hm
    simp at hm

def pqSumDom : Dom thy.sig .msg := ⟨pqSum, ⟨rfl,rfl⟩, by simp [pqSum, pqSum23, exBin, exSc, exN, Term.wellSorted, thy]⟩
def pqAuthDom : Dom thy.sig .msg := ⟨exAuth, ⟨rfl,rfl⟩, by simp [exAuth, exHash, exPwBase, exUn, exBin, exSc, exN, Term.wellSorted, thy]⟩
end post_quantum_attack_verified_aux

open post_quantum_attack_verified_aux in
theorem post_quantum_attack_verified : thy.ExistsTrace lemma_post_quantum_attack := by
    have hrun : exConfRun pqFinal := exRun_checks pqCmds exStart Run.nil pqValidatedChecks
    refine ⟨pqTrace.length, Trace.ofLists pqTrace, Theory.traces_of_run hrun, pqValidatedRestrictions, ?_⟩
    intro θ
    refine ⟨pqUnique θ, ?_⟩
    refine ⟨exPwDom, exPwDom, pqSumDom, pqAuthDom, exAt 12, exAt 33, exAt 12, exAt 21, exAt 12, exAt 38, ?_⟩
    refine ⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · exact pqScan_intro _ (exA "Secret" false [exN "pw", exP "pw", exN "pw"]) _ _ 12 (pqSecretHits _ _ (by simp)) rfl (Fact.EqE.of_eq rfl)
    · exact pqScan_intro _ (exA "K" true [exN "pw"]) _ _ 33 (by decide) rfl (Fact.EqE.of_eq rfl)
    · exact pqScan_intro _ (exA "Secret" false [exN "pw", exP "koprf", pqSum]) _ _ 12 (pqSecretHits _ _ (by simp)) rfl (Fact.EqE.of_eq rfl)
    · exact pqScan_intro _ (exA "K" true [pqSum]) _ _ 21 (by decide) rfl (Fact.EqE.of_eq rfl)
    · exact pqScan_intro _ (exA "Secret" false [exN "pw", exP "kauth", exAuth]) _ _ 12 (pqSecretHits _ _ (by simp)) rfl (Fact.EqE.of_eq rfl)
    · exact pqScan_intro _ (exA "K" true [exAuth]) _ _ 38 (by decide) rfl (Fact.EqE.of_eq rfl)
    · intro h
      obtain ⟨s1,s2,s3,o,p,q,r,hh⟩ := h
      obtain ⟨g,n,hm,_,_⟩ := exAct_scan _ _ _ _ hh.2
      rw [pqRestrHits.2.2.2.2.2] at hm
      simp at hm

theorem pw_pre_quantum_secrecy_verified : thy.AllTraces lemma_pw_pre_quantum_secrecy := by
  apply pwProtectedRegistrationFirstGate_suffices
  intro U V W T pre tr full vs ws ms ri acts σ sid n g t hpre hst ha hn hVW hWT had hcomp hno hfirst hmask hσ hEq hpw hsid hg hmatch fb hfb heb
  obtain ⟨d,b,hd,hs,hb,hFr⟩ := pwProtectedRegistration_oprf_fresh σ sid hσ hsid
  have hVW' : pwExtends U pre vs W tr ws := pwExtends_trans _ _ _ _ _ _ _ _ _ (.step acts .same hst ha hn) hVW
  have hVF : pwExtends V (pre ++ [acts]) vs T full ms := pwExtends_trans _ _ _ _ _ _ _ _ _ hVW hWT
  have hUF : pwExtends U pre vs T full ms := pwExtends_trans _ _ _ _ _ _ _ _ _ hVW' hWT
  have hbNot := pwOprf_not_blinding_name U V T pre full vs ms ri acts σ b hpre hst ha hn hVF hEq hFr
  obtain ⟨suf,hfull⟩ := pwExtends_trace_prefix _ _ _ _ _ _ hVF
  have cert : pwMixAuthCertificate full n (pwRegAuth σ) := by
    rw [hfull]
    exact pwMix_auth_certificate_of_step U pre ri V acts suf σ n hst ha hEq hpw
  have hcert := cert
  obtain ⟨i,hi,_⟩ := hcert
  have hFresh : ∀ (a : String), a = "1" ∨ a = "2" ∨ a = "3" → ∀ (s : String), s = "koprf" ∨ s = "s_enc" → frFact (.var ⟨s ++ a,.fresh⟩) ∈ rule_client_register.prems := by
    intro a h s k
    rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl <;> decide
  have hBlind : ∀ v : Var, frFact (.var v) ∈ rule_client_register.prems → ∀ m, σ v = exN m → ¬ pwBlindSet full m := by
    intro v hv m hm
    have hh := Multiset.mem_map_of_mem (Fact.subst σ) hv
    change frFact (σ v) ∈ (rule_client_register.subst σ).prems at hh
    rw [hm] at hh
    exact pwOprf_not_blinding_name U V T pre full vs ms ri acts σ m hpre hst ha hn hVF hEq hh
  have hAuth : pwRegMixClean full full n b (pwRegAuth σ) := by
    apply pwMixAuth_dark _ _ _ _ _ hσ _ (fun _ => ⟨d,hd,hb⟩)
    intro a h
    obtain ⟨m,hm⟩ := pwFresh_val σ hσ ⟨"koprf" ++ a,.fresh⟩ rfl
    exact ⟨m,hm,hBlind _ (hFresh a h _ (.inl rfl)) m hm⟩
  have hsc := pwScalarCore_from_registration U V W T pre tr full vs ws ms ri acts σ sid b d hpre hst ha hn hVW hWT had hcomp hno hσ hEq hd hs hb hFr
  have hW := pwExtends_replay U pre vs W tr ws hVW' hpre
  have hMix := pwMixMark_run W tr ws hW T full ms hWT n b i (pwRegAuth σ) hi hbNot cert hAuth hno hfirst
  have hMixPre := pwMixMark_run U pre vs hpre T full ms hUF n b i (pwRegAuth σ) hi hbNot cert hAuth (fun j h => hno j (pwLift_occurs_extends _ _ _ _ _ _ hVW' j _ h)) (fun j v h => hfirst j v (pwLift_occurs_extends _ _ _ _ _ _ hVW' j _ h))
  have hSec : pwRegMixClean full full n b (σ ⟨"secret",.fresh⟩) := by
    let p := pwClient0 (.var ⟨"cid",.pub⟩) (.var ⟨"pw",.fresh⟩) (.var ⟨"secret",.fresh⟩)
    have hp : p ∈ rule_client_register.prems := by decide
    have hmp : p.subst σ ∈ (rule_client_register.subst σ).prems := Multiset.mem_map_of_mem _ hp
    obtain ⟨u,hu,he⟩ := hEq.2.1.symm.mem hmp
    have hU := hst.mem_prem hu
    exact (pwUniformFact_transport _ (pwRegMix_clean_ready full full n b).1 _ _ he (hMixPre.1 u hU)).2 rfl _ rfl
  have hShare : ∀ a : String, a = "1" ∨ a = "2" ∨ a = "3" → pwRegMixClean full full n b (σ ⟨"s_enc" ++ a,.fresh⟩) := by
    intro a h
    have hh := hFresh a h _ (.inr rfl)
    exact pwMixFresh_clean_at _ _ _ _ σ _ hσ rfl (pwFresh_use_target_name U pre vs ri V acts rule_client_register σ n T full ms i _ hpre hst ha hEq hh hVF hn hi (by decide)) (hBlind _ hh)
  have hAgree : ∀ j u, (pwOccurs tr j (kFact u) ∨ pwOccurs tr j (pwHuman u)) → pwMixAgreeTerm full n b u := by
    intro j u h
    rcases h with h|h
    · exact pwMixAgree_of_clean _ _ _ _ (hMix.2 j u h) (hsc.1.2.1 j u h)
    · exact pwMixAgree_human W tr ws T full ms n b sid hW hWT hsc j u h
  have hG := pwMixGuess_state W tr ws hW full n b hAgree t fb hfb heb
  obtain ⟨u,hu,heu⟩ := pwRegCandidate_terms_exact σ g t hg hmatch
  have hBad := (pwMixGuess_eq full n b t u heu).1 hG
  have hClean := pwMixReg_candidates_clean full n b σ hAuth hSec hShare u hu
  rcases hBad with h|h
  · have h0 := (hClean.2 0).1
    have hp := h.2
    change 0 < ((pwRegMixVal full full n b u).1.2 0).1.1 at hp
    rw [h0] at hp
    exact Rat.lt_irrefl hp
  · rw [pwSignShape_reg_zero σ hσ u hu] at h
    exact Rat.lt_irrefl h

theorem secrecy_verified : thy.AllTraces lemma_secrecy := by
  apply secScoped_suffices
  intro S tr ns hr had σ i j s hσ hsec hin hmem hncomp hk
  obtain ⟨n,hn⟩ := pwFresh_val σ hσ ⟨"pw",.fresh⟩ rfl
  obtain ⟨a,ha⟩ := pwFresh_val σ hσ ⟨"secret",.fresh⟩ rfl
  obtain ⟨s1,h1⟩ := pwPub_val σ hσ ⟨"sid1",.pub⟩ rfl
  obtain ⟨s2,h2⟩ := pwPub_val σ hσ ⟨"sid2",.pub⟩ rfl
  obtain ⟨s3,h3⟩ := pwPub_val σ hσ ⟨"sid3",.pub⟩ rfl
  rw [hn,ha] at hsec
  rw [hn,h1,h2,h3] at hin
  rw [h1,h2,h3] at hmem
  rw [ha] at hk
  have hnames : s ∈ [s1,s2,s3] := by
    simpa [exP] using hmem
  obtain ⟨X,Y,xs,ys,ri,acts,hX,hXY,hacts,hcur,_,hext⟩ := pwAligned_origin_step S tr ns hr i _ hsec
  obtain ⟨r,τ,g,hr',hτ,hEq,hg,hrel,_⟩ := pwAligned_ground_action_source X ri Y acts _ hXY hacts hcur
  have rreg := pwSecret_source r hr' g hg hrel.1.symm
  subst r
  obtain ⟨_,hPwd,hScr⟩ := secLabel_match τ g (exN n) (exN a) hg hrel
  have hp := secFresh_eq τ _ n hτ rfl hPwd
  have hq := secFresh_eq τ _ a hτ rfl hScr
  have hprefix := pwExtends_trace_prefix _ _ _ _ _ _ hext
  have hix : (tr.take i).length = i := by
    have := pwOccurs_strict_bound _ _ _ hsec
    simp [List.length_take,Nat.min_eq_left (by omega : i ≤ tr.length)]
  have hAt : pwOccurs [acts] 0 (pwInvolved (exN n) (exP s1) (exP s2) (exP s3)) := by
    obtain ⟨tl,ht⟩ := hprefix
    rw [ht,hix.symm] at hin
    exact secAtStep (tr.take i) acts tl _ (by simpa only [hix] using hin)
  obtain ⟨h1',h2',h3'⟩ := pwRegistration_fixed_involved ri τ acts n s1 s2 s3 hEq hacts hτ hAt
  have parts : ∀ d, secSlot d → ∃ b, τ ⟨"s_enc"++d,.fresh⟩ = exN b := fun d hd => pwFresh_val τ hτ ⟨"s_enc"++d,.fresh⟩ rfl
  have hslot : ∃ d, secSlot d ∧ τ ⟨"sid"++d,.pub⟩ = exP s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hnames
    rcases hnames with rfl|rfl|rfl
    · exact ⟨"1",.inl rfl,h1'⟩
    · exact ⟨"2",.inr (.inl rfl),h2'⟩
    · exact ⟨"3",.inr (.inr rfl),h3'⟩
  obtain ⟨d,hd,hdS⟩ := hslot
  obtain ⟨b,hb⟩ := parts d hd
  have hstep (f : Fact) (hf : f ∈ rule_client_register.acts) : pwOccurs tr i (f.subst τ) := by
    rw [← hix]
    exact pwLift_occurs_extends _ _ _ _ _ _ hext _ _ (pwStep_ground_actions _ _ _ _ _ _ _ hEq hacts hXY f hf)
  have hP : pwOccurs tr i (pwFact (exN n) (exN n)) := by
    have h := hstep (pwFact (.var ⟨"pw",.fresh⟩) (.var ⟨"pw",.fresh⟩)) (by decide)
    change pwOccurs tr i (pwFact (τ ⟨"pw",.fresh⟩) (τ ⟨"pw",.fresh⟩)) at h
    simpa only [hp] using h
  have hReg : pwOccurs tr i (secRegAct (τ ⟨"cid",.pub⟩) n a) := by
    have h := hstep (exA "ClientRegister" false [.var ⟨"cid",.pub⟩,.var ⟨"pw",.fresh⟩,.var ⟨"secret",.fresh⟩]) (by decide)
    change pwOccurs tr i (exA "ClientRegister" false [τ ⟨"cid",.pub⟩,τ ⟨"pw",.fresh⟩,τ ⟨"secret",.fresh⟩]) at h
    rw [hp,hq] at h
    exact h
  have hShares : pwOccurs tr i (secShareAct n b s) := by
    let f := exA "SencShare" false [.var ⟨"pw",.fresh⟩,.var ⟨"s_enc"++d,.fresh⟩,.var ⟨"sid"++d,.pub⟩]
    have hf : f ∈ rule_client_register.acts := by rcases hd with rfl|rfl|rfl <;> decide
    have h := hstep f hf
    change pwOccurs tr i (exA "SencShare" false [τ ⟨"pw",.fresh⟩,τ ⟨"s_enc"++d,.fresh⟩,τ ⟨"sid"++d,.pub⟩]) at h
    rw [hp,hb,hdS] at h
    exact h
  have hServ : pwScope tr s := by
    obtain ⟨k,_,hk'⟩ := pwInvolved_requires_creation S tr ns hr i _ _ _ _ hin _ hmem
    refine ⟨⟨k,hk'⟩,?_,hncomp⟩
    intro h; subst s
    exact pwNoAdvServer S tr ns hr had k hk'
  have ctx : secCtx tr a b n s τ i := ⟨⟨s1,s2,s3,i,hP,hin,hnames,hncomp⟩,hServ,hReg,hP,hShares⟩
  exact secSeal_raw a b ((secSeal_run S tr ns hr S tr ns .same had a b n s τ i ctx).2.2 j _ hk)

end LM_SVR3

#print axioms LM_SVR3.MSR_verified
#print axioms LM_SVR3.executability_verified
#print axioms LM_SVR3.post_quantum_attack_verified
#print axioms LM_SVR3.pw_pre_quantum_secrecy_verified
#print axioms LM_SVR3.secrecy_verified
