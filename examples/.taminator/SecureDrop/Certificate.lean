import TamarinLib
open TamarinLib

namespace LM_SecureDrop

/-- Tamarin rule:
  rule APKE_MessageSpaceAdversary:
    [ In(m) ] --[ AdversaryActivity() ]-> [ !APKE_MessageSpace(m) ]
-/

def rule_APKE_MessageSpaceAdversary : Rule where
  name := "APKE_MessageSpaceAdversary"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"m", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"APKE_MessageSpace", true, 1⟩, [.var ⟨"m", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule APKE_OutsiderAuth1[no_derivcheck]:
    [ In(<~x, pk(~y), pt, ad, info>) ]
    --[ AdversaryActivity() ]->
    [ Out(APKE_Enc(~y, pk(~x), pt, ad, info))
    , !APKE_MessageSpace(pt) ]
-/

def rule_APKE_OutsiderAuth1 : Rule where
  name := "APKE_OutsiderAuth1"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"x", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"y", .fresh⟩], .app ⟨"pair", 2⟩ [.var ⟨"pt", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ad", .msg⟩, .var ⟨"info", .msg⟩]]]]]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"APKE_Enc", 5⟩ [.var ⟨"y", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"x", .fresh⟩], .var ⟨"pt", .msg⟩, .var ⟨"ad", .msg⟩, .var ⟨"info", .msg⟩]]⟩,
     ⟨⟨"APKE_MessageSpace", true, 1⟩, [.var ⟨"pt", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule PKE_MessageSpaceAdversary:
    [ In(m) ] --[ AdversaryActivity() ]-> [ !PKE_MessageSpace(m) ]
-/

def rule_PKE_MessageSpaceAdversary : Rule where
  name := "PKE_MessageSpaceAdversary"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"m", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"PKE_MessageSpace", true, 1⟩, [.var ⟨"m", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ClientOut[color=#ffffff]:
    [ Client_Out(~sess, $Server, msg), !SecureDropInstance($Server) ]
    -->
    [ !Client(~sess, $Server, msg) ]
-/

def rule_ClientOut : Rule where
  name := "ClientOut"
  prems := ([⟨⟨"Client_Out", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩,
     ⟨⟨"SecureDropInstance", true, 1⟩, [.var ⟨"Server", .pub⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Client", true, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ServerOut[color=#ffffff]:
    [ Server_Out(~sess, $Server, msg), !SecureDropInstance($Server) ]
    -->
    [ !Server(~sess, $Server, msg) ]
-/

def rule_ServerOut : Rule where
  name := "ServerOut"
  prems := ([⟨⟨"Server_Out", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩,
     ⟨⟨"SecureDropInstance", true, 1⟩, [.var ⟨"Server", .pub⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Server", true, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ClientToServer[color=#ffffff]:
    [ !Client(~sess, $Server, msg) ]
    -->
    [ Server_In(~sess, $Server, msg) ]
-/

def rule_ClientToServer : Rule where
  name := "ClientToServer"
  prems := ([⟨⟨"Client", true, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Server_In", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ServerToClient[color=#ffffff]:
    [ !Server(~sess, $Server, msg) ]
    -->
    [ Client_In(~sess, $Server, msg) ]
-/

def rule_ServerToClient : Rule where
  name := "ServerToClient"
  prems := ([⟨⟨"Server", true, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Client_In", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule AdversaryClientOut[color=#ff6961]:
    [ In(~sess), In(msg), !SecureDropInstance($Server) ]
    --[ AdversaryActivity() ]->
    [ !Client(~sess, $Server, msg) ]
-/

def rule_AdversaryClientOut : Rule where
  name := "AdversaryClientOut"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"msg", .msg⟩]⟩,
     ⟨⟨"SecureDropInstance", true, 1⟩, [.var ⟨"Server", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Client", true, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ServerCompromise[color=#ff6961]:
    [ !SecureDropInstance($Server) ]
    --[ AdversaryActivity()
      , SecureDropInstanceCompromise($Server) ]->
    [ !ActiveCompromise($Server) ]
-/

def rule_ServerCompromise : Rule where
  name := "ServerCompromise"
  prems := ([⟨⟨"SecureDropInstance", true, 1⟩, [.var ⟨"Server", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩,
     ⟨⟨"SecureDropInstanceCompromise", false, 1⟩, [.var ⟨"Server", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"ActiveCompromise", true, 1⟩, [.var ⟨"Server", .pub⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Snapshot[color=#ff6961]:
    [ !SecureDropInstance($Server) ]
    --[ AdversaryActivity()
      , SecureDropInstanceReadAccess($Server) ]->
    [ !PassiveCompromise($Server) ]
-/

def rule_Snapshot : Rule where
  name := "Snapshot"
  prems := ([⟨⟨"SecureDropInstance", true, 1⟩, [.var ⟨"Server", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩,
     ⟨⟨"SecureDropInstanceReadAccess", false, 1⟩, [.var ⟨"Server", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"PassiveCompromise", true, 1⟩, [.var ⟨"Server", .pub⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ServerToAdversaryClient[color=#ff6961]:
    [ In(adversarySess), !Server(adversarySess, $Server, msg) ]
    --[ AdversaryActivity() ]->
    [ Out(msg) ]
-/

def rule_ServerToAdversaryClient : Rule where
  name := "ServerToAdversaryClient"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"adversarySess", .msg⟩]⟩,
     ⟨⟨"Server", true, 3⟩, [.var ⟨"adversarySess", .msg⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ServerAdversaryFromClient[color=#ff6961]:
    [ !Client(~sess, $Server, msg), !ActiveCompromise($Server) ]
    --[ AdversaryActivity() ]->
    [ Out(msg) ]
-/

def rule_ServerAdversaryFromClient : Rule where
  name := "ServerAdversaryFromClient"
  prems := ([⟨⟨"Client", true, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩,
     ⟨⟨"ActiveCompromise", true, 1⟩, [.var ⟨"Server", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ServerAdversaryToClient[color=#ff6961]:
    [ !Client(~sess, $Server, msg), !ActiveCompromise($Server), In(m) ]
    --[ AdversaryActivity() ]->
    [ !Server(~sess, $Server, m) ]
-/

def rule_ServerAdversaryToClient : Rule where
  name := "ServerAdversaryToClient"
  prems := ([⟨⟨"Client", true, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"msg", .msg⟩]⟩,
     ⟨⟨"ActiveCompromise", true, 1⟩, [.var ⟨"Server", .pub⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"m", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Server", true, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"Server", .pub⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule PQAttackerStart[color=#ff6961]:
    [] --[ PQAttack(), AdversaryActivity() ]-> [ !PQAttacker() ]
-/

def rule_PQAttackerStart : Rule where
  name := "PQAttackerStart"
  prems := ([] : List Fact)
  acts := ([⟨⟨"PQAttack", false, 0⟩, []⟩,
     ⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"PQAttacker", true, 0⟩, []⟩] : List Fact)

/-- Tamarin rule:
  rule PQAttacker[color=#ff6961]:
    [ !PQAttacker(), !NonPQSecKey(k) ] --> [ Out(k) ]
-/

def rule_PQAttacker : Rule where
  name := "PQAttacker"
  prems := ([⟨⟨"PQAttacker", true, 0⟩, []⟩,
     ⟨⟨"NonPQSecKey", true, 1⟩, [.var ⟨"k", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"k", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Register_Newsroom_Key[color=#ffee00]:
    let public_key = pk(~ltk) in
    [ Fr(~ltk) ]
    --[ PrePQAttack()
      , OnlyOnce($NR)
      , Honest(public_key) ]->
    [ !SecureDropInstance($NR)
    , !LongTerm_Newsroom_Key($NR, ~ltk)
    , !Public_Newsroom_Key($NR, public_key)
    , Out(public_key)
    , !NonPQSecKey(~ltk) ]
-/

def rule_Register_Newsroom_Key : Rule where
  name := "Register_Newsroom_Key"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"ltk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"PrePQAttack", false, 0⟩, []⟩,
     ⟨⟨"OnlyOnce", false, 1⟩, [.var ⟨"NR", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩] : List Fact)
  concs := ([⟨⟨"SecureDropInstance", true, 1⟩, [.var ⟨"NR", .pub⟩]⟩,
     ⟨⟨"LongTerm_Newsroom_Key", true, 2⟩, [.var ⟨"NR", .pub⟩, .var ⟨"ltk", .fresh⟩]⟩,
     ⟨⟨"Public_Newsroom_Key", true, 2⟩, [.var ⟨"NR", .pub⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩,
     ⟨⟨"NonPQSecKey", true, 1⟩, [.var ⟨"ltk", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_Newsroom_Key[color=#ff6961]:
    [ !LongTerm_Newsroom_Key($NR, ~ltk) ]
    --[ Reveal_Newsroom_Key($NR)
      , AdversaryActivity() ]->
    [ Out(~ltk) ]
-/

def rule_Reveal_Newsroom_Key : Rule where
  name := "Reveal_Newsroom_Key"
  prems := ([⟨⟨"LongTerm_Newsroom_Key", true, 2⟩, [.var ⟨"NR", .pub⟩, .var ⟨"ltk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Reveal_Newsroom_Key", false, 1⟩, [.var ⟨"NR", .pub⟩]⟩,
     ⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"ltk", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Register_Source_Passphrase[color=#ffee00]:
    let s_fetching_sk = kdf(<'fetch', ~passphrase>)
        s_fetching_pk = 'g'^s_fetching_sk
        s_pke_sk = kdf(<'pke', ~passphrase>)
        s_pke_pk = pk(s_pke_sk)
        s_apke_sk = kdf(<'apke', ~passphrase>)
        s_apke_pk = pk(s_apke_sk)
    in
    [ Fr(~passphrase) ]
    --[ Honest(s_fetching_pk)
      , Honest(s_pke_pk)
      , Honest(s_apke_pk)
      , Source(s_apke_pk)
      , PrePQAttack() ]->
    [ !LongTerm_Source_Key(s_fetching_sk, s_pke_sk, s_apke_sk)
    , !Passphrase(s_apke_pk, ~passphrase)
    , !NonPQSecKey(s_fetching_sk)
    , !NonPQSecKey(s_pke_sk)
    , Out(<s_fetching_pk, s_pke_pk, s_apke_pk>) ]
-/

def rule_Register_Source_Passphrase : Rule where
  name := "Register_Source_Passphrase"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"passphrase", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Honest", false, 1⟩, [.app ⟨"exp", 2⟩ [.const (.pub "g"), .app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "fetch"), .var ⟨"passphrase", .fresh⟩]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "pke"), .var ⟨"passphrase", .fresh⟩]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "apke"), .var ⟨"passphrase", .fresh⟩]]]]⟩,
     ⟨⟨"Source", false, 1⟩, [.app ⟨"pk", 1⟩ [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "apke"), .var ⟨"passphrase", .fresh⟩]]]]⟩,
     ⟨⟨"PrePQAttack", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"LongTerm_Source_Key", true, 3⟩, [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "fetch"), .var ⟨"passphrase", .fresh⟩]], .app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "pke"), .var ⟨"passphrase", .fresh⟩]], .app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "apke"), .var ⟨"passphrase", .fresh⟩]]]⟩,
     ⟨⟨"Passphrase", true, 2⟩, [.app ⟨"pk", 1⟩ [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "apke"), .var ⟨"passphrase", .fresh⟩]]], .var ⟨"passphrase", .fresh⟩]⟩,
     ⟨⟨"NonPQSecKey", true, 1⟩, [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "fetch"), .var ⟨"passphrase", .fresh⟩]]]⟩,
     ⟨⟨"NonPQSecKey", true, 1⟩, [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "pke"), .var ⟨"passphrase", .fresh⟩]]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "fetch"), .var ⟨"passphrase", .fresh⟩]]], .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "pke"), .var ⟨"passphrase", .fresh⟩]]], .app ⟨"pk", 1⟩ [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "apke"), .var ⟨"passphrase", .fresh⟩]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_Source_Passphrase[color=#ff6961]:
    let s_fetching_sk = kdf(<'fetch', ~passphrase>)
      s_fetching_pk = 'g'^s_fetching_sk
      s_apke_sk = kdf(<'apke', ~passphrase>)
      s_apke_pk = pk(s_apke_sk)
    in
    [ !Passphrase(s_apke_pk, ~passphrase) ]
    --[ Reveal_Source_Fetching(s_fetching_pk)
      , Reveal_Source_APKE(s_apke_pk)
      , AdversaryActivity() ]->
    [ Out(~passphrase) ]
-/

def rule_Reveal_Source_Passphrase : Rule where
  name := "Reveal_Source_Passphrase"
  prems := ([⟨⟨"Passphrase", true, 2⟩, [.app ⟨"pk", 1⟩ [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "apke"), .var ⟨"passphrase", .fresh⟩]]], .var ⟨"passphrase", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Reveal_Source_Fetching", false, 1⟩, [.app ⟨"exp", 2⟩ [.const (.pub "g"), .app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "fetch"), .var ⟨"passphrase", .fresh⟩]]]]⟩,
     ⟨⟨"Reveal_Source_APKE", false, 1⟩, [.app ⟨"pk", 1⟩ [.app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "apke"), .var ⟨"passphrase", .fresh⟩]]]]⟩,
     ⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"passphrase", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_Source_Fetching[color=#ff6961]:
    [ !LongTerm_Source_Key(s_fetching_sk, s_pke_sk, s_apke_sk) ]
    --[ Reveal_Source_Fetching('g'^s_fetching_sk)
      , AdversaryActivity() ]->
    [ Out(s_fetching_sk) ]
-/

def rule_Reveal_Source_Fetching : Rule where
  name := "Reveal_Source_Fetching"
  prems := ([⟨⟨"LongTerm_Source_Key", true, 3⟩, [.var ⟨"s_fetching_sk", .msg⟩, .var ⟨"s_pke_sk", .msg⟩, .var ⟨"s_apke_sk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Reveal_Source_Fetching", false, 1⟩, [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"s_fetching_sk", .msg⟩]]⟩,
     ⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"s_fetching_sk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_Source_PKE[color=#ff6961]:
    [ !LongTerm_Source_Key(s_fetching_sk, s_pke_sk, s_apke_sk) ]
    --[ AdversaryActivity() ]->
    [ Out(s_pke_sk) ]
-/

def rule_Reveal_Source_PKE : Rule where
  name := "Reveal_Source_PKE"
  prems := ([⟨⟨"LongTerm_Source_Key", true, 3⟩, [.var ⟨"s_fetching_sk", .msg⟩, .var ⟨"s_pke_sk", .msg⟩, .var ⟨"s_apke_sk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"s_pke_sk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_Source_APKE[color=#ff6961]:
    let s_apke_pk = pk(s_apke_sk)
    in
    [ !LongTerm_Source_Key(s_fetching_sk, s_pke_sk, s_apke_sk) ]
    --[ Reveal_Source_APKE(s_apke_pk)
      , AdversaryActivity() ]->
    [ Out(s_apke_sk) ]
-/

def rule_Reveal_Source_APKE : Rule where
  name := "Reveal_Source_APKE"
  prems := ([⟨⟨"LongTerm_Source_Key", true, 3⟩, [.var ⟨"s_fetching_sk", .msg⟩, .var ⟨"s_pke_sk", .msg⟩, .var ⟨"s_apke_sk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Reveal_Source_APKE", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"s_apke_sk", .msg⟩]]⟩,
     ⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"s_apke_sk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Journalist_Enrollment[color=#ffee00]:
    let j_sig_pk = pk(~j_sig_sk)
        j_fetching_pk = 'g'^~j_fetching_sk
        j_apke_pk = pk(~j_apke_sk)
        sig_j_sig_pk = sign(<'nr-sig', j_sig_pk>, ~nr_sk)
        sig_j_ltk = sign(<'j-sig-ltk', j_fetching_pk, j_apke_pk>, ~j_sig_sk)
    in
    [ !LongTerm_Newsroom_Key($NR, ~nr_sk)
    , Fr(~j_sig_sk)
    , Fr(~j_fetching_sk)
    , Fr(~j_apke_sk) ]
    --[ Honest(j_fetching_pk)
      , Honest(j_sig_pk)
      , Honest(j_apke_pk)
      , OnlyOnce($J)
      , PrePQAttack() ]->
    [ Out(<j_sig_pk, j_fetching_pk, j_apke_pk, sig_j_sig_pk, sig_j_ltk>)
    , !Journalist_Enrolled($NR, $J)
    , !LongTerm_Journalist_SIG_Key($NR, $J, ~j_sig_sk)
    , !LongTerm_Journalist_FETCHING_Key($J, ~j_fetching_sk)
    , !LongTerm_Journalist_APKE_Key($J, ~j_apke_sk)
    , !NonPQSecKey(~j_sig_sk)
    , !NonPQSecKey(~j_fetching_sk) ]
-/

def rule_Journalist_Enrollment : Rule where
  name := "Journalist_Enrollment"
  prems := ([⟨⟨"LongTerm_Newsroom_Key", true, 2⟩, [.var ⟨"NR", .pub⟩, .var ⟨"nr_sk", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"j_sig_sk", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"j_fetching_sk", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"j_apke_sk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Honest", false, 1⟩, [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"j_fetching_sk", .fresh⟩]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"j_sig_sk", .fresh⟩]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"j_apke_sk", .fresh⟩]]⟩,
     ⟨⟨"OnlyOnce", false, 1⟩, [.var ⟨"J", .pub⟩]⟩,
     ⟨⟨"PrePQAttack", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"j_sig_sk", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"j_fetching_sk", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"j_apke_sk", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "nr-sig"), .app ⟨"pk", 1⟩ [.var ⟨"j_sig_sk", .fresh⟩]], .var ⟨"nr_sk", .fresh⟩], .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "j-sig-ltk"), .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"j_fetching_sk", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"j_apke_sk", .fresh⟩]]], .var ⟨"j_sig_sk", .fresh⟩]]]]]]⟩,
     ⟨⟨"Journalist_Enrolled", true, 2⟩, [.var ⟨"NR", .pub⟩, .var ⟨"J", .pub⟩]⟩,
     ⟨⟨"LongTerm_Journalist_SIG_Key", true, 3⟩, [.var ⟨"NR", .pub⟩, .var ⟨"J", .pub⟩, .var ⟨"j_sig_sk", .fresh⟩]⟩,
     ⟨⟨"LongTerm_Journalist_FETCHING_Key", true, 2⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_fetching_sk", .fresh⟩]⟩,
     ⟨⟨"LongTerm_Journalist_APKE_Key", true, 2⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_apke_sk", .fresh⟩]⟩,
     ⟨⟨"NonPQSecKey", true, 1⟩, [.var ⟨"j_sig_sk", .fresh⟩]⟩,
     ⟨⟨"NonPQSecKey", true, 1⟩, [.var ⟨"j_fetching_sk", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_Journalist_SIG_Key[color=#ff6961]:
    let j_sig_pk = pk(~j_sig_sk)
    in
    [ !LongTerm_Journalist_SIG_Key($NR, $A, ~j_sig_sk) ]
    --[ Reveal_Journalist_SIG_Key($NR, j_sig_pk)
      , AdversaryActivity() ]->
    [ Out(~j_sig_sk) ]
-/

def rule_Reveal_Journalist_SIG_Key : Rule where
  name := "Reveal_Journalist_SIG_Key"
  prems := ([⟨⟨"LongTerm_Journalist_SIG_Key", true, 3⟩, [.var ⟨"NR", .pub⟩, .var ⟨"A", .pub⟩, .var ⟨"j_sig_sk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Reveal_Journalist_SIG_Key", false, 2⟩, [.var ⟨"NR", .pub⟩, .app ⟨"pk", 1⟩ [.var ⟨"j_sig_sk", .fresh⟩]]⟩,
     ⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"j_sig_sk", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_Journalist_Fetching[color=#ff6961]:
    [ !LongTerm_Journalist_FETCHING_Key($A, ~j_fetching_sk) ]
    --[ Reveal_Journalist_Fetching('g'^~j_fetching_sk)
      , AdversaryActivity() ]->
    [ Out(~j_fetching_sk) ]
-/

def rule_Reveal_Journalist_Fetching : Rule where
  name := "Reveal_Journalist_Fetching"
  prems := ([⟨⟨"LongTerm_Journalist_FETCHING_Key", true, 2⟩, [.var ⟨"A", .pub⟩, .var ⟨"j_fetching_sk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Reveal_Journalist_Fetching", false, 1⟩, [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"j_fetching_sk", .fresh⟩]]⟩,
     ⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"j_fetching_sk", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_Journalist_APKE[color=#ff6961]:
    let j_apke_pk = pk(~j_apke_sk)
    in
    [ !LongTerm_Journalist_APKE_Key($A, ~j_apke_sk) ]
    --[ Reveal_Journalist_APKE(j_apke_pk)
      , AdversaryActivity() ]->
    [ Out(~j_apke_sk) ]
-/

def rule_Reveal_Journalist_APKE : Rule where
  name := "Reveal_Journalist_APKE"
  prems := ([⟨⟨"LongTerm_Journalist_APKE_Key", true, 2⟩, [.var ⟨"A", .pub⟩, .var ⟨"j_apke_sk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Reveal_Journalist_APKE", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"j_apke_sk", .fresh⟩]]⟩,
     ⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"j_apke_sk", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Journalist_Register_Ephemeral_Key[color=#ffee00]:
    let j_epke_pk = pk(~j_epke_sk)
        j_eapke_pk = pk(~j_eapke_sk)
        sig_j_eph = sign(<'j-sig-eph', j_epke_pk, j_eapke_pk>, ~j_sig_sk)
    in
    [ !LongTerm_Journalist_SIG_Key($NR, $J, ~j_sig_sk)
    , Fr(~j_epke_sk)
    , Fr(~j_eapke_sk) ]
    --[ Honest(j_epke_pk)
      , Honest(j_eapke_pk)
      , PrePQAttack() ]->
    [ Out(<j_epke_pk, j_eapke_pk, sig_j_eph>)
    , Journalist_Ephemeral_Key($J, ~j_epke_sk, ~j_eapke_sk)
    , !Journalist_Ephemeral_Key_Reveal($J, ~j_epke_sk, ~j_eapke_sk)
    , !NonPQSecKey(~j_epke_sk) ]
-/

def rule_Journalist_Register_Ephemeral_Key : Rule where
  name := "Journalist_Register_Ephemeral_Key"
  prems := ([⟨⟨"LongTerm_Journalist_SIG_Key", true, 3⟩, [.var ⟨"NR", .pub⟩, .var ⟨"J", .pub⟩, .var ⟨"j_sig_sk", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"j_epke_sk", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"j_eapke_sk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"j_epke_sk", .fresh⟩]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"j_eapke_sk", .fresh⟩]]⟩,
     ⟨⟨"PrePQAttack", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"j_epke_sk", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"j_eapke_sk", .fresh⟩], .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "j-sig-eph"), .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"j_epke_sk", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"j_eapke_sk", .fresh⟩]]], .var ⟨"j_sig_sk", .fresh⟩]]]]⟩,
     ⟨⟨"Journalist_Ephemeral_Key", false, 3⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_epke_sk", .fresh⟩, .var ⟨"j_eapke_sk", .fresh⟩]⟩,
     ⟨⟨"Journalist_Ephemeral_Key_Reveal", true, 3⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_epke_sk", .fresh⟩, .var ⟨"j_eapke_sk", .fresh⟩]⟩,
     ⟨⟨"NonPQSecKey", true, 1⟩, [.var ⟨"j_epke_sk", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_Journalist_EPKE[color=#ff6961]:
    [ !Journalist_Ephemeral_Key_Reveal($J, ~j_epke_sk, ~j_eapke_sk) ]
    --[ AdversaryActivity() ]->
    [ Out(~j_epke_sk) ]
-/

def rule_Reveal_Journalist_EPKE : Rule where
  name := "Reveal_Journalist_EPKE"
  prems := ([⟨⟨"Journalist_Ephemeral_Key_Reveal", true, 3⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_epke_sk", .fresh⟩, .var ⟨"j_eapke_sk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"j_epke_sk", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_Journalist_EAPKE[color=#ff6961]:
    let j_apke_pk = pk(~j_eapke_sk)
    in
    [ !Journalist_Ephemeral_Key_Reveal($J, ~j_epke_sk, ~j_eapke_sk) ]
    --[ Reveal_Journalist_EAPKE(j_apke_pk)
      , AdversaryActivity() ]->
    [ Out(~j_eapke_sk) ]
-/

def rule_Reveal_Journalist_EAPKE : Rule where
  name := "Reveal_Journalist_EAPKE"
  prems := ([⟨⟨"Journalist_Ephemeral_Key_Reveal", true, 3⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_epke_sk", .fresh⟩, .var ⟨"j_eapke_sk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Reveal_Journalist_EAPKE", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"j_eapke_sk", .fresh⟩]]⟩,
     ⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"j_eapke_sk", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Source_Send[color=#58a820,no_derivcheck]:
    let s_fetching_pk = 'g'^s_fetching_sk
        s_apke_pk = pk(s_apke_sk)
        pt1 = <'submission', s_fetching_pk, pk(s_pke_sk), ~msg>
        j_fetching_pk = 'g'^k
        ct1 = APKE_Enc(s_apke_sk, j_eapke_pk, pt1, $NR, j_fetching_pk)
        pt2 = <'pk', s_apke_pk>
        ct2 = PKE_Enc(j_epke_pk, pt2)
        ct3 = j_fetching_pk^~x
        ct4 = 'g'^~x
        cts = <ct1, ct2, ct3, ct4>
    in
    [ !LongTerm_Source_Key(s_fetching_sk, s_pke_sk, s_apke_sk)
    , !Public_Newsroom_Key($NR, nr_pk)
    , In(<j_sig_pk, j_fetching_pk, j_apke_pk, j_epke_pk, j_eapke_pk, sig_j_sig_pk, sig_j_ltk, sig_j_eph>)
    , Fr(~sess), Fr(~x), Fr(~msg), Fr(~id) ]
    --[
        Eq(verify(sig_j_sig_pk, <'nr-sig', j_sig_pk>, nr_pk), true)
      , Eq(verify(sig_j_ltk, <'j-sig-ltk', j_fetching_pk, j_apke_pk>, j_sig_pk), true)
      , Eq(verify(sig_j_eph, <'j-sig-eph', j_epke_pk, j_eapke_pk>, j_sig_pk), true)
      , SourceSubmission(~id, s_fetching_pk, s_apke_pk, j_eapke_pk, j_fetching_pk, $NR, ~msg)
      , SourceSession(~sess)
      , PrePQAttack()
      ]->
    [ !Submission($NR, ~id, cts)
    , FetchToken(~id)
    , !APKE_MessageSpace(pt1)
    , !PKE_MessageSpace(pt2)
    , !NonPQSecKey(~x) ]
-/

def rule_Source_Send : Rule where
  name := "Source_Send"
  prems := ([⟨⟨"LongTerm_Source_Key", true, 3⟩, [.var ⟨"s_fetching_sk", .msg⟩, .var ⟨"s_pke_sk", .msg⟩, .var ⟨"s_apke_sk", .msg⟩]⟩,
     ⟨⟨"Public_Newsroom_Key", true, 2⟩, [.var ⟨"NR", .pub⟩, .var ⟨"nr_pk", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"j_sig_pk", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"j_apke_pk", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"j_epke_pk", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"j_eapke_pk", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"sig_j_sig_pk", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"sig_j_ltk", .msg⟩, .var ⟨"sig_j_eph", .msg⟩]]]]]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"x", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"msg", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"id", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.var ⟨"sig_j_sig_pk", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "nr-sig"), .var ⟨"j_sig_pk", .msg⟩], .var ⟨"nr_pk", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.var ⟨"sig_j_ltk", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "j-sig-ltk"), .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .var ⟨"j_apke_pk", .msg⟩]], .var ⟨"j_sig_pk", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.var ⟨"sig_j_eph", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "j-sig-eph"), .app ⟨"pair", 2⟩ [.var ⟨"j_epke_pk", .msg⟩, .var ⟨"j_eapke_pk", .msg⟩]], .var ⟨"j_sig_pk", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"SourceSubmission", false, 7⟩, [.var ⟨"id", .fresh⟩, .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"s_fetching_sk", .msg⟩], .app ⟨"pk", 1⟩ [.var ⟨"s_apke_sk", .msg⟩], .var ⟨"j_eapke_pk", .msg⟩, .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .var ⟨"NR", .pub⟩, .var ⟨"msg", .fresh⟩]⟩,
     ⟨⟨"SourceSession", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"PrePQAttack", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Submission", true, 3⟩, [.var ⟨"NR", .pub⟩, .var ⟨"id", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"APKE_Enc", 5⟩ [.var ⟨"s_apke_sk", .msg⟩, .var ⟨"j_eapke_pk", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "submission"), .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"s_fetching_sk", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"s_pke_sk", .msg⟩], .var ⟨"msg", .fresh⟩]]], .var ⟨"NR", .pub⟩, .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩]], .app ⟨"pair", 2⟩ [.app ⟨"PKE_Enc", 2⟩ [.var ⟨"j_epke_pk", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "pk"), .app ⟨"pk", 1⟩ [.var ⟨"s_apke_sk", .msg⟩]]], .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .var ⟨"x", .fresh⟩], .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"x", .fresh⟩]]]]]⟩,
     ⟨⟨"FetchToken", false, 1⟩, [.var ⟨"id", .fresh⟩]⟩,
     ⟨⟨"APKE_MessageSpace", true, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "submission"), .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"s_fetching_sk", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"s_pke_sk", .msg⟩], .var ⟨"msg", .fresh⟩]]]]⟩,
     ⟨⟨"PKE_MessageSpace", true, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "pk"), .app ⟨"pk", 1⟩ [.var ⟨"s_apke_sk", .msg⟩]]]⟩,
     ⟨⟨"NonPQSecKey", true, 1⟩, [.var ⟨"x", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Source_Query[color=#58a820]:
    [ !LongTerm_Source_Key(s_fetching_sk, s_pke_sk, s_apke_sk)
    , !Public_Newsroom_Key($NR, nr_pk)
    , Fr(~sess) ]
    --[ PrePQAttack()
      , SourceSession(~sess) ]->
    [ Client_Out(~sess, $NR, 'request')
    , SourceQueried($S, $NR, ~sess, s_fetching_sk) ]
-/

def rule_Source_Query : Rule where
  name := "Source_Query"
  prems := ([⟨⟨"LongTerm_Source_Key", true, 3⟩, [.var ⟨"s_fetching_sk", .msg⟩, .var ⟨"s_pke_sk", .msg⟩, .var ⟨"s_apke_sk", .msg⟩]⟩,
     ⟨⟨"Public_Newsroom_Key", true, 2⟩, [.var ⟨"NR", .pub⟩, .var ⟨"nr_pk", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"PrePQAttack", false, 0⟩, []⟩,
     ⟨⟨"SourceSession", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Client_Out", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .const (.pub "request")]⟩,
     ⟨⟨"SourceQueried", false, 4⟩, [.var ⟨"S", .pub⟩, .var ⟨"NR", .pub⟩, .var ⟨"sess", .fresh⟩, .var ⟨"s_fetching_sk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Source_ChallengeResponse[color=#58a820,no_derivcheck]:
    let challenge_pc = 'g'^k
        challenge_key = kdf(<$NR, challenge_pc^s_fetching_sk>)
    in
    [ SourceQueried($S, $NR, ~sess, s_fetching_sk)
    , Client_In(~sess, $NR, <challenge_pc, senc(id, challenge_key)>) ]
    --[ PrePQAttack()
      , SourceSession(~sess) ]->
    [ Client_Out(~sess, $NR, id)
    , SourceResponded($S, $NR, ~sess) ]
-/

def rule_Source_ChallengeResponse : Rule where
  name := "Source_ChallengeResponse"
  prems := ([⟨⟨"SourceQueried", false, 4⟩, [.var ⟨"S", .pub⟩, .var ⟨"NR", .pub⟩, .var ⟨"sess", .fresh⟩, .var ⟨"s_fetching_sk", .msg⟩]⟩,
     ⟨⟨"Client_In", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .app ⟨"senc", 2⟩ [.var ⟨"id", .msg⟩, .app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"NR", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .var ⟨"s_fetching_sk", .msg⟩]]]]]]⟩] : List Fact)
  acts := ([⟨⟨"PrePQAttack", false, 0⟩, []⟩,
     ⟨⟨"SourceSession", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Client_Out", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .var ⟨"id", .msg⟩]⟩,
     ⟨⟨"SourceResponded", false, 3⟩, [.var ⟨"S", .pub⟩, .var ⟨"NR", .pub⟩, .var ⟨"sess", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Source_Recv[color=#58a820]:
    let pt1 = <'submission', m>
        pt2 = <'pk', j_apke_pk>
    in
    [ SourceResponded($S, $NR, ~sess)
    , Client_In(~sess, $NR, <ct1, ct2>)
    , In(<j_sig_pk, j_fetching_pk, j_apke_pk, sig_j_sig_pk, sig_j_ltk>)
    , !APKE_MessageSpace(pt1), !PKE_MessageSpace(pt2)
    , !LongTerm_Source_Key(s_fetching_sk, s_pke_sk, s_apke_sk)
    , !Public_Newsroom_Key($NR, nr_pk) ]
    --[ APKE_Dec(ct1, j_apke_pk, s_apke_sk, $NR, 'g'^s_fetching_sk, pt1)
      , PKE_Dec(ct2, s_pke_sk, pt2)
      , Eq(verify(sig_j_sig_pk, <'nr-sig', j_sig_pk>, nr_pk), true)
      , Eq(verify(sig_j_ltk, <'j-sig-ltk', j_fetching_pk, j_apke_pk>, j_sig_pk), true)
      , Source_Received(pk(s_apke_sk), 'g'^s_fetching_sk, j_apke_pk, $NR, m)
      , PrePQAttack()
      , SourceSession(~sess)
      ]->
    []
-/

def rule_Source_Recv : Rule where
  name := "Source_Recv"
  prems := ([⟨⟨"SourceResponded", false, 3⟩, [.var ⟨"S", .pub⟩, .var ⟨"NR", .pub⟩, .var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"Client_In", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"ct1", .msg⟩, .var ⟨"ct2", .msg⟩]]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"j_sig_pk", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"j_fetching_pk", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"j_apke_pk", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"sig_j_sig_pk", .msg⟩, .var ⟨"sig_j_ltk", .msg⟩]]]]]⟩,
     ⟨⟨"APKE_MessageSpace", true, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "submission"), .var ⟨"m", .msg⟩]]⟩,
     ⟨⟨"PKE_MessageSpace", true, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "pk"), .var ⟨"j_apke_pk", .msg⟩]]⟩,
     ⟨⟨"LongTerm_Source_Key", true, 3⟩, [.var ⟨"s_fetching_sk", .msg⟩, .var ⟨"s_pke_sk", .msg⟩, .var ⟨"s_apke_sk", .msg⟩]⟩,
     ⟨⟨"Public_Newsroom_Key", true, 2⟩, [.var ⟨"NR", .pub⟩, .var ⟨"nr_pk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"APKE_Dec", false, 6⟩, [.var ⟨"ct1", .msg⟩, .var ⟨"j_apke_pk", .msg⟩, .var ⟨"s_apke_sk", .msg⟩, .var ⟨"NR", .pub⟩, .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"s_fetching_sk", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "submission"), .var ⟨"m", .msg⟩]]⟩,
     ⟨⟨"PKE_Dec", false, 3⟩, [.var ⟨"ct2", .msg⟩, .var ⟨"s_pke_sk", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "pk"), .var ⟨"j_apke_pk", .msg⟩]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.var ⟨"sig_j_sig_pk", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "nr-sig"), .var ⟨"j_sig_pk", .msg⟩], .var ⟨"nr_pk", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.var ⟨"sig_j_ltk", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "j-sig-ltk"), .app ⟨"pair", 2⟩ [.var ⟨"j_fetching_pk", .msg⟩, .var ⟨"j_apke_pk", .msg⟩]], .var ⟨"j_sig_pk", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Source_Received", false, 5⟩, [.app ⟨"pk", 1⟩ [.var ⟨"s_apke_sk", .msg⟩], .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"s_fetching_sk", .msg⟩], .var ⟨"j_apke_pk", .msg⟩, .var ⟨"NR", .pub⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"PrePQAttack", false, 0⟩, []⟩,
     ⟨⟨"SourceSession", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule Journalist_Query[color=#0a0aff]:
    [ !Journalist_Enrolled($NR, $J)
    , Fr(~sess) ]
    --[ JournalistQuery(~sess)
      , JournalistSession(~sess)
      , PrePQAttack() ]->
    [ Client_Out(~sess, $NR, 'request')
    , JournalistQueried($J, $NR, ~sess) ]
-/

def rule_Journalist_Query : Rule where
  name := "Journalist_Query"
  prems := ([⟨⟨"Journalist_Enrolled", true, 2⟩, [.var ⟨"NR", .pub⟩, .var ⟨"J", .pub⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"JournalistQuery", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"JournalistSession", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"PrePQAttack", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Client_Out", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .const (.pub "request")]⟩,
     ⟨⟨"JournalistQueried", false, 3⟩, [.var ⟨"J", .pub⟩, .var ⟨"NR", .pub⟩, .var ⟨"sess", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Journalist_ChallengeResponse[color=#0a0aff,no_derivcheck]:
    let challenge_pc = 'g'^k
        challenge_key = kdf(<$NR, challenge_pc^~j_fetching_sk>)
    in
    [ JournalistQueried($J, $NR, ~sess)
    , !LongTerm_Journalist_FETCHING_Key($J, ~j_fetching_sk)
    , Client_In(~sess, $NR, <challenge_pc, senc(id, challenge_key)>) ]
    --[ PrePQAttack()
      , JournalistSession(~sess) ]->
    [ Client_Out(~sess, $NR, id)
    , JournalistResponded($J, $NR, ~sess) ]
-/

def rule_Journalist_ChallengeResponse : Rule where
  name := "Journalist_ChallengeResponse"
  prems := ([⟨⟨"JournalistQueried", false, 3⟩, [.var ⟨"J", .pub⟩, .var ⟨"NR", .pub⟩, .var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"LongTerm_Journalist_FETCHING_Key", true, 2⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_fetching_sk", .fresh⟩]⟩,
     ⟨⟨"Client_In", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .app ⟨"senc", 2⟩ [.var ⟨"id", .msg⟩, .app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"NR", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .var ⟨"j_fetching_sk", .fresh⟩]]]]]]⟩] : List Fact)
  acts := ([⟨⟨"PrePQAttack", false, 0⟩, []⟩,
     ⟨⟨"JournalistSession", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Client_Out", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .var ⟨"id", .msg⟩]⟩,
     ⟨⟨"JournalistResponded", false, 3⟩, [.var ⟨"J", .pub⟩, .var ⟨"NR", .pub⟩, .var ⟨"sess", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Journalist_Recv[color=#0a0aff,no_derivcheck]:
    let s_fetching_pk = 'g'^k
        j_eapke_pk = pk(~j_eapke_sk)
        pt1 = <'submission', s_fetching_pk, s_pke_pk, m>
        pt2 = <'pk', s_apke_pk>
    in
    [ JournalistResponded($J, $NR, ~sess)
    , !LongTerm_Journalist_SIG_Key($NR, $J, ~j_sig_sk)
    , !LongTerm_Journalist_FETCHING_Key($J, ~j_fetching_sk)
    , Journalist_Ephemeral_Key($J, ~j_epke_sk, ~j_eapke_sk)
    , Client_In(~sess, $NR, <ct1, ct2>)
    , !APKE_MessageSpace(pt1), !PKE_MessageSpace(pt2) ]
    --[ APKE_Dec(ct1, s_apke_pk, ~j_eapke_sk, $NR, 'g'^~j_fetching_sk, pt1)
      , PKE_Dec(ct2, ~j_epke_sk, pt2)
      , Journalist_Received(j_eapke_pk, 'g'^~j_fetching_sk, $NR, s_fetching_pk, s_apke_pk, m)
      , JournalistSession(~sess)
      , PrePQAttack()
      ]->
    [ Journalist_Recv($J, j_eapke_pk, s_fetching_pk, s_pke_pk, s_apke_pk) ]
-/

def rule_Journalist_Recv : Rule where
  name := "Journalist_Recv"
  prems := ([⟨⟨"JournalistResponded", false, 3⟩, [.var ⟨"J", .pub⟩, .var ⟨"NR", .pub⟩, .var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"LongTerm_Journalist_SIG_Key", true, 3⟩, [.var ⟨"NR", .pub⟩, .var ⟨"J", .pub⟩, .var ⟨"j_sig_sk", .fresh⟩]⟩,
     ⟨⟨"LongTerm_Journalist_FETCHING_Key", true, 2⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_fetching_sk", .fresh⟩]⟩,
     ⟨⟨"Journalist_Ephemeral_Key", false, 3⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_epke_sk", .fresh⟩, .var ⟨"j_eapke_sk", .fresh⟩]⟩,
     ⟨⟨"Client_In", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"ct1", .msg⟩, .var ⟨"ct2", .msg⟩]]⟩,
     ⟨⟨"APKE_MessageSpace", true, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "submission"), .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"s_pke_pk", .msg⟩, .var ⟨"m", .msg⟩]]]]⟩,
     ⟨⟨"PKE_MessageSpace", true, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "pk"), .var ⟨"s_apke_pk", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"APKE_Dec", false, 6⟩, [.var ⟨"ct1", .msg⟩, .var ⟨"s_apke_pk", .msg⟩, .var ⟨"j_eapke_sk", .fresh⟩, .var ⟨"NR", .pub⟩, .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"j_fetching_sk", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "submission"), .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"s_pke_pk", .msg⟩, .var ⟨"m", .msg⟩]]]]⟩,
     ⟨⟨"PKE_Dec", false, 3⟩, [.var ⟨"ct2", .msg⟩, .var ⟨"j_epke_sk", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "pk"), .var ⟨"s_apke_pk", .msg⟩]]⟩,
     ⟨⟨"Journalist_Received", false, 6⟩, [.app ⟨"pk", 1⟩ [.var ⟨"j_eapke_sk", .fresh⟩], .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"j_fetching_sk", .fresh⟩], .var ⟨"NR", .pub⟩, .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .var ⟨"s_apke_pk", .msg⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"JournalistSession", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"PrePQAttack", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Journalist_Recv", false, 5⟩, [.var ⟨"J", .pub⟩, .app ⟨"pk", 1⟩ [.var ⟨"j_eapke_sk", .fresh⟩], .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k", .msg⟩], .var ⟨"s_pke_pk", .msg⟩, .var ⟨"s_apke_pk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Journalist_Send[color=#0a0aff]:
    let j_apke_pk = pk(~j_apke_sk)
        j_sig_pk = pk(~j_sig_sk)
        pt1 = <'submission', ~msg>
        ct1 = APKE_Enc(~j_apke_sk, s_apke_pk, pt1, $NR, s_fetching_pk)
        pt2 = <'pk', j_apke_pk>
        ct2 = PKE_Enc(s_pke_pk, pt2)
        ct3 = s_fetching_pk^~x
        ct4 = 'g'^~x
        cts = <ct1, ct2, ct3, ct4>
    in
    [ Journalist_Recv($J, j_eapke_pk, s_fetching_pk, s_pke_pk, s_apke_pk)
    , !Journalist_Enrolled($NR, $J)
    , !LongTerm_Journalist_APKE_Key($J, ~j_apke_sk)
    , !LongTerm_Journalist_SIG_Key($NR, $J, ~j_sig_sk)
    , !LongTerm_Journalist_FETCHING_Key($J, ~j_fetching_sk)
    , Fr(~sess), Fr(~msg), Fr(~x), Fr(~id) ]
    --[
        JournalistSubmission(~id, j_apke_pk, j_eapke_pk, $NR, s_apke_pk, s_fetching_pk, ~msg)
      , JournalistSession(~sess)
      , PrePQAttack()
      ]->
    [ !Submission($NR, ~id, cts)
    , FetchToken(~id)
    , !APKE_MessageSpace(pt1)
    , !PKE_MessageSpace(pt2)
    , !NonPQSecKey(~x) ]
-/

def rule_Journalist_Send : Rule where
  name := "Journalist_Send"
  prems := ([⟨⟨"Journalist_Recv", false, 5⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_eapke_pk", .msg⟩, .var ⟨"s_fetching_pk", .msg⟩, .var ⟨"s_pke_pk", .msg⟩, .var ⟨"s_apke_pk", .msg⟩]⟩,
     ⟨⟨"Journalist_Enrolled", true, 2⟩, [.var ⟨"NR", .pub⟩, .var ⟨"J", .pub⟩]⟩,
     ⟨⟨"LongTerm_Journalist_APKE_Key", true, 2⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_apke_sk", .fresh⟩]⟩,
     ⟨⟨"LongTerm_Journalist_SIG_Key", true, 3⟩, [.var ⟨"NR", .pub⟩, .var ⟨"J", .pub⟩, .var ⟨"j_sig_sk", .fresh⟩]⟩,
     ⟨⟨"LongTerm_Journalist_FETCHING_Key", true, 2⟩, [.var ⟨"J", .pub⟩, .var ⟨"j_fetching_sk", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"msg", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"x", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"id", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"JournalistSubmission", false, 7⟩, [.var ⟨"id", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"j_apke_sk", .fresh⟩], .var ⟨"j_eapke_pk", .msg⟩, .var ⟨"NR", .pub⟩, .var ⟨"s_apke_pk", .msg⟩, .var ⟨"s_fetching_pk", .msg⟩, .var ⟨"msg", .fresh⟩]⟩,
     ⟨⟨"JournalistSession", false, 1⟩, [.var ⟨"sess", .fresh⟩]⟩,
     ⟨⟨"PrePQAttack", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Submission", true, 3⟩, [.var ⟨"NR", .pub⟩, .var ⟨"id", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"APKE_Enc", 5⟩ [.var ⟨"j_apke_sk", .fresh⟩, .var ⟨"s_apke_pk", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "submission"), .var ⟨"msg", .fresh⟩], .var ⟨"NR", .pub⟩, .var ⟨"s_fetching_pk", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"PKE_Enc", 2⟩ [.var ⟨"s_pke_pk", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "pk"), .app ⟨"pk", 1⟩ [.var ⟨"j_apke_sk", .fresh⟩]]], .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"s_fetching_pk", .msg⟩, .var ⟨"x", .fresh⟩], .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"x", .fresh⟩]]]]]⟩,
     ⟨⟨"FetchToken", false, 1⟩, [.var ⟨"id", .fresh⟩]⟩,
     ⟨⟨"APKE_MessageSpace", true, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "submission"), .var ⟨"msg", .fresh⟩]]⟩,
     ⟨⟨"PKE_MessageSpace", true, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "pk"), .app ⟨"pk", 1⟩ [.var ⟨"j_apke_sk", .fresh⟩]]]⟩,
     ⟨⟨"NonPQSecKey", true, 1⟩, [.var ⟨"x", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ServerChallenge[color=#c24bb8,no_derivcheck]:
    let pk = 'g'^k1
        ss = 'g'^k2
        cts = <ct1, ct2, ss, pk>
        challenge = senc(~chall, kdf(<$NR, ss^~r>))
    in
    [ Server_In(~sess, $NR, 'request')
    , !Submission($NR, ~id, cts)
    , Fr(~r), Fr(~chall) ]
    --[ PrePQAttack() ]->
    [ Server_Out(~sess, $NR, <pk^~r, challenge>)
    , Challenged($NR, ~sess, ~id, ~chall, ct1, ct2) ]
-/

def rule_ServerChallenge : Rule where
  name := "ServerChallenge"
  prems := ([⟨⟨"Server_In", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .const (.pub "request")]⟩,
     ⟨⟨"Submission", true, 3⟩, [.var ⟨"NR", .pub⟩, .var ⟨"id", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"ct1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ct2", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k2", .msg⟩], .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k1", .msg⟩]]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"r", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"chall", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"PrePQAttack", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Server_Out", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k1", .msg⟩], .var ⟨"r", .fresh⟩], .app ⟨"senc", 2⟩ [.var ⟨"chall", .fresh⟩, .app ⟨"kdf", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"NR", .pub⟩, .app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"k2", .msg⟩], .var ⟨"r", .fresh⟩]]]]]]⟩,
     ⟨⟨"Challenged", false, 6⟩, [.var ⟨"NR", .pub⟩, .var ⟨"sess", .fresh⟩, .var ⟨"id", .fresh⟩, .var ⟨"chall", .fresh⟩, .var ⟨"ct1", .msg⟩, .var ⟨"ct2", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ServerChallengeSuccess[color=#c24bb8]:
    [ Challenged($NR, ~sess, ~id, ~chall, ct1, ct2)
    , FetchToken(~id)
    , Server_In(~sess, $NR, ~chall) ]
    --[ Fetched(~id)
      , PrePQAttack() ]->
    [ Server_Out(~sess, $NR, <ct1, ct2>) ]
-/

def rule_ServerChallengeSuccess : Rule where
  name := "ServerChallengeSuccess"
  prems := ([⟨⟨"Challenged", false, 6⟩, [.var ⟨"NR", .pub⟩, .var ⟨"sess", .fresh⟩, .var ⟨"id", .fresh⟩, .var ⟨"chall", .fresh⟩, .var ⟨"ct1", .msg⟩, .var ⟨"ct2", .msg⟩]⟩,
     ⟨⟨"FetchToken", false, 1⟩, [.var ⟨"id", .fresh⟩]⟩,
     ⟨⟨"Server_In", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .var ⟨"chall", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Fetched", false, 1⟩, [.var ⟨"id", .fresh⟩]⟩,
     ⟨⟨"PrePQAttack", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Server_Out", false, 3⟩, [.var ⟨"sess", .fresh⟩, .var ⟨"NR", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"ct1", .msg⟩, .var ⟨"ct2", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule AdversarySubmit[color=#ff6961]:
    [ In(cts), Fr(~id) ]
    --[ AdversaryActivity() ]->
    [ !Submission($NR, ~id, cts)
    , FetchToken(~id) ]
-/

def rule_AdversarySubmit : Rule where
  name := "AdversarySubmit"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"cts", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"id", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Submission", true, 3⟩, [.var ⟨"NR", .pub⟩, .var ⟨"id", .fresh⟩, .var ⟨"cts", .msg⟩]⟩,
     ⟨⟨"FetchToken", false, 1⟩, [.var ⟨"id", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule SubmissionAccess[color=#ff6961]:
    [ !PassiveCompromise($NR), !Submission($NR, ~id, cts) ]
    --[ DBRead(~id)
      , AdversaryActivity() ]->
    [ Out(cts) ]
-/

def rule_SubmissionAccess : Rule where
  name := "SubmissionAccess"
  prems := ([⟨⟨"PassiveCompromise", true, 1⟩, [.var ⟨"NR", .pub⟩]⟩,
     ⟨⟨"Submission", true, 3⟩, [.var ⟨"NR", .pub⟩, .var ⟨"id", .fresh⟩, .var ⟨"cts", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"DBRead", false, 1⟩, [.var ⟨"id", .fresh⟩]⟩,
     ⟨⟨"AdversaryActivity", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"cts", .msg⟩]⟩] : List Fact)

/-- restriction APKE_Consistency: "All ct pkS skR ad info pt1 pt2 #t1 #t2.
          APKE_Dec(ct, pkS, skR, ad, info, pt1) @ #t1
        & APKE_Dec(ct, pkS, skR, ad, info, pt2) @ #t2
    ==> pt1 = pt2" -/
def restriction_APKE_Consistency : Formula :=
  .all ⟨"ct", .msg⟩ (
    .all ⟨"pkS", .msg⟩ (
      .all ⟨"skR", .msg⟩ (
        .all ⟨"ad", .msg⟩ (
          .all ⟨"info", .msg⟩ (
            .all ⟨"pt1", .msg⟩ (
              .all ⟨"pt2", .msg⟩ (
                .all ⟨"t1", .temp⟩ (
                  .all ⟨"t2", .temp⟩ (
                    .imp
                      (.and
                        (.act ⟨⟨"APKE_Dec", false, 6⟩, [.var ⟨"ct", .msg⟩, .var ⟨"pkS", .msg⟩, .var ⟨"skR", .msg⟩, .var ⟨"ad", .msg⟩, .var ⟨"info", .msg⟩, .var ⟨"pt1", .msg⟩]⟩ "t1")
                        (.act ⟨⟨"APKE_Dec", false, 6⟩, [.var ⟨"ct", .msg⟩, .var ⟨"pkS", .msg⟩, .var ⟨"skR", .msg⟩, .var ⟨"ad", .msg⟩, .var ⟨"info", .msg⟩, .var ⟨"pt2", .msg⟩]⟩ "t2"))
                      (.eq (.var ⟨"pt1", .msg⟩) (.var ⟨"pt2", .msg⟩)))))))))))

/-- restriction APKE_Correctness: "All pt skAuth skDec ad info mDec #t1 #t2 #t3.
          APKE_Dec(APKE_Enc(skAuth, pk(skDec), pt, ad, info), pk(skAuth), skDec, ad, info, mDec) @ #t1
        & Honest(pk(skAuth)) @ #t2
        & Honest(pk(skDec)) @ #t3
    ==> mDec = pt" -/
def restriction_APKE_Correctness : Formula :=
  .all ⟨"pt", .msg⟩ (
    .all ⟨"skAuth", .msg⟩ (
      .all ⟨"skDec", .msg⟩ (
        .all ⟨"ad", .msg⟩ (
          .all ⟨"info", .msg⟩ (
            .all ⟨"mDec", .msg⟩ (
              .all ⟨"t1", .temp⟩ (
                .all ⟨"t2", .temp⟩ (
                  .all ⟨"t3", .temp⟩ (
                    .imp
                      (.and
                        (.and
                          (.act ⟨⟨"APKE_Dec", false, 6⟩, [.app ⟨"APKE_Enc", 5⟩ [.var ⟨"skAuth", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"skDec", .msg⟩], .var ⟨"pt", .msg⟩, .var ⟨"ad", .msg⟩, .var ⟨"info", .msg⟩], .app ⟨"pk", 1⟩ [.var ⟨"skAuth", .msg⟩], .var ⟨"skDec", .msg⟩, .var ⟨"ad", .msg⟩, .var ⟨"info", .msg⟩, .var ⟨"mDec", .msg⟩]⟩ "t1")
                          (.act ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"skAuth", .msg⟩]]⟩ "t2"))
                        (.act ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"skDec", .msg⟩]]⟩ "t3"))
                      (.eq (.var ⟨"mDec", .msg⟩) (.var ⟨"pt", .msg⟩)))))))))))

/-- restriction APKE_OutsiderAuth2: "All ct skAuth skDec ad info mDec #t1 #t2 #t3.
          APKE_Dec(ct, pk(skAuth), skDec, ad, info, mDec) @ #t1
        & Honest(pk(skAuth)) @ #t2
        & Honest(pk(skDec)) @ #t3
        & not (mDec = bot)
    ==> ct = APKE_Enc(skAuth, pk(skDec), mDec, ad, info)" -/
def restriction_APKE_OutsiderAuth2 : Formula :=
  .all ⟨"ct", .msg⟩ (
    .all ⟨"skAuth", .msg⟩ (
      .all ⟨"skDec", .msg⟩ (
        .all ⟨"ad", .msg⟩ (
          .all ⟨"info", .msg⟩ (
            .all ⟨"mDec", .msg⟩ (
              .all ⟨"t1", .temp⟩ (
                .all ⟨"t2", .temp⟩ (
                  .all ⟨"t3", .temp⟩ (
                    .imp
                      (.and
                        (.and
                          (.and
                            (.act ⟨⟨"APKE_Dec", false, 6⟩, [.var ⟨"ct", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"skAuth", .msg⟩], .var ⟨"skDec", .msg⟩, .var ⟨"ad", .msg⟩, .var ⟨"info", .msg⟩, .var ⟨"mDec", .msg⟩]⟩ "t1")
                            (.act ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"skAuth", .msg⟩]]⟩ "t2"))
                          (.act ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"skDec", .msg⟩]]⟩ "t3"))
                        (.not (.eq (.var ⟨"mDec", .msg⟩) (.app ⟨"bot", 0⟩ []))))
                      (.eq (.var ⟨"ct", .msg⟩) (.app ⟨"APKE_Enc", 5⟩ [.var ⟨"skAuth", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"skDec", .msg⟩], .var ⟨"mDec", .msg⟩, .var ⟨"ad", .msg⟩, .var ⟨"info", .msg⟩])))))))))))

/-- restriction PKE_Consistency: "All ct skR pt1 pt2 #t1 #t2.
          PKE_Dec(ct, skR, pt1) @ #t1
        & PKE_Dec(ct, skR, pt2) @ #t2
    ==> pt1 = pt2" -/
def restriction_PKE_Consistency : Formula :=
  .all ⟨"ct", .msg⟩ (
    .all ⟨"skR", .msg⟩ (
      .all ⟨"pt1", .msg⟩ (
        .all ⟨"pt2", .msg⟩ (
          .all ⟨"t1", .temp⟩ (
            .all ⟨"t2", .temp⟩ (
              .imp
                (.and
                  (.act ⟨⟨"PKE_Dec", false, 3⟩, [.var ⟨"ct", .msg⟩, .var ⟨"skR", .msg⟩, .var ⟨"pt1", .msg⟩]⟩ "t1")
                  (.act ⟨⟨"PKE_Dec", false, 3⟩, [.var ⟨"ct", .msg⟩, .var ⟨"skR", .msg⟩, .var ⟨"pt2", .msg⟩]⟩ "t2"))
                (.eq (.var ⟨"pt1", .msg⟩) (.var ⟨"pt2", .msg⟩))))))))

/-- restriction PKE_Correctness: "All pt skR mDec #t1 #t2.
          PKE_Dec(PKE_Enc(pk(skR), pt), skR, mDec) @ #t1
        & Honest(pk(skR)) @ #t2
    ==> mDec = pt" -/
def restriction_PKE_Correctness : Formula :=
  .all ⟨"pt", .msg⟩ (
    .all ⟨"skR", .msg⟩ (
      .all ⟨"mDec", .msg⟩ (
        .all ⟨"t1", .temp⟩ (
          .all ⟨"t2", .temp⟩ (
            .imp
              (.and
                (.act ⟨⟨"PKE_Dec", false, 3⟩, [.app ⟨"PKE_Enc", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"skR", .msg⟩], .var ⟨"pt", .msg⟩], .var ⟨"skR", .msg⟩, .var ⟨"mDec", .msg⟩]⟩ "t1")
                (.act ⟨⟨"Honest", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"skR", .msg⟩]]⟩ "t2"))
              (.eq (.var ⟨"mDec", .msg⟩) (.var ⟨"pt", .msg⟩)))))))

/-- restriction PQAttacker: "All #compr #t. PQAttack() @ #compr & PrePQAttack() @ #t ==> #t < #compr" -/
def restriction_PQAttacker : Formula :=
  .all ⟨"compr", .temp⟩ (
    .all ⟨"t", .temp⟩ (
      .imp
        (.and
          (.act ⟨⟨"PQAttack", false, 0⟩, []⟩ "compr")
          (.act ⟨⟨"PrePQAttack", false, 0⟩, []⟩ "t"))
        (.tplt "t" "compr")))

/-- restriction SubmissionAccessTime: "All id #t1 #t2. DBRead(id) @ #t1 & Fetched(id) @ #t2 ==> #t1 < #t2" -/
def restriction_SubmissionAccessTime : Formula :=
  .all ⟨"id", .msg⟩ (
    .all ⟨"t1", .temp⟩ (
      .all ⟨"t2", .temp⟩ (
        .imp
          (.and
            (.act ⟨⟨"DBRead", false, 1⟩, [.var ⟨"id", .msg⟩]⟩ "t1")
            (.act ⟨⟨"Fetched", false, 1⟩, [.var ⟨"id", .msg⟩]⟩ "t2"))
          (.tplt "t1" "t2"))))

/-- restriction Eq: "All t1 t2 #x. Eq(t1, t2) @ #x ==> t1 = t2" -/
def restriction_Eq : Formula :=
  .all ⟨"t1", .msg⟩ (
    .all ⟨"t2", .msg⟩ (
      .all ⟨"x", .temp⟩ (
        .imp
          (.act ⟨⟨"Eq", false, 2⟩, [.var ⟨"t1", .msg⟩, .var ⟨"t2", .msg⟩]⟩ "x")
          (.eq (.var ⟨"t1", .msg⟩) (.var ⟨"t2", .msg⟩)))))

/-- restriction OnlyOnce: "All x #i #j. OnlyOnce(x)@#i & OnlyOnce(x)@#j ==> #i = #j" -/
def restriction_OnlyOnce : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .imp
          (.and
            (.act ⟨⟨"OnlyOnce", false, 1⟩, [.var ⟨"x", .msg⟩]⟩ "i")
            (.act ⟨⟨"OnlyOnce", false, 1⟩, [.var ⟨"x", .msg⟩]⟩ "j"))
          (.tpeq "i" "j"))))

/-- lemma Executability: exists-trace
  "Ex #t1 #t2 #t3 #t4 s_fetch_pk s_apke_pk j_apke_pk nr srs m1 sid j_eapke_pk j_fetching_pk m2 sss jrs jid s_fetching_pk jss.
          Source_Received(s_apke_pk, s_fetch_pk, j_apke_pk, nr, m1) @ #t1
        & SourceSession(srs) @ #t1
        & SourceSubmission(sid, s_fetch_pk, s_apke_pk, j_eapke_pk, j_fetching_pk, nr, m2) @ #t2
        & SourceSession(sss) @ #t2
        & JournalistQuery(jrs) @ #t3
        & JournalistSubmission(jid, j_apke_pk, j_eapke_pk, nr, s_apke_pk, s_fetching_pk, m1) @ #t4
        & JournalistSession(jss) @ #t4
        & (All s #x. JournalistSession(s) @ #x ==> (s = jrs) | (s = jss))
        & (All s #x. SourceSession(s) @ #x ==> (s = srs) | (s = sss))
        & (not Ex #x. AdversaryActivity() @ #x)" -/
def lemma_Executability : Formula :=
  .ex ⟨"t1", .temp⟩ (
    .ex ⟨"t2", .temp⟩ (
      .ex ⟨"t3", .temp⟩ (
        .ex ⟨"t4", .temp⟩ (
          .ex ⟨"s_fetch_pk", .msg⟩ (
            .ex ⟨"s_apke_pk", .msg⟩ (
              .ex ⟨"j_apke_pk", .msg⟩ (
                .ex ⟨"nr", .msg⟩ (
                  .ex ⟨"srs", .msg⟩ (
                    .ex ⟨"m1", .msg⟩ (
                      .ex ⟨"sid", .msg⟩ (
                        .ex ⟨"j_eapke_pk", .msg⟩ (
                          .ex ⟨"j_fetching_pk", .msg⟩ (
                            .ex ⟨"m2", .msg⟩ (
                              .ex ⟨"sss", .msg⟩ (
                                .ex ⟨"jrs", .msg⟩ (
                                  .ex ⟨"jid", .msg⟩ (
                                    .ex ⟨"s_fetching_pk", .msg⟩ (
                                      .ex ⟨"jss", .msg⟩ (
                                        .and
                                          (.and
                                            (.and
                                              (.and
                                                (.and
                                                  (.and
                                                    (.and
                                                      (.and
                                                        (.and
                                                          (.act ⟨⟨"Source_Received", false, 5⟩, [.var ⟨"s_apke_pk", .msg⟩, .var ⟨"s_fetch_pk", .msg⟩, .var ⟨"j_apke_pk", .msg⟩, .var ⟨"nr", .msg⟩, .var ⟨"m1", .msg⟩]⟩ "t1")
                                                          (.act ⟨⟨"SourceSession", false, 1⟩, [.var ⟨"srs", .msg⟩]⟩ "t1"))
                                                        (.act ⟨⟨"SourceSubmission", false, 7⟩, [.var ⟨"sid", .msg⟩, .var ⟨"s_fetch_pk", .msg⟩, .var ⟨"s_apke_pk", .msg⟩, .var ⟨"j_eapke_pk", .msg⟩, .var ⟨"j_fetching_pk", .msg⟩, .var ⟨"nr", .msg⟩, .var ⟨"m2", .msg⟩]⟩ "t2"))
                                                      (.act ⟨⟨"SourceSession", false, 1⟩, [.var ⟨"sss", .msg⟩]⟩ "t2"))
                                                    (.act ⟨⟨"JournalistQuery", false, 1⟩, [.var ⟨"jrs", .msg⟩]⟩ "t3"))
                                                  (.act ⟨⟨"JournalistSubmission", false, 7⟩, [.var ⟨"jid", .msg⟩, .var ⟨"j_apke_pk", .msg⟩, .var ⟨"j_eapke_pk", .msg⟩, .var ⟨"nr", .msg⟩, .var ⟨"s_apke_pk", .msg⟩, .var ⟨"s_fetching_pk", .msg⟩, .var ⟨"m1", .msg⟩]⟩ "t4"))
                                                (.act ⟨⟨"JournalistSession", false, 1⟩, [.var ⟨"jss", .msg⟩]⟩ "t4"))
                                              (.all ⟨"s", .msg⟩ (
                                                .all ⟨"x", .temp⟩ (
                                                  .imp
                                                    (.act ⟨⟨"JournalistSession", false, 1⟩, [.var ⟨"s", .msg⟩]⟩ "x")
                                                    (.or
                                                      (.eq (.var ⟨"s", .msg⟩) (.var ⟨"jrs", .msg⟩))
                                                      (.eq (.var ⟨"s", .msg⟩) (.var ⟨"jss", .msg⟩)))))))
                                            (.all ⟨"s", .msg⟩ (
                                              .all ⟨"x", .temp⟩ (
                                                .imp
                                                  (.act ⟨⟨"SourceSession", false, 1⟩, [.var ⟨"s", .msg⟩]⟩ "x")
                                                  (.or
                                                    (.eq (.var ⟨"s", .msg⟩) (.var ⟨"srs", .msg⟩))
                                                    (.eq (.var ⟨"s", .msg⟩) (.var ⟨"sss", .msg⟩)))))))
                                          (.not (.ex ⟨"x", .temp⟩ (
                                              .act ⟨⟨"AdversaryActivity", false, 0⟩, []⟩ "x"))))))))))))))))))))))

/-- lemma Agreement_Source: all-traces
  "All j_eapke_pk j_fetching_pk nr s_fetch_pk s_apke_pk m #t.
          Journalist_Received(j_eapke_pk, j_fetching_pk, nr, s_fetch_pk, s_apke_pk, m) @ #t
      ==>   (Ex id #x. SourceSubmission(id, s_fetch_pk, s_apke_pk, j_eapke_pk, j_fetching_pk, nr, m) @ #x & #x < #t)
          | (not Ex #x. Source(s_apke_pk) @ #x)
          | (Ex #x. Reveal_Journalist_EAPKE(j_eapke_pk) @ #x & #x < #t)
          | (Ex #x. Reveal_Source_APKE(s_apke_pk) @ #x & #x < #t)" -/
def lemma_Agreement_Source : Formula :=
  .all ⟨"j_eapke_pk", .msg⟩ (
    .all ⟨"j_fetching_pk", .msg⟩ (
      .all ⟨"nr", .msg⟩ (
        .all ⟨"s_fetch_pk", .msg⟩ (
          .all ⟨"s_apke_pk", .msg⟩ (
            .all ⟨"m", .msg⟩ (
              .all ⟨"t", .temp⟩ (
                .imp
                  (.act ⟨⟨"Journalist_Received", false, 6⟩, [.var ⟨"j_eapke_pk", .msg⟩, .var ⟨"j_fetching_pk", .msg⟩, .var ⟨"nr", .msg⟩, .var ⟨"s_fetch_pk", .msg⟩, .var ⟨"s_apke_pk", .msg⟩, .var ⟨"m", .msg⟩]⟩ "t")
                  (.or
                    (.or
                      (.or
                        (.ex ⟨"id", .msg⟩ (
                          .ex ⟨"x", .temp⟩ (
                            .and
                              (.act ⟨⟨"SourceSubmission", false, 7⟩, [.var ⟨"id", .msg⟩, .var ⟨"s_fetch_pk", .msg⟩, .var ⟨"s_apke_pk", .msg⟩, .var ⟨"j_eapke_pk", .msg⟩, .var ⟨"j_fetching_pk", .msg⟩, .var ⟨"nr", .msg⟩, .var ⟨"m", .msg⟩]⟩ "x")
                              (.tplt "x" "t"))))
                        (.not (.ex ⟨"x", .temp⟩ (
                            .act ⟨⟨"Source", false, 1⟩, [.var ⟨"s_apke_pk", .msg⟩]⟩ "x"))))
                      (.ex ⟨"x", .temp⟩ (
                        .and
                          (.act ⟨⟨"Reveal_Journalist_EAPKE", false, 1⟩, [.var ⟨"j_eapke_pk", .msg⟩]⟩ "x")
                          (.tplt "x" "t"))))
                    (.ex ⟨"x", .temp⟩ (
                      .and
                        (.act ⟨⟨"Reveal_Source_APKE", false, 1⟩, [.var ⟨"s_apke_pk", .msg⟩]⟩ "x")
                        (.tplt "x" "t")))))))))))

/-- lemma Agreement_Journalist: all-traces
  "All j_apke_pk nr s_apke_pk s_fetch_pk m #t.
          Source_Received(s_apke_pk, s_fetch_pk, j_apke_pk, nr, m) @ #t
      ==>   (Ex id j_eapke_pk #x. JournalistSubmission(id, j_apke_pk, j_eapke_pk, nr, s_apke_pk, s_fetch_pk, m) @ #x & #x < #t)
          | (Ex #x. Reveal_Journalist_APKE(j_apke_pk) @ #x & #x < #t)
          | (Ex #x. Reveal_Source_APKE(s_apke_pk) @ #x & #x < #t)
          | (Ex j_sig_pk #x. Reveal_Journalist_SIG_Key(nr, j_sig_pk) @ #x & #x < #t)
          | (Ex #x. Reveal_Newsroom_Key(nr) @ #x & #x < #t)" -/
def lemma_Agreement_Journalist : Formula :=
  .all ⟨"j_apke_pk", .msg⟩ (
    .all ⟨"nr", .msg⟩ (
      .all ⟨"s_apke_pk", .msg⟩ (
        .all ⟨"s_fetch_pk", .msg⟩ (
          .all ⟨"m", .msg⟩ (
            .all ⟨"t", .temp⟩ (
              .imp
                (.act ⟨⟨"Source_Received", false, 5⟩, [.var ⟨"s_apke_pk", .msg⟩, .var ⟨"s_fetch_pk", .msg⟩, .var ⟨"j_apke_pk", .msg⟩, .var ⟨"nr", .msg⟩, .var ⟨"m", .msg⟩]⟩ "t")
                (.or
                  (.or
                    (.or
                      (.or
                        (.ex ⟨"id", .msg⟩ (
                          .ex ⟨"j_eapke_pk", .msg⟩ (
                            .ex ⟨"x", .temp⟩ (
                              .and
                                (.act ⟨⟨"JournalistSubmission", false, 7⟩, [.var ⟨"id", .msg⟩, .var ⟨"j_apke_pk", .msg⟩, .var ⟨"j_eapke_pk", .msg⟩, .var ⟨"nr", .msg⟩, .var ⟨"s_apke_pk", .msg⟩, .var ⟨"s_fetch_pk", .msg⟩, .var ⟨"m", .msg⟩]⟩ "x")
                                (.tplt "x" "t")))))
                        (.ex ⟨"x", .temp⟩ (
                          .and
                            (.act ⟨⟨"Reveal_Journalist_APKE", false, 1⟩, [.var ⟨"j_apke_pk", .msg⟩]⟩ "x")
                            (.tplt "x" "t"))))
                      (.ex ⟨"x", .temp⟩ (
                        .and
                          (.act ⟨⟨"Reveal_Source_APKE", false, 1⟩, [.var ⟨"s_apke_pk", .msg⟩]⟩ "x")
                          (.tplt "x" "t"))))
                    (.ex ⟨"j_sig_pk", .msg⟩ (
                      .ex ⟨"x", .temp⟩ (
                        .and
                          (.act ⟨⟨"Reveal_Journalist_SIG_Key", false, 2⟩, [.var ⟨"nr", .msg⟩, .var ⟨"j_sig_pk", .msg⟩]⟩ "x")
                          (.tplt "x" "t")))))
                  (.ex ⟨"x", .temp⟩ (
                    .and
                      (.act ⟨⟨"Reveal_Newsroom_Key", false, 1⟩, [.var ⟨"nr", .msg⟩]⟩ "x")
                      (.tplt "x" "t"))))))))))

/-- lemma Secrecy_SourceSubmission: all-traces
  "All id s_fetch_pk s_apke_pk j_eapke_pk nr m j_fetching_pk #t.
          SourceSubmission(id, s_fetch_pk, s_apke_pk, j_eapke_pk, j_fetching_pk, nr, m) @ #t
      ==>   (not Ex #x. K(m) @ #x)
          | (Ex #x. Reveal_Newsroom_Key(nr) @ #x & #x < #t)
          | (Ex j_sig_pk #x. Reveal_Journalist_SIG_Key(nr, j_sig_pk) @ #x & #x < #t)
          | ( ( (Ex #x #y. Fetched(id) @ #x
                  & Reveal_Journalist_Fetching(j_fetching_pk) @ #y & #y < #x)
              | (Ex #x. SecureDropInstanceReadAccess(nr) @ #x)
              | (Ex #x. SecureDropInstanceCompromise(nr) @ #x))
            & (Ex #x. Reveal_Journalist_EAPKE(j_eapke_pk) @ #x))" -/
def lemma_Secrecy_SourceSubmission : Formula :=
  .all ⟨"id", .msg⟩ (
    .all ⟨"s_fetch_pk", .msg⟩ (
      .all ⟨"s_apke_pk", .msg⟩ (
        .all ⟨"j_eapke_pk", .msg⟩ (
          .all ⟨"nr", .msg⟩ (
            .all ⟨"m", .msg⟩ (
              .all ⟨"j_fetching_pk", .msg⟩ (
                .all ⟨"t", .temp⟩ (
                  .imp
                    (.act ⟨⟨"SourceSubmission", false, 7⟩, [.var ⟨"id", .msg⟩, .var ⟨"s_fetch_pk", .msg⟩, .var ⟨"s_apke_pk", .msg⟩, .var ⟨"j_eapke_pk", .msg⟩, .var ⟨"j_fetching_pk", .msg⟩, .var ⟨"nr", .msg⟩, .var ⟨"m", .msg⟩]⟩ "t")
                    (.or
                      (.or
                        (.or
                          (.not (.ex ⟨"x", .temp⟩ (
                              .act ⟨⟨"K", true, 1⟩, [.var ⟨"m", .msg⟩]⟩ "x")))
                          (.ex ⟨"x", .temp⟩ (
                            .and
                              (.act ⟨⟨"Reveal_Newsroom_Key", false, 1⟩, [.var ⟨"nr", .msg⟩]⟩ "x")
                              (.tplt "x" "t"))))
                        (.ex ⟨"j_sig_pk", .msg⟩ (
                          .ex ⟨"x", .temp⟩ (
                            .and
                              (.act ⟨⟨"Reveal_Journalist_SIG_Key", false, 2⟩, [.var ⟨"nr", .msg⟩, .var ⟨"j_sig_pk", .msg⟩]⟩ "x")
                              (.tplt "x" "t")))))
                      (.and
                        (.or
                          (.or
                            (.ex ⟨"x", .temp⟩ (
                              .ex ⟨"y", .temp⟩ (
                                .and
                                  (.and
                                    (.act ⟨⟨"Fetched", false, 1⟩, [.var ⟨"id", .msg⟩]⟩ "x")
                                    (.act ⟨⟨"Reveal_Journalist_Fetching", false, 1⟩, [.var ⟨"j_fetching_pk", .msg⟩]⟩ "y"))
                                  (.tplt "y" "x"))))
                            (.ex ⟨"x", .temp⟩ (
                              .act ⟨⟨"SecureDropInstanceReadAccess", false, 1⟩, [.var ⟨"nr", .msg⟩]⟩ "x")))
                          (.ex ⟨"x", .temp⟩ (
                            .act ⟨⟨"SecureDropInstanceCompromise", false, 1⟩, [.var ⟨"nr", .msg⟩]⟩ "x")))
                        (.ex ⟨"x", .temp⟩ (
                          .act ⟨⟨"Reveal_Journalist_EAPKE", false, 1⟩, [.var ⟨"j_eapke_pk", .msg⟩]⟩ "x"))))))))))))

/-- lemma Secrecy_JournalistSubmission: all-traces
  "All id j_apke_pk j_eapke_pk nr s_fetching_pk s_apke_pk m #t.
          JournalistSubmission(id, j_apke_pk, j_eapke_pk, nr, s_apke_pk, s_fetching_pk, m) @ #t
      ==>   (not Ex #x. K(m) @ #x)
          | (not Ex #x. Source(s_apke_pk) @ #x)
          | ( Ex #x. Reveal_Source_APKE(s_apke_pk) @ #x
              & ( #x < #t
                | (Ex #x #y. Fetched(id) @ #x
                    & Reveal_Source_Fetching(s_fetching_pk) @ #y & #y < #x)
                | (Ex #x. Reveal_Journalist_EAPKE(j_eapke_pk) @ #x & #x < #t)
                | (Ex #x. SecureDropInstanceReadAccess(nr) @ #x)
                | (Ex #x. SecureDropInstanceCompromise(nr) @ #x)))" -/
def lemma_Secrecy_JournalistSubmission : Formula :=
  .all ⟨"id", .msg⟩ (
    .all ⟨"j_apke_pk", .msg⟩ (
      .all ⟨"j_eapke_pk", .msg⟩ (
        .all ⟨"nr", .msg⟩ (
          .all ⟨"s_fetching_pk", .msg⟩ (
            .all ⟨"s_apke_pk", .msg⟩ (
              .all ⟨"m", .msg⟩ (
                .all ⟨"t", .temp⟩ (
                  .imp
                    (.act ⟨⟨"JournalistSubmission", false, 7⟩, [.var ⟨"id", .msg⟩, .var ⟨"j_apke_pk", .msg⟩, .var ⟨"j_eapke_pk", .msg⟩, .var ⟨"nr", .msg⟩, .var ⟨"s_apke_pk", .msg⟩, .var ⟨"s_fetching_pk", .msg⟩, .var ⟨"m", .msg⟩]⟩ "t")
                    (.or
                      (.or
                        (.not (.ex ⟨"x", .temp⟩ (
                            .act ⟨⟨"K", true, 1⟩, [.var ⟨"m", .msg⟩]⟩ "x")))
                        (.not (.ex ⟨"x", .temp⟩ (
                            .act ⟨⟨"Source", false, 1⟩, [.var ⟨"s_apke_pk", .msg⟩]⟩ "x"))))
                      (.ex ⟨"x", .temp⟩ (
                        .and
                          (.act ⟨⟨"Reveal_Source_APKE", false, 1⟩, [.var ⟨"s_apke_pk", .msg⟩]⟩ "x")
                          (.or
                            (.or
                              (.or
                                (.or
                                  (.tplt "x" "t")
                                  (.ex ⟨"x", .temp⟩ (
                                    .ex ⟨"y", .temp⟩ (
                                      .and
                                        (.and
                                          (.act ⟨⟨"Fetched", false, 1⟩, [.var ⟨"id", .msg⟩]⟩ "x")
                                          (.act ⟨⟨"Reveal_Source_Fetching", false, 1⟩, [.var ⟨"s_fetching_pk", .msg⟩]⟩ "y"))
                                        (.tplt "y" "x")))))
                                (.ex ⟨"x", .temp⟩ (
                                  .and
                                    (.act ⟨⟨"Reveal_Journalist_EAPKE", false, 1⟩, [.var ⟨"j_eapke_pk", .msg⟩]⟩ "x")
                                    (.tplt "x" "t"))))
                              (.ex ⟨"x", .temp⟩ (
                                .act ⟨⟨"SecureDropInstanceReadAccess", false, 1⟩, [.var ⟨"nr", .msg⟩]⟩ "x")))
                            (.ex ⟨"x", .temp⟩ (
                              .act ⟨⟨"SecureDropInstanceCompromise", false, 1⟩, [.var ⟨"nr", .msg⟩]⟩ "x"))))))))))))))

/-- theory SecureDrop -/
def thy : Theory where
  name := "SecureDrop"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"senc", 2⟩, ⟨"sdec", 2⟩, ⟨"exp", 2⟩, ⟨"mult", 2⟩, ⟨"inv", 1⟩, ⟨"one", 0⟩, ⟨"DH_neutral", 0⟩, ⟨"sign", 2⟩, ⟨"verify", 3⟩, ⟨"pk", 1⟩, ⟨"true", 0⟩, ⟨"kdf", 1⟩, ⟨"bot", 0⟩, ⟨"APKE_Enc", 5⟩, ⟨"APKE_Dec_Adversary", 2⟩, ⟨"APKE_AD", 1⟩, ⟨"PKE_Enc", 2⟩, ⟨"PKE_Dec_Adversary", 2⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"sdec", 2⟩ [.app ⟨"senc", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.1", .msg⟩]⟩,
    ⟨.app ⟨"mult", 2⟩ [.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"one", 0⟩ []], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"inv", 1⟩ [.var ⟨"x.1", .msg⟩]], .app ⟨"one", 0⟩ []⟩,
    ⟨.app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"one", 0⟩ []], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"exp", 2⟩ [.app ⟨"DH_neutral", 0⟩ [], .var ⟨"x.1", .msg⟩], .app ⟨"DH_neutral", 0⟩ []⟩,
    ⟨.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .app ⟨"true", 0⟩ []⟩,
    ⟨.app ⟨"APKE_Dec_Adversary", 2⟩ [.app ⟨"APKE_Enc", 5⟩ [.var ⟨"skS", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"skR", .msg⟩], .var ⟨"m", .msg⟩, .var ⟨"ad", .msg⟩, .var ⟨"info", .msg⟩], .var ⟨"skR", .msg⟩], .var ⟨"m", .msg⟩⟩,
    ⟨.app ⟨"APKE_AD", 1⟩ [.app ⟨"APKE_Enc", 5⟩ [.var ⟨"skS", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"skR", .msg⟩], .var ⟨"m", .msg⟩, .var ⟨"ad", .msg⟩, .var ⟨"info", .msg⟩]], .var ⟨"ad", .msg⟩⟩,
    ⟨.app ⟨"PKE_Dec_Adversary", 2⟩ [.app ⟨"PKE_Enc", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"skR", .msg⟩], .var ⟨"m", .msg⟩], .var ⟨"skR", .msg⟩], .var ⟨"m", .msg⟩⟩}
  rules := {rule_APKE_MessageSpaceAdversary, rule_APKE_OutsiderAuth1, rule_PKE_MessageSpaceAdversary, rule_ClientOut, rule_ServerOut, rule_ClientToServer, rule_ServerToClient, rule_AdversaryClientOut, rule_ServerCompromise, rule_Snapshot, rule_ServerToAdversaryClient, rule_ServerAdversaryFromClient, rule_ServerAdversaryToClient, rule_PQAttackerStart, rule_PQAttacker, rule_Register_Newsroom_Key, rule_Reveal_Newsroom_Key, rule_Register_Source_Passphrase, rule_Reveal_Source_Passphrase, rule_Reveal_Source_Fetching, rule_Reveal_Source_PKE, rule_Reveal_Source_APKE, rule_Journalist_Enrollment, rule_Reveal_Journalist_SIG_Key, rule_Reveal_Journalist_Fetching, rule_Reveal_Journalist_APKE, rule_Journalist_Register_Ephemeral_Key, rule_Reveal_Journalist_EPKE, rule_Reveal_Journalist_EAPKE, rule_Source_Send, rule_Source_Query, rule_Source_ChallengeResponse, rule_Source_Recv, rule_Journalist_Query, rule_Journalist_ChallengeResponse, rule_Journalist_Recv, rule_Journalist_Send, rule_ServerChallenge, rule_ServerChallengeSuccess, rule_AdversarySubmit, rule_SubmissionAccess}
  restrictions := {restriction_APKE_Consistency, restriction_APKE_Correctness, restriction_APKE_OutsiderAuth2, restriction_PKE_Consistency, restriction_PKE_Correctness, restriction_PQAttacker, restriction_SubmissionAccessTime, restriction_Eq, restriction_OnlyOnce}
  lemmata := {.existsTrace "Executability" lemma_Executability, .forallTrace "Agreement_Source" lemma_Agreement_Source, .forallTrace "Agreement_Journalist" lemma_Agreement_Journalist, .forallTrace "Secrecy_SourceSubmission" lemma_Secrecy_SourceSubmission, .forallTrace "Secrecy_JournalistSubmission" lemma_Secrecy_JournalistSubmission}

/-! ## Lemma library -/

def msrRenameConst (n m : String) : Const → Const
  | .fresh k => .fresh (if k = n then m else k)
  | c => c

noncomputable def msrRename (n m : String) : Term → Term :=
  Term.rec (motive_1 := fun _ => Term) (motive_2 := fun _ => List Term)
    (fun c => .const (msrRenameConst n m c)) Term.var
    (fun f _ us => .app f us) [] (fun _ _ u us => u :: us)

noncomputable def msrRenFact (n m : String) (f : Fact) : Fact := ⟨f.symbol, f.args.map (msrRename n m)⟩

def msrPairVal (a b : Nat → Bool) (i : Nat) : Bool := if i % 2 = 0 then a (i / 2) else b (i / 2)

def msrModel (n : String) : Model where
  V := Nat → Bool
  const c := fun _ => c == .fresh n
  fn f xs := match f.name, xs with
    | "pair", [a,b] => msrPairVal a b
    | "fst", [a] => fun i => a (2*i)
    | "snd", [a] => fun i => a (2*i+1)
    | "mult", [a,b] => fun i => a i ^^ b i
    | "inv", [a] => a
    | "exp", [a,_] => a
    | "senc", [a,_] => a
    | "sdec", [a,_] => a
    | "pk", [a] => a
    | "APKE_Enc", [_,_,a,b,_] => msrPairVal a b
    | "APKE_Dec_Adversary", [a,_] => fun i => a (2*i)
    | "APKE_AD", [a] => fun i => a (2*i+1)
    | "PKE_Enc", [_,a] => a
    | "PKE_Dec_Adversary", [a,_] => a
    | _, _ => fun _ => false

def msrDepend (r : Rule) : Prop :=
  ∀ σ τ : Subst, σ.valuation thy.sig → τ.valuation thy.sig →
    (∀ f ∈ r.prems, Fact.EqE thy.equations thy.sig (f.subst σ) (f.subst τ)) →
    ∀ f ∈ r.concs, Fact.EqE thy.equations thy.sig (f.subst σ) (f.subst τ)

theorem msrSubst_sort : ∀ {σ : Subst}, σ.wellSorted thy.sig → ∀ t : Term, (t.subst σ).sort ≼ t.sort := by
  intro σ hσ t; cases t with
  | var v => exact (hσ v).2
  | const c => exact TSort.subsort_refl _
  | app f ts => simp

def msrMsg (t : Term) : Prop := t.sort ≼ .msg ∧ t.wellSorted thy.sig

def msrRel (σ τ : Subst) (t : Term) : Prop := EqE thy.equations thy.sig (t.subst σ) (t.subst τ)

def msrSame (σ τ : Subst) (f : Fact) : Prop := ∀ t ∈ f.args, msrRel σ τ t

theorem msrRename_app : ∀ n m f ts, msrRename n m (.app f ts) = .app f (ts.map (msrRename n m)) := by
  intro n m f ts
  have h : ∀ xs : List Term, Term.rec_1 (motive_1 := fun _ => Term) (motive_2 := fun _ => List Term) (fun c => .const (msrRenameConst n m c)) Term.var (fun g _ us => .app g us) [] (fun _ _ u us => u :: us) xs = xs.map (msrRename n m) := by
    intro xs; induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (List.cons (msrRename n m a)) ih
  exact congrArg (Term.app f) (h ts)

theorem msrMsg_subst : ∀ {σ : Subst}, σ.wellSorted thy.sig → ∀ t : Term, msrMsg t → msrMsg (t.subst σ) := by
  intro σ hσ t
  refine Term.rec (motive_1 := fun t => msrMsg t → msrMsg (t.subst σ)) (motive_2 := fun ts => ∀ t ∈ ts, msrMsg t → msrMsg (t.subst σ)) ?_ ?_ ?_ ?_ ?_ t
  · intro c h; exact h
  · intro v h
    have hv := (hσ v).2
    have hh : v.sort ≼ .msg := h.1
    refine ⟨?_, (hσ v).1⟩
    change (σ v).sort ≼ .msg
    generalize (σ v).sort = s at hv ⊢
    generalize v.sort = s' at hv hh
    cases s <;> cases s' <;> simp_all [TSort.subsort]
  · intro f ts ih h
    have hw := (Term.wellSorted_app _ _ _).1 h.2
    simp only [Term.subst_app']
    refine ⟨rfl, (Term.wellSorted_app _ _ _).2 ⟨hw.1, by simpa using hw.2.1, ?_⟩⟩
    intro u hu; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact ih v hv (hw.2.2 v hv)
  · simp
  · intro a as ih ihs t ht; rcases List.mem_cons.mp ht with rfl | ht
    · exact ih
    · exact ihs t ht

theorem msrModel_sat : ∀ n, (msrModel n).Satisfies thy.equations := by
  intro n e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  let a := ρ ⟨"x.1", .msg⟩
  let b := ρ ⟨"x.2", .msg⟩
  let c := ρ ⟨"x.3", .msg⟩
  let d := ρ ⟨"m", .msg⟩
  let e' := ρ ⟨"ad", .msg⟩
  have hl (p q : Nat → Bool) (i : Nat) : msrPairVal p q (2*i) = p i := by
    have h : (2*i)%2 = 0 ∧ (2*i)/2 = i := by omega
    simp [msrPairVal, h.1, h.2]
  have hr (p q : Nat → Bool) (i : Nat) : msrPairVal p q (2*i+1) = q i := by
    have h : (2*i+1)%2 ≠ 0 ∧ (2*i+1)/2 = i := by omega
    simp [msrPairVal, h.1, h.2]
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    funext i <;> try rfl
  all_goals first | exact hl a b i | exact hr a b i | exact hl d e' i | exact hr d e' i | exact Bool.xor_comm (a i) (b i) | exact Bool.xor_assoc (a i) (b i) (c i) | exact Bool.xor_false (a i) | exact Bool.xor_self (a i)

theorem msrRename_subst : ∀ n m (σ : Subst) t, msrRename n m (t.subst σ) = (msrRename n m t).subst (msrRename n m ∘ σ) := by
  intro n m σ t
  refine Term.rec (motive_1 := fun t => msrRename n m (t.subst σ) = (msrRename n m t).subst (msrRename n m ∘ σ)) (motive_2 := fun ts => (ts.map (Term.subst σ)).map (msrRename n m) = (ts.map (msrRename n m)).map (Term.subst (msrRename n m ∘ σ))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih; simp only [Term.subst_app', msrRename_app]; rw [ih]
  · rfl
  · intro a as ih ihs; simp only [List.map_cons, ih, ihs]

def msrDepends (r : Rule) : Prop :=
  ∀ σ τ : Subst, σ.valuation thy.sig → τ.valuation thy.sig →
    (∀ s : String, msrRel σ τ (.var ⟨s, .pub⟩)) →
    (∀ f ∈ r.prems, msrSame σ τ f) → ∀ f ∈ r.concs, msrSame σ τ f

def msrPair (a b : Term) : Term := .app ⟨"pair", 2⟩ [a,b]
def msrSenc (a b : Term) : Term := .app ⟨"senc", 2⟩ [a,b]
def msrSdec (a b : Term) : Term := .app ⟨"sdec", 2⟩ [a,b]
def msrProj (b : Bool) (t : Term) : Term := .app ⟨if b then "fst" else "snd", 1⟩ [t]

theorem msrRename_props : ∀ n m t, (msrRename n m t).sort = t.sort ∧ ((msrRename n m t).isGround = t.isGround) ∧ ((msrRename n m t).wellSorted thy.sig ↔ t.wellSorted thy.sig) := by
  intro n m t
  refine Term.rec (motive_1 := fun t => (msrRename n m t).sort = t.sort ∧ ((msrRename n m t).isGround = t.isGround) ∧ ((msrRename n m t).wellSorted thy.sig ↔ t.wellSorted thy.sig)) (motive_2 := fun ts => ∀ t ∈ ts, (msrRename n m t).sort = t.sort ∧ ((msrRename n m t).isGround = t.isGround) ∧ ((msrRename n m t).wellSorted thy.sig ↔ t.wellSorted thy.sig)) ?_ ?_ ?_ ?_ ?_ t
  · intro c; change (Term.const (msrRenameConst n m c)).sort = (Term.const c).sort ∧ _
    refine ⟨by cases c <;> rfl, rfl, ?_⟩
    show (Term.const (msrRenameConst n m c)).wellSorted thy.sig ↔ (Term.const c).wellSorted thy.sig
    simp
  · intro v; exact ⟨rfl, rfl, Iff.rfl⟩
  · intro f ts ih
    rw [msrRename_app]
    refine ⟨rfl, ?_, ?_⟩
    · apply Bool.eq_iff_iff.mpr
      simp only [Term.ground_app, List.all_eq_true, List.mem_map]
      constructor
      · intro h t ht; rw [← (ih t ht).2.1]; exact h _ ⟨t, ht, rfl⟩
      · rintro h _ ⟨t, ht, rfl⟩; rw [(ih t ht).2.1]; exact h _ ht
    · simp only [Term.wellSorted_app, List.length_map, List.mem_map]
      constructor
      · intro h; refine ⟨h.1, h.2.1, ?_⟩
        intro t ht; simpa only [(ih t ht).1, (ih t ht).2.2] using h.2.2 _ ⟨t, ht, rfl⟩
      · intro h; refine ⟨h.1, h.2.1, ?_⟩
        rintro _ ⟨t, ht, rfl⟩; simpa only [(ih t ht).1, (ih t ht).2.2] using h.2.2 _ ht
  · simp
  · intro a as ih ihs t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ih
    · exact ihs t ht

theorem msrCong : ∀ {σ τ : Subst}, σ.wellSorted thy.sig → τ.wellSorted thy.sig → ∀ {f : FunctionSymbol} {ts : List Term}, msrMsg (.app f ts) → (∀ t ∈ ts, msrRel σ τ t) → msrRel σ τ (.app f ts) := by
  intro σ τ hσ hτ f ts hw he
  unfold msrRel
  simp only [Term.subst_app']
  apply EqE.app
  · clear hw
    induction ts with
    | nil => exact .nil
    | cons a as ih => exact .cons (he _ (by simp)) (ih (fun t ht => he t (by simp [ht])))
  · simpa only [Term.subst_app'] using (msrMsg_subst hσ _ hw).2
  · simpa only [Term.subst_app'] using (msrMsg_subst hτ _ hw).2

theorem msrRename_control : ∀ n m t, ((Term.const (.fresh n)) ∉ t.subTerms → msrRename n m t = t) ∧ (m ≠ n → (Term.const (.fresh n)) ∉ (msrRename n m t).subTerms) := by
  intro n m t
  refine Term.rec (motive_1 := fun t => ((Term.const (.fresh n)) ∉ t.subTerms → msrRename n m t = t) ∧ (m ≠ n → (Term.const (.fresh n)) ∉ (msrRename n m t).subTerms)) (motive_2 := fun ts => ((Term.const (.fresh n)) ∉ Term.argSubTerms ts → ts.map (msrRename n m) = ts) ∧ (m ≠ n → (Term.const (.fresh n)) ∉ Term.argSubTerms (ts.map (msrRename n m)))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; cases c with
    | fresh k =>
      change ((Term.const (.fresh n)) ∉ ({Term.const (.fresh k)} : Set Term) → Term.const (.fresh (if k = n then m else k)) = Term.const (.fresh k)) ∧ _
      by_cases h : k = n <;> simp_all [msrRename, msrRenameConst, Term.subTerms, eq_comm]
    | pub k => exact ⟨fun _ => rfl, by simp [msrRename, msrRenameConst, Term.subTerms]⟩
    | time q => exact ⟨fun _ => rfl, by simp [msrRename, msrRenameConst, Term.subTerms]⟩
  · intro v; exact ⟨fun _ => rfl, by simp [msrRename, Term.subTerms]⟩
  · intro f ts ih
    rw [msrRename_app]
    simpa [Term.subTerms] using ih
  · simp [Term.argSubTerms]
  · intro a as ih ihs
    simp only [Term.argSubTerms, Set.mem_union, not_or, List.map_cons, List.cons.injEq]
    exact ⟨fun h => ⟨ih.1 h.1, ihs.1 h.2⟩, fun h => ⟨ih.2 h, ihs.2 h⟩⟩

theorem msrSame_iff : ∀ σ τ f, msrSame σ τ f ↔ Fact.EqE thy.equations thy.sig (f.subst σ) (f.subst τ) := by
  intro σ τ f
  simp only [msrSame, Fact.EqE, Fact.subst_symbol, Fact.subst_args, true_and]
  induction f.args with
  | nil => simp
  | cons a as ih => simp only [List.forall_mem_cons, List.map_cons, Forall2.cons_iff, ← ih, msrRel]

theorem msrVal_const : ∀ {σ : Subst} {v : Var}, σ.valuation thy.sig → (v.sort = .fresh → ∃ n, σ v = .const (.fresh n)) ∧ (v.sort = .pub → ∃ n, σ v = .const (.pub n)) := by
  intro σ v hσ
  have hg := hσ.1 v
  have hs := (hσ.2 v).2
  constructor <;> intro hv <;> rw [hv] at hs <;> cases ht : σ v with
  | const c => cases c <;> simp_all [Term.sort, Const.sort, TSort.subsort]
  | var w => simp_all
  | app f ts => simp_all [TSort.subsort]

theorem msrDec_ax : ∀ {a k : Term}, msrMsg a → msrMsg k → EqE thy.equations thy.sig (msrSdec (msrSenc a k) k) a := by
  intro a k ha hk
  let l : List (Var × Term) := [(⟨"x.1", .msg⟩, a), (⟨"x.2", .msg⟩, k)]
  have hσ : (Subst.ofList l).wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa [l, msrMsg, and_comm] using And.intro ha hk)
  exact EqE.ax ⟨.app ⟨"sdec",2⟩ [.app ⟨"senc",2⟩ [.var ⟨"x.1",.msg⟩, .var ⟨"x.2",.msg⟩], .var ⟨"x.2",.msg⟩], .var ⟨"x.1",.msg⟩⟩ (Subst.ofList l) (by simp [thy]) (by simp [thy, Equation.wellSorted, Term.wellSorted]) hσ

theorem msrFresh_subterm : ∀ (n : String) (ts : List Term), Term.const (.fresh n) ∈ Term.argSubTerms ts ↔ ∃ t ∈ ts, Term.const (.fresh n) ∈ t.subTerms := by
  intro n ts; induction ts with
  | nil => simp [Term.argSubTerms]
  | cons a as ih =>
    simp only [Term.argSubTerms, Set.mem_union, ih, List.mem_cons, exists_prop]
    constructor
    · rintro (h | ⟨t, ht, hn⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨t, Or.inr ht, hn⟩
    · rintro ⟨t, rfl | ht, hn⟩
      · exact Or.inl hn
      · exact Or.inr ⟨t, ht, hn⟩

theorem msrRel_pk_fresh : ∀ {σ τ : Subst}, σ.valuation thy.sig → τ.valuation thy.sig → ∀ s, msrRel σ τ (.app ⟨"pk",1⟩ [.var ⟨s,.fresh⟩]) → msrRel σ τ (.var ⟨s,.fresh⟩) := by
  intro σ τ hσ hτ s h
  obtain ⟨n, hn⟩ := (msrVal_const (v := ⟨s,.fresh⟩) hσ).1 rfl
  obtain ⟨m, hm⟩ := (msrVal_const (v := ⟨s,.fresh⟩) hτ).1 rfl
  unfold msrRel at h ⊢
  simp only [Term.subst_app', List.map_cons, List.map_nil, Term.subst_var', hn, hm] at h ⊢
  have hv := congrFun (Model.eval_sound (msrModel_sat n) (fun _ _ => false) h) 0
  change (Const.fresh n == Const.fresh n) = (Const.fresh m == Const.fresh n) at hv
  have : m = n := by simpa using hv.symm
  rw [this]; exact EqE.refl _

theorem msrRename_val : ∀ n m {σ : Subst}, σ.valuation thy.sig → Subst.valuation thy.sig (msrRename n m ∘ σ) := by
  intro n m σ hσ
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [Function.comp_apply, (msrRename_props n m (σ v)).2.1]; exact hσ.1 v
  · have hp := msrRename_props n m (σ v)
    exact ⟨hp.2.2.mpr (hσ.2 v).1, by rw [Function.comp_apply, hp.1]; exact (hσ.2 v).2⟩

theorem msrProj_ax : ∀ (b : Bool) {a c : Term}, msrMsg a → msrMsg c → EqE thy.equations thy.sig (msrProj b (msrPair a c)) (if b then a else c) := by
  intro b a c ha hc
  let l : List (Var × Term) := [(⟨"x.1", .msg⟩, a), (⟨"x.2", .msg⟩, c)]
  have hσ : (Subst.ofList l).wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa [l, msrMsg, and_comm] using And.intro ha hc)
  cases b
  · exact EqE.ax ⟨.app ⟨"snd",1⟩ [.app ⟨"pair",2⟩ [.var ⟨"x.1",.msg⟩, .var ⟨"x.2",.msg⟩]], .var ⟨"x.2",.msg⟩⟩ (Subst.ofList l) (by simp [thy]) (by simp [thy, Equation.wellSorted, Term.wellSorted]) hσ
  · exact EqE.ax ⟨.app ⟨"fst",1⟩ [.app ⟨"pair",2⟩ [.var ⟨"x.1",.msg⟩, .var ⟨"x.2",.msg⟩]], .var ⟨"x.1",.msg⟩⟩ (Subst.ofList l) (by simp [thy]) (by simp [thy, Equation.wellSorted, Term.wellSorted]) hσ

def msrClean (r : Rule) : Prop :=
  ∀ f ∈ r.prems + r.acts + r.concs, ∀ t ∈ f.subTerms, !t.isFreshName

def msrNoFr (r : Rule) : Prop := ∀ c ∈ r.concs, c.symbol.name ≠ "Fr"

theorem msrRename_eq : ∀ n m {t u}, EqE thy.equations thy.sig t u → EqE thy.equations thy.sig (msrRename n m t) (msrRename n m u) := by
  intro n m t u h
  refine EqE.rec (motive_1 := fun t u _ => EqE thy.equations thy.sig (msrRename n m t) (msrRename n m u)) (motive_2 := fun ts us _ => List.Forall₂ (EqE thy.equations thy.sig) (ts.map (msrRename n m)) (us.map (msrRename n m))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro t; exact .refl _
  · intro t u h ih; exact ih.symm
  · intro t u v h1 h2 ih1 ih2; exact ih1.trans ih2
  · intro f ts us h ht hu ih
    have ht' := (msrRename_props n m (.app f ts)).2.2.mpr ht
    have hu' := (msrRename_props n m (.app f us)).2.2.mpr hu
    simp only [msrRename_app] at ht' hu' ⊢
    exact .cong f ih ht' hu'
  · intro σ t u h hσ ih
    rw [msrRename_subst, msrRename_subst]
    exact .subst ih (fun v => let p := msrRename_props n m (σ v); ⟨p.2.2.mpr (hσ v).1, by rw [Function.comp_apply, p.1]; exact (hσ v).2⟩)
  · intro e he hw
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact .eq _ (by simp [thy]) hw
  · exact .nil
  · intro a b as bs hab hs iab is; exact .cons iab is

theorem msrRenFact_eq : ∀ n m {f g}, Fact.EqE thy.equations thy.sig f g → Fact.EqE thy.equations thy.sig (msrRenFact n m f) (msrRenFact n m g) := by
  intro n m f g h
  refine ⟨h.1, ?_⟩
  change List.Forall₂ _ (f.args.map _) (g.args.map _)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.2.imp (fun _ _ => msrRename_eq n m)

theorem msrRel_senc : ∀ {σ τ : Subst}, σ.wellSorted thy.sig → τ.wellSorted thy.sig → ∀ {a k : Term}, msrMsg a → msrMsg k → msrRel σ τ (.app ⟨"senc", 2⟩ [a,k]) → msrRel σ τ k → msrRel σ τ a := by
  intro σ τ hσ hτ a k ha hk hc he
  have w : msrMsg (msrSdec (msrSenc a k) k) := by simpa [msrMsg, msrSdec, msrSenc, Term.wellSorted, thy, and_assoc] using And.intro ha (And.intro hk hk)
  have hj : msrRel σ τ (msrSdec (msrSenc a k) k) := msrCong hσ hτ w (by simpa [msrSenc] using And.intro hc he)
  have axσ := msrDec_ax (msrMsg_subst hσ _ ha) (msrMsg_subst hσ _ hk)
  have axτ := msrDec_ax (msrMsg_subst hτ _ ha) (msrMsg_subst hτ _ hk)
  exact axσ.symm.trans (hj.trans axτ)

theorem msrConcs_eq : ∀ (r : Rule) (σ τ : Subst), (∀ f ∈ r.concs, msrSame σ τ f) → (r.subst σ).concs.EqE thy.equations thy.sig (r.subst τ).concs := by
  intro r σ τ h
  simp only [Rule.subst_concs, FactMultiset.EqE, Multiset.rel_map]
  have hr := FactMultiset.EqE.refl thy.equations thy.sig r.concs
  have h1 : Multiset.Rel Eq r.concs r.concs := by
    generalize r.concs = M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a as ih => exact Multiset.rel_cons_left.mpr ⟨a, as, rfl, ih, rfl⟩
  exact h1.mono (fun a ha b _ he => he ▸ (msrSame_iff σ τ a).1 (h a ha))

theorem msrRel_pair : ∀ {σ τ : Subst}, σ.wellSorted thy.sig → τ.wellSorted thy.sig → ∀ {a b : Term}, msrMsg a → msrMsg b → (msrRel σ τ (.app ⟨"pair", 2⟩ [a,b]) ↔ msrRel σ τ a ∧ msrRel σ τ b) := by
  intro σ τ hσ hτ a b ha hb
  have wp : msrMsg (msrPair a b) := by simpa [msrMsg, msrPair, Term.wellSorted, thy] using And.intro ha hb
  constructor
  · intro hp
    have hh (c : Bool) : EqE thy.equations thy.sig ((if c then a else b).subst σ) ((if c then a else b).subst τ) := by
      have wj : msrMsg (msrProj c (msrPair a b)) := by cases c <;> simpa [msrMsg, msrProj, Term.wellSorted, thy] using wp
      have hj : msrRel σ τ (msrProj c (msrPair a b)) := msrCong hσ hτ wj (by simpa [msrPair] using hp)
      have axσ := msrProj_ax c (msrMsg_subst hσ _ ha) (msrMsg_subst hσ _ hb)
      have axτ := msrProj_ax c (msrMsg_subst hτ _ ha) (msrMsg_subst hτ _ hb)
      cases c <;> exact axσ.symm.trans (hj.trans axτ)
    exact ⟨hh true, hh false⟩
  · intro h; exact msrCong hσ hτ wp (by simpa using h)

theorem msrClean_rename : ∀ r, msrClean r → ∀ n m (σ : Subst) f, f ∈ r.prems + r.acts + r.concs → msrRenFact n m (f.subst σ) = f.subst (msrRename n m ∘ σ) := by
  intro r h n m σ f hf
  change TamarinLib.Fact.mk f.symbol ((f.args.map (Term.subst σ)).map (msrRename n m)) = TamarinLib.Fact.mk f.symbol (f.args.map (Term.subst (msrRename n m ∘ σ)))
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  change msrRename n m (t.subst σ) = t.subst (msrRename n m ∘ σ)
  rw [msrRename_subst]
  congr 1
  apply (msrRename_control n m t).1
  intro hh
  have ht' : Term.const (.fresh n) ∈ f.subTerms := (msrFresh_subterm n f.args).2 ⟨t, ht, hh⟩
  exact Bool.noConfusion (h f hf _ ht')

theorem msrRenFact_control : ∀ n m f, (Term.const (.fresh n) ∉ f.subTerms → msrRenFact n m f = f) ∧ (m ≠ n → Term.const (.fresh n) ∉ (msrRenFact n m f).subTerms) := by
  intro n m f
  constructor
  · intro h
    cases f with
    | mk sym args =>
      apply congrArg (TamarinLib.Fact.mk sym)
      change args.map (msrRename n m) = args
      conv_rhs => rw [← List.map_id args]
      apply List.map_congr_left
      intro t ht
      exact (msrRename_control n m t).1 (fun hh => h ((msrFresh_subterm n args).2 ⟨t,ht,hh⟩))
  · intro h h'
    change Term.const (.fresh n) ∈ Term.argSubTerms (f.args.map (msrRename n m)) at h'
    obtain ⟨u, hu, hh⟩ := (msrFresh_subterm _ _).1 h'
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hu
    exact (msrRename_control n m t).2 h hh

theorem msr3_of_dep : (∀ r ∈ thy.protocol, msrClean r ∧ msrDepends r) → MSR3 thy.equations thy.sig thy.protocol := by
  classical
  intro hyp ρ hρ ρ' hEq t ht
  by_contra hn
  obtain ⟨f0, hf0, ht0, hx⟩ := ht _ (FactMultiset.EqE.refl _ _ _)
  obtain ⟨n, rfl⟩ : ∃ n, t = Term.const (.fresh n) := by
    cases t with
    | const c => cases c <;> simp_all [Term.isFreshName, Const.sort]
    | var v => simp [Term.isFreshName] at hx
    | app f args => simp [Term.isFreshName] at hx
  obtain ⟨r, hr, σ, hσ, rfl⟩ := hρ
  obtain ⟨hc, hd⟩ := hyp r hr
  let m := if n = "" then "next" else ""
  have hm : m ≠ n := by by_cases he : n = "" <;> simp_all [m]
  let τ : Subst := msrRename n m ∘ σ
  have hτ : τ.valuation thy.sig := msrRename_val n m hσ
  have hp : ∀ s : String, msrRel σ τ (.var ⟨s, .pub⟩) := by
    intro s
    obtain ⟨p, he⟩ := (msrVal_const (v := ⟨s, .pub⟩) hσ).2 rfl
    change EqE thy.equations thy.sig (σ ⟨s, .pub⟩) (msrRename n m (σ ⟨s, .pub⟩))
    rw [he]; exact .refl _
  have hpre : ∀ f ∈ r.prems, msrSame σ τ f := by
    intro f hf
    apply (msrSame_iff σ τ f).2
    obtain ⟨g, hg, he⟩ := hEq.2.1.mem (show f.subst σ ∈ (r.subst σ).prems from Multiset.mem_map.mpr ⟨f, hf, rfl⟩)
    have hg' : Term.const (.fresh n) ∉ g.subTerms := fun h => hn ⟨g, hg, h, rfl⟩
    have horig := msrRenFact_eq n m he
    rw [(msrRenFact_control n m g).1 hg', msrClean_rename r hc n m σ f (by simp [hf])] at horig
    exact he.trans horig.symm
  have hco := msrConcs_eq r σ τ (hd σ τ hσ hτ hp hpre)
  obtain ⟨f, hf, hft, _⟩ := ht _ (hEq.2.2.2.symm.trans hco)
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hf
  rw [← msrClean_rename r hc n m σ g (by simp [hg])] at hft
  exact (msrRenFact_control n m (g.subst σ)).2 hm hft

theorem msrMDfn_props : ∀ f ∈ thy.sig.symbols, msrClean (MD.fn f) ∧ msrNoFr (MD.fn f) ∧ msrDepends (MD.fn f) := by
  intro f hf
  have hv (ts : List Nat) : ∀ t ∈ Term.argSubTerms (ts.map fun i => MD.x i), !t.isFreshName := by
    induction ts with
    | nil => simp [Term.argSubTerms]
    | cons i ts ih => simpa [MD.x, Term.argSubTerms, Term.subTerms, Term.isFreshName, or_imp, forall_and] using ih
  refine ⟨?_, ?_, ?_⟩
  · simp [MD.fn, MD.args, kFact, msrClean, Fact.subTerms, Term.argSubTerms, Term.subTerms, Term.isFreshName, or_imp, forall_and, MD.x]
    simpa [MD.x, Term.isFreshName] using hv (List.range f.arity)
  · simp [MD.fn, kFact, msrNoFr]
  · intro σ τ hσ hτ hpub hp
    simp [MD.fn, MD.args, kFact, msrSame] at hp ⊢
    apply msrCong hσ.2 hτ.2
    · simp [msrMsg, Term.wellSorted, MD.x, hf]
    · simpa using hp

abbrev wN (s : String) : Term := .const (.fresh s)
abbrev wP (s : String) : Term := .const (.pub s)
abbrev wPair := msrPair
abbrev wPk (a : Term) : Term := .app ⟨"pk",1⟩ [a]
abbrev wKdf (a : Term) : Term := .app ⟨"kdf",1⟩ [a]
abbrev wExp (a b : Term) : Term := .app ⟨"exp",2⟩ [a,b]
abbrev wG (a : Term) : Term := wExp (wP "g") a
abbrev wMul (a b : Term) : Term := .app ⟨"mult",2⟩ [a,b]
abbrev wSign (a b : Term) : Term := .app ⟨"sign",2⟩ [a,b]
abbrev wVer (a b c : Term) : Term := .app ⟨"verify",3⟩ [a,b,c]
abbrev wTrue : Term := .app ⟨"true",0⟩ []
abbrev wAE (a b c d e : Term) : Term := .app ⟨"APKE_Enc",5⟩ [a,b,c,d,e]
abbrev wPE (a b : Term) : Term := .app ⟨"PKE_Enc",2⟩ [a,b]
abbrev wF (s : String) (l : List Term) (p : Bool := false) : Fact := ⟨⟨s,p,l.length⟩,l⟩
abbrev wOut (a : Term) := wF "Out" [a]
abbrev wIn (a : Term) := wF "In" [a]
abbrev wA (s : String) := wF s []
abbrev wPre := wA "PrePQAttack"
abbrev wH (a : Term) := wF "Honest" [a]
abbrev wE (a b : Term) := wF "Eq" [a,b]
abbrev wNR := wP "nr"
abbrev wJ := wP "j"
abbrev wNS := wN "ns"
abbrev wJS := wN "js"
abbrev wJF := wN "jf"
abbrev wJA := wN "ja"
abbrev wJE := wN "je"
abbrev wJEA := wN "jea"
abbrev wPass := wN "pass"
abbrev wSK (s : String) := wKdf (wPair (wP s) wPass)
abbrev wSF := wSK "fetch"
abbrev wSP := wSK "pke"
abbrev wSA := wSK "apke"
abbrev wInstance := wF "SecureDropInstance" [wNR] true
abbrev wNrSec := wF "LongTerm_Newsroom_Key" [wNR,wNS] true
abbrev wNrPub := wF "Public_Newsroom_Key" [wNR,wPk wNS] true
abbrev wST := wF "LongTerm_Source_Key" [wSF,wSP,wSA] true
abbrev wEnrolled := wF "Journalist_Enrolled" [wNR,wJ] true
abbrev wJST := wF "LongTerm_Journalist_SIG_Key" [wNR,wJ,wJS] true
abbrev wJFT := wF "LongTerm_Journalist_FETCHING_Key" [wJ,wJF] true
abbrev wJAT := wF "LongTerm_Journalist_APKE_Key" [wJ,wJA] true
abbrev wJET := wF "Journalist_Ephemeral_Key" [wJ,wJE,wJEA]
abbrev wSig1Text := wPair (wP "nr-sig") (wPk wJS)
abbrev wSig2Text := wPair (wP "j-sig-ltk") (wPair (wG wJF) (wPk wJA))
abbrev wSig3Text := wPair (wP "j-sig-eph") (wPair (wPk wJE) (wPk wJEA))
abbrev wSig1 := wSign wSig1Text wNS
abbrev wSig2 := wSign wSig2Text wJS
abbrev wSig3 := wSign wSig3Text wJS
abbrev wNP (t : Term) := wF "NonPQSecKey" [t] true
abbrev wAP (t : Term) := wF "APKE_MessageSpace" [t] true
abbrev wPP (t : Term) := wF "PKE_MessageSpace" [t] true
abbrev wFT (t : Term) := wF "FetchToken" [t]
abbrev wSub (id t : Term) := wF "Submission" [wNR,id,t] true
abbrev wT (name : String) (s t : Term) (p : Bool := false) := wF name [s,wNR,t] p
abbrev wSS (s : Term) := wF "SourceSession" [s]
abbrev wJSession (s : Term) := wF "JournalistSession" [s]
abbrev wSTp := wPair (wP "submission") (wPair (wG wSF) (wPair (wPk wSP) (wN "sm")))
abbrev wJTp := wPair (wP "submission") (wN "jm")
abbrev wSKey := wPair (wP "pk") (wPk wSA)
abbrev wJKey := wPair (wP "pk") (wPk wJA)
abbrev wSCT := wAE wSA (wPk wJEA) wSTp wNR (wG wJF)
abbrev wJCT := wAE wJA (wPk wSA) wJTp wNR (wG wSF)
abbrev wSPCT := wPE (wPk wJE) wSKey
abbrev wJPCT := wPE (wPk wSP) wJKey
abbrev wJR := wF "Journalist_Recv" [wJ,wPk wJEA,wG wSF,wPk wSP,wPk wSA]
abbrev wSendAction := wF "SourceSubmission" [wN "si",wG wSF,wPk wSA,wPk wJEA,wG wJF,wNR,wN "sm"]
abbrev wRecvAction := wF "Source_Received" [wPk wSA,wG wSF,wPk wJA,wNR,wN "jm"]
abbrev wJSendAction := wF "JournalistSubmission" [wN "ji",wPk wJA,wPk wJEA,wNR,wPk wSA,wG wSF,wN "jm"]
abbrev wV (v : String) (t : Term) : Var × Term := (⟨v,.msg⟩,t)
abbrev wVF (v : String) (t : String) : Var × Term := (⟨v,.fresh⟩,wN t)
abbrev wVP (v : String) (t : String) : Var × Term := (⟨v,.pub⟩,wP t)
abbrev wKeys : List (Var × Term) := [wV "s_fetching_sk" wSF,wV "s_pke_sk" wSP,wV "s_apke_sk" wSA]
abbrev wNr : List (Var × Term) := [wVP "NR" "nr",wV "nr_pk" (wPk wNS)]
abbrev wJName : List (Var × Term) := [wVP "J" "j"]
abbrev wSName : List (Var × Term) := [wVP "S" "s"]
abbrev wJKeys : List (Var × Term) := [wVF "j_sig_sk" "js",wVF "j_fetching_sk" "jf",wVF "j_apke_sk" "ja",wVF "j_epke_sk" "je",wVF "j_eapke_sk" "jea"]
structure WMove where
  r : Rule
  vals : List (Var × Term)
  pre : List Fact
  act : List Fact
  post : List Fact

def WMove.inst (m : WMove) : Rule := ⟨m.r.name,↑m.pre,↑m.act,↑m.post⟩
def WMove.ok (m : WMove) : Prop := m.r ∈ thy.protocol ∧ (Subst.ofList m.vals).valuation thy.sig ∧ m.inst.EqE thy.equations thy.sig (m.r.subst (Subst.ofList m.vals)) ∧ (∀ f ∈ m.post, f.symbol.name ≠ "Fr") ∧ m.inst.isGround
inductive WOp where
  | new (n : String)
  | step (m : WMove)
def WOp.act : WOp → List Fact
  | .new _ => []
  | .step m => m.act
def WMove.lin (m : WMove) := m.pre.filter (fun f => !f.symbol.persistent)
def WOp.next (S : List Fact) : WOp → List Fact
  | .new n => S ++ [frFact (wN n)]
  | .step m => S.diff m.lin ++ m.post
def WOp.names (ns : List Term) : WOp → List Term
  | .new n => wN n :: ns
  | .step _ => ns
inductive WGood : List Fact → List Term → List WOp → Prop
  | nil (S ns) : WGood S ns []
  | new {S ns ops} (n : String) : wN n ∉ ns → WGood (S ++ [frFact (wN n)]) (wN n :: ns) ops → WGood S ns (.new n :: ops)
  | step {S : List Fact} {ns ops} (m : WMove) : m.ok → (∀ f ∈ m.pre, f.symbol.persistent = true → f ∈ S) → ((S : Multiset Fact) = ↑m.lin + ↑(S.diff m.lin)) → WGood (S.diff m.lin ++ m.post) ns ops → WGood S ns (.step m :: ops)

abbrev wMove (r : Rule) (vs : List (Var × Term)) (p a c : List Fact) : WOp := .step ⟨r,vs,p,a,c⟩
abbrev wK := kFact
abbrev wPairK (a b : Term) := wMove (MD.fn ⟨"pair",2⟩) [wV "x.0" a,wV "x.1" b] [wK a,wK b] [] [wK (wPair a b)]
abbrev wProjK (b : Bool) (a c : Term) := wMove (MD.fn ⟨if b then "fst" else "snd",1⟩) [wV "x.0" (wPair a c)] [wK (wPair a c)] [] [wK (if b then a else c)]
abbrev wRead (a : Term) := wMove MD.out [wV "x.0" a] [wOut a] [] [wK a]
abbrev wTransmit (a : Term) := wMove MD.inn [wV "x.0" a] [wK a] [wK a] [wIn a]
abbrev wLtkTail := wPair (wSig1) wSig2
abbrev wBundleL := wPair (wPk wJS) (wPair (wG wJF) (wPair (wPk wJA) wLtkTail))
abbrev wBundleE := wPair (wPk wJE) (wPair (wPk wJEA) wSig3)
abbrev wSendTail := wPair wSig1 (wPair wSig2 wSig3)
abbrev wBundle := wPair (wPk wJS) (wPair (wG wJF) (wPair (wPk wJA) (wPair (wPk wJE) (wPair (wPk wJEA) wSendTail))))
abbrev wSigVals := [wV "j_sig_pk" (wPk wJS),wV "j_apke_pk" (wPk wJA),wV "sig_j_sig_pk" wSig1,wV "sig_j_ltk" wSig2]
abbrev wSigAct := [wE (wVer wSig1 wSig1Text (wPk wNS)) wTrue,wE (wVer wSig2 wSig2Text (wPk wJS)) wTrue]
abbrev wSubBits (a b k x : Term) := wPair a (wPair b (wPair (wExp (wG k) x) (wG x)))
def wInitial : List WOp := [
  .new "ns",
  wMove rule_Register_Newsroom_Key (wNr ++ [wVF "ltk" "ns"]) [frFact wNS]
    [wPre,wF "OnlyOnce" [wNR],wH (wPk wNS)] [wInstance,wNrSec,wNrPub,wOut (wPk wNS),wNP wNS],
  .new "pass",
  wMove rule_Register_Source_Passphrase [wVF "passphrase" "pass"] [frFact wPass]
    [wH (wG wSF),wH (wPk wSP),wH (wPk wSA),wF "Source" [wPk wSA],wPre]
    [wST,wF "Passphrase" [wPk wSA,wPass] true,wNP wSF,wNP wSP,wOut (wPair (wG wSF) (wPair (wPk wSP) (wPk wSA)))],
  .new "js", .new "jf", .new "ja",
  wMove rule_Journalist_Enrollment (wNr ++ wJName ++ wJKeys ++ [wVF "nr_sk" "ns"])
    [wNrSec,frFact wJS,frFact wJF,frFact wJA]
    [wH (wG wJF),wH (wPk wJS),wH (wPk wJA),wF "OnlyOnce" [wJ],wPre]
    [wOut wBundleL,wEnrolled,wJST,wJFT,wJAT,wNP wJS,wNP wJF],
  .new "je", .new "jea",
  wMove rule_Journalist_Register_Ephemeral_Key (wNr ++ wJName ++ wJKeys)
    [wJST,frFact wJE,frFact wJEA] [wH (wPk wJE),wH (wPk wJEA),wPre]
    [wOut wBundleE,wJET,wF "Journalist_Ephemeral_Key_Reveal" [wJ,wJE,wJEA] true,wNP wJE],
  wRead wBundleL, wRead wBundleE,
  wProjK true (wPk wJS) (wPair (wG wJF) (wPair (wPk wJA) wLtkTail)),
  wProjK false (wPk wJS) (wPair (wG wJF) (wPair (wPk wJA) wLtkTail)),
  wProjK true (wG wJF) (wPair (wPk wJA) wLtkTail),
  wProjK false (wG wJF) (wPair (wPk wJA) wLtkTail),
  wProjK true (wPk wJA) wLtkTail, wProjK false (wPk wJA) wLtkTail,
  wProjK true wSig1 wSig2, wProjK false wSig1 wSig2,
  wProjK true (wPk wJE) (wPair (wPk wJEA) wSig3),
  wProjK false (wPk wJE) (wPair (wPk wJEA) wSig3),
  wProjK true (wPk wJEA) wSig3, wProjK false (wPk wJEA) wSig3,
  wPairK wSig2 wSig3, wPairK wSig1 (wPair wSig2 wSig3),
  wPairK (wPk wJEA) wSendTail, wPairK (wPk wJE) (wPair (wPk wJEA) wSendTail),
  wPairK (wPk wJA) (wPair (wPk wJE) (wPair (wPk wJEA) wSendTail)),
  wPairK (wG wJF) (wPair (wPk wJA) (wPair (wPk wJE) (wPair (wPk wJEA) wSendTail))),
  wPairK (wPk wJS) (wPair (wG wJF) (wPair (wPk wJA) (wPair (wPk wJE) (wPair (wPk wJEA) wSendTail)))),
  wTransmit wBundle,
  .new "ss", .new "sx", .new "sm", .new "si",
  wMove rule_Source_Send (wKeys ++ wNr ++ wSigVals ++ [wV "k" wJF,wV "j_epke_pk" (wPk wJE),wV "j_eapke_pk" (wPk wJEA),wV "sig_j_eph" wSig3,wVF "sess" "ss",wVF "x" "sx",wVF "msg" "sm",wVF "id" "si"])
    [wST,wNrPub,wIn wBundle,frFact (wN "ss"),frFact (wN "sx"),frFact (wN "sm"),frFact (wN "si")]
    (wSigAct ++ [wE (wVer wSig3 wSig3Text (wPk wJS)) wTrue,wSendAction,wSS (wN "ss"),wPre])
    [wSub (wN "si") (wSubBits wSCT wSPCT wJF (wN "sx")),wFT (wN "si"),wAP wSTp,wPP wSKey,wNP (wN "sx")]]
abbrev wClient (ss : String) (t : Term) : List WOp := [
  wMove rule_ClientOut (wNr ++ [wVF "sess" ss,wV "msg" t]) [wT "Client_Out" (wN ss) t,wInstance] [] [wT "Client" (wN ss) t true],
  wMove rule_ClientToServer (wNr ++ [wVF "sess" ss,wV "msg" t]) [wT "Client" (wN ss) t true] [] [wT "Server_In" (wN ss) t]]
abbrev wServer (ss : String) (t : Term) : List WOp := [
  wMove rule_ServerOut (wNr ++ [wVF "sess" ss,wV "msg" t]) [wT "Server_Out" (wN ss) t,wInstance] [] [wT "Server" (wN ss) t true],
  wMove rule_ServerToClient (wNr ++ [wVF "sess" ss,wV "msg" t]) [wT "Server" (wN ss) t true] [] [wT "Client_In" (wN ss) t]]
abbrev wReq := wP "request"
abbrev wCh (x r k t : Term) := wPair (wG (wMul x r)) (msrSenc t (wKdf (wPair wNR (wExp (wG (wMul k x)) r))))
abbrev wChallenged (ss id : String) (t a b : Term) := wF "Challenged" [wNR,wN ss,wN id,t,a,b]
abbrev wChallenge (ss id x r ch : String) (k a b : Term) :=
  wMove rule_ServerChallenge (wNr ++ [wVF "sess" ss,wVF "id" id,wV "ct1" a,wV "ct2" b,wV "k2" (wMul k (wN x)),wV "k1" (wN x),wVF "r" r,wVF "chall" ch])
    [wT "Server_In" (wN ss) wReq,wSub (wN id) (wSubBits a b k (wN x)),frFact (wN r),frFact (wN ch)]
    [wPre] [wT "Server_Out" (wN ss) (wCh (wN x) (wN r) k (wN ch)),wChallenged ss id (wN ch) a b]
abbrev wSuccess (ss id ch : String) (a b : Term) :=
  wMove rule_ServerChallengeSuccess (wNr ++ [wVF "sess" ss,wVF "id" id,wVF "chall" ch,wV "ct1" a,wV "ct2" b])
    [wChallenged ss id (wN ch) a b,wFT (wN id),wT "Server_In" (wN ss) (wN ch)]
    [wF "Fetched" [wN id],wPre] [wT "Server_Out" (wN ss) (wPair a b)]
abbrev wADec (c pk sk info pt : Term) := wF "APKE_Dec" [c,pk,sk,wNR,info,pt]
abbrev wPDec (c sk pt : Term) := wF "PKE_Dec" [c,sk,pt]
def wJournal : List WOp := [
  .new "jr",
  wMove rule_Journalist_Query (wNr ++ wJName ++ [wVF "sess" "jr"]) [wEnrolled,frFact (wN "jr")]
    [wF "JournalistQuery" [wN "jr"],wJSession (wN "jr"),wPre]
    [wT "Client_Out" (wN "jr") wReq,wF "JournalistQueried" [wJ,wNR,wN "jr"]]] ++
  wClient "jr" wReq ++ [.new "sr", .new "sc",wChallenge "jr" "si" "sx" "sr" "sc" wJF wSCT wSPCT] ++
  wServer "jr" (wCh (wN "sx") (wN "sr") wJF (wN "sc")) ++ [
  wMove rule_Journalist_ChallengeResponse (wNr ++ wJName ++ wJKeys ++ [wVF "sess" "jr",wV "k" (wMul (wN "sx") (wN "sr")),wV "id" (wN "sc")])
    [wF "JournalistQueried" [wJ,wNR,wN "jr"],wJFT,wT "Client_In" (wN "jr") (wCh (wN "sx") (wN "sr") wJF (wN "sc"))]
    [wPre,wJSession (wN "jr")] [wT "Client_Out" (wN "jr") (wN "sc"),wF "JournalistResponded" [wJ,wNR,wN "jr"]]] ++
  wClient "jr" (wN "sc") ++ [wSuccess "jr" "si" "sc" wSCT wSPCT] ++ wServer "jr" (wPair wSCT wSPCT) ++ [
  wMove rule_Journalist_Recv (wNr ++ wJName ++ wJKeys ++ [wVF "sess" "jr",wV "ct1" wSCT,wV "ct2" wSPCT,wV "k" wSF,wV "s_pke_pk" (wPk wSP),wV "m" (wN "sm"),wV "s_apke_pk" (wPk wSA)])
    [wF "JournalistResponded" [wJ,wNR,wN "jr"],wJST,wJFT,wJET,wT "Client_In" (wN "jr") (wPair wSCT wSPCT),wAP wSTp,wPP wSKey]
    [wADec wSCT (wPk wSA) wJEA (wG wJF) wSTp,wPDec wSPCT wJE wSKey,wF "Journalist_Received" [wPk wJEA,wG wJF,wNR,wG wSF,wPk wSA,wN "sm"],wJSession (wN "jr"),wPre] [wJR],
  .new "jsess",.new "jm",.new "jx",.new "ji",
  wMove rule_Journalist_Send (wNr ++ wJName ++ wJKeys ++ [wVF "sess" "jsess",wVF "msg" "jm",wVF "x" "jx",wVF "id" "ji",wV "j_eapke_pk" (wPk wJEA),wV "s_fetching_pk" (wG wSF),wV "s_pke_pk" (wPk wSP),wV "s_apke_pk" (wPk wSA)])
    [wJR,wEnrolled,wJAT,wJST,wJFT,frFact (wN "jsess"),frFact (wN "jm"),frFact (wN "jx"),frFact (wN "ji")]
    [wJSendAction,wJSession (wN "jsess"),wPre]
    [wSub (wN "ji") (wSubBits wJCT wJPCT wSF (wN "jx")),wFT (wN "ji"),wAP wJTp,wPP wJKey,wNP (wN "jx")]]
def wSource : List WOp := [
  .new "srs",
  wMove rule_Source_Query (wKeys ++ wNr ++ wSName ++ [wVF "sess" "srs"]) [wST,wNrPub,frFact (wN "srs")]
    [wPre,wSS (wN "srs")] [wT "Client_Out" (wN "srs") wReq,wF "SourceQueried" [wP "s",wNR,wN "srs",wSF]]] ++
  wClient "srs" wReq ++ [.new "jrr", .new "jc",wChallenge "srs" "ji" "jx" "jrr" "jc" wSF wJCT wJPCT] ++
  wServer "srs" (wCh (wN "jx") (wN "jrr") wSF (wN "jc")) ++ [
  wMove rule_Source_ChallengeResponse (wKeys ++ wNr ++ wSName ++ [wVF "sess" "srs",wV "k" (wMul (wN "jx") (wN "jrr")),wV "id" (wN "jc")])
    [wF "SourceQueried" [wP "s",wNR,wN "srs",wSF],wT "Client_In" (wN "srs") (wCh (wN "jx") (wN "jrr") wSF (wN "jc"))]
    [wPre,wSS (wN "srs")] [wT "Client_Out" (wN "srs") (wN "jc"),wF "SourceResponded" [wP "s",wNR,wN "srs"]]] ++
  wClient "srs" (wN "jc") ++ [wSuccess "srs" "ji" "jc" wJCT wJPCT] ++ wServer "srs" (wPair wJCT wJPCT) ++ [wTransmit wBundleL,
  wMove rule_Source_Recv (wKeys ++ wNr ++ wSName ++ wSigVals ++ [wVF "sess" "srs",wV "ct1" wJCT,wV "ct2" wJPCT,wV "j_fetching_pk" (wG wJF),wV "m" (wN "jm")])
    [wF "SourceResponded" [wP "s",wNR,wN "srs"],wT "Client_In" (wN "srs") (wPair wJCT wJPCT),wIn wBundleL,wAP wJTp,wPP wJKey,wST,wNrPub]
    ([wADec wJCT (wPk wJA) wSA (wG wSF) wJTp,wPDec wJPCT wSP wJKey] ++ wSigAct ++ [wRecvAction,wPre,wSS (wN "srs")]) []]
def wOps := wInitial ++ wJournal ++ wSource
def wTrace := wOps.map WOp.act

theorem wGood_run : ∀ {S tr ns ops}, WGood S ns ops → Run thy.equations thy.sig thy.protocol S tr ns → ∃ S' ns', Run thy.equations thy.sig thy.protocol S' (tr ++ ops.map WOp.act) ns' := by
  intro S tr ns ops h
  induction h generalizing tr with
  | nil S ns => intro hr; exact ⟨S,ns,by simpa using hr⟩
  | new n hn h ih =>
    intro hr
    simpa [WOp.act, List.append_assoc] using ih (hr.freshValue n hn)
  | @step S ns ops m hok hp hs h ih =>
    intro hr
    obtain ⟨hm,hv,he,hf,hg⟩ := hok
    have hs' : lfacts m.inst.prems = (m.lin : Multiset Fact) := rfl
    have hstep := Run.step_modE (S' := S.diff m.lin ++ m.post) m.r (Subst.ofList m.vals) m.inst (S.diff m.lin) hr hm hv he (hs' ▸ hs) hp (rfl : m.inst.acts = ↑m.act) rfl (by simpa [WMove.inst] using hf) hg
    simpa [WOp.act, List.append_assoc] using ih hstep

def WOp.patch : WOp → WOp
  | .new n => .new n
  | .step m => .step {m with vals := wVP "Server" "nr" :: m.vals}
def wProg := wOps.map WOp.patch
abbrev weq := EqE thy.equations thy.sig

theorem wExpMsg : ∀ {a b}, msrMsg a → msrMsg b → msrMsg (wExp a b) := by
  intro a b ha hb; simpa [msrMsg,Term.wellSorted,thy] using And.intro ha hb

theorem wMulMsg : ∀ {a b}, msrMsg a → msrMsg b → msrMsg (wMul a b) := by
  intro a b ha hb; simpa [msrMsg,Term.wellSorted,thy] using And.intro ha hb

theorem wConstMsg : (∀ s, msrMsg (wP s)) ∧ (∀ s, msrMsg (wN s)) := by
  exact ⟨fun _ => ⟨rfl,by simp⟩,fun _ => ⟨rfl,by simp⟩⟩

theorem wMulAxComm : ∀ {a b}, msrMsg a → msrMsg b → weq (wMul a b) (wMul b a) := by
  intro a b ha hb
  let l := [wV "x.1" a,wV "x.2" b]
  have hs : (Subst.ofList l).wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa [l,msrMsg,and_comm] using And.intro ha hb)
  exact EqE.ax ⟨wMul (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩), wMul (.var ⟨"x.2",.msg⟩) (.var ⟨"x.1",.msg⟩)⟩ _ (by simp [thy]) (by simp [thy,Equation.wellSorted,Term.wellSorted]) hs

theorem wMulAxAssoc : ∀ {a b c}, msrMsg a → msrMsg b → msrMsg c → weq (wMul (wMul a b) c) (wMul a (wMul b c)) := by
  intro a b c ha hb hc
  let l := [wV "x.1" a,wV "x.2" b,wV "x.3" c]
  have hs : (Subst.ofList l).wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa [l,msrMsg,and_comm] using And.intro ha (And.intro hb hc))
  exact EqE.ax ⟨wMul (wMul (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)) (.var ⟨"x.3",.msg⟩), wMul (.var ⟨"x.1",.msg⟩) (wMul (.var ⟨"x.2",.msg⟩) (.var ⟨"x.3",.msg⟩))⟩ _ (by simp [thy]) (by simp [thy,Equation.wellSorted,Term.wellSorted]) hs

theorem wExpAx : ∀ {g a b}, msrMsg g → msrMsg a → msrMsg b → weq (wExp (wExp g a) b) (wExp g (wMul a b)) := by
  intro g a b hg ha hb
  let l := [wV "x.1" g,wV "x.2" a,wV "x.3" b]
  have hs : (Subst.ofList l).wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa [l,msrMsg,and_comm] using And.intro hg (And.intro ha hb))
  exact EqE.ax ⟨wExp (wExp (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)) (.var ⟨"x.3",.msg⟩), wExp (.var ⟨"x.1",.msg⟩) (wMul (.var ⟨"x.2",.msg⟩) (.var ⟨"x.3",.msg⟩))⟩ _ (by simp [thy]) (by simp [thy,Equation.wellSorted,Term.wellSorted]) hs

noncomputable def wOnlyMsg : Term → Prop :=
  Term.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop)
    (fun _ => True) (fun v => v.sort = .msg) (fun _ _ p => p) True (fun _ _ p q => p ∧ q)
def WSetoid : Setoid {t : Term // msrMsg t} where
  r a b := weq a.1 b.1
  iseqv := ⟨fun _ => .refl _, fun h => h.symm, fun h k => h.trans k⟩
abbrev WQ := Quotient WSetoid
abbrev wClass (t : Term) (h : msrMsg t) : WQ := Quotient.mk WSetoid ⟨t,h⟩
noncomputable def wQapp (f : FunctionSymbol) (l : List WQ) : WQ := by
  classical
  exact if h : msrMsg (.app f (l.map (fun q => q.out.1))) then wClass _ h else wClass (wP "") ⟨rfl,by simp⟩
noncomputable def wQconst (c : Const) : WQ := by
  classical
  exact if h : msrMsg (.const c) then wClass _ h else wClass (wP "") ⟨rfl,by simp⟩
noncomputable def wTracked (target : WQ) : Model := by
  classical
  exact {
    V := WQ × (Nat → Bool)
    const := fun c => (wQconst c,fun _ => false)
    fn := fun f l => (wQapp f (l.map Prod.fst), match f.name,l with
      | "pair", [a,b] => msrPairVal a.2 b.2
      | "fst", [a] => fun i => a.2 (2*i)
      | "snd", [a] => fun i => a.2 (2*i+1)
      | "mult", [a,b] => fun i => a.2 i ^^ b.2 i
      | "inv", [a] => a.2
      | "exp", [a,_] => a.2
      | "senc", [a,_] => a.2
      | "sdec", [a,_] => a.2
      | "pk", [a] => fun _ => decide (a.1 = target)
      | "APKE_Enc", [_,_,a,b,_] => msrPairVal a.2 b.2
      | "APKE_Dec_Adversary", [a,_] => fun i => a.2 (2*i)
      | "APKE_AD", [a] => fun i => a.2 (2*i+1)
      | "PKE_Enc", [_,a] => a.2
      | "PKE_Dec_Adversary", [a,_] => a.2
      | _, _ => fun _ => false) }
noncomputable def wQsubst (ρ : Var → WQ) : Subst :=
  fun v => if v.sort = .msg then (ρ v).out.1 else v.sort.default

theorem wExpCong : ∀ {a b c d}, msrMsg a → msrMsg b → msrMsg c → msrMsg d → weq a c → weq b d → weq (wExp a b) (wExp c d) := by
  intro a b c d ha hb hc hd h1 h2; exact EqE.app _ (.cons h1 (.cons h2 .nil)) (wExpMsg ha hb).2 (wExpMsg hc hd).2

theorem wMulCong : ∀ {a b c d}, msrMsg a → msrMsg b → msrMsg c → msrMsg d → weq a c → weq b d → weq (wMul a b) (wMul c d) := by
  intro a b c d ha hb hc hd h1 h2; exact EqE.app _ (.cons h1 (.cons h2 .nil)) (wMulMsg ha hb).2 (wMulMsg hc hd).2

theorem wQapp_eq : ∀ (f : FunctionSymbol) (ts : List Term) (cs : List WQ) (h : msrMsg (.app f ts)), List.Forall₂ (fun t q => ∃ ht : msrMsg t, wClass t ht = q) ts cs → wQapp f cs = wClass (.app f ts) h := by
  intro f ts cs h he
  have haux : List.Forall₂ weq (cs.map (fun q => q.out.1)) ts ∧ cs.length = ts.length := by
    clear h
    induction he with
    | nil => exact ⟨.nil,rfl⟩
    | @cons t q ts cs h0 hrest ih =>
      obtain ⟨ht,hq⟩ := h0
      refine ⟨.cons ?_ ih.1,by simpa using ih.2⟩
      exact Quotient.exact ((Quotient.out_eq q).trans hq.symm)
  have hf := (Term.wellSorted_app _ _ _).1 h.2
  have hw : msrMsg (.app f (cs.map (fun q => q.out.1))) := by
    refine ⟨rfl, (Term.wellSorted_app _ _ _).2 ⟨hf.1, by simpa [haux.2] using hf.2.1, ?_⟩⟩
    intro u hu; obtain ⟨q,_,rfl⟩ := List.mem_map.1 hu; exact q.out.2
  unfold wQapp
  rw [dif_pos hw]
  exact Quotient.sound (EqE.app _ haux.1 hw.2 h.2)

theorem wQsubst_sorted : ∀ ρ : Var → WQ, (wQsubst ρ).wellSorted thy.sig := by
  intro ρ v; unfold wQsubst; split
  · rename_i he; exact ⟨(ρ v).out.2.2, he.symm ▸ (ρ v).out.2.1⟩
  · exact ⟨TSort.default_wellSorted _ _,TSort.default_sort _⟩

theorem wExpRotate : ∀ {k x r}, msrMsg k → msrMsg x → msrMsg r → weq (wExp (wG (wMul k x)) r) (wExp (wG (wMul x r)) k) := by
  intro k x r hk hx hr
  have hg := wConstMsg.1 "g"
  have h1 := wExpAx hg (wMulMsg hk hx) hr
  have h2 := wExpAx hg (wMulMsg hx hr) hk
  have ha := wMulAxAssoc hk hx hr
  have hb := wMulAxComm hk (wMulMsg hx hr)
  exact h1.trans ((wExpCong hg (wMulMsg (wMulMsg hk hx) hr) hg (wMulMsg (wMulMsg hx hr) hk) (.refl _) (ha.trans hb)).trans h2.symm)

theorem wGround_subst_id : ∀ t : Term, t.isGround = true → ∀ σ : Subst, t.subst σ = t := by
  intro t
  refine Term.rec (motive_1 := fun t => t.isGround = true → ∀ σ : Subst, t.subst σ = t) (motive_2 := fun ts => Term.isGroundList ts = true → ∀ σ : Subst, Term.substList σ ts = ts) ?_ ?_ ?_ ?_ ?_ t
  · intros; rfl
  · simp
  · intro f ts ih h σ; exact congrArg (Term.app f) (ih h σ)
  · intros; rfl
  · intro a as ih ihs h σ
    change (a.isGround && Term.isGroundList as) = true at h
    rw [Bool.and_eq_true] at h
    change a.subst σ :: Term.substList σ as = a :: as
    rw [ih h.1 σ,ihs h.2 σ]

theorem wGround_only : ∀ t : Term, t.isGround = true → wOnlyMsg t := by
  intro t
  refine Term.rec (motive_1 := fun t => t.isGround = true → wOnlyMsg t) (motive_2 := fun ts => Term.isGroundList ts = true → wOnlyMsg (.app ⟨"",0⟩ ts)) ?_ ?_ ?_ ?_ ?_ t
  · intros; trivial
  · simp
  · intro f ts ih h; exact ih h
  · intros; trivial
  · intro a as ih ihs h
    change (a.isGround && Term.isGroundList as) = true at h
    rw [Bool.and_eq_true] at h
    exact ⟨ih h.1,ihs h.2⟩

theorem wQeval : ∀ (target : WQ) (ρ : Var → (wTracked target).V) (t : Term) (h : msrMsg t), wOnlyMsg t → ((wTracked target).eval ρ t).1 = wClass (t.subst (wQsubst (fun v => (ρ v).1))) (msrMsg_subst (wQsubst_sorted _) t h) := by
  intro target ρ t
  let σ := wQsubst (fun v => (ρ v).1)
  let ev : Term → WQ × (Nat → Bool) := (wTracked target).eval ρ
  refine Term.rec (motive_1 := fun t => ∀ h : msrMsg t, wOnlyMsg t → (ev t).1 = wClass (t.subst σ) (msrMsg_subst (wQsubst_sorted _) t h)) (motive_2 := fun ts => wOnlyMsg (.app ⟨"",0⟩ ts) → (∀ a ∈ ts, msrMsg a) → List.Forall₂ (fun (t : Term) (q : WQ) => ∃ ht : msrMsg t, wClass t ht = q) (ts.map (Term.subst σ)) (ts.map (fun t => (ev t).1))) ?_ ?_ ?_ ?_ ?_ t
  · intro c h _
    change wQconst c = wClass (.const c) h
    simp [wQconst,h]
  · intro v h hv
    change v.sort = .msg at hv
    change (ρ v).1 = wClass (σ v) _
    simp only [σ,wQsubst,hv,if_true]
    exact (Quotient.out_eq (ρ v).1).symm
  · intro f ts ih h hv
    have he : ev (.app f ts) = (wTracked target).fn f (ts.map ev) := Model.eval_app _ _ _ _
    rw [he]
    simp only [Term.subst_app']
    change wQapp f ((ts.map ev).map Prod.fst) = wClass (.app f (ts.map (Term.subst σ))) _
    rw [List.map_map]
    exact wQapp_eq _ _ _ _ (ih hv ((Term.wellSorted_app _ _ _).1 h.2).2.2)
  · intro _ _; exact .nil
  · intro a as ih ihs hv hw
    change wOnlyMsg a ∧ wOnlyMsg (.app ⟨"",0⟩ as) at hv
    exact .cons ⟨msrMsg_subst (wQsubst_sorted _) a (hw _ (by simp)), (ih (hw _ (by simp)) hv.1).symm⟩ (ihs hv.2 (fun t ht => hw t (by simp [ht])))

def wPubModel : Model := {msrModel "" with const := fun c _ => c == .pub "nr"}
def wAt (f : Fact) (i : String) (θ : Valuation thy.sig) := (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ
abbrev wVar (s : String) : Term := .var ⟨s,.msg⟩
def wNamed (s : String) : List Fact := (wTrace.flatten).filter (fun f => f.symbol.name == s)
def wNamedAt (s : String) : List (Nat × Fact) := (wTrace.zipIdx).flatMap (fun (a,n) => (a.filter (fun f => f.symbol.name == s)).map (fun f => (n,f)))

theorem wPub_sat : wPubModel.Satisfies thy.equations := by
  intro e he ρ
  have hh := msrModel_sat "" e he ρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hh

theorem wTracked_sat : ∀ target, (wTracked target).Satisfies thy.equations := by
  intro target e he ρ
  apply Prod.ext
  · have hw : e.wellSorted thy.sig := by
      simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Equation.wellSorted,thy,Term.wellSorted]
    have hd : msrMsg e.lhs ∧ msrMsg e.rhs ∧ wOnlyMsg e.lhs ∧ wOnlyMsg e.rhs := by
      simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨⟨rfl,hw.1⟩,⟨rfl,hw.2.1⟩,by repeat constructor,by repeat constructor⟩
    rw [wQeval _ _ _ hd.1 hd.2.2.1,wQeval _ _ _ hd.2.1 hd.2.2.2]
    exact Quotient.sound (EqE.ax e _ he hw (wQsubst_sorted _))
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    have hl (p q : Nat → Bool) (i : Nat) : msrPairVal p q (2*i) = p i := by
      have h : (2*i)%2 = 0 ∧ (2*i)/2 = i := by omega
      simp [msrPairVal,h.1,h.2]
    have hr (p q : Nat → Bool) (i : Nat) : msrPairVal p q (2*i+1) = q i := by
      have h : (2*i+1)%2 ≠ 0 ∧ (2*i+1)/2 = i := by omega
      simp [msrPairVal,h.1,h.2]
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> funext i <;> try rfl
    all_goals first | apply hl | apply hr | apply Bool.xor_comm | apply Bool.xor_assoc | apply Bool.xor_false | apply Bool.xor_self

theorem wAt_intro : ∀ f i (θ : Valuation thy.sig) (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp (n+1) → (∃ l, wTrace[n]? = some l ∧ g ∈ l) → Fact.EqE thy.equations thy.sig (f.subst θ.1) g → wAt f i θ := by
  intro f i θ n g ht h he
  obtain ⟨l,hl,hg⟩ := h
  exact (Formula.sat_act _ _ _ _ _ _).2 ⟨n,ht,l,hl,g,hg,he⟩

theorem wPk_cancel : ∀ {a b}, msrMsg a → msrMsg b → a.isGround = true → b.isGround = true → weq (wPk a) (wPk b) → weq a b := by
  classical
  intro a b ha hb hga hgb he
  let c := wClass a ha
  let ρ : Var → (wTracked c).V := fun _ => (c,fun _ => false)
  have ha' := wQeval c ρ a ha (wGround_only a hga)
  have hb' := wQeval c ρ b hb (wGround_only b hgb)
  simp only [wGround_subst_id a hga] at ha'
  simp only [wGround_subst_id b hgb] at hb'
  have hv := congrFun (congrArg (fun z : WQ × (Nat → Bool) => z.2) (Model.eval_sound (wTracked_sat c) ρ he)) 0
  simp only [Model.eval_app, List.map_cons, List.map_nil] at hv
  change decide (((wTracked c).eval ρ a).1 = c) = decide (((wTracked c).eval ρ b).1 = c) at hv
  rw [ha',hb'] at hv
  have hb'' : wClass b hb = c := of_decide_eq_true (hv.symm.trans (decide_eq_true rfl))
  exact (Quotient.exact hb'').symm

abbrev wAD (c k : Term) : Term := .app ⟨"APKE_Dec_Adversary",2⟩ [c,k]
abbrev wPD (c k : Term) : Term := .app ⟨"PKE_Dec_Adversary",2⟩ [c,k]
abbrev wA1 := wADec wSCT (wPk wSA) wJEA (wG wJF) wSTp
abbrev wA2 := wADec wJCT (wPk wJA) wSA (wG wSF) wJTp
abbrev wP1 := wPDec wSPCT wJE wSKey
abbrev wP2 := wPDec wJPCT wSP wJKey
abbrev wBot : Term := .app ⟨"bot",0⟩ []
abbrev wAEqRow (l : List Term) (a b p d i : Term) := List.Forall₂ weq l [wAE a (wPk b) p d i,wPk a,b,d,i,p]
abbrev wPEqRow (l : List Term) (b p : Term) := List.Forall₂ weq l [wPE (wPk b) p,b,p]
def wATable (l : List Term) : Prop := wAEqRow l wSA wJEA wSTp wNR (wG wJF) ∨ wAEqRow l wJA wSA wJTp wNR (wG wSF)
def wPTable (l : List Term) : Prop := wPEqRow l wJE wSKey ∨ wPEqRow l wSP wJKey

theorem wTrace_patch : wProg.map WOp.act = wTrace := by
  rfl

theorem wSeparations : (¬ weq wSCT wJCT) ∧ (¬ weq wSPCT wJPCT) ∧ (¬ weq wNR wJ) := by
  refine ⟨?_,?_,?_⟩ <;> intro he
  · have hh := congrFun (Model.eval_sound (msrModel_sat "jm") (fun _ _ => false) he) 2
    change false = true at hh
    contradiction
  · have hh := congrFun (Model.eval_sound (msrModel_sat "ja") (fun _ _ => false) he) 1
    change false = true at hh
    contradiction
  · have hh := congrFun (Model.eval_sound wPub_sat (fun _ _ => false) he) 0
    change true = false at hh
    contradiction

theorem wVerifyAx : ∀ {a b}, msrMsg a → msrMsg b → weq (wVer (wSign a b) a (wPk b)) wTrue := by
  intro a b ha hb
  let l := [wV "x.1" a,wV "x.2" b]
  have hs : (Subst.ofList l).wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa [l,msrMsg,and_comm] using And.intro ha hb)
  exact EqE.ax ⟨wVer (wSign (wVar "x.1") (wVar "x.2")) (wVar "x.1") (wPk (wVar "x.2")), wTrue⟩ _ (by simp [thy]) (by simp [thy,Equation.wellSorted,Term.wellSorted]) hs

theorem wAt_named : ∀ f i (θ : Valuation thy.sig), wAt f i θ → ∃ (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp (n+1) ∧ (n,g) ∈ wNamedAt f.symbol.name ∧ Fact.EqE thy.equations thy.sig (f.subst θ.1) g := by
  intro f i θ h
  obtain ⟨n,ht,acts,hn,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
  refine ⟨n,g,ht,?_,he⟩
  unfold wNamedAt
  refine List.mem_flatMap.2 ⟨(acts,n),?_,List.mem_map.2 ⟨g,?_,rfl⟩⟩
  · obtain ⟨hbound,hact⟩ := List.getElem?_eq_some_iff.1 hn
    exact List.mem_iff_getElem.2 ⟨n,by simpa using hbound,by rw [List.getElem_zipIdx,hact,Nat.zero_add]⟩
  · exact List.mem_filter.2 ⟨hg, by simpa only [beq_iff_eq,Fact.subst_symbol] using (congrArg FactSymbol.name he.1).symm⟩

theorem wAt_args : ∀ (s : String) (l : List Term) i (θ : Valuation thy.sig), wAt (wF s l) i θ → ∃ (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp (n+1) ∧ (n,g) ∈ wNamedAt s ∧ List.Forall₂ weq (l.map (Term.subst θ.1)) g.args := by
  intro s l i θ h
  obtain ⟨n,g,ht,hm,he⟩ := wAt_named _ _ _ h
  exact ⟨n,g,ht,hm,he.2⟩

theorem wPDAx : ∀ {b p}, msrMsg b → msrMsg p → weq (wPD (wPE (wPk b) p) b) p := by
  intro b p hb hp
  let l := [wV "skR" b,wV "m" p]
  have hs : (Subst.ofList l).wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa [l,msrMsg,and_comm] using And.intro hb hp)
  exact EqE.ax ⟨wPD (wPE (wPk (wVar "skR")) (wVar "m")) (wVar "skR"),wVar "m"⟩ _ (by simp [thy]) (by simp [thy,Equation.wellSorted,Term.wellSorted]) hs

theorem wADAx : ∀ {a b p d i}, msrMsg a → msrMsg b → msrMsg p → msrMsg d → msrMsg i → weq (wAD (wAE a (wPk b) p d i) b) p := by
  intro a b p d i ha hb hp hd hi
  let l := [wV "skS" a,wV "skR" b,wV "m" p,wV "ad" d,wV "info" i]
  have hs : (Subst.ofList l).wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa [l,msrMsg,and_comm] using And.intro ha (And.intro hb (And.intro hp (And.intro hd hi))))
  exact EqE.ax ⟨wAD (wAE (wVar "skS") (wPk (wVar "skR")) (wVar "m") (wVar "ad") (wVar "info")) (wVar "skR"),wVar "m"⟩ _ (by simp [thy]) (by simp [thy,Equation.wellSorted,Term.wellSorted]) hs

theorem wDom_msg : ∀ u : Dom thy.sig .msg, msrMsg u.1 ∧ u.1.isGround = true := by
  intro u; exact ⟨⟨u.2.1.1,u.2.2⟩,u.2.1.2⟩

theorem wFstEq : ∀ {a b}, msrMsg a → msrMsg b → weq a (msrProj true (wPair a b)) := by
  intro a b ha hb; exact (msrProj_ax true ha hb).symm

theorem wPK_table : ∀ l i (θ : Valuation thy.sig), wAt (wF "PKE_Dec" l) i θ → wPTable (l.map (Term.subst θ.1)) := by
  intro l i θ h
  obtain ⟨n,g,_,hm,he⟩ := wAt_args _ _ _ _ h
  change (n,g) ∈ [(53,wP1),(75,wP2)] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl he
  · exact .inr he

theorem wAP_table : ∀ l i (θ : Valuation thy.sig), wAt (wF "APKE_Dec" l) i θ → wATable (l.map (Term.subst θ.1)) := by
  intro l i θ h
  obtain ⟨n,g,_,hm,he⟩ := wAt_args _ _ _ _ h
  change (n,g) ∈ [(53,wA1),(75,wA2)] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl he
  · exact .inr he

theorem wSndEq : ∀ {a b}, msrMsg a → msrMsg b → weq b (msrProj false (wPair a b)) := by
  intro a b ha hb; exact (msrProj_ax false ha hb).symm

theorem wBinaryCong : ∀ (s : String) {a b c d}, ⟨s,2⟩ ∈ thy.sig.symbols → msrMsg a → msrMsg b → msrMsg c → msrMsg d → weq a c → weq b d → weq (.app ⟨s,2⟩ [a,b]) (.app ⟨s,2⟩ [c,d]) := by
  intro s a b c d hs ha hb hc hd h1 h2
  apply EqE.app _ (.cons h1 (.cons h2 .nil)) <;> simp [Term.wellSorted,hs,ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]

theorem wTable_consistency : (∀ c a b d i p q, wATable [c,a,b,d,i,p] → wATable [c,a,b,d,i,q] → weq p q) ∧ (∀ c b p q, wPTable [c,b,p] → wPTable [c,b,q] → weq p q) := by
  constructor
  · intro c a b d i p q h1 h2
    simp only [wATable,Forall2.cons_iff,Forall2.nil_iff,and_true] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h1.2.2.2.2.2.trans h2.2.2.2.2.2.symm
    · exact (wSeparations.1 (h1.1.symm.trans h2.1)).elim
    · exact (wSeparations.1 (h2.1.symm.trans h1.1)).elim
    · exact h1.2.2.2.2.2.trans h2.2.2.2.2.2.symm
  · intro c b p q h1 h2
    simp only [wPTable,Forall2.cons_iff,Forall2.nil_iff,and_true] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact h1.2.2.trans h2.2.2.symm
    · exact (wSeparations.2.1 (h1.1.symm.trans h2.1)).elim
    · exact (wSeparations.2.1 (h2.1.symm.trans h1.1)).elim
    · exact h1.2.2.trans h2.2.2.symm

theorem wCipher_pkmsg : (∀ {a}, msrMsg a → msrMsg (wPk a)) ∧ (∀ {a b p d i}, msrMsg a → msrMsg b → msrMsg p → msrMsg d → msrMsg i → msrMsg (wAE a b p d i)) ∧ (∀ {b p}, msrMsg b → msrMsg p → msrMsg (wPE b p)) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha; simpa [msrMsg,Term.wellSorted,thy] using ha
  · intro a b p d i ha hb hp hd hi; simpa [msrMsg,Term.wellSorted,thy] using And.intro ha (And.intro hb (And.intro hp (And.intro hd hi)))
  · intro b p hb hp; simpa [msrMsg,Term.wellSorted,thy] using And.intro hb hp

theorem wRest_miscA : restriction_PQAttacker.holds thy.equations thy.sig (Trace.ofLists wTrace) ∧ restriction_SubmissionAccessTime.holds thy.equations thy.sig (Trace.ofLists wTrace) := by
  constructor
  · intro θ t u h
    obtain ⟨n,g,_,hm,_⟩ := wAt_named _ _ _ h.1
    change (n,g) ∈ ([] : List (Nat × Fact)) at hm
    exact (List.not_mem_nil hm).elim
  · intro θ id t u h
    obtain ⟨n,g,_,hm,_⟩ := wAt_named _ _ _ h.1
    change (n,g) ∈ ([] : List (Nat × Fact)) at hm
    exact (List.not_mem_nil hm).elim

theorem wRest_consPK : restriction_PKE_Consistency.holds thy.equations thy.sig (Trace.ofLists wTrace) := by
  intro θ c b p q t u h
  have h1 := wPK_table [wVar "ct",wVar "skR",wVar "pt1"] "t1" _ h.1
  have h2 := wPK_table [wVar "ct",wVar "skR",wVar "pt2"] "t2" _ h.2
  change wPTable [c.1,b.1,p.1] at h1
  change wPTable [c.1,b.1,q.1] at h2
  exact wTable_consistency.2 _ _ _ _ h1 h2

theorem wRest_consAP : restriction_APKE_Consistency.holds thy.equations thy.sig (Trace.ofLists wTrace) := by
  intro θ c a b d i p q t u h
  have h1 := wAP_table [wVar "ct",wVar "pkS",wVar "skR",wVar "ad",wVar "info",wVar "pt1"] "t1" _ h.1
  have h2 := wAP_table [wVar "ct",wVar "pkS",wVar "skR",wVar "ad",wVar "info",wVar "pt2"] "t2" _ h.2
  change wATable [c.1,a.1,b.1,d.1,i.1,p.1] at h1
  change wATable [c.1,a.1,b.1,d.1,i.1,q.1] at h2
  exact wTable_consistency.1 _ _ _ _ _ _ _ h1 h2

theorem wRest_once : restriction_OnlyOnce.holds thy.equations thy.sig (Trace.ofLists wTrace) := by
  intro θ x i j h
  obtain ⟨n,g,ht,hm,he⟩ := wAt_args "OnlyOnce" [wVar "x"] "i" _ h.1
  obtain ⟨k,f,hu,hm',he'⟩ := wAt_args "OnlyOnce" [wVar "x"] "j" _ h.2
  change (n,g) ∈ [(1,wF "OnlyOnce" [wNR]),(7,wF "OnlyOnce" [wJ])] at hm
  change (k,f) ∈ [(1,wF "OnlyOnce" [wNR]),(7,wF "OnlyOnce" [wJ])] at hm'
  change List.Forall₂ weq [x.1] g.args at he
  change List.Forall₂ weq [x.1] f.args at he'
  simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hm hm'
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases hm' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (Valuation.time_of_eq ht).trans (Valuation.time_of_eq hu).symm
  · exact (wSeparations.2.2 ((Forall2.cons_iff _).1 he |>.1.symm.trans ((Forall2.cons_iff _).1 he').1)).elim
  · exact (wSeparations.2.2 ((Forall2.cons_iff _).1 he' |>.1.symm.trans ((Forall2.cons_iff _).1 he).1)).elim
  · exact (Valuation.time_of_eq ht).trans (Valuation.time_of_eq hu).symm

theorem wAP_correct_imp : ∀ {a b p d i m aa bb pp dd ii}, msrMsg a → msrMsg b → msrMsg p → msrMsg d → msrMsg i → msrMsg aa → msrMsg bb → msrMsg pp → msrMsg dd → msrMsg ii → wAEqRow [wAE a (wPk b) p d i,wPk a,b,d,i,m] aa bb pp dd ii → weq m p := by
  intro a b p d i m aa bb pp dd ii ha hb hp hd hi haa hbb hpp hdd hii he
  simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at he
  have hdec : weq (wAD (wAE a (wPk b) p d i) b) (wAD (wAE aa (wPk bb) pp dd ii) bb) :=
    wBinaryCong "APKE_Dec_Adversary" (by simp [thy]) (wCipher_pkmsg.2.1 ha (wCipher_pkmsg.1 hb) hp hd hi) hb (wCipher_pkmsg.2.1 haa (wCipher_pkmsg.1 hbb) hpp hdd hii) hbb he.1 he.2.2.1
  exact he.2.2.2.2.2.trans ((wADAx haa hbb hpp hdd hii).symm.trans (hdec.symm.trans (wADAx ha hb hp hd hi)))

theorem wAP_auth_imp : ∀ {c a b d i m aa bb pp dd ii}, msrMsg a → msrMsg b → msrMsg d → msrMsg i → msrMsg m → a.isGround = true → msrMsg aa → msrMsg bb → msrMsg pp → msrMsg dd → msrMsg ii → aa.isGround = true → wAEqRow [c,wPk a,b,d,i,m] aa bb pp dd ii → weq c (wAE a (wPk b) m d i) := by
  intro c a b d i m aa bb pp dd ii ha hb hd hi hm hga haa hbb hpp hdd hii hgaa he
  simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at he
  have hpk : weq (wPk b) (wPk bb) := EqE.app _ (.cons he.2.2.1 .nil) (wCipher_pkmsg.1 hb).2 (wCipher_pkmsg.1 hbb).2
  have hauth := wPk_cancel ha haa hga hgaa he.2.1
  have hc : weq (wAE a (wPk b) m d i) (wAE aa (wPk bb) pp dd ii) := EqE.app _ (.cons hauth (.cons hpk (.cons he.2.2.2.2.2 (.cons he.2.2.2.1 (.cons he.2.2.2.2.1 .nil))))) (wCipher_pkmsg.2.1 ha (wCipher_pkmsg.1 hb) hm hd hi).2 (wCipher_pkmsg.2.1 haa (wCipher_pkmsg.1 hbb) hpp hdd hii).2
  exact he.1.trans hc.symm

theorem wPK_correct_imp : ∀ {b p m bb pp}, msrMsg b → msrMsg p → msrMsg bb → msrMsg pp → wPEqRow [wPE (wPk b) p,b,m] bb pp → weq m p := by
  intro b p m bb pp hb hp hbb hpp he
  simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at he
  have hdec : weq (wPD (wPE (wPk b) p) b) (wPD (wPE (wPk bb) pp) bb) :=
    wBinaryCong "PKE_Dec_Adversary" (by simp [thy]) (wCipher_pkmsg.2.2 (wCipher_pkmsg.1 hb) hp) hb (wCipher_pkmsg.2.2 (wCipher_pkmsg.1 hbb) hpp) hbb he.1 he.2.1
  exact he.2.2.trans ((wPDAx hbb hpp).symm.trans (hdec.symm.trans (wPDAx hb hp)))

theorem wRest_eq : restriction_Eq.holds thy.equations thy.sig (Trace.ofLists wTrace) := by
  intro θ a b t h
  obtain ⟨n,g,_,hm,he⟩ := wAt_args "Eq" [wVar "t1",wVar "t2"] "x" _ h
  change (n,g) ∈ [(37,wE (wVer wSig1 wSig1Text (wPk wNS)) wTrue),(37,wE (wVer wSig2 wSig2Text (wPk wJS)) wTrue),(37,wE (wVer wSig3 wSig3Text (wPk wJS)) wTrue),(75,wE (wVer wSig1 wSig1Text (wPk wNS)) wTrue),(75,wE (wVer wSig2 wSig2Text (wPk wJS)) wTrue)] at hm
  simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    change List.Forall₂ weq [a.1,b.1] _ at he <;>
    simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at he <;>
    exact he.1.trans ((wVerifyAx (by simp [msrMsg,thy,Term.wellSorted,msrPair]) (by simp [msrMsg,thy,Term.wellSorted,msrPair])).trans he.2.symm)

theorem wSessions : (∀ (θ : Valuation thy.sig) i, wAt (wJSession (wVar "s")) i θ → weq (θ.1 ⟨"s",.msg⟩) (wN "jr") ∨ weq (θ.1 ⟨"s",.msg⟩) (wN "jsess")) ∧ (∀ (θ : Valuation thy.sig) i, wAt (wSS (wVar "s")) i θ → weq (θ.1 ⟨"s",.msg⟩) (wN "srs") ∨ weq (θ.1 ⟨"s",.msg⟩) (wN "ss")) := by
  constructor
  · intro θ i h
    obtain ⟨n,g,_,hm,he⟩ := wAt_args "JournalistSession" [wVar "s"] i θ h
    change (n,g) ∈ [(39,wJSession (wN "jr")),(47,wJSession (wN "jr")),(53,wJSession (wN "jr")),(58,wJSession (wN "jsess"))] at hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      first | exact Or.inl ((Forall2.cons_iff _).1 he).1 | exact Or.inr ((Forall2.cons_iff _).1 he).1
  · intro θ i h
    obtain ⟨n,g,_,hm,he⟩ := wAt_args "SourceSession" [wVar "s"] i θ h
    change (n,g) ∈ [(37,wSS (wN "ss")),(60,wSS (wN "srs")),(68,wSS (wN "srs")),(75,wSS (wN "srs"))] at hm
    simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at hm
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      first | exact Or.inl ((Forall2.cons_iff _).1 he).1 | exact Or.inr ((Forall2.cons_iff _).1 he).1

theorem wNoActivity : ∀ (θ : Valuation thy.sig) i, ¬ wAt (wA "AdversaryActivity") i θ := by
  intro θ i h
  obtain ⟨n,g,_,hm,_⟩ := wAt_named _ _ _ h
  change (n,g) ∈ ([] : List (Nat × Fact)) at hm
  exact List.not_mem_nil hm

def wTime (q : Rat) : Dom thy.sig .temp := ⟨tp q,⟨q,rfl⟩,by simp [tp]⟩
def wDom (t : Term) (h : msrMsg t) (hg : t.isGround = true) : Dom thy.sig .msg := ⟨t,⟨h.1,hg⟩,h.2⟩

theorem wRest_correctP : restriction_PKE_Correctness.holds thy.equations thy.sig (Trace.ofLists wTrace) := by
  intro θ p b m t₁ t₂ h
  have hh := wPK_table [wPE (wPk (wVar "skR")) (wVar "pt"),wVar "skR",wVar "mDec"] "t1" _ h.1
  change wPTable [wPE (wPk b.1) p.1,b.1,m.1] at hh
  rcases hh with h1 | h2
  · refine wPK_correct_imp (bb := wJE) (pp := wSKey) (wDom_msg b).1 (wDom_msg p).1 ?_ ?_ h1 <;> simp [msrMsg,thy,Term.wellSorted,msrPair]
  · refine wPK_correct_imp (bb := wSP) (pp := wJKey) (wDom_msg b).1 (wDom_msg p).1 ?_ ?_ h2 <;> simp [msrMsg,thy,Term.wellSorted,msrPair]

theorem wRest_correctA : restriction_APKE_Correctness.holds thy.equations thy.sig (Trace.ofLists wTrace) := by
  intro θ p a b d i m t₁ t₂ t₃ h
  have hh := wAP_table [wAE (wVar "skAuth") (wPk (wVar "skDec")) (wVar "pt") (wVar "ad") (wVar "info"),wPk (wVar "skAuth"),wVar "skDec",wVar "ad",wVar "info",wVar "mDec"] "t1" _ h.1.1
  change wATable [wAE a.1 (wPk b.1) p.1 d.1 i.1,wPk a.1,b.1,d.1,i.1,m.1] at hh
  rcases hh with h1 | h2
  · refine wAP_correct_imp (aa := wSA) (bb := wJEA) (pp := wSTp) (dd := wNR) (ii := wG wJF) (wDom_msg a).1 (wDom_msg b).1 (wDom_msg p).1 (wDom_msg d).1 (wDom_msg i).1 ?_ ?_ ?_ ?_ ?_ h1 <;> simp [msrMsg,thy,Term.wellSorted,msrPair]
  · refine wAP_correct_imp (aa := wJA) (bb := wSA) (pp := wJTp) (dd := wNR) (ii := wG wSF) (wDom_msg a).1 (wDom_msg b).1 (wDom_msg p).1 (wDom_msg d).1 (wDom_msg i).1 ?_ ?_ ?_ ?_ ?_ h2 <;> simp [msrMsg,thy,Term.wellSorted,msrPair]

theorem wRest_authA : restriction_APKE_OutsiderAuth2.holds thy.equations thy.sig (Trace.ofLists wTrace) := by
  intro θ c a b d i m t₁ t₂ t₃ h
  have hh := wAP_table [wVar "ct",wPk (wVar "skAuth"),wVar "skDec",wVar "ad",wVar "info",wVar "mDec"] "t1" _ h.1.1.1
  change wATable [c.1,wPk a.1,b.1,d.1,i.1,m.1] at hh
  rcases hh with h1 | h2
  · refine wAP_auth_imp (aa := wSA) (bb := wJEA) (pp := wSTp) (dd := wNR) (ii := wG wJF) (wDom_msg a).1 (wDom_msg b).1 (wDom_msg d).1 (wDom_msg i).1 (wDom_msg m).1 (wDom_msg a).2 ?_ ?_ ?_ ?_ ?_ (by decide) h1 <;> simp [msrMsg,thy,Term.wellSorted,msrPair]
  · refine wAP_auth_imp (aa := wJA) (bb := wSA) (pp := wJTp) (dd := wNR) (ii := wG wSF) (wDom_msg a).1 (wDom_msg b).1 (wDom_msg d).1 (wDom_msg i).1 (wDom_msg m).1 (wDom_msg a).2 ?_ ?_ ?_ ?_ ?_ (by decide) h2 <;> simp [msrMsg,thy,Term.wellSorted,msrPair]

abbrev asSK (n : String) (tag : String := "apke") := wKdf (wPair (wP tag) (wN n))
noncomputable def asModel (n : String) (seed : WQ) (qs : List WQ) : Model := by
  classical
  exact {
    V := WQ × (Nat → Bool)
    const := fun c => (wQconst c,fun _ => c == .fresh n)
    fn := fun f l => (wQapp f (l.map Prod.fst), match f.name,l with
      | "pair", [a,b] => msrPairVal a.2 b.2
      | "fst", [a] => fun i => a.2 (2*i)
      | "snd", [a] => fun i => a.2 (2*i+1)
      | "mult", [a,b] => fun i => a.2 i ^^ b.2 i
      | "inv", [a] => a.2
      | "exp", [a,_] => a.2
      | "senc", [a,_] => a.2
      | "sdec", [a,_] => a.2
      | "kdf", [a] => fun _ => decide (a.1 = seed)
      | "APKE_Enc", [_,_,a,b,_] => fun i => if i = 0 then decide (l.map Prod.fst = qs) else msrPairVal a.2 b.2 (i-1)
      | "APKE_Dec_Adversary", [a,_] => fun i => a.2 (2*i+1)
      | "APKE_AD", [a] => fun i => a.2 (2*i+2)
      | "PKE_Enc", [_,a] => a.2
      | "PKE_Dec_Adversary", [a,_] => a.2
      | _, _ => fun _ => false) }
noncomputable def asEval (n : String) (seed : WQ) (qs : List WQ) := (asModel n seed qs).eval (fun _ => (seed,fun _ => false))
def asSafe (n : String) (seed : WQ) (qs : List WQ) (t : Term) : Prop := ∀ i, (asEval n seed qs t).2 i = false
abbrev asFE := Fact.EqE thy.equations thy.sig
def asAt (tr : List (List Fact)) (i : Nat) (f : Fact) : Prop := ∃ l, tr[i]? = some l ∧ ∃ g ∈ l, asFE f g
abbrev asV (σ : Subst) (v : String) := σ ⟨v,.msg⟩
abbrev asFr (σ : Subst) (v : String) := σ ⟨v,.fresh⟩
abbrev asPub (σ : Subst) (v : String) := σ ⟨v,.pub⟩
abbrev asReg := rule_Register_Source_Passphrase
abbrev asSource (n : String) := wF "Source" [wPk (asSK n)]
abbrev asRev (n : String) := wF "Reveal_Source_APKE" [wPk (asSK n)]
abbrev asJRec (σ : Subst) := wF "Journalist_Received" [wPk (asFr σ "j_eapke_sk"), wG (asFr σ "j_fetching_sk"), asPub σ "NR", wG (asV σ "k"), asV σ "s_apke_pk", asV σ "m"]
abbrev asPt (s p m : Term) := wPair (wP "submission") (wPair s (wPair p m))
abbrev asSSub (σ : Subst) := wF "SourceSubmission" [asFr σ "id", wG (asV σ "s_fetching_sk"), wPk (asV σ "s_apke_sk"), asV σ "j_eapke_pk", wG (asV σ "k"), asPub σ "NR", asFr σ "msg"]
abbrev asSArgs (σ : Subst) : List Term := [asV σ "s_apke_sk", asV σ "j_eapke_pk", asPt (wG (asV σ "s_fetching_sk")) (wPk (asV σ "s_pke_sk")) (asFr σ "msg"), asPub σ "NR", wG (asV σ "k")]
def asRC (l : List Term) : List Term → Prop := List.Forall₂ weq l

theorem asSat : ∀ n seed qs, (asModel n seed qs).Satisfies thy.equations := by
  intro n seed qs e he ρ
  have hh := congrArg Prod.fst (wTracked_sat seed e he ρ)
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  have hl (p q : Nat → Bool) (i : Nat) : msrPairVal p q (2*i) = p i := by
    have h : (2*i)%2 = 0 ∧ (2*i)/2 = i := by omega
    simp [msrPairVal,h.1,h.2]
  have hr (p q : Nat → Bool) (i : Nat) : msrPairVal p q (2*i+1) = q i := by
    have h : (2*i+1)%2 ≠ 0 ∧ (2*i+1)/2 = i := by omega
    simp [msrPairVal,h.1,h.2]
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply Prod.ext
  all_goals first | exact hh | skip
  all_goals funext i
  all_goals first | rfl | apply hl | apply hr | apply Bool.xor_comm | apply Bool.xor_assoc | apply Bool.xor_false | apply Bool.xor_self | (simp [asModel, Model.eval]; split <;> first | omega | (simp only [Nat.add_sub_cancel]; apply hl) | (rw [show 2*i+2-1 = 2*i+1 by omega]; apply hr))

theorem asAt_append : ∀ {tr acts i f}, asAt (tr ++ [acts]) i f ↔ asAt tr i f ∨ (i = tr.length ∧ ∃ g ∈ acts, asFE f g) := by
  intro tr acts i f
  by_cases h : i < tr.length
  · have hn : i ≠ tr.length := by omega
    simp [asAt,List.getElem?_append_left h,hn]
  · have hnone : tr[i]? = none := List.getElem?_eq_none (by omega)
    have hle : tr.length ≤ i := by omega
    rw [asAt,List.getElem?_append_right hle]
    by_cases h' : i = tr.length
    · subst i; simp [asAt,hnone]
    · have hs : ([acts] : List (List Fact))[i-tr.length]? = none := List.getElem?_eq_none (by simp; omega)
      simp [asAt,hs,hnone,h']

theorem asSafe_eq : ∀ {n seed qs t u}, weq t u → (asSafe n seed qs t ↔ asSafe n seed qs u) := by
  intro n seed qs t u h
  have h' : asEval n seed qs t = asEval n seed qs u := Model.eval_sound (asSat n seed qs) _ h
  simp only [asSafe,h']

theorem asPair_safe : ∀ {n seed qs t u}, asSafe n seed qs (wPair t u) ↔ asSafe n seed qs t ∧ asSafe n seed qs u := by
  intro n seed qs t u
  change (∀ i, msrPairVal (asEval n seed qs t).2 (asEval n seed qs u).2 i = false) ↔ _
  constructor
  · intro h
    constructor <;> intro i
    · have h0 : 2*i%2 = 0 ∧ 2*i/2 = i := by omega
      simpa [msrPairVal,h0.1,h0.2] using h (2*i)
    · have h0 : (2*i+1)%2 ≠ 0 ∧ (2*i+1)/2 = i := by omega
      simpa [msrPairVal,h0.1,h0.2] using h (2*i+1)
  · rintro ⟨ht,hu⟩ i
    unfold asSafe at ht hu
    simp [msrPairVal,ht,hu]

theorem asProtoNoFr : ∀ r ∈ thy.protocol, ∀ f ∈ r.concs, f.symbol.name ≠ "Fr" := by
  intro r hr
  rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · decide
  · decide
  · decide
  · decide
  · simp [MD.fn,kFact]

theorem asEval_fst : ∀ n seed qs t, (asEval n seed qs t).1 = ((wTracked seed).eval (fun _ => (seed,fun _ => false)) t).1 := by
  intro n seed qs t
  let ev : Term → WQ × (Nat → Bool) := (wTracked seed).eval (fun _ => (seed,fun _ => false))
  refine Term.rec (motive_1 := fun t => (asEval n seed qs t).1 = (ev t).1) (motive_2 := fun ts => ts.map (fun t => (asEval n seed qs t).1) = ts.map (fun t => (ev t).1)) ?_ ?_ ?_ ?_ ?_ t
  · intro; rfl
  · intro; rfl
  · intro f ts ih
    let ev' : Term → WQ × (Nat → Bool) := asEval n seed qs
    have h₁ := congrArg (fun x : WQ × (Nat → Bool) => x.1) (Model.eval_app (asModel n seed qs) (fun _ => (seed,fun _ => false)) f ts)
    have h₂ := congrArg (fun x : WQ × (Nat → Bool) => x.1) (Model.eval_app (wTracked seed) (fun _ => (seed,fun _ => false)) f ts)
    change (ev' (.app f ts)).1 = wQapp f ((ts.map ev').map Prod.fst) at h₁
    change (ev (.app f ts)).1 = wQapp f ((ts.map ev).map Prod.fst) at h₂
    change (ev' (.app f ts)).1 = (ev (.app f ts)).1
    rw [h₁,h₂,List.map_map,List.map_map]
    exact congrArg (wQapp f) ih
  · rfl
  · intro a l ha hl; simp only [List.map_cons,ha,hl]

theorem asStep_cases : ∀ {S S' : List Fact} {ri : Rule} {acts : List Fact}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑acts → (∃ k : String, acts = [] ∧ ri.prems = 0 ∧ ri.concs = {frFact (wN k)} ∧ (S' : Multiset Fact) = ↑S + {frFact (wN k)}) ∨ (∃ r ∈ thy.protocol, ∃ σ : Subst, σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ ∀ c ∈ ri.concs, c.symbol.name ≠ "Fr") := by
  intro S S' ri acts hs ha
  obtain ⟨g,⟨r,hr,σ,hσ,rfl⟩,-,he,hfr,hS',-,-⟩ := hs
  rcases hr with hr | hr
  · right
    refine ⟨r,hr,σ,hσ,he,?_⟩
    intro c hc
    obtain ⟨f,hf,hef⟩ := he.2.2.2.mem hc
    rw [Rule.subst_concs] at hf
    obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
    rw [hef.1,Fact.subst_symbol]
    exact asProtoNoFr r hr g hg
  · left
    rw [Set.mem_singleton_iff] at hr
    subst r
    have hri := hfr ⟨freshRule,rfl,σ,hσ,rfl⟩
    obtain ⟨k,hk⟩ := (msrVal_const hσ (v := ⟨"x",.fresh⟩)).1 rfl
    have hinst : ri = ⟨"Fresh", 0, 0, {frFact (wN k)}⟩ := by
      rw [hri]; simp [freshRule,Rule.subst,frFact,Fact.subst,hk]
    refine ⟨k,?_,?_,?_,?_⟩
    · simpa [hinst] using ha.symm
    · simp [hinst]
    · simp [hinst]
    · simpa [hinst,lfacts] using hS'

theorem asActOf : ∀ {ri r : Rule} {σ : Subst} {acts : List Fact} {f : Fact}, ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = ↑acts → f ∈ (r.subst σ).acts → ∃ g ∈ acts, asFE f g := by
  intro ri r σ acts f he ha hf
  obtain ⟨g,hg,hfg⟩ := he.2.2.1.symm.mem hf
  rw [ha] at hg
  exact ⟨g,Multiset.mem_coe.1 hg,hfg⟩

theorem asQ_ground : ∀ n seed qs {t}, (h : msrMsg t) → t.isGround = true → (asEval n seed qs t).1 = wClass t h := by
  intro n seed qs t h hg
  rw [asEval_fst]
  have he := wQeval seed (fun _ => (seed,fun _ => false)) t h (wGround_only t hg)
  simpa only [wGround_subst_id t hg] using he

theorem asPremOf : ∀ {S S' : List Fact} {ri r : Rule} {σ : Subst} {f : Fact}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (r.subst σ) → f ∈ (r.subst σ).prems → ∃ g ∈ S, g ∈ ri.prems ∧ asFE f g := by
  intro S S' ri r σ f hs he hf
  obtain ⟨g,hg,hfg⟩ := he.2.1.symm.mem hf
  exact ⟨g,hs.mem_prem hg,hg,hfg⟩

theorem asTagModel_sat : ∀ tag : String, ({msrModel "" with const := fun c _ => c == .pub tag} : Model).Satisfies thy.equations := by
  intro tag e he ρ
  have hh := msrModel_sat "" e he ρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hh

abbrev asExists (tr : List (List Fact)) (f : Fact) := ∃ i, asAt tr i f
abbrev asProt (n : String) (S : List Fact) (tr : List (List Fact)) (ns : List Term) := asExists tr (asSource n) ∨ frFact (wN n) ∈ S ∨ wN n ∉ ns
def asSel (s : String) (l : List Term) : List Term :=
  if s ∈ (["K","In","Out","NonPQSecKey","APKE_MessageSpace","PKE_MessageSpace"] : List String) then l else
  if s ∈ (["Client","Server","Client_In","Client_Out","Server_In","Server_Out","Submission","LongTerm_Newsroom_Key","LongTerm_Journalist_SIG_Key","LongTerm_Journalist_FETCHING_Key","LongTerm_Journalist_APKE_Key","Journalist_Ephemeral_Key_Reveal"] : List String) then l.drop (if s = "LongTerm_Newsroom_Key" ∨ s = "LongTerm_Journalist_FETCHING_Key" ∨ s = "LongTerm_Journalist_APKE_Key" ∨ s = "Journalist_Ephemeral_Key_Reveal" then 1 else 2) else
  if s = "Challenged" then l.drop 4 else []
def asMarked (n : String) (seed : WQ) (qs : List WQ) (f : Fact) : Prop :=
  (∀ t ∈ asSel f.symbol.name f.args, asSafe n seed qs t) ∧
  (f.symbol.name = "LongTerm_Source_Key" → ∃ k : String, asRC f.args [asSK k "fetch",asSK k "pke",asSK k])
noncomputable def asQs (n : String) (seed : WQ) (ts : List Term) : List WQ := ts.map (fun t => (asEval n seed [] t).1)
abbrev asSeedTerm (n : String) := wPair (wP "apke") (wN n)
abbrev asValid (l : List Term) := ∀ t ∈ l, msrMsg t ∧ t.isGround = true
def asWant (tr : List (List Fact)) (n : String) (l : List Term) : Prop :=
  ∃ j σ, σ.valuation thy.sig ∧ asRC (asSArgs σ) l ∧ asAt tr j (asSSub σ)

theorem asGround_qeq : ∀ {n seed qs qs' a b}, msrMsg a → a.isGround = true → msrMsg b → b.isGround = true → ((asEval n seed qs a).1 = (asEval n seed qs' b).1 ↔ weq a b) := by
  intro n seed qs qs' a b ha hga hb hgb
  rw [asQ_ground _ _ _ ha hga,asQ_ground _ _ _ hb hgb]
  constructor
  · intro h; exact Quotient.exact h
  · intro h; exact @Quotient.sound _ WSetoid ⟨a,ha⟩ ⟨b,hb⟩ h

theorem asFreshEq : ∀ {n k : String}, weq (wN n) (wN k) → n = k := by
  intro n k h
  have h' := congrFun (Model.eval_sound (msrModel_sat n) (fun _ _ => false) h) 0
  change ((Const.fresh n == Const.fresh n) = (Const.fresh k == Const.fresh n)) at h'
  have he : Const.fresh k = Const.fresh n := beq_iff_eq.1 (h'.symm.trans (by simp))
  exact (Const.fresh.inj he).symm

theorem asSafe_ae : ∀ {n seed qs a b p d i}, asSafe n seed qs (wAE a b p d i) ↔ asQs n seed [a,b,p,d,i] ≠ qs ∧ asSafe n seed qs p ∧ asSafe n seed qs d := by
  classical
  intro n seed qs a b p d i
  have hq : [ (asEval n seed qs a).1, (asEval n seed qs b).1, (asEval n seed qs p).1, (asEval n seed qs d).1, (asEval n seed qs i).1 ] = asQs n seed [a,b,p,d,i] := by simp [asQs,asEval_fst]
  change (∀ j, (if j = 0 then decide ([(asEval n seed qs a).1,(asEval n seed qs b).1,(asEval n seed qs p).1,(asEval n seed qs d).1,(asEval n seed qs i).1] = qs) else (asEval n seed qs (wPair p d)).2 (j-1)) = false) ↔ _
  rw [hq,← asPair_safe]
  constructor
  · intro h
    refine ⟨by simpa using h 0,?_⟩
    intro j
    simpa using h (j+1)
  · rintro ⟨h,hpd⟩ j
    by_cases hj : j = 0
    · simp [hj,h]
    · simpa [hj] using hpd (j-1)

theorem asValidSArgs : ∀ {σ : Subst}, σ.valuation thy.sig → asValid (asSArgs σ) := by
  intro σ h
  have hmap : asSArgs σ = (asSArgs Term.var).map (Term.subst σ) := rfl
  rw [hmap]
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ht
  have hw : msrMsg u := by
    simp only [asSArgs,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [asPt,msrPair,msrMsg,thy,Term.wellSorted]
  exact ⟨msrMsg_subst h.2 _ hw,Term.ground_subst h.1 _⟩

theorem asSeedMsg : ∀ (n tag : String), msrMsg (wPair (wP tag) (wN n)) := by
  intro n tag; simp [msrMsg,msrPair,thy,Term.wellSorted]

noncomputable def asSeed (n : String) : WQ := wClass (asSeedTerm n) (asSeedMsg n "apke")
def asFrInv (S : List Fact) (ns : List Term) : Prop := (∀ f ∈ S, f.symbol.name = "Fr" → ∃ k : String, f = frFact (wN k) ∧ wN k ∈ ns) ∧ (∀ k : String, Multiset.count (frFact (wN k)) (S : Multiset Fact) ≤ 1)
abbrev asHon (tr : List (List Fact)) (t : Term) := asExists tr (wH t)
def asNoRev (tr : List (List Fact)) (n : String) := ¬ asExists tr (asRev n)

theorem asQ_sargs : ∀ {n seed l u}, asValid l → asValid u → asQs n seed l = asQs n seed u → asRC l u := by
  intro n seed l
  induction l with
  | nil => intro u _ _ h; cases u with | nil => exact .nil | cons b bs => simp [asQs] at h
  | cons a l ih =>
    intro u ha hb h
    cases u with
    | nil => simp [asQs] at h
    | cons b u =>
      simp only [asQs,List.map_cons,List.cons.injEq] at h
      have ha' := ha a (by simp)
      have hb' := hb b (by simp)
      exact .cons ((asGround_qeq ha'.1 ha'.2 hb'.1 hb'.2).1 h.1) (ih (fun x hx => ha x (by simp [hx])) (fun x hx => hb x (by simp [hx])) h.2)

theorem asSeedNo : ∀ {n k tag : String}, weq (wPair (wP tag) (wN k)) (asSeedTerm n) → tag = "apke" ∧ k = n := by
  intro n k tag h
  have hp := wBinaryCong "pair" (by simp [thy]) (wConstMsg.1 tag) (wConstMsg.2 k) (wConstMsg.1 "apke") (wConstMsg.2 n)
  have hget (b : Bool) : weq (if b then wP tag else wN k) (if b then wP "apke" else wN n) := by
    apply EqE.trans (msrProj_ax b (wConstMsg.1 _) (wConstMsg.2 _)).symm
    apply EqE.trans _ (msrProj_ax b (wConstMsg.1 _) (wConstMsg.2 _))
    cases b <;> apply EqE.app _ (.cons h .nil) <;> simp [msrProj,msrPair,thy,Term.wellSorted]
  have h' := congrFun (Model.eval_sound (asTagModel_sat "apke") (fun _ _ => false) (hget true)) 0
  change ((Const.pub tag == Const.pub "apke") = true) at h'
  exact ⟨Const.pub.inj (beq_iff_eq.1 h'),asFreshEq (hget false)⟩

theorem asStep_count : ∀ {S S' : List Fact} {ri : Rule} (n : String), LStep thy.equations thy.sig thy.protocol S ri S' → (∀ c ∈ ri.concs, c.symbol.name ≠ "Fr") → Multiset.count (frFact (wN n)) (S' : Multiset Fact) = Multiset.count (frFact (wN n)) (S : Multiset Fact) - Multiset.count (frFact (wN n)) ri.prems := by
  intro S S' ri n hs hc
  classical
  obtain ⟨-, -, -, -, -, hS', -, -⟩ := hs
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hS'
  have hz : Multiset.count (frFact (wN n)) ri.concs = 0 := Multiset.count_eq_zero.2 (fun hm => hc _ hm rfl)
  rw [hS',Multiset.count_add,Multiset.count_sub,hz,Nat.add_zero,lfacts,Multiset.count_filter]
  rfl

theorem asSafe_fresh : ∀ {n k seed qs}, asSafe n seed qs (wN k) ↔ k ≠ n := by
  intro n k seed qs
  change (∀ i : Nat, (Const.fresh k == Const.fresh n) = false) ↔ k ≠ n
  simp

theorem asOrigSource : ∀ {r : Rule} {σ : Subst} {f : Fact}, r ∈ thy.protocol → σ.valuation thy.sig → f ∈ (r.subst σ).acts → f.symbol.name = "Source" → r = asReg ∧ ∃ k : String, asFr σ "passphrase" = wN k ∧ f = asSource k := by
  intro r σ f hr hσ hf hn
  rw [Rule.subst_acts] at hf
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
  change g.symbol.name = "Source" at hn
  have e : r = asReg := by
    by_contra hne
    have hh : ∀ a ∈ r.acts, a.symbol.name ≠ "Source" := by
      rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
      · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | decide
      · decide
      · decide
      · decide
      · decide
      · simp [MD.fn]
    exact hh g hg hn
  subst r
  refine ⟨rfl,?_⟩
  obtain ⟨k,hk⟩ := (msrVal_const hσ (v := ⟨"passphrase",.fresh⟩)).1 rfl
  refine ⟨k,hk,?_⟩
  simp [rule_Register_Source_Passphrase] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> try contradiction
  simp [Fact.subst,asSK,show σ ⟨"passphrase",.fresh⟩ = wN k from hk,msrPair]

theorem asFreshPrem : ∀ {S S' : List Fact} {ri r : Rule} {σ : Subst} {k : String} {ns : List Term}, asFrInv S ns → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (r.subst σ) → frFact (wN k) ∈ (r.subst σ).prems → frFact (wN k) ∈ ri.prems ∧ frFact (wN k) ∈ S := by
  intro S S' ri r σ k ns hi hs he hf
  obtain ⟨g,hg,hgp,heq⟩ := asPremOf hs he hf
  have hn : g.symbol.name = "Fr" := congrArg FactSymbol.name heq.1.symm
  obtain ⟨j,rfl,hj⟩ := hi.1 g hg hn
  have hk : weq (wN k) (wN j) := (Forall2.cons_iff _).1 heq.2 |>.1
  rw [asFreshEq hk]
  exact ⟨hgp,hg⟩

theorem asSK_msg : ∀ n tag : String, msrMsg (asSK n tag) := by
  intro n tag; simp [asSK,msrMsg,msrPair,thy,Term.wellSorted]

theorem asSK_notfresh : ∀ (n tag k : String), ¬ weq (wN k) (asSK n tag) := by
  intro n tag k h
  have hh := congrFun (Model.eval_sound (msrModel_sat k) (fun _ _ => false) h) 0
  change (Const.fresh k == Const.fresh k) = false at hh
  simp at hh

theorem asFr_stepproto : ∀ {S S' : List Fact} {ri : Rule} {ns}, asFrInv S ns → LStep thy.equations thy.sig thy.protocol S ri S' → (∀ c ∈ ri.concs, c.symbol.name ≠ "Fr") → asFrInv S' ns := by
  intro S S' ri ns hi hs hc
  refine ⟨?_,?_⟩
  · intro f hf hn
    rcases hs.mem_succ hf with h | h
    · exact hi.1 _ h hn
    · exact (hc _ h hn).elim
  · intro k
    rw [asStep_count k hs hc]
    exact (Nat.sub_le _ _).trans (hi.2 _)

theorem asFr_stepnew : ∀ {S S' : List Fact} {k : String} {ns}, asFrInv S ns → wN k ∉ ns → (S' : Multiset Fact) = ↑S + {frFact (wN k)} → asFrInv S' (wN k :: ns) := by
  intro S S' k ns hi hk he
  refine ⟨?_,?_⟩
  · intro f hf hn
    have h : f ∈ (S' : Multiset Fact) := Multiset.mem_coe.2 hf
    rw [he,Multiset.mem_add,Multiset.mem_singleton] at h
    rcases h with h | rfl
    · obtain ⟨j,hj,hjn⟩ := hi.1 _ (Multiset.mem_coe.1 h) hn
      exact ⟨j,hj,List.mem_cons_of_mem _ hjn⟩
    · exact ⟨k,rfl,by simp⟩
  · intro j
    rw [he,Multiset.count_add,Multiset.count_singleton]
    split
    · rename_i h
      have hjk : j = k := by simpa [frFact] using h
      subst j
      have hz : Multiset.count (frFact (wN k)) (S : Multiset Fact) = 0 := by
        apply Multiset.count_eq_zero.2
        intro hm
        obtain ⟨j,hj,hjn⟩ := hi.1 _ (Multiset.mem_coe.1 hm) rfl
        have hkj : k = j := by simpa [frFact] using hj
        exact hk (hkj ▸ hjn)
      omega
    · have h := hi.2 j
      omega

inductive ASRun : List Fact → List (List Fact) → List Term → Prop
| nil : ASRun [] [] []
| new {S S' : List Fact} {tr ns} (k : String) : ASRun S tr ns → wN k ∉ ns → (S' : Multiset Fact) = ↑S + {frFact (wN k)} → ASRun S' (tr ++ [[]]) (wN k :: ns)
| step {S S' : List Fact} {tr ns} {ri r : Rule} {σ : Subst} {acts : List Fact} : ASRun S tr ns → r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑acts → (∀ c ∈ ri.concs, c.symbol.name ≠ "Fr") → ASRun S' (tr ++ [acts]) ns

theorem asSafe_sk : ∀ {n k tag qs}, asSafe n (asSeed n) qs (asSK k tag) ↔ tag ≠ "apke" ∨ k ≠ n := by
  classical
  intro n k tag qs
  change (∀ i : Nat, decide ((asEval n (asSeed n) qs (wPair (wP tag) (wN k))).1 = asSeed n) = false) ↔ _
  have he : (asEval n (asSeed n) qs (wPair (wP tag) (wN k))).1 = asSeed n ↔ tag = "apke" ∧ k = n := by
    rw [asQ_ground _ _ _ (asSeedMsg k tag) (by rfl)]
    exact ⟨fun h => asSeedNo (Quotient.exact h),by rintro ⟨rfl,rfl⟩; rfl⟩
  constructor
  · intro h
    have hh : ¬ (asEval n (asSeed n) qs (wPair (wP tag) (wN k))).1 = asSeed n := of_decide_eq_false (h 0)
    exact not_and_or.1 (fun h0 => hh (he.2 h0))
  · intro h i
    exact decide_eq_false (fun h0 => not_and_or.2 h (he.1 h0))

theorem asTrace_step : ∀ {S tr ns i f}, ASRun S tr ns → asAt tr i f → ∃ (S₀ S₁ : List Fact) (tr₀ : List (List Fact)) (ns₀ : List Term) (ri r : Rule) (σ : Subst) (acts : List Fact), ASRun S₀ tr₀ ns₀ ∧ LStep thy.equations thy.sig thy.protocol S₀ ri S₁ ∧ r ∈ thy.protocol ∧ σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ ri.acts = ↑acts ∧ i = tr₀.length ∧ (∃ g ∈ (r.subst σ).acts, asFE f g) ∧ ∀ j u, asAt (tr₀ ++ [acts]) j u → asAt tr j u := by
  intro S tr ns i f h
  induction h with
  | nil => simp [asAt]
  | new k h hk he ih =>
    intro ha
    rcases asAt_append.1 ha with ha | ⟨-,g,hg,-⟩
    · obtain ⟨s,t,l,ns,ri,r,σ,ac,hr,hs,hm,hσ,heq,hac,hi,hf,hext⟩ := ih ha
      exact ⟨s,t,l,ns,ri,r,σ,ac,hr,hs,hm,hσ,heq,hac,hi,hf,fun j u hj => asAt_append.2 (.inl (hext j u hj))⟩
    · simp at hg
  | @step S S' tl ns ri r σ acts h hr hσ he hs ha hc ih =>
    intro ht
    rcases asAt_append.1 ht with ht | ⟨hi,g,hg,hfg⟩
    · obtain ⟨s,t,l,ns,ri,r,σ,ac,hr,hs,hm,hσ,heq,hac,hi,hf,hext⟩ := ih ht
      exact ⟨s,t,l,ns,ri,r,σ,ac,hr,hs,hm,hσ,heq,hac,hi,hf,fun j u hj => asAt_append.2 (.inl (hext j u hj))⟩
    · have hg' : g ∈ ri.acts := ha ▸ Multiset.mem_coe.2 hg
      obtain ⟨a,ha',hga⟩ := he.2.2.1.mem hg'
      exact ⟨S,S',tl,ns,ri,r,σ,acts,h,hs,hr,hσ,he,ha,hi,⟨a,ha',hfg.trans hga⟩,fun _ _ h => h⟩

theorem asSourceEq : ∀ {n k}, asFE (asSource n) (asSource k) → n = k := by
  intro n k h
  have hp : weq (wPk (asSK n)) (wPk (asSK k)) := (Forall2.cons_iff _).1 h.2 |>.1
  have hk := wPk_cancel (asSK_msg n _) (asSK_msg k _) (by rfl) (by rfl) hp
  by_contra hn
  have hsafe : asSafe n (asSeed n) [] (asSK n) := (asSafe_eq hk).2 ((asSafe_sk).2 (.inr (Ne.symm hn)))
  rcases asSafe_sk.1 hsafe with h | h <;> exact h rfl

theorem asFr_run : ∀ {S tr ns}, ASRun S tr ns → asFrInv S ns := by
  intro S tr ns h
  induction h with
  | nil => exact ⟨by simp,by simp⟩
  | new k h hk he ih => exact asFr_stepnew ih hk he
  | step h hr hσ he hs ha hc ih => exact asFr_stepproto ih hs hc

theorem asNormal : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ASRun S tr ns := by
  intro S tr ns h
  induction h with
  | nil => exact .nil
  | @step S tr ns ri S' acts h hs ha hn ih =>
    rcases asStep_cases hs ha with ⟨k,h1,h2,h3,h4⟩ | ⟨r,hr,σ,hσ,he,hc⟩
    · classical
      have hc : NewFresh (↑S) (↑S') (wN k) := by rw [newFresh_iff,h4,Multiset.add_comm,Multiset.add_sub_cancel_right]
      exact (hn _ hc).elim
    · exact .step ih hr hσ he hs ha hc
  | fresh acts x h hs ha hx hn ih =>
    rcases asStep_cases hs ha with ⟨k,rfl,h2,h3,h4⟩ | ⟨r,hr,σ,hσ,he,hc⟩
    · classical
      rw [newFresh_iff,h4,Multiset.add_comm,Multiset.add_sub_cancel_right,Multiset.singleton_inj] at hx
      have heq : x = wN k := by simpa [frFact] using hx.symm
      subst x
      exact .new k ih hn h4
    · exact (hs.not_newFresh hc _ hx).elim

theorem asSource_now : ∀ {r ri : Rule} {σ : Subst} {acts : List Fact} {n : String}, r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = ↑acts → (∃ g ∈ acts, asFE (asSource n) g) → r = asReg ∧ frFact (wN n) ∈ (r.subst σ).prems := by
  intro r ri σ acts n hr hσ he ha h
  obtain ⟨g,hg,hgq⟩ := h
  have hg' : g ∈ ri.acts := ha ▸ Multiset.mem_coe.2 hg
  obtain ⟨f,hf,hfE⟩ := he.2.2.1.mem hg'
  have hq := hgq.trans hfE
  have hn : f.symbol.name = "Source" := congrArg FactSymbol.name hq.1.symm
  obtain ⟨rfl,k,hk,rfl⟩ := asOrigSource hr hσ hf hn
  have e := asSourceEq hq
  subst k
  refine ⟨rfl,?_⟩
  simp [rule_Register_Source_Passphrase,Fact.subst,frFact,show σ ⟨"passphrase",.fresh⟩ = wN n from hk]

theorem asSafe_pk : ∀ n seed qs a, asSafe n seed qs (wPk a) := by
  intros; intro i; rfl

theorem asSafe_kdf : ∀ {n qs a}, msrMsg a → a.isGround = true → asSafe n (asSeed n) qs a → asSafe n (asSeed n) qs (wKdf a) := by
  classical
  intro n qs a ha hg hs
  have hseed : (asEval n (asSeed n) qs (asSeedTerm n)).1 = asSeed n := asQ_ground _ _ _ (asSeedMsg n "apke") (by rfl)
  intro i
  change decide ((asEval n (asSeed n) qs a).1 = asSeed n) = false
  apply decide_eq_false
  intro h
  have he := (asGround_qeq ha hg (asSeedMsg n "apke") (by rfl)).1 (h.trans hseed.symm)
  have hb := (asPair_safe.1 ((asSafe_eq he).1 hs)).2
  exact asSafe_fresh.1 hb rfl

theorem asSafe_pub : ∀ n seed qs p, asSafe n seed qs (wP p) := by
  intros; intro i; rfl

theorem asQ_notfresh : ∀ {n k : String} {qs}, (asEval n (asSeed n) qs (wN k)).1 ≠ (asEval n (asSeed n) qs (asSK n)).1 := by
  intro n k qs h
  exact asSK_notfresh n "apke" k ((asGround_qeq (wConstMsg.2 _) (by rfl) (asSK_msg _ _) (by rfl)).1 h)

theorem asSource_spent : ∀ {S tr ns n}, ASRun S tr ns → asExists tr (asSource n) → wN n ∈ ns ∧ frFact (wN n) ∉ S := by
  intro S tr ns n h
  induction h with
  | nil => simp [asAt]
  | @new S S' tr ns k h hk he ih =>
    rintro ⟨j,hj⟩
    have hp : asAt tr j (asSource n) := by simpa [asAt_append] using hj
    obtain ⟨hn,hs⟩ := ih ⟨j,hp⟩
    refine ⟨List.mem_cons_of_mem _ hn,?_⟩
    intro hm
    have hm' := Multiset.mem_coe.2 hm
    rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm'
    rcases hm' with hm' | hm'
    · exact hs (Multiset.mem_coe.1 hm')
    · have hnk : n = k := by simpa [frFact] using hm'
      exact hk (hnk ▸ hn)
  | @step S S' tr ns ri r σ acts h hr hσ he hs ha hc ih =>
    rintro ⟨j,hj⟩
    rcases asAt_append.1 hj with hp | ⟨-,hm⟩
    · obtain ⟨hn,hf⟩ := ih ⟨j,hp⟩
      refine ⟨hn,?_⟩
      intro hg; rcases hs.mem_succ hg with hg | hg
      · exact hf hg
      · exact hc _ hg rfl
    · obtain ⟨-,hf⟩ := asSource_now hr hσ he ha hm
      have hi := asFr_run h
      obtain ⟨hfp,hfs⟩ := asFreshPrem hi hs he hf
      have hn : wN n ∈ ns := by
        obtain ⟨k,hk,hkn⟩ := hi.1 _ hfs rfl
        have hnk : n = k := by simpa [frFact] using hk
        exact hnk.symm ▸ hkn
      refine ⟨hn,?_⟩
      have hcnt := asStep_count n hs hc
      have hb := hi.2 n
      have hpos := Multiset.count_pos.2 hfp
      intro hm
      have hh := Multiset.count_pos.2 (Multiset.mem_coe.2 hm)
      omega

theorem asRC_trans : ∀ {a b c}, asRC a b → asRC b c → asRC a c := by
  intro a b c h
  induction h generalizing c with
  | nil => intro h; cases h; exact .nil
  | cons hab h ih => intro h; cases h with | cons hbc hs => exact .cons (hab.trans hbc) (ih hs)

theorem asProt_new : ∀ {S S' : List Fact} {tr ns} {k n : String}, wN k ∉ ns → (S' : Multiset Fact) = ↑S + {frFact (wN k)} → asProt n S' (tr ++ [[]]) (wN k :: ns) → asProt n S tr ns := by
  intro S S' tr ns k n hk he h
  rcases h with ⟨j,hj⟩ | hm | hn
  · exact .inl ⟨j, by simpa [asAt_append] using hj⟩
  · have hh := Multiset.mem_coe.2 hm
    rw [he,Multiset.mem_add,Multiset.mem_singleton] at hh
    rcases hh with hh | hh
    · exact .inr (.inl (Multiset.mem_coe.1 hh))
    · have heq : n = k := by simpa [frFact] using hh
      exact .inr (.inr (heq.symm ▸ hk))
  · exact .inr (.inr (fun hm => hn (List.mem_cons_of_mem _ hm)))

theorem asProt_step : ∀ {S S' tr ns} {ri r : Rule} {σ : Subst} {acts : List Fact} {n : String}, ASRun S tr ns → r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑acts → (∀ c ∈ ri.concs, c.symbol.name ≠ "Fr") → asProt n S' (tr ++ [acts]) ns → asProt n S tr ns ∧ (r ≠ asReg → frFact (wN n) ∉ ri.prems) := by
  intro S S' tr ns ri r σ acts n h hr hσ he hs ha hc hp
  rcases hp with ⟨j,hj⟩ | hfs | hn
  · rcases asAt_append.1 hj with hp | ⟨-,hm⟩
    · have hsrc : asExists tr (asSource n) := ⟨j,hp⟩
      exact ⟨.inl hsrc,fun _ hm => (asSource_spent h hsrc).2 (hs.mem_prem hm)⟩
    · obtain ⟨hreg,hf⟩ := asSource_now hr hσ he ha hm
      have hm := (asFreshPrem (asFr_run h) hs he hf).2
      exact ⟨.inr (.inl hm),fun hne => (hne hreg).elim⟩
  · have hm : frFact (wN n) ∈ S := (hs.mem_succ hfs).resolve_right (fun hp => hc _ hp rfl)
    refine ⟨.inr (.inl hm),fun _ hp => ?_⟩
    have hcnt := asStep_count n hs hc
    have hb := (asFr_run h).2 n
    have hpos := Multiset.count_pos.2 hp
    have hh := Multiset.count_pos.2 (Multiset.mem_coe.2 hfs)
    omega
  · refine ⟨.inr (.inr hn), fun _ hfp => ?_⟩
    obtain ⟨k,hk,hkn⟩ := (asFr_run h).1 _ (hs.mem_prem hfp) rfl
    have hnk : n = k := by simpa [frFact] using hk
    exact hn (hnk.symm ▸ hkn)

theorem asRC_drop : ∀ {a b}, asRC a b → ∀ n, asRC (a.drop n) (b.drop n) := by
  intro a b h
  induction h with
  | nil => intro n; simp; exact .nil
  | cons h hs ih => intro n; cases n with | zero => exact .cons h hs | succ n => exact ih n

theorem asRC_safe : ∀ {n seed qs a b}, asRC a b → (∀ t ∈ a, asSafe n seed qs t) → ∀ t ∈ b, asSafe n seed qs t := by
  intro n seed qs a b h
  induction h with
  | nil => simp
  | cons he hr ih =>
    intro hh t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact (asSafe_eq he).1 (hh _ (by simp))
    · exact ih (fun _ hu => hh _ (by simp [hu])) _ ht

def asFields (s : String) (l : List Term) : List Term := if s = "Journalist_Recv" then (l.drop 2).take 1 else asSel s l
def asMark (n : String) (qs : List WQ) (f : Fact) : Prop :=
  (∀ t ∈ asFields f.symbol.name f.args, asSafe n (asSeed n) qs t) ∧
  (f.symbol.name = "LongTerm_Source_Key" → ∃ k : String, asRC f.args [asSK k "fetch",asSK k "pke",asSK k])
abbrev asIsSafe (n : String) (l : List Term) := asSafe n (asSeed n) (asQs n (asSeed n) l)
def asLocal (n : String) (l : List Term) (r : Rule) (σ : Subst) : Prop :=
  (∀ f ∈ (r.subst σ).prems, asMark n (asQs n (asSeed n) l) f) →
  (r ≠ asReg → ∀ t, frFact t ∈ (r.subst σ).prems → asIsSafe n l t) →
  (∀ f ∈ (r.subst σ).acts, ¬asFE (asRev n) f) →
  (r = rule_Source_Send → asQs n (asSeed n) (asSArgs σ) ≠ asQs n (asSeed n) l) →
  ∀ f ∈ (r.subst σ).concs, asMark n (asQs n (asSeed n) l) f

theorem asSafe_ae_fresh : ∀ {n l b p d i k}, l.head? = some (asSK n) → asIsSafe n l p → asIsSafe n l d → asIsSafe n l (wAE (wN k) b p d i) := by
  intro n l b p d i k hh hp hd
  apply asSafe_ae.2
  refine ⟨?_,hp,hd⟩
  intro h
  cases l with
  | nil => simp at hh
  | cons a l =>
    simp only [List.head?_cons,Option.some.injEq] at hh
    subst a
    have hh' := congrArg List.head? h
    simp only [asQs,List.map_cons,List.head?_cons,Option.some.injEq] at hh'
    exact asQ_notfresh hh'

theorem asSafe_shapes : ∀ (n : String) (qs : List WQ) (a b c : Term), (asSafe n (asSeed n) qs (wExp a b) ↔ asSafe n (asSeed n) qs a) ∧ (asSafe n (asSeed n) qs (msrSenc a b) ↔ asSafe n (asSeed n) qs a) ∧ (asSafe n (asSeed n) qs (wPE a b) ↔ asSafe n (asSeed n) qs b) ∧ asSafe n (asSeed n) qs (wSign a b) ∧ asSafe n (asSeed n) qs (wVer a b c) := by
  intros; exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,fun _ => rfl,fun _ => rfl⟩

theorem asMark_transfer : ∀ {n qs f g}, asFE f g → asMark n qs f → asMark n qs g := by
  intro n qs f g h hf
  have hn := congrArg FactSymbol.name h.1
  have he : asRC (asFields f.symbol.name f.args) (asFields g.symbol.name g.args) := by
    rw [← hn]
    unfold asFields
    split
    · have hr := asRC_drop h.2 2
      generalize (List.drop 2 f.args) = a at hr ⊢
      generalize (List.drop 2 g.args) = b at hr ⊢
      cases hr with
      | nil => exact .nil
      | cons he' hr' => exact .cons he' .nil
    · unfold asSel
      split
      · exact h.2
      · split
        · exact asRC_drop h.2 _
        · split
          · exact asRC_drop h.2 _
          · exact .nil
  refine ⟨asRC_safe he hf.1,?_⟩
  intro hg
  obtain ⟨k,hk⟩ := hf.2 (hn.trans hg)
  exact ⟨k,asRC_trans (h.2.flip.imp (fun _ _ h => h.symm)) hk⟩

theorem asReject_rev_key : ∀ {n qs t k}, msrMsg t → t.isGround = true → weq t (asSK k) → (¬asFE (asRev n) (wF "Reveal_Source_APKE" [wPk t])) → asSafe n (asSeed n) qs t := by
  intro n qs t k ht hg he hn
  apply (asSafe_eq he).2
  apply asSafe_sk.2
  right
  intro hkn
  subst k
  apply hn
  refine ⟨rfl,.cons ?_ .nil⟩
  apply EqE.app _ (.cons he.symm .nil)
  · exact (wCipher_pkmsg.1 (asSK_msg _ _)).2
  · exact (wCipher_pkmsg.1 ht).2

theorem asNoRev_const : ∀ {n qs k}, (¬asFE (asRev n) (asRev k)) → asSafe n (asSeed n) qs (wN k) := by
  intro n qs k h
  apply asSafe_fresh.2
  intro hkn; subst k
  exact h (Fact.EqE.refl _ _ _)

theorem asConstructorRules : (∀ n qs a b, asSafe n (asSeed n) qs (.app ⟨"pair",2⟩ [a,b]) ↔ asSafe n (asSeed n) qs a ∧ asSafe n (asSeed n) qs b) ∧ (∀ n qs a b, asSafe n (asSeed n) qs (.app ⟨"exp",2⟩ [a,b]) ↔ asSafe n (asSeed n) qs a) ∧ (∀ n qs a b, asSafe n (asSeed n) qs (.app ⟨"senc",2⟩ [a,b]) ↔ asSafe n (asSeed n) qs a) ∧ (∀ n qs a b, asSafe n (asSeed n) qs (.app ⟨"PKE_Enc",2⟩ [a,b]) ↔ asSafe n (asSeed n) qs b) ∧ (∀ n qs a, asSafe n (asSeed n) qs (.app ⟨"pk",1⟩ [a])) ∧ (∀ n qs p, asSafe n (asSeed n) qs (.const (.pub p))) ∧ (∀ n qs a b, asSafe n (asSeed n) qs (.app ⟨"sign",2⟩ [a,b])) ∧ (∀ n qs a b p d i, asSafe n (asSeed n) qs (.app ⟨"APKE_Enc",5⟩ [a,b,p,d,i]) ↔ asQs n (asSeed n) [a,b,p,d,i] ≠ qs ∧ asSafe n (asSeed n) qs p ∧ asSafe n (asSeed n) qs d) := by
  exact ⟨fun _ _ _ _ => asPair_safe,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ _ _ => asSafe_ae⟩

def asTransportRules : List Rule := [rule_APKE_MessageSpaceAdversary, rule_PKE_MessageSpaceAdversary, rule_ClientOut, rule_ServerOut, rule_ClientToServer, rule_ServerToClient, rule_AdversaryClientOut, rule_ServerCompromise, rule_Snapshot, rule_ServerToAdversaryClient, rule_ServerAdversaryFromClient, rule_ServerAdversaryToClient, rule_PQAttackerStart, rule_PQAttacker, rule_Reveal_Newsroom_Key, rule_Reveal_Journalist_SIG_Key, rule_Reveal_Journalist_Fetching, rule_Reveal_Journalist_APKE, rule_Reveal_Journalist_EPKE, rule_Reveal_Journalist_EAPKE, rule_Source_Query, rule_Source_ChallengeResponse, rule_Source_Recv, rule_Journalist_Query, rule_Journalist_ChallengeResponse, rule_Journalist_Recv, rule_ServerChallengeSuccess, rule_AdversarySubmit, rule_SubmissionAccess]

theorem asLocal_regSource : ∀ n l (σ : Subst), σ.valuation thy.sig → asLocal n l asReg σ := by
  intro n l σ hv
  unfold asLocal
  intro hp hf hrev ha
  obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨"passphrase",.fresh⟩)).1 rfl
  simp [rule_Register_Source_Passphrase,asMark,asFields,asSel,Fact.subst,show σ ⟨"passphrase",.fresh⟩ = wN k from hk]
  refine ⟨⟨k,?_⟩, ?_,?_,?_⟩
  · exact .cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil))
  · exact asSafe_sk.2 (.inl (by decide))
  · exact asSafe_sk.2 (.inl (by decide))
  · simp [asConstructorRules]

theorem asLocal_transfer1 : ∀ n l (r : Rule) (σ : Subst), r ∈ [rule_APKE_MessageSpaceAdversary, rule_PKE_MessageSpaceAdversary, rule_ClientOut, rule_ServerOut, rule_ClientToServer, rule_ServerToClient, rule_AdversaryClientOut, rule_ServerCompromise, rule_Snapshot, rule_ServerToAdversaryClient, rule_ServerAdversaryFromClient, rule_ServerAdversaryToClient, rule_PQAttackerStart, rule_PQAttacker] → asLocal n l r σ := by
  intro n l r σ hr
  unfold asLocal
  intro hp hf hrev ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [rule_APKE_MessageSpaceAdversary, rule_PKE_MessageSpaceAdversary, rule_ClientOut, rule_ServerOut, rule_ClientToServer, rule_ServerToClient, rule_AdversaryClientOut, rule_ServerCompromise, rule_Snapshot, rule_ServerToAdversaryClient, rule_ServerAdversaryFromClient, rule_ServerAdversaryToClient, rule_PQAttackerStart, rule_PQAttacker, asMark,asFields,asSel,Fact.subst] at hp ⊢
  all_goals first | exact hp | exact hp.2

theorem asLocal_transfer2 : ∀ n l (r : Rule) (σ : Subst), r ∈ [rule_Reveal_Newsroom_Key, rule_Reveal_Journalist_SIG_Key, rule_Reveal_Journalist_Fetching, rule_Reveal_Journalist_APKE, rule_Reveal_Journalist_EPKE, rule_Reveal_Journalist_EAPKE, rule_Source_Query, rule_Source_ChallengeResponse, rule_Source_Recv, rule_Journalist_Query, rule_Journalist_ChallengeResponse, rule_Journalist_Recv, rule_ServerChallengeSuccess, rule_AdversarySubmit, rule_SubmissionAccess] → asLocal n l r σ := by
  intro n l r σ hr
  unfold asLocal
  intro hp hf hrev ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [rule_Reveal_Newsroom_Key, rule_Reveal_Journalist_SIG_Key, rule_Reveal_Journalist_Fetching, rule_Reveal_Journalist_APKE, rule_Reveal_Journalist_EPKE, rule_Reveal_Journalist_EAPKE, rule_Source_Query, rule_Source_ChallengeResponse, rule_Source_Recv, rule_Journalist_Query, rule_Journalist_ChallengeResponse, rule_Journalist_Recv, rule_ServerChallengeSuccess, rule_AdversarySubmit, rule_SubmissionAccess, asMark,asFields,asSel,Fact.subst] at hp ⊢
  all_goals try simp [asConstructorRules] at hp ⊢
  all_goals first | exact hp | exact hp.1 | exact hp.2 | exact hp.1.2 | exact hp.2.1 | exact hp.2.2 | skip

theorem asVal_pubSafe : ∀ {σ : Subst}, σ.valuation thy.sig → ∀ n qs x, asSafe n (asSeed n) qs (asPub σ x) := by
  intro σ hv n qs x
  obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨x,.pub⟩)).2 rfl
  change asSafe n (asSeed n) qs (σ ⟨x,.pub⟩)
  rw [hk]; apply asSafe_pub

theorem asLocal_revealS : ∀ n l (r : Rule) (σ : Subst), σ.valuation thy.sig → r ∈ [rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Reveal_Source_Passphrase] → asLocal n l r σ := by
  intro n l r σ hv hr
  unfold asLocal
  intro hp hf hrev ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals simp [rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Reveal_Source_Passphrase,asMark,asFields,asSel,Fact.subst] at hp ⊢
  all_goals try (obtain ⟨k,hk⟩ := hp; simp [asRC] at hk)
  · exact (asSafe_eq hk.1).2 (asSafe_sk.2 (.inl (by decide)))
  · exact (asSafe_eq hk.2.1).2 (asSafe_sk.2 (.inl (by decide)))
  · refine asReject_rev_key ⟨(hv.2 _).2,(hv.2 _).1⟩ (hv.1 _) hk.2.2 ?_
    apply hrev
    simp [rule_Reveal_Source_APKE,Fact.subst]
  · obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨"passphrase",.fresh⟩)).1 rfl
    rw [hk]; apply asNoRev_const
    apply hrev
    simp [rule_Reveal_Source_Passphrase,Fact.subst,hk,msrPair]

theorem asLocal_newKeys : ∀ n l (r : Rule) (σ : Subst), r ∈ [rule_Register_Newsroom_Key,rule_Journalist_Enrollment,rule_Journalist_Register_Ephemeral_Key] → asLocal n l r σ := by
  intro n l r σ hr
  unfold asLocal
  intro hp hf hrev ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl
  all_goals
    have hf' := hf (fun h => by have he := congrArg Rule.name h; contradiction)
    simp [rule_Register_Newsroom_Key,rule_Journalist_Enrollment,rule_Journalist_Register_Ephemeral_Key,asMark,asFields,asSel,Fact.subst]
    try simp [asConstructorRules]
    repeat' apply And.intro
    all_goals first | (apply hf'; simp [rule_Register_Newsroom_Key,rule_Journalist_Enrollment,rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]) | skip

theorem asLocal_serverCh : ∀ n l (σ : Subst), asLocal n l rule_ServerChallenge σ := by
  intro n l σ
  unfold asLocal
  intro hp hf hrev ha
  have hf' := hf (show rule_ServerChallenge ≠ asReg from fun h => by have hh := congrArg Rule.name h; contradiction)
  have hch := hf' (asFr σ "chall") (by simp [rule_ServerChallenge,Fact.subst,frFact])
  simp [rule_ServerChallenge,asMark,asFields,asSel,Fact.subst] at hp ⊢
  simp [asConstructorRules] at hp ⊢
  exact ⟨hch,hp⟩

theorem asLocal_outsider : ∀ n l (σ : Subst), l.head? = some (asSK n) → σ.valuation thy.sig → asLocal n l rule_APKE_OutsiderAuth1 σ := by
  intro n l σ hh hv
  unfold asLocal
  intro hp hf hrev ha
  obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨"y",.fresh⟩)).1 rfl
  simp [rule_APKE_OutsiderAuth1,asMark,asFields,asSel,Fact.subst,hk] at hp ⊢
  simp [asConstructorRules] at hp
  exact ⟨asSafe_ae_fresh hh hp.2.1 hp.2.2.1,hp.2.1⟩

theorem asLocal_sourceSend : ∀ n l (σ : Subst), σ.valuation thy.sig → asLocal n l rule_Source_Send σ := by
  intro n l σ hv
  unfold asLocal
  intro hp hf hrev ha
  have hf' := hf (show rule_Source_Send ≠ asReg from fun h => by have hh := congrArg Rule.name h; contradiction)
  have hmsg := hf' (asFr σ "msg") (by simp [rule_Source_Send,Fact.subst,frFact])
  have hx := hf' (asFr σ "x") (by simp [rule_Source_Send,Fact.subst,frFact])
  have hnr := asVal_pubSafe hv n (asQs n (asSeed n) l) "NR"
  simp [rule_Source_Send,asMark,asFields,asSel,Fact.subst]
  simp [asConstructorRules]
  exact ⟨⟨ha rfl,hmsg,hnr⟩,hmsg,hx⟩

theorem asSafe_ae_adversary : ∀ {n l a b p d i}, l.head? = some (asSK n) → msrMsg a → a.isGround = true → asIsSafe n l a → asIsSafe n l p → asIsSafe n l d → asIsSafe n l (wAE a b p d i) := by
  intro n l a b p d i hh ha hga hs hp hd
  apply asSafe_ae.2
  refine ⟨?_,hp,hd⟩
  intro h
  cases l with
  | nil => simp at hh
  | cons c l =>
    simp only [List.head?_cons,Option.some.injEq] at hh
    subst c
    have hh' := congrArg List.head? h
    simp only [asQs,List.map_cons,List.head?_cons,Option.some.injEq] at hh'
    have he := (asGround_qeq ha hga (asSK_msg n "apke") (by rfl)).1 hh'
    rcases asSafe_sk.1 ((asSafe_eq he).1 hs) with hf | hf <;> exact hf rfl

theorem asLocal_mdBasic : ∀ n l (r : Rule) (σ : Subst), σ.valuation thy.sig → r ∈ [MD.out,MD.inn,MD.fresh,MD.pub] → asLocal n l r σ := by
  intro n l r σ hv hr
  unfold asLocal
  intro hp hf hrev ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simpa [MD.out,asMark,asFields,asSel,Fact.subst,kFact] using hp
  · simpa [MD.inn,asMark,asFields,asSel,Fact.subst,kFact] using hp
  · have hf' := hf (fun h => by have hh := congrArg Rule.name h; contradiction)
    simp [MD.fresh,asMark,asFields,asSel,Fact.subst,kFact]
    apply hf'
    simp [MD.fresh,Fact.subst,frFact]
  · simp [MD.pub,asMark,asFields,asSel,Fact.subst,kFact]
    exact asVal_pubSafe hv n (asQs n (asSeed n) l) "x.0"

theorem asLocal_jSend : ∀ n l (σ : Subst), l.head? = some (asSK n) → σ.valuation thy.sig → asLocal n l rule_Journalist_Send σ := by
  intro n l σ hh hv
  unfold asLocal
  intro hp hf hrev ha
  have hf' := hf (show rule_Journalist_Send ≠ asReg from fun h => by have hh := congrArg Rule.name h; contradiction)
  have hmsg := hf' (asFr σ "msg") (by simp [rule_Journalist_Send,Fact.subst,frFact])
  have hx := hf' (asFr σ "x") (by simp [rule_Journalist_Send,Fact.subst,frFact])
  have hnr := asVal_pubSafe hv n (asQs n (asSeed n) l) "NR"
  obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨"j_apke_sk",.fresh⟩)).1 rfl
  have hae : asIsSafe n l (wAE (wN k) (asV σ "s_apke_pk") (wPair (wP "submission") (asFr σ "msg")) (asPub σ "NR") (asV σ "s_fetching_pk")) := asSafe_ae_fresh hh (asPair_safe.2 ⟨asSafe_pub _ _ _ _,hmsg⟩) hnr
  simp [rule_Journalist_Send,asMark,asFields,asSel,Fact.subst,hk] at hp ⊢
  simp [asConstructorRules]
  exact ⟨⟨⟨(asSafe_ae.1 hae).1,hmsg,hnr⟩,hp.1⟩,hmsg,hx⟩

theorem asAt_lt : ∀ {tr i f}, asAt tr i f → i < tr.length := by
  intro tr i f h
  obtain ⟨l,hl,-⟩ := h
  exact (List.getElem?_eq_some_iff.1 hl).1

theorem asLocal_protocol : ∀ n l (r : Rule) (σ : Subst), l.head? = some (asSK n) → σ.valuation thy.sig → r ∈ thy.rules → asLocal n l r σ := by
  intro n l r σ hh hv hr
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact asLocal_outsider _ _ _ hh hv | exact asLocal_jSend _ _ _ hh hv | exact asLocal_sourceSend _ _ _ hv | exact asLocal_regSource _ _ _ hv | exact asLocal_serverCh _ _ _ | (apply asLocal_transfer1; simp; done) | (apply asLocal_transfer2; simp; done) | (apply asLocal_newKeys; simp; done) | (apply asLocal_revealS _ _ _ _ hv; simp)

theorem asAt_eq : ∀ {tr i f g}, asAt tr i f → asFE g f → asAt tr i g := by
  intro tr i f g h e
  obtain ⟨l,hl,a,ha,he⟩ := h
  exact ⟨l,hl,a,ha,e.trans he⟩

theorem asWant_extend : ∀ {tr acts n l}, asWant tr n l → asWant (tr ++ [acts]) n l := by
  intro tr acts n l h
  obtain ⟨i,σ,hs,he,ha⟩ := h
  exact ⟨i,σ,hs,he,asAt_append.2 (.inl ha)⟩

theorem asPrefix_step : ∀ {S tr ns i f}, ASRun S tr ns → asAt tr i f → ∃ (S₀ S₁ : List Fact) (tr₀ : List (List Fact)) (ns₀ : List Term) (ri r : Rule) (σ : Subst) (acts : List Fact), ASRun S₀ tr₀ ns₀ ∧ LStep thy.equations thy.sig thy.protocol S₀ ri S₁ ∧ r ∈ thy.protocol ∧ σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ ri.acts = ↑acts ∧ i = tr₀.length ∧ (∃ g ∈ (r.subst σ).acts, asFE f g) ∧ (∀ j u, asAt (tr₀ ++ [acts]) j u → asAt tr j u) ∧ (∀ n, asProt n S tr ns → asProt n S₀ tr₀ ns₀) := by
  intro S tr ns i f h
  induction h with
  | nil => simp [asAt]
  | new k h hk he ih =>
    intro ha
    rcases asAt_append.1 ha with ha | ⟨-,g,hg,-⟩
    · obtain ⟨s,t,l,ns,ri,r,σ,ac,hr,hs,hm,hσ,heq,hac,hi,hf,hext,hp⟩ := ih ha
      exact ⟨s,t,l,ns,ri,r,σ,ac,hr,hs,hm,hσ,heq,hac,hi,hf,fun j u hj => asAt_append.2 (.inl (hext j u hj)),fun n hn => hp n (asProt_new hk he hn)⟩
    · simp at hg
  | @step S S' tl ns ri r σ acts h hr hσ he hs ha hc ih =>
    intro ht
    have hp n hn := (asProt_step (n := n) h hr hσ he hs ha hc hn).1
    rcases asAt_append.1 ht with ht | ⟨hi,g,hg,hfg⟩
    · obtain ⟨s,t,l,ns,ri,r,σ,ac,hr',hs',hm,hσ',heq,hac,hi,hf,hext,hp'⟩ := ih ht
      exact ⟨s,t,l,ns,ri,r,σ,ac,hr',hs',hm,hσ',heq,hac,hi,hf,fun j u hj => asAt_append.2 (.inl (hext j u hj)),fun n hn => hp' n (hp n hn)⟩
    · have hg' : g ∈ ri.acts := ha ▸ Multiset.mem_coe.2 hg
      obtain ⟨a,ha',hga⟩ := he.2.2.1.mem hg'
      exact ⟨S,S',tl,ns,ri,r,σ,acts,h,hs,hr,hσ,he,ha,hi,⟨a,ha',hfg.trans hga⟩,fun _ _ h => h,hp⟩

theorem asOrigin_recv : ∀ {r : Rule} {σ : Subst} {f : Fact}, r ∈ thy.protocol → f ∈ (r.subst σ).acts → f.symbol.name = "Journalist_Received" → r = rule_Journalist_Recv ∧ f = asJRec σ := by
  intro r σ f hr hf hn
  rw [Rule.subst_acts] at hf
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
  change g.symbol.name = "Journalist_Received" at hn
  have e : r = rule_Journalist_Recv := by
    by_contra hne
    have hh : ∀ a ∈ r.acts, a.symbol.name ≠ "Journalist_Received" := by
      rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
      · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | decide
      · decide
      · decide
      · decide
      · decide
      · simp [MD.fn]
    exact hh g hg hn
  subst r
  refine ⟨rfl,?_⟩
  simp [rule_Journalist_Recv] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction

theorem asOrigin_eph : ∀ {r : Rule} {σ : Subst} {f : Fact}, r ∈ thy.protocol → f ∈ (r.subst σ).concs → f.symbol.name = "Journalist_Ephemeral_Key" → r = rule_Journalist_Register_Ephemeral_Key ∧ f = wF "Journalist_Ephemeral_Key" [asPub σ "J",asFr σ "j_epke_sk",asFr σ "j_eapke_sk"] := by
  intro r σ f hr hf hn
  rw [Rule.subst_concs] at hf
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
  change g.symbol.name = "Journalist_Ephemeral_Key" at hn
  have e : r = rule_Journalist_Register_Ephemeral_Key := by
    by_contra hne
    have hh : ∀ a ∈ r.concs, a.symbol.name ≠ "Journalist_Ephemeral_Key" := by
      rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
      · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | decide
      · decide
      · decide
      · decide
      · decide
      · simp [MD.fn,kFact]
    exact hh g hg hn
  subst r
  refine ⟨rfl,?_⟩
  simp [rule_Journalist_Register_Ephemeral_Key] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> first | rfl | contradiction

theorem asLocal_mdFn : ∀ n l (f : FunctionSymbol) (σ : Subst), l.head? = some (asSK n) → σ.valuation thy.sig → f ∈ thy.sig.symbols → asLocal n l (MD.fn f) σ := by
  intro n l f σ hh hv hm
  unfold asLocal
  intro hp hf hrev ha
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [MD.fn,MD.args,List.range_succ,MD.x,asMark,asFields,asSel,Fact.subst,kFact] at hp ⊢
  all_goals try simp [asConstructorRules] at hp ⊢
  all_goals first | exact hp | exact hp.1 | exact hp.2 | (intro i; rfl) | skip
  all_goals first | (intro i; exact hp (2*i)) | (intro i; exact hp (2*i+1)) | (intro i; exact hp.1 i) | (intro i; exact hp.1 (2*i+1)) | (intro i; exact hp (2*i+2)) | (apply asSafe_kdf ⟨(hv.2 _).2,(hv.2 _).1⟩ (hv.1 _) hp) | skip
  · intro i
    change ((asEval n (asSeed n) (asQs n (asSeed n) l) (asV σ "x.0")).2 i ^^ (asEval n (asSeed n) (asQs n (asSeed n) l) (asV σ "x.1")).2 i) = false
    have h0 : (asEval n (asSeed n) (asQs n (asSeed n) l) (asV σ "x.0")).2 i = false := hp.1 i
    have h1 : (asEval n (asSeed n) (asQs n (asSeed n) l) (asV σ "x.1")).2 i = false := hp.2 i
    simp only [h0,h1]; rfl
  · have h := asSafe_ae_adversary (b := asV σ "x.1") (i := asV σ "x.4") hh ⟨(hv.2 ⟨"x.0",.msg⟩).2,(hv.2 ⟨"x.0",.msg⟩).1⟩ (hv.1 ⟨"x.0",.msg⟩) hp.1 hp.2.2.1 hp.2.2.2.1
    exact asSafe_ae.1 h

theorem asVal_msg : ∀ {σ : Subst}, σ.valuation thy.sig → ∀ v : Var, v.sort ≠ .temp → msrMsg (σ v) ∧ (σ v).isGround = true := by
  intro σ h ⟨s,sort⟩ hs
  refine ⟨?_,h.1 _⟩
  cases sort with
  | msg => exact ⟨(h.2 _).2,(h.2 _).1⟩
  | temp => exact (hs rfl).elim
  | fresh => obtain ⟨k,hk⟩ := (msrVal_const h (v := ⟨s,.fresh⟩)).1 rfl; rw [hk]; exact wConstMsg.2 k
  | pub => obtain ⟨k,hk⟩ := (msrVal_const h (v := ⟨s,.pub⟩)).2 rfl; rw [hk]; exact wConstMsg.1 k

theorem asSource_shape : ∀ {S tr ns p}, ASRun S tr ns → asExists tr (wF "Source" [p]) → ∃ n : String, weq p (wPk (asSK n)) ∧ asExists tr (asSource n) ∧ asHon tr (wPk (asSK n)) := by
  intro S tr ns p h ⟨i,hi⟩
  obtain ⟨s,s',tl,ns',ri,r,σ,acts,hr,hs,hm,hσ,he,ha,hidx,⟨f,hf,hq⟩,hext⟩ := asTrace_step h hi
  obtain ⟨rfl,n,hn,rfl⟩ := asOrigSource hm hσ hf (congrArg FactSymbol.name hq.1.symm)
  refine ⟨n, (Forall2.cons_iff _).1 hq.2 |>.1,⟨i,?_⟩,i,?_⟩
  · apply hext
    exact asAt_append.2 (.inr ⟨hidx,asActOf he ha hf⟩)
  · apply hext
    apply asAt_append.2
    refine .inr ⟨hidx,asActOf he ha ?_⟩
    simp [rule_Register_Source_Passphrase,Fact.subst,msrPair,show σ ⟨"passphrase",.fresh⟩ = wN n from hn]

theorem asSafe_run : ∀ {S tr ns n l}, ASRun S tr ns → l.head? = some (asSK n) → asValid l → asProt n S tr ns → asNoRev tr n → ¬ asWant tr n l → ∀ f ∈ S, asMark n (asQs n (asSeed n) l) f := by
  intro S tr ns n l h hh hl
  induction h with
  | nil => simp
  | new k h hk he ih =>
    intro hp hr hw f hf
    have hm := Multiset.mem_coe.2 hf
    rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact ih (asProt_new hk he hp) (fun ⟨i,hi⟩ => hr ⟨i,asAt_append.2 (.inl hi)⟩) (fun x => hw (asWant_extend x)) f (Multiset.mem_coe.1 hm)
    · simp [asMark,asFields,asSel,frFact]
  | @step S S' tr ns ri r σ acts h hr hσ he hs ha hc ih =>
    intro hp hnr hnw f hf
    obtain ⟨hp',hguard⟩ := asProt_step h hr hσ he hs ha hc hp
    have old := ih hp' (fun ⟨i,hi⟩ => hnr ⟨i,asAt_append.2 (.inl hi)⟩) (fun x => hnw (asWant_extend x))
    rcases hs.mem_succ hf with hf | hf
    · exact old f hf
    · obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem hf
      apply asMark_transfer hfg.symm
      have hsaf : asLocal n l r σ := by
        rcases Theory.mem_allRules.1 hr with hp | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
        · exact asLocal_protocol _ _ _ _ hh hσ hp
        · exact asLocal_mdBasic _ _ _ _ hσ (by simp)
        · exact asLocal_mdBasic _ _ _ _ hσ (by simp)
        · exact asLocal_mdBasic _ _ _ _ hσ (by simp)
        · exact asLocal_mdBasic _ _ _ _ hσ (by simp)
        · exact asLocal_mdFn _ _ _ _ hh hσ ha
      apply hsaf _ _ _ _ _ hg
      · intro u hu
        obtain ⟨p,hp,-,heq⟩ := asPremOf hs he hu
        exact asMark_transfer heq.symm (old _ hp)
      · intro hne t ht
        obtain ⟨p,hp,hpr,heq⟩ := asPremOf hs he ht
        obtain ⟨k,rfl,-⟩ := (asFr_run h).1 _ hp (congrArg FactSymbol.name heq.1.symm)
        apply (asSafe_eq ((Forall2.cons_iff _).1 heq.2).1).2
        exact asSafe_fresh.2 (fun e => hguard hne (e ▸ hpr))
      · intro u hu hEq
        obtain ⟨b,hb,hub⟩ := asActOf he ha hu
        exact hnr ⟨tr.length,asAt_append.2 (.inr ⟨rfl,b,hb,hEq.trans hub⟩)⟩
      · rintro rfl hEq
        apply hnw
        refine ⟨tr.length,σ,hσ,asQ_sargs (asValidSArgs hσ) hl hEq,asAt_append.2 (.inr ⟨rfl,asActOf he ha ?_⟩)⟩
        simp [rule_Source_Send,Fact.subst,asSSub]

abbrev asJKn (σ : Subst) := asFr σ "j_eapke_sk"
abbrev asJInfo (σ : Subst) := wG (asFr σ "j_fetching_sk")
abbrev asJPlain (σ : Subst) := asPt (wG (asV σ "k")) (asV σ "s_pke_pk") (asV σ "m")
abbrev asJDec (σ : Subst) (p : Term) := wF "APKE_Dec" [asV σ "ct1",p,asJKn σ,asPub σ "NR",asJInfo σ,asJPlain σ]
def asJArgs (n : String) (σ : Subst) : List Term := [asSK n,wPk (asJKn σ),asJPlain σ,asPub σ "NR",asJInfo σ]
abbrev asJCipher (n : String) (σ : Subst) := wAE (asSK n) (wPk (asJKn σ)) (asJPlain σ) (asPub σ "NR") (asJInfo σ)
abbrev asEph (σ : Subst) := wF "Journalist_Ephemeral_Key" [asPub σ "J",asFr σ "j_epke_sk", asJKn σ]
abbrev asSub (id d e a b c m : Term) := wF "SourceSubmission" [id,d,e,a,b,c,m]
abbrev asReceive (a b c d e m : Term) := wF "Journalist_Received" [a,b,c,d,e,m]
abbrev asBefore (tr : List (List Fact)) (j : Nat) (f : Fact) := ∃ i, i < j ∧ asAt tr i f

theorem asAtom_ground : ∀ {tr : List (List Fact)} {f g : Fact} {i : String} {j : Nat} {θ : Valuation thy.sig}, f.subst θ.1 = g → θ.1 ⟨i,.temp⟩ = tp (j+1) → asAt tr j g → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists tr) θ := by
  intro tr f g i j θ h ht ha
  rw [Formula.sat_act,h]
  exact ⟨j,ht,ha⟩

theorem asPlain_notbot : ∀ s p m, ¬ weq (asPt s p m) wBot := by
  intro s p m he
  have h := congrFun (Model.eval_sound (asTagModel_sat "submission") (fun _ _ => false) he) 0
  change true = false at h
  contradiction

theorem asPair_msg : ∀ {a b : Term}, msrMsg a → msrMsg b → msrMsg (wPair a b) := by
  intro a b ha hb
  refine ⟨rfl,?_⟩
  apply (Term.wellSorted_app _ _ _).2
  refine ⟨by simp [thy],rfl,?_⟩
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl <;> exact ⟨by first | exact ha.1 | exact hb.1,by first | exact ha.2 | exact hb.2⟩

theorem asPair_eq : ∀ {a b c d}, msrMsg a → msrMsg b → msrMsg c → msrMsg d → weq (wPair a b) (wPair c d) → weq a c ∧ weq b d := by
  intro a b c d ha hb hc hd h
  have aux (x : Bool) : weq (if x then a else b) (if x then c else d) := by
    apply EqE.trans (msrProj_ax x ha hb).symm
    apply EqE.trans _ (msrProj_ax x hc hd)
    cases x <;> apply EqE.app _ (.cons h .nil) <;> simp [msrProj,msrPair,thy,Term.wellSorted,ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]
    all_goals first | exact ⟨ha.2,hb.2⟩ | exact ⟨hc.2,hd.2⟩
  exact ⟨aux true,aux false⟩

theorem asValid_Jdec : ∀ (n : String) {σ : Subst}, σ.valuation thy.sig → asValid [asV σ "ct1",asSK n,asJKn σ,asPub σ "NR",asJInfo σ,asJPlain σ] := by
  intro n σ h t ht
  have hh : [asV σ "ct1",asSK n,asJKn σ,asPub σ "NR",asJInfo σ,asJPlain σ] = ([asV Term.var "ct1",asSK n,asJKn Term.var,asPub Term.var "NR",asJInfo Term.var,asJPlain Term.var] : List Term).map (Term.subst σ) := rfl
  rw [hh] at ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.1 ht
  have hx' : msrMsg x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl,by simp⟩
    · exact asSK_msg _ _
    · exact ⟨rfl,by simp⟩
    · exact ⟨rfl,by simp⟩
    · exact wExpMsg (wConstMsg.1 _) ⟨rfl,by simp⟩
    · exact asPair_msg (wConstMsg.1 _) (asPair_msg (wExpMsg (wConstMsg.1 _) ⟨rfl,by simp⟩) (asPair_msg ⟨rfl,by simp⟩ ⟨rfl,by simp⟩))
  exact ⟨msrMsg_subst h.2 _ hx',Term.ground_subst h.1 _⟩

theorem asEph_honest : ∀ {S tr ns}, ASRun S tr ns → ∀ {f a b c}, f ∈ S → asFE (wF "Journalist_Ephemeral_Key" [a,b,c]) f → msrMsg c → asHon tr (wPk c) := by
  intro S tr ns h
  induction h with
  | nil => simp
  | @new S S' tr ns k h hk he ih =>
    intro f a b c hf hq hc
    have hm := Multiset.mem_coe.2 hf
    rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm
    rcases hm with hm | rfl
    · obtain ⟨j,hj⟩ := ih (Multiset.mem_coe.1 hm) hq hc
      exact ⟨j,asAt_append.2 (.inl hj)⟩
    · have hbad : "Journalist_Ephemeral_Key" = "Fr" := congrArg FactSymbol.name hq.1
      contradiction
  | @step S S' tr ns ri r σ acts h hr hσ he hs ha hc ih =>
    intro f a b c hf hq hm
    rcases hs.mem_succ hf with hf | hf
    · obtain ⟨j,hj⟩ := ih hf hq hm
      exact ⟨j,asAt_append.2 (.inl hj)⟩
    · obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem hf
      have heq := hq.trans hfg
      obtain ⟨rfl,rfl⟩ := asOrigin_eph hr hg (congrArg FactSymbol.name heq.1.symm)
      have hkey : weq c (asJKn σ) := ((Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 heq.2).2).2).1
      have hm' := (asVal_msg hσ ⟨"j_eapke_sk",.fresh⟩ (by decide)).1
      have heq' : asFE (wH (wPk c)) (wH (wPk (asJKn σ))) := ⟨rfl,.cons (EqE.app _ (.cons hkey .nil) ((wCipher_pkmsg.1 hm).2) ((wCipher_pkmsg.1 hm').2)) .nil⟩
      refine ⟨tr.length,asAt_eq (asAt_append.2 (.inr ⟨rfl,asActOf he ha ?_⟩)) heq'⟩
      simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst]

theorem asAuth : ∀ {tr : List (List Fact)} {j : Nat} (c a b d i p : Dom thy.sig .msg), thy.Admissible (Trace.ofLists tr) → asAt tr j (wF "APKE_Dec" [c.1,wPk a.1,b.1,d.1,i.1,p.1]) → asHon tr (wPk a.1) → asHon tr (wPk b.1) → ¬ weq p.1 wBot → weq c.1 (wAE a.1 (wPk b.1) p.1 d.1 i.1) := by
  intro tr j c a b d i p had hdec ⟨t₂,h₂⟩ ⟨t₃,h₃⟩ hnb
  have h := had restriction_APKE_OutsiderAuth2 (by simp [thy])
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  have hr := h θ c a b d i p (wTime (j+1)) (wTime (t₂+1)) (wTime (t₃+1))
  apply hr
  exact ⟨⟨⟨asAtom_ground rfl rfl hdec,asAtom_ground rfl rfl h₂⟩,asAtom_ground rfl rfl h₃⟩,hnb⟩

theorem asValid_Jargs : ∀ (n : String) {σ : Subst}, σ.valuation thy.sig → asValid (asJArgs n σ) := by
  intro n σ h t ht
  have hh := asValid_Jdec n h
  simp only [asJArgs,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact hh _ (by simp)
  · have b := hh (asJKn σ) (by simp)
    exact ⟨wCipher_pkmsg.1 b.1,by simpa using b.2⟩
  · exact hh _ (by simp)
  · exact hh _ (by simp)
  · exact hh _ (by simp)

theorem asRecv_cipher : ∀ {S S' : List Fact} {tr tl : List (List Fact)} {ns : List Term} {ri : Rule} {σ : Subst} {acts : List Fact} {n : String}, ASRun S tl ns → LStep thy.equations thy.sig thy.protocol S ri S' → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (rule_Journalist_Recv.subst σ) → ri.acts = ↑acts → (∀ j f, asAt (tl ++ [acts]) j f → asAt tr j f) → thy.Admissible (Trace.ofLists tr) → asHon tr (wPk (asSK n)) → weq (asV σ "s_apke_pk") (wPk (asSK n)) → weq (asV σ "ct1") (asJCipher n σ) := by
  intro S S' tr tl ns ri σ acts n h hs hσ he ha hsub had hh hpub
  have hv := asValid_Jdec n hσ
  have v1 := hv (asV σ "ct1") (by simp)
  have v2 := hv (asSK n) (by simp)
  have v3 := hv (asJKn σ) (by simp)
  have v4 := hv (asPub σ "NR") (by simp)
  have v5 := hv (asJInfo σ) (by simp)
  have v6 := hv (asJPlain σ) (by simp)
  obtain ⟨f,hf,-,hfe⟩ := asPremOf hs he (f := asEph σ) (by simp [rule_Journalist_Recv,Fact.subst,asEph])
  obtain ⟨j,hj⟩ := asEph_honest h hf hfe v3.1
  have heph : asHon tr (wPk (asJKn σ)) := ⟨j,hsub _ _ (asAt_append.2 (.inl hj))⟩
  have hdec : asAt tr tl.length (asJDec σ (wPk (asSK n))) := by
    apply hsub
    apply asAt_append.2
    refine .inr ⟨rfl,?_⟩
    obtain ⟨g,hg,heq⟩ := asActOf he ha (f := asJDec σ (asV σ "s_apke_pk")) (by simp [rule_Journalist_Recv,Fact.subst,asJDec,asPt,msrPair])
    refine ⟨g,hg,?_⟩
    apply Fact.EqE.trans _ heq
    exact ⟨rfl,.cons (.refl _) (.cons hpub.symm (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil)))))⟩
  exact asAuth (wDom _ v1.1 v1.2) (wDom _ v2.1 v2.2) (wDom _ v3.1 v3.2) (wDom _ v4.1 v4.2) (wDom _ v5.1 v5.2) (wDom _ v6.1 v6.2) had hdec hh heph (asPlain_notbot _ _ _)

theorem asMatch_send : ∀ {n : String} {σ τ : Subst} {a b c d e m : Term}, σ.valuation thy.sig → τ.valuation thy.sig → asRC (asSArgs σ) (asJArgs n τ) → asFE (asReceive a b c d e m) (asJRec τ) → weq (asV τ "s_apke_pk") (wPk (asSK n)) → asFE (asSub (asFr σ "id") d e a b c m) (asSSub σ) := by
  intro n σ τ a b c d e m hσ hτ hs hr hpk
  have hs' := hs
  simp only [asSArgs,asJArgs,asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hs'
  rcases hs' with ⟨hkey,hj,hpt,hnr,hjf⟩
  have hmσ (x : String) := (asVal_msg hσ ⟨x,.msg⟩ (by intro h; cases h)).1
  have hmτ (x : String) := (asVal_msg hτ ⟨x,.msg⟩ (by intro h; cases h)).1
  have hgσ : msrMsg (wG (asV σ "s_fetching_sk")) := wExpMsg (wConstMsg.1 _) (hmσ _)
  have hgτ : msrMsg (wG (asV τ "k")) := wExpMsg (wConstMsg.1 _) (hmτ _)
  have hkσ := wCipher_pkmsg.1 (hmσ "s_pke_sk")
  have hfσ := (asVal_msg hσ ⟨"msg",.fresh⟩ (by decide)).1
  have hp1 := (asPair_eq (wConstMsg.1 _) (asPair_msg hgσ (asPair_msg hkσ hfσ)) (wConstMsg.1 _) (asPair_msg hgτ (asPair_msg (hmτ _) (hmτ _))) hpt).2
  obtain ⟨hfetch,hp2⟩ := asPair_eq hgσ (asPair_msg hkσ hfσ) hgτ (asPair_msg (hmτ _) (hmτ _)) hp1
  have hmsg := (asPair_eq hkσ hfσ (hmτ _) (hmτ _) hp2).2
  have hpub : weq (wPk (asV σ "s_apke_sk")) (wPk (asSK n)) := EqE.app _ (.cons hkey .nil) (wCipher_pkmsg.1 (hmσ _)).2 (wCipher_pkmsg.1 (asSK_msg n _)).2
  have hh := hr.2
  change asRC [a,b,c,d,e,m] [wPk (asJKn τ),asJInfo τ,asPub τ "NR",wG (asV τ "k"),asV τ "s_apke_pk",asV τ "m"] at hh
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hh
  rcases hh with ⟨ha,hb,hc,hd,he,hm⟩
  refine ⟨rfl,.cons (.refl _) (.cons (hd.trans hfetch.symm) (.cons (he.trans (hpk.trans hpub.symm)) (.cons (ha.trans hj.symm) (.cons (hb.trans hjf.symm) (.cons (hc.trans hnr.symm) (.cons (hm.trans hmsg.symm) .nil))))))⟩

theorem asCipher_origin : ∀ {S S' : List Fact} {tr : List (List Fact)} {ns : List Term} {ri : Rule} {σ : Subst} {n : String}, ASRun S tr ns → LStep thy.equations thy.sig thy.protocol S ri S' → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (rule_Journalist_Recv.subst σ) → asProt n S tr ns → asNoRev tr n → weq (asV σ "ct1") (asJCipher n σ) → asWant tr n (asJArgs n σ) := by
  classical
  intro S S' tr ns ri σ n h hs hσ he hp hr hc
  by_contra hw
  have hSafe := asSafe_run h (n := n) (l := asJArgs n σ) rfl (asValid_Jargs n hσ) hp hr hw
  let ctpacket := wPair (asV σ "ct1") (asV σ "ct2")
  let p := wF "Client_In" [asFr σ "sess",asPub σ "NR",ctpacket]
  obtain ⟨f,hf,-,hfp⟩ := asPremOf hs he (f := p) (by simp [p,ctpacket,rule_Journalist_Recv,Fact.subst,msrPair])
  have hm := asMark_transfer hfp.symm (hSafe _ hf)
  have hPair := hm.1 ctpacket (by simp [p,asFields,asSel])
  have hct : asIsSafe n (asJArgs n σ) (asV σ "ct1") := (asPair_safe.1 hPair).1
  have hEnc : asIsSafe n (asJArgs n σ) (asJCipher n σ) := (asSafe_eq hc).1 hct
  exact (asSafe_ae.1 hEnc).1 rfl

theorem asAgreement_raw : ∀ {S tr ns i a b c d e m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr i (asReceive a b c d e m) → ((∃ id : Dom thy.sig .msg, asBefore tr i (asSub id.1 d e a b c m)) ∨ ¬ asExists tr (wF "Source" [e])) ∨ asBefore tr i (wF "Reveal_Source_APKE" [e]) := by
  classical
  intro S tr ns i a b c d e m h had hrecv
  by_cases hsource : asExists tr (wF "Source" [e])
  · by_cases hrev : asBefore tr i (wF "Reveal_Source_APKE" [e])
    · exact .inr hrev
    · apply Or.inl; apply Or.inl
      obtain ⟨n,hpk,hsource',hhon⟩ := asSource_shape h hsource
      obtain ⟨s,s',tl,ns',ri,r,τ,acts,hp,hs,hm,hτ,he,ha,hidx,⟨f,hf,hq⟩,hext,hprot⟩ := asPrefix_step h hrecv
      obtain ⟨rfl,rfl⟩ := asOrigin_recv hm hf (congrArg FactSymbol.name hq.1.symm)
      have hargs := hq.2
      change asRC [a,b,c,d,e,m] [wPk (asJKn τ),asJInfo τ,asPub τ "NR",wG (asV τ "k"),asV τ "s_apke_pk",asV τ "m"] at hargs
      simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
      have hpub : weq (asV τ "s_apke_pk") (wPk (asSK n)) := (hargs.2.2.2.2.1).symm.trans hpk
      have hNo : asNoRev tl n := by
        rintro ⟨j,hj⟩
        apply hrev
        refine ⟨j,hidx ▸ asAt_lt hj,asAt_eq (hext _ _ (asAt_append.2 (.inl hj))) ?_⟩
        exact ⟨rfl,.cons hpk .nil⟩
      have hc := asRecv_cipher hp hs hτ he ha hext had hhon hpub
      have hWant := asCipher_origin hp hs hτ he (hprot n (.inl hsource')) hNo hc
      obtain ⟨j,σ,hσ,hEq,hj⟩ := hWant
      have hdom := asVal_msg hσ ⟨"id",.fresh⟩ (by decide)
      refine ⟨wDom (asFr σ "id") hdom.1 hdom.2,j,hidx ▸ asAt_lt hj,?_⟩
      exact asAt_eq (hext _ _ (asAt_append.2 (.inl hj))) (asMatch_send hσ hτ hEq hq hpub)
  · exact .inl (.inr hsource)

noncomputable def ajModel (n : String) (sg ct : List WQ) (vcheck : List WQ → Bool) : Model := by
  classical
  exact { V := WQ × (Nat → Bool)
          const := fun c => (wQconst c,fun _ => c == .fresh n)
          fn := fun f l => (wQapp f (l.map Prod.fst), match f.name,l with
            | "pair", [a,b] => msrPairVal a.2 b.2
            | "fst", [a] => fun i => a.2 (2*i)
            | "snd", [a] => fun i => a.2 (2*i+1)
            | "mult", [a,b] => fun i => a.2 i ^^ b.2 i
            | "inv", [a] => a.2
            | "exp", [a,_] => a.2
            | "senc", [a,_] => a.2
            | "sdec", [a,_] => a.2
            | "sign", [_,_] => fun _ => decide (l.map Prod.fst = sg)
            | "verify", [_,_,_] => fun _ => vcheck (l.map Prod.fst)
            | "true", [] => fun _ => vcheck []
            | "APKE_Enc", [_,_,a,b,_] => fun i => if i = 0 then decide (l.map Prod.fst = ct) else msrPairVal a.2 b.2 (i-1)
            | "APKE_Dec_Adversary", [a,_] => fun i => a.2 (2*i+1)
            | "APKE_AD", [a,_] => fun i => a.2 (2*i+2)
            | "PKE_Enc", [_,a] => a.2
            | "PKE_Dec_Adversary", [a,_] => a.2
            | _, _ => fun _ => false) }
noncomputable def ajQ (ts : List Term) := asQs "" (asSeed "") ts
noncomputable def ajEval (n : String) (sg ct : List WQ) := (ajModel n sg ct (fun _ => false)).eval (fun _ => (asSeed "",fun _ => false))
def ajSafe (n : String) (sg ct : List WQ) (t : Term) := ∀ i, (ajEval n sg ct t).2 i = false
noncomputable def ajCheck (l : List WQ) : Bool := by
  classical
  exact match l with
  | [s,m,p] => decide (∃ k : WQ, wQapp ⟨"pk",1⟩ [k] = p ∧ wQapp ⟨"sign",2⟩ [m,k] = s)
  | _ => true

noncomputable def ajM (n : String) (sg ct : List WQ) (vcheck : List WQ → Bool) : Model := { (ajModel n sg ct vcheck) with fn := fun f l => if f.name = "APKE_AD" then (wQapp f (l.map Prod.fst), fun i => (l[0]?.getD (asSeed "",fun _ => false)).2 (2*i+2)) else (ajModel n sg ct vcheck).fn f l }
noncomputable def ajE (n : String) (sg ct : List WQ) := (ajM n sg ct (fun _ => false)).eval (fun _ => (asSeed "",fun _ => false))
def ajS (n : String) (sg ct : List WQ) (t : Term) := ∀ i, (ajE n sg ct t).2 i = false

theorem ajFst_gen : ∀ n sg ct v ρ t, ((ajM n sg ct v).eval ρ t).1 = ((wTracked (asSeed "")).eval ρ t).1 := by
  intro n sg ct v ρ t
  let a : Term → WQ × (Nat → Bool) := (ajM n sg ct v).eval ρ
  let b : Term → WQ × (Nat → Bool) := (wTracked (asSeed "")).eval ρ
  refine Term.rec (motive_1 := fun t => (a t).1 = (b t).1) (motive_2 := fun ts => ts.map (fun t => (a t).1) = ts.map (fun t => (b t).1)) ?_ ?_ ?_ ?_ ?_ t
  · intro; rfl
  · intro; rfl
  · intro f ts ih
    have hfn (l : List (WQ × (Nat → Bool))) : ((ajM n sg ct v).fn f l).1 = wQapp f (l.map Prod.fst) := by
      by_cases h : f.name = "APKE_AD" <;> simp [ajM,h,ajModel]
    have h1 := congrArg (fun z : WQ × (Nat → Bool) => z.1) (Model.eval_app (ajM n sg ct v) ρ f ts)
    have h2 := congrArg (fun z : WQ × (Nat → Bool) => z.1) (Model.eval_app (wTracked (asSeed "")) ρ f ts)
    change (a (.app f ts)).1 = ((ajM n sg ct v).fn f (ts.map a)).1 at h1
    change (b (.app f ts)).1 = wQapp f ((ts.map b).map Prod.fst) at h2
    change (a (.app f ts)).1 = (b (.app f ts)).1
    calc
      _ = wQapp f ((ts.map a).map Prod.fst) := h1.trans (hfn _)
      _ = _ := by rw [h2,List.map_map,List.map_map]; exact congrArg (wQapp f) ih
  · rfl
  · intro s ts hs ht; simp only [List.map_cons,hs,ht]

inductive AJRun : List Fact → List (List Fact) → List Term → List (Option (Rule × Subst)) → Prop
| nil : AJRun [] [] [] []
| new {S S' : List Fact} {tr ns log} (k : String) : AJRun S tr ns log → wN k ∉ ns → (S' : Multiset Fact) = ↑S + {frFact (wN k)} → AJRun S' (tr ++ [[]]) (wN k :: ns) (log ++ [none])
| step {S S' tr ns log} {ri r : Rule} {σ : Subst} {acts : List Fact} : AJRun S tr ns log → r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑acts → (∀ c ∈ ri.concs, c.symbol.name ≠ "Fr") → AJRun S' (tr ++ [acts]) ns (log ++ [some (r,σ)])
abbrev ajLog := List (Option (Rule × Subst))
abbrev ajHas (log : ajLog) (r : Rule) (σ : Subst) := some (r,σ) ∈ log
abbrev ajFr (n : String) (r : Rule) (σ : Subst) := frFact (wN n) ∈ (r.subst σ).prems
abbrev ajNoPQ (tr : List (List Fact)) := ¬ asExists tr (wA "PQAttack")
abbrev ajNL := rule_Register_Newsroom_Key
abbrev ajJE := rule_Journalist_Enrollment
abbrev ajJS := rule_Journalist_Send
abbrev ajNLT (σ : Subst) := wF "LongTerm_Newsroom_Key" [asPub σ "NR",asFr σ "ltk"] true
abbrev ajNPT (σ : Subst) := wF "Public_Newsroom_Key" [asPub σ "NR",wPk (asFr σ "ltk")] true
abbrev ajJST (σ : Subst) := wF "LongTerm_Journalist_SIG_Key" [asPub σ "NR",asPub σ "J",asFr σ "j_sig_sk"] true
abbrev ajJAT (σ : Subst) := wF "LongTerm_Journalist_APKE_Key" [asPub σ "J",asFr σ "j_apke_sk"] true
abbrev ajRevN (nr : Term) := wF "Reveal_Newsroom_Key" [nr]
abbrev ajRevJ (nr pk : Term) := wF "Reveal_Journalist_SIG_Key" [nr,pk]
abbrev ajRevA (pk : Term) := wF "Reveal_Journalist_APKE" [pk]
abbrev ajRecv (a b c d m : Term) := wF "Source_Received" [a,b,c,d,m]
abbrev ajJSub (id a b c d e m : Term) := wF "JournalistSubmission" [id,a,b,c,d,e,m]
abbrev ajSRec (σ : Subst) := ajRecv (wPk (asV σ "s_apke_sk")) (wG (asV σ "s_fetching_sk")) (asV σ "j_apke_pk") (asPub σ "NR") (asV σ "m")
abbrev ajJAct (σ : Subst) := ajJSub (asFr σ "id") (wPk (asFr σ "j_apke_sk")) (asV σ "j_eapke_pk") (asPub σ "NR") (asV σ "s_apke_pk") (asV σ "s_fetching_pk") (asFr σ "msg")
abbrev ajSigN (σ : Subst) := wPair (wP "nr-sig") (wPk (asFr σ "j_sig_sk"))
abbrev ajSigJ (σ : Subst) := wPair (wP "j-sig-ltk") (wPair (wG (asFr σ "j_fetching_sk")) (wPk (asFr σ "j_apke_sk")))
abbrev ajSigE (σ : Subst) := wPair (wP "j-sig-eph") (wPair (wPk (asFr σ "j_epke_sk")) (wPk (asFr σ "j_eapke_sk")))
abbrev ajCArgs (σ : Subst) := [asFr σ "j_apke_sk",asV σ "s_apke_pk",wPair (wP "submission") (asFr σ "msg"),asPub σ "NR",asV σ "s_fetching_pk"]
abbrev ajNMsg (σ : Subst) := wPair (wP "nr-sig") (asV σ "j_sig_pk")
abbrev ajJMsg (σ : Subst) := wPair (wP "j-sig-ltk") (wPair (asV σ "j_fetching_pk") (asV σ "j_apke_pk"))

theorem ajSat : ∀ n sg ct v, (∀ a b : WQ, v [wQapp ⟨"sign",2⟩ [a,b],a,wQapp ⟨"pk",1⟩ [b]] = v []) → (ajM n sg ct v).Satisfies thy.equations := by
  intro n sg ct v hv e he ρ
  apply Prod.ext
  · exact (ajFst_gen ..).trans ((congrArg Prod.fst (wTracked_sat (asSeed "") e he ρ)).trans (ajFst_gen ..).symm)
  · have hl (p q : Nat → Bool) (i : Nat) : msrPairVal p q (2*i) = p i := by
      have h : (2*i)%2 = 0 ∧ (2*i)/2 = i := by omega
      simp [msrPairVal,h.1,h.2]
    have hr (p q : Nat → Bool) (i : Nat) : msrPairVal p q (2*i+1) = q i := by
      have h : (2*i+1)%2 ≠ 0 ∧ (2*i+1)/2 = i := by omega
      simp [msrPairVal,h.1,h.2]
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> funext i
    all_goals first | rfl | apply hl | apply hr | apply Bool.xor_comm | apply Bool.xor_assoc | apply Bool.xor_false | apply Bool.xor_self | apply hv | (change (if _ then _ else _) = _; split <;> first | omega | (simp only [Nat.add_sub_cancel]; apply hl) | (rw [show 2*i+2-1 = 2*i+1 by omega]; apply hr))

theorem ajRun_as : ∀ {S tr ns log}, AJRun S tr ns log → ASRun S tr ns := by
  intro S tr ns log h; induction h with
  | nil => exact .nil
  | new k _ hk he ih => exact .new k ih hk he
  | step _ hr hv he hs ha hc ih => exact .step ih hr hv he hs ha hc

theorem ajRun_log : ∀ {S tr ns}, ASRun S tr ns → ∃ log, AJRun S tr ns log := by
  intro S tr ns h; induction h with
  | nil => exact ⟨[],.nil⟩
  | new k _ hk he ih => obtain ⟨_,hl⟩ := ih; exact ⟨_,.new k hl hk he⟩
  | step _ hr hv he hs ha hc ih => obtain ⟨_,hl⟩ := ih; exact ⟨_,.step hl hr hv he hs ha hc⟩

theorem ajLog_fact : ∀ {S tr ns log}, AJRun S tr ns log → ∀ r σ, ajHas log r σ → σ.valuation thy.sig ∧ ∀ f ∈ (r.subst σ).acts, asExists tr f := by
  intro S tr ns log h
  induction h with
  | nil => simp
  | new k h hk he ih =>
    intro r σ hm
    simp only [List.mem_append,List.mem_singleton,Option.some_ne_none,or_false] at hm
    obtain ⟨hv,hh⟩ := ih r σ hm
    exact ⟨hv,fun f hf => let ⟨j,hj⟩ := hh f hf; ⟨j,asAt_append.2 (.inl hj)⟩⟩
  | @step S S' tr ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro u τ hm
    simp only [List.mem_append,List.mem_singleton,Option.some.injEq,Prod.mk.injEq] at hm
    rcases hm with hm | ⟨rfl,rfl⟩
    · obtain ⟨hv,hh⟩ := ih u τ hm
      exact ⟨hv,fun f hf => let ⟨j,hj⟩ := hh f hf; ⟨j,asAt_append.2 (.inl hj)⟩⟩
    · exact ⟨hv,fun f hf => ⟨tr.length,asAt_append.2 (.inr ⟨rfl,asActOf he ha hf⟩)⟩⟩

theorem ajLog_spent : ∀ {S tr ns log}, AJRun S tr ns log → ∀ n r σ, ajHas log r σ → ajFr n r σ → wN n ∈ ns ∧ frFact (wN n) ∉ S := by
  intro S tr ns log h
  induction h with
  | nil => simp
  | @new S S' tr ns log k h hk he ih =>
    intro n r σ hm hf
    simp only [List.mem_append,List.mem_singleton,Option.some_ne_none,or_false] at hm
    obtain ⟨hn,hs⟩ := ih n r σ hm hf
    refine ⟨List.mem_cons_of_mem _ hn,?_⟩
    intro hm
    have hm' := Multiset.mem_coe.2 hm
    rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm'
    rcases hm' with hm' | hm'
    · exact hs (Multiset.mem_coe.1 hm')
    · have hnk : n = k := by simpa [frFact] using hm'
      exact hk (hnk ▸ hn)
  | @step S S' tr ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro n u τ hm hf
    simp only [List.mem_append,List.mem_singleton,Option.some.injEq,Prod.mk.injEq] at hm
    rcases hm with hm | ⟨rfl,rfl⟩
    · obtain ⟨hn,hf⟩ := ih n u τ hm hf
      refine ⟨hn,?_⟩
      intro hg; rcases hs.mem_succ hg with hg | hg
      · exact hf hg
      · exact hc _ hg rfl
    · have hi := asFr_run (ajRun_as h)
      obtain ⟨hfp,hfs⟩ := asFreshPrem hi hs he hf
      have hn : wN n ∈ ns := by
        obtain ⟨k,hk,hkn⟩ := hi.1 _ hfs rfl
        have hnk : n = k := by simpa [frFact] using hk
        exact hnk.symm ▸ hkn
      refine ⟨hn,?_⟩
      have hcnt := asStep_count n hs hc
      have hb := hi.2 n
      have hpos := Multiset.count_pos.2 hfp
      intro hm
      have hh := Multiset.count_pos.2 (Multiset.mem_coe.2 hm)
      omega

theorem ajFact_origin : ∀ {S tr ns log f}, AJRun S tr ns log → f ∈ S → f.symbol.name ≠ "Fr" → ∃ r σ, r ∈ thy.protocol ∧ ajHas log r σ ∧ σ.valuation thy.sig ∧ ∃ g ∈ (r.subst σ).concs, asFE f g := by
  intro S tr ns log f h
  induction h with
  | nil => simp
  | @new S S' tr ns log k h hk he ih =>
    intro hf hne
    have hm := Multiset.mem_coe.2 hf
    rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm
    rcases hm with hm | rfl
    · obtain ⟨r,σ,hr,hl,hv,hh⟩ := ih (Multiset.mem_coe.1 hm) hne
      exact ⟨r,σ,hr,List.mem_append_left _ hl,hv,hh⟩
    · exact (hne rfl).elim
  | @step S S' tr ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro hf hn
    rcases hs.mem_succ hf with hf | hf
    · obtain ⟨r,σ,hr,hl,hv,hh⟩ := ih hf hn
      exact ⟨r,σ,hr,List.mem_append_left _ hl,hv,hh⟩
    · exact ⟨r,σ,hr,by simp,hv,he.2.2.2.mem hf⟩

def ajFields (s : String) (l : List Term) := if s ∈ (["NonPQSecKey", "LongTerm_Newsroom_Key", "LongTerm_Journalist_SIG_Key", "LongTerm_Journalist_APKE_Key", "LongTerm_Journalist_FETCHING_Key"] : List String) then [] else if s = "Passphrase" then l.drop 1 else asFields s l
def ajMark (n : String) (sg ct : List WQ) (f : Fact) : Prop := ∀ t ∈ ajFields f.symbol.name f.args, ajS n sg ct t
def ajSigRows (r : Rule) (σ : Subst) : List (List Term) := if r.name = "Journalist_Enrollment" then [[ajSigN σ,asFr σ "nr_sk"],[ajSigJ σ,asFr σ "j_sig_sk"]] else if r.name = "Journalist_Register_Ephemeral_Key" then [[ajSigE σ,asFr σ "j_sig_sk"]] else []
def ajCipherRows (r : Rule) (σ : Subst) : List (List Term) := if r.name = "Journalist_Send" then [ajCArgs σ] else if r.name = "Source_Send" then [asSArgs σ] else if r.name = "APKE_OutsiderAuth1" then [[asFr σ "y",wPk (asFr σ "x"),asV σ "pt",asV σ "ad",asV σ "info"]] else []
def ajExpose (r : Rule) (σ : Subst) : List Term := if r.name = "Reveal_Newsroom_Key" then [asFr σ "ltk"] else if r.name = "Reveal_Journalist_SIG_Key" then [asFr σ "j_sig_sk"] else if r.name = "Reveal_Journalist_APKE" then [asFr σ "j_apke_sk"] else if r.name = "Reveal_Journalist_Fetching" then [asFr σ "j_fetching_sk"] else []
def ajGuard (n : String) (sg ct : List WQ) (r : Rule) (σ : Subst) : Prop := (∀ l ∈ ajSigRows r σ, ajQ l ≠ sg) ∧ (∀ l ∈ ajCipherRows r σ, ajQ l ≠ ct) ∧ (∀ t ∈ ajExpose r σ, t ≠ wN n) ∧ r ≠ rule_PQAttacker
def ajLocal (n : String) (sg ct : List WQ) (r : Rule) (σ : Subst) : Prop := (∀ f ∈ (r.subst σ).prems, ajMark n sg ct f) → (∀ t, frFact t ∈ (r.subst σ).prems → ajS n sg ct t) → ajGuard n sg ct r σ → ∀ f ∈ (r.subst σ).concs, ajMark n sg ct f
abbrev ajGoodSig (n : String) (sg : List WQ) := sg = [] ∨ ∃ m, sg = ajQ [m,wN n]
abbrev ajGoodCt (n : String) (ct : List WQ) := ct = [] ∨ ∃ l, ct = ajQ (wN n :: l)

theorem ajLog_unique : ∀ {S tr ns log}, AJRun S tr ns log → ∀ n r σ u τ, ajHas log r σ → ajFr n r σ → ajHas log u τ → ajFr n u τ → r = u ∧ σ = τ := by
  intro S tr ns log h
  induction h with
  | nil => simp
  | new k h hk he ih =>
    intro n r σ u τ h1 h2 h3 h4
    simp only [List.mem_append,List.mem_singleton,Option.some_ne_none,or_false] at h1 h3
    exact ih n r σ u τ h1 h2 h3 h4
  | @step S S' tr ns log ri v δ acts h hr hv he hs ha hc ih =>
    intro n r σ u τ h1 h2 h3 h4
    simp only [List.mem_append,List.mem_singleton,Option.some.injEq,Prod.mk.injEq] at h1 h3
    rcases h1 with h1 | ⟨rfl,rfl⟩ <;> rcases h3 with h3 | ⟨rfl,rfl⟩
    · exact ih n r σ u τ h1 h2 h3 h4
    · exact ((ajLog_spent h n r σ h1 h2).2 (asFreshPrem (asFr_run (ajRun_as h)) hs he h4).2).elim
    · exact ((ajLog_spent h n u τ h3 h4).2 (asFreshPrem (asFr_run (ajRun_as h)) hs he h2).2).elim
    · exact ⟨rfl,rfl⟩

theorem ajE_fst : ∀ n sg ct t, (ajE n sg ct t).1 = (asEval "" (asSeed "") [] t).1 := by
  intro n sg ct t
  exact (ajFst_gen n sg ct (fun _ => false) (fun _ => (asSeed "",fun _ => false)) t).trans (asEval_fst "" (asSeed "") [] t).symm

theorem ajS_eq : ∀ {n sg ct t u}, weq t u → (ajS n sg ct t ↔ ajS n sg ct u) := by
  intro n sg ct t u h
  have he : ajE n sg ct t = ajE n sg ct u := Model.eval_sound (ajSat n sg ct (fun _ => false) (by simp)) (fun _ => (asSeed "",fun _ => false)) h
  simp only [ajS,he]

theorem ajEval_ground : ∀ n sg ct v ρ t (ht : msrMsg t), t.isGround = true → ((ajM n sg ct v).eval ρ t).1 = wClass t ht := by
  intro n sg ct v ρ t ht hg
  exact (ajFst_gen _ _ _ _ ρ t).trans ((wQeval (asSeed "") ρ t ht (wGround_only _ hg)).trans (Quotient.sound (EqE.of_eq (wGround_subst_id _ hg _))))

theorem ajS_fresh : ∀ {n sg ct k}, ajS n sg ct (wN k) ↔ k ≠ n := by
  intro n sg ct k
  change (∀ _ : Nat, ((Const.fresh k == Const.fresh n) : Bool) = false) ↔ k ≠ n
  constructor
  · intro h e; subst k; simpa using h 0
  · intro h i; simpa using h

theorem ajS_pair : ∀ {n sg ct a b}, ajS n sg ct (wPair a b) ↔ ajS n sg ct a ∧ ajS n sg ct b := by
  intro n sg ct a b
  change (∀ i, msrPairVal (ajE n sg ct a).2 (ajE n sg ct b).2 i = false) ↔ _
  constructor
  · intro h; constructor <;> intro i
    · have hh := h (2*i); rwa [msrPairVal,show (2*i)%2 = 0 by omega,if_pos rfl,show (2*i)/2 = i by omega] at hh
    · have hh := h (2*i+1); rwa [msrPairVal,if_neg (show (2*i+1)%2 ≠ 0 by omega),show (2*i+1)/2 = i by omega] at hh
  · rintro ⟨ha,hb⟩ i; unfold msrPairVal; split; exact ha _; exact hb _

theorem ajS_shapes : ∀ n sg ct a b c, (ajS n sg ct (wExp a b) ↔ ajS n sg ct a) ∧ (ajS n sg ct (msrSenc a b) ↔ ajS n sg ct a) ∧ (ajS n sg ct (wPE a b) ↔ ajS n sg ct b) ∧ ajS n sg ct (wPk a) ∧ ajS n sg ct (wKdf a) ∧ ajS n sg ct (wVer a b c) ∧ (∀ s, ajS n sg ct (wP s)) := by
  intros; exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem ajS_sign : ∀ {n sg ct a b}, ajS n sg ct (wSign a b) ↔ ajQ [a,b] ≠ sg := by
  classical
  intro n sg ct a b
  change (∀ _ : Nat, decide ([(ajE n sg ct a).1,(ajE n sg ct b).1] = sg) = false) ↔ _
  simp only [ajE_fst,ajQ,asQs,List.map_cons,List.map_nil,decide_eq_false_iff_not]
  exact ⟨fun h => h 0,fun h _ => h⟩

theorem ajS_ae : ∀ {n sg ct a b p d i}, ajS n sg ct (wAE a b p d i) ↔ ajQ [a,b,p,d,i] ≠ ct ∧ ajS n sg ct p ∧ ajS n sg ct d := by
  classical
  intro n sg ct a b p d i
  change (∀ j, (if j = 0 then decide ([(ajE n sg ct a).1,(ajE n sg ct b).1,(ajE n sg ct p).1,(ajE n sg ct d).1,(ajE n sg ct i).1] = ct) else (ajE n sg ct (wPair p d)).2 (j-1)) = false) ↔ _
  simp only [ajE_fst,ajQ,asQs,List.map_cons,List.map_nil,← ajS_pair]
  constructor
  · intro h
    refine ⟨by simpa using h 0,?_⟩
    intro j; simpa using h (j+1)
  · rintro ⟨h,hpd⟩ j
    by_cases hj : j = 0
    · simp [hj,h]
    · simpa [hj] using hpd (j-1)

theorem ajVerify : ∀ {s m p k}, (msrMsg s ∧ s.isGround = true) → (msrMsg m ∧ m.isGround = true) → (msrMsg p ∧ p.isGround = true) → (msrMsg k ∧ k.isGround = true) → weq p (wPk k) → weq (wVer s m p) wTrue → weq s (wSign m k) := by
  classical
  intro s m p k hs hm hp hk he hv
  let ρ : Var → WQ × (Nat → Bool) := fun _ => (asSeed "",fun _ => false)
  let A : Term → WQ × (Nat → Bool) := (ajM "" [] [] ajCheck).eval ρ
  have sat := ajSat "" [] [] ajCheck (by intro a b; change decide _ = true; exact decide_eq_true ⟨b,rfl,rfl⟩)
  have h := congrFun (congrArg (fun x : WQ × (Nat → Bool) => x.2) (Model.eval_sound sat ρ hv)) 0
  change ajCheck [(A s).1,(A m).1,(A p).1] = true at h
  have eval (t) (ht : msrMsg t) (hg : t.isGround = true) : (A t).1 = wClass t ht := ajEval_ground "" [] [] ajCheck ρ t ht hg
  rw [eval s hs.1 hs.2,eval m hm.1 hm.2,eval p hp.1 hp.2] at h
  change decide (∃ q : WQ, wQapp ⟨"pk",1⟩ [q] = wClass p hp.1 ∧ wQapp ⟨"sign",2⟩ [wClass m hm.1,q] = wClass s hs.1) = true at h
  obtain ⟨q,hp',hs'⟩ := of_decide_eq_true h
  obtain ⟨⟨u,hu⟩,rfl⟩ := Quotient.exists_rep q
  have hpu := wCipher_pkmsg.1 hu
  have hsu : msrMsg (wSign m u) := by
    refine ⟨rfl,?_⟩
    simpa [Term.wellSorted,thy,msrMsg] using And.intro hm.1 hu
  rw [wQapp_eq _ _ _ hpu (.cons ⟨hu,rfl⟩ .nil)] at hp'
  rw [wQapp_eq _ _ _ hsu (.cons ⟨hm.1,rfl⟩ (.cons ⟨hu,rfl⟩ .nil))] at hs'
  let δ := Subst.ofList []
  have hd : δ.valuation thy.sig := Subst.valuation_ofList _ (by simp)
  have hpk : weq (wPk (u.subst δ)) (wPk k) := by
    have h0 : weq (wPk u) (wPk k) := (Quotient.exact hp').trans he
    simpa only [Term.subst_app',List.map_cons,List.map_nil,wGround_subst_id k hk.2] using (EqE.subst h0 hd.2)
  have hku := wPk_cancel (msrMsg_subst hd.2 _ hu) hk.1 (Term.ground_subst hd.1 _) hk.2 hpk
  have hsg : weq (wSign m (u.subst δ)) s := by
    have h0 : weq (wSign m u) s := Quotient.exact hs'
    simpa only [Term.subst_app',List.map_cons,List.map_nil,wGround_subst_id m hm.2,wGround_subst_id s hs.2] using (EqE.subst h0 hd.2)
  exact hsg.symm.trans (wBinaryCong "sign" (by simp [thy]) hm.1 (msrMsg_subst hd.2 _ hu) hm.1 hk.1 (.refl _) hku)

theorem ajVal_fresh : ∀ {σ : Subst}, σ.valuation thy.sig → ∀ {n sg ct x}, asFr σ x ≠ wN n → ajS n sg ct (asFr σ x) := by
  intro σ hv n sg ct x h
  obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨x,.fresh⟩)).1 rfl
  have hh : asFr σ x = wN k := hk
  rw [hh]; exact ajS_fresh.2 (fun e => h (hh.trans (congrArg wN e)))

theorem ajVal_pub : ∀ {σ : Subst}, σ.valuation thy.sig → ∀ n sg ct x, ajS n sg ct (asPub σ x) := by
  intro σ hv n sg ct x
  obtain ⟨k,h⟩ := (msrVal_const hv (v := ⟨x,.pub⟩)).2 rfl
  have hh : asPub σ x = wP k := h
  rw [hh]; intro i; rfl

theorem ajQ_cancel : ∀ {a b}, (msrMsg a ∧ a.isGround = true) → (msrMsg b ∧ b.isGround = true) → ajQ [a] = ajQ [b] → weq a b := by
  intro a b ha hb h
  have h' := asQ_sargs (n := "") (seed := asSeed "") (l := [a]) (u := [b]) (by intro x hx; simp at hx; subst x; exact ha) (by intro x hx; simp at hx; subst x; exact hb) h
  exact (Forall2.cons_iff _).1 h' |>.1

theorem ajAt_step : ∀ {tl : List (List Fact)} {ri r : Rule} {σ : Subst} {acts : List Fact} {g : Fact}, ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = ↑acts → g ∈ (r.subst σ).acts → asAt (tl ++ [acts]) tl.length g := by
  intro tl ri r σ acts g he ha hg
  exact asAt_append.2 (.inr ⟨rfl,asActOf he ha hg⟩)

theorem ajMark_transfer : ∀ {n sg ct f g}, asFE f g → ajMark n sg ct f → ajMark n sg ct g := by
  intro n sg ct f g he h
  have htake : ∀ {a b : List Term}, asRC a b → asRC (a.take 1) (b.take 1) := by
    intro a b hh; cases hh with
    | nil => exact .nil
    | cons h _ => exact .cons h .nil
  have hsel : List.Forall₂ weq (ajFields f.symbol.name f.args) (ajFields g.symbol.name g.args) := by
    rw [he.1]
    unfold ajFields asFields asSel
    split; exact .nil
    split; exact asRC_drop he.2 1
    split; exact htake (asRC_drop he.2 2)
    split; exact he.2
    split; exact asRC_drop he.2 _
    split; exact asRC_drop he.2 _
    exact .nil
  have hm : ∀ {a b : List Term}, asRC a b → (∀ t ∈ a, ajS n sg ct t) → ∀ u ∈ b, ajS n sg ct u := by
    intro a b hh
    induction hh with
    | nil => simp
    | cons hq _ ih =>
      intro h u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact (ajS_eq hq).1 (h _ (by simp))
      · exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) u hu
  exact hm hsel h

theorem ajValid_shapes : (∀ {a b}, (msrMsg a ∧ a.isGround = true) → (msrMsg b ∧ b.isGround = true) → (msrMsg (wPair a b) ∧ (wPair a b).isGround = true) ∧ (msrMsg (wExp a b) ∧ (wExp a b).isGround = true)) ∧ (∀ {a}, (msrMsg a ∧ a.isGround = true) → msrMsg (wPk a) ∧ (wPk a).isGround = true) ∧ (∀ c : Const, c.sort ≼ .msg → msrMsg (.const c) ∧ (Term.const c).isGround = true) := by
  refine ⟨?_,?_,?_⟩
  · intro a b ha hb
    exact ⟨⟨asPair_msg ha.1 hb.1,by simp [ha.2,hb.2,msrPair]⟩,⟨wExpMsg ha.1 hb.1,by simp [ha.2,hb.2]⟩⟩
  · intro a ha; exact ⟨wCipher_pkmsg.1 ha.1,by simp [ha.2]⟩
  · intro c h; exact ⟨⟨h,by simp⟩,rfl⟩

theorem ajConstructor : ∀ n sg ct, (∀ a b, ajS n sg ct (.app ⟨"pair",2⟩ [a,b]) ↔ ajS n sg ct a ∧ ajS n sg ct b) ∧ (∀ a b, ajS n sg ct (.app ⟨"exp",2⟩ [a,b]) ↔ ajS n sg ct a) ∧ (∀ a b, ajS n sg ct (.app ⟨"senc",2⟩ [a,b]) ↔ ajS n sg ct a) ∧ (∀ a b, ajS n sg ct (.app ⟨"PKE_Enc",2⟩ [a,b]) ↔ ajS n sg ct b) ∧ (∀ a, ajS n sg ct (.app ⟨"pk",1⟩ [a])) ∧ (∀ p, ajS n sg ct (.const (.pub p))) ∧ (∀ a b, ajS n sg ct (.app ⟨"sign",2⟩ [a,b]) ↔ ajQ [a,b] ≠ sg) ∧ (∀ a b p d i, ajS n sg ct (.app ⟨"APKE_Enc",5⟩ [a,b,p,d,i]) ↔ ajQ [a,b,p,d,i] ≠ ct ∧ ajS n sg ct p ∧ ajS n sg ct d) ∧ (∀ a, ajS n sg ct (.app ⟨"kdf",1⟩ [a])) := by
  intros; exact ⟨fun _ _ => ajS_pair,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => ajS_sign,fun _ _ _ _ _ => ajS_ae,fun _ _ => rfl⟩

theorem ajLocal_md : ∀ n sg ct r σ, σ.valuation thy.sig → r ∈ [MD.out,MD.inn,MD.fresh,MD.pub] → ajLocal n sg ct r σ := by
  intro n sg ct r σ hv hr
  unfold ajLocal
  intro hp hf hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · simpa [MD.out,ajMark,ajFields,asFields,asSel,Fact.subst,kFact] using hp
  · simpa [MD.inn,ajMark,ajFields,asFields,asSel,Fact.subst,kFact] using hp
  · simp [MD.fresh,ajMark,ajFields,asFields,asSel,Fact.subst,kFact]
    apply hf; simp [MD.fresh,Fact.subst,frFact]
  · simp [MD.pub,ajMark,ajFields,asFields,asSel,Fact.subst,kFact]
    exact ajVal_pub hv n sg ct "x.0"

theorem ajNoPQ_prefix : ∀ {tr tl acts}, thy.Admissible (Trace.ofLists tr) → (∀ j f, asAt (tl ++ [acts]) j f → asAt tr j f) → asAt tr tl.length (wPre) → ajNoPQ tl := by
  intro tr tl acts had hext hpre
  rintro ⟨i,hi⟩
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  have h := had restriction_PQAttacker (by simp [thy]) θ (wTime (i+1)) (wTime (tl.length+1))
  have hh := h ⟨asAtom_ground rfl rfl (hext _ _ (asAt_append.2 (.inl hi))),asAtom_ground rfl rfl hpre⟩
  change _ < _ at hh
  rw [Valuation.time_of_eq (q := (tl.length : Rat)+1) rfl,Valuation.time_of_eq (q := (i : Rat)+1) rfl] at hh
  have hn := Rat.natCast_lt_natCast.1 (Rat.add_lt_add_right.1 hh)
  exact (Nat.not_lt_of_ge (Nat.le_of_lt hn)) (asAt_lt hi)

theorem ajRestr_eq : ∀ {tr i a b}, thy.Admissible (Trace.ofLists tr) → (msrMsg a ∧ a.isGround = true) → (msrMsg b ∧ b.isGround = true) → asAt tr i (wE a b) → weq a b := by
  intro tr i a b had ha hb hi
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  have h := had restriction_Eq (by simp [thy]) θ (wDom a ha.1 ha.2) (wDom b hb.1 hb.2) (wTime (i+1))
  exact h (asAtom_ground rfl rfl hi)

theorem ajLocal_transport : ∀ n sg ct r σ, σ.valuation thy.sig → r ∈ [rule_APKE_MessageSpaceAdversary, rule_PKE_MessageSpaceAdversary, rule_ClientOut, rule_ServerOut, rule_ClientToServer, rule_ServerToClient, rule_AdversaryClientOut, rule_ServerCompromise, rule_Snapshot, rule_ServerToAdversaryClient, rule_ServerAdversaryFromClient, rule_ServerAdversaryToClient, rule_PQAttackerStart, rule_PQAttacker, rule_Reveal_Newsroom_Key, rule_Reveal_Journalist_SIG_Key, rule_Reveal_Journalist_Fetching, rule_Reveal_Journalist_APKE, rule_Reveal_Journalist_EPKE, rule_Reveal_Journalist_EAPKE, rule_Source_Query, rule_Source_ChallengeResponse, rule_Source_Recv, rule_Journalist_Query, rule_Journalist_ChallengeResponse, rule_Journalist_Recv, rule_ServerChallengeSuccess, rule_AdversarySubmit, rule_SubmissionAccess] → ajLocal n sg ct r σ := by
  intro n sg ct r σ hv hr
  unfold ajLocal
  intro hp hf hg
  have hex := hg.2.2.1
  have hpq := hg.2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (hpq rfl).elim | skip
  all_goals simp [rule_APKE_MessageSpaceAdversary,rule_PKE_MessageSpaceAdversary,rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_Reveal_Newsroom_Key,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_EAPKE,rule_Source_Query,rule_Source_ChallengeResponse,rule_Source_Recv,rule_Journalist_Query,rule_Journalist_ChallengeResponse,rule_Journalist_Recv,rule_ServerChallengeSuccess,rule_AdversarySubmit,rule_SubmissionAccess,ajMark,ajFields,asFields,asSel,Fact.subst,ajConstructor] at hp ⊢
  all_goals first | exact hp | exact hp.2 | exact hp.1.2 | exact hp.2.1 | exact hp.1 | exact hp.2.2 | (apply ajVal_fresh hv; apply hex; simp [ajExpose,rule_Reveal_Newsroom_Key,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE])

theorem ajExactFr_count : ∀ {S S' : List Fact} {ri r : Rule} {σ : Subst} {ns : List Term}, asFrInv S ns → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (r.subst σ) → ∀ k, Multiset.count (frFact (wN k)) (r.subst σ).prems ≤ 1 := by
  classical
  intro S S' ri r σ ns hfr hs he k
  have hcount : ∀ {a b : Multiset Fact}, a.Rel asFE b → (∀ f ∈ a, f ∈ S) → Multiset.count (frFact (wN k)) b ≤ Multiset.count (frFact (wN k)) a := by
    intro a b hab
    induction b using Multiset.induction_on generalizing a with
    | empty => simp
    | cons q qs ih =>
      intro hm
      obtain ⟨p,ps,hpq,hh,rfl⟩ := Multiset.rel_cons_right.1 hab
      have hh' := ih hh (fun f hf => hm f (Multiset.mem_cons_of_mem hf))
      by_cases hq : q = frFact (wN k)
      · subst q
        obtain ⟨j,rfl,-⟩ := hfr.1 p (hm _ (by simp)) (congrArg FactSymbol.name hpq.1)
        have hkj := asFreshEq (Forall2.cons_iff _ |>.1 hpq.2 |>.1)
        subst j
        simpa [Multiset.count_cons] using Nat.succ_le_succ hh'
      · rw [Multiset.count_cons_of_ne (Ne.symm hq)]
        exact hh'.trans (Multiset.le_iff_count.1 (Multiset.le_cons_self _ _) _)
  have h1 := hcount he.2.1 (fun f hf => hs.mem_prem hf)
  have h2 : Multiset.count (frFact (wN k)) ri.prems = Multiset.count (frFact (wN k)) (lfacts ri.prems) := by
    rw [lfacts,Multiset.count_filter]; rfl
  rw [h2] at h1
  obtain ⟨-, -, -, -, -, -, hle, -⟩ := hs
  exact h1.trans ((Multiset.le_iff_count.1 hle _).trans (hfr.2 _))

theorem ajMd_rows : ∀ {n s c a b p d i}, ajGoodSig n s → ajGoodCt n c → (msrMsg a ∧ a.isGround = true) → (msrMsg b ∧ b.isGround = true) → ajS n s c a → ajS n s c b → (ajQ [a,b] ≠ s) ∧ (ajQ [a,b,p,d,i] ≠ c) := by
  intro n s c a b p d i hs hc ha hb hsa hsb
  have hl (t : Term) (ht : msrMsg t ∧ t.isGround = true) (hz : ajS n s c t) : ajQ [t] ≠ ajQ [wN n] := by
    intro he
    exact ajS_fresh.1 ((ajS_eq (ajQ_cancel ht ⟨wConstMsg.2 n,rfl⟩ he)).1 hz) rfl
  constructor
  · intro h; rcases hs with rfl | ⟨m,rfl⟩
    · simp [ajQ,asQs] at h
    · apply hl b hb hsb
      simp only [ajQ,asQs,List.map_cons,List.map_nil,List.cons.injEq] at h ⊢
      exact h.2
  · intro h; rcases hc with rfl | ⟨l,rfl⟩
    · simp [ajQ,asQs] at h
    · apply hl a ha hsa
      simp only [ajQ,asQs,List.map_cons,List.map_nil,List.cons.injEq] at h ⊢
      exact ⟨h.1,trivial⟩

theorem ajLog_premcount : ∀ {S tr ns log}, AJRun S tr ns log → ∀ r σ, ajHas log r σ → ∀ k, Multiset.count (frFact (wN k)) (r.subst σ).prems ≤ 1 := by
  intro S tr ns log h
  induction h with
  | nil => simp
  | new k h hk he ih =>
    intro r σ hm
    simp only [List.mem_append,List.mem_singleton,Option.some_ne_none,or_false] at hm
    exact ih r σ hm
  | @step S S' tr ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro u τ hm
    simp only [List.mem_append,List.mem_singleton,Option.some.injEq,Prod.mk.injEq] at hm
    rcases hm with hm | ⟨rfl,rfl⟩
    · exact ih u τ hm
    · exact ajExactFr_count (asFr_run (ajRun_as h)) hs he

def ajKeySpecs : List (String × String) := [("Public_Newsroom_Key","Register_Newsroom_Key"),("LongTerm_Newsroom_Key","Register_Newsroom_Key"),("LongTerm_Source_Key","Register_Source_Passphrase"),("LongTerm_Journalist_SIG_Key","Journalist_Enrollment"),("LongTerm_Journalist_APKE_Key","Journalist_Enrollment"),("LongTerm_Journalist_FETCHING_Key","Journalist_Enrollment"),("PQAttacker","PQAttackerStart")]
abbrev ajKeyNames := ajKeySpecs.map Prod.fst
abbrev ajJFT (σ : Subst) := wF "LongTerm_Journalist_FETCHING_Key" [asPub σ "J",asFr σ "j_fetching_sk"] true
abbrev ajST (σ : Subst) := wF "LongTerm_Source_Key" [wKdf (wPair (wP "fetch") (asFr σ "passphrase")),wKdf (wPair (wP "pke") (asFr σ "passphrase")),wKdf (wPair (wP "apke") (asFr σ "passphrase"))] true
abbrev ajStIn (σ : Subst) := wF "LongTerm_Source_Key" [asV σ "s_fetching_sk",asV σ "s_pke_sk",asV σ "s_apke_sk"] true
abbrev ajBundle (σ : Subst) := wPair (asV σ "j_sig_pk") (wPair (asV σ "j_fetching_pk") (wPair (asV σ "j_apke_pk") (wPair (asV σ "sig_j_sig_pk") (asV σ "sig_j_ltk"))))
abbrev ajSRCipher (n : String) (σ : Subst) := wAE (wN n) (wPk (asV σ "s_apke_sk")) (wPair (wP "submission") (asV σ "m")) (asPub σ "NR") (wG (asV σ "s_fetching_sk"))
abbrev ajSRArgs (n : String) (σ : Subst) := [wN n,wPk (asV σ "s_apke_sk"),wPair (wP "submission") (asV σ "m"),asPub σ "NR",wG (asV σ "s_fetching_sk")]

theorem ajPlain_notbot : ∀ m, ¬ weq (wPair (wP "submission") m) wBot := by
  intro m h
  have hh := congrFun (Model.eval_sound (asTagModel_sat "submission") (fun _ _ => false) h) 0
  change true = false at hh
  contradiction

theorem ajLocal_build : ∀ n sg ct r σ, σ.valuation thy.sig → r ∈ [rule_APKE_OutsiderAuth1,rule_Register_Newsroom_Key,rule_Register_Source_Passphrase,rule_Reveal_Source_Passphrase,rule_Journalist_Enrollment,rule_Journalist_Register_Ephemeral_Key,rule_Source_Send,rule_Journalist_Send,rule_ServerChallenge] → ajLocal n sg ct r σ := by
  intro n sg ct r σ hv hr
  unfold ajLocal
  intro hp hf hg
  have hn := ajVal_pub hv n sg ct "NR"
  have hsg := hg.1
  have hct := hg.2.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [rule_APKE_OutsiderAuth1,rule_Register_Newsroom_Key,rule_Register_Source_Passphrase,rule_Reveal_Source_Passphrase,rule_Journalist_Enrollment,rule_Journalist_Register_Ephemeral_Key,rule_Source_Send,rule_Journalist_Send,rule_ServerChallenge,ajMark,ajFields,asFields,asSel,Fact.subst,ajConstructor] at hp ⊢
  all_goals repeat' apply And.intro
  all_goals first | exact hp | exact hp.1 | exact hp.2 | exact hp.2.1 | exact hp.2.2.1 | exact hn | (apply hsg; simp [ajSigRows,rule_Journalist_Enrollment,rule_Journalist_Register_Ephemeral_Key,msrPair,asFr,asPub]; done) | (apply hct; simp [ajCipherRows,rule_APKE_OutsiderAuth1,rule_Source_Send,rule_Journalist_Send,msrPair,asFr,asPub,asV]; done) | (apply hf; simp [frFact,Fact.subst,rule_Register_Source_Passphrase,rule_Source_Send,rule_Journalist_Send,rule_ServerChallenge,rule_Journalist_Register_Ephemeral_Key]; done)

theorem ajLog_prem_origin : ∀ {S tr ns log r σ}, AJRun S tr ns log → ajHas log r σ → ∀ f ∈ (r.subst σ).prems, f.symbol.name ≠ "Fr" → ∃ u τ, ajHas log u τ ∧ u ∈ thy.protocol ∧ τ.valuation thy.sig ∧ ∃ g ∈ (u.subst τ).concs, asFE f g := by
  intro S tr ns log r σ h
  induction h with
  | nil => simp
  | new k h hk he ih =>
    intro hm f hf hn
    simp only [List.mem_append,List.mem_singleton,Option.some_ne_none,or_false] at hm
    obtain ⟨u,τ,hu,hr,hv,hh⟩ := ih hm f hf hn
    exact ⟨u,τ,List.mem_append_left _ hu,hr,hv,hh⟩
  | @step S S' tr ns log ri v δ acts h hr hv he hs ha hc ih =>
    intro hm f hf hn
    simp only [List.mem_append,List.mem_singleton,Option.some.injEq,Prod.mk.injEq] at hm
    rcases hm with hm | ⟨rfl,rfl⟩
    · obtain ⟨u,τ,hu,hr,hv,hh⟩ := ih hm f hf hn
      exact ⟨u,τ,List.mem_append_left _ hu,hr,hv,hh⟩
    · obtain ⟨p,hp,-,heq⟩ := asPremOf hs he hf
      obtain ⟨u,τ,hr,hu,hv,g,hg,hpg⟩ := ajFact_origin h hp (by rw [← heq.1]; exact hn)
      exact ⟨u,τ,List.mem_append_left _ hu,hr,hv,g,hg,heq.trans hpg⟩

theorem ajOrigin_recv : ∀ {r : Rule} {σ : Subst} {f : Fact}, r ∈ thy.protocol → f ∈ (r.subst σ).acts → f.symbol.name = "Source_Received" → r = rule_Source_Recv ∧ f = ajSRec σ := by
  intro r σ f hr hf hn
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
  change g.symbol.name = "Source_Received" at hn
  have e : r = rule_Source_Recv := by
    by_contra hne
    have hh : ∀ a ∈ r.acts, a.symbol.name ≠ "Source_Received" := by
      rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
      · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | decide
      · decide
      · decide
      · decide
      · decide
      · simp [MD.fn]
    exact hh g hg hn
  subst r
  refine ⟨rfl,?_⟩
  simp [rule_Source_Recv] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction

abbrev ajValid (t : Term) : Prop := msrMsg t ∧ t.isGround = true
abbrev ajSelNR (σ : Subst) := asPub σ "NR"
abbrev ajNS (σ : Subst) := asFr σ "ltk"
abbrev ajJG (σ : Subst) := asFr σ "j_sig_sk"
abbrev ajJA (σ : Subst) := asFr σ "j_apke_sk"
abbrev ajJF (σ : Subst) := asFr σ "j_fetching_sk"
def ajOwner (n : String) (r : Rule) (σ : Subst) : Prop := (r = ajNL ∧ ajNS σ = wN n) ∨ (r = ajJE ∧ (ajJG σ = wN n ∨ ajJA σ = wN n))
abbrev ajRevNIn (σ : Subst) := wF "LongTerm_Newsroom_Key" [asPub σ "NR",asFr σ "ltk"] true
abbrev ajRevJIn (σ : Subst) := wF "LongTerm_Journalist_SIG_Key" [asPub σ "NR",asPub σ "A",asFr σ "j_sig_sk"] true
abbrev ajRevAIn (σ : Subst) := wF "LongTerm_Journalist_APKE_Key" [asPub σ "A",asFr σ "j_apke_sk"] true
abbrev ajRevFIn (σ : Subst) := wF "LongTerm_Journalist_FETCHING_Key" [asPub σ "A",asFr σ "j_fetching_sk"] true

theorem ajKey_origin : ∀ {r : Rule} {σ : Subst} {g : Fact}, r ∈ thy.protocol → g ∈ (r.subst σ).concs → g.symbol.name ∈ ajKeyNames → (r = ajNL ∧ (g = ajNLT σ ∨ g = ajNPT σ)) ∨ (r = asReg ∧ g = ajST σ) ∨ (r = ajJE ∧ (g = ajJST σ ∨ g = ajJAT σ ∨ g = ajJFT σ)) ∨ (r = rule_PQAttackerStart ∧ g = wF "PQAttacker" [] true) := by
  intro r σ g hr hg hn
  obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.1 hg
  clear hg
  change f.symbol.name ∈ ajKeyNames at hn
  rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (exfalso; exact (show ∀ f ∈ _, f.symbol.name ∉ ajKeyNames from by decide) f hf hn) | skip
    · simp [rule_PQAttackerStart] at hf; subst f; exact .inr (.inr (.inr ⟨rfl,rfl⟩))
    · simp [rule_Register_Newsroom_Key] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact .inl ⟨rfl,.inl rfl⟩ | exact .inl ⟨rfl,.inr rfl⟩ | (exfalso; simpa [ajKeySpecs] using hn)
    · simp [rule_Register_Source_Passphrase] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      all_goals first | exact .inr (.inl ⟨rfl,rfl⟩) | (exfalso; simpa [ajKeySpecs] using hn)
    · simp [rule_Journalist_Enrollment] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact .inr (.inr (.inl ⟨rfl,.inl rfl⟩)) | exact .inr (.inr (.inl ⟨rfl,.inr (.inl rfl)⟩)) | exact .inr (.inr (.inl ⟨rfl,.inr (.inr rfl)⟩)) | (exfalso; simpa [ajKeySpecs] using hn)
  all_goals first | (exfalso; exact (show ∀ f ∈ _, f.symbol.name ∉ ajKeyNames from by decide) f hf hn) | (simp [MD.fn] at hf; subst f; simp [ajKeySpecs,kFact] at hn)

theorem ajNoSignature_tags : ∀ {a b : Term} {s t : String}, msrMsg a → msrMsg b → s ≠ t → ¬ weq (wPair (wP s) a) (wPair (wP t) b) := by
  intro a b s t ha hb hne h
  have hp := (asPair_eq (wConstMsg.1 _) ha (wConstMsg.1 _) hb h).1
  have h' := congrFun (Model.eval_sound (asTagModel_sat s) (fun _ _ => false) hp) 0
  change (Const.pub s == Const.pub s) = (Const.pub t == Const.pub s) at h'
  simp [Ne.symm hne] at h'

theorem ajLocal_fn : ∀ n s c f σ, ajGoodSig n s → ajGoodCt n c → σ.valuation thy.sig → f ∈ thy.sig.symbols → ajLocal n s c (MD.fn f) σ := by
  intro n s c f σ hc1 hc2 hv hm
  unfold ajLocal
  intro hp hf hg
  have hval (x : String) := asVal_msg hv ⟨x,.msg⟩ (by change TSort.msg ≠ TSort.temp; decide)
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [MD.fn,MD.args,List.range_succ,MD.x,ajMark,ajFields,asFields,asSel,Fact.subst,kFact,ajConstructor] at hp ⊢
  all_goals first | exact hp | exact hp.1 | exact hp.2 | (intro i; rfl) | (intro i; exact hp (2*i)) | (intro i; exact hp (2*i+1)) | (intro i; exact hp.1 i) | (intro i; exact hp.1 (2*i+1)) | (intro i; exact hp (2*i+2)) | skip
  · intro i
    exact (congrArg₂ Bool.xor (hp.1 i) (hp.2 i))
  · exact (ajMd_rows (p := wBot) (d := wBot) (i := wBot) hc1 hc2 (hval _) (hval _) hp.1 hp.2).1
  · exact ⟨(ajMd_rows hc1 hc2 (hval _) (hval _) hp.1 hp.2.1).2,hp.2.2.1,hp.2.2.2.1⟩

theorem ajKey_state : ∀ {S tr ns log f}, AJRun S tr ns log → f ∈ S → f.symbol.name ∈ ajKeyNames → ∃ r σ, ajHas log r σ ∧ σ.valuation thy.sig ∧ ((r = ajNL ∧ (asFE f (ajNLT σ) ∨ asFE f (ajNPT σ))) ∨ (r = asReg ∧ asFE f (ajST σ)) ∨ (r = ajJE ∧ (asFE f (ajJST σ) ∨ asFE f (ajJAT σ) ∨ asFE f (ajJFT σ))) ∨ (r = rule_PQAttackerStart ∧ asFE f (wF "PQAttacker" [] true))) := by
  intro S tr ns log f h hf hn
  obtain ⟨r,σ,hr,hh,hv,g,hg,he⟩ := ajFact_origin h hf (by intro h; rw [h] at hn; exact (show "Fr" ∉ ajKeyNames from by decide) hn)
  refine ⟨r,σ,hh,hv,?_⟩
  have hgn : g.symbol.name ∈ ajKeyNames := (congrArg FactSymbol.name he.1) ▸ hn
  rcases ajKey_origin hr hg hgn with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl | rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | exact .inl ⟨rfl,.inl he⟩ | exact .inl ⟨rfl,.inr he⟩ | exact .inr (.inl ⟨rfl,he⟩) | exact .inr (.inr (.inl ⟨rfl,.inl he⟩)) | exact .inr (.inr (.inl ⟨rfl,.inr (.inl he)⟩)) | exact .inr (.inr (.inl ⟨rfl,.inr (.inr he)⟩)) | exact .inr (.inr (.inr ⟨rfl,he⟩))

theorem ajKey_log : ∀ {S tr ns log r σ f}, AJRun S tr ns log → ajHas log r σ → f ∈ (r.subst σ).prems → f.symbol.name ∈ ajKeyNames → ∃ u τ, ajHas log u τ ∧ τ.valuation thy.sig ∧ ((u = ajNL ∧ (asFE f (ajNLT τ) ∨ asFE f (ajNPT τ))) ∨ (u = asReg ∧ asFE f (ajST τ)) ∨ (u = ajJE ∧ (asFE f (ajJST τ) ∨ asFE f (ajJAT τ) ∨ asFE f (ajJFT τ))) ∨ (u = rule_PQAttackerStart ∧ asFE f (wF "PQAttacker" [] true))) := by
  intro S tr ns log r σ f h hl hf hn
  obtain ⟨u,τ,hh,hr,hv,g,hg,he⟩ := ajLog_prem_origin h hl f hf (by intro h; rw [h] at hn; exact (show "Fr" ∉ ajKeyNames from by decide) hn)
  refine ⟨u,τ,hh,hv,?_⟩
  have hgn : g.symbol.name ∈ ajKeyNames := (congrArg FactSymbol.name he.1) ▸ hn
  rcases ajKey_origin hr hg hgn with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl | rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | exact .inl ⟨rfl,.inl he⟩ | exact .inl ⟨rfl,.inr he⟩ | exact .inr (.inl ⟨rfl,he⟩) | exact .inr (.inr (.inl ⟨rfl,.inl he⟩)) | exact .inr (.inr (.inl ⟨rfl,.inr (.inl he)⟩)) | exact .inr (.inr (.inl ⟨rfl,.inr (.inr he)⟩)) | exact .inr (.inr (.inr ⟨rfl,he⟩))

theorem ajV_subst : ∀ {σ : Subst}, σ.valuation thy.sig → ∀ {t}, msrMsg t → ajValid (t.subst σ) := by
  intro σ hv t ht; exact ⟨msrMsg_subst hv.2 _ ht,Term.ground_subst hv.1 _⟩

theorem ajQ_rows : ∀ {l k}, asValid l → asValid k → ajQ l = ajQ k → asRC l k := by
  intro l k hl hk h; exact asQ_sargs hl hk h

theorem ajLocal_claim : ∀ {n sg ct r σ}, ajOwner n r σ → ajGuard n sg ct r σ → ∀ f ∈ (r.subst σ).concs, ajMark n sg ct f := by
  intro n sg ct r σ ho hg
  have hsg := hg.1
  rcases ho with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · simp [rule_Register_Newsroom_Key,ajMark,ajFields,asFields,asSel,Fact.subst,ajConstructor]
  · simp [rule_Journalist_Enrollment,ajMark,ajFields,asFields,asSel,Fact.subst,ajConstructor]
    constructor <;> apply hsg <;> simp [ajSigRows,rule_Journalist_Enrollment,msrPair,asFr,asPub]

theorem ajOwner_fr : ∀ {n r σ}, ajOwner n r σ → ajFr n r σ := by
  intro n r σ h
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h | h⟩
  all_goals unfold ajFr
  all_goals rw [← h]
  all_goals simp [rule_Register_Newsroom_Key,rule_Journalist_Enrollment,Fact.subst,frFact]

theorem ajLog_noPQ : ∀ {S tr ns log}, AJRun S tr ns log → ajNoPQ tr → ∀ σ, ¬ ajHas log rule_PQAttacker σ := by
  intro S tr ns log h hn σ hl
  obtain ⟨u,τ,hm,hv,hcases⟩ := ajKey_log h hl (f := wF "PQAttacker" [] true) (by simp [rule_PQAttacker,Fact.subst]) (by decide)
  rcases hcases with ⟨_,hh | hh⟩ | ⟨_,hh⟩ | ⟨_,hh | hh | hh⟩ | ⟨rfl,hh⟩
  all_goals try (have bad := congrArg FactSymbol.name hh.1; simp [ajST,ajNLT,ajNPT,ajJST,ajJAT,ajJFT,wF] at bad; done)
  exact hn ((ajLog_fact h _ _ hm).2 _ (by simp [rule_PQAttackerStart,Fact.subst]))

theorem ajSource_shape_state : ∀ {S tr ns log S' ri} {r : Rule} {σ : Subst}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (r.subst σ) → ajStIn σ ∈ (r.subst σ).prems → ∃ k, asRC (ajStIn σ).args [asSK k "fetch",asSK k "pke",asSK k] ∧ asHon tr (wPk (asSK k)) := by
  intro S tr ns log S' ri r σ h hs he hf
  obtain ⟨p,hp,-,hq⟩ := asPremOf hs he hf
  obtain ⟨u,τ,hl,hv,hcases⟩ := ajKey_state h hp (by rw [← hq.1]; change "LongTerm_Source_Key" ∈ ajKeyNames; decide)
  rcases hcases with ⟨_,hh | hh⟩ | ⟨rfl,hh⟩ | ⟨_,hh | hh | hh⟩ | ⟨_,hh⟩
  all_goals have heq := hq.trans hh
  all_goals try (have bad := congrArg FactSymbol.name heq.1; simp [ajStIn,ajNLT,ajNPT,ajJST,ajJAT,ajJFT,wF] at bad; done)
  obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨"passphrase",.fresh⟩)).1 rfl
  have hk' : asFr τ "passphrase" = wN k := hk
  refine ⟨k,?_,?_⟩
  · have he := heq.2
    change asRC (ajStIn σ).args [wKdf (wPair (wP "fetch") (asFr τ "passphrase")),wKdf (wPair (wP "pke") (asFr τ "passphrase")),wKdf (wPair (wP "apke") (asFr τ "passphrase"))] at he
    rwa [hk'] at he
  · apply (ajLog_fact h _ _ hl).2
    simp [rule_Register_Source_Passphrase,Fact.subst,← hk',msrPair,asFr]

theorem ajSource_shape_log : ∀ {S tr ns log r σ}, AJRun S tr ns log → ajHas log r σ → ajStIn σ ∈ (r.subst σ).prems → ∃ k, asRC (ajStIn σ).args [asSK k "fetch",asSK k "pke",asSK k] := by
  intro S tr ns log r σ h hl hf
  obtain ⟨u,τ,hm,hv,hcases⟩ := ajKey_log h hl hf (by change "LongTerm_Source_Key" ∈ ajKeyNames; decide)
  rcases hcases with ⟨_,hh | hh⟩ | ⟨rfl,hh⟩ | ⟨_,hh | hh | hh⟩ | ⟨_,hh⟩
  all_goals try (have bad := congrArg FactSymbol.name hh.1; simp [ajStIn,ajNLT,ajNPT,ajJST,ajJAT,ajJFT,wF] at bad; done)
  obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨"passphrase",.fresh⟩)).1 rfl
  have hk' : asFr τ "passphrase" = wN k := hk
  refine ⟨k,?_⟩
  have he := hh.2
  change asRC (ajStIn σ).args [wKdf (wPair (wP "fetch") (asFr τ "passphrase")),wKdf (wPair (wP "pke") (asFr τ "passphrase")),wKdf (wPair (wP "apke") (asFr τ "passphrase"))] at he
  rwa [hk'] at he

theorem ajEnrolled_distinct : ∀ {S tr ns log σ n}, AJRun S tr ns log → ajHas log ajJE σ → (ajJG σ = wN n → ajJA σ ≠ wN n ∧ ajJF σ ≠ wN n) ∧ (ajJA σ = wN n → ajJF σ ≠ wN n) := by
  classical
  intro S tr ns log σ n h hm
  have hc := ajLog_premcount h _ _ hm n
  change Multiset.count (frFact (wN n)) (([wF "LongTerm_Newsroom_Key" [asPub σ "NR",asFr σ "nr_sk"] true,frFact (ajJG σ),frFact (ajJF σ),frFact (ajJA σ)] : List Fact) : Multiset Fact) ≤ 1 at hc
  change Multiset.count (frFact (wN n)) (_ ::ₘ _ ::ₘ _ ::ₘ _ ::ₘ 0) ≤ 1 at hc
  simp only [Multiset.count_cons,Multiset.count_zero] at hc
  constructor
  · intro hg; constructor <;> intro he <;> simp [hg,he] at hc <;> omega
  · intro ha hf; simp [ha,hf] at hc; omega

theorem ajNews_origin : ∀ {S S' tr ns log ri σ}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Recv.subst σ) → ∃ τ, ajHas log ajNL τ ∧ τ.valuation thy.sig ∧ weq (asPub σ "NR") (asPub τ "NR") ∧ weq (asV σ "nr_pk") (wPk (ajNS τ)) := by
  intro S S' tr ns log ri σ h hs he
  obtain ⟨p,hp,-,hq⟩ := asPremOf hs he (f := wF "Public_Newsroom_Key" [asPub σ "NR",asV σ "nr_pk"] true) (by simp [rule_Source_Recv,Fact.subst])
  obtain ⟨u,τ,hl,hv,hh⟩ := ajKey_state h hp (by rw [← hq.1]; change "Public_Newsroom_Key" ∈ ajKeyNames; decide)
  rcases hh with ⟨rfl,hb | hb⟩ | ⟨_,hb⟩ | ⟨_,hb | hb | hb⟩ | ⟨_,hb⟩
  all_goals have hh := hq.trans hb
  all_goals try (have bad := congrArg FactSymbol.name hh.1; simp [wF,ajNLT,ajST,ajJST,ajJAT,ajJFT] at bad; done)
  refine ⟨τ,hl,hv,?_⟩
  have he' := hh.2
  change asRC [asPub σ "NR",asV σ "nr_pk"] [asPub τ "NR",wPk (ajNS τ)] at he'
  simpa [asRC] using he'

theorem ajLocal_proto : ∀ {S tr ns log r σ n sg ct}, AJRun S tr ns log → ajHas log r σ → σ.valuation thy.sig → r ∈ thy.rules → ajLocal n sg ct r σ := by
  intro S tr ns log r σ n sg ct h hl hv hr
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | (apply ajLocal_transport _ _ _ _ _ hv; simp; done) | (apply ajLocal_build _ _ _ _ _ hv; simp; done) | skip
  all_goals
    obtain ⟨k,hk⟩ := ajSource_shape_log h hl (by simp [rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,Fact.subst])
    change asRC [asV σ "s_fetching_sk",asV σ "s_pke_sk",asV σ "s_apke_sk"] _ at hk
    simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hk
    intro hp hf hg
    simp [rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,ajMark,ajFields,asFields,asSel,Fact.subst]
    first | exact (ajS_eq hk.1).2 (by intro i; rfl) | exact (ajS_eq hk.2.1).2 (by intro i; rfl) | exact (ajS_eq hk.2.2).2 (by intro i; rfl)

theorem ajBefore_ext : ∀ {tr tl : List (List Fact)} {acts f}, (∀ j u, asAt (tl ++ [acts]) j u → asAt tr j u) → asExists tl f → asBefore tr tl.length f := by
  intro tr tl acts f hext h; obtain ⟨j,hj⟩ := h; exact ⟨j,asAt_lt hj,hext _ _ (asAt_append.2 (.inl hj))⟩

theorem ajVal_vars : ∀ {σ : Subst}, σ.valuation thy.sig → (∀ x, ajValid (asV σ x)) ∧ (∀ x, ajValid (asFr σ x)) ∧ (∀ x, ajValid (asPub σ x)) := by
  intro σ h
  exact ⟨fun x => asVal_msg h ⟨x,.msg⟩ (by change TSort.msg ≠ TSort.temp; decide),fun x => asVal_msg h ⟨x,.fresh⟩ (by change TSort.fresh ≠ TSort.temp; decide),fun x => asVal_msg h ⟨x,.pub⟩ (by change TSort.pub ≠ TSort.temp; decide)⟩

def ajNoOwner (n : String) (tr : List (List Fact)) (r : Rule) (σ : Subst) : Prop := (r = ajNL → ¬asExists tr (ajRevN (ajSelNR σ))) ∧ (r = ajJE → (ajJG σ = wN n → ¬asExists tr (ajRevJ (ajSelNR σ) (wPk (wN n)))) ∧ (ajJA σ = wN n → ¬asExists tr (ajRevA (wPk (wN n)))))
abbrev ajAllGuards (n : String) (sg ct : List WQ) (log : ajLog) := ∀ r σ, ajHas log r σ → ajGuard n sg ct r σ
abbrev ajOwned (n : String) (log : ajLog) := ∀ r σ, ajHas log r σ → ajFr n r σ → ajOwner n r σ

theorem ajSafe_run : ∀ {S tr ns log n sg ct}, AJRun S tr ns log → ajGoodSig n sg → ajGoodCt n ct → (∀ r σ, ajHas log r σ → ajGuard n sg ct r σ) → (∀ r σ, ajHas log r σ → ajFr n r σ → ajOwner n r σ) → ∀ f ∈ S, ajMark n sg ct f := by
  intro S tr ns log n sg ct h hg1 hg2
  induction h with
  | nil => simp
  | @new S S' tr ns log k h hk he ih =>
    intro hg ho f hf
    have hm := Multiset.mem_coe.2 hf
    rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact ih (fun r σ hl => hg r σ (List.mem_append_left _ hl)) (fun r σ hl => ho r σ (List.mem_append_left _ hl)) f (Multiset.mem_coe.1 hm)
    · simp [ajMark,ajFields,asFields,asSel,frFact]
  | @step S S' tr ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro hg ho f hf
    have full := AJRun.step h hr hv he hs ha hc
    have old := ih (fun r σ hl => hg r σ (List.mem_append_left _ hl)) (fun r σ hl => ho r σ (List.mem_append_left _ hl))
    rcases hs.mem_succ hf with hf | hf
    · exact old f hf
    · obtain ⟨g,hg',hfg⟩ := he.2.2.2.mem hf
      apply ajMark_transfer hfg.symm
      have hl : ajHas (log ++ [some (r,σ)]) r σ := by simp
      by_cases huse : ajFr n r σ
      · exact ajLocal_claim (ho r σ hl huse) (hg r σ hl) g hg'
      · have hlocal : ajLocal n sg ct r σ := by
          rcases Theory.mem_allRules.1 hr with hp | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
          · exact ajLocal_proto full hl hv hp
          · exact ajLocal_md _ _ _ _ _ hv (by simp)
          · exact ajLocal_md _ _ _ _ _ hv (by simp)
          · exact ajLocal_md _ _ _ _ _ hv (by simp)
          · exact ajLocal_md _ _ _ _ _ hv (by simp)
          · exact ajLocal_fn _ _ _ _ _ hg1 hg2 hv ha
        apply hlocal _ _ (hg r σ hl) g hg'
        · intro p hp
          obtain ⟨u,hu,-,hpu⟩ := asPremOf hs he hp
          exact ajMark_transfer hpu.symm (old _ hu)
        · intro t ht
          obtain ⟨u,hu,hup,heq⟩ := asPremOf hs he ht
          obtain ⟨k,rfl,-⟩ := (asFr_run (ajRun_as h)).1 u hu (congrArg FactSymbol.name heq.1.symm)
          apply (ajS_eq ((Forall2.cons_iff _).1 heq.2).1).2
          apply ajS_fresh.2
          intro hkn; subst k
          apply huse
          have hb : ∃ v : Fact, v ∈ r.prems ∧ v.subst σ = frFact t := Multiset.mem_map.1 ht
          obtain ⟨p,hp,hpeq⟩ := hb
          have hft : p.symbol.name = "Fr" := congrArg (fun f : Fact => f.symbol.name) hpeq
          have hform : ∃ x, p = frFact (.var ⟨x,.fresh⟩) := by
            clear hlocal full hg ho huse hpeq ht heq old
            rcases Theory.mem_allRules.1 hr with hh | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
            · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hh
              rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              all_goals first | (exact (show ∀ p ∈ _, p.symbol.name ≠ "Fr" from by decide) p hp hft |>.elim) | skip
              all_goals simp [rule_Register_Newsroom_Key,rule_Register_Source_Passphrase,rule_Journalist_Enrollment,rule_Journalist_Register_Ephemeral_Key,rule_Source_Send,rule_Source_Query,rule_Journalist_Query,rule_Journalist_Send,rule_ServerChallenge,rule_AdversarySubmit] at hp
              all_goals rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | (exact ⟨_,rfl⟩) | (simp at hft)
            · simp [MD.out] at hp; subst p; simp at hft
            · simp [MD.inn] at hp; subst p; simp [kFact] at hft
            · simp [MD.fresh] at hp; subst p; exact ⟨"x.0",rfl⟩
            · simp [MD.pub] at hp
            · simp [MD.fn,MD.args,MD.x,Multiset.mem_coe] at hp
              obtain ⟨u,hu,rfl⟩ := hp; simp [kFact] at hft
          obtain ⟨x,rfl⟩ := hform
          have hx : asFr σ x = t := congrArg (fun f : Fact => f.args.headD (wN "")) hpeq
          obtain ⟨j,hj⟩ := (msrVal_const hv (v := ⟨x,.fresh⟩)).1 rfl
          have htn : t = wN j := hx.symm.trans hj
          have hnj : j = n := asFreshEq (htn ▸ (Forall2.cons_iff _).1 heq.2 |>.1)
          rw [htn,hnj] at ht
          exact ht

theorem ajOwned_of : ∀ {S tr ns log n u τ}, AJRun S tr ns log → ajHas log u τ → ajOwner n u τ → ∀ r σ, ajHas log r σ → ajFr n r σ → ajOwner n r σ := by
  intro S tr ns log n u τ h hm ho r σ hl hf
  obtain ⟨rfl,rfl⟩ := ajLog_unique h n r σ u τ hl hf hm (ajOwner_fr ho)
  exact ho

theorem ajLog_rule : ∀ {S tr ns log r σ}, AJRun S tr ns log → ajHas log r σ → r ∈ thy.protocol := by
  intro S tr ns log r σ h
  induction h with
  | nil => simp
  | new k h hk he ih =>
    intro hm; apply ih; simpa using hm
  | @step S S' tr ns log ri v δ acts h hr hv he hs ha hc ih =>
    intro hm
    simp only [List.mem_append,List.mem_singleton,Option.some.injEq,Prod.mk.injEq] at hm
    rcases hm with hm | ⟨rfl,rfl⟩
    · exact ih hm
    · exact hr

theorem ajAP_cipher : ∀ {tr tl : List (List Fact)} {ri : Rule} {σ : Subst} {acts : List Fact} {n k}, σ.valuation thy.sig → thy.Admissible (Trace.ofLists tr) → ri.EqE thy.equations thy.sig (rule_Source_Recv.subst σ) → ri.acts = ↑acts → (∀ j f, asAt (tl ++ [acts]) j f → asAt tr j f) → asHon tl (wPk (wN n)) → asHon tl (wPk (asSK k)) → weq (asV σ "j_apke_pk") (wPk (wN n)) → weq (asV σ "s_apke_sk") (asSK k) → weq (asV σ "ct1") (ajSRCipher n σ) := by
  intro tr tl ri σ acts n k hv had he ha hext hh hj hja hsk
  have vm := (ajVal_vars hv).1
  have c := vm "ct1"
  have a : ajValid (wN n) := ⟨wConstMsg.2 _,rfl⟩
  have b := vm "s_apke_sk"
  have d := (ajVal_vars hv).2.2 "NR"
  have i := (ajValid_shapes.1 (ajValid_shapes.2.2 (.pub "g") rfl) (vm "s_fetching_sk")).2
  have p := (ajValid_shapes.1 (ajValid_shapes.2.2 (.pub "submission") rfl) (vm "m")).1
  have hh' : asHon tr (wPk (wN n)) := by obtain ⟨j,hj⟩ := hh; exact ⟨j,hext _ _ (asAt_append.2 (.inl hj))⟩
  have hvs : ajValid (asSK k) := ⟨asSK_msg _ _,rfl⟩
  have hepk : weq (wPk (asV σ "s_apke_sk")) (wPk (asSK k)) := EqE.app ⟨"pk",1⟩ (.cons hsk .nil) (wCipher_pkmsg.1 b.1).2 (wCipher_pkmsg.1 hvs.1).2
  have hb : asHon tr (wPk (asV σ "s_apke_sk")) := by
    obtain ⟨j,hj⟩ := hj
    exact ⟨j,asAt_eq (hext j (wH (wPk (asSK k))) (asAt_append.2 (.inl hj))) ⟨rfl,.cons hepk .nil⟩⟩
  apply asAuth (j := tl.length) (wDom _ c.1 c.2) (wDom _ a.1 a.2) (wDom _ b.1 b.2) (wDom _ d.1 d.2) (wDom _ i.1 i.2) (wDom _ p.1 p.2) had _ hh' hb (ajPlain_notbot _)
  apply asAt_eq (hext _ _ (ajAt_step he ha (g := wF "APKE_Dec" [asV σ "ct1",asV σ "j_apke_pk",asV σ "s_apke_sk",asPub σ "NR",wG (asV σ "s_fetching_sk"),wPair (wP "submission") (asV σ "m")]) (by simp [rule_Source_Recv,Fact.subst,msrPair,asV])))
  exact ⟨rfl,.cons (.refl _) (.cons hja.symm (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil)))))⟩

theorem ajCert_eq : ∀ {tr tl : List (List Fact)} {ri : Rule} {σ : Subst} {acts : List Fact} {k}, σ.valuation thy.sig → ajValid k → thy.Admissible (Trace.ofLists tr) → ri.EqE thy.equations thy.sig (rule_Source_Recv.subst σ) → ri.acts = ↑acts → (∀ j f, asAt (tl ++ [acts]) j f → asAt tr j f) → (weq (asV σ "nr_pk") (wPk k) → weq (asV σ "sig_j_sig_pk") (wSign (ajNMsg σ) k)) ∧ (weq (asV σ "j_sig_pk") (wPk k) → weq (asV σ "sig_j_ltk") (wSign (ajJMsg σ) k)) := by
  intro tr tl ri σ acts k hv hk had he ha hext
  have v := (ajVal_vars hv).1
  have vp (s : String) := ajValid_shapes.2.2 (.pub s) (by rfl)
  have ht : ajValid wTrue := by change msrMsg wTrue ∧ wTrue.isGround = true; simp [thy,msrMsg,Term.wellSorted]
  constructor
  · intro hp
    have hm : ajValid (ajNMsg σ) := (ajValid_shapes.1 (vp _) (v _)).1
    apply ajVerify (v _) hm (v _) hk hp
    apply ajRestr_eq had _ ht (hext _ _ (ajAt_step he ha (g := wE (wVer (asV σ "sig_j_sig_pk") (ajNMsg σ) (asV σ "nr_pk")) wTrue) (by simp [rule_Source_Recv,Fact.subst,msrPair,asV])))
    exact ajV_subst hv (t := wVer (wVar "sig_j_sig_pk") (wPair (wP "nr-sig") (wVar "j_sig_pk")) (wVar "nr_pk")) (by simp [thy,msrMsg,Term.wellSorted,msrPair])
  · intro hp
    have hm : ajValid (ajJMsg σ) := (ajValid_shapes.1 (vp _) (ajValid_shapes.1 (v _) (v _)).1).1
    apply ajVerify (v _) hm (v _) hk hp
    apply ajRestr_eq had _ ht (hext _ _ (ajAt_step he ha (g := wE (wVer (asV σ "sig_j_ltk") (ajJMsg σ) (asV σ "j_sig_pk")) wTrue) (by simp [rule_Source_Recv,Fact.subst,msrPair,asV])))
    exact ajV_subst hv (t := wVer (wVar "sig_j_ltk") (wPair (wP "j-sig-ltk") (wPair (wVar "j_fetching_pk") (wVar "j_apke_pk"))) (wVar "j_sig_pk")) (by simp [thy,msrMsg,Term.wellSorted,msrPair])

theorem ajFresh_val_eq : ∀ {σ : Subst} {x n}, σ.valuation thy.sig → weq (asFr σ x) (wN n) → asFr σ x = wN n := by
  intro σ x n hv he
  obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨x,.fresh⟩)).1 rfl
  have hk' : asFr σ x = wN k := hk
  exact hk'.trans (congrArg wN (asFreshEq ((EqE.of_eq hk'.symm).trans he)))

theorem ajSig_cases : ∀ {r : Rule} {σ : Subst} {l}, r ∈ thy.protocol → l ∈ ajSigRows r σ → (r = ajJE ∧ l = [ajSigN σ,asFr σ "nr_sk"]) ∨ (r = ajJE ∧ l = [ajSigJ σ,ajJG σ]) ∨ (r = rule_Journalist_Register_Ephemeral_Key ∧ l = [ajSigE σ,ajJG σ]) := by
  intro r σ l hr hn
  rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (change l ∈ ([] : List (List Term)) at hn; contradiction) | skip
    · change l ∈ [[ajSigN σ,asFr σ "nr_sk"],[ajSigJ σ,ajJG σ]] at hn
      simp at hn
      exact hn.elim (fun e => .inl ⟨rfl,e⟩) (fun e => .inr (.inl ⟨rfl,e⟩))
    · exact .inr (.inr ⟨rfl,List.mem_singleton.1 hn⟩)
  · change l ∈ ([] : List (List Term)) at hn; contradiction
  · change l ∈ ([] : List (List Term)) at hn; contradiction
  · change l ∈ ([] : List (List Term)) at hn; contradiction
  · change l ∈ ([] : List (List Term)) at hn; contradiction
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> change l ∈ ([] : List (List Term)) at hn <;> contradiction

theorem ajExpose_cases : ∀ {r : Rule} {σ : Subst} {n}, r ∈ thy.protocol → wN n ∈ ajExpose r σ → (r = rule_Reveal_Newsroom_Key ∧ asFr σ "ltk" = wN n) ∨ (r = rule_Reveal_Journalist_SIG_Key ∧ ajJG σ = wN n) ∨ (r = rule_Reveal_Journalist_APKE ∧ ajJA σ = wN n) ∨ (r = rule_Reveal_Journalist_Fetching ∧ ajJF σ = wN n) := by
  intro r σ n hr hn
  rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (change wN n ∈ ([] : List Term) at hn; contradiction) | skip
    all_goals first | (exact .inl ⟨rfl, (List.mem_singleton.1 hn).symm⟩) | (exact .inr (.inl ⟨rfl,(List.mem_singleton.1 hn).symm⟩)) | (exact .inr (.inr (.inl ⟨rfl,(List.mem_singleton.1 hn).symm⟩))) | (exact .inr (.inr (.inr ⟨rfl,(List.mem_singleton.1 hn).symm⟩)))
  · change wN n ∈ ([] : List Term) at hn; contradiction
  · change wN n ∈ ([] : List Term) at hn; contradiction
  · change wN n ∈ ([] : List Term) at hn; contradiction
  · change wN n ∈ ([] : List Term) at hn; contradiction
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> change wN n ∈ ([] : List Term) at hn <;> contradiction

theorem ajCt_cases : ∀ {r : Rule} {σ : Subst} {l}, r ∈ thy.protocol → l ∈ ajCipherRows r σ → (r = ajJS ∧ l = ajCArgs σ) ∨ (r = rule_Source_Send ∧ l = asSArgs σ) ∨ (r = rule_APKE_OutsiderAuth1 ∧ l = [asFr σ "y",wPk (asFr σ "x"),asV σ "pt",asV σ "ad",asV σ "info"]) := by
  intro r σ l hr hn
  rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (change l ∈ ([] : List (List Term)) at hn; contradiction) | skip
    all_goals first | exact .inl ⟨rfl,List.mem_singleton.1 hn⟩ | exact .inr (.inl ⟨rfl,List.mem_singleton.1 hn⟩) | exact .inr (.inr ⟨rfl,List.mem_singleton.1 hn⟩)
  · change l ∈ ([] : List (List Term)) at hn; contradiction
  · change l ∈ ([] : List (List Term)) at hn; contradiction
  · change l ∈ ([] : List (List Term)) at hn; contradiction
  · change l ∈ ([] : List (List Term)) at hn; contradiction
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> change l ∈ ([] : List (List Term)) at hn <;> contradiction

theorem ajEnroll_NR : ∀ {S tr ns log n τ δ}, AJRun S tr ns log → ajHas log ajNL τ → ajNS τ = wN n → ajHas log ajJE δ → asFr δ "nr_sk" = wN n → weq (asPub δ "NR") (asPub τ "NR") := by
  intro S tr ns log n τ δ h ht htn hd hdn
  obtain ⟨v,η,hv,hval,hcases⟩ := ajKey_log h hd (f := wF "LongTerm_Newsroom_Key" [asPub δ "NR",asFr δ "nr_sk"] true) (by simp [rule_Journalist_Enrollment,Fact.subst]) (by change "LongTerm_Newsroom_Key" ∈ ajKeyNames; decide)
  rcases hcases with ⟨rfl,hh | hh⟩ | ⟨_,hh⟩ | ⟨_,hh | hh | hh⟩ | ⟨_,hh⟩
  all_goals try (have bad := congrArg FactSymbol.name hh.1; simp [wF] at bad; done)
  have ha := hh.2
  change asRC [asPub δ "NR",asFr δ "nr_sk"] [asPub η "NR",ajNS η] at ha
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at ha
  have hk : ajNS η = wN n := ajFresh_val_eq hval (ha.2.symm.trans (EqE.of_eq hdn))
  obtain ⟨-,rfl⟩ := ajLog_unique h n ajNL τ ajNL η ht (ajOwner_fr (.inl ⟨rfl,htn⟩)) hv (ajOwner_fr (.inl ⟨rfl,hk⟩))
  exact ha.1

theorem ajSig_valid : ∀ {σ : Subst}, σ.valuation thy.sig → ajValid (ajNMsg σ) ∧ ajValid (ajJMsg σ) ∧ ajValid (ajSigN σ) ∧ ajValid (ajSigJ σ) ∧ ajValid (ajSigE σ) := by
  intro σ hv
  have ⟨vm,vf,vp⟩ := ajVal_vars hv
  have pu (s : String) := ajValid_shapes.2.2 (.pub s) rfl
  have pa {a b} (ha : ajValid a) (hb : ajValid b) := (ajValid_shapes.1 ha hb).1
  exact ⟨pa (pu _) (vm _),pa (pu _) (pa (vm _) (vm _)),pa (pu _) (ajValid_shapes.2.1 (vf _)),pa (pu _) (pa (ajValid_shapes.1 (pu _) (vf _)).2 (ajValid_shapes.2.1 (vf _))),pa (pu _) (pa (ajValid_shapes.2.1 (vf _)) (ajValid_shapes.2.1 (vf _)))⟩

theorem ajCt_valid : ∀ {σ : Subst} {n}, σ.valuation thy.sig → asValid (ajCArgs σ) ∧ asValid (ajSRArgs n σ) ∧ asValid [asFr σ "y",wPk (asFr σ "x"),asV σ "pt",asV σ "ad",asV σ "info"] := by
  intro σ n hv
  have ⟨vm,vf,vp⟩ := ajVal_vars hv
  have pu (s : String) := ajValid_shapes.2.2 (.pub s) rfl
  have pa {a b} (ha : ajValid a) (hb : ajValid b) := (ajValid_shapes.1 ha hb).1
  constructor
  · intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact vm _ | exact vf _ | exact vp _ | exact pa (pu _) (vf _)
  constructor
  · intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ⟨wConstMsg.2 n,rfl⟩ | exact ajValid_shapes.2.1 (vm _) | exact pa (pu _) (vm _) | exact vp _ | exact (ajValid_shapes.1 (pu _) (vm _)).2
  · intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact vm _ | exact vf _ | exact ajValid_shapes.2.1 (vf _)

theorem ajReveal_guard : ∀ {S tr ns log n u τ r σ}, AJRun S tr ns log → ajHas log u τ → ajOwner n u τ → ajNoOwner n tr u τ → ajHas log r σ → ∀ t ∈ ajExpose r σ, t ≠ wN n := by
  intro S tr ns log n u τ r σ h hu ho hno hr t ht he
  subst t
  have ueq (v : Rule) (δ : Subst) (hv : ajHas log v δ) (hf : ajFr n v δ) := ajLog_unique h n u τ v δ hu (ajOwner_fr ho) hv hf
  have emit (f : Fact) (hf : f ∈ (r.subst σ).acts) := (ajLog_fact h r σ hr).2 f hf
  rcases ajExpose_cases (ajLog_rule h hr) ht with ⟨rfl,hkey⟩ | ⟨rfl,hkey⟩ | ⟨rfl,hkey⟩ | ⟨rfl,hkey⟩
  · obtain ⟨v,δ,hv,hval,hcases⟩ := ajKey_log h hr (f := ajRevNIn σ) (by simp [rule_Reveal_Newsroom_Key,Fact.subst]) (by change "LongTerm_Newsroom_Key" ∈ ajKeyNames; decide)
    rcases hcases with ⟨rfl,hh | hh⟩ | ⟨_,hh⟩ | ⟨_,hh | hh | hh⟩ | ⟨_,hh⟩
    all_goals try (have bad := congrArg FactSymbol.name hh.1; simp [wF] at bad; done)
    have ha := hh.2
    change asRC [asPub σ "NR",asFr σ "ltk"] [asPub δ "NR",ajNS δ] at ha
    simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at ha
    have hk : ajNS δ = wN n := ajFresh_val_eq hval (ha.2.symm.trans (EqE.of_eq hkey))
    obtain ⟨rfl,rfl⟩ := ueq ajNL δ hv (ajOwner_fr (.inl ⟨rfl,hk⟩))
    obtain ⟨i,hi⟩ := emit (ajRevN (asPub σ "NR")) (by simp [rule_Reveal_Newsroom_Key,Fact.subst])
    exact hno.1 rfl ⟨i,asAt_eq hi ⟨rfl,.cons ha.1.symm .nil⟩⟩
  · obtain ⟨v,δ,hv,hval,hcases⟩ := ajKey_log h hr (f := ajRevJIn σ) (by simp [rule_Reveal_Journalist_SIG_Key,Fact.subst]) (by change "LongTerm_Journalist_SIG_Key" ∈ ajKeyNames; decide)
    rcases hcases with ⟨rfl,hh | hh⟩ | ⟨_,hh⟩ | ⟨rfl,hh | hh | hh⟩ | ⟨_,hh⟩
    all_goals try (have bad := congrArg FactSymbol.name hh.1; simp [wF] at bad; done)
    have ha := hh.2
    change asRC [asPub σ "NR",asPub σ "A",ajJG σ] [asPub δ "NR",asPub δ "J",ajJG δ] at ha
    simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at ha
    have hk : ajJG δ = wN n := ajFresh_val_eq hval (ha.2.2.symm.trans (EqE.of_eq hkey))
    obtain ⟨rfl,rfl⟩ := ueq ajJE δ hv (ajOwner_fr (.inr ⟨rfl,.inl hk⟩))
    obtain ⟨i,hi⟩ := emit (ajRevJ (asPub σ "NR") (wPk (ajJG σ))) (by simp [rule_Reveal_Journalist_SIG_Key,Fact.subst])
    rw [hkey] at hi
    exact (hno.2 rfl).1 hk ⟨i,asAt_eq hi ⟨rfl,.cons ha.1.symm (.cons (.refl _) .nil)⟩⟩
  · obtain ⟨v,δ,hv,hval,hcases⟩ := ajKey_log h hr (f := ajRevAIn σ) (by simp [rule_Reveal_Journalist_APKE,Fact.subst]) (by change "LongTerm_Journalist_APKE_Key" ∈ ajKeyNames; decide)
    rcases hcases with ⟨_,hh | hh⟩ | ⟨_,hh⟩ | ⟨rfl,hh | hh | hh⟩ | ⟨_,hh⟩
    all_goals try (have bad := congrArg FactSymbol.name hh.1; simp [wF] at bad; done)
    have ha := hh.2
    change asRC [asPub σ "A",ajJA σ] [asPub δ "J",ajJA δ] at ha
    simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at ha
    have hk : ajJA δ = wN n := ajFresh_val_eq hval (ha.2.symm.trans (EqE.of_eq hkey))
    obtain ⟨rfl,rfl⟩ := ueq ajJE δ hv (ajOwner_fr (.inr ⟨rfl,.inr hk⟩))
    apply (hno.2 rfl).2 hk
    rw [← hkey]
    exact emit _ (by simp [rule_Reveal_Journalist_APKE,Fact.subst])
  · obtain ⟨v,δ,hv,hval,hcases⟩ := ajKey_log h hr (f := ajRevFIn σ) (by simp [rule_Reveal_Journalist_Fetching,Fact.subst]) (by change "LongTerm_Journalist_FETCHING_Key" ∈ ajKeyNames; decide)
    rcases hcases with ⟨_,hh | hh⟩ | ⟨_,hh⟩ | ⟨rfl,hh | hh | hh⟩ | ⟨_,hh⟩
    all_goals try (have bad := congrArg FactSymbol.name hh.1; simp [wF] at bad; done)
    have ha := hh.2
    change asRC [asPub σ "A",ajJF σ] [asPub δ "J",ajJF δ] at ha
    simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at ha
    have hk : ajJF δ = wN n := ajFresh_val_eq hval (ha.2.symm.trans (EqE.of_eq hkey))
    have hf : ajFr n ajJE δ := by unfold ajFr; rw [← hk]; simp [rule_Journalist_Enrollment,Fact.subst,frFact]
    obtain ⟨rfl,rfl⟩ := ueq ajJE δ hv hf
    rcases ho with ⟨e,_⟩ | ⟨_,hg | ha⟩
    · have hbad := congrArg Rule.name e; contradiction
    · exact ((ajEnrolled_distinct h hv).1 hg).2 hk
    · exact (ajEnrolled_distinct h hv).2 ha hk

theorem ajSafe_recv_prem : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {n sg ct}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Recv.subst σ) → (∀ f ∈ S, ajMark n sg ct f) → ajS n sg ct (asV σ "sig_j_sig_pk") ∧ ajS n sg ct (asV σ "sig_j_ltk") ∧ ajS n sg ct (asV σ "ct1") := by
  intro S S' ri σ n sg ct hs he hi
  obtain ⟨f,hf,-,hfq⟩ := asPremOf hs he (f := wIn (ajBundle σ)) (by simp [rule_Source_Recv,Fact.subst,msrPair,asV])
  obtain ⟨g,hg,-,hgq⟩ := asPremOf hs he (f := wF "Client_In" [asFr σ "sess",asPub σ "NR",wPair (asV σ "ct1") (asV σ "ct2")]) (by simp [rule_Source_Recv,Fact.subst,msrPair,asV])
  have h1 := ajMark_transfer hfq.symm (hi _ hf)
  have h2 := ajMark_transfer hgq.symm (hi _ hg)
  simp [ajMark,ajFields,asFields,asSel,ajConstructor,msrPair] at h1 h2
  exact ⟨h1.2.2.2.1,h1.2.2.2.2,h2.1⟩

theorem ajPair_tail : ∀ {a b c d}, ajValid a → ajValid b → ajValid c → ajValid d → weq (wPair a b) (wPair c d) → weq b d := by
  intro a b c d ha hb hc hd h; exact (asPair_eq ha.1 hb.1 hc.1 hd.1 h).2

theorem ajFind_cipher : ∀ {S S' tr ns log ri σ n u τ}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Recv.subst σ) → ajHas log u τ → ajOwner n u τ → ajNoOwner n tr u τ → ajNoPQ tr → weq (asV σ "ct1") (ajSRCipher n σ) → ∃ r δ l, ajHas log r δ ∧ l ∈ ajCipherRows r δ ∧ ajQ l = ajQ (ajSRArgs n σ) := by
  classical
  intro S S' tr ns log ri σ n u τ h hs he hu ho hn hp hc
  by_contra hbad
  have guard : ajAllGuards n [] (ajQ (ajSRArgs n σ)) log := by
    intro r δ hr
    refine ⟨?_,fun l hl hq => hbad ⟨r,δ,l,hr,hl,hq⟩,ajReveal_guard h hu ho hn hr,?_⟩
    · intro l hl hq
      rcases ajSig_cases (ajLog_rule h hr) hl with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [ajQ,asQs] at hq
    · intro eq; subst r; exact ajLog_noPQ h hp δ hr
  have safe := ajSafe_recv_prem hs he (ajSafe_run (n := n) h (.inl rfl) (.inr ⟨_,rfl⟩) guard (ajOwned_of h hu ho))
  exact (ajS_ae.1 ((ajS_eq hc).1 safe.2.2)).1 rfl

theorem ajFind_sig : ∀ {S S' tr ns log ri σ n u τ m}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Recv.subst σ) → ajHas log u τ → ajOwner n u τ → ajNoOwner n tr u τ → ajNoPQ tr → (weq (asV σ "sig_j_sig_pk") (wSign m (wN n)) ∨ weq (asV σ "sig_j_ltk") (wSign m (wN n))) → ∃ r δ l, ajHas log r δ ∧ l ∈ ajSigRows r δ ∧ ajQ l = ajQ [m,wN n] := by
  classical
  intro S S' tr ns log ri σ n u τ m h hs he hu ho hn hp hsig
  by_contra hbad
  have guard : ajAllGuards n (ajQ [m,wN n]) [] log := by
    intro r δ hr
    refine ⟨fun l hl hq => hbad ⟨r,δ,l,hr,hl,hq⟩,?_,ajReveal_guard h hu ho hn hr,?_⟩
    · intro l hl hq
      rcases ajCt_cases (ajLog_rule h hr) hl with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [ajQ,asQs] at hq
    · intro eq; subst r; exact ajLog_noPQ h hp δ hr
  have safe := ajSafe_recv_prem hs he (ajSafe_run (n := n) h (.inr ⟨m,rfl⟩) (.inl rfl) guard (ajOwned_of h hu ho))
  have bad : ¬ ajS n (ajQ [m,wN n]) [] (wSign m (wN n)) := fun hh => ajS_sign.1 hh rfl
  exact hsig.elim (fun hh => bad ((ajS_eq hh).1 safe.1)) (fun hh => bad ((ajS_eq hh).1 safe.2.1))

theorem ajSig_pair_valid : ∀ {a b}, ajValid a → ajValid b → asValid [a,b] := by
  intro a b ha hb t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; rcases ht with rfl | rfl; exact ha; exact hb

theorem ajCipher_origin : ∀ {S tr ns log n k σ r δ l}, AJRun S tr ns log → σ.valuation thy.sig → weq (asV σ "s_apke_sk") (asSK k) → ajHas log r δ → l ∈ ajCipherRows r δ → ajQ l = ajQ (ajSRArgs n σ) → r = ajJS ∧ asRC (ajCArgs δ) (ajSRArgs n σ) := by
  intro S tr ns log n k σ r δ l h hv hk hl hm hq
  have hd := (ajLog_fact h r δ hl).1
  have valid := (ajCt_valid (n := n) hv).2.1
  rcases ajCt_cases (ajLog_rule h hl) hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨rfl,ajQ_rows (ajCt_valid (n := n) hd).1 valid hq⟩
  · obtain ⟨j,hj⟩ := ajSource_shape_log h hl (by simp [rule_Source_Send,Fact.subst])
    change asRC [asV δ "s_fetching_sk",asV δ "s_pke_sk",asV δ "s_apke_sk"] _ at hj
    simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hj
    have hh := ajQ_rows (asValidSArgs hd) valid hq
    have h0 : weq (asV δ "s_apke_sk") (wN n) := (Forall2.cons_iff _).1 hh |>.1
    exact (asSK_notfresh j "apke" n (h0.symm.trans hj.2.2)).elim
  · have hh := ajQ_rows (ajCt_valid (n := n) hd).2.2 valid hq
    have h1 : weq (wPk (asFr δ "x")) (wPk (asV σ "s_apke_sk")) := (Forall2.cons_iff _).1 ((Forall2.cons_iff _).1 hh).2 |>.1
    have hfr := (ajVal_vars hd).2.1 "x"
    have hsv := (ajVal_vars hv).1 "s_apke_sk"
    have h2 := wPk_cancel hfr.1 hsv.1 hfr.2 hsv.2 h1
    obtain ⟨j,hj⟩ := (msrVal_const hd (v := ⟨"x",.fresh⟩)).1 rfl
    exact (asSK_notfresh k "apke" j ((EqE.of_eq hj.symm).trans (h2.trans hk))).elim

theorem ajSig_match : ∀ {a b key n s t}, ajValid a → ajValid b → ajValid key → ajQ [wPair (wP s) a,key] = ajQ [wPair (wP t) b,wN n] → s = t ∧ weq a b ∧ weq key (wN n) := by
  intro a b key n s t ha hb hk hq
  have vs := ajValid_shapes.2.2 (.pub s) rfl
  have vt := ajValid_shapes.2.2 (.pub t) rfl
  have he := ajQ_rows (ajSig_pair_valid (ajValid_shapes.1 vs ha).1 hk) (ajSig_pair_valid (ajValid_shapes.1 vt hb).1 ⟨wConstMsg.2 n,rfl⟩) hq
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at he
  have hs : s = t := by
    by_contra hne
    exact ajNoSignature_tags ha.1 hb.1 hne he.1
  exact ⟨hs,ajPair_tail vs ha vt hb he.1,he.2⟩

theorem ajMatch_send : ∀ {σ δ : Subst} {n a b c d m}, σ.valuation thy.sig → δ.valuation thy.sig → asFE (ajRecv a b c d m) (ajSRec σ) → weq (asV σ "j_apke_pk") (wPk (wN n)) → asRC (ajCArgs δ) (ajSRArgs n σ) → asFE (ajJSub (asFr δ "id") c (asV δ "j_eapke_pk") d a b m) (ajJAct δ) := by
  intro σ δ n a b c d m hv hd he hp hh
  have ht := he.2
  change asRC [a,b,c,d,m] [wPk (asV σ "s_apke_sk"),wG (asV σ "s_fetching_sk"),asV σ "j_apke_pk",asPub σ "NR",asV σ "m"] at ht
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at ht hh
  have hpk := EqE.app ⟨"pk",1⟩ (.cons hh.1.symm .nil) (wCipher_pkmsg.1 (wConstMsg.2 n)).2 (wCipher_pkmsg.1 ((ajVal_vars hd).2.1 "j_apke_sk").1).2
  have vp := ajValid_shapes.2.2 (.pub "submission") rfl
  have hm := ajPair_tail vp ((ajVal_vars hd).2.1 "msg") vp ((ajVal_vars hv).1 "m") hh.2.2.1
  refine ⟨rfl,.cons (.refl _) (.cons (ht.2.2.1.trans (hp.trans hpk)) (.cons (.refl _) (.cons (ht.2.2.2.1.trans hh.2.2.2.1.symm) (.cons (ht.1.trans hh.2.1.symm) (.cons (ht.2.1.trans hh.2.2.2.2.symm) (.cons (ht.2.2.2.2.trans hm.symm) .nil))))))⟩

theorem ajAP_origin : ∀ {S S' tr ns log ri} {σ τ : Subst} {n k}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Recv.subst σ) → σ.valuation thy.sig → ajHas log ajJE τ → ajJA τ = wN n → ¬ asExists tr (ajRevA (wPk (wN n))) → ajNoPQ tr → weq (asV σ "ct1") (ajSRCipher n σ) → weq (asV σ "s_apke_sk") (asSK k) → ∃ δ, δ.valuation thy.sig ∧ asRC (ajCArgs δ) (ajSRArgs n σ) ∧ asExists tr (ajJAct δ) := by
  intro S S' tr ns log ri σ τ n k h hs he hv ht hn hrev hpq hc hsk
  have ho : ajOwner n ajJE τ := .inr ⟨rfl,.inr hn⟩
  have hno : ajNoOwner n tr ajJE τ := ⟨fun e => by have hb := congrArg Rule.name e; contradiction,fun _ => ⟨fun e => (((ajEnrolled_distinct h ht).1 e).1 hn).elim,fun _ => hrev⟩⟩
  obtain ⟨r,δ,l,hl,hrow,hq⟩ := ajFind_cipher h hs he ht ho hno hpq hc
  obtain ⟨rfl,heq⟩ := ajCipher_origin h hv hsk hl hrow hq
  have hvδ := ajLog_fact h ajJS δ hl
  exact ⟨δ,hvδ.1,heq,hvδ.2 _ (by simp [rule_Journalist_Send,Fact.subst])⟩

theorem ajCert_N_origin : ∀ {S S' tr ns log ri} {σ τ : Subst} {n}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Recv.subst σ) → σ.valuation thy.sig → ajHas log ajNL τ → ajNS τ = wN n → ¬ asExists tr (ajRevN (ajSelNR τ)) → ajNoPQ tr → weq (asV σ "sig_j_sig_pk") (wSign (ajNMsg σ) (wN n)) → ∃ δ, ajHas log ajJE δ ∧ δ.valuation thy.sig ∧ weq (asPub δ "NR") (asPub τ "NR") ∧ weq (asV σ "j_sig_pk") (wPk (ajJG δ)) := by
  intro S S' tr ns log ri σ τ n h hs he hv ht hn hrev hpq hsig
  have ho : ajOwner n ajNL τ := .inl ⟨rfl,hn⟩
  have hno : ajNoOwner n tr ajNL τ := ⟨fun _ => hrev,fun e => by have hb := congrArg Rule.name e; contradiction⟩
  obtain ⟨r,δ,l,hl,hrow,hq⟩ := ajFind_sig h hs he ht ho hno hpq (.inl hsig)
  have dv := (ajLog_fact h r δ hl).1
  have vf := (ajVal_vars dv).2.1
  have g {x : Term} (hx : ajValid x) := (ajValid_shapes.1 (ajValid_shapes.2.2 (.pub "g") rfl) hx).2
  have pk {a} (ha : ajValid a) := ajValid_shapes.2.1 ha
  have pair {a b} (ha : ajValid a) (hb : ajValid b) := (ajValid_shapes.1 ha hb).1
  have vj := (ajVal_vars hv).1 "j_sig_pk"
  rcases ajSig_cases (ajLog_rule h hl) hrow with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨_,hpk,hsk⟩ := ajSig_match (pk (vf "j_sig_sk")) vj (vf "nr_sk") hq
    exact ⟨δ,hl,dv,ajEnroll_NR h ht hn hl (ajFresh_val_eq dv hsk),hpk.symm⟩
  · have hb := (ajSig_match (pair (g (vf "j_fetching_sk")) (pk (vf "j_apke_sk"))) vj (vf "j_sig_sk") hq).1
    contradiction
  · have hb := (ajSig_match (pair (pk (vf "j_epke_sk")) (pk (vf "j_eapke_sk"))) vj (vf "j_sig_sk") hq).1
    contradiction

theorem ajCert_J_origin : ∀ {S S' tr ns log ri} {σ τ : Subst} {n}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Recv.subst σ) → σ.valuation thy.sig → ajHas log ajJE τ → ajJG τ = wN n → ¬ asExists tr (ajRevJ (ajSelNR τ) (wPk (wN n))) → ajNoPQ tr → weq (asV σ "sig_j_ltk") (wSign (ajJMsg σ) (wN n)) → ∃ δ, ajHas log ajJE δ ∧ δ.valuation thy.sig ∧ weq (asV σ "j_apke_pk") (wPk (ajJA δ)) := by
  intro S S' tr ns log ri σ τ n h hs he hv ht hn hrev hpq hsig
  have ho : ajOwner n ajJE τ := .inr ⟨rfl,.inl hn⟩
  have hno : ajNoOwner n tr ajJE τ := ⟨fun e => by have hb := congrArg Rule.name e; contradiction,fun _ => ⟨fun _ => hrev,fun e => (((ajEnrolled_distinct h ht).1 hn).1 e).elim⟩⟩
  obtain ⟨r,δ,l,hl,hrow,hq⟩ := ajFind_sig h hs he ht ho hno hpq (.inr hsig)
  have dv := (ajLog_fact h r δ hl).1
  have vf := (ajVal_vars dv).2.1
  have g {x : Term} (hx : ajValid x) := (ajValid_shapes.1 (ajValid_shapes.2.2 (.pub "g") rfl) hx).2
  have pk {a} (ha : ajValid a) := ajValid_shapes.2.1 ha
  have pair {a b} (ha : ajValid a) (hb : ajValid b) := (ajValid_shapes.1 ha hb).1
  have v1 := (ajVal_vars hv).1 "j_fetching_pk"
  have v2 := (ajVal_vars hv).1 "j_apke_pk"
  have vr := pair v1 v2
  rcases ajSig_cases (ajLog_rule h hl) hrow with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hb := (ajSig_match (pk (vf "j_sig_sk")) vr (vf "nr_sk") hq).1
    contradiction
  · obtain ⟨_,hpk,_⟩ := ajSig_match (pair (g (vf "j_fetching_sk")) (pk (vf "j_apke_sk"))) vr (vf "j_sig_sk") hq
    exact ⟨δ,hl,dv,(ajPair_tail (g (vf "j_fetching_sk")) (pk (vf "j_apke_sk")) v1 v2 hpk).symm⟩
  · have hb := (ajSig_match (pair (pk (vf "j_epke_sk")) (pk (vf "j_eapke_sk"))) vr (vf "j_sig_sk") hq).1
    contradiction

theorem ajAgreement_raw : ∀ {S tr ns i a b c d m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr i (ajRecv a b c d m) → ((((∃ id eph : Dom thy.sig .msg, asBefore tr i (ajJSub id.1 c eph.1 d a b m)) ∨ asBefore tr i (ajRevA c)) ∨ asBefore tr i (wF "Reveal_Source_APKE" [a])) ∨ (∃ p : Dom thy.sig .msg, asBefore tr i (ajRevJ d p.1))) ∨ asBefore tr i (ajRevN d) := by
  classical
  intro S tr ns i a b c d m h had hrecv
  obtain ⟨s,s',tl,ns',ri,r,σ,acts,hp,hs,hr,hσ,he,ha,hidx,⟨f,hf,hq⟩,hext⟩ := asTrace_step h hrecv
  obtain ⟨rfl,rfl⟩ := ajOrigin_recv hr hf (congrArg FactSymbol.name hq.1.symm)
  subst i
  have hargs := hq.2
  change asRC [a,b,c,d,m] [wPk (asV σ "s_apke_sk"),wG (asV σ "s_fetching_sk"),asV σ "j_apke_pk",asPub σ "NR",asV σ "m"] at hargs
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
  have hnr : weq d (asPub σ "NR") := hargs.2.2.2.1
  have hja' : weq c (asV σ "j_apke_pk") := hargs.2.2.1
  obtain ⟨log,hl⟩ := ajRun_log hp
  have before {f g : Fact} (hf : asExists tl f) (heq : asFE g f) : asBefore tr tl.length g := by
    obtain ⟨j,hj,hj'⟩ := ajBefore_ext hext hf
    exact ⟨j,hj,asAt_eq hj' heq⟩
  have hpre : asAt tr tl.length wPre := hext _ _ (ajAt_step he ha (by simp [rule_Source_Recv,Fact.subst,wPre,wA]))
  have hpq := ajNoPQ_prefix had hext hpre
  by_cases hrevN : asBefore tr tl.length (ajRevN d)
  · exact .inr hrevN
  left
  by_cases hrevJ : ∃ p : Dom thy.sig .msg, asBefore tr tl.length (ajRevJ d p.1)
  · exact .inr hrevJ
  left; left
  by_cases hrevA : asBefore tr tl.length (ajRevA c)
  · exact .inr hrevA
  left
  obtain ⟨τ,hτ,hvτ,hnr',hnpk⟩ := ajNews_origin hl hs he
  obtain ⟨n,hn⟩ := (msrVal_const hvτ (v := ⟨"ltk",.fresh⟩)).1 rfl
  have hn' : ajNS τ = wN n := hn
  rw [hn'] at hnpk
  have hnrev : ¬ asExists tl (ajRevN (ajSelNR τ)) := fun hh => hrevN (before hh ⟨rfl,.cons (hnr.trans hnr') .nil⟩)
  have sv (k : String) : ajValid (wN k) := ⟨wConstMsg.2 k,rfl⟩
  have hsigN := (ajCert_eq hσ (sv n) had he ha hext).1 hnpk
  obtain ⟨δ,hδ,hvδ,hnrδ,hspk⟩ := ajCert_N_origin hl hs he hσ hτ hn' hnrev hpq hsigN
  obtain ⟨j,hj⟩ := (msrVal_const hvδ (v := ⟨"j_sig_sk",.fresh⟩)).1 rfl
  have hj' : ajJG δ = wN j := hj
  rw [hj'] at hspk
  have hjrev : ¬ asExists tl (ajRevJ (ajSelNR δ) (wPk (wN j))) := by
    intro hh
    have v := ajValid_shapes.2.1 (sv j)
    exact hrevJ ⟨wDom _ v.1 v.2,before hh ⟨rfl,.cons ((hnr.trans hnr').trans hnrδ.symm) (.cons (.refl _) .nil)⟩⟩
  have hsigJ := (ajCert_eq hσ (sv j) had he ha hext).2 hspk
  obtain ⟨η,hη,hvη,hapk⟩ := ajCert_J_origin hl hs he hσ hδ hj' hjrev hpq hsigJ
  obtain ⟨k,hk⟩ := (msrVal_const hvη (v := ⟨"j_apke_sk",.fresh⟩)).1 rfl
  have hk' : ajJA η = wN k := hk
  rw [hk'] at hapk
  have harev : ¬ asExists tl (ajRevA (wPk (wN k))) := fun hh => hrevA (before hh ⟨rfl,.cons (hja'.trans hapk) .nil⟩)
  have hah : asHon tl (wPk (wN k)) := by
    rw [← hk']
    exact (ajLog_fact hl _ _ hη).2 _ (by simp [rule_Journalist_Enrollment,Fact.subst])
  obtain ⟨z,hkeys,hsrc⟩ := ajSource_shape_state hl hs he (by simp [rule_Source_Recv,Fact.subst])
  change asRC [asV σ "s_fetching_sk",asV σ "s_pke_sk",asV σ "s_apke_sk"] _ at hkeys
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hkeys
  have hc := ajAP_cipher hσ had he ha hext hah hsrc hapk hkeys.2.2
  obtain ⟨γ,hγ,hca,hsend⟩ := ajAP_origin hl hs he hσ hη hk' harev hpq hc hkeys.2.2
  have hId := (ajVal_vars hγ).2.1 "id"
  have hEph := (ajVal_vars hγ).1 "j_eapke_pk"
  exact ⟨wDom _ hId.1 hId.2,wDom _ hEph.1 hEph.2,before hsend (ajMatch_send hσ hγ hq hapk hca)⟩

abbrev ssEMsg (σ : Subst) := wPair (wP "j-sig-eph") (wPair (asV σ "j_epke_pk") (asV σ "j_eapke_pk"))
abbrev ssLMsg (σ : Subst) := wPair (wP "j-sig-ltk") (wPair (wG (asV σ "k")) (asV σ "j_apke_pk"))
abbrev ssBundle (σ : Subst) := wPair (asV σ "j_sig_pk") (wPair (wG (asV σ "k")) (wPair (asV σ "j_apke_pk") (wPair (asV σ "j_epke_pk") (wPair (asV σ "j_eapke_pk") (wPair (asV σ "sig_j_sig_pk") (wPair (asV σ "sig_j_ltk") (asV σ "sig_j_eph")))))))

theorem ssSafe_bundle : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {n sg ct}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Send.subst σ) → (∀ f ∈ S, ajMark n sg ct f) → ajS n sg ct (asV σ "sig_j_sig_pk") ∧ ajS n sg ct (asV σ "sig_j_ltk") ∧ ajS n sg ct (asV σ "sig_j_eph") := by
  intro S S' ri σ n sg ct hs he hi
  obtain ⟨f,hf,-,hfq⟩ := asPremOf hs he (f := wIn (ssBundle σ)) (by simp [rule_Source_Send,Fact.subst,msrPair,asV,asFr])
  have h1 := ajMark_transfer hfq.symm (hi _ hf)
  simp [ajMark,ajFields,asFields,asSel,ajConstructor,msrPair] at h1
  exact h1.2.2.2.2

theorem ssNews_origin : ∀ {S S' tr ns log ri σ}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Send.subst σ) → ∃ τ, ajHas log ajNL τ ∧ τ.valuation thy.sig ∧ weq (asPub σ "NR") (asPub τ "NR") ∧ weq (asV σ "nr_pk") (wPk (ajNS τ)) := by
  intro S S' tr ns log ri σ h hs he
  obtain ⟨p,hp,-,hq⟩ := asPremOf hs he (f := wF "Public_Newsroom_Key" [asPub σ "NR",asV σ "nr_pk"] true) (by simp [rule_Source_Send,Fact.subst])
  obtain ⟨u,τ,hl,hv,hh⟩ := ajKey_state h hp (by rw [← hq.1]; change "Public_Newsroom_Key" ∈ ajKeyNames; decide)
  rcases hh with ⟨rfl,hb | hb⟩ | ⟨_,hb⟩ | ⟨_,hb | hb | hb⟩ | ⟨_,hb⟩
  all_goals have hh := hq.trans hb
  all_goals try (have bad := congrArg FactSymbol.name hh.1; simp [wF,ajNLT,ajST,ajJST,ajJAT,ajJFT] at bad; done)
  refine ⟨τ,hl,hv,?_⟩
  have he' := hh.2
  change asRC [asPub σ "NR",asV σ "nr_pk"] [asPub τ "NR",wPk (ajNS τ)] at he'
  simpa [asRC] using he'

theorem ssFind_sig : ∀ {S S' tr ns log ri σ n u τ m}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Send.subst σ) → ajHas log u τ → ajOwner n u τ → ajNoOwner n tr u τ → ajNoPQ tr → (weq (asV σ "sig_j_sig_pk") (wSign m (wN n)) ∨ weq (asV σ "sig_j_ltk") (wSign m (wN n)) ∨ weq (asV σ "sig_j_eph") (wSign m (wN n))) → ∃ r δ l, ajHas log r δ ∧ l ∈ ajSigRows r δ ∧ ajQ l = ajQ [m,wN n] := by
  classical
  intro S S' tr ns log ri σ n u τ m h hs he hu ho hn hp hsig
  by_contra hbad
  have guard : ajAllGuards n (ajQ [m,wN n]) [] log := by
    intro r δ hr
    refine ⟨fun l hl hq => hbad ⟨r,δ,l,hr,hl,hq⟩,?_,ajReveal_guard h hu ho hn hr,?_⟩
    · intro l hl hq
      rcases ajCt_cases (ajLog_rule h hr) hl with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [ajQ,asQs] at hq
    · intro eq; subst r; exact ajLog_noPQ h hp δ hr
  have safe := ssSafe_bundle hs he (ajSafe_run (n := n) h (.inr ⟨m,rfl⟩) (.inl rfl) guard (ajOwned_of h hu ho))
  have bad : ¬ ajS n (ajQ [m,wN n]) [] (wSign m (wN n)) := fun hh => ajS_sign.1 hh rfl
  rcases hsig with hh | hh | hh
  · exact bad ((ajS_eq hh).1 safe.1)
  · exact bad ((ajS_eq hh).1 safe.2.1)
  · exact bad ((ajS_eq hh).1 safe.2.2)

theorem ssCert_eq : ∀ {tr tl : List (List Fact)} {ri : Rule} {σ : Subst} {acts : List Fact} {k}, σ.valuation thy.sig → ajValid k → thy.Admissible (Trace.ofLists tr) → ri.EqE thy.equations thy.sig (rule_Source_Send.subst σ) → ri.acts = ↑acts → (∀ j f, asAt (tl ++ [acts]) j f → asAt tr j f) → (weq (asV σ "nr_pk") (wPk k) → weq (asV σ "sig_j_sig_pk") (wSign (ajNMsg σ) k)) ∧ (weq (asV σ "j_sig_pk") (wPk k) → weq (asV σ "sig_j_ltk") (wSign (ssLMsg σ) k) ∧ weq (asV σ "sig_j_eph") (wSign (ssEMsg σ) k)) := by
  intro tr tl ri σ acts k hv hk had he ha hext
  have v := (ajVal_vars hv).1
  have vp (s : String) := ajValid_shapes.2.2 (.pub s) (by rfl)
  have ht : ajValid wTrue := by change msrMsg wTrue ∧ wTrue.isGround = true; simp [thy,msrMsg,Term.wellSorted]
  have vr (s : String) {m : Term} (hm : ajValid m) (p : String) (hp : weq (asV σ p) (wPk k)) (ha' : wE (wVer (asV σ s) m (asV σ p)) wTrue ∈ (rule_Source_Send.subst σ).acts) : weq (asV σ s) (wSign m k) := by
    apply ajVerify (v s) hm (v p) hk hp
    refine ajRestr_eq had ?_ ht (hext _ _ (ajAt_step he ha ha'))
    refine ⟨⟨rfl,?_⟩,by simp [(v s).2,(v p).2,hm.2]⟩
    rw [Term.wellSorted_app]
    refine ⟨by simp [thy],rfl,?_⟩
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨(v s).1.1,(v s).1.2⟩
    · exact ⟨hm.1.1,hm.1.2⟩
    · exact ⟨(v p).1.1,(v p).1.2⟩
  have vn : ajValid (ajNMsg σ) := (ajValid_shapes.1 (vp _) (v _)).1
  have vl : ajValid (ssLMsg σ) := (ajValid_shapes.1 (vp _) (ajValid_shapes.1 (ajValid_shapes.1 (vp _) (v _)).2 (v _)).1).1
  have ve : ajValid (ssEMsg σ) := (ajValid_shapes.1 (vp _) (ajValid_shapes.1 (v _) (v _)).1).1
  constructor
  · intro hp; exact vr _ vn _ hp (by simp [rule_Source_Send,Fact.subst,msrPair,asV])
  · intro hp; exact ⟨vr _ vl _ hp (by simp [rule_Source_Send,Fact.subst,msrPair,asV]), vr _ ve _ hp (by simp [rule_Source_Send,Fact.subst,msrPair,asV])⟩

theorem ssCert_L_origin : ∀ {S S' tr ns log ri} {σ τ : Subst} {n}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Send.subst σ) → σ.valuation thy.sig → ajHas log ajJE τ → ajJG τ = wN n → ¬ asExists tr (ajRevJ (ajSelNR τ) (wPk (wN n))) → ajNoPQ tr → weq (asV σ "sig_j_ltk") (wSign (ssLMsg σ) (wN n)) → weq (wG (asV σ "k")) (wG (ajJF τ)) := by
  intro S S' tr ns log ri σ τ n h hs he hv ht hn hrev hpq hsig
  have ho : ajOwner n ajJE τ := .inr ⟨rfl,.inl hn⟩
  have hno : ajNoOwner n tr ajJE τ := ⟨fun e => by have hb := congrArg Rule.name e; contradiction,fun _ => ⟨fun _ => hrev,fun e => (((ajEnrolled_distinct h ht).1 hn).1 e).elim⟩⟩
  obtain ⟨r,δ,l,hl,hrow,hq⟩ := ssFind_sig h hs he ht ho hno hpq (.inr (.inl hsig))
  have dv := (ajLog_fact h r δ hl).1
  have vf := (ajVal_vars dv).2.1
  have g {x : Term} (hx : ajValid x) := (ajValid_shapes.1 (ajValid_shapes.2.2 (.pub "g") rfl) hx).2
  have pk {a} (ha : ajValid a) := ajValid_shapes.2.1 ha
  have pair {a b} (ha : ajValid a) (hb : ajValid b) := (ajValid_shapes.1 ha hb).1
  have v1 := g ((ajVal_vars hv).1 "k")
  have v2 := (ajVal_vars hv).1 "j_apke_pk"
  have vr := pair v1 v2
  rcases ajSig_cases (ajLog_rule h hl) hrow with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hb := (ajSig_match (pk (vf "j_sig_sk")) vr (vf "nr_sk") hq).1
    contradiction
  · obtain ⟨_,hp,hk⟩ := ajSig_match (pair (g (vf "j_fetching_sk")) (pk (vf "j_apke_sk"))) vr (vf "j_sig_sk") hq
    obtain ⟨-,he'⟩ := ajLog_unique h n ajJE τ ajJE δ ht (ajOwner_fr ho) hl (ajOwner_fr (.inr ⟨rfl,.inl (ajFresh_val_eq dv hk)⟩))
    subst δ
    exact (asPair_eq (g (vf "j_fetching_sk")).1 (pk (vf "j_apke_sk")).1 v1.1 v2.1 hp).1.symm
  · have hb := (ajSig_match (pair (pk (vf "j_epke_sk")) (pk (vf "j_eapke_sk"))) vr (vf "j_sig_sk") hq).1
    contradiction

theorem ssCert_N_origin : ∀ {S S' tr ns log ri} {σ τ : Subst} {n}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Send.subst σ) → σ.valuation thy.sig → ajHas log ajNL τ → ajNS τ = wN n → ¬ asExists tr (ajRevN (ajSelNR τ)) → ajNoPQ tr → weq (asV σ "sig_j_sig_pk") (wSign (ajNMsg σ) (wN n)) → ∃ δ, ajHas log ajJE δ ∧ δ.valuation thy.sig ∧ weq (asPub δ "NR") (asPub τ "NR") ∧ weq (asV σ "j_sig_pk") (wPk (ajJG δ)) := by
  intro S S' tr ns log ri σ τ n h hs he hv ht hn hrev hpq hsig
  have ho : ajOwner n ajNL τ := .inl ⟨rfl,hn⟩
  have hno : ajNoOwner n tr ajNL τ := ⟨fun _ => hrev,fun e => by have hb := congrArg Rule.name e; contradiction⟩
  obtain ⟨r,δ,l,hl,hrow,hq⟩ := ssFind_sig h hs he ht ho hno hpq (.inl hsig)
  have dv := (ajLog_fact h r δ hl).1
  have vf := (ajVal_vars dv).2.1
  have g {x : Term} (hx : ajValid x) := (ajValid_shapes.1 (ajValid_shapes.2.2 (.pub "g") rfl) hx).2
  have pk {a} (ha : ajValid a) := ajValid_shapes.2.1 ha
  have pair {a b} (ha : ajValid a) (hb : ajValid b) := (ajValid_shapes.1 ha hb).1
  have vj := (ajVal_vars hv).1 "j_sig_pk"
  rcases ajSig_cases (ajLog_rule h hl) hrow with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨_,hpk,hsk⟩ := ajSig_match (pk (vf "j_sig_sk")) vj (vf "nr_sk") hq
    exact ⟨δ,hl,dv,ajEnroll_NR h ht hn hl (ajFresh_val_eq dv hsk),hpk.symm⟩
  · have hb := (ajSig_match (pair (g (vf "j_fetching_sk")) (pk (vf "j_apke_sk"))) vj (vf "j_sig_sk") hq).1
    contradiction
  · have hb := (ajSig_match (pair (pk (vf "j_epke_sk")) (pk (vf "j_eapke_sk"))) vj (vf "j_sig_sk") hq).1
    contradiction

theorem ssCert_E_origin : ∀ {S S' tr ns log ri} {σ τ : Subst} {n}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_Source_Send.subst σ) → σ.valuation thy.sig → ajHas log ajJE τ → ajJG τ = wN n → ¬ asExists tr (ajRevJ (ajSelNR τ) (wPk (wN n))) → ajNoPQ tr → weq (asV σ "sig_j_eph") (wSign (ssEMsg σ) (wN n)) → ∃ δ, ajHas log rule_Journalist_Register_Ephemeral_Key δ ∧ δ.valuation thy.sig ∧ weq (asV σ "j_eapke_pk") (wPk (asFr δ "j_eapke_sk")) := by
  intro S S' tr ns log ri σ τ n h hs he hv ht hn hrev hpq hsig
  have ho : ajOwner n ajJE τ := .inr ⟨rfl,.inl hn⟩
  have hno : ajNoOwner n tr ajJE τ := ⟨fun e => by have hb := congrArg Rule.name e; contradiction,fun _ => ⟨fun _ => hrev,fun e => (((ajEnrolled_distinct h ht).1 hn).1 e).elim⟩⟩
  obtain ⟨r,δ,l,hl,hrow,hq⟩ := ssFind_sig h hs he ht ho hno hpq (.inr (.inr hsig))
  have dv := (ajLog_fact h r δ hl).1
  have vf := (ajVal_vars dv).2.1
  have g {x : Term} (hx : ajValid x) := (ajValid_shapes.1 (ajValid_shapes.2.2 (.pub "g") rfl) hx).2
  have pk {a} (ha : ajValid a) := ajValid_shapes.2.1 ha
  have pair {a b} (ha : ajValid a) (hb : ajValid b) := (ajValid_shapes.1 ha hb).1
  have v1 := (ajVal_vars hv).1 "j_epke_pk"
  have v2 := (ajVal_vars hv).1 "j_eapke_pk"
  have vr := pair v1 v2
  rcases ajSig_cases (ajLog_rule h hl) hrow with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have hb := (ajSig_match (pk (vf "j_sig_sk")) vr (vf "nr_sk") hq).1
    contradiction
  · have hb := (ajSig_match (pair (g (vf "j_fetching_sk")) (pk (vf "j_apke_sk"))) vr (vf "j_sig_sk") hq).1
    contradiction
  · obtain ⟨_,hp,_⟩ := ajSig_match (pair (pk (vf "j_epke_sk")) (pk (vf "j_eapke_sk"))) vr (vf "j_sig_sk") hq
    exact ⟨δ,hl,dv,(ajPair_tail (pk (vf "j_epke_sk")) (pk (vf "j_eapke_sk")) v1 v2 hp).symm⟩

theorem ssCertified : ∀ {S S' tr tl ns log ri} {σ : Subst} {acts : List Fact}, AJRun S tl ns log → LStep thy.equations thy.sig thy.protocol S ri S' → σ.valuation thy.sig → thy.Admissible (Trace.ofLists tr) → ri.EqE thy.equations thy.sig (rule_Source_Send.subst σ) → ri.acts = ↑acts → (∀ j f, asAt (tl ++ [acts]) j f → asAt tr j f) → ¬ asExists tl (ajRevN (asPub σ "NR")) → (∀ p : Dom thy.sig .msg, ¬ asExists tl (ajRevJ (asPub σ "NR") p.1)) → ∃ δ η : Subst, ajHas log ajJE δ ∧ ajHas log rule_Journalist_Register_Ephemeral_Key η ∧ δ.valuation thy.sig ∧ η.valuation thy.sig ∧ weq (wG (asV σ "k")) (wG (ajJF δ)) ∧ weq (asV σ "j_eapke_pk") (wPk (asFr η "j_eapke_sk")) := by
  intro S S' tr tl ns log ri σ acts h hs hv had he ha hext hnrev hjrev
  have hpre : asAt tr tl.length wPre := hext _ _ (ajAt_step he ha (g := wPre) (by simp [rule_Source_Send,Fact.subst,wPre,wA]))
  have hpq := ajNoPQ_prefix had hext hpre
  obtain ⟨τ,hτ,hvτ,hnr,hnpk⟩ := ssNews_origin h hs he
  obtain ⟨n,hn⟩ := (msrVal_const hvτ (v := ⟨"ltk",.fresh⟩)).1 rfl
  have hn' : ajNS τ = wN n := hn
  rw [hn'] at hnpk
  have hnrev' : ¬ asExists tl (ajRevN (ajSelNR τ)) := by
    rintro ⟨i,hi⟩
    exact hnrev ⟨i,asAt_eq hi ⟨rfl,.cons hnr .nil⟩⟩
  have sv (k : String) : ajValid (wN k) := ⟨wConstMsg.2 k,rfl⟩
  have hsigN := (ssCert_eq hv (sv n) had he ha hext).1 hnpk
  obtain ⟨δ,hδ,hvδ,hnrδ,hspk⟩ := ssCert_N_origin h hs he hv hτ hn' hnrev' hpq hsigN
  obtain ⟨j,hj⟩ := (msrVal_const hvδ (v := ⟨"j_sig_sk",.fresh⟩)).1 rfl
  have hj' : ajJG δ = wN j := hj
  rw [hj'] at hspk
  have hjrev' : ¬ asExists tl (ajRevJ (ajSelNR δ) (wPk (wN j))) := by
    rintro ⟨i,hi⟩
    have v := ajValid_shapes.2.1 (sv j)
    exact hjrev (wDom _ v.1 v.2) ⟨i,asAt_eq hi ⟨rfl,.cons (hnr.trans hnrδ.symm) (.cons (.refl _) .nil)⟩⟩
  obtain ⟨hsigL,hsigE⟩ := (ssCert_eq hv (sv j) had he ha hext).2 hspk
  have hfetch := ssCert_L_origin h hs he hv hδ hj' hjrev' hpq hsigL
  obtain ⟨η,hη,hvη,heph⟩ := ssCert_E_origin h hs he hv hδ hj' hjrev' hpq hsigE
  exact ⟨δ,η,hδ,hη,hvδ,hvη,hfetch,heph⟩

abbrev SSVal := Bool → Nat → Bool
abbrev ssZero : SSVal := fun _ _ => false
def ssJoin (a b : SSVal) : SSVal := fun l => msrPairVal (a l) (b l)
def ssLeft (a : SSVal) : SSVal := fun l i => a l (2*i)
def ssRight (a : SSVal) : SSVal := fun l i => a l (2*i+1)
def ssMask (a : SSVal) : SSVal := fun l => if l then fun _ => false else msrPairVal (a true) (a false)
def ssUnmask (a : SSVal) : SSVal := fun l i => a false (if l then 2*i else 2*i+1)
def ssModel (m k : String) : Model where
  V := SSVal
  const c := fun l _ => l && (c == .fresh m || c == .fresh k)
  fn f xs := match f.name, xs with
    | "pair", [a,b] => ssJoin a b
    | "fst", [a] => ssLeft a
    | "snd", [a] => ssRight a
    | "mult", [a,b] => fun l i => a l i ^^ b l i
    | "inv", [a] => a
    | "exp", [a,_] => a
    | "senc", [a,_] => a
    | "sdec", [a,_] => a
    | "pk", [a] => fun l _ => !l && a true 0
    | "APKE_Enc", [_,p,a,b,_] => ssJoin (if p false 0 then ssMask a else a) b
    | "APKE_Dec_Adversary", [a,k] => if k true 0 then ssUnmask (ssLeft a) else ssLeft a
    | "APKE_AD", [a] => ssRight a
    | "PKE_Enc", [_,a] => a
    | "PKE_Dec_Adversary", [a,_] => a
    | _, _ => ssZero
abbrev ssEval (m k : String) := (ssModel m k).eval (fun _ => ssZero)
def ssSafe (m k : String) (t : Term) := ∀ i, ssEval m k t true i = false

theorem ssLeft_join : ∀ a b : SSVal, ssLeft (ssJoin a b) = a := by
  intro a b; funext l i
  have h : (2*i)%2 = 0 ∧ (2*i)/2 = i := by omega
  simp [ssLeft,ssJoin,msrPairVal,h.1,h.2]

theorem ssRight_join : ∀ a b : SSVal, ssRight (ssJoin a b) = b := by
  intro a b; funext l i
  have h : (2*i+1)%2 ≠ 0 ∧ (2*i+1)/2 = i := by omega
  simp [ssRight,ssJoin,msrPairVal,h.1,h.2]

theorem ssUnmask_mask : ∀ a : SSVal, ssUnmask (ssMask a) = a := by
  intro a; funext l i
  have h : (2*i)%2 = 0 ∧ (2*i)/2 = i := by omega
  have ht : (2*i+1)%2 ≠ 0 ∧ (2*i+1)/2 = i := by omega
  cases l <;> simp [ssUnmask,ssMask,msrPairVal,h.1,h.2,ht.1,ht.2]

theorem ssMask_cancel : ∀ (b : Bool) (a d : SSVal), (if b then ssUnmask (ssLeft (ssJoin (if b then ssMask a else a) d)) else ssLeft (ssJoin (if b then ssMask a else a) d)) = a := by
  intro b a d
  cases b
  · exact ssLeft_join a d
  · exact (congrArg ssUnmask (ssLeft_join (ssMask a) d)).trans (ssUnmask_mask a)

def ssFields (s : String) (l : List Term) : List Term :=
  if s = "APKE_MessageSpace" then [] else
  if s = "Passphrase" then l.drop 1 else
  if s = "LongTerm_Source_Key" then l else
  if s = "Journalist_Ephemeral_Key_Reveal" then (l.drop 1).take 1 else asFields s l
def ssMeta (m k : String) (t : Term) : Prop := ∀ a p v, ajValid a → ajValid p → ajValid v → weq t (asPt a p v) → ssSafe m k a
def ssMarked (m k : String) (f : Fact) : Prop := (∀ t ∈ ssFields f.symbol.name f.args, ssSafe m k t) ∧ (f.symbol.name = "APKE_MessageSpace" → ∀ t ∈ f.args, ssMeta m k t)
def ssNoE (k : String) (tr : List (List Fact)) : Prop := ¬ asExists tr (wF "Reveal_Journalist_EAPKE" [wPk (wN k)])
abbrev ssEReg := rule_Journalist_Register_Ephemeral_Key

theorem ssSat : ∀ m k, (ssModel m k).Satisfies thy.equations := by
  intro m k e he ρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply ssLeft_join
  · apply ssRight_join
  · rfl
  · funext l i; apply Bool.xor_comm
  · funext l i; apply Bool.xor_assoc
  · funext l i; apply Bool.xor_false
  · funext l i; apply Bool.xor_self
  · rfl
  · rfl
  · rfl
  · rfl
  · exact ssMask_cancel ((ρ ⟨"skR",.msg⟩) true 0) (ρ ⟨"m",.msg⟩) (ρ ⟨"ad",.msg⟩)
  · apply ssRight_join
  · rfl

theorem ssSafe_fresh : ∀ {m k n}, ssSafe m k (wN n) ↔ n ≠ m ∧ n ≠ k := by
  intro m k n
  change (∀ _ : Nat, (true && ((Const.fresh n == Const.fresh m) || (Const.fresh n == Const.fresh k))) = false) ↔ _
  simp

def ssCtor (m k : String) (t : Term) : Prop := ssSafe m k t
abbrev ssFlag (m k : String) (t : Term) := (ssEval m k t) false 0
def ssGuard (m k : String) (r : Rule) (σ : Subst) : Prop :=
  (∀ n, ajFr n r σ → ssSafe m k (wN n) ∨ (r = rule_Source_Send ∧ asFr σ "msg" = wN n ∧ ssFlag m k (asV σ "j_eapke_pk") = true) ∨ (r = ssEReg ∧ asFr σ "j_eapke_sk" = wN n)) ∧
  (r = rule_Reveal_Journalist_EAPKE → ssSafe m k (asFr σ "j_eapke_sk")) ∧
  (r = rule_Source_Send → ssSafe m k (asFr σ "x")) ∧
  (r = ssEReg → ssSafe m k (asFr σ "j_epke_sk"))
def ssLocal (m k : String) (r : Rule) (σ : Subst) : Prop := (∀ f ∈ (r.subst σ).prems, ssMarked m k f) → ssGuard m k r σ → ∀ f ∈ (r.subst σ).concs, ssMarked m k f

theorem ssSafe_eq : ∀ {m k a b}, weq a b → (ssSafe m k a ↔ ssSafe m k b) := by
  intro m k a b h
  have he : ssEval m k a = ssEval m k b := Model.eval_sound (ssSat m k) (fun _ => ssZero) h
  have he' (i : Nat) : ssEval m k a true i = ssEval m k b true i := congrFun (congrFun (α := Bool) he true) i
  exact ⟨fun ha i => (he' i).symm.trans (ha i), fun hb i => (he' i).trans (hb i)⟩

theorem ssSafe_consts : (∀ m k s, ssSafe m k (wP s)) ∧ (∀ {m k σ x}, σ.valuation thy.sig → asFr σ x ≠ wN m → asFr σ x ≠ wN k → ssSafe m k (asFr σ x)) ∧ (∀ {m k σ x}, σ.valuation thy.sig → ssSafe m k (asPub σ x)) := by
  refine ⟨fun m k s i => ?_,?_,?_⟩
  · change (true && ((Const.pub s == Const.fresh m) || (Const.pub s == Const.fresh k))) = false
    simp
  · intro m k σ x hv hm hk
    obtain ⟨n,hn⟩ := (msrVal_const hv (v := ⟨x,.fresh⟩)).1 rfl
    change asFr σ x = wN n at hn
    rw [hn]
    apply ssSafe_fresh.2
    refine ⟨fun h => hm (hn.trans (congrArg wN h)),fun h => hk (hn.trans (congrArg wN h))⟩
  · intro m k σ x hv
    obtain ⟨n,hn⟩ := (msrVal_const hv (v := ⟨x,.pub⟩)).2 rfl
    change asPub σ x = wP n at hn
    rw [hn]
    exact (by
      intro i
      change (true && ((Const.pub n == Const.fresh m) || (Const.pub n == Const.fresh k))) = false
      simp)

theorem ssPair_safe : ∀ {m k a b}, ssSafe m k (wPair a b) ↔ ssSafe m k a ∧ ssSafe m k b := by
  intro m k a b
  change (∀ i, msrPairVal (ssEval m k a true) (ssEval m k b true) i = false) ↔ _
  constructor
  · intro h; constructor <;> intro i
    · have ha := h (2*i)
      have he : (2*i)%2=0 ∧ (2*i)/2=i := by omega
      simpa [msrPairVal,he.1,he.2] using ha
    · have ha := h (2*i+1)
      have he : (2*i+1)%2≠0 ∧ (2*i+1)/2=i := by omega
      simpa [msrPairVal,he.1,he.2] using ha
  · rintro ⟨ha,hb⟩ i; unfold msrPairVal; split
    · exact ha _
    · exact hb _

theorem ssOrigin_send : ∀ {r : Rule} {σ : Subst} {f : Fact}, r ∈ thy.protocol → f ∈ (r.subst σ).acts → f.symbol.name = "SourceSubmission" → r = rule_Source_Send ∧ f = asSSub σ := by
  intro r σ f hr hf hn
  rw [Rule.subst_acts] at hf
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
  change g.symbol.name = "SourceSubmission" at hn
  have e : r = rule_Source_Send := by
    by_contra hne
    have hh : ∀ a ∈ r.acts, a.symbol.name ≠ "SourceSubmission" := by
      rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
      · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | decide
      · decide
      · decide
      · decide
      · decide
      · simp [MD.fn]
    exact hh g hg hn
  subst r
  refine ⟨rfl,?_⟩
  simp [rule_Source_Send] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction

theorem ssAPKE_shape : ∀ {m k a p d i x}, ssSafe m k d → (ssSafe m k x ∨ ssFlag m k p = true) → ssSafe m k (wAE a p x d i) := by
  intro m k a p d i x hd hx
  have joinSafe (b : Bool) (u v : SSVal) (hu : (∀ i, u true i = false) ∨ b = true) (hv : ∀ i, v true i = false) (j : Nat) : ssJoin (if b then ssMask u else u) v true j = false := by
    have hs (i : Nat) : (if b then ssMask u else u) true i = false := by
      cases b
      · rcases hu with h | h
        · exact h i
        · contradiction
      · rfl
    unfold ssJoin msrPairVal; split
    · exact hs _
    · exact hv _
  intro j
  exact joinSafe (ssFlag m k p) (ssEval m k x) (ssEval m k d) hx hd j

theorem ssCertified_trace : ∀ {S tr ns j id sFetch sApke jEapke jFetch nr m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr j (asSub id sFetch sApke jEapke jFetch nr m) → ¬ asBefore tr j (ajRevN nr) → (∀ p : Dom thy.sig .msg, ¬ asBefore tr j (ajRevJ nr p.1)) → ∃ δ η : Subst, δ.valuation thy.sig ∧ η.valuation thy.sig ∧ weq jFetch (wG (ajJF δ)) ∧ weq jEapke (wPk (asFr η "j_eapke_sk")) ∧ asBefore tr j (wH (wG (ajJF δ))) ∧ asBefore tr j (wH (wPk (asFr η "j_eapke_sk"))) := by
  intro S tr ns j id sFetch sApke jEapke jFetch nr m hr had hat hn hj
  obtain ⟨s,s',tl,ns',ri,r,σ,acts,hp,hs,hr',hv,he,ha,hidx,⟨f,hf,hq⟩,hext⟩ := asTrace_step hr hat
  obtain ⟨rfl,rfl⟩ := ssOrigin_send hr' hf (congrArg FactSymbol.name hq.1.symm)
  subst j
  have hargs := hq.2
  change asRC [id,sFetch,sApke,jEapke,jFetch,nr,m] [asFr σ "id",wG (asV σ "s_fetching_sk"),wPk (asV σ "s_apke_sk"),asV σ "j_eapke_pk",wG (asV σ "k"),asPub σ "NR",asFr σ "msg"] at hargs
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
  have hk := hargs.2.2.2.2.2.1
  have lift {f g : Fact} (hf : asExists tl f) (heq : asFE g f) : asBefore tr tl.length g := by
    obtain ⟨i,hi,hi'⟩ := ajBefore_ext hext hf
    exact ⟨i,hi,asAt_eq hi' heq⟩
  have hn' : ¬ asExists tl (ajRevN (asPub σ "NR")) := fun hh => hn (lift hh ⟨rfl,.cons hk .nil⟩)
  have hj' (p : Dom thy.sig .msg) : ¬ asExists tl (ajRevJ (asPub σ "NR") p.1) := fun hh => hj p (lift hh ⟨rfl,.cons hk (.cons (.refl _) .nil)⟩)
  obtain ⟨log,hl⟩ := ajRun_log hp
  obtain ⟨δ,η,hδ,hη,hvδ,hvη,hg,hp⟩ := ssCertified hl hs hv had he ha hext hn' hj'
  refine ⟨δ,η,hvδ,hvη,hargs.2.2.2.2.1.trans hg,hargs.2.2.2.1.trans hp,?_,?_⟩
  · apply ajBefore_ext hext
    exact (ajLog_fact hl _ _ hδ).2 _ (by simp [rule_Journalist_Enrollment,Fact.subst,asFr,wH,wF])
  · apply ajBefore_ext hext
    exact (ajLog_fact hl _ _ hη).2 _ (by simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst,asFr,wH,wF])

theorem ssSafe_ops : ∀ m k, (∀ a, ssSafe m k (wPk a)) ∧ (∀ a, ssSafe m k (wKdf a)) ∧ (∀ a b, ssSafe m k (wExp a b) ↔ ssSafe m k a) ∧ (∀ a b, ssSafe m k (msrSenc a b) ↔ ssSafe m k a) ∧ (∀ a b, ssSafe m k (wPE a b) ↔ ssSafe m k b) ∧ (∀ a b, ssSafe m k (wSign a b)) := by
  intro m k
  exact ⟨fun a i => rfl,fun a i => rfl,fun a b => Iff.rfl,fun a b => Iff.rfl,fun a b => Iff.rfl,fun a b i => rfl⟩

theorem ssPred_transfer : ∀ {P : Term → Prop} {a b}, (∀ x y, weq x y → P x → P y) → asRC a b → (∀ t ∈ a, P t) → ∀ t ∈ b, P t := by
  intro P a b hb he
  induction he with
  | nil => simp
  | cons he hr ih =>
    intro hs t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hb _ _ he (hs _ (by simp))
    · exact ih (fun _ hu => hs _ (by simp [hu])) _ ht

theorem ssSame_fields : ∀ {s a b}, asRC a b → asRC (ssFields s a) (ssFields s b) := by
  intro s a b h
  have take1 {a b : List Term} (h : asRC a b) : asRC (a.take 1) (b.take 1) := by
    cases h
    · exact .nil
    · exact .cons (by assumption) .nil
  unfold ssFields
  split
  · exact .nil
  split
  · exact asRC_drop h _
  split
  · exact h
  split
  · exact take1 (asRC_drop h _)
  unfold asFields
  split
  · exact take1 (asRC_drop h _)
  unfold asSel
  split
  · exact h
  split
  · exact asRC_drop h _
  split
  · exact asRC_drop h _
  · exact .nil

theorem ssPlain_meta : ∀ {m k t}, ssSafe m k t → ssMeta m k t := by
  intro m k t hs a p v ha hp hv h
  have hp1 := (ssPair_safe.1 ((ssSafe_eq h).1 hs)).2
  exact (ssPair_safe.1 hp1).1

theorem ssMark_transfer : ∀ {m k f g}, asFE f g → ssMarked m k f → ssMarked m k g := by
  intro m k f g h hf
  have hn := congrArg FactSymbol.name h.1
  constructor
  · have hf' : asRC (ssFields f.symbol.name f.args) (ssFields g.symbol.name g.args) := by
      rw [← hn]; exact ssSame_fields h.2
    exact ssPred_transfer (fun _ _ e he => (ssSafe_eq e).1 he) hf' hf.1
  · intro hname
    apply ssPred_transfer (P := ssMeta m k) _ h.2 (hf.2 (hn.trans hname))
    intro x y he hx a p v ha hp hv hq
    exact hx a p v ha hp hv (he.trans hq)

theorem ssCipher_protected : ∀ {m k a p x d i}, weq p (wPk (wN k)) → ssSafe m k d → ssSafe m k (wAE a p x d i) := by
  intro m k a p x d i hp hd
  apply ssAPKE_shape hd
  right
  have he : ssEval m k p = ssEval m k (wPk (wN k)) := Model.eval_sound (ssSat m k) (fun _ => ssZero) hp
  have h' : ssFlag m k p = ssFlag m k (wPk (wN k)) := congrFun (congrFun (α := Bool) he false) 0
  apply h'.trans
  change (!false && (true && ( (Const.fresh k == Const.fresh m) || (Const.fresh k == Const.fresh k)))) = true
  simp

theorem ssCertified_fresh_keys : ∀ {S tr ns j id sf sa je jf nr m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr j (asSub id sf sa je jf nr m) → ¬ asBefore tr j (ajRevN nr) → (∀ p : Dom thy.sig .msg, ¬ asBefore tr j (ajRevJ nr p.1)) → ∃ f e : String, weq jf (wG (wN f)) ∧ weq je (wPk (wN e)) ∧ asBefore tr j (wH (wG (wN f))) ∧ asBefore tr j (wH (wPk (wN e))) := by
  intro S tr ns j id sf sa je jf nr m h had hact hn hj
  obtain ⟨δ,η,hd,he,hf,hk,hfb,hkb⟩ := ssCertified_trace h had hact hn hj
  obtain ⟨f,hf'⟩ := (msrVal_const hd (v := ⟨"j_fetching_sk",.fresh⟩)).1 rfl
  obtain ⟨e,he'⟩ := (msrVal_const he (v := ⟨"j_eapke_sk",.fresh⟩)).1 rfl
  change ajJF δ = wN f at hf'
  change asFr η "j_eapke_sk" = wN e at he'
  rw [hf'] at hf hfb
  rw [he'] at hk hkb
  exact ⟨f,e,hf,hk,hfb,hkb⟩

theorem ssSafe_message_bad : ∀ m k, ¬ ssSafe m k (wN m) := by
  intro m k h
  exact (ssSafe_fresh.1 h).1 rfl

theorem ssSafe_key_bad : ∀ m k, ¬ ssSafe m k (wN k) := by
  intro m k h
  exact (ssSafe_fresh.1 h).2 rfl

theorem ssSafe_eq_excludes_message : ∀ {m k : String} {t : Term}, ssSafe m k t → ¬ weq t (wN m) := by
  intro m k t hs he
  exact ssSafe_message_bad m k ((ssSafe_eq he).1 hs)

theorem ssMarked_K_excludes_message : ∀ {m k : String} {t : Term}, ssMarked m k (kFact t) → ¬ weq t (wN m) := by
  intro m k t h
  apply ssSafe_eq_excludes_message (k := k)
  exact h.1 t (by simp [ssFields, asFields, asSel, kFact])

theorem ssMarked_K_fact_excludes_message : ∀ {m k : String} {f : Fact}, ssMarked m k f → ¬ asFE (kFact (wN m)) f := by
  intro m k f hm he
  have hk := ssMark_transfer he.symm hm
  exact ssMarked_K_excludes_message hk (.refl _)

theorem ssMarked_state_blocks_send : ∀ {m k : String} {S S' : List Fact} {ri : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (MD.inn.subst σ) → (∀ f ∈ S, ssMarked m k f) → ¬ asFE (kFact (wN m)) (kFact (asV σ "x.0")) := by
  intro m k S S' ri σ hs he hm hk
  have hp : kFact (asV σ "x.0") ∈ (MD.inn.subst σ).prems := by
    simp [MD.inn, MD.x, kFact, Fact.subst, asV] <;> rfl
  obtain ⟨g,hg,_,hkg⟩ := asPremOf hs he hp
  exact ssMarked_K_fact_excludes_message (hm g hg) (hk.trans hkg)

theorem ssMarked_state_blocks_action : ∀ {m k : String} {S S' : List Fact} {ri : Rule} {σ : Subst} {g : Fact}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (MD.inn.subst σ) → (∀ f ∈ S, ssMarked m k f) → g ∈ (MD.inn.subst σ).acts → ¬ asFE (kFact (wN m)) g := by
  intro m k S S' ri σ g hs he hm hg
  have h : (MD.inn.subst σ).acts = {kFact (asV σ "x.0")} := rfl
  rw [h,Multiset.mem_singleton] at hg
  subst g
  exact ssMarked_state_blocks_send hs he hm

theorem ssMarked_state_blocks_any_md_send : ∀ {m k : String} {S S' : List Fact} {ri : Rule} {σ : Subst} {acts : List Fact}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (MD.inn.subst σ) → (∀ f ∈ S, ssMarked m k f) → ri.acts = ↑acts → ∀ g ∈ acts, ¬ asFE (kFact (wN m)) g := by
  intro m k S S' ri σ acts hs he hm ha g hg hkg
  have hg' : g ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hg
  obtain ⟨f,hf,heq⟩ := he.2.2.1.mem hg'
  exact ssMarked_state_blocks_action hs he hm hf (hkg.trans heq)

theorem ssOrigin_K : ∀ {r : Rule} {σ : Subst} {f : Fact}, r ∈ thy.protocol → f ∈ (r.subst σ).acts → f.symbol.name = "K" → r = MD.inn := by
  intro r σ f hr hf hn
  rw [Rule.subst_acts] at hf
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
  change g.symbol.name = "K" at hn
  rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ((show ∀ a ∈ _, a.symbol.name ≠ "K" from by decide) g hg hn).elim
  · simp [MD.out] at hg
  · rfl
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem ssMarked_prefix_blocks_K : ∀ {S tr ns m k}, ASRun S tr ns → (∀ S₀ tr₀ ns₀, ASRun S₀ tr₀ ns₀ → (∀ j f, asAt tr₀ j f → asAt tr j f) → ∀ f ∈ S₀, ssMarked m k f) → ¬ asExists tr (kFact (wN m)) := by
  intro S tr ns m k h hinv
  rintro ⟨j,hj⟩
  obtain ⟨s,s',tl,ns',ri,r,σ,acts,hp,hs,hr,hv,he,ha,hi,⟨g,hg,hq⟩,hext⟩ := asTrace_step h hj
  have hn : g.symbol.name = "K" := congrArg FactSymbol.name hq.1.symm
  have hr' := ssOrigin_K hr hg hn
  subst r
  exact ssMarked_state_blocks_action (k := k) hs he (hinv s tl ns' hp (fun i f hf => hext i f (asAt_append.2 (.inl hf)))) hg hq

theorem ssMarked_new : ∀ {m k n : String} {S S' : List Fact}, (∀ f ∈ S, ssMarked m k f) → (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (wN n)} → ∀ f ∈ S', ssMarked m k f := by
  intro m k n S S' hs he f hf
  have hm : f ∈ (S' : Multiset Fact) := Multiset.mem_coe.2 hf
  rw [he, Multiset.mem_add, Multiset.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact hs _ (Multiset.mem_coe.1 hm)
  · simp [ssMarked,ssFields,frFact,asFields,asSel]

theorem ssMarked_step_of_local : ∀ {m k : String} {S S' : List Fact} {ri r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (r.subst σ) → (∀ f ∈ S, ssMarked m k f) → ssLocal m k r σ → ssGuard m k r σ → ∀ f ∈ S', ssMarked m k f := by
  intro m k S S' ri r σ hs he hstate hlocal hguard f hf
  rcases hs.mem_succ hf with hf | hf
  · exact hstate f hf
  · obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem hf
    apply ssMark_transfer hfg.symm
    apply hlocal _ hguard g hg
    intro p hp
    obtain ⟨u,hu,_,hpu⟩ := asPremOf hs he hp
    exact ssMark_transfer hpu.symm (hstate u hu)

theorem ssMarked_run_of_local : ∀ {S tr ns log m k}, AJRun S tr ns log → (∀ r σ, ajHas log r σ → ssLocal m k r σ ∧ ssGuard m k r σ) → ∀ f ∈ S, ssMarked m k f := by
  intro S tr ns log m k h
  induction h with
  | nil => simp
  | @new S S' tr ns log n h hn he ih =>
    intro hg
    exact ssMarked_new (ih (fun r σ hr => hg r σ (List.mem_append_left _ hr))) he
  | @step S S' tr ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro hg
    have hc' := hg r σ (by simp)
    exact ssMarked_step_of_local hs he (ih (fun u τ hu => hg u τ (List.mem_append_left _ hu))) hc'.1 hc'.2

theorem ssMarked_md_out : ∀ m k σ, ssLocal m k MD.out σ := by
  intro m k σ hp hg
  simpa [MD.out, ssMarked, ssFields, asFields, asSel, Fact.subst, kFact] using hp

theorem ssMarked_md_in : ∀ m k σ, ssLocal m k MD.inn σ := by
  intro m k σ hp hg
  simpa [MD.inn, ssMarked, ssFields, asFields, asSel, Fact.subst, kFact] using hp

theorem ssMarked_md_pub : ∀ m k σ, σ.valuation thy.sig → ssLocal m k MD.pub σ := by
  intro m k σ hv hp hg
  simp [MD.pub, MD.x, ssMarked, ssFields, asFields, asSel, Fact.subst, kFact]
  exact ssSafe_consts.2.2 hv (x := "x.0")

theorem ssMarked_admissible_trace_conditional : ∀ {S tr ns m k}, ASRun S tr ns → (∀ S₀ tr₀ ns₀, ASRun S₀ tr₀ ns₀ → (∀ j f, asAt tr₀ j f → asAt tr j f) → ∃ log, AJRun S₀ tr₀ ns₀ log ∧ ∀ r σ, ajHas log r σ → ssLocal m k r σ ∧ ssGuard m k r σ) → ¬ asExists tr (kFact (wN m)) := by
  intro S tr ns m k h hguard
  apply ssMarked_prefix_blocks_K (k := k) h
  intro s tl nl hr he
  obtain ⟨log,hl,hg⟩ := hguard s tl nl hr he
  exact ssMarked_run_of_local hl hg

theorem ssMarked_md_fresh : ∀ m k σ, σ.valuation thy.sig → ssLocal m k MD.fresh σ := by
  intro m k σ hv hp hg
  obtain ⟨n, hn⟩ := (msrVal_const hv (v := ⟨"x.0",.fresh⟩)).1 rfl
  change asFr σ "x.0" = wN n at hn
  have hm : ajFr n MD.fresh σ := by
    change frFact (wN n) ∈ ({frFact (asFr σ "x.0")} : Multiset Fact)
    rw [hn]; simp
  have hs : ssSafe m k (wN n) := by
    rcases hg.1 n hm with hh | ⟨hh,_,_⟩ | ⟨hh,_⟩
    · exact hh
    · have hne : MD.fresh.name ≠ rule_Source_Send.name := by decide
      exact (hne (congrArg Rule.name hh)).elim
    · have hne : MD.fresh.name ≠ ssEReg.name := by decide
      exact (hne (congrArg Rule.name hh)).elim
  simp [MD.fresh,MD.x,ssMarked,ssFields,asFields,asSel,Fact.subst,kFact]
  change ssSafe m k (asFr σ "x.0")
  exact hn.symm ▸ hs

theorem ssMarked_md_basic : ∀ m k r σ, σ.valuation thy.sig → r ∈ [MD.out, MD.inn, MD.fresh, MD.pub] → ssLocal m k r σ := by
  intro m k r σ hv hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · exact ssMarked_md_out _ _ _
  · exact ssMarked_md_in _ _ _
  · exact ssMarked_md_fresh _ _ _ hv
  · exact ssMarked_md_pub _ _ _ hv

theorem ssMarked_public_and_private : ∀ {m k : String} {n : String} {t : Term}, t = wN n → ssSafe m k t → n ≠ m ∧ n ≠ k := by
  intro m k n t h ht
  subst t
  exact ssSafe_fresh.1 ht

theorem ssMarked_empty : ∀ {m k : String}, ∀ f ∈ ([] : List Fact), ssMarked m k f := by
  simp

theorem ssSafe_decryption : ∀ {m k c p}, ssSafe m k c → ssSafe m k p → ssSafe m k (wAD c p) := by
  intro m k c p hc hp
  have aux (a b : SSVal) (ha : ∀ i, a true i = false) (hb : ∀ i, b true i = false) (i : Nat) : (if b true 0 then ssUnmask (ssLeft a) else ssLeft a) true i = false := by
    rw [if_neg (by simp [hb])]
    exact ha (2*i)
  intro i
  exact aux (ssEval m k c) (ssEval m k p) hc hp i

theorem ssSafe_projection : ∀ {m k x}, ssSafe m k x → ssSafe m k (.app ⟨"fst",1⟩ [x]) ∧ ssSafe m k (.app ⟨"snd",1⟩ [x]) ∧ ssSafe m k (.app ⟨"APKE_AD",1⟩ [x]) := by
  intro m k x hx
  exact ⟨fun i => hx (2*i),fun i => hx (2*i+1),fun i => hx (2*i+1)⟩

theorem ssMarked_md_fn : ∀ m k f σ, f ∈ thy.sig.symbols → ssLocal m k (MD.fn f) σ := by
  intro m k f σ hr hp hg
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [MD.fn,MD.args,List.range_succ,MD.x,ssMarked,ssFields,asFields,asSel,Fact.subst,kFact] at hp ⊢
  all_goals first | exact hp | exact hp.1 | exact hp.2 | exact ssPair_safe.2 hp | exact (ssSafe_projection hp).1 | exact (ssSafe_projection hp).2.1 | exact (ssSafe_projection hp).2.2 | exact ssSafe_decryption hp.1 hp.2 | exact ssAPKE_shape hp.2.2.2.1 (.inl hp.2.2.1) | (intro i; rfl) | skip
  intro i
  exact congrArg₂ Bool.xor (hp.1 i) (hp.2 i)

theorem ssMarked_md : ∀ m k r σ, σ.valuation thy.sig → r ∈ MD.MDRules thy.sig → ssLocal m k r σ := by
  intro m k r σ hv hh
  rcases hh with hh | ⟨f,hf,rfl⟩
  · apply ssMarked_md_basic _ _ _ _ hv
    simpa using hh
  · exact ssMarked_md_fn _ _ _ _ hf

theorem ssMarked_transport_primitive : ∀ m k r σ, r ∈ [rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_SubmissionAccess,rule_AdversarySubmit,rule_PKE_MessageSpaceAdversary,rule_Reveal_Journalist_EAPKE] → ssLocal m k r σ := by
  intro m k r σ hr hp hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_SubmissionAccess,rule_AdversarySubmit,rule_PKE_MessageSpaceAdversary,rule_Reveal_Journalist_EAPKE,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  all_goals first | exact hp | exact hp.1 | exact hp.2 | exact hg.2.1 rfl

theorem ssMarked_metadata_adversary : ∀ m k σ, ssLocal m k rule_APKE_MessageSpaceAdversary σ := by
  intro m k σ hp hg
  simp [rule_APKE_MessageSpaceAdversary,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  exact ssPlain_meta hp

theorem ssMarked_challenge_reply : ∀ m k σ, ssLocal m k rule_Source_ChallengeResponse σ ∧ ssLocal m k rule_Journalist_ChallengeResponse σ := by
  intro m k σ
  constructor <;> intro hp hg
  · simp [rule_Source_ChallengeResponse,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
    exact (ssPair_safe.1 hp).2
  · simp [rule_Journalist_ChallengeResponse,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
    exact (ssPair_safe.1 hp.2).2

theorem ssMarked_key_reveals : ∀ m k r σ, r ∈ [rule_Reveal_Newsroom_Key,rule_Reveal_Source_Passphrase,rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE,rule_Reveal_Journalist_EPKE] → ssLocal m k r σ := by
  intro m k r σ h hp hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [rule_Reveal_Newsroom_Key,rule_Reveal_Source_Passphrase,rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE,rule_Reveal_Journalist_EPKE,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  all_goals first | exact hp | exact hp.1 | exact hp.2.1 | exact hp.2.2

theorem ssMeta_plain_safe : ∀ {m k : String} {a p v : Term}, ssSafe m k a → ssMeta m k (asPt a p v) := by
  intro m k a p v ha b q x hb hq hx he
  have he' : ssEval m k (asPt a p v) = ssEval m k (asPt b q x) := Model.eval_sound (ssSat m k) (fun _ => ssZero) he
  have cancel (c d a p v b q x : SSVal) (h : ssJoin c (ssJoin a (ssJoin p v)) = ssJoin d (ssJoin b (ssJoin q x))) : a = b := by
    have e := congrArg (fun y => ssLeft (ssRight y)) h
    simpa only [ssLeft_join,ssRight_join] using e
  have hab := cancel (ssEval m k (wP "submission")) (ssEval m k (wP "submission")) (ssEval m k a) (ssEval m k p) (ssEval m k v) (ssEval m k b) (ssEval m k q) (ssEval m k x) he'
  intro i
  exact (congrFun (congrFun hab true) i).symm.trans (ha i)

theorem ssGuard_fresh : ∀ {m k r σ}, σ.valuation thy.sig → ssGuard m k r σ → r.name ≠ rule_Source_Send.name → r.name ≠ ssEReg.name → ∀ x, frFact (asFr σ x) ∈ (r.subst σ).prems → ssSafe m k (asFr σ x) := by
  intro m k r σ hv hg hs he x hx
  obtain ⟨n,hn⟩ := (msrVal_const hv (v := ⟨x,.fresh⟩)).1 rfl
  change asFr σ x = wN n at hn
  rw [hn] at hx ⊢
  rcases hg.1 n hx with h | ⟨h,-,-⟩ | ⟨h,-⟩
  · exact h
  · exact (hs (congrArg Rule.name h)).elim
  · exact (he (congrArg Rule.name h)).elim

theorem ssMarked_jrecv : ∀ m k σ, ssLocal m k rule_Journalist_Recv σ := by
  intro m k σ hp hg
  simp [rule_Journalist_Recv,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  exact (ssSafe_ops m k).2.2.1 _ _ |>.2 (ssSafe_consts.1 m k "g")

theorem ssMarked_source_send : ∀ m k σ, σ.valuation thy.sig → ssLocal m k rule_Source_Send σ := by
  intro m k σ hv hp hg
  have hpub : ssSafe m k (asPub σ "NR") := ssSafe_consts.2.2 hv
  have hG (a : Term) : ssSafe m k (wG a) := (ssSafe_ops m k).2.2.1 _ _ |>.2 (ssSafe_consts.1 m k "g")
  have hsa : ssSafe m k (wPk (asV σ "s_apke_sk")) := (ssSafe_ops m k).1 _
  have hsp : ssSafe m k (wPk (asV σ "s_pke_sk")) := (ssSafe_ops m k).1 _
  have hm : ssSafe m k (asFr σ "msg") ∨ ssFlag m k (asV σ "j_eapke_pk") = true := by
    obtain ⟨n,hn⟩ := (msrVal_const hv (v := ⟨"msg",.fresh⟩)).1 rfl
    have he : asFr σ "msg" = wN n := hn
    have hm' : ajFr n rule_Source_Send σ := by
      change frFact (wN n) ∈ (rule_Source_Send.subst σ).prems
      rw [← he]; simp [rule_Source_Send,Fact.subst,frFact]
    rcases hg.1 n hm' with h | ⟨-, -, h⟩ | ⟨h,-⟩
    · exact .inl (he.symm ▸ h)
    · exact .inr h
    · have hne : rule_Source_Send.name ≠ ssEReg.name := by decide
      exact (hne (congrArg Rule.name h)).elim
  simp [rule_Source_Send,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  repeat' apply And.intro
  all_goals first | exact ssMeta_plain_safe (hG _) | exact hg.2.2.1 rfl | exact ssPair_safe.2 ⟨ssSafe_consts.1 _ _ _,hsa⟩ | skip
  apply ssPair_safe.2
  constructor
  · apply ssAPKE_shape hpub
    rcases hm with h | h
    · exact .inl (ssPair_safe.2 ⟨ssSafe_consts.1 m k "submission",ssPair_safe.2 ⟨hG _,ssPair_safe.2 ⟨hsp,h⟩⟩⟩)
    · exact .inr h
  · apply ssPair_safe.2
    exact ⟨(ssSafe_ops m k).2.2.2.2.1 _ _ |>.2 (ssPair_safe.2 ⟨ssSafe_consts.1 m k "pk",hsa⟩),ssPair_safe.2 ⟨(ssSafe_ops m k).2.2.1 _ _ |>.2 (hG _),hG _⟩⟩

theorem ssMarked_simple_proto : ∀ m k r σ, r ∈ [rule_Source_Query,rule_Journalist_Query,rule_Source_Recv,rule_ServerChallengeSuccess] → ssLocal m k r σ := by
  intro m k r σ hr hp hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> simp [rule_Source_Query,rule_Journalist_Query,rule_Source_Recv,rule_ServerChallengeSuccess,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  all_goals first | exact ssSafe_consts.1 _ _ _ | exact ssPair_safe.2 hp.1

theorem ssMarked_outsider : ∀ m k σ, ssLocal m k rule_APKE_OutsiderAuth1 σ := by
  intro m k σ hp hg
  simp [rule_APKE_OutsiderAuth1,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  have hpt := (ssPair_safe.1 ((ssPair_safe.1 ((ssPair_safe.1 hp).2)).2)).1
  have had := (ssPair_safe.1 (ssPair_safe.1 ((ssPair_safe.1 ((ssPair_safe.1 hp).2)).2)).2).1
  exact ⟨ssAPKE_shape had (.inl hpt),ssPlain_meta hpt⟩

theorem ssMarked_reg_source : ∀ m k σ, σ.valuation thy.sig → ssLocal m k rule_Register_Source_Passphrase σ := by
  intro m k σ hv hp hg
  have hm := ssGuard_fresh hv hg (by decide) (by decide) "passphrase" (by simp [rule_Register_Source_Passphrase,Fact.subst,frFact])
  have hk := (ssSafe_ops m k).2.1
  have hpk := (ssSafe_ops m k).1
  have hG (a : Term) : ssSafe m k (wG a) := (ssSafe_ops m k).2.2.1 _ _ |>.2 (ssSafe_consts.1 m k "g")
  simp [rule_Register_Source_Passphrase,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  exact ⟨⟨hk _,hk _,hk _⟩,hm,hk _,hk _,ssPair_safe.2 ⟨hG _,ssPair_safe.2 ⟨hpk _,hpk _⟩⟩⟩

theorem ssMarked_journalist_send : ∀ m k σ, σ.valuation thy.sig → ssLocal m k rule_Journalist_Send σ := by
  intro m k σ hv hp hg
  have hm := ssGuard_fresh hv hg (by decide) (by decide) "msg" (by simp [rule_Journalist_Send,Fact.subst,frFact])
  have hx := ssGuard_fresh hv hg (by decide) (by decide) "x" (by simp [rule_Journalist_Send,Fact.subst,frFact])
  have hpub : ssSafe m k (asPub σ "NR") := ssSafe_consts.2.2 hv
  have hG (a : Term) : ssSafe m k (wG a) := (ssSafe_ops m k).2.2.1 _ _ |>.2 (ssSafe_consts.1 m k "g")
  have ht := ssPair_safe.2 ⟨ssSafe_consts.1 m k "submission",hm⟩
  have hk := ssPair_safe.2 ⟨ssSafe_consts.1 m k "pk",(ssSafe_ops m k).1 (asFr σ "j_apke_sk")⟩
  simp [rule_Journalist_Send,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  refine ⟨?_,ssPlain_meta ht,hk,hx⟩
  apply ssPair_safe.2
  refine ⟨ssAPKE_shape hpub (.inl ht),ssPair_safe.2 ⟨?_,ssPair_safe.2 ⟨?_,hG _⟩⟩⟩
  · exact hk
  · exact hp.1

theorem ssMarked_server_challenge : ∀ m k σ, σ.valuation thy.sig → ssLocal m k rule_ServerChallenge σ := by
  intro m k σ hv hp hg
  have hc := ssGuard_fresh hv hg (by decide) (by decide) "chall" (by simp [rule_ServerChallenge,Fact.subst,frFact])
  have hG (a : Term) : ssSafe m k (wG a) := (ssSafe_ops m k).2.2.1 _ _ |>.2 (ssSafe_consts.1 m k "g")
  simp [rule_ServerChallenge,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  exact ⟨ssPair_safe.2 ⟨(ssSafe_ops m k).2.2.1 _ _ |>.2 (hG _),hc⟩,(ssPair_safe.1 hp.2).1,(ssPair_safe.1 (ssPair_safe.1 hp.2).2).1⟩

theorem ssMarked_reg_news : ∀ m k σ, σ.valuation thy.sig → ssLocal m k rule_Register_Newsroom_Key σ := by
  intro m k σ hv hp hg
  have h := ssGuard_fresh hv hg (by decide) (by decide) "ltk" (by simp [rule_Register_Newsroom_Key,Fact.subst,frFact])
  simp [rule_Register_Newsroom_Key,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  exact ⟨h,(ssSafe_ops m k).1 _,h⟩

theorem ssMarked_enroll : ∀ m k σ, σ.valuation thy.sig → ssLocal m k rule_Journalist_Enrollment σ := by
  intro m k σ hv hp hg
  have h (x : String) (hx : frFact (asFr σ x) ∈ (rule_Journalist_Enrollment.subst σ).prems) := ssGuard_fresh hv hg (by decide) (by decide) x hx
  have hj := h "j_sig_sk" (by simp [rule_Journalist_Enrollment,Fact.subst,frFact])
  have hf := h "j_fetching_sk" (by simp [rule_Journalist_Enrollment,Fact.subst,frFact])
  have ha := h "j_apke_sk" (by simp [rule_Journalist_Enrollment,Fact.subst,frFact])
  have hpk := (ssSafe_ops m k).1
  have hsg := (ssSafe_ops m k).2.2.2.2.2
  have hG (a : Term) : ssSafe m k (wG a) := (ssSafe_ops m k).2.2.1 _ _ |>.2 (ssSafe_consts.1 m k "g")
  simp [rule_Journalist_Enrollment,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  refine ⟨?_,hj,hf,ha,hj,hf⟩
  exact ssPair_safe.2 ⟨hpk _,ssPair_safe.2 ⟨hG _,ssPair_safe.2 ⟨hpk _,ssPair_safe.2 ⟨hsg _ _,hsg _ _⟩⟩⟩⟩

theorem ssMarked_reg_eph : ∀ m k σ, ssLocal m k ssEReg σ := by
  intro m k σ hp hg
  have hn := hg.2.2.2 rfl
  have hpk := (ssSafe_ops m k).1
  have hsg := (ssSafe_ops m k).2.2.2.2.2
  simp [rule_Journalist_Register_Ephemeral_Key,ssMarked,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  exact ⟨ssPair_safe.2 ⟨hpk _,ssPair_safe.2 ⟨hpk _,hsg _ _⟩⟩,hn⟩

theorem ssMarked_local : ∀ m k r σ, r ∈ thy.protocol → σ.valuation thy.sig → ssLocal m k r σ := by
  intro m k r σ hr hv
  rcases Theory.mem_allRules.1 hr with hp | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ssMarked_metadata_adversary _ _ _ | exact ssMarked_outsider _ _ _ | exact ssMarked_reg_news _ _ _ hv | exact ssMarked_reg_source _ _ _ hv | exact ssMarked_enroll _ _ _ hv | exact ssMarked_reg_eph _ _ _ | exact ssMarked_source_send _ _ _ hv | exact ssMarked_journalist_send _ _ _ hv | exact ssMarked_server_challenge _ _ _ hv | exact ssMarked_jrecv _ _ _ | exact (ssMarked_challenge_reply _ _ _).1 | exact (ssMarked_challenge_reply _ _ _).2 | (apply ssMarked_transport_primitive; simp; done) | (apply ssMarked_simple_proto; simp; done) | (apply ssMarked_key_reveals; simp; done)
  · exact ssMarked_md_out _ _ _
  · exact ssMarked_md_in _ _ _
  · exact ssMarked_md_fresh _ _ _ hv
  · exact ssMarked_md_pub _ _ _ hv
  · exact ssMarked_md_fn _ _ _ _ ha

theorem ssNoK_log : ∀ {S tr ns log m k}, AJRun S tr ns log → (∀ r σ, ajHas log r σ → ssGuard m k r σ) → ¬ asExists tr (kFact (wN m)) := by
  intro S tr ns log m k h
  induction h with
  | nil => intro _; rintro ⟨i,hi⟩; exact (asAt_lt hi).not_ge (by simp)
  | @new S S' tr ns log n h hns hs ih =>
    intro hg; rintro ⟨i,hi⟩
    rcases asAt_append.1 hi with h' | ⟨-,f,hf,-⟩
    · exact ih (fun r σ hr => hg r σ (List.mem_append_left _ hr)) ⟨i,h'⟩
    · simp at hf
  | @step S S' tr ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro hg; rintro ⟨i,hi⟩
    have hprev (u τ) (hu : ajHas log u τ) := hg u τ (List.mem_append_left _ hu)
    rcases asAt_append.1 hi with h' | ⟨-,f,hf,hq⟩
    · exact ih hprev ⟨i,h'⟩
    · have hf' : f ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hf
      obtain ⟨g,hg',hfe⟩ := he.2.2.1.mem hf'
      have hk := hq.trans hfe
      have hr' := ssOrigin_K hr hg' (congrArg FactSymbol.name hk.1.symm)
      subst r
      exact ssMarked_state_blocks_action (k := k) hs he (ssMarked_run_of_local h (fun u τ hu => ⟨ssMarked_local _ _ _ _ (ajLog_rule h hu) (ajLog_fact h _ _ hu).1,hprev _ _ hu⟩)) hg' hk

theorem ssEphReveal_origin : ∀ {r : Rule} {σ : Subst} {f : Fact}, r ∈ thy.protocol → f ∈ (r.subst σ).concs → f.symbol.name = "Journalist_Ephemeral_Key_Reveal" → r = ssEReg ∧ f = wF "Journalist_Ephemeral_Key_Reveal" [asPub σ "J",asFr σ "j_epke_sk",asFr σ "j_eapke_sk"] true := by
  intro r σ f hr hf hn
  rw [Rule.subst_concs] at hf
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
  change g.symbol.name = "Journalist_Ephemeral_Key_Reveal" at hn
  have he : r = ssEReg := by
    by_contra hne
    have hh : ∀ a ∈ r.concs, a.symbol.name ≠ "Journalist_Ephemeral_Key_Reveal" := by
      rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
      · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact (hne rfl).elim | decide
      · decide
      · decide
      · decide
      · decide
      · simp [MD.fn,kFact]
    exact hh _ hg hn
  subst r
  refine ⟨rfl,?_⟩
  simp [rule_Journalist_Register_Ephemeral_Key] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> first | rfl | contradiction

theorem ssOwner_eph : ∀ {S tr ns log η k}, AJRun S tr ns log → ajHas log ssEReg η → asFr η "j_eapke_sk" = wN k → ∀ {r τ}, ajHas log r τ → ajFr k r τ → r = ssEReg ∧ τ = η := by
  intro S tr ns log η k h hs hm r τ hr hf
  have hm' : ajFr k ssEReg η := by
    change frFact (wN k) ∈ (ssEReg.subst η).prems
    rw [← hm]; simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]
  exact ajLog_unique h k r τ ssEReg η hr hf hs hm'

theorem ssOwner_msg : ∀ {S tr ns log σ m}, AJRun S tr ns log → ajHas log rule_Source_Send σ → asFr σ "msg" = wN m → ∀ {r τ}, ajHas log r τ → ajFr m r τ → r = rule_Source_Send ∧ τ = σ := by
  intro S tr ns log σ m h hs hm r τ hr hf
  have hm' : ajFr m rule_Source_Send σ := by
    change frFact (wN m) ∈ (rule_Source_Send.subst σ).prems
    rw [← hm]; simp [rule_Source_Send,Fact.subst,frFact]
  exact ajLog_unique h m r τ rule_Source_Send σ hr hf hs hm'

theorem ssOwner_distinct : ∀ {S tr ns log σ η m k}, AJRun S tr ns log → ajHas log rule_Source_Send σ → ajHas log ssEReg η → asFr σ "msg" = wN m → asFr η "j_eapke_sk" = wN k → asFr σ "x" ≠ wN m ∧ asFr η "j_epke_sk" ≠ wN k := by
  intro S tr ns log σ η m k h hs he hm hk
  have hcount1 := ajLog_premcount h _ _ hs m
  have hcount2 := ajLog_premcount h _ _ he k
  constructor
  · intro hbad
    simp [rule_Source_Send,Fact.subst,frFact,Multiset.count_cons,List.count_cons,hm,hbad,asFr] at hcount1
    omega
  · intro hbad
    simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact,Multiset.count_cons,List.count_cons,hk,hbad,asFr] at hcount2

theorem ssReveal_keys_origin : ∀ {S tr ns log τ}, AJRun S tr ns log → ajHas log rule_Reveal_Journalist_EAPKE τ → ∃ η, ajHas log ssEReg η ∧ η.valuation thy.sig ∧ weq (asFr τ "j_eapke_sk") (asFr η "j_eapke_sk") := by
  intro S tr ns log τ h ht
  let q := wF "Journalist_Ephemeral_Key_Reveal" [asPub τ "J",asFr τ "j_epke_sk",asFr τ "j_eapke_sk"] true
  have hq : q ∈ (rule_Reveal_Journalist_EAPKE.subst τ).prems := by simp [q,rule_Reveal_Journalist_EAPKE,Fact.subst]
  obtain ⟨r,η,hr,hm,hv,f,hf,he⟩ := ajLog_prem_origin h ht q hq (by change "Journalist_Ephemeral_Key_Reveal" ≠ "Fr"; decide)
  obtain ⟨rfl,rfl⟩ := ssEphReveal_origin hm hf (congrArg FactSymbol.name he.1.symm)
  have ha := he.2
  change asRC [asPub τ "J",asFr τ "j_epke_sk",asFr τ "j_eapke_sk"] [asPub η "J",asFr η "j_epke_sk",asFr η "j_eapke_sk"] at ha
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at ha
  exact ⟨η,hr,hv,ha.2.2⟩

theorem ssDecrypt_guard : ∀ {S tr ns log σ η m k}, AJRun S tr ns log → ajHas log rule_Source_Send σ → ajHas log ssEReg η → asFr σ "msg" = wN m → asFr η "j_eapke_sk" = wN k → weq (asV σ "j_eapke_pk") (wPk (wN k)) → ssNoE k tr → ∀ r τ, ajHas log r τ → ssGuard m k r τ := by
  intro S tr ns log σ η m k h hs he hm hk hpk hn r τ ht
  have hv := (ajLog_fact h r τ ht).1
  have ownM {u ρ} (hu : ajHas log u ρ) (hf : ajFr m u ρ) := ssOwner_msg h hs hm hu hf
  have ownK {u ρ} (hu : ajHas log u ρ) (hf : ajFr k u ρ) := ssOwner_eph h he hk hu hf
  have hd := ssOwner_distinct h hs he hm hk
  have hflag : ssFlag m k (asV σ "j_eapke_pk") = true := by
    have e : ssEval m k (asV σ "j_eapke_pk") = ssEval m k (wPk (wN k)) := Model.eval_sound (ssSat m k) (fun _ => ssZero) hpk
    have e' : ssFlag m k (asV σ "j_eapke_pk") = ssFlag m k (wPk (wN k)) := congrFun (congrFun (α := Bool) e false) 0
    apply e'.trans
    change (!false && (true && ((Const.fresh k == Const.fresh m) || (Const.fresh k == Const.fresh k)))) = true
    simp
  refine ⟨?_,?_,?_,?_⟩
  · intro n hf
    by_cases hnm : n = m
    · subst n; obtain ⟨rfl,rfl⟩ := ownM ht hf
      exact .inr (.inl ⟨rfl,hm,hflag⟩)
    by_cases hnk : n = k
    · subst n; obtain ⟨rfl,rfl⟩ := ownK ht hf
      exact .inr (.inr ⟨rfl,hk⟩)
    exact .inl (ssSafe_fresh.2 ⟨hnm,hnk⟩)
  · intro hr; subst r
    apply ssSafe_consts.2.1 hv
    · intro hb
      obtain ⟨δ,hδ,hvδ,heq⟩ := ssReveal_keys_origin h ht
      have hd' : asFr δ "j_eapke_sk" = wN m := ajFresh_val_eq hvδ (heq.symm.trans (EqE.of_eq hb))
      have hf : ajFr m ssEReg δ := by
        change frFact (wN m) ∈ (ssEReg.subst δ).prems
        rw [← hd']; simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]
      have hne : ssEReg.name ≠ rule_Source_Send.name := by decide
      exact hne (congrArg Rule.name (ownM hδ hf).1)
    · intro hb
      apply hn
      have hf : wF "Reveal_Journalist_EAPKE" [wPk (asFr τ "j_eapke_sk")] ∈ (rule_Reveal_Journalist_EAPKE.subst τ).acts := by simp [rule_Reveal_Journalist_EAPKE,Fact.subst]
      rw [hb] at hf
      exact (ajLog_fact h _ _ ht).2 _ hf
  · intro hr; subst r
    apply ssSafe_consts.2.1 hv
    · intro hb
      have hf : ajFr m rule_Source_Send τ := by
        change frFact (wN m) ∈ (rule_Source_Send.subst τ).prems
        rw [← hb]; simp [rule_Source_Send,Fact.subst,frFact]
      have e := (ownM ht hf).2
      subst τ; exact hd.1 hb
    · intro hb
      have hf : ajFr k rule_Source_Send τ := by
        change frFact (wN k) ∈ (rule_Source_Send.subst τ).prems
        rw [← hb]; simp [rule_Source_Send,Fact.subst,frFact]
      have hne : rule_Source_Send.name ≠ ssEReg.name := by decide
      exact hne (congrArg Rule.name (ownK ht hf).1)
  · intro hr; subst r
    apply ssSafe_consts.2.1 hv
    · intro hb
      have hf : ajFr m ssEReg τ := by
        change frFact (wN m) ∈ (ssEReg.subst τ).prems
        rw [← hb]; simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]
      have hne : ssEReg.name ≠ rule_Source_Send.name := by decide
      exact hne (congrArg Rule.name (ownM ht hf).1)
    · intro hb
      have hf : ajFr k ssEReg τ := by
        change frFact (wN k) ∈ (ssEReg.subst τ).prems
        rw [← hb]; simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]
      have e := (ownK ht hf).2
      subst τ; exact hd.2 hb

theorem ssLogSend_certified : ∀ {S tl ns log tr j id a b c d e m}, AJRun S tl ns log → thy.Admissible (Trace.ofLists tr) → (∀ i f, asAt tl i f → asAt tr i f) → asAt tl j (asSub id a b c d e m) → ¬ asBefore tr j (ajRevN e) → (∀ p : Dom thy.sig .msg, ¬ asBefore tr j (ajRevJ e p.1)) → ∃ σ η : Subst, ajHas log rule_Source_Send σ ∧ ajHas log ssEReg η ∧ weq m (asFr σ "msg") ∧ weq c (asV σ "j_eapke_pk") ∧ weq (asV σ "j_eapke_pk") (wPk (asFr η "j_eapke_sk")) := by
  intro S tl ns log tr j id a b c d e m h had
  induction h with
  | nil => intro hx ha; exact (Nat.not_lt_zero _ (asAt_lt ha)).elim
  | @new S S' tl ns log n h hn he ih =>
    intro hx ha hh1 hh2
    rcases asAt_append.1 ha with ha | ⟨_,f,hf,_⟩
    · obtain ⟨σ,η,hσ,hη,hh⟩ := ih (fun i f hf => hx i f (asAt_append.2 (.inl hf))) ha hh1 hh2
      exact ⟨σ,η,List.mem_append_left _ hσ,List.mem_append_left _ hη,hh⟩
    · simp at hf
  | @step S S' tl ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro hx hat hh1 hh2
    rcases asAt_append.1 hat with hat | ⟨hj,f,hf,hfe⟩
    · obtain ⟨σ',η,hσ,hη,hh⟩ := ih (fun i f hf => hx i f (asAt_append.2 (.inl hf))) hat hh1 hh2
      exact ⟨σ',η,List.mem_append_left _ hσ,List.mem_append_left _ hη,hh⟩
    subst j
    have hf' : f ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hf
    obtain ⟨g,hg,hfg⟩ := he.2.2.1.mem hf'
    have hh := hfe.trans hfg
    obtain ⟨rfl,rfl⟩ := ssOrigin_send hr hg (congrArg FactSymbol.name hh.1.symm)
    have hargs := hh.2
    change asRC [id,a,b,c,d,e,m] [asFr σ "id",wG (asV σ "s_fetching_sk"),wPk (asV σ "s_apke_sk"),asV σ "j_eapke_pk",wG (asV σ "k"),asPub σ "NR",asFr σ "msg"] at hargs
    simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
    have heq := hargs.2.2.2.2.2.1
    have lift {f g : Fact} (hf : asExists tl f) (he : asFE g f) : asBefore tr tl.length g := by
      obtain ⟨i,hi,hi'⟩ := ajBefore_ext hx hf
      exact ⟨i,hi,asAt_eq hi' he⟩
    have hf1 : ¬ asExists tl (ajRevN (asPub σ "NR")) := fun h => hh1 (lift h ⟨rfl,.cons heq .nil⟩)
    have hf2 (p : Dom thy.sig .msg) : ¬ asExists tl (ajRevJ (asPub σ "NR") p.1) := fun h => hh2 p (lift h ⟨rfl,.cons heq (.cons (.refl _) .nil)⟩)
    obtain ⟨δ,η,hδ,hη,hvδ,hvη,hG,hPk⟩ := ssCertified h hs hv had he ha hx hf1 hf2
    exact ⟨σ,η,by simp,List.mem_append_left _ hη,hargs.2.2.2.2.2.2,hargs.2.2.2.1,hPk⟩

theorem ssSecrecy_no_decrypt_reveal : ∀ {S tr ns j id a b c d e m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr j (asSub id a b c d e m) → ¬ asBefore tr j (ajRevN e) → (∀ p : Dom thy.sig .msg, ¬ asBefore tr j (ajRevJ e p.1)) → ¬ asExists tr (wF "Reveal_Journalist_EAPKE" [c]) → ¬ asExists tr (kFact m) := by
  intro S tr ns j id a b c d e m hr had hat hN hJ hE
  obtain ⟨log,hl⟩ := ajRun_log hr
  obtain ⟨σ,η,hs,he,hm,hc,hpk⟩ := ssLogSend_certified hl had (fun _ _ h => h) hat hN hJ
  obtain ⟨s,hσ⟩ := (msrVal_const (ajLog_fact hl _ _ hs).1 (v := ⟨"msg",.fresh⟩)).1 rfl
  obtain ⟨k,hη⟩ := (msrVal_const (ajLog_fact hl _ _ he).1 (v := ⟨"j_eapke_sk",.fresh⟩)).1 rfl
  change asFr σ "msg" = wN s at hσ
  change asFr η "j_eapke_sk" = wN k at hη
  rw [hη] at hpk
  have hno : ssNoE k tr := by
    rintro ⟨i,hi⟩
    exact hE ⟨i,asAt_eq hi ⟨rfl,.cons (hc.trans hpk) .nil⟩⟩
  have hnoK := ssNoK_log hl (ssDecrypt_guard hl hs he hσ hη hpk hno)
  rintro ⟨i,hi⟩
  exact hnoK ⟨i,asAt_eq hi ⟨rfl,.cons ((hm.trans (EqE.of_eq hσ)).symm) .nil⟩⟩

theorem ssLeak_requires_reveal : ∀ {S tr ns j id a b c d e m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr j (asSub id a b c d e m) → asExists tr (kFact m) → ((asBefore tr j (ajRevN e) ∨ (∃ p : Dom thy.sig .msg, asBefore tr j (ajRevJ e p.1))) ∨ asExists tr (wF "Reveal_Journalist_EAPKE" [c])) := by
  classical
  intro S tr ns j id a b c d e m hr had hs hk
  by_cases hn : asBefore tr j (ajRevN e)
  · exact .inl (.inl hn)
  by_cases hj : ∃ p : Dom thy.sig .msg, asBefore tr j (ajRevJ e p.1)
  · exact .inl (.inr hj)
  right
  by_contra he
  exact ssSecrecy_no_decrypt_reveal hr had hs hn (fun p hp => hj ⟨p,hp⟩) he hk

theorem ssLeak_remaining_access : ∀ {S tr ns j id a b c d e m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr j (asSub id a b c d e m) → asExists tr (kFact m) → ¬ asBefore tr j (ajRevN e) → (∀ p : Dom thy.sig .msg, ¬ asBefore tr j (ajRevJ e p.1)) → asExists tr (wF "Reveal_Journalist_EAPKE" [c]) := by
  intro S tr ns j id a b c d e m h had hs hk hn hj
  rcases ssLeak_requires_reveal h had hs hk with (hn' | ⟨p,hp⟩) | he
  · exact (hn hn').elim
  · exact (hj p hp).elim
  · exact he

theorem ssAccess_suffices : ∀ {S tr ns j id a b c d e m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr j (asSub id a b c d e m) → (asExists tr (kFact m) → ¬ asBefore tr j (ajRevN e) → (∀ p : Dom thy.sig .msg, ¬ asBefore tr j (ajRevJ e p.1)) → ((∃ i l, asAt tr i (wF "Fetched" [id]) ∧ asAt tr l (wF "Reveal_Journalist_Fetching" [d]) ∧ l < i) ∨ asExists tr (wF "SecureDropInstanceReadAccess" [e]) ∨ asExists tr (wF "SecureDropInstanceCompromise" [e]))) → (((¬ asExists tr (kFact m)) ∨ asBefore tr j (ajRevN e)) ∨ (∃ p : Dom thy.sig .msg, asBefore tr j (ajRevJ e p.1))) ∨ (((∃ i l, asAt tr i (wF "Fetched" [id]) ∧ asAt tr l (wF "Reveal_Journalist_Fetching" [d]) ∧ l < i) ∨ asExists tr (wF "SecureDropInstanceReadAccess" [e]) ∨ asExists tr (wF "SecureDropInstanceCompromise" [e])) ∧ asExists tr (wF "Reveal_Journalist_EAPKE" [c])) := by
  classical
  intro S tr ns j id a b c d e m h had hs hac
  by_cases hk : asExists tr (kFact m)
  · by_cases hn : asBefore tr j (ajRevN e)
    · exact .inl (.inl (.inr hn))
    · by_cases hj : ∃ p : Dom thy.sig .msg, asBefore tr j (ajRevJ e p.1)
      · exact .inl (.inr hj)
      · have hj' (p : Dom thy.sig .msg) : ¬ asBefore tr j (ajRevJ e p.1) := fun hh => hj ⟨p,hh⟩
        exact .inr ⟨hac hk hn hj',ssLeak_remaining_access h had hs hk hn hj'⟩
  · exact .inl (.inl (.inl hk))

theorem ssAccess_suffices_after_reveal : ∀ {S tr ns j id a b c d e m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr j (asSub id a b c d e m) → (asExists tr (kFact m) → ¬ asBefore tr j (ajRevN e) → (∀ p : Dom thy.sig .msg, ¬ asBefore tr j (ajRevJ e p.1)) → asExists tr (wF "Reveal_Journalist_EAPKE" [c]) → ((∃ i l, asAt tr i (wF "Fetched" [id]) ∧ asAt tr l (wF "Reveal_Journalist_Fetching" [d]) ∧ l < i) ∨ asExists tr (wF "SecureDropInstanceReadAccess" [e]) ∨ asExists tr (wF "SecureDropInstanceCompromise" [e]))) → (((¬ asExists tr (kFact m)) ∨ asBefore tr j (ajRevN e)) ∨ (∃ p : Dom thy.sig .msg, asBefore tr j (ajRevJ e p.1))) ∨ (((∃ i l, asAt tr i (wF "Fetched" [id]) ∧ asAt tr l (wF "Reveal_Journalist_Fetching" [d]) ∧ l < i) ∨ asExists tr (wF "SecureDropInstanceReadAccess" [e]) ∨ asExists tr (wF "SecureDropInstanceCompromise" [e])) ∧ asExists tr (wF "Reveal_Journalist_EAPKE" [c])) := by
  intro S tr ns j id a b c d e m hr had hs h
  apply ssAccess_suffices hr had hs
  intro hk hn hj
  exact h hk hn hj (ssLeak_remaining_access hr had hs hk hn hj)

theorem ssAccess_necessary_of_raw : ∀ {tr j id c d e m}, ((((¬ asExists tr (kFact m)) ∨ asBefore tr j (ajRevN e)) ∨ (∃ p : Dom thy.sig .msg, asBefore tr j (ajRevJ e p.1))) ∨ (((∃ i l, asAt tr i (wF "Fetched" [id]) ∧ asAt tr l (wF "Reveal_Journalist_Fetching" [d]) ∧ l < i) ∨ asExists tr (wF "SecureDropInstanceReadAccess" [e]) ∨ asExists tr (wF "SecureDropInstanceCompromise" [e])) ∧ asExists tr (wF "Reveal_Journalist_EAPKE" [c]))) → asExists tr (kFact m) → ¬ asBefore tr j (ajRevN e) → (∀ p : Dom thy.sig .msg, ¬ asBefore tr j (ajRevJ e p.1)) → ((∃ i l, asAt tr i (wF "Fetched" [id]) ∧ asAt tr l (wF "Reveal_Journalist_Fetching" [d]) ∧ l < i) ∨ asExists tr (wF "SecureDropInstanceReadAccess" [e]) ∨ asExists tr (wF "SecureDropInstanceCompromise" [e])) := by
  intro tr j id c d e m h hk hn hj
  rcases h with ((hk' | hn') | ⟨p,hp⟩) | ⟨ha,_⟩
  · exact (hk' hk).elim
  · exact (hn hn').elim
  · exact (hj p hp).elim
  · exact ha

theorem ssFormula_of_access : (∀ {S tr ns j id a b c d e m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr j (asSub id a b c d e m) → asExists tr (kFact m) → ¬ asBefore tr j (ajRevN e) → (∀ p : Dom thy.sig .msg, ¬ asBefore tr j (ajRevJ e p.1)) → ((∃ i l, asAt tr i (wF "Fetched" [id]) ∧ asAt tr l (wF "Reveal_Journalist_Fetching" [d]) ∧ l < i) ∨ asExists tr (wF "SecureDropInstanceReadAccess" [e]) ∨ asExists tr (wF "SecureDropInstanceCompromise" [e]))) → thy.AllTraces lemma_Secrecy_SourceSubmission := by
  intro hAccess n tr htr had
  obtain ⟨S,tl,ns,hr,hl⟩ := (Theory.traces_iff_run _ _).1 htr
  have hlen := congrArg List.length hl
  simp only [Vector.length_toList,List.length_map] at hlen
  subst n
  have htr' : tr = Trace.ofLists tl := Vector.toList_inj.mp (hl.trans (Trace.ofLists_toList _).symm)
  subst tr
  have htlt {θ : Valuation thy.sig} {x y : String} {i j : Nat} (hij : i < j) (hx : θ.1 ⟨x,.temp⟩ = tp (i+1)) (ht : θ.1 ⟨y,.temp⟩ = tp (j+1)) : θ.time x < θ.time y := by
    rw [Valuation.time_of_eq hx,Valuation.time_of_eq ht]
    exact Rat.add_lt_add_right.2 (Rat.natCast_lt_natCast.2 hij)
  intro θ id a b c e m d t ht
  obtain ⟨j,hj,hs⟩ := (Formula.sat_act thy.equations thy.sig tl _ "t" _).1 ht
  have hj' : t.1 = tp (j+1) := hj
  have hs' : asAt tl j (asSub id.1 a.1 b.1 c.1 d.1 e.1 m.1) := hs
  rcases ssAccess_suffices (asNormal hr) had hs' (fun hm hN hJ => hAccess (asNormal hr) had hs' hm hN hJ) with (((hk | ⟨i,hi,hN⟩) | ⟨p,i,hi,hJ⟩) | ⟨ha,⟨r,hr'⟩⟩)
  · left; left; left
    rintro ⟨u,hu⟩
    obtain ⟨i,_,hh⟩ := (Formula.sat_act thy.equations thy.sig tl _ "x" _).1 hu
    exact hk ⟨i,hh⟩
  · left; left; right
    exact ⟨wTime (i+1),asAtom_ground rfl rfl hN,htlt hi rfl hj'⟩
  · left; right
    exact ⟨p,wTime (i+1),asAtom_ground rfl rfl hJ,htlt hi rfl hj'⟩
  · right
    refine ⟨?_, ⟨wTime (r+1),asAtom_ground rfl rfl hr'⟩⟩
    rcases ha with (⟨i,l,hi,hl,hlt⟩ | (⟨i,hi⟩ | ⟨i,hi⟩))
    · left; left
      exact ⟨wTime (i+1),wTime (l+1),⟨asAtom_ground rfl rfl hi,asAtom_ground rfl rfl hl⟩,htlt hlt rfl rfl⟩
    · left; right
      exact ⟨wTime (i+1),asAtom_ground rfl rfl hi⟩
    · right
      exact ⟨wTime (i+1),asAtom_ground rfl rfl hi⟩

abbrev sdColor := Bool × Bool
abbrev sdData := Nat → Bool
abbrev sdZero : sdData := fun _ => false

def sdIdx (a b : Bool) : Nat := (if a then 2 else 0) + (if b then 1 else 0)
def sdShift (v p : sdData) (i : Nat) : Bool :=
  if i < 4 then v (sdIdx ((decide (2 ≤ i)) ^^ p 4) ((decide (i % 2 = 1)) ^^ p 5)) else v i

def sdStore (v : sdData) (i : Nat) : Bool := if i < 7 then false else v (i-7)
def sdLoad (v : sdData) (i : Nat) : Bool := v (i+7)
def sdTag (v : sdData) (b : Bool) (i : Nat) : Bool := if i = 6 then b else v i

def sdCrypt (v : sdData) (b : Bool) (i : Nat) : Bool :=
  if b then if i < 7 then false else msrPairVal sdZero v (i-7)
  else if i < 7 then false else msrPairVal v sdZero (i-7)
def sdOpen (v : sdData) (b : Bool) (i : Nat) : Bool := v (7 + 2*i + if b then 1 else 0)

def sdModel (f r c : String) : Model where
  V := sdData
  const x := fun i => (i = 0 && x == .pub "g") || (i = 4 && x == .fresh f) || (i = 5 && x == .fresh r) || (i = 6 && x == .fresh c)
  fn h xs := match h.name, xs with
    | "mult", [a,b] => fun i => a i ^^ b i
    | "inv", [a] => a
    | "exp", [a,b] => sdShift a b
    | "pair", [a,b] => sdStore (msrPairVal a b)
    | "fst", [a] => fun i => sdLoad a (2*i)
    | "snd", [a] => fun i => sdLoad a (2*i+1)
    | "kdf", [a] => sdTag sdZero (sdLoad a 7)
    | "senc", [a,b] => sdCrypt a (b 6)
    | "sdec", [a,b] => sdOpen a (b 6)
    | "APKE_Enc", [_,_,a,b,_] => sdStore (msrPairVal a b)
    | "APKE_Dec_Adversary", [a,_] => fun i => sdLoad a (2*i)
    | "APKE_AD", [a] => fun i => sdLoad a (2*i+1)
    | "PKE_Enc", [_,a] => a
    | "PKE_Dec_Adversary", [a,_] => a
    | _, _ => sdZero

def sdGet (v : sdData) (slot : Nat) (i : Nat) : Bool := v (8 + 8*i + slot)
def sdPut (slot : Nat) (v : sdData) (i : Nat) : Bool := if i ≥ 8 && i % 8 = slot then v (i/8-1) else false
def sdPack (s t : Nat) (a b : sdData) (i : Nat) : Bool := sdPut s a i || sdPut t b i

def sdFull (nr f r c : String) : Model where
  V := sdData
  const x := fun i => (i = 0 && x == .pub "g") || (i = 4 && x == .fresh f) || (i = 5 && x == .fresh r) || (i = 6 && x == .fresh c) || (i = 7 && x == .pub nr)
  fn h xs := match h.name, xs with
    | "mult", [a,b] => fun i => a i ^^ b i
    | "inv", [a] => a
    | "exp", [a,b] => sdShift a b
    | "pair", [a,b] => sdPack 0 1 a b
    | "fst", [a] => sdGet a 0
    | "snd", [a] => sdGet a 1
    | "kdf", [a] => sdTag sdZero (sdGet a 0 7 && sdGet a 1 3)
    | "senc", [a,b] => sdPut (if b 6 then 7 else 2) a
    | "sdec", [a,b] => sdGet a (if b 6 then 7 else 2)
    | "APKE_Enc", [_,_,a,b,_] => sdPack 3 4 a b
    | "APKE_Dec_Adversary", [a,_] => sdGet a 3
    | "APKE_AD", [a] => sdGet a 4
    | "PKE_Enc", [_,a] => a
    | "PKE_Dec_Adversary", [a,_] => a
    | _, _ => sdZero

def sdIndex (l : List (Fin 7)) (j : Nat) : Nat := l.foldr (fun s n => 8+8*n+s.val) j
def sdSafe (v : sdData) : Prop := ∀ (l : List (Fin 7)) (j : Fin 4), v (sdIndex l (3+j.val)) = false
abbrev sdEval (nr f r c : String) := (sdFull nr f r c).eval (fun _ => sdZero)
abbrev sdSafeTerm (nr f r c : String) (t : Term) := sdSafe (sdEval nr f r c t)

theorem sdGet_put : ∀ s t (a : sdData), t < 8 → sdGet (sdPut s a) t = if s = t then a else sdZero := by
  intro s t a ht
  funext i
  have h₁ : (8 + 8*i+t) % 8 = t := by omega
  have h₂ : (8 + 8*i+t) / 8 - 1 = i := by omega
  have h₃ : 8 ≤ 8 + 8*i+t := by omega
  by_cases hst : s = t
  · simp [sdGet,sdPut,h₁,h₂,h₃,hst]
  · simp [sdGet,sdPut,h₁,h₂,h₃,hst,Ne.symm hst]

theorem sdShift_zero : ∀ (a b : sdData), b 4 = false → b 5 = false → sdShift a b = a := by
  intro a b h4 h5
  funext i
  by_cases hi : i < 4
  · have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> simp [sdShift,sdIdx,h4,h5]
  · simp [sdShift,hi]

theorem sdShift_mul : ∀ (a b c : sdData), sdShift (sdShift a b) c = sdShift a (fun i => b i ^^ c i) := by
  intro a b c
  funext i
  by_cases hi : i < 4
  · have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> cases hb : b 4 <;> cases hc : c 4 <;> cases hd : b 5 <;> cases he : c 5 <;> simp [sdShift,sdIdx,hb,hc,hd,he]
  · simp [sdShift,hi]

theorem sdSafe_get : ∀ a (s : Fin 7), sdSafe a → sdSafe (sdGet a s.val) := by
  intro a s h l j
  exact h (s :: l) j

theorem sdSafe_put : ∀ s a, (s = 7 ∨ sdSafe a) → sdSafe (sdPut s a) := by
  intro s a ha l j
  cases l with
  | nil => have hj := j.isLt; simp [sdIndex,sdPut,show ¬ 8 ≤ 3+j.val by omega]
  | cons t l =>
    change sdGet (sdPut s a) t.val (sdIndex l (3+j.val)) = false
    rw [sdGet_put _ _ _ (by have := t.isLt; omega)]
    rcases ha with rfl | ha
    · have hn : 7 ≠ t.val := by have := t.isLt; omega
      simp [hn]
    · split <;> first | exact ha l j | rfl

theorem sdGet_pack_right : ∀ s t (a b : sdData), t < 8 → s ≠ t → sdGet (sdPack s t a b) t = b := by
  intro s t a b h hn
  funext i
  change (sdGet (sdPut s a) t i || sdGet (sdPut t b) t i) = b i
  rw [sdGet_put _ _ _ h,sdGet_put _ _ _ h]
  simp [hn]

theorem sdGet_pack_left : ∀ s t (a b : sdData), s < 8 → s ≠ t → sdGet (sdPack s t a b) s = a := by
  intro s t a b h hn
  funext i
  change (sdGet (sdPut s a) s i || sdGet (sdPut t b) s i) = a i
  rw [sdGet_put _ _ _ h,sdGet_put _ _ _ h]
  simp [Ne.symm hn]

theorem sdSafe_pack : ∀ s t a b, sdSafe a → sdSafe b → sdSafe (sdPack s t a b) := by
  intro s t a b ha hb l j
  simp only [sdPack,sdSafe_put s a (.inr ha) l j,sdSafe_put t b (.inr hb) l j,Bool.or_self]

theorem sdSafe_root : ∀ {a}, sdSafe a → a 3 = false ∧ a 4 = false ∧ a 5 = false ∧ a 6 = false := by
  intro a h
  exact ⟨h [] 0,h [] 1,h [] 2,h [] 3⟩

theorem sdSafe_sdec : ∀ a b, sdSafe a → sdSafe b → sdSafe (sdGet a (if b 6 then 7 else 2)) := by
  intro a b ha hb
  rw [(sdSafe_root hb).2.2.2]
  exact sdSafe_get a 2 ha

theorem ssQuery_local_free : ∀ m k r σ, r ∈ [rule_Source_Query,rule_Journalist_Query] → (∀ f ∈ (r.subst σ).concs, ssMarked m k f) := by
  intro m k r σ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> simpa [rule_Source_Query,rule_Journalist_Query,ssMarked,ssFields,asFields,asSel,Fact.subst] using ssSafe_consts.1 m k "request"

theorem ssQuery_fresh : ∀ r σ, r ∈ [rule_Source_Query,rule_Journalist_Query] → frFact (asFr σ "sess") ∈ (r.subst σ).prems := by
  intro r σ hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> simp [rule_Source_Query,rule_Journalist_Query,Fact.subst,frFact]

theorem ssMarked_run_of_concs : ∀ {S tr ns log m k}, AJRun S tr ns log → (∀ r σ, ajHas log r σ → (∀ f ∈ (r.subst σ).prems, ssMarked m k f) → ∀ f ∈ (r.subst σ).concs, ssMarked m k f) → ∀ f ∈ S, ssMarked m k f := by
  intro S tr ns log m k h
  induction h with
  | nil => simp
  | @new S S' tr ns log n h hn he ih =>
    intro hg
    exact ssMarked_new (ih (fun r σ hr => hg r σ (List.mem_append_left _ hr))) he
  | @step S S' tr ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro hg f hf
    have hinv := ih (fun u τ hu => hg u τ (List.mem_append_left _ hu))
    rcases hs.mem_succ hf with hf | hf
    · exact hinv _ hf
    · obtain ⟨g,hg',hfg⟩ := he.2.2.2.mem hf
      apply ssMark_transfer hfg.symm
      apply hg r σ (by simp) _ _ hg'
      intro p hp
      obtain ⟨q,hq,_,heq⟩ := asPremOf hs he hp
      exact ssMark_transfer heq.symm (hinv q hq)

theorem sdFull_sat : ∀ nr f r c, (sdFull nr f r c).Satisfies thy.equations := by
  intro nr f r c e he ρ
  change Var → sdData at ρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply sdGet_pack_left <;> decide
  · apply sdGet_pack_right <;> decide
  · change sdGet (sdPut (if (ρ ⟨"x.2",.msg⟩) 6 then 7 else 2) (ρ ⟨"x.1",.msg⟩)) (if (ρ ⟨"x.2",.msg⟩) 6 then 7 else 2) = ρ ⟨"x.1",.msg⟩
    cases h : (ρ ⟨"x.2",.msg⟩) 6 <;> simp only [h, Bool.false_eq_true, if_false, if_true] <;> rw [sdGet_put _ _ _ (by decide),if_pos rfl]
  · funext i; apply Bool.xor_comm
  · funext i; apply Bool.xor_assoc
  · funext i; apply Bool.xor_false
  · funext i; apply Bool.xor_self
  · apply sdShift_mul
  · apply sdShift_zero <;> rfl
  · change sdShift sdZero (ρ ⟨"x.1",.msg⟩) = sdZero
    funext i; simp [sdShift]
  · rfl
  · apply sdGet_pack_left <;> decide
  · apply sdGet_pack_right <;> decide
  · rfl

theorem ssNoK_log_of_concs : ∀ {S tr ns log m k}, AJRun S tr ns log → (∀ r σ, ajHas log r σ → (∀ f ∈ (r.subst σ).prems, ssMarked m k f) → ∀ f ∈ (r.subst σ).concs, ssMarked m k f) → ¬ asExists tr (kFact (wN m)) := by
  intro S tr ns log m k h
  induction h with
  | nil => intro _; rintro ⟨i,hi⟩; exact (asAt_lt hi).not_ge (by simp)
  | @new S S' tr ns log n h hns hs ih =>
    intro hg; rintro ⟨i,hi⟩
    rcases asAt_append.1 hi with h' | ⟨-,f,hf,-⟩
    · exact ih (fun r σ hr => hg r σ (List.mem_append_left _ hr)) ⟨i,h'⟩
    · simp at hf
  | @step S S' tr ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro hg; rintro ⟨i,hi⟩
    have hprev (u τ) (hu : ajHas log u τ) := hg u τ (List.mem_append_left _ hu)
    rcases asAt_append.1 hi with h' | ⟨-,f,hf,hq⟩
    · exact ih hprev ⟨i,h'⟩
    · have hf' : f ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hf
      obtain ⟨g,hg',hfe⟩ := he.2.2.1.mem hf'
      have hk := hq.trans hfe
      have hr' := ssOrigin_K hr hg' (congrArg FactSymbol.name hk.1.symm)
      subst r
      exact ssMarked_state_blocks_action (k := k) hs he (ssMarked_run_of_concs h hprev) hg' hk

theorem ssQuery_noK : ∀ {S tr ns log u τ n}, AJRun S tr ns log → ajHas log u τ → u ∈ [rule_Source_Query,rule_Journalist_Query] → asFr τ "sess" = wN n → ¬asExists tr (kFact (wN n)) := by
  intro S tr ns log u τ n h hu hq hn
  have hfr : ajFr n u τ := by
    unfold ajFr
    rw [← hn]
    exact ssQuery_fresh u τ hq
  have hsame {r σ} (hl : ajHas log r σ) (hf : ajFr n r σ) : r = u := (ajLog_unique h n r σ u τ hl hf hu hfr).1
  have hnot (r : Rule) (hd : r.name ≠ rule_Source_Query.name ∧ r.name ≠ rule_Journalist_Query.name) : r ≠ u := by
    intro he; subst r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · exact hd.1 rfl
    · exact hd.2 rfl
  apply ssNoK_log_of_concs (k := n) h
  intro r σ hl hp
  by_cases hq' : r ∈ [rule_Source_Query,rule_Journalist_Query]
  · exact ssQuery_local_free n n _ _ hq'
  have hv := (ajLog_fact h _ _ hl).1
  have hsf (x : String) (hf : frFact (asFr σ x) ∈ (r.subst σ).prems) : ssSafe n n (asFr σ x) := by
    have hh : asFr σ x ≠ wN n := by
      intro h'; rw [h'] at hf
      exact hq' ((hsame hl hf).symm ▸ hq)
    exact ssSafe_consts.2.1 hv hh hh
  apply ssMarked_local n n r σ (ajLog_rule h hl) hv hp
  refine ⟨?_,?_,?_,?_⟩
  · intro j hf
    left; apply ssSafe_fresh.2
    have hj : j ≠ n := by intro he; subst j; exact hq' ((hsame hl hf).symm ▸ hq)
    exact ⟨hj,hj⟩
  · intro hr; subst r
    obtain ⟨δ,hδ,hvδ,heq⟩ := ssReveal_keys_origin h hl
    have hh : asFr σ "j_eapke_sk" ≠ wN n := by
      intro hb
      have hδn := ajFresh_val_eq hvδ (heq.symm.trans (EqE.of_eq hb))
      have hf : ajFr n ssEReg δ := by
        unfold ajFr
        rw [← hδn]; simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]
      exact hnot ssEReg (by decide) (hsame hδ hf)
    exact ssSafe_consts.2.1 hv hh hh
  · intro hr; subst r
    exact hsf "x" (by simp [rule_Source_Send,Fact.subst,frFact])
  · intro hr; subst r
    exact hsf "j_epke_sk" (by simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact])

theorem ssOwned_guard_off : ∀ {S tr ns log u τ n}, AJRun S tr ns log → ajHas log u τ → ajFr n u τ → u ≠ ssEReg → ∀ {r σ}, ajHas log r σ → r ≠ u → ssGuard n n r σ := by
  intro S tr ns log u τ n h hu hfr hne r σ hl hr
  have hsame {r σ} (hl : ajHas log r σ) (hf : ajFr n r σ) : r = u := (ajLog_unique h n r σ u τ hl hf hu hfr).1
  have hv := (ajLog_fact h _ _ hl).1
  have hsf (x : String) (hf : frFact (asFr σ x) ∈ (r.subst σ).prems) : ssSafe n n (asFr σ x) := by
    have hh : asFr σ x ≠ wN n := by
      intro h'; rw [h'] at hf
      exact hr (hsame hl hf)
    exact ssSafe_consts.2.1 hv hh hh
  refine ⟨?_,?_,?_,?_⟩
  · intro j hf
    left; apply ssSafe_fresh.2
    have hj : j ≠ n := by intro he; subst j; exact hr (hsame hl hf)
    exact ⟨hj,hj⟩
  · intro hr; subst r
    obtain ⟨δ,hδ,hvδ,heq⟩ := ssReveal_keys_origin h hl
    have hh : asFr σ "j_eapke_sk" ≠ wN n := by
      intro hb
      have hδn := ajFresh_val_eq hvδ (heq.symm.trans (EqE.of_eq hb))
      have hf : ajFr n ssEReg δ := by
        unfold ajFr
        rw [← hδn]; simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]
      exact hne (hsame hδ hf).symm
    exact ssSafe_consts.2.1 hv hh hh
  · intro hr; subst r
    exact hsf "x" (by simp [rule_Source_Send,Fact.subst,frFact])
  · intro hr; subst r
    exact hsf "j_epke_sk" (by simp [rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact])

abbrev spChannel : List String := ["Server_Out","Server","Client_In","Client_Out","Client","Server_In"]
def spQuery (log : ajLog) (s : Term) : Prop := ∃ r σ, ajHas log r σ ∧ r ∈ [rule_Source_Query,rule_Journalist_Query] ∧ weq s (asFr σ "sess")
def spChannelEx (log : ajLog) (nr : Term) (l : List Term) : Prop := ∃ s a, l[0]? = some s ∧ l[1]? = some a ∧ weq a nr ∧ spQuery log s
def spIdEx (id nr : Term) (j : Nat) (l : List Term) : Prop := ∃ a i, l[0]? = some a ∧ l[j]? = some i ∧ weq a nr ∧ weq i id
def spMark (m : String) (log : ajLog) (id nr : Term) (f : Fact) : Prop := ssMarked m m f ∨ (f.symbol.name ∈ spChannel ∧ spChannelEx log nr f.args) ∨ (f.symbol.name = "Submission" ∧ spIdEx id nr 1 f.args) ∨ (f.symbol.name = "Challenged" ∧ spIdEx id nr 2 f.args) ∨ ((f.symbol.name = "ActiveCompromise" ∨ f.symbol.name = "PassiveCompromise") ∧ ∃ a, f.args = [a] ∧ ¬ weq a nr)
def spMarked (m : String) (log : ajLog) (id nr : Term) (f : Fact) : Prop := spMark m log id nr f ∧ ((f.symbol.name = "ActiveCompromise" ∨ f.symbol.name = "PassiveCompromise") → ∃ a, f.args = [a] ∧ ¬ weq a nr)
def spLocal (m : String) (log : ajLog) (id nr : Term) (r : Rule) (σ : Subst) : Prop := (∀ f ∈ (r.subst σ).prems, spMarked m log id nr f) → ∀ f ∈ (r.subst σ).concs, spMarked m log id nr f
abbrev spCComp (nr : Term) := wF "SecureDropInstanceCompromise" [nr]
abbrev spRComp (nr : Term) := wF "SecureDropInstanceReadAccess" [nr]
def spFetchGuard (log : ajLog) (id nr : Term) (σ : Subst) : Prop := weq (asFr σ "id") id → weq (asPub σ "NR") nr → spQuery log (asFr σ "sess")

theorem spQuery_secret : ∀ {S tr ns log s}, AJRun S tr ns log → spQuery log s → ¬ asExists tr (kFact s) := by
  intro S tr ns log s h ⟨r,σ,hr,hq,hs⟩ ⟨i,hi⟩
  obtain ⟨n,hn⟩ := (msrVal_const (ajLog_fact h _ _ hr).1 (v := ⟨"sess",.fresh⟩)).1 rfl
  change asFr σ "sess" = wN n at hn
  have he : asFE (kFact (wN n)) (kFact s) := ⟨rfl,.cons ((EqE.of_eq hn.symm).trans hs.symm) .nil⟩
  exact ssQuery_noK h hr hq hn ⟨i,asAt_eq hi he⟩

theorem sdSafe_exp : ∀ a b, sdSafe a → sdSafe b → sdSafe (sdShift a b) := by
  intro a b ha hb
  obtain ⟨_,h4,h5,_⟩ := sdSafe_root hb
  rwa [sdShift_zero _ _ h4 h5]

theorem spEq_get : ∀ {a b} {i : Nat} {t}, asRC a b → a[i]? = some t → ∃ u, b[i]? = some u ∧ weq t u := by
  intro a b i t h hj
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have hk : i < b.length := by rw [← h.length_eq]; exact hi
  exact ⟨b[i],List.getElem?_eq_getElem hk,h.get hi hk⟩

theorem spComp_guards : ∀ {S tr ns log nr σ}, AJRun S tr ns log → (¬ asExists tr (spCComp nr)) → (¬ asExists tr (spRComp nr)) → (ajHas log rule_ServerCompromise σ → ¬ weq (asPub σ "Server") nr) ∧ (ajHas log rule_Snapshot σ → ¬ weq (asPub σ "Server") nr) := by
  intro S tr ns log nr σ h hc hs
  constructor
  · intro hg he; apply hc
    have ho := (ajLog_fact h _ _ hg).2 (spCComp (asPub σ "Server")) (by simp [rule_ServerCompromise,Fact.subst])
    obtain ⟨i,hi⟩ := ho
    exact ⟨i,asAt_eq hi ⟨rfl,.cons he.symm .nil⟩⟩
  · intro hg he; apply hs
    have ho := (ajLog_fact h _ _ hg).2 (spRComp (asPub σ "Server")) (by simp [rule_Snapshot,Fact.subst])
    obtain ⟨i,hi⟩ := ho
    exact ⟨i,asAt_eq hi ⟨rfl,.cons he.symm .nil⟩⟩

theorem sdSafe_eq : ∀ {nr f r c a b}, weq a b → (sdSafeTerm nr f r c a ↔ sdSafeTerm nr f r c b) := by
  intro nr f r c a b h
  exact Iff.of_eq (congrArg sdSafe (show sdEval nr f r c a = sdEval nr f r c b from Model.eval_sound (sdFull_sat nr f r c) (fun _ => sdZero) h))

theorem spIdEx_eq : ∀ {id nr j a b}, asRC a b → spIdEx id nr j a → spIdEx id nr j b := by
  intro id nr j a b h ⟨x,y,hx,hy,he,hi⟩
  obtain ⟨x',hx',hex⟩ := spEq_get h hx
  obtain ⟨y',hy',hey⟩ := spEq_get h hy
  exact ⟨x',y',hx',hy',hex.symm.trans he,hey.symm.trans hi⟩

theorem spQuery_eq : ∀ {log s t}, spQuery log s → weq t s → spQuery log t := by
  intro log s t ⟨r,σ,hr,hq,he⟩ h
  exact ⟨r,σ,hr,hq,h.trans he⟩

theorem spChannelEx_eq : ∀ {log nr a b}, asRC a b → spChannelEx log nr a → spChannelEx log nr b := by
  intro log nr a b h ⟨s,x,hs,hx,he,hq⟩
  obtain ⟨s',hs',hes⟩ := spEq_get h hs
  obtain ⟨x',hx',hex⟩ := spEq_get h hx
  exact ⟨s',x',hs',hx',hex.symm.trans he,spQuery_eq hq hes.symm⟩

theorem sdSafe_fresh : ∀ {nr f r c n}, sdSafeTerm nr f r c (wN n) ↔ n ≠ f ∧ n ≠ r ∧ n ≠ c := by
  intro nr f r c n
  constructor
  · intro h
    have h4 := (sdSafe_root h).2.1
    have h5 := (sdSafe_root h).2.2.1
    have h6 := (sdSafe_root h).2.2.2
    change (sdFull nr f r c).const (.fresh n) 4 = false at h4
    change (sdFull nr f r c).const (.fresh n) 5 = false at h5
    change (sdFull nr f r c).const (.fresh n) 6 = false at h6
    simp [sdFull] at h4 h5 h6
    exact ⟨h4,h5,h6⟩
  · rintro ⟨hf,hr,hc⟩ l j
    change (sdFull nr f r c).const (.fresh n) _ = false
    simp [sdFull,hf,hr,hc]

theorem spComp_arg : ∀ {nr : Term} {a b : List Term}, asRC a b → (∃ t, a = [t] ∧ ¬weq t nr) → ∃ u, b = [u] ∧ ¬weq u nr := by
  intro nr a b h hh
  obtain ⟨t,ht,hnt⟩ := hh
  subst a
  rcases b with _ | ⟨u,bs⟩
  · cases h
  · rcases bs with _ | ⟨v,vs⟩
    · have he : weq t u := (Forall2.cons_iff _).1 h |>.1
      exact ⟨u,rfl,fun hh => hnt (he.trans hh)⟩
    · have hh := h.length_eq; simp at hh

theorem spMark_eq : ∀ {m log id nr f g}, asFE f g → spMarked m log id nr f → spMarked m log id nr g := by
  intro m log id nr f g he ⟨hf,hn⟩
  have hname := congrArg FactSymbol.name he.1
  constructor
  · rcases hf with h | h | h | h | h
    · exact .inl (ssMark_transfer he h)
    · exact .inr (.inl ⟨hname ▸ h.1,spChannelEx_eq he.2 h.2⟩)
    · exact .inr (.inr (.inl ⟨hname ▸ h.1,spIdEx_eq he.2 h.2⟩))
    · exact .inr (.inr (.inr (.inl ⟨hname ▸ h.1,spIdEx_eq he.2 h.2⟩)))
    · exact .inr (.inr (.inr (.inr ⟨hname ▸ h.1,spComp_arg he.2 h.2⟩)))
  · intro h
    apply spComp_arg he.2
    apply hn
    rw [hname]; exact h

theorem spStandard : ∀ {m log id nr f}, f.symbol.name ∉ spChannel → f.symbol.name ≠ "Submission" → f.symbol.name ≠ "Challenged" → f.symbol.name ≠ "ActiveCompromise" → f.symbol.name ≠ "PassiveCompromise" → (spMarked m log id nr f ↔ ssMarked m m f) := by
  intro m log id nr f hc hs hh ha hp
  simp [spMarked,spMark,hc,hs,hh,ha,hp]

theorem spDb_mark : ∀ m log id nr a i t, spMarked m log id nr (wF "Submission" [a,i,t] true) ↔ ssSafe m m t ∨ (weq a nr ∧ weq i id) := by
  intro m log id nr a i t
  simp [spMarked,spMark,spIdEx,ssMarked,ssFields,asFields,asSel,wF]

theorem spChannel_mark : ∀ m log id nr s a t p name, name ∈ spChannel → (spMarked m log id nr (wF name [s,a,t] p) ↔ ssSafe m m t ∨ (weq a nr ∧ spQuery log s)) := by
  intro m log id nr s a t p name h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [spMarked,spMark,spChannelEx,ssMarked,ssFields,asFields,asSel,wF]

theorem spComp_mark : ∀ m log id nr a s, (s = "ActiveCompromise" ∨ s = "PassiveCompromise") → (spMarked m log id nr (wF s [a] true) ↔ ¬ weq a nr) := by
  intro m log id nr a s h
  rcases h with rfl | rfl <;> simp [spMarked,spMark,ssMarked,ssFields,asFields,asSel,wF]

theorem spChallenged_mark : ∀ m log id nr a s i v x y, spMarked m log id nr (wF "Challenged" [a,s,i,v,x,y]) ↔ (ssSafe m m x ∧ ssSafe m m y) ∨ (weq a nr ∧ weq i id) := by
  intro m log id nr a s i v x y
  simp [spMarked,spMark,spIdEx,ssMarked,ssFields,asFields,asSel,wF]

theorem spTransport : ∀ m log id nr r σ, r ∈ [rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient] → spLocal m log id nr r σ := by
  intro m log id nr r σ hr
  have h (s t : String) (a b c : Term) (p q : Bool) (hs : s ∈ spChannel) (ht : t ∈ spChannel) : spMarked m log id nr (wF s [a,b,c] p) → spMarked m log id nr (wF t [a,b,c] q) := by
    rw [spChannel_mark _ _ _ _ _ _ _ _ _ hs, spChannel_mark _ _ _ _ _ _ _ _ _ ht]
    intro hp; exact hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · intro hp
    have he := h "Client_Out" "Client" (asFr σ "sess") (asPub σ "Server") (asV σ "msg") false true (by decide) (by decide) (hp _ (by simp [rule_ClientOut,Fact.subst,wF]))
    simpa [rule_ClientOut,Fact.subst,wF] using he
  · intro hp
    have he := h "Server_Out" "Server" (asFr σ "sess") (asPub σ "Server") (asV σ "msg") false true (by decide) (by decide) (hp _ (by simp [rule_ServerOut,Fact.subst,wF]))
    simpa [rule_ServerOut,Fact.subst,wF] using he
  · intro hp
    have he := h "Client" "Server_In" (asFr σ "sess") (asPub σ "Server") (asV σ "msg") true false (by decide) (by decide) (hp _ (by simp [rule_ClientToServer,Fact.subst,wF]))
    simpa [rule_ClientToServer,Fact.subst,wF] using he
  · intro hp
    have he := h "Server" "Client_In" (asFr σ "sess") (asPub σ "Server") (asV σ "msg") true false (by decide) (by decide) (hp _ (by simp [rule_ServerToClient,Fact.subst,wF]))
    simpa [rule_ServerToClient,Fact.subst,wF] using he

theorem spServerSuccess : ∀ m log id nr σ, spFetchGuard log id nr σ → spLocal m log id nr rule_ServerChallengeSuccess σ := by
  intro m log id nr σ hg hp
  have hh := hp (wF "Challenged" [asPub σ "NR",asFr σ "sess",asFr σ "id",asFr σ "chall",asV σ "ct1",asV σ "ct2"]) (by simp [rule_ServerChallengeSuccess,Fact.subst,wF])
  have hh := (spChallenged_mark _ _ _ _ _ _ _ _ _ _).1 hh
  have ho : spMarked m log id nr (wF "Server_Out" [asFr σ "sess",asPub σ "NR",wPair (asV σ "ct1") (asV σ "ct2")]) := by
    apply (spChannel_mark _ _ _ _ _ _ _ _ _ (by decide)).2
    rcases hh with h | ⟨hn,hi⟩
    · exact .inl (ssPair_safe.2 h)
    · exact .inr ⟨hn,hg hi hn⟩
  simpa [rule_ServerChallengeSuccess,Fact.subst,wF,wPair,msrPair] using ho

theorem spState_blocks_action : ∀ {m log id nr S S' ri σ g}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (MD.inn.subst σ) → (∀ f ∈ S, spMarked m log id nr f) → g ∈ (MD.inn.subst σ).acts → ¬ asFE (kFact (wN m)) g := by
  intro m log id nr S S' ri σ g hs he hi hg
  have hut : (MD.inn.subst σ).prems = {kFact (asV σ "x.0")} := rfl
  have h : kFact (asV σ "x.0") ∈ (MD.inn.subst σ).prems := by rw [hut]; simp
  obtain ⟨q,hq,_,heq⟩ := asPremOf hs he h
  have h' := spMark_eq heq.symm (hi q hq)
  have hk := (spStandard (f := kFact (asV σ "x.0")) (by exact (by decide : "K" ∉ spChannel)) (by exact (by decide : "K" ≠ "Submission")) (by exact (by decide : "K" ≠ "Challenged")) (by exact (by decide : "K" ≠ "ActiveCompromise")) (by exact (by decide : "K" ≠ "PassiveCompromise"))).1 h'
  change g ∈ ({kFact (asV σ "x.0")} : Multiset Fact) at hg
  rw [Multiset.mem_singleton] at hg
  subst g
  exact ssMarked_K_fact_excludes_message hk

theorem spNew : ∀ {m n log id nr} {S S' : List Fact}, (∀ f ∈ S, spMarked m log id nr f) → (S' : Multiset Fact) = ↑S + {frFact (wN n)} → ∀ f ∈ S', spMarked m log id nr f := by
  intro m n log id nr S S' h he f hf
  have hh : f ∈ (S' : Multiset Fact) := Multiset.mem_coe.2 hf
  rw [he,Multiset.mem_add,Multiset.mem_singleton] at hh
  rcases hh with hh | rfl
  · exact h _ (Multiset.mem_coe.1 hh)
  · apply (spStandard (by exact (by decide : "Fr" ∉ spChannel)) (by exact (by decide : "Fr" ≠ "Submission")) (by exact (by decide : "Fr" ≠ "Challenged")) (by exact (by decide : "Fr" ≠ "ActiveCompromise")) (by exact (by decide : "Fr" ≠ "PassiveCompromise"))).2
    simp [ssMarked,ssFields,asFields,asSel,frFact]

theorem spNoK_of_local : ∀ {S tr ns log m id nr L}, AJRun S tr ns log → (∀ r σ, ajHas log r σ → spLocal m L id nr r σ) → (∀ f ∈ S, spMarked m L id nr f) ∧ ¬ asExists tr (kFact (wN m)) := by
  intro S tr ns log m id nr L h
  induction h with
  | nil => intro h; constructor
           · simp
           · rintro ⟨i,hi⟩; exact (asAt_lt hi).not_ge (by simp)
  | @new S S' tr ns log n h hns hs ih =>
    intro hg
    have hprev := ih (fun r σ hr => hg r σ (List.mem_append_left _ hr))
    refine ⟨spNew hprev.1 hs,?_⟩
    rintro ⟨i,hi⟩
    rcases asAt_append.1 hi with hi' | ⟨-,f,hf,-⟩
    · exact hprev.2 ⟨i,hi'⟩
    · simp at hf
  | @step S S' tr ns log ri r σ acts h hr hv he hs ha hc ih =>
    intro hg
    have hprev := ih (fun u τ hu => hg u τ (List.mem_append_left _ hu))
    constructor
    · intro f hf
      rcases hs.mem_succ hf with hf | hf
      · exact hprev.1 _ hf
      · obtain ⟨g,hg',hfg⟩ := he.2.2.2.mem hf
        apply spMark_eq hfg.symm
        apply hg r σ (by simp) _ _ hg'
        intro p hp
        obtain ⟨q,hq,_,heq⟩ := asPremOf hs he hp
        exact spMark_eq heq.symm (hprev.1 q hq)
    · rintro ⟨i,hi⟩
      rcases asAt_append.1 hi with hi' | ⟨-,f,hf,hq⟩
      · exact hprev.2 ⟨i,hi'⟩
      · have hf' : f ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hf
        obtain ⟨g,hg',hfe⟩ := he.2.2.1.mem hf'
        have hk := hq.trans hfe
        have hr' := ssOrigin_K hr hg' (congrArg FactSymbol.name hk.1.symm)
        subst r
        exact spState_blocks_action hs he hprev.1 hg' hk

theorem sdChallenge_key_tag : ∀ nr f r c x, f ≠ r → x ≠ f → x ≠ r → (sdEval nr f r c (wKdf (wPair (wP nr) (wExp (wExp (wG (wN f)) (wN x)) (wN r))))) 6 = true := by
  intro nr f r c x hfr hxf hxr
  let a : sdData := (sdFull nr f r c).const (.pub nr)
  let b : sdData := sdShift (sdShift (sdShift ((sdFull nr f r c).const (.pub "g")) ((sdFull nr f r c).const (.fresh f))) ((sdFull nr f r c).const (.fresh x))) ((sdFull nr f r c).const (.fresh r))
  change sdTag sdZero (sdGet (sdPack 0 1 a b) 0 7 && sdGet (sdPack 0 1 a b) 1 3) 6 = true
  rw [sdGet_pack_left _ _ _ _ (by decide) (by decide), sdGet_pack_right _ _ _ _ (by decide) (by decide)]
  simp [a,b,sdTag,sdShift,sdIdx,sdFull,hfr,Ne.symm hfr,hxf,hxr]

theorem sdChallenge_wrap_safe : ∀ nr f r c x, f ≠ r → x ≠ f → x ≠ r → sdSafeTerm nr f r c (msrSenc (wN c) (wKdf (wPair (wP nr) (wExp (wExp (wG (wN f)) (wN x)) (wN r))))) := by
  intro nr f r c x hfr hxf hxr
  let a : sdData := (sdFull nr f r c).const (.fresh c)
  let k : sdData := sdEval nr f r c (wKdf (wPair (wP nr) (wExp (wExp (wG (wN f)) (wN x)) (wN r))))
  change sdSafe (sdPut (if k 6 then 7 else 2) a)
  have hk : k 6 = true := sdChallenge_key_tag nr f r c x hfr hxf hxr
  simp only [hk,if_true]
  exact sdSafe_put _ _ (.inl rfl)

theorem spServerChallenge : ∀ m log id nr σ, ssSafe m m (asFr σ "chall") → spLocal m log id nr rule_ServerChallenge σ := by
  intro m log id nr σ hc hp
  let a := asPub σ "NR"
  let s := asFr σ "sess"
  let i := asFr σ "id"
  let x := asV σ "ct1"
  let y := asV σ "ct2"
  let k := asV σ "k1"
  let l := asV σ "k2"
  let z := asFr σ "r"
  let v := asFr σ "chall"
  have h0 := hp (wF "Submission" [a,i,wPair x (wPair y (wPair (wG l) (wG k)))] true) (by simp [rule_ServerChallenge,Fact.subst,wF,wPair,msrPair,a,i,x,y,k,l])
  have hs := (spDb_mark _ _ _ _ _ _ _).1 h0
  have h1 : spMarked m log id nr (wF "Challenged" [a,s,i,v,x,y]) := by
    apply (spChallenged_mark _ _ _ _ _ _ _ _ _ _).2
    rcases hs with hh | hh
    · exact .inl ⟨(ssPair_safe.1 hh).1,(ssPair_safe.1 (ssPair_safe.1 hh).2).1⟩
    · exact .inr hh
  have h2 : spMarked m log id nr (wF "Server_Out" [s,a,wPair (wExp (wG k) z) (msrSenc v (wKdf (wPair a (wExp (wG l) z))))]) := by
    apply (spChannel_mark _ _ _ _ _ _ _ _ _ (by decide)).2
    refine .inl (ssPair_safe.2 ⟨?_,?_⟩)
    · exact (ssSafe_ops m m).2.2.1 _ _ |>.2 ((ssSafe_ops m m).2.2.1 _ _ |>.2 (ssSafe_consts.1 m m "g"))
    · exact (ssSafe_ops m m).2.2.2.1 _ _ |>.2 hc
  simpa [rule_ServerChallenge,Fact.subst,wF,wPair,msrPair,msrSenc,a,s,i,x,y,k,l,z,v] using And.intro h2 h1

theorem spComp_local : ∀ m log id nr σ, ¬weq (asPub σ "Server") nr → spLocal m log id nr rule_ServerCompromise σ ∧ spLocal m log id nr rule_Snapshot σ := by
  intro m log id nr σ hg
  constructor <;> intro hp
  · have h : spMarked m log id nr (wF "ActiveCompromise" [asPub σ "Server"] true) := (spComp_mark _ _ _ _ _ _ (.inl rfl)).2 hg
    simpa [rule_ServerCompromise,Fact.subst,wF] using h
  · have h : spMarked m log id nr (wF "PassiveCompromise" [asPub σ "Server"] true) := (spComp_mark _ _ _ _ _ _ (.inr rfl)).2 hg
    simpa [rule_Snapshot,Fact.subst,wF] using h

theorem spIn_origin : ∀ {r : Rule} {σ : Subst} {f : Fact}, r ∈ thy.protocol → f ∈ (r.subst σ).concs → f.symbol.name = "In" → r = MD.inn ∧ f = wIn (asV σ "x.0") := by
  intro r σ f hr hf hn
  rw [Rule.subst_concs] at hf
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
  change g.symbol.name = "In" at hn
  rcases Theory.mem_allRules.1 hr with h | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ((show ∀ a ∈ _, a.symbol.name ≠ "In" from by decide) g hg hn).elim
  · exact ((show ∀ a ∈ MD.out.concs, a.symbol.name ≠ "In" from by decide) g hg hn).elim
  · have hg' : g = wIn (MD.x 0) := Multiset.mem_singleton.1 hg
    subst g; exact ⟨rfl,rfl⟩
  · exact ((show ∀ a ∈ MD.fresh.concs, a.symbol.name ≠ "In" from by decide) g hg hn).elim
  · exact ((show ∀ a ∈ MD.pub.concs, a.symbol.name ≠ "In" from by decide) g hg hn).elim
  · simp [MD.fn,kFact] at hg
    subst g
    exact ((by decide : "K" ≠ "In") hn).elim

theorem spIn_prem_K : ∀ {S tr ns log r σ t}, AJRun S tr ns log → ajHas log r σ → wIn t ∈ (r.subst σ).prems → asExists tr (kFact t) := by
  intro S tr ns log r σ t h hr hp
  obtain ⟨u,τ,hu,hu',hv,g,hg,he⟩ := ajLog_prem_origin h hr (wIn t) hp (by exact (by decide : "In" ≠ "Fr"))
  obtain ⟨rfl,rfl⟩ := spIn_origin hu' hg (congrArg FactSymbol.name he.1.symm)
  have heq : weq t (asV τ "x.0") := (Forall2.cons_iff _).1 he.2 |>.1
  have ha : kFact (asV τ "x.0") ∈ (MD.inn.subst τ).acts := by
    change kFact (asV τ "x.0") ∈ ({kFact (asV τ "x.0")} : Multiset Fact)
    simp
  obtain ⟨i,hi⟩ := (ajLog_fact h _ _ hu).2 _ ha
  exact ⟨i,asAt_eq hi ⟨rfl,.cons heq .nil⟩⟩

theorem spServerToAdv_local : ∀ {S tr ns log m id nr σ}, AJRun S tr ns log → ajHas log rule_ServerToAdversaryClient σ → spLocal m log id nr rule_ServerToAdversaryClient σ := by
  intro S tr ns log m id nr σ h hlog hp
  let s := asV σ "adversarySess"
  let a := asPub σ "Server"
  let t := asV σ "msg"
  have hk := spIn_prem_K h hlog (t := s) (by simp [s,rule_ServerToAdversaryClient,Fact.subst,wF])
  have hm := hp (wF "Server" [s,a,t] true) (by simp [s,a,t,rule_ServerToAdversaryClient,Fact.subst,wF])
  have ht : ssSafe m m t := by
    rcases (spChannel_mark _ _ _ _ _ _ _ _ _ (by decide)).1 hm with hs | ⟨_,hq⟩
    · exact hs
    · exact (spQuery_secret h hq hk).elim
  have hu : spMarked m log id nr (wOut t) := by
    constructor
    · left; simpa [ssMarked,ssFields,asFields,asSel,wF] using ht
    · simp [wF]
  change ∀ g ∈ (rule_ServerToAdversaryClient.subst σ).concs, spMarked m log id nr g
  intro g hg
  change g ∈ ({wOut t} : Multiset Fact) at hg
  rw [Multiset.mem_singleton] at hg
  exact hg.symm ▸ hu

theorem spComp_exposure_local : ∀ m log id nr σ, spLocal m log id nr rule_ServerAdversaryFromClient σ ∧ spLocal m log id nr rule_SubmissionAccess σ := by
  intro m log id nr σ
  constructor <;> intro hp
  · let s := asFr σ "sess"
    let a := asPub σ "Server"
    let t := asV σ "msg"
    have hm := hp (wF "Client" [s,a,t] true) (by simp [s,a,t,rule_ServerAdversaryFromClient,Fact.subst,wF])
    have hcomp := hp (wF "ActiveCompromise" [a] true) (by simp [a,rule_ServerAdversaryFromClient,Fact.subst,wF])
    have hn := (spComp_mark _ _ _ _ _ _ (.inl rfl)).1 hcomp
    have ht : ssSafe m m t := ((spChannel_mark _ _ _ _ _ _ _ _ _ (by decide)).1 hm).resolve_right (fun h => hn h.1)
    intro g hg
    change g ∈ ({wOut t} : Multiset Fact) at hg
    rw [Multiset.mem_singleton] at hg
    subst g
    exact ⟨.inl (by simpa [ssMarked,ssFields,asFields,asSel,wF] using ht),by simp [wF]⟩
  · let i := asFr σ "id"
    let a := asPub σ "NR"
    let t := asV σ "cts"
    have hm := hp (wF "Submission" [a,i,t] true) (by simp [i,a,t,rule_SubmissionAccess,Fact.subst,wF])
    have hcomp := hp (wF "PassiveCompromise" [a] true) (by simp [a,rule_SubmissionAccess,Fact.subst,wF])
    have hn := (spComp_mark _ _ _ _ _ _ (.inr rfl)).1 hcomp
    have ht : ssSafe m m t := ((spDb_mark _ _ _ _ _ _ _).1 hm).resolve_right (fun h => hn h.1)
    intro g hg
    change g ∈ ({wOut t} : Multiset Fact) at hg
    rw [Multiset.mem_singleton] at hg
    subst g
    exact ⟨.inl (by simpa [ssMarked,ssFields,asFields,asSel,wF] using ht),by simp [wF]⟩

theorem spQuery_of_step : ∀ {log r σ}, ajHas log r σ → r ∈ [rule_Source_Query,rule_Journalist_Query] → spQuery log (asFr σ "sess") := by
  intro log r σ h hq
  exact ⟨r,σ,h,hq,EqE.refl _⟩

theorem spFetchGuard_of_not_adversarial : ∀ {log id nr σ}, (weq (asFr σ "id") id ∧ weq (asPub σ "NR") nr ∧ ¬ spQuery log (asFr σ "sess") → False) → spFetchGuard log id nr σ := by
  classical
  intro log id nr σ h hi hn
  by_contra hq
  exact h ⟨hi,hn,hq⟩

theorem sdNonce_unsafe : ∀ nr f r c, ¬ sdSafeTerm nr f r c (wN c) := by
  intro nr f r c h
  exact (sdSafe_fresh.1 h).2.2 rfl

abbrev sdPrivateClient : List String := ["Client_Out","Client","Server_In"]
def sdFields (s : String) (l : List Term) : List Term :=
  if s = "NonPQSecKey" then [] else if s = "APKE_MessageSpace" then l else
  if s = "Journalist_Ephemeral_Key_Reveal" then l.drop 1 else ssFields s l
def sdMark (nr f r c : String) (g : Fact) : Prop :=
  ((g.symbol.name ∈ sdPrivateClient ∧ ∃ a, g.args[1]? = some a ∧ weq a (wP nr)) ∨ (∀ t ∈ sdFields g.symbol.name g.args, sdSafeTerm nr f r c t)) ∧
  (g.symbol.name = "ActiveCompromise" → ∃ a, g.args = [a] ∧ ¬ weq a (wP nr))
abbrev sdChallengeData (σ : Subst) := wF "Challenged" [asPub σ "NR",asFr σ "sess",asFr σ "id",asFr σ "chall",asV σ "ct1",asV σ "ct2"]
abbrev sdChallengeSub (σ : Subst) := wF "Submission" [asPub σ "NR",asFr σ "id",wPair (asV σ "ct1") (wPair (asV σ "ct2") (wPair (wG (asV σ "k2")) (wG (asV σ "k1"))))] true
abbrev sdSendSub (σ : Subst) := wF "Submission" [asPub σ "NR",asFr σ "id",wPair (wAE (asV σ "s_apke_sk") (asV σ "j_eapke_pk") (asPt (wG (asV σ "s_fetching_sk")) (wPk (asV σ "s_pke_sk")) (asFr σ "msg")) (asPub σ "NR") (wG (asV σ "k"))) (wPair (wPE (asV σ "j_epke_pk") (wPair (wP "pk") (wPk (asV σ "s_apke_sk")))) (wPair (wExp (wG (asV σ "k")) (asFr σ "x")) (wG (asFr σ "x"))))] true
abbrev sdFetched (σ : Subst) := wF "Fetched" [asFr σ "id"]
abbrev sdRevF (t : Term) := wF "Reveal_Journalist_Fetching" [t]
abbrev sdChallengeGuard (nr f r c : String) (σ : Subst) := sdSafeTerm nr f r c (wPair (wExp (wG (asV σ "k1")) (asFr σ "r")) (msrSenc (asFr σ "chall") (wKdf (wPair (asPub σ "NR") (wExp (wG (asV σ "k2")) (asFr σ "r"))))))
abbrev sdLocal (nr f r c : String) (u : Rule) (σ : Subst) := (∀ g ∈ (u.subst σ).prems, sdMark nr f r c g) → ∀ g ∈ (u.subst σ).concs, sdMark nr f r c g

theorem sdMark_transfer : ∀ {nr f r c a b}, asFE a b → sdMark nr f r c a → sdMark nr f r c b := by
  intro nr f r c a b he hm
  obtain ⟨ha,hab⟩ := he
  have hs := congrArg FactSymbol.name ha
  constructor
  · rcases hm.1 with ⟨hp,t,ht,hq⟩ | hp
    · obtain ⟨u,hu,h⟩ := spEq_get hab ht
      exact .inl ⟨hs ▸ hp,u,hu,h.symm.trans hq⟩
    · right
      rw [← hs]
      apply ssPred_transfer (fun _ _ h => (sdSafe_eq h).1) _ hp
      unfold sdFields
      split <;> try exact .nil
      split <;> try exact hab
      split <;> try exact asRC_drop hab 1
      exact ssSame_fields hab
  · intro hb
    exact spComp_arg hab (hm.2 (hs.trans hb))

theorem sdSafe_pub : ∀ nr f r c s, sdSafeTerm nr f r c (wP s) := by
  intro nr f r c s l j
  let i := sdIndex l (3+j.val)
  have hn : i ≠ 0 ∧ i ≠ 7 := by
    cases l with
    | nil => change 3+j.val ≠ 0 ∧ 3+j.val ≠ 7; omega
    | cons a l => change 8+8*sdIndex l (3+j.val)+a.val ≠ 0 ∧ 8+8*sdIndex l (3+j.val)+a.val ≠ 7; omega
  change ((decide (i = 0) && (Const.pub s == .pub "g")) || (decide (i = 4) && (Const.pub s == .fresh f)) || (decide (i = 5) && (Const.pub s == .fresh r)) || (decide (i = 6) && (Const.pub s == .fresh c)) || (decide (i = 7) && (Const.pub s == .pub nr))) = false
  simp [hn.1,hn.2]

theorem sdSafe_shapes : ∀ nr f r c, (∀ a b, sdSafeTerm nr f r c (wPair a b) ↔ sdSafeTerm nr f r c a ∧ sdSafeTerm nr f r c b) ∧ (∀ a b, sdSafeTerm nr f r c a → sdSafeTerm nr f r c b → sdSafeTerm nr f r c (wExp a b)) ∧ (∀ a b, sdSafeTerm nr f r c a → sdSafeTerm nr f r c (msrSenc a b)) ∧ (∀ a, sdSafeTerm nr f r c a → sdSafeTerm nr f r c (wKdf a)) ∧ (∀ a b p d i, sdSafeTerm nr f r c p → sdSafeTerm nr f r c d → sdSafeTerm nr f r c (wAE a b p d i)) := by
  intro nr f r c
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b
    let A : sdData := sdEval nr f r c a
    let B : sdData := sdEval nr f r c b
    change sdSafe (sdPack 0 1 A B) ↔ sdSafe A ∧ sdSafe B
    constructor
    · intro h
      have h0 : sdSafe (sdGet (sdPack 0 1 A B) 0) := sdSafe_get _ (0 : Fin 7) h
      have h1 : sdSafe (sdGet (sdPack 0 1 A B) 1) := sdSafe_get _ (1 : Fin 7) h
      rw [sdGet_pack_left 0 1 A B (by decide) (by decide)] at h0
      rw [sdGet_pack_right 0 1 A B (by decide) (by decide)] at h1
      exact ⟨h0,h1⟩
    · rintro ⟨h,k⟩; exact sdSafe_pack _ _ _ _ h k
  · intro a b; exact sdSafe_exp _ _
  · intro a b h; exact sdSafe_put _ _ (.inr h)
  · intro a h
    let A : sdData := sdEval nr f r c a
    have hz : sdGet A 1 3 = false := (sdSafe_root (sdSafe_get A (1 : Fin 7) h)).1
    change sdSafe (sdTag sdZero (sdGet A 0 7 && sdGet A 1 3))
    rw [hz, Bool.and_false]
    intro l j; simp [sdTag,sdZero]
  · intro a b p d i hp hd; exact sdSafe_pack _ _ _ _ hp hd

theorem sdOrigin_chall : ∀ {r : Rule} {σ : Subst} {g : Fact}, r ∈ thy.protocol → g ∈ (r.subst σ).concs → g.symbol.name = "Challenged" → r = rule_ServerChallenge ∧ g = sdChallengeData σ := by
  intro r σ g hr hg hn
  rw [Theory.mem_allRules] at hr
  rcases hr with hr | rfl | rfl | rfl | rfl | ⟨s,_,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp_all [Rule.subst,Fact.subst,Multiset.mem_coe,rule_APKE_MessageSpaceAdversary,rule_APKE_OutsiderAuth1,rule_PKE_MessageSpaceAdversary,rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_Register_Newsroom_Key,rule_Reveal_Newsroom_Key,rule_Register_Source_Passphrase,rule_Reveal_Source_Passphrase,rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Journalist_Enrollment,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE,rule_Journalist_Register_Ephemeral_Key,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_EAPKE,rule_Source_Send,rule_Source_Query,rule_Source_ChallengeResponse,rule_Source_Recv,rule_Journalist_Query,rule_Journalist_ChallengeResponse,rule_Journalist_Recv,rule_Journalist_Send,rule_ServerChallenge,rule_ServerChallengeSuccess,rule_AdversarySubmit,rule_SubmissionAccess]
    all_goals (try exact ⟨rfl,rfl⟩); (try rfl)
    all_goals rcases hg with hh | hh | hh | hh | hh | hh | hh <;> (try subst g) <;> first | (solve | simp at hn) | (solve | simp [sdChallengeData,wF]) | exact ⟨rfl,rfl⟩
  all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,Fact.subst,kFact] at hg
  all_goals subst g; simp at hn

def sdGuard (nr f r c : String) (u : Rule) (σ : Subst) : Prop := (∀ z, frFact (asFr σ z) ∈ (u.subst σ).prems → sdSafeTerm nr f r c (asFr σ z) ∨ (u = ajJE ∧ z = "j_fetching_sk") ∨ (u = rule_ServerChallenge ∧ (z = "r" ∨ z = "chall"))) ∧ (u = rule_ServerChallenge → ((sdSafeTerm nr f r c (asFr σ "r") ∧ sdSafeTerm nr f r c (asFr σ "chall")) ∨ sdChallengeGuard nr f r c σ)) ∧ (u = rule_Reveal_Journalist_Fetching → sdSafeTerm nr f r c (ajJF σ)) ∧ (u = rule_ServerCompromise → ¬weq (asPub σ "Server") (wP nr)) ∧ u ≠ rule_PQAttacker
abbrev sdS := sdSafeTerm
abbrev sdProtRules := thy.rules

theorem sdNoK_of_local : ∀ {S tr ns log nr f r c}, AJRun S tr ns log → (∀ u σ, ajHas log u σ → sdLocal nr f r c u σ) → (∀ g ∈ S, sdMark nr f r c g) ∧ ¬asExists tr (kFact (wN c)) := by
  intro S tr ns log nr f r c h
  induction h with
  | nil => simp [asAt]
  | @new S S' tr ns log n h hn hs ih =>
    intro hl
    obtain ⟨hm,hk⟩ := ih (fun v τ hτ => hl v τ (List.mem_append_left _ hτ))
    refine ⟨?_,?_⟩
    · intro g hg
      have hg' := Multiset.mem_coe.2 hg
      rw [hs,Multiset.mem_add] at hg'
      rcases hg' with hg' | hg'
      · exact hm _ (Multiset.mem_coe.1 hg')
      · have he := Multiset.mem_singleton.1 hg'; subst g
        simp [sdMark,sdFields,ssFields,asFields,asSel,frFact]
    · rintro ⟨i,hi⟩
      rcases asAt_append.1 hi with hi | ⟨_,g,hg,_⟩
      · exact hk ⟨i,hi⟩
      · simp at hg
  | @step S S' tr ns log ri u σ acts h hr hv he hs ha hc ih =>
    intro hl
    obtain ⟨hm,hk⟩ := ih (fun v τ hτ => hl v τ (List.mem_append_left _ hτ))
    have hp (g) (hg : g ∈ (u.subst σ).prems) : sdMark nr f r c g := by
      obtain ⟨b,hb,_,heq⟩ := asPremOf hs he hg
      exact sdMark_transfer heq.symm (hm b hb)
    refine ⟨?_,?_⟩
    · intro g hg
      rcases hs.mem_succ hg with h0 | h0
      · exact hm g h0
      · obtain ⟨b,hb,hq⟩ := he.2.2.2.mem h0
        exact sdMark_transfer hq.symm (hl u σ (by simp) hp b hb)
    · rintro ⟨i,hi⟩
      rcases asAt_append.1 hi with hi | ⟨_,g,hg,hq⟩
      · exact hk ⟨i,hi⟩
      · have hg' : g ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hg
        obtain ⟨b,hb,heb⟩ := he.2.2.1.mem hg'
        have hkb := hq.trans heb
        have hu := ssOrigin_K hr hb (congrArg FactSymbol.name hkb.1.symm)
        subst u
        have hb' : b ∈ (MD.inn.subst σ).prems := hb
        have hh := sdMark_transfer hkb.symm (hp b hb')
        exact sdNonce_unsafe nr f r c (by simpa [sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,kFact] using hh)

theorem sdPub_eq : ∀ a b : String, weq (wP a) (wP b) → a = b := by
  intro a b h
  have he := Model.eval_sound (asTagModel_sat a) (fun _ _ => false) h
  have he0 := congrFun he 0
  change (Const.pub a == .pub a) = (Const.pub b == .pub a) at he0
  rw [beq_self_eq_true] at he0
  exact (Const.pub.inj (beq_iff_eq.1 he0.symm)).symm

theorem sdSafe_open_other : ∀ {nr f r c s : String} {a b : Term}, s ≠ nr → sdS nr f r c (msrSenc a (wKdf (wPair (wP s) b))) → sdS nr f r c a := by
  intro nr f r c s a b h hs
  let A : sdData := sdEval nr f r c (wP s)
  let B : sdData := sdEval nr f r c b
  let C : sdData := sdEval nr f r c a
  have hz : A 7 = false := by
    change (Const.pub s == .pub nr) = false
    simp [h]
  change sdSafe (sdPut (if (sdTag sdZero (sdGet (sdPack 0 1 A B) 0 7 && sdGet (sdPack 0 1 A B) 1 3)) 6 then 7 else 2) C) at hs
  rw [sdGet_pack_left 0 1 A B (by decide) (by decide),hz] at hs
  have hs' : sdSafe (sdPut 2 C) := hs
  have h2 : sdSafe (sdGet (sdPut 2 C) 2) := sdSafe_get _ (2 : Fin 7) hs'
  rw [sdGet_put 2 2 C (by decide)] at h2
  exact h2

theorem spLift_local : ∀ m L id nr u σ, ssLocal m m u σ → ssGuard m m u σ → (∀ g ∈ (u.subst σ).prems, g.symbol.name ∉ spChannel ∧ g.symbol.name ≠ "Submission" ∧ g.symbol.name ≠ "Challenged" ∧ g.symbol.name ≠ "ActiveCompromise" ∧ g.symbol.name ≠ "PassiveCompromise") → (∀ g ∈ (u.subst σ).concs, g.symbol.name ≠ "ActiveCompromise" ∧ g.symbol.name ≠ "PassiveCompromise") → spLocal m L id nr u σ := by
  intro m L id nr u σ h hg hpre hc hp g hmem
  have hm : ∀ f ∈ (u.subst σ).prems, ssMarked m m f := by
    intro f hf
    obtain ⟨ha,hb,hc,hd,he⟩ := hpre f hf
    exact (spStandard ha hb hc hd he).1 (hp f hf)
  refine ⟨.inl (h hm hg g hmem),?_⟩
  exact fun hh => (hh.elim (hc _ hmem).1 (hc _ hmem).2).elim

theorem spSend_local : ∀ m L id nr σ, weq (asFr σ "id") id → weq (asPub σ "NR") nr → ssSafe m m (asFr σ "x") → spLocal m L id nr rule_Source_Send σ := by
  intro m L id nr σ hi hn hx hp
  have hG (a : Term) : ssSafe m m (wG a) := (ssSafe_ops m m).2.2.1 _ _ |>.2 (ssSafe_consts.1 m m "g")
  have hsk : ssSafe m m (wPair (wP "pk") (wPk (asV σ "s_apke_sk"))) := ssPair_safe.2 ⟨ssSafe_consts.1 _ _ _,(ssSafe_ops m m).1 _⟩
  have hsub : spMarked m L id nr (sdSendSub σ) := (spDb_mark _ _ _ _ _ _ _).2 (.inr ⟨hn,hi⟩)
  have hm : ∀ t, ssMarked m m t → t.symbol.name ≠ "ActiveCompromise" → t.symbol.name ≠ "PassiveCompromise" → spMarked m L id nr t := fun t h h1 h2 => ⟨.inl h, fun hh => (hh.elim h1 h2).elim⟩
  intro g hg
  simp only [rule_Source_Send,Rule.subst_concs,Multiset.map_coe,Multiset.mem_coe,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact hsub
  all_goals apply hm <;> try decide
  all_goals simp [ssMarked,ssFields,asFields,asSel,Fact.subst]
  all_goals first | exact hx | exact hsk | exact ssMeta_plain_safe (hG _)

theorem sdOrigin_fetched : ∀ {r : Rule} {σ : Subst} {g : Fact}, r ∈ thy.protocol → g ∈ (r.subst σ).acts → g.symbol.name = "Fetched" → r = rule_ServerChallengeSuccess ∧ g = sdFetched σ := by
  intro r σ g hr hg hn
  rw [Theory.mem_allRules] at hr
  rcases hr with hr | rfl | rfl | rfl | rfl | ⟨s,_,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp_all [Rule.subst,Fact.subst,Multiset.mem_coe,rule_APKE_MessageSpaceAdversary,rule_APKE_OutsiderAuth1,rule_PKE_MessageSpaceAdversary,rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_Register_Newsroom_Key,rule_Reveal_Newsroom_Key,rule_Register_Source_Passphrase,rule_Reveal_Source_Passphrase,rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Journalist_Enrollment,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE,rule_Journalist_Register_Ephemeral_Key,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_EAPKE,rule_Source_Send,rule_Source_Query,rule_Source_ChallengeResponse,rule_Source_Recv,rule_Journalist_Query,rule_Journalist_ChallengeResponse,rule_Journalist_Recv,rule_Journalist_Send,rule_ServerChallenge,rule_ServerChallengeSuccess,rule_AdversarySubmit,rule_SubmissionAccess]
    all_goals (try exact ⟨rfl,rfl⟩); (try rfl)
    all_goals rcases hg with hh | hh | hh | hh | hh | hh | hh <;> (try subst g) <;> first | (solve | simp at hn) | (solve | simp [sdFetched,wF]) | exact ⟨rfl,rfl⟩
  all_goals simp_all [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,Fact.subst,kFact]

def spRoute (L : ajLog) (tr : List (List Fact)) (g : Fact) : Prop :=
  if g.symbol.name = "SourceQueried" ∨ g.symbol.name = "JournalistQueried" then ∃ s, g.args[2]? = some s ∧ spQuery L s else
  if g.symbol.name = "Client_Out" then ∃ s, g.args[0]? = some s ∧ spQuery L s else
  if g.symbol.name = "Client" ∨ g.symbol.name = "Server_In" then ∃ s t, g.args[0]? = some s ∧ g.args[2]? = some t ∧ (spQuery L s ∨ asExists tr (kFact t)) else True
abbrev sdChIn (σ : Subst) := wT "Server_In" (asFr σ "sess") (asFr σ "chall")

theorem sdConst_eval : ∀ nr f r c, (∀ n, sdEval nr f r c (wP "g") n = (decide (n = 0) || (decide (n = 7) && decide ("g" = nr)))) ∧ (∀ x, sdEval nr f r c (wN x) 4 = decide (x = f) ∧ sdEval nr f r c (wN x) 5 = decide (x = r)) := by
  intro nr f r c
  have hcf (s : String) : (Const.pub "g" == .fresh s) = false := by simp
  have hcp : (Const.pub "g" == .pub nr) = decide ("g" = nr) := by by_cases h : "g" = nr <;> simp [h]
  have hff (a b : String) : (Const.fresh a == .fresh b) = decide (a = b) := by by_cases h : a = b <;> simp [h]
  constructor
  · intro n
    change ((decide (n = 0) && (Const.pub "g" == .pub "g")) || (decide (n = 4) && (Const.pub "g" == .fresh f)) || (decide (n = 5) && (Const.pub "g" == .fresh r)) || (decide (n = 6) && (Const.pub "g" == .fresh c)) || (decide (n = 7) && (Const.pub "g" == .pub nr))) = _
    simp only [hcf, hcp]; simp
  · intro x
    change (((decide (4 = (0:Nat)) && _) || (decide (4 = (4:Nat)) && (Const.fresh x == .fresh f)) || (decide (4 = (5:Nat)) && _) || (decide (4 = (6:Nat)) && _) || (decide (4 = (7:Nat)) && _)) = decide (x = f)) ∧ (((decide (5 = (0:Nat)) && _) || (decide (5 = (4:Nat)) && _) || (decide (5 = (5:Nat)) && (Const.fresh x == .fresh r)) || (decide (5 = (6:Nat)) && _) || (decide (5 = (7:Nat)) && _)) = decide (x = r))
    simp [hff]

theorem spRoute_transfer : ∀ {L tr a b}, asFE a b → spRoute L tr a → spRoute L tr b := by
  intro L tr a b he h
  have hn := congrArg FactSymbol.name he.1
  unfold spRoute at h ⊢
  rw [← hn]
  split at h
  · rename_i hh; rw [if_pos hh]
    obtain ⟨s,hs,hq⟩ := h
    obtain ⟨u,hu,heq⟩ := spEq_get he.2 hs
    exact ⟨u,hu,spQuery_eq hq heq.symm⟩
  · rename_i hh; rw [if_neg hh]
    split at h
    · rename_i hh; rw [if_pos hh]
      obtain ⟨s,hs,hq⟩ := h
      obtain ⟨u,hu,heq⟩ := spEq_get he.2 hs
      exact ⟨u,hu,spQuery_eq hq heq.symm⟩
    · rename_i hh; rw [if_neg hh]
      split at h
      · rename_i hh; rw [if_pos hh]
        obtain ⟨s,t,hs,ht,hq⟩ := h
        obtain ⟨u,hu,heu⟩ := spEq_get he.2 hs
        obtain ⟨v,hv,hev⟩ := spEq_get he.2 ht
        refine ⟨u,v,hu,hv,hq.imp (fun hq => spQuery_eq hq heu.symm) ?_⟩
        rintro ⟨i,hi⟩
        exact ⟨i,asAt_eq hi ⟨rfl,.cons hev.symm .nil⟩⟩
      · rename_i hh; rw [if_neg hh]; trivial

theorem spOther_local : ∀ m L id nr u σ, σ.valuation thy.sig → u ∈ [rule_AdversaryClientOut,rule_ServerAdversaryToClient,rule_Source_Query,rule_Journalist_Query,rule_Journalist_Recv,rule_Source_Recv] → spLocal m L id nr u σ := by
  intro m L id nr u σ hv hu h
  obtain ⟨hv1,_,_⟩ := ajVal_vars hv
  have hvG (a : Term) (ha : ajValid a) : ajValid (wG a) := (ajValid_shapes.1 (ajValid_shapes.2.2 (.pub "g") rfl) ha).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [rule_AdversaryClientOut,rule_ServerAdversaryToClient,rule_Source_Query,rule_Journalist_Query,rule_Journalist_Recv,rule_Source_Recv,Fact.subst,spMarked,spMark,spChannel,spIdEx,spChannelEx,ssMarked,ssFields,asFields,asSel,ssMeta] at h ⊢
  all_goals try (first | exact .inl h.2 | exact .inl h.2.2 | exact .inl h.1 | exact .inl h.2.1 | exact ssSafe_consts.1 _ _ _ | exact .inl (ssSafe_consts.1 _ _ _) | trivial)
  exact h.2.2.2.1 _ _ _ (hvG _ (hv1 "k")).1 (hvG _ (hv1 "k")).2 (hv1 "s_pke_pk").1 (hv1 "s_pke_pk").2 (hv1 "m").1 (hv1 "m").2 (.refl _)

theorem sdG_inj_fresh : ∀ f g : String, weq (wG (wN f)) (wG (wN g)) → f = g := by
  intro f g h
  have he := Model.eval_sound (sdFull_sat "" f f "") (fun _ => sdZero) h
  have he' := congrFun he 3
  let A : sdData := sdEval "" f f "" (wP "g")
  let B : sdData := sdEval "" f f "" (wN f)
  let C : sdData := sdEval "" f f "" (wN g)
  change sdShift A B 3 = sdShift A C 3 at he'
  have hA : ∀ n, A n = (decide (n = 0) || (decide (n = 7) && decide ("g" = ""))) := (sdConst_eval "" f f "").1
  have h1 : B 4 = decide (f = f) := ((sdConst_eval "" f f "").2 f).1
  have h2 : B 5 = decide (f = f) := ((sdConst_eval "" f f "").2 f).2
  have h3 : C 4 = decide (g = f) := ((sdConst_eval "" f f "").2 g).1
  have h4 : C 5 = decide (g = f) := ((sdConst_eval "" f f "").2 g).2
  by_contra hn
  have hn' : g ≠ f := Ne.symm hn
  simp [sdShift,h1,h2,h3,h4,hA,sdIdx,hn'] at he'

theorem sdSafe_G_fresh : ∀ nr f r c x, ¬ (x = f ∧ x = r) → sdS nr f r c (wG (wN x)) := by
  intro nr f r c x h l j
  let i := sdIndex l (3+j.val)
  let A : sdData := sdEval nr f r c (wP "g")
  let B : sdData := sdEval nr f r c (wN x)
  change sdShift A B i = false
  have hA : ∀ n, A n = (decide (n = 0) || (decide (n = 7) && decide ("g" = nr))) := (sdConst_eval nr f r c).1
  have hB4 : B 4 = decide (x = f) := ((sdConst_eval nr f r c).2 x).1
  have hB5 : B 5 = decide (x = r) := ((sdConst_eval nr f r c).2 x).2
  have hi : 3 ≤ i ∧ i ≠ 7 := by
    cases l with
    | nil => change 3 ≤ 3+j.val ∧ 3+j.val ≠ 7; omega
    | cons a l => change 3 ≤ 8+8*sdIndex l (3+j.val)+a.val ∧ 8+8*sdIndex l (3+j.val)+a.val ≠ 7; omega
  unfold sdShift
  split
  · rename_i hi4
    have he : i = 3 := by omega
    rw [he,hA,hB4,hB5]
    by_cases hx : x = f <;> by_cases hy : x = r <;> simp_all [sdIdx]
  · simp [hA,show i ≠ 0 by omega,hi.2]

theorem spReply_local : ∀ {S tr ns log m id nr u σ}, AJRun S tr ns log → ajHas log u σ → u ∈ [rule_Source_ChallengeResponse,rule_Journalist_ChallengeResponse] → spQuery log (asFr σ "sess") → spLocal m log id nr u σ := by
  intro S tr ns log m id nr u σ h hl hr hq hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  all_goals simp [rule_Source_ChallengeResponse,rule_Journalist_ChallengeResponse,Fact.subst,spMarked,spMark,spChannel,spChannelEx,spIdEx,ssMarked,ssFields,asFields,asSel] at hp ⊢
  all_goals rcases (by first | exact hp | exact hp.2 : ssSafe m m (wPair (wG (asV σ "k")) (msrSenc (asV σ "id") (wKdf (wPair (asPub σ "NR") (wExp (wG (asV σ "k")) (asV σ "s_fetching_sk")))))) ∨ weq (asPub σ "NR") nr ∧ spQuery log (asFr σ "sess")) with hs | hs
  all_goals first | exact .inl ((ssPair_safe.1 hs).2) | exact .inr hs

theorem sdFetch_chall_origin : ∀ {S tr ns log σ}, AJRun S tr ns log → ajHas log rule_ServerChallengeSuccess σ → ∃ τ, ajHas log rule_ServerChallenge τ ∧ τ.valuation thy.sig ∧ weq (asPub σ "NR") (asPub τ "NR") ∧ weq (asFr σ "id") (asFr τ "id") ∧ weq (asFr σ "chall") (asFr τ "chall") := by
  intro S tr ns log σ h hh
  have hm : sdChallengeData σ ∈ (rule_ServerChallengeSuccess.subst σ).prems := by simp [rule_ServerChallengeSuccess,Fact.subst,wF]
  obtain ⟨u,τ,hτ,hu,hv,g,hg,he⟩ := ajLog_prem_origin h hh _ hm (by simp [wF])
  obtain ⟨rfl,rfl⟩ := sdOrigin_chall hu hg (congrArg FactSymbol.name he.1.symm)
  have hargs := he.2
  change asRC [asPub σ "NR",asFr σ "sess",asFr σ "id",asFr σ "chall",asV σ "ct1",asV σ "ct2"] [asPub τ "NR",asFr τ "sess",asFr τ "id",asFr τ "chall",asV τ "ct1",asV τ "ct2"] at hargs
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
  exact ⟨τ,hτ,hv,hargs.1,hargs.2.2.1,hargs.2.2.2.1⟩

theorem sdSafe_G_double : ∀ nr f r c x, f ≠ r → x ≠ f → x ≠ r → sdS nr f r c (wExp (wG (wN x)) (wN r)) := by
  intro nr f r c x hfr hx hy
  let A : sdData := sdEval nr f r c (wP "g")
  let B : sdData := sdEval nr f r c (wN x)
  let C : sdData := sdEval nr f r c (wN r)
  change sdSafe (sdShift (sdShift A B) C)
  have h4 : B 4 = false := by simpa [hx] using ((sdConst_eval nr f r c).2 x).1
  have h5 : B 5 = false := by simpa [hy] using ((sdConst_eval nr f r c).2 x).2
  rw [sdShift_zero A B h4 h5]
  exact sdSafe_G_fresh nr f r c r (fun h => hfr h.1.symm)

abbrev sdMark2 (nr f r c : String) (g : Fact) := g.symbol.name = "LongTerm_Journalist_FETCHING_Key" ∨ sdMark nr f r c g
abbrev sdLocal2 (nr f r c : String) (u : Rule) (σ : Subst) := (∀ g ∈ (u.subst σ).prems, sdMark2 nr f r c g) → ∀ g ∈ (u.subst σ).concs, sdMark2 nr f r c g
abbrev sdEqData (nr f r c : String) (a b : Term) := sdEval nr f r c a = sdEval nr f r c b

theorem sdMark2_transfer : ∀ {nr f r c a b}, asFE a b → sdMark2 nr f r c a → sdMark2 nr f r c b := by
  intro nr f r c a b h hm
  exact hm.imp (fun ha => (congrArg FactSymbol.name h.1).symm.trans ha) (sdMark_transfer h)

theorem sdGuard_fresh : ∀ {nr f r c u σ z}, sdGuard nr f r c u σ → frFact (asFr σ z) ∈ (u.subst σ).prems → (u = ajJE → z ≠ "j_fetching_sk") → u ≠ rule_ServerChallenge → sdS nr f r c (asFr σ z) := by
  intro nr f r c u σ z hg hp he hn
  rcases hg.1 z hp with h | ⟨e,ez⟩ | ⟨e,_⟩
  · exact h
  · exact (he e ez).elim
  · exact (hn e).elim

theorem sdEqData_of_eq : ∀ {nr f r c a b}, weq a b → sdEqData nr f r c a b := by
  intro nr f r c a b h
  exact Model.eval_sound (sdFull_sat nr f r c) (fun _ => sdZero) h

theorem sdPublic_ctor : ∀ nr f r c, (∀ a, sdS nr f r c (wPk a)) ∧ (∀ a b, sdS nr f r c (wSign a b)) ∧ (∀ a b, sdS nr f r c (wPE a b) ↔ sdS nr f r c b) ∧ (∀ σ z, σ.valuation thy.sig → sdS nr f r c (asPub σ z)) := by
  intro nr f r c
  refine ⟨?_,?_,?_,?_⟩
  · intro a l j; rfl
  · intro a b l j; rfl
  · intro a b; rfl
  · intro σ z hv
    obtain ⟨s,hs⟩ := (msrVal_const hv (v := ⟨z,.pub⟩)).2 rfl
    change asPub σ z = wP s at hs
    rw [hs]; exact sdSafe_pub nr f r c s

theorem sdFresh_var_safe : ∀ {nr f r c : String} {σ : Subst} {z : String}, σ.valuation thy.sig → asFr σ z ≠ wN f → asFr σ z ≠ wN r → asFr σ z ≠ wN c → sdS nr f r c (asFr σ z) := by
  intro nr f r c σ z hv hf hr hc
  obtain ⟨n,hn⟩ := (msrVal_const hv (v := ⟨z,.fresh⟩)).1 rfl
  change asFr σ z = wN n at hn
  rw [hn]
  exact sdSafe_fresh.2 ⟨fun h => hf (hn.trans (congrArg wN h)),fun h => hr (hn.trans (congrArg wN h)),fun h => hc (hn.trans (congrArg wN h))⟩

theorem sdSafe_challenge_data : ∀ {nr f r c x σ}, f ≠ r → x ≠ f → x ≠ r → asFr σ "r" = wN r → asFr σ "chall" = wN c → asPub σ "NR" = wP nr → sdEqData nr f r c (wG (asV σ "k1")) (wG (wN x)) → sdEqData nr f r c (wG (asV σ "k2")) (wExp (wG (wN f)) (wN x)) → sdChallengeGuard nr f r c σ := by
  intro nr f r c x σ hfr hxf hxr hr hc hn h1 h2
  apply (sdSafe_shapes nr f r c).1 _ _ |>.2
  have h1' : sdS nr f r c (wExp (wG (wN x)) (wN r)) := sdSafe_G_double nr f r c x hfr hxf hxr
  have h2' := sdChallenge_wrap_safe nr f r c x hfr hxf hxr
  refine ⟨?_,?_⟩
  · change sdSafe (sdShift (sdEval nr f r c (wG (asV σ "k1"))) (sdEval nr f r c (asFr σ "r")))
    change sdSafe (sdShift (sdEval nr f r c (wG (wN x))) (sdEval nr f r c (wN r))) at h1'
    change sdEval nr f r c (wG (asV σ "k1")) = sdEval nr f r c (wG (wN x)) at h1
    simpa only [h1,hr] using h1'
  · let D (a b d z : Term) (v : sdData) := sdPut (if (sdTag sdZero (sdGet (sdPack 0 1 (sdEval nr f r c a) (sdShift v (sdEval nr f r c b))) 0 7 && sdGet (sdPack 0 1 (sdEval nr f r c a) (sdShift v (sdEval nr f r c b))) 1 3)) 6 then 7 else 2) (sdEval nr f r c z)
    change sdSafe (D (asPub σ "NR") (asFr σ "r") (wN x) (asFr σ "chall") (sdEval nr f r c (wG (asV σ "k2"))))
    change sdSafe (D (wP nr) (wN r) (wN x) (wN c) (sdEval nr f r c (wExp (wG (wN f)) (wN x)))) at h2'
    change sdEval nr f r c (wG (asV σ "k2")) = sdEval nr f r c (wExp (wG (wN f)) (wN x)) at h2
    simpa only [h2,hr,hc,hn] using h2'

theorem sdTransport_loc : ∀ nr f r c u σ, σ.valuation thy.sig → sdGuard nr f r c u σ → u ∈ [rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_SubmissionAccess,rule_AdversarySubmit,rule_PKE_MessageSpaceAdversary,rule_APKE_MessageSpaceAdversary,rule_Reveal_Journalist_EAPKE,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_APKE,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Newsroom_Key,rule_Reveal_Source_APKE,rule_Reveal_Source_PKE,rule_Reveal_Source_Fetching,rule_Reveal_Source_Passphrase,rule_Reveal_Journalist_Fetching,rule_Source_Query,rule_Journalist_Query,rule_Source_Recv] → sdLocal2 nr f r c u σ := by
  intro nr f r c u σ hv hg hu hp
  have hc := hg.2.2.2.1
  have hf := hg.2.2.1
  have hq := hg.2.2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact (hq rfl).elim | skip
  all_goals simp [rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_SubmissionAccess,rule_AdversarySubmit,rule_PKE_MessageSpaceAdversary,rule_APKE_MessageSpaceAdversary,rule_Reveal_Journalist_EAPKE,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_APKE,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Newsroom_Key,rule_Reveal_Source_APKE,rule_Reveal_Source_PKE,rule_Reveal_Source_Fetching,rule_Reveal_Source_Passphrase,rule_Reveal_Journalist_Fetching,rule_Source_Query,rule_Journalist_Query,rule_Source_Recv,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  all_goals first | exact hp | exact hp.1 | exact hp.2 | exact hp.2.1 | exact hp.2.2 | exact hp.1.2 | exact .inr hp.1 | exact .inr hp.2 | exact hc rfl | exact hf rfl | exact .inr (sdSafe_pub nr f r c "request") | skip
  all_goals tauto

theorem sdLocal_reply : ∀ nr f r c u σ, σ.valuation thy.sig → u ∈ [rule_Source_ChallengeResponse,rule_Journalist_ChallengeResponse] → sdLocal2 nr f r c u σ := by
  intro nr f r c u σ hv hr hp
  obtain ⟨s,hs⟩ := (msrVal_const hv (v := ⟨"NR",.pub⟩)).2 rfl
  change asPub σ "NR" = wP s at hs
  have hf (z : Term) : sdS nr f r c (wPair (wG (asV σ "k")) (msrSenc (asV σ "id") (wKdf (wPair (asPub σ "NR") (wExp (wG (asV σ "k")) z))))) → weq (asPub σ "NR") (wP nr) ∨ sdS nr f r c (asV σ "id") := by
    intro ha
    have hb := ((sdSafe_shapes nr f r c).1 _ _ |>.1 ha).2
    by_cases he : s = nr
    · exact .inl (.of_eq (hs.trans (congrArg wP he)))
    · rw [hs] at hb; exact .inr (sdSafe_open_other he hb)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  all_goals simp [rule_Source_ChallengeResponse,rule_Journalist_ChallengeResponse,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  all_goals first | exact hf _ hp | exact hf _ hp.2

theorem sdLocal_challenge : ∀ nr f r c σ, sdGuard nr f r c rule_ServerChallenge σ → sdLocal2 nr f r c rule_ServerChallenge σ := by
  intro nr f r c σ hg hp
  have hs := (sdSafe_shapes nr f r c).1
  have ha := (sdSafe_shapes nr f r c).2.1
  have he := (sdSafe_shapes nr f r c).2.2.1
  simp [rule_ServerChallenge,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  have hh := hs _ _ |>.1 hp.2
  have hh' := hs _ _ |>.1 hh.2
  have h1 := (hs _ _ |>.1 hh'.2).2
  refine ⟨?_,hh.1,hh'.1⟩
  rcases hg.2.1 rfl with ⟨h2,h3⟩ | h
  · exact (hs _ _).2 ⟨ha _ _ h1 h2,he _ _ h3⟩
  · exact h

theorem sdLocal_md_fn : ∀ nr f r c a σ, a ∈ thy.sig.symbols → sdLocal2 nr f r c (MD.fn a) σ := by
  intro nr f r c a σ hr hp
  have hp' := sdSafe_shapes nr f r c
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [MD.fn,MD.args,List.range_succ,MD.x,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst,kFact] at hp ⊢
  all_goals first | exact hp | exact hp.1 | exact hp.2 | exact hp'.1 _ _ |>.2 hp | exact hp'.2.1 _ _ hp.1 hp.2 | exact hp'.2.2.1 _ _ hp.1 | exact hp'.2.2.2.1 _ hp | exact hp'.2.2.2.2 _ _ _ _ _ hp.2.2.1 hp.2.2.2.1 | exact sdSafe_get _ (0 : Fin 7) hp | exact sdSafe_get _ (1 : Fin 7) hp | exact sdSafe_get _ (3 : Fin 7) hp.1 | exact sdSafe_get _ (4 : Fin 7) hp | exact sdSafe_sdec _ _ hp.1 hp.2 | (intro i j; rfl) | skip
  intro l j
  exact congrArg₂ Bool.xor (hp.1 l j) (hp.2 l j)

theorem sdLocal_outsider_recv : ∀ nr f r c σ, σ.valuation thy.sig → sdLocal2 nr f r c rule_APKE_OutsiderAuth1 σ ∧ sdLocal2 nr f r c rule_Journalist_Recv σ ∧ sdLocal2 nr f r c rule_ServerChallengeSuccess σ := by
  intro nr f r c σ hv
  have hs := (sdSafe_shapes nr f r c).1
  have ha := (sdSafe_shapes nr f r c).2.2.2.2
  refine ⟨?_,?_,?_⟩ <;> intro hp
  · simp [rule_APKE_OutsiderAuth1,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
    obtain ⟨p,h⟩ := (hs _ _).1 ((hs _ _).1 ((hs _ _).1 hp).2).2
    exact ⟨ha _ _ _ _ _ p ((hs _ _).1 h).1,p⟩
  · simp [rule_Journalist_Recv,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
    exact ((hs _ _).1 ((hs _ _).1 hp.2.2.1).2).1
  · simp [rule_ServerChallengeSuccess,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
    exact (hs _ _).2 hp.1

theorem sdNoK_of_local2 : ∀ {S tr ns log nr f r c}, AJRun S tr ns log → (∀ u σ, ajHas log u σ → sdLocal2 nr f r c u σ) → (∀ g ∈ S, sdMark2 nr f r c g) ∧ ¬asExists tr (kFact (wN c)) := by
  intro S tr ns log nr f r c h
  induction h with
  | nil => simp [asAt]
  | @new S S' tr ns log n h hn hs ih =>
    intro hl
    obtain ⟨hm,hk⟩ := ih (fun v τ hτ => hl v τ (List.mem_append_left _ hτ))
    refine ⟨?_,?_⟩
    · intro g hg
      have hg' := Multiset.mem_coe.2 hg
      rw [hs,Multiset.mem_add] at hg'
      rcases hg' with hg' | hg'
      · exact hm _ (Multiset.mem_coe.1 hg')
      · have he := Multiset.mem_singleton.1 hg'; subst g
        simp [sdMark2,sdMark,sdFields,ssFields,asFields,asSel,frFact]
    · rintro ⟨i,hi⟩
      rcases asAt_append.1 hi with hi | ⟨_,g,hg,_⟩
      · exact hk ⟨i,hi⟩
      · simp at hg
  | @step S S' tr ns log ri u σ acts h hr hv he hs ha hc ih =>
    intro hl
    obtain ⟨hm,hk⟩ := ih (fun v τ hτ => hl v τ (List.mem_append_left _ hτ))
    have hp (g) (hg : g ∈ (u.subst σ).prems) : sdMark2 nr f r c g := by
      obtain ⟨b,hb,_,heq⟩ := asPremOf hs he hg
      exact sdMark2_transfer heq.symm (hm b hb)
    refine ⟨?_,?_⟩
    · intro g hg
      rcases hs.mem_succ hg with h0 | h0
      · exact hm g h0
      · obtain ⟨b,hb,hq⟩ := he.2.2.2.mem h0
        exact sdMark2_transfer hq.symm (hl u σ (by simp) hp b hb)
    · rintro ⟨i,hi⟩
      rcases asAt_append.1 hi with hi | ⟨_,g,hg,hq⟩
      · exact hk ⟨i,hi⟩
      · have hg' : g ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hg
        obtain ⟨b,hb,heb⟩ := he.2.2.1.mem hg'
        have hkb := hq.trans heb
        have hu := ssOrigin_K hr hb (congrArg FactSymbol.name hkb.1.symm)
        subst u
        have hb' : b ∈ (MD.inn.subst σ).prems := hb
        have hh := sdMark2_transfer hkb.symm (hp b hb')
        exact sdNonce_unsafe nr f r c (by simpa [sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,kFact] using hh)

theorem spRoute_local : ∀ {S tr ns L u σ}, AJRun S tr ns L → ajHas L u σ → (∀ g ∈ (u.subst σ).prems, spRoute L tr g) → ∀ g ∈ (u.subst σ).concs, spRoute L tr g := by
  intro S tr ns L u σ h hl hp
  have hr := ajLog_rule h hl
  rw [Theory.mem_allRules] at hr
  rcases hr with hr | rfl | rfl | rfl | rfl | ⟨s,_,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [spRoute,Fact.subst,rule_APKE_MessageSpaceAdversary,rule_APKE_OutsiderAuth1,rule_PKE_MessageSpaceAdversary,rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_Register_Newsroom_Key,rule_Reveal_Newsroom_Key,rule_Register_Source_Passphrase,rule_Reveal_Source_Passphrase,rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Journalist_Enrollment,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE,rule_Journalist_Register_Ephemeral_Key,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_EAPKE,rule_Source_Send,rule_Source_Query,rule_Source_ChallengeResponse,rule_Source_Recv,rule_Journalist_Query,rule_Journalist_ChallengeResponse,rule_Journalist_Recv,rule_Journalist_Send,rule_ServerChallenge,rule_ServerChallengeSuccess,rule_AdversarySubmit,rule_SubmissionAccess] at hp ⊢
    all_goals try (first | exact hp | exact .inl hp | exact ⟨hp,hp⟩)
    · exact .inr (spIn_prem_K h hl (by simp [rule_AdversaryClientOut,wIn,Fact.subst]))
    · exact spQuery_of_step hl (by simp)
    · exact spQuery_of_step hl (by simp)
  all_goals simp [spRoute,MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,kFact,Fact.subst]

theorem spRoute_run : ∀ {S tr ns log S' tr' ns' log'}, AJRun S tr ns log → AJRun S' tr' ns' log' → (∀ u σ, ajHas log' u σ → ajHas log u σ) → ∀ g ∈ S', spRoute log tr g := by
  intro S tr ns log S' tr' ns' log' h h'
  induction h' with
  | nil => simp
  | @new T T' tl nl L n h0 hn hs ih =>
    intro hl g hg
    have hg' := Multiset.mem_coe.2 hg
    rw [hs,Multiset.mem_add] at hg'
    rcases hg' with hg' | hg'
    · exact ih (fun u σ h => hl u σ (List.mem_append_left _ h)) _ (Multiset.mem_coe.1 hg')
    · have he := Multiset.mem_singleton.1 hg'; subst g; simp [spRoute,frFact]
  | @step T T' tl nl L ri u σ acts h0 hr hv he hs ha hc ih =>
    intro hl g hg
    have hp := ih (fun u σ h => hl u σ (List.mem_append_left _ h))
    rcases hs.mem_succ hg with hh | hh
    · exact hp _ hh
    · obtain ⟨a,ha,heq⟩ := he.2.2.2.mem hh
      apply spRoute_transfer heq.symm
      apply spRoute_local h (hl u σ (by simp)) _ _ ha
      intro b hb
      obtain ⟨d,hd,_,heqd⟩ := asPremOf hs he hb
      exact spRoute_transfer heqd.symm (hp _ hd)

theorem spTrace_log_step : ∀ {S tr ns log j f}, AJRun S tr ns log → asAt tr j f → ∃ (T T' : List Fact) (tl : List (List Fact)) (nl : List Term) (L : ajLog) (ri u : Rule) (σ : Subst) (acts : List Fact), AJRun T tl nl L ∧ LStep thy.equations thy.sig thy.protocol T ri T' ∧ u ∈ thy.protocol ∧ σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (u.subst σ) ∧ ri.acts = ↑acts ∧ j = tl.length ∧ (∃ g ∈ (u.subst σ).acts, asFE f g) ∧ (∀ i g, asAt (tl ++ [acts]) i g → asAt tr i g) ∧ (∀ v τ, ajHas L v τ → ajHas log v τ) ∧ ajHas log u σ := by
  intro S tr ns log j f h
  induction h with
  | nil => intro hh; exact (Nat.not_lt_zero _ (asAt_lt hh)).elim
  | @new T T' tl nl L n h hn hs ih =>
    intro hh; rcases asAt_append.1 hh with hh | ⟨_,g,hg,_⟩
    · obtain ⟨A,B,ts,ns,L',ri,u,σ,acts,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := ih hh
      exact ⟨A,B,ts,ns,L',ri,u,σ,acts,h0,h1,h2,h3,h4,h5,h6,h7,fun i g h => asAt_append.2 (.inl (h8 i g h)),fun v τ h => List.mem_append_left _ (h9 v τ h),List.mem_append_left _ h10⟩
    · simp at hg
  | @step T T' tl nl L ri u σ acts h hr hv he hs ha hc ih =>
    intro hh; rcases asAt_append.1 hh with hh | ⟨hj,g,hg,hq⟩
    · obtain ⟨A,B,ts,ns,L',ri',u',σ',acts',h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := ih hh
      exact ⟨A,B,ts,ns,L',ri',u',σ',acts',h0,h1,h2,h3,h4,h5,h6,h7,fun i g h => asAt_append.2 (.inl (h8 i g h)),fun v τ h => List.mem_append_left _ (h9 v τ h),List.mem_append_left _ h10⟩
    · have hg' : g ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hg
      obtain ⟨b,hb,hbq⟩ := he.2.2.1.mem hg'
      exact ⟨T,T',tl,nl,L,ri,u,σ,acts,h,hs,hr,hv,he,ha,hj,⟨b,hb,hq.trans hbq⟩,fun _ _ h => h,fun _ _ h => List.mem_append_left _ h,by simp⟩

theorem sdSubmission_fr : ∀ {u : Rule} {σ : Subst} {g : Fact}, u ∈ thy.protocol → g ∈ (u.subst σ).concs → g.symbol.name = "Submission" → g.args[1]? = some (asFr σ "id") ∧ frFact (asFr σ "id") ∈ (u.subst σ).prems := by
  intro r σ g hr hg hn
  rw [Theory.mem_allRules] at hr
  rcases hr with hr | rfl | rfl | rfl | rfl | ⟨s,_,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp_all [Rule.subst,Fact.subst,frFact,Multiset.mem_coe,rule_APKE_MessageSpaceAdversary,rule_APKE_OutsiderAuth1,rule_PKE_MessageSpaceAdversary,rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_Register_Newsroom_Key,rule_Reveal_Newsroom_Key,rule_Register_Source_Passphrase,rule_Reveal_Source_Passphrase,rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Journalist_Enrollment,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE,rule_Journalist_Register_Ephemeral_Key,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_EAPKE,rule_Source_Send,rule_Source_Query,rule_Source_ChallengeResponse,rule_Source_Recv,rule_Journalist_Query,rule_Journalist_ChallengeResponse,rule_Journalist_Recv,rule_Journalist_Send,rule_ServerChallenge,rule_ServerChallengeSuccess,rule_AdversarySubmit,rule_SubmissionAccess]
    all_goals (try exact ⟨rfl,rfl⟩); (try rfl)
    all_goals rcases hg with hh | hh | hh | hh | hh | hh | hh <;> (try subst g) <;> first | (solve | simp at hn) | (solve | simp [asFr]) | exact ⟨rfl,rfl⟩
  all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,Fact.subst,kFact] at hg
  all_goals subst g; simp at hn

theorem sdPair_data : ∀ {nr f r c a b d e}, sdEqData nr f r c (wPair a b) (wPair d e) → sdEqData nr f r c a d ∧ sdEqData nr f r c b e := by
  intro nr f r c a b d e h
  let A : sdData := sdEval nr f r c a
  let B : sdData := sdEval nr f r c b
  let D : sdData := sdEval nr f r c d
  let E : sdData := sdEval nr f r c e
  change sdPack 0 1 A B = sdPack 0 1 D E at h
  have h0 := congrArg (fun v => sdGet v 0) h
  have h1 := congrArg (fun v => sdGet v 1) h
  change sdGet (sdPack 0 1 A B) 0 = sdGet (sdPack 0 1 D E) 0 at h0
  change sdGet (sdPack 0 1 A B) 1 = sdGet (sdPack 0 1 D E) 1 at h1
  rw [sdGet_pack_left 0 1 A B (by decide) (by decide),sdGet_pack_left 0 1 D E (by decide) (by decide)] at h0
  rw [sdGet_pack_right 0 1 A B (by decide) (by decide),sdGet_pack_right 0 1 D E (by decide) (by decide)] at h1
  exact ⟨h0,h1⟩

theorem spMsg_guard_other : ∀ {S tr ns L σ u τ m}, AJRun S tr ns L → ajHas L rule_Source_Send σ → asFr σ "msg" = wN m → ajHas L u τ → (u = rule_Source_Send → τ ≠ σ) → ssGuard m m u τ := by
  intro S tr ns L σ u τ m h hs hm hu hne
  have hfr : ∀ n, ajFr n u τ → ssSafe m m (wN n) := by
    intro n hn
    apply ssSafe_fresh.2
    have nh : n ≠ m := by
      rintro rfl
      obtain ⟨e,e'⟩ := ssOwner_msg h hs hm hu hn
      exact hne e e'
    exact ⟨nh,nh⟩
  have hv := (ajLog_fact h u τ hu).1
  refine ⟨fun n hn => .inl (hfr n hn),?_,?_,?_⟩
  · intro he; subst u
    obtain ⟨η,hη,hvη,hkey⟩ := ssReveal_keys_origin h hu
    by_cases e : asFr τ "j_eapke_sk" = wN m
    · have h1 := ajFresh_val_eq hvη (e ▸ hkey.symm)
      have h2 : ajFr m ssEReg η := by unfold ajFr; rw [← h1]; simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]
      have hh := congrArg Rule.name (ssOwner_msg h hs hm hη h2).1
      simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,rule_Source_Send] at hh
    · exact ssSafe_consts.2.1 hv e e
  · intro he; subst u
    obtain ⟨n,hn⟩ := (msrVal_const hv (v := ⟨"x",.fresh⟩)).1 rfl
    change asFr τ "x" = wN n at hn
    rw [hn]; apply hfr; unfold ajFr; rw [← hn]
    simp [rule_Source_Send,Fact.subst,frFact]
  · intro he; subst u
    obtain ⟨n,hn⟩ := (msrVal_const hv (v := ⟨"j_epke_sk",.fresh⟩)).1 rfl
    change asFr τ "j_epke_sk" = wN n at hn
    rw [hn]; apply hfr; unfold ajFr; rw [← hn]
    simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]

theorem spCertified_log : ∀ {S tr ns log j id a b c d e m}, AJRun S tr ns log → thy.Admissible (Trace.ofLists tr) → asAt tr j (asSub id a b c d e m) → ¬ asBefore tr j (ajRevN e) → (∀ p : Dom thy.sig .msg, ¬asBefore tr j (ajRevJ e p.1)) → ∃ σ δ, ajHas log rule_Source_Send σ ∧ ajHas log ajJE δ ∧ weq id (asFr σ "id") ∧ weq e (asPub σ "NR") ∧ weq m (asFr σ "msg") ∧ weq d (wG (asV σ "k")) ∧ weq (wG (asV σ "k")) (wG (ajJF δ)) := by
  intro S tr ns log j id a b c d e m h had ht hn hJ
  obtain ⟨T,T',tl,nl,L,ri,u,σ,acts,h0,h1,h2,h3,h4,h5,h6,⟨g,hg,he⟩,hext,hL,hσ⟩ := spTrace_log_step h ht
  obtain ⟨rfl,rfl⟩ := ssOrigin_send h2 hg (congrArg FactSymbol.name he.1.symm)
  have hargs := he.2
  change asRC [id,a,b,c,d,e,m] [asFr σ "id",wG (asV σ "s_fetching_sk"),wPk (asV σ "s_apke_sk"),asV σ "j_eapke_pk",wG (asV σ "k"),asPub σ "NR",asFr σ "msg"] at hargs
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
  subst j
  have heq := hargs.2.2.2.2.2.1
  have lift {f g : Fact} (hf : asExists tl f) (he : asFE g f) : asBefore tr tl.length g := by
    obtain ⟨i,hi,hi'⟩ := ajBefore_ext hext hf
    exact ⟨i,hi,asAt_eq hi' he⟩
  have hf1 : ¬ asExists tl (ajRevN (asPub σ "NR")) := fun h => hn (lift h ⟨rfl,.cons heq .nil⟩)
  have hf2 (p : Dom thy.sig .msg) : ¬ asExists tl (ajRevJ (asPub σ "NR") p.1) := fun h => hJ p (lift h ⟨rfl,.cons heq (.cons (.refl _) .nil)⟩)
  obtain ⟨δ,η,hδ,hη,hvδ,hvη,hG,hPk⟩ := ssCertified h0 h1 h3 had h4 h5 hext hf1 hf2
  exact ⟨σ,δ,hσ,hL _ _ hδ,hargs.1,heq,hargs.2.2.2.2.2.2,hargs.2.2.2.2.1,hG⟩

theorem sdLocal_md : ∀ nr f r c u σ, σ.valuation thy.sig → u ∈ MD.MDRules thy.sig → sdGuard nr f r c u σ → sdLocal2 nr f r c u σ := by
  intro nr f r c u σ hv hr hg
  simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | ⟨a,ha,rfl⟩
  · intro hp; simpa [MD.out,MD.x,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst,kFact] using hp
  · intro hp; simpa [MD.inn,MD.x,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst,kFact] using hp
  · intro hp
    have h := sdGuard_fresh hg (z := toString "x." ++ Nat.repr 0) (by simp [MD.fresh,MD.x,Fact.subst,frFact]) (fun _ => by decide) (by intro he; have hh := congrArg Rule.name he; simp [MD.fresh,rule_ServerChallenge] at hh)
    simpa [MD.fresh,MD.x,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst,kFact] using h
  · intro hp
    simpa [MD.pub,MD.x,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst,kFact] using (sdPublic_ctor nr f r c).2.2.2 σ (toString "x." ++ Nat.repr 0) hv
  · exact sdLocal_md_fn _ _ _ _ _ _ ha

theorem spRoute_prem_gen : ∀ {S tr ns L T tl nl R u σ g}, AJRun S tr ns L → AJRun T tl nl R → (∀ v τ, ajHas R v τ → ajHas L v τ) → ajHas R u σ → g ∈ (u.subst σ).prems → spRoute L tr g := by
  intro S tr ns L T tl nl R u σ g h h' 
  induction h' with
  | nil => simp
  | @new T T' tl nl R n h0 hn hs ih =>
    intro he hl
    simp only [List.mem_append,List.mem_singleton,Option.some_ne_none,or_false] at hl
    exact ih (fun v τ h => he v τ (List.mem_append_left _ h)) hl
  | @step T T' tl nl R ri v τ acts h0 hr hv he hs ha hn ih =>
    intro hx hl hg
    simp only [List.mem_append,List.mem_singleton,Option.some.injEq,Prod.mk.injEq] at hl
    rcases hl with hl | ⟨rfl,rfl⟩
    · exact ih (fun v τ h => hx v τ (List.mem_append_left _ h)) hl hg
    · obtain ⟨b,hb,_,heq⟩ := asPremOf hs he hg
      exact spRoute_transfer heq.symm (spRoute_run h h0 (fun v τ h => hx v τ (List.mem_append_left _ h)) _ hb)

theorem sdChallenge_origin_send : ∀ {S tr ns L σ τ n}, AJRun S tr ns L → ajHas L rule_Source_Send σ → asFr σ "id" = wN n → ajHas L rule_ServerChallenge τ → weq (asFr τ "id") (wN n) → asFE (sdChallengeSub τ) (sdSendSub σ) := by
  intro S tr ns L σ τ n h hσ hn hτ hid
  have hm : sdChallengeSub τ ∈ (rule_ServerChallenge.subst τ).prems := by simp [rule_ServerChallenge,Fact.subst,wF,msrPair]
  obtain ⟨u,ρ,hρ,hu,hv,g,hg,hq⟩ := ajLog_prem_origin h hτ _ hm (by simp [wF])
  obtain ⟨h1,h2⟩ := sdSubmission_fr hu hg (congrArg FactSymbol.name hq.1.symm)
  obtain ⟨a,ha,he⟩ := spEq_get hq.2 (i := 1) (t := asFr τ "id") rfl
  have ha' : a = asFr ρ "id" := Option.some.inj (ha.symm.trans h1)
  subst a
  have hrn := ajFresh_val_eq hv (he.symm.trans hid)
  change frFact (asFr ρ "id") ∈ (u.subst ρ).prems at h2
  rw [hrn] at h2
  have hm' : ajFr n rule_Source_Send σ := by unfold ajFr; rw [← hn]; simp [rule_Source_Send,Fact.subst,frFact]
  obtain ⟨rfl,rfl⟩ := ajLog_unique h n u ρ rule_Source_Send σ hρ h2 hσ hm'
  have hname := congrArg FactSymbol.name hq.1.symm
  simp only [rule_Source_Send,Rule.subst_concs,Multiset.map_coe,Multiset.mem_coe,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact hq
  all_goals simp [sdChallengeSub,wF,Fact.subst] at hname

theorem sdLocal_sends : ∀ nr f r c u σ, σ.valuation thy.sig → sdGuard nr f r c u σ → u ∈ [rule_Source_Send,rule_Journalist_Send] → sdLocal2 nr f r c u σ := by
  intro nr f r c u σ hv hg hu hp
  obtain ⟨hpair,hexp,hsenc,hkdf,hap⟩ := sdSafe_shapes nr f r c
  obtain ⟨hpk,hsign,hpe,hpub⟩ := sdPublic_ctor nr f r c
  have hp' := sdSafe_pub nr f r c
  have hnr := hpub σ "NR" hv
  have hh (z : String) : frFact (asFr σ z) ∈ (u.subst σ).prems → (u = ajJE → z ≠ "j_fetching_sk") → u.name ≠ "ServerChallenge" → sdS nr f r c (asFr σ z) := fun hp hz hn => sdGuard_fresh hg hp hz (fun e => hn (congrArg Rule.name e))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl
  · have hx := hh "x" (by simp [rule_Source_Send,Fact.subst,frFact]) (fun _ => by decide) (by decide)
    have hm := hh "msg" (by simp [rule_Source_Send,Fact.subst,frFact]) (fun _ => by decide) (by decide)
    simp [rule_Source_Send,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
    have hG := (hpair _ _ |>.1 (hpair _ _ |>.1 hp.2).2).1
    have hSf := hexp (wP "g") (asV σ "s_fetching_sk") (hp' "g") hp.1.1
    have ht := (hpair _ _).2 ⟨hp' "submission",(hpair _ _).2 ⟨hSf,(hpair _ _).2 ⟨hpk (asV σ "s_pke_sk"),hm⟩⟩⟩
    have hk := (hpair _ _).2 ⟨hp' "pk",hpk (asV σ "s_apke_sk")⟩
    refine ⟨(hpair _ _).2 ⟨hap _ _ _ _ _ ht hnr,(hpair _ _).2 ⟨(hpe _ _).2 hk,(hpair _ _).2 ⟨hexp _ _ hG hx,hexp _ _ (hp' "g") hx⟩⟩⟩,ht,hk⟩
  · have hx := hh "x" (by simp [rule_Journalist_Send,Fact.subst,frFact]) (fun _ => by decide) (by decide)
    have hm := hh "msg" (by simp [rule_Journalist_Send,Fact.subst,frFact]) (fun _ => by decide) (by decide)
    simp [rule_Journalist_Send,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
    have ht := (hpair _ _).2 ⟨hp' "submission",hm⟩
    have hk := (hpair _ _).2 ⟨hp' "pk",hpk (asFr σ "j_apke_sk")⟩
    exact ⟨(hpair _ _).2 ⟨hap _ _ _ _ _ ht hnr,(hpair _ _).2 ⟨(hpe _ _).2 hk,(hpair _ _).2 ⟨hexp _ _ hp.1 hx,hexp _ _ (hp' "g") hx⟩⟩⟩,ht,hk⟩

def sdGuardV (nr f r c : String) (u : Rule) (σ : Subst) : Prop :=
  (∀ z, frFact (.var ⟨z,.fresh⟩) ∈ u.prems → sdSafeTerm nr f r c (asFr σ z) ∨ (u = ajJE ∧ z = "j_fetching_sk") ∨ (u = rule_ServerChallenge ∧ (z = "r" ∨ z = "chall"))) ∧
  (u = rule_ServerChallenge → ((sdSafeTerm nr f r c (asFr σ "r") ∧ sdSafeTerm nr f r c (asFr σ "chall")) ∨ sdChallengeGuard nr f r c σ)) ∧
  (u = rule_Reveal_Journalist_Fetching → sdSafeTerm nr f r c (ajJF σ)) ∧ (u = rule_ServerCompromise → ¬weq (asPub σ "Server") (wP nr)) ∧ u ≠ rule_PQAttacker
abbrev sdChInV (σ : Subst) := wF "Server_In" [asFr σ "sess",asPub σ "NR",asFr σ "chall"]

theorem sdChallenge_bits : ∀ {σ τ nr f r c x}, asFE (sdChallengeSub τ) (sdSendSub σ) → weq (wG (asV σ "k")) (wG (wN f)) → asFr σ "x" = wN x → sdEqData nr f r c (wG (asV τ "k1")) (wG (wN x)) ∧ sdEqData nr f r c (wG (asV τ "k2")) (wExp (wG (wN f)) (wN x)) := by
  intro σ τ nr f r c x h hG hx
  have ht := h.2
  simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at ht
  have hpair := sdPair_data (sdEqData_of_eq (nr := nr) (f := f) (r := r) (c := c) ht.2.2)
  have hlast := sdPair_data (sdPair_data hpair.2).2
  refine ⟨?_,?_⟩
  · simpa only [hx] using hlast.2
  · let A : sdData := sdEval nr f r c (wG (asV σ "k"))
    let B : sdData := sdEval nr f r c (wG (wN f))
    have he : A = B := sdEqData_of_eq hG
    have t := hlast.1
    change sdEval nr f r c (wG (asV τ "k2")) = sdShift A (sdEval nr f r c (asFr σ "x")) at t
    change sdEval nr f r c (wG (asV τ "k2")) = sdShift B (sdEval nr f r c (wN x))
    rw [he,hx] at t; exact t

theorem sdLocal_enroll_direct : ∀ nr f r c σ, f ≠ r → σ.valuation thy.sig → sdS nr f r c (ajJG σ) → sdS nr f r c (ajJA σ) → sdLocal2 nr f r c ajJE σ := by
  intro nr f r c σ hfr hv hg ha hp
  obtain ⟨hpair,hexp,hsenc,hkdf,hap⟩ := sdSafe_shapes nr f r c
  obtain ⟨hpk,hsign,hpe,hpub⟩ := sdPublic_ctor nr f r c
  obtain ⟨a,ha'⟩ := (msrVal_const hv (v := ⟨"j_fetching_sk",.fresh⟩)).1 rfl
  have hG : sdS nr f r c (wG (ajJF σ)) := by
    change ajJF σ = wN a at ha'
    rw [ha']; exact sdSafe_G_fresh nr f r c a (fun hh => hfr (hh.1.symm.trans hh.2))
  simp [ajJE,rule_Journalist_Enrollment,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  refine ⟨?_,hg,ha⟩
  apply (hpair _ _).2
  refine ⟨hpk _,(hpair _ _).2 ⟨hG,(hpair _ _).2 ⟨hpk _,(hpair _ _).2 ⟨hsign _ _,hsign _ _⟩⟩⟩⟩

theorem sdLocal_key_misc : ∀ nr f r c u σ, σ.valuation thy.sig → sdGuard nr f r c u σ → u ∈ [ssEReg,ajNL,asReg] → sdLocal2 nr f r c u σ := by
  intro nr f r c u σ hv hg hu hp
  obtain ⟨hpair,hexp,hsenc,hkdf,hap⟩ := sdSafe_shapes nr f r c
  obtain ⟨hpk,hsign,hpe,hpub⟩ := sdPublic_ctor nr f r c
  have hp' := sdSafe_pub nr f r c
  have hh (z : String) : frFact (asFr σ z) ∈ (u.subst σ).prems → z ≠ "j_fetching_sk" → u.name ≠ "ServerChallenge" → sdS nr f r c (asFr σ z) := fun hp hz hn => sdGuard_fresh hg hp (fun _ => hz) (fun e => hn (congrArg Rule.name e))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl
  · have he := hh "j_epke_sk" (by simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]) (by decide) (by decide)
    have ha := hh "j_eapke_sk" (by simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]) (by decide) (by decide)
    simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
    exact ⟨(hpair _ _).2 ⟨hpk _,(hpair _ _).2 ⟨hpk _,hsign _ _⟩⟩,he,ha⟩
  · have he := hh "ltk" (by simp [ajNL,rule_Register_Newsroom_Key,Fact.subst,frFact]) (by decide) (by decide)
    simp [ajNL,rule_Register_Newsroom_Key,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
    exact ⟨he,hpk _⟩
  · have he := hh "passphrase" (by simp [asReg,rule_Register_Source_Passphrase,Fact.subst,frFact]) (by decide) (by decide)
    have hk (s : String) := hkdf _ ((hpair _ _).2 ⟨hp' s,he⟩)
    simp [asReg,rule_Register_Source_Passphrase,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
    exact ⟨⟨hk "fetch",hk "pke",hk "apke"⟩,he,(hpair _ _).2 ⟨hexp _ _ (hp' "g") (hk "fetch"),(hpair _ _).2 ⟨hpk _,hpk _⟩⟩⟩

theorem spReply_route : ∀ {S tr ns L u σ}, AJRun S tr ns L → ajHas L u σ → u ∈ [rule_Source_ChallengeResponse,rule_Journalist_ChallengeResponse] → spQuery L (asFr σ "sess") := by
  intro S tr ns L u σ h hl hu
  have hp {g} := spRoute_prem_gen h h (fun _ _ h => h) hl (g := g)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl
  · have hq := hp (g := wF "SourceQueried" [asPub σ "S",asPub σ "NR",asFr σ "sess",asV σ "s_fetching_sk"]) (by simp [rule_Source_ChallengeResponse,Fact.subst,wF])
    simpa [spRoute,wF] using hq
  · have hq := hp (g := wF "JournalistQueried" [asPub σ "J",asPub σ "NR",asFr σ "sess"]) (by simp [rule_Journalist_ChallengeResponse,Fact.subst,wF])
    simpa [spRoute,wF] using hq

theorem sdSuccess_route : ∀ {S tr ns L σ}, AJRun S tr ns L → ajHas L rule_ServerChallengeSuccess σ → spQuery L (asFr σ "sess") ∨ asExists tr (kFact (asFr σ "chall")) := by
  intro S tr ns L σ h hl
  have hp := spRoute_prem_gen h h (fun _ _ h => h) hl (g := sdChInV σ) (by simp [rule_ServerChallengeSuccess,Fact.subst,wF])
  simpa [spRoute,wF] using hp

theorem sdRole_cross : ∀ {S tr ns L n u σ v τ}, AJRun S tr ns L → ajHas L u σ → ajFr n u σ → ajHas L v τ → (u ≠ v ∨ σ ≠ τ) → ¬ ajFr n v τ := by
  intro S tr ns L n u σ v τ h hu hf hv hd hq
  obtain ⟨h1,h2⟩ := ajLog_unique h n u σ v τ hu hf hv hq
  exact hd.elim (fun hh => hh h1) (fun hh => hh h2)

theorem sdChallenge_local_direct : ∀ nr f r c σ, ((sdS nr f r c (asFr σ "r") ∧ sdS nr f r c (asFr σ "chall")) ∨ sdChallengeGuard nr f r c σ) → sdLocal2 nr f r c rule_ServerChallenge σ := by
  intro nr f r c σ hg hp
  have hs := (sdSafe_shapes nr f r c).1
  have ha := (sdSafe_shapes nr f r c).2.1
  have he := (sdSafe_shapes nr f r c).2.2.1
  simp [rule_ServerChallenge,sdMark2,sdMark,sdPrivateClient,sdFields,ssFields,asFields,asSel,Fact.subst] at hp ⊢
  have hh := hs _ _ |>.1 hp.2
  have hh' := hs _ _ |>.1 hh.2
  have h1 := (hs _ _ |>.1 hh'.2).2
  refine ⟨?_,hh.1,hh'.1⟩
  rcases hg with ⟨h2,h3⟩ | h
  · exact (hs _ _).2 ⟨ha _ _ h1 h2,he _ _ h3⟩
  · exact h

theorem sdReveal_fetch_origin : ∀ {S tr ns L σ}, AJRun S tr ns L → ajHas L rule_Reveal_Journalist_Fetching σ → ∃ τ, ajHas L ajJE τ ∧ τ.valuation thy.sig ∧ weq (ajJF σ) (ajJF τ) := by
  intro S tr ns L σ h hl
  have hm : ajRevFIn σ ∈ (rule_Reveal_Journalist_Fetching.subst σ).prems := by simp [rule_Reveal_Journalist_Fetching,Fact.subst,wF]
  obtain ⟨u,τ,hτ,hv,hx⟩ := ajKey_log h hl hm (by simp [ajKeyNames,ajKeySpecs,wF])
  rcases hx with ⟨_,he | he⟩ | ⟨_,he⟩ | ⟨e,he | he | he⟩ | ⟨_,he⟩
  all_goals try (have h := congrArg FactSymbol.name he.1; simp [wF] at h)
  subst u
  have hh := he.2
  change asRC [asPub σ "A",ajJF σ] [asPub τ "J",ajJF τ] at hh
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hh
  exact ⟨τ,hτ,hv,hh.2⟩

theorem spLift_check : ∀ m L id nr u σ, ssLocal m m u σ → ssGuard m m u σ → (∀ g ∈ u.prems, g.symbol.name ∉ spChannel ∧ g.symbol.name ≠ "Submission" ∧ g.symbol.name ≠ "Challenged" ∧ g.symbol.name ≠ "ActiveCompromise" ∧ g.symbol.name ≠ "PassiveCompromise") → (∀ g ∈ u.concs, g.symbol.name ≠ "ActiveCompromise" ∧ g.symbol.name ≠ "PassiveCompromise") → spLocal m L id nr u σ := by
  intro m L id nr u σ hl hg hp hc
  apply spLift_local _ _ _ _ _ _ hl hg
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.1 hf
    exact hp a ha
  · intro f hf
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.1 hf
    exact hc a ha

theorem sdLocal_protocol : ∀ nr f r c u σ, f ≠ r → u ∈ thy.protocol → σ.valuation thy.sig → sdGuard nr f r c u σ → sdLocal2 nr f r c u σ := by
  intro nr f r c u σ hfr hr hv hg
  have hT u : u ∈ [rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_SubmissionAccess,rule_AdversarySubmit,rule_PKE_MessageSpaceAdversary,rule_APKE_MessageSpaceAdversary,rule_Reveal_Journalist_EAPKE,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_APKE,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Newsroom_Key,rule_Reveal_Source_APKE,rule_Reveal_Source_PKE,rule_Reveal_Source_Fetching,rule_Reveal_Source_Passphrase,rule_Reveal_Journalist_Fetching,rule_Source_Query,rule_Journalist_Query,rule_Source_Recv] → sdGuard nr f r c u σ → sdLocal2 nr f r c u σ := fun h h' => sdTransport_loc _ _ _ _ _ _ hv h' h
  rcases hr with hr | hr
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (apply hT _ _ hg; simp; done) | exact (sdLocal_outsider_recv _ _ _ _ _ hv).1 | exact (sdLocal_outsider_recv _ _ _ _ _ hv).2.1 | exact (sdLocal_outsider_recv _ _ _ _ _ hv).2.2 | (apply sdLocal_key_misc _ _ _ _ _ _ hv hg; simp; done) | (apply sdLocal_sends _ _ _ _ _ _ hv hg; simp; done) | (apply sdLocal_reply _ _ _ _ _ _ hv; simp; done) | exact sdChallenge_local_direct _ _ _ _ _ (hg.2.1 rfl) | skip
    have h1 : sdS nr f r c (ajJG σ) := sdGuard_fresh hg (by simp [ajJE,rule_Journalist_Enrollment,Fact.subst,frFact]) (fun _ => by decide) (by intro he; have hh := congrArg Rule.name he; simp [ajJE,rule_Journalist_Enrollment,rule_ServerChallenge] at hh)
    have h2 : sdS nr f r c (ajJA σ) := sdGuard_fresh hg (by simp [ajJE,rule_Journalist_Enrollment,Fact.subst,frFact]) (fun _ => by decide) (by intro he; have hh := congrArg Rule.name he; simp [ajJE,rule_Journalist_Enrollment,rule_ServerChallenge] at hh)
    exact sdLocal_enroll_direct _ _ _ _ _ hfr hv h1 h2
  · exact sdLocal_md _ _ _ _ _ _ hv hr hg

theorem sdRoles_ne : ∀ {S tr ns L u σ v τ a b}, AJRun S tr ns L → ajHas L u σ → ajHas L v τ → ajFr a u σ → ajFr b v τ → u.name ≠ v.name → a ≠ b := by
  intro S tr ns L u σ v τ a b h hu hv ha hb hne hab
  subst b
  exact sdRole_cross h hu ha hv (.inl fun he => hne (congrArg Rule.name he)) hb

theorem sdSafe_from_no_fresh : ∀ {nr f r c u σ}, σ.valuation thy.sig → (¬ajFr f u σ) → (¬ajFr r u σ) → (¬ajFr c u σ) → ∀ z, frFact (asFr σ z) ∈ (u.subst σ).prems → sdS nr f r c (asFr σ z) := by
  intro nr f r c u σ hv hf hr hc z hz
  apply sdFresh_var_safe hv <;> intro he
  all_goals rw [he] at hz
  · exact hf hz
  · exact hr hz
  · exact hc hz

theorem sdReveal_safe : ∀ {S tr ns L nr f r c δ τ σ}, AJRun S tr ns L → ajHas L ajJE δ → ajHas L rule_ServerChallenge τ → ajJF δ = wN f → asFr τ "r" = wN r → asFr τ "chall" = wN c → (¬asExists tr (sdRevF (wG (wN f)))) → ajHas L rule_Reveal_Journalist_Fetching σ → sdS nr f r c (ajJF σ) := by
  intro S tr ns L nr f r c δ τ σ h hd ht hf hr hc hnr hs
  obtain ⟨η,hη,hvη,he⟩ := sdReveal_fetch_origin h hs
  have hv := (ajLog_fact h _ _ hs).1
  have ne (k : String) (hk : ajFr k rule_ServerChallenge τ) : ajJF σ ≠ wN k := by
    intro hq
    have e := ajFresh_val_eq hvη (hq ▸ he.symm)
    have he' : ajFr k ajJE η := by unfold ajFr; rw [← e]; simp [ajJE,rule_Journalist_Enrollment,Fact.subst,frFact]
    exact sdRole_cross h ht hk hη (.inl (fun hh => (by decide : rule_ServerChallenge.name ≠ ajJE.name) (congrArg Rule.name hh))) he'
  apply sdFresh_var_safe hv
  · intro heq; apply hnr
    have ha := (ajLog_fact h _ _ hs).2 (sdRevF (wG (ajJF σ))) (by simp [rule_Reveal_Journalist_Fetching,Fact.subst,wF])
    simpa only [heq] using ha
  · exact ne r (by unfold ajFr; rw [← hr]; simp [rule_ServerChallenge,Fact.subst,frFact])
  · exact ne c (by unfold ajFr; rw [← hc]; simp [rule_ServerChallenge,Fact.subst,frFact])

theorem sdReveal_safe_prefix : ∀ {S tr ns L T tl nl R nr f r c τ σ}, AJRun S tr ns L → AJRun T tl nl R → (∀ u σ, ajHas R u σ → ajHas L u σ) → ajHas L rule_ServerChallenge τ → asFr τ "r" = wN r → asFr τ "chall" = wN c → (¬asExists tl (sdRevF (wG (wN f)))) → ajHas R rule_Reveal_Journalist_Fetching σ → sdS nr f r c (ajJF σ) := by
  intro S tr ns L T tl nl R nr f r c τ σ h h' hL ht hr hc hnr hs
  obtain ⟨η,hη,hvη,he⟩ := sdReveal_fetch_origin h' hs
  have hv := (ajLog_fact h' _ _ hs).1
  have ne (k : String) (hk : ajFr k rule_ServerChallenge τ) : ajJF σ ≠ wN k := by
    intro hq
    have e := ajFresh_val_eq hvη (hq ▸ he.symm)
    have he' : ajFr k ajJE η := by unfold ajFr; rw [← e]; simp [ajJE,rule_Journalist_Enrollment,Fact.subst,frFact]
    exact sdRole_cross h ht hk (hL _ _ hη) (.inl (fun hh => (by decide : rule_ServerChallenge.name ≠ ajJE.name) (congrArg Rule.name hh))) he'
  apply sdFresh_var_safe hv
  · intro heq; apply hnr
    have ha := (ajLog_fact h' _ _ hs).2 (sdRevF (wG (ajJF σ))) (by simp [rule_Reveal_Journalist_Fetching,Fact.subst,wF])
    simpa only [heq] using ha
  · exact ne r (by unfold ajFr; rw [← hr]; simp [rule_ServerChallenge,Fact.subst,frFact])
  · exact ne c (by unfold ajFr; rw [← hc]; simp [rule_ServerChallenge,Fact.subst,frFact])

theorem sdEnroll_other_safe : ∀ {S tr ns L nr f r c δ τ σ}, AJRun S tr ns L → ajHas L ajJE δ → ajHas L rule_ServerChallenge τ → ajJF δ = wN f → asFr τ "r" = wN r → asFr τ "chall" = wN c → ajHas L ajJE σ → sdS nr f r c (ajJG σ) ∧ sdS nr f r c (ajJA σ) := by
  intro S tr ns L nr f r c δ τ σ h hd ht hf hr hc hs
  have hf' : ajFr f ajJE δ := by unfold ajFr; rw [← hf]; simp [ajJE,rule_Journalist_Enrollment,Fact.subst,frFact]
  have hv := (ajLog_fact h _ _ hs).1
  have hsafe (z : String) (hp : frFact (asFr σ z) ∈ (ajJE.subst σ).prems) (hne : σ = δ → asFr σ z ≠ wN f) : sdS nr f r c (asFr σ z) := by
    apply sdFresh_var_safe hv
    · intro he
      have hu : ajFr f ajJE σ := by unfold ajFr; rw [← he]; exact hp
      exact hne (ajLog_unique h f ajJE σ ajJE δ hs hu hd hf').2 he
    · intro he
      have hu : ajFr r ajJE σ := by unfold ajFr; rw [← he]; exact hp
      have hr' : ajFr r rule_ServerChallenge τ := by unfold ajFr; rw [← hr]; simp [rule_ServerChallenge,Fact.subst,frFact]
      exact sdRole_cross h ht hr' hs (.inl (fun hh => (by decide : rule_ServerChallenge.name ≠ ajJE.name) (congrArg Rule.name hh))) hu
    · intro he
      have hu : ajFr c ajJE σ := by unfold ajFr; rw [← he]; exact hp
      have hc' : ajFr c rule_ServerChallenge τ := by unfold ajFr; rw [← hc]; simp [rule_ServerChallenge,Fact.subst,frFact]
      exact sdRole_cross h ht hc' hs (.inl (fun hh => (by decide : rule_ServerChallenge.name ≠ ajJE.name) (congrArg Rule.name hh))) hu
  constructor
  · apply hsafe "j_sig_sk" (by simp [ajJE,rule_Journalist_Enrollment,Fact.subst,frFact])
    rintro rfl he
    exact ((ajEnrolled_distinct h hd).1 he).2 hf
  · apply hsafe "j_apke_sk" (by simp [ajJE,rule_Journalist_Enrollment,Fact.subst,frFact])
    rintro rfl he
    exact (ajEnrolled_distinct h hd).2 he hf

theorem spGeneral_local : ∀ {S tr ns L m id nr u σ}, AJRun S tr ns L → ajHas L u σ → ssGuard m m u σ → (u = rule_ServerCompromise → ¬weq (asPub σ "Server") nr) → (u = rule_Snapshot → ¬weq (asPub σ "Server") nr) → (u = rule_ServerChallengeSuccess → spFetchGuard L id nr σ) → spLocal m L id nr u σ := by
  intro S tr ns L m id nr u σ h hl hg hC hR hF
  have hr := ajLog_rule h hl
  have hv := (ajLog_fact h u σ hl).1
  have hs := ssMarked_local m m u σ hr hv
  rcases Theory.mem_allRules.1 hr with hp | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (apply spTransport; simp; done) | (apply spOther_local _ _ _ _ _ _ hv; simp; done) | exact (spComp_local _ _ _ _ _ (hC rfl)).1 | exact (spComp_local _ _ _ _ _ (hR rfl)).2 | exact spServerToAdv_local h hl | exact (spComp_exposure_local _ _ _ _ _).1 | exact (spComp_exposure_local _ _ _ _ _).2 | exact spServerSuccess _ _ _ _ _ (hF rfl) | (apply spReply_local h hl (by simp); apply spReply_route h hl; simp; done) | (apply spServerChallenge; exact ssGuard_fresh hv hg (by decide) (by decide) "chall" (by simp [rule_ServerChallenge,Fact.subst,frFact]); done) | skip
    all_goals apply spLift_check _ _ _ _ _ _ hs hg <;> intro g hg'
    all_goals simp [Multiset.mem_coe,rule_APKE_MessageSpaceAdversary,rule_APKE_OutsiderAuth1,rule_PKE_MessageSpaceAdversary,rule_PQAttackerStart,rule_PQAttacker,rule_Register_Newsroom_Key,rule_Reveal_Newsroom_Key,rule_Register_Source_Passphrase,rule_Reveal_Source_Passphrase,rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Journalist_Enrollment,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE,rule_Journalist_Register_Ephemeral_Key,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_EAPKE,rule_Source_Send,rule_Journalist_Send,rule_AdversarySubmit] at hg'
    all_goals rcases hg' with he | he | he | he | he | he | he | he | he <;> (try subst g) <;> decide
  all_goals apply spLift_check _ _ _ _ _ _ hs hg <;> intro g hg'
  all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,kFact,frFact,Multiset.mem_map,Multiset.mem_coe] at hg'
  all_goals first | (subst g; decide) | (obtain ⟨t,ht,rfl⟩ := hg'; simp [spChannel])

theorem sdServerIn_prem : ∀ {S S' tr ns L ri σ}, AJRun S tr ns L → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_ServerChallengeSuccess.subst σ) → spQuery L (asFr σ "sess") ∨ asExists tr (kFact (asFr σ "chall")) := by
  intro S S' tr ns L ri σ h hs he
  have hm : sdChInV σ ∈ (rule_ServerChallengeSuccess.subst σ).prems := by simp [rule_ServerChallengeSuccess,Fact.subst,wF]
  obtain ⟨g,hg,_,heq⟩ := asPremOf hs he hm
  have hmark := spRoute_run h h (fun _ _ h => h) _ hg
  have hmr := spRoute_transfer heq.symm hmark
  simpa [spRoute,wF] using hmr

theorem spPub_val_eq : ∀ {σ : Subst} {z n}, σ.valuation thy.sig → weq (asPub σ z) (wP n) → asPub σ z = wP n := by
  intro σ z n hv he
  obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨z,.pub⟩)).2 rfl
  change asPub σ z = wP k at hk
  exact hk.trans (congrArg wP (sdPub_eq k n (hk ▸ he)))

theorem sdGuard_run : ∀ {S tr ns L T tl nl R nr f r c δ τ}, AJRun S tr ns L → AJRun T tl nl R → (∀ u σ, ajHas R u σ → ajHas L u σ) → ajHas L ajJE δ → ajHas L rule_ServerChallenge τ → ajJF δ = wN f → asFr τ "r" = wN r → asFr τ "chall" = wN c → sdChallengeGuard nr f r c τ → ¬asExists tl (sdRevF (wG (wN f))) → ¬asExists tl (spCComp (wP nr)) → ajNoPQ tl → ¬asExists tl (kFact (wN c)) := by
  intro S tr ns L T tl nl R nr f r c δ τ h h' hL hδ hτ hf hr hc hch hrev hcomp hpq
  have hf' : ajFr f ajJE δ := by unfold ajFr; rw [← hf]; simp [ajJE,rule_Journalist_Enrollment,Fact.subst,frFact]
  have hr' : ajFr r rule_ServerChallenge τ := by unfold ajFr; rw [← hr]; simp [rule_ServerChallenge,Fact.subst,frFact]
  have hc' : ajFr c rule_ServerChallenge τ := by unfold ajFr; rw [← hc]; simp [rule_ServerChallenge,Fact.subst,frFact]
  have hfr := sdRoles_ne h hδ hτ hf' hr' (by decide)
  refine (sdNoK_of_local2 (nr := nr) (f := f) (r := r) (c := c) h' ?_).2
  intro u σ hu
  have huL := hL _ _ hu
  have hv := (ajLog_fact h' u σ hu).1
  by_cases he : u = ajJE
  · subst u
    obtain ⟨ha,hb⟩ := sdEnroll_other_safe (nr := nr) h hδ hτ hf hr hc huL
    exact sdLocal_enroll_direct _ _ _ _ _ hfr hv ha hb
  have hnf := sdRole_cross h hδ hf' huL (.inl (Ne.symm he))
  by_cases hq : u = rule_ServerChallenge ∧ σ = τ
  · obtain ⟨rfl,rfl⟩ := hq
    exact sdChallenge_local_direct _ _ _ _ _ (.inr hch)
  have hne : rule_ServerChallenge ≠ u ∨ τ ≠ σ := by
    by_cases hh : u = rule_ServerChallenge
    · exact .inr (fun e => hq ⟨hh,e.symm⟩)
    · exact .inl (Ne.symm hh)
  have hnr := sdRole_cross h hτ hr' huL hne
  have hnc := sdRole_cross h hτ hc' huL hne
  have hfresh := sdSafe_from_no_fresh (nr := nr) hv hnf hnr hnc
  apply sdLocal_protocol _ _ _ _ _ _ hfr (ajLog_rule h' hu) hv
  refine ⟨fun z hz => .inl (hfresh z hz),?_,?_,?_,?_⟩
  · intro hh; subst u
    exact .inl ⟨hfresh "r" (by simp [rule_ServerChallenge,Fact.subst,frFact]),hfresh "chall" (by simp [rule_ServerChallenge,Fact.subst,frFact])⟩
  · intro hh; subst u
    exact sdReveal_safe_prefix h h' hL hτ hr hc hrev hu
  · intro hh; subst u
    intro hname
    obtain ⟨i,hi⟩ := (ajLog_fact h' _ _ hu).2 (spCComp (asPub σ "Server")) (by simp [rule_ServerCompromise,Fact.subst,wF])
    exact hcomp ⟨i,asAt_eq hi ⟨rfl,.cons hname.symm .nil⟩⟩
  · intro hh; subst u
    exact ajLog_noPQ h' hpq _ hu

theorem sdChallenge_guard_of_send : ∀ {S tr ns L σ δ τ id nr f r c}, AJRun S tr ns L → ajHas L rule_Source_Send σ → ajHas L ajJE δ → ajHas L rule_ServerChallenge τ → asFr σ "id" = wN id → asPub τ "NR" = wP nr → weq (asFr τ "id") (wN id) → ajJF δ = wN f → asFr τ "r" = wN r → asFr τ "chall" = wN c → weq (wG (asV σ "k")) (wG (wN f)) → sdChallengeGuard nr f r c τ := by
  intro S tr ns L σ δ τ id nr f r c h hs hd ht hi hn hti hf hr hc hG
  have hv := (ajLog_fact h _ _ hs).1
  obtain ⟨x,hx⟩ := (msrVal_const hv (v := ⟨"x",.fresh⟩)).1 rfl
  change asFr σ "x" = wN x at hx
  have hx' : ajFr x rule_Source_Send σ := by unfold ajFr; rw [← hx]; simp [rule_Source_Send,Fact.subst,frFact]
  have hf' : ajFr f ajJE δ := by unfold ajFr; rw [← hf]; simp [ajJE,rule_Journalist_Enrollment,Fact.subst,frFact]
  have hr' : ajFr r rule_ServerChallenge τ := by unfold ajFr; rw [← hr]; simp [rule_ServerChallenge,Fact.subst,frFact]
  have hfr := sdRoles_ne h hd ht hf' hr' (by decide)
  have hxf := sdRoles_ne h hs hd hx' hf' (by decide)
  have hxr := sdRoles_ne h hs ht hx' hr' (by decide)
  obtain ⟨h1,h2⟩ := sdChallenge_bits (nr := nr) (r := r) (c := c) (sdChallenge_origin_send h hs hi ht hti) hG hx
  exact sdSafe_challenge_data hfr hxf hxr hr hc hn h1 h2

theorem sdFetch_chall_prem : ∀ {S S' tr ns log ri σ}, AJRun S tr ns log → LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (rule_ServerChallengeSuccess.subst σ) → ∃ τ, ajHas log rule_ServerChallenge τ ∧ τ.valuation thy.sig ∧ weq (asPub σ "NR") (asPub τ "NR") ∧ weq (asFr σ "id") (asFr τ "id") ∧ weq (asFr σ "chall") (asFr τ "chall") := by
  intro S S' tr ns log ri σ h hs he
  have hm : sdChallengeData σ ∈ (rule_ServerChallengeSuccess.subst σ).prems := by simp [rule_ServerChallengeSuccess,Fact.subst,wF]
  obtain ⟨g,hg,_,heq⟩ := asPremOf hs he hm
  obtain ⟨u,τ,hu,hτ,hv,b,hb,hq⟩ := ajFact_origin h hg (by have hh := congrArg FactSymbol.name heq.1; rw [← hh]; exact (by decide : "Challenged" ≠ "Fr"))
  have h' := heq.trans hq
  obtain ⟨rfl,rfl⟩ := sdOrigin_chall hu hb (congrArg FactSymbol.name h'.1.symm)
  have hargs := h'.2
  change asRC [asPub σ "NR",asFr σ "sess",asFr σ "id",asFr σ "chall",asV σ "ct1",asV σ "ct2"] [asPub τ "NR",asFr τ "sess",asFr τ "id",asFr τ "chall",asV τ "ct1",asV τ "ct2"] at hargs
  simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
  exact ⟨τ,hτ,hv,hargs.1,hargs.2.2.1,hargs.2.2.2.1⟩

theorem spLog_step : ∀ {S tr ns log u σ}, AJRun S tr ns log → ajHas log u σ → ∃ (T T' : List Fact) (tl : List (List Fact)) (nl : List Term) (L : ajLog) (ri : Rule) (acts : List Fact), AJRun T tl nl L ∧ LStep thy.equations thy.sig thy.protocol T ri T' ∧ σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (u.subst σ) ∧ ri.acts = ↑acts ∧ (∀ i g, asAt (tl ++ [acts]) i g → asAt tr i g) ∧ (∀ v τ, ajHas L v τ → ajHas log v τ) := by
  intro S tr ns log u σ h
  induction h with
  | nil => simp
  | @new T T' tl nl L n h hn hs ih =>
    intro hh
    simp only [List.mem_append,List.mem_singleton,Option.some_ne_none,or_false] at hh
    obtain ⟨A,B,ts,ns,L',ri,acts,h0,h1,h2,h3,h4,h5,h6⟩ := ih hh
    exact ⟨A,B,ts,ns,L',ri,acts,h0,h1,h2,h3,h4,fun i g h => asAt_append.2 (.inl (h5 i g h)),fun v τ h => List.mem_append_left _ (h6 v τ h)⟩
  | @step T T' tl nl L ri v τ acts h hr hv he hs ha hc ih =>
    intro hh
    simp only [List.mem_append,List.mem_singleton,Option.some.injEq,Prod.mk.injEq] at hh
    rcases hh with hh | ⟨rfl,rfl⟩
    · obtain ⟨A,B,ts,ns,L',ri',acts',h0,h1,h2,h3,h4,h5,h6⟩ := ih hh
      exact ⟨A,B,ts,ns,L',ri',acts',h0,h1,h2,h3,h4,fun i g h => asAt_append.2 (.inl (h5 i g h)),fun v τ h => List.mem_append_left _ (h6 v τ h)⟩
    · exact ⟨T,T',tl,nl,L,ri,acts,h,hs,hv,he,ha,fun _ _ h => h,fun _ _ h => List.mem_append_left _ h⟩

theorem spFetch_cert_guard : ∀ {S tr ns L σ δ υ id nr f}, AJRun S tr ns L → thy.Admissible (Trace.ofLists tr) → ajHas L rule_Source_Send σ → ajHas L ajJE δ → ajHas L rule_ServerChallengeSuccess υ → asFr σ "id" = wN id → ajJF δ = wN f → weq (wG (asV σ "k")) (wG (wN f)) → (¬asExists tr (spCComp (wP nr))) → (¬ ∃ i l, asAt tr i (wF "Fetched" [wN id]) ∧ asAt tr l (sdRevF (wG (wN f))) ∧ l < i) → spFetchGuard L (wN id) (wP nr) υ := by
  intro S tr ns L σ δ υ id nr f h had hσ hδ hυ hi hf hG hcomp hnf hUid hUnr
  obtain ⟨T,T',tl,nl,R,ri,acts,hpre,hs,hv,he,ha,hext,hL⟩ := spLog_step h hυ
  obtain ⟨τ,hτ,hvτ,hnr,hid,hchall⟩ := sdFetch_chall_prem hpre hs he
  obtain ⟨r,hr⟩ := (msrVal_const hvτ (v := ⟨"r",.fresh⟩)).1 rfl
  obtain ⟨c,hc⟩ := (msrVal_const hvτ (v := ⟨"chall",.fresh⟩)).1 rfl
  change asFr τ "r" = wN r at hr
  change asFr τ "chall" = wN c at hc
  have hτL := hL _ _ hτ
  have hnr' := spPub_val_eq hvτ (hnr.symm.trans hUnr)
  have hch := sdChallenge_guard_of_send h hσ hδ hτL hi hnr' (hid.symm.trans hUid) hf hr hc hG
  have hpreP : asAt tr tl.length wPre := hext _ _ (ajAt_step he ha (by simp [rule_ServerChallengeSuccess,Fact.subst,wA]))
  have hFetched : asAt tr tl.length (wF "Fetched" [wN id]) := by
    have h0 := hext _ _ (ajAt_step he ha (g := sdFetched υ) (by simp [rule_ServerChallengeSuccess,Fact.subst,wF]))
    exact asAt_eq h0 ⟨rfl,.cons hUid.symm .nil⟩
  have hearly : ¬ asExists tl (sdRevF (wG (wN f))) := by
    rintro ⟨i,hi⟩
    exact hnf ⟨tl.length,i,hFetched,hext _ _ (asAt_append.2 (.inl hi)),asAt_lt hi⟩
  have hcp : ¬ asExists tl (spCComp (wP nr)) := by
    rintro ⟨i,hi⟩
    exact hcomp ⟨i,hext _ _ (asAt_append.2 (.inl hi))⟩
  have hno := sdGuard_run h hpre hL hδ hτL hf hr hc hch hearly hcp (ajNoPQ_prefix had hext hpreP)
  rcases sdServerIn_prem hpre hs he with hq | ⟨i,hk⟩
  · obtain ⟨u,ρ,hρ,hmem,hsess⟩ := hq
    exact ⟨u,ρ,hL _ _ hρ,hmem,hsess⟩
  · exact (hno ⟨i,asAt_eq hk ⟨rfl,.cons ((hchall.trans (.of_eq hc)).symm) .nil⟩⟩).elim

theorem spAccess_raw : ∀ {S tr ns j id a b c d e m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr j (asSub id a b c d e m) → asExists tr (kFact m) → ¬ asBefore tr j (ajRevN e) → (∀ p : Dom thy.sig .msg, ¬ asBefore tr j (ajRevJ e p.1)) → ((∃ i l, asAt tr i (wF "Fetched" [id]) ∧ asAt tr l (wF "Reveal_Journalist_Fetching" [d]) ∧ l < i) ∨ asExists tr (wF "SecureDropInstanceReadAccess" [e]) ∨ asExists tr (wF "SecureDropInstanceCompromise" [e])) := by
  classical
  intro S tr ns j id a b c d e m h had hsub hk hN hJ
  by_contra hn
  obtain ⟨L,hL⟩ := ajRun_log h
  obtain ⟨σ,δ,hσ,hδ,hi,hnr,hm,hd,hG⟩ := spCertified_log hL had hsub hN hJ
  have hv := (ajLog_fact hL _ _ hσ).1
  have hvδ := (ajLog_fact hL _ _ hδ).1
  obtain ⟨n,hnm⟩ := (msrVal_const hv (v := ⟨"msg",.fresh⟩)).1 rfl
  obtain ⟨k,hki⟩ := (msrVal_const hv (v := ⟨"id",.fresh⟩)).1 rfl
  obtain ⟨nr,hr⟩ := (msrVal_const hv (v := ⟨"NR",.pub⟩)).2 rfl
  obtain ⟨f,hf⟩ := (msrVal_const hvδ (v := ⟨"j_fetching_sk",.fresh⟩)).1 rfl
  change asFr σ "msg" = wN n at hnm
  change asFr σ "id" = wN k at hki
  change asPub σ "NR" = wP nr at hr
  change ajJF δ = wN f at hf
  have hId := hi.trans (.of_eq hki)
  have hNR := hnr.trans (.of_eq hr)
  have hD := hd.trans (hG.trans (.of_eq (congrArg wG hf)))
  have hG' := hG.trans (.of_eq (congrArg wG hf))
  have hC : ¬ asExists tr (spCComp (wP nr)) := by
    rintro ⟨i,hi⟩; exact hn (.inr (.inr ⟨i,asAt_eq hi ⟨rfl,.cons hNR .nil⟩⟩))
  have hR : ¬ asExists tr (spRComp (wP nr)) := by
    rintro ⟨i,hi⟩; exact hn (.inr (.inl ⟨i,asAt_eq hi ⟨rfl,.cons hNR .nil⟩⟩))
  have hF : ¬ ∃ i l, asAt tr i (wF "Fetched" [wN k]) ∧ asAt tr l (sdRevF (wG (wN f))) ∧ l < i := by
    rintro ⟨i,l,hi,hl,hlt⟩
    exact hn (.inl ⟨i,l,asAt_eq hi ⟨rfl,.cons hId .nil⟩,asAt_eq hl ⟨rfl,.cons hD .nil⟩,hlt⟩)
  have hx : ssSafe n n (asFr σ "x") := by
    have hcount := ajLog_premcount hL _ _ hσ n
    have hne : asFr σ "x" ≠ wN n := by
      intro hbad
      simp [rule_Source_Send,Fact.subst,frFact,Multiset.count_cons,List.count_cons,hnm,hbad,asFr] at hcount
      omega
    exact ssSafe_consts.2.1 hv hne hne
  have hloc : ∀ u τ, ajHas L u τ → spLocal n L (wN k) (wP nr) u τ := by
    intro u τ hu
    by_cases hmatch : u = rule_Source_Send ∧ τ = σ
    · obtain ⟨rfl,rfl⟩ := hmatch
      exact spSend_local _ _ _ _ _ (.of_eq hki) (.of_eq hr) hx
    · apply spGeneral_local hL hu (spMsg_guard_other hL hσ hnm hu (fun he hτ => hmatch ⟨he,hτ⟩))
      · intro he; subst u; exact (spComp_guards hL hC hR).1 hu
      · intro he; subst u; exact (spComp_guards hL hC hR).2 hu
      · intro he; subst u; exact spFetch_cert_guard hL had hσ hδ hu hki hf hG' hC hF
  obtain ⟨_,hK⟩ := spNoK_of_local hL hloc
  obtain ⟨i,hi⟩ := hk
  exact hK ⟨i,asAt_eq hi ⟨rfl,.cons ((hm.trans (.of_eq hnm)).symm) .nil⟩⟩

abbrev sjSend := rule_Journalist_Send
abbrev sjRecv := rule_Journalist_Recv
abbrev sjInput (σ : Subst) := wF "Journalist_Recv" [asPub σ "J",asV σ "j_eapke_pk",asV σ "s_fetching_pk",asV σ "s_pke_pk",asV σ "s_apke_pk"]
abbrev sjOutput (σ : Subst) := wF "Journalist_Recv" [asPub σ "J",wPk (asJKn σ),wG (asV σ "k"),asV σ "s_pke_pk",asV σ "s_apke_pk"]
abbrev sjRevF (t : Term) := wF "Reveal_Source_Fetching" [t]
abbrev sjRevA (t : Term) := wF "Reveal_Source_APKE" [t]
abbrev sjRevE (t : Term) := wF "Reveal_Journalist_EAPKE" [t]
abbrev sjFetch (t : Term) := wF "Fetched" [t]
abbrev sjSK (n : String) := asSK n "fetch"
abbrev sjSub (σ : Subst) := wF "Submission" [asPub σ "NR",asFr σ "id",wPair (wAE (ajJA σ) (asV σ "s_apke_pk") (wPair (wP "submission") (asFr σ "msg")) (asPub σ "NR") (asV σ "s_fetching_pk")) (wPair (wPE (asV σ "s_pke_pk") (wPair (wP "pk") (wPk (ajJA σ)))) (wPair (wExp (asV σ "s_fetching_pk") (asFr σ "x")) (wG (asFr σ "x"))))] true

theorem sjSource_key_match : ∀ {k l : String}, weq (asSK k) (asSK l) → k = l := by
    intro k l h
    by_contra he
    have h1 : asSafe k (asSeed k) [] (asSK l) := asSafe_sk.2 (.inr (Ne.symm he))
    have h2 : ¬ asSafe k (asSeed k) [] (asSK k) := by rw [asSafe_sk]; simp
    exact h2 ((asSafe_eq h).2 h1)

theorem sjOrigins : ∀ {r : Rule} {σ : Subst} {f : Fact}, r ∈ thy.protocol → (f ∈ (r.subst σ).acts → f.symbol.name = "JournalistSubmission" → r = sjSend ∧ f = ajJAct σ) ∧ (f ∈ (r.subst σ).concs → f.symbol.name = "Journalist_Recv" → r = sjRecv ∧ f = sjOutput σ) := by
    intro r σ f hr
    rcases Theory.mem_allRules.1 hr with hp | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals constructor <;> intro hf hn
      all_goals simp [Rule.subst,Fact.subst,rule_APKE_MessageSpaceAdversary,rule_APKE_OutsiderAuth1,rule_PKE_MessageSpaceAdversary,rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_Register_Newsroom_Key,rule_Reveal_Newsroom_Key,rule_Register_Source_Passphrase,rule_Reveal_Source_Passphrase,rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Journalist_Enrollment,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE,rule_Journalist_Register_Ephemeral_Key,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_EAPKE,rule_Source_Send,rule_Source_Query,rule_Source_ChallengeResponse,rule_Source_Recv,rule_Journalist_Query,rule_Journalist_ChallengeResponse,rule_Journalist_Recv,rule_Journalist_Send,rule_ServerChallenge,rule_ServerChallengeSuccess,rule_AdversarySubmit,rule_SubmissionAccess] at hf
      all_goals rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact ⟨rfl,rfl⟩ | exact False.elim (by simpa using hn)
    all_goals constructor <;> intro hf hn
    all_goals simp [Rule.subst,Fact.subst,MD.inn,MD.out,MD.fresh,MD.pub,MD.fn,kFact,frFact] at hf
    all_goals subst f; exact False.elim (by simpa using hn)

def sjKeyData (d : Bool) (a : sdData) (i : Nat) : Bool :=
  let b := sdGet a 0 0 && sdGet a 1 4
  (i = 4 && d && b) || (i = 6 && (if d then sdGet a 0 7 && sdGet a 1 3 else b))
def sjPKData (d : Bool) (a : sdData) (i : Nat) : Bool := i = 0 && !d && a 6
def sjAModel (d : Bool) (nr p r c : String) : Model where
  V := sdData
  const x := fun i => (i = 0 && (x == .pub "g" || x == .pub (if d then "fetch" else "apke"))) || (i = 4 && x == .fresh p) || (i = 5 && x == .fresh r) || (i = 6 && x == .fresh c) || (i = 7 && d && x == .pub nr)
  fn h xs := match h.name, xs with
    | "mult", [a,b] => fun i => a i ^^ b i
    | "inv", [a] => a
    | "exp", [a,b] => sdShift a b
    | "pair", [a,b] => sdPack 0 1 a b
    | "fst", [a] => sdGet a 0
    | "snd", [a] => sdGet a 1
    | "kdf", [a] => sjKeyData d a
    | "pk", [a] => sjPKData d a
    | "senc", [a,b] => sdPut (if b 6 then 7 else 2) a
    | "sdec", [a,b] => sdGet a (if b 6 then 7 else 2)
    | "APKE_Enc", [_,k,a,b,_] => sdPack (if !d && k 0 then 7 else 3) 4 a b
    | "APKE_Dec_Adversary", [a,k] => sdGet a (if !d && k 6 then 7 else 3)
    | "APKE_AD", [a] => sdGet a 4
    | "PKE_Enc", [_,a] => a
    | "PKE_Dec_Adversary", [a,_] => a
    | _, _ => sdZero
abbrev sjEval (d : Bool) (nr p r c : String) := (sjAModel d nr p r c).eval (fun _ => sdZero)
abbrev sjSafe (d : Bool) (nr p r c : String) (t : Term) := sdSafe (sjEval d nr p r c t)
def sjFields (d : Bool) (s : String) (l : List Term) := if s ∈ (["APKE_MessageSpace","Passphrase","LongTerm_Source_Key"] : List String) ∨ (d = true ∧ s = "NonPQSecKey") then [] else asFields s l
def sjMeta (d : Bool) (nr p r c : String) (t : Term) : Prop := ∀ a b m, weq t (asPt a b m) → sjSafe d nr p r c a
def sjMark (d : Bool) (nr p r c : String) (g : Fact) : Prop :=
  ((d = true ∧ g.symbol.name ∈ sdPrivateClient ∧ ∃ a, g.args[1]? = some a ∧ weq a (wP nr)) ∨ (∀ t ∈ sjFields d g.symbol.name g.args, sjSafe d nr p r c t)) ∧
  (g.symbol.name = "APKE_MessageSpace" → ∀ t ∈ g.args, sjMeta d nr p r c t) ∧
  (d = true → g.symbol.name = "ActiveCompromise" → ∃ a, g.args = [a] ∧ ¬ weq a (wP nr))
abbrev sjLocal (d : Bool) (nr p r c : String) (u : Rule) (σ : Subst) := (∀ g ∈ (u.subst σ).prems, sjMark d nr p r c g) → ∀ g ∈ (u.subst σ).concs, sjMark d nr p r c g
abbrev sjChallengeTerm (σ : Subst) := wPair (wExp (wG (asV σ "k1")) (asFr σ "r")) (msrSenc (asFr σ "chall") (wKdf (wPair (asPub σ "NR") (wExp (wG (asV σ "k2")) (asFr σ "r")))))
def sjGuard (d : Bool) (nr p r c : String) (u : Rule) (σ : Subst) : Prop :=
  (∀ z, frFact (.var ⟨z,.fresh⟩) ∈ u.prems → sjSafe d nr p r c (asFr σ z) ∨ (u = asReg ∧ z = "passphrase") ∨ (u = sjSend ∧ z = "msg") ∨ (u = rule_ServerChallenge ∧ (z = "r" ∨ z = "chall"))) ∧
  (u = sjSend → sjSafe d nr p r c (asFr σ "msg") ∨ (!d && sjEval d nr p r c (asV σ "s_apke_pk") 0) = true) ∧
  (u = rule_ServerChallenge → (sjSafe d nr p r c (asFr σ "r") ∧ sjSafe d nr p r c (asFr σ "chall")) ∨ sjSafe d nr p r c (sjChallengeTerm σ)) ∧
  (u = rule_Reveal_Source_Passphrase → sjSafe d nr p r c (asFr σ "passphrase")) ∧
  (u = rule_Reveal_Source_APKE → sjSafe d nr p r c (asV σ "s_apke_sk")) ∧
  (u = rule_Reveal_Source_Fetching → sjSafe d nr p r c (asV σ "s_fetching_sk")) ∧
  (u = rule_Reveal_Source_PKE → sjSafe d nr p r c (asV σ "s_pke_sk")) ∧
  (u = rule_Source_Send → sjSafe d nr p r c (wG (asV σ "s_fetching_sk"))) ∧
  (u = rule_ServerCompromise → d = true → ¬weq (asPub σ "Server") (wP nr)) ∧
  (u = rule_PQAttacker → d = false)

theorem sjChallenge_origin : ∀ {S tr ns L σ τ n}, AJRun S tr ns L → ajHas L sjSend σ → asFr σ "id" = wN n → ajHas L rule_ServerChallenge τ → weq (asFr τ "id") (wN n) → asFE (sdChallengeSub τ) (sjSub σ) := by
    intro S tr ns L σ τ n h hs hi ht he
    have hpre : sdChallengeSub τ ∈ (rule_ServerChallenge.subst τ).prems := by simp [sdChallengeSub,rule_ServerChallenge,Fact.subst,wF,msrPair]
    obtain ⟨u,δ,hu,hur,hv,g,hg,hfe⟩ := ajLog_prem_origin h ht _ hpre (by simp [sdChallengeSub])
    obtain ⟨hg1,hg2⟩ := sdSubmission_fr hur hg (congrArg FactSymbol.name hfe.1.symm)
    obtain ⟨k,hk,hq⟩ := spEq_get hfe.2 (i := 1) (t := asFr τ "id") rfl
    rw [hg1] at hk; cases hk
    have hd : asFr δ "id" = wN n := ajFresh_val_eq hv (hq.symm.trans he)
    have hj : ajFr n sjSend σ := by unfold ajFr; rw [←hi]; simp [sjSend,rule_Journalist_Send,Fact.subst,frFact]
    have hj' : ajFr n u δ := by unfold ajFr; rw [←hd]; exact hg2
    obtain ⟨rfl,rfl⟩ := ajLog_unique h n u δ sjSend σ hu hj' hs hj
    simp [sjSend,rule_Journalist_Send,Fact.subst] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> first | exact hfe | contradiction

theorem sjModel_sat : ∀ d nr p r c, (sjAModel d nr p r c).Satisfies thy.equations := by
    intro d nr p r c e he ρ
    change Var → sdData at ρ
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply sdGet_pack_left <;> decide
    · apply sdGet_pack_right <;> decide
    · change sdGet (sdPut (if (ρ ⟨"x.2",.msg⟩) 6 then 7 else 2) (ρ ⟨"x.1",.msg⟩)) (if (ρ ⟨"x.2",.msg⟩) 6 then 7 else 2) = ρ ⟨"x.1",.msg⟩
      cases h : (ρ ⟨"x.2",.msg⟩) 6 <;> simp only [h, Bool.false_eq_true, if_false, if_true] <;> rw [sdGet_put _ _ _ (by decide),if_pos rfl]
    · funext i; apply Bool.xor_comm
    · funext i; apply Bool.xor_assoc
    · funext i; apply Bool.xor_false
    · funext i; apply Bool.xor_self
    · apply sdShift_mul
    · apply sdShift_zero <;> rfl
    · change sdShift sdZero (ρ ⟨"x.1",.msg⟩) = sdZero
      funext i; simp [sdShift]
    · rfl
    · change sdGet (sdPack (if !d && sjPKData d (ρ ⟨"skR",.msg⟩) 0 then 7 else 3) 4 (ρ ⟨"m",.msg⟩) (ρ ⟨"ad",.msg⟩)) (if !d && (ρ ⟨"skR",.msg⟩) 6 then 7 else 3) = ρ ⟨"m",.msg⟩
      cases d <;> cases h : (ρ ⟨"skR",.msg⟩) 6 <;> simp [sjPKData,h] <;> apply sdGet_pack_left <;> decide
    · change sdGet (sdPack (if !d && sjPKData d (ρ ⟨"skR",.msg⟩) 0 then 7 else 3) 4 (ρ ⟨"m",.msg⟩) (ρ ⟨"ad",.msg⟩)) 4 = ρ ⟨"ad",.msg⟩
      split <;> apply sdGet_pack_right <;> decide
    · rfl

theorem sjEq_data : ∀ {d nr p r c a b}, weq a b → sjEval d nr p r c a = sjEval d nr p r c b := by
    intro d nr p r c a b h
    exact Model.eval_sound (sjModel_sat d nr p r c) (fun _ => sdZero) h

theorem sjFresh_data : ∀ {d nr p r c n}, n ≠ p → n ≠ r → n ≠ c → sjEval d nr p r c (wN n) = sdZero := by
    intro d nr p r c n hp hr hc
    funext i
    change ((i = 0 && ((Const.fresh n == .pub "g") || (Const.fresh n == .pub (if d then "fetch" else "apke")))) || (i = 4 && (Const.fresh n == .fresh p)) || (i = 5 && (Const.fresh n == .fresh r)) || (i = 6 && (Const.fresh n == .fresh c)) || (i = 7 && d && (Const.fresh n == .pub nr))) = false
    simp [hp,hr,hc]

theorem sjMeta_shape : ∀ {d nr p r c t}, sdSafe (sdGet (sdGet (sjEval d nr p r c t) 1) 0) → sjMeta d nr p r c t := by
    intro d nr p r c t h a b m he
    have he' := sjEq_data (d:=d) (nr:=nr) (p:=p) (r:=r) (c:=c) he
    rw [he'] at h
    let A : sdData := sjEval d nr p r c a
    let B : sdData := sjEval d nr p r c b
    let M : sdData := sjEval d nr p r c m
    let T : sdData := sjEval d nr p r c (wP "submission")
    change sdSafe (sdGet (sdGet (sdPack 0 1 T (sdPack 0 1 A (sdPack 0 1 B M))) 1) 0) at h
    rw [sdGet_pack_right 0 1 T _ (by decide) (by decide), sdGet_pack_left 0 1 A _ (by decide) (by decide)] at h
    exact h

theorem sjPub_safe : ∀ d nr p r c s, sjSafe d nr p r c (wP s) := by
    intro d nr p r c s l j
    let i := sdIndex l (3+j.val)
    have hn : i ≠ 0 ∧ i ≠ 7 := by
      cases l with
      | nil => change 3+j.val ≠ 0 ∧ 3+j.val ≠ 7; omega
      | cons a l => change 8+8*sdIndex l (3+j.val)+a.val ≠ 0 ∧ 8+8*sdIndex l (3+j.val)+a.val ≠ 7; omega
    change ((decide (i = 0) && ((Const.pub s == .pub "g") || (Const.pub s == .pub (if d then "fetch" else "apke")))) || (decide (i = 4) && (Const.pub s == .fresh p)) || (decide (i = 5) && (Const.pub s == .fresh r)) || (decide (i = 6) && (Const.pub s == .fresh c)) || (decide (i = 7) && d && (Const.pub s == .pub nr))) = false
    simp [hn.1,hn.2]

theorem sjSource_shape_log : ∀ {S tr ns L u σ}, AJRun S tr ns L → ajHas L u σ → ajStIn σ ∈ (u.subst σ).prems → ∃ τ p, ajHas L asReg τ ∧ asFr τ "passphrase" = wN p ∧ weq (asV σ "s_fetching_sk") (sjSK p) ∧ weq (asV σ "s_pke_sk") (asSK p "pke") ∧ weq (asV σ "s_apke_sk") (asSK p) := by
    intro S tr ns L u σ h hs hp
    have hmem : (ajStIn σ).symbol.name ∈ ajKeyNames := by change "LongTerm_Source_Key" ∈ ajKeyNames; decide
    obtain ⟨v,τ,hτ,hv,(⟨_,hh | hh⟩ | ⟨rfl,hh⟩ | ⟨_,hh | hh | hh⟩ | ⟨_,hh⟩)⟩ := ajKey_log h hs hp hmem
    all_goals try (exfalso; have hbad := congrArg FactSymbol.name hh.1; simp [wF] at hbad; done)
    obtain ⟨p,hp⟩ := (msrVal_const hv (v := ⟨"passphrase",.fresh⟩)).1 rfl
    change asFr τ "passphrase" = wN p at hp
    have hc := hh.2
    change asRC [asV σ "s_fetching_sk",asV σ "s_pke_sk",asV σ "s_apke_sk"] [wKdf (wPair (wP "fetch") (asFr τ "passphrase")),wKdf (wPair (wP "pke") (asFr τ "passphrase")),wKdf (wPair (wP "apke") (asFr τ "passphrase"))] at hc
    simp only [hp,asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hc
    exact ⟨τ,p,hτ,hp,hc⟩

theorem sjMark_transfer : ∀ {d nr p r c f g}, asFE f g → sjMark d nr p r c f → sjMark d nr p r c g := by
    intro d nr p r c f g he h
    have hn := congrArg FactSymbol.name he.1
    obtain ⟨hm,hmeta,hcomp⟩ := h
    refine ⟨?_,?_,?_⟩
    · rcases hm with ⟨hd,hs,a,ha,heq⟩ | hm
      · obtain ⟨b,hb,hq⟩ := spEq_get he.2 ha
        exact .inl ⟨hd,hn ▸ hs,b,hb,hq.symm.trans heq⟩
      · right
        rw [←hn]
        apply ssPred_transfer (fun _ _ h ht => by change sdSafe (sjEval d nr p r c _) at ht ⊢; rwa [←sjEq_data h]) _ hm
        unfold sjFields; split
        · exact .nil
        · have take1 {a b : List Term} (h : asRC a b) : asRC (a.take 1) (b.take 1) := by cases h <;> first | exact .nil | exact .cons (by assumption) .nil
          unfold asFields
          split
          · exact take1 (asRC_drop he.2 _)
          unfold asSel
          split
          · exact he.2
          split
          · exact asRC_drop he.2 _
          split
          · exact asRC_drop he.2 _
          · exact .nil
    · intro hn'
      exact ssPred_transfer (fun _ _ h h' b q m ht => h' b q m (h.trans ht)) he.2 (hmeta (hn.trans hn'))
    · intro hd hs
      exact spComp_arg he.2 (hcomp hd (hn.trans hs))

theorem sjShape : ∀ d nr p r c, (∀ a b, sjSafe d nr p r c (wPair a b) ↔ sjSafe d nr p r c a ∧ sjSafe d nr p r c b) ∧ (∀ a b, sjSafe d nr p r c a → sjSafe d nr p r c b → sjSafe d nr p r c (wExp a b)) ∧ (∀ a b, sjSafe d nr p r c a → sjSafe d nr p r c (msrSenc a b)) ∧ (∀ a, sjSafe d nr p r c a → sjSafe d nr p r c (wKdf a)) ∧ (∀ a b q z i, sjSafe d nr p r c z → (sjSafe d nr p r c q ∨ (!d && sjEval d nr p r c b 0) = true) → sjSafe d nr p r c (wAE a b q z i)) ∧ (∀ a, sjSafe d nr p r c (wPk a)) ∧ (∀ a b, sjSafe d nr p r c (wSign a b)) ∧ (∀ a b, sjSafe d nr p r c (wPE a b) ↔ sjSafe d nr p r c b) ∧ (∀ s, sjSafe d nr p r c (wP s)) := by
    intro d nr p r c
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,sjPub_safe d nr p r c⟩
    · intro a b
      let A : sdData := sjEval d nr p r c a
      let B : sdData := sjEval d nr p r c b
      change sdSafe (sdPack 0 1 A B) ↔ sdSafe A ∧ sdSafe B
      constructor
      · intro h
        have h0 : sdSafe (sdGet (sdPack 0 1 A B) 0) := sdSafe_get _ (0 : Fin 7) h
        have h1 : sdSafe (sdGet (sdPack 0 1 A B) 1) := sdSafe_get _ (1 : Fin 7) h
        rw [sdGet_pack_left 0 1 A B (by decide) (by decide)] at h0
        rw [sdGet_pack_right 0 1 A B (by decide) (by decide)] at h1
        exact ⟨h0,h1⟩
      · rintro ⟨h,k⟩; exact sdSafe_pack (0 : Fin 7) (1 : Fin 7) _ _ h k
    · intro a b; exact sdSafe_exp _ _
    · intro a b h; exact sdSafe_put _ _ (.inr h)
    · intro a h
      let A : sdData := sjEval d nr p r c a
      have hz := sdSafe_root (sdSafe_get A (1 : Fin 7) h)
      change sdSafe (sjKeyData d A)
      have h0 : sjKeyData d A = sdZero := by funext i; simp [sjKeyData,sdZero,show sdGet A 1 3 = false from hz.1,show sdGet A 1 4 = false from hz.2.1]
      rw [h0]; intro l j; rfl
    · intro a b q z i hz hq
      let Q : sdData := sjEval d nr p r c q
      let Z : sdData := sjEval d nr p r c z
      change sdSafe (sdPack (if !d && sjEval d nr p r c b 0 then 7 else 3) 4 Q Z)
      intro l j; unfold sdPack
      have hZ := sdSafe_put (4 : Nat) Z (.inr hz) l j
      rw [hZ,Bool.or_false]
      split
      · exact sdSafe_put 7 Q (.inl rfl) l j
      · rename_i hh; exact sdSafe_put 3 Q (.inr (hq.resolve_right hh)) l j
    · intro a l j
      change sjPKData d (sjEval d nr p r c a) (sdIndex l (3+j.val)) = false
      have h : 3 ≤ sdIndex l (3+j.val) := by cases l <;> simp [sdIndex] <;> omega
      simp [sjPKData,show sdIndex l (3+j.val) ≠ 0 by omega]
    · intro a b l j; rfl
    · intro a b; rfl

theorem sjNoK_local : ∀ {S tr ns log d nr p r c}, AJRun S tr ns log → (∀ u σ, ajHas log u σ → sjLocal d nr p r c u σ) → (∀ g ∈ S, sjMark d nr p r c g) ∧ ¬asExists tr (kFact (wN c)) := by
    intro S tr ns log d nr p r c h
    induction h with
    | nil => simp [asAt]
    | @new S S' tr ns log n h hn hs ih =>
      intro hl
      obtain ⟨hm,hk⟩ := ih (fun v τ hτ => hl v τ (List.mem_append_left _ hτ))
      refine ⟨?_,?_⟩
      · intro g hg
        have hg' := Multiset.mem_coe.2 hg
        rw [hs,Multiset.mem_add] at hg'
        rcases hg' with hg' | hg'
        · exact hm _ (Multiset.mem_coe.1 hg')
        · have he := Multiset.mem_singleton.1 hg'; subst g
          simp [sjMark,sjFields,asFields,asSel,frFact]
      · rintro ⟨i,hi⟩
        rcases asAt_append.1 hi with hi | ⟨_,g,hg,_⟩
        · exact hk ⟨i,hi⟩
        · simp at hg
    | @step S S' tr ns log ri u σ acts h hr hv he hs ha hc ih =>
      intro hl
      obtain ⟨hm,hk⟩ := ih (fun v τ hτ => hl v τ (List.mem_append_left _ hτ))
      have hp (g) (hg : g ∈ (u.subst σ).prems) : sjMark d nr p r c g := by
        obtain ⟨b,hb,_,heq⟩ := asPremOf hs he hg
        exact sjMark_transfer heq.symm (hm b hb)
      refine ⟨?_,?_⟩
      · intro g hg
        rcases hs.mem_succ hg with h0 | h0
        · exact hm g h0
        · obtain ⟨b,hb,hq⟩ := he.2.2.2.mem h0
          exact sjMark_transfer hq.symm (hl u σ (by simp) hp b hb)
      · rintro ⟨i,hi⟩
        rcases asAt_append.1 hi with hi | ⟨_,g,hg,hq⟩
        · exact hk ⟨i,hi⟩
        · have hg' : g ∈ ri.acts := ha.symm ▸ Multiset.mem_coe.2 hg
          obtain ⟨b,hb,heb⟩ := he.2.2.1.mem hg'
          have hkb := hq.trans heb
          have hu := ssOrigin_K hr hb (congrArg FactSymbol.name hkb.1.symm)
          subst u
          have hb' : b ∈ (MD.inn.subst σ).prems := hb
          have hh := sjMark_transfer hkb.symm (hp b hb')
          have hsafe : sjSafe d nr p r c (wN c) := by simpa [sjMark,sjFields,sdPrivateClient,asFields,asSel,kFact] using hh
          have hz := (sdSafe_root hsafe).2.2.2
          have ht : sjEval d nr p r c (wN c) 6 = true := by change ((Const.fresh c == .fresh c) || (false && _)) = true; simp
          rw [ht] at hz; contradiction

theorem sjFresh_not_pair : ∀ n a b, ¬ weq (wN n) (wPair a b) := by
    intro n a b he
    have h := sdEqData_of_eq (nr := "") (f := "") (r := "") (c := n) he
    have h6 := congrFun h 6
    have h1 : sdEval "" "" "" n (wN n) 6 = true := by
      change ((false && _) || (false && _) || (false && _) || (true && (Const.fresh n == .fresh n)) || (false && _)) = _
      simp
    rw [h1] at h6
    let A : sdData := sdEval "" "" "" n a
    let B : sdData := sdEval "" "" "" n b
    change true = sdPack 0 1 A B 6 at h6
    simp [sdPack,sdPut] at h6

theorem sjDerived_data : ∀ d nr p r c k tag, sjEval d nr p r c (asSK k tag) = (fun i => (i = (if d then 4 else 6) && (tag == "g" || tag == (if d then "fetch" else "apke")) && k == p)) := by
    intro d nr p r c k tag
    let X : sdData := sjEval d nr p r c (wP tag)
    let Y : sdData := sjEval d nr p r c (wN k)
    change sjKeyData d (sdPack 0 1 X Y) = _
    funext i
    dsimp only [sjKeyData]
    rw [sdGet_pack_left 0 1 X Y (by decide) (by decide),sdGet_pack_right 0 1 X Y (by decide) (by decide)]
    have hy3 : Y 3 = false := rfl
    have hy4 : Y 4 = (k == p) := by
      change ((false && _) || (true && (Const.fresh k == .fresh p)) || (false && _) || (false && _) || (false && d && _)) = _
      apply Bool.eq_iff_iff.mpr; simp
    have hx0 : X 0 = (tag == "g" || tag == (if d then "fetch" else "apke")) := by
      change ((((Const.pub tag == .pub "g") || (Const.pub tag == .pub (if d then "fetch" else "apke"))) || (false && _)) || (false && _) || (false && _) || (false && _)) = _
      apply Bool.eq_iff_iff.mpr; simp
    cases d <;> simp [hy3,hy4,hx0,Bool.and_assoc]

abbrev sjA (d : Bool) (nr p r c : String) := sjSafe d nr p r c
abbrev sjDG (nr p r c : String) := sjEval true nr p r c
abbrev sjFresh (d : Bool) (nr p r c : String) (u : Rule) (σ : Subst) := ∀ z, frFact (.var ⟨z,.fresh⟩) ∈ u.prems → sjA d nr p r c (asFr σ z)

theorem sjSp_send : ∀ m L id nr σ, σ.valuation thy.sig → weq (asFr σ "id") id → weq (asPub σ "NR") nr → ssSafe m m (asFr σ "x") → spLocal m L id nr sjSend σ := by
    intro m L id nr σ hv hi hn hx hp g hg
    have hsk : ssSafe m m (wPair (wP "pk") (wPk (ajJA σ))) := ssPair_safe.2 ⟨ssSafe_consts.1 _ _ _,(ssSafe_ops m m).1 _⟩
    have hsub : spMarked m L id nr (sjSub σ) := (spDb_mark _ _ _ _ _ _ _).2 (.inr ⟨hn,hi⟩)
    have hm : ∀ t, ssMarked m m t → t.symbol.name ≠ "ActiveCompromise" → t.symbol.name ≠ "PassiveCompromise" → spMarked m L id nr t := fun t h h1 h2 => ⟨.inl h, fun hh => (hh.elim h1 h2).elim⟩
    simp only [sjSend,rule_Journalist_Send,Rule.subst_concs,Multiset.map_coe,Multiset.mem_coe,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · exact hsub
    all_goals apply hm <;> try decide
    all_goals simp [ssMarked,ssFields,asFields,asSel,Fact.subst]
    all_goals first | exact hx | exact hsk | skip
    intro a p v ha hp hv' he
    obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨"msg",.fresh⟩)).1 rfl
    have hmsg := (ajVal_vars hv).2.1 "msg"
    have hpa := (ajValid_shapes.1 ha (ajValid_shapes.1 hp hv').1).1
    have hh := (asPair_eq (wConstMsg.1 _) hmsg.1 (wConstMsg.1 _) hpa.1 he).2
    change asFr σ "msg" = wN k at hk
    rw [hk] at hh
    exact (sjFresh_not_pair _ _ _ hh).elim

theorem sjCertified : ∀ {S tr ns L j id a b nr sk fk m}, AJRun S tr ns L → thy.Admissible (Trace.ofLists tr) → asAt tr j (ajJSub id a b nr sk fk m) → asExists tr (wF "Source" [sk]) → ¬asBefore tr j (sjRevA sk) → ∃ σ δ p, ajHas L sjSend σ ∧ ajHas L asReg δ ∧ asFr δ "passphrase" = wN p ∧ asFE (ajJSub id a b nr sk fk m) (ajJAct σ) ∧ weq sk (wPk (asSK p)) ∧ weq (asV σ "s_fetching_pk") (wG (sjSK p)) := by
    intro S tr ns L j id a b nr sk fk m h had hj hsource hrev
    obtain ⟨T,T',tl,nl,R,ri,u,σ,acts,hpre,hs,hu,hv,he,ha,hjlen,⟨g,hg,hq⟩,hext,hL,hσ⟩ := spTrace_log_step h hj
    obtain ⟨rfl,rfl⟩ := (sjOrigins hu).1 hg (congrArg FactSymbol.name hq.1.symm)
    have hinput : sjInput σ ∈ (sjSend.subst σ).prems := by simp [sjSend,rule_Journalist_Send,Fact.subst,sjInput,wF]
    obtain ⟨f,hf,_,hff⟩ := asPremOf hs he hinput
    obtain ⟨u,τ,hur,hτ,hvτ,b',hb,hbq⟩ := ajFact_origin hpre hf (by have hh := congrArg FactSymbol.name hff.1; rw [←hh]; exact (by decide : "Journalist_Recv" ≠ "Fr"))
    have hrow := hff.trans hbq
    obtain ⟨rfl,rfl⟩ := (sjOrigins hur).2 hb (congrArg FactSymbol.name hrow.1.symm)
    have hargs := hrow.2
    change asRC [asPub σ "J",asV σ "j_eapke_pk",asV σ "s_fetching_pk",asV σ "s_pke_pk",asV σ "s_apke_pk"] [asPub τ "J",wPk (asJKn τ),wG (asV τ "k"),asV τ "s_pke_pk",asV τ "s_apke_pk"] at hargs
    simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs
    have hargs' := hq.2
    change asRC [id,a,b,nr,sk,fk,m] [asFr σ "id",wPk (ajJA σ),asV σ "j_eapke_pk",asPub σ "NR",asV σ "s_apke_pk",asV σ "s_fetching_pk",asFr σ "msg"] at hargs'
    simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hargs'
    have hsk := hargs'.2.2.2.2.1.trans hargs.2.2.2.2
    obtain ⟨i,hi⟩ := (ajLog_fact hpre _ _ hτ).2 (asJRec τ) (by simp [sjRecv,rule_Journalist_Recv,Fact.subst,wF])
    have hit : asAt tr i (asReceive (wPk (asJKn τ)) (asJInfo τ) (asPub τ "NR") (wG (asV τ "k")) sk (asV τ "m")) := asAt_eq (hext _ _ (asAt_append.2 (.inl hi))) ⟨rfl,.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons hsk (.cons (.refl _) .nil)))))⟩
    have hilt : i < j := hjlen ▸ asAt_lt hi
    rcases asAgreement_raw (ajRun_as h) had hit with (⟨id',l,hli,hl⟩ | hn) | ⟨l,hli,hl⟩
    · obtain ⟨A,B,al,an,AL,ar,rr,υ,aa,hAR,hst,hrr,hυ,hre,hra,hlidx,⟨af,haf,hae⟩,hex,hAL,hυL⟩ := spTrace_log_step h hl
      obtain ⟨rfl,rfl⟩ := ssOrigin_send hrr haf (congrArg FactSymbol.name hae.1.symm)
      have hlt : ajStIn υ ∈ (rule_Source_Send.subst υ).prems := by simp [rule_Source_Send,Fact.subst,wF]
      obtain ⟨δ,p,hδ,hp,hf,_,hk⟩ := sjSource_shape_log h hυL hlt
      have hsz := hae.2
      change asRC [id'.1,wG (asV τ "k"),sk,wPk (asJKn τ),asJInfo τ,asPub τ "NR",asV τ "m"] [asFr υ "id",wG (asV υ "s_fetching_sk"),wPk (asV υ "s_apke_sk"),asV υ "j_eapke_pk",wG (asV υ "k"),asPub υ "NR",asFr υ "msg"] at hsz
      simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hsz
      have hm := (ajVal_vars hυ).1
      have hpk : weq (wPk (asV υ "s_apke_sk")) (wPk (asSK p)) := EqE.app ⟨"pk",1⟩ (.cons hk .nil) (wCipher_pkmsg.1 (hm _).1).2 (wCipher_pkmsg.1 (asSK_msg _ _)).2
      have hG : weq (wG (asV υ "s_fetching_sk")) (wG (sjSK p)) := wBinaryCong "exp" (by simp [thy]) (wConstMsg.1 "g") (hm _).1 (wConstMsg.1 "g") (asSK_msg _ _) (.refl _) hf
      exact ⟨σ,δ,p,hσ,hδ,hp,hq,hsz.2.2.1.trans hpk,hargs.2.2.1.trans (hsz.2.1.trans hG)⟩
    · exact (hn hsource).elim
    · exact (hrev ⟨l,hli.trans hilt,hl⟩).elim

theorem sjLocal_fn : ∀ d nr p r c a σ, a ∈ thy.sig.symbols → sjLocal d nr p r c (MD.fn a) σ := by
    intro d nr p r c a σ hr hp
    obtain ⟨hpair,hexp,hsenc,hkdf,hae,hpk,hsign,hpe,hpub⟩ := sjShape d nr p r c
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [MD.fn,MD.args,List.range_succ,MD.x,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst,kFact] at hp ⊢
    all_goals first | exact hp | exact hp.1 | exact hp.2 | exact (hpair _ _).2 hp | exact hexp _ _ hp.1 hp.2 | exact hsenc _ _ hp.1 | exact hkdf _ hp | exact hae _ _ _ _ _ hp.2.2.2.1 (.inl hp.2.2.1) | exact sdSafe_get _ (0 : Fin 7) hp | exact sdSafe_get _ (1 : Fin 7) hp | exact sdSafe_get _ (4 : Fin 7) hp | exact sdSafe_sdec _ _ hp.1 hp.2 | exact hpk _ | (intro i j; rfl) | skip
    · intro l j
      exact congrArg₂ Bool.xor (hp.1 l j) (hp.2 l j)
    · have h6 := (sdSafe_root hp.2).2.2.2
      let A : sdData := sjEval d nr p r c (asV σ "x.0")
      let K : sdData := sjEval d nr p r c (asV σ "x.1")
      change K 6 = false at h6
      change sdSafe (sdGet A (if !d && K 6 then 7 else 3))
      have hh := sdSafe_get A (3 : Fin 7) hp.1
      change sdSafe (sdGet A 3) at hh
      simpa only [h6,Bool.and_false, Bool.false_eq_true,if_false] using hh

theorem sjMeta_safe : ∀ {d nr p r c t}, sjSafe d nr p r c t → sjMeta d nr p r c t := by
    intro d nr p r c t h
    apply sjMeta_shape
    exact sdSafe_get _ (0 : Fin 7) (sdSafe_get _ (1 : Fin 7) h)

theorem sjG_valid : ∀ d nr p r c k, sjA d nr p r c (wG (sjSK k)) := by
    intro d nr p r c k
    let G : sdData := sjEval d nr p r c (wP "g")
    let K : sdData := sjEval d nr p r c (sjSK k)
    have h5 : K 5 = false := by change sjEval d nr p r c (sjSK k) 5 = false; rw [sjDerived_data]; cases d <;> rfl
    change sdSafe (sdShift G K)
    intro l j
    cases l with
    | nil =>
      change sdShift G K (3+j.val) = false
      by_cases hj : j.val = 0
      · have h : 3 + j.val = 3 := by omega
        rw [h]; simp [sdShift,sdIdx,h5]
        cases h4 : K 4 <;> simp [h4] <;> rfl
      · have h : ¬3 + j.val < 4 := by omega
        rw [sdShift,if_neg h]
        exact sjPub_safe d nr p r c "g" [] j
    | cons s l =>
      have h : ¬ sdIndex (s::l) (3+j.val) < 4 := by simp [sdIndex]; omega
      rw [sdShift,if_neg h]
      exact sjPub_safe d nr p r c "g" (s::l) j

theorem sjReply_local : ∀ d nr p r c u σ, σ.valuation thy.sig → u ∈ [rule_Source_ChallengeResponse,rule_Journalist_ChallengeResponse] → sjLocal d nr p r c u σ := by
    intro d nr p r c u σ hv hr hp
    obtain ⟨s,hs⟩ := (msrVal_const hv (v := ⟨"NR",.pub⟩)).2 rfl
    change asPub σ "NR" = wP s at hs
    have hf (z : Term) : sjSafe d nr p r c (wPair (wG (asV σ "k")) (msrSenc (asV σ "id") (wKdf (wPair (asPub σ "NR") (wExp (wG (asV σ "k")) z))))) → (d = true ∧ weq (asPub σ "NR") (wP nr)) ∨ sjSafe d nr p r c (asV σ "id") := by
      intro ha
      have hb := ((sjShape d nr p r c).1 _ _ |>.1 ha).2
      by_cases he : d = true ∧ s = nr
      · exact .inl ⟨he.1,.of_eq (hs.trans (congrArg wP he.2))⟩
      · right
        let A : sdData := sjEval d nr p r c (wP s)
        let B : sdData := sjEval d nr p r c (wExp (wG (asV σ "k")) z)
        let C : sdData := sjEval d nr p r c (asV σ "id")
        have hA7 : A 7 = false := by
          change (d && (Const.pub s == .pub nr)) = false
          apply Bool.eq_false_iff.mpr
          simpa using he
        have hB4 : B 4 = false := rfl
        have hK : sjKeyData d (sdPack 0 1 A B) 6 = false := by
          dsimp only [sjKeyData]
          rw [sdGet_pack_left 0 1 A B (by decide) (by decide),sdGet_pack_right 0 1 A B (by decide) (by decide)]
          simp [hA7,hB4]
        rw [hs] at hb
        change sdSafe (sdPut (if sjKeyData d (sdPack 0 1 A B) 6 then 7 else 2) C) at hb
        have hb' : sdSafe (sdPut 2 C) := by simpa only [hK,Bool.false_eq_true,if_false] using hb
        have hg := sdSafe_get _ (2 : Fin 7) hb'
        change sdSafe (sdGet (sdPut 2 C) 2) at hg
        rw [sdGet_put 2 2 C (by decide)] at hg
        exact hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    all_goals simp [rule_Source_ChallengeResponse,rule_Journalist_ChallengeResponse,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
    all_goals first | exact hf _ hp | exact hf _ hp.2

theorem sjDerived_safe : ∀ d nr p r c k t, (k ≠ p ∨ t ≠ "g" ∧ t ≠ (if d then "fetch" else "apke")) → sjA d nr p r c (asSK k t) := by
    intro d nr p r c k t h
    change sdSafe (sjEval d nr p r c (asSK k t))
    rw [sjDerived_data]
    rcases h with h | ⟨h,h'⟩
    · intro l j; simp [h]
    · intro l j; simp [h,h']

theorem sjVal_safe : (∀ {d nr p r c σ z}, σ.valuation thy.sig → asFr σ z ≠ wN p → asFr σ z ≠ wN r → asFr σ z ≠ wN c → sjA d nr p r c (asFr σ z)) ∧ (∀ {d nr p r c σ z}, σ.valuation thy.sig → sjA d nr p r c (asPub σ z)) := by
    constructor
    · intro d nr p r c σ z hv hp hr hc
      obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨z,.fresh⟩)).1 rfl
      change asFr σ z = wN k at hk
      rw [hk] at hp hr hc ⊢
      change sdSafe (sjEval d nr p r c (wN k))
      rw [sjFresh_data (fun h => hp (congrArg wN h)) (fun h => hr (congrArg wN h)) (fun h => hc (congrArg wN h))]
      intro l j; rfl
    · intro d nr p r c σ z hv
      obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨z,.pub⟩)).2 rfl
      change asPub σ z = wP k at hk
      rw [hk]; exact sjPub_safe d nr p r c k

theorem sjSource_reveal_origin : ∀ {S tr ns L σ}, AJRun S tr ns L → ajHas L rule_Reveal_Source_Passphrase σ → ∃ τ k, ajHas L asReg τ ∧ asFr τ "passphrase" = wN k ∧ asFr σ "passphrase" = wN k := by
    intro S tr ns L σ h hs
    have hf : (wF "Passphrase" [wPk (wKdf (wPair (wP "apke") (asFr σ "passphrase"))),asFr σ "passphrase"] true) ∈ (rule_Reveal_Source_Passphrase.subst σ).prems := by simp [rule_Reveal_Source_Passphrase,Fact.subst,wF,msrPair]
    obtain ⟨u,τ,hu,hr,hv,f,hf',he⟩ := ajLog_prem_origin h hs _ hf (by simp [wF])
    have hn := congrArg FactSymbol.name he.1
    rcases Theory.mem_allRules.1 hr with hr | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [Fact.subst,rule_APKE_MessageSpaceAdversary,rule_APKE_OutsiderAuth1,rule_PKE_MessageSpaceAdversary,rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_Register_Newsroom_Key,rule_Reveal_Newsroom_Key,rule_Register_Source_Passphrase,rule_Reveal_Source_Passphrase,rule_Reveal_Source_Fetching,rule_Reveal_Source_PKE,rule_Reveal_Source_APKE,rule_Journalist_Enrollment,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Journalist_Fetching,rule_Reveal_Journalist_APKE,rule_Journalist_Register_Ephemeral_Key,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_EAPKE,rule_Source_Send,rule_Source_Query,rule_Source_ChallengeResponse,rule_Source_Recv,rule_Journalist_Query,rule_Journalist_ChallengeResponse,rule_Journalist_Recv,rule_Journalist_Send,rule_ServerChallenge,rule_ServerChallengeSuccess,rule_AdversarySubmit,rule_SubmissionAccess] at hf'
      all_goals rcases hf' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [wF] at hn; done)
      obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨"passphrase",.fresh⟩)).1 rfl
      have hq := he.2
      change asRC [_,asFr σ "passphrase"] [_,asFr τ "passphrase"] at hq
      simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at hq
      exact ⟨τ,k,hu,hk,ajFresh_val_eq (ajLog_fact h _ _ hs).1 (hq.2.trans (.of_eq hk))⟩
    all_goals simp [MD.inn,MD.out,MD.fresh,MD.pub,MD.fn,Fact.subst,kFact] at hf'; subst f; simp [wF] at hn

def sjTransport1 : List Rule := [rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_SubmissionAccess,rule_AdversarySubmit]
def sjTransport2 : List Rule := [rule_PKE_MessageSpaceAdversary,rule_APKE_MessageSpaceAdversary,rule_Reveal_Journalist_EAPKE,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_APKE,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Newsroom_Key,rule_Reveal_Source_APKE,rule_Reveal_Source_PKE,rule_Reveal_Source_Fetching,rule_Reveal_Source_Passphrase,rule_Reveal_Journalist_Fetching,rule_Source_Query,rule_Journalist_Query,rule_Source_Recv]
def sjBuild : List Rule := [ajNL,ajJE,ssEReg,asReg,rule_APKE_OutsiderAuth1,sjRecv,rule_ServerChallengeSuccess]

theorem sjGuard_field : ∀ {d nr p r c u σ z}, sjGuard d nr p r c u σ → frFact (.var ⟨z,.fresh⟩) ∈ u.prems → (u = asReg → z ≠ "passphrase") → (u = sjSend → z ≠ "msg") → (u = rule_ServerChallenge → z ≠ "r" ∧ z ≠ "chall") → sjA d nr p r c (asFr σ z) := by
    intro d nr p r c u σ z hg hp h1 h2 h3
    rcases hg.1 z hp with hs | ⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩
    · exact hs
    · exact (h1 h e).elim
    · exact (h2 h e).elim
    · exact (e.elim (h3 h).1 (h3 h).2).elim

theorem sjFresh_cross : ∀ {S tr ns log k u σ v τ z}, AJRun S tr ns log → ajHas log u σ → ajFr k u σ → ajHas log v τ → frFact (.var ⟨z,.fresh⟩) ∈ v.prems → (u ≠ v ∨ σ ≠ τ) → asFr τ z ≠ wN k := by
    intro S tr ns log k u σ v τ z h hu hf hv hp hn he
    apply sdRole_cross h hu hf hv hn
    unfold ajFr; rw [←he]
    exact Multiset.mem_map_of_mem (Fact.subst τ) hp

theorem sjPlain_safe : ∀ {d nr p r c σ}, σ.valuation thy.sig → sjMeta d nr p r c (wPair (wP "submission") (asFr σ "msg")) := by
    intro d nr p r c σ hv
    obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨"msg",.fresh⟩)).1 rfl
    change asFr σ "msg" = wN k at hk
    rw [hk]
    apply sjMeta_shape
    let A : sdData := sjEval d nr p r c (wP "submission")
    let B : sdData := sjEval d nr p r c (wN k)
    change sdSafe (sdGet (sdGet (sdPack 0 1 A B) 1) 0)
    rw [sdGet_pack_right 0 1 A B (by decide) (by decide)]
    intro l j
    let i := 8 + 8 * sdIndex l (3 + j.val) + 0
    change ((i = 0 && _) || (i = 4 && _) || (i = 5 && _) || (i = 6 && _) || (i = 7 && d && _)) = false
    have h0 : i ≠ 0 := by dsimp [i]; omega
    have h4 : i ≠ 4 := by dsimp [i]; omega
    have h5 : i ≠ 5 := by dsimp [i]; omega
    have h6 : i ≠ 6 := by dsimp [i]; omega
    have h7 : i ≠ 7 := by dsimp [i]; omega
    simp [h0,h4,h5,h6,h7]

theorem sjFresh_fields_distinct : ∀ {S tr ns L u σ z y k}, AJRun S tr ns L → ajHas L u σ → frFact (.var ⟨z,.fresh⟩) ∈ u.prems → frFact (.var ⟨y,.fresh⟩) ∈ u.prems → z ≠ y → asFr σ y = wN k → asFr σ z ≠ wN k := by
    intro S tr ns L u σ z y k h hu hz hy hzy hyk hzk
    have hs := ajLog_premcount h _ _ hu k
    have hab : frFact (.var ⟨z,.fresh⟩) ≠ frFact (.var ⟨y,.fresh⟩) := by simpa [frFact] using hzy
    have h1 : frFact (.var ⟨y,.fresh⟩) ∈ u.prems.erase (frFact (.var ⟨z,.fresh⟩)) := (Multiset.mem_erase_of_ne hab.symm).2 hy
    have hz' := Multiset.cons_erase hz
    have hy' := Multiset.cons_erase h1
    rw [Rule.subst_prems,←hz',←hy',Multiset.map_cons,Multiset.map_cons] at hs
    have hza : (frFact (.var ⟨z,.fresh⟩)).subst σ = frFact (wN k) := congrArg frFact hzk
    have hya : (frFact (.var ⟨y,.fresh⟩)).subst σ = frFact (wN k) := congrArg frFact hyk
    rw [hza,hya] at hs
    simp at hs

theorem sjTransport_local1 : ∀ d nr p r c u σ, sjGuard d nr p r c u σ → u ∈ sjTransport1 → sjLocal d nr p r c u σ := by
    intro d nr p r c u σ hg hu hp
    have hcomp := hg.2.2.2.2.2.2.2.2.1
    have hpq := hg.2.2.2.2.2.2.2.2.2
    clear hg
    simp only [sjTransport1,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [rule_ClientOut,rule_ServerOut,rule_ClientToServer,rule_ServerToClient,rule_AdversaryClientOut,rule_ServerCompromise,rule_Snapshot,rule_ServerToAdversaryClient,rule_ServerAdversaryFromClient,rule_ServerAdversaryToClient,rule_PQAttackerStart,rule_PQAttacker,rule_SubmissionAccess,rule_AdversarySubmit,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
    all_goals first | exact hp | exact hp.1 | exact hp.2 | exact hcomp rfl | exact .inr hp.2 | exact .inr hp.1 | skip
    · exact hp.1.elim (fun h => (hp.2 h.1 h.2).elim) id
    · exact hp.2.2
    · exact hp (hpq rfl)

theorem sjTransport_local2 : ∀ d nr p r c u σ, sjGuard d nr p r c u σ → u ∈ sjTransport2 → sjLocal d nr p r c u σ := by
    intro d nr p r c u σ hg hu hp
    have hpass := hg.2.2.2.1
    have hap := hg.2.2.2.2.1
    have hfet := hg.2.2.2.2.2.1
    have hpke := hg.2.2.2.2.2.2.1
    clear hg
    simp only [sjTransport2,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [rule_PKE_MessageSpaceAdversary,rule_APKE_MessageSpaceAdversary,rule_Reveal_Journalist_EAPKE,rule_Reveal_Journalist_EPKE,rule_Reveal_Journalist_APKE,rule_Reveal_Journalist_SIG_Key,rule_Reveal_Newsroom_Key,rule_Reveal_Source_APKE,rule_Reveal_Source_PKE,rule_Reveal_Source_Fetching,rule_Reveal_Source_Passphrase,rule_Reveal_Journalist_Fetching,rule_Source_Query,rule_Journalist_Query,rule_Source_Recv,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
    all_goals first | exact hp | exact hp.1 | exact hp.2 | exact hp.2.1 | exact hp.2.2 | exact hap rfl | exact hpass rfl | exact hfet rfl | exact hpke rfl | exact .inr (sjPub_safe d nr p r c "request") | exact sjMeta_safe hp

theorem sjChallenge_local : ∀ d nr p r c σ, sjGuard d nr p r c rule_ServerChallenge σ → sjLocal d nr p r c rule_ServerChallenge σ := by
    intro d nr p r c σ hg hp
    have hg' := hg.2.2.1 rfl
    clear hg
    obtain ⟨hpair,hexp,hsenc,hkdf,hae,hpk,hsign,hpe,hpub⟩ := sjShape d nr p r c
    simp [rule_ServerChallenge,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
    have h := (hpair _ _).1 hp.2
    have hh := (hpair _ _).1 h.2
    refine ⟨?_,h.1,hh.1⟩
    rcases hg' with ⟨hr,hc⟩ | hs
    · exact (hpair _ _).2 ⟨hexp _ _ ((hpair _ _).1 hh.2).2 hr,hsenc _ _ hc⟩
    · exact hs

theorem sjSends_local : ∀ d nr p r c u σ, σ.valuation thy.sig → sjGuard d nr p r c u σ → u ∈ [rule_Source_Send,sjSend] → sjLocal d nr p r c u σ := by
    intro d nr p r c u σ hv hg hu hp
    obtain ⟨hpair,hexp,hsenc,hkdf,hae,hpk,hsign,hpe,hpub⟩ := sjShape d nr p r c
    have hnr := sjVal_safe.2 (d:=d) (nr:=nr) (p:=p) (r:=r) (c:=c) (z:="NR") hv
    have hh (z : String) : frFact (.var ⟨z,.fresh⟩) ∈ u.prems → (u = sjSend → z ≠ "msg") → u.name ≠ asReg.name → u.name ≠ rule_ServerChallenge.name → sjA d nr p r c (asFr σ z) := by
      intro h0 h1 h2 h3
      exact sjGuard_field hg h0 (fun e => (h2 (congrArg Rule.name e)).elim) h1 (fun e => (h3 (congrArg Rule.name e)).elim)
    have hjs := hg.2.1
    have hsf := hg.2.2.2.2.2.2.2.1
    clear hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl
    · have hx := hh "x" (by simp [rule_Source_Send,frFact]) (fun _ => by decide) (by decide) (by decide)
      have hm := hh "msg" (by simp [rule_Source_Send,frFact]) (fun e => (by decide : rule_Source_Send.name ≠ sjSend.name) (congrArg Rule.name e) |>.elim) (by decide) (by decide)
      simp [rule_Source_Send,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
      have hG := (hpair _ _ |>.1 (hpair _ _ |>.1 hp).2).1
      have ht := (hpair _ _).2 ⟨hpub "submission",(hpair _ _).2 ⟨hsf rfl,(hpair _ _).2 ⟨hpk (asV σ "s_pke_sk"),hm⟩⟩⟩
      have hk := (hpair _ _).2 ⟨hpub "pk",hpk (asV σ "s_apke_sk")⟩
      exact ⟨(hpair _ _).2 ⟨hae _ _ _ _ _ hnr (.inl ht),(hpair _ _).2 ⟨(hpe _ _).2 hk,(hpair _ _).2 ⟨hexp _ _ hG hx,hexp _ _ (hpub "g") hx⟩⟩⟩,sjMeta_safe ht,hk,fun _ => hx⟩
    · have hx := hh "x" (by simp [sjSend,rule_Journalist_Send,frFact]) (fun _ => by decide) (by decide) (by decide)
      have ht : sjA d nr p r c (wPair (wP "submission") (asFr σ "msg")) ∨ (!d && sjEval d nr p r c (asV σ "s_apke_pk") 0) = true := (hjs rfl).imp (fun h => (hpair _ _).2 ⟨hpub "submission",h⟩) id
      have hk := (hpair _ _).2 ⟨hpub "pk",hpk (ajJA σ)⟩
      simp [sjSend,rule_Journalist_Send,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
      exact ⟨(hpair _ _).2 ⟨hae _ _ _ _ _ hnr ht,(hpair _ _).2 ⟨(hpe _ _).2 hk,(hpair _ _).2 ⟨hexp _ _ hp.1 hx,hexp _ _ (hpub "g") hx⟩⟩⟩,sjPlain_safe hv,hk,fun _ => hx⟩

theorem sjBuild_local : ∀ d nr p r c u σ, σ.valuation thy.sig → sjGuard d nr p r c u σ → u ∈ sjBuild → sjLocal d nr p r c u σ := by
    intro d nr p r c u σ hv hg hu hp
    obtain ⟨hpair,hexp,hsenc,hkdf,hae,hpk,hsign,hpe,hpub⟩ := sjShape d nr p r c
    have hh (z : String) : frFact (.var ⟨z,.fresh⟩) ∈ u.prems → u.name ≠ asReg.name → u.name ≠ sjSend.name → u.name ≠ rule_ServerChallenge.name → sjA d nr p r c (asFr σ z) := by
      intro h0 h1 h2 h3
      exact sjGuard_field hg h0 (fun e => (h1 (congrArg Rule.name e)).elim) (fun e => (h2 (congrArg Rule.name e)).elim) (fun e => (h3 (congrArg Rule.name e)).elim)
    clear hg
    simp only [sjBuild,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := hh "ltk" (by simp [ajNL,rule_Register_Newsroom_Key,frFact]) (by decide) (by decide) (by decide)
      simp [ajNL,rule_Register_Newsroom_Key,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
      exact ⟨h,hpk _,fun _ => h⟩
    · have hs := hh "j_sig_sk" (by simp [ajJE,rule_Journalist_Enrollment,frFact]) (by decide) (by decide) (by decide)
      have hf := hh "j_fetching_sk" (by simp [ajJE,rule_Journalist_Enrollment,frFact]) (by decide) (by decide) (by decide)
      have ha := hh "j_apke_sk" (by simp [ajJE,rule_Journalist_Enrollment,frFact]) (by decide) (by decide) (by decide)
      simp [ajJE,rule_Journalist_Enrollment,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
      exact ⟨(hpair _ _).2 ⟨hpk _,(hpair _ _).2 ⟨hexp _ _ (hpub "g") hf,(hpair _ _).2 ⟨hpk _,(hpair _ _).2 ⟨hsign _ _,hsign _ _⟩⟩⟩⟩,hs,hf,ha,fun _ => hs,fun _ => hf⟩
    · have hs := hh "j_epke_sk" (by simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,frFact]) (by decide) (by decide) (by decide)
      have ha := hh "j_eapke_sk" (by simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,frFact]) (by decide) (by decide) (by decide)
      simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
      exact ⟨(hpair _ _).2 ⟨hpk _,(hpair _ _).2 ⟨hpk _,hsign _ _⟩⟩,⟨hs,ha⟩,fun _ => hs⟩
    · obtain ⟨k,hk⟩ := (msrVal_const hv (v := ⟨"passphrase",.fresh⟩)).1 rfl
      change asFr σ "passphrase" = wN k at hk
      simp [asReg,rule_Register_Source_Passphrase,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
      rw [show σ ⟨"passphrase",.fresh⟩ = wN k from hk]
      refine ⟨fun hd => ?_,fun hd => ?_,(hpair _ _).2 ⟨sjG_valid d nr p r c k,(hpair _ _).2 ⟨hpk _,hpk _⟩⟩⟩
      · subst d; exact sjDerived_safe _ _ _ _ _ _ _ (.inr (by decide))
      · subst d; exact sjDerived_safe _ _ _ _ _ _ _ (.inr (by decide))
    · simp [rule_APKE_OutsiderAuth1,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
      obtain ⟨q,h⟩ := (hpair _ _).1 ((hpair _ _).1 ((hpair _ _).1 hp).2).2
      exact ⟨hae _ _ _ _ _ ((hpair _ _).1 h).1 (.inl q),sjMeta_safe q⟩
    · simp [sjRecv,rule_Journalist_Recv,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
      exact hp.2.2.2.1 _ _ _ (.refl _)
    · simp [rule_ServerChallengeSuccess,sjMark,sjFields,sdPrivateClient,asFields,asSel,Fact.subst] at hp ⊢
      exact (hpair _ _).2 hp.1

theorem sjDH_data : ∀ nr p r c x, p ≠ r → x ≠ p → x ≠ r → sdSafe (sdShift (sjDG nr p r c (wG (wN x))) (sjDG nr p r c (wN r))) ∧ sdShift (sjDG nr p r c (wExp (wG (sjSK p)) (wN x))) (sjDG nr p r c (wN r)) 3 = true := by
    intro nr p r c x hpr hxp hxr
    let G : sdData := sjDG nr p r c (wP "g")
    let R : sdData := sjDG nr p r c (wN r)
    let X : sdData := sjDG nr p r c (wN x)
    let P : sdData := sjDG nr p r c (sjSK p)
    change sdSafe (sdShift (sdShift G X) R) ∧ sdShift (sdShift (sdShift G P) X) R 3 = true
    have h4 : R 4 = false := by
      change ((false && _) || (true && (Const.fresh r == .fresh p)) || (false && _) || (false && _) || (false && true && _)) = _
      simp [Ne.symm hpr]
    have h5 : R 5 = true := by
      change ((false && _) || (false && _) || (true && (Const.fresh r == .fresh r)) || (false && _) || (false && true && _)) = _
      simp
    have hx4 : X 4 = false := by
      change ((false && _) || (true && (Const.fresh x == .fresh p)) || (false && _) || (false && _) || (false && true && _)) = _
      simp [hxp]
    have hx5 : X 5 = false := by
      change ((false && _) || (false && _) || (true && (Const.fresh x == .fresh r)) || (false && _) || (false && true && _)) = _
      simp [hxr]
    have hP : P = _ := sjDerived_data true nr p r c p "fetch"
    have hp4 : P 4 = true := by rw [hP]; simp
    have hp5 : P 5 = false := by rw [hP]; rfl
    rw [sdShift_mul,sdShift_mul,sdShift_mul]
    constructor
    · intro l j
      by_cases h : sdIndex l (3+j.val) < 4
      · have h' : sdIndex l (3+j.val) = 3 := by cases l <;> simp [sdIndex] at h ⊢ <;> omega
        rw [h']; simp [sdShift,sdIdx,h4,h5,hx4,hx5]; rfl
      · rw [sdShift,if_neg h]; exact sjPub_safe true nr p r c "g" l j
    · simp [sdShift,sdIdx,h4,h5,hx4,hx5,hp4,hp5]; rfl

theorem sjKey_guards : ∀ {S tr ns L d nr p r c u σ}, AJRun S tr ns L → ajHas L u σ → (∀ τ k, ajHas L asReg τ → asFr τ "passphrase" = wN k → k ≠ p → k ≠ r ∧ k ≠ c) → (¬asExists tr (if d then sjRevF (wG (sjSK p)) else sjRevA (wPk (asSK p)))) → (u = rule_Reveal_Source_Passphrase → sjA d nr p r c (asFr σ "passphrase")) ∧ (u = rule_Reveal_Source_APKE → sjA d nr p r c (asV σ "s_apke_sk")) ∧ (u = rule_Reveal_Source_Fetching → sjA d nr p r c (asV σ "s_fetching_sk")) ∧ (u = rule_Reveal_Source_PKE → sjA d nr p r c (asV σ "s_pke_sk")) ∧ (u = rule_Source_Send → sjA d nr p r c (wG (asV σ "s_fetching_sk"))) := by
    intro S tr ns L d nr p r c u σ h hu hsep hno
    have hv := (ajLog_fact h _ _ hu).1
    have hacts := (ajLog_fact h _ _ hu).2
    have hs (a b : Term) (he : weq a b) (hb : sjA d nr p r c b) : sjA d nr p r c a := by
      change sdSafe (sjEval d nr p r c a); rwa [sjEq_data he]
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro he; subst u
      obtain ⟨τ,k,hτ,hk,hval⟩ := sjSource_reveal_origin h hu
      have hne : k ≠ p := by
        intro he; subst k
        cases d
        · apply hno
          have hA : sjRevA (wPk (asSK p)) ∈ (rule_Reveal_Source_Passphrase.subst σ).acts := by simpa [rule_Reveal_Source_Passphrase,Fact.subst,wF,msrPair,←hval]
          exact hacts _ hA
        · apply hno
          have hA : sjRevF (wG (sjSK p)) ∈ (rule_Reveal_Source_Passphrase.subst σ).acts := by simpa [rule_Reveal_Source_Passphrase,Fact.subst,wF,msrPair,←hval]
          exact hacts _ hA
      obtain ⟨h1,h2⟩ := hsep τ k hτ hk hne
      exact sjVal_safe.1 hv (by rw [hval]; simpa using hne) (by rw [hval]; simpa using h1) (by rw [hval]; simpa using h2)
    · intro he; subst u
      obtain ⟨τ,k,hτ,hk,hf,hpk,ha⟩ := sjSource_shape_log h hu (by simp [rule_Reveal_Source_APKE,Fact.subst,wF])
      apply hs _ _ ha
      cases d
      · refine sjDerived_safe _ _ _ _ _ _ _ (.inl ?_)
        intro he; subst k
        obtain ⟨i,hi⟩ := hacts (sjRevA (wPk (asV σ "s_apke_sk"))) (by simp [rule_Reveal_Source_APKE,Fact.subst,wF])
        have hpk' := EqE.app ⟨"pk",1⟩ (.cons ha .nil) (wCipher_pkmsg.1 ((ajVal_vars hv).1 _).1).2 (wCipher_pkmsg.1 (asSK_msg _ _)).2
        exact hno ⟨i,asAt_eq hi ⟨rfl,.cons hpk'.symm .nil⟩⟩
      · exact sjDerived_safe _ _ _ _ _ _ _ (.inr (by decide))
    · intro he; subst u
      obtain ⟨τ,k,hτ,hk,hf,hpk,ha⟩ := sjSource_shape_log h hu (by simp [rule_Reveal_Source_Fetching,Fact.subst,wF])
      apply hs _ _ hf
      cases d
      · exact sjDerived_safe _ _ _ _ _ _ _ (.inr (by decide))
      · refine sjDerived_safe _ _ _ _ _ _ _ (.inl ?_)
        intro he; subst k
        obtain ⟨i,hi⟩ := hacts (sjRevF (wG (asV σ "s_fetching_sk"))) (by simp [rule_Reveal_Source_Fetching,Fact.subst,wF])
        have heG : weq (wG (asV σ "s_fetching_sk")) (wG (sjSK p)) := wBinaryCong "exp" (by simp [thy]) (wConstMsg.1 "g") ((ajVal_vars hv).1 _).1 (wConstMsg.1 "g") (asSK_msg _ _) (.refl _) hf
        exact hno ⟨i,asAt_eq hi ⟨rfl,.cons heG.symm .nil⟩⟩
    · intro he; subst u
      obtain ⟨τ,k,hτ,hk,hf,hpk,ha⟩ := sjSource_shape_log h hu (by simp [rule_Reveal_Source_PKE,Fact.subst,wF])
      apply hs _ _ hpk
      cases d <;> exact sjDerived_safe _ _ _ _ _ _ _ (.inr (by decide))
    · intro he; subst u
      obtain ⟨τ,k,hτ,hk,hf,hpk,ha⟩ := sjSource_shape_log h hu (by simp [rule_Source_Send,Fact.subst,wF])
      have heG : weq (wG (asV σ "s_fetching_sk")) (wG (sjSK k)) := wBinaryCong "exp" (by simp [thy]) (wConstMsg.1 "g") ((ajVal_vars hv).1 _).1 (wConstMsg.1 "g") (asSK_msg _ _) (.refl _) hf
      exact hs _ _ heG (sjG_valid _ _ _ _ _ _)

theorem sjProtect_flag : ∀ {nr p r c t}, weq t (wPk (asSK p)) → (!false && sjEval false nr p r c t 0) = true := by
    intro nr p r c t h
    let T : sdData := sjEval false nr p r c t
    let K : sdData := sjEval false nr p r c (asSK p)
    have ht : T = sjPKData false K := sjEq_data h
    change (true && T 0) = true
    have hK : K = _ := sjDerived_data false nr p r c p "apke"
    rw [ht,hK]; simp [sjPKData]

theorem sjFresh_owned : ∀ {S tr ns L k u σ v τ y z}, AJRun S tr ns L → ajHas L u σ → frFact (.var ⟨y,.fresh⟩) ∈ u.prems → asFr σ y = wN k → ajHas L v τ → frFact (.var ⟨z,.fresh⟩) ∈ v.prems → asFr τ z = wN k → u = v ∧ σ = τ ∧ y = z := by
    intro S tr ns L k u σ v τ y z h hu hy hkey hv hz hval
    have h1 : ajFr k u σ := by unfold ajFr; rw [←hkey]; exact Multiset.mem_map_of_mem (Fact.subst σ) hy
    have h2 : ajFr k v τ := by unfold ajFr; rw [←hval]; exact Multiset.mem_map_of_mem (Fact.subst τ) hz
    obtain ⟨rfl,rfl⟩ := ajLog_unique h k u σ v τ hu h1 hv h2
    refine ⟨rfl,rfl,?_⟩
    by_contra ne
    exact sjFresh_fields_distinct h hu hz hy (Ne.symm ne) hkey hval

def sjUses (k : String) (u : Rule) (σ : Subst) (z : String) : Prop := frFact (.var ⟨z,.fresh⟩) ∈ u.prems ∧ asFr σ z = wN k
abbrev sjAccess (tr : List (List Fact)) (id nr fk : Term) := (∃ i l, asAt tr i (sjFetch id) ∧ asAt tr l (sjRevF fk) ∧ l < i) ∨ asExists tr (spRComp nr) ∨ asExists tr (spCComp nr)

theorem sjSource_use : ∀ {k σ}, asFr σ "passphrase" = wN k → sjUses k asReg σ "passphrase" := by
    intro k σ hk; exact ⟨by simp [asReg,rule_Register_Source_Passphrase,frFact],hk⟩

theorem sjDH_challenge : ∀ {S tr ns L σ δ τ id nr p r c}, AJRun S tr ns L → ajHas L sjSend σ → ajHas L asReg δ → ajHas L rule_ServerChallenge τ → asFr σ "id" = wN id → asFr δ "passphrase" = wN p → asPub τ "NR" = wP nr → weq (asFr τ "id") (wN id) → asFr τ "r" = wN r → asFr τ "chall" = wN c → weq (asV σ "s_fetching_pk") (wG (sjSK p)) → sjA true nr p r c (sjChallengeTerm τ) := by
    intro S tr ns L σ δ τ id nr p r c h hs hd ht hi hp hn hti hr hc hG
    have hv := (ajLog_fact h _ _ hs).1
    obtain ⟨x,hx⟩ := (msrVal_const hv (v := ⟨"x",.fresh⟩)).1 rfl
    change asFr σ "x" = wN x at hx
    have hx' : ajFr x sjSend σ := by unfold ajFr; rw [←hx]; simp [sjSend,rule_Journalist_Send,Fact.subst,frFact]
    have hp' : ajFr p asReg δ := by unfold ajFr; rw [←hp]; simp [asReg,rule_Register_Source_Passphrase,Fact.subst,frFact]
    have hr' : ajFr r rule_ServerChallenge τ := by unfold ajFr; rw [←hr]; simp [rule_ServerChallenge,Fact.subst,frFact]
    have hpr := sdRoles_ne h hd ht hp' hr' (by decide)
    have hxp := sdRoles_ne h hs hd hx' hp' (by decide)
    have hxr := sdRoles_ne h hs ht hx' hr' (by decide)
    have he := (sjChallenge_origin h hs hi ht hti).2
    simp only [Forall2.cons_iff,Forall2.nil_iff,and_true] at he
    have hct : weq (sdChallengeSub τ).args[2] (sjSub σ).args[2] := he.2.2
    have he' := sjEq_data (d:=true) (nr:=nr) (p:=p) (r:=r) (c:=c) hct
    have hp2 (a b x y : sdData) (he : sdPack 0 1 a b = sdPack 0 1 x y) : a = x ∧ b = y := by
      have ha := congrArg (fun z => sdGet z 0) he
      have hb := congrArg (fun z => sdGet z 1) he
      rw [sdGet_pack_left 0 1 a b (by decide) (by decide),sdGet_pack_left 0 1 x y (by decide) (by decide)] at ha
      rw [sdGet_pack_right 0 1 a b (by decide) (by decide),sdGet_pack_right 0 1 x y (by decide) (by decide)] at hb
      exact ⟨ha,hb⟩
    let A : Term := wAE (ajJA σ) (asV σ "s_apke_pk") (wPair (wP "submission") (asFr σ "msg")) (asPub σ "NR") (asV σ "s_fetching_pk")
    let B : Term := wPE (asV σ "s_pke_pk") (wPair (wP "pk") (wPk (ajJA σ)))
    let E (t : Term) : sdData := sjDG nr p r c t
    change sdPack 0 1 (E (asV τ "ct1")) (sdPack 0 1 (E (asV τ "ct2")) (sdPack 0 1 (E (wG (asV τ "k2"))) (E (wG (asV τ "k1"))))) = sdPack 0 1 (E A) (sdPack 0 1 (E B) (sdPack 0 1 (E (wExp (asV σ "s_fetching_pk") (asFr σ "x"))) (E (wG (asFr σ "x"))))) at he'
    have ⟨h2,h1⟩ := hp2 _ _ _ _ (hp2 _ _ _ _ (hp2 _ _ _ _ he').2).2
    have heG : E (asV σ "s_fetching_pk") = E (wG (sjSK p)) := sjEq_data hG
    change E (wG (asV τ "k2")) = sdShift (E (asV σ "s_fetching_pk")) (E (asFr σ "x")) at h2
    rw [heG,hx] at h2
    rw [hx] at h1
    have ⟨hsafe,htag⟩ := sjDH_data nr p r c x hpr hxp hxr
    apply (sjShape true nr p r c).1 _ _ |>.2
    constructor
    · change sdSafe (sdShift (E (wG (asV τ "k1"))) (E (asFr τ "r")))
      rw [h1,hr]; exact hsafe
    · change sdSafe (sdPut (if sjKeyData true (sdPack 0 1 (E (asPub τ "NR")) (sdShift (E (wG (asV τ "k2"))) (E (asFr τ "r")))) 6 then 7 else 2) (E (asFr τ "chall")))
      rw [hn,h2,hr,hc]
      have h7 : E (wP nr) 7 = true := by
        change (true && true && (Const.pub nr == .pub nr)) = true
        simp
      have hk : sjKeyData true (sdPack 0 1 (E (wP nr)) (sdShift (sdShift (E (wG (sjSK p))) (E (wN x))) (E (wN r)))) 6 = true := by
        dsimp only [sjKeyData]
        rw [sdGet_pack_left 0 1 _ _ (by decide) (by decide),sdGet_pack_right 0 1 _ _ (by decide) (by decide)]
        change (E (wP nr) 7 && sdShift (E (wExp (wG (sjSK p)) (wN x))) (E (wN r)) 3) = true
        rw [h7,htag]; rfl
      rw [hk,if_pos rfl]
      exact sdSafe_put 7 _ (.inl rfl)

theorem sjOther_ssGuard : ∀ {S tr ns L σ u τ m}, AJRun S tr ns L → ajHas L sjSend σ → asFr σ "msg" = wN m → ajHas L u τ → (u = sjSend → τ ≠ σ) → ssGuard m m u τ := by
    intro S tr ns L σ u τ m h hs hm hu hne
    have hmsg : ajFr m sjSend σ := by unfold ajFr; rw [←hm]; simp [sjSend,rule_Journalist_Send,Fact.subst,frFact]
    have hfr : ∀ n, ajFr n u τ → ssSafe m m (wN n) := by
      intro n hn
      apply ssSafe_fresh.2
      have nh : n ≠ m := by
        intro hnm; subst n
        obtain ⟨e,e'⟩ := ajLog_unique h m u τ sjSend σ hu hn hs hmsg
        exact hne e e'
      exact ⟨nh,nh⟩
    have hv := (ajLog_fact h u τ hu).1
    refine ⟨fun n hn => .inl (hfr n hn),?_,?_,?_⟩
    · intro he; subst u
      obtain ⟨η,hη,hvη,hkey⟩ := ssReveal_keys_origin h hu
      by_cases e : asFr τ "j_eapke_sk" = wN m
      · have h1 := ajFresh_val_eq hvη (e ▸ hkey.symm)
        have h2 : ajFr m ssEReg η := by unfold ajFr; rw [←h1]; simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]
        exact (sdRole_cross h hs hmsg hη (.inl (by intro he; have hh := congrArg Rule.name he; simp [sjSend,ssEReg,rule_Journalist_Send,rule_Journalist_Register_Ephemeral_Key] at hh)) h2).elim
      · exact ssSafe_consts.2.1 hv e e
    · intro he; subst u
      obtain ⟨n,hn⟩ := (msrVal_const hv (v := ⟨"x",.fresh⟩)).1 rfl
      change asFr τ "x" = wN n at hn
      rw [hn]; apply hfr; unfold ajFr; rw [←hn]
      simp [rule_Source_Send,Fact.subst,frFact]
    · intro he; subst u
      obtain ⟨n,hn⟩ := (msrVal_const hv (v := ⟨"j_epke_sk",.fresh⟩)).1 rfl
      change asFr τ "j_epke_sk" = wN n at hn
      rw [hn]; apply hfr; unfold ajFr; rw [←hn]
      simp [ssEReg,rule_Journalist_Register_Ephemeral_Key,Fact.subst,frFact]

theorem sjKey_ne_other : ∀ {S tr ns L r c u σ y z}, AJRun S tr ns L → ajHas L u σ → sjUses r u σ y → sjUses c u σ z → u.name ≠ asReg.name → ∀ τ k, ajHas L asReg τ → asFr τ "passphrase" = wN k → k ≠ r ∧ k ≠ c := by
    intro S tr ns L r c u σ y z h hu hr hc hname τ k ht hk
    have hb := sjSource_use hk
    constructor
    · intro he; subst k
      exact hname (congrArg Rule.name (sjFresh_owned h hu hr.1 hr.2 ht hb.1 hb.2).1)
    · intro he; subst k
      exact hname (congrArg Rule.name (sjFresh_owned h hu hc.1 hc.2 ht hb.1 hb.2).1)

theorem sjMsg_use : ∀ {k σ}, asFr σ "msg" = wN k → sjUses k sjSend σ "msg" := by
    intro k σ hk; exact ⟨by simp [sjSend,rule_Journalist_Send,frFact],hk⟩

theorem sjLocal_rule : ∀ d nr p r c u σ, u ∈ thy.protocol → σ.valuation thy.sig → sjGuard d nr p r c u σ → sjLocal d nr p r c u σ := by
    intro d nr p r c u σ hr hv hg
    have hT1 {u : Rule} (h : u ∈ sjTransport1) (g : sjGuard d nr p r c u σ) := sjTransport_local1 d nr p r c u σ g h
    have hT2 {u : Rule} (h : u ∈ sjTransport2) (g : sjGuard d nr p r c u σ) := sjTransport_local2 d nr p r c u σ g h
    have hB {u : Rule} (h : u ∈ sjBuild) (g : sjGuard d nr p r c u σ) := sjBuild_local d nr p r c u σ hv g h
    rcases Theory.mem_allRules.1 hr with hp | rfl | rfl | rfl | rfl | ⟨a,ha,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (refine hT1 ?_ hg; simp [sjTransport1]; done) | (refine hT2 ?_ hg; simp [sjTransport2]; done) | (refine hB ?_ hg; simp [sjBuild]; done) | (refine sjSends_local d nr p r c _ σ hv hg ?_; simp; done) | (refine sjReply_local d nr p r c _ σ hv ?_; simp; done) | exact sjChallenge_local d nr p r c σ hg
    · intro hp g h; simp [MD.out,Fact.subst] at h; subst g; simpa [MD.out,sjMark,sjFields,sdPrivateClient,asFields,asSel,kFact,Fact.subst] using hp
    · intro hp g h; simp [MD.inn,Fact.subst] at h; subst g; simpa [MD.inn,sjMark,sjFields,sdPrivateClient,asFields,asSel,kFact,Fact.subst] using hp
    · have hh := sjGuard_field hg (z := toString "x." ++ Nat.repr 0) (by simp [MD.fresh,MD.x,frFact]) (fun _ => by decide) (fun _ => by decide) (fun _ => by decide)
      intro hp g h; simp [MD.fresh,MD.x,Fact.subst] at h; subst g; simpa [sjMark,sjFields,sdPrivateClient,asFields,asSel,kFact] using hh
    · have hh := sjVal_safe.2 (d:=d) (nr:=nr) (p:=p) (r:=r) (c:=c) (z := toString "x." ++ Nat.repr 0) hv
      intro hp g h; simp [MD.pub,MD.x,Fact.subst] at h; subst g; simpa [sjMark,sjFields,sdPrivateClient,asFields,asSel,kFact] using hh
    · exact sjLocal_fn d nr p r c a σ ha

theorem sjAction_parts : ∀ {id a b nr sk fk m σ}, asFE (ajJSub id a b nr sk fk m) (ajJAct σ) → weq id (asFr σ "id") ∧ weq nr (asPub σ "NR") ∧ weq sk (asV σ "s_apke_pk") ∧ weq fk (asV σ "s_fetching_pk") ∧ weq m (asFr σ "msg") := by
    intro id a b nr sk fk m σ h
    have q := h.2
    change asRC [id,a,b,nr,sk,fk,m] [asFr σ "id",wPk (ajJA σ),asV σ "j_eapke_pk",asPub σ "NR",asV σ "s_apke_pk",asV σ "s_fetching_pk",asFr σ "msg"] at q
    simp only [asRC,Forall2.cons_iff,Forall2.nil_iff,and_true] at q
    exact ⟨q.1,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2.1,q.2.2.2.2.2.2⟩

theorem sjCh_use : (∀ {k σ}, asFr σ "r" = wN k → sjUses k rule_ServerChallenge σ "r") ∧ (∀ {k σ}, asFr σ "chall" = wN k → sjUses k rule_ServerChallenge σ "chall") := by
    constructor <;> intro k σ hk <;> exact ⟨by simp [rule_ServerChallenge,frFact],hk⟩

theorem sjNo_chall : ∀ {S tr ns L T tl nl R nr p r c δ τ}, AJRun S tr ns L → AJRun T tl nl R → (∀ u σ, ajHas R u σ → ajHas L u σ) → ajHas L asReg δ → ajHas L rule_ServerChallenge τ → asFr δ "passphrase" = wN p → asFr τ "r" = wN r → asFr τ "chall" = wN c → sjA true nr p r c (sjChallengeTerm τ) → ¬asExists tl (sjRevF (wG (sjSK p))) → ¬asExists tl (spCComp (wP nr)) → ajNoPQ tl → ¬asExists tl (kFact (wN c)) := by
    intro S tr ns L T tl nl R nr p r c δ τ h h' hL hd ht hp hr hc hch hrev hcomp hpq
    have hP := sjSource_use hp
    have hR := sjCh_use.1 hr
    have hC := sjCh_use.2 hc
    refine (sjNoK_local (d:=true) (nr:=nr) (p:=p) (r:=r) (c:=c) h' ?_).2
    intro u σ hu
    have huL := hL _ _ hu
    have hv := (ajLog_fact h' _ _ hu).1
    refine sjLocal_rule true nr p r c u σ (ajLog_rule h' hu) hv ?_
    have hfr (z : String) (hz : frFact (.var ⟨z,.fresh⟩) ∈ u.prems) : (asFr σ z = wN p → u = asReg ∧ σ = δ ∧ z = "passphrase") ∧ (asFr σ z = wN r → u = rule_ServerChallenge ∧ σ = τ ∧ z = "r") ∧ (asFr σ z = wN c → u = rule_ServerChallenge ∧ σ = τ ∧ z = "chall") := by
      refine ⟨?_,?_,?_⟩ <;> intro hh
      · obtain ⟨e,e',e''⟩ := sjFresh_owned h hd hP.1 hP.2 huL hz hh
        exact ⟨e.symm,e'.symm,e''.symm⟩
      · obtain ⟨e,e',e''⟩ := sjFresh_owned h ht hR.1 hR.2 huL hz hh
        exact ⟨e.symm,e'.symm,e''.symm⟩
      · obtain ⟨e,e',e''⟩ := sjFresh_owned h ht hC.1 hC.2 huL hz hh
        exact ⟨e.symm,e'.symm,e''.symm⟩
    have hsafe (z : String) (hz : frFact (.var ⟨z,.fresh⟩) ∈ u.prems) (ha : ¬(u = asReg ∧ σ = δ ∧ z = "passphrase")) (hb : ¬(u = rule_ServerChallenge ∧ σ = τ ∧ z = "r")) (hc : ¬(u = rule_ServerChallenge ∧ σ = τ ∧ z = "chall")) : sjA true nr p r c (asFr σ z) := by
      obtain ⟨h1,h2,h3⟩ := hfr z hz
      exact sjVal_safe.1 hv (ha ∘ h1) (hb ∘ h2) (hc ∘ h3)
    obtain ⟨h1,h2,h3,h4,h5⟩ := sjKey_guards (d:=true) (nr:=nr) (p:=p) (r:=r) (c:=c) h' hu (fun ρ k hρ hρk _ => sjKey_ne_other h ht hR hC (by decide) ρ k (hL _ _ hρ) hρk) hrev
    refine ⟨?_,?_,?_,h1,h2,h3,h4,h5,?_,?_⟩
    · intro z hz
      by_cases hp' : asFr σ z = wN p
      · obtain ⟨e,_,e'⟩ := (hfr z hz).1 hp'
        exact .inr (.inl ⟨e,e'⟩)
      · by_cases hr' : asFr σ z = wN r
        · obtain ⟨e,_,e'⟩ := (hfr z hz).2.1 hr'
          exact .inr (.inr (.inr ⟨e,.inl e'⟩))
        · by_cases hc' : asFr σ z = wN c
          · obtain ⟨e,_,e'⟩ := (hfr z hz).2.2 hc'
            exact .inr (.inr (.inr ⟨e,.inr e'⟩))
          · exact .inl (sjVal_safe.1 hv hp' hr' hc')
    · intro he; subst u
      exact .inl (hsafe "msg" (by simp [sjSend,rule_Journalist_Send,frFact]) (by simp) (by simp) (by simp))
    · intro he; subst u
      by_cases e : σ = τ
      · subst σ; exact .inr hch
      · exact .inl ⟨hsafe "r" (by simp [rule_ServerChallenge,frFact]) (by simp) (fun he => e he.2.1) (fun he => e he.2.1),hsafe "chall" (by simp [rule_ServerChallenge,frFact]) (by simp) (fun he => e he.2.1) (fun he => e he.2.1)⟩
    · intro he htrue; subst u
      intro hname
      obtain ⟨i,hi⟩ := (ajLog_fact h' _ _ hu).2 (spCComp (asPub σ "Server")) (by simp [rule_ServerCompromise,Fact.subst,wF])
      exact hcomp ⟨i,asAt_eq hi ⟨rfl,.cons hname.symm .nil⟩⟩
    · intro he; subst u
      exact (ajLog_noPQ h' hpq _ hu).elim

theorem sjNo_apke : ∀ {S tr ns L σ δ p m}, AJRun S tr ns L → ajHas L sjSend σ → ajHas L asReg δ → asFr δ "passphrase" = wN p → asFr σ "msg" = wN m → weq (asV σ "s_apke_pk") (wPk (asSK p)) → ¬asExists tr (sjRevA (wPk (asSK p))) → ¬asExists tr (kFact (wN m)) := by
    intro S tr ns L σ δ p m h hs hd hp hm hk hrev
    have hP := sjSource_use hp
    have hM := sjMsg_use hm
    refine (sjNoK_local (d:=false) (nr:="") (p:=p) (r:=p) (c:=m) h ?_).2
    intro u τ hu
    have hv := (ajLog_fact h _ _ hu).1
    refine sjLocal_rule false "" p p m u τ (ajLog_rule h hu) hv ?_
    have hfr (z : String) (hz : frFact (.var ⟨z,.fresh⟩) ∈ u.prems) : (asFr τ z = wN p → u = asReg ∧ τ = δ ∧ z = "passphrase") ∧ (asFr τ z = wN m → u = sjSend ∧ τ = σ ∧ z = "msg") := by
      constructor <;> intro hh
      · obtain ⟨e,e',e''⟩ := sjFresh_owned h hd hP.1 hP.2 hu hz hh
        exact ⟨e.symm,e'.symm,e''.symm⟩
      · obtain ⟨e,e',e''⟩ := sjFresh_owned h hs hM.1 hM.2 hu hz hh
        exact ⟨e.symm,e'.symm,e''.symm⟩
    have hsafe (z : String) (hz : frFact (.var ⟨z,.fresh⟩) ∈ u.prems) (ha : ¬(u = asReg ∧ τ = δ ∧ z = "passphrase")) (hb : ¬(u = sjSend ∧ τ = σ ∧ z = "msg")) : sjA false "" p p m (asFr τ z) := by
      obtain ⟨h1,h2⟩ := hfr z hz
      exact sjVal_safe.1 hv (ha ∘ h1) (ha ∘ h1) (hb ∘ h2)
    have hkeys := sjKey_guards (d:=false) (nr:="") (p:=p) (r:=p) (c:=m) h hu (fun ρ k hρ hρk hne => ⟨hne,(sjKey_ne_other h hs hM hM (by decide) ρ k hρ hρk).2⟩) hrev
    obtain ⟨h1,h2,h3,h4,h5⟩ := hkeys
    refine ⟨?_,?_,?_,h1,h2,h3,h4,h5,by simp,by simp⟩
    · intro z hz
      by_cases hbad : asFr τ z = wN p
      · obtain ⟨e,_,e'⟩ := (hfr z hz).1 hbad
        exact .inr (.inl ⟨e,e'⟩)
      · by_cases hm' : asFr τ z = wN m
        · obtain ⟨e,_,e'⟩ := (hfr z hz).2 hm'
          exact .inr (.inr (.inl ⟨e,e'⟩))
        · exact .inl (sjVal_safe.1 hv hbad hbad hm')
    · intro he; subst u
      by_cases eq : τ = σ
      · subst τ; exact .inr (sjProtect_flag hk)
      · exact .inl (hsafe "msg" (by simp [sjSend,rule_Journalist_Send,frFact]) (by simp) (fun e => eq e.2.1))
    · intro he; subst u
      refine .inl ⟨hsafe "r" (by simp [rule_ServerChallenge,frFact]) (by simp) (by simp),hsafe "chall" (by simp [rule_ServerChallenge,frFact]) (by simp) (by simp)⟩

theorem sjFetch_guard : ∀ {S tr ns L σ δ υ id nr p}, AJRun S tr ns L → thy.Admissible (Trace.ofLists tr) → ajHas L sjSend σ → ajHas L asReg δ → ajHas L rule_ServerChallengeSuccess υ → asFr σ "id" = wN id → asFr δ "passphrase" = wN p → weq (asV σ "s_fetching_pk") (wG (sjSK p)) → (¬asExists tr (spCComp (wP nr))) → (¬ ∃ i l, asAt tr i (sjFetch (wN id)) ∧ asAt tr l (sjRevF (wG (sjSK p))) ∧ l < i) → spFetchGuard L (wN id) (wP nr) υ := by
    intro S tr ns L σ δ υ id nr p h had hσ hδ hυ hi hp hG hcomp hnf hUid hUnr
    obtain ⟨T,T',tl,nl,R,ri,acts,hpre,hs,hv,he,ha,hext,hL⟩ := spLog_step h hυ
    obtain ⟨τ,hτ,hvτ,hnr,hid,hchall⟩ := sdFetch_chall_prem hpre hs he
    obtain ⟨r,hr⟩ := (msrVal_const hvτ (v := ⟨"r",.fresh⟩)).1 rfl
    obtain ⟨c,hc⟩ := (msrVal_const hvτ (v := ⟨"chall",.fresh⟩)).1 rfl
    change asFr τ "r" = wN r at hr
    change asFr τ "chall" = wN c at hc
    have hτL := hL _ _ hτ
    have hnr' := spPub_val_eq hvτ (hnr.symm.trans hUnr)
    have hch := sjDH_challenge h hσ hδ hτL hi hp hnr' (hid.symm.trans hUid) hr hc hG
    have hpreP : asAt tr tl.length wPre := hext _ _ (ajAt_step he ha (by simp [rule_ServerChallengeSuccess,Fact.subst,wA]))
    have hFetched : asAt tr tl.length (sjFetch (wN id)) := by
      have h0 := hext _ _ (ajAt_step he ha (g := sdFetched υ) (by simp [rule_ServerChallengeSuccess,Fact.subst,wF]))
      exact asAt_eq h0 ⟨rfl,.cons hUid.symm .nil⟩
    have hearly : ¬ asExists tl (sjRevF (wG (sjSK p))) := by
      rintro ⟨i,hi⟩
      exact hnf ⟨tl.length,i,hFetched,hext _ _ (asAt_append.2 (.inl hi)),asAt_lt hi⟩
    have hcp : ¬ asExists tl (spCComp (wP nr)) := by
      rintro ⟨i,hi⟩
      exact hcomp ⟨i,hext _ _ (asAt_append.2 (.inl hi))⟩
    have hno := sjNo_chall h hpre hL hδ hτL hp hr hc hch hearly hcp (ajNoPQ_prefix had hext hpreP)
    rcases sdServerIn_prem hpre hs he with hq | ⟨i,hk⟩
    · obtain ⟨u,ρ,hρ,hmem,hsess⟩ := hq
      exact ⟨u,ρ,hL _ _ hρ,hmem,hsess⟩
    · exact (hno ⟨i,asAt_eq hk ⟨rfl,.cons ((hchall.trans (.of_eq hc)).symm) .nil⟩⟩).elim

theorem sjLeak_access : ∀ {S tr ns L σ δ id nr fk p m}, AJRun S tr ns L → thy.Admissible (Trace.ofLists tr) → ajHas L sjSend σ → ajHas L asReg δ → asFr δ "passphrase" = wN p → asFr σ "msg" = wN m → weq id (asFr σ "id") → weq nr (asPub σ "NR") → weq fk (asV σ "s_fetching_pk") → weq (asV σ "s_fetching_pk") (wG (sjSK p)) → asExists tr (kFact (wN m)) → sjAccess tr id nr fk := by
    classical
    intro S tr ns L σ δ id nr fk p m h had hσ hδ hp hm hi hnr hf hG hk
    by_contra hn
    have hv := (ajLog_fact h _ _ hσ).1
    obtain ⟨k,hki⟩ := (msrVal_const hv (v := ⟨"id",.fresh⟩)).1 rfl
    obtain ⟨a,ha⟩ := (msrVal_const hv (v := ⟨"NR",.pub⟩)).2 rfl
    change asFr σ "id" = wN k at hki
    change asPub σ "NR" = wP a at ha
    have hId := hi.trans (.of_eq hki)
    have hNR := hnr.trans (.of_eq ha)
    have hD := hf.trans hG
    have hC : ¬ asExists tr (spCComp (wP a)) := by
      rintro ⟨i,hi⟩; exact hn (.inr (.inr ⟨i,asAt_eq hi ⟨rfl,.cons hNR .nil⟩⟩))
    have hR : ¬ asExists tr (spRComp (wP a)) := by
      rintro ⟨i,hi⟩; exact hn (.inr (.inl ⟨i,asAt_eq hi ⟨rfl,.cons hNR .nil⟩⟩))
    have hF : ¬ ∃ i l, asAt tr i (sjFetch (wN k)) ∧ asAt tr l (sjRevF (wG (sjSK p))) ∧ l < i := by
      rintro ⟨i,l,hi,hl,hlt⟩
      exact hn (.inl ⟨i,l,asAt_eq hi ⟨rfl,.cons hId .nil⟩,asAt_eq hl ⟨rfl,.cons hD .nil⟩,hlt⟩)
    have hx : ssSafe m m (asFr σ "x") := by
      have hne := sjFresh_fields_distinct h hσ (z:="x") (y:="msg") (by simp [sjSend,rule_Journalist_Send,frFact]) (sjMsg_use hm).1 (by decide) hm
      exact ssSafe_consts.2.1 hv hne hne
    have hloc : ∀ u τ, ajHas L u τ → spLocal m L (wN k) (wP a) u τ := by
      intro u τ hu
      by_cases hmatch : u = sjSend ∧ τ = σ
      · obtain ⟨rfl,rfl⟩ := hmatch
        exact sjSp_send _ _ _ _ _ hv (.of_eq hki) (.of_eq ha) hx
      · apply spGeneral_local h hu (sjOther_ssGuard h hσ hm hu (fun he hτ => hmatch ⟨he,hτ⟩))
        · intro he; subst u; exact (spComp_guards h hC hR).1 hu
        · intro he; subst u; exact (spComp_guards h hC hR).2 hu
        · intro he; subst u; exact sjFetch_guard h had hσ hδ hu hki hp hG hC hF
    exact (spNoK_of_local h hloc).2 hk

theorem sjSecrecy_raw : ∀ {S tr ns j id a b nr sk fk m}, ASRun S tr ns → thy.Admissible (Trace.ofLists tr) → asAt tr j (ajJSub id a b nr sk fk m) → asExists tr (kFact m) → asExists tr (wF "Source" [sk]) → asBefore tr j (sjRevA sk) ∨ (asExists tr (sjRevA sk) ∧ sjAccess tr id nr fk) := by
    classical
    intro S tr ns j id a b nr sk fk m h had hj hk hsource
    by_cases hr : asBefore tr j (sjRevA sk)
    · exact .inl hr
    right
    obtain ⟨L,hL⟩ := ajRun_log h
    obtain ⟨σ,δ,p,hσ,hδ,hp,hrow,hsk,hfk⟩ := sjCertified hL had hj hsource hr
    obtain ⟨hid,hnr,hsk',hfk',hm⟩ := sjAction_parts hrow
    have hv := (ajLog_fact hL _ _ hσ).1
    obtain ⟨k,hk'⟩ := (msrVal_const hv (v:=⟨"msg",.fresh⟩)).1 rfl
    change asFr σ "msg" = wN k at hk'
    have hK : asExists tr (kFact (wN k)) := by
      obtain ⟨i,hi⟩ := hk
      exact ⟨i,asAt_eq hi ⟨rfl,.cons (hm.trans (.of_eq hk')).symm .nil⟩⟩
    refine ⟨?_,sjLeak_access hL had hσ hδ hp hk' hid hnr hfk' hfk hK⟩
    by_contra hno
    have hno' : ¬asExists tr (sjRevA (wPk (asSK p))) := by
      rintro ⟨i,hi⟩
      exact hno ⟨i,asAt_eq hi ⟨rfl,.cons hsk .nil⟩⟩
    exact sjNo_apke hL hσ hδ hp hk' (hsk'.symm.trans hsk) hno' hK

namespace MSR_verified_aux
set_option maxHeartbeats 8000000

theorem msrStatic_all : ∀ r ∈ thy.protocol, msrClean r ∧ msrNoFr r := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [msrClean, msrNoFr, Fact.subTerms, Term.argSubTerms, Term.subTerms, Term.isFreshName, or_imp, forall_and, rule_APKE_MessageSpaceAdversary, rule_APKE_OutsiderAuth1, rule_PKE_MessageSpaceAdversary, rule_ClientOut, rule_ServerOut, rule_ClientToServer, rule_ServerToClient, rule_AdversaryClientOut, rule_ServerCompromise, rule_Snapshot, rule_ServerToAdversaryClient, rule_ServerAdversaryFromClient, rule_ServerAdversaryToClient, rule_PQAttackerStart, rule_PQAttacker, rule_Register_Newsroom_Key, rule_Reveal_Newsroom_Key, rule_Register_Source_Passphrase, rule_Reveal_Source_Passphrase, rule_Reveal_Source_Fetching, rule_Reveal_Source_PKE, rule_Reveal_Source_APKE, rule_Journalist_Enrollment, rule_Reveal_Journalist_SIG_Key, rule_Reveal_Journalist_Fetching, rule_Reveal_Journalist_APKE, rule_Journalist_Register_Ephemeral_Key, rule_Reveal_Journalist_EPKE, rule_Reveal_Journalist_EAPKE, rule_Source_Send, rule_Source_Query, rule_Source_ChallengeResponse, rule_Source_Recv, rule_Journalist_Query, rule_Journalist_ChallengeResponse, rule_Journalist_Recv, rule_Journalist_Send, rule_ServerChallenge, rule_ServerChallengeSuccess, rule_AdversarySubmit, rule_SubmissionAccess]
  · simp [MD.out, MD.x, kFact, msrClean, msrNoFr, Fact.subTerms, Term.argSubTerms, Term.subTerms, Term.isFreshName, or_imp, forall_and]
  · simp [MD.inn, MD.x, kFact, msrClean, msrNoFr, Fact.subTerms, Term.argSubTerms, Term.subTerms, Term.isFreshName, or_imp, forall_and]
  · simp [MD.fresh, MD.x, kFact, frFact, msrClean, msrNoFr, Fact.subTerms, Term.argSubTerms, Term.subTerms, Term.isFreshName, or_imp, forall_and]
  · simp [MD.pub, MD.x, kFact, msrClean, msrNoFr, Fact.subTerms, Term.argSubTerms, Term.subTerms, Term.isFreshName, or_imp, forall_and]
  · exact ⟨(msrMDfn_props f hf).1, (msrMDfn_props f hf).2.1⟩

theorem msrDepends_all : ∀ r ∈ thy.protocol, msrDepends r := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      intro σ τ hσ hτ hpub hp
      simp [rule_APKE_MessageSpaceAdversary, rule_APKE_OutsiderAuth1, rule_PKE_MessageSpaceAdversary, rule_ClientOut, rule_ServerOut, rule_ClientToServer, rule_ServerToClient, rule_AdversaryClientOut, rule_ServerCompromise, rule_Snapshot, rule_ServerToAdversaryClient, rule_ServerAdversaryFromClient, rule_ServerAdversaryToClient, rule_PQAttackerStart, rule_PQAttacker, rule_Register_Newsroom_Key, rule_Reveal_Newsroom_Key, rule_Register_Source_Passphrase, rule_Reveal_Source_Passphrase, rule_Reveal_Source_Fetching, rule_Reveal_Source_PKE, rule_Reveal_Source_APKE, rule_Journalist_Enrollment, rule_Reveal_Journalist_SIG_Key, rule_Reveal_Journalist_Fetching, rule_Reveal_Journalist_APKE, rule_Journalist_Register_Ephemeral_Key, rule_Reveal_Journalist_EPKE, rule_Reveal_Journalist_EAPKE, rule_Source_Send, rule_Source_Query, rule_Source_ChallengeResponse, rule_Source_Recv, rule_Journalist_Query, rule_Journalist_ChallengeResponse, rule_Journalist_Recv, rule_Journalist_Send, rule_ServerChallenge, rule_ServerChallengeSuccess, rule_AdversarySubmit, rule_SubmissionAccess, msrSame, or_imp, forall_and] at hp ⊢
      repeat' (rw [msrRel_pair hσ.2 hτ.2] at hp <;> try solve | simp [msrMsg, Term.wellSorted, thy])
      try simp only [and_assoc] at hp ⊢
      repeat' (obtain ⟨h, hp⟩ := hp)
      repeat' first
      | assumption
      | exact hpub _
      | exact EqE.refl _
      | apply And.intro
      | refine msrCong hσ.2 hτ.2 (by simp [msrMsg, Term.wellSorted, thy]) ?_
        simp [List.forall_mem_cons]
      | apply msrRel_pk_fresh hσ hτ
        assumption
      | refine msrRel_senc hσ.2 hτ.2 ?_ ?_ (by assumption) ?_ <;> try solve | simp [msrMsg, Term.wellSorted, thy]
  · intro σ τ hσ hτ hpub hp; simpa [MD.out, kFact, msrSame] using hp
  · intro σ τ hσ hτ hpub hp; simpa [MD.inn, kFact, msrSame] using hp
  · intro σ τ hσ hτ hpub hp; simpa [MD.fresh, frFact, kFact, msrSame] using hp
  · intro σ τ hσ hτ hpub hp
    simp [MD.pub, MD.x, kFact, msrSame]
    exact hpub _
  · exact (msrMDfn_props f hf).2.2
end MSR_verified_aux

open MSR_verified_aux in
theorem MSR_verified : thy.MSR := by
  refine ⟨fun r hr => (msrStatic_all r hr).1, ?_, msr3_of_dep (fun r hr => ⟨(msrStatic_all r hr).1, msrDepends_all r hr⟩)⟩
  intro r hr x hx
  exact (msrStatic_all r hr).2 _ hx rfl

namespace Executability_verified_aux
set_option maxHeartbeats 20000000
set_option maxRecDepth 5000

theorem wFinalProg : WGood [] [] wProg := by
  repeat' (first | exact WGood.nil _ _ | refine WGood.new _ (by decide) ?_ | refine WGood.step _ ?_ (by decide) (by decide) ?_)
  all_goals
    unfold WMove.ok
    refine ⟨?_, Subst.valuation_ofList _ (by simp [thy,Term.wellSorted,msrPair,msrSenc]), ?_, by decide, by decide⟩
    · first | exact Theory.md_mem_allRules (MD.out_mem _) | exact Theory.md_mem_allRules (MD.inn_mem _) | exact Theory.md_mem_allRules (MD.fn_mem (by simp [thy])) | exact Theory.mem_allRules_of_mem (by simp [thy])
    · first | exact Rule.EqE.refl _ _ _ | refine ⟨rfl, ?_, ?_, ?_⟩
      all_goals first | exact FactMultiset.EqE.refl _ _ _ | (apply FactMultiset.EqE.of_forall2; repeat' (first | exact List.Forall₂.nil | apply List.Forall₂.cons))
      all_goals first | exact Fact.EqE.refl _ _ _ | refine ⟨rfl,?_⟩
      all_goals repeat' (first | exact List.Forall₂.nil | apply List.Forall₂.cons)
      all_goals
        repeat' (first
          | exact EqE.refl _
          | apply wFstEq <;> simp [msrMsg,thy,Term.wellSorted,msrPair]
          | apply wSndEq <;> simp [msrMsg,thy,Term.wellSorted,msrPair]
          | apply wExpAx <;> simp [msrMsg,thy,Term.wellSorted,msrPair]
          | apply EqE.symm; apply wExpAx <;> simp [msrMsg,thy,Term.wellSorted,msrPair]
          | apply wExpRotate <;> simp [msrMsg,thy,Term.wellSorted,msrPair]
          | (refine EqE.app _ ?_ (by simp [thy,Term.wellSorted,msrPair,msrSenc]) (by simp [thy,Term.wellSorted,msrPair,msrSenc]); repeat' (first | exact List.Forall₂.nil | apply List.Forall₂.cons)))

theorem wFinalFormula : lemma_Executability.holds thy.equations thy.sig (Trace.ofLists wTrace) := by
  intro θ
  refine ⟨wTime (((75 : Nat) : Rat) + 1),wTime (((37 : Nat) : Rat) + 1),wTime (((39 : Nat) : Rat) + 1),wTime (((58 : Nat) : Rat) + 1),wDom (wG wSF) ?_ (by decide),wDom (wPk wSA) ?_ (by decide),wDom (wPk wJA) ?_ (by decide),wDom wNR ?_ (by decide),wDom (wN "srs") ?_ (by decide),wDom (wN "jm") ?_ (by decide),wDom (wN "si") ?_ (by decide),wDom (wPk wJEA) ?_ (by decide),wDom (wG wJF) ?_ (by decide),wDom (wN "sm") ?_ (by decide),wDom (wN "ss") ?_ (by decide),wDom (wN "jr") ?_ (by decide),wDom (wN "ji") ?_ (by decide),wDom (wG wSF) ?_ (by decide),wDom (wN "jsess") ?_ (by decide),?_⟩ <;> try solve | simp [msrMsg,thy,Term.wellSorted,msrPair]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · refine wAt_intro _ _ _ 75 wRecvAction (by rfl) ⟨_,by rfl,by decide⟩ ?_
    exact Fact.EqE.refl _ _ wRecvAction
  · refine wAt_intro _ _ _ 75 (wSS (wN "srs")) (by rfl) ⟨_,by rfl,by decide⟩ ?_
    exact Fact.EqE.refl _ _ (wSS (wN "srs"))
  · refine wAt_intro _ _ _ 37 wSendAction (by rfl) ⟨_,by rfl,by decide⟩ ?_
    exact Fact.EqE.refl _ _ wSendAction
  · refine wAt_intro _ _ _ 37 (wSS (wN "ss")) (by rfl) ⟨_,by rfl,by decide⟩ ?_
    exact Fact.EqE.refl _ _ (wSS (wN "ss"))
  · refine wAt_intro _ _ _ 39 (wF "JournalistQuery" [wN "jr"]) (by rfl) ⟨_,by rfl,by decide⟩ ?_
    exact Fact.EqE.refl _ _ (wF "JournalistQuery" [wN "jr"])
  · refine wAt_intro _ _ _ 58 wJSendAction (by rfl) ⟨_,by rfl,by decide⟩ ?_
    exact Fact.EqE.refl _ _ wJSendAction
  · refine wAt_intro _ _ _ 58 (wJSession (wN "jsess")) (by rfl) ⟨_,by rfl,by decide⟩ ?_
    exact Fact.EqE.refl _ _ (wJSession (wN "jsess"))
  · intro s x hx
    exact wSessions.1 _ _ hx
  · intro s x hx
    exact wSessions.2 _ _ hx
  · rintro ⟨x,hx⟩
    exact wNoActivity _ _ hx
end Executability_verified_aux

open Executability_verified_aux in
theorem Executability_verified : thy.ExistsTrace lemma_Executability := by
  obtain ⟨S,ns,h⟩ := wGood_run wFinalProg (Run.nil (E := thy.equations) (sig := thy.sig) (R := thy.protocol))
  change Run thy.equations thy.sig thy.protocol S (wProg.map WOp.act) ns at h
  rw [wTrace_patch] at h
  refine ⟨_,_,Theory.traces_of_run h,?_,wFinalFormula⟩
  intro φ hφ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wRest_consAP
  · exact wRest_correctA
  · exact wRest_authA
  · exact wRest_consPK
  · exact wRest_correctP
  · exact wRest_miscA.1
  · exact wRest_miscA.2
  · exact wRest_eq
  · exact wRest_once

theorem Agreement_Source_verified : thy.AllTraces lemma_Agreement_Source := by
  intro n tr htr had
  obtain ⟨S, tl, ns, hr, hl⟩ := (Theory.traces_iff_run _ _).1 htr
  have hlen := congrArg List.length hl
  simp only [Vector.length_toList,List.length_map] at hlen
  subst n
  have htr' : tr = Trace.ofLists tl := Vector.toList_inj.mp (hl.trans (Trace.ofLists_toList _).symm)
  subst tr
  have htlt {θ : Valuation thy.sig} {i j : Nat} (hij : i < j) (hx : θ.1 ⟨"x",.temp⟩ = tp (i+1)) (ht : θ.1 ⟨"t",.temp⟩ = tp (j+1)) : θ.time "x" < θ.time "t" := by
    rw [Valuation.time_of_eq hx,Valuation.time_of_eq ht]
    exact Rat.add_lt_add_right.2 (Rat.natCast_lt_natCast.2 hij)
  intro θ a b c d e m t h
  obtain ⟨k,ht,hk⟩ := (Formula.sat_act thy.equations thy.sig tl _ "t" _).1 h
  have htime : t.1 = tp (k+1) := ht
  have hjr : asAt tl k (asReceive a.1 b.1 c.1 d.1 e.1 m.1) := hk
  rcases asAgreement_raw (asNormal hr) had hjr with (⟨id,j,hlt,hj⟩ | hn) | ⟨j,hlt,hj⟩
  · left; left; left
    refine ⟨id,wTime (j+1),?_,?_⟩
    · exact asAtom_ground rfl rfl hj
    · exact htlt hlt rfl htime
  · left; left; right
    rintro ⟨u, hu⟩
    obtain ⟨j,_,hj⟩ := (Formula.sat_act thy.equations thy.sig tl _ "x" _).1 hu
    exact hn ⟨j,hj⟩
  · right
    refine ⟨wTime (j+1),?_,?_⟩
    · exact asAtom_ground rfl rfl hj
    · exact htlt hlt rfl htime

theorem Agreement_Journalist_verified : thy.AllTraces lemma_Agreement_Journalist := by
  intro n tr htr had
  obtain ⟨S,tl,ns,hr,hl⟩ := (Theory.traces_iff_run _ _).1 htr
  have hlen := congrArg List.length hl
  simp only [Vector.length_toList,List.length_map] at hlen
  subst n
  have htr' : tr = Trace.ofLists tl := Vector.toList_inj.mp (hl.trans (Trace.ofLists_toList _).symm)
  subst tr
  have htlt {θ : Valuation thy.sig} {i j : Nat} (hij : i < j) (hx : θ.1 ⟨"x",.temp⟩ = tp (i+1)) (ht : θ.1 ⟨"t",.temp⟩ = tp (j+1)) : θ.time "x" < θ.time "t" := by
    rw [Valuation.time_of_eq hx,Valuation.time_of_eq ht]
    exact Rat.add_lt_add_right.2 (Rat.natCast_lt_natCast.2 hij)
  intro θ c d a b m t h
  obtain ⟨k,ht,hk⟩ := (Formula.sat_act thy.equations thy.sig tl _ "t" _).1 h
  have htime : t.1 = tp (k+1) := ht
  have hrec : asAt tl k (ajRecv a.1 b.1 c.1 d.1 m.1) := hk
  rcases ajAgreement_raw (asNormal hr) had hrec with (((⟨id,eph,j,hlt,hj⟩ | ⟨j,hlt,hj⟩) | ⟨j,hlt,hj⟩) | ⟨p,j,hlt,hj⟩) | ⟨j,hlt,hj⟩
  · left; left; left; left
    refine ⟨id,eph,wTime (j+1),?_,?_⟩
    · exact asAtom_ground rfl rfl hj
    · exact htlt hlt rfl htime
  · left; left; left; right
    refine ⟨wTime (j+1),?_,?_⟩
    · exact asAtom_ground rfl rfl hj
    · exact htlt hlt rfl htime
  · left; left; right
    refine ⟨wTime (j+1),?_,?_⟩
    · exact asAtom_ground rfl rfl hj
    · exact htlt hlt rfl htime
  · left; right
    refine ⟨p,wTime (j+1),?_,?_⟩
    · exact asAtom_ground rfl rfl hj
    · exact htlt hlt rfl htime
  · right
    refine ⟨wTime (j+1),?_,?_⟩
    · exact asAtom_ground rfl rfl hj
    · exact htlt hlt rfl htime

theorem Secrecy_SourceSubmission_verified : thy.AllTraces lemma_Secrecy_SourceSubmission := by
  exact ssFormula_of_access spAccess_raw

theorem Secrecy_JournalistSubmission_verified : thy.AllTraces lemma_Secrecy_JournalistSubmission := by
    classical
    intro n tr htr had
    obtain ⟨S,tl,ns,hr,hl⟩ := (Theory.traces_iff_run _ _).1 htr
    have hlen := congrArg List.length hl
    simp only [Vector.length_toList,List.length_map] at hlen
    subst n
    have htr' : tr = Trace.ofLists tl := Vector.toList_inj.mp (hl.trans (Trace.ofLists_toList _).symm)
    subst tr
    have htlt {θ : Valuation thy.sig} {x y : String} {i j : Nat} (hij : i < j) (hx : θ.1 ⟨x,.temp⟩ = tp (i+1)) (ht : θ.1 ⟨y,.temp⟩ = tp (j+1)) : θ.time x < θ.time y := by
      rw [Valuation.time_of_eq hx,Valuation.time_of_eq ht]
      exact Rat.add_lt_add_right.2 (Rat.natCast_lt_natCast.2 hij)
    intro θ id a b nr fk sk m t ht
    obtain ⟨j,hj,hs⟩ := (Formula.sat_act thy.equations thy.sig tl _ "t" _).1 ht
    have hj' : t.1 = tp (j+1) := hj
    have hs' : asAt tl j (ajJSub id.1 a.1 b.1 nr.1 sk.1 fk.1 m.1) := hs
    by_cases hk : asExists tl (kFact m.1)
    · by_cases hsource : asExists tl (wF "Source" [sk.1])
      · right
        rcases sjSecrecy_raw (asNormal hr) had hs' hk hsource with ⟨i,hi,hrev⟩ | ⟨⟨r,hrev⟩,ha⟩
        · refine ⟨wTime (i+1),asAtom_ground rfl rfl hrev,?_⟩
          left; left; left; left
          exact htlt hi rfl hj'
        · refine ⟨wTime (r+1),asAtom_ground rfl rfl hrev,?_⟩
          rcases ha with ⟨i,l,hi,hl,hlt⟩ | ⟨i,hi⟩ | ⟨i,hi⟩
          · left; left; left; right
            exact ⟨wTime (i+1),wTime (l+1),⟨asAtom_ground rfl rfl hi,asAtom_ground rfl rfl hl⟩,htlt hlt rfl rfl⟩
          · left; right
            exact ⟨wTime (i+1),asAtom_ground rfl rfl hi⟩
          · right
            exact ⟨wTime (i+1),asAtom_ground rfl rfl hi⟩
      · left; right
        rintro ⟨u,hu⟩
        obtain ⟨i,_,hh⟩ := (Formula.sat_act thy.equations thy.sig tl _ "x" _).1 hu
        exact hsource ⟨i,hh⟩
    · left; left
      rintro ⟨u,hu⟩
      obtain ⟨i,_,hh⟩ := (Formula.sat_act thy.equations thy.sig tl _ "x" _).1 hu
      exact hk ⟨i,hh⟩

end LM_SecureDrop

#print axioms LM_SecureDrop.MSR_verified
#print axioms LM_SecureDrop.Executability_verified
#print axioms LM_SecureDrop.Agreement_Source_verified
#print axioms LM_SecureDrop.Agreement_Journalist_verified
#print axioms LM_SecureDrop.Secrecy_SourceSubmission_verified
#print axioms LM_SecureDrop.Secrecy_JournalistSubmission_verified
