import TamarinLib
open TamarinLib

namespace LM_SRP6a

/-- Tamarin rule:
  rule Register:
      let
          x = h(<~s, h(<$I, ~pw>)>)
          v = pow('g', x)
      in
      [ Fr(~pw), Fr(~s) ]
    --[ Register($I, $S) ]->
      [ !Pwd($I, $S, ~pw), !Verifier($S, $I, ~s, v) ]
-/

def rule_Register : Rule where
  name := "Register"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"pw", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"s", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Register", false, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"S", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Pwd", true, 3⟩, [.var ⟨"I", .pub⟩, .var ⟨"S", .pub⟩, .var ⟨"pw", .fresh⟩]⟩,
     ⟨⟨"Verifier", true, 4⟩, [.var ⟨"S", .pub⟩, .var ⟨"I", .pub⟩, .var ⟨"s", .fresh⟩, .app ⟨"pow", 2⟩ [.const (.pub "g"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s", .fresh⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .var ⟨"pw", .fresh⟩]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_password:
      [ !Pwd(I, S, pw) ]
    --[ RevealPw(I) ]->
      [ Out(pw) ]
-/

def rule_Reveal_password : Rule where
  name := "Reveal_password"
  prems := ([⟨⟨"Pwd", true, 3⟩, [.var ⟨"I", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"pw", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"RevealPw", false, 1⟩, [.var ⟨"I", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"pw", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_verifier:
      [ !Verifier(S, I, s, v) ]
    --[ RevealVerifier(S, I) ]->
      [ Out(<s, v>) ]
-/

def rule_Reveal_verifier : Rule where
  name := "Reveal_verifier"
  prems := ([⟨⟨"Verifier", true, 4⟩, [.var ⟨"S", .msg⟩, .var ⟨"I", .msg⟩, .var ⟨"s", .msg⟩, .var ⟨"v", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"RevealVerifier", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"I", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"v", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Client_1:
      [ !Pwd($I, $S, pw), Fr(~a) ]
    --[ ]->
      [ Client_1($I, $S, pw, ~a), Out(<$I, pow('g', ~a)>) ]
-/

def rule_Client_1 : Rule where
  name := "Client_1"
  prems := ([⟨⟨"Pwd", true, 3⟩, [.var ⟨"I", .pub⟩, .var ⟨"S", .pub⟩, .var ⟨"pw", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"a", .fresh⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Client_1", false, 4⟩, [.var ⟨"I", .pub⟩, .var ⟨"S", .pub⟩, .var ⟨"pw", .msg⟩, .var ⟨"a", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"a", .fresh⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Server_1:
      let
          k = h(<'N', 'g'>)
          B = gadd(gmul(k, v), pow('g', ~b))
      in
      [ !Verifier($S, $I, s, v), In(<$I, A>), Fr(~b) ]
    --[ Neq(A, gzero) ]->
      [ Server_1($S, $I, s, v, A, ~b), Out(<s, B>) ]
-/

def rule_Server_1 : Rule where
  name := "Server_1"
  prems := ([⟨⟨"Verifier", true, 4⟩, [.var ⟨"S", .pub⟩, .var ⟨"I", .pub⟩, .var ⟨"s", .msg⟩, .var ⟨"v", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .var ⟨"A", .msg⟩]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"b", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Neq", false, 2⟩, [.var ⟨"A", .msg⟩, .app ⟨"gzero", 0⟩ []]⟩] : List Fact)
  concs := ([⟨⟨"Server_1", false, 6⟩, [.var ⟨"S", .pub⟩, .var ⟨"I", .pub⟩, .var ⟨"s", .msg⟩, .var ⟨"v", .msg⟩, .var ⟨"A", .msg⟩, .var ⟨"b", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"gadd", 2⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .var ⟨"v", .msg⟩], .app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"b", .fresh⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Client_2:
      let
          k = h(<'N', 'g'>)
          A = pow('g', ~a)
          x = h(<s, h(<$I, pw>)>)
          u = h(<A, B>)
          Sc = pow(gadd(B, gneg(gmul(k, pow('g', x)))), eadd(~a, emul(u, x)))
          K = h(Sc)
          M1 = h(<'M1', $I, s, A, B, K>)
      in
      [ Client_1($I, $S, pw, ~a), In(<s, B>) ]
    --[ Neq(B, gzero), ClientConfirm($I, $S, K) ]->
      [ Client_2($I, $S, A, M1, K), Out(M1) ]
-/

def rule_Client_2 : Rule where
  name := "Client_2"
  prems := ([⟨⟨"Client_1", false, 4⟩, [.var ⟨"I", .pub⟩, .var ⟨"S", .pub⟩, .var ⟨"pw", .msg⟩, .var ⟨"a", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"B", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Neq", false, 2⟩, [.var ⟨"B", .msg⟩, .app ⟨"gzero", 0⟩ []]⟩,
     ⟨⟨"ClientConfirm", false, 3⟩, [.var ⟨"I", .pub⟩, .var ⟨"S", .pub⟩, .app ⟨"h", 1⟩ [.app ⟨"pow", 2⟩ [.app ⟨"gadd", 2⟩ [.var ⟨"B", .msg⟩, .app ⟨"gneg", 1⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .app ⟨"pow", 2⟩ [.const (.pub "g"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .var ⟨"pw", .msg⟩]]]]]]]], .app ⟨"eadd", 2⟩ [.var ⟨"a", .fresh⟩, .app ⟨"emul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"a", .fresh⟩], .var ⟨"B", .msg⟩]], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .var ⟨"pw", .msg⟩]]]]]]]]]⟩] : List Fact)
  concs := ([⟨⟨"Client_2", false, 5⟩, [.var ⟨"I", .pub⟩, .var ⟨"S", .pub⟩, .app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"a", .fresh⟩], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "M1"), .app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"a", .fresh⟩], .app ⟨"pair", 2⟩ [.var ⟨"B", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pow", 2⟩ [.app ⟨"gadd", 2⟩ [.var ⟨"B", .msg⟩, .app ⟨"gneg", 1⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .app ⟨"pow", 2⟩ [.const (.pub "g"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .var ⟨"pw", .msg⟩]]]]]]]], .app ⟨"eadd", 2⟩ [.var ⟨"a", .fresh⟩, .app ⟨"emul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"a", .fresh⟩], .var ⟨"B", .msg⟩]], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .var ⟨"pw", .msg⟩]]]]]]]]]]]]]], .app ⟨"h", 1⟩ [.app ⟨"pow", 2⟩ [.app ⟨"gadd", 2⟩ [.var ⟨"B", .msg⟩, .app ⟨"gneg", 1⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .app ⟨"pow", 2⟩ [.const (.pub "g"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .var ⟨"pw", .msg⟩]]]]]]]], .app ⟨"eadd", 2⟩ [.var ⟨"a", .fresh⟩, .app ⟨"emul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"a", .fresh⟩], .var ⟨"B", .msg⟩]], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .var ⟨"pw", .msg⟩]]]]]]]]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "M1"), .app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"a", .fresh⟩], .app ⟨"pair", 2⟩ [.var ⟨"B", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pow", 2⟩ [.app ⟨"gadd", 2⟩ [.var ⟨"B", .msg⟩, .app ⟨"gneg", 1⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .app ⟨"pow", 2⟩ [.const (.pub "g"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .var ⟨"pw", .msg⟩]]]]]]]], .app ⟨"eadd", 2⟩ [.var ⟨"a", .fresh⟩, .app ⟨"emul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"a", .fresh⟩], .var ⟨"B", .msg⟩]], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .var ⟨"pw", .msg⟩]]]]]]]]]]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Server_2:
      let
          k = h(<'N', 'g'>)
          B = gadd(gmul(k, v), pow('g', ~b))
          u = h(<A, B>)
          Ss = pow(gmul(A, pow(v, u)), ~b)
          K = h(Ss)
          M1 = h(<'M1', $I, s, A, B, K>)
      in
      [ Server_1($S, $I, s, v, A, ~b), In(M1) ]
    --[ ServerAccept($S, $I, K) ]->
      [ Out(h(<A, M1, K>)) ]
-/

def rule_Server_2 : Rule where
  name := "Server_2"
  prems := ([⟨⟨"Server_1", false, 6⟩, [.var ⟨"S", .pub⟩, .var ⟨"I", .pub⟩, .var ⟨"s", .msg⟩, .var ⟨"v", .msg⟩, .var ⟨"A", .msg⟩, .var ⟨"b", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "M1"), .app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"gadd", 2⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .var ⟨"v", .msg⟩], .app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"b", .fresh⟩]], .app ⟨"h", 1⟩ [.app ⟨"pow", 2⟩ [.app ⟨"gmul", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pow", 2⟩ [.var ⟨"v", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"gadd", 2⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .var ⟨"v", .msg⟩], .app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"b", .fresh⟩]]]]]], .var ⟨"b", .fresh⟩]]]]]]]]]⟩] : List Fact)
  acts := ([⟨⟨"ServerAccept", false, 3⟩, [.var ⟨"S", .pub⟩, .var ⟨"I", .pub⟩, .app ⟨"h", 1⟩ [.app ⟨"pow", 2⟩ [.app ⟨"gmul", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pow", 2⟩ [.var ⟨"v", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"gadd", 2⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .var ⟨"v", .msg⟩], .app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"b", .fresh⟩]]]]]], .var ⟨"b", .fresh⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "M1"), .app ⟨"pair", 2⟩ [.var ⟨"I", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"gadd", 2⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .var ⟨"v", .msg⟩], .app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"b", .fresh⟩]], .app ⟨"h", 1⟩ [.app ⟨"pow", 2⟩ [.app ⟨"gmul", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pow", 2⟩ [.var ⟨"v", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"gadd", 2⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .var ⟨"v", .msg⟩], .app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"b", .fresh⟩]]]]]], .var ⟨"b", .fresh⟩]]]]]]]], .app ⟨"h", 1⟩ [.app ⟨"pow", 2⟩ [.app ⟨"gmul", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pow", 2⟩ [.var ⟨"v", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"gadd", 2⟩ [.app ⟨"gmul", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.const (.pub "N"), .const (.pub "g")]], .var ⟨"v", .msg⟩], .app ⟨"pow", 2⟩ [.const (.pub "g"), .var ⟨"b", .fresh⟩]]]]]], .var ⟨"b", .fresh⟩]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Client_3:
      [ Client_2($I, $S, A, M1, K), In(h(<A, M1, K>)) ]
    --[ ClientAccept($I, $S, K) ]->
      [ ]
-/

def rule_Client_3 : Rule where
  name := "Client_3"
  prems := ([⟨⟨"Client_2", false, 5⟩, [.var ⟨"I", .pub⟩, .var ⟨"S", .pub⟩, .var ⟨"A", .msg⟩, .var ⟨"M1", .msg⟩, .var ⟨"K", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"M1", .msg⟩, .var ⟨"K", .msg⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"ClientAccept", false, 3⟩, [.var ⟨"I", .pub⟩, .var ⟨"S", .pub⟩, .var ⟨"K", .msg⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- restriction equality: "All x y #i. Eq(x, y)@#i ==> x = y" -/
def restriction_equality : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"y", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Eq", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i")
          (.eq (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩)))))

/-- restriction inequality: "All x #i. Neq(x, x)@#i ==> F" -/
def restriction_inequality : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .not (.act ⟨⟨"Neq", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"x", .msg⟩]⟩ "i")))

/-- lemma executable: exists-trace
  "Ex I S K #i #j. ServerAccept(S, I, K)@#i & ClientAccept(I, S, K)@#j
     & not (Ex C #k. RevealPw(C)@#k) & not (Ex T C #k. RevealVerifier(T, C)@#k)" -/
def lemma_executable : Formula :=
  .ex ⟨"I", .msg⟩ (
    .ex ⟨"S", .msg⟩ (
      .ex ⟨"K", .msg⟩ (
        .ex ⟨"i", .temp⟩ (
          .ex ⟨"j", .temp⟩ (
            .and
              (.and
                (.and
                  (.act ⟨⟨"ServerAccept", false, 3⟩, [.var ⟨"S", .msg⟩, .var ⟨"I", .msg⟩, .var ⟨"K", .msg⟩]⟩ "i")
                  (.act ⟨⟨"ClientAccept", false, 3⟩, [.var ⟨"I", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"K", .msg⟩]⟩ "j"))
                (.not (.ex ⟨"C", .msg⟩ (
                    .ex ⟨"k", .temp⟩ (
                      .act ⟨⟨"RevealPw", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "k")))))
              (.not (.ex ⟨"T", .msg⟩ (
                  .ex ⟨"C", .msg⟩ (
                    .ex ⟨"k", .temp⟩ (
                      .act ⟨⟨"RevealVerifier", false, 2⟩, [.var ⟨"T", .msg⟩, .var ⟨"C", .msg⟩]⟩ "k"))))))))))

/-- lemma client_key_secrecy: all-traces
  "All I S K #i. ClientAccept(I, S, K)@#i
     ==> not (Ex #j. K(K)@#j)
       | (Ex #j. RevealPw(I)@#j & #j < #i)
       | (Ex #j. RevealVerifier(S, I)@#j & #j < #i)" -/
def lemma_client_key_secrecy : Formula :=
  .all ⟨"I", .msg⟩ (
    .all ⟨"S", .msg⟩ (
      .all ⟨"K", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"ClientAccept", false, 3⟩, [.var ⟨"I", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"K", .msg⟩]⟩ "i")
            (.or
              (.or
                (.not (.ex ⟨"j", .temp⟩ (
                    .act ⟨⟨"K", true, 1⟩, [.var ⟨"K", .msg⟩]⟩ "j")))
                (.ex ⟨"j", .temp⟩ (
                  .and
                    (.act ⟨⟨"RevealPw", false, 1⟩, [.var ⟨"I", .msg⟩]⟩ "j")
                    (.tplt "j" "i"))))
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"RevealVerifier", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"I", .msg⟩]⟩ "j")
                  (.tplt "j" "i"))))))))

/-- lemma server_key_secrecy: all-traces
  "All S I K #i. ServerAccept(S, I, K)@#i
     ==> not (Ex #j. K(K)@#j)
       | (Ex #j. RevealPw(I)@#j & #j < #i)
       | (Ex #j. RevealVerifier(S, I)@#j & #j < #i)" -/
def lemma_server_key_secrecy : Formula :=
  .all ⟨"S", .msg⟩ (
    .all ⟨"I", .msg⟩ (
      .all ⟨"K", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"ServerAccept", false, 3⟩, [.var ⟨"S", .msg⟩, .var ⟨"I", .msg⟩, .var ⟨"K", .msg⟩]⟩ "i")
            (.or
              (.or
                (.not (.ex ⟨"j", .temp⟩ (
                    .act ⟨⟨"K", true, 1⟩, [.var ⟨"K", .msg⟩]⟩ "j")))
                (.ex ⟨"j", .temp⟩ (
                  .and
                    (.act ⟨⟨"RevealPw", false, 1⟩, [.var ⟨"I", .msg⟩]⟩ "j")
                    (.tplt "j" "i"))))
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"RevealVerifier", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"I", .msg⟩]⟩ "j")
                  (.tplt "j" "i"))))))))

/-- lemma client_authentication: all-traces
  "All S I K #i. ServerAccept(S, I, K)@#i
     ==> (Ex #j. ClientConfirm(I, S, K)@#j & #j < #i) | (Ex #j. RevealPw(I)@#j & #j < #i)" -/
def lemma_client_authentication : Formula :=
  .all ⟨"S", .msg⟩ (
    .all ⟨"I", .msg⟩ (
      .all ⟨"K", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"ServerAccept", false, 3⟩, [.var ⟨"S", .msg⟩, .var ⟨"I", .msg⟩, .var ⟨"K", .msg⟩]⟩ "i")
            (.or
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"ClientConfirm", false, 3⟩, [.var ⟨"I", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"K", .msg⟩]⟩ "j")
                  (.tplt "j" "i")))
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"RevealPw", false, 1⟩, [.var ⟨"I", .msg⟩]⟩ "j")
                  (.tplt "j" "i"))))))))

/-- lemma server_authentication: all-traces
  "All I S K #i. ClientAccept(I, S, K)@#i
     ==> (Ex #j. ServerAccept(S, I, K)@#j & #j < #i)
       | (Ex #j. RevealPw(I)@#j & #j < #i)
       | (Ex #j. RevealVerifier(S, I)@#j & #j < #i)" -/
def lemma_server_authentication : Formula :=
  .all ⟨"I", .msg⟩ (
    .all ⟨"S", .msg⟩ (
      .all ⟨"K", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"ClientAccept", false, 3⟩, [.var ⟨"I", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"K", .msg⟩]⟩ "i")
            (.or
              (.or
                (.ex ⟨"j", .temp⟩ (
                  .and
                    (.act ⟨⟨"ServerAccept", false, 3⟩, [.var ⟨"S", .msg⟩, .var ⟨"I", .msg⟩, .var ⟨"K", .msg⟩]⟩ "j")
                    (.tplt "j" "i")))
                (.ex ⟨"j", .temp⟩ (
                  .and
                    (.act ⟨⟨"RevealPw", false, 1⟩, [.var ⟨"I", .msg⟩]⟩ "j")
                    (.tplt "j" "i"))))
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"RevealVerifier", false, 2⟩, [.var ⟨"S", .msg⟩, .var ⟨"I", .msg⟩]⟩ "j")
                  (.tplt "j" "i"))))))))

/-- theory SRP6a -/
def thy : Theory where
  name := "SRP6a"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"h", 1⟩, ⟨"gadd", 2⟩, ⟨"gneg", 1⟩, ⟨"gzero", 0⟩, ⟨"gmul", 2⟩, ⟨"gone", 0⟩, ⟨"eadd", 2⟩, ⟨"emul", 2⟩, ⟨"pow", 2⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"gadd", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .app ⟨"gadd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"x", .msg⟩]⟩,
    ⟨.app ⟨"gadd", 2⟩ [.app ⟨"gadd", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .var ⟨"z", .msg⟩], .app ⟨"gadd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"gadd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]]⟩,
    ⟨.app ⟨"gadd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"gzero", 0⟩ []], .var ⟨"x", .msg⟩⟩,
    ⟨.app ⟨"gadd", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"gneg", 1⟩ [.var ⟨"x", .msg⟩]], .app ⟨"gzero", 0⟩ []⟩,
    ⟨.app ⟨"gmul", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .app ⟨"gmul", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"x", .msg⟩]⟩,
    ⟨.app ⟨"gmul", 2⟩ [.app ⟨"gmul", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .var ⟨"z", .msg⟩], .app ⟨"gmul", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"gmul", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]]⟩,
    ⟨.app ⟨"gmul", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"gone", 0⟩ []], .var ⟨"x", .msg⟩⟩,
    ⟨.app ⟨"gmul", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"gadd", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"z", .msg⟩]], .app ⟨"gadd", 2⟩ [.app ⟨"gmul", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .app ⟨"gmul", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"z", .msg⟩]]⟩,
    ⟨.app ⟨"eadd", 2⟩ [.var ⟨"e", .msg⟩, .var ⟨"f", .msg⟩], .app ⟨"eadd", 2⟩ [.var ⟨"f", .msg⟩, .var ⟨"e", .msg⟩]⟩,
    ⟨.app ⟨"eadd", 2⟩ [.app ⟨"eadd", 2⟩ [.var ⟨"e", .msg⟩, .var ⟨"f", .msg⟩], .var ⟨"d", .msg⟩], .app ⟨"eadd", 2⟩ [.var ⟨"e", .msg⟩, .app ⟨"eadd", 2⟩ [.var ⟨"f", .msg⟩, .var ⟨"d", .msg⟩]]⟩,
    ⟨.app ⟨"emul", 2⟩ [.var ⟨"e", .msg⟩, .var ⟨"f", .msg⟩], .app ⟨"emul", 2⟩ [.var ⟨"f", .msg⟩, .var ⟨"e", .msg⟩]⟩,
    ⟨.app ⟨"emul", 2⟩ [.app ⟨"emul", 2⟩ [.var ⟨"e", .msg⟩, .var ⟨"f", .msg⟩], .var ⟨"d", .msg⟩], .app ⟨"emul", 2⟩ [.var ⟨"e", .msg⟩, .app ⟨"emul", 2⟩ [.var ⟨"f", .msg⟩, .var ⟨"d", .msg⟩]]⟩,
    ⟨.app ⟨"emul", 2⟩ [.var ⟨"e", .msg⟩, .app ⟨"eadd", 2⟩ [.var ⟨"f", .msg⟩, .var ⟨"d", .msg⟩]], .app ⟨"eadd", 2⟩ [.app ⟨"emul", 2⟩ [.var ⟨"e", .msg⟩, .var ⟨"f", .msg⟩], .app ⟨"emul", 2⟩ [.var ⟨"e", .msg⟩, .var ⟨"d", .msg⟩]]⟩,
    ⟨.app ⟨"pow", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"eadd", 2⟩ [.var ⟨"e", .msg⟩, .var ⟨"f", .msg⟩]], .app ⟨"gmul", 2⟩ [.app ⟨"pow", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"e", .msg⟩], .app ⟨"pow", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"f", .msg⟩]]⟩,
    ⟨.app ⟨"pow", 2⟩ [.app ⟨"pow", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"e", .msg⟩], .var ⟨"f", .msg⟩], .app ⟨"pow", 2⟩ [.var ⟨"x", .msg⟩, .app ⟨"emul", 2⟩ [.var ⟨"e", .msg⟩, .var ⟨"f", .msg⟩]]⟩,
    ⟨.app ⟨"pow", 2⟩ [.app ⟨"gmul", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩], .var ⟨"e", .msg⟩], .app ⟨"gmul", 2⟩ [.app ⟨"pow", 2⟩ [.var ⟨"x", .msg⟩, .var ⟨"e", .msg⟩], .app ⟨"pow", 2⟩ [.var ⟨"y", .msg⟩, .var ⟨"e", .msg⟩]]⟩}
  rules := {rule_Register, rule_Reveal_password, rule_Reveal_verifier, rule_Client_1, rule_Server_1, rule_Client_2, rule_Server_2, rule_Client_3}
  restrictions := {restriction_equality, restriction_inequality}
  lemmata := {.existsTrace "executable" lemma_executable, .forallTrace "client_key_secrecy" lemma_client_key_secrecy, .forallTrace "server_key_secrecy" lemma_server_key_secrecy, .forallTrace "client_authentication" lemma_client_authentication, .forallTrace "server_authentication" lemma_server_authentication}

/-! ## Lemma library -/

def msOther (n : String) : String := if n = "" then "x" else ""

def msConst (n : String) : Const → Const
  | .fresh m => .fresh (if m = n then msOther n else m)
  | c => c

def msMap (n : String) : Term → Term
  | .const c => .const (msConst n c)
  | .var v => .var v
  | .app f ts => .app f (ts.map (msMap n))

def msFact (n : String) (f : Fact) : Fact := ⟨f.symbol, f.args.map (msMap n)⟩

def msClean (P : Var → Bool) : Term → Bool
  | .const c => !(Term.const c).isFreshName
  | .var v => P v
  | .app _ ts => (ts.map (msClean P)).all id

def msSeen : Term → List Var
  | .var v => [v]
  | .app f [.var v, .var w] =>
      if f = ⟨"pair", 2⟩ ∧ (v.sort ≼ .msg) = true ∧ (w.sort ≼ .msg) = true then [v, w] else []
  | _ => []

def msCanSee (r : Rule) (v : Var) : Bool :=
  v.sort == .pub || decide (r.prems.filter (fun p => v ∈ p.args.flatMap msSeen) ≠ 0)

def msSyntax (r : Rule) : Prop :=
  (∀ f ∈ r.prems + r.acts + r.concs, f.args.all (msClean (fun _ => true)) = true) ∧
  (∀ f ∈ r.concs, f.symbol.name ≠ "Fr") ∧
  (∀ f ∈ r.concs, f.args.all (msClean (msCanSee r)) = true)

theorem ms_map_wellSorted : ∀ (n : String) (sig : TermSignature) (t : Term), t.wellSorted sig → (msMap n t).wellSorted sig := by
  intro n sig
  refine Term.rec (motive_1 := fun t => t.wellSorted sig → (msMap n t).wellSorted sig) (motive_2 := fun ts => ∀ t ∈ ts, t.wellSorted sig → (msMap n t).wellSorted sig) ?_ ?_ ?_ ?_ ?_
  · simp [msMap]
  · simp [msMap]
  · intro f ts ih h
    simp only [msMap, Term.wellSorted_app, List.length_map] at h ⊢
    refine ⟨h.1,h.2.1,?_⟩
    intro a ha
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hs, hw⟩ := h.2.2 t ht
    have hs' : (msMap n t).sort = t.sort := by
      cases t with
      | const c => cases c <;> simp [msMap, msConst, Term.sort, Const.sort]
      | var v => simp [msMap]
      | app f ts => simp [msMap]
    exact ⟨hs' ▸ hs, ih t ht hw⟩
  · simp
  · intro t ts ih iht a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ih
    · exact iht a ha

theorem ms_map_sort : ∀ (n : String) (t : Term), (msMap n t).sort = t.sort := by
  intro n t
  cases t with
  | const c => cases c <;> simp [msMap, msConst, Term.sort, Const.sort]
  | var v => simp [msMap]
  | app f ts => simp [msMap]

theorem ms_fixed_equation : ∀ (n : String) (e : Equation), e ∈ thy.equations → msMap n e.lhs = e.lhs ∧ msMap n e.rhs = e.rhs := by
  intro n e he
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> simp [msMap]

theorem ms_map_subst : ∀ (n : String) (σ : Subst) (t : Term), msMap n (t.subst σ) = (msMap n t).subst (fun v => msMap n (σ v)) := by
  intro n σ
  refine Term.rec (motive_1 := fun t => msMap n (t.subst σ) = (msMap n t).subst (fun v => msMap n (σ v))) (motive_2 := fun ts => (ts.map (Term.subst σ)).map (msMap n) = (ts.map (msMap n)).map (Term.subst (fun v => msMap n (σ v)))) ?_ ?_ ?_ ?_ ?_
  · simp [msMap]
  · simp [msMap]
  · intro f ts ih
    simp only [Term.subst_app', msMap, Term.subst_app]
    rw [ih]
  · rfl
  · intro t ts ih iht
    simp only [List.map_cons, ih, iht]

theorem ms_map_fixed : ∀ (n : String) (t : Term), Term.const (.fresh n) ∉ t.subTerms → msMap n t = t := by
  intro n
  refine Term.rec (motive_1 := fun t => Term.const (.fresh n) ∉ t.subTerms → msMap n t = t) (motive_2 := fun ts => Term.const (.fresh n) ∉ Term.argSubTerms ts → ts.map (msMap n) = ts) ?_ ?_ ?_ ?_ ?_
  · intro c h
    cases c <;> simp_all [msMap, msConst, Term.subTerms, eq_comm]
  · simp [msMap]
  · intro f ts ih h
    simp only [msMap, Term.app.injEq, true_and]
    exact ih (by simpa [Term.subTerms] using h)
  · simp
  · intro t ts ih iht h
    simp only [Term.argSubTerms, Set.mem_union, not_or] at h
    simp [ih h.1, iht h.2]

theorem ms_map_absent : ∀ (n : String) (t : Term), Term.const (.fresh n) ∉ (msMap n t).subTerms := by
  intro n
  have hn : msOther n ≠ n := by unfold msOther; split <;> simp_all
  refine Term.rec (motive_1 := fun t => Term.const (.fresh n) ∉ (msMap n t).subTerms) (motive_2 := fun ts => Term.const (.fresh n) ∉ Term.argSubTerms (ts.map (msMap n))) ?_ ?_ ?_ ?_ ?_
  · intro c
    cases c <;> simp [msMap, msConst, Term.subTerms]
    rename_i m
    split <;> simp_all [eq_comm]
  · simp [msMap, Term.subTerms]
  · intro f ts ih
    simpa [msMap, Term.subTerms] using ih
  · simp [Term.argSubTerms]
  · intro t ts ih iht
    simp [Term.argSubTerms, ih, iht]

theorem ms_clean_literal : ∀ (P : Var → Bool) (a t : Term), msClean P t = true → a ∈ t.subTerms → !a.isFreshName := by
  intro P a
  refine Term.rec (motive_1 := fun t => msClean P t = true → a ∈ t.subTerms → !a.isFreshName) (motive_2 := fun ts => (ts.map (msClean P)).all id = true → a ∈ Term.argSubTerms ts → !a.isFreshName) ?_ ?_ ?_ ?_ ?_
  · intro c h ha
    have : a = .const c := by simpa [Term.subTerms] using ha
    subst a
    simpa [msClean] using h
  · intro v _ ha
    have : a = .var v := by simpa [Term.subTerms] using ha
    subst a; rfl
  · intro f ts ih h ha
    simp only [Term.subTerms, Set.mem_union, Set.mem_singleton_iff] at ha
    rcases ha with rfl|ha
    · rfl
    · exact ih (by simpa only [msClean] using h) ha
  · simp [Term.argSubTerms]
  · intro t ts ih iht h ha
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at h
    rcases (show a ∈ t.subTerms ∨ a ∈ Term.argSubTerms ts from ha) with ha|ha
    · exact ih h.1 ha
    · exact iht h.2 ha

theorem ms_clean_template : ∀ (n : String) (P : Var → Bool) (t : Term), msClean P t = true → msMap n t = t := by
  intro n P t h
  apply ms_map_fixed
  intro hn
  have hh := ms_clean_literal P (.const (.fresh n)) t h hn
  contradiction

theorem ms_map_eqE : ∀ (n : String) {t u : Term}, EqE thy.equations thy.sig t u → EqE thy.equations thy.sig (msMap n t) (msMap n u) := by
  intro n t u h
  refine EqE.rec (motive_1 := fun t u _ => EqE thy.equations thy.sig (msMap n t) (msMap n u)) (motive_2 := fun ts us _ => List.Forall₂ (EqE thy.equations thy.sig) (ts.map (msMap n)) (us.map (msMap n))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro t; exact .refl _
  · intro t u _ ih; exact .symm ih
  · intro t u v _ _ ih iht; exact .trans ih iht
  · intro f ts us _ ht hu ih
    simpa only [msMap] using EqE.cong f ih (by simpa only [msMap] using ms_map_wellSorted n _ _ ht) (by simpa only [msMap] using ms_map_wellSorted n _ _ hu)
  · intro σ t u _ hs ih
    rw [ms_map_subst, ms_map_subst]
    exact .subst ih (fun v => ⟨ms_map_wellSorted n _ _ (hs v).1, by simpa only [ms_map_sort] using (hs v).2⟩)
  · intro e he hs
    obtain ⟨hl, hr⟩ := ms_fixed_equation n e he
    rw [hl, hr]
    exact .eq e he hs
  · exact .nil
  · intro a b as bs _ _ ih iht; exact .cons ih iht

theorem ms_arg_mem : ∀ (ts : List Term) (a : Term), a ∈ Term.argSubTerms ts ↔ ∃ t ∈ ts, a ∈ t.subTerms := by
  intro ts a
  induction ts with
  | nil => simp [Term.argSubTerms]
  | cons t ts ih => simp only [Term.argSubTerms, Set.mem_union, ih, List.mem_cons]; constructor
                    · rintro (h|⟨t',ht',h⟩); exacts [⟨t,.inl rfl,h⟩,⟨t',.inr ht',h⟩]
                    · rintro ⟨t',rfl|ht',h⟩; exacts [.inl h,.inr ⟨t',ht',h⟩]

theorem ms_protocol_syntax : ∀ r ∈ thy.protocol, msSyntax r := by
  intro r hr
  have hs : ∀ r ∈ thy.rules, msSyntax r := by
    intro t ht
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h|h|h|h|h|h|h|h <;> subst t <;>
      simp [msSyntax, rule_Register, rule_Reveal_password, rule_Reveal_verifier, rule_Client_1, rule_Server_1, rule_Client_2, rule_Server_2, rule_Client_3, msClean, msCanSee, msSeen, Multiset.mem_coe, Term.isFreshName, or_imp, forall_and]
  rcases Theory.mem_allRules.mp hr with h|h|h|h|h|⟨f,hf,rfl⟩
  · exact hs r h
  all_goals try (subst r; simp [msSyntax, MD.out, MD.inn, MD.fresh, MD.pub, MD.x, kFact, frFact, msClean, msCanSee, msSeen, Multiset.mem_coe, or_imp, forall_and])
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h <;> subst f <;>
    simp [msSyntax, MD.fn, MD.args, MD.x, kFact, msClean, msCanSee, msSeen, List.range_succ, Multiset.mem_coe, or_imp, forall_and]

theorem ms_fact_fixed : ∀ (n : String) (f : Fact), Term.const (.fresh n) ∉ f.subTerms → msFact n f = f := by
  intro n f h
  cases f with
  | mk symbol args =>
    change Term.const (.fresh n) ∉ Term.argSubTerms args at h
    rw [ms_arg_mem] at h
    have hm : args.map (msMap n) = args.map id := List.map_congr_left fun t ht => ms_map_fixed n t (fun hh => h ⟨t,ht,hh⟩)
    simp_all [msFact]

theorem ms_fact_eq_map : ∀ (n : String) {p q : Fact}, Fact.EqE thy.equations thy.sig p q → Fact.EqE thy.equations thy.sig (msFact n p) (msFact n q) := by
  intro n p q h
  refine ⟨h.1, ?_⟩
  change List.Forall₂ _ (p.args.map (msMap n)) (q.args.map (msMap n))
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.2.imp (fun _ _ hh => ms_map_eqE n hh)

theorem ms_fact_absent : ∀ (n : String) (f : Fact), Term.const (.fresh n) ∉ (msFact n f).subTerms := by
  intro n f
  change Term.const (.fresh n) ∉ Term.argSubTerms (f.args.map (msMap n))
  rw [ms_arg_mem]
  rintro ⟨t, ht, h⟩
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp ht
  exact ms_map_absent n u h

theorem ms_signature : thy.sig.symbols = {⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"h", 1⟩, ⟨"gadd", 2⟩, ⟨"gneg", 1⟩, ⟨"gzero", 0⟩, ⟨"gmul", 2⟩, ⟨"gone", 0⟩, ⟨"eadd", 2⟩, ⟨"emul", 2⟩, ⟨"pow", 2⟩} := by
  rfl

theorem ms_subst_ws : ∀ (sig : TermSignature) (σ : Subst) (t : Term), σ.wellSorted sig → t.wellSorted sig → (t.subst σ).wellSorted sig := by
  intro sig σ t hσ
  have hs : ∀ u : Term, u.sort ≼ .msg → (u.subst σ).sort ≼ .msg := by
    intro u hu
    cases u with
    | const c => exact hu
    | app f ts => rfl
    | var v =>
      change (v.sort ≼ .msg) = true at hu
      change ((σ v).sort ≼ .msg) = true
      have hv := (hσ v).2
      cases h₁ : v.sort <;> cases h₂ : (σ v).sort <;> simp_all [TSort.subsort]
  refine Term.rec (motive_1 := fun u => u.wellSorted sig → (u.subst σ).wellSorted sig) (motive_2 := fun ts => ∀ u ∈ ts, u.wellSorted sig → (u.subst σ).wellSorted sig) ?_ ?_ ?_ ?_ ?_ t
  · simp
  · intro v _; exact (hσ v).1
  · intro f ts ih hw
    simp only [Term.subst_app', Term.wellSorted_app, List.length_map] at hw ⊢
    refine ⟨hw.1,hw.2.1,?_⟩
    intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hs', hw'⟩ := hw.2.2 u hu
    exact ⟨hs u hs', ih u hu hw'⟩
  · simp
  · intro u us ih iht a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ih
    · exact iht a ha

theorem ms_eq_args : ∀ (l l' : List Term), List.Forall₂ (EqE thy.equations thy.sig) l l' → ∀ t ∈ l, ∃ t' ∈ l', EqE thy.equations thy.sig t t' := by
  intro l l' h
  induction h with
  | nil => simp
  | @cons a b la lb h hab ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨b,List.mem_cons_self,h⟩
    · obtain ⟨t',ht',h'⟩ := ih t ht
      exact ⟨t',List.mem_cons_of_mem _ ht',h'⟩

theorem ms_project_eq : ∀ (b : Bool) (x y : Term), x.sort ≼ .msg → y.sort ≼ .msg → x.wellSorted thy.sig → y.wellSorted thy.sig → EqE thy.equations thy.sig (.app (if b then ⟨"fst",1⟩ else ⟨"snd",1⟩) [.app ⟨"pair",2⟩ [x,y]]) (if b then x else y) := by
  intro b x y hx hy hwx hwy
  let vs : List (Var × Term) := [(⟨"x.1",.msg⟩,x),(⟨"x.2",.msg⟩,y)]
  have hs : (Subst.ofList vs).wellSorted thy.sig := Subst.wellSorted_ofList _ (by simp [vs, hx, hy, hwx, hwy, or_imp, forall_and])
  cases b
  · exact EqE.ax ⟨.app ⟨"snd",1⟩ [.app ⟨"pair",2⟩ [.var ⟨"x.1",.msg⟩,.var ⟨"x.2",.msg⟩]], .var ⟨"x.2",.msg⟩⟩ (Subst.ofList vs) (by simp [thy]) (by simp [thy, Equation.wellSorted, Term.wellSorted]) hs
  · exact EqE.ax ⟨.app ⟨"fst",1⟩ [.app ⟨"pair",2⟩ [.var ⟨"x.1",.msg⟩,.var ⟨"x.2",.msg⟩]], .var ⟨"x.1",.msg⟩⟩ (Subst.ofList vs) (by simp [thy]) (by simp [thy, Equation.wellSorted, Term.wellSorted]) hs

theorem ms_public_map : ∀ (n : String) (σ : Subst) (v : Var), σ.valuation thy.sig → v.sort = .pub → msMap n (σ v) = σ v := by
  intro n σ v hσ hv
  have hs := (hσ.2 v).2
  have hg := hσ.1 v
  rw [hv] at hs
  cases h : σ v with
  | const c => cases c <;> simp_all [TSort.subsort, msMap, msConst]
  | var w => simp_all
  | app f ts => simp_all [TSort.subsort]

theorem ms_subst_fact_map : ∀ (n : String) (P : Var → Bool) (σ : Subst) (f : Fact), f.args.all (msClean P) = true → msFact n (f.subst σ) = f.subst (fun v => msMap n (σ v)) := by
  intro n P σ f h
  cases f with
  | mk symbol args =>
    simp only [msFact, Fact.subst, Fact.mk.injEq, true_and, List.map_map]
    apply List.map_congr_left
    intro t ht
    change msMap n (t.subst σ) = t.subst (fun v => msMap n (σ v))
    rw [ms_map_subst, ms_clean_template n P t (List.all_eq_true.mp h t ht)]

theorem ms_pair_inj : ∀ (x y x' y' : Term), (Term.app ⟨"pair",2⟩ [x,y]).wellSorted thy.sig → (Term.app ⟨"pair",2⟩ [x',y']).wellSorted thy.sig → EqE thy.equations thy.sig (.app ⟨"pair",2⟩ [x,y]) (.app ⟨"pair",2⟩ [x',y']) → EqE thy.equations thy.sig x x' ∧ EqE thy.equations thy.sig y y' := by
  intro x y x' y' hw hw' he
  have hp : ∀ b : Bool, EqE thy.equations thy.sig (if b then x else y) (if b then x' else y') := by
    intro b
    have hws : ∀ (a c : Term), (Term.app ⟨"pair",2⟩ [a,c]).wellSorted thy.sig → (Term.app (if b then ⟨"fst",1⟩ else ⟨"snd",1⟩) [.app ⟨"pair",2⟩ [a,c]]).wellSorted thy.sig := by
      intro a c h
      cases b <;> simp [Term.wellSorted_app, ms_signature, h]
    have hl := (Term.wellSorted_app _ _ _).mp hw |>.2.2
    have hr := (Term.wellSorted_app _ _ _).mp hw' |>.2.2
    have hx := hl x (by simp)
    have hy := hl y (by simp)
    have hx' := hr x' (by simp)
    have hy' := hr y' (by simp)
    exact (ms_project_eq b x y hx.1 hy.1 hx.2 hy.2).symm.trans ((EqE.app _ (.cons he .nil) (hws _ _ hw) (hws _ _ hw')).trans (ms_project_eq b x' y' hx'.1 hy'.1 hx'.2 hy'.2))
  exact ⟨hp true, hp false⟩

theorem ms_clean_cong : ∀ (P : Var → Bool) (σ τ : Subst) (t : Term), (∀ v, P v = true → EqE thy.equations thy.sig (σ v) (τ v)) → msClean P t = true → (t.subst σ).wellSorted thy.sig → (t.subst τ).wellSorted thy.sig → EqE thy.equations thy.sig (t.subst σ) (t.subst τ) := by
  intro P σ τ t hv
  refine Term.rec (motive_1 := fun t => msClean P t = true → (t.subst σ).wellSorted thy.sig → (t.subst τ).wellSorted thy.sig → EqE thy.equations thy.sig (t.subst σ) (t.subst τ)) (motive_2 := fun ts => (ts.map (msClean P)).all id = true → (∀ u ∈ ts, (u.subst σ).wellSorted thy.sig) → (∀ u ∈ ts, (u.subst τ).wellSorted thy.sig) → List.Forall₂ (EqE thy.equations thy.sig) (ts.map (Term.subst σ)) (ts.map (Term.subst τ))) ?_ ?_ ?_ ?_ ?_ t
  · intro c _ _ _; exact .refl _
  · intro v h _ _; apply hv; simpa only [msClean] using h
  · intro f ts ih hc hs ht
    simp only [Term.subst_app'] at hs ht ⊢
    refine EqE.app f (ih (by simpa only [msClean] using hc) ?_ ?_) hs ht
    · intro u hu; exact ((Term.wellSorted_app _ _ _).mp hs).2.2 _ (List.mem_map_of_mem hu) |>.2
    · intro u hu; exact ((Term.wellSorted_app _ _ _).mp ht).2.2 _ (List.mem_map_of_mem hu) |>.2
  · intro _ _ _; exact .nil
  · intro u us ih iht hc hs ht
    simp only [List.map_cons, List.all_cons, id_eq, Bool.and_eq_true] at hc
    exact .cons (ih hc.1 (hs _ (by simp)) (ht _ (by simp))) (iht hc.2 (fun a ha => hs a (by simp [ha])) (fun a ha => ht a (by simp [ha])))

theorem ms_seen_eq : ∀ (σ τ : Subst) (t : Term) (v : Var), σ.wellSorted thy.sig → τ.wellSorted thy.sig → v ∈ msSeen t → EqE thy.equations thy.sig (t.subst σ) (t.subst τ) → EqE thy.equations thy.sig (σ v) (τ v) := by
  intro σ τ t v hσ hτ ht he
  unfold msSeen at ht
  split at ht
  · rename_i w
    have hv : v = w := by simpa using ht
    subst v; exact he
  · rename_i f a b
    split at ht
    · rename_i h
      obtain ⟨rfl,ha,hb⟩ := h
      have hw : (Term.app ⟨"pair",2⟩ [.var a,.var b]).wellSorted thy.sig := by
        simp [Term.wellSorted_app, ms_signature, ha, hb]
      have hh := ms_pair_inj (σ a) (σ b) (τ a) (τ b) (ms_subst_ws _ _ _ hσ hw) (ms_subst_ws _ _ _ hτ hw) he
      rcases (show v = a ∨ v = b by simpa using ht) with rfl|rfl
      · exact hh.1
      · exact hh.2
    · simp at ht
  · simp at ht

theorem ms_seen_prem : ∀ (r : Rule) (v : Var), msCanSee r v = true → v.sort = .pub ∨ ∃ p ∈ r.prems, ∃ t ∈ p.args, v ∈ msSeen t := by
  intro r v h
  simp only [msCanSee, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h|h
  · exact .inl h
  · obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero h
    obtain ⟨hp, hv⟩ := Multiset.mem_filter.mp hp
    exact .inr ⟨p,hp,List.mem_flatMap.mp hv⟩

theorem ms_protocol_concs_ws : ∀ r ∈ thy.protocol, ∀ f ∈ r.concs, ∀ t ∈ f.args, t.wellSorted thy.sig := by
  intro r hr
  have hs : ∀ r ∈ thy.rules, ∀ f ∈ r.concs, ∀ t ∈ f.args, t.wellSorted thy.sig := by
    intro t ht
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with h|h|h|h|h|h|h|h <;> subst t <;>
      simp [rule_Register, rule_Reveal_password, rule_Reveal_verifier, rule_Client_1, rule_Server_1, rule_Client_2, rule_Server_2, rule_Client_3, Term.wellSorted_app, Multiset.mem_coe, or_imp, forall_and, ms_signature, FunctionSymbol.mk.injEq]
  rcases Theory.mem_allRules.mp hr with h|h|h|h|h|⟨f,hf,rfl⟩
  · exact hs r h
  all_goals try (subst r; simp [MD.out, MD.inn, MD.fresh, MD.pub, MD.x, kFact, frFact])
  simp only [ms_signature, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h <;> subst f <;>
    simp [ms_signature, Term.wellSorted_app, MD.fn, MD.args, MD.x, kFact, List.range_succ, Multiset.mem_coe, or_imp, forall_and, FunctionSymbol.mk.injEq]

theorem ms_concs_cong : ∀ (r : Rule) (σ τ : Subst), r ∈ thy.protocol → σ.wellSorted thy.sig → τ.wellSorted thy.sig → (∀ v, msCanSee r v = true → EqE thy.equations thy.sig (σ v) (τ v)) → FactMultiset.EqE thy.equations thy.sig (r.subst σ).concs (r.subst τ).concs := by
  intro r σ τ hr hσ hτ hv
  change Multiset.Rel (Fact.EqE thy.equations thy.sig) (r.concs.map (Fact.subst σ)) (r.concs.map (Fact.subst τ))
  apply Multiset.rel_map.mpr
  have hrefl : Multiset.Rel (fun a b : Fact => a = b) r.concs r.concs := Multiset.rel_eq.mpr rfl
  apply hrefl.mono
  intro p hp q _ heq
  subst q
  refine ⟨rfl,?_⟩
  change List.Forall₂ _ (p.args.map (Term.subst σ)) (p.args.map (Term.subst τ))
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro t ht
  have hs := ms_protocol_syntax r hr
  have hw := ms_protocol_concs_ws r hr p hp t ht
  exact ms_clean_cong _ σ τ t hv (List.all_eq_true.mp (hs.2.2 p hp) t ht) (ms_subst_ws _ _ _ hσ hw) (ms_subst_ws _ _ _ hτ hw)

theorem ms_isFresh : ∀ t : Term, t.isFreshName → ∃ n : String, t = Term.const (.fresh n) := by
  intro t ht
  cases t with
  | const c => cases c <;> simp_all [Term.isFreshName, Const.sort]
  | var v => simp [Term.isFreshName] at ht
  | app f ts => simp [Term.isFreshName] at ht

theorem ms_support_var : ∀ (n : String) (r ρ : Rule) (σ : Subst), msSyntax r → σ.valuation thy.sig → FactMultiset.EqE thy.equations thy.sig (r.subst σ).prems ρ.prems → (∀ f ∈ ρ.prems, Term.const (.fresh n) ∉ f.subTerms) → ∀ v, msCanSee r v = true → EqE thy.equations thy.sig (σ v) (msMap n (σ v)) := by
  intro n r ρ σ hs hσ he hnot v hv
  rcases ms_seen_prem r v hv with hv|⟨p,hp,t,ht,hv⟩
  · rw [ms_public_map n σ v hσ hv]; exact .refl _
  · have hpm : p.subst σ ∈ (r.subst σ).prems := Multiset.mem_map.mpr ⟨p,hp,rfl⟩
    obtain ⟨q,hq,heq⟩ := he.mem hpm
    have htm : t.subst σ ∈ (p.subst σ).args := List.mem_map_of_mem ht
    obtain ⟨u,hu,heu⟩ := ms_eq_args _ _ heq.2 _ htm
    have hfix : msMap n u = u := ms_map_fixed n u (fun h => hnot q hq ((ms_arg_mem _ _).mpr ⟨u,hu,h⟩))
    have hc : msClean (fun _ => true) t = true := List.all_eq_true.mp (hs.1 p (by simp [hp])) t ht
    have hem := ms_map_eqE n heu
    rw [hfix, ms_map_subst, ms_clean_template n _ t hc] at hem
    have hτ : Subst.wellSorted thy.sig (fun v => msMap n (σ v)) := fun w => ⟨ms_map_wellSorted n _ _ (hσ.2 w).1, by simpa only [ms_map_sort] using (hσ.2 w).2⟩
    exact ms_seen_eq σ _ t v hσ.2 hτ hv (heu.trans hem.symm)

def witPub (s : String) : Term := .const (.pub s)
def witFr (s : String) : Term := .const (.fresh s)
def witPair (x y : Term) : Term := .app ⟨"pair", 2⟩ [x,y]
def witHash (x : Term) : Term := .app ⟨"h", 1⟩ [x]
def witAdd (x y : Term) : Term := .app ⟨"gadd", 2⟩ [x,y]
def witNeg (x : Term) : Term := .app ⟨"gneg", 1⟩ [x]
def witMul (x y : Term) : Term := .app ⟨"gmul", 2⟩ [x,y]
def witEadd (x y : Term) : Term := .app ⟨"eadd", 2⟩ [x,y]
def witEmul (x y : Term) : Term := .app ⟨"emul", 2⟩ [x,y]
def witPow (x y : Term) : Term := .app ⟨"pow", 2⟩ [x,y]
def witZero : Term := .app ⟨"gzero", 0⟩ []
abbrev witGood (t : Term) : Prop := t.sort ≼ .msg ∧ t.wellSorted thy.sig
abbrev witEq := EqE thy.equations thy.sig
def witVar (s : String) : Term := .var ⟨s, .msg⟩
def witI := witPub "alice"
def witS := witPub "server"
def witP := witFr "password"
def witSalt := witFr "salt"
def witAexp := witFr "alpha"
def witBexp := witFr "beta"
def witG := witPub "g"
def witX := witHash (witPair witSalt (witHash (witPair witI witP)))
def witV := witPow witG witX
def witA := witPow witG witAexp
def witKV := witMul (witHash (witPair (witPub "N") witG)) witV
def witB := witAdd witKV (witPow witG witBexp)
def witU := witHash (witPair witA witB)
def witCK := witHash (witPow (witAdd witB (witNeg witKV)) (witEadd witAexp (witEmul witU witX)))
def witSK := witHash (witPow (witMul witA (witPow witV witU)) witBexp)
def witM (k : Term) := witHash (witPair (witPub "M1") (witPair witI (witPair witSalt (witPair witA (witPair witB k)))))
def witReply (k : Term) := witHash (witPair witA (witPair (witM k) k))

theorem wit_sub : ∀ l : List (Var × Term), (∀ p ∈ l, witGood p.2) → (∀ p ∈ l, p.1.sort = .msg) → (Subst.ofList l).wellSorted thy.sig := by
  intro l hl hm
  apply Subst.wellSorted_ofList
  intro p hp
  rw [hm _ hp]
  exact ⟨(hl _ hp).2, (hl _ hp).1⟩

theorem wit_ax : ∀ l r : Term, Equation.mk l r ∈ thy.equations → ∀ σ : Subst, σ.wellSorted thy.sig → witEq (l.subst σ) (r.subst σ) := by
  intro l r he σ hσ
  apply EqE.ax ⟨l,r⟩ σ he _ hσ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> cases h <;> simp [Equation.wellSorted, thy, Term.wellSorted, Term.sort, Var.sort, TSort.subsort]

def witAlg : Model where
  V := List Bool → Int
  const := fun _ _ => 1
  fn := fun f xs => match f.name, xs with
    | "pair", [x,y] => fun w => match w with
      | [] => 0
      | true :: w => x w
      | false :: w => y w
    | "fst", [x] => fun w => x (true :: w)
    | "snd", [x] => fun w => x (false :: w)
    | "gzero", [] => fun _ => 0
    | "gone", [] => fun _ => 1
    | "gadd", [x,y] | "eadd", [x,y] => fun w => x w + y w
    | "gneg", [x] => fun w => -x w
    | "gmul", [x,y] | "emul", [x,y] => fun w => x w * y w
    | _, _ => fun _ => 1

def witPwd : Fact := ⟨⟨"Pwd",true,3⟩,[witI,witS,witP]⟩
def witVerifier : Fact := ⟨⟨"Verifier",true,4⟩,[witS,witI,witSalt,witV]⟩
def witC1 : Fact := ⟨⟨"Client_1",false,4⟩,[witI,witS,witP,witAexp]⟩
def witS1 : Fact := ⟨⟨"Server_1",false,6⟩,[witS,witI,witSalt,witV,witA,witBexp]⟩
def witC2 (k : Term) : Fact := ⟨⟨"Client_2",false,5⟩,[witI,witS,witA,witM k,k]⟩
def witAmsg := witPair witI witA
def witBmsg := witPair witSalt witB
def witOut (x : Term) : Fact := ⟨⟨"Out",false,1⟩,[x]⟩
def witIn (x : Term) : Fact := ⟨⟨"In",false,1⟩,[x]⟩
def witReg : Fact := ⟨⟨"Register",false,2⟩,[witI,witS]⟩
def witNeq (x : Term) : Fact := ⟨⟨"Neq",false,2⟩,[x,witZero]⟩
def witConfirm (k : Term) : Fact := ⟨⟨"ClientConfirm",false,3⟩,[witI,witS,k]⟩
def witSA : Fact := ⟨⟨"ServerAccept",false,3⟩,[witS,witI,witSK]⟩
def witCA : Fact := ⟨⟨"ClientAccept",false,3⟩,[witI,witS,witSK]⟩
def witR2 : Rule := ⟨"Client_2", ([witC1,witIn witBmsg] : List Fact), ([witNeq witB,witConfirm witSK] : List Fact), ([witC2 witSK,witOut (witM witSK)] : List Fact)⟩
def witIds : List (Var × Term) := [(⟨"I",.pub⟩,witI),(⟨"S",.pub⟩,witS)]
def witRegisterSub := Subst.ofList (witIds ++ [(⟨"pw",.fresh⟩,witP),(⟨"s",.fresh⟩,witSalt)])
def witC1Sub := Subst.ofList (witIds ++ [(⟨"pw",.msg⟩,witP),(⟨"a",.fresh⟩,witAexp)])
def witS1Sub := Subst.ofList (witIds ++ [(⟨"s",.msg⟩,witSalt),(⟨"v",.msg⟩,witV),(⟨"A",.msg⟩,witA),(⟨"b",.fresh⟩,witBexp)])
def witC2Sub := Subst.ofList (witIds ++ [(⟨"pw",.msg⟩,witP),(⟨"a",.fresh⟩,witAexp),(⟨"s",.msg⟩,witSalt),(⟨"B",.msg⟩,witB)])
def witC3Sub := Subst.ofList (witIds ++ [(⟨"A",.msg⟩,witA),(⟨"M1",.msg⟩,witM witSK),(⟨"K",.msg⟩,witSK)])

theorem wit_alg_ok : witAlg.Satisfies thy.equations := by
  intro e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;>
    simp only [Model.eval_app, Model.eval_var, List.map_cons, List.map_nil] <;>
    funext w <;> change _ = _ <;> first | rfl | apply Int.add_comm | apply Int.add_assoc | apply Int.add_zero | apply Int.add_right_neg | apply Int.mul_comm | apply Int.mul_assoc | apply Int.mul_one | apply Int.mul_add

theorem wit_good_ops : (∀ x, witGood x → witGood (witHash x) ∧ witGood (witNeg x)) ∧ (∀ x y, witGood x → witGood y → witGood (witPair x y) ∧ witGood (witAdd x y) ∧ witGood (witMul x y) ∧ witGood (witEadd x y) ∧ witGood (witEmul x y) ∧ witGood (witPow x y)) := by
  constructor
  · rintro x ⟨hs,hw⟩
    simp only [witHash, witNeg, witGood, Term.sort_app, TSort.subsort_refl, true_and, Term.wellSorted_app, List.length_cons, List.length_nil, List.mem_singleton, forall_eq, hs, hw, and_self]
    simp [thy]
  · rintro x y ⟨hx,hwx⟩ ⟨hy,hwy⟩
    simp only [witPair, witAdd, witMul, witEadd, witEmul, witPow, witGood, Term.sort_app, TSort.subsort_refl, true_and, Term.wellSorted_app, List.length_cons, List.length_nil, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, hx, hwx, hy, hwy, and_self]
    simp [thy]

theorem wit_add_laws : ∀ x y z, witGood x → witGood y → witGood z → witEq (witAdd x y) (witAdd y x) ∧ witEq (witAdd (witAdd x y) z) (witAdd x (witAdd y z)) ∧ witEq (witAdd x witZero) x ∧ witEq (witAdd x (witNeg x)) witZero := by
  intro x y z hx hy hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact wit_ax (witAdd (witVar "x") (witVar "y")) (witAdd (witVar "y") (witVar "x")) (by simp [witAdd,witVar,thy]) (Subst.ofList [(⟨"x",.msg⟩,x),(⟨"y",.msg⟩,y)]) (by apply wit_sub <;> simp <;> tauto)
  · exact wit_ax (witAdd (witAdd (witVar "x") (witVar "y")) (witVar "z")) (witAdd (witVar "x") (witAdd (witVar "y") (witVar "z"))) (by simp [witAdd,witVar,thy]) (Subst.ofList [(⟨"x",.msg⟩,x),(⟨"y",.msg⟩,y),(⟨"z",.msg⟩,z)]) (by apply wit_sub <;> simp <;> tauto)
  · exact wit_ax (witAdd (witVar "x") witZero) (witVar "x") (by simp [witAdd,witZero,witVar,thy]) (Subst.ofList [(⟨"x",.msg⟩,x)]) (by apply wit_sub <;> simp <;> tauto)
  · exact wit_ax (witAdd (witVar "x") (witNeg (witVar "x"))) witZero (by simp [witAdd,witNeg,witZero,witVar,thy]) (Subst.ofList [(⟨"x",.msg⟩,x)]) (by apply wit_sub <;> simp <;> tauto)

theorem wit_pow_laws : ∀ x y z, witGood x → witGood y → witGood z → witEq (witPow x (witEadd y z)) (witMul (witPow x y) (witPow x z)) ∧ witEq (witPow (witPow x y) z) (witPow x (witEmul y z)) ∧ witEq (witPow (witMul x y) z) (witMul (witPow x z) (witPow y z)) ∧ witEq (witEmul y z) (witEmul z y) := by
  intro x y z hx hy hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact wit_ax (witPow (witVar "x") (witEadd (witVar "e") (witVar "f"))) (witMul (witPow (witVar "x") (witVar "e")) (witPow (witVar "x") (witVar "f"))) (by simp [witPow,witEadd,witMul,witVar,thy]) (Subst.ofList [(⟨"x",.msg⟩,x),(⟨"e",.msg⟩,y),(⟨"f",.msg⟩,z)]) (by apply wit_sub <;> simp <;> tauto)
  · exact wit_ax (witPow (witPow (witVar "x") (witVar "e")) (witVar "f")) (witPow (witVar "x") (witEmul (witVar "e") (witVar "f"))) (by simp [witPow,witEmul,witVar,thy]) (Subst.ofList [(⟨"x",.msg⟩,x),(⟨"e",.msg⟩,y),(⟨"f",.msg⟩,z)]) (by apply wit_sub <;> simp <;> tauto)
  · exact wit_ax (witPow (witMul (witVar "x") (witVar "y")) (witVar "e")) (witMul (witPow (witVar "x") (witVar "e")) (witPow (witVar "y") (witVar "e"))) (by simp [witPow,witMul,witVar,thy]) (Subst.ofList [(⟨"x",.msg⟩,x),(⟨"y",.msg⟩,y),(⟨"e",.msg⟩,z)]) (by apply wit_sub <;> simp <;> tauto)
  · exact wit_ax (witEmul (witVar "e") (witVar "f")) (witEmul (witVar "f") (witVar "e")) (by simp [witEmul,witVar,thy]) (Subst.ofList [(⟨"e",.msg⟩,y),(⟨"f",.msg⟩,z)]) (by apply wit_sub <;> simp <;> tauto)

theorem wit_hash_cong : ∀ {x y}, witGood x → witGood y → witEq x y → witEq (witHash x) (witHash y) := by
  intro x y hx hy h
  exact EqE.app ⟨"h",1⟩ (.cons h .nil) (wit_good_ops.1 _ hx).1.2 (wit_good_ops.1 _ hy).1.2

theorem wit_bin_cong : ∀ (n : String), (⟨n,2⟩ : FunctionSymbol) ∈ thy.sig.symbols → ∀ {x x' y y'}, witGood x → witGood x' → witGood y → witGood y' → witEq x x' → witEq y y' → witEq (.app ⟨n,2⟩ [x,y]) (.app ⟨n,2⟩ [x',y']) := by
  intro n hn x x' y y' hx hx' hy hy' ex ey
  apply EqE.app _ (.cons ex (.cons ey .nil)) <;>
    simp only [Term.wellSorted_app, hn, List.length_cons, List.length_nil, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, true_and] <;> tauto

theorem wit_forward : ∀ (x : Term) (S : List Fact) (tr : List (List Fact)) (ns : List Term), x.isGround → witGood x → Run thy.equations thy.sig thy.protocol (S ++ [witOut x]) tr ns → Run thy.equations thy.sig thy.protocol ((S ++ [kFact x]) ++ [witIn x]) (tr ++ [[], [kFact x]]) ns := by
  intro x S tr ns hg hw hr
  let σ := Subst.ofList [(⟨"x.0",.msg⟩,x)]
  have hσ : σ.valuation thy.sig := Subst.valuation_ofList _ (by intro p hp; simp only [List.mem_singleton] at hp; subst p; exact ⟨hg,hw.2,hw.1⟩)
  have r1 : Run thy.equations thy.sig thy.protocol (S ++ [kFact x]) (tr ++ [[]]) ns := by
    refine Run.step_exact MD.out σ S hr (Theory.md_mem_allRules (MD.out_mem _)) hσ ?_ ?_ rfl ?_
    · change (↑(S ++ [witOut x]) : Multiset Fact) = {witOut x} + ↑S
      rw [← Multiset.coe_add, Multiset.coe_singleton, Multiset.add_comm]
    · intro p hp h
      simp only [MD.out, Multiset.mem_singleton] at hp
      subst p
      cases h
    · rw [← Multiset.coe_add, Multiset.coe_singleton]
      rfl
  rw [show [[], [kFact x]] = ([[]] ++ [[kFact x]]) from rfl, ← List.append_assoc]
  refine Run.step_exact MD.inn σ (S ++ [kFact x]) r1 (Theory.md_mem_allRules (MD.inn_mem _)) hσ ?_ ?_ rfl ?_
  · change _ = 0 + _
    simp
  · intro p hp _
    simp only [MD.inn, Multiset.mem_singleton] at hp
    subst p
    change kFact x ∈ S ++ [kFact x]
    simp
  · rw [← Multiset.coe_add, Multiset.coe_singleton]
    rfl

theorem wit_nonzero : ¬ witEq witA witZero ∧ ¬ witEq witB witZero := by
  constructor <;> apply Model.not_eqE wit_alg_ok (fun _ _ => 0) <;> intro h <;> have hh := congrFun h [] <;> revert hh <;> decide

def witNest : List Term → Term → Term
  | [], k => k
  | t :: ts, k => witPair t (witNest ts k)
abbrev witRun := Run thy.equations thy.sig thy.protocol
def witTr7 : List (List Fact) := [[],[],[witReg],[],[],[],[kFact witAmsg]]
def witTr11 := witTr7 ++ [[],[witNeq witA],[],[kFact witBmsg]]
def witTr14 := witTr11 ++ [[witNeq witB,witConfirm witSK],[],[kFact (witM witSK)]]
def witTr : List (List Fact) := witTr14 ++ [[witSA],[],[kFact (witReply witSK)],[witCA]]
def witState7 : List Fact := [witPwd,witVerifier,witC1,kFact witAmsg,witIn witAmsg]
def witState11 : List Fact := [witPwd,witVerifier,witC1,kFact witAmsg,witS1,kFact witBmsg,witIn witBmsg]
def witState14 : List Fact := [witPwd,witVerifier,kFact witAmsg,witS1,kFact witBmsg,witC2 witSK,kFact (witM witSK),witIn (witM witSK)]
def witNs7 : List Term := [witAexp,witSalt,witP]
def witNs : List Term := witBexp :: witNs7

theorem wit_swap_pow : ∀ x y z, witGood x → witGood y → witGood z → witEq (witPow (witPow x y) z) (witPow (witPow x z) y) := by
  intro x y z hx hy hz
  have h1 := wit_pow_laws x y z hx hy hz
  have h2 := wit_pow_laws x z y hx hz hy
  refine h1.2.1.trans ((wit_bin_cong "pow" (by simp [thy]) hx hx (wit_good_ops.2 y z hy hz).2.2.2.2.1 (wit_good_ops.2 z y hz hy).2.2.2.2.1 (.refl _) h1.2.2.2).trans h2.2.1.symm)

theorem wit_run7 : witRun witState7 witTr7 witNs7 := by
  have r0 : witRun [] [] [] := Run.nil
  have r1 : witRun [frFact witP] [[]] [witP] := Run.freshValue "password" r0 (by simp)
  have r2 : witRun [frFact witP,frFact witSalt] [[],[]] [witSalt,witP] := Run.freshValue "salt" r1 (by decide)
  have r3 : witRun [witPwd,witVerifier] [[],[],[witReg]] [witSalt,witP] := by
    refine Run.step_exact rule_Register witRegisterSub [] r2 (Theory.mem_allRules_of_mem (by simp [thy])) ?_ (by decide) ?_ rfl rfl
    · unfold witRegisterSub witIds
      apply Subst.valuation_ofList
      simp [witI,witS,witPub,witP,witSalt,witFr]
    · intro p hp h
      simp [rule_Register, Multiset.mem_coe] at hp
      rcases hp with rfl|rfl <;> cases h
  have r4 : witRun [witPwd,witVerifier,frFact witAexp] [[],[],[witReg],[]] witNs7 := Run.freshValue "alpha" r3 (by decide)
  have r5 : witRun [witPwd,witVerifier,witC1,witOut witAmsg] [[],[],[witReg],[],[]] witNs7 := by
    refine Run.step_exact rule_Client_1 witC1Sub [witPwd,witVerifier] r4 (Theory.mem_allRules_of_mem (by simp [thy])) ?_ (by decide) ?_ rfl rfl
    · unfold witC1Sub witIds
      apply Subst.valuation_ofList
      simp [witI,witS,witPub,witP,witAexp,witFr]
    · intro p hp h
      simp [rule_Client_1, Multiset.mem_coe] at hp
      rcases hp with rfl|rfl
      · change witPwd ∈ _
        simp
      · cases h
  exact wit_forward witAmsg [witPwd,witVerifier,witC1] _ _ (by decide) (by simp [witGood,witAmsg,witA,witI,witAexp,witG,witPub,witFr,witPow,witPair,thy,Term.wellSorted]) r5

theorem wit_nest_cong : ∀ ts : List Term, ∀ {x y : Term}, (∀ t ∈ ts, witGood t) → witGood x → witGood y → witEq x y → witGood (witNest ts x) ∧ witGood (witNest ts y) ∧ witEq (witNest ts x) (witNest ts y) := by
  intro ts
  induction ts with
  | nil =>
    intro x y _ hx hy h
    exact ⟨hx,hy,h⟩
  | cons t ts ih =>
    intro x y ht hx hy h
    have h1 := ht t (by simp)
    obtain ⟨h2,h3,h4⟩ := ih (fun u hu => ht u (by simp [hu])) hx hy h
    exact ⟨(wit_good_ops.2 _ _ h1 h2).1, (wit_good_ops.2 _ _ h1 h3).1, wit_bin_cong "pair" (by simp [thy]) h1 h1 h2 h3 (.refl _) h4⟩

theorem wit_s1_val : witS1Sub.valuation thy.sig := by
  unfold witS1Sub witIds
  apply Subst.valuation_ofList
  simp [witI,witS,witPub,witFr,witSalt,witA,witV,witG,witAexp,witBexp,witPow,witHash,witPair,witX,witP,thy,Term.wellSorted]

theorem wit_cancel : ∀ x y, witGood x → witGood y → witEq (witAdd (witAdd x y) (witNeg x)) y := by
  intro x y hx hy
  have hn := (wit_good_ops.1 x hx).2
  have hz : witGood witZero := by simp [witGood,witZero,thy,Term.wellSorted]
  have hxy := (wit_good_ops.2 x y hx hy).2.1
  have hyx := (wit_good_ops.2 y x hy hx).2.1
  have hxn := (wit_good_ops.2 x (witNeg x) hx hn).2.1
  have h1 : witEq (witAdd (witAdd x y) (witNeg x)) (witAdd (witAdd y x) (witNeg x)) := wit_bin_cong "gadd" (by simp [thy]) hxy hyx hn hn (wit_add_laws x y x hx hy hx).1 (.refl _)
  have h2 : witEq (witAdd y (witAdd x (witNeg x))) (witAdd y witZero) := wit_bin_cong "gadd" (by simp [thy]) hy hy hxn hz (.refl _) (wit_add_laws x x x hx hx hx).2.2.2
  exact h1.trans ((wit_add_laws y x (witNeg x) hy hx hn).2.1.trans (h2.trans (wit_add_laws y y y hy hy hy).2.2.1))

theorem wit_run11 : witS1Sub.valuation thy.sig → witRun witState11 witTr11 witNs := by
  intro hσ
  have r8 : witRun (witState7 ++ [frFact witBexp]) (witTr7 ++ [[]]) witNs := Run.freshValue "beta" wit_run7 (by decide)
  have r9 : witRun [witPwd,witVerifier,witC1,kFact witAmsg,witS1,witOut witBmsg] ((witTr7 ++ [[]]) ++ [[witNeq witA]]) witNs := by
    refine Run.step_exact rule_Server_1 witS1Sub [witPwd,witVerifier,witC1,kFact witAmsg] r8 (Theory.mem_allRules_of_mem (by simp [thy])) hσ (by decide) ?_ rfl rfl
    intro p hp h
    simp [rule_Server_1, Multiset.mem_coe] at hp
    rcases hp with rfl|rfl|rfl
    · change witVerifier ∈ witState7 ++ [frFact witBexp]
      simp [witState7]
    · cases h
    · cases h
  exact wit_forward witBmsg [witPwd,witVerifier,witC1,kFact witAmsg,witS1] _ _ (by decide) (by simp [witGood,witBmsg,witB,witKV,witV,witX,witI,witP,witSalt,witBexp,witG,witPub,witFr,witAdd,witMul,witHash,witPow,witPair,thy,Term.wellSorted]) r9

theorem wit_run18 : witS1Sub.valuation thy.sig → witRun witState14 witTr14 witNs → ∃ S, witRun S witTr witNs := by
  intro hσ r14
  have r15 : witRun [witPwd,witVerifier,kFact witAmsg,kFact witBmsg,witC2 witSK,kFact (witM witSK),witOut (witReply witSK)] (witTr14 ++ [[witSA]]) witNs := by
    refine Run.step_exact rule_Server_2 witS1Sub [witPwd,witVerifier,kFact witAmsg,kFact witBmsg,witC2 witSK,kFact (witM witSK)] r14 (Theory.mem_allRules_of_mem (by simp [thy])) hσ (by decide) ?_ rfl rfl
    intro p hp h
    simp [rule_Server_2, Multiset.mem_coe] at hp
    rcases hp with rfl|rfl <;> cases h
  have r17 := wit_forward (witReply witSK) [witPwd,witVerifier,kFact witAmsg,kFact witBmsg,witC2 witSK,kFact (witM witSK)] _ _ (by decide) (by simp [witGood,witReply,witM,witSK,witA,witU,witB,witKV,witV,witX,witI,witP,witSalt,witAexp,witBexp,witG,witPub,witFr,witAdd,witMul,witHash,witPow,witPair,thy,Term.wellSorted]) r15
  refine ⟨[witPwd,witVerifier,kFact witAmsg,kFact witBmsg,kFact (witM witSK),kFact (witReply witSK)], ?_⟩
  refine Run.step_exact rule_Client_3 witC3Sub [witPwd,witVerifier,kFact witAmsg,kFact witBmsg,kFact (witM witSK),kFact (witReply witSK)] r17 (Theory.mem_allRules_of_mem (by simp [thy])) ?_ (by decide) ?_ rfl (by rfl)
  · unfold witC3Sub witIds
    apply Subst.valuation_ofList
    simp [witM,witSK,witA,witU,witB,witKV,witV,witX,witI,witS,witP,witSalt,witAexp,witBexp,witG,witPub,witFr,witAdd,witMul,witHash,witPow,witPair,thy,Term.wellSorted]
  · intro p hp h
    simp [rule_Client_3, Multiset.mem_coe] at hp
    rcases hp with rfl|rfl <;> cases h

theorem wit_trace_fact : ∀ {n : Nat} {acts : List Fact} {g : Fact}, witTr[n]? = some acts → g ∈ acts → g ∈ [witReg,kFact witAmsg,witNeq witA,kFact witBmsg,witNeq witB,witConfirm witSK,kFact (witM witSK),witSA,kFact (witReply witSK),witCA] := by
  intro n acts g hget hg
  change g ∈ witTr.flatten
  exact List.mem_flatten.2 ⟨acts,List.mem_of_getElem? hget,hg⟩

theorem wit_run14 : witR2.EqE thy.equations thy.sig (rule_Client_2.subst witC2Sub) → witRun witState14 witTr14 witNs := by
  intro he
  have hσ : witC2Sub.valuation thy.sig := by
    unfold witC2Sub witIds
    apply Subst.valuation_ofList
    simp [witB,witKV,witV,witX,witI,witS,witP,witSalt,witAexp,witBexp,witG,witPub,witFr,witAdd,witMul,witHash,witPow,witPair,thy,Term.wellSorted]
  have r12 : witRun [witPwd,witVerifier,kFact witAmsg,witS1,kFact witBmsg,witC2 witSK,witOut (witM witSK)] (witTr11 ++ [[witNeq witB,witConfirm witSK]]) witNs := by
    refine Run.step_modE rule_Client_2 witC2Sub witR2 [witPwd,witVerifier,kFact witAmsg,witS1,kFact witBmsg] (wit_run11 wit_s1_val) (Theory.mem_allRules_of_mem (by simp [thy])) hσ he (by decide) ?_ rfl rfl
    intro p hp h
    simp [witR2, Multiset.mem_coe] at hp
    rcases hp with rfl|rfl <;> cases h
  exact wit_forward (witM witSK) [witPwd,witVerifier,kFact witAmsg,witS1,kFact witBmsg,witC2 witSK] _ _ (by decide) (by simp [witGood,witM,witSK,witA,witU,witB,witKV,witV,witX,witI,witP,witSalt,witAexp,witBexp,witG,witPub,witFr,witAdd,witMul,witHash,witPow,witPair,thy,Term.wellSorted]) r12

theorem wit_key_eq : witEq witCK witSK := by
  have hg : witGood witG := by simp [witGood,witG,witPub]
  have ha : witGood witAexp := by simp [witGood,witAexp,witFr]
  have hb : witGood witBexp := by simp [witGood,witBexp,witFr]
  have hx : witGood witX := by simp [witGood,witX,witHash,witPair,witSalt,witI,witP,witFr,witPub,thy,Term.wellSorted]
  have hu : witGood witU := by simp [witGood,witU,witA,witB,witKV,witV,witX,witI,witP,witSalt,witAexp,witBexp,witG,witPub,witFr,witAdd,witMul,witHash,witPow,witPair,thy,Term.wellSorted]
  have hkv : witGood witKV := by simp [witGood,witKV,witV,witX,witI,witP,witSalt,witG,witPub,witFr,witMul,witHash,witPow,witPair,thy,Term.wellSorted]
  have gpow : ∀ {s t}, witGood s → witGood t → witGood (witPow s t) := fun hs ht => (wit_good_ops.2 _ _ hs ht).2.2.2.2.2
  have gadd : ∀ {s t}, witGood s → witGood t → witGood (witAdd s t) := fun hs ht => (wit_good_ops.2 _ _ hs ht).2.1
  have gmul : ∀ {s t}, witGood s → witGood t → witGood (witMul s t) := fun hs ht => (wit_good_ops.2 _ _ hs ht).2.2.1
  have ht := (wit_good_ops.2 _ _ hu hx).2.2.2.2.1
  have he := (wit_good_ops.2 _ _ ha ht).2.2.2.1
  have hgb := gpow hg hb
  have hga := gpow hg ha
  have hV := gpow hg hx
  have hbase := gadd (gadd hkv hgb) (wit_good_ops.1 _ hkv).2
  have cpow : ∀ {s s' t}, witGood s → witGood s' → witGood t → witEq s s' → witEq (witPow s t) (witPow s' t) := fun hs hs' ht' e => wit_bin_cong "pow" (by simp [thy]) hs hs' ht' ht' e (.refl _)
  have hleft := cpow hbase hgb he (wit_cancel _ _ hkv hgb)
  have hdis := (wit_pow_laws _ _ _ hgb ha ht).1
  have hfirst := wit_swap_pow _ _ _ hg hb ha
  have hsecond := (wit_pow_laws _ _ _ hgb hu hx).2.1.symm.trans ((wit_swap_pow _ _ _ hgb hu hx).trans ((cpow (gpow hgb hx) (gpow hV hb) hu (wit_swap_pow _ _ _ hg hb hx)).trans (wit_swap_pow _ _ _ hV hb hu)))
  have hmid := wit_bin_cong "gmul" (by simp [thy]) (gpow hgb ha) (gpow hga hb) (gpow hgb ht) (gpow (gpow hV hu) hb) hfirst hsecond
  have hback := (wit_pow_laws _ _ _ hga (gpow hV hu) hb).2.2.1.symm
  exact wit_hash_cong (gpow hbase he) (gpow (gmul hga (gpow hV hu)) hb) (hleft.trans (hdis.trans (hmid.trans hback)))

theorem wit_r2_eq : witR2.EqE thy.equations thy.sig (rule_Client_2.subst witC2Sub) := by
  have hK : witGood witSK ∧ witGood witCK := by
    simp [witGood,witCK,witSK,witA,witU,witB,witKV,witV,witX,witI,witP,witSalt,witAexp,witBexp,witG,witPub,witFr,witEadd,witEmul,witNeg,witAdd,witMul,witHash,witPow,witPair,thy,Term.wellSorted]
  have hprefix : ∀ t ∈ [witPub "M1",witI,witSalt,witA,witB], witGood t := by
    simp [witGood,witA,witB,witKV,witV,witX,witI,witP,witSalt,witAexp,witBexp,witG,witPub,witFr,witAdd,witMul,witHash,witPow,witPair,thy,Term.wellSorted]
  obtain ⟨hw1,hw2,hn⟩ := wit_nest_cong _ hprefix hK.1 hK.2 wit_key_eq.symm
  have hm : witEq (witM witSK) (witM witCK) := wit_hash_cong hw1 hw2 hn
  refine ⟨rfl, FactMultiset.EqE.refl _ _ _, ?_, ?_⟩
  · change FactMultiset.EqE _ _ (↑([witNeq witB,witConfirm witSK] : List Fact)) (↑([witNeq witB,witConfirm witCK] : List Fact))
    exact FactMultiset.EqE.of_forall2 (.cons (Fact.EqE.refl _ _ _) (.cons ⟨rfl,.cons (.refl _) (.cons (.refl _) (.cons wit_key_eq.symm .nil))⟩ .nil))
  · change FactMultiset.EqE _ _ (↑([witC2 witSK,witOut (witM witSK)] : List Fact)) (↑([witC2 witCK,witOut (witM witCK)] : List Fact))
    exact FactMultiset.EqE.of_forall2 (.cons ⟨rfl,.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons hm (.cons wit_key_eq.symm .nil))))⟩ (.cons ⟨rfl,.cons hm .nil⟩ .nil))

theorem wit_final_run : ∃ S, witRun S witTr witNs := by
  exact wit_run18 wit_s1_val (wit_run14 wit_r2_eq)

theorem wit_no_diag : ∀ (t : Term) (g : Fact), g ∈ [witReg,kFact witAmsg,witNeq witA,kFact witBmsg,witNeq witB,witConfirm witSK,kFact (witM witSK),witSA,kFact (witReply witSK),witCA] → ¬ Fact.EqE thy.equations thy.sig ⟨⟨"Neq",false,2⟩,[t,t]⟩ g := by
  intro t g hm he
  have hs := he.1
  change (⟨"Neq",false,2⟩ : FactSymbol) = g.symbol at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | (revert hs; decide)
    | (have h := he.2; change List.Forall₂ witEq [t,t] _ at h; simp only [witNeq, Forall2.cons_iff, Forall2.nil_iff, and_true] at h; first | exact wit_nonzero.1 (h.1.symm.trans h.2) | exact wit_nonzero.2 (h.1.symm.trans h.2))

theorem wit_no_action : ∀ (f : Fact) (i : String) (θ : Valuation thy.sig), f.symbol.name = "Eq" ∨ f.symbol.name = "RevealPw" ∨ f.symbol.name = "RevealVerifier" → ¬ (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists witTr) θ := by
  intro f i θ hn hh
  rcases (Formula.sat_act _ _ _ _ _ _).1 hh with ⟨n,_,a,ha,g,hg,he⟩
  have hm := wit_trace_fact ha hg
  have h := congrArg FactSymbol.name he.1
  change f.symbol.name = g.symbol.name at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hn with hn|hn|hn <;> rw [hn] at h <;> revert h <;> decide

theorem srp_rule_action_origin : ∀ {σ : Subst} {r : Rule} {f : Fact}, f ∈ (r.subst σ).acts → ∃ g ∈ r.acts, g.subst σ = f := by
  intro σ r f hf
  simpa only [Rule.subst_acts, Multiset.mem_map] using hf

theorem srp_run_action_origin : ∀ {S tr ns}, witRun S tr ns → ∀ {j acts f}, tr[j]? = some acts → f ∈ acts → ∃ S₀ tr₀ ns₀ S₁ ρ r, ∃ σ : Subst, witRun S₀ tr₀ ns₀ ∧ tr₀ = tr.take j ∧ LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ r ∈ thy.protocol ∧ σ.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst σ) ∧ f ∈ ρ.acts := by
  intro S tr ns hr
  have extend : ∀ {S tr ns ρ S'} {acts : List Fact}, witRun S tr ns → LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → (∀ {j as f}, tr[j]? = some as → f ∈ as → ∃ S₀ tr₀ ns₀ S₁ ρ₀ r, ∃ σ : Subst, witRun S₀ tr₀ ns₀ ∧ tr₀ = tr.take j ∧ LStep thy.equations thy.sig thy.protocol S₀ ρ₀ S₁ ∧ r ∈ thy.protocol ∧ σ.valuation thy.sig ∧ ρ₀.EqE thy.equations thy.sig (r.subst σ) ∧ f ∈ ρ₀.acts) → ∀ {j as f}, (tr ++ [acts])[j]? = some as → f ∈ as → ∃ S₀ tr₀ ns₀ S₁ ρ₀ r, ∃ σ : Subst, witRun S₀ tr₀ ns₀ ∧ tr₀ = (tr ++ [acts]).take j ∧ LStep thy.equations thy.sig thy.protocol S₀ ρ₀ S₁ ∧ r ∈ thy.protocol ∧ σ.valuation thy.sig ∧ ρ₀.EqE thy.equations thy.sig (r.subst σ) ∧ f ∈ ρ₀.acts := by
    intro S tr ns ρ S' acts hr hs he ih j as f hj hf
    rw [List.getElem?_append] at hj
    split at hj
    next hlt =>
      obtain ⟨S₀,tr₀,ns₀,S₁,ρ₀,r,σ,h₀,htr,hstep,hm,hσ,hEq,hf₀⟩ := ih hj hf
      refine ⟨S₀,tr₀,ns₀,S₁,ρ₀,r,σ,h₀,?_,hstep,hm,hσ,hEq,hf₀⟩
      rwa [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    next hlt =>
      have hlen := (List.getElem?_eq_some_iff.1 hj).1
      simp only [List.length_singleton] at hlen
      have hpos : j = tr.length := by omega
      subst j
      simp at hj
      subst as
      have hf' : f ∈ ρ.acts := by rw [he]; exact Multiset.mem_coe.2 hf
      have hsCopy := hs
      obtain ⟨r', ⟨r, hm, σ, hσ, rfl⟩, hg, hEq, hFr, ht, hl, hp⟩ := hsCopy
      rcases hm with hm | hm
      · exact ⟨S,tr,ns,S',ρ,r,σ,hr,by simp,hs,hm,hσ,hEq,hf'⟩
      · rw [Set.mem_singleton_iff] at hm
        subst r
        obtain ⟨g,hg',-⟩ := hEq.2.2.1.mem hf'
        simp [freshRule] at hg'
  induction hr with
  | nil => simp
  | step acts hr hs he hn ih => exact extend hr hs he (fun {_ _ _} => ih)
  | fresh acts x hr hs he hx hn ih => exact extend hr hs he (fun {_ _ _} => ih)

theorem srp_action_rule_cases : ∀ {r : Rule} {f : Fact}, r ∈ thy.protocol → f ∈ r.acts → (f.symbol.name = "ClientAccept" → r = rule_Client_3) ∧ (f.symbol.name = "K" → r = MD.inn) := by
  intro r f hr hf
  rw [Theory.mem_allRules] at hr
  rcases hr with hp|rfl|rfl|rfl|rfl|⟨fs,hfs,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [rule_Register, rule_Reveal_password, rule_Reveal_verifier, rule_Client_1, rule_Server_1, rule_Client_2, rule_Server_2, rule_Client_3, Multiset.mem_coe] at hf
    all_goals first | (rcases hf with rfl|rfl <;> simp) | (subst f; simp)
  · simp [MD.out] at hf
  · simp [MD.inn] at hf
    subst f
    simp [kFact]
  · simp [MD.fresh] at hf
  · simp [MD.pub] at hf
  · simp [MD.fn] at hf

theorem srp_step_match_premise : ∀ {S S' : List Fact} {ρ r : Rule} {σ : Subst} {p : Fact}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (r.subst σ) → p ∈ r.prems → ∃ q ∈ S, Fact.EqE thy.equations thy.sig (p.subst σ) q := by
  intro S S' ρ r σ p hs he hp
  have hp' : p.subst σ ∈ (r.subst σ).prems := by
    simp only [Rule.subst_prems, Multiset.mem_map]
    exact ⟨p, hp, rfl⟩
  obtain ⟨q,hq,heq⟩ := he.2.1.symm.mem hp'
  exact ⟨q, hs.mem_prem hq, heq⟩

def srpAccept (I S k : Term) : Fact := ⟨⟨"ClientAccept",false,3⟩,[I,S,k]⟩
def srpStage (I S A m k : Term) : Fact := ⟨⟨"Client_2",false,5⟩,[I,S,A,m,k]⟩
def srpAppears (tr : List (List Fact)) (j : Nat) (f : Fact) : Prop := ∃ acts, tr[j]? = some acts ∧ ∃ g ∈ acts, Fact.EqE thy.equations thy.sig f g

theorem srp_accept_origin : ∀ {S tr ns j I T k}, witRun S tr ns → srpAppears tr j (srpAccept I T k) → ∃ S₀ ns₀ A m z c inp, witRun S₀ (tr.take j) ns₀ ∧ c ∈ S₀ ∧ inp ∈ S₀ ∧ witEq k z ∧ Fact.EqE thy.equations thy.sig (srpStage I T A m z) c ∧ Fact.EqE thy.equations thy.sig (witIn (witHash (witPair A (witPair m z)))) inp := by
  intro S tr ns j I T k hr happ
  obtain ⟨acts,hj,f,hf,hef⟩ := happ
  obtain ⟨S₀,tr₀,ns₀,S₁,ρ,r,σ,h₀,htr,hs,hm,hσ,he,hf'⟩ := srp_run_action_origin hr hj hf
  obtain ⟨g,hg,hefg⟩ := he.2.2.1.mem hf'
  obtain ⟨g₀,hg₀,rfl⟩ := srp_rule_action_origin hg
  have hcomb := hef.trans hefg
  have hn : g₀.symbol.name = "ClientAccept" := (congrArg FactSymbol.name hcomb.1).symm
  have hr3 := (srp_action_rule_cases hm hg₀).1 hn
  subst r
  simp [rule_Client_3, Multiset.mem_coe] at hg₀
  subst g₀
  let i₀ := σ ⟨"I",.pub⟩
  let s₀ := σ ⟨"S",.pub⟩
  let a := σ ⟨"A",.msg⟩
  let m := σ ⟨"M1",.msg⟩
  let z := σ ⟨"K",.msg⟩
  have ht : witEq I i₀ ∧ witEq T s₀ ∧ witEq k z := by
    have hh := hcomb.2
    change List.Forall₂ witEq [I,T,k] [i₀,s₀,z] at hh
    simpa using hh
  obtain ⟨c,hc,hec⟩ := srp_step_match_premise hs he (p := ⟨⟨"Client_2",false,5⟩,[.var ⟨"I",.pub⟩,.var ⟨"S",.pub⟩,witVar "A",witVar "M1",witVar "K"]⟩) (by simp [rule_Client_3, Multiset.mem_coe,witVar])
  obtain ⟨inp,hi,hei⟩ := srp_step_match_premise hs he (p := witIn (witHash (witPair (witVar "A") (witPair (witVar "M1") (witVar "K"))))) (by simp [rule_Client_3, Multiset.mem_coe, witIn,witHash,witPair,witVar])
  refine ⟨S₀,ns₀,a,m,z,c,inp,htr ▸ h₀,hc,hi,ht.2.2,?_,hei⟩
  apply Fact.EqE.trans (g := srpStage i₀ s₀ a m z) _ hec
  exact ⟨rfl,.cons ht.1 (.cons ht.2.1 (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil))))⟩

def srpHashAlg : Model where
  V := List Bool → Int
  const := witAlg.const
  fn := fun f xs => match f.name, xs with
    | "h", [x] => fun _ => if x [] = 0 then 2 else 3
    | _, _ => witAlg.fn f xs

theorem srp_hash_alg_ok : srpHashAlg.Satisfies thy.equations := by
  intro e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;>
    simp only [Model.eval_app, Model.eval_var, List.map_cons, List.map_nil] <;>
    funext w <;> change _ = _ <;> first | rfl | apply Int.add_comm | apply Int.add_assoc | apply Int.add_zero | apply Int.add_right_neg | apply Int.mul_comm | apply Int.mul_assoc | apply Int.mul_one | apply Int.mul_add

theorem srp_wit_key_not_sent : ∀ j : Nat, ¬ srpAppears witTr j (kFact witSK) := by
  intro j h
  obtain ⟨as, hj, f, hf, he⟩ := h
  have hmem := wit_trace_fact hj hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | (have hn := congrArg FactSymbol.name he.1; contradiction) | skip
  all_goals
    have hargs := he.2
    simp only [kFact, Forall2.cons_iff, Forall2.nil_iff, and_true] at hargs
    have hb := congrFun (Model.eval_sound srp_hash_alg_ok (fun _ _ => 1) hargs) []
    revert hb
    decide

theorem srp_send_origin : ∀ {S tr ns j k}, witRun S tr ns → srpAppears tr j (kFact k) → ∃ S₀ ns₀ g, witRun S₀ (tr.take j) ns₀ ∧ g ∈ S₀ ∧ Fact.EqE thy.equations thy.sig (kFact k) g := by
  intro S tr ns j k hr happ
  obtain ⟨acts,hj,f,hf,hef⟩ := happ
  obtain ⟨S₀,tr₀,ns₀,S₁,ρ,r,σ,h₀,htr,hs,hm,hσ,he,hf'⟩ := srp_run_action_origin hr hj hf
  obtain ⟨g,hg,hefg⟩ := he.2.2.1.mem hf'
  obtain ⟨g₀,hg₀,rfl⟩ := srp_rule_action_origin hg
  have hc := hef.trans hefg
  have hn : g₀.symbol.name = "K" := (congrArg FactSymbol.name hc.1).symm
  have hri := (srp_action_rule_cases hm hg₀).2 hn
  subst r
  have hp : g₀ ∈ MD.inn.prems := hg₀
  obtain ⟨q,hq,heq⟩ := srp_step_match_premise hs he hp
  exact ⟨S₀,ns₀,q,htr ▸ h₀,hq,hc.trans heq⟩

def srpPwReveal (I : Term) : Fact := ⟨⟨"RevealPw",false,1⟩,[I]⟩
def srpVerifierReveal (S I : Term) : Fact := ⟨⟨"RevealVerifier",false,2⟩,[S,I]⟩
def srpBefore (tr : List (List Fact)) (i : Nat) (f : Fact) : Prop := ∃ j < i, srpAppears tr j f
def srpListSecrecy (tr : List (List Fact)) : Prop := ∀ (I S k : Term) (i j : Nat), witGood I → witGood S → witGood k → I.isGround → S.isGround → k.isGround → srpAppears tr i (srpAccept I S k) → srpAppears tr j (kFact k) → srpBefore tr i (srpPwReveal I) ∨ srpBefore tr i (srpVerifierReveal S I)

theorem srp_list_secrecy_suffices : (∀ {S tr ns}, witRun S tr ns → thy.Admissible (Trace.ofLists tr) → srpListSecrecy tr) → thy.AllTraces lemma_client_key_secrecy := by
  intro hinv n trace hr ha
  obtain ⟨state,tr,ns,runEq,ht⟩ := (Theory.traces_iff_run thy trace).1 hr
  have hn : n = tr.length := by simpa using congrArg List.length ht
  subst n
  have ht' : trace = Trace.ofLists tr := Vector.toList_inj.1 (ht.trans (Trace.ofLists_toList tr).symm)
  subst trace
  have hi := hinv runEq ha
  intro θ
  change ∀ I : Dom thy.sig .msg, ∀ S : Dom thy.sig .msg, ∀ k : Dom thy.sig .msg, ∀ i : Dom thy.sig .temp, _
  intro I S k i
  let σ := (((θ.upd ⟨"I",.msg⟩ I).upd ⟨"S",.msg⟩ S).upd ⟨"K",.msg⟩ k).upd ⟨"i",.temp⟩ i
  change (Formula.act (srpAccept (witVar "I") (witVar "S") (witVar "K")) "i").sat _ _ _ σ → ((¬ ∃ j : Dom thy.sig .temp, (Formula.act (kFact (witVar "K")) "j").sat _ _ _ (σ.upd ⟨"j",.temp⟩ j)) ∨ (∃ j : Dom thy.sig .temp, (Formula.act (srpPwReveal (witVar "I")) "j").sat _ _ _ (σ.upd ⟨"j",.temp⟩ j) ∧ (σ.upd ⟨"j",.temp⟩ j).time "j" < (σ.upd ⟨"j",.temp⟩ j).time "i")) ∨ (∃ j : Dom thy.sig .temp, (Formula.act (srpVerifierReveal (witVar "S") (witVar "I")) "j").sat _ _ _ (σ.upd ⟨"j",.temp⟩ j) ∧ (σ.upd ⟨"j",.temp⟩ j).time "j" < (σ.upd ⟨"j",.temp⟩ j).time "i")
  intro hacc
  rw [Formula.sat_act] at hacc
  obtain ⟨ai, htime, hacc⟩ := hacc
  have hac : srpAppears tr ai (srpAccept I.1 S.1 k.1) := by
    simpa [srpAppears, srpAccept, σ, witVar, Fact.subst, Valuation.upd, Valuation.updSubst] using hacc
  by_cases hz : ∃ j : Dom thy.sig .temp, (Formula.act (kFact (witVar "K")) "j").sat thy.equations thy.sig (Trace.ofLists tr) (σ.upd ⟨"j",.temp⟩ j)
  · obtain ⟨j,hj⟩ := hz
    rw [Formula.sat_act] at hj
    obtain ⟨ki, -, hj⟩ := hj
    have hj' : srpAppears tr ki (kFact k.1) := by
      simpa [srpAppears, kFact, σ, witVar, Fact.subst, Valuation.upd, Valuation.updSubst] using hj
    have pr := hi I.1 S.1 k.1 ai ki ⟨I.2.1.1,I.2.2⟩ ⟨S.2.1.1,S.2.2⟩ ⟨k.2.1.1,k.2.2⟩ I.2.1.2 S.2.1.2 k.2.1.2 hac hj'
    have prepareTime : ∀ (z : Nat) (hz : z < ai), ∃ d : Dom thy.sig TSort.temp, (σ.upd ⟨"j",.temp⟩ d).1 ⟨"j",.temp⟩ = tp ((z : Rat) + 1) ∧ (σ.upd ⟨"j",.temp⟩ d).time "j" < (σ.upd ⟨"j",.temp⟩ d).time "i" := by
      intro z hz
      let d : Dom thy.sig TSort.temp := ⟨tp ((z : Rat) + 1), ⟨_, rfl⟩, by simp [tp]⟩
      have hjt : (σ.upd ⟨"j",.temp⟩ d).1 ⟨"j",.temp⟩ = tp ((z : Rat) + 1) := by simp [d]
      have hit : (σ.upd ⟨"j",.temp⟩ d).1 ⟨"i",.temp⟩ = tp ((ai : Rat) + 1) := by simpa using htime
      refine ⟨d,hjt,?_⟩
      rw [Valuation.time_of_eq hjt, Valuation.time_of_eq hit]
      exact Rat.add_lt_add_right.2 (Rat.natCast_lt_natCast.2 hz)
    rcases pr with ⟨z,haz,hp⟩|⟨z,haz,hp⟩
    · obtain ⟨d,hdt,hlt⟩ := prepareTime z haz
      refine Or.inl (Or.inr ⟨d,?_,hlt⟩)
      apply (Formula.sat_act _ _ _ _ _ _).2
      refine ⟨z,hdt,?_⟩
      simpa [srpAppears, srpPwReveal, σ, witVar, Fact.subst, Valuation.upd, Valuation.updSubst] using hp
    · obtain ⟨d,hdt,hlt⟩ := prepareTime z haz
      refine Or.inr ⟨d,?_,hlt⟩
      apply (Formula.sat_act _ _ _ _ _ _).2
      refine ⟨z,hdt,?_⟩
      simpa [srpAppears, srpVerifierReveal, σ, witVar, Fact.subst, Valuation.upd, Valuation.updSubst] using hp
  · exact Or.inl (Or.inl hz)

theorem srp_honest_list_secrecy : srpListSecrecy witTr := by
  intro I S k i j hI hS hk hgI hgS hgk ha hj
  exfalso
  obtain ⟨as,hai,f,hf,he⟩ := ha
  have hf' := wit_trace_fact hai hf
  have hname : f.symbol.name = "ClientAccept" := (congrArg FactSymbol.name he.1).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf'
  rcases hf' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try contradiction
  have hargs := he.2
  change List.Forall₂ witEq [I,S,k] [witI,witS,witSK] at hargs
  have hkey : witEq k witSK := by simpa using (show witEq I witI ∧ witEq S witS ∧ witEq k witSK from by simpa using hargs).2.2
  have heq : Fact.EqE thy.equations thy.sig (kFact witSK) (kFact k) := ⟨rfl, .cons hkey.symm .nil⟩
  obtain ⟨bs,hbj,g,hg,heg⟩ := hj
  exact srp_wit_key_not_sent j ⟨bs,hbj,g,hg,heq.trans heg⟩

theorem srp_state_secrecy_suffices : (∀ {S tr ns}, witRun S tr ns → thy.Admissible (Trace.ofLists tr) → ∀ (I T k : Term) (i j : Nat), witGood I → witGood T → witGood k → I.isGround → T.isGround → k.isGround → (∃ X ys A m z c inp, witRun X (tr.take i) ys ∧ c ∈ X ∧ inp ∈ X ∧ witEq k z ∧ Fact.EqE thy.equations thy.sig (srpStage I T A m z) c ∧ Fact.EqE thy.equations thy.sig (witIn (witHash (witPair A (witPair m z)))) inp) → (∃ X ys g, witRun X (tr.take j) ys ∧ g ∈ X ∧ Fact.EqE thy.equations thy.sig (kFact k) g) → srpBefore tr i (srpPwReveal I) ∨ srpBefore tr i (srpVerifierReveal T I)) → thy.AllTraces lemma_client_key_secrecy := by
  intro h
  apply srp_list_secrecy_suffices
  intro S tr ns run had I T k i j hI hT hk hgI hgT hgk ha hj
  exact h run had I T k i j hI hT hk hgI hgT hgk (srp_accept_origin run ha) (srp_send_origin run hj)

def srpFadd (a b : Fin 4) : Fin 4 := Fin.xor a b
def srpFmul (a b : Fin 4) : Fin 4 :=
  match b.val with
  | 0 => 0
  | 1 => a
  | 2 => match a.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1
  | _ => srpFadd a (match a.val with | 0 => 0 | 1 => 2 | 2 => 3 | _ => 1)
def srpFpow (a : Fin 4) (q : Fin 3) : Fin 4 := if a = 0 then 0 else match q.val with | 0 => 1 | 1 => a | _ => srpFmul a a
def srpFshift (a : Fin 4) (q : Fin 3) : Fin 4 := srpFpow a (q + 2)

theorem srp_exposed_difference : ∀ s d : Fin 4, ∃ q : Fin 3, let v := srpFpow 2 q; srpFadd s v ≠ 0 ∧ srpFadd d v ≠ 0 := by
  decide

theorem srp_field_laws : (∀ a b : Fin 4, srpFadd a b = srpFadd b a) ∧ (∀ a b c : Fin 4, srpFadd (srpFadd a b) c = srpFadd a (srpFadd b c)) ∧ (∀ a : Fin 4, srpFadd a 0 = a) ∧ (∀ a : Fin 4, srpFadd a a = 0) ∧ (∀ a b : Fin 4, srpFmul a b = srpFmul b a) ∧ (∀ a b c : Fin 4, srpFmul (srpFmul a b) c = srpFmul a (srpFmul b c)) ∧ (∀ a : Fin 4, srpFmul a 1 = a) ∧ (∀ a : Fin 4, srpFmul a 0 = 0) ∧ (∀ a b c : Fin 4, srpFmul a (srpFadd b c) = srpFadd (srpFmul a b) (srpFmul a c)) := by
  decide

theorem srp_pow_scalar_laws : (∀ (a b : Fin 4) (i : Fin 3), srpFpow (srpFmul a b) i = srpFmul (srpFpow a i) (srpFpow b i)) ∧ (∀ (a : Fin 4) (i j : Fin 3), srpFpow a (i+j) = srpFmul (srpFpow a i) (srpFpow a j)) ∧ (∀ (a : Fin 4) (i j : Fin 3), srpFpow (srpFpow a i) j = srpFpow a (i*j)) ∧ (∀ (a b : Fin 4) (i : Fin 3), srpFmul (srpFshift (srpFmul a b) i) b = srpFmul (srpFshift a i) (srpFpow b i)) ∧ (∀ (a : Fin 4) (i j : Fin 3), srpFmul (srpFshift a i) (srpFpow a j) = srpFshift a (i+j)) ∧ (∀ (a : Fin 4) (i j : Fin 3), srpFmul (srpFshift (srpFpow a i) j) (srpFshift a i) = srpFshift a (i*j)) := by
  decide

theorem srp_before_take : ∀ (tr : List (List Fact)) (i : Nat) (f : Fact), srpBefore tr i f ↔ ∃ j, srpAppears (tr.take i) j f := by
  intro tr i f
  constructor
  · rintro ⟨j,hj,as,has,g,hg,he⟩
    refine ⟨j, as, ?_, g, hg, he⟩
    simpa [List.getElem?_take, hj] using has
  · rintro ⟨j,as,has,g,hg,he⟩
    rw [List.getElem?_take] at has
    split at has
    · exact ⟨j, by assumption, as, has, g, hg, he⟩
    · contradiction

theorem srp_appears_take : ∀ {tr : List (List Fact)} {i j : Nat} {f : Fact}, srpAppears (tr.take i) j f ↔ j < i ∧ srpAppears tr j f := by
  intro tr i j f
  constructor
  · rintro ⟨as,has,g,hg,he⟩
    rw [List.getElem?_take] at has
    split at has
    · exact ⟨by assumption,as,has,g,hg,he⟩
    · contradiction
  · rintro ⟨hj,as,has,g,hg,he⟩
    exact ⟨as,by simpa [List.getElem?_take, hj] using has,g,hg,he⟩

abbrev srpPoint := Bool × Bool
abbrev srpCell := Fin 3 × (srpPoint → Fin 4) × Fin 4 × (srpPoint → Fin 4)
abbrev srpVal := List Bool → srpCell

def srpPlus (a b : srpCell) : srpCell :=
  (a.1+b.1, fun p => srpFadd (a.2.1 p) (b.2.1 p), srpFadd a.2.2.1 b.2.2.1,
    fun p => srpFadd (a.2.2.2 p) (b.2.2.2 p))
def srpTimes (a b : srpCell) : srpCell :=
  (a.1*b.1, fun p => srpFmul (a.2.1 p) (b.2.1 p), srpFmul a.2.2.1 b.2.2.1,
    fun p => srpFadd (srpFmul a.2.2.1 (b.2.2.2 p)) (srpFmul b.2.2.1 (a.2.2.2 p)))
def srpNeg (a : srpCell) : srpCell := (-a.1, a.2.1, a.2.2.1, a.2.2.2)
def srpCell0 : srpCell := (0, fun _ => 0, 0, fun _ => 0)
def srpCell1 : srpCell := (1, fun _ => 1, 1, fun _ => 0)
def srpEPlus (a b : srpCell) : srpCell := ((srpPlus a b).1, (srpPlus a b).2.1, 1, fun _ => 0)
def srpETimes (a b : srpCell) : srpCell := ((srpTimes a b).1, (srpTimes a b).2.1, 1, fun _ => 0)
def srpRaise (a e : srpCell) : srpCell := (1, fun _ => 1, srpFpow a.2.2.1 e.1,
  fun p => srpFmul (e.2.1 p) (srpFmul (srpFshift a.2.2.1 e.1) (a.2.2.2 p)))

def srpDifferential (c : Const → srpVal) (h : srpVal → srpVal) : Model where
  V := srpVal
  const := c
  fn := fun f xs => match f.name, xs with
    | "pair", [x,y] => fun w => match w with
      | [] => srpCell0
      | true :: w => x w
      | false :: w => y w
    | "fst", [x] => fun w => x (true :: w)
    | "snd", [x] => fun w => x (false :: w)
    | "h", [x] => h x
    | "gzero", [] => fun _ => srpCell0
    | "gone", [] => fun _ => srpCell1
    | "gadd", [x,y] => fun w => srpPlus (x w) (y w)
    | "gneg", [x] => fun w => srpNeg (x w)
    | "gmul", [x,y] => fun w => srpTimes (x w) (y w)
    | "eadd", [x,y] => fun w => srpEPlus (x w) (y w)
    | "emul", [x,y] => fun w => srpETimes (x w) (y w)
    | "pow", [x,y] => fun w => srpRaise (x w) (y w)
    | _, _ => fun _ => srpCell1

theorem srp_f_identities : (∀ a : Fin 4, srpFadd 0 a = a) ∧ (∀ a : Fin 4, srpFmul 0 a = 0) ∧ (∀ a : Fin 4, srpFmul 1 a = a) ∧ (∀ a b c : Fin 4, srpFmul (srpFadd a b) c = srpFadd (srpFmul a c) (srpFmul b c)) := by
  decide

theorem srp_cell_laws : (∀ a b : srpCell, srpPlus a b = srpPlus b a) ∧ (∀ a b c : srpCell, srpPlus (srpPlus a b) c = srpPlus a (srpPlus b c)) ∧ (∀ a : srpCell, srpPlus a srpCell0 = a) ∧ (∀ a : srpCell, srpPlus a (srpNeg a) = srpCell0) ∧ (∀ a b : srpCell, srpTimes a b = srpTimes b a) ∧ (∀ a b c : srpCell, srpTimes (srpTimes a b) c = srpTimes a (srpTimes b c)) ∧ (∀ a : srpCell, srpTimes a srpCell1 = a) ∧ (∀ a b c : srpCell, srpTimes a (srpPlus b c) = srpPlus (srpTimes a b) (srpTimes a c)) := by
  obtain ⟨ac, aa, az, an, mc, ma, mo, mz, md⟩ := srp_field_laws
  obtain ⟨az', mz', mo', md'⟩ := srp_f_identities
  have fc : ∀ a b : Fin 3, a + b = b + a := by decide
  have fa : ∀ a b c : Fin 3, a + b + c = a + (b + c) := by decide
  have fz : ∀ a : Fin 3, a + 0 = a := by decide
  have fn : ∀ a : Fin 3, a + -a = 0 := by decide
  have gc : ∀ a b : Fin 3, a * b = b * a := by decide
  have ga : ∀ a b c : Fin 3, a * b * c = a * (b * c) := by decide
  have go : ∀ a : Fin 3, a * 1 = a := by decide
  have gd : ∀ a b c : Fin 3, a * (b + c) = a * b + a * c := by decide
  letI : Std.Associative srpFadd := ⟨aa⟩
  letI : Std.Commutative srpFadd := ⟨ac⟩
  letI : Std.Associative srpFmul := ⟨ma⟩
  letI : Std.Commutative srpFmul := ⟨mc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    repeat' first | apply Prod.ext | apply funext; intro
    all_goals dsimp only [srpPlus, srpTimes, srpCell0, srpCell1, srpNeg, Prod.fst, Prod.snd]
    all_goals first | solve | exact fc _ _ | exact fa _ _ _ | exact fz _ | exact fn _ | exact gc _ _ | exact ga _ _ _ | exact go _ | exact gd _ _ _ | ((try simp only [az, az', an, mo, mo', mz, mz', md, md']) <;> ac_rfl)

theorem srp_cell_pow_laws : (∀ a e f : srpCell, srpRaise a (srpEPlus e f) = srpTimes (srpRaise a e) (srpRaise a f)) ∧ (∀ a e f : srpCell, srpRaise (srpRaise a e) f = srpRaise a (srpETimes e f)) ∧ (∀ a b e : srpCell, srpRaise (srpTimes a b) e = srpTimes (srpRaise a e) (srpRaise b e)) := by
  obtain ⟨ac, aa, az, an, mc, ma, mo, mz, md⟩ := srp_field_laws
  obtain ⟨az', mz', mo', md'⟩ := srp_f_identities
  obtain ⟨pMul,pAdd,pComp,sMul,sAdd,sComp⟩ := srp_pow_scalar_laws
  letI : Std.Associative srpFmul := ⟨ma⟩
  letI : Std.Commutative srpFmul := ⟨mc⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a e f
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (pAdd _ _ _) (funext fun w => ?_)))
    dsimp only [srpRaise, srpEPlus, srpPlus, srpTimes, Prod.fst, Prod.snd]
    rw [md', ac]
    congr 1
    · rw [show e.1 + f.1 = f.1 + e.1 from (by decide : ∀ x y : Fin 3, x+y=y+x) _ _, ← sAdd]; ac_rfl
    · rw [← sAdd]; ac_rfl
  · intro a e f
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (pComp _ _ _) (funext fun w => ?_)))
    dsimp only [srpRaise, srpETimes, srpTimes, Prod.fst, Prod.snd]
    rw [← sComp]
    ac_rfl
  · intro a b e
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (pMul _ _ _) (funext fun w => ?_)))
    dsimp only [srpRaise, srpTimes, Prod.fst, Prod.snd]
    rw [md, md]
    congr 1
    · rw [show srpFmul a.2.2.1 b.2.2.1 = srpFmul b.2.2.1 a.2.2.1 by exact mc _ _]
      calc
        _ = srpFmul (srpFmul (srpFshift (srpFmul b.2.2.1 a.2.2.1) e.1) a.2.2.1) (srpFmul (e.2.1 w) (b.2.2.2 w)) := by ac_rfl
        _ = _ := by rw [sMul]; ac_rfl
    · calc
        _ = srpFmul (srpFmul (srpFshift (srpFmul a.2.2.1 b.2.2.1) e.1) b.2.2.1) (srpFmul (e.2.1 w) (a.2.2.2 w)) := by ac_rfl
        _ = _ := by rw [sMul]; ac_rfl

theorem srp_differential_ok : ∀ c h, (srpDifferential c h).Satisfies thy.equations := by
  intro c h e he ρ
  obtain ⟨ac,aa,az,an,mc,ma,mo,md⟩ := srp_cell_laws
  obtain ⟨pc,pa,pm⟩ := srp_cell_pow_laws
  have chain : ∀ x y : srpCell, srpEPlus x y = srpEPlus y x := by
    intro x y; unfold srpEPlus; rw [ac]
  have chain' : ∀ x y z : srpCell, srpEPlus (srpEPlus x y) z = srpEPlus x (srpEPlus y z) := by
    intro x y z
    trans srpEPlus (srpPlus x y) z
    · rfl
    trans srpEPlus x (srpPlus y z)
    · unfold srpEPlus; rw [aa]
    · rfl
  have mix : ∀ x y : srpCell, srpETimes x y = srpETimes y x := by
    intro x y; unfold srpETimes; rw [mc]
  have mix' : ∀ x y z : srpCell, srpETimes (srpETimes x y) z = srpETimes x (srpETimes y z) := by
    intro x y z
    trans srpETimes (srpTimes x y) z
    · rfl
    trans srpETimes x (srpTimes y z)
    · unfold srpETimes; rw [ma]
    · rfl
  have mix'' : ∀ x y z : srpCell, srpETimes x (srpEPlus y z) = srpEPlus (srpETimes x y) (srpETimes x z) := by
    intro x y z
    trans srpETimes x (srpPlus y z)
    · rfl
    trans srpEPlus (srpTimes x y) (srpTimes x z)
    · unfold srpETimes srpEPlus; rw [md]
    · rfl
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he <;> subst e <;>
    simp only [Model.eval_app, Model.eval_var, List.map_cons, List.map_nil] <;>
    funext w <;> first | rfl | exact ac _ _ | exact aa _ _ _ | exact az _ | exact an _ | exact mc _ _ | exact ma _ _ _ | exact mo _ | exact md _ _ _ | exact chain _ _ | exact chain' _ _ _ | exact mix _ _ | exact mix' _ _ _ | exact mix'' _ _ _ | exact pc _ _ _ | exact pa _ _ _ | exact pm _ _ _

def srpFrSym : FactSymbol := ⟨"Fr",false,1⟩
def srpConsumes (m : Multiset Fact) (t : Term) : Nat := Multiset.count (frFact t) m
def srpLedger (S : List Fact) (ns : List Term) : Prop :=
  ∀ t : Term, srpConsumes (S : Multiset Fact) t ≤ (if t ∈ ns then 1 else 0)

def srpFrModel : Model where
  V := List Bool → Int
  const := fun c _ => match c with
    | .fresh n => (n.toList.foldl (fun i ch => i * 1114113 + (ch.toNat : Int) + 1) 1)
    | _ => 0
  fn := witAlg.fn

def srpFreshMark (n : String) : Model where
  V := List Bool → Int
  const := fun c _ => if c = .fresh n then 1 else 0
  fn := witAlg.fn

theorem srp_protocol_no_fr : ∀ {r ρ : Rule} {σ : Subst}, r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → ∀ c ∈ ρ.concs, c.symbol.name ≠ "Fr" := by
  intro r ρ σ hr he c hc
  obtain ⟨d,hd,hed⟩ := he.2.2.2.mem hc
  rw [Rule.subst_concs, Multiset.mem_map] at hd
  obtain ⟨f,hf,rfl⟩ := hd
  rw [hed.1, Fact.subst_symbol]
  exact (ms_protocol_syntax r hr).2.1 f hf

theorem srp_fresh_step_form : ∀ {S S' : List Fact} {ρ : Rule} {x : Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → NewFresh (S : Multiset Fact) (S' : Multiset Fact) x → ρ = ⟨"Fresh", 0, 0, {frFact x}⟩ ∧ x.isFreshName ∧ (S' : Multiset Fact) = (S : Multiset Fact) + {frFact x} := by
  classical
  intro S S' ρ x hs hf
  have hs' := hs
  obtain ⟨r,⟨r₀,hr₀,σ,hσ,rfl⟩,hg,he,hfres,hchange,hl,hp⟩ := hs'
  rcases hr₀ with hprot | hf₀
  · exact (LStep.not_newFresh hs (srp_protocol_no_fr hprot he) _ hf).elim
  · have hr : r₀ = freshRule := hf₀
    subst r₀
    have hrho := hfres ⟨freshRule,rfl,σ,hσ,rfl⟩
    subst ρ
    let y := σ ⟨"x",.fresh⟩
    change (S' : Multiset Fact) = (S : Multiset Fact) - lfacts 0 + {frFact y} at hchange
    simp [lfacts] at hchange
    have hx : x = y := by
      rw [newFresh_iff, hchange, Multiset.add_comm (S : Multiset Fact), Multiset.add_sub_cancel_right] at hf
      have h := Multiset.singleton_inj.mp hf
      simpa [frFact] using h.symm
    subst x
    refine ⟨rfl, ?_, hchange⟩
    have hg' : ∀ t : Term, t.isGround → t.sort ≼ .fresh → t.isFreshName := by
      intro t h₁ h₂
      cases t with
      | const c => cases c <;> simp_all [Term.isFreshName, TSort.subsort]
      | var v => simp at h₁
      | app f ts => simp [TSort.subsort] at h₂
    exact hg' _ (hσ.1 _) (hσ.2 _).2

theorem srp_nonfresh_step_form : ∀ {S S' : List Fact} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → (∀ x, ¬ NewFresh (S : Multiset Fact) (S' : Multiset Fact) x) → ∃ r ∈ thy.protocol, ∃ σ : Subst, σ.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst σ) := by
  classical
  intro S S' ρ hs hf
  obtain ⟨r,⟨r₀,hr₀,σ,hσ,rfl⟩,hg,he,hfres,hchange,hl,hp⟩ := hs
  rcases hr₀ with hprot | hf₀
  · exact ⟨r₀,hprot,σ,hσ,he⟩
  · have hr : r₀ = freshRule := hf₀
    subst r₀
    have hrho := hfres ⟨freshRule,rfl,σ,hσ,rfl⟩
    subst ρ
    let y := σ ⟨"x",.fresh⟩
    change (S' : Multiset Fact) = (S : Multiset Fact) - lfacts 0 + {frFact y} at hchange
    simp [lfacts] at hchange
    apply (hf y _).elim
    rw [newFresh_iff, hchange, Multiset.add_comm (S : Multiset Fact), Multiset.add_sub_cancel_right]

theorem srp_count_step : ∀ {S S' : List Fact} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → (∀ c ∈ ρ.concs, c.symbol.name ≠ "Fr") → ∀ t, srpConsumes (S' : Multiset Fact) t = srpConsumes (S : Multiset Fact) t - srpConsumes ρ.prems t ∧ srpConsumes ρ.prems t ≤ srpConsumes (S : Multiset Fact) t := by
  intro S S' ρ hs hc t
  obtain ⟨_,_,_,_,_,hchange,hlin,_⟩ := hs
  have hc' : Multiset.count (frFact t) ρ.concs = 0 := Multiset.count_eq_zero.2 (fun hm => hc _ hm rfl)
  have hl : Multiset.count (frFact t) (lfacts ρ.prems) = Multiset.count (frFact t) ρ.prems := by
    simp [lfacts,Multiset.count_filter,frFact]
  constructor
  · unfold srpConsumes
    rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hchange
    rw [hchange,Multiset.count_add,Multiset.count_sub,hl,hc',Nat.add_zero]
  · have h := (Multiset.le_iff_count.1 hlin) (frFact t)
    rw [hl] at h
    exact h

theorem srp_ledger : ∀ {S tr ns}, witRun S tr ns → srpLedger S ns := by
  intro S tr ns hr
  induction hr with
  | nil => intro t; simp [srpConsumes]
  | step acts hr hs ha hn ih =>
    obtain ⟨r,hr,σ,hσ,he⟩ := srp_nonfresh_step_form hs hn
    intro t
    rw [(srp_count_step hs (srp_protocol_no_fr hr he) t).1]
    exact le_trans (Nat.sub_le _ _) (ih t)
  | fresh acts x hr hs ha hfx hns ih =>
    obtain ⟨_,_,hchange⟩ := srp_fresh_step_form hs hfx
    intro t
    have old := ih t
    unfold srpConsumes at old ⊢
    rw [hchange, Multiset.count_add]
    by_cases ht : t = x
    · subst t
      simp [hns] at old ⊢
      exact old
    · have ht' : frFact t ≠ frFact x := fun h => ht (by simpa [frFact] using h)
      simpa [ht, ht'] using old

theorem srp_live_fresh : ∀ {S tr ns}, witRun S tr ns → ∀ f ∈ S, f.symbol.name = "Fr" → ∃ x ∈ ns, x.isFreshName ∧ f = frFact x := by
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts h hs ha hn ih =>
    obtain ⟨r,hr,σ,hσ,he⟩ := srp_nonfresh_step_form hs hn
    intro f hf hname
    rcases hs.mem_succ hf with old | new
    · exact ih f old hname
    · exact (srp_protocol_no_fr hr he f new hname).elim
  | fresh acts x h hs ha hfx hns ih =>
    obtain ⟨hr,hx,hchange⟩ := srp_fresh_step_form hs hfx
    intro f hf hname
    rcases hs.mem_succ hf with old | new
    · obtain ⟨y,hy,hfresh,rfl⟩ := ih f old hname
      exact ⟨y,by simp [hy],hfresh,rfl⟩
    · rw [hr] at new
      have hf' : f = frFact x := Multiset.mem_singleton.1 new
      exact ⟨x,by simp,hx,hf'⟩

theorem srp_fresh_mark_ok : ∀ n, (srpFreshMark n).Satisfies thy.equations := by
  intro n e he ρ
  have hm := wit_alg_ok e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he <;> subst e <;> exact hm

def srpAffine (f : srpPoint → Fin 4) : Prop := srpFadd (f (false,false)) (f (false,true)) = srpFadd (f (true,false)) (f (true,true))
def srpStable (f : srpPoint → Fin 4) : Prop := ∀ p, f p = f (false,false)
def srpSafe (x : srpVal) : Prop := ∀ w, srpStable (x w).2.1 ∧ srpAffine (x w).2.2.2
def srpAxisA (p : srpPoint) : Fin 4 := if p.1 then 1 else 0
def srpAxisB (p : srpPoint) : Fin 4 := if p.2 then 1 else 0
def srpHonestConst (a b : String) (c : Const) : srpVal :=
  fun _ => if c = .fresh a then (1,srpAxisA,1,fun _ => 0) else
    if c = .fresh b then (1,srpAxisB,1,fun _ => 0) else
    if c = .pub "g" then (1,fun _ => 1,2, fun _ => 2) else srpCell1
noncomputable def srpHonestHash (x : srpVal) : srpVal := by
  classical
  exact fun _ => if srpAffine (x []).2.2.2 then srpCell1 else (1,srpAxisA,1,fun _ => 0)
noncomputable def srpHonestModel (a b : String) : Model := srpDifferential (srpHonestConst a b) srpHonestHash
noncomputable def srpHonestEval (a b : String) (t : Term) : srpVal :=
  (srpHonestModel a b).eval (fun _ _ => srpCell1) t

def srpGenericX (I s p : Term) := witHash (witPair s (witHash (witPair I p)))
def srpGenericVerifier (I s p : Term) := witPow witG (srpGenericX I s p)
def srpGenericB (v b : Term) := witAdd (witMul (witHash (witPair (witPub "N") witG)) v) (witPow witG b)
def srpGenericSK (A B v b : Term) := witHash (witPow (witMul A (witPow v (witHash (witPair A B)))) b)

theorem srp_safe_raise : ∀ (x y : srpVal), srpSafe x → srpSafe y → srpSafe (fun w => srpRaise (x w) (y w)) := by
  intro x y hx hy w
  obtain ⟨ax,bx⟩ := hx w
  obtain ⟨ay,by'⟩ := hy w
  refine ⟨fun _ => rfl,?_⟩
  unfold srpAffine at bx ⊢
  dsimp only [srpRaise,Prod.snd,Prod.fst]
  rw [ay (false,true),ay (true,false),ay (true,true)]
  simp only [← srp_field_laws.2.2.2.2.2.2.2.2]
  rw [bx]

theorem srp_safe_plus : ∀ (x y : srpVal), srpSafe x → srpSafe y → srpSafe (fun w => srpPlus (x w) (y w)) := by
  intro x y hx hy w
  obtain ⟨ax,bx⟩ := hx w
  obtain ⟨ay,by'⟩ := hy w
  refine ⟨?_,?_⟩
  · intro p
    dsimp only [srpPlus,Prod.snd,Prod.fst]
    rw [ax p,ay p]
  · unfold srpAffine at bx by' ⊢
    dsimp only [srpPlus,Prod.snd,Prod.fst]
    letI : Std.Associative srpFadd := ⟨srp_field_laws.2.1⟩
    letI : Std.Commutative srpFadd := ⟨srp_field_laws.1⟩
    calc
      _ = srpFadd (srpFadd ((x w).2.2.2 (false,false)) ((x w).2.2.2 (false,true))) (srpFadd ((y w).2.2.2 (false,false)) ((y w).2.2.2 (false,true))) := by ac_rfl
      _ = _ := by rw [bx,by']; ac_rfl

theorem srp_honest_eval_ops : ∀ a b, let E := srpHonestEval a b; (∀ x y, E (witHash (witPair x y)) = fun _ => srpCell1) ∧ (∀ x y, E (witPow x y) = fun w => srpRaise (E x w) (E y w)) ∧ (∀ x y, E (witMul x y) = fun w => srpTimes (E x w) (E y w)) ∧ (∀ x, E (witHash x) = srpHonestHash (E x)) ∧ (∀ c, E (.const c) = srpHonestConst a b c) := by
  intro a b
  refine ⟨?_,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩
  intro x y
  change srpHonestHash (fun w => match w with | [] => srpCell0 | true :: w => srpHonestEval a b x w | false :: w => srpHonestEval a b y w) = _
  unfold srpHonestHash
  funext p
  rw [if_pos]
  rfl

theorem srp_honest_secret : ∀ (a b : String), a ≠ b → ∀ I s pw B : Term, ¬ srpSafe (srpHonestEval a b (srpGenericSK (witPow witG (witFr a)) B (srpGenericVerifier I s pw) (witFr b))) := by
  intro a b hab I s pw B h
  have hba := Ne.symm hab
  have h' := (h []).1 (true,false)
  obtain ⟨hp,hpow,hm,hh,hc⟩ := srp_honest_eval_ops a b
  unfold srpGenericSK srpGenericVerifier srpGenericX at h'
  rw [hh] at h'
  simp only [hp, hm, hpow, witFr,witG,witPub,hc,srpHonestConst,Const.fresh.injEq,Const.pub.injEq,reduceCtorEq,if_true,if_false,hba] at h'
  let g : srpCell := (1,fun _ => 1,2,fun _ => 2)
  let x : srpCell := (1,srpAxisA,1,fun _ => 0)
  let y : srpCell := (1,srpAxisB,1,fun _ => 0)
  have hbad : ¬ srpAffine (srpRaise (srpTimes (srpRaise g x) (srpRaise (srpRaise g srpCell1) srpCell1)) y).2.2.2 := by unfold srpAffine; decide
  change (srpHonestHash (fun _ => srpRaise (srpTimes (srpRaise g x) (srpRaise (srpRaise g srpCell1) srpCell1)) y) []).2.1 (true,false) = _ at h'
  unfold srpHonestHash at h'
  rw [if_neg hbad] at h'
  exact (by decide : srpAxisA (true,false) ≠ srpAxisA (false,false)) h'

theorem srp_fresh_eq_inj : ∀ {x y}, x.isFreshName → y.isFreshName → witEq x y → x = y := by
  intro x y hx hy he
  obtain ⟨a,rfl⟩ := ms_isFresh x hx
  obtain ⟨b,rfl⟩ := ms_isFresh y hy
  by_cases hab : a = b
  · cases hab; rfl
  · have hm := congrFun (Model.eval_sound (srp_fresh_mark_ok a) (fun _ _ => 0) he) []
    simp [srpFreshMark, Ne.symm hab] at hm

theorem srp_safe_times : ∀ (x y : srpVal), srpSafe x → srpSafe y → srpSafe (fun w => srpTimes (x w) (y w)) := by
  intro x y hx hy w
  obtain ⟨ax,bx⟩ := hx w
  obtain ⟨ay,by'⟩ := hy w
  refine ⟨?_,?_⟩
  · intro p
    dsimp only [srpTimes,Prod.snd,Prod.fst]
    rw [ax p,ay p]
  · unfold srpAffine at bx by' ⊢
    dsimp only [srpTimes,Prod.snd,Prod.fst]
    letI : Std.Associative srpFadd := ⟨srp_field_laws.2.1⟩
    letI : Std.Commutative srpFadd := ⟨srp_field_laws.1⟩
    calc
      _ = srpFadd (srpFadd (srpFmul (x w).2.2.1 ((y w).2.2.2 (false,false))) (srpFmul (x w).2.2.1 ((y w).2.2.2 (false,true)))) (srpFadd (srpFmul (y w).2.2.1 ((x w).2.2.2 (false,false))) (srpFmul (y w).2.2.1 ((x w).2.2.2 (false,true)))) := by ac_rfl
      _ = _ := by simp only [← srp_field_laws.2.2.2.2.2.2.2.2]; rw [bx,by']; simp only [srp_field_laws.2.2.2.2.2.2.2.2]; ac_rfl

theorem srp_honest_fn_closed : ∀ (c : Const → srpVal) (f : FunctionSymbol) (xs : List srpVal), f ∈ thy.sig.symbols → (∀ x ∈ xs, srpSafe x) → srpSafe ((srpDifferential c srpHonestHash).fn f xs) := by
  intro c f xs hf hx
  have hzero : srpSafe (fun _ => srpCell0) := fun _ => ⟨fun _ => rfl,rfl⟩
  have hone : srpSafe (fun _ => srpCell1) := fun _ => ⟨fun _ => rfl,rfl⟩
  have ph : ∀ x : srpVal, srpSafe x → srpSafe (srpHonestHash x) := by
    intro x h
    unfold srpHonestHash
    simpa only [if_pos (h []).2] using hone
  have neg : ∀ x : srpVal, srpSafe x → srpSafe (fun w => srpNeg (x w)) := by
    intro x h w; exact h w
  have ea : ∀ x y : srpVal, srpSafe x → srpSafe y → srpSafe (fun w => srpEPlus (x w) (y w)) := by
    intro x y hx hy w; exact ⟨(srp_safe_plus x y hx hy w).1,rfl⟩
  have em : ∀ x y : srpVal, srpSafe x → srpSafe y → srpSafe (fun w => srpETimes (x w) (y w)) := by
    intro x y hx hy w; exact ⟨(srp_safe_times x y hx hy w).1,rfl⟩
  have pair : ∀ x y : srpVal, srpSafe x → srpSafe y → srpSafe (fun w => match w with | [] => srpCell0 | true :: w => x w | false :: w => y w) := by
    intro x y hx hy w
    rcases w with _ | ⟨⟨⟩, w⟩
    · exact hzero []
    · exact hy w
    · exact hx w
  rw [ms_signature] at hf
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;>
    rcases hf with hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf|hf <;> subst f <;>
    first | exact hzero | exact hone | exact ph x (hx _ (by simp)) | exact neg x (hx _ (by simp)) | exact (fun w => hx x (by simp) (true::w)) | exact (fun w => hx x (by simp) (false::w)) | exact pair x y (hx _ (by simp)) (hx _ (by simp)) | exact srp_safe_plus x y (hx _ (by simp)) (hx _ (by simp)) | exact srp_safe_times x y (hx _ (by simp)) (hx _ (by simp)) | exact ea x y (hx _ (by simp)) (hx _ (by simp)) | exact em x y (hx _ (by simp)) (hx _ (by simp)) | exact srp_safe_raise x y (hx _ (by simp)) (hx _ (by simp))

abbrev srpEntry := Rule × Subst × FactMultiset
inductive srpJournal : List Fact → List (List Fact) → List Term → List srpEntry → Prop
  | nil : srpJournal [] [] [] []
  | step {S tr ns hist ρ S' r} {σ : Subst} (acts : List Fact) : srpJournal S tr ns hist →
      LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts →
      r ∈ thy.protocol → σ.valuation thy.sig → ρ.EqE thy.equations thy.sig (r.subst σ) →
      srpJournal S' (tr ++ [acts]) ns ((r, σ, ρ.prems) :: hist)
  | fresh {S tr ns hist ρ S'} (acts : List Fact) (x : Term) : srpJournal S tr ns hist →
      LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts →
      NewFresh (S : Multiset Fact) (S' : Multiset Fact) x → x ∉ ns →
      srpJournal S' (tr ++ [acts]) (x :: ns) hist

def srpUses (hist : List srpEntry) (t : Term) : Nat := (hist.map (fun e => srpConsumes e.2.2 t)).sum

def srpHonestPublic (a b : String) (f : Fact) : Prop :=
  (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") →
  ∀ x ∈ f.args, srpSafe (srpHonestEval a b x)

def srpHonestRegistry (a b : String) (f : Fact) : Prop :=
  (f.symbol.name = "Pwd" ∨ f.symbol.name = "Verifier") →
  ∀ x ∈ f.args, srpSafe (srpHonestEval a b x)

theorem srp_journal_run : ∀ {S tr ns hist}, srpJournal S tr ns hist → witRun S tr ns := by
  intro S tr ns hist h
  induction h with
  | nil => exact .nil
  | step acts h hs ha hr hσ he ih => exact .step _ ih hs ha (hs.not_newFresh (srp_protocol_no_fr hr he))
  | fresh acts x h hs ha hf hn ih => exact .fresh _ _ ih hs ha hf hn

theorem srp_run_journal : ∀ {S tr ns}, witRun S tr ns → ∃ hist, srpJournal S tr ns hist := by
  intro S tr ns h
  induction h with
  | nil => exact ⟨[],.nil⟩
  | step acts h hs ha hn ih =>
    obtain ⟨hist,hh⟩ := ih
    obtain ⟨r,hr,σ,hσ,he⟩ := srp_nonfresh_step_form hs hn
    exact ⟨_, .step _ hh hs ha hr hσ he⟩
  | fresh acts x h hs ha hf hn ih =>
    obtain ⟨hist,hh⟩ := ih
    exact ⟨_, .fresh _ x hh hs ha hf hn⟩

theorem srp_journal_ledger : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ t, srpConsumes (S : Multiset Fact) t + srpUses hist t = (if t ∈ ns then 1 else 0) := by
  intro S tr ns hist h
  induction h with
  | nil => intro t; simp [srpConsumes,srpUses]
  | step acts h hs ha hr hσ he ih =>
    intro t
    obtain ⟨heq,hle⟩ := srp_count_step hs (srp_protocol_no_fr hr he) t
    rw [heq]
    simp only [srpUses,List.map_cons,List.sum_cons,Prod.snd]
    have hi := ih t
    unfold srpUses at hi
    omega
  | fresh acts x h hs ha hf hn ih =>
    obtain ⟨_,_,hchange⟩ := srp_fresh_step_form hs hf
    intro t
    have old := ih t
    unfold srpConsumes at old ⊢
    rw [hchange,Multiset.count_add]
    by_cases ht : t = x
    · subst t
      simp [hn] at old ⊢
      omega
    · have ht' : frFact t ≠ frFact x := fun he => ht (by simpa [frFact] using he)
      simpa [ht,ht'] using old

theorem srp_honest_safe_fresh_other : ∀ a b n, n ≠ a → n ≠ b → srpSafe (srpHonestEval a b (witFr n)) := by
  intro a b n hna hnb w
  change srpStable ((srpHonestConst a b (.fresh n) w).2.1) ∧ srpAffine ((srpHonestConst a b (.fresh n) w).2.2.2)
  simp only [srpHonestConst,Const.fresh.injEq,hna,hnb,if_false,reduceCtorEq]
  exact ⟨fun _ => rfl,rfl⟩

theorem srp_valuation_fresh : ∀ {σ : Subst}, σ.valuation thy.sig → ∀ v : String, (σ ⟨v,.fresh⟩).isFreshName := by
  intro σ hσ v
  have hg := hσ.1 ⟨v,.fresh⟩
  have ht := (hσ.2 ⟨v,.fresh⟩).2
  generalize he : σ ⟨v,.fresh⟩ = t at hg ht ⊢
  cases t with
  | const c => cases c <;> simp_all [Term.isFreshName,TSort.subsort]
  | var v => simp at hg
  | app f ts => simp [TSort.subsort] at ht

theorem srp_honest_safe_public : ∀ a b n, srpSafe (srpHonestEval a b (witPub n)) := by
  intro a b n w
  change srpStable ((srpHonestConst a b (.pub n) w).2.1) ∧ srpAffine ((srpHonestConst a b (.pub n) w).2.2.2)
  simp only [srpHonestConst,Const.pub.injEq,if_false,reduceCtorEq]
  split <;> exact ⟨fun _ => rfl,rfl⟩

theorem srp_honest_safe_share : ∀ a b t, t.isFreshName → srpSafe (srpHonestEval a b (witPow witG t)) := by
  intro a b t ht
  obtain ⟨n,rfl⟩ := ms_isFresh t ht
  have hh := (srp_honest_eval_ops a b).2.1 witG (Term.const (.fresh n))
  rw [hh]
  intro w
  change srpStable (srpRaise (srpHonestConst a b (.pub "g") w) (srpHonestConst a b (.fresh n) w)).2.1 ∧ srpAffine (srpRaise (srpHonestConst a b (.pub "g") w) (srpHonestConst a b (.fresh n) w)).2.2.2
  simp only [srpHonestConst,Const.fresh.injEq,if_false,reduceCtorEq,if_true]
  split <;> (try split) <;> refine ⟨fun _ => rfl,?_⟩ <;> (clear * -; unfold srpAffine; decide)

theorem srp_eq_fresh_premise : ∀ {S tr ns S' : List Fact} , True := by
  intros; trivial

theorem srp_valuation_public : ∀ {σ : Subst}, σ.valuation thy.sig → ∀ v : String, ∃ n, σ ⟨v,.pub⟩ = witPub n := by
  intro σ hσ v
  have hg := hσ.1 ⟨v,.pub⟩
  have ht := (hσ.2 ⟨v,.pub⟩).2
  generalize he : σ ⟨v,.pub⟩ = t at hg ht ⊢
  cases t with
  | const c => cases c <;> simp_all [witPub,TSort.subsort]
  | var v => simp at hg
  | app f ts => simp [TSort.subsort] at ht

theorem srp_eq_fresh_premise_exact : ∀ {S tr ns S'} {ρ r : Rule} {σ : Subst} {x : Term}, witRun S tr ns → LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (r.subst σ) → x.isFreshName → frFact x ∈ (r.subst σ).prems → frFact x ∈ ρ.prems := by
  intro S tr ns S' ρ r σ x hrun hs he hx hp
  obtain ⟨q,hq,heq⟩ := he.2.1.symm.mem hp
  have hn : q.symbol.name = "Fr" := (congrArg FactSymbol.name heq.1).symm
  obtain ⟨y,hy,hfy,rfl⟩ := srp_live_fresh hrun q (hs.mem_prem hq) hn
  have hxy : witEq x y := by simpa [Fact.EqE,frFact] using heq
  have hexy := srp_fresh_eq_inj hx hfy hxy
  rwa [hexy]

abbrev srpMsg := {t : Term // witGood t}
def srpMsgRel : Setoid srpMsg where
  r t u := witEq t.val u.val
  iseqv := ⟨fun _ => .refl _, fun h => .symm h, fun h₁ h₂ => .trans h₁ h₂⟩
abbrev srpClass := Quotient srpMsgRel
def srpClassOf (t : srpMsg) : srpClass := Quotient.mk _ t

def srpDefaultMsg : srpMsg := ⟨witPub "", ⟨rfl, Term.wellSorted_const _ _⟩⟩
def srpClassConst (c : Const) : srpMsg := match c with
  | .time _ => srpDefaultMsg
  | .pub s => ⟨witPub s, ⟨rfl, Term.wellSorted_const _ _⟩⟩
  | .fresh s => ⟨witFr s, ⟨rfl, Term.wellSorted_const _ _⟩⟩

noncomputable def srpMsgApp (f : FunctionSymbol) (l : List srpMsg) : srpMsg := by
  classical
  exact if h : f ∈ thy.sig.symbols ∧ f.arity = l.length then
    ⟨.app f (l.map Subtype.val), ⟨rfl, by
      rw [Term.wellSorted_app]
      refine ⟨h.1, by simpa using h.2, ?_⟩
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact x.property⟩⟩
    else srpDefaultMsg

noncomputable def srpClassFn (f : FunctionSymbol) (l : List srpClass) : srpClass :=
  srpClassOf (srpMsgApp f (l.map Quotient.out))
noncomputable def srpClassModel : Model where
  V := srpClass
  const := fun c => srpClassOf (srpClassConst c)
  fn := srpClassFn

theorem srp_class_fn_app : ∀ (f : FunctionSymbol) (l : List srpMsg), f ∈ thy.sig.symbols → f.arity = l.length → srpClassFn f (l.map srpClassOf) = srpClassOf (srpMsgApp f l) := by
  intro f l hf hlen
  have hh : ∀ (xs : List srpMsg), List.Forall₂ witEq (((xs.map srpClassOf).map Quotient.out).map Subtype.val) (xs.map Subtype.val) := by
    intro xs
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      apply List.Forall₂.cons _ ih
      exact Quotient.exact (Quotient.out_eq (srpClassOf x))
  unfold srpClassFn
  apply Quotient.sound
  change witEq (srpMsgApp f ((l.map srpClassOf).map Quotient.out)).val (srpMsgApp f l).val
  have h₁ : f ∈ thy.sig.symbols ∧ f.arity = ((l.map srpClassOf).map Quotient.out).length := by simpa using And.intro hf hlen
  have h₂ : f ∈ thy.sig.symbols ∧ f.arity = l.length := ⟨hf,hlen⟩
  have w₁ := (srpMsgApp f ((l.map srpClassOf).map Quotient.out)).property.2
  have w₂ := (srpMsgApp f l).property.2
  simp only [srpMsgApp, dif_pos h₁, dif_pos h₂] at w₁ w₂ ⊢
  exact EqE.app _ (hh l) w₁ w₂

noncomputable def srpInterp (σ : Var → srpMsg) : Term → srpMsg
  | .var v => σ v
  | .const c => srpClassConst c
  | .app f ts => srpMsgApp f (ts.map (srpInterp σ))

theorem srp_class_interp : ∀ (σ : Var → srpMsg) (t : Term), witGood t → (srpInterp σ t).val = t.subst (fun v => (σ v).val) ∧ srpClassModel.eval (fun v => srpClassOf (σ v)) t = srpClassOf (srpInterp σ t) := by
  intro σ t
  let M : Model := ⟨srpClass,fun c => srpClassOf (srpClassConst c),srpClassFn⟩
  let ρ : Var → M.V := fun v => srpClassOf (σ v)
  change witGood t → _ ∧ M.eval ρ t = _
  refine Term.rec (motive_1 := fun t => witGood t → (srpInterp σ t).val = t.subst (fun v => (σ v).val) ∧ M.eval ρ t = srpClassOf (srpInterp σ t)) (motive_2 := fun ts => ∀ t ∈ ts, witGood t → (srpInterp σ t).val = t.subst (fun v => (σ v).val) ∧ M.eval ρ t = srpClassOf (srpInterp σ t)) ?_ ?_ ?_ ?_ ?_ t
  · intro c hw
    cases c with
    | fresh n => simp [srpInterp,srpClassConst,witFr,M]
    | pub n => simp [srpInterp,srpClassConst,witPub,M]
    | time q => exact (by simpa [witGood,TSort.subsort] using hw.1 : False).elim
  · intro v _
    simp [srpInterp,ρ]
  · intro f ts ih hw
    obtain ⟨hf,hlen,hargs⟩ := (Term.wellSorted_app _ _ _).mp hw.2
    constructor
    · rw [srpInterp,srpMsgApp,dif_pos ⟨hf,by simpa using hlen⟩]
      simp only [Term.subst_app,List.map_map]
      exact congrArg (Term.app f) (List.map_congr_left fun x hx => (ih x hx (hargs x hx)).1)
    · rw [Model.eval_app,srpInterp]
      have hh : ts.map (M.eval ρ) = (ts.map (srpInterp σ)).map srpClassOf := by
        rw [List.map_map]
        exact List.map_congr_left fun x hx => (ih x hx (hargs x hx)).2
      rw [hh]
      exact srp_class_fn_app f _ hf (by simpa using hlen)
  · simp
  · intro x xs i₁ i₂ y hy hw
    rcases List.mem_cons.1 hy with rfl | hy
    · exact i₁ hw
    · exact i₂ y hy hw

theorem srp_class_models_equations : srpClassModel.Satisfies thy.equations := by
  intro e he ρ
  let σ : Var → srpMsg := fun v => if v.sort = .msg then Quotient.out (ρ v) else srpDefaultMsg
  let τ : Subst := fun v => if v.sort = .msg then (σ v).val else v.sort.default
  have hτ : τ.wellSorted thy.sig := by
    intro v
    by_cases h : v.sort = .msg
    · have p := (σ v).property
      simpa only [τ,if_pos h,h] using And.intro p.2 p.1
    · simp only [τ,if_neg h]
      exact ⟨TSort.default_wellSorted _ _,TSort.default_sort _⟩
  have heq : e.wellSorted thy.sig := by
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he <;> subst e <;> simp [Equation.wellSorted,thy,Term.wellSorted]
  have hl : witGood e.lhs := ⟨by
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he <;> subst e <;> rfl,heq.1⟩
  have hr : witGood e.rhs := ⟨by rw [← heq.2.2]; exact hl.1,heq.2.1⟩
  let ρ' : Var → srpClassModel.V := fun v => srpClassOf (σ v)
  have hv : ∀ n : String, ρ ⟨n,.msg⟩ = ρ' ⟨n,.msg⟩ := by
    intro n
    change ρ ⟨n,.msg⟩ = Quotient.mk _ (Quotient.out (ρ ⟨n,.msg⟩))
    exact (Quotient.out_eq _).symm
  have heval : srpClassModel.eval ρ e.lhs = srpClassModel.eval ρ' e.lhs ∧ srpClassModel.eval ρ e.rhs = srpClassModel.eval ρ' e.rhs := by
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he <;> subst e <;>
      simp only [Model.eval_app,Model.eval_var,List.map_cons,List.map_nil,hv,and_self]
  have hc : srpClassOf (srpInterp σ e.lhs) = srpClassOf (srpInterp σ e.rhs) := by
      apply Quotient.sound
      change witEq (srpInterp σ e.lhs).val (srpInterp σ e.rhs).val
      rw [(srp_class_interp σ _ hl).1,(srp_class_interp σ _ hr).1]
      have hs : e.lhs.subst (fun v => (σ v).val) = e.lhs.subst τ ∧ e.rhs.subst (fun v => (σ v).val) = e.rhs.subst τ := by
        simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
        rcases he with he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he <;> subst e <;> exact ⟨rfl,rfl⟩
      rw [hs.1,hs.2]
      exact EqE.ax e τ he heq hτ
  have hi₁ : srpClassModel.eval ρ' e.lhs = srpClassOf (srpInterp σ e.lhs) := (srp_class_interp σ _ hl).2
  have hi₂ : srpClassModel.eval ρ' e.rhs = srpClassOf (srpInterp σ e.rhs) := (srp_class_interp σ _ hr).2
  exact heval.1.trans (hi₁.trans (hc.trans (hi₂.symm.trans heval.2.symm)))

noncomputable def srpLabeled (c : Const → srpVal) (h : srpClass → srpVal → srpVal) : Model where
  V := srpClass × srpVal
  const := fun k => (srpClassOf (srpClassConst k), c k)
  fn := fun f xs => (srpClassFn f (xs.map Prod.fst),
    match f.name, xs with
    | "h", [x] => h x.1 x.2
    | _, _ => (srpDifferential c (fun x => x)).fn f (xs.map Prod.snd))

theorem srp_ground_subst_self : ∀ (t : Term) (σ : Subst), t.isGround → t.subst σ = t := by
  intro t σ
  refine Term.rec (motive_1 := fun t => t.isGround → t.subst σ = t) (motive_2 := fun ts => ts.all Term.isGround → ts.map (Term.subst σ) = ts) ?_ ?_ ?_ ?_ ?_ t
  · intros; rfl
  · intro v h; simp at h
  · intro f ts ih hg
    simp only [Term.ground_app] at hg
    simp only [Term.subst_app',ih hg]
  · intros; rfl
  · intro t ts h₁ h₂ hg
    simp only [List.all_cons,Bool.and_eq_true] at hg
    simp only [List.map_cons,h₁ hg.1,h₂ hg.2]

theorem srp_labeled_ok : ∀ c h, (srpLabeled c h).Satisfies thy.equations := by
  intro c h e he ρ
  let L := srpLabeled c h
  let D := srpDifferential c id
  let ρ₁ : Var → srpClassModel.V := fun v => (ρ v).1
  let ρ₂ : Var → D.V := fun v => (ρ v).2
  have h₁ := srp_class_models_equations e he ρ₁
  have h₂ := srp_differential_ok c id e he ρ₂
  apply Prod.ext
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> exact h₁
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> exact h₂

theorem srp_honest_fact_transport : ∀ (a b : String) (P : FactSymbol → Prop) {f g : Fact}, Fact.EqE thy.equations thy.sig f g → (P g.symbol → ∀ t ∈ g.args, srpSafe (srpHonestEval a b t)) → P f.symbol → ∀ t ∈ f.args, srpSafe (srpHonestEval a b t) := by
  intro a b P f g he hg hp t ht
  obtain ⟨u,hu,heu⟩ := ms_eq_args _ _ he.2 t ht
  have evaleq : srpHonestEval a b t = srpHonestEval a b u := Model.eval_sound (srp_differential_ok _ _) (fun _ _ => srpCell1) heu
  rw [evaleq]
  exact hg (he.1 ▸ hp) u hu

theorem srp_safe_term_ops : ∀ a b, let P := fun t => srpSafe (srpHonestEval a b t); (∀ x y, P x → P y → P (witPair x y) ∧ P (witAdd x y) ∧ P (witMul x y) ∧ P (witPow x y)) ∧ (∀ x y, P (witHash (witPair x y))) := by
  intro a b
  have hfn := srp_honest_fn_closed (srpHonestConst a b)
  refine ⟨?_,?_⟩
  · intro x y hx hy
    have hh : ∀ v ∈ [srpHonestEval a b x, srpHonestEval a b y], srpSafe v := by
      intro v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl <;> assumption
    exact ⟨hfn ⟨"pair",2⟩ _ (by simp [ms_signature]) hh, hfn ⟨"gadd",2⟩ _ (by simp [ms_signature]) hh, hfn ⟨"gmul",2⟩ _ (by simp [ms_signature]) hh, hfn ⟨"pow",2⟩ _ (by simp [ms_signature]) hh⟩
  · intro x y
    change srpSafe (srpHonestEval a b (witHash (witPair x y)))
    rw [(srp_honest_eval_ops a b).1]
    intro w; exact ⟨fun _ => rfl,rfl⟩

def srpObsSym (f : FactSymbol) : Prop := f.name = "K" ∨ f.name = "In" ∨ f.name = "Out" ∨ f.name = "Pwd" ∨ f.name = "Verifier"
def srpModelState (M : Model) (δ : Var → M.V) (P : M.V → Prop) (f : Fact) : Prop := srpObsSym f.symbol → ∀ t ∈ f.args, P (M.eval δ t)
def srpHonestFact (a b : String) (f : Fact) : Prop := srpObsSym f.symbol → ∀ t ∈ f.args, srpSafe (srpHonestEval a b t)
def srpNoExpose (hist : List srpEntry) (a b : String) : Prop :=
  ∀ e ∈ hist, e.1 = rule_Register ∨ e.1 = MD.fresh → frFact (witFr a) ∉ e.2.2 ∧ frFact (witFr b) ∉ e.2.2

theorem srp_honest_protocol_concs : ∀ (a b : String) {r : Rule} {σ : Subst}, r ∈ thy.rules → σ.valuation thy.sig → (∀ f ∈ r.prems, srpHonestFact a b (f.subst σ)) → (r = rule_Register → ∀ v : String, frFact (σ ⟨v,.fresh⟩) ∈ (r.subst σ).prems → σ ⟨v,.fresh⟩ ≠ witFr a ∧ σ ⟨v,.fresh⟩ ≠ witFr b) → ∀ f ∈ r.concs, srpHonestFact a b (f.subst σ) := by
  intro a b r σ hr hσ hp hreg f hf
  let P := fun t => srpSafe (srpHonestEval a b t)
  obtain ⟨ops, hpair⟩ := srp_safe_term_ops a b
  have hs : ∀ v : String, P (σ ⟨v,.pub⟩) := by
    intro v
    obtain ⟨n,hn⟩ := srp_valuation_public hσ v
    rw [hn]; exact srp_honest_safe_public a b n
  have freshSafe : ∀ t : Term, t.isFreshName → t ≠ witFr a → t ≠ witFr b → P t := by
    intro t ht ha hb
    obtain ⟨n,rfl⟩ := ms_isFresh t ht
    exact srp_honest_safe_fresh_other a b n (fun he => ha (he ▸ rfl)) (fun he => hb (he ▸ rfl))
  change (srpObsSym (f.subst σ).symbol → ∀ t ∈ (f.subst σ).args, P t)
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with hr|hr|hr|hr|hr|hr|hr|hr <;> subst r
  · have hfr : ∀ v : String, frFact (σ ⟨v,.fresh⟩) ∈ (rule_Register.subst σ).prems → P (σ ⟨v,.fresh⟩) := fun v hv =>
      freshSafe _ (srp_valuation_fresh hσ v) (hreg rfl v hv).1 (hreg rfl v hv).2
    have hpw := hfr "pw" (by simp [rule_Register,frFact,Fact.subst,Multiset.mem_coe])
    have hsalt := hfr "s" (by simp [rule_Register,frFact,Fact.subst,Multiset.mem_coe])
    simp only [rule_Register,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · intro _ t ht
      simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl
      · exact hs "I"
      · exact hs "S"
      · exact hpw
    · intro _ t ht
      simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var,Term.subst_const,Term.subst_app,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl
      · exact hs "S"
      · exact hs "I"
      · exact hsalt
      · exact (ops _ _ (srp_honest_safe_public a b "g") (hpair _ _)).2.2.2
  · have hh := hp ⟨⟨"Pwd",true,3⟩,[witVar "I",witVar "S",witVar "pw"]⟩ (by simp [rule_Reveal_password,Multiset.mem_coe,witVar])
    simp only [rule_Reveal_password,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    subst f
    intro _ t ht
    have ht' : t = σ ⟨"pw",.msg⟩ := by simpa using ht
    subst t
    exact hh (by simp [srpObsSym]) _ (by simp [witVar])
  · have hh := hp ⟨⟨"Verifier",true,4⟩,[witVar "S",witVar "I",witVar "s",witVar "v"]⟩ (by simp [rule_Reveal_verifier,Multiset.mem_coe,witVar])
    have hsalt : P (σ ⟨"s",.msg⟩) := hh (by simp [srpObsSym]) _ (by simp [witVar])
    have hv : P (σ ⟨"v",.msg⟩) := hh (by simp [srpObsSym]) _ (by simp [witVar])
    simp only [rule_Reveal_verifier,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    subst f
    intro _ t ht
    have ht' : t = witPair (σ ⟨"s",.msg⟩) (σ ⟨"v",.msg⟩) := by simpa [witPair] using ht
    subst t
    exact (ops _ _ hsalt hv).1
  · simp only [rule_Client_1,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · simp [srpObsSym]
    · intro _ t ht
      have ht' : t = witPair (σ ⟨"I",.pub⟩) (witPow witG (σ ⟨"a",.fresh⟩)) := by simpa [witPair,witPow,witG,witPub] using ht
      subst t
      exact (ops _ _ (hs "I") (srp_honest_safe_share a b _ (srp_valuation_fresh hσ "a"))).1
  · have hh := hp ⟨⟨"Verifier",true,4⟩,[.var ⟨"S",.pub⟩,.var ⟨"I",.pub⟩,witVar "s",witVar "v"]⟩ (by simp [rule_Server_1,Multiset.mem_coe,witVar])
    have hsalt : P (σ ⟨"s",.msg⟩) := hh (by simp [srpObsSym]) _ (by simp [witVar])
    have hv : P (σ ⟨"v",.msg⟩) := hh (by simp [srpObsSym]) _ (by simp [witVar])
    simp only [rule_Server_1,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · simp [srpObsSym]
    · intro _ t ht
      have ht' : t = witPair (σ ⟨"s",.msg⟩) (srpGenericB (σ ⟨"v",.msg⟩) (σ ⟨"b",.fresh⟩)) := by simpa [srpGenericB,witPair,witPow,witG,witPub,witAdd,witMul,witHash] using ht
      subst t
      exact (ops _ _ hsalt (ops _ _ (ops _ _ (hpair _ _) hv).2.2.1 (srp_honest_safe_share a b _ (srp_valuation_fresh hσ "b"))).2.1).1
  · simp only [rule_Client_2,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · simp [srpObsSym]
    · intro _ t ht
      simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var,Term.subst_const,Term.subst_app,List.mem_cons,List.not_mem_nil,or_false] at ht
      subst t
      exact hpair _ _
  · simp only [rule_Server_2,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    subst f
    intro _ t ht
    simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var,Term.subst_const,Term.subst_app,List.mem_cons,List.not_mem_nil,or_false] at ht
    subst t
    exact hpair _ _
  · simpa [rule_Client_3,Multiset.mem_coe] using hf

theorem srp_honest_md_concs : ∀ (a b : String) {r : Rule} {σ : Subst}, r ∈ MD.MDRules thy.sig → σ.valuation thy.sig → (∀ f ∈ r.prems, srpHonestFact a b (f.subst σ)) → (r = MD.fresh → σ ⟨"x.0",.fresh⟩ ≠ witFr a ∧ σ ⟨"x.0",.fresh⟩ ≠ witFr b) → ∀ f ∈ r.concs, srpHonestFact a b (f.subst σ) := by
  intro a b r σ hr hσ hp hfr f hf
  have mx : ∀ s, MD.x 0 s = .var ⟨"x.0",s⟩ := fun _ => rfl
  have rCases : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ g ∈ thy.sig.symbols, r = MD.fn g := by
    simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc,eq_comm (a := MD.fn _)] using hr
  rcases rCases with rfl|rfl|rfl|rfl|⟨g,hg,rfl⟩
  · have h := hp (witOut (MD.x 0)) (by simp [MD.out,witOut])
    have ht := h (by simp [srpObsSym,witOut]) (σ ⟨"x.0",.msg⟩) (by simp [witOut,mx])
    simp [MD.out] at hf
    subst f
    intro _ t ht'
    have hEq : t = σ ⟨"x.0",.msg⟩ := by simpa [kFact,mx] using ht'
    rwa [hEq]
  · have h := hp (kFact (MD.x 0)) (by simp [MD.inn])
    have ht := h (by simp [srpObsSym,kFact]) (σ ⟨"x.0",.msg⟩) (by simp [kFact,mx])
    simp [MD.inn] at hf
    subst f
    intro _ t ht'
    have hEq : t = σ ⟨"x.0",.msg⟩ := by simpa [mx] using ht'
    rwa [hEq]
  · have he := hfr rfl
    obtain ⟨n,hn⟩ := ms_isFresh _ (srp_valuation_fresh hσ "x.0")
    rw [hn] at he
    simp [MD.fresh] at hf
    subst f
    intro _ t ht
    have ht' : t = witFr n := by simpa [kFact,mx,hn,witFr] using ht
    subst t
    exact srp_honest_safe_fresh_other a b n (fun h => he.1 (h ▸ rfl)) (fun h => he.2 (h ▸ rfl))
  · obtain ⟨n,hn⟩ := srp_valuation_public hσ "x.0"
    simp [MD.pub] at hf
    subst f
    intro _ t ht
    have ht' : t = witPub n := by simpa [kFact,mx,hn] using ht
    subst t
    exact srp_honest_safe_public a b n
  · have hArgs : ∀ x ∈ MD.args g.arity, srpSafe (srpHonestEval a b (x.subst σ)) := by
      intro x hx
      have h := hp (kFact x) (by simp [MD.fn,Multiset.mem_coe,List.mem_map_of_mem hx])
      exact h (by simp [srpObsSym,kFact]) _ (by simp [kFact])
    simp [MD.fn] at hf
    subst f
    intro _ t ht
    have ht' : t = .app g ((MD.args g.arity).map (Term.subst σ)) := by simpa [kFact] using ht
    subst t
    have hc := srp_honest_fn_closed (srpHonestConst a b) g ((MD.args g.arity).map (fun x => srpHonestEval a b (x.subst σ))) hg (by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      exact hArgs x hx)
    let M := srpHonestModel a b
    let ρ : Var → M.V := fun _ _ => srpCell1
    have he := Model.eval_app M ρ g ((MD.args g.arity).map (Term.subst σ))
    change srpHonestEval a b (.app g ((MD.args g.arity).map (Term.subst σ))) = _ at he
    have he' : srpHonestEval a b (.app g ((MD.args g.arity).map (Term.subst σ))) = (srpDifferential (srpHonestConst a b) srpHonestHash).fn g ((MD.args g.arity).map (fun x => srpHonestEval a b (x.subst σ))) := by
      exact he.trans (congrArg (M.fn g) List.map_map)
    change srpSafe (srpHonestEval a b _)
    exact he'.symm ▸ hc

theorem srp_honest_journal_state : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ a b, srpNoExpose hist a b → ∀ f ∈ S, srpHonestFact a b f := by
  intro S tr ns hist h
  induction h with
  | nil => simp
  | @step S tr ns hist ρ S' r σ acts h hs ha hr hσ he ih =>
    intro a b hx f hf
    have hh : ∀ g ∈ S, srpHonestFact a b g := ih a b (fun e hm => hx e (by simp [hm]))
    rcases hs.mem_succ hf with hh' | hh'
    · exact hh _ hh'
    · obtain ⟨g,hg,heg⟩ := he.2.2.2.mem hh'
      simp only [Rule.subst_concs,Multiset.mem_map] at hg
      obtain ⟨g₀,hg₀,rfl⟩ := hg
      apply srp_honest_fact_transport a b srpObsSym heg
      have hp : ∀ q ∈ r.prems, srpHonestFact a b (q.subst σ) := by
        intro q hq
        obtain ⟨z,hz,heq⟩ := srp_step_match_premise hs he hq
        exact srp_honest_fact_transport a b srpObsSym heq (hh z hz)
      have hn : (r = rule_Register ∨ r = MD.fresh) → ∀ v : String, frFact (σ ⟨v,.fresh⟩) ∈ (r.subst σ).prems → σ ⟨v,.fresh⟩ ≠ witFr a ∧ σ ⟨v,.fresh⟩ ≠ witFr b := by
        intro hexc v hv
        have hnv := hx (r, σ, ρ.prems) (by simp) hexc
        have hm := srp_eq_fresh_premise_exact (srp_journal_run h) hs he (srp_valuation_fresh hσ v) hv
        exact ⟨fun h => hnv.1 (h ▸ hm),fun h => hnv.2 (h ▸ hm)⟩
      rcases hr with hr | hr
      · exact srp_honest_protocol_concs a b hr hσ hp (fun h => hn (.inl h)) _ hg₀
      · apply srp_honest_md_concs a b hr hσ hp _ _ hg₀
        intro h
        subst r
        exact hn (.inr rfl) "x.0" (by change _ ∈ {_}; exact Multiset.mem_singleton_self _)
  | fresh acts x h hs ha hfx hn ih =>
    intro a b hx f hf
    rcases hs.mem_succ hf with old | new
    · exact ih a b hx f old
    · have hr := (srp_fresh_step_form hs hfx).1
      rw [hr] at new
      have hh : f = frFact x := Multiset.mem_singleton.1 new
      subst f
      simp [srpHonestFact,srpObsSym,frFact]

theorem srp_honest_journal_send : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ a b, srpNoExpose hist a b → ∀ j k, srpAppears tr j (kFact k) → srpSafe (srpHonestEval a b k) := by
  intro S tr ns hist h
  induction h with
  | nil => simp [srpAppears]
  | @step S tr ns hist ρ S' r σ acts h hs ha hr hσ he ih =>
    intro a b hx j k happ
    have hprev : srpNoExpose hist a b := fun e hm => hx e (by simp [hm])
    obtain ⟨as,hj,f,hf,hef⟩ := happ
    rw [List.getElem?_append] at hj
    split at hj
    · exact ih a b hprev j k ⟨as,hj,f,hf,hef⟩
    next hlt =>
      have jlen := (List.getElem?_eq_some_iff.1 hj).1
      simp only [List.length_singleton] at jlen
      have hj' : j = tr.length := by omega
      subst j
      simp at hj
      subst as
      have hf' : f ∈ ρ.acts := by rw [ha]; exact Multiset.mem_coe.2 hf
      obtain ⟨g,hg,hefg⟩ := he.2.2.1.mem hf'
      obtain ⟨g₀,hg₀,rfl⟩ := srp_rule_action_origin hg
      have hc := hef.trans hefg
      have hname : g₀.symbol.name = "K" := (congrArg FactSymbol.name hc.1).symm
      have hri := (srp_action_rule_cases hr hg₀).2 hname
      subst r
      have hp : g₀ ∈ MD.inn.prems := hg₀
      obtain ⟨q,hq,heq⟩ := srp_step_match_premise hs he hp
      exact srp_honest_fact_transport a b srpObsSym (hc.trans heq) (srp_honest_journal_state h a b hprev q hq) (by simp [srpObsSym,kFact]) k (by simp [kFact])
  | @fresh S tr ns hist ρ S' acts x h hs ha hfx hn ih =>
    intro a b hx j k happ
    have hρ := (srp_fresh_step_form hs hfx).1
    rw [hρ] at ha
    have hempty : acts = [] := (Multiset.coe_eq_zero acts).1 ha.symm
    subst acts
    obtain ⟨as,hj,f,hf,hef⟩ := happ
    rw [List.getElem?_append] at hj
    split at hj
    · exact ih a b hx j k ⟨as,hj,f,hf,hef⟩
    next hlt =>
      have jlen := (List.getElem?_eq_some_iff.1 hj).1
      simp only [List.length_singleton] at jlen
      have hj' : j = tr.length := by omega
      subst j
      simp at hj
      subst as
      simp at hf

theorem srp_used_entry_unique : ∀ (hist : List srpEntry) (t : Term), srpUses hist t ≤ 1 → ∀ e₁ e₂ : srpEntry, e₁ ∈ hist → e₂ ∈ hist → frFact t ∈ e₁.2.2 → frFact t ∈ e₂.2.2 → e₁ = e₂ := by
  have lower : ∀ (hist : List srpEntry) (t : Term) (e : srpEntry), e ∈ hist → frFact t ∈ e.2.2 → 1 ≤ srpUses hist t := by
    intro hist
    induction hist with
    | nil => simp
    | cons x xs ih =>
      intro t e he hm
      simp only [srpUses,List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp he with rfl | he
      · have h := Multiset.one_le_count_iff_mem.2 hm
        exact le_trans h (Nat.le_add_right _ _)
      · have h := ih t e he hm
        exact le_trans h (Nat.le_add_left _ _)
  intro hist
  induction hist with
  | nil => simp
  | cons x xs ih =>
    intro t hu e₁ e₂ h₁ h₂ hf₁ hf₂
    change srpConsumes x.2.2 t + srpUses xs t ≤ 1 at hu
    rcases List.mem_cons.mp h₁ with h₁' | h₁' <;> rcases List.mem_cons.mp h₂ with h₂' | h₂'
    · exact h₁'.trans h₂'.symm
    · subst e₁
      have h := lower xs t e₂ h₂' hf₂
      have h' : 1 ≤ srpConsumes x.2.2 t := Multiset.one_le_count_iff_mem.2 hf₁
      omega
    · subst e₂
      have h := lower xs t e₁ h₁' hf₁
      have h' : 1 ≤ srpConsumes x.2.2 t := Multiset.one_le_count_iff_mem.2 hf₂
      omega
    · exact ih t (by omega) e₁ e₂ h₁' h₂' hf₁ hf₂

theorem srp_matched_key_not_sent : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ (a b : String) (I s p B k : Term), (∃ e ∈ hist, e.1 = rule_Client_1 ∧ frFact (witFr a) ∈ e.2.2) → (∃ e ∈ hist, e.1 = rule_Server_1 ∧ frFact (witFr b) ∈ e.2.2) → witEq k (srpGenericSK (witPow witG (witFr a)) B (srpGenericVerifier I s p) (witFr b)) → ∀ j, ¬ srpAppears tr j (kFact k) := by
  intro S tr ns hist hj a b I s p B k ha hb hk j happ
  obtain ⟨e₁,h₁,he₁,hp₁⟩ := ha
  obtain ⟨e₂,h₂,he₂,hp₂⟩ := hb
  have bound : ∀ t, srpUses hist t ≤ 1 := by
    intro t
    have h := srp_journal_ledger hj t
    split at h <;> omega
  have hab : a ≠ b := by
    intro hh
    subst b
    have he := srp_used_entry_unique hist (witFr a) (bound _) e₁ e₂ h₁ h₂ hp₁ hp₂
    have hn := congrArg (fun e : srpEntry => e.1.name) he
    rw [he₁,he₂] at hn
    exact (by decide : rule_Client_1.name ≠ rule_Server_1.name) hn
  have hno : srpNoExpose hist a b := by
    intro e he hx
    constructor
    · intro hh
      have heq := srp_used_entry_unique hist (witFr a) (bound _) e e₁ he h₁ hh hp₁
      have hn := congrArg (fun e : srpEntry => e.1.name) heq
      rcases hx with hx|hx <;> rw [hx,he₁] at hn
      · exact (by decide : rule_Register.name ≠ rule_Client_1.name) hn
      · exact (by decide : MD.fresh.name ≠ rule_Client_1.name) hn
    · intro hh
      have heq := srp_used_entry_unique hist (witFr b) (bound _) e e₂ he h₂ hh hp₂
      have hn := congrArg (fun e : srpEntry => e.1.name) heq
      rcases hx with hx|hx <;> rw [hx,he₂] at hn
      · exact (by decide : rule_Register.name ≠ rule_Server_1.name) hn
      · exact (by decide : MD.fresh.name ≠ rule_Server_1.name) hn
  have hsafe := srp_honest_journal_send hj a b hno j k happ
  have hEq : srpHonestEval a b k = srpHonestEval a b (srpGenericSK (witPow witG (witFr a)) B (srpGenericVerifier I s p) (witFr b)) := Model.eval_sound (srp_differential_ok _ _) (fun _ _ => srpCell1) hk
  exact srp_honest_secret a b hab I s p B (hEq ▸ hsafe)

theorem srp_journal_state_origin : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ f ∈ S, (∃ x ∈ ns, x.isFreshName ∧ f = frFact x) ∨ (∃ e ∈ hist, ∃ g ∈ e.1.concs, Fact.EqE thy.equations thy.sig f (g.subst e.2.1)) := by
  intro S tr ns hist h
  induction h with
  | nil => simp
  | @step S tr ns hist ρ S' r σ acts h hs ha hr hσ he ih =>
    intro f hf
    rcases hs.mem_succ hf with old | new
    · rcases ih f old with h | ⟨e,he,q,hq,heq⟩
      · exact .inl h
      · exact .inr ⟨e, by simp [he], q, hq, heq⟩
    · obtain ⟨g,hg,heg⟩ := he.2.2.2.mem new
      rw [Rule.subst_concs,Multiset.mem_map] at hg
      obtain ⟨q,hq,rfl⟩ := hg
      exact .inr ⟨(r,σ,ρ.prems),by simp,q,hq,heg⟩
  | fresh acts x h hs ha hfx hn ih =>
    intro f hf
    rcases hs.mem_succ hf with old | new
    · rcases ih f old with ⟨y,hy,hy',rfl⟩ | hex
      · exact .inl ⟨y,by simp [hy],hy',rfl⟩
      · exact .inr hex
    · obtain ⟨hr,hx,_⟩ := srp_fresh_step_form hs hfx
      rw [hr] at new
      exact .inl ⟨x,by simp,hx,Multiset.mem_singleton.1 new⟩

theorem srp_class_ground_eval : ∀ (ρ : Var → srpClassModel.V) (t : Term) (hg : witGood t), t.isGround → srpClassModel.eval ρ t = srpClassOf ⟨t,hg⟩ := by
  intro ρ t hg ht
  let σ : Var → srpMsg := fun v => Quotient.out (ρ v)
  let ρ' : Var → srpClassModel.V := fun v => srpClassOf (σ v)
  have hh : ρ' = ρ := by
    funext v
    exact Quotient.out_eq _
  have he : srpClassModel.eval ρ' t = srpClassOf (srpInterp σ t) := (srp_class_interp σ t hg).2
  have hl := (srp_class_interp σ t hg).1
  rw [srp_ground_subst_self t _ ht] at hl
  have heq : srpInterp σ t = (⟨t,hg⟩ : srpMsg) := Subtype.ext hl
  exact (congrArg (fun v => srpClassModel.eval v t) hh.symm).trans (he.trans (congrArg srpClassOf heq))

theorem srp_labeled_eval_class : ∀ c h (ρ : Var → (srpLabeled c h).V) (t : Term), ((srpLabeled c h).eval ρ t).1 = srpClassModel.eval (fun v => (ρ v).1) t := by
  intro c h ρ t
  let L := srpLabeled c h
  let ρ' : Var → srpClassModel.V := fun v => (ρ v).1
  change (L.eval ρ t).1 = srpClassModel.eval ρ' t
  refine Term.rec (motive_1 := fun t => (L.eval ρ t).1 = srpClassModel.eval ρ' t) (motive_2 := fun ts => (ts.map (L.eval ρ)).map Prod.fst = ts.map (srpClassModel.eval ρ')) ?_ ?_ ?_ ?_ ?_ t
  · intro; rfl
  · intro; rfl
  · intro f ts ih
    have hl := Model.eval_app L ρ f ts
    have hr := Model.eval_app srpClassModel ρ' f ts
    exact (congrArg Prod.fst hl).trans ((congrArg (srpClassFn f) ih).trans hr.symm)
  · rfl
  · intro t ts ht hts
    exact congrArg₂ List.cons ht hts

theorem srp_hash_inj_ground : ∀ {x y : Term}, witGood x → witGood y → x.isGround → y.isGround → witEq (witHash x) (witHash y) → witEq x y := by
  classical
  intro x y wx wy gx gy hh
  let qx : srpClass := srpClassOf ⟨x,wx⟩
  let qy : srpClass := srpClassOf ⟨y,wy⟩
  let H : srpClass → srpVal → srpVal := fun q _ _ => if q = qx then srpCell1 else srpCell0
  let C : Const → srpVal := fun _ _ => srpCell0
  let L := srpLabeled C H
  let ρ : Var → L.V := fun _ => (qx,fun _ => srpCell0)
  have hx : (L.eval ρ x).1 = qx := (srp_labeled_eval_class C H ρ x).trans (srp_class_ground_eval _ _ wx gx)
  have hy : (L.eval ρ y).1 = qy := (srp_labeled_eval_class C H ρ y).trans (srp_class_ground_eval _ _ wy gy)
  have he : L.eval ρ (witHash x) = L.eval ρ (witHash y) := Model.eval_sound (srp_labeled_ok C H) ρ hh
  have he' := congrArg (fun z : L.V => z.2 []) he
  change (if (L.eval ρ x).1 = qx then srpCell1 else srpCell0) = (if (L.eval ρ y).1 = qx then srpCell1 else srpCell0) at he'
  rw [hx,hy,if_pos rfl] at he'
  by_cases h : qy = qx
  · exact Quotient.exact h.symm
  · rw [if_neg h] at he'
    have h' := congrArg (fun z : srpCell => z.1) he'
    exact (by decide : (1 : Fin 3) ≠ 0) h' |>.elim

theorem srp_journal_entry_info : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ e ∈ hist, e.1 ∈ thy.protocol ∧ e.2.1.valuation thy.sig ∧ (∀ t : Term, t.isFreshName → frFact t ∈ (e.1.subst e.2.1).prems → frFact t ∈ e.2.2) := by
  intro S tr ns hist h
  induction h with
  | nil => simp
  | @step S tr ns hist ρ S' r σ acts h hs ha hr hσ he ih =>
    intro e hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨hr,hσ,fun t ht hp => srp_eq_fresh_premise_exact (srp_journal_run h) hs he ht hp⟩
    · exact ih e hm
  | fresh acts x h hs ha hfx hn ih => exact ih

theorem srp_journal_entry_premise : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ e ∈ hist, ∀ p ∈ e.1.prems, (∃ x, x.isFreshName ∧ Fact.EqE thy.equations thy.sig (p.subst e.2.1) (frFact x)) ∨ (∃ e' ∈ hist, ∃ q ∈ e'.1.concs, Fact.EqE thy.equations thy.sig (p.subst e.2.1) (q.subst e'.2.1)) := by
  intro S tr ns hist h
  induction h with
  | nil => simp
  | @step S tr ns hist ρ S' r σ acts h hs ha hr hσ he ih =>
    intro e hm p hp
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨g,hg,heg⟩ := srp_step_match_premise hs he hp
      rcases srp_journal_state_origin h g hg with ⟨x,hx,hfr,rfl⟩ | ⟨e',he',q,hq,heq⟩
      · exact .inl ⟨x,hfr,heg⟩
      · exact .inr ⟨e',by simp [he'],q,hq,heg.trans heq⟩
    · rcases ih e hm p hp with h | ⟨e',he',q,hq,heq⟩
      · exact .inl h
      · exact .inr ⟨e',by simp [he'],q,hq,heq⟩
  | fresh acts x h hs ha hfx hn ih => exact ih

theorem srp_confirmation_inj : ∀ {A m k A' m' k' : Term}, witGood A → witGood m → witGood k → witGood A' → witGood m' → witGood k' → A.isGround → m.isGround → k.isGround → A'.isGround → m'.isGround → k'.isGround → witEq (witHash (witPair A (witPair m k))) (witHash (witPair A' (witPair m' k'))) → witEq A A' ∧ witEq m m' ∧ witEq k k' := by
  intro A m k A' m' k' hA hm hk hA' hm' hk' gA gm gk gA' gm' gk' he
  have pw := fun x y hx hy => (wit_good_ops.2 x y hx hy).1
  have w₁ := pw m k hm hk
  have w₂ := pw m' k' hm' hk'
  have w₃ := pw A (witPair m k) hA w₁
  have w₄ := pw A' (witPair m' k') hA' w₂
  have pg : ∀ x y, x.isGround → y.isGround → (witPair x y).isGround := by
    intro x y hx hy
    simp [witPair,hx,hy]
  have he' := srp_hash_inj_ground w₃ w₄ (pg _ _ gA (pg _ _ gm gk)) (pg _ _ gA' (pg _ _ gm' gk')) he
  obtain ⟨heA,hp⟩ := ms_pair_inj A (witPair m k) A' (witPair m' k') w₃.2 w₄.2 he'
  exact ⟨heA,ms_pair_inj m k m' k' w₁.2 w₂.2 hp⟩

theorem srp_journal_take : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ i, ∃ X ys hpre, srpJournal X (tr.take i) ys hpre ∧ ∃ hpost, hist = hpost ++ hpre := by
  intro S tr ns hist hj
  induction hj with
  | nil => intro i; exact ⟨[],[],[],by simpa using srpJournal.nil,[],rfl⟩
  | @step S tr ns hist ρ S' r σ acts h hs ha hr hσ he ih =>
    intro i
    by_cases hle : i ≤ tr.length
    · rw [List.take_append_of_le_length hle]
      obtain ⟨X,ys,hpre,hx,hpost,hEq⟩ := ih i
      exact ⟨X,ys,hpre,hx,(r,σ,ρ.prems)::hpost,congrArg (List.cons (r,σ,ρ.prems)) hEq⟩
    · have hi : (tr ++ [acts]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hi]
      exact ⟨_,_,_,.step acts h hs ha hr hσ he,[],rfl⟩
  | @fresh S tr ns hist ρ S' acts x h hs ha hfx hn ih =>
    intro i
    by_cases hle : i ≤ tr.length
    · rw [List.take_append_of_le_length hle]
      exact ih i
    · have hi : (tr ++ [acts]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hi]
      exact ⟨_,_,_,.fresh acts x h hs ha hfx hn,[],rfl⟩

def srpGenericKV (I s p : Term) := witMul (witHash (witPair (witPub "N") witG)) (srpGenericVerifier I s p)
def srpGenericCK (I s p a B : Term) := witHash (witPow (witAdd B (witNeg (srpGenericKV I s p))) (witEadd a (witEmul (witHash (witPair (witPow witG a) B)) (srpGenericX I s p))))
def srpGenericM1 (I s A B k : Term) := witHash (witNest [witPub "M1",I,s,A,B] k)
def srpGenericM2 (A m k : Term) := witHash (witPair A (witPair m k))
def srpPassword (I T p : Term) : Fact := ⟨⟨"Pwd",true,3⟩,[I,T,p]⟩
def srpVerifier (T I s v : Term) : Fact := ⟨⟨"Verifier",true,4⟩,[T,I,s,v]⟩
def srpClient1 (I T p a : Term) : Fact := ⟨⟨"Client_1",false,4⟩,[I,T,p,a]⟩
def srpServer1 (T I s v A b : Term) : Fact := ⟨⟨"Server_1",false,6⟩,[T,I,s,v,A,b]⟩
abbrev srpV (σ : Subst) (n : String) (s : TSort := .msg) := σ ⟨n,s⟩
def srpGood (t : Term) : Prop := witGood t ∧ t.isGround

theorem srp_journal_state_origin_named : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {f g : Fact}, g ∈ S → Fact.EqE thy.equations thy.sig f g → f.symbol.name ≠ "Fr" → ∃ e ∈ hist, ∃ q ∈ e.1.concs, Fact.EqE thy.equations thy.sig f (q.subst e.2.1) := by
  intro S tr ns hist h f g hg he hn
  rcases srp_journal_state_origin h g hg with ⟨x,hx,hfr,rfl⟩ | ⟨e,hm,q,hq,heq⟩
  · exact (hn (congrArg FactSymbol.name he.1)).elim
  · exact ⟨e,hm,q,hq,he.trans heq⟩

theorem srp_good_ops : (∀ n, srpGood (witPub n) ∧ srpGood (witFr n)) ∧ (∀ x, srpGood x → srpGood (witHash x) ∧ srpGood (witNeg x)) ∧ (∀ x y, srpGood x → srpGood y → srpGood (witPair x y) ∧ srpGood (witAdd x y) ∧ srpGood (witMul x y) ∧ srpGood (witEadd x y) ∧ srpGood (witEmul x y) ∧ srpGood (witPow x y)) := by
  refine ⟨fun n => ⟨⟨⟨rfl,by simp [witPub]⟩,rfl⟩,⟨⟨rfl,by simp [witFr]⟩,rfl⟩⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨h₁,h₂⟩ := wit_good_ops.1 x hx.1
    exact ⟨⟨h₁,by simpa [witHash] using hx.2⟩,⟨h₂,by simpa [witNeg] using hx.2⟩⟩
  · intro x y hx hy
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := wit_good_ops.2 x y hx.1 hy.1
    exact ⟨⟨h₁,by simp [witPair,hx.2,hy.2]⟩,⟨h₂,by simp [witAdd,hx.2,hy.2]⟩,⟨h₃,by simp [witMul,hx.2,hy.2]⟩,⟨h₄,by simp [witEadd,hx.2,hy.2]⟩,⟨h₅,by simp [witEmul,hx.2,hy.2]⟩,⟨h₆,by simp [witPow,hx.2,hy.2]⟩⟩

theorem srp_journal_ordered_premise : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ (l : List srpEntry) (e : srpEntry) (rs : List srpEntry), hist = l ++ e :: rs → ∀ p ∈ e.1.prems, p.symbol.name ≠ "Fr" → ∃ e' ∈ rs, ∃ q ∈ e'.1.concs, Fact.EqE thy.equations thy.sig (p.subst e.2.1) (q.subst e'.2.1) := by
  intro S tr ns hist h
  induction h with
  | nil => intro l e rs hh; cases l <;> simp at hh
  | @step S tr ns hist ρ S' r σ acts h hs ha hr hσ he ih =>
    intro l e rs hh p hp hn
    cases l with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at hh
      obtain ⟨rfl,rfl⟩ := hh
      obtain ⟨g,hg,hg'⟩ := srp_step_match_premise hs he hp
      exact srp_journal_state_origin_named h hg hg' hn
    | cons x l =>
      simp only [List.cons_append,List.cons.injEq] at hh
      exact ih l e rs hh.2 p hp hn
  | fresh acts x h hs ha hfx hn ih => exact ih

theorem srp_good_valuation : ∀ {σ : Subst}, σ.valuation thy.sig → ∀ v s, s ≠ .temp → srpGood (srpV σ v s) := by
  intro σ hσ v s hs
  refine ⟨⟨?_,(hσ.2 _).1⟩,hσ.1 _⟩
  have h := (hσ.2 ⟨v,s⟩).2
  cases s <;> cases hh : (srpV σ v _).sort <;> simp_all [srpV,TSort.subsort]

theorem srp_journal_entry_action : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ e ∈ hist, ∀ f ∈ e.1.acts, ∃ j, srpAppears tr j (f.subst e.2.1) := by
  intro S tr ns hist h
  have app : ∀ {tr : List (List Fact)} {j f} (acts : List Fact), srpAppears tr j f → srpAppears (tr ++ [acts]) j f := by
    rintro tr j f acts ⟨ac,hj,g,hg,heg⟩
    have hj' : j < tr.length := (List.getElem?_eq_some_iff.mp hj).1
    exact ⟨ac,(List.getElem?_append_left hj').trans hj,g,hg,heg⟩
  induction h with
  | nil => simp
  | @step S tr ns hist ρ S' r σ acts h hs ha hr hσ he ih =>
    intro e hm f hf
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨g,hg,heg⟩ := he.2.2.1.symm.mem (Multiset.mem_map.mpr ⟨f,hf,rfl⟩)
      exact ⟨tr.length,acts,List.getElem?_concat_length, g, Multiset.mem_coe.mp (ha ▸ hg),heg⟩
    · obtain ⟨j,hj⟩ := ih e hm f hf
      exact ⟨j,app acts hj⟩
  | fresh acts x h hs ha hfx hn ih =>
    intro e hm f hf
    obtain ⟨j,hj⟩ := ih e hm f hf
    exact ⟨j,app acts hj⟩

theorem srp_role_concs : ∀ {r : Rule} {g : Fact} (σ : Subst), r ∈ thy.protocol → g ∈ r.concs → ((g.symbol.name = "Pwd" → r = rule_Register ∧ g.subst σ = srpPassword (srpV σ "I" .pub) (srpV σ "S" .pub) (srpV σ "pw" .fresh)) ∧ (g.symbol.name = "Verifier" → r = rule_Register ∧ g.subst σ = srpVerifier (srpV σ "S" .pub) (srpV σ "I" .pub) (srpV σ "s" .fresh) (srpGenericVerifier (srpV σ "I" .pub) (srpV σ "s" .fresh) (srpV σ "pw" .fresh))) ∧ (g.symbol.name = "Client_1" → r = rule_Client_1 ∧ g.subst σ = srpClient1 (srpV σ "I" .pub) (srpV σ "S" .pub) (srpV σ "pw") (srpV σ "a" .fresh)) ∧ (g.symbol.name = "Client_2" → r = rule_Client_2 ∧ let I := srpV σ "I" .pub; let T := srpV σ "S" .pub; let s := srpV σ "s"; let p := srpV σ "pw"; let a := srpV σ "a" .fresh; let B := srpV σ "B"; let k := srpGenericCK I s p a B; g.subst σ = srpStage I T (witPow witG a) (srpGenericM1 I s (witPow witG a) B k) k) ∧ (g.symbol.name = "Server_1" → r = rule_Server_1 ∧ g.subst σ = srpServer1 (srpV σ "S" .pub) (srpV σ "I" .pub) (srpV σ "s") (srpV σ "v") (srpV σ "A") (srpV σ "b" .fresh)) ∧ (g.symbol.name = "In" → r = MD.inn ∧ g.subst σ = witIn (srpV σ "x.0"))) := by
  intro r g σ hr hg
  rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [rule_Register,rule_Reveal_password,rule_Reveal_verifier,rule_Client_1,rule_Client_2,rule_Client_3,rule_Server_1,rule_Server_2,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg <;> rcases hg with rfl|rfl <;> simp <;> rfl
  all_goals simp only [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,Multiset.mem_singleton,Multiset.mem_coe,List.mem_map] at hg
  all_goals first | (subst g; simp [kFact]; rfl) | (obtain ⟨t,ht,rfl⟩ := hg; simp [kFact])

theorem srp_journal_premise_named : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {e : srpEntry}, e ∈ hist → ∀ p ∈ e.1.prems, p.symbol.name ≠ "Fr" → ∃ e' ∈ hist, ∃ q ∈ e'.1.concs, Fact.EqE thy.equations thy.sig (p.subst e.2.1) (q.subst e'.2.1) := by
  intro S tr ns hist h e he f hf hn
  rcases srp_journal_entry_premise h e he f hf with ⟨x,hx,heq⟩ | hh
  · exact (hn (congrArg FactSymbol.name heq.1)).elim
  · exact hh

theorem srp_journal_uses_one : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ t, srpUses hist t ≤ 1 := by
  intro S tr ns hist h t
  have hh := srp_journal_ledger h t
  split at hh <;> omega

theorem srp_owned_steps : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {e : srpEntry}, e ∈ hist → (e.1 = rule_Register → frFact (srpV e.2.1 "pw" .fresh) ∈ e.2.2 ∧ frFact (srpV e.2.1 "s" .fresh) ∈ e.2.2) ∧ (e.1 = rule_Client_1 → frFact (srpV e.2.1 "a" .fresh) ∈ e.2.2) ∧ (e.1 = rule_Server_1 → frFact (srpV e.2.1 "b" .fresh) ∈ e.2.2) ∧ (e.1 = MD.fresh → frFact (srpV e.2.1 "x.0" .fresh) ∈ e.2.2) := by
  intro S tr ns hist h e he
  obtain ⟨hr,hσ,hp⟩ := srp_journal_entry_info h e he
  have go : ∀ v, frFact (srpV e.2.1 v .fresh) ∈ (e.1.subst e.2.1).prems → frFact (srpV e.2.1 v .fresh) ∈ e.2.2 := fun v => hp _ (srp_valuation_fresh hσ v)
  refine ⟨?_,?_,?_,?_⟩
  · intro h; refine ⟨go "pw" ?_,go "s" ?_⟩ <;> simp [h,rule_Register,frFact,Fact.subst,Multiset.mem_coe,srpV]
  · intro h; apply go "a"; simp [h,rule_Client_1,frFact,Fact.subst,Multiset.mem_coe,srpV]
  · intro h; apply go "b"; simp [h,rule_Server_1,frFact,Fact.subst,Multiset.mem_coe,srpV]
  · intro h; apply go "x.0"; simp only [h,MD.fresh,MD.x,frFact,Rule.subst_prems,Multiset.map_singleton,Multiset.mem_singleton,Fact.subst,Term.subst_var, List.map_cons,List.map_nil]; rfl

theorem srp_label_pair_class : ∀ {x y : Term}, (hx : srpGood x) → (hy : srpGood y) → let qx := srpClassOf ⟨x,hx.1⟩; let qy := srpClassOf ⟨y,hy.1⟩; let q := srpClassOf ⟨witPair x y,(srp_good_ops.2.2 x y hx hy).1.1⟩; srpClassFn ⟨"fst",1⟩ [q] = qx ∧ srpClassFn ⟨"snd",1⟩ [q] = qy := by
  intro x y hx hy
  let ρ : Var → srpClass := fun _ => srpClassOf srpDefaultMsg
  have hp := srp_good_ops.2.2 x y hx hy |>.1
  have he := srp_class_ground_eval ρ (witPair x y) hp.1 hp.2
  have hs (a : Bool) : let f := if a then FunctionSymbol.mk "fst" 1 else ⟨"snd",1⟩; witEq (.app f [witPair x y]) (if a then x else y) := ms_project_eq a x y hx.1.1 hy.1.1 hx.1.2 hy.1.2
  constructor
  · rw [← he,← srp_class_ground_eval ρ x hx.1 hx.2]
    exact Model.eval_sound srp_class_models_equations ρ (hs true)
  · rw [← he,← srp_class_ground_eval ρ y hy.1 hy.2]
    exact Model.eval_sound srp_class_models_equations ρ (hs false)

theorem srp_arg_struct_ne : (∀ x y (c : Const), ¬ witEq (witPair x y) (.const c)) ∧ (∀ x y z, ¬ witEq (witPair x y) (witHash z)) ∧ (∀ x (c : Const), ¬ witEq (witHash x) (.const c)) := by
  refine ⟨?_,?_,?_⟩
  · intro x y c he
    have h := congrFun (Model.eval_sound wit_alg_ok (fun _ _ => 1) he) []
    exact (by decide : (0:Int) ≠ 1) h
  · intro x y z he
    have h := congrFun (Model.eval_sound wit_alg_ok (fun _ _ => 1) he) []
    exact (by decide : (0:Int) ≠ 1) h
  · intro x c he
    have h := congrFun (Model.eval_sound srp_hash_alg_ok (fun _ _ => 1) he) []
    change (if srpHashAlg.eval (fun _ _ => 1) x [] = 0 then (2:Int) else 3) = 1 at h
    split at h <;> omega

def srpFlat (f : srpPoint → Fin 4) : Prop := ∀ a, f (a,true) = f (a,false)
def srpPairSafe (x y : srpVal) : Prop := ∀ w, (x w).1 = (y w).1 ∧ (x w).2.2.1 = (y w).2.2.1 ∧ srpStable (x w).2.1 ∧ srpStable (y w).2.1 ∧ srpFlat (x w).2.2.2 ∧ srpFlat (y w).2.2.2

def srpPlainCell : srpCell := (1,fun _ => 0,1,fun _ => 0)
def srpGeneratorCell : srpCell := (1,fun _ => 0,2,fun _ => 2)
def srpHiddenCell (q : Fin 3) (z : srpPoint → Fin 4) : srpCell := (q,z,1,fun _ => 0)
noncomputable def srpProtectConst (a p : String) (mask : String → Prop) (q : Fin 3) (c : Const) : srpVal := by
  classical
  exact fun _ => match c with
    | .fresh n => if n = a then srpHiddenCell 1 srpAxisA else if n = p then srpHiddenCell 1 srpAxisB else if mask n then srpHiddenCell q srpAxisB else srpPlainCell
    | .pub "g" => srpGeneratorCell
    | _ => srpPlainCell

noncomputable def srpProtectHash (pin h0 : srpClass) (q : Fin 3) (lbl : srpClass) (x : srpVal) : srpVal := by
  classical
  exact fun _ => if lbl = pin then srpHiddenCell 1 srpAxisB else if srpClassFn ⟨"snd",1⟩ [lbl] = h0 then srpHiddenCell q srpAxisB else if srpAffine (x []).2.2.2 then srpPlainCell else srpHiddenCell 1 srpAxisB

noncomputable def srpProtectEval (a p : String) (mask : String → Prop) (pin h0 : srpClass) (q : Fin 3) (t : Term) : srpVal :=
  ((srpLabeled (srpProtectConst a p mask q) (srpProtectHash pin h0 q)).eval (fun _ => (srpClassOf srpDefaultMsg,fun _ => srpPlainCell)) t).2

def srpBoolPair (x y : srpVal) : srpVal := fun w => match w with
  | [] => srpCell0
  | true :: w => x w
  | false :: w => y w

theorem srp_protect_eval_eq : ∀ a p mask pin h0 q {t u}, witEq t u → srpProtectEval a p mask pin h0 q t = srpProtectEval a p mask pin h0 q u := by
  intro a p mask pin h0 q t u h
  exact congrArg Prod.snd (Model.eval_sound (srp_labeled_ok _ _) (fun _ => (srpClassOf srpDefaultMsg,fun _ => srpPlainCell)) h)

theorem srp_protect_eval_ops : ∀ a p mask pin h0 q, let E := srpProtectEval a p mask pin h0 q; (∀ c, E (.const c) = srpProtectConst a p mask q c) ∧ (∀ x y, E (witPair x y) = srpBoolPair (E x) (E y)) ∧ (∀ x y, E (witAdd x y) = fun w => srpPlus (E x w) (E y w)) ∧ (∀ x, E (witNeg x) = fun w => srpNeg (E x w)) ∧ (∀ x y, E (witMul x y) = fun w => srpTimes (E x w) (E y w)) ∧ (∀ x y, E (witEadd x y) = fun w => srpEPlus (E x w) (E y w)) ∧ (∀ x y, E (witEmul x y) = fun w => srpETimes (E x w) (E y w)) ∧ (∀ x y, E (witPow x y) = fun w => srpRaise (E x w) (E y w)) ∧ (∀ x (hx : srpGood x), E (witHash x) = srpProtectHash pin h0 q (srpClassOf ⟨x,hx.1⟩) (E x)) := by
  intro a p mask pin h0 q
  refine ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro x hx
  let M := srpLabeled (srpProtectConst a p mask q) (srpProtectHash pin h0 q)
  let δ : Var → M.V := fun _ => (srpClassOf srpDefaultMsg,fun _ => srpPlainCell)
  have h := (srp_labeled_eval_class _ _ δ x).trans (srp_class_ground_eval _ _ hx.1 hx.2)
  change srpProtectHash pin h0 q (M.eval δ x).1 (M.eval δ x).2 = _
  rw [h]; rfl

theorem srp_zero_pow_model_ok : ∀ e ∈ thy.equations, ∀ ρ : Var → witAlg.V, let M : Model := ⟨witAlg.V,witAlg.const,fun f xs => if f.name = "pow" then fun _ => 0 else witAlg.fn f xs⟩; M.eval ρ e.lhs = M.eval ρ e.rhs := by
  intro e he ρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (first | rfl | (funext w; first | exact Int.add_comm _ _ | exact Int.add_assoc _ _ _ | exact Int.add_zero _ | exact Int.add_right_neg _ | exact Int.mul_comm _ _ | exact Int.mul_assoc _ _ _ | exact Int.mul_one _ | exact Int.mul_add _ _ _))

theorem srp_pair_safe_ops : (∀ x y, srpPairSafe x y → srpAffine (x []).2.2.2 ∧ srpAffine (y []).2.2.2) ∧ (∀ x y u v, srpPairSafe x y → srpPairSafe u v → srpPairSafe (srpBoolPair x u) (srpBoolPair y v)) ∧ (∀ x y u v, srpPairSafe (srpBoolPair x u) (srpBoolPair y v) → srpPairSafe x y ∧ srpPairSafe u v) := by
  constructor
  · intro x y h
    have hx := (h []).2.2.2.2.1
    have hy := (h []).2.2.2.2.2
    exact ⟨by unfold srpAffine; rw [hx false,hx true]; simp only [srp_field_laws.2.2.2.1],by unfold srpAffine; rw [hy false,hy true]; simp only [srp_field_laws.2.2.2.1]⟩
  constructor
  · intro x y u v hx hu w
    cases w with
    | nil => exact ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    | cons b w => cases b; exact hu w; exact hx w
  · intro x y u v h
    exact ⟨fun w => h (true::w),fun w => h (false::w)⟩

theorem srp_pow_pub_ne : ∀ x y (s : String), ¬witEq (witPow x y) (witPub s) := by
  intro x y s he
  let M : Model := ⟨witAlg.V,witAlg.const,fun f xs => if f.name = "pow" then fun _ => 0 else witAlg.fn f xs⟩
  have hM : M.Satisfies thy.equations := srp_zero_pow_model_ok
  have h := congrFun (Model.eval_sound hM (fun _ _ => 0) he) []
  exact (by decide : (0:Int) ≠ 1) h

theorem srp_journal_network : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ (P : Term → Prop), (∀ {x y}, witEq x y → (P x ↔ P y)) → (∀ e ∈ hist, (∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) → ∀ f ∈ e.1.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) → ∀ f ∈ S, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ f.args, P t := by
  intro S tr ns hist hj P hE hR
  induction hj with
  | nil => simp
  | @step S tr ns hist ρ S' r σ acts h hs ha hr hσ he ih =>
    have hold := ih (fun e hm => hR e (List.mem_cons_of_mem _ hm))
    intro f hf hn t ht
    rcases hs.mem_succ hf with hp | hc
    · exact hold f hp hn t ht
    · obtain ⟨gu,hgu,hfe⟩ := he.2.2.2.mem hc
      obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hgu
      obtain ⟨u,hu,htu⟩ := ms_eq_args _ _ hfe.2 t ht
      have hpre : ∀ p ∈ r.prems, (p.symbol.name = "K" ∨ p.symbol.name = "In" ∨ p.symbol.name = "Out") → ∀ x ∈ (p.subst σ).args, P x := by
        intro p hp hn x hx
        obtain ⟨q,hq,hpq⟩ := srp_step_match_premise hs he hp
        obtain ⟨y,hy,hxy⟩ := ms_eq_args _ _ hpq.2 x hx
        apply (hE hxy).mpr
        apply hold q hq _ y hy
        simpa only [← hpq.1,Fact.subst_symbol] using hn
      apply (hE htu).mpr
      apply hR (r,σ,ρ.prems) (by simp) hpre g hg _ u hu
      simpa only [hfe.1,Fact.subst_symbol] using hn
  | @fresh S tr ns hist ρ S' acts x h hs ha hfx hn ih =>
    intro f hf hnm
    rcases hs.mem_succ hf with hp | hc
    · exact ih hR f hp hnm
    · obtain ⟨he,_,_⟩ := srp_fresh_step_form hs hfx
      rw [he] at hc
      change f ∈ ({frFact x} : Multiset Fact) at hc
      rcases Multiset.mem_singleton.mp hc with rfl
      simp [frFact] at hnm

theorem srp_pair_safe_arith : (∀ x y, srpPairSafe x y → srpPairSafe (fun w => srpNeg (x w)) (fun w => srpNeg (y w))) ∧ (∀ f ∈ [srpPlus,srpTimes,srpEPlus,srpETimes,srpRaise], ∀ x y u v, srpPairSafe x y → srpPairSafe u v → srpPairSafe (fun w => f (x w) (u w)) (fun w => f (y w) (v w))) := by
  constructor
  · intro x y h w; obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h w
    exact ⟨congrArg Neg.neg h₁,h₂,h₃,h₄,h₅,h₆⟩
  · intro f hf x y u v h k w
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h w
    obtain ⟨k₁,k₂,k₃,k₄,k₅,k₆⟩ := k w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> simp only [srpPlus,srpTimes,srpEPlus,srpETimes,srpRaise,h₁,h₂,k₁,k₂,srpStable,srpFlat,true_and] <;>
      (repeat' apply And.intro) <;> intros <;> (first | rfl | simp only [srpStable] at h₃ h₄ k₃ k₄; simp only [srpFlat] at h₅ h₆ k₅ k₆; simp only [h₃,h₄,h₅,h₆,k₃,k₄,k₅,k₆])

theorem srp_reg_origin : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {e : srpEntry}, e ∈ hist → ∀ f ∈ e.1.prems, (f.symbol.name = "Pwd" ∨ f.symbol.name = "Verifier") → ∃ reg ∈ hist, reg.1 = rule_Register ∧ (f.symbol.name = "Pwd" → Fact.EqE thy.equations thy.sig (f.subst e.2.1) (srpPassword (srpV reg.2.1 "I" .pub) (srpV reg.2.1 "S" .pub) (srpV reg.2.1 "pw" .fresh))) ∧ (f.symbol.name = "Verifier" → Fact.EqE thy.equations thy.sig (f.subst e.2.1) (srpVerifier (srpV reg.2.1 "S" .pub) (srpV reg.2.1 "I" .pub) (srpV reg.2.1 "s" .fresh) (srpGenericVerifier (srpV reg.2.1 "I" .pub) (srpV reg.2.1 "s" .fresh) (srpV reg.2.1 "pw" .fresh)))) := by
  intro S tr ns hist hj e he f hf hn
  obtain ⟨reg,hm,g,hg,heq⟩ := srp_journal_premise_named hj he f hf (by rcases hn with h|h <;> rw [h] <;> decide)
  have hname : f.symbol.name = g.symbol.name := congrArg FactSymbol.name heq.1
  obtain ⟨hp,hv,-⟩ := srp_role_concs reg.2.1 (srp_journal_entry_info hj reg hm).1 hg
  refine ⟨reg,hm,?_,?_,?_⟩
  · rcases hn with h|h
    · exact (hp (hname.symm.trans h)).1
    · exact (hv (hname.symm.trans h)).1
  · intro h; rwa [← (hp (hname.symm.trans h)).2]
  · intro h; rwa [← (hv (hname.symm.trans h)).2]

theorem srp_out_rule_forms : ∀ (P : Term → Prop) {r : Rule} {σ : Subst}, r ∈ thy.rules → (r = rule_Reveal_password → P (srpV σ "pw")) → (r = rule_Reveal_verifier → P (witPair (srpV σ "s") (srpV σ "v"))) → (r = rule_Client_1 → P (witPair (srpV σ "I" .pub) (witPow witG (srpV σ "a" .fresh)))) → (r = rule_Server_1 → P (witPair (srpV σ "s") (srpGenericB (srpV σ "v") (srpV σ "b" .fresh)))) → (r = rule_Client_2 → let I := srpV σ "I" .pub; let s := srpV σ "s"; let a := srpV σ "a" .fresh; let B := srpV σ "B"; P (srpGenericM1 I s (witPow witG a) B (srpGenericCK I s (srpV σ "pw") a B))) → (r = rule_Server_2 → let s := srpV σ "s"; let v := srpV σ "v"; let A := srpV σ "A"; let b := srpV σ "b" .fresh; let B := srpGenericB v b; let K := srpGenericSK A B v b; P (srpGenericM2 A (srpGenericM1 (srpV σ "I" .pub) s A B K) K)) → ∀ f ∈ r.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst σ).args, P t := by
  intro P r σ hr h1 h2 h3 h4 h5 h6 f hf hn t ht
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [rule_Register,rule_Reveal_password,rule_Reveal_verifier,rule_Client_1,rule_Server_1,rule_Client_2,rule_Server_2,rule_Client_3,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf <;> rcases hf with rfl|rfl <;> try (simp at hn; done)
  all_goals first | (exfalso; exact (by decide : ¬(_ = "K" ∨ _ = "In" ∨ _ = "Out")) hn) | skip
  all_goals simp only [Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var,Term.subst_app,Term.subst_const,List.mem_singleton] at ht
  all_goals subst t; first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl | exact h5 rfl | exact h6 rfl

abbrev srpC (t : Term) (h : srpGood t) : srpClass := srpClassOf ⟨t,h.1⟩
noncomputable def srpProtected (a p : String) (mask : String → Prop) (pin h0 : srpClass) (t : Term) : Prop := srpPairSafe (srpProtectEval a p mask pin h0 0 t) (srpProtectEval a p mask pin h0 1 t)
def srpConstSafe (x y : srpCell) : Prop := srpPairSafe (fun _ => x) (fun _ => y)

theorem srp_md_network : ∀ (P : Term → Prop) {r : Rule} {σ : Subst}, r ∈ MD.MDRules thy.sig → σ.valuation thy.sig → (∀ f ∈ r.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst σ).args, P t) → (r = MD.fresh → P (srpV σ "x.0" .fresh)) → (∀ n, P (witPub n)) → (∀ F ∈ thy.sig.symbols, ∀ ts : List Term, F.arity = ts.length → (∀ t ∈ ts, srpGood t ∧ P t) → P (.app F ts)) → ∀ f ∈ r.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst σ).args, P t := by
  intro P r σ hr hσ hp hfr hpub hfn f hf hn t ht
  simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
  rcases hr with (rfl|rfl|rfl|rfl) | ⟨F,hF,rfl⟩
  · rcases Multiset.mem_singleton.mp hf with rfl
    change t ∈ [srpV σ "x.0"] at ht
    rcases List.mem_singleton.mp ht with rfl
    exact hp _ (Multiset.mem_singleton_self _) (Or.inr (Or.inr rfl)) _ (by exact List.mem_cons_self)
  · rcases Multiset.mem_singleton.mp hf with rfl
    change t ∈ [srpV σ "x.0"] at ht
    rcases List.mem_singleton.mp ht with rfl
    exact hp _ (Multiset.mem_singleton_self _) (Or.inl rfl) _ (by exact List.mem_cons_self)
  · rcases Multiset.mem_singleton.mp hf with rfl
    change t ∈ [srpV σ "x.0" .fresh] at ht
    rcases List.mem_singleton.mp ht with rfl
    exact hfr rfl
  · rcases Multiset.mem_singleton.mp hf with rfl
    change t ∈ [srpV σ "x.0" .pub] at ht
    rcases List.mem_singleton.mp ht with rfl
    obtain ⟨n,hn⟩ := srp_valuation_public hσ "x.0"
    change P (σ ⟨"x.0",.pub⟩); rw [hn]; exact hpub n
  · rcases Multiset.mem_singleton.mp hf with rfl
    simp only [kFact,Fact.subst_args,List.map_cons,List.map_nil,Term.subst_app'] at ht
    rcases List.mem_singleton.mp ht with rfl
    apply hfn F hF _ (by simp [MD.args])
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    constructor
    · exact srp_good_valuation hσ _ .msg (by decide)
    · have hmem : kFact (MD.x i .msg) ∈ (MD.fn F).prems := by
        change kFact (MD.x i .msg) ∈ ((List.map kFact (MD.args F.arity)) : Multiset Fact)
        exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨_,hu,rfl⟩)
      exact hp _ hmem (Or.inl rfl) _ (by exact List.mem_cons_self)

theorem srp_protected_basic : ∀ a p mask pin h0, (∀ {t u}, witEq t u → (srpProtected a p mask pin h0 t ↔ srpProtected a p mask pin h0 u)) ∧ (∀ x y, srpProtected a p mask pin h0 (witPair x y) ↔ srpProtected a p mask pin h0 x ∧ srpProtected a p mask pin h0 y) ∧ (∀ n, srpProtected a p mask pin h0 (witPub n)) ∧ (∀ n, n ≠ a → n ≠ p → ¬ mask n → srpProtected a p mask pin h0 (witFr n)) := by
  classical
  intro a p mask pin h0
  refine ⟨?_,?_,?_,?_⟩
  · intro t u he; unfold srpProtected
    rw [srp_protect_eval_eq a p mask pin h0 0 he,srp_protect_eval_eq a p mask pin h0 1 he]
  · intro x y
    change srpPairSafe (srpBoolPair _ _) (srpBoolPair _ _) ↔ _
    exact ⟨fun h => srp_pair_safe_ops.2.2 _ _ _ _ h,fun h => srp_pair_safe_ops.2.1 _ _ _ _ h.1 h.2⟩
  · intro n
    change srpPairSafe (srpProtectConst a p mask 0 (.pub n)) (srpProtectConst a p mask 1 (.pub n))
    by_cases h : n = "g"
    · subst n; exact fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    · have hc (q : Fin 3) : srpProtectConst a p mask q (.pub n) = fun _ => srpPlainCell := by
        unfold srpProtectConst
        split <;> simp_all
      rw [hc 0,hc 1]
      exact fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro n ha hp hm
    change srpPairSafe (srpProtectConst a p mask 0 (.fresh n)) (srpProtectConst a p mask 1 (.fresh n))
    unfold srpProtectConst
    change srpConstSafe (if n = a then _ else if n = p then _ else if mask n then _ else srpPlainCell) (if n = a then _ else if n = p then _ else if mask n then _ else srpPlainCell)
    simp only [ha,hp,hm,if_false]
    exact fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem srp_hidden_not_stable : ∀ q, ¬ srpStable (srpHiddenCell q srpAxisB).2.1 := by
  intro q h
  exact (by decide : (1 : Fin 4) ≠ 0) (h (false,true))

theorem srp_good_templates : (∀ I s p, srpGood I → srpGood s → srpGood p → srpGood (srpGenericX I s p) ∧ srpGood (srpGenericVerifier I s p) ∧ srpGood (srpGenericKV I s p)) ∧ (∀ v b, srpGood v → srpGood b → srpGood (srpGenericB v b)) ∧ (∀ I s p a B, srpGood I → srpGood s → srpGood p → srpGood a → srpGood B → srpGood (srpGenericCK I s p a B)) ∧ (∀ A B v b, srpGood A → srpGood B → srpGood v → srpGood b → srpGood (srpGenericSK A B v b)) ∧ (∀ ts k, (∀ t ∈ ts, srpGood t) → srpGood k → srpGood (witNest ts k)) := by
  have pub := fun n => (srp_good_ops.1 n).1
  have pair := fun {x y} hx hy => (srp_good_ops.2.2 x y hx hy).1
  have hash := fun {x} hx => (srp_good_ops.2.1 x hx).1
  have neg := fun {x} hx => (srp_good_ops.2.1 x hx).2
  have add := fun {x y} hx hy => (srp_good_ops.2.2 x y hx hy).2.1
  have mul := fun {x y} hx hy => (srp_good_ops.2.2 x y hx hy).2.2.1
  have ea := fun {x y} hx hy => (srp_good_ops.2.2 x y hx hy).2.2.2.1
  have em := fun {x y} hx hy => (srp_good_ops.2.2 x y hx hy).2.2.2.2.1
  have pow := fun {x y} hx hy => (srp_good_ops.2.2 x y hx hy).2.2.2.2.2
  have g : srpGood witG := pub "g"
  have hK := hash (pair (pub "N") g)
  have hX : ∀ {I s p}, srpGood I → srpGood s → srpGood p → srpGood (srpGenericX I s p) := fun hI hs hp => hash (pair hs (hash (pair hI hp)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro I s p hI hs hp; have h := hX hI hs hp; exact ⟨h,pow g h,mul hK (pow g h)⟩
  · intro v b hv hb; exact add (mul hK hv) (pow g hb)
  · intro I s p a B hI hs hp ha hB; exact hash (pow (add hB (neg (mul hK (pow g (hX hI hs hp))))) (ea ha (em (hash (pair (pow g ha) hB)) (hX hI hs hp))))
  · intro A B v b hA hB hv hb; exact hash (pow (mul hA (pow hv (hash (pair hA hB)))) hb)
  · intro ts k ht hk; induction ts with
    | nil => exact hk
    | cons t ts ih => exact pair (ht t (by simp)) (ih (fun u hu => ht u (by simp [hu])))

theorem srp_protect_pair_hash : ∀ a p mask pin h0 q {x y : Term} (hx : srpGood x) (hy : srpGood y), let E := srpProtectEval a p mask pin h0 q; let hp := (srp_good_ops.2.2 x y hx hy).1; (srpC (witPair x y) hp = pin → E (witHash (witPair x y)) = fun _ => srpHiddenCell 1 srpAxisB) ∧ (srpC (witPair x y) hp ≠ pin → srpC y hy = h0 → E (witHash (witPair x y)) = fun _ => srpHiddenCell q srpAxisB) ∧ (srpC (witPair x y) hp ≠ pin → srpC y hy ≠ h0 → E (witHash (witPair x y)) = fun _ => srpPlainCell) := by
  classical
  intro a p mask pin h0 q x y hx hy
  obtain ⟨_,hpair,_,_,_,_,_,_,hh⟩ := srp_protect_eval_ops a p mask pin h0 q
  simp only
  rw [hh _ (srp_good_ops.2.2 x y hx hy).1,hpair]
  unfold srpProtectHash
  rw [(srp_label_pair_class hx hy).2]
  have hf : srpAffine (srpBoolPair (srpProtectEval a p mask pin h0 q x) (srpProtectEval a p mask pin h0 q y) []).2.2.2 := rfl
  exact ⟨fun h => by rw [if_pos h],fun h h' => by rw [if_neg h,if_pos h'],fun h h' => by rw [if_neg h,if_neg h',if_pos hf]⟩

theorem srp_class_ne_pair : ∀ {x y x' y' : Term} (hx : srpGood x) (hy : srpGood y) (hx' : srpGood x') (hy' : srpGood y'), (¬witEq x x' ∨ ¬witEq y y') → srpC (witPair x y) (srp_good_ops.2.2 x y hx hy).1 ≠ srpC (witPair x' y') (srp_good_ops.2.2 x' y' hx' hy').1 := by
  intro x y x' y' hx hy hx' hy' hn he
  have h := ms_pair_inj _ _ _ _ (srp_good_ops.2.2 x y hx hy).1.1.2 (srp_good_ops.2.2 x' y' hx' hy').1.1.2 (Quotient.exact he)
  exact hn.elim (fun h' => h' h.1) (fun h' => h' h.2)

theorem srp_protect_mixed : ∀ (b₀ b₁ : srpCell), b₀.2.2.1 = b₁.2.2.1 → srpFlat b₀.2.2.2 → srpFlat b₁.2.2.2 → let D := fun q b => srpRaise (srpPlus b (srpNeg (srpRaise srpGeneratorCell (srpHiddenCell q srpAxisB)))) (srpEPlus (srpHiddenCell 1 srpAxisA) (srpETimes srpPlainCell (srpHiddenCell q srpAxisB))); ¬srpAffine (D 0 b₀).2.2.2 ∨ ¬srpAffine (D 1 b₁).2.2.2 := by
  intro b₀ b₁ hd h₀ h₁ D
  have h (q : Fin 3) (b : srpCell) (hb : srpFlat b.2.2.2) (hn : srpFadd b.2.2.1 (srpFpow 2 q) ≠ 0) : ¬srpAffine (D q b).2.2.2 := by
    have finite : ∀ (q : Fin 3) (d u v : Fin 4), srpFadd d (srpFpow 2 q) ≠ 0 → ¬srpAffine (fun p => srpFmul (srpAxisA p) (srpFmul (srpFshift (srpFadd d (srpFpow 2 q)) (1+q)) (srpFadd (if p.1 then v else u) (srpFmul (srpAxisB p) (srpFmul (srpFshift 2 q) 2))))) := by unfold srpAffine; decide
    have hEq : (D q b).2.2.2 = fun p => srpFmul (srpAxisA p) (srpFmul (srpFshift (srpFadd b.2.2.1 (srpFpow 2 q)) (1+q)) (srpFadd (if p.1 then b.2.2.2 (true,false) else b.2.2.2 (false,false)) (srpFmul (srpAxisB p) (srpFmul (srpFshift 2 q) 2)))) := by
      funext p
      have f0 := srp_f_identities.2.1
      have a0 := srp_field_laws.2.2.1
      simp only [D,srpRaise,srpPlus,srpNeg,srpGeneratorCell,srpHiddenCell,srpEPlus,srpETimes,srpTimes,srpPlainCell,Fin.one_mul,f0,a0]
      obtain ⟨u,v⟩ := p
      cases u <;> cases v <;> simp [hb false,hb true]
    rw [hEq]
    exact finite q _ _ _ hn
  have idx : ∀ d : Fin 4, srpFadd d (srpFpow 2 0) ≠ 0 ∨ srpFadd d (srpFpow 2 1) ≠ 0 := by decide
  rcases idx b₀.2.2.1 with h0|h1
  · exact .inl (h 0 b₀ h₀ h0)
  · exact .inr (h 1 b₁ h₁ (hd ▸ h1))

abbrev srpPin (I : Term) (p : String) (hI : srpGood I) := srpC (witPair I (witFr p)) (srp_good_ops.2.2 _ _ hI (srp_good_ops.1 p).2).1
abbrev srpH0 (I : Term) (p : String) (hI : srpGood I) := srpC (witHash (witPair I (witFr p))) (srp_good_ops.2.1 _ (srp_good_ops.2.2 _ _ hI (srp_good_ops.1 p).2).1).1

theorem srp_protect_not_pin : ∀ a p mask I (hI : srpGood I), ¬srpProtected a p mask (srpPin I p hI) (srpH0 I p hI) (witFr p) ∧ ¬ srpProtected a p mask (srpPin I p hI) (srpH0 I p hI) (witHash (witPair I (witFr p))) := by
  classical
  intro a p mask I hI
  let pin := srpPin I p hI
  let h0 := srpH0 I p hI
  constructor
  · intro hs
    have h := (hs []).2.2.1
    change srpStable (srpProtectConst a p mask 0 (.fresh p) []).2.1 at h
    unfold srpProtectConst at h
    change srpStable (if p = a then srpHiddenCell 1 srpAxisA else if p = p then srpHiddenCell 1 srpAxisB else if mask p then srpHiddenCell 0 srpAxisB else srpPlainCell).2.1 at h
    by_cases hpa : p = a
    · rw [if_pos hpa] at h; exact (by decide : (1 : Fin 4) ≠ 0) (h (true,false))
    · rw [if_neg hpa,if_pos rfl] at h; exact srp_hidden_not_stable 1 h
  · intro hs
    have h := (hs []).2.2.1
    change srpStable (srpProtectEval a p mask pin h0 0 (witHash (witPair I (witFr p))) []).2.1 at h
    rw [(srp_protect_pair_hash a p mask pin h0 0 hI (srp_good_ops.1 p).2).1 rfl] at h
    exact srp_hidden_not_stable 1 h

theorem srp_protect_hash_output : ∀ a p mask pin h0, ∀ t (ht : srpGood t), (srpC t ht ≠ pin → srpClassFn ⟨"snd",1⟩ [srpC t ht] ≠ h0 → srpProtected a p mask pin h0 t → srpProtected a p mask pin h0 (witHash t)) ∧ ((¬ srpAffine (srpProtectEval a p mask pin h0 0 t []).2.2.2 ∨ ¬ srpAffine (srpProtectEval a p mask pin h0 1 t []).2.2.2) → ¬ srpProtected a p mask pin h0 (witHash t)) := by
  classical
  intro a p mask pin h0 t ht
  have hh0 := (srp_protect_eval_ops a p mask pin h0 0).2.2.2.2.2.2.2.2 _ ht
  have hh1 := (srp_protect_eval_ops a p mask pin h0 1).2.2.2.2.2.2.2.2 _ ht
  unfold srpProtected
  rw [hh0,hh1]
  unfold srpProtectHash
  constructor
  · intro hp hs h
    have hf := srp_pair_safe_ops.1 _ _ h
    simp only [show srpClassOf (⟨t,ht.1⟩ : srpMsg) ≠ pin from hp,hs,hf.1,hf.2,if_false,if_true]
    exact fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro h hs
    by_cases hp : srpC t ht = pin
    · exact srp_hidden_not_stable 1 (by simpa only [show srpClassOf (⟨t,ht.1⟩ : srpMsg) = pin from hp,if_true] using (hs []).2.2.1)
    have hp' : srpClassOf (⟨t,ht.1⟩ : srpMsg) ≠ pin := hp
    by_cases hd : srpClassFn ⟨"snd",1⟩ [srpC t ht] = h0
    · exact srp_hidden_not_stable 0 (by simpa only [hp',if_false,hd,if_true] using (hs []).2.2.1)
    rcases h with h|h
    · exact srp_hidden_not_stable 1 (by simpa only [hp',if_false,hd,h] using (hs []).2.2.1)
    · exact srp_hidden_not_stable 1 (by simpa only [hp',if_false,hd,h] using (hs []).2.2.2.1)

theorem srp_const_cells : (∀ q, srpConstSafe (srpRaise srpGeneratorCell (srpHiddenCell q srpAxisA)) (srpRaise srpGeneratorCell (srpHiddenCell q srpAxisA))) ∧ srpConstSafe (srpRaise srpGeneratorCell srpPlainCell) (srpRaise srpGeneratorCell srpPlainCell) ∧ (srpConstSafe (srpPlus (srpRaise srpGeneratorCell (srpHiddenCell 0 srpAxisB)) (srpRaise srpGeneratorCell (srpHiddenCell 0 srpAxisB))) (srpPlus (srpRaise srpGeneratorCell (srpHiddenCell 1 srpAxisB)) (srpRaise srpGeneratorCell (srpHiddenCell 1 srpAxisB)))) ∧ (∀ x, srpTimes srpPlainCell x = (x.1,fun _ => 0,x.2.2.1,x.2.2.2)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q w; exact ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,by intro a; cases a <;> rfl,by intro a; cases a <;> rfl⟩
  · intro w; exact ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro w; exact ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,by intro a; cases a <;> rfl,by intro a; cases a <;> rfl⟩
  · intro x
    have h0 := srp_f_identities.2.1
    have h1 := srp_f_identities.2.2.1
    have ha := srp_field_laws.2.2.1
    have hmul := srp_field_laws.2.2.2.2.2.2.2.1
    simp only [srpTimes,srpPlainCell,h0,h1,ha,hmul,Fin.one_mul]

theorem srp_protect_const_eval : ∀ a p mask pin h0 q, let E := srpProtectEval a p mask pin h0 q; E witG = (fun _ => srpGeneratorCell) ∧ E (witFr a) = (fun _ => srpHiddenCell 1 srpAxisA) ∧ (∀ n, n ≠ a → n ≠ p → (mask n → E (witFr n) = (fun _ => srpHiddenCell q srpAxisB)) ∧ (¬mask n → E (witFr n) = (fun _ => srpPlainCell))) := by
  classical
  intro a p mask pin h0 q
  refine ⟨rfl,?_,?_⟩
  · change srpProtectConst a p mask q (.fresh a) = _
    unfold srpProtectConst
    change (fun _ : List Bool => if a = a then _ else _) = _
    rw [if_pos rfl]
  · intro n ha hp
    change (mask n → srpProtectConst a p mask q (.fresh n) = _) ∧ (¬mask n → srpProtectConst a p mask q (.fresh n) = _)
    unfold srpProtectConst
    change (mask n → (fun _ : List Bool => if n = a then _ else if n = p then _ else if mask n then _ else _) = _) ∧ (¬ mask n → (fun _ : List Bool => if n = a then _ else if n = p then _ else if mask n then _ else _) = _)
    rw [if_neg ha,if_neg hp]
    exact ⟨fun h => by rw [if_pos h],fun h => by rw [if_neg h]⟩

theorem srp_protect_normal_hash : ∀ a p mask I (hI : srpGood I) {x y : Term} (hx : srpGood x) (hy : srpGood y), (¬ witEq (witFr p) y) → (¬ witEq y (witHash (witPair I (witFr p)))) → ∀ q, srpProtectEval a p mask (srpPin I p hI) (srpH0 I p hI) q (witHash (witPair x y)) = (fun _ => srpPlainCell) := by
  intro a p mask I hI x y hx hy hp hh q
  apply (srp_protect_pair_hash a p mask _ _ q hx hy).2.2
  · exact srp_class_ne_pair hx hy hI (srp_good_ops.1 p).2 (Or.inr fun h => hp h.symm)
  · exact fun h => hh (Quotient.exact h)

theorem srp_protect_X_eval : ∀ a p mask I (hI : srpGood I) s (hs : srpGood s), ∀ q, srpProtectEval a p mask (srpPin I p hI) (srpH0 I p hI) q (srpGenericX I s (witFr p)) = (fun _ => srpHiddenCell q srpAxisB) := by
  intro a p mask I hI s hs q
  have hinner := (srp_good_ops.2.1 _ (srp_good_ops.2.2 I (witFr p) hI (srp_good_ops.1 p).2).1).1
  apply (srp_protect_pair_hash a p mask _ _ q hs hinner).2.1 _ rfl
  exact srp_class_ne_pair hs hinner hI (srp_good_ops.1 p).2 (.inr (srp_arg_struct_ne.2.2 _ _))

theorem srp_protect_stable_hashes : ∀ a p mask I (hI : srpGood I), let E := srpProtectEval a p mask (srpPin I p hI) (srpH0 I p hI); (∀ q, E q (witHash (witPair (witPub "N") witG)) = (fun _ => srpPlainCell)) ∧ (∀ q x u v, srpGood x → srpGood u → srpGood v → E q (witHash (witPair x (witPair u v))) = (fun _ => srpPlainCell)) := by
  intro a p mask I hI
  constructor
  · intro q
    apply srp_protect_normal_hash a p mask I hI (srp_good_ops.1 "N").1 (srp_good_ops.1 "g").1 _ _ q
    · intro he
      have h := congrFun (Model.eval_sound (srp_fresh_mark_ok p) (fun _ _ => 0) he) []
      change (if Const.fresh p = .fresh p then (1:Int) else 0) = (if Const.pub "g" = .fresh p then 1 else 0) at h
      simp at h
    · exact fun h => srp_arg_struct_ne.2.2 _ _ h.symm
  · intro q x u v hx hu hv
    exact srp_protect_normal_hash a p mask I hI hx (srp_good_ops.2.2 u v hu hv).1 (fun h => srp_arg_struct_ne.1 _ _ _ h.symm) (srp_arg_struct_ne.2.1 _ _ _) q

theorem srp_protect_other_X_eval : ∀ a p mask I (hI : srpGood I) I' s (hs : srpGood s) (hI' : srpGood I') (p' : String), p' ≠ p → ∀ q, srpProtectEval a p mask (srpPin I p hI) (srpH0 I p hI) q (srpGenericX I' s (witFr p')) = (fun _ => srpPlainCell) := by
  intro a p mask I hI I' s hs hI' p' hn q
  have hpp : ¬ witEq (witFr p') (witFr p) := by
    intro he; have h := srp_fresh_eq_inj (by rfl) (by rfl) he
    exact hn (Const.fresh.inj (Term.const.inj h))
  have hinner := (srp_good_ops.2.1 _ (srp_good_ops.2.2 I' (witFr p') hI' (srp_good_ops.1 p').2).1).1
  apply srp_protect_normal_hash a p mask I hI hs hinner _ _ q
  · exact fun he => srp_arg_struct_ne.2.2 _ _ he.symm
  · intro he
    have hi := srp_hash_inj_ground (srp_good_ops.2.2 I' (witFr p') hI' (srp_good_ops.1 p').2).1.1 (srp_good_ops.2.2 I (witFr p) hI (srp_good_ops.1 p).2).1.1 (srp_good_ops.2.2 I' (witFr p') hI' (srp_good_ops.1 p').2).1.2 (srp_good_ops.2.2 I (witFr p) hI (srp_good_ops.1 p).2).1.2 he
    exact srp_class_ne_pair hI' (srp_good_ops.1 p').2 hI (srp_good_ops.1 p).2 (.inr hpp) (Quotient.sound hi)

theorem srp_journal_role_unique : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {x : Term} {e e' : srpEntry}, e ∈ hist → e' ∈ hist → frFact x ∈ e.2.2 → frFact x ∈ e'.2.2 → e = e' := by
  intro S tr ns hist h x e e' he he' hx hx'
  exact srp_used_entry_unique hist x (srp_journal_uses_one h x) e e' he he' hx hx'

theorem srp_template_cong : (∀ {u u' v v'}, srpGood u → srpGood u' → srpGood v → srpGood v' → witEq u u' → witEq v v' → witEq (witPair u v) (witPair u' v') ∧ witEq (witAdd u v) (witAdd u' v') ∧ witEq (witMul u v) (witMul u' v') ∧ witEq (witPow u v) (witPow u' v') ∧ witEq (witEadd u v) (witEadd u' v') ∧ witEq (witEmul u v) (witEmul u' v')) ∧ (∀ {u v}, srpGood u → srpGood v → witEq u v → witEq (witHash u) (witHash v) ∧ witEq (witNeg u) (witNeg v)) := by
  constructor
  · intro u u' v v' hu hu' hv hv' he hf
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> exact wit_bin_cong _ (by simp [ms_signature]) hu.1 hu'.1 hv.1 hv'.1 he hf
  · intro u v hu hv he
    refine ⟨wit_hash_cong hu.1 hv.1 he,?_⟩
    exact EqE.app _ (.cons he .nil) (wit_good_ops.1 _ hu.1).2.2 (wit_good_ops.1 _ hv.1).2.2

noncomputable def srpMarkModel (q : srpClass) : Model := by
  classical
  exact srpLabeled (fun _ _ => srpPlainCell) (fun k _ _ => if k = q then srpHiddenCell 1 srpAxisB else srpPlainCell)
noncomputable def srpMarkSafe (q : srpClass) (t : Term) : Prop :=
  ∀ w, srpStable (((srpMarkModel q).eval (fun _ => (srpClassOf srpDefaultMsg,fun _ => srpPlainCell)) t).2 w).2.1

theorem srp_register_distinct : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {e : srpEntry}, e ∈ hist → e.1 = rule_Register → srpV e.2.1 "pw" .fresh ≠ srpV e.2.1 "s" .fresh := by
  intro S tr ns hist h
  induction h with
  | nil => simp
  | @step S tr ns hist ρ S' r σ acts hj hs ha hr hσ he ih =>
    intro e hm hreg
    rcases List.mem_cons.mp hm with rfl|hm
    · change r = rule_Register at hreg
      subst r
      intro hEq
      let u := srpV σ "pw" .fresh
      change u = srpV σ "s" .fresh at hEq
      have hl : ρ.prems.card = 2 := Multiset.card_eq_card_of_rel he.2.1
      have hall : ∀ f ∈ ρ.prems, frFact u = f := by
        intro f hf
        obtain ⟨g,hg,hfg⟩ := he.2.1.mem hf
        have hg' : g = frFact u := by
          change g ∈ (([frFact u,frFact (srpV σ "s" .fresh)] : List Fact) : Multiset Fact) at hg
          rw [← hEq] at hg; simpa using hg
        subst g
        obtain ⟨x,hx,hfr,rfl⟩ := srp_live_fresh (srp_journal_run hj) f (hs.mem_prem hf) (congrArg FactSymbol.name hfg.1)
        have heq : witEq x u := (TamarinLib.Forall2.cons_iff _).mp hfg.2 |>.1
        rw [srp_fresh_eq_inj hfr (srp_valuation_fresh hσ "pw") heq]
      have hcnt : srpConsumes ρ.prems u = 2 := by
        have hh := Multiset.count_eq_card.mpr hall
        change ρ.prems.count (frFact u) = 2
        rw [hh,hl]
      have hc := (srp_count_step hs (srp_protocol_no_fr hr he) u).2
      have hb := srp_ledger (srp_journal_run hj) u
      rw [hcnt] at hc
      split at hb <;> omega
    · exact ih hm hreg
  | fresh acts x h hs ha hfx hn ih => exact ih

abbrev srpJI (e : srpEntry) := srpV e.2.1 "I" .pub
abbrev srpJS (e : srpEntry) := srpV e.2.1 "S" .pub
abbrev srpJP (e : srpEntry) := srpV e.2.1 "pw" .fresh
abbrev srpJSl (e : srpEntry) := srpV e.2.1 "s" .fresh
abbrev srpJA (e : srpEntry) := srpV e.2.1 "a" .fresh
abbrev srpJB (e : srpEntry) := srpV e.2.1 "b" .fresh
abbrev srpJVer (e : srpEntry) := srpGenericVerifier (srpJI e) (srpJSl e) (srpJP e)
def srpFromReg (hist : List srpEntry) (e : srpEntry) (r : Rule) (f : Fact) : Prop := ∃ g ∈ r.prems, g.symbol = f.symbol ∧ Fact.EqE thy.equations thy.sig (g.subst e.2.1) f

def srpRegV (rg : srpEntry) := srpVerifier (srpJS rg) (srpJI rg) (srpJSl rg) (srpJVer rg)
def srpRegP (rg : srpEntry) := srpPassword (srpJI rg) (srpJS rg) (srpJP rg)
def srpMasked (hist : List srpEntry) (p : String) (b : String) : Prop := ∃ e ∈ hist, e.1 = rule_Server_1 ∧ srpJB e = witFr b ∧ ∃ rg ∈ hist, rg.1 = rule_Register ∧ srpJP rg = witFr p ∧ srpFromReg hist e rule_Server_1 (srpRegV rg)

theorem srp_reg_from_use : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {e : srpEntry}, e ∈ hist → (e.1 = rule_Reveal_password → ∃ rg ∈ hist, rg.1 = rule_Register ∧ Fact.EqE thy.equations thy.sig (srpPassword (srpV e.2.1 "I") (srpV e.2.1 "S") (srpV e.2.1 "pw")) (srpRegP rg)) ∧ (e.1 = rule_Reveal_verifier → ∃ rg ∈ hist, rg.1 = rule_Register ∧ Fact.EqE thy.equations thy.sig (srpVerifier (srpV e.2.1 "S") (srpV e.2.1 "I") (srpV e.2.1 "s") (srpV e.2.1 "v")) (srpRegV rg)) ∧ (e.1 = rule_Server_1 → ∃ rg ∈ hist, rg.1 = rule_Register ∧ Fact.EqE thy.equations thy.sig (srpVerifier (srpJS e) (srpJI e) (srpV e.2.1 "s") (srpV e.2.1 "v")) (srpRegV rg)) ∧ (e.1 = rule_Client_1 → ∃ rg ∈ hist, rg.1 = rule_Register ∧ Fact.EqE thy.equations thy.sig (srpPassword (srpJI e) (srpJS e) (srpV e.2.1 "pw")) (srpRegP rg)) := by
  intro S tr ns hist h e he
  refine ⟨?_,?_,?_,?_⟩
  · intro hr
    let f := srpPassword (witVar "I") (witVar "S") (witVar "pw")
    obtain ⟨rg,hm,hrg,hp,_⟩ := srp_reg_origin h he f (by rw [hr]; simp [f,rule_Reveal_password,Multiset.mem_coe,srpPassword,witVar]) (Or.inl rfl)
    exact ⟨rg,hm,hrg,hp rfl⟩
  · intro hr
    let f := srpVerifier (witVar "S") (witVar "I") (witVar "s") (witVar "v")
    obtain ⟨rg,hm,hrg,_,hv⟩ := srp_reg_origin h he f (by rw [hr]; simp [f,rule_Reveal_verifier,Multiset.mem_coe,srpVerifier,witVar]) (Or.inr rfl)
    exact ⟨rg,hm,hrg,hv rfl⟩
  · intro hr
    let f := srpVerifier (.var ⟨"S",.pub⟩) (.var ⟨"I",.pub⟩) (witVar "s") (witVar "v")
    obtain ⟨rg,hm,hrg,_,hv⟩ := srp_reg_origin h he f (by rw [hr]; simp [f,rule_Server_1,Multiset.mem_coe,srpVerifier,witVar]) (Or.inr rfl)
    exact ⟨rg,hm,hrg,hv rfl⟩
  · intro hr
    let f := srpPassword (.var ⟨"I",.pub⟩) (.var ⟨"S",.pub⟩) (witVar "pw")
    obtain ⟨rg,hm,hrg,hp,_⟩ := srp_reg_origin h he f (by rw [hr]; simp [f,rule_Client_1,Multiset.mem_coe,srpPassword,witVar]) (Or.inl rfl)
    exact ⟨rg,hm,hrg,hp rfl⟩

theorem srp_journal_net_concs : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ (P : Term → Prop), (∀ {x y}, witEq x y → (P x ↔ P y)) → (∀ e ∈ hist, (∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) → ∀ f ∈ e.1.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) → ∀ e ∈ hist, ∀ f ∈ e.1.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t := by
  intro S tr ns hist hj P hE hR
  induction hj with
  | nil => simp
  | @step S tr ns hist ρ S' r σ acts h hs ha hr hσ he ih =>
    have hR' := fun e hm => hR e (List.mem_cons_of_mem _ hm)
    have hold := srp_journal_network h P hE hR'
    intro e hm
    rcases List.mem_cons.mp hm with rfl|hm
    · apply hR _ (by simp)
      intro f hf hn t ht
      obtain ⟨g,hg,hfg⟩ := srp_step_match_premise hs he hf
      obtain ⟨u,hu,htu⟩ := ms_eq_args _ _ hfg.2 t ht
      exact (hE htu).mpr (hold g hg (by simpa only [← hfg.1,Fact.subst_symbol] using hn) u hu)
    · exact ih hR' e hm
  | fresh acts x h hs ha hfx hn ih => exact ih hR

theorem srp_mark_safe_basic : ∀ q t (ht : srpGood t), (∀ {x y}, witEq x y → (srpMarkSafe q x ↔ srpMarkSafe q y)) ∧ (srpMarkSafe q (witHash t) ↔ srpC t ht ≠ q) ∧ (∀ c, srpMarkSafe q (.const c)) ∧ (∀ x y, srpMarkSafe q (witPair x y) ↔ srpMarkSafe q x ∧ srpMarkSafe q y) := by
  classical
  intro q t ht
  let M := srpMarkModel q
  let δ : Var → M.V := fun _ => (srpClassOf srpDefaultMsg,fun _ => srpPlainCell)
  refine ⟨?_,?_,?_,?_⟩
  · intro x y he
    have h : M.eval δ x = M.eval δ y := Model.eval_sound (srp_labeled_ok _ _) δ he
    change (∀ w, srpStable ((M.eval δ x).2 w).2.1) ↔ (∀ w, srpStable ((M.eval δ y).2 w).2.1)
    rw [h]
  · have hc := (srp_labeled_eval_class _ _ δ t).trans (srp_class_ground_eval _ _ ht.1 ht.2)
    change (M.eval δ t).1 = srpC t ht at hc
    change (∀ w : List Bool, srpStable (if (M.eval δ t).1 = q then srpHiddenCell 1 srpAxisB else srpPlainCell).2.1) ↔ _
    rw [hc]
    by_cases h : srpC t ht = q
    · rw [if_pos h]; exact ⟨fun hm hn => srp_hidden_not_stable 1 (hm []),fun hn => (hn h).elim⟩
    · rw [if_neg h]; exact ⟨fun _ => h,fun _ _ => fun _ => rfl⟩
  · exact fun _ _ _ => rfl
  · intro x y
    refine ⟨fun h => ⟨fun w => h (true::w),fun w => h (false::w)⟩,?_⟩
    intro h w
    cases w with
    | nil => exact fun _ => rfl
    | cons b w => cases b; exact h.2 w; exact h.1 w

theorem srp_journal_net_premise : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ (P : Term → Prop), (∀ {x y}, witEq x y → (P x ↔ P y)) → (∀ e ∈ hist, ∀ f ∈ e.1.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) → ∀ e ∈ hist, ∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t := by
  intro S tr ns hist hj P hE hc e he f hf hn t ht
  have hnf : f.symbol.name ≠ "Fr" := by rcases hn with hx|hx|hx <;> rw [hx] <;> decide
  obtain ⟨e',hm,g,hg,heg⟩ := srp_journal_premise_named hj he f hf hnf
  obtain ⟨u,hu,heq⟩ := ms_eq_args _ _ heg.2 t ht
  exact (hE heq).mpr (hc e' hm g hg (by simpa only [← Fact.subst_symbol e'.2.1 g,← heg.1,Fact.subst_symbol] using hn) u hu)

theorem srp_protect_key : ∀ a p mask (n : String) s B, srpGood s → srpGood B → let I := witPub n; let hI := (srp_good_ops.1 n).1; let P := srpProtected a p mask (srpPin I p hI) (srpH0 I p hI); P B → ¬ P (srpGenericCK I s (witFr p) (witFr a) B) := by
  intro a p mask n s B hs hB
  simp only
  intro hsafe
  let I := witPub n
  let hI := (srp_good_ops.1 n).1
  let pin := srpPin I p hI
  let h0 := srpH0 I p hI
  let A := witPow witG (witFr a)
  let E := srpProtectEval a p mask pin h0
  have hA : srpGood A := (srp_good_ops.2.2 _ _ (srp_good_ops.1 "g").1 (srp_good_ops.1 a).2).2.2.2.2.2
  have hu (q : Fin 3) : E q (witHash (witPair A B)) = fun _ => srpPlainCell := by
    apply (srp_protect_pair_hash a p mask pin h0 q hA hB).2.2
    · exact srp_class_ne_pair hA hB hI (srp_good_ops.1 p).2 (.inl (srp_pow_pub_ne _ _ _))
    · intro h
      exact (srp_protect_not_pin a p mask I hI).2 ((srp_protected_basic a p mask pin h0).1 (Quotient.exact h) |>.mp hsafe)
  let t := witPow (witAdd B (witNeg (srpGenericKV I s (witFr p)))) (witEadd (witFr a) (witEmul (witHash (witPair A B)) (srpGenericX I s (witFr p))))
  have ht : srpGood t := by
    obtain ⟨hx,_,hkv⟩ := srp_good_templates.1 I s (witFr p) hI hs (srp_good_ops.1 p).2
    have hbase := (srp_good_ops.2.2 _ _ hB (srp_good_ops.2.1 _ hkv).2).2.1
    have hU := (srp_good_ops.2.1 _ (srp_good_ops.2.2 A B hA hB).1).1
    have hux := (srp_good_ops.2.2 _ _ hU hx).2.2.2.2.1
    have he := (srp_good_ops.2.2 _ _ (srp_good_ops.1 a).2 hux).2.2.2.1
    exact (srp_good_ops.2.2 _ _ hbase he).2.2.2.2.2
  change ¬ srpProtected a p mask pin h0 (witHash t)
  apply (srp_protect_hash_output a p mask pin h0 t ht).2
  have hc (q : Fin 3) : E q t [] = srpRaise (srpPlus (E q B []) (srpNeg (srpRaise srpGeneratorCell (srpHiddenCell q srpAxisB)))) (srpEPlus (srpHiddenCell 1 srpAxisA) (srpETimes srpPlainCell (srpHiddenCell q srpAxisB))) := by
    obtain ⟨_,_,hadd,hneg,hm,hea,hem,hpow,_⟩ := srp_protect_eval_ops a p mask pin h0 q
    obtain ⟨hg,ha,_⟩ := srp_protect_const_eval a p mask pin h0 q
    have hx : srpProtectEval a p mask pin h0 q (srpGenericX I s (witFr p)) = _ := srp_protect_X_eval a p mask I hI s hs q
    have hK : srpProtectEval a p mask pin h0 q (witHash (witPair (witPub "N") witG)) = _ := (srp_protect_stable_hashes a p mask I hI).1 q
    change srpProtectEval a p mask pin h0 q t [] = _
    unfold t srpGenericKV srpGenericVerifier
    simp only [hpow,hadd,hneg,hm,hea,hem,hg,ha,hx,hK,show srpProtectEval a p mask pin h0 q (witHash (witPair A B)) = _ from hu q,srp_const_cells.2.2.2]
    rfl
  change (¬srpAffine (E 0 t []).2.2.2 ∨ ¬srpAffine (E 1 t []).2.2.2)
  rw [hc 0,hc 1]
  have hh := hsafe []
  exact srp_protect_mixed _ _ hh.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2

theorem srp_protected_fn : ∀ a p mask I (hI : srpGood I), let P := srpProtected a p mask (srpPin I p hI) (srpH0 I p hI); ∀ F ∈ thy.sig.symbols, ∀ ts : List Term, F.arity = ts.length → (∀ t ∈ ts, srpGood t ∧ P t) → P (.app F ts) := by
  intro a p mask I hI
  simp only
  intro F hF ts hlen ht
  let pin := srpPin I p hI
  let h0 := srpH0 I p hI
  let P := srpProtected a p mask pin h0
  have hbasic := srp_protected_basic a p mask pin h0
  have hhash : ∀ t, srpGood t → P t → P (witHash t) := by
    intro t hgt hpt
    have bad := srp_protect_not_pin a p mask I hI
    apply (srp_protect_hash_output a p mask pin h0 t hgt).1 _ _ hpt
    · intro he
      have h := (hbasic.1 (Quotient.exact he)).mp hpt
      exact bad.1 ((hbasic.2.1 I (witFr p)).mp h).2
    · intro he
      let M := srpClassModel
      let δ : Var → M.V := fun _ => srpClassOf srpDefaultMsg
      have hws : srpGood (.app ⟨"snd",1⟩ [t]) := by
        refine ⟨⟨rfl,?_⟩,by simp [hgt.2]⟩
        rw [Term.wellSorted_app]
        exact ⟨by simp [thy],rfl,by intro u hu; rcases List.mem_singleton.mp hu with rfl; exact hgt.1⟩
      have haux := srp_class_ground_eval δ (.app ⟨"snd",1⟩ [t]) hws.1 hws.2
      change srpClassFn ⟨"snd",1⟩ [M.eval δ t] = srpC _ hws at haux
      rw [srp_class_ground_eval δ t hgt.1 hgt.2] at haux
      have h : srpC (.app ⟨"snd",1⟩ [t]) hws = h0 := haux.symm.trans he
      have hsafe : P (.app ⟨"snd",1⟩ [t]) := fun w => hpt (false::w)
      exact bad.2 ((hbasic.1 (Quotient.exact h)).mp hsafe)
  change P (.app F ts)
  simp only [ms_signature,Set.mem_insert_iff,Set.mem_singleton_iff] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (match ts with | [] => ?_ | [x] => ?_ | [x,y] => ?_ | x::y::z::zs => ?_) <;> try (simp at hlen; done)
  all_goals first
    | exact (hbasic.2.1 _ _).mpr ⟨(ht _ (by simp)).2,(ht _ (by simp)).2⟩
    | exact fun w => (ht _ (by simp)).2 (true::w)
    | exact fun w => (ht _ (by simp)).2 (false::w)
    | exact hhash _ (ht _ (by simp)).1 (ht _ (by simp)).2
    | exact srp_pair_safe_arith.1 _ _ (ht _ (by simp)).2
    | exact fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
    | (first | exact srp_pair_safe_arith.2 srpPlus (by simp) _ _ _ _ (ht x (by simp)).2 (ht y (by simp)).2 | exact srp_pair_safe_arith.2 srpTimes (by simp) _ _ _ _ (ht x (by simp)).2 (ht y (by simp)).2 | exact srp_pair_safe_arith.2 srpEPlus (by simp) _ _ _ _ (ht x (by simp)).2 (ht y (by simp)).2 | exact srp_pair_safe_arith.2 srpETimes (by simp) _ _ _ _ (ht x (by simp)).2 (ht y (by simp)).2 | exact srp_pair_safe_arith.2 srpRaise (by simp) _ _ _ _ (ht x (by simp)).2 (ht y (by simp)).2)

theorem srp_mark_safe_fn : ∀ q F, F ∈ thy.sig.symbols → ∀ ts : List Term, F.arity = ts.length → (∀ t ∈ ts, ∃ h : srpGood t, srpMarkSafe q t ∧ srpC t h ≠ q) → srpMarkSafe q (.app F ts) := by
  intro q F hf ts hlen ht
  let M := srpMarkModel q
  let δ : Var → M.V := fun _ => (srpClassOf srpDefaultMsg,fun _ => srpPlainCell)
  let E := fun t => (M.eval δ t).2
  have hgood t (h : t ∈ ts) : srpGood t := (ht t h).choose
  have hs t (h : t ∈ ts) := (ht t h).choose_spec
  simp only [ms_signature,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (match ts with | [] => ?_ | [x] => ?_ | [x,y] => ?_ | x::y::z::zs => ?_) <;> try (simp at hlen; done)
  all_goals first
    | exact ((srp_mark_safe_basic q _ (hgood x (by simp))).2.2.2 x y).mpr ⟨(hs x (by simp)).1,(hs y (by simp)).1⟩
    | exact fun w => (hs x (by simp)).1 (true::w)
    | exact fun w => (hs x (by simp)).1 (false::w)
    | exact (srp_mark_safe_basic q x (hgood x (by simp))).2.1.mpr (hs x (by simp)).2
    | exact fun w => (hs x (by simp)).1 w
    | exact fun _ _ => rfl
    | have hx : srpMarkSafe q x := (hs x (by simp)).1; have hy : srpMarkSafe q y := (hs y (by simp)).1; intro w z; first | exact congrArg₂ srpFadd (hx w z) (hy w z) | exact congrArg₂ srpFmul (hx w z) (hy w z)

theorem srp_good_templates_end : (∀ I s A B k, srpGood I → srpGood s → srpGood A → srpGood B → srpGood k → srpGood (witNest [witPub "M1",I,s,A,B] k) ∧ srpGood (srpGenericM1 I s A B k)) ∧ (∀ A m k, srpGood A → srpGood m → srpGood k → srpGood (witPair A (witPair m k)) ∧ srpGood (srpGenericM2 A m k)) := by
  constructor
  · intro I s A B k hI hs hA hB hk
    have h := srp_good_templates.2.2.2.2 [witPub "M1",I,s,A,B] k (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl|rfl; exact (srp_good_ops.1 _).1; exact hI; exact hs; exact hA; exact hB) hk
    exact ⟨h,(srp_good_ops.2.1 _ h).1⟩
  · intro A m k hA hm hk
    have h := (srp_good_ops.2.2 _ _ hA (srp_good_ops.2.2 _ _ hm hk).1).1
    exact ⟨h,(srp_good_ops.2.1 _ h).1⟩

theorem srp_no_early_reg_reveal : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {rg : srpEntry}, (¬∃ j, srpAppears tr j (srpPwReveal (srpJI rg))) → (¬∃ j, srpAppears tr j (srpVerifierReveal (srpJS rg) (srpJI rg))) → ∀ {e : srpEntry}, e ∈ hist → (e.1 = rule_Reveal_password → ¬Fact.EqE thy.equations thy.sig (srpPassword (srpV e.2.1 "I") (srpV e.2.1 "S") (srpV e.2.1 "pw")) (srpRegP rg)) ∧ (e.1 = rule_Reveal_verifier → ¬Fact.EqE thy.equations thy.sig (srpVerifier (srpV e.2.1 "S") (srpV e.2.1 "I") (srpV e.2.1 "s") (srpV e.2.1 "v")) (srpRegV rg)) := by
  intro S tr ns hist hj rg hn₁ hn₂ e he
  constructor
  · intro hr hEq
    let f := srpPwReveal (witVar "I")
    obtain ⟨j,ac,hj',g,hg,hg'⟩ := srp_journal_entry_action hj e he f (by rw [hr]; simp [f,srpPwReveal,rule_Reveal_password,Multiset.mem_coe,witVar])
    apply hn₁
    refine ⟨j,ac,hj',g,hg,Fact.EqE.trans ?_ hg'⟩
    exact ⟨rfl,.cons ((TamarinLib.Forall2.cons_iff _).mp hEq.2).1.symm .nil⟩
  · intro hr hEq
    let f := srpVerifierReveal (witVar "S") (witVar "I")
    obtain ⟨j,ac,hj',g,hg,hg'⟩ := srp_journal_entry_action hj e he f (by rw [hr]; simp [f,srpVerifierReveal,rule_Reveal_verifier,Multiset.mem_coe,witVar])
    apply hn₂
    refine ⟨j,ac,hj',g,hg,Fact.EqE.trans ?_ hg'⟩
    have h := (TamarinLib.Forall2.cons_iff _).mp hEq.2
    exact ⟨rfl,.cons h.1.symm (.cons ((TamarinLib.Forall2.cons_iff _).mp h.2).1.symm .nil)⟩

theorem srp_mask_reg : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {e rg : srpEntry} {p b : String}, e ∈ hist → rg ∈ hist → e.1 = rule_Server_1 → rg.1 = rule_Register → srpJB e = witFr b → Fact.EqE thy.equations thy.sig (srpVerifier (srpJS e) (srpJI e) (srpV e.2.1 "s") (srpV e.2.1 "v")) (srpRegV rg) → (srpMasked hist p b ↔ srpJP rg = witFr p) := by
  intro S tr ns hist hj e rg p b he hrg heq hrr hb hv
  let f := srpVerifier (.var ⟨"S",.pub⟩) (.var ⟨"I",.pub⟩) (witVar "s") (witVar "v")
  constructor
  · rintro ⟨e',he',heq',hb',rg',hrg',hrr',hp',g,hg,hs,hg'⟩
    have he_e' : e = e' := by
      have h₁ : frFact (srpJB e) ∈ e.2.2 := (srp_owned_steps hj he).2.2.1 heq
      have h₂ : frFact (srpJB e') ∈ e'.2.2 := (srp_owned_steps hj he').2.2.1 heq'
      rw [hb] at h₁; rw [hb'] at h₂
      exact srp_journal_role_unique hj he he' h₁ h₂
    subst e'
    have hg_f : g = f := by
      simp only [rule_Server_1,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl
      · rfl
      all_goals simp [srpRegV,srpVerifier,frFact] at hs
    subst g
    have hh := hv.symm.trans hg'
    have hs : witEq (srpJSl rg) (srpJSl rg') := by
      apply And.left
      exact (show witEq (srpJS rg) (srpJS rg') ∧ witEq (srpJI rg) (srpJI rg') ∧ witEq (srpJSl rg) (srpJSl rg') ∧ witEq (srpJVer rg) (srpJVer rg') from by simpa only [srpRegV,srpVerifier,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hh.2).2.2
    have hfr : ∀ {x : srpEntry}, x ∈ hist → (srpJSl x).isFreshName := fun hx => srp_valuation_fresh (srp_journal_entry_info hj _ hx).2.1 "s"
    have he_s := srp_fresh_eq_inj (hfr hrg) (hfr hrg') hs
    have h₁ : frFact (srpJSl rg) ∈ rg.2.2 := (srp_owned_steps hj hrg).1 hrr |>.2
    have h₂ : frFact (srpJSl rg') ∈ rg'.2.2 := (srp_owned_steps hj hrg').1 hrr' |>.2
    rw [← he_s] at h₂
    have := srp_journal_role_unique hj hrg hrg' h₁ h₂
    rwa [this]
  · intro hp
    exact ⟨e,he,heq,hb,rg,hrg,hrr,hp,f,by simp [f,rule_Server_1,srpVerifier,witVar,Multiset.mem_coe],rfl,hv⟩

theorem srp_owned_unmasked : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ p b (e : srpEntry), e ∈ hist → e.1 ≠ rule_Server_1 → frFact (witFr b) ∈ e.2.2 → ¬ srpMasked hist p b := by
  intro S tr ns hist hj p b e hm hn hu h
  obtain ⟨x,hx,hr,hb,-⟩ := h
  have hpre : frFact (srpJB x) ∈ x.2.2 := (srp_owned_steps hj hx).2.2.1 hr
  rw [hb] at hpre
  have he := srp_journal_role_unique hj hm hx hu hpre
  exact hn (he ▸ hr)

theorem srp_protected_protocol_values : ∀ a p mask I (hI : srpGood I), let P := srpProtected a p mask (srpPin I p hI) (srpH0 I p hI); (∀ b, (b = a ∨ (b ≠ a ∧ b ≠ p ∧ ¬mask b)) → P (witPow witG (witFr b))) ∧ (∀ I' s p', srpGood I' → srpGood s → p' ≠ p → P (srpGenericVerifier I' s (witFr p'))) ∧ (∀ I' s p' b, srpGood I' → srpGood s → b ≠ a → b ≠ p → (p' = p → I' = I ∧ mask b) → (p' ≠ p → ¬mask b) → P (srpGenericB (srpGenericVerifier I' s (witFr p')) (witFr b))) := by
  intro a p mask I hI
  simp only
  let pin := srpPin I p hI
  let h0 := srpH0 I p hI
  let E := srpProtectEval a p mask pin h0
  have ra (q) (x : Term) (c : srpCell) (h : E q x = fun _ => c) : E q (witPow witG x) = fun _ => srpRaise srpGeneratorCell c := by
    change (fun w => srpRaise srpGeneratorCell (E q x w)) = _
    rw [h]
  have hB (q) (v b : Term) : E q (srpGenericB v b) = fun w => srpPlus (srpTimes srpPlainCell (E q v w)) (E q (witPow witG b) w) := by
    have h : E q (witHash (witPair (witPub "N") witG)) = _ := (srp_protect_stable_hashes a p mask I hI).1 q
    change (fun w => srpPlus (srpTimes (E q (witHash (witPair (witPub "N") witG)) w) (E q v w)) (E q (witPow witG b) w)) = _
    rw [h]
  have xa (q) : E q (witFr a) = fun _ => srpHiddenCell 1 srpAxisA := (srp_protect_const_eval a p mask pin h0 q).2.1
  have xp (q) (b) (ha : b ≠ a) (hp : b ≠ p) := (srp_protect_const_eval a p mask pin h0 q).2.2 b ha hp
  have plain (q) (I' s p') (hi : srpGood I') (hs : srpGood s) (hp : p' ≠ p) : E q (srpGenericVerifier I' s (witFr p')) = fun _ => srpRaise srpGeneratorCell srpPlainCell := ra q _ _ (srp_protect_other_X_eval a p mask I hI I' s hs hi p' hp q)
  have hidden (q) s (hs : srpGood s) : E q (srpGenericVerifier I s (witFr p)) = fun _ => srpRaise srpGeneratorCell (srpHiddenCell q srpAxisB) := ra q _ _ (srp_protect_X_eval a p mask I hI s hs q)
  refine ⟨?_,?_,?_⟩
  · intro b hb
    change srpPairSafe (E 0 (witPow witG (witFr b))) (E 1 (witPow witG (witFr b)))
    rcases hb with rfl|⟨ha,hp,hm⟩
    · rw [ra _ _ _ (xa 0),ra _ _ _ (xa 1)]; exact srp_const_cells.1 1
    · rw [ra _ _ _ ((xp 0 b ha hp).2 hm),ra _ _ _ ((xp 1 b ha hp).2 hm)]; exact srp_const_cells.2.1
  · intro I' s p' hI' hs hp
    change srpPairSafe (E 0 (srpGenericVerifier I' s (witFr p'))) (E 1 (srpGenericVerifier I' s (witFr p')))
    rw [plain 0 I' s p' hI' hs hp,plain 1 I' s p' hI' hs hp]
    exact srp_const_cells.2.1
  · intro I' s p' b hI' hs ha hp hm hn
    change srpPairSafe (E 0 (srpGenericB (srpGenericVerifier I' s (witFr p')) (witFr b))) (E 1 (srpGenericB (srpGenericVerifier I' s (witFr p')) (witFr b)))
    rw [hB,hB]
    by_cases he : p' = p
    · obtain ⟨rfl,hmb⟩ := hm he
      subst p'
      rw [hidden 0 s hs,hidden 1 s hs,ra _ _ _ ((xp 0 b ha hp).1 hmb),ra _ _ _ ((xp 1 b ha hp).1 hmb)]
      intro w
      refine ⟨rfl,?_,fun _ => rfl,fun _ => rfl,?_,?_⟩ <;> simp only [srpFlat,srpPlus,srp_const_cells.2.2.2,srp_field_laws.2.2.2.1] <;> trivial
    · rw [plain 0 I' s p' hI' hs he,plain 1 I' s p' hI' hs he,ra _ _ _ ((xp 0 b ha hp).2 (hn he)),ra _ _ _ ((xp 1 b ha hp).2 (hn he))]
      exact fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem srp_prefix_protected : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {rg c : srpEntry} (a p n : String), rg ∈ hist → c ∈ hist → rg.1 = rule_Register → c.1 = rule_Client_1 → srpJP rg = witFr p → srpJI rg = witPub n → srpJA c = witFr a → (¬∃ j, srpAppears tr j (srpPwReveal (srpJI rg))) → (¬∃ j, srpAppears tr j (srpVerifierReveal (srpJS rg) (srpJI rg))) → let P := srpProtected a p (srpMasked hist p) (srpPin (witPub n) p (srp_good_ops.1 n).1) (srpH0 (witPub n) p (srp_good_ops.1 n).1); (∀ x y, witEq x y → (P x ↔ P y)) ∧ (∀ f ∈ S, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ f.args, P t) ∧ (∀ e ∈ hist, ∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) := by
  classical
  intro S tr ns hist hj rg c a p n hrg hc hreg hcli hp hi ha hn1 hn2
  simp only
  let I := witPub n
  let gi := (srp_good_ops.1 n).1
  let mask := srpMasked hist p
  let pin := srpPin I p gi
  let h0 := srpH0 I p gi
  let P := srpProtected a p mask pin h0
  obtain ⟨hE,hpair,hpub,hfresh⟩ := srp_protected_basic a p mask pin h0
  obtain ⟨hshare,hver,hB⟩ := srp_protected_protocol_values a p mask I gi
  have ga : frFact (witFr a) ∈ c.2.2 := by rw [← ha]; exact (srp_owned_steps hj hc).2.1 hcli
  have gp : frFact (witFr p) ∈ rg.2.2 := by rw [← hp]; exact (srp_owned_steps hj hrg).1 hreg |>.1
  have uw {e : srpEntry} (he : e ∈ hist) (b : String) (hb : frFact (witFr b) ∈ e.2.2) : (e.1 ≠ rule_Client_1 → b ≠ a) ∧ (e.1 ≠ rule_Register → b ≠ p) := by
    constructor
    · rintro hn rfl; exact hn ((congrArg Prod.fst (srp_journal_role_unique hj he hc hb ga)).trans hcli)
    · rintro hn rfl; exact hn ((congrArg Prod.fst (srp_journal_role_unique hj he hrg hb gp)).trans hreg)
  have rr {e : srpEntry} (he : e ∈ hist) (hr : e.1 = rule_Register) {b : String} (hb : srpJP e = witFr b) : b = p → e = rg := by
    intro h; subst b
    apply srp_journal_role_unique hj he hrg _ gp
    rw [← hb]; exact (srp_owned_steps hj he).1 hr |>.1
  have dn {r s : Rule} (hn : r.name ≠ s.name) : r ≠ s := fun he => hn (congrArg Rule.name he)
  have safeSalt {e : srpEntry} (he : e ∈ hist) (hr : e.1 = rule_Register) : P (srpJSl e) := by
    obtain ⟨b,hb⟩ := ms_isFresh _ (srp_valuation_fresh (srp_journal_entry_info hj e he).2.1 "s")
    change srpJSl e = witFr b at hb
    have hu : frFact (witFr b) ∈ e.2.2 := by rw [← hb]; exact (srp_owned_steps hj he).1 hr |>.2
    rw [hb]
    apply hfresh b ((uw he b hu).1 (by rw [hr]; exact dn (by decide))) _ (srp_owned_unmasked hj p b e he (by rw [hr]; exact dn (by decide)) hu)
    intro h; subst b
    have hEq := srp_journal_role_unique hj he hrg hu gp
    subst e
    exact srp_register_distinct hj hrg hreg (hp.trans hb.symm)
  have hashPair (x u v : Term) (gx : srpGood x) (gu : srpGood u) (gv : srpGood v) : P (witHash (witPair x (witPair u v))) := by
    have h := (srp_protect_stable_hashes a p mask I gi).2
    have h₀ : srpProtectEval a p mask pin h0 0 (witHash (witPair x (witPair u v))) = _ := h 0 x u v gx gu gv
    have h₁ : srpProtectEval a p mask pin h0 1 (witHash (witPair x (witPair u v))) = _ := h 1 x u v gx gu gv
    unfold P srpProtected
    rw [h₀,h₁]
    exact fun _ => ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have hR : ∀ e ∈ hist, (∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) → ∀ f ∈ e.1.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t := by
    intro e he pre
    obtain ⟨hr,hσ,_⟩ := srp_journal_entry_info hj e he
    have g (v : String) := srp_good_valuation hσ v .msg (by decide)
    have gpub (v : String) := srp_good_valuation hσ v .pub (by decide)
    have gf (v : String) := srp_good_valuation hσ v .fresh (by decide)
    have gG := (srp_good_ops.1 "g").1
    have pubs : ∀ v, P (srpV e.2.1 v .pub) := by
      intro v; obtain ⟨s,hs⟩ := srp_valuation_public hσ v
      change srpV e.2.1 v .pub = witPub s at hs
      exact hs.symm ▸ hpub s
    have getp {r : srpEntry} (hr' : r ∈ hist) : ∃ b, srpJP r = witFr b := ms_isFresh _ (srp_valuation_fresh (srp_journal_entry_info hj r hr').2.1 "pw")
    have regg {r : srpEntry} (hr' : r ∈ hist) : srpGood (srpJI r) ∧ srpGood (srpJSl r) := ⟨srp_good_valuation (srp_journal_entry_info hj r hr').2.1 "I" .pub (by decide),srp_good_valuation (srp_journal_entry_info hj r hr').2.1 "s" .fresh (by decide)⟩
    have org := srp_reg_from_use hj he
    rcases hr with hr|hr
    · apply srp_out_rule_forms P hr
      · intro hr
        obtain ⟨r,hm,hr',heq⟩ := org.1 hr
        obtain ⟨b,hb⟩ := getp hm
        have hnp : b ≠ p := fun h => srp_no_early_reg_reveal hj hn1 hn2 he |>.1 hr ((rr hm hr' hb h) ▸ heq)
        have hu : frFact (witFr b) ∈ r.2.2 := by rw [← hb]; exact (srp_owned_steps hj hm).1 hr' |>.1
        have hps := hfresh b ((uw hm b hu).1 (by rw [hr']; exact dn (by decide))) hnp (srp_owned_unmasked hj p b r hm (by rw [hr']; exact dn (by decide)) hu)
        have hEq : witEq (srpV e.2.1 "pw") (srpJP r) := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp heq.2).2).2).1
        exact (hE hEq).mpr (hb ▸ hps)
      · intro hr
        obtain ⟨r,hm,hr',heq⟩ := org.2.1 hr
        obtain ⟨b,hb⟩ := getp hm
        have hnp : b ≠ p := fun h => srp_no_early_reg_reveal hj hn1 hn2 he |>.2 hr ((rr hm hr' hb h) ▸ heq)
        have hh : witEq (srpV e.2.1 "s") (srpJSl r) ∧ witEq (srpV e.2.1 "v") (srpJVer r) := by
          have h := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp heq.2).2).2
          simpa only [TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using h
        apply (hpair _ _).mpr
        refine ⟨(hE hh.1).mpr (safeSalt hm hr'),(hE hh.2).mpr ?_⟩
        unfold srpJVer
        rw [hb]; exact hver _ _ b (regg hm).1 (regg hm).2 hnp
      · intro hr
        obtain ⟨b,hb⟩ := ms_isFresh _ (srp_valuation_fresh hσ "a")
        change srpJA e = witFr b at hb
        have hu : frFact (witFr b) ∈ e.2.2 := by rw [← hb]; exact (srp_owned_steps hj he).2.1 hr
        apply (hpair _ _).mpr
        refine ⟨pubs "I",?_⟩
        change P (witPow witG (srpJA e)); rw [hb]
        exact hshare b (or_iff_not_imp_left.mpr (fun h => ⟨h,(uw he b hu).2 (by rw [hr]; exact dn (by decide)),srp_owned_unmasked hj p b e he (by rw [hr]; exact dn (by decide)) hu⟩))
      · intro hr
        obtain ⟨r,hm,hr',heq⟩ := org.2.2.1 hr
        obtain ⟨b,hb⟩ := ms_isFresh _ (srp_valuation_fresh hσ "b")
        obtain ⟨d,hd⟩ := getp hm
        change srpJB e = witFr b at hb
        have hu : frFact (witFr b) ∈ e.2.2 := by rw [← hb]; exact (srp_owned_steps hj he).2.2.1 hr
        obtain ⟨hba,hbp⟩ := uw he b hu
        have hh : witEq (srpV e.2.1 "s") (srpJSl r) ∧ witEq (srpV e.2.1 "v") (srpJVer r) := by
          have h := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp heq.2).2).2
          simpa only [TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using h
        have hmask := srp_mask_reg hj he hm hr hr' hb heq (p := p)
        apply (hpair _ _).mpr
        refine ⟨(hE hh.1).mpr (safeSalt hm hr'),?_⟩
        have hC : witEq (srpGenericB (srpV e.2.1 "v") (srpJB e)) (srpGenericB (srpJVer r) (srpJB e)) := by
          have hv := (srp_good_templates.1 _ _ _ (regg hm).1 (regg hm).2 (srp_good_valuation (srp_journal_entry_info hj r hm).2.1 "pw" .fresh (by decide))).2.1
          have hk := (srp_good_ops.2.1 _ (srp_good_ops.2.2 _ _ (srp_good_ops.1 "N").1 gG).1).1
          have hf := srp_template_cong.1 hk hk (g "v") hv (.refl _) hh.2 |>.2.2.1
          have hg (x : Term) (hx : srpGood x) := (srp_good_ops.2.2 _ x hk hx).2.2.1
          have hgb := (srp_good_ops.2.2 _ _ gG (gf "b")).2.2.2.2.2
          exact srp_template_cong.1 (hg _ (g "v")) (hg _ hv) hgb hgb hf (.refl _) |>.2.1
        apply (hE hC).mpr
        unfold srpJVer; rw [hd,hb]
        apply hB _ _ d b (regg hm).1 (regg hm).2 (hba (by rw [hr]; exact dn (by decide))) (hbp (by rw [hr]; exact dn (by decide)))
        · intro h; refine ⟨?_,hmask.mpr (hd.trans (congrArg witFr h))⟩
          exact congrArg srpJI (rr hm hr' hd h) |>.trans hi
        · intro h hs; exact h (Const.fresh.inj (Term.const.inj (hd.symm.trans (hmask.mp hs))))
      · intro hr
        let A := witPow witG (srpJA e)
        let K := srpGenericCK (srpJI e) (srpV e.2.1 "s") (srpV e.2.1 "pw") (srpJA e) (srpV e.2.1 "B")
        apply hashPair (witPub "M1") (srpJI e) (witNest [srpV e.2.1 "s",A,srpV e.2.1 "B"] K) (srp_good_ops.1 "M1").1 (gpub "I")
        apply srp_good_templates.2.2.2.2
        · intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          rcases ht with rfl|rfl|rfl
          · exact g "s"
          · exact (srp_good_ops.2.2 _ _ gG (gf "a")).2.2.2.2.2
          · exact g "B"
        · exact srp_good_templates.2.2.1 _ _ _ _ _ (gpub "I") (g "s") (g "pw") (gf "a") (g "B")
      · intro hr
        have hBw := srp_good_templates.2.1 _ _ (g "v") (gf "b")
        have hK := srp_good_templates.2.2.2.1 _ _ _ _ (g "A") hBw (g "v") (gf "b")
        exact hashPair _ _ _ (g "A") (srp_good_templates_end.1 _ _ _ _ _ (gpub "I") (g "s") (g "A") hBw hK).2 hK
    · apply srp_md_network P hr hσ pre _ hpub (srp_protected_fn a p mask I gi)
      intro hr
      obtain ⟨b,hb⟩ := ms_isFresh _ (srp_valuation_fresh hσ "x.0")
      change srpV e.2.1 "x.0" .fresh = witFr b at hb
      have hu : frFact (witFr b) ∈ e.2.2 := by rw [← hb]; exact (srp_owned_steps hj he).2.2.2 hr
      obtain ⟨hba,hbp⟩ := uw he b hu
      exact hb ▸ hfresh b (hba (by rw [hr]; exact dn (by decide))) (hbp (by rw [hr]; exact dn (by decide))) (srp_owned_unmasked hj p b e he (by rw [hr]; exact dn (by decide)) hu)
  exact ⟨fun _ _ => hE,srp_journal_network hj P hE hR,srp_journal_net_premise hj P hE (srp_journal_net_concs hj P hE hR)⟩

abbrev srpJ (e : srpEntry) (s : String) := srpV e.2.1 s
abbrev srpJCKey (e : srpEntry) := srpGenericCK (srpJI e) (srpJ e "s") (srpJ e "pw") (srpJA e) (srpJ e "B")
abbrev srpJShare (e : srpEntry) := witPow witG (srpJA e)
abbrev srpJCM1 (e : srpEntry) := srpGenericM1 (srpJI e) (srpJ e "s") (srpJShare e) (srpJ e "B") (srpJCKey e)
abbrev srpJReply (e : srpEntry) := witPair (srpJShare e) (witPair (srpJCM1 e) (srpJCKey e))
abbrev srpJSB (e : srpEntry) := srpGenericB (srpJ e "v") (srpJB e)
abbrev srpJSKey (e : srpEntry) := srpGenericSK (srpJ e "A") (srpJSB e) (srpJ e "v") (srpJB e)
abbrev srpJSM1 (e : srpEntry) := srpGenericM1 (srpJI e) (srpJ e "s") (srpJ e "A") (srpJSB e) (srpJSKey e)
abbrev srpJSReply (e : srpEntry) := witPair (srpJ e "A") (witPair (srpJSM1 e) (srpJSKey e))

theorem srp_server_journal_context : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {e : srpEntry}, e ∈ hist → e.1 = rule_Server_2 → ∃ s₁ rg : srpEntry, s₁ ∈ hist ∧ rg ∈ hist ∧ s₁.1 = rule_Server_1 ∧ rg.1 = rule_Register ∧ srpJB e = srpJB s₁ ∧ witEq (srpJ e "v") (srpJVer rg) := by
  intro S tr ns hist hj e he hr
  let p := srpServer1 (.var ⟨"S",.pub⟩) (.var ⟨"I",.pub⟩) (witVar "s") (witVar "v") (witVar "A") (.var ⟨"b",.fresh⟩)
  obtain ⟨s₁,hs₁,g,hg,hpg⟩ := srp_journal_premise_named hj he p (by rw [hr]; simp [p,rule_Server_2,srpServer1,witVar,Multiset.mem_coe]) (by decide)
  have hgn : g.symbol.name = "Server_1" := (congrArg FactSymbol.name hpg.1).symm
  obtain ⟨hrole,hgs⟩ := (srp_role_concs s₁.2.1 (srp_journal_entry_info hj s₁ hs₁).1 hg).2.2.2.2.1 hgn
  rw [hgs] at hpg
  have h : witEq (srpJS e) (srpJS s₁) ∧ witEq (srpJI e) (srpJI s₁) ∧ witEq (srpJ e "s") (srpJ s₁ "s") ∧ witEq (srpJ e "v") (srpJ s₁ "v") ∧ witEq (srpJ e "A") (srpJ s₁ "A") ∧ witEq (srpJB e) (srpJB s₁) := by
    simpa only [p,srpServer1,Fact.subst_args,List.map_cons,List.map_nil,witVar,Term.subst_var,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hpg.2
  obtain ⟨rg,hrg,hreg,hv⟩ := (srp_reg_from_use hj hs₁).2.2.1 hrole
  have hv' : witEq (srpJS s₁) (srpJS rg) ∧ witEq (srpJI s₁) (srpJI rg) ∧ witEq (srpJ s₁ "s") (srpJSl rg) ∧ witEq (srpJ s₁ "v") (srpJVer rg) := by
    simpa only [srpRegV,srpVerifier,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hv.2
  have hb := srp_fresh_eq_inj (srp_valuation_fresh (srp_journal_entry_info hj e he).2.1 "b") (srp_valuation_fresh (srp_journal_entry_info hj s₁ hs₁).2.1 "b") h.2.2.2.2.2
  exact ⟨s₁,rg,hs₁,hrg,hrole,hreg,hb,h.2.2.2.1.trans hv'.2.2.2⟩

theorem srp_client_input_safe : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {e : srpEntry}, e ∈ hist → e.1 = rule_Client_2 → ∀ (P : Term → Prop), (∀ e ∈ hist, ∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) → P (witPair (srpJ e "s") (srpJ e "B")) := by
  intro S tr ns hist hj e he hr P hp
  let f := witIn (witPair (witVar "s") (witVar "B"))
  apply hp e he f (by rw [hr]; simp [f,rule_Client_2,Multiset.mem_coe,witIn,witPair,witVar]) (.inr (.inl rfl))
  simp [f,witIn,witPair,witVar,srpJ,srpV]

theorem srp_accept_origin_good : ∀ {S tr ns j I T k}, witRun S tr ns → srpAppears tr j (srpAccept I T k) → ∃ S₀ ns₀ A m z c inp, witRun S₀ (tr.take j) ns₀ ∧ c ∈ S₀ ∧ inp ∈ S₀ ∧ witEq k z ∧ Fact.EqE thy.equations thy.sig (srpStage I T A m z) c ∧ Fact.EqE thy.equations thy.sig (witIn (srpGenericM2 A m z)) inp ∧ srpGood A ∧ srpGood m ∧ srpGood z := by
  intro S tr ns j I T k hr happ
  obtain ⟨acts,hj,f,hf,hef⟩ := happ
  obtain ⟨S₀,tr₀,ns₀,S₁,ρ,r,σ,h₀,htr,hs,hm,hσ,he,hf'⟩ := srp_run_action_origin hr hj hf
  obtain ⟨g,hg,hefg⟩ := he.2.2.1.mem hf'
  obtain ⟨g₀,hg₀,rfl⟩ := srp_rule_action_origin hg
  have hcomb := hef.trans hefg
  have hn : g₀.symbol.name = "ClientAccept" := (congrArg FactSymbol.name hcomb.1).symm
  have hr3 := (srp_action_rule_cases hm hg₀).1 hn
  subst r
  simp [rule_Client_3, Multiset.mem_coe] at hg₀
  subst g₀
  let i₀ := σ ⟨"I",.pub⟩
  let s₀ := σ ⟨"S",.pub⟩
  let a := σ ⟨"A",.msg⟩
  let m := σ ⟨"M1",.msg⟩
  let z := σ ⟨"K",.msg⟩
  have ht : witEq I i₀ ∧ witEq T s₀ ∧ witEq k z := by
    have hh := hcomb.2
    change List.Forall₂ witEq [I,T,k] [i₀,s₀,z] at hh
    simpa using hh
  obtain ⟨c,hc,hec⟩ := srp_step_match_premise hs he (p := srpStage (.var ⟨"I",.pub⟩) (.var ⟨"S",.pub⟩) (witVar "A") (witVar "M1") (witVar "K")) (by simp [rule_Client_3, Multiset.mem_coe,witVar,srpStage])
  obtain ⟨inp,hi,hei⟩ := srp_step_match_premise hs he (p := witIn (srpGenericM2 (witVar "A") (witVar "M1") (witVar "K"))) (by simp [rule_Client_3, Multiset.mem_coe, witIn,witHash,witPair,witVar,srpGenericM2])
  refine ⟨S₀,ns₀,a,m,z,c,inp,htr ▸ h₀,hc,hi,ht.2.2,?_,hei,srp_good_valuation hσ "A" .msg (by decide),srp_good_valuation hσ "M1" .msg (by decide),srp_good_valuation hσ "K" .msg (by decide)⟩
  apply Fact.EqE.trans (g := srpStage i₀ s₀ a m z) _ hec
  exact ⟨rfl,.cons ht.1 (.cons ht.2.1 (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil))))⟩

theorem srp_client_journal_context : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {I T A m z : Term} {c : Fact}, c ∈ S → Fact.EqE thy.equations thy.sig (srpStage I T A m z) c → ∃ e c₁ rg : srpEntry, e ∈ hist ∧ c₁ ∈ hist ∧ rg ∈ hist ∧ e.1 = rule_Client_2 ∧ c₁.1 = rule_Client_1 ∧ rg.1 = rule_Register ∧ witEq I (srpJI rg) ∧ witEq T (srpJS rg) ∧ witEq (srpJI e) (srpJI rg) ∧ witEq (srpJ e "pw") (srpJP rg) ∧ srpJA e = srpJA c₁ ∧ witEq A (srpJShare e) ∧ witEq m (srpJCM1 e) ∧ witEq z (srpJCKey e) := by
  intro S tr ns hist hj I T A m z c hc heq
  obtain ⟨e,he,f,hf,hce⟩ := srp_journal_state_origin_named hj hc heq (by simp [srpStage])
  have hn : f.symbol.name = "Client_2" := (congrArg FactSymbol.name hce.1).symm
  obtain ⟨hre,hfe⟩ := (srp_role_concs e.2.1 (srp_journal_entry_info hj e he).1 hf).2.2.2.1 hn
  rw [hfe] at hce
  have h₂ : witEq I (srpJI e) ∧ witEq T (srpJS e) ∧ witEq A (srpJShare e) ∧ witEq m (srpJCM1 e) ∧ witEq z (srpJCKey e) := by
    simpa only [srpStage,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hce.2
  let p := srpClient1 (.var ⟨"I",.pub⟩) (.var ⟨"S",.pub⟩) (witVar "pw") (.var ⟨"a",.fresh⟩)
  obtain ⟨c₁,hc₁,g,hg,hpg⟩ := srp_journal_premise_named hj he p (by rw [hre]; simp [p,rule_Client_2,srpClient1,witVar,Multiset.mem_coe]) (by simp [p,srpClient1])
  have hgn : g.symbol.name = "Client_1" := (congrArg FactSymbol.name hpg.1).symm
  obtain ⟨hrc₁,hgc₁⟩ := (srp_role_concs c₁.2.1 (srp_journal_entry_info hj c₁ hc₁).1 hg).2.2.1 hgn
  rw [hgc₁] at hpg
  have h₁ : witEq (srpJI e) (srpJI c₁) ∧ witEq (srpJS e) (srpJS c₁) ∧ witEq (srpJ e "pw") (srpJ c₁ "pw") ∧ witEq (srpJA e) (srpJA c₁) := by
    simpa only [p,srpClient1,Fact.subst_args,List.map_cons,List.map_nil,witVar,Term.subst_var,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hpg.2
  obtain ⟨rg,hrg,hreg,hrge⟩ := (srp_reg_from_use hj hc₁).2.2.2 hrc₁
  have h₀ : witEq (srpJI c₁) (srpJI rg) ∧ witEq (srpJS c₁) (srpJS rg) ∧ witEq (srpJ c₁ "pw") (srpJP rg) := by
    simpa only [srpRegP,srpPassword,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hrge.2
  have ha := srp_fresh_eq_inj (srp_valuation_fresh (srp_journal_entry_info hj e he).2.1 "a") (srp_valuation_fresh (srp_journal_entry_info hj c₁ hc₁).2.1 "a") h₁.2.2.2
  exact ⟨e,c₁,rg,he,hc₁,hrg,hre,hrc₁,hreg,h₂.1.trans (h₁.1.trans h₀.1),h₂.2.1.trans (h₁.2.1.trans h₀.2.1),h₁.1.trans h₀.1,h₁.2.2.1.trans h₀.2.2,ha,h₂.2.2.1,h₂.2.2.2.1,h₂.2.2.2.2⟩

theorem srp_reply_goods : ∀ {e : srpEntry}, e.2.1.valuation thy.sig → (srpGood (srpJShare e) ∧ srpGood (srpJCM1 e) ∧ srpGood (srpJCKey e) ∧ srpGood (srpJReply e)) ∧ (srpGood (srpJ e "A") ∧ srpGood (srpJSM1 e) ∧ srpGood (srpJSKey e) ∧ srpGood (srpJSReply e)) := by
  intro e hv
  have g (s : String) := srp_good_valuation hv s .msg (by decide)
  have fr (s : String) := srp_good_valuation hv s .fresh (by decide)
  have gi := srp_good_valuation hv "I" .pub (by decide)
  have ga : srpGood (srpJShare e) := (srp_good_ops.2.2 _ _ (srp_good_ops.1 "g").1 (fr "a")).2.2.2.2.2
  have gck : srpGood (srpJCKey e) := srp_good_templates.2.2.1 _ _ _ _ _ gi (g "s") (g "pw") (fr "a") (g "B")
  have gm := (srp_good_templates_end.1 _ _ _ _ _ gi (g "s") ga (g "B") gck).2
  have gb : srpGood (srpJSB e) := srp_good_templates.2.1 _ _ (g "v") (fr "b")
  have gsk : srpGood (srpJSKey e) := srp_good_templates.2.2.2.1 _ _ _ _ (g "A") gb (g "v") (fr "b")
  have gsm := (srp_good_templates_end.1 _ _ _ _ _ gi (g "s") (g "A") gb gsk).2
  exact ⟨⟨ga,gm,gck,(srp_good_templates_end.2 _ _ _ ga gm gck).1⟩,⟨g "A",gsm,gsk,(srp_good_templates_end.2 _ _ _ (g "A") gsm gsk).1⟩⟩

theorem srp_sk_cong : ∀ A A' B v v' b, srpGood A → srpGood A' → srpGood B → srpGood v → srpGood v' → srpGood b → witEq A A' → witEq v v' → witEq (srpGenericSK A B v b) (srpGenericSK A' B v' b) := by
  intro A A' B v v' b gA gA' gB gv gv' gb hA hv
  have p := (srp_good_ops.2.2 _ _ gA gB).1
  have p' := (srp_good_ops.2.2 _ _ gA' gB).1
  have u := (srp_good_ops.2.1 _ p).1
  have u' := (srp_good_ops.2.1 _ p').1
  have hu := (srp_template_cong.2 p p' (srp_template_cong.1 gA gA' gB gB hA (.refl _)).1).1
  have x := (srp_good_ops.2.2 _ _ gv u).2.2.2.2.2
  have x' := (srp_good_ops.2.2 _ _ gv' u').2.2.2.2.2
  have hx := (srp_template_cong.1 gv gv' u u' hv hu).2.2.2.1
  have y := (srp_good_ops.2.2 _ _ gA x).2.2.1
  have y' := (srp_good_ops.2.2 _ _ gA' x').2.2.1
  have hy := (srp_template_cong.1 gA gA' x x' hA hx).2.2.1
  have z := (srp_good_ops.2.2 _ _ y gb).2.2.2.2.2
  have z' := (srp_good_ops.2.2 _ _ y' gb).2.2.2.2.2
  exact (srp_template_cong.2 z z' (srp_template_cong.1 y y' gb gb hy (.refl _)).2.2.2.1).1

theorem srp_mark_arith : ∀ q, (∀ x y, srpMarkSafe q (witPow x y)) ∧ (∀ x y, srpMarkSafe q x → srpMarkSafe q y → srpMarkSafe q (witAdd x y) ∧ srpMarkSafe q (witMul x y)) := by
  intro q
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  intro x y hx hy
  exact ⟨fun w z => congrArg₂ srpFadd (hx w z) (hy w z),fun w z => congrArg₂ srpFmul (hx w z) (hy w z)⟩

theorem srp_ck_cong : ∀ I I' s p p' a B, srpGood I → srpGood I' → srpGood s → srpGood p → srpGood p' → srpGood a → srpGood B → witEq I I' → witEq p p' → witEq (srpGenericCK I s p a B) (srpGenericCK I' s p' a B) := by
  intro I I' s p p' a B gI gI' gs gp gp' ga gB hi hp
  let G (t u : Term) (h : srpGood t) (h' : srpGood u) := srp_good_ops.2.2 t u h h'
  have gpHash : ∀ {t u}, srpGood t → srpGood u → witEq t u → witEq (witHash t) (witHash u) := fun ht hu h => (srp_template_cong.2 ht hu h).1
  have hhg : ∀ {t}, srpGood t → srpGood (witHash t) := fun ht => (srp_good_ops.2.1 _ ht).1
  have hr := (srp_template_cong.1 gI gI' gp gp' hi hp).1
  have hL := hhg (G _ _ gI gp).1
  have hR := hhg (G _ _ gI' gp').1
  have hx := (srp_template_cong.1 gs gs hL hR (.refl _) (gpHash (G _ _ gI gp).1 (G _ _ gI' gp').1 hr)).1
  have gx := hhg (G _ _ gs hL).1
  have gx' := hhg (G _ _ gs hR).1
  have er := gpHash (G _ _ gs hL).1 (G _ _ gs hR).1 hx
  have gg := (srp_good_ops.1 "g").1
  have hpow := (srp_template_cong.1 gg gg gx gx' (.refl _) er).2.2.2.1
  have gv := (G _ _ gg gx).2.2.2.2.2
  have gv' := (G _ _ gg gx').2.2.2.2.2
  have gk := hhg (G _ _ (srp_good_ops.1 "N").1 gg).1
  have hkv := (srp_template_cong.1 gk gk gv gv' (.refl _) hpow).2.2.1
  have gkv := (G _ _ gk gv).2.2.1
  have gkv' := (G _ _ gk gv').2.2.1
  have gn := (srp_good_ops.2.1 _ gkv).2
  have gn' := (srp_good_ops.2.1 _ gkv').2
  have hbase := (srp_template_cong.1 gB gB gn gn' (.refl _) (srp_template_cong.2 gkv gkv' hkv).2).2.1
  have gbase := (G _ _ gB gn).2.1
  have gbase' := (G _ _ gB gn').2.1
  have gU := hhg (G _ _ (G _ _ gg ga).2.2.2.2.2 gB).1
  have hu := (srp_template_cong.1 gU gU gx gx' (.refl _) er).2.2.2.2.2
  have ge := (G _ _ gU gx).2.2.2.2.1
  have ge' := (G _ _ gU gx').2.2.2.2.1
  have he := (srp_template_cong.1 ga ga ge ge' (.refl _) hu).2.2.2.2.1
  have gl := (G _ _ ga ge).2.2.2.1
  have gr := (G _ _ ga ge').2.2.2.1
  exact gpHash (G _ _ gbase gl).2.2.2.2.2 (G _ _ gbase' gr).2.2.2.2.2 (srp_template_cong.1 gbase gbase' gl gr hbase he).2.2.2.1

theorem srp_md_network_with_rule : ∀ (P : Term → Prop) {r : Rule} {σ : Subst}, r ∈ MD.MDRules thy.sig → σ.valuation thy.sig → (∀ f ∈ r.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst σ).args, P t) → (r = MD.fresh → P (srpV σ "x.0" .fresh)) → (∀ n, P (witPub n)) → (∀ F ∈ thy.sig.symbols, r = MD.fn F → (∀ t ∈ (MD.args F.arity).map (Term.subst σ), srpGood t ∧ P t) → P (.app F ((MD.args F.arity).map (Term.subst σ)))) → ∀ f ∈ r.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst σ).args, P t := by
  intro P r σ hr hσ hp hfr hpub hfn f hf hn t ht
  simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
  rcases hr with (rfl|rfl|rfl|rfl) | ⟨F,hF,rfl⟩
  · rcases Multiset.mem_singleton.mp hf with rfl
    change t ∈ [srpV σ "x.0"] at ht
    rcases List.mem_singleton.mp ht with rfl
    exact hp _ (Multiset.mem_singleton_self _) (Or.inr (Or.inr rfl)) _ (by exact List.mem_cons_self)
  · rcases Multiset.mem_singleton.mp hf with rfl
    change t ∈ [srpV σ "x.0"] at ht
    rcases List.mem_singleton.mp ht with rfl
    exact hp _ (Multiset.mem_singleton_self _) (Or.inl rfl) _ (by exact List.mem_cons_self)
  · rcases Multiset.mem_singleton.mp hf with rfl
    change t ∈ [srpV σ "x.0" .fresh] at ht
    rcases List.mem_singleton.mp ht with rfl
    exact hfr rfl
  · rcases Multiset.mem_singleton.mp hf with rfl
    change t ∈ [srpV σ "x.0" .pub] at ht
    rcases List.mem_singleton.mp ht with rfl
    obtain ⟨n,hn⟩ := srp_valuation_public hσ "x.0"
    change P (σ ⟨"x.0",.pub⟩); rw [hn]; exact hpub n
  · rcases Multiset.mem_singleton.mp hf with rfl
    simp only [kFact,Fact.subst_args,List.map_cons,List.map_nil,Term.subst_app'] at ht
    rcases List.mem_singleton.mp ht with rfl
    apply hfn F hF rfl
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    constructor
    · exact srp_good_valuation hσ _ .msg (by decide)
    · have hm : kFact (MD.x i .msg) ∈ (MD.fn F).prems := Multiset.mem_coe.mpr (List.mem_map.mpr ⟨_,hu,rfl⟩)
      exact hp _ hm (Or.inl rfl) _ (by exact List.mem_cons_self)

theorem srp_find_reply : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ (a m k : Term), srpGood a → srpGood m → srpGood k → let A := witPow witG a; let t := witPair A (witPair m k); ∀ (P : Term → Prop), (∀ x y, witEq x y → (P x ↔ P y)) → ¬P t → (∀ e ∈ hist, ∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ u ∈ (f.subst e.2.1).args, P u) → ∀ inp ∈ S, Fact.EqE thy.equations thy.sig (witIn (witHash t)) inp → ∃ e ∈ hist, e.1 = rule_Server_2 ∧ witEq t (srpJSReply e) := by
  classical
  intro S tr ns hist hj a m k ga gm gk
  simp only
  intro P heq hn hp inp hinp he
  let A := witPow witG a
  let t := witPair A (witPair m k)
  have hA : srpGood A := (srp_good_ops.2.2 _ _ (srp_good_ops.1 "g").1 ga).2.2.2.2.2
  have gmK := (srp_good_ops.2.2 _ _ gm gk).1
  have ht : srpGood t := (srp_good_ops.2.2 _ _ hA gmK).1
  let q := srpC t ht
  let Q := srpMarkSafe q
  obtain ⟨hE,hbad,hconst,hpair⟩ := srp_mark_safe_basic q t ht
  obtain ⟨hpow,hop⟩ := srp_mark_arith q
  have hcst : ∀ n, Q (witPub n) := fun n => hconst (.pub n)
  have fresh : ∀ v : Term, v.isFreshName → Q v := by
    intro v hv; obtain ⟨n,rfl⟩ := ms_isFresh v hv; exact hconst (.fresh n)
  by_contra hh
  have hR : ∀ e ∈ hist, (∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, Q t) → ∀ f ∈ e.1.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, Q t := by
    intro e hm pre
    obtain ⟨hr,hσ,_⟩ := srp_journal_entry_info hj e hm
    rcases hr with hr|hr
    · apply srp_out_rule_forms Q hr
      · intro hr
        obtain ⟨r,hrm,hrr,hpp⟩ := (srp_reg_from_use hj hm).1 hr
        have h : witEq (srpJ e "pw") (srpJP r) := by
          have he := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp hpp.2).2).2
          exact (TamarinLib.Forall2.cons_iff _).mp he |>.1
        exact (hE h).mpr (fresh _ (srp_valuation_fresh (srp_journal_entry_info hj r hrm).2.1 "pw"))
      · intro hr
        obtain ⟨r,hrm,hrr,hpp⟩ := (srp_reg_from_use hj hm).2.1 hr
        have h : witEq (srpJ e "s") (srpJSl r) ∧ witEq (srpJ e "v") (srpJVer r) := by
          have hh := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp hpp.2).2).2
          simpa only [TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hh
        exact (hpair _ _).mpr ⟨(hE h.1).mpr (fresh _ (srp_valuation_fresh (srp_journal_entry_info hj r hrm).2.1 "s")),(hE h.2).mpr (hpow _ _)⟩
      · intro hr
        obtain ⟨n,hn⟩ := srp_valuation_public hσ "I"
        have hi : Q (srpJI e) := by change srpJI e = witPub n at hn; rw [hn]; exact hcst n
        exact (hpair _ _).mpr ⟨hi,hpow _ _⟩
      · intro hr
        obtain ⟨r,hrm,hrr,hpp⟩ := (srp_reg_from_use hj hm).2.2.1 hr
        have h : witEq (srpJ e "s") (srpJSl r) ∧ witEq (srpJ e "v") (srpJVer r) := by
          have hh := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp hpp.2).2).2
          simpa only [TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hh
        have hm : Q (witHash (witPair (witPub "N") witG)) := by
          have gx := (srp_good_ops.1 "N").1
          have gy := (srp_good_ops.1 "g").1
          apply (srp_mark_safe_basic q _ (srp_good_ops.2.2 _ _ gx gy).1).2.1.mpr
          exact srp_class_ne_pair gx gy hA gmK (.inr fun hh => srp_arg_struct_ne.1 _ _ _ hh.symm)
        exact (hpair _ _).mpr ⟨(hE h.1).mpr (fresh _ (srp_valuation_fresh (srp_journal_entry_info hj r hrm).2.1 "s")),(hop _ _ ((hop _ _ hm ((hE h.2).mpr (hpow _ _))).2) (hpow _ _)).1⟩
      · intro hr
        have hgs (v : String) := srp_good_valuation hσ v .msg (by decide)
        have gi := srp_good_valuation hσ "I" .pub (by decide)
        obtain ⟨ha,hm,gk,_⟩ := (srp_reply_goods hσ).1
        let u := witNest [srpJI e,srpJ e "s",srpJShare e,srpJ e "B"] (srpJCKey e)
        have gu : srpGood u := srp_good_templates.2.2.2.2 _ _ (by intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx; rcases hx with rfl|rfl|rfl|rfl; exact gi; exact hgs "s"; exact ha; exact hgs "B") gk
        have gx := (srp_good_ops.1 "M1").1
        apply (srp_mark_safe_basic q (witPair (witPub "M1") u) (srp_good_ops.2.2 _ _ gx gu).1).2.1.mpr
        exact srp_class_ne_pair gx gu hA gmK (.inl fun hh => srp_pow_pub_ne _ _ _ hh.symm)
      · intro hr
        have gd := (srp_reply_goods hσ).2.2.2.2
        change Q (witHash (srpJSReply e))
        apply (srp_mark_safe_basic q _ gd).2.1.mpr
        intro h
        exact hh ⟨e,hm,hr,(Quotient.exact h).symm⟩
    · apply srp_md_network_with_rule Q hr hσ pre (fun _ => fresh _ (srp_valuation_fresh hσ "x.0")) hcst
      intro F hF hFr ht'
      apply srp_mark_safe_fn q F hF _ (by simp [MD.args])
      intro u hu
      obtain ⟨hgu,hqu⟩ := ht' u hu
      refine ⟨hgu,hqu,?_⟩
      intro h
      apply hn
      apply (heq _ _ (Quotient.exact h)).mp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
      have hmem : kFact x ∈ e.1.prems := by
        rw [hFr]
        exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩)
      exact hp e hm (kFact x) hmem (Or.inl rfl) _ (by exact List.mem_cons_self)
  have hInv := srp_journal_network hj Q hE hR
  obtain ⟨v,hv,hv'⟩ := ms_eq_args _ _ he.2 (witHash t) (by exact List.mem_cons_self)
  have hvQ := hInv inp hinp (Or.inr (Or.inl ((congrArg FactSymbol.name he.1).symm))) v hv
  exact hbad.mp ((hE hv').mpr hvQ) rfl

theorem srp_journal_action_origin : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {j acts f}, tr[j]? = some acts → f ∈ acts → ∃ S₀ ns₀ hist₀ S₁ ρ r, ∃ σ : Subst, srpJournal S₀ (tr.take j) ns₀ hist₀ ∧ (∀ e ∈ hist₀, e ∈ hist) ∧ LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ r ∈ thy.protocol ∧ σ.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst σ) ∧ f ∈ ρ.acts := by
  intro S tr ns hist h
  induction h with
  | nil => simp
  | @step S tr ns hist ρ S' r σ acts hj hs ha hr hσ he ih =>
    intro j ac f hget hf
    rw [List.getElem?_append] at hget
    split at hget
    next hlt =>
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      obtain ⟨X,ys,pre,Y,ρ₀,r₀,τ,hpre,hsub,hstep,hm,hτ,heq,hf₀⟩ := ih hget hf
      exact ⟨X,ys,pre,Y,ρ₀,r₀,τ,hpre,fun e hx => List.mem_cons_of_mem _ (hsub e hx),hstep,hm,hτ,heq,hf₀⟩
    next hlt =>
      have hl := (List.getElem?_eq_some_iff.mp hget).1
      simp only [List.length_singleton] at hl
      have hEq : j = tr.length := by omega
      subst j
      simp at hget
      subst ac
      have hfa : f ∈ ρ.acts := by rw [ha]; exact Multiset.mem_coe.mpr hf
      refine ⟨S,ns,hist,S',ρ,r,σ,?_,fun e hx => List.mem_cons_of_mem _ hx,hs,hr,hσ,he,hfa⟩
      simpa using hj
  | @fresh S tr ns hist ρ S' acts x hj hs ha hfx hn ih =>
    obtain ⟨hρ,_,_⟩ := srp_fresh_step_form hs hfx
    rw [hρ] at ha
    have hac : acts = [] := by simpa using ha.symm
    subst acts
    intro j ac f hget hf
    rw [List.getElem?_append] at hget
    split at hget
    next hlt =>
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      exact ih hget hf
    next hlt =>
      have hl := (List.getElem?_eq_some_iff.mp hget).1
      simp only [List.length_singleton] at hl
      have hEq : j = tr.length := by omega
      subst j
      simp at hget
      subst ac
      cases hf

theorem srp_journal_accept_origin : ∀ {S tr ns hist j I T k}, srpJournal S tr ns hist → srpAppears tr j (srpAccept I T k) → ∃ S₀ ns₀ pre A m z c inp, srpJournal S₀ (tr.take j) ns₀ pre ∧ (∀ e ∈ pre, e ∈ hist) ∧ c ∈ S₀ ∧ inp ∈ S₀ ∧ witEq k z ∧ Fact.EqE thy.equations thy.sig (srpStage I T A m z) c ∧ Fact.EqE thy.equations thy.sig (witIn (srpGenericM2 A m z)) inp ∧ srpGood A ∧ srpGood m ∧ srpGood z := by
  intro S tr ns hist j I T k hj happ
  obtain ⟨acts,hpos,f,hf,hef⟩ := happ
  obtain ⟨S₀,ns₀,pre,S₁,ρ,r,σ,h₀,hsub,hs,hm,hσ,he,hf'⟩ := srp_journal_action_origin hj hpos hf
  obtain ⟨g,hg,hefg⟩ := he.2.2.1.mem hf'
  obtain ⟨g₀,hg₀,rfl⟩ := srp_rule_action_origin hg
  have hcomb := hef.trans hefg
  have hn : g₀.symbol.name = "ClientAccept" := (congrArg FactSymbol.name hcomb.1).symm
  have hr3 := (srp_action_rule_cases hm hg₀).1 hn
  subst r
  simp [rule_Client_3, Multiset.mem_coe] at hg₀
  subst g₀
  let i₀ := σ ⟨"I",.pub⟩
  let s₀ := σ ⟨"S",.pub⟩
  let a := σ ⟨"A",.msg⟩
  let m := σ ⟨"M1",.msg⟩
  let z := σ ⟨"K",.msg⟩
  have ht : witEq I i₀ ∧ witEq T s₀ ∧ witEq k z := by
    have hh := hcomb.2
    change List.Forall₂ witEq [I,T,k] [i₀,s₀,z] at hh
    simpa using hh
  obtain ⟨c,hc,hec⟩ := srp_step_match_premise hs he (p := srpStage (.var ⟨"I",.pub⟩) (.var ⟨"S",.pub⟩) (witVar "A") (witVar "M1") (witVar "K")) (by simp [rule_Client_3, Multiset.mem_coe,witVar,srpStage])
  obtain ⟨inp,hi,hei⟩ := srp_step_match_premise hs he (p := witIn (srpGenericM2 (witVar "A") (witVar "M1") (witVar "K"))) (by simp [rule_Client_3, Multiset.mem_coe, witIn,witHash,witPair,witVar,srpGenericM2])
  refine ⟨S₀,ns₀,pre,a,m,z,c,inp,h₀,hsub,hc,hi,ht.2.2,?_,hei,srp_good_valuation hσ "A" .msg (by decide),srp_good_valuation hσ "M1" .msg (by decide),srp_good_valuation hσ "K" .msg (by decide)⟩
  apply Fact.EqE.trans (g := srpStage i₀ s₀ a m z) _ hec
  exact ⟨rfl,.cons ht.1 (.cons ht.2.1 (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) .nil))))⟩

abbrev srvCell := Bool × Bool
abbrev srvPath := List Bool → srvCell
def srvAdd (x y : srvCell) : srvCell := (xor x.1 y.1, xor x.2 y.2)
def srvMul (x y : srvCell) : srvCell := (x.1 && y.1, x.2 && y.2)
def srvEA (x y : srvCell) : srvCell := (true,x.2 || y.2)
def srvEM (x y : srvCell) : srvCell := (true,x.2 && y.2)
def srvPow (x y : srvCell) : srvCell := (!y.2 || x.1,true)
def srvPair (x y : srvPath) : srvPath := fun w => match w with
  | [] => (false,false)
  | true :: u => x u
  | false :: u => y u
def srvDiff (c : Const → srvPath) : Model where
  V := srvPath
  const := c
  fn := fun f xs => match f.name, xs with
    | "pair", [x,y] => srvPair x y
    | "fst", [x] => fun w => x (true :: w)
    | "snd", [x] => fun w => x (false :: w)
    | "gzero", [] => fun _ => (false,false)
    | "gone", [] => fun _ => (true,true)
    | "gadd", [x,y] => fun w => srvAdd (x w) (y w)
    | "gneg", [x] => x
    | "gmul", [x,y] => fun w => srvMul (x w) (y w)
    | "eadd", [x,y] => fun w => srvEA (x w) (y w)
    | "emul", [x,y] => fun w => srvEM (x w) (y w)
    | "pow", [x,y] => fun w => srvPow (x w) (y w)
    | _, _ => fun _ => (true,true)
noncomputable def srvModel (c : Const → srvPath) (h : srpClass → srvPath) : Model where
  V := srpClass × srvPath
  const := fun k => (srpClassOf (srpClassConst k), c k)
  fn := fun f xs => (srpClassFn f (xs.map Prod.fst),
    match f.name, xs with
    | "h", [x] => h x.1
    | _, _ => (srvDiff c).fn f (xs.map Prod.snd))
noncomputable def srvConst (p : String) (mask : String → Prop) (q : Bool) (c : Const) : srvPath := by
  classical
  exact fun _ => match c with
    | .fresh n => if n = p ∨ mask n then (q,q) else (true,true)
    | .pub "g" => (false,true)
    | _ => (true,true)
noncomputable def srvHash (pin h0 target : srpClass) (q : Bool) (x : srpClass) : srvPath := by
  classical
  exact fun _ => if x = pin ∨ srpClassFn ⟨"snd",1⟩ [x] = h0 ∨ x = target then (q,q) else (true,true)
noncomputable def srvEval (p : String) (mask : String → Prop) (pin h0 target : srpClass) (q : Bool) (t : Term) : srvPath :=
  ((srvModel (srvConst p mask q) (srvHash pin h0 target q)).eval (fun _ => (srpClassOf srpDefaultMsg,fun _ => (true,true))) t).2
noncomputable def srvSafe (p : String) (mask : String → Prop) (pin h0 target : srpClass) (t : Term) : Prop := srvEval p mask pin h0 target false t = srvEval p mask pin h0 target true t
def srvCore (A B v b : Term) := witPow (witMul A (witPow v (witHash (witPair A B)))) b
def srvAccept (S I k : Term) : Fact := ⟨⟨"ServerAccept",false,3⟩,[S,I,k]⟩

theorem srv_formula_suffices : (∀ {S tr ns}, witRun S tr ns → thy.Admissible (Trace.ofLists tr) → ∀ I T k i j, srpAppears tr i (srvAccept T I k) → srpAppears tr j (kFact k) → srpBefore tr i (srpPwReveal I) ∨ srpBefore tr i (srpVerifierReveal T I)) → thy.AllTraces lemma_server_key_secrecy := by
  intro hinv n trace hr ha
  obtain ⟨state,tr,ns,runEq,ht⟩ := (Theory.traces_iff_run thy trace).1 hr
  have hn : n = tr.length := by simpa using congrArg List.length ht
  subst n
  have ht' : trace = Trace.ofLists tr := Vector.toList_inj.1 (ht.trans (Trace.ofLists_toList tr).symm)
  subst trace
  intro θ
  change ∀ T : Dom thy.sig .msg, ∀ I : Dom thy.sig .msg, ∀ k : Dom thy.sig .msg, ∀ i : Dom thy.sig .temp, _
  intro T I k i
  let σ := (((θ.upd ⟨"S",.msg⟩ T).upd ⟨"I",.msg⟩ I).upd ⟨"K",.msg⟩ k).upd ⟨"i",.temp⟩ i
  simp only [lemma_server_key_secrecy,Formula.sat] at ⊢
  change (Formula.act (srvAccept (witVar "S") (witVar "I") (witVar "K")) "i").sat _ _ _ σ → ((¬ ∃ j : Dom thy.sig .temp, (Formula.act (kFact (witVar "K")) "j").sat _ _ _ (σ.upd ⟨"j",.temp⟩ j)) ∨ (∃ j : Dom thy.sig .temp, (Formula.act (srpPwReveal (witVar "I")) "j").sat _ _ _ (σ.upd ⟨"j",.temp⟩ j) ∧ (σ.upd ⟨"j",.temp⟩ j).time "j" < (σ.upd ⟨"j",.temp⟩ j).time "i")) ∨ (∃ j : Dom thy.sig .temp, (Formula.act (srpVerifierReveal (witVar "S") (witVar "I")) "j").sat _ _ _ (σ.upd ⟨"j",.temp⟩ j) ∧ (σ.upd ⟨"j",.temp⟩ j).time "j" < (σ.upd ⟨"j",.temp⟩ j).time "i")
  intro hacc
  rw [Formula.sat_act] at hacc
  obtain ⟨ai, htime, hacc⟩ := hacc
  have hac : srpAppears tr ai (srvAccept T.1 I.1 k.1) := by
    simpa [srpAppears,srvAccept,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hacc
  by_cases hz : ∃ j : Dom thy.sig .temp, (Formula.act (kFact (witVar "K")) "j").sat thy.equations thy.sig (Trace.ofLists tr) (σ.upd ⟨"j",.temp⟩ j)
  · obtain ⟨j,hj⟩ := hz
    rw [Formula.sat_act] at hj
    obtain ⟨ki, -, hj⟩ := hj
    have hj' : srpAppears tr ki (kFact k.1) := by
      simpa [srpAppears,kFact,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hj
    have pr := hinv runEq ha I.1 T.1 k.1 ai ki hac hj'
    have prepareTime : ∀ (z : Nat) (hz : z < ai), ∃ d : Dom thy.sig TSort.temp, (σ.upd ⟨"j",.temp⟩ d).1 ⟨"j",.temp⟩ = tp ((z : Rat) + 1) ∧ (σ.upd ⟨"j",.temp⟩ d).time "j" < (σ.upd ⟨"j",.temp⟩ d).time "i" := by
      intro z hz
      let d : Dom thy.sig TSort.temp := ⟨tp ((z : Rat) + 1), ⟨_, rfl⟩, by simp [tp]⟩
      have hjt : (σ.upd ⟨"j",.temp⟩ d).1 ⟨"j",.temp⟩ = tp ((z : Rat) + 1) := by simp [d]
      have hit : (σ.upd ⟨"j",.temp⟩ d).1 ⟨"i",.temp⟩ = tp ((ai : Rat) + 1) := by simpa using htime
      refine ⟨d,hjt,?_⟩
      rw [Valuation.time_of_eq hjt, Valuation.time_of_eq hit]
      exact Rat.add_lt_add_right.2 (Rat.natCast_lt_natCast.2 hz)
    rcases pr with ⟨z,haz,hp⟩|⟨z,haz,hp⟩
    · obtain ⟨d,hdt,hlt⟩ := prepareTime z haz
      refine Or.inl (Or.inr ⟨d,?_,hlt⟩)
      apply (Formula.sat_act _ _ _ _ _ _).2
      refine ⟨z,hdt,?_⟩
      simpa [srpAppears,srpPwReveal,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hp
    · obtain ⟨d,hdt,hlt⟩ := prepareTime z haz
      refine Or.inr ⟨d,?_,hlt⟩
      apply (Formula.sat_act _ _ _ _ _ _).2
      refine ⟨z,hdt,?_⟩
      simpa [srpAppears,srpVerifierReveal,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hp
  · exact Or.inl (Or.inl hz)

theorem srv_action_origin : ∀ {S tr ns hist i I T k}, srpJournal S tr ns hist → srpAppears tr i (srvAccept T I k) → ∃ S₀ ns₀ pre σ st inp, srpJournal S₀ (tr.take i) ns₀ pre ∧ (∀ e ∈ pre, e ∈ hist) ∧ σ.valuation thy.sig ∧ st ∈ S₀ ∧ inp ∈ S₀ ∧ witEq T (srpV σ "S" .pub) ∧ witEq I (srpV σ "I" .pub) ∧ witEq k (srpJSKey (rule_Server_2,σ,0)) ∧ Fact.EqE thy.equations thy.sig (srpServer1 (srpV σ "S" .pub) (srpV σ "I" .pub) (srpV σ "s") (srpV σ "v") (srpV σ "A") (srpV σ "b" .fresh)) st ∧ Fact.EqE thy.equations thy.sig (witIn (srpJSM1 (rule_Server_2,σ,0))) inp := by
  intro S tr ns hist i I T k hj ha
  obtain ⟨acts,hget,f,hf,heq⟩ := ha
  obtain ⟨S₀,ns₀,pre,S₁,ρ,r,σ,hpr,hsub,hst,hr,hσ,hρ,hfa⟩ := srp_journal_action_origin hj hget hf
  obtain ⟨g,hg,hfg⟩ := hρ.2.2.1.mem hfa
  obtain ⟨g₀,hg₀,rfl⟩ := Multiset.mem_map.mp hg
  have hn : g₀.symbol.name = "ServerAccept" := (congrArg FactSymbol.name ((heq.trans hfg).1)).symm
  have hcase : r = rule_Server_2 ∧ g₀.subst σ = srvAccept (srpV σ "S" .pub) (srpV σ "I" .pub) (srpJSKey (rule_Server_2,σ,0)) := by
    rw [Theory.mem_allRules] at hr
    rcases hr with hp|rfl|rfl|rfl|rfl|⟨F,hF,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
       simp [rule_Register,rule_Reveal_password,rule_Reveal_verifier,rule_Client_1,rule_Server_1,rule_Client_2,rule_Server_2,rule_Client_3,Multiset.mem_coe] at hg₀ <;>
       (rcases hg₀ with rfl|rfl <;> first | (simp at hn; done) | exact ⟨rfl,rfl⟩)
    · simp [MD.out] at hg₀
    · simp [MD.inn] at hg₀; subst g₀; simp [kFact] at hn
    · simp [MD.fresh] at hg₀
    · simp [MD.pub] at hg₀
    · simp [MD.fn] at hg₀
  obtain ⟨rfl,hform⟩ := hcase
  have h := heq.trans hfg
  rw [hform] at h
  have hh : witEq T (srpV σ "S" .pub) ∧ witEq I (srpV σ "I" .pub) ∧ witEq k (srpJSKey (rule_Server_2,σ,0)) := by
    simpa only [srvAccept,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using h.2
  have pick (p : Fact) (hp : p ∈ rule_Server_2.prems) : ∃ g ∈ S₀, Fact.EqE thy.equations thy.sig (p.subst σ) g := by
    have hm : p.subst σ ∈ (rule_Server_2.subst σ).prems := Multiset.mem_map.mpr ⟨p,hp,rfl⟩
    obtain ⟨g,hg,he⟩ := hρ.2.1.symm.mem hm
    exact ⟨g,hst.mem_prem hg,he⟩
  let st0 := srpServer1 (.var ⟨"S",.pub⟩) (.var ⟨"I",.pub⟩) (witVar "s") (witVar "v") (witVar "A") (.var ⟨"b",.fresh⟩)
  let in0 := witIn (srpJSM1 (rule_Server_2,(fun v => .var v),0))
  obtain ⟨st,hst',hs⟩ := pick st0 (by decide)
  obtain ⟨inp,hinp,hi⟩ := pick in0 (by decide)
  exact ⟨S₀,ns₀,pre,σ,st,inp,hpr,hsub,hσ,hst',hinp,hh.1,hh.2.1,hh.2.2,hs,hi⟩

theorem srv_model_ok : ∀ c h, (srvModel c h).Satisfies thy.equations := by
  intro c h e he ρ
  have h₁ := srp_class_models_equations e he (fun v => (ρ v).1)
  apply Prod.ext
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> exact h₁
  · clear h₁
    have a : ∀ x y, srvAdd x y = srvAdd y x := by
      rintro ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have b : ∀ x y z, srvAdd (srvAdd x y) z = srvAdd x (srvAdd y z) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
    have d : ∀ x, srvAdd x (false,false) = x := by
      rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
    have n : ∀ x, srvAdd x x = (false,false) := by
      rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
    have m : ∀ x y, srvMul x y = srvMul y x := by
      rintro ⟨a,b⟩ ⟨c,d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have m' : ∀ x y z, srvMul (srvMul x y) z = srvMul x (srvMul y z) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
    have m₁ : ∀ x, srvMul x (true,true) = x := by
      rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
    have md : ∀ x y z, srvMul x (srvAdd y z) = srvAdd (srvMul x y) (srvMul x z) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
    have ea : ∀ x y, srvEA x y = srvEA y x := by
      rintro ⟨a,b⟩ ⟨c,d⟩; cases b <;> cases d <;> rfl
    have ea' : ∀ x y z, srvEA (srvEA x y) z = srvEA x (srvEA y z) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases b <;> cases d <;> cases f <;> rfl
    have em : ∀ x y, srvEM x y = srvEM y x := by
      rintro ⟨a,b⟩ ⟨c,d⟩; cases b <;> cases d <;> rfl
    have em' : ∀ x y z, srvEM (srvEM x y) z = srvEM x (srvEM y z) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases b <;> cases d <;> cases f <;> rfl
    have ed : ∀ x y z, srvEM x (srvEA y z) = srvEA (srvEM x y) (srvEM x z) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases b <;> cases d <;> cases f <;> rfl
    have pa : ∀ x y z, srvPow x (srvEA y z) = srvMul (srvPow x y) (srvPow x z) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases a <;> cases d <;> cases f <;> rfl
    have pm : ∀ x y z, srvPow (srvPow x y) z = srvPow x (srvEM y z) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases a <;> cases d <;> cases f <;> rfl
    have pd : ∀ x y z, srvPow (srvMul x y) z = srvMul (srvPow x z) (srvPow y z) := by
      rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩; cases a <;> cases c <;> cases f <;> rfl
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;>
      funext w <;> first | rfl | exact a _ _ | exact b _ _ _ | exact d _ | exact n _ | exact m _ _ | exact m' _ _ _ | exact m₁ _ | exact md _ _ _ | exact ea _ _ | exact ea' _ _ _ | exact em _ _ | exact em' _ _ _ | exact ed _ _ _ | exact pa _ _ _ | exact pm _ _ _ | exact pd _ _ _

theorem srv_eval_label : ∀ c h (ρ : Var → (srvModel c h).V) (t : Term), ((srvModel c h).eval ρ t).1 = srpClassModel.eval (fun v => (ρ v).1) t := by
  intro c h ρ t
  let L := srvModel c h
  let ρ' : Var → srpClassModel.V := fun v => (ρ v).1
  change (L.eval ρ t).1 = srpClassModel.eval ρ' t
  refine Term.rec (motive_1 := fun t => (L.eval ρ t).1 = srpClassModel.eval ρ' t) (motive_2 := fun ts => (ts.map (L.eval ρ)).map Prod.fst = ts.map (srpClassModel.eval ρ')) ?_ ?_ ?_ ?_ ?_ t
  · intro; rfl
  · intro; rfl
  · intro f ts ih
    exact (congrArg Prod.fst (Model.eval_app L ρ f ts)).trans ((congrArg (srpClassFn f) ih).trans (Model.eval_app srpClassModel ρ' f ts).symm)
  · rfl
  · intro t ts ht hts; exact congrArg₂ List.cons ht hts

theorem srv_context : ∀ {S tr ns hist σ st}, srpJournal S tr ns hist → σ.valuation thy.sig → st ∈ S → let e : srpEntry := (rule_Server_2,σ,0); Fact.EqE thy.equations thy.sig (srpServer1 (srpJS e) (srpJI e) (srpJ e "s") (srpJ e "v") (srpJ e "A") (srpJB e)) st → ∃ s₁ rg, s₁ ∈ hist ∧ rg ∈ hist ∧ s₁.1 = rule_Server_1 ∧ rg.1 = rule_Register ∧ srpJB e = srpJB s₁ ∧ witEq (srpJS e) (srpJS rg) ∧ witEq (srpJI e) (srpJI rg) ∧ witEq (srpJ e "v") (srpJVer rg) ∧ Fact.EqE thy.equations thy.sig (srpVerifier (srpJS s₁) (srpJI s₁) (srpJ s₁ "s") (srpJ s₁ "v")) (srpRegV rg) := by
  intro S tr ns hist σ st hj hσ hm e he
  obtain ⟨s₁,hs₁,g,hg,hpg⟩ := srp_journal_state_origin_named hj hm he (by change "Server_1" ≠ "Fr"; decide)
  have hgn : g.symbol.name = "Server_1" := (congrArg FactSymbol.name hpg.1).symm
  obtain ⟨hrole,hgs⟩ := (srp_role_concs s₁.2.1 (srp_journal_entry_info hj s₁ hs₁).1 hg).2.2.2.2.1 hgn
  rw [hgs] at hpg
  have h : witEq (srpJS e) (srpJS s₁) ∧ witEq (srpJI e) (srpJI s₁) ∧ witEq (srpJ e "s") (srpJ s₁ "s") ∧ witEq (srpJ e "v") (srpJ s₁ "v") ∧ witEq (srpJ e "A") (srpJ s₁ "A") ∧ witEq (srpJB e) (srpJB s₁) := by
    simpa only [srpServer1,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hpg.2
  obtain ⟨rg,hrg,hreg,hv⟩ := (srp_reg_from_use hj hs₁).2.2.1 hrole
  have hv' : witEq (srpJS s₁) (srpJS rg) ∧ witEq (srpJI s₁) (srpJI rg) ∧ witEq (srpJ s₁ "s") (srpJSl rg) ∧ witEq (srpJ s₁ "v") (srpJVer rg) := by
    simpa only [srpRegV,srpVerifier,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hv.2
  have hb := srp_fresh_eq_inj (srp_valuation_fresh hσ "b") (srp_valuation_fresh (srp_journal_entry_info hj s₁ hs₁).2.1 "b") h.2.2.2.2.2
  exact ⟨s₁,rg,hs₁,hrg,hrole,hreg,hb,h.1.trans hv'.1,h.2.1.trans hv'.2.1,h.2.2.2.1.trans hv'.2.2.2,hv⟩

theorem srv_alg_ne : (∀ x y z u, ¬ witEq (witPair x y) (witPow z u)) ∧ (∀ I s p b (c : Const), ¬ witEq (srpGenericB (srpGenericVerifier I s p) b) (.const c)) ∧ (∀ I s p b x, ¬ witEq (srpGenericB (srpGenericVerifier I s p) b) (witHash x)) := by
  refine ⟨?_,?_,?_⟩
  · intro x y z u h
    have e := congrFun (Model.eval_sound wit_alg_ok (fun _ _ => 1) h) []
    change (0:Int) = 1 at e; omega
  · intro I s p b c h
    have e := congrFun (Model.eval_sound wit_alg_ok (fun _ _ => 1) h) []
    change (2:Int) = 1 at e; omega
  · intro I s p b x h
    have e := congrFun (Model.eval_sound wit_alg_ok (fun _ _ => 1) h) []
    change (2:Int) = 1 at e; omega

theorem srv_core_good : ∀ {A B v b}, srpGood A → srpGood B → srpGood v → srpGood b → srpGood (srvCore A B v b) := by
  intro A B v b ha hB hv hb
  have hu := (srp_good_ops.2.1 _ (srp_good_ops.2.2 _ _ ha hB).1).1
  have h := (srp_good_ops.2.2 _ _ hv hu).2.2.2.2.2
  have h' := (srp_good_ops.2.2 _ _ ha h).2.2.1
  exact (srp_good_ops.2.2 _ _ h' hb).2.2.2.2.2

theorem srv_safe_basic : ∀ p mask pin h0 target, let P := srvSafe p mask pin h0 target; (∀ {x y}, witEq x y → (P x ↔ P y)) ∧ (∀ x y, P (witPair x y) ↔ P x ∧ P y) ∧ (∀ n, P (witPub n)) ∧ (∀ n, n ≠ p → ¬mask n → P (witFr n)) := by
  classical
  intro p mask pin h0 target
  simp only
  constructor
  · intro x y he
    unfold srvSafe
    have h (q : Bool) : srvEval p mask pin h0 target q x = srvEval p mask pin h0 target q y := congrArg Prod.snd (Model.eval_sound (srv_model_ok _ _) _ he)
    rw [h false,h true]
  refine ⟨?_,?_,?_⟩
  · intro x y
    change srvPair _ _ = srvPair _ _ ↔ _
    constructor
    · intro he; exact ⟨funext fun w => congrFun he (true::w),funext fun w => congrFun he (false::w)⟩
    · rintro ⟨hx,hy⟩; exact congrArg₂ srvPair hx hy
  · intro n
    change srvConst p mask false (.pub n) = srvConst p mask true (.pub n)
    unfold srvConst
    funext w
    split <;> first | rfl | contradiction
  · intro n hn hm
    change (fun _ : List Bool => if n = p ∨ mask n then (false,false) else (true,true)) = (fun _ => if n = p ∨ mask n then (true,true) else (true,true))
    simp [hn,hm]

theorem srv_eval_hash : ∀ p mask pin h0 target q x (hx : srpGood x), srvEval p mask pin h0 target q (witHash x) = srvHash pin h0 target q (srpC x hx) := by
  intro p mask pin h0 target q x hx
  let c := srvConst p mask q
  let h := srvHash pin h0 target q
  let ρ : Var → (srvModel c h).V := fun _ => (srpClassOf srpDefaultMsg,fun _ => (true,true))
  change h ((srvModel c h).eval ρ x).1 = _
  exact congrArg h ((srv_eval_label c h ρ x).trans (srp_class_ground_eval (fun _ => srpClassOf srpDefaultMsg) x hx.1 hx.2))

theorem srv_label_snd : ∀ t (ht : srpGood t), ∃ hs : srpGood (.app ⟨"snd",1⟩ [t]), srpC (.app ⟨"snd",1⟩ [t]) hs = srpClassFn ⟨"snd",1⟩ [srpC t ht] := by
  intro t ht
  have hws : srpGood (.app ⟨"snd",1⟩ [t]) := by
    refine ⟨⟨rfl,?_⟩,by simp [ht.2]⟩
    rw [Term.wellSorted_app]
    exact ⟨by simp [thy],rfl,by intro u hu; rcases List.mem_singleton.mp hu with rfl; exact ht.1⟩
  let δ : Var → srpClassModel.V := fun _ => srpClassOf srpDefaultMsg
  have haux := srp_class_ground_eval δ (.app ⟨"snd",1⟩ [t]) hws.1 hws.2
  change srpClassFn ⟨"snd",1⟩ [srpClassModel.eval δ t] = srpC _ hws at haux
  rw [srp_class_ground_eval δ t ht.1 ht.2] at haux
  exact ⟨hws,haux.symm⟩

theorem srv_alg_B_ne : (∀ v b, (∃ I s p, witEq v (srpGenericVerifier I s p)) → ¬ ∃ c : Const, witEq (srpGenericB v b) (.const c)) ∧ (∀ v b, (∃ I s p, witEq v (srpGenericVerifier I s p)) → ∀ x, ¬ witEq (srpGenericB v b) (witHash x)) := by
  have hv0 {v : Term} (h : ∃ I s p, witEq v (srpGenericVerifier I s p)) : witAlg.eval (fun _ _ => 1) v [] = 1 := by
    obtain ⟨I,s,p,he⟩ := h
    exact congrFun (Model.eval_sound wit_alg_ok (fun _ _ => 1) he) []
  constructor
  · rintro v b h ⟨c,he⟩
    have e := congrFun (Model.eval_sound wit_alg_ok (fun _ _ => 1) he) []
    change 1 * witAlg.eval (fun _ _ => 1) v [] + 1 = (1:Int) at e
    rw [hv0 h] at e; omega
  · intro v b h x he
    have e := congrFun (Model.eval_sound wit_alg_ok (fun _ _ => 1) he) []
    change 1 * witAlg.eval (fun _ _ => 1) v [] + 1 = (1:Int) at e
    rw [hv0 h] at e; omega

theorem srv_safe_hash_iff : ∀ p mask pin h0 target t (gt : srpGood t), srvSafe p mask pin h0 target (witHash t) ↔ ¬ (srpC t gt = pin ∨ srpClassFn ⟨"snd",1⟩ [srpC t gt] = h0 ∨ srpC t gt = target) := by
  classical
  intro p mask pin h0 target t gt
  unfold srvSafe
  rw [srv_eval_hash _ _ _ _ _ _ _ gt,srv_eval_hash _ _ _ _ _ _ _ gt]
  unfold srvHash
  split <;> rename_i h
  · exact ⟨fun he => by have hh := congrFun he []; simp at hh,fun hn => (hn h).elim⟩
  · exact ⟨fun _ => h,fun _ => rfl⟩

theorem srv_hash_pair_eval : ∀ p mask I (gi : srpGood I) Z u (gt : srpGood (witPow Z u)), ∀ x y (gx : srpGood x) (gy : srpGood y), ¬ witEq y (witFr p) → ¬ witEq y (witHash (witPair I (witFr p))) → ∀ q, srvEval p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt) q (witHash (witPair x y)) = fun _ => (true,true) := by
  classical
  intro p mask I gi Z u gt x y gx gy hn hh q
  have gp := (srp_good_ops.2.2 _ _ gx gy).1
  rw [srv_eval_hash _ _ _ _ _ _ _ gp]
  unfold srvHash
  rw [(srp_label_pair_class gx gy).2]
  have hp := srp_class_ne_pair gx gy gi (srp_good_ops.1 p).2 (Or.inr hn)
  have h0 : srpC y gy ≠ srpH0 I p gi := fun h => hh (Quotient.exact h)
  have ht : srpC (witPair x y) gp ≠ srpC (witPow Z u) gt := fun h => srv_alg_ne.1 x y Z u (Quotient.exact h)
  simp only [hp,h0,ht,or_self,if_false]

theorem srv_fn_closed : ∀ p mask pin h0 target, let P := srvSafe p mask pin h0 target; (∀ t, srpGood t → P t → P (witHash t)) → ∀ F ∈ thy.sig.symbols, ∀ ts : List Term, F.arity = ts.length → (∀ t ∈ ts, srpGood t ∧ P t) → P (.app F ts) := by
  intro p mask pin h0 target
  simp only
  intro hh F hF ts hlen ht
  let P := srvSafe p mask pin h0 target
  have hp := (srv_safe_basic p mask pin h0 target).2.1
  change P (.app F ts)
  simp only [ms_signature,Set.mem_insert_iff,Set.mem_singleton_iff] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (match ts with | [] => ?_ | [x] => ?_ | [x,y] => ?_ | x::y::z::zs => ?_) <;> try (simp at hlen; done)
  all_goals first
    | exact (hp _ _).mpr ⟨(ht _ (by simp)).2,(ht _ (by simp)).2⟩
    | exact congrArg (fun z : srvPath => fun w => z (true::w)) (ht _ (by simp)).2
    | exact congrArg (fun z : srvPath => fun w => z (false::w)) (ht _ (by simp)).2
    | exact hh _ (ht _ (by simp)).1 (ht _ (by simp)).2
    | exact (ht x (by simp)).2
    | rfl
    | exact congrArg₂ (fun a b : srvPath => fun w => srvAdd (a w) (b w)) (ht x (by simp)).2 (ht y (by simp)).2
    | exact congrArg₂ (fun a b : srvPath => fun w => srvMul (a w) (b w)) (ht x (by simp)).2 (ht y (by simp)).2
    | exact congrArg₂ (fun a b : srvPath => fun w => srvEA (a w) (b w)) (ht x (by simp)).2 (ht y (by simp)).2
    | exact congrArg₂ (fun a b : srvPath => fun w => srvEM (a w) (b w)) (ht x (by simp)).2 (ht y (by simp)).2
    | exact congrArg₂ (fun a b : srvPath => fun w => srvPow (a w) (b w)) (ht x (by simp)).2 (ht y (by simp)).2

theorem srv_B_cong : ∀ {v v' b}, srpGood v → srpGood v' → srpGood b → witEq v v' → witEq (srpGenericB v b) (srpGenericB v' b) := by
  intro v v' b hv hv' hb he
  have gg := (srp_good_ops.1 "g").1
  have hk := (srp_good_ops.2.1 _ (srp_good_ops.2.2 _ _ (srp_good_ops.1 "N").1 gg).1).1
  have hm := (srp_good_ops.2.2 _ _ hk hv).2.2.1
  have hm' := (srp_good_ops.2.2 _ _ hk hv').2.2.1
  have hp := (srp_good_ops.2.2 _ _ gg hb).2.2.2.2.2
  exact (srp_template_cong.1 hm hm' hp hp (srp_template_cong.1 hk hk hv hv' (.refl _) he).2.2.1 (.refl _)).2.1

theorem srv_const_eval : ∀ p mask pin h0 target q, let E := srvEval p mask pin h0 target q; E witG = (fun _ => (false,true)) ∧ (∀ n, n = p ∨ mask n → E (witFr n) = fun _ => (q,q)) ∧ (∀ n, n ≠ p → ¬ mask n → E (witFr n) = fun _ => (true,true)) := by
  classical
  intro p mask pin h0 target q
  simp only
  refine ⟨rfl,?_,?_⟩
  · intro n hn
    change (fun _ : List Bool => if n = p ∨ mask n then (q,q) else (true,true)) = _
    rw [if_pos hn]
  · intro n hn hm
    change (fun _ : List Bool => if n = p ∨ mask n then (q,q) else (true,true)) = _
    simp [hn,hm]

theorem srv_eval_X : ∀ p mask I (gi : srpGood I) Z u (gt : srpGood (witPow Z u)), let pin := srpPin I p gi; let h0 := srpH0 I p gi; let target := srpC (witPow Z u) gt; let E := srvEval p mask pin h0 target; (∀ s, srpGood s → ∀ q, E q (srpGenericX I s (witFr p)) = fun _ => (q,q)) ∧ (∀ I' s p', srpGood I' → srpGood s → p' ≠ p → ∀ q, E q (srpGenericX I' s (witFr p')) = fun _ => (true,true)) := by
  classical
  intro p mask I gi Z u gt
  simp only
  constructor
  · intro s gs q
    have gh := (srp_good_ops.2.1 _ (srp_good_ops.2.2 _ _ gi (srp_good_ops.1 p).2).1).1
    have gp := (srp_good_ops.2.2 _ _ gs gh).1
    unfold srpGenericX
    rw [srv_eval_hash _ _ _ _ _ _ _ gp]
    unfold srvHash
    rw [(srp_label_pair_class gs gh).2]
    simp only [show srpC (witHash (witPair I (witFr p))) gh = srpH0 I p gi from rfl,or_true,true_or,if_true]
  · intro I' s p' gi' gs hp q
    have hp' : ¬ witEq (witFr p') (witFr p) := by
      intro he
      exact hp (Const.fresh.inj (Term.const.inj (srp_fresh_eq_inj (by rfl) (by rfl) he)))
    have gp' := (srp_good_ops.2.2 _ _ gi' (srp_good_ops.1 p').2).1
    have gp := (srp_good_ops.2.2 _ _ gi (srp_good_ops.1 p).2).1
    have gh := (srp_good_ops.2.1 _ gp').1
    apply srv_hash_pair_eval _ _ _ _ _ _ gt _ _ gs gh
    · exact srp_arg_struct_ne.2.2 _ _
    · intro he
      have hi := srp_hash_inj_ground gp'.1 gp.1 gp'.2 gp.2 he
      exact hp' (ms_pair_inj _ _ _ _ gp'.1.2 gp.1.2 hi).2

theorem srv_hash_closed : ∀ p mask I (gi : srpGood I) t (gt : srpGood t), let P := srvSafe p mask (srpPin I p gi) (srpH0 I p gi) (srpC t gt); ¬ P t → ∀ x, srpGood x → P x → P (witHash x) := by
  intro p mask I gi t gt P ht x gx hx
  let pin := srpPin I p gi
  let h0 := srpH0 I p gi
  let target := srpC t gt
  apply (srv_safe_hash_iff _ _ _ _ _ x gx).2
  rintro (h|h|h)
  · have he := Quotient.exact h
    have hP := (srv_safe_basic p mask pin h0 target).1 he |>.mp hx
    have hf := (srv_safe_basic p mask pin h0 target).2.1 I (witFr p) |>.mp hP |>.2
    have hq (q : Bool) := (srv_const_eval p mask pin h0 target q).2.1 p (.inl rfl)
    change srvEval p mask pin h0 target false (witFr p) = srvEval p mask pin h0 target true (witFr p) at hf
    rw [hq false,hq true] at hf
    have hh := congrFun hf []; simp at hh
  · obtain ⟨gs,hs⟩ := srv_label_snd x gx
    have hxs : P (.app ⟨"snd",1⟩ [x]) := congrArg (fun y : srvPath => fun w => y (false::w)) hx
    have hi := (srv_safe_basic p mask pin h0 target).1 (Quotient.exact (hs.trans h)) |>.mp hxs
    have hg := (srp_good_ops.2.2 _ _ gi (srp_good_ops.1 p).2).1
    exact (srv_safe_hash_iff p mask pin h0 target (witPair I (witFr p)) hg).mp hi (.inl rfl)
  · exact ht ((srv_safe_basic p mask pin h0 target).1 (Quotient.exact h) |>.mp hx)

theorem srv_public_values : ∀ p mask I (gi : srpGood I) Z u (gt : srpGood (witPow Z u)), let P := srvSafe p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt); (∀ x y z, srpGood x → srpGood y → srpGood z → P (witHash (witPair x (witPair y z)))) ∧ (∀ b, b ≠ p → ¬mask b → P (witPow witG (witFr b))) := by
  intro p mask I gi Z u gt
  simp only
  constructor
  · intro x y z gx gy gz
    have f := srv_hash_pair_eval p mask I gi Z u gt x (witPair y z) gx (srp_good_ops.2.2 _ _ gy gz).1 (srp_arg_struct_ne.1 _ _ _) (srp_arg_struct_ne.2.1 _ _ _)
    exact (f false).trans (f true).symm
  · intro b hb hm
    let E := srvEval p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt)
    have h (q : Bool) : E q witG = (fun _ => (false,true)) ∧ E q (witFr b) = (fun _ => (true,true)) := by
      have h := srv_const_eval p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt) q
      exact ⟨h.1,h.2.2 b hb hm⟩
    change (fun w => srvPow (E false witG w) (E false (witFr b) w)) = (fun w => srvPow (E true witG w) (E true (witFr b) w))
    rw [(h false).1,(h true).1,(h false).2,(h true).2]

theorem srv_critical : ∀ p mask I (gi : srpGood I) Z u (gt : srpGood (witPow Z u)) A B v s b, srpGood A → srpGood B → srpGood s → srpGood v → witEq v (srpGenericVerifier I s (witFr p)) → B = srpGenericB v (witFr b) → mask b → ¬ srvSafe p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt) (srvCore A B v (witFr b)) := by
  intro p mask I gi Z u gt A B v s b gA gB gs gv hv hB hm
  let pin := srpPin I p gi
  let h0 := srpH0 I p gi
  let t := srpC (witPow Z u) gt
  let E := srvEval p mask pin h0 t
  have h (q : Bool) : E q witG = (fun _ => (false,true)) ∧ E q (witFr b) = (fun _ => (q,q)) := by
    have h := srv_const_eval p mask pin h0 t q
    exact ⟨h.1,h.2.1 b (.inr hm)⟩
  have hX (q : Bool) : E q (srpGenericX I s (witFr p)) = (fun _ => (q,q)) := (srv_eval_X p mask I gi Z u gt).1 s gs q
  have hU : ∀ q, E q (witHash (witPair A B)) = fun _ => (true,true) := by
    apply srv_hash_pair_eval p mask I gi Z u gt A B gA gB
    · rw [hB]; intro he; exact srv_alg_B_ne.1 v _ ⟨I,s,_,hv⟩ ⟨_,he⟩
    · rw [hB]; exact srv_alg_B_ne.2 v _ ⟨I,s,_,hv⟩ _
  have hV (q : Bool) : E q v = fun _ => srvPow (false,true) (q,q) := by
    have he : E q v = E q (srpGenericVerifier I s (witFr p)) := congrArg Prod.snd (Model.eval_sound (srv_model_ok _ _) _ hv)
    rw [he]
    change (fun w => srvPow (E q witG w) (E q (srpGenericX I s (witFr p)) w)) = _
    rw [(h q).1,hX q]
  intro hs
  have he : (fun w => srvPow (srvMul (E false A w) (srvPow (E false v w) (E false (witHash (witPair A B)) w))) (E false (witFr b) w)) = (fun w => srvPow (srvMul (E true A w) (srvPow (E true v w) (E true (witHash (witPair A B)) w))) (E true (witFr b) w)) := hs
  rw [hV false,hV true,hU false,hU true,(h false).2,(h true).2] at he
  have hf := congrArg Prod.fst (congrFun he [])
  simp [srvPow,srvMul] at hf

theorem srv_client_owner : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ e ∈ hist, e.1 = rule_Client_2 → ∃ c ∈ hist, c.1 = rule_Client_1 ∧ srpJA e = srpJA c ∧ frFact (srpJA c) ∈ c.2.2 := by
  intro S tr ns hist hj e he hr
  let p := srpClient1 (.var ⟨"I",.pub⟩) (.var ⟨"S",.pub⟩) (witVar "pw") (.var ⟨"a",.fresh⟩)
  obtain ⟨c,hc,g,hg,hpg⟩ := srp_journal_premise_named hj he p (by rw [hr]; simp [p,rule_Client_2,srpClient1,witVar,Multiset.mem_coe]) (by decide)
  have hgn : g.symbol.name = "Client_1" := (congrArg FactSymbol.name hpg.1).symm
  obtain ⟨hrole,hgs⟩ := (srp_role_concs c.2.1 (srp_journal_entry_info hj c hc).1 hg).2.2.1 hgn
  rw [hgs] at hpg
  have h : witEq (srpJI e) (srpJI c) ∧ witEq (srpJS e) (srpJS c) ∧ witEq (srpJ e "pw") (srpJ c "pw") ∧ witEq (srpJA e) (srpJA c) := by
    simpa only [p,srpClient1,Fact.subst_args,List.map_cons,List.map_nil,witVar,Term.subst_var,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hpg.2
  have hf := srp_fresh_eq_inj (srp_valuation_fresh (srp_journal_entry_info hj e he).2.1 "a") (srp_valuation_fresh (srp_journal_entry_info hj c hc).2.1 "a") h.2.2.2
  exact ⟨c,hc,hrole,hf,(srp_owned_steps hj hc).2.1 hrole⟩

theorem srv_pair_tail : ∀ {x y x' y'}, srpGood x → srpGood y → srpGood x' → srpGood y' → witEq (witPair x y) (witPair x' y') → witEq y y' := by
  intro x y x' y' gx gy gx' gy' h
  exact (ms_pair_inj _ _ _ _ (srp_good_ops.2.2 _ _ gx gy).1.1.2 (srp_good_ops.2.2 _ _ gx' gy').1.1.2 h).2

theorem srv_B_values : ∀ p mask I (gi : srpGood I) Z u (gt : srpGood (witPow Z u)), let P := srvSafe p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt); (∀ I' s d, srpGood I' → srpGood s → d ≠ p → P (srpGenericVerifier I' s (witFr d))) ∧ (∀ I' s d b, srpGood I' → srpGood s → b ≠ p → (d = p → I' = I ∧ mask b) → (d ≠ p → ¬ mask b) → P (srpGenericB (srpGenericVerifier I' s (witFr d)) (witFr b))) := by
  intro p mask I gi Z u gt
  simp only
  let E := srvEval p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt)
  have gG := (srp_good_ops.1 "g").1
  have hg (q : Bool) : E q witG = fun _ => (false,true) := (srv_const_eval p mask _ _ _ q).1
  have hk (q : Bool) : E q (witHash (witPair (witPub "N") witG)) = fun _ => (true,true) := by
    apply srv_hash_pair_eval p mask I gi Z u gt _ _ (srp_good_ops.1 "N").1 gG _ _ q
    · intro he
      have h := congrFun (Model.eval_sound (srp_fresh_mark_ok p) (fun _ _ => 0) he) []
      change (if Const.pub "g" = .fresh p then (1:Int) else 0) = (if Const.fresh p = .fresh p then 1 else 0) at h
      simp at h
    · exact fun h => srp_arg_struct_ne.2.2 _ _ h.symm
  have ver (q : Bool) (I' s d r) (h : E q (srpGenericX I' s (witFr d)) = fun _ => (r,r)) : E q (srpGenericVerifier I' s (witFr d)) = fun _ => srvPow (false,true) (r,r) := by
    change (fun w => srvPow (E q witG w) (E q (srpGenericX I' s (witFr d)) w)) = _
    rw [hg q,h]
  refine ⟨?_,?_⟩
  · intro I' s d gi' gs hn
    have hv (q : Bool) := ver q I' s d true ((srv_eval_X p mask I gi Z u gt).2 I' s d gi' gs hn q)
    exact (hv false).trans (hv true).symm
  · intro I' s d b gi' gs hb hh hn
    have both : ∀ q, ∃ r : Bool, E q (srpGenericVerifier I' s (witFr d)) = (fun _ => srvPow (false,true) (r,r)) ∧ E q (witFr b) = (fun _ => (r,r)) := by
      intro q
      by_cases he : d = p
      · obtain ⟨heI,hm⟩ := hh he
        subst I'; subst d
        exact ⟨q,ver q I s p q ((srv_eval_X p mask I gi Z u gt).1 s gs q),(srv_const_eval p mask _ _ _ q).2.1 b (.inr hm)⟩
      · exact ⟨true,ver q I' s d true ((srv_eval_X p mask I gi Z u gt).2 I' s d gi' gs he q),(srv_const_eval p mask _ _ _ q).2.2 b hb (hn he)⟩
    have h (q : Bool) : E q (srpGenericB (srpGenericVerifier I' s (witFr d)) (witFr b)) = fun _ => (false,false) := by
      obtain ⟨r,hr,hfr⟩ := both q
      change (fun w => srvAdd (srvMul (E q (witHash (witPair (witPub "N") witG)) w) (E q (srpGenericVerifier I' s (witFr d)) w)) (srvPow (E q witG w) (E q (witFr b) w))) = _
      rw [hk q,hr,hfr,hg q]
      cases r <;> rfl
    exact (h false).trans (h true).symm

theorem srv_find_m1 : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ n s A B k, srpGood s → srpGood A → srpGood B → srpGood k → let t := witNest [witPub "M1",witPub n,s,A,B] k; ∀ (P : Term → Prop), (∀ {x y}, witEq x y → (P x ↔ P y)) → ¬ P t → (∀ e ∈ hist, ∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ u ∈ (f.subst e.2.1).args, P u) → ∀ inp ∈ S, Fact.EqE thy.equations thy.sig (witIn (witHash t)) inp → ∃ e ∈ hist, e.1 = rule_Client_2 ∧ witEq t (witNest [witPub "M1",srpJI e,srpJ e "s",srpJShare e,srpJ e "B"] (srpJCKey e)) := by
  classical
  intro S tr ns hist hj n s A B k gs gA gB gk t P heq hn hp inp hinp he
  let I := witPub n
  have gi := (srp_good_ops.1 n).1
  have gf := (srp_good_ops.1 "M1").1
  have gN := (srp_good_ops.1 "N").1
  have gG := (srp_good_ops.1 "g").1
  have pair := fun {x y} hx hy => (srp_good_ops.2.2 x y hx hy).1
  let tail := witNest [s,A,B] k
  have gtail : srpGood tail := pair gs (pair gA (pair gB gk))
  have ht : srpGood t := pair gf (pair gi gtail)
  let q := srpC t ht
  let Q := srpMarkSafe q
  obtain ⟨hE,hbad,hconst,hpair⟩ := srp_mark_safe_basic q t ht
  obtain ⟨hpow,hop⟩ := srp_mark_arith q
  have hcst : ∀ n, Q (witPub n) := fun n => hconst (.pub n)
  have fresh : ∀ v : Term, v.isFreshName → Q v := by
    intro v hv; obtain ⟨n,rfl⟩ := ms_isFresh v hv; exact hconst (.fresh n)
  by_contra hh
  have hR : ∀ e ∈ hist, (∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, Q t) → ∀ f ∈ e.1.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, Q t := by
    intro e hm pre
    obtain ⟨hr,hσ,_⟩ := srp_journal_entry_info hj e hm
    have g (x : String) := srp_good_valuation hσ x .msg (by decide)
    have gip := srp_good_valuation hσ "I" .pub (by decide)
    rcases hr with hr|hr
    · apply srp_out_rule_forms Q hr
      · intro hr
        obtain ⟨r,hrm,hrr,hpp⟩ := (srp_reg_from_use hj hm).1 hr
        have h : witEq (srpJ e "pw") (srpJP r) := by
          have he := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp hpp.2).2).2
          exact (TamarinLib.Forall2.cons_iff _).mp he |>.1
        exact (hE h).mpr (fresh _ (srp_valuation_fresh (srp_journal_entry_info hj r hrm).2.1 "pw"))
      · intro hr
        obtain ⟨r,hrm,hrr,hpp⟩ := (srp_reg_from_use hj hm).2.1 hr
        have h : witEq (srpJ e "s") (srpJSl r) ∧ witEq (srpJ e "v") (srpJVer r) := by
          have h := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp hpp.2).2).2
          simpa only [TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using h
        exact (hpair _ _).mpr ⟨(hE h.1).mpr (fresh _ (srp_valuation_fresh (srp_journal_entry_info hj r hrm).2.1 "s")),(hE h.2).mpr (hpow _ _)⟩
      · intro hr
        obtain ⟨n,hn⟩ := srp_valuation_public hσ "I"
        have hi : Q (srpJI e) := by change srpJI e = witPub n at hn; rw [hn]; exact hcst n
        exact (hpair _ _).mpr ⟨hi,hpow _ _⟩
      · intro hr
        obtain ⟨r,hrm,hrr,hpp⟩ := (srp_reg_from_use hj hm).2.2.1 hr
        have h : witEq (srpJ e "s") (srpJSl r) ∧ witEq (srpJ e "v") (srpJVer r) := by
          have h := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp hpp.2).2).2
          simpa only [TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using h
        have hm : Q (witHash (witPair (witPub "N") witG)) := by
          apply (srp_mark_safe_basic q _ (pair gN gG)).2.1.mpr
          exact srp_class_ne_pair gN gG gf (pair gi gtail) (.inr fun hh => srp_arg_struct_ne.1 _ _ _ hh.symm)
        exact (hpair _ _).mpr ⟨(hE h.1).mpr (fresh _ (srp_valuation_fresh (srp_journal_entry_info hj r hrm).2.1 "s")),(hop _ _ ((hop _ _ hm ((hE h.2).mpr (hpow _ _))).2) (hpow _ _)).1⟩
      · intro hr
        obtain ⟨ga,gm,gk',_⟩ := (srp_reply_goods hσ).1
        have gt' := (srp_good_templates_end.1 _ _ _ _ _ gip (g "s") ga (g "B") gk').1
        apply (srp_mark_safe_basic q _ gt').2.1.mpr
        intro h
        exact hh ⟨e,hm,hr,(Quotient.exact h).symm⟩
      · intro hr
        obtain ⟨ga,gm,gk',gr⟩ := (srp_reply_goods hσ).2
        change Q (witHash (srpJSReply e))
        apply (srp_mark_safe_basic q _ gr).2.1.mpr
        intro h
        have he := Quotient.exact h
        have hc := ms_pair_inj _ _ _ _ gr.1.2 ht.1.2 he
        have hc' := ms_pair_inj _ _ _ _ (pair gm gk').1.2 (pair gi gtail).1.2 hc.2
        exact srp_arg_struct_ne.2.2 _ (.pub n) hc'.1
    · apply srp_md_network_with_rule Q hr hσ pre (fun _ => fresh _ (srp_valuation_fresh hσ "x.0")) hcst
      intro F hF hFr ht'
      apply srp_mark_safe_fn q F hF _ (by simp [MD.args])
      intro x hx
      obtain ⟨gx,hx'⟩ := ht' x hx
      have hpx := hp e hm (kFact (Classical.choose (List.mem_map.mp hx))) (by rw [hFr]; exact Multiset.mem_coe.mpr (List.mem_map.mpr ⟨_,(Classical.choose_spec (List.mem_map.mp hx)).1,rfl⟩)) (.inl rfl)
      have eqx := (Classical.choose_spec (List.mem_map.mp hx)).2
      have hxP : P x := hpx x (by simp [kFact,eqx])
      exact ⟨gx,hx',fun e => hn ((heq (Quotient.exact e)).mp hxP)⟩
  have hstate := srp_journal_network hj Q hE hR
  have hin : Q (witHash t) := by
    obtain ⟨x,hx,hxe⟩ := ms_eq_args _ _ he.2 (witHash t) (by simp [witIn])
    have hx' : inp.symbol.name = "In" := (congrArg FactSymbol.name he.1).symm
    exact (hE hxe).mpr (hstate inp hinp (.inr (.inl hx')) _ hx)
  exact hbad.mp hin rfl

theorem srv_m1_share : ∀ {I s A B k I' s' A' B' k'}, srpGood I → srpGood s → srpGood A → srpGood B → srpGood k → srpGood I' → srpGood s' → srpGood A' → srpGood B' → srpGood k' → witEq (witNest [witPub "M1",I,s,A,B] k) (witNest [witPub "M1",I',s',A',B'] k') → witEq A A' := by
  intro I s A B k I' s' A' B' k' gi gs ga gb gk gi' gs' ga' gb' gk' he
  have pair := fun {x y} hx hy => (srp_good_ops.2.2 x y hx hy).1
  have gm1 := (srp_good_ops.1 "M1").1
  have u := pair gb gk
  have u' := pair gb' gk'
  have hu := pair ga u
  have hu' := pair ga' u'
  have hs := srv_pair_tail gm1 (pair gi (pair gs hu)) gm1 (pair gi' (pair gs' hu')) he
  have hs' := srv_pair_tail gi (pair gs hu) gi' (pair gs' hu') hs
  have hs'' := srv_pair_tail gs hu gs' hu' hs'
  exact (ms_pair_inj _ _ _ _ hu.1.2 hu'.1.2 hs'').1

theorem srv_prefix : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {rg : srpEntry} (p n : String), rg ∈ hist → rg.1 = rule_Register → srpJP rg = witFr p → srpJI rg = witPub n → (¬∃ j, srpAppears tr j (srpPwReveal (srpJI rg))) → (¬∃ j, srpAppears tr j (srpVerifierReveal (srpJS rg) (srpJI rg))) → ∀ Z u (gt : srpGood (witPow Z u)), let P := srvSafe p (srpMasked hist p) (srpPin (witPub n) p (srp_good_ops.1 n).1) (srpH0 (witPub n) p (srp_good_ops.1 n).1) (srpC (witPow Z u) gt); ¬ P (witPow Z u) → (∀ {x y}, witEq x y → (P x ↔ P y)) ∧ (∀ e ∈ hist, ∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) := by
  classical
  intro S tr ns hist hj rg p n hrg hreg hp hi hn1 hn2 Z u gt P htarget
  let I := witPub n
  let gi := (srp_good_ops.1 n).1
  let mask := srpMasked hist p
  let pin := srpPin I p gi
  let h0 := srpH0 I p gi
  let target := srpC (witPow Z u) gt
  obtain ⟨hE,hpair,hpub,hfresh⟩ := srv_safe_basic p mask pin h0 target
  obtain ⟨hh,hshare⟩ := srv_public_values p mask I gi Z u gt
  obtain ⟨hver,hB⟩ := srv_B_values p mask I gi Z u gt
  have gp : frFact (witFr p) ∈ rg.2.2 := by rw [← hp]; exact (srp_owned_steps hj hrg).1 hreg |>.1
  have rr {e : srpEntry} (he : e ∈ hist) (hb : frFact (witFr p) ∈ e.2.2) : e = rg := srp_journal_role_unique hj he hrg hb gp
  have dn {r s : Rule} (hn : r.name ≠ s.name) : r ≠ s := fun he => hn (congrArg Rule.name he)
  have sf {e : srpEntry} (he : e ∈ hist) (hr : e.1 ≠ rule_Server_1) {b : String} (hb : frFact (witFr b) ∈ e.2.2) (hn : b ≠ p) : P (witFr b) := hfresh b hn (srp_owned_unmasked hj p b e he hr hb)
  have safeSalt {e : srpEntry} (he : e ∈ hist) (hr : e.1 = rule_Register) : P (srpJSl e) := by
    obtain ⟨b,hb⟩ := ms_isFresh _ (srp_valuation_fresh (srp_journal_entry_info hj e he).2.1 "s")
    change srpJSl e = witFr b at hb
    have hu : frFact (witFr b) ∈ e.2.2 := by rw [← hb]; exact (srp_owned_steps hj he).1 hr |>.2
    rw [hb]; apply sf he (by rw [hr]; exact dn (by decide)) hu
    intro h; subst b
    have hEq := rr he hu
    subst e
    exact srp_register_distinct hj hrg hreg (hp.trans hb.symm)
  have hR : ∀ e ∈ hist, (∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) → ∀ f ∈ e.1.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t := by
    intro e he pre
    obtain ⟨hr,hσ,_⟩ := srp_journal_entry_info hj e he
    have g (v : String) := srp_good_valuation hσ v .msg (by decide)
    have gpub (v : String) := srp_good_valuation hσ v .pub (by decide)
    have gf (v : String) := srp_good_valuation hσ v .fresh (by decide)
    have pubs : ∀ v, P (srpV e.2.1 v .pub) := by
      intro v; obtain ⟨s,hs⟩ := srp_valuation_public hσ v
      change srpV e.2.1 v .pub = witPub s at hs
      exact hs.symm ▸ hpub s
    have getp {r : srpEntry} (hr' : r ∈ hist) : ∃ b, srpJP r = witFr b := ms_isFresh _ (srp_valuation_fresh (srp_journal_entry_info hj r hr').2.1 "pw")
    have regg {r : srpEntry} (hr' : r ∈ hist) : srpGood (srpJI r) ∧ srpGood (srpJSl r) := ⟨srp_good_valuation (srp_journal_entry_info hj r hr').2.1 "I" .pub (by decide),srp_good_valuation (srp_journal_entry_info hj r hr').2.1 "s" .fresh (by decide)⟩
    have op {r : srpEntry} (hm : r ∈ hist) (hr' : r.1 = rule_Register) {b : String} (hb : srpJP r = witFr b) : frFact (witFr b) ∈ r.2.2 := by rw [← hb]; exact (srp_owned_steps hj hm).1 hr' |>.1
    have org := srp_reg_from_use hj he
    rcases hr with hr|hr
    · apply srp_out_rule_forms P hr
      · intro hr
        obtain ⟨r,hm,hr',heq⟩ := org.1 hr
        obtain ⟨b,hb⟩ := getp hm
        have hnp : b ≠ p := by
          rintro rfl
          exact srp_no_early_reg_reveal hj hn1 hn2 he |>.1 hr ((rr hm (op hm hr' hb)) ▸ heq)
        have he : witEq (srpJ e "pw") (srpJP r) := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp heq.2).2).2).1
        exact (hE he).mpr (hb ▸ sf hm (by rw [hr']; exact dn (by decide)) (op hm hr' hb) hnp)
      · intro hr
        obtain ⟨r,hm,hr',heq⟩ := org.2.1 hr
        obtain ⟨b,hb⟩ := getp hm
        have hnp : b ≠ p := by
          rintro rfl
          exact srp_no_early_reg_reveal hj hn1 hn2 he |>.2 hr ((rr hm (op hm hr' hb)) ▸ heq)
        have h : witEq (srpJ e "s") (srpJSl r) ∧ witEq (srpJ e "v") (srpJVer r) := by
          have h := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp heq.2).2).2
          simpa only [TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using h
        apply (hpair _ _).mpr
        refine ⟨(hE h.1).mpr (safeSalt hm hr'),(hE h.2).mpr ?_⟩
        unfold srpJVer; rw [hb]
        exact hver _ _ b (regg hm).1 (regg hm).2 hnp
      · intro hr
        obtain ⟨b,hb⟩ := ms_isFresh _ (srp_valuation_fresh hσ "a")
        change srpJA e = witFr b at hb
        have hu : frFact (witFr b) ∈ e.2.2 := by rw [← hb]; exact (srp_owned_steps hj he).2.1 hr
        have hnp : b ≠ p := by
          rintro rfl; exact dn (by decide : rule_Client_1.name ≠ rule_Register.name) (hr.symm.trans ((congrArg Prod.fst (rr he hu)).trans hreg))
        apply (hpair _ _).mpr
        refine ⟨pubs "I",?_⟩
        change P (witPow witG (srpJA e)); rw [hb]
        exact hshare b hnp (srp_owned_unmasked hj p b e he (by rw [hr]; exact dn (by decide)) hu)
      · intro hr
        obtain ⟨r,hm,hr',heq⟩ := org.2.2.1 hr
        obtain ⟨b,hb⟩ := ms_isFresh _ (srp_valuation_fresh hσ "b")
        obtain ⟨d,hd⟩ := getp hm
        change srpJB e = witFr b at hb
        have hu : frFact (witFr b) ∈ e.2.2 := by rw [← hb]; exact (srp_owned_steps hj he).2.2.1 hr
        have hnp : b ≠ p := by
          rintro rfl; exact dn (by decide : rule_Server_1.name ≠ rule_Register.name) (hr.symm.trans ((congrArg Prod.fst (rr he hu)).trans hreg))
        have h : witEq (srpJ e "s") (srpJSl r) ∧ witEq (srpJ e "v") (srpJVer r) := by
          have h := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp heq.2).2).2
          simpa only [TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using h
        have hmask := srp_mask_reg hj he hm hr hr' hb heq (p := p)
        have hv := (srp_good_templates.1 _ _ _ (regg hm).1 (regg hm).2 (srp_good_valuation (srp_journal_entry_info hj r hm).2.1 "pw" .fresh (by decide))).2.1
        apply (hpair _ _).mpr
        refine ⟨(hE h.1).mpr (safeSalt hm hr'),(hE (srv_B_cong (g "v") hv (gf "b") h.2)).mpr ?_⟩
        change P (srpGenericB (srpGenericVerifier (srpJI r) (srpJSl r) (srpJP r)) (srpJB e))
        rw [hd,hb]
        apply hB _ _ d b (regg hm).1 (regg hm).2 hnp
        · rintro rfl
          exact ⟨(congrArg srpJI (rr hm (op hm hr' hd))).trans hi,hmask.mpr hd⟩
        · intro h hs; exact h (Const.fresh.inj (Term.const.inj (hd.symm.trans (hmask.mp hs))))
      · intro hr
        obtain ⟨ga,gm,gk,_⟩ := (srp_reply_goods hσ).1
        apply hh (witPub "M1") (srpJI e) (witNest [srpJ e "s",srpJShare e,srpJ e "B"] (srpJCKey e)) (srp_good_ops.1 "M1").1 (gpub "I")
        apply srp_good_templates.2.2.2.2
        · intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          rcases ht with rfl|rfl|rfl
          · exact g "s"
          · exact ga
          · exact g "B"
        · exact gk
      · intro hr
        obtain ⟨ga,gm,gk,_⟩ := (srp_reply_goods hσ).2
        exact hh _ _ _ ga gm gk
    · apply srp_md_network P hr hσ pre _ hpub (srv_fn_closed p mask pin h0 target (srv_hash_closed p mask I gi _ gt htarget))
      intro hr
      obtain ⟨b,hb⟩ := ms_isFresh _ (srp_valuation_fresh hσ "x.0")
      change srpV e.2.1 "x.0" .fresh = witFr b at hb
      have hu : frFact (witFr b) ∈ e.2.2 := by rw [← hb]; exact (srp_owned_steps hj he).2.2.2 hr
      have hnp : b ≠ p := by
        rintro rfl; exact dn (by decide : MD.fresh.name ≠ rule_Register.name) (hr.symm.trans ((congrArg Prod.fst (rr he hu)).trans hreg))
      exact hb ▸ sf he (by rw [hr]; exact dn (by decide)) hu hnp
  exact ⟨hE,srp_journal_net_premise hj P hE (srp_journal_net_concs hj P hE hR)⟩

abbrev caQuad := Bool × Bool × Bool × Bool
abbrev caCell := caQuad × caQuad
abbrev caPath := List Bool → caCell
def caDiag (x : Bool) : caQuad := (x,x,x,x)
def caUnit : caQuad := (true,false,false,false)
def caBeta : caQuad := (false,true,false,false)
def caXi : caQuad := (false,false,true,false)
def caMap (f : Bool → Bool → Bool) (a b : caQuad) : caQuad := (f a.1 b.1,f a.2.1 b.2.1,f a.2.2.1 b.2.2.1,f a.2.2.2 b.2.2.2)
def caPlus (a b : caCell) : caCell := (caMap xor a.1 b.1, caMap xor a.2 b.2)
def caTimes (a b : caCell) : caCell := (caMap (· && ·) a.1 b.1,caMap (· && ·) a.2 b.2)
def caEM (a b : caQuad) : caQuad := (a.1 && b.1, (a.1 && b.2.1) || (a.2.1 && b.1), (a.1 && b.2.2.1) || (a.2.2.1 && b.1), (a.1 && b.2.2.2) || (a.2.1 && b.2.2.1) || (a.2.2.1 && b.2.1) || (a.2.2.2 && b.1))
def caPow (q : Bool) (a e : caQuad) : caQuad :=
  ((!e.1 || a.1) && (!q || ((!e.2.1 || a.2.1) && (!e.2.2.1 || a.2.2.1) && (!e.2.2.2 || a.2.2.2))),
    (!e.1 || a.2.1) && (!e.2.2.1 || a.2.2.2),
    (!e.1 || a.2.2.1) && (!e.2.1 || a.2.2.2),
    !e.1 || a.2.2.2)
def caDiff (q : Bool) (c : Const → caPath) : Model where
  V := caPath
  const := c
  fn := fun f xs => match f.name,xs with
    | "pair", [x,y] => fun w => match w with | [] => (caDiag false,caDiag false) | true::w => x w | false::w => y w
    | "fst", [x] => fun w => x (true::w)
    | "snd", [x] => fun w => x (false::w)
    | "gzero", [] => fun _ => (caDiag false,caDiag false)
    | "gone", [] => fun _ => (caDiag true,caDiag true)
    | "gadd", [x,y] => fun w => caPlus (x w) (y w)
    | "gneg", [x] => x
    | "gmul", [x,y] => fun w => caTimes (x w) (y w)
    | "eadd", [x,y] => fun w => (caDiag true,caMap (· || ·) (x w).2 (y w).2)
    | "emul", [x,y] => fun w => (caDiag true,caEM (x w).2 (y w).2)
    | "pow", [x,y] => fun w => (caPow q (x w).1 (y w).2,caUnit)
    | _,_ => fun _ => (caDiag true,caUnit)
noncomputable def caModel (q : Bool) (c : Const → caPath) (h : srpClass → caPath) : Model where
  V := srpClass × caPath
  const := fun k => (srpClassOf (srpClassConst k),c k)
  fn := fun f xs => (srpClassFn f (xs.map Prod.fst), match f.name,xs with
    | "h", [x] => h x.1
    | _,_ => (caDiff q c).fn f (xs.map Prod.snd))
noncomputable def caConst (p : String) (mask : String → Prop) (c : Const) : caPath := by
  classical
  exact fun _ => match c with
    | .fresh n => (caDiag true, if n = p then caXi else if mask n then caBeta else caUnit)
    | .pub "g" => ((true,true,true,false),caUnit)
    | _ => (caDiag true,caUnit)
noncomputable def caHash (pin h0 target : srpClass) (x : srpClass) : caPath := by
  classical
  exact fun _ => (caDiag true, if x = pin ∨ srpClassFn ⟨"snd",1⟩ [x] = h0 ∨ x = target then caXi else caUnit)
noncomputable def caEval (p : String) (mask : String → Prop) (pin h0 target : srpClass) (q : Bool) (t : Term) : caPath :=
  ((caModel q (caConst p mask) (caHash pin h0 target)).eval (fun _ => (srpClassOf srpDefaultMsg,fun _ => (caDiag true,caUnit))) t).2
def caBase (x : caQuad) : Prop := x.2.1 = false ∧ x.2.2.1 = false ∧ x.2.2.2 = false
noncomputable def caSafe (p : String) (mask : String → Prop) (pin h0 target : srpClass) (t : Term) : Prop :=
  caEval p mask pin h0 target false t = caEval p mask pin h0 target true t ∧ ∀ w, caBase (caEval p mask pin h0 target false t w).2

theorem ca_model_ok : ∀ q c h, (caModel q c h).Satisfies thy.equations := by
  intro q c h e he ρ
  have h₁ := srp_class_models_equations e he (fun v => (ρ v).1)
  apply Prod.ext
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> exact h₁
  · clear h₁
    have a (x y : caCell) : caPlus x y = caPlus y x := by simp [caPlus,caMap,Bool.xor_comm]
    have b (x y z : caCell) : caPlus (caPlus x y) z = caPlus x (caPlus y z) := by simp [caPlus,caMap,Bool.xor_assoc]
    have d (x : caCell) : caPlus x (caDiag false,caDiag false) = x := by simp [caPlus,caMap,caDiag]
    have n (x : caCell) : caPlus x x = (caDiag false,caDiag false) := by simp [caPlus,caMap,caDiag]
    have m (x y : caCell) : caTimes x y = caTimes y x := by simp [caTimes,caMap,Bool.and_comm]
    have m' (x y z : caCell) : caTimes (caTimes x y) z = caTimes x (caTimes y z) := by simp [caTimes,caMap,Bool.and_assoc]
    have m₁ (x : caCell) : caTimes x (caDiag true,caDiag true) = x := by simp [caTimes,caMap,caDiag]
    have md (x y z : caCell) : caTimes x (caPlus y z) = caPlus (caTimes x y) (caTimes x z) := by simp [caTimes,caPlus,caMap]; grind
    have ea (x y : caQuad) : caMap (· || ·) x y = caMap (· || ·) y x := by simp [caMap,Bool.or_comm]
    have ea' (x y z : caQuad) : caMap (· || ·) (caMap (· || ·) x y) z = caMap (· || ·) x (caMap (· || ·) y z) := by simp [caMap,Bool.or_assoc]
    have em (x y : caQuad) : caEM x y = caEM y x := by simp only [caEM,Prod.mk.injEq]; grind only
    have em' (x y z : caQuad) : caEM (caEM x y) z = caEM x (caEM y z) := by simp only [caEM,Prod.mk.injEq]; constructor <;> grind (splits := 30) only
    have ed (x y z : caQuad) : caEM x (caMap (· || ·) y z) = caMap (· || ·) (caEM x y) (caEM x z) := by simp only [caEM,caMap,Prod.mk.injEq]; constructor <;> grind (splits := 30) only
    have pa (x y z : caQuad) : caPow q x (caMap (· || ·) y z) = caMap (· && ·) (caPow q x y) (caPow q x z) := by simp only [caPow,caMap,Prod.mk.injEq]; constructor <;> grind (splits := 30) only
    have pm (x y z : caQuad) : caPow q (caPow q x y) z = caPow q x (caEM y z) := by simp only [caPow,caEM,Prod.mk.injEq]; constructor <;> grind (splits := 30) only
    have pd (x y z : caQuad) : caPow q (caMap (· && ·) x y) z = caMap (· && ·) (caPow q x z) (caPow q y z) := by simp only [caPow,caMap,Prod.mk.injEq]; constructor <;> grind (splits := 30) only
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> funext w <;> first | rfl | exact a _ _ | exact b _ _ _ | exact d _ | exact n _ | exact m _ _ | exact m' _ _ _ | exact m₁ _ | exact md _ _ _ | exact congrArg (Prod.mk _) (ea _ _) | exact congrArg (Prod.mk _) (ea' _ _ _) | exact congrArg (Prod.mk _) (em _ _) | exact congrArg (Prod.mk _) (em' _ _ _) | exact congrArg (Prod.mk _) (ed _ _ _) | exact congrArg (fun a => (a,caUnit)) (pa _ _ _) | exact congrArg (fun a => (a,caUnit)) (pm _ _ _) | exact congrArg (fun a => (a,caUnit)) (pd _ _ _)

theorem ca_eval_label : ∀ q c h (ρ : Var → (caModel q c h).V) (t : Term), ((caModel q c h).eval ρ t).1 = srpClassModel.eval (fun v => (ρ v).1) t := by
  intro q c h ρ t
  let L := caModel q c h
  let ρ' : Var → srpClassModel.V := fun v => (ρ v).1
  change (L.eval ρ t).1 = srpClassModel.eval ρ' t
  refine Term.rec (motive_1 := fun t => (L.eval ρ t).1 = srpClassModel.eval ρ' t) (motive_2 := fun ts => (ts.map (L.eval ρ)).map Prod.fst = ts.map (srpClassModel.eval ρ')) ?_ ?_ ?_ ?_ ?_ t
  · intro; rfl
  · intro; rfl
  · intro f ts ih
    exact (congrArg Prod.fst (Model.eval_app L ρ f ts)).trans ((congrArg (srpClassFn f) ih).trans (Model.eval_app srpClassModel ρ' f ts).symm)
  · rfl
  · intro t ts ht hts; exact congrArg₂ List.cons ht hts

theorem ca_eval_ops : ∀ p mask pin h0 target q, let E := caEval p mask pin h0 target q; (∀ x y, E (witPow x y) = fun w => (caPow q (E x w).1 (E y w).2,caUnit)) ∧ (∀ x y, E (witAdd x y) = fun w => caPlus (E x w) (E y w)) ∧ (∀ x y, E (witMul x y) = fun w => caTimes (E x w) (E y w)) ∧ E witG = (fun _ => ((true,true,true,false),caUnit)) := by
  intros; exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩

def caConfirm (I S k : Term) : Fact := ⟨⟨"ClientConfirm",false,3⟩,[I,S,k]⟩

theorem ca_formula_suffices : (∀ {S tr ns}, witRun S tr ns → ∀ I T k i, srpAppears tr i (srvAccept T I k) → srpBefore tr i (caConfirm I T k) ∨ srpBefore tr i (srpPwReveal I)) → thy.AllTraces lemma_client_authentication := by
  intro hinv n trace hr ha
  obtain ⟨state,tr,ns,runEq,ht⟩ := (Theory.traces_iff_run thy trace).1 hr
  have hn : n = tr.length := by simpa using congrArg List.length ht
  subst n
  have ht' : trace = Trace.ofLists tr := Vector.toList_inj.1 (ht.trans (Trace.ofLists_toList tr).symm)
  subst trace
  intro θ
  change ∀ T : Dom thy.sig .msg, ∀ I : Dom thy.sig .msg, ∀ k : Dom thy.sig .msg, ∀ i : Dom thy.sig .temp, _
  intro T I k i
  let σ := (((θ.upd ⟨"S",.msg⟩ T).upd ⟨"I",.msg⟩ I).upd ⟨"K",.msg⟩ k).upd ⟨"i",.temp⟩ i
  simp only [lemma_client_authentication,Formula.sat] at ⊢
  change (Formula.act (srvAccept (witVar "S") (witVar "I") (witVar "K")) "i").sat _ _ _ σ → (∃ j : Dom thy.sig .temp, (Formula.act (caConfirm (witVar "I") (witVar "S") (witVar "K")) "j").sat _ _ _ (σ.upd ⟨"j",.temp⟩ j) ∧ (σ.upd ⟨"j",.temp⟩ j).time "j" < (σ.upd ⟨"j",.temp⟩ j).time "i") ∨ (∃ j : Dom thy.sig .temp, (Formula.act (srpPwReveal (witVar "I")) "j").sat _ _ _ (σ.upd ⟨"j",.temp⟩ j) ∧ (σ.upd ⟨"j",.temp⟩ j).time "j" < (σ.upd ⟨"j",.temp⟩ j).time "i")
  intro hacc
  rw [Formula.sat_act] at hacc
  obtain ⟨ai, htime, hacc⟩ := hacc
  have hac : srpAppears tr ai (srvAccept T.1 I.1 k.1) := by
    simpa [srpAppears,srvAccept,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hacc
  have prepareTime : ∀ (z : Nat) (hz : z < ai), ∃ d : Dom thy.sig TSort.temp, (σ.upd ⟨"j",.temp⟩ d).1 ⟨"j",.temp⟩ = tp ((z : Rat) + 1) ∧ (σ.upd ⟨"j",.temp⟩ d).time "j" < (σ.upd ⟨"j",.temp⟩ d).time "i" := by
    intro z hz
    let d : Dom thy.sig TSort.temp := ⟨tp ((z : Rat) + 1), ⟨_, rfl⟩, by simp [tp]⟩
    have hjt : (σ.upd ⟨"j",.temp⟩ d).1 ⟨"j",.temp⟩ = tp ((z : Rat) + 1) := by simp [d]
    have hit : (σ.upd ⟨"j",.temp⟩ d).1 ⟨"i",.temp⟩ = tp ((ai : Rat) + 1) := by simpa using htime
    refine ⟨d,hjt,?_⟩
    rw [Valuation.time_of_eq hjt, Valuation.time_of_eq hit]
    exact Rat.add_lt_add_right.2 (Rat.natCast_lt_natCast.2 hz)
  rcases hinv runEq I.1 T.1 k.1 ai hac with ⟨z,hz,hp⟩|⟨z,hz,hp⟩
  · obtain ⟨d,hdt,hlt⟩ := prepareTime z hz
    refine Or.inl ⟨d,?_,hlt⟩
    apply (Formula.sat_act _ _ _ _ _ _).2
    refine ⟨z,hdt,?_⟩
    simpa [srpAppears,caConfirm,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hp
  · obtain ⟨d,hdt,hlt⟩ := prepareTime z hz
    refine Or.inr ⟨d,?_,hlt⟩
    apply (Formula.sat_act _ _ _ _ _ _).2
    refine ⟨z,hdt,?_⟩
    simpa [srpAppears,srpPwReveal,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hp

theorem ca_safe_basic : ∀ p mask pin h0 target, let P := caSafe p mask pin h0 target; (∀ {x y}, witEq x y → (P x ↔ P y)) ∧ (∀ x y, P (witPair x y) ↔ P x ∧ P y) ∧ (∀ n, P (witPub n)) ∧ (∀ n, n ≠ p → ¬mask n → P (witFr n)) := by
  classical
  intro p mask pin h0 target
  let E := caEval p mask pin h0 target
  have eq {x y} (h : witEq x y) (q : Bool) : E q x = E q y := congrArg Prod.snd (Model.eval_sound (ca_model_ok q _ _) _ h)
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h; change (E false x = E true x ∧ ∀ w, caBase (E false x w).2) ↔ (E false y = E true y ∧ ∀ w, caBase (E false y w).2); rw [eq h false,eq h true]
  · intro x y
    constructor
    · rintro ⟨he,hb⟩
      exact ⟨⟨congrArg (fun z : caPath => fun w => z (true::w)) he,fun w => hb (true::w)⟩,⟨congrArg (fun z : caPath => fun w => z (false::w)) he,fun w => hb (false::w)⟩⟩
    · rintro ⟨⟨hx,hxb⟩,⟨hy,hyb⟩⟩
      constructor
      · funext w; cases w with
        | nil => rfl
        | cons b w => cases b
                      · exact congrFun hy w
                      · exact congrFun hx w
      · intro w; cases w with
        | nil => exact ⟨rfl,rfl,rfl⟩
        | cons b w => cases b
                      · exact hyb w
                      · exact hxb w
  · intro n
    refine ⟨rfl,fun w => ?_⟩
    change caBase (caConst p mask (.pub n) w).2
    by_cases h : n = "g"
    · subst n; exact ⟨rfl,rfl,rfl⟩
    · simp [caConst,caBase,caUnit,h]
  · intro n hn hm
    refine ⟨rfl,fun w => ?_⟩
    change caBase (caConst p mask (.fresh n) w).2
    simp [caConst,caBase,caUnit,hn,hm]

theorem ca_eval_hash : ∀ p mask pin h0 target q x (gx : srpGood x), caEval p mask pin h0 target q (witHash x) = caHash pin h0 target (srpC x gx) := by
  intro p mask pin h0 target q x gx
  let M := caModel q (caConst p mask) (caHash pin h0 target)
  let δ : Var → M.V := fun _ => (srpClassOf srpDefaultMsg,fun _ => (caDiag true,caUnit))
  change caHash pin h0 target (M.eval δ x).1 = _
  exact congrArg (caHash pin h0 target) ((ca_eval_label q _ _ δ x).trans (srp_class_ground_eval (fun _ => srpClassOf srpDefaultMsg) x gx.1 gx.2))

def caTwist (x : caQuad) : caQuad := (x.1,x.1 ^^ x.2.1,x.1 ^^ x.2.2.1,x.1 ^^ x.2.2.2)
def caRingMul (x y : caQuad) : caQuad := caTwist (caMap (· && ·) (caTwist x) (caTwist y))
def caRTimes (a b : caCell) : caCell := (caMap (· && ·) a.1 b.1, caRingMul a.2 b.2)
def caRDiff (q : Bool) (c : Const → caPath) : Model where
  V := caPath
  const := c
  fn := fun f xs => match f.name,xs with
    | "gone", [] => fun _ => (caDiag true,caUnit)
    | "gmul", [x,y] => fun w => caRTimes (x w) (y w)
    | _,_ => (caDiff q c).fn f xs
noncomputable def caRModel (q : Bool) (c : Const → caPath) (h : srpClass → caPath) : Model where
  V := srpClass × caPath
  const := fun k => (srpClassOf (srpClassConst k),c k)
  fn := fun f xs => (srpClassFn f (xs.map Prod.fst), match f.name,xs with
    | "h", [x] => h x.1
    | _,_ => (caRDiff q c).fn f (xs.map Prod.snd))
noncomputable def caREval (p : String) (mask : String → Prop) (pin h0 target : srpClass) (q : Bool) (t : Term) : caPath :=
  ((caRModel q (caConst p mask) (caHash pin h0 target)).eval (fun _ => (srpClassOf srpDefaultMsg,fun _ => (caDiag true,caUnit))) t).2
noncomputable def caRSafe (p : String) (mask : String → Prop) (pin h0 target : srpClass) (t : Term) : Prop :=
  caREval p mask pin h0 target false t = caREval p mask pin h0 target true t ∧ ∀ w, caBase (caREval p mask pin h0 target false t w).2

theorem caR_eval_ops : ∀ p mask pin h0 target q, let E := caREval p mask pin h0 target q; (∀ x y, E (witPow x y) = fun w => (caPow q (E x w).1 (E y w).2,caUnit)) ∧ (∀ x y, E (witAdd x y) = fun w => caPlus (E x w) (E y w)) ∧ (∀ x y, E (witMul x y) = fun w => caRTimes (E x w) (E y w)) ∧ E witG = (fun _ => ((true,true,true,false),caUnit)) := by
  intros; exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩

theorem caR_eval_label : ∀ q c h (ρ : Var → (caRModel q c h).V) (t : Term), ((caRModel q c h).eval ρ t).1 = srpClassModel.eval (fun v => (ρ v).1) t := by
  intro q c h ρ t
  let L := caRModel q c h
  let ρ' : Var → srpClassModel.V := fun v => (ρ v).1
  change (L.eval ρ t).1 = srpClassModel.eval ρ' t
  refine Term.rec (motive_1 := fun t => (L.eval ρ t).1 = srpClassModel.eval ρ' t) (motive_2 := fun ts => (ts.map (L.eval ρ)).map Prod.fst = ts.map (srpClassModel.eval ρ')) ?_ ?_ ?_ ?_ ?_ t
  · intro; rfl
  · intro; rfl
  · intro f ts ih
    exact (congrArg Prod.fst (Model.eval_app L ρ f ts)).trans ((congrArg (srpClassFn f) ih).trans (Model.eval_app srpClassModel ρ' f ts).symm)
  · rfl
  · intro t ts ht hts; exact congrArg₂ List.cons ht hts

theorem caR_eval_hash : ∀ p mask pin h0 target q x (gx : srpGood x), caREval p mask pin h0 target q (witHash x) = caHash pin h0 target (srpC x gx) := by
  intro p mask pin h0 target q x gx
  let M := caRModel q (caConst p mask) (caHash pin h0 target)
  let δ : Var → M.V := fun _ => (srpClassOf srpDefaultMsg,fun _ => (caDiag true,caUnit))
  change caHash pin h0 target (M.eval δ x).1 = _
  exact congrArg (caHash pin h0 target) ((caR_eval_label q _ _ δ x).trans (srp_class_ground_eval (fun _ => srpClassOf srpDefaultMsg) x gx.1 gx.2))

theorem caR_model_ok : ∀ q c h, (caRModel q c h).Satisfies thy.equations := by
  intro q c h e he ρ
  have old := ca_model_ok q c h e he ρ
  have cl := srp_class_models_equations e he (fun v => (ρ v).1)
  have tw (x : caQuad) : caTwist (caTwist x) = x := by simp [caTwist]
  have tx (x y : caQuad) : caTwist (caMap xor x y) = caMap xor (caTwist x) (caTwist y) := by simp [caTwist,caMap]; grind
  have ti : caTwist caUnit = caDiag true := rfl
  have m (x y : caCell) : caRTimes x y = caRTimes y x := by simp [caRTimes,caRingMul,caMap,Bool.and_comm]
  have ma (x y z : caCell) : caRTimes (caRTimes x y) z = caRTimes x (caRTimes y z) := by simp [caRTimes,caRingMul,tw,caMap,Bool.and_assoc]
  have mi (x : caCell) : caRTimes x (caDiag true,caUnit) = x := by simp only [caRTimes,caRingMul,ti]; simp [caMap,caDiag,tw]
  have md (x y z : caCell) : caRTimes x (caPlus y z) = caPlus (caRTimes x y) (caRTimes x z) := by
    have h (a b c : caQuad) : caMap (· && ·) a (caMap xor b c) = caMap xor (caMap (· && ·) a b) (caMap (· && ·) a c) := by simp [caMap]; grind
    simp only [caRTimes,caRingMul,caPlus,tx,h]
  have pw (a b c : caQuad) : caPow q (caMap (· && ·) a b) c = caMap (· && ·) (caPow q a c) (caPow q b c) := by simp only [caPow,caMap,Prod.mk.injEq]; constructor <;> grind (splits := 30) only
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  rcases he with hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh|hh <;> subst e <;> apply Prod.ext <;> first | exact cl | exact congrArg Prod.snd old | (funext w; first | exact m _ _ | exact ma _ _ _ | exact mi _ | exact md _ _ _ | exact congrArg (fun a => (a,caUnit)) (pw _ _ _) | exact congrArg (fun a => (a,caUnit)) ((congrArg (fun f : caPath => (f w).1) (congrArg Prod.snd old))))

theorem caR_hash_pair_eval : ∀ p mask I (gi : srpGood I) Z u (gt : srpGood (witPow Z u)), ∀ x y (gx : srpGood x) (gy : srpGood y), ¬ witEq y (witFr p) → ¬ witEq y (witHash (witPair I (witFr p))) → ∀ q, caREval p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt) q (witHash (witPair x y)) = fun _ => (caDiag true,caUnit) := by
  classical
  intro p mask I gi Z u gt x y gx gy hn hh q
  have gp := (srp_good_ops.2.2 _ _ gx gy).1
  rw [caR_eval_hash _ _ _ _ _ _ _ gp]
  unfold caHash
  rw [(srp_label_pair_class gx gy).2]
  have hp := srp_class_ne_pair gx gy gi (srp_good_ops.1 p).2 (Or.inr hn)
  have h0 : srpC y gy ≠ srpH0 I p gi := fun h => hh (Quotient.exact h)
  have ht : srpC (witPair x y) gp ≠ srpC (witPow Z u) gt := fun h => srv_alg_ne.1 x y Z u (Quotient.exact h)
  simp only [hp,h0,ht,or_self,if_false]

theorem caR_safe_hash_iff : ∀ p mask pin h0 target t (gt : srpGood t), caRSafe p mask pin h0 target (witHash t) ↔ ¬ (srpC t gt = pin ∨ srpClassFn ⟨"snd",1⟩ [srpC t gt] = h0 ∨ srpC t gt = target) := by
  classical
  intro p mask pin h0 target t gt
  unfold caRSafe
  rw [caR_eval_hash _ _ _ _ _ _ _ gt,caR_eval_hash _ _ _ _ _ _ _ gt]
  by_cases h : srpC t gt = pin ∨ srpClassFn ⟨"snd",1⟩ [srpC t gt] = h0 ∨ srpC t gt = target
  · simp [caHash,h,caBase,caXi]
  · simp [caHash,h,caBase,caUnit]

theorem caR_safe_basic : ∀ p mask pin h0 target, let P := caRSafe p mask pin h0 target; (∀ {x y}, witEq x y → (P x ↔ P y)) ∧ (∀ x y, P (witPair x y) ↔ P x ∧ P y) ∧ (∀ n, P (witPub n)) ∧ (∀ n, n ≠ p → ¬mask n → P (witFr n)) := by
  classical
  intro p mask pin h0 target
  let E := caREval p mask pin h0 target
  have eq {x y} (h : witEq x y) (q : Bool) : E q x = E q y := congrArg Prod.snd (Model.eval_sound (caR_model_ok q _ _) _ h)
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h; change (E false x = E true x ∧ ∀ w, caBase (E false x w).2) ↔ (E false y = E true y ∧ ∀ w, caBase (E false y w).2); rw [eq h false,eq h true]
  · intro x y
    constructor
    · rintro ⟨he,hb⟩
      exact ⟨⟨congrArg (fun z : caPath => fun w => z (true::w)) he,fun w => hb (true::w)⟩,⟨congrArg (fun z : caPath => fun w => z (false::w)) he,fun w => hb (false::w)⟩⟩
    · rintro ⟨⟨hx,hxb⟩,⟨hy,hyb⟩⟩
      constructor
      · funext w; cases w with
        | nil => rfl
        | cons b w => cases b
                      · exact congrFun hy w
                      · exact congrFun hx w
      · intro w; cases w with
        | nil => exact ⟨rfl,rfl,rfl⟩
        | cons b w => cases b
                      · exact hyb w
                      · exact hxb w
  · intro n
    refine ⟨rfl,fun w => ?_⟩
    change caBase (caConst p mask (.pub n) w).2
    by_cases h : n = "g"
    · subst n; exact ⟨rfl,rfl,rfl⟩
    · simp [caConst,caBase,caUnit,h]
  · intro n hn hm
    refine ⟨rfl,fun w => ?_⟩
    change caBase (caConst p mask (.fresh n) w).2
    simp [caConst,caBase,caUnit,hn,hm]

theorem caR_hash_closed : ∀ p mask I (gi : srpGood I) t (gt : srpGood t), let P := caRSafe p mask (srpPin I p gi) (srpH0 I p gi) (srpC t gt); ¬ P t → ∀ x, srpGood x → P x → P (witHash x) := by
  classical
  intro p mask I gi t gt P ht x gx hx
  let pin := srpPin I p gi
  let h0 := srpH0 I p gi
  let target := srpC t gt
  apply (caR_safe_hash_iff _ _ _ _ _ x gx).2
  rintro (h|h|h)
  · have he := Quotient.exact h
    have hP := (caR_safe_basic p mask pin h0 target).1 he |>.mp hx
    have hf := (caR_safe_basic p mask pin h0 target).2.1 I (witFr p) |>.mp hP |>.2
    have hb := (hf.2 []).2.1
    change (caConst p mask (.fresh p) []).2.2.2.1 = false at hb
    simp [caConst,caXi] at hb
  · obtain ⟨gs,hs⟩ := srv_label_snd x gx
    have hxs : P (.app ⟨"snd",1⟩ [x]) := ⟨congrArg (fun y : caPath => fun w => y (false::w)) hx.1,fun w => hx.2 (false::w)⟩
    have hi := (caR_safe_basic p mask pin h0 target).1 (Quotient.exact (hs.trans h)) |>.mp hxs
    have hg := (srp_good_ops.2.2 _ _ gi (srp_good_ops.1 p).2).1
    exact (caR_safe_hash_iff p mask pin h0 target (witPair I (witFr p)) hg).mp hi (.inl rfl)
  · exact ht ((caR_safe_basic p mask pin h0 target).1 (Quotient.exact h) |>.mp hx)

theorem caR_X_eval : ∀ p mask I (gi : srpGood I) Z u (gt : srpGood (witPow Z u)), let E := caREval p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt); (∀ s, srpGood s → ∀ q, E q (srpGenericX I s (witFr p)) = fun _ => (caDiag true,caXi)) ∧ (∀ I' s p', srpGood I' → srpGood s → p' ≠ p → ∀ q, E q (srpGenericX I' s (witFr p')) = fun _ => (caDiag true,caUnit)) := by
  classical
  intro p mask I gi Z u gt
  simp only
  constructor
  · intro s gs q
    have gh := (srp_good_ops.2.1 _ (srp_good_ops.2.2 _ _ gi (srp_good_ops.1 p).2).1).1
    have gp := (srp_good_ops.2.2 _ _ gs gh).1
    unfold srpGenericX
    rw [caR_eval_hash _ _ _ _ _ _ _ gp]
    unfold caHash
    rw [(srp_label_pair_class gs gh).2]
    simp only [show srpC (witHash (witPair I (witFr p))) gh = srpH0 I p gi from rfl,or_true,true_or,if_true]
  · intro I' s p' gi' gs hp q
    have hp' : ¬ witEq (witFr p') (witFr p) := by
      intro he
      exact hp (Const.fresh.inj (Term.const.inj (srp_fresh_eq_inj (by rfl) (by rfl) he)))
    have gp' := (srp_good_ops.2.2 _ _ gi' (srp_good_ops.1 p').2).1
    have gp := (srp_good_ops.2.2 _ _ gi (srp_good_ops.1 p).2).1
    have gh := (srp_good_ops.2.1 _ gp').1
    apply caR_hash_pair_eval _ _ _ _ _ _ gt _ _ gs gh
    · exact srp_arg_struct_ne.2.2 _ _
    · intro he
      have hi := srp_hash_inj_ground gp'.1 gp.1 gp'.2 gp.2 he
      exact hp' (ms_pair_inj _ _ _ _ gp'.1.2 gp.1.2 hi).2

theorem caR_fn_closed : ∀ p mask pin h0 target, let P := caRSafe p mask pin h0 target; (∀ t, srpGood t → P t → P (witHash t)) → ∀ F ∈ thy.sig.symbols, ∀ ts : List Term, F.arity = ts.length → (∀ t ∈ ts, srpGood t ∧ P t) → P (.app F ts) := by
  intro p mask pin h0 target P hh F hF ts hlen ht
  have hp := (caR_safe_basic p mask pin h0 target).2.1
  simp only [ms_signature,Set.mem_insert_iff,Set.mem_singleton_iff] at hF
  rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (match ts with | [] => ?_ | [x] => ?_ | [x,y] => ?_ | x::y::z::zs => ?_) <;> try (simp at hlen; done)
  · exact (hp _ _).mpr ⟨(ht _ (by simp)).2,(ht _ (by simp)).2⟩
  · have h := (ht x (by simp)).2
    exact ⟨congrArg (fun z : caPath => fun w => z (true::w)) h.1,fun w => h.2 (true::w)⟩
  · have h := (ht x (by simp)).2
    exact ⟨congrArg (fun z : caPath => fun w => z (false::w)) h.1,fun w => h.2 (false::w)⟩
  · exact hh _ (ht _ (by simp)).1 (ht _ (by simp)).2
  · have hx := (ht x (by simp)).2; have hy := (ht y (by simp)).2
    refine ⟨congrArg₂ (fun a b : caPath => fun w => caPlus (a w) (b w)) hx.1 hy.1,fun w => ?_⟩
    have h1 := hx.2 w; have h2 := hy.2 w
    change caBase (caPlus (caREval p mask pin h0 target false x w) (caREval p mask pin h0 target false y w)).2
    simp_all [caBase,caPlus,caMap]
  · exact (ht x (by simp)).2
  · exact ⟨rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  · have hx := (ht x (by simp)).2; have hy := (ht y (by simp)).2
    refine ⟨congrArg₂ (fun a b : caPath => fun w => caRTimes (a w) (b w)) hx.1 hy.1,fun w => ?_⟩
    have h1 := hx.2 w; have h2 := hy.2 w
    change caBase (caRTimes (caREval p mask pin h0 target false x w) (caREval p mask pin h0 target false y w)).2
    simp_all [caBase,caRTimes,caRingMul,caTwist,caMap]
  · exact ⟨rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩
  · have hx := (ht x (by simp)).2; have hy := (ht y (by simp)).2
    refine ⟨congrArg₂ (fun a b : caPath => fun w => (caDiag true,caMap (· || ·) (a w).2 (b w).2)) hx.1 hy.1,fun w => ?_⟩
    have h1 := hx.2 w; have h2 := hy.2 w
    change caBase (caMap (· || ·) (caREval p mask pin h0 target false x w).2 (caREval p mask pin h0 target false y w).2)
    simp_all [caBase,caMap]
  · have hx := (ht x (by simp)).2; have hy := (ht y (by simp)).2
    refine ⟨congrArg₂ (fun a b : caPath => fun w => (caDiag true,caEM (a w).2 (b w).2)) hx.1 hy.1,fun w => ?_⟩
    have h1 := hx.2 w; have h2 := hy.2 w
    change caBase (caEM (caREval p mask pin h0 target false x w).2 (caREval p mask pin h0 target false y w).2)
    simp_all [caBase,caEM]
  · have hx := (ht x (by simp)).2; have hy := (ht y (by simp)).2
    refine ⟨?_,fun _ => ⟨rfl,rfl,rfl⟩⟩
    funext w
    change (caPow false (caREval p mask pin h0 target false x w).1 (caREval p mask pin h0 target false y w).2, caUnit) = (caPow true (caREval p mask pin h0 target true x w).1 (caREval p mask pin h0 target true y w).2, caUnit)
    rw [← congrFun hx.1 w,← congrFun hy.1 w]
    have h := hy.2 w
    simp_all [caBase,caPow]

theorem caR_safe_wrap : ∀ p mask I (gi : srpGood I) Z u (gt : srpGood (witPow Z u)), let P := caRSafe p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt); (∀ x y z, srpGood x → srpGood y → srpGood z → P (witHash (witPair x (witPair y z)))) ∧ P (witHash (witPair (witPub "N") witG)) := by
  intro p mask I gi Z u gt P
  have ofeq {t : Term} (h : ∀ q, caREval p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt) q t = fun _ => (caDiag true,caUnit)) : P t := by
    refine ⟨(h false).trans (h true).symm,fun w => ?_⟩
    change caBase (caREval p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt) false t w).2
    rw [h false]; exact ⟨rfl,rfl,rfl⟩
  constructor
  · intro x y z gx gy gz
    exact ofeq (caR_hash_pair_eval p mask I gi Z u gt x (witPair y z) gx (srp_good_ops.2.2 _ _ gy gz).1 (srp_arg_struct_ne.1 _ _ _) (srp_arg_struct_ne.2.1 _ _ _))
  · apply ofeq (caR_hash_pair_eval p mask I gi Z u gt (witPub "N") witG (srp_good_ops.1 "N").1 (srp_good_ops.1 "g").1 _ _)
    · intro he
      have hh := congrFun (Model.eval_sound (srp_fresh_mark_ok p) (fun _ _ => 0) he) []
      simpa [witG,witPub,witFr,srpFreshMark] using hh
    · exact fun h => srp_arg_struct_ne.2.2 _ _ h.symm

theorem caR_critical : ∀ p mask I (gi : srpGood I) Z u (gt : srpGood (witPow Z u)) A B v s b, srpGood A → srpGood B → srpGood s → srpGood v → witEq v (srpGenericVerifier I s (witFr p)) → B = srpGenericB v (witFr b) → b ≠ p → mask b → ¬ caRSafe p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt) (srvCore A B v (witFr b)) := by
  classical
  intro p mask I gi Z u gt A B v s b gA gB gs gv hv hB hbp hm
  let E := caREval p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt)
  have pow (q : Bool) (x y : Term) : E q (witPow x y) = fun w => (caPow q (E q x w).1 (E q y w).2,caUnit) := rfl
  have mul (q : Bool) (x y : Term) : E q (witMul x y) = fun w => caRTimes (E q x w) (E q y w) := rfl
  have gen (q : Bool) : E q witG = fun _ => ((true,true,true,false),caUnit) := rfl
  have hb (q : Bool) : E q (witFr b) = fun _ => (caDiag true,caBeta) := by
    change (fun _ : List Bool => (caDiag true,if b = p then caXi else if mask b then caBeta else caUnit)) = _
    rw [if_neg hbp,if_pos hm]
  have hU : ∀ q, E q (witHash (witPair A B)) = fun _ => (caDiag true,caUnit) := by
    apply caR_hash_pair_eval p mask I gi Z u gt A B gA gB
    · rw [hB]; intro he; exact srv_alg_B_ne.1 v _ ⟨I,s,_,hv⟩ ⟨_,he⟩
    · rw [hB]; exact srv_alg_B_ne.2 v _ ⟨I,s,_,hv⟩ _
  have hV (q : Bool) : E q v = fun _ => (caPow q (true,true,true,false) caXi, caUnit) := by
    have he : E q v = E q (srpGenericVerifier I s (witFr p)) := congrArg Prod.snd (Model.eval_sound (caR_model_ok q _ _) _ hv)
    have hx : E q (srpGenericX I s (witFr p)) = fun _ => (caDiag true,caXi) := (caR_X_eval p mask I gi Z u gt).1 s gs q
    rw [he]
    change E q (witPow witG (srpGenericX I s (witFr p))) = _
    rw [pow,gen,hx]
  have main (q : Bool) : E q (srvCore A B v (witFr b)) = fun w => (caPow q (caRTimes (E q A w) (caPow q (caPow q (true,true,true,false) caXi) caUnit,caUnit)).1 caBeta, caUnit) := by
    change E q (witPow (witMul A (witPow v (witHash (witPair A B)))) (witFr b)) = _
    rw [pow,mul,pow,hV q,hU q,hb q]
  intro h
  have he : E false (srvCore A B v (witFr b)) = E true (srvCore A B v (witFr b)) := h.1
  rw [main false,main true] at he
  have hx := congrArg (fun f : caPath => (f []).1.1) he
  simp [caPow,caRTimes,caMap,caBeta,caUnit,caXi] at hx

theorem caR_safe_shares : ∀ p mask pin h0 target, let P := caRSafe p mask pin h0 target; (∀ n, P (witPow witG (witFr n))) ∧ (∀ t, srpGood t → P (witPow witG (witHash t))) := by
  classical
  intro p mask pin h0 target P
  let E := caREval p mask pin h0 target
  have pow (q : Bool) (x y : Term) : E q (witPow x y) = fun w => (caPow q (E q x w).1 (E q y w).2,caUnit) := rfl
  have gen (q : Bool) : E q witG = fun _ => ((true,true,true,false),caUnit) := rfl
  have simple (t : Term) (z : caQuad) (hz : ∀ q, E q t = fun _ => (caDiag true,z)) (h : caPow false (true,true,true,false) z = caPow true (true,true,true,false) z) : P (witPow witG t) := by
    refine ⟨?_,fun _ => ⟨rfl,rfl,rfl⟩⟩
    change E false (witPow witG t) = E true (witPow witG t)
    rw [pow false,pow true,gen false,gen true,hz false,hz true]
    exact congrArg (fun z : caQuad => fun _ : List Bool => (z,caUnit)) h
  constructor
  · intro n
    have h (q : Bool) : E q (witFr n) = fun _ => (caDiag true,if n = p then caXi else if mask n then caBeta else caUnit) := rfl
    by_cases hp : n = p
    · exact simple _ caXi (fun q => by simpa only [hp,if_true] using h q) rfl
    · by_cases hm : mask n
      · exact simple _ caBeta (fun q => by simpa only [hp,hm,if_false,if_true] using h q) rfl
      · exact simple _ caUnit (fun q => by simpa only [hp,hm,if_false] using h q) rfl
  · intro t gt
    have h (q : Bool) : E q (witHash t) = fun _ => (caDiag true,if srpC t gt = pin ∨ srpClassFn ⟨"snd",1⟩ [srpC t gt] = h0 ∨ srpC t gt = target then caXi else caUnit) := caR_eval_hash _ _ _ _ _ _ _ gt
    by_cases hh : srpC t gt = pin ∨ srpClassFn ⟨"snd",1⟩ [srpC t gt] = h0 ∨ srpC t gt = target
    · exact simple _ caXi (fun q => by simpa only [hh,if_true] using h q) rfl
    · exact simple _ caUnit (fun q => by simpa only [hh,if_false] using h q) rfl

theorem ca_client_context : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {e : srpEntry}, e ∈ hist → e.1 = rule_Client_2 → ∃ c₁ rg, c₁ ∈ hist ∧ rg ∈ hist ∧ c₁.1 = rule_Client_1 ∧ rg.1 = rule_Register ∧ witEq (srpJI e) (srpJI rg) ∧ witEq (srpJS e) (srpJS rg) ∧ witEq (srpJ e "pw") (srpJP rg) ∧ srpJA e = srpJA c₁ ∧ frFact (srpJA c₁) ∈ c₁.2.2 := by
  intro S tr ns hist hj e he hre
  let p := srpClient1 (.var ⟨"I",.pub⟩) (.var ⟨"S",.pub⟩) (witVar "pw") (.var ⟨"a",.fresh⟩)
  obtain ⟨c₁,hc₁,g,hg,hpg⟩ := srp_journal_premise_named hj he p (by rw [hre]; simp [p,rule_Client_2,srpClient1,witVar,Multiset.mem_coe]) (by simp [p,srpClient1])
  have hgn : g.symbol.name = "Client_1" := (congrArg FactSymbol.name hpg.1).symm
  obtain ⟨hrc₁,hgc₁⟩ := (srp_role_concs c₁.2.1 (srp_journal_entry_info hj c₁ hc₁).1 hg).2.2.1 hgn
  rw [hgc₁] at hpg
  have h₁ : witEq (srpJI e) (srpJI c₁) ∧ witEq (srpJS e) (srpJS c₁) ∧ witEq (srpJ e "pw") (srpJ c₁ "pw") ∧ witEq (srpJA e) (srpJA c₁) := by
    simpa only [p,srpClient1,Fact.subst_args,List.map_cons,List.map_nil,witVar,Term.subst_var,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hpg.2
  obtain ⟨rg,hrg,hreg,hrge⟩ := (srp_reg_from_use hj hc₁).2.2.2 hrc₁
  have h₀ : witEq (srpJI c₁) (srpJI rg) ∧ witEq (srpJS c₁) (srpJS rg) ∧ witEq (srpJ c₁ "pw") (srpJP rg) := by
    simpa only [srpRegP,srpPassword,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hrge.2
  have ha := srp_fresh_eq_inj (srp_valuation_fresh (srp_journal_entry_info hj e he).2.1 "a") (srp_valuation_fresh (srp_journal_entry_info hj c₁ hc₁).2.1 "a") h₁.2.2.2
  exact ⟨c₁,rg,hc₁,hrg,hrc₁,hreg,h₁.1.trans h₀.1,h₁.2.1.trans h₀.2.1,h₁.2.2.1.trans h₀.2.2,ha,(srp_owned_steps hj hc₁).2.1 hrc₁⟩

theorem ca_m1_match : ∀ {I s A B k I' s' A' B' k'}, srpGood I → srpGood s → srpGood A → srpGood B → srpGood k → srpGood I' → srpGood s' → srpGood A' → srpGood B' → srpGood k' → witEq (witNest [witPub "M1",I,s,A,B] k) (witNest [witPub "M1",I',s',A',B'] k') → witEq I I' ∧ witEq B B' ∧ witEq k k' := by
  intro I s A B k I' s' A' B' k' gi gs ga gb gk gi' gs' ga' gb' gk' he
  have pair := fun {x y} hx hy => (srp_good_ops.2.2 x y hx hy).1
  have gm1 := (srp_good_ops.1 "M1").1
  have u := pair gb gk
  have u' := pair gb' gk'
  have hu := pair ga u
  have hu' := pair ga' u'
  have hs := srv_pair_tail gm1 (pair gi (pair gs hu)) gm1 (pair gi' (pair gs' hu')) he
  have h₁ := ms_pair_inj _ _ _ _ (pair gi (pair gs hu)).1.2 (pair gi' (pair gs' hu')).1.2 hs
  have hs'' := srv_pair_tail gs hu gs' hu' h₁.2
  have hb := srv_pair_tail ga u ga' u' hs''
  exact ⟨h₁.1,(ms_pair_inj _ _ _ _ u.1.2 u'.1.2 hb)⟩

theorem ca_before_confirm : ∀ {S tr ns hist e I T k}, srpJournal S tr ns hist → e ∈ hist → e.1 = rule_Client_2 → witEq I (srpJI e) → witEq T (srpJS e) → witEq k (srpJCKey e) → ∃ j, srpAppears tr j (caConfirm I T k) := by
  intro S tr ns hist e I T k hj he hr hi ht hk
  let f := (⟨⟨"ClientConfirm",false,3⟩,[(.var ⟨"I",.pub⟩),(.var ⟨"S",.pub⟩),((srpGenericCK (.var ⟨"I",.pub⟩) (witVar "s") (witVar "pw") (.var ⟨"a",.fresh⟩) (witVar "B")))]⟩ : Fact)
  obtain ⟨j,acts,hj',g,hg,heq⟩ := srp_journal_entry_action hj e he f (by rw [hr]; apply Multiset.mem_coe.2; exact List.mem_cons_of_mem _ (List.mem_cons_self))
  exact ⟨j,acts,hj',g,hg,(show Fact.EqE thy.equations thy.sig (caConfirm I T k) (f.subst e.2.1) from ⟨rfl,.cons hi (.cons ht (.cons hk .nil))⟩).trans heq⟩

theorem caR_safe_arith : ∀ p mask pin h0 target, let P := caRSafe p mask pin h0 target; (∀ t, srpGood t → P t → P (witHash t)) → (∀ x, srpGood x → P x → P (witNeg x)) ∧ (∀ x y, srpGood x → srpGood y → P x → P y → P (witAdd x y) ∧ P (witMul x y) ∧ P (witPow x y) ∧ P (witEadd x y) ∧ P (witEmul x y)) := by
  intro p mask pin h0 target P hh
  have fn := caR_fn_closed p mask pin h0 target hh
  constructor
  · intro x gx hx
    exact fn ⟨"gneg",1⟩ (by simp [ms_signature]) [x] rfl (by simpa using And.intro gx hx)
  · intro x y gx gy hx hy
    have h (n : String) (hn : (⟨n,2⟩ : FunctionSymbol) ∈ thy.sig.symbols) : P (.app ⟨n,2⟩ [x,y]) := fn _ hn _ rfl (by simpa using And.intro (And.intro gx hx) (And.intro gy hy))
    exact ⟨h "gadd" (by simp [ms_signature]),h "gmul" (by simp [ms_signature]),h "pow" (by simp [ms_signature]),h "eadd" (by simp [ms_signature]),h "emul" (by simp [ms_signature])⟩

def caCCore (X a B : Term) := witPow (witAdd B (witNeg (witMul (witHash (witPair (witPub "N") witG)) (witPow witG X)))) (witEadd a (witEmul (witHash (witPair (witPow witG a) B)) X))

theorem caR_prefix : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {rg s₁ : srpEntry} (p n b : String), rg ∈ hist → s₁ ∈ hist → rg.1 = rule_Register → s₁.1 = rule_Server_1 → srpJP rg = witFr p → srpJI rg = witPub n → srpJB s₁ = witFr b → (¬∃ j, srpAppears tr j (srpPwReveal (srpJI rg))) → ∀ Z u (gt : srpGood (witPow Z u)), let P := caRSafe p (· = b) (srpPin (witPub n) p (srp_good_ops.1 n).1) (srpH0 (witPub n) p (srp_good_ops.1 n).1) (srpC (witPow Z u) gt); ¬ P (witPow Z u) → (∀ {x y}, witEq x y → (P x ↔ P y)) ∧ (∀ e ∈ hist, ∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) := by
  classical
  intro S tr ns hist hj rg s₁ p n b hrg hs₁ hreg hsr hp hi hb hn Z u gt P htarget
  let I := witPub n
  let gi := (srp_good_ops.1 n).1
  let mask : String → Prop := (· = b)
  let pin := srpPin I p gi
  let h0 := srpH0 I p gi
  let target := srpC (witPow Z u) gt
  obtain ⟨hE,hpair,hpub,hfresh⟩ := caR_safe_basic p mask pin h0 target
  obtain ⟨hh,hcoef⟩ := caR_safe_wrap p mask I gi Z u gt
  obtain ⟨hshare,hvpow⟩ := caR_safe_shares p mask pin h0 target
  have hhc := caR_hash_closed p mask I gi _ gt htarget
  have har := (caR_safe_arith p mask pin h0 target hhc).2
  have gp : frFact (witFr p) ∈ rg.2.2 := by rw [← hp]; exact (srp_owned_steps hj hrg).1 hreg |>.1
  have gb : frFact (witFr b) ∈ s₁.2.2 := by rw [← hb]; exact (srp_owned_steps hj hs₁).2.2.1 hsr
  have rp {e : srpEntry} (he : e ∈ hist) (h : frFact (witFr p) ∈ e.2.2) : e = rg := srp_journal_role_unique hj he hrg h gp
  have rb {e : srpEntry} (he : e ∈ hist) (h : frFact (witFr b) ∈ e.2.2) : e = s₁ := srp_journal_role_unique hj he hs₁ h gb
  have dn {r s : Rule} (hn : r.name ≠ s.name) : r ≠ s := fun he => hn (congrArg Rule.name he)
  have safeb {e : srpEntry} (he : e ∈ hist) (hr : e.1 ≠ rule_Server_1) {d} (hd : frFact (witFr d) ∈ e.2.2) : ¬mask d := by
    rintro (rfl : d = b)
    exact hr ((congrArg Prod.fst (rb he hd)).trans hsr)
  have safeSalt {e : srpEntry} (he : e ∈ hist) (hr : e.1 = rule_Register) : P (srpJSl e) := by
    obtain ⟨d,hd⟩ := ms_isFresh _ (srp_valuation_fresh (srp_journal_entry_info hj e he).2.1 "s")
    change srpJSl e = witFr d at hd
    have hu : frFact (witFr d) ∈ e.2.2 := by rw [← hd]; exact (srp_owned_steps hj he).1 hr |>.2
    rw [hd]; apply hfresh d _ (safeb he (by rw [hr]; exact dn (by decide)) hu)
    rintro rfl
    have hEq := rp he hu
    subst e
    exact srp_register_distinct hj hrg hreg (hp.trans hd.symm)
  have ver {e : srpEntry} (he : e ∈ hist) : P (srpJVer e) := by
    let t := witPair (srpJSl e) (witHash (witPair (srpJI e) (srpJP e)))
    have v := (srp_journal_entry_info hj e he).2.1
    have g (n : String) (s : TSort) (hs : s ≠ .temp) := srp_good_valuation v n s hs
    have hp := (srp_good_ops.2.2 _ _ (g "I" .pub (by decide)) (g "pw" .fresh (by decide))).1
    exact hvpow t (srp_good_ops.2.2 _ _ (g "s" .fresh (by decide)) (srp_good_ops.2.1 _ hp).1).1
  have tail {x y s v : Term} {r : srpEntry} (h : Fact.EqE thy.equations thy.sig (srpVerifier x y s v) (srpRegV r)) : witEq s (srpJSl r) ∧ witEq v (srpJVer r) := by
    have h := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp h.2).2).2
    simpa only [TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using h
  have hR : ∀ e ∈ hist, (∀ f ∈ e.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t) → ∀ f ∈ e.1.concs, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ t ∈ (f.subst e.2.1).args, P t := by
    intro e he pre
    obtain ⟨hr,hσ,_⟩ := srp_journal_entry_info hj e he
    have g (v : String) := srp_good_valuation hσ v .msg (by decide)
    have gpub (v : String) := srp_good_valuation hσ v .pub (by decide)
    have gf (v : String) := srp_good_valuation hσ v .fresh (by decide)
    have pubs : ∀ v, P (srpV e.2.1 v .pub) := by
      intro v; obtain ⟨s,hs⟩ := srp_valuation_public hσ v
      change srpV e.2.1 v .pub = witPub s at hs
      exact hs.symm ▸ hpub s
    have org := srp_reg_from_use hj he
    rcases hr with hr|hr
    · apply srp_out_rule_forms P hr
      · intro hr
        obtain ⟨r,hm,hr',heq⟩ := org.1 hr
        obtain ⟨d,hd⟩ := ms_isFresh _ (srp_valuation_fresh (srp_journal_entry_info hj r hm).2.1 "pw")
        change srpJP r = witFr d at hd
        have hu : frFact (witFr d) ∈ r.2.2 := by rw [← hd]; exact (srp_owned_steps hj hm).1 hr' |>.1
        have hnp : d ≠ p := by
          intro hd'; subst d
          have hre := rp hm hu
          subst r
          let f := srpPwReveal (witVar "I")
          obtain ⟨j,ac,hj',g,hg,hg'⟩ := srp_journal_entry_action hj e he f (by rw [hr]; simp [f,srpPwReveal,rule_Reveal_password,Multiset.mem_coe,witVar])
          exact hn ⟨j,ac,hj',g,hg,(show Fact.EqE thy.equations thy.sig (srpPwReveal (srpJI rg)) (f.subst e.2.1) from ⟨rfl,.cons ((TamarinLib.Forall2.cons_iff _).mp heq.2).1.symm .nil⟩).trans hg'⟩
        have h : witEq (srpJ e "pw") (srpJP r) := ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp ((TamarinLib.Forall2.cons_iff _).mp heq.2).2).2).1
        exact (hE h).mpr (hd ▸ hfresh d hnp (safeb hm (by rw [hr']; exact dn (by decide)) hu))
      · intro hr
        obtain ⟨r,hm,hr',heq⟩ := org.2.1 hr
        exact (hpair _ _).mpr ⟨(hE (tail heq).1).mpr (safeSalt hm hr'),(hE (tail heq).2).mpr (ver hm)⟩
      · intro hr
        obtain ⟨d,hd⟩ := ms_isFresh _ (srp_valuation_fresh hσ "a")
        change srpJA e = witFr d at hd
        exact (hpair _ _).mpr ⟨pubs "I",(show P (witPow witG (srpJA e)) by rw [hd]; exact hshare d)⟩
      · intro hr
        obtain ⟨r,hm,hr',heq⟩ := org.2.2.1 hr
        obtain ⟨d,hd⟩ := ms_isFresh _ (srp_valuation_fresh hσ "b")
        change srpJB e = witFr d at hd
        have gc := (srp_good_ops.2.1 _ (srp_good_ops.2.2 _ _ (srp_good_ops.1 "N").1 (srp_good_ops.1 "g").1).1).1
        have hv := (hE (tail heq).2).mpr (ver hm)
        have hmul := (har _ _ gc (g "v") hcoef hv).2.1
        have gmul := (srp_good_ops.2.2 _ _ gc (g "v")).2.2.1
        have gpow := (srp_good_ops.2.2 _ _ (srp_good_ops.1 "g").1 (gf "b")).2.2.2.2.2
        have hpow : P (witPow witG (srpJB e)) := by rw [hd]; exact hshare d
        exact (hpair _ _).mpr ⟨(hE (tail heq).1).mpr (safeSalt hm hr'),(har _ _ gmul gpow hmul hpow).1⟩
      · intro hr
        obtain ⟨ga,gm,gk,_⟩ := (srp_reply_goods hσ).1
        apply hh (witPub "M1") (srpJI e) (witNest [srpJ e "s",srpJShare e,srpJ e "B"] (srpJCKey e)) (srp_good_ops.1 "M1").1 (gpub "I")
        apply srp_good_templates.2.2.2.2
        · intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          rcases ht with rfl|rfl|rfl
          · exact g "s"
          · exact ga
          · exact g "B"
        · exact gk
      · intro hr
        obtain ⟨ga,gm,gk,_⟩ := (srp_reply_goods hσ).2
        exact hh _ _ _ ga gm gk
    · apply srp_md_network P hr hσ pre _ hpub (caR_fn_closed p mask pin h0 target hhc)
      intro hr
      obtain ⟨d,hd⟩ := ms_isFresh _ (srp_valuation_fresh hσ "x.0")
      change srpV e.2.1 "x.0" .fresh = witFr d at hd
      have hu : frFact (witFr d) ∈ e.2.2 := by rw [← hd]; exact (srp_owned_steps hj he).2.2.2 hr
      have hnp : d ≠ p := by
        rintro rfl; exact dn (by decide : MD.fresh.name ≠ rule_Register.name) (hr.symm.trans ((congrArg Prod.fst (rp he hu)).trans hreg))
      exact hd ▸ hfresh d hnp (safeb he (by rw [hr]; exact dn (by decide)) hu)
  exact ⟨hE,srp_journal_net_premise hj P hE (srp_journal_net_concs hj P hE hR)⟩

theorem caR_client_core : ∀ p mask I (gi : srpGood I) Z u (gt : srpGood (witPow Z u)), let P := caRSafe p mask (srpPin I p gi) (srpH0 I p gi) (srpC (witPow Z u) gt); ¬ P (witPow Z u) → ∀ X a B, srpGood X → srpGood a → srpGood B → P X → P a → P B → srpGood (caCCore X a B) ∧ P (caCCore X a B) := by
  intro p mask I gi Z u gt P htarget
  let pin := srpPin I p gi
  let h0 := srpH0 I p gi
  let target := srpC (witPow Z u) gt
  let G (t : Term) : Prop := srpGood t ∧ P t
  have hh := caR_hash_closed p mask I gi _ gt htarget
  have hp := (caR_safe_basic p mask pin h0 target).2.1
  have pub := (caR_safe_basic p mask pin h0 target).2.2.1
  obtain ⟨hneg,hbin⟩ := caR_safe_arith p mask pin h0 target hh
  have pair {a b} (ha : G a) (hb : G b) : G (witPair a b) := ⟨(srp_good_ops.2.2 _ _ ha.1 hb.1).1,(hp _ _).2 ⟨ha.2,hb.2⟩⟩
  have hash {a} (ha : G a) : G (witHash a) := ⟨(srp_good_ops.2.1 _ ha.1).1,hh _ ha.1 ha.2⟩
  have neg {a} (ha : G a) : G (witNeg a) := ⟨(srp_good_ops.2.1 _ ha.1).2,hneg _ ha.1 ha.2⟩
  have bin {a b} (ha : G a) (hb : G b) : G (witAdd a b) ∧ G (witMul a b) ∧ G (witEadd a b) ∧ G (witEmul a b) ∧ G (witPow a b) := by
    obtain ⟨_,ga,gm,gea,gem,gp⟩ := srp_good_ops.2.2 _ _ ha.1 hb.1
    obtain ⟨sa,sm,sp,sea,sem⟩ := hbin _ _ ha.1 hb.1 ha.2 hb.2
    exact ⟨⟨ga,sa⟩,⟨gm,sm⟩,⟨gea,sea⟩,⟨gem,sem⟩,⟨gp,sp⟩⟩
  have gG : G witG := ⟨(srp_good_ops.1 "g").1,pub "g"⟩
  have gN : G (witPub "N") := ⟨(srp_good_ops.1 "N").1,pub "N"⟩
  intro X a B gx ga gb hx ha hb
  have hX : G X := ⟨gx,hx⟩
  have ha' : G a := ⟨ga,ha⟩
  have hB : G B := ⟨gb,hb⟩
  have v := (bin gG hX).2.2.2.2
  have A := (bin gG ha').2.2.2.2
  have coef := hash (pair gN gG)
  have base := (bin hB (neg (bin coef v).2.1)).1
  have exp := (bin ha' (bin (hash (pair A hB)) hX).2.2.2.1).2.2.1
  exact (bin base exp).2.2.2.2

theorem sa_server_context : ∀ {S tr ns hist}, srpJournal S tr ns hist → ∀ {e : srpEntry}, e ∈ hist → e.1 = rule_Server_2 → ∃ s₁ rg : srpEntry, s₁ ∈ hist ∧ rg ∈ hist ∧ s₁.1 = rule_Server_1 ∧ rg.1 = rule_Register ∧ srpJB e = srpJB s₁ ∧ witEq (srpJS e) (srpJS rg) ∧ witEq (srpJI e) (srpJI rg) ∧ witEq (srpJ e "v") (srpJVer rg) ∧ Fact.EqE thy.equations thy.sig (srpVerifier (srpJS s₁) (srpJI s₁) (srpJ s₁ "s") (srpJ s₁ "v")) (srpRegV rg) := by
  intro S tr ns hist hj e he hr
  let p := srpServer1 (.var ⟨"S",.pub⟩) (.var ⟨"I",.pub⟩) (witVar "s") (witVar "v") (witVar "A") (.var ⟨"b",.fresh⟩)
  obtain ⟨s₁,hs₁,g,hg,hpg⟩ := srp_journal_premise_named hj he p (by rw [hr]; simp [p,rule_Server_2,srpServer1,witVar,Multiset.mem_coe]) (by decide)
  have hgn : g.symbol.name = "Server_1" := (congrArg FactSymbol.name hpg.1).symm
  obtain ⟨hrole,hgs⟩ := (srp_role_concs s₁.2.1 (srp_journal_entry_info hj s₁ hs₁).1 hg).2.2.2.2.1 hgn
  rw [hgs] at hpg
  have h : witEq (srpJS e) (srpJS s₁) ∧ witEq (srpJI e) (srpJI s₁) ∧ witEq (srpJ e "s") (srpJ s₁ "s") ∧ witEq (srpJ e "v") (srpJ s₁ "v") ∧ witEq (srpJ e "A") (srpJ s₁ "A") ∧ witEq (srpJB e) (srpJB s₁) := by
    simpa only [p,srpServer1,Fact.subst_args,List.map_cons,List.map_nil,witVar,Term.subst_var,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hpg.2
  obtain ⟨rg,hrg,hreg,hv⟩ := (srp_reg_from_use hj hs₁).2.2.1 hrole
  have hv' : witEq (srpJS s₁) (srpJS rg) ∧ witEq (srpJI s₁) (srpJI rg) ∧ witEq (srpJ s₁ "s") (srpJSl rg) ∧ witEq (srpJ s₁ "v") (srpJVer rg) := by
    simpa only [srpRegV,srpVerifier,TamarinLib.Forall2.cons_iff,TamarinLib.Forall2.nil_iff,and_true] using hv.2
  have hb := srp_fresh_eq_inj (srp_valuation_fresh (srp_journal_entry_info hj e he).2.1 "b") (srp_valuation_fresh (srp_journal_entry_info hj s₁ hs₁).2.1 "b") h.2.2.2.2.2
  exact ⟨s₁,rg,hs₁,hrg,hrole,hreg,hb,h.1.trans hv'.1,h.2.1.trans hv'.2.1,h.2.2.2.1.trans hv'.2.2.2,hv⟩

theorem sa_formula_suffices : (∀ {S tr ns}, witRun S tr ns → ∀ I T k i, srpAppears tr i (srpAccept I T k) → (srpBefore tr i (srvAccept T I k) ∨ srpBefore tr i (srpPwReveal I)) ∨ srpBefore tr i (srpVerifierReveal T I)) → thy.AllTraces lemma_server_authentication := by
  intro hinv n trace hr ha
  obtain ⟨state,tr,ns,runEq,ht⟩ := (Theory.traces_iff_run thy trace).1 hr
  have hn : n = tr.length := by simpa using congrArg List.length ht
  subst n
  have ht' : trace = Trace.ofLists tr := Vector.toList_inj.1 (ht.trans (Trace.ofLists_toList tr).symm)
  subst trace
  intro θ
  change ∀ I : Dom thy.sig .msg, ∀ T : Dom thy.sig .msg, ∀ k : Dom thy.sig .msg, ∀ i : Dom thy.sig .temp, _
  intro I T k i
  let σ := (((θ.upd ⟨"I",.msg⟩ I).upd ⟨"S",.msg⟩ T).upd ⟨"K",.msg⟩ k).upd ⟨"i",.temp⟩ i
  simp only [lemma_server_authentication,Formula.sat]
  change (Formula.act (srpAccept (witVar "I") (witVar "S") (witVar "K")) "i").sat _ _ _ σ → _
  intro hacc
  rw [Formula.sat_act] at hacc
  obtain ⟨ai, htime, hacc⟩ := hacc
  have hac : srpAppears tr ai (srpAccept I.1 T.1 k.1) := by
    simpa [srpAppears,srpAccept,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hacc
  have prepareTime : ∀ (z : Nat) (hz : z < ai), ∃ d : Dom thy.sig TSort.temp, (σ.upd ⟨"j",.temp⟩ d).1 ⟨"j",.temp⟩ = tp ((z : Rat) + 1) ∧ (σ.upd ⟨"j",.temp⟩ d).time "j" < (σ.upd ⟨"j",.temp⟩ d).time "i" := by
    intro z hz
    let d : Dom thy.sig TSort.temp := ⟨tp ((z : Rat) + 1), ⟨_, rfl⟩, by simp [tp]⟩
    have hjt : (σ.upd ⟨"j",.temp⟩ d).1 ⟨"j",.temp⟩ = tp ((z : Rat) + 1) := by simp [d]
    have hit : (σ.upd ⟨"j",.temp⟩ d).1 ⟨"i",.temp⟩ = tp ((ai : Rat) + 1) := by simpa using htime
    refine ⟨d,hjt,?_⟩
    rw [Valuation.time_of_eq hjt, Valuation.time_of_eq hit]
    exact Rat.add_lt_add_right.2 (Rat.natCast_lt_natCast.2 hz)
  rcases hinv runEq I.1 T.1 k.1 ai hac with (⟨z,hz,hp⟩|⟨z,hz,hp⟩)|⟨z,hz,hp⟩
  · obtain ⟨d,hdt,hlt⟩ := prepareTime z hz
    refine Or.inl (Or.inl ⟨d,?_,hlt⟩)
    apply (Formula.sat_act _ _ _ _ _ _).2
    refine ⟨z,hdt,?_⟩
    simpa [srpAppears,srvAccept,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hp
  · obtain ⟨d,hdt,hlt⟩ := prepareTime z hz
    refine Or.inl (Or.inr ⟨d,?_,hlt⟩)
    apply (Formula.sat_act _ _ _ _ _ _).2
    refine ⟨z,hdt,?_⟩
    simpa [srpAppears,srpPwReveal,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hp
  · obtain ⟨d,hdt,hlt⟩ := prepareTime z hz
    refine Or.inr ⟨d,?_,hlt⟩
    apply (Formula.sat_act _ _ _ _ _ _).2
    refine ⟨z,hdt,?_⟩
    simpa [srpAppears,srpVerifierReveal,σ,witVar,Fact.subst,Valuation.upd,Valuation.updSubst] using hp

theorem sa_server_event : ∀ {S tr ns hist e I T k}, srpJournal S tr ns hist → e ∈ hist → e.1 = rule_Server_2 → witEq I (srpJI e) → witEq T (srpJS e) → witEq k (srpJSKey e) → ∃ j, srpAppears tr j (srvAccept T I k) := by
  intro S tr ns hist e I T k hj he hr hI hT hk
  let f := srvAccept (.var ⟨"S",.pub⟩) (.var ⟨"I",.pub⟩) (srpJSKey (rule_Server_2,fun v => .var v,0))
  have hf : f ∈ e.1.acts := by rw [hr]; decide
  obtain ⟨j,as,hget,g,hg,heq⟩ := srp_journal_entry_action hj e he f hf
  refine ⟨j,as,hget,g,hg,?_⟩
  exact (show Fact.EqE thy.equations thy.sig (srvAccept T I k) (srvAccept (srpJS e) (srpJI e) (srpJSKey e)) from ⟨rfl,.cons hT (.cons hI (.cons hk .nil))⟩).trans heq

theorem sa_reply_match : ∀ {S tr ns hist e A m z inp}, srpJournal S tr ns hist → e ∈ hist → srpGood A → srpGood m → srpGood z → witEq A (srpJShare e) → witEq m (srpJCM1 e) → witEq z (srpJCKey e) → inp ∈ S → Fact.EqE thy.equations thy.sig (witIn (srpGenericM2 A m z)) inp → ∀ (P : Term → Prop), (∀ x y, witEq x y → (P x ↔ P y)) → (∀ x y, P (witPair x y) → P x ∧ P y) → (∀ d ∈ hist, ∀ f ∈ d.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ u ∈ (f.subst d.2.1).args, P u) → ¬P (srpJCKey e) → ∃ sv ∈ hist, sv.1 = rule_Server_2 ∧ witEq (srpJShare e) (srpJ sv "A") ∧ witEq (srpJCKey e) (srpJSKey sv) := by
  intro S tr ns hist e A m z inp hpre he gA gm gz hAe hme hze hinp hin P hE hpairs hprem hnK
  have hσe := (srp_journal_entry_info hpre e he).2.1
  have gaf := srp_good_valuation hσe "a" .fresh (by decide)
  obtain ⟨geA,gem,geK,geR⟩ := (srp_reply_goods hσe).1
  have hpMK := (srp_good_ops.2.2 _ _ gm gz).1
  have hpMK' := (srp_good_ops.2.2 _ _ gem geK).1
  have hpair₁ := (srp_template_cong.1 gm gem gz geK hme hze).1
  have hpair₂ := (srp_template_cong.1 gA geA hpMK hpMK' hAe hpair₁).1
  have harg := (srp_good_ops.2.2 _ _ gA hpMK).1
  have hmsg : witEq (srpGenericM2 A m z) (witHash (srpJReply e)) := (srp_template_cong.2 harg geR hpair₂).1
  have hin' : Fact.EqE thy.equations thy.sig (witIn (witHash (srpJReply e))) inp := (show Fact.EqE thy.equations thy.sig (witIn (witHash (srpJReply e))) (witIn (srpGenericM2 A m z)) from ⟨rfl,.cons hmsg.symm .nil⟩).trans hin
  have hnR : ¬ P (srpJReply e) := fun h => hnK (hpairs _ _ (hpairs _ _ h).2).2
  obtain ⟨sv,hsv,hsvr,hmatch⟩ := srp_find_reply hpre (srpJA e) (srpJCM1 e) (srpJCKey e) gaf gem geK P hE hnR hprem inp hinp hin'
  have hσsv := (srp_journal_entry_info hpre sv hsv).2.1
  obtain ⟨gsA,gsm,gsK,gsR⟩ := (srp_reply_goods hσsv).2
  have hparts := ms_pair_inj _ _ _ _ geR.1.2 gsR.1.2 hmatch
  have hmk := ms_pair_inj _ _ _ _ hpMK'.1.2 (srp_good_ops.2.2 _ _ gsm gsK).1.1.2 hparts.2
  exact ⟨sv,hsv,hsvr,hparts.1,hmk.2⟩

theorem sa_protected_sk : ∀ a p mask I (hI : srpGood I) A v b, srpGood A → srpGood v → srpGood b → let P := srpProtected a p mask (srpPin I p hI) (srpH0 I p hI); P A → P v → P b → P (srpGenericSK A (srpGenericB v b) v b) := by
  intro a p mask I hI A v b gA gv gb P hA hv hb
  have cls := srp_protected_fn a p mask I hI
  have step (F : FunctionSymbol) (hF : F ∈ thy.sig.symbols) (ts : List Term) (hl : F.arity = ts.length) (hh : ∀ t ∈ ts, srpGood t ∧ P t) : srpGood (.app F ts) ∧ P (.app F ts) := by
    refine ⟨⟨⟨rfl, (Term.wellSorted_app _ _ _).2 ⟨hF,hl,fun t ht => (hh t ht).1.1⟩⟩, ?_⟩, cls F hF ts hl hh⟩
    simp only [Term.ground_app,List.all_eq_true]
    exact fun t ht => (hh t ht).1.2
  have one (n : String) (hn : (⟨n,1⟩ : FunctionSymbol) ∈ thy.sig.symbols) {x : Term} (hx : srpGood x ∧ P x) := step ⟨n,1⟩ hn [x] rfl (by simpa)
  have two (n : String) (hn : (⟨n,2⟩ : FunctionSymbol) ∈ thy.sig.symbols) {x y : Term} (hx : srpGood x ∧ P x) (hy : srpGood y ∧ P y) := step ⟨n,2⟩ hn [x,y] rfl (by intro t ht; simp at ht; rcases ht with rfl|rfl <;> assumption)
  have pair {x y} := @two "pair" (by simp [ms_signature]) x y
  have mul {x y} := @two "gmul" (by simp [ms_signature]) x y
  have add {x y} := @two "gadd" (by simp [ms_signature]) x y
  have pow {x y} := @two "pow" (by simp [ms_signature]) x y
  have hash {x} := @one "h" (by simp [ms_signature]) x
  have pub (s : String) : srpGood (witPub s) ∧ P (witPub s) := ⟨(srp_good_ops.1 s).1,(srp_protected_basic a p mask (srpPin I p hI) (srpH0 I p hI)).2.2.1 s⟩
  have hB : srpGood (srpGenericB v b) ∧ P (srpGenericB v b) := add (mul (hash (pair (pub "N") (pub "g"))) ⟨gv,hv⟩) (pow (pub "g") ⟨gb,hb⟩)
  exact (hash (pow (mul ⟨gA,hA⟩ (pow ⟨gv,hv⟩ (hash (pair ⟨gA,hA⟩ hB)))) ⟨gb,hb⟩)).2

theorem sa_client_key_not_protected : ∀ {S tr ns hist e c rg}, srpJournal S tr ns hist → e ∈ hist → c ∈ hist → rg ∈ hist → e.1 = rule_Client_2 → c.1 = rule_Client_1 → rg.1 = rule_Register → witEq (srpJI e) (srpJI rg) → witEq (srpJ e "pw") (srpJP rg) → srpJA e = srpJA c → ∀ a p n : String, srpJP rg = witFr p → srpJI rg = witPub n → srpJA c = witFr a → (¬ ∃ j, srpAppears tr j (srpPwReveal (srpJI rg))) → (¬ ∃ j, srpAppears tr j (srpVerifierReveal (srpJS rg) (srpJI rg))) → let P := srpProtected a p (srpMasked hist p) (srpPin (witPub n) p (srp_good_ops.1 n).1) (srpH0 (witPub n) p (srp_good_ops.1 n).1); (∀ x y, witEq x y → (P x ↔ P y)) ∧ (∀ x y, P (witPair x y) → P x ∧ P y) ∧ (∀ d ∈ hist, ∀ f ∈ d.1.prems, (f.symbol.name = "K" ∨ f.symbol.name = "In" ∨ f.symbol.name = "Out") → ∀ u ∈ (f.subst d.2.1).args, P u) ∧ P (srpJShare e) ∧ ¬ P (srpJCKey e) := by
  intro S tr ns hist e c₁ rg hpre he hc₁ hrg hre hrc₁ hrgr hie hpe hae a p n hp hn ha hNoPw hNoVer P
  obtain ⟨hE,_,hprem⟩ := srp_prefix_protected hpre a p n hrg hc₁ hrgr hrc₁ hp hn ha hNoPw hNoVer
  let mask := srpMasked hist p
  let gi := (srp_good_ops.1 n).1
  let pin := srpPin (witPub n) p gi
  let h0 := srpH0 (witPub n) p gi
  have hpairs := (srp_protected_basic a p mask pin h0).2.1
  have hB : P (srpJ e "B") := (hpairs _ _).mp (srp_client_input_safe hpre he hre P hprem) |>.2
  have hσe := (srp_journal_entry_info hpre e he).2.1
  have good (x : String) := srp_good_valuation hσe x .msg (by decide)
  have gpub := srp_good_valuation hσe "I" .pub (by decide)
  have gaf := srp_good_valuation hσe "a" .fresh (by decide)
  have hCK := srp_ck_cong _ _ _ _ _ _ _ gpub gi (good "s") (good "pw") (srp_good_ops.1 p).2 gaf (good "B") (hie.trans (EqE.of_eq hn)) (hpe.trans (EqE.of_eq hp))
  have ha' : srpJA e = witFr a := hae.trans ha
  refine ⟨hE,fun x y => (hpairs x y).mp,hprem,?_,?_⟩
  · change P (witPow witG (srpJA e))
    rw [ha']
    exact (srp_protected_protocol_values a p mask (witPub n) gi).1 a (Or.inl rfl)
  · intro h
    have hs := (hE _ _ hCK).mp h
    change P (srpGenericCK (witPub n) (srpJ e "s") (witFr p) (srpJA e) (srpJ e "B")) at hs
    rw [ha'] at hs
    exact srp_protect_key a p mask n _ _ (good "s") (good "B") hB hs

theorem sa_check_registry : ∀ {S tr ns hist c rg sv}, srpJournal S tr ns hist → c ∈ hist → rg ∈ hist → sv ∈ hist → c.1 = rule_Client_1 → rg.1 = rule_Register → sv.1 = rule_Server_2 → ∀ a p n : String, srpJA c = witFr a → srpJP rg = witFr p → let P := srpProtected a p (srpMasked hist p) (srpPin (witPub n) p (srp_good_ops.1 n).1) (srpH0 (witPub n) p (srp_good_ops.1 n).1); P (srpJ sv "A") → ¬ P (srpJSKey sv) → witEq (srpJS sv) (srpJS rg) ∧ witEq (srpJI sv) (srpJI rg) := by
  intro S tr ns hist c rg sv hj hc hrg hsv hcr hrgr hsvr a p n ha hp P hA hnK
  obtain ⟨s₁,rg',hs₁,hrg',hs₁r,hrg'r,hb,hT,hI,hv,hreg⟩ := sa_server_context hj hsv hsvr
  have hσs := (srp_journal_entry_info hj s₁ hs₁).2.1
  have hσr := (srp_journal_entry_info hj rg' hrg').2.1
  have hσsv := (srp_journal_entry_info hj sv hsv).2.1
  obtain ⟨b,hbf⟩ := ms_isFresh _ (srp_valuation_fresh hσs "b")
  obtain ⟨p',hpf⟩ := ms_isFresh _ (srp_valuation_fresh hσr "pw")
  change srpJB s₁ = witFr b at hbf
  change srpJP rg' = witFr p' at hpf
  have ownA : frFact (witFr a) ∈ c.2.2 := by rw [← ha]; exact (srp_owned_steps hj hc).2.1 hcr
  have ownP : frFact (witFr p) ∈ rg.2.2 := by rw [← hp]; exact (srp_owned_steps hj hrg).1 hrgr |>.1
  have ownP' : frFact (witFr p') ∈ rg'.2.2 := by rw [← hpf]; exact (srp_owned_steps hj hrg').1 hrg'r |>.1
  have ownB : frFact (witFr b) ∈ s₁.2.2 := by rw [← hbf]; exact (srp_owned_steps hj hs₁).2.2.1 hs₁r
  have dn {r s : Rule} (hn : r.name ≠ s.name) : r ≠ s := fun he => hn (congrArg Rule.name he)
  have hba : b ≠ a := by
    intro he; subst b
    exact dn (by decide : rule_Server_1.name ≠ rule_Client_1.name) (hs₁r.symm.trans ((congrArg Prod.fst (srp_journal_role_unique hj hs₁ hc ownB ownA)).trans hcr))
  have hbp : b ≠ p := by
    intro he; subst b
    exact dn (by decide : rule_Server_1.name ≠ rule_Register.name) (hs₁r.symm.trans ((congrArg Prod.fst (srp_journal_role_unique hj hs₁ hrg ownB ownP)).trans hrgr))
  by_cases hpp : p' = p
  · subst p'
    have hre := srp_journal_role_unique hj hrg' hrg ownP' ownP
    rw [hre] at hT hI
    exact ⟨hT,hI⟩
  have hm : ¬ srpMasked hist p b := by
    rw [srp_mask_reg hj hs₁ hrg' hs₁r hrg'r hbf hreg, hpf]
    intro hh
    exact hpp (by simpa [witFr] using hh)
  let gI := (srp_good_ops.1 n).1
  let mask := srpMasked hist p
  have bas := srp_protected_basic a p mask (srpPin (witPub n) p gI) (srpH0 (witPub n) p gI)
  have hbP : P (srpJB sv) := by
    rw [hb,hbf]
    exact bas.2.2.2 b hba hbp hm
  have hvP : P (srpJ sv "v") := by
    apply (bas.1 hv).2
    change P (srpGenericVerifier (srpJI rg') (srpJSl rg') (srpJP rg'))
    rw [hpf]
    exact (srp_protected_protocol_values a p mask (witPub n) gI).2.1 _ _ _ (srp_good_valuation hσr "I" .pub (by decide)) (srp_good_valuation hσr "s" .fresh (by decide)) hpp
  exact (hnK (sa_protected_sk a p mask (witPub n) gI _ _ _ (srp_good_valuation hσsv "A" .msg (by decide)) (srp_good_valuation hσsv "v" .msg (by decide)) (srp_good_valuation hσsv "b" .fresh (by decide)) hA hvP hbP)).elim

theorem MSR_verified : thy.MSR := by
  unfold Theory.MSR Rule.MSR
  refine ⟨?_, ?_, ?_⟩
  · intro r hr f hf t ht
    obtain ⟨u, hu, htu⟩ := (ms_arg_mem f.args t).mp ht
    exact ms_clean_literal _ t u (List.all_eq_true.mp ((ms_protocol_syntax r hr).1 f hf) u hu) htu
  · intro r hr x hx
    exact (ms_protocol_syntax r hr).2.1 _ hx rfl
  · intro ρ hg ρ' he t ht
    obtain ⟨r,hr,σ,hσ,rfl⟩ := hg
    obtain ⟨f,_,_,hfresh⟩ := ht ρ'.concs (FactMultiset.EqE.refl _ _ _)
    obtain ⟨n,rfl⟩ := ms_isFresh t hfresh
    by_contra hn
    have hnot : ∀ f ∈ ρ'.prems, Term.const (.fresh n) ∉ f.subTerms := by
      intro p hp hsub
      exact hn ⟨p,hp,hsub,rfl⟩
    let τ : Subst := fun v => msMap n (σ v)
    have hτ : τ.wellSorted thy.sig := fun w => ⟨ms_map_wellSorted n _ _ (hσ.2 w).1, by simpa only [τ, ms_map_sort] using (hσ.2 w).2⟩
    have hs := ms_protocol_syntax r hr
    have hv := ms_support_var n r ρ' σ hs hσ he.2.1 hnot
    have hc := he.2.2.2.symm.trans (ms_concs_cong r σ τ hr hσ.2 hτ hv)
    obtain ⟨q,hq,hsub,_⟩ := ht (r.subst τ).concs hc
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp hq
    have hmap := ms_subst_fact_map n (msCanSee r) σ p (hs.2.2 p hp)
    change msFact n (p.subst σ) = p.subst τ at hmap
    rw [← hmap] at hsub
    exact ms_fact_absent n (p.subst σ) hsub

theorem executable_verified : thy.ExistsTrace lemma_executable := by
  obtain ⟨s,hr⟩ := wit_final_run
  refine ⟨_, Trace.ofLists witTr, Theory.traces_of_run hr, ?_, ?_⟩
  · intro φ hφ θ
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hφ
    rcases hφ with rfl|rfl
    · intro x y i h
      exact (wit_no_action _ _ _ (Or.inl rfl) h).elim
    · intro x i h
      rcases (Formula.sat_act _ _ _ _ _ _).1 h with ⟨n,_,a,ha,g,hg,he⟩
      exact wit_no_diag _ _ (wit_trace_fact ha hg) he
  · intro θ
    have hg : witGood witSK := by
      simp [witGood,witSK,witA,witU,witB,witKV,witV,witX,witI,witP,witSalt,witAexp,witBexp,witG,witPub,witFr,witAdd,witMul,witHash,witPow,witPair,thy,Term.wellSorted]
    unfold lemma_executable
    refine ⟨⟨witI,⟨rfl,rfl⟩,by simp [witI,witPub]⟩, ?_⟩
    refine ⟨⟨witS,⟨rfl,rfl⟩,by simp [witS,witPub]⟩, ?_⟩
    refine ⟨⟨witSK,⟨hg.1,rfl⟩,hg.2⟩, ?_⟩
    refine ⟨⟨tp (((14 : Nat) : Rat) + 1),⟨_,rfl⟩,by simp [tp]⟩, ?_⟩
    refine ⟨⟨tp (((17 : Nat) : Rat) + 1),⟨_,rfl⟩,by simp [tp]⟩, ?_⟩
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · apply (Formula.sat_act _ _ _ _ _ _).2
      exact ⟨14, rfl, [witSA], rfl, witSA, List.mem_cons_self, Fact.EqE.refl _ _ _⟩
    · apply (Formula.sat_act _ _ _ _ _ _).2
      exact ⟨17, rfl, [witCA], rfl, witCA, List.mem_cons_self, Fact.EqE.refl _ _ _⟩
    · rintro ⟨c,k,h⟩
      exact wit_no_action _ _ _ (Or.inr (Or.inl rfl)) h
    · rintro ⟨t,c,k,h⟩
      exact wit_no_action _ _ _ (Or.inr (Or.inr rfl)) h

theorem client_key_secrecy_verified : thy.AllTraces lemma_client_key_secrecy := by
    classical
    apply srp_list_secrecy_suffices
    intro S tr ns hr had
    intro I T k i j gI gT gk hgI hgT hgk hacc hsend
    by_contra hnr
    obtain ⟨hist,hj⟩ := srp_run_journal hr
    obtain ⟨X,ys,pre,A,m,z,c,inp,hpre,hsub,hc,hinp,hkz,hstage,hin,gA,gm,gz⟩ := srp_journal_accept_origin hj hacc
    obtain ⟨e,c₁,rg,he,hc₁,hrg,hre,hrc₁,hrgr,hI,hT,hie,hpe,hae,hAe,hme,hze⟩ := srp_client_journal_context hpre hc hstage
    have hNoPw : ¬ ∃ l, srpAppears (tr.take i) l (srpPwReveal (srpJI rg)) := by
      rintro ⟨l,acts,hget,f,hf,hEq⟩
      apply hnr; left
      apply (srp_before_take tr i (srpPwReveal I)).2
      exact ⟨l,acts,hget,f,hf,(show Fact.EqE thy.equations thy.sig (srpPwReveal I) (srpPwReveal (srpJI rg)) from ⟨rfl,.cons hI .nil⟩).trans hEq⟩
    have hNoVer : ¬ ∃ l, srpAppears (tr.take i) l (srpVerifierReveal (srpJS rg) (srpJI rg)) := by
      rintro ⟨l,acts,hget,f,hf,hEq⟩
      apply hnr; right
      apply (srp_before_take tr i (srpVerifierReveal T I)).2
      exact ⟨l,acts,hget,f,hf,(show Fact.EqE thy.equations thy.sig (srpVerifierReveal T I) (srpVerifierReveal (srpJS rg) (srpJI rg)) from ⟨rfl,.cons hT (.cons hI .nil)⟩).trans hEq⟩
    have hσg := (srp_journal_entry_info hpre rg hrg).2.1
    have hσc := (srp_journal_entry_info hpre c₁ hc₁).2.1
    have hσe := (srp_journal_entry_info hpre e he).2.1
    obtain ⟨p,hp⟩ := ms_isFresh _ (srp_valuation_fresh hσg "pw")
    obtain ⟨a,ha⟩ := ms_isFresh _ (srp_valuation_fresh hσc "a")
    obtain ⟨n,hn⟩ := srp_valuation_public hσg "I"
    change srpJP rg = witFr p at hp
    change srpJA c₁ = witFr a at ha
    change srpJI rg = witPub n at hn
    obtain ⟨hE,_,hprem⟩ := srp_prefix_protected hpre a p n hrg hc₁ hrgr hrc₁ hp hn ha hNoPw hNoVer
    let mask := srpMasked pre p
    let pin := srpPin (witPub n) p (srp_good_ops.1 n).1
    let h0 := srpH0 (witPub n) p (srp_good_ops.1 n).1
    let P := srpProtected a p mask pin h0
    have hpairs := (srp_protected_basic a p mask pin h0).2.1
    have hB : P (srpJ e "B") := (hpairs _ _).mp (srp_client_input_safe hpre he hre P hprem) |>.2
    have good (x : String) := srp_good_valuation hσe x .msg (by decide)
    have gpub := srp_good_valuation hσe "I" .pub (by decide)
    have gaf := srp_good_valuation hσe "a" .fresh (by decide)
    have hCK := srp_ck_cong _ _ _ _ _ _ _ gpub (srp_good_ops.1 n).1 (good "s") (good "pw") (srp_good_ops.1 p).2 gaf (good "B") (hie.trans (EqE.of_eq hn)) (hpe.trans (EqE.of_eq hp))
    have hnK : ¬ P (srpJCKey e) := by
      intro h
      have hs := (hE _ _ hCK).mp h
      have ha' : srpJA e = witFr a := hae.trans ha
      change P (srpGenericCK (witPub n) (srpJ e "s") (witFr p) (srpJA e) (srpJ e "B")) at hs
      rw [ha'] at hs
      exact srp_protect_key a p mask n _ _ (good "s") (good "B") hB hs
    obtain ⟨geA,gem,geK,geR⟩ := (srp_reply_goods hσe).1
    have hpMK := (srp_good_ops.2.2 _ _ gm gz).1
    have hpMK' := (srp_good_ops.2.2 _ _ gem geK).1
    have hpair₁ := (srp_template_cong.1 gm gem gz geK hme hze).1
    have hpair₂ := (srp_template_cong.1 gA geA hpMK hpMK' hAe hpair₁).1
    have harg := (srp_good_ops.2.2 _ _ gA hpMK).1
    have hmsg : witEq (srpGenericM2 A m z) (witHash (srpJReply e)) := (srp_template_cong.2 harg geR hpair₂).1
    have hin' : Fact.EqE thy.equations thy.sig (witIn (witHash (srpJReply e))) inp := (show Fact.EqE thy.equations thy.sig (witIn (witHash (srpJReply e))) (witIn (srpGenericM2 A m z)) from ⟨rfl,.cons hmsg.symm .nil⟩).trans hin
    have hnR : ¬ P (srpJReply e) := fun h => hnK ((hpairs _ _).mp ((hpairs _ _).mp h).2).2
    obtain ⟨sv,hsv,hsvr,hmatch⟩ := srp_find_reply hpre (srpJA e) (srpJCM1 e) (srpJCKey e) gaf gem geK P hE hnR hprem inp hinp hin'
    have hσsv := (srp_journal_entry_info hpre sv hsv).2.1
    obtain ⟨gsA,gsm,gsK,gsR⟩ := (srp_reply_goods hσsv).2
    have hparts := ms_pair_inj _ _ _ _ geR.1.2 gsR.1.2 hmatch
    have hmk := ms_pair_inj _ _ _ _ hpMK'.1.2 (srp_good_ops.2.2 _ _ gsm gsK).1.1.2 hparts.2
    obtain ⟨s₁,r₀,hs₁,hr₀,hs₁r,hr₀r,hb,vrel⟩ := srp_server_journal_context hpre hsv hsvr
    have hσr₀ := (srp_journal_entry_info hpre r₀ hr₀).2.1
    have grg (v : String) (s : TSort) (hs : s ≠ .temp) := srp_good_valuation hσr₀ v s hs
    have hsver : srpGood (srpJVer r₀) := (srp_good_templates.1 _ _ _ (grg "I" .pub (by decide)) (grg "s" .fresh (by decide)) (grg "pw" .fresh (by decide))).2.1
    have gsv (v : String) := srp_good_valuation hσsv v .msg (by decide)
    have gsvb := srp_good_valuation hσsv "b" .fresh (by decide)
    have gsvB := srp_good_templates.2.1 _ _ (gsv "v") gsvb
    have hsk := srp_sk_cong _ _ _ _ _ _ gsA geA gsvB (gsv "v") hsver gsvb hparts.1.symm vrel
    have hshare : srpJA e = witFr a := hae.trans ha
    obtain ⟨b,hbf⟩ := ms_isFresh _ (srp_valuation_fresh (srp_journal_entry_info hpre s₁ hs₁).2.1 "b")
    change srpJB s₁ = witFr b at hbf
    have eqK := hkz.trans (hze.trans (hmk.2.trans hsk))
    change witEq k (srpGenericSK (witPow witG (srpJA e)) (srpJSB sv) (srpJVer r₀) (srpJB sv)) at eqK
    rw [hshare,hb,hbf] at eqK
    have fullc : c₁ ∈ hist := hsub c₁ hc₁
    have fulls : s₁ ∈ hist := hsub s₁ hs₁
    have hOwnA : frFact (witFr a) ∈ c₁.2.2 := by rw [← ha]; exact (srp_owned_steps hpre hc₁).2.1 hrc₁
    have hOwnB : frFact (witFr b) ∈ s₁.2.2 := by rw [← hbf]; exact (srp_owned_steps hpre hs₁).2.2.1 hs₁r
    exact srp_matched_key_not_sent hj a b (srpJI r₀) (srpJSl r₀) (srpJP r₀) (srpJSB sv) k ⟨c₁,fullc,hrc₁,hOwnA⟩ ⟨s₁,fulls,hs₁r,hOwnB⟩ eqK j hsend

theorem server_key_secrecy_verified : thy.AllTraces lemma_server_key_secrecy := by
  classical
  apply srv_formula_suffices
  intro S tr ns hr _ I T k i j hacc hsend
  by_contra hnr
  obtain ⟨hist,hj⟩ := srp_run_journal hr
  obtain ⟨S₀,ns₀,pre,σ,st,inp,hpre,hsub,hσ,hst,hinp,hT,hI,hk,hstate,hin⟩ := srv_action_origin hj hacc
  let e : srpEntry := (rule_Server_2,σ,0)
  obtain ⟨s₁,rg,hs₁,hrg,hsr,hrr,hb₁,hTr,hIr,hv,hreg⟩ := srv_context hpre hσ hst hstate
  have hI' := hI.trans hIr
  have hT' := hT.trans hTr
  have hNoPw : ¬ ∃ l, srpAppears (tr.take i) l (srpPwReveal (srpJI rg)) := by
    rintro ⟨l,acts,hget,f,hf,hEq⟩
    apply hnr; left
    apply (srp_before_take tr i (srpPwReveal I)).2
    exact ⟨l,acts,hget,f,hf,(show Fact.EqE thy.equations thy.sig (srpPwReveal I) (srpPwReveal (srpJI rg)) from ⟨rfl,.cons hI' .nil⟩).trans hEq⟩
  have hNoVer : ¬ ∃ l, srpAppears (tr.take i) l (srpVerifierReveal (srpJS rg) (srpJI rg)) := by
    rintro ⟨l,acts,hget,f,hf,hEq⟩
    apply hnr; right
    apply (srp_before_take tr i (srpVerifierReveal T I)).2
    exact ⟨l,acts,hget,f,hf,(show Fact.EqE thy.equations thy.sig (srpVerifierReveal T I) (srpVerifierReveal (srpJS rg) (srpJI rg)) from ⟨rfl,.cons hT' (.cons hI' .nil)⟩).trans hEq⟩
  have hσr := (srp_journal_entry_info hpre rg hrg).2.1
  have hσs := (srp_journal_entry_info hpre s₁ hs₁).2.1
  obtain ⟨p,hp⟩ := ms_isFresh _ (srp_valuation_fresh hσr "pw")
  obtain ⟨b,hb⟩ := ms_isFresh _ (srp_valuation_fresh hσs "b")
  obtain ⟨n,hn⟩ := srp_valuation_public hσr "I"
  obtain ⟨n',hn'⟩ := srp_valuation_public hσ "I"
  change srpJP rg = witFr p at hp
  change srpJB s₁ = witFr b at hb
  change srpJI rg = witPub n at hn
  change srpJI e = witPub n' at hn'
  have hbe : srpJB e = witFr b := hb₁.trans hb
  let mask := srpMasked pre p
  have hm : mask b := (srp_mask_reg hpre hs₁ hrg hsr hrr hb hreg).mpr hp
  let A := srpJ e "A"
  let v := srpJ e "v"
  let s := srpJ e "s"
  let B := srpGenericB v (witFr b)
  let K := srpGenericSK A B v (witFr b)
  let Z := witMul A (witPow v (witHash (witPair A B)))
  have g (w : String) := srp_good_valuation hσ w .msg (by decide)
  have gA : srpGood A := g "A"
  have gv : srpGood v := g "v"
  have gs : srpGood s := g "s"
  have gb := (srp_good_ops.1 b).2
  have gB : srpGood B := srp_good_templates.2.1 _ _ gv gb
  have gt : srpGood (witPow Z (witFr b)) := srv_core_good gA gB gv gb
  have gK : srpGood K := (srp_good_ops.2.1 _ gt).1
  have grs := srp_good_valuation hσr "s" .fresh (by decide)
  have hvc : witEq v (srpGenericVerifier (witPub n) (srpJSl rg) (witFr p)) := by
    change witEq v (srpGenericVerifier (srpJI rg) (srpJSl rg) (srpJP rg)) at hv
    rwa [hn,hp] at hv
  let gi := (srp_good_ops.1 n).1
  let pin := srpPin (witPub n) p gi
  let h0 := srpH0 (witPub n) p gi
  let target := srpC (witPow Z (witFr b)) gt
  let P := srvSafe p mask pin h0 target
  have hnCore : ¬ P (witPow Z (witFr b)) := srv_critical p mask (witPub n) gi Z (witFr b) gt A B v (srpJSl rg) b gA gB grs gv hvc rfl hm
  obtain ⟨hE,hprem⟩ := srv_prefix hpre p n hrg hrr hp hn hNoPw hNoVer Z (witFr b) gt hnCore
  have hnK : ¬ P K := by
    intro h
    exact (srv_safe_hash_iff p mask pin h0 target _ gt).mp h (.inr (.inr rfl))
  have pairs := (srv_safe_basic p mask pin h0 target).2.1
  have hnM : ¬ P (witNest [witPub "M1",witPub n',s,A,B] K) := by
    intro h
    apply hnK
    exact (pairs _ _).mp ((pairs _ _).mp ((pairs _ _).mp ((pairs _ _).mp ((pairs _ _).mp h).2).2).2).2 |>.2
  have hin' : Fact.EqE thy.equations thy.sig (witIn (srpGenericM1 (witPub n') s A B K)) inp := by
    change Fact.EqE thy.equations thy.sig (witIn (srpGenericM1 (srpJI e) s A (srpGenericB v (srpJB e)) (srpGenericSK A (srpGenericB v (srpJB e)) v (srpJB e)))) inp at hin
    rwa [hn',hbe] at hin
  obtain ⟨cl,hcl,hclr,hmatch⟩ := srv_find_m1 hpre n' s A B K gs gA gB gK P hE hnM hprem inp hinp hin'
  have hσcl := (srp_journal_entry_info hpre cl hcl).2.1
  obtain ⟨gclA,gclM,gclK,_⟩ := (srp_reply_goods hσcl).1
  have cg (w : String) := srp_good_valuation hσcl w .msg (by decide)
  have hshare := srv_m1_share (srp_good_ops.1 n').1 gs gA gB gK (srp_good_valuation hσcl "I" .pub (by decide)) (cg "s") gclA (cg "B") gclK hmatch
  obtain ⟨c₁,hc₁,hc₁r,haa,hOwnA⟩ := srv_client_owner hpre cl hcl hclr
  obtain ⟨a,ha⟩ := ms_isFresh _ (srp_valuation_fresh (srp_journal_entry_info hpre c₁ hc₁).2.1 "a")
  change srpJA c₁ = witFr a at ha
  have hA : witEq A (witPow witG (witFr a)) := by
    change witEq A (witPow witG (srpJA cl)) at hshare
    rwa [haa,ha] at hshare
  have hOwnB : frFact (witFr b) ∈ s₁.2.2 := by rw [← hb]; exact (srp_owned_steps hpre hs₁).2.2.1 hsr
  have hvG := (srp_good_templates.1 _ _ _ gi grs (srp_good_ops.1 p).2).2.1
  have hsk := srp_sk_cong A (witPow witG (witFr a)) B v (srpGenericVerifier (witPub n) (srpJSl rg) (witFr p)) (witFr b) gA (by rw [← ha,← haa]; exact gclA) gB gv hvG gb hA hvc
  have hk' : witEq k K := by
    change witEq k (srpGenericSK A (srpGenericB v (srpJB e)) v (srpJB e)) at hk
    rwa [hbe] at hk
  rw [ha] at hOwnA
  exact srp_matched_key_not_sent hj a b (witPub n) (srpJSl rg) (witFr p) B k ⟨c₁,hsub c₁ hc₁,hc₁r,hOwnA⟩ ⟨s₁,hsub s₁ hs₁,hsr,hOwnB⟩ (hk'.trans hsk) j hsend

namespace client_authentication_verified_aux
set_option maxHeartbeats 2500000
end client_authentication_verified_aux

open client_authentication_verified_aux in
theorem client_authentication_verified : thy.AllTraces lemma_client_authentication := by
  classical
  apply ca_formula_suffices
  intro S tr ns hr I T k i hacc
  by_cases hw : srpBefore tr i (srpPwReveal I)
  · exact Or.inr hw
  left
  obtain ⟨hist,hj⟩ := srp_run_journal hr
  obtain ⟨S₀,ns₀,pre,σ,st,inp,hpre,_,hσ,hst,hinp,hT,hI,hk,hstate,hin⟩ := srv_action_origin hj hacc
  let e : srpEntry := (rule_Server_2,σ,0)
  obtain ⟨s₁,rg,hs₁,hrg,hsr,hrr,hb₁,hTr,hIr,hv,hreg⟩ := srv_context hpre hσ hst hstate
  have hI' := hI.trans hIr
  have hT' := hT.trans hTr
  have hNoPw : ¬ ∃ l, srpAppears (tr.take i) l (srpPwReveal (srpJI rg)) := by
    rintro ⟨l,acts,hget,f,hf,hEq⟩
    apply hw
    apply (srp_before_take tr i (srpPwReveal I)).2
    exact ⟨l,acts,hget,f,hf,(show Fact.EqE thy.equations thy.sig (srpPwReveal I) (srpPwReveal (srpJI rg)) from ⟨rfl,.cons hI' .nil⟩).trans hEq⟩
  have hσr := (srp_journal_entry_info hpre rg hrg).2.1
  have hσs := (srp_journal_entry_info hpre s₁ hs₁).2.1
  obtain ⟨p,hp⟩ := ms_isFresh _ (srp_valuation_fresh hσr "pw")
  obtain ⟨b,hb⟩ := ms_isFresh _ (srp_valuation_fresh hσs "b")
  obtain ⟨n,hn⟩ := srp_valuation_public hσr "I"
  obtain ⟨n',hn'⟩ := srp_valuation_public hσ "I"
  change srpJP rg = witFr p at hp
  change srpJB s₁ = witFr b at hb
  change srpJI rg = witPub n at hn
  change srpJI e = witPub n' at hn'
  have hbe : srpJB e = witFr b := hb₁.trans hb
  have ownP : frFact (witFr p) ∈ rg.2.2 := by rw [← hp]; exact (srp_owned_steps hpre hrg).1 hrr |>.1
  have ownB : frFact (witFr b) ∈ s₁.2.2 := by rw [← hb]; exact (srp_owned_steps hpre hs₁).2.2.1 hsr
  have dn {r s : Rule} (hn : r.name ≠ s.name) : r ≠ s := fun he => hn (congrArg Rule.name he)
  have hbp : b ≠ p := by
    intro he; subst b
    exact dn (by decide : rule_Server_1.name ≠ rule_Register.name) (hsr.symm.trans ((congrArg Prod.fst (srp_journal_role_unique hpre hs₁ hrg ownB ownP)).trans hrr))
  let mask : String → Prop := (· = b)
  let A := srpJ e "A"
  let v := srpJ e "v"
  let s := srpJ e "s"
  let B := srpGenericB v (witFr b)
  let K := srpGenericSK A B v (witFr b)
  let Z := witMul A (witPow v (witHash (witPair A B)))
  have g (w : String) := srp_good_valuation hσ w .msg (by decide)
  have gA : srpGood A := g "A"
  have gv : srpGood v := g "v"
  have gs : srpGood s := g "s"
  have gb := (srp_good_ops.1 b).2
  have gB : srpGood B := srp_good_templates.2.1 _ _ gv gb
  have gt : srpGood (witPow Z (witFr b)) := srv_core_good gA gB gv gb
  have gK : srpGood K := (srp_good_ops.2.1 _ gt).1
  have grs := srp_good_valuation hσr "s" .fresh (by decide)
  have hvc : witEq v (srpGenericVerifier (witPub n) (srpJSl rg) (witFr p)) := by
    change witEq v (srpGenericVerifier (srpJI rg) (srpJSl rg) (srpJP rg)) at hv
    rwa [hn,hp] at hv
  let gi := (srp_good_ops.1 n).1
  let pin := srpPin (witPub n) p gi
  let h0 := srpH0 (witPub n) p gi
  let target := srpC (witPow Z (witFr b)) gt
  let P := caRSafe p mask pin h0 target
  have hnCore : ¬ P (witPow Z (witFr b)) := caR_critical p mask (witPub n) gi Z (witFr b) gt A B v (srpJSl rg) b gA gB grs gv hvc rfl hbp rfl
  obtain ⟨hE,hprem⟩ := caR_prefix hpre p n b hrg hs₁ hrr hsr hp hn hb hNoPw Z (witFr b) gt hnCore
  have hnK : ¬ P K := by
    intro h
    exact (caR_safe_hash_iff p mask pin h0 target _ gt).mp h (.inr (.inr rfl))
  have pairs := (caR_safe_basic p mask pin h0 target).2.1
  have hnM : ¬ P (witNest [witPub "M1",witPub n',s,A,B] K) := by
    intro h
    apply hnK
    exact (pairs _ _).mp ((pairs _ _).mp ((pairs _ _).mp ((pairs _ _).mp ((pairs _ _).mp h).2).2).2).2 |>.2
  have hin' : Fact.EqE thy.equations thy.sig (witIn (srpGenericM1 (witPub n') s A B K)) inp := by
    change Fact.EqE thy.equations thy.sig (witIn (srpGenericM1 (srpJI e) s A (srpGenericB v (srpJB e)) (srpGenericSK A (srpGenericB v (srpJB e)) v (srpJB e)))) inp at hin
    rwa [hn',hbe] at hin
  obtain ⟨cl,hcl,hclr,hmatch⟩ := srv_find_m1 hpre n' s A B K gs gA gB gK P hE hnM hprem inp hinp hin'
  have hσcl := (srp_journal_entry_info hpre cl hcl).2.1
  obtain ⟨gclA,_,gclK,_⟩ := (srp_reply_goods hσcl).1
  have cg (w : String) := srp_good_valuation hσcl w .msg (by decide)
  have gclI := srp_good_valuation hσcl "I" .pub (by decide)
  obtain ⟨hclI,_,hclK⟩ := ca_m1_match (srp_good_ops.1 n').1 gs gA gB gK gclI (cg "s") gclA (cg "B") gclK hmatch
  obtain ⟨c₁,rg',hc₁,hrg',hc₁r,hrg'r,_,hclS,hclP,haa,ownA⟩ := ca_client_context hpre hcl hclr
  have hσr' := (srp_journal_entry_info hpre rg' hrg').2.1
  obtain ⟨p',hp'⟩ := ms_isFresh _ (srp_valuation_fresh hσr' "pw")
  change srpJP rg' = witFr p' at hp'
  have ownP' : frFact (witFr p') ∈ rg'.2.2 := by rw [← hp']; exact (srp_owned_steps hpre hrg').1 hrg'r |>.1
  have passwords : p' = p := by
    by_contra hpp
    let X := srpGenericX (srpJI cl) (srpJ cl "s") (witFr p')
    let a := srpJA cl
    let C := srpJ cl "B"
    let E := caREval p mask pin h0 target
    have evalX (q : Bool) : E q X = (fun _ => (caDiag true,caUnit)) := (caR_X_eval p mask (witPub n) gi Z (witFr b) gt).2 (srpJI cl) (srpJ cl "s") p' gclI (cg "s") hpp q
    have safeX : P X := by
      refine ⟨(evalX false).trans (evalX true).symm, fun w => ?_⟩
      change caBase (E false X w).2
      rw [evalX false]; exact ⟨rfl,rfl,rfl⟩
    have gX := (srp_good_templates.1 _ _ _ gclI (cg "s") (srp_good_ops.1 p').2).1
    have ga := srp_good_valuation hσcl "a" .fresh (by decide)
    obtain ⟨a',ha'⟩ := ms_isFresh _ (srp_valuation_fresh hσcl "a")
    change srpJA cl = witFr a' at ha'
    have ha'' : srpJA c₁ = witFr a' := haa.symm.trans ha'
    rw [ha''] at ownA
    have safea : P a := by
      change P (srpJA cl)
      rw [ha']
      apply (caR_safe_basic p mask pin h0 target).2.2.2
      · intro ea; subst a'
        exact dn (by decide : rule_Client_1.name ≠ rule_Register.name) (hc₁r.symm.trans ((congrArg Prod.fst (srp_journal_role_unique hpre hc₁ hrg ownA ownP)).trans hrr))
      · intro ea
        change a' = b at ea
        subst a'
        exact dn (by decide : rule_Client_1.name ≠ rule_Server_1.name) (hc₁r.symm.trans ((congrArg Prod.fst (srp_journal_role_unique hpre hc₁ hs₁ ownA ownB)).trans hsr))
    have safeB : P C := (pairs _ _).mp (srp_client_input_safe hpre hcl hclr P hprem) |>.2
    obtain ⟨gcc,hcc⟩ := caR_client_core p mask (witPub n) gi Z (witFr b) gt hnCore X a C gX ga (cg "B") safeX safea safeB
    have pw : witEq (srpJ cl "pw") (witFr p') := by rwa [hp'] at hclP
    have hcEq : witEq (srpJCKey cl) (witHash (caCCore X a C)) := srp_ck_cong _ _ _ _ _ _ _ gclI gclI (cg "s") (cg "pw") (srp_good_ops.1 p').2 ga (cg "B") (EqE.refl _) pw
    have hg : witEq (witPow Z (witFr b)) (caCCore X a C) := srp_hash_inj_ground gt.1 gcc.1 gt.2 gcc.2 (hclK.trans hcEq)
    exact hnCore ((hE hg).mpr hcc)
  have hg' : rg' = rg := by
    rw [passwords] at ownP'
    exact srp_journal_role_unique hpre hrg' hrg ownP' ownP
  have hk' : witEq k K := by
    change witEq k (srpGenericSK A (srpGenericB v (srpJB e)) v (srpJB e)) at hk
    rwa [hbe] at hk
  have hic : witEq I (srpJI cl) := hI.trans ((EqE.of_eq hn').trans hclI)
  have htc : witEq T (srpJS cl) := hT'.trans ((EqE.of_eq (congrArg srpJS hg'.symm)).trans hclS.symm)
  exact (srp_before_take tr i (caConfirm I T k)).2 (ca_before_confirm hpre hcl hclr hic htc (hk'.trans hclK))

theorem server_authentication_verified : thy.AllTraces lemma_server_authentication := by
  classical
  apply sa_formula_suffices
  intro S tr ns hr I T k i hacc
  by_cases hPw : srpBefore tr i (srpPwReveal I)
  · exact Or.inl (Or.inr hPw)
  by_cases hVer : srpBefore tr i (srpVerifierReveal T I)
  · exact Or.inr hVer
  apply Or.inl
  apply Or.inl
  apply (srp_before_take tr i (srvAccept T I k)).2
  obtain ⟨hist,hj⟩ := srp_run_journal hr
  obtain ⟨X,ys,pre,A,m,z,c,inp,hpre,_,hc,hinp,hkz,hstage,hin,gA,gm,gz⟩ := srp_journal_accept_origin hj hacc
  obtain ⟨e,c₁,rg,he,hc₁,hrg,hre,hrc₁,hrgr,hI,hT,hie,hpe,hae,hAe,hme,hze⟩ := srp_client_journal_context hpre hc hstage
  have hNoPw : ¬ ∃ l, srpAppears (tr.take i) l (srpPwReveal (srpJI rg)) := by
    rintro ⟨l,acts,hget,f,hf,hEq⟩
    apply hPw
    apply (srp_before_take tr i (srpPwReveal I)).2
    exact ⟨l,acts,hget,f,hf,(show Fact.EqE thy.equations thy.sig (srpPwReveal I) (srpPwReveal (srpJI rg)) from ⟨rfl,.cons hI .nil⟩).trans hEq⟩
  have hNoVer : ¬ ∃ l, srpAppears (tr.take i) l (srpVerifierReveal (srpJS rg) (srpJI rg)) := by
    rintro ⟨l,acts,hget,f,hf,hEq⟩
    apply hVer
    apply (srp_before_take tr i (srpVerifierReveal T I)).2
    exact ⟨l,acts,hget,f,hf,(show Fact.EqE thy.equations thy.sig (srpVerifierReveal T I) (srpVerifierReveal (srpJS rg) (srpJI rg)) from ⟨rfl,.cons hT (.cons hI .nil)⟩).trans hEq⟩
  have hσg := (srp_journal_entry_info hpre rg hrg).2.1
  have hσc := (srp_journal_entry_info hpre c₁ hc₁).2.1
  obtain ⟨p,hp⟩ := ms_isFresh _ (srp_valuation_fresh hσg "pw")
  obtain ⟨a,ha⟩ := ms_isFresh _ (srp_valuation_fresh hσc "a")
  obtain ⟨n,hn⟩ := srp_valuation_public hσg "I"
  change srpJP rg = witFr p at hp
  change srpJA c₁ = witFr a at ha
  change srpJI rg = witPub n at hn
  let P := srpProtected a p (srpMasked pre p) (srpPin (witPub n) p (srp_good_ops.1 n).1) (srpH0 (witPub n) p (srp_good_ops.1 n).1)
  obtain ⟨hE,hpairs,hprem,hShare,hnK⟩ := sa_client_key_not_protected hpre he hc₁ hrg hre hrc₁ hrgr hie hpe hae a p n hp hn ha hNoPw hNoVer
  obtain ⟨sv,hsv,hsvr,hAsh,hK⟩ := sa_reply_match hpre he gA gm gz hAe hme hze hinp hin P hE hpairs hprem hnK
  have hAsv := (hE _ _ hAsh).mp hShare
  have hnKsv : ¬ P (srpJSKey sv) := fun h => hnK ((hE _ _ hK).mpr h)
  obtain ⟨hTsv,hIsv⟩ := sa_check_registry hpre hc₁ hrg hsv hrc₁ hrgr hsvr a p n ha hp hAsv hnKsv
  exact sa_server_event hpre hsv hsvr (hI.trans hIsv.symm) (hT.trans hTsv.symm) (hkz.trans (hze.trans hK))

end LM_SRP6a

#print axioms LM_SRP6a.MSR_verified
#print axioms LM_SRP6a.executable_verified
#print axioms LM_SRP6a.client_key_secrecy_verified
#print axioms LM_SRP6a.server_key_secrecy_verified
#print axioms LM_SRP6a.client_authentication_verified
#print axioms LM_SRP6a.server_authentication_verified
