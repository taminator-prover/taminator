import TamarinLib
open TamarinLib

namespace LM_ECC_DAA

/-- Tamarin rule:
  rule ChanOut_S [colour=ffffff]:
      [ Out_S( $A, $B, x ), !F_Paired( $A, $B ) ]
    --[ ChanOut_S( $A, $B, x ) ]->
      [ Sec( $A, $B, x ) ]
-/

def rule_ChanOut_S : Rule where
  name := "ChanOut_S"
  prems := ([⟨⟨"Out_S", false, 3⟩, [.var ⟨"A", .pub⟩, .var ⟨"B", .pub⟩, .var ⟨"x", .msg⟩]⟩,
     ⟨⟨"F_Paired", true, 2⟩, [.var ⟨"A", .pub⟩, .var ⟨"B", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"ChanOut_S", false, 3⟩, [.var ⟨"A", .pub⟩, .var ⟨"B", .pub⟩, .var ⟨"x", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Sec", false, 3⟩, [.var ⟨"A", .pub⟩, .var ⟨"B", .pub⟩, .var ⟨"x", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ChanIn_S [colour=ffffff]:
      [ Sec( $A, $B, x ) ]
    --[ ChanIn_S( $A, $B, x ) ]->
      [ In_S( $A, $B, x ) ]
-/

def rule_ChanIn_S : Rule where
  name := "ChanIn_S"
  prems := ([⟨⟨"Sec", false, 3⟩, [.var ⟨"A", .pub⟩, .var ⟨"B", .pub⟩, .var ⟨"x", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"ChanIn_S", false, 3⟩, [.var ⟨"A", .pub⟩, .var ⟨"B", .pub⟩, .var ⟨"x", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"In_S", false, 3⟩, [.var ⟨"A", .pub⟩, .var ⟨"B", .pub⟩, .var ⟨"x", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ISSUER_SETUP:
    let
      ipk	= pk( ~isk )
    in
      [
          Fr( ~Ki )
        , Fr( ~P1 )
        , Fr( ~isk )
        , Fr( ~bottom )
      ]
    --[
          IssuerInit(  )
        , UniqueExecJoin( 'ISSUER_SETUP' )
      ]->
      [
          !F_IssuerSK( $I, ~isk )
        , !F_IssuerPK( $I, ipk )
        , !F_IssuerKi( $I, ~Ki )
        , !F_IssuerGenerator( $I, ~P1 )
        , !F_BSN( $I, ~bottom )
        , Out( < ipk, ~Ki, ~P1, ~bottom > )
      ]
-/

def rule_ISSUER_SETUP : Rule where
  name := "ISSUER_SETUP"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"Ki", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"P1", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"isk", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"bottom", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"IssuerInit", false, 0⟩, []⟩,
     ⟨⟨"UniqueExecJoin", false, 1⟩, [.const (.pub "ISSUER_SETUP")]⟩] : List Fact)
  concs := ([⟨⟨"F_IssuerSK", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"isk", .fresh⟩]⟩,
     ⟨⟨"F_IssuerPK", true, 2⟩, [.var ⟨"I", .pub⟩, .app ⟨"pk", 1⟩ [.var ⟨"isk", .fresh⟩]]⟩,
     ⟨⟨"F_IssuerKi", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"Ki", .fresh⟩]⟩,
     ⟨⟨"F_IssuerGenerator", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"P1", .fresh⟩]⟩,
     ⟨⟨"F_BSN", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"bottom", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"isk", .fresh⟩], .app ⟨"pair", 2⟩ [.var ⟨"Ki", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"P1", .fresh⟩, .var ⟨"bottom", .fresh⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule ISSUER_KEY_REVEAL:
       [ !F_IssuerSK( $I, isk ) ]
     --[ IssuerKeyReveal( $I ) ]->
       [ Out( isk ) ]
-/

def rule_ISSUER_KEY_REVEAL : Rule where
  name := "ISSUER_KEY_REVEAL"
  prems := ([⟨⟨"F_IssuerSK", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"isk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"IssuerKeyReveal", false, 1⟩, [.var ⟨"I", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"isk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule PLATFORM_CORRUPT:
      [
          !F_PSEk( $PS, sk_ek )
        , !F_PSPkEk( $PS, pk_ek )
      ]
    --[ RevealEK( $PS ) ]->
      [ Out( < sk_ek, pk_ek > ) ]
-/

def rule_PLATFORM_CORRUPT : Rule where
  name := "PLATFORM_CORRUPT"
  prems := ([⟨⟨"F_PSEk", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"sk_ek", .msg⟩]⟩,
     ⟨⟨"F_PSPkEk", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"pk_ek", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"RevealEK", false, 1⟩, [.var ⟨"PS", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"sk_ek", .msg⟩, .var ⟨"pk_ek", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule REVEAL_TSK:
      [ !F_PSTsk( $PS, tsk ) ]
    --[
          RevealTsk( $PS )
        , RevealPSTsk( $PS, tsk )
      ]->
      [
          Out( <$PS, tsk> )
        , !RevealedPSTsk( $PS, tsk )
      ]
-/

def rule_REVEAL_TSK : Rule where
  name := "REVEAL_TSK"
  prems := ([⟨⟨"F_PSTsk", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"tsk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"RevealTsk", false, 1⟩, [.var ⟨"PS", .pub⟩]⟩,
     ⟨⟨"RevealPSTsk", false, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"tsk", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PS", .pub⟩, .var ⟨"tsk", .msg⟩]]⟩,
     ⟨⟨"RevealedPSTsk", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"tsk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule PLATFORM_SETUP:
    let
      pk_ek = pk( ~sk_ek )
    in
      [
          Fr( ~sk_ek )
      ]
    --[
          PlatformInit( )
        , PlatformStart( $AS, $PS )
        , Create( $PS )
        , Neq( $AS, $PS )
        , UniqueExecJoin( 'PLATFORM_SETUP' )
        , Unique_Pairing( $PS )
        , Unique_Pairing( $AS )
      ]->
      [
          !F_PSEk( $PS, ~sk_ek )
        , !F_PSPkEk( $PS, pk_ek )
        , !F_Paired( $PS, $AS )
        , !F_Paired( $AS, $PS )
        , St_PlatformInit( $AS, $PS )
        , Out( pk_ek )
      ]
-/

def rule_PLATFORM_SETUP : Rule where
  name := "PLATFORM_SETUP"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"sk_ek", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"PlatformInit", false, 0⟩, []⟩,
     ⟨⟨"PlatformStart", false, 2⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩]⟩,
     ⟨⟨"Create", false, 1⟩, [.var ⟨"PS", .pub⟩]⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩]⟩,
     ⟨⟨"UniqueExecJoin", false, 1⟩, [.const (.pub "PLATFORM_SETUP")]⟩,
     ⟨⟨"Unique_Pairing", false, 1⟩, [.var ⟨"PS", .pub⟩]⟩,
     ⟨⟨"Unique_Pairing", false, 1⟩, [.var ⟨"AS", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"F_PSEk", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"sk_ek", .fresh⟩]⟩,
     ⟨⟨"F_PSPkEk", true, 2⟩, [.var ⟨"PS", .pub⟩, .app ⟨"pk", 1⟩ [.var ⟨"sk_ek", .fresh⟩]]⟩,
     ⟨⟨"F_Paired", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"AS", .pub⟩]⟩,
     ⟨⟨"F_Paired", true, 2⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩]⟩,
     ⟨⟨"St_PlatformInit", false, 2⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"sk_ek", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule ISSUER_JOIN_ONE:
    let
      msg   = aenc( < 'ISSUER_REQ', ~km, ~ni >, pk_ek )
    in
      [
          Fr( ~ni )
        , Fr( ~km )
        , !F_PSPkEk( $PS, pk_ek )
        , !F_IssuerPK( $I, ipk )
        , St_PlatformInit( $AS, $PS )
      ]
    --[
          UniqueExecJoin( 'ISSUER_JOIN_ONE' )
        , IssuerJoinOne( )
        , Create( $I )
      ]->
      [
          Out( msg )
        , St_ISSUER_JOIN_ONE( $I, $PS, ~km, ~ni )
      ]
-/

def rule_ISSUER_JOIN_ONE : Rule where
  name := "ISSUER_JOIN_ONE"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"ni", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"km", .fresh⟩]⟩,
     ⟨⟨"F_PSPkEk", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"pk_ek", .msg⟩]⟩,
     ⟨⟨"F_IssuerPK", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"ipk", .msg⟩]⟩,
     ⟨⟨"St_PlatformInit", false, 2⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"UniqueExecJoin", false, 1⟩, [.const (.pub "ISSUER_JOIN_ONE")]⟩,
     ⟨⟨"IssuerJoinOne", false, 0⟩, []⟩,
     ⟨⟨"Create", false, 1⟩, [.var ⟨"I", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "ISSUER_REQ"), .app ⟨"pair", 2⟩ [.var ⟨"km", .fresh⟩, .var ⟨"ni", .fresh⟩]], .var ⟨"pk_ek", .msg⟩]]⟩,
     ⟨⟨"St_ISSUER_JOIN_ONE", false, 4⟩, [.var ⟨"I", .pub⟩, .var ⟨"PS", .pub⟩, .var ⟨"km", .fresh⟩, .var ⟨"ni", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule AS_JOIN_ONE:
    let
      msg   = aenc( < 'ISSUER_REQ', km, ni >, pk_ek )
    in
      [ In( msg ) ]
    --[
          UniqueExecJoin( 'AS_JOIN_ONE' )
        , ASJoinOne( )
      ]->
      [ Out_S( $AS, $PS, msg ) ]
-/

def rule_AS_JOIN_ONE : Rule where
  name := "AS_JOIN_ONE"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "ISSUER_REQ"), .app ⟨"pair", 2⟩ [.var ⟨"km", .msg⟩, .var ⟨"ni", .msg⟩]], .var ⟨"pk_ek", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"UniqueExecJoin", false, 1⟩, [.const (.pub "AS_JOIN_ONE")]⟩,
     ⟨⟨"ASJoinOne", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out_S", false, 3⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "ISSUER_REQ"), .app ⟨"pair", 2⟩ [.var ⟨"km", .msg⟩, .var ⟨"ni", .msg⟩]], .var ⟨"pk_ek", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule PS_JOIN_ONE:
    let
      tsk     = PRF( ~DAASeed, Ki, ~cnt )
      pk_ek   = pk( sk_ek )
      msg     = aenc( < 'ISSUER_REQ', km, ni >, pk_ek )
      Q2      = multp( P1, tsk )
      U       = U( ~u, P1 )
      v       = H2( pk_ek, P1, Q2, U, ipk, ni )
      w       = plus( ~u, multp( v, tsk ) )
      gamma   = MAC( < 'gamma', P1, Q2, v, w >, km )
    in
      [
          In_S( $AS, $PS, msg )
        , Fr( ~DAASeed )
        , Fr( ~cnt )
        , !F_IssuerKi( $I, Ki )
        , !F_PSEk( $PS, sk_ek )
        , !F_IssuerPK( $I, ipk )
        , !F_IssuerGenerator( $I, P1 )
        , Fr( ~u )
      ]
    --[
          UniqueExecJoin( 'PS_JOIN_ONE' )
        , DeriveTsk( tsk )
        , PSJoinOne( )
      ]->
      [
          Out_S( $PS, $AS, < 'PS_RESP_OUT', Q2, v, w, gamma > )
        , !F_PSDaaSeed( $PS, ~DAASeed )
        , !F_PSCnt( $PS, ~cnt )
        , !F_PSTsk( $PS, tsk )
      ]
-/

def rule_PS_JOIN_ONE : Rule where
  name := "PS_JOIN_ONE"
  prems := ([⟨⟨"In_S", false, 3⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "ISSUER_REQ"), .app ⟨"pair", 2⟩ [.var ⟨"km", .msg⟩, .var ⟨"ni", .msg⟩]], .app ⟨"pk", 1⟩ [.var ⟨"sk_ek", .msg⟩]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"DAASeed", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"cnt", .fresh⟩]⟩,
     ⟨⟨"F_IssuerKi", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"Ki", .msg⟩]⟩,
     ⟨⟨"F_PSEk", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"sk_ek", .msg⟩]⟩,
     ⟨⟨"F_IssuerPK", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"ipk", .msg⟩]⟩,
     ⟨⟨"F_IssuerGenerator", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"P1", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"u", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"UniqueExecJoin", false, 1⟩, [.const (.pub "PS_JOIN_ONE")]⟩,
     ⟨⟨"DeriveTsk", false, 1⟩, [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .fresh⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .fresh⟩]]⟩,
     ⟨⟨"PSJoinOne", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out_S", false, 3⟩, [.var ⟨"PS", .pub⟩, .var ⟨"AS", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "PS_RESP_OUT"), .app ⟨"pair", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .fresh⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"H2", 6⟩ [.app ⟨"pk", 1⟩ [.var ⟨"sk_ek", .msg⟩], .var ⟨"P1", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .fresh⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .fresh⟩]], .app ⟨"U", 2⟩ [.var ⟨"u", .fresh⟩, .var ⟨"P1", .msg⟩], .var ⟨"ipk", .msg⟩, .var ⟨"ni", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"plus", 2⟩ [.var ⟨"u", .fresh⟩, .app ⟨"multp", 2⟩ [.app ⟨"H2", 6⟩ [.app ⟨"pk", 1⟩ [.var ⟨"sk_ek", .msg⟩], .var ⟨"P1", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .fresh⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .fresh⟩]], .app ⟨"U", 2⟩ [.var ⟨"u", .fresh⟩, .var ⟨"P1", .msg⟩], .var ⟨"ipk", .msg⟩, .var ⟨"ni", .msg⟩], .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .fresh⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .fresh⟩]]], .app ⟨"MAC", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "gamma"), .app ⟨"pair", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .fresh⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"H2", 6⟩ [.app ⟨"pk", 1⟩ [.var ⟨"sk_ek", .msg⟩], .var ⟨"P1", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .fresh⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .fresh⟩]], .app ⟨"U", 2⟩ [.var ⟨"u", .fresh⟩, .var ⟨"P1", .msg⟩], .var ⟨"ipk", .msg⟩, .var ⟨"ni", .msg⟩], .app ⟨"plus", 2⟩ [.var ⟨"u", .fresh⟩, .app ⟨"multp", 2⟩ [.app ⟨"H2", 6⟩ [.app ⟨"pk", 1⟩ [.var ⟨"sk_ek", .msg⟩], .var ⟨"P1", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .fresh⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .fresh⟩]], .app ⟨"U", 2⟩ [.var ⟨"u", .fresh⟩, .var ⟨"P1", .msg⟩], .var ⟨"ipk", .msg⟩, .var ⟨"ni", .msg⟩], .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .fresh⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .fresh⟩]]]]]]], .var ⟨"km", .msg⟩]]]]]]⟩,
     ⟨⟨"F_PSDaaSeed", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"DAASeed", .fresh⟩]⟩,
     ⟨⟨"F_PSCnt", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"cnt", .fresh⟩]⟩,
     ⟨⟨"F_PSTsk", true, 2⟩, [.var ⟨"PS", .pub⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .fresh⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule AS_JOIN_TWO:
      [ In_S( $PS, $AS, < 'PS_RESP_OUT', Q2, v, w, gamma > ) ]
    --[
          UniqueExecJoin( 'AS_JOIN_TWO' )
        , ASJoinTwo( )
      ]->
      [ Out( < 'PS_RESP', Q2, v, w, gamma > ) ]
-/

def rule_AS_JOIN_TWO : Rule where
  name := "AS_JOIN_TWO"
  prems := ([⟨⟨"In_S", false, 3⟩, [.var ⟨"PS", .pub⟩, .var ⟨"AS", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "PS_RESP_OUT"), .app ⟨"pair", 2⟩ [.var ⟨"Q2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"v", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"w", .msg⟩, .var ⟨"gamma", .msg⟩]]]]]⟩] : List Fact)
  acts := ([⟨⟨"UniqueExecJoin", false, 1⟩, [.const (.pub "AS_JOIN_TWO")]⟩,
     ⟨⟨"ASJoinTwo", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "PS_RESP"), .app ⟨"pair", 2⟩ [.var ⟨"Q2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"v", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"w", .msg⟩, .var ⟨"gamma", .msg⟩]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule ISSUER_JOIN_TWO:
    let
      gamma   = MAC( < 'gamma', P1, Q2, v, w >, km )
      msg     = < 'gamma', P1, Q2, v, w >
      wP1     = multp( w, P1 )
      vQ2     = multp( v, Q2 )
      UPrime  = minus( wP1, vQ2 )
      vPrime  = H2( pk_ek, P1, Q2, calcU( UPrime ), ipk, ni )
      A       = multp( ~creRandom, P1 )
      B       = multp( isk, A )
      C       = plus( multp( isk, A ), multp( multp( ~creRandom, isk ), Q2 ) )
      cre     = < A, B, C >
    in
      [
          In( < 'PS_RESP', Q2, v, w, gamma > )
        , St_ISSUER_JOIN_ONE( $I, $PS, km, ni )
        , Fr( ~creRandom )
        , !F_IssuerSK( $I, isk )
        , !F_IssuerPK( $I, ipk )
        , !F_IssuerGenerator( $I, P1 )
        , !F_PSPkEk( $PS, pk_ek )
      ]
    --[
          Eq( verifyMAC( msg, gamma, km ), accept )
        , Eq( v, vPrime )
        , IssuerJoinTwo(  )
        , UniqueExecJoin( 'ISSUER_JOIN_TWO' )
        , Running( $PS, $I, < 'creI', A, B, C > )
        , Honest( $I )
        , Honest( $PS )
      ]->
      [  Out( aenc( < 'creI', cre >, pk_ek ) ) ]
-/

def rule_ISSUER_JOIN_TWO : Rule where
  name := "ISSUER_JOIN_TWO"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "PS_RESP"), .app ⟨"pair", 2⟩ [.var ⟨"Q2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"v", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"w", .msg⟩, .app ⟨"MAC", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "gamma"), .app ⟨"pair", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Q2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"v", .msg⟩, .var ⟨"w", .msg⟩]]]], .var ⟨"km", .msg⟩]]]]]]⟩,
     ⟨⟨"St_ISSUER_JOIN_ONE", false, 4⟩, [.var ⟨"I", .pub⟩, .var ⟨"PS", .pub⟩, .var ⟨"km", .msg⟩, .var ⟨"ni", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"creRandom", .fresh⟩]⟩,
     ⟨⟨"F_IssuerSK", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"isk", .msg⟩]⟩,
     ⟨⟨"F_IssuerPK", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"ipk", .msg⟩]⟩,
     ⟨⟨"F_IssuerGenerator", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"P1", .msg⟩]⟩,
     ⟨⟨"F_PSPkEk", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"pk_ek", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Eq", false, 2⟩, [.app ⟨"verifyMAC", 3⟩ [.app ⟨"pair", 2⟩ [.const (.pub "gamma"), .app ⟨"pair", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Q2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"v", .msg⟩, .var ⟨"w", .msg⟩]]]], .app ⟨"MAC", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "gamma"), .app ⟨"pair", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Q2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"v", .msg⟩, .var ⟨"w", .msg⟩]]]], .var ⟨"km", .msg⟩], .var ⟨"km", .msg⟩], .app ⟨"accept", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"v", .msg⟩, .app ⟨"H2", 6⟩ [.var ⟨"pk_ek", .msg⟩, .var ⟨"P1", .msg⟩, .var ⟨"Q2", .msg⟩, .app ⟨"calcU", 1⟩ [.app ⟨"minus", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"w", .msg⟩, .var ⟨"P1", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"v", .msg⟩, .var ⟨"Q2", .msg⟩]]], .var ⟨"ipk", .msg⟩, .var ⟨"ni", .msg⟩]]⟩,
     ⟨⟨"IssuerJoinTwo", false, 0⟩, []⟩,
     ⟨⟨"UniqueExecJoin", false, 1⟩, [.const (.pub "ISSUER_JOIN_TWO")]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"PS", .pub⟩, .var ⟨"I", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "creI"), .app ⟨"pair", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"creRandom", .fresh⟩, .var ⟨"P1", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .fresh⟩, .var ⟨"P1", .msg⟩]], .app ⟨"plus", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .fresh⟩, .var ⟨"P1", .msg⟩]], .app ⟨"multp", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"creRandom", .fresh⟩, .var ⟨"isk", .msg⟩], .var ⟨"Q2", .msg⟩]]]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"I", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"PS", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "creI"), .app ⟨"pair", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"creRandom", .fresh⟩, .var ⟨"P1", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .fresh⟩, .var ⟨"P1", .msg⟩]], .app ⟨"plus", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .fresh⟩, .var ⟨"P1", .msg⟩]], .app ⟨"multp", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"creRandom", .fresh⟩, .var ⟨"isk", .msg⟩], .var ⟨"Q2", .msg⟩]]]]], .var ⟨"pk_ek", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule AS_JOIN_THREE:
      [ In( aenc( < 'creI', cre >, pk_ek ) ) ]
    --[
          ASJoinThree( )
        , UniqueExecJoin( 'AS_JOIN_THREE' )
      ]->
      [ Out_S( $AS, $PS, aenc( < 'creI', cre >, pk_ek ) ) ]
-/

def rule_AS_JOIN_THREE : Rule where
  name := "AS_JOIN_THREE"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "creI"), .var ⟨"cre", .msg⟩], .var ⟨"pk_ek", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"ASJoinThree", false, 0⟩, []⟩,
     ⟨⟨"UniqueExecJoin", false, 1⟩, [.const (.pub "AS_JOIN_THREE")]⟩] : List Fact)
  concs := ([⟨⟨"Out_S", false, 3⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "creI"), .var ⟨"cre", .msg⟩], .var ⟨"pk_ek", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule PS_JOIN_TWO:
    let
      pk_ek   = pk( sk_ek )
      tsk     = PRF( DAASeed, Ki, cnt )
      creI    = < A, B, C >
      D       = multp( tsk, B )
      cre     = < A, B, C, D >
    in
      [
          In_S( $AS, $PS, aenc( < 'creI', creI >, pk_ek ) )
        , !F_PSEk( $PS, sk_ek )
        , !F_PSTsk( $PS, tsk )
      ]
    --[
          PSJoinTwo( )
        , UniqueExecJoin( 'PS_JOIN_TWO' )
      ]->
      [ Out_S( $PS, $AS, < 'cre', cre > ) ]
-/

def rule_PS_JOIN_TWO : Rule where
  name := "PS_JOIN_TWO"
  prems := ([⟨⟨"In_S", false, 3⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "creI"), .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"B", .msg⟩, .var ⟨"C", .msg⟩]]], .app ⟨"pk", 1⟩ [.var ⟨"sk_ek", .msg⟩]]]⟩,
     ⟨⟨"F_PSEk", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"sk_ek", .msg⟩]⟩,
     ⟨⟨"F_PSTsk", true, 2⟩, [.var ⟨"PS", .pub⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"PSJoinTwo", false, 0⟩, []⟩,
     ⟨⟨"UniqueExecJoin", false, 1⟩, [.const (.pub "PS_JOIN_TWO")]⟩] : List Fact)
  concs := ([⟨⟨"Out_S", false, 3⟩, [.var ⟨"PS", .pub⟩, .var ⟨"AS", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "cre"), .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"B", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .var ⟨"B", .msg⟩]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule AS_JOIN_FOUR:
    let
      cre     = < A, B, C, D >
    in
      [
          In_S( $PS, $AS, < 'cre', cre > )
        , !F_IssuerPK( $I, ipk )
      ]
    --[
          ASJoinFour( )
        , UniqueExecJoin( 'AS_JOIN_FOUR' )
        , Honest( $PS )
        , Honest( $I )
        , Eq( verifyCre( A, B, C, D, ipk ), accept )
        , Commit( $I, $PS, < 'creI', A, B, C > )
        , Secret( $I, $PS, <A, B, C> )
      ]->
      [ !F_ASCre( $AS, $PS, cre ) ]
-/

def rule_AS_JOIN_FOUR : Rule where
  name := "AS_JOIN_FOUR"
  prems := ([⟨⟨"In_S", false, 3⟩, [.var ⟨"PS", .pub⟩, .var ⟨"AS", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "cre"), .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"B", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"D", .msg⟩]]]]]⟩,
     ⟨⟨"F_IssuerPK", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"ipk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"ASJoinFour", false, 0⟩, []⟩,
     ⟨⟨"UniqueExecJoin", false, 1⟩, [.const (.pub "AS_JOIN_FOUR")]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"PS", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"I", .pub⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verifyCre", 5⟩ [.var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"C", .msg⟩, .var ⟨"D", .msg⟩, .var ⟨"ipk", .msg⟩], .app ⟨"accept", 0⟩ []]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"I", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "creI"), .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"B", .msg⟩, .var ⟨"C", .msg⟩]]]]⟩,
     ⟨⟨"Secret", false, 3⟩, [.var ⟨"I", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"B", .msg⟩, .var ⟨"C", .msg⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"F_ASCre", true, 3⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"B", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"D", .msg⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule VERIFIER_SIGN_ONE:
    let
      msg = < 'V1', ~nv, ~m >
    in
      [ Fr( ~nv ), Fr( ~m ) ]
    --[
          VerifierSignOne( )
        , UniqueExecSign( 'VERIFIER_SIGN_ONE' )
        , Send( $V, ~nv )
      ]->
      [
          Out( msg )
        , St_VERIFIER_SIGN_1( $V, ~nv, ~m )
      ]
-/

def rule_VERIFIER_SIGN_ONE : Rule where
  name := "VERIFIER_SIGN_ONE"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"nv", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"m", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"VerifierSignOne", false, 0⟩, []⟩,
     ⟨⟨"UniqueExecSign", false, 1⟩, [.const (.pub "VERIFIER_SIGN_ONE")]⟩,
     ⟨⟨"Send", false, 2⟩, [.var ⟨"V", .pub⟩, .var ⟨"nv", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "V1"), .app ⟨"pair", 2⟩ [.var ⟨"nv", .fresh⟩, .var ⟨"m", .fresh⟩]]]⟩,
     ⟨⟨"St_VERIFIER_SIGN_1", false, 3⟩, [.var ⟨"V", .pub⟩, .var ⟨"nv", .fresh⟩, .var ⟨"m", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule AS_SIGN_ONE:
    let
      msg     = < 'V1', nv, m >
      cre     = < A, B, C, D >
      R       = multp( ~l, A )
      S       = multp( ~l, B )
      T       = multp( ~l, C )
      W       = multp( ~l, D )
      c       = H3( R, S, T, W, nv )
      PSSign  = < 'PSSign', c, ~J, S, m, bsn >
    in
      [
          In( msg )
        , !F_BSN( $I, bsn )
        , Fr( ~J )
        , Fr( ~l )
        , !F_ASCre( $AS, $PS, cre )
        , Fr( ~sid )
      ]
    --[
          ASSignOne( )
        , UniqueExecSign( 'AS_SIGN_ONE' )
      ]->
      [
          Out_S( $AS, $PS, < ~sid, PSSign > )
        , St_AS_SIGN_ONE( ~sid, $AS, R, S, T, W, ~J, nv, m )
      ]
-/

def rule_AS_SIGN_ONE : Rule where
  name := "AS_SIGN_ONE"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "V1"), .app ⟨"pair", 2⟩ [.var ⟨"nv", .msg⟩, .var ⟨"m", .msg⟩]]]⟩,
     ⟨⟨"F_BSN", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"bsn", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"J", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"l", .fresh⟩]⟩,
     ⟨⟨"F_ASCre", true, 3⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"B", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"D", .msg⟩]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"sid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"ASSignOne", false, 0⟩, []⟩,
     ⟨⟨"UniqueExecSign", false, 1⟩, [.const (.pub "AS_SIGN_ONE")]⟩] : List Fact)
  concs := ([⟨⟨"Out_S", false, 3⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSSign"), .app ⟨"pair", 2⟩ [.app ⟨"H3", 5⟩ [.app ⟨"multp", 2⟩ [.var ⟨"l", .fresh⟩, .var ⟨"A", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"l", .fresh⟩, .var ⟨"B", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"l", .fresh⟩, .var ⟨"C", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"l", .fresh⟩, .var ⟨"D", .msg⟩], .var ⟨"nv", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"J", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"l", .fresh⟩, .var ⟨"B", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"m", .msg⟩, .var ⟨"bsn", .msg⟩]]]]]]]⟩,
     ⟨⟨"St_AS_SIGN_ONE", false, 9⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"AS", .pub⟩, .app ⟨"multp", 2⟩ [.var ⟨"l", .fresh⟩, .var ⟨"A", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"l", .fresh⟩, .var ⟨"B", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"l", .fresh⟩, .var ⟨"C", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"l", .fresh⟩, .var ⟨"D", .msg⟩], .var ⟨"J", .fresh⟩, .var ⟨"nv", .msg⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule PS_SIGN_ONE:
    let
      c         = H3( R, S, T, W, nv )
      PSSign    = < 'PSSign', c, ~J, S, m, bsn >
      tsk       = PRF( DAASeed, Ki, cnt )
      K         = multp( tsk, ~J )
      R1        = multp( ~randS1, ~J )
      R2        = multp( ~randS1, S )
      h         = H4( c, m, ~J, K, bsn, R1, R2, ~nt )
      s         = s( ~randS1, tsk )
      PSResp    =  < 'PSSignResp', K, h, s, ~nt >
    in
      [
          In_S( $AS, $PS, < ~sid, PSSign > )
        , Fr( ~nt )
        , Fr( ~randS1 )
        , !F_PSTsk( $PS, tsk )
      ]
    --[
          PSSignOne( )
        , DAASign( tsk, ~J, nv )
        , UniqueExecSign( 'PS_SIGN_ONE' )
      ]->
      [ Out_S( $PS, $AS, < ~sid, PSResp > ) ]
-/

def rule_PS_SIGN_ONE : Rule where
  name := "PS_SIGN_ONE"
  prems := ([⟨⟨"In_S", false, 3⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSSign"), .app ⟨"pair", 2⟩ [.app ⟨"H3", 5⟩ [.var ⟨"R", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"T", .msg⟩, .var ⟨"W", .msg⟩, .var ⟨"nv", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"J", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"S", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"m", .msg⟩, .var ⟨"bsn", .msg⟩]]]]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"nt", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"randS1", .fresh⟩]⟩,
     ⟨⟨"F_PSTsk", true, 2⟩, [.var ⟨"PS", .pub⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"PSSignOne", false, 0⟩, []⟩,
     ⟨⟨"DAASign", false, 3⟩, [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .var ⟨"J", .fresh⟩, .var ⟨"nv", .msg⟩]⟩,
     ⟨⟨"UniqueExecSign", false, 1⟩, [.const (.pub "PS_SIGN_ONE")]⟩] : List Fact)
  concs := ([⟨⟨"Out_S", false, 3⟩, [.var ⟨"PS", .pub⟩, .var ⟨"AS", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSSignResp"), .app ⟨"pair", 2⟩ [.app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .var ⟨"J", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"H4", 8⟩ [.app ⟨"H3", 5⟩ [.var ⟨"R", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"T", .msg⟩, .var ⟨"W", .msg⟩, .var ⟨"nv", .msg⟩], .var ⟨"m", .msg⟩, .var ⟨"J", .fresh⟩, .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .var ⟨"J", .fresh⟩], .var ⟨"bsn", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"randS1", .fresh⟩, .var ⟨"J", .fresh⟩], .app ⟨"multp", 2⟩ [.var ⟨"randS1", .fresh⟩, .var ⟨"S", .msg⟩], .var ⟨"nt", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .fresh⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]], .var ⟨"nt", .fresh⟩]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule AS_SIGN_TWO:
    let
      s         = s( ~randS1, tsk )
      PSResp    = < 'PSSignResp', K, h, s, ~nt >
      sigma     = < 'sigma', R, S, T, W, ~J, K, h, s, nv, ~nt >
    in
      [
          In_S( $PS, $AS, < ~sid, PSResp > )
        , St_AS_SIGN_ONE( ~sid, $AS, R, S, T, W, ~J, nv, m )
      ]
    --[
          ASSignTwo( )
        , UniqueExecSign( 'AS_SIGN_TWO' )
        , ASSendSignature( $AS, $PS, nv )
        , ASSendFullSignature( $AS, $PS, sigma )
      ]->
      [
          Sigma( sigma ),
          Out( < 'sigma', m, sigma >  )
      ]
-/

def rule_AS_SIGN_TWO : Rule where
  name := "AS_SIGN_TWO"
  prems := ([⟨⟨"In_S", false, 3⟩, [.var ⟨"PS", .pub⟩, .var ⟨"AS", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"sid", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSSignResp"), .app ⟨"pair", 2⟩ [.var ⟨"K", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"h", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .fresh⟩, .var ⟨"tsk", .msg⟩], .var ⟨"nt", .fresh⟩]]]]]]⟩,
     ⟨⟨"St_AS_SIGN_ONE", false, 9⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"AS", .pub⟩, .var ⟨"R", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"T", .msg⟩, .var ⟨"W", .msg⟩, .var ⟨"J", .fresh⟩, .var ⟨"nv", .msg⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"ASSignTwo", false, 0⟩, []⟩,
     ⟨⟨"UniqueExecSign", false, 1⟩, [.const (.pub "AS_SIGN_TWO")]⟩,
     ⟨⟨"ASSendSignature", false, 3⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩, .var ⟨"nv", .msg⟩]⟩,
     ⟨⟨"ASSendFullSignature", false, 3⟩, [.var ⟨"AS", .pub⟩, .var ⟨"PS", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"S", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"T", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"W", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"J", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"K", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"h", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .fresh⟩, .var ⟨"tsk", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"nv", .msg⟩, .var ⟨"nt", .fresh⟩]]]]]]]]]]]⟩] : List Fact)
  concs := ([⟨⟨"Sigma", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"S", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"T", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"W", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"J", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"K", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"h", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .fresh⟩, .var ⟨"tsk", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"nv", .msg⟩, .var ⟨"nt", .fresh⟩]]]]]]]]]]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"m", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"S", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"T", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"W", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"J", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"K", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"h", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .fresh⟩, .var ⟨"tsk", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"nv", .msg⟩, .var ⟨"nt", .fresh⟩]]]]]]]]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule VERIFIER_VERIFY_ONE_WITH_STATE:
    let
      s         = s( randS1, tsk )
      sigma     = < 'sigma', R, S, T, W, J, K, h, s, nv, nt >
      R1Prime   = minus( multp( s, J ), multp( h, K ) )
      R2Prime   = minus( multp( s, S ), multp( h, W ) )
      cPrime    = H3( R, S, T, W, nv )
      hPrime    = H4( cPrime, m, J, K, bsn, calcR1( R1Prime ), calcR2( R2Prime ), nt )
    in
      [
          In( < 'sigma', m, sigma >  )
        , St_VERIFIER_SIGN_1( $V, nv, m )
        , !F_BSN( $I, bsn )
        , !F_IssuerPK( $I, ipk )
      ]
    --[
          VerifierVerifyOneWS(  )
        , UniqueExecSign( 'VERIFIER_VERIFY_ONE_WS' )
        , Eq( verifyBlindCre( R, S, T, W, ipk ), accept )
        , Eq( hPrime, h )
        , Confirm( $V, nv )
      ]->
      [ ]
-/

def rule_VERIFIER_VERIFY_ONE_WITH_STATE : Rule where
  name := "VERIFIER_VERIFY_ONE_WITH_STATE"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"m", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"S", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"T", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"W", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"J", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"K", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"h", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"nv", .msg⟩, .var ⟨"nt", .msg⟩]]]]]]]]]]]]]⟩,
     ⟨⟨"St_VERIFIER_SIGN_1", false, 3⟩, [.var ⟨"V", .pub⟩, .var ⟨"nv", .msg⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"F_BSN", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"bsn", .msg⟩]⟩,
     ⟨⟨"F_IssuerPK", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"ipk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"VerifierVerifyOneWS", false, 0⟩, []⟩,
     ⟨⟨"UniqueExecSign", false, 1⟩, [.const (.pub "VERIFIER_VERIFY_ONE_WS")]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verifyBlindCre", 5⟩ [.var ⟨"R", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"T", .msg⟩, .var ⟨"W", .msg⟩, .var ⟨"ipk", .msg⟩], .app ⟨"accept", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"H4", 8⟩ [.app ⟨"H3", 5⟩ [.var ⟨"R", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"T", .msg⟩, .var ⟨"W", .msg⟩, .var ⟨"nv", .msg⟩], .var ⟨"m", .msg⟩, .var ⟨"J", .msg⟩, .var ⟨"K", .msg⟩, .var ⟨"bsn", .msg⟩, .app ⟨"calcR1", 1⟩ [.app ⟨"minus", 2⟩ [.app ⟨"multp", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .var ⟨"J", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"h", .msg⟩, .var ⟨"K", .msg⟩]]], .app ⟨"calcR2", 1⟩ [.app ⟨"minus", 2⟩ [.app ⟨"multp", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .var ⟨"S", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"h", .msg⟩, .var ⟨"W", .msg⟩]]], .var ⟨"nt", .msg⟩], .var ⟨"h", .msg⟩]⟩,
     ⟨⟨"Confirm", false, 2⟩, [.var ⟨"V", .pub⟩, .var ⟨"nv", .msg⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule VERIFIER_VERIFY_ONE_NO_STATE:
    let
      s         = s( randS1, tsk )
      sigma     = < 'sigma', R, S, T, W, J, K, h, s, nv, nt >
      R1Prime   = minus( multp( s, J ), multp( h, K ) )
      R2Prime   = minus( multp( s, S ), multp( h, W ) )
      cPrime    = H3( R, S, T, W, nv )
      hPrime    = H4( cPrime, m, J, K, bsn, calcR1( R1Prime ), calcR2( R2Prime ), nt )
    in
      [
          In( < 'sigma', m, sigma >  )
        , !F_BSN( $I, bsn )
        , !F_IssuerPK( $I, ipk )
      ]
    --[
          VerifierVerifyOneNS(  )
        , UniqueExecSign( 'VERIFIER_VERIFY_ONE_NS' )
        , Eq( verifyBlindCre( R, S, T, W, ipk ), accept )
        , Eq( hPrime, h )
        , Confirm( $V, nv )
      ]->
      [ ]
-/

def rule_VERIFIER_VERIFY_ONE_NO_STATE : Rule where
  name := "VERIFIER_VERIFY_ONE_NO_STATE"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"m", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"S", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"T", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"W", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"J", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"K", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"h", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"nv", .msg⟩, .var ⟨"nt", .msg⟩]]]]]]]]]]]]]⟩,
     ⟨⟨"F_BSN", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"bsn", .msg⟩]⟩,
     ⟨⟨"F_IssuerPK", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"ipk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"VerifierVerifyOneNS", false, 0⟩, []⟩,
     ⟨⟨"UniqueExecSign", false, 1⟩, [.const (.pub "VERIFIER_VERIFY_ONE_NS")]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verifyBlindCre", 5⟩ [.var ⟨"R", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"T", .msg⟩, .var ⟨"W", .msg⟩, .var ⟨"ipk", .msg⟩], .app ⟨"accept", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"H4", 8⟩ [.app ⟨"H3", 5⟩ [.var ⟨"R", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"T", .msg⟩, .var ⟨"W", .msg⟩, .var ⟨"nv", .msg⟩], .var ⟨"m", .msg⟩, .var ⟨"J", .msg⟩, .var ⟨"K", .msg⟩, .var ⟨"bsn", .msg⟩, .app ⟨"calcR1", 1⟩ [.app ⟨"minus", 2⟩ [.app ⟨"multp", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .var ⟨"J", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"h", .msg⟩, .var ⟨"K", .msg⟩]]], .app ⟨"calcR2", 1⟩ [.app ⟨"minus", 2⟩ [.app ⟨"multp", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .var ⟨"S", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"h", .msg⟩, .var ⟨"W", .msg⟩]]], .var ⟨"nt", .msg⟩], .var ⟨"h", .msg⟩]⟩,
     ⟨⟨"Confirm", false, 2⟩, [.var ⟨"V", .pub⟩, .var ⟨"nv", .msg⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule LINK:
    let
      s         = s( randS1, tsk )
      sigma1    = < 'sigma', R, S, T, W, J, K, h, s, nv, nt >
      sigma2    = < 'sigma', RP, SP, TP, WP, JP, KP, hP, ssP, nvP, ntP >
    in
      [ Sigma( sigma1 ), Sigma( sigma2 )  ]
    --[ CompareLinkTokens( K, KP, J, JP ) ]->
      [ ]
-/

def rule_LINK : Rule where
  name := "LINK"
  prems := ([⟨⟨"Sigma", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"S", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"T", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"W", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"J", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"K", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"h", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"nv", .msg⟩, .var ⟨"nt", .msg⟩]]]]]]]]]]]⟩,
     ⟨⟨"Sigma", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"RP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"SP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"WP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"JP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"KP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"hP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ssP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nvP", .msg⟩, .var ⟨"ntP", .msg⟩]]]]]]]]]]]⟩] : List Fact)
  acts := ([⟨⟨"CompareLinkTokens", false, 4⟩, [.var ⟨"K", .msg⟩, .var ⟨"KP", .msg⟩, .var ⟨"J", .msg⟩, .var ⟨"JP", .msg⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule DEANONYMISE:
    let
      s         = s( randS1, tsk )
      sigma     = < 'sigma', R, S, T, W, J, K, h, s, nv, nt >
      R1Prime   = minus( multp( s, J ), multp( h, K ) )
      R2Prime   = minus( multp( s, S ), multp( h, W ) )
      cPrime    = H3( R, S, T, W, nv )
      hPrime    = H4( cPrime, m, J, K, bsn, calcR1( R1Prime ), calcR2( R2Prime ), nt )
    in
      [
          In( < 'sigma', m, sigma >  )
        , !F_BSN( $I, bsn )
        , !F_IssuerPK( $I, ipk )
        , !RevealedPSTsk( $PS, tsk1 )
      ]
    --[
          Eq( verifyBlindCre( R, S, T, W, ipk ), accept )
        , Eq( hPrime, h )
        , Eq( checkAnon( S, W, J, K, tsk1 ), deanon)
        , DeAnonymised($PS, tsk1, sigma)
      ]->
      [ ]
-/

def rule_DEANONYMISE : Rule where
  name := "DEANONYMISE"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"m", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"S", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"T", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"W", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"J", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"K", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"h", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"nv", .msg⟩, .var ⟨"nt", .msg⟩]]]]]]]]]]]]]⟩,
     ⟨⟨"F_BSN", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"bsn", .msg⟩]⟩,
     ⟨⟨"F_IssuerPK", true, 2⟩, [.var ⟨"I", .pub⟩, .var ⟨"ipk", .msg⟩]⟩,
     ⟨⟨"RevealedPSTsk", true, 2⟩, [.var ⟨"PS", .pub⟩, .var ⟨"tsk1", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Eq", false, 2⟩, [.app ⟨"verifyBlindCre", 5⟩ [.var ⟨"R", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"T", .msg⟩, .var ⟨"W", .msg⟩, .var ⟨"ipk", .msg⟩], .app ⟨"accept", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"H4", 8⟩ [.app ⟨"H3", 5⟩ [.var ⟨"R", .msg⟩, .var ⟨"S", .msg⟩, .var ⟨"T", .msg⟩, .var ⟨"W", .msg⟩, .var ⟨"nv", .msg⟩], .var ⟨"m", .msg⟩, .var ⟨"J", .msg⟩, .var ⟨"K", .msg⟩, .var ⟨"bsn", .msg⟩, .app ⟨"calcR1", 1⟩ [.app ⟨"minus", 2⟩ [.app ⟨"multp", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .var ⟨"J", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"h", .msg⟩, .var ⟨"K", .msg⟩]]], .app ⟨"calcR2", 1⟩ [.app ⟨"minus", 2⟩ [.app ⟨"multp", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .var ⟨"S", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"h", .msg⟩, .var ⟨"W", .msg⟩]]], .var ⟨"nt", .msg⟩], .var ⟨"h", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"checkAnon", 5⟩ [.var ⟨"S", .msg⟩, .var ⟨"W", .msg⟩, .var ⟨"J", .msg⟩, .var ⟨"K", .msg⟩, .var ⟨"tsk1", .msg⟩], .app ⟨"deanon", 0⟩ []]⟩,
     ⟨⟨"DeAnonymised", false, 3⟩, [.var ⟨"PS", .pub⟩, .var ⟨"tsk1", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "sigma"), .app ⟨"pair", 2⟩ [.var ⟨"R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"S", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"T", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"W", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"J", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"K", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"h", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"tsk", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"nv", .msg⟩, .var ⟨"nt", .msg⟩]]]]]]]]]]]⟩] : List Fact)
  concs := ([] : List Fact)

/-- restriction issuer_init: "All #i #j        . IssuerInit( ) @ i & IssuerInit( ) @ j ==> #i = #j" -/
def restriction_issuer_init : Formula :=
  .all ⟨"i", .temp⟩ (
    .all ⟨"j", .temp⟩ (
      .imp
        (.and
          (.act ⟨⟨"IssuerInit", false, 0⟩, []⟩ "i")
          (.act ⟨⟨"IssuerInit", false, 0⟩, []⟩ "j"))
        (.tpeq "i" "j")))

/-- restriction unique_pairing: "All #i #j x      . Unique_Pairing( x ) @ i & Unique_Pairing( x ) @ j ==> #i = #j" -/
def restriction_unique_pairing : Formula :=
  .all ⟨"i", .temp⟩ (
    .all ⟨"j", .temp⟩ (
      .all ⟨"x", .msg⟩ (
        .imp
          (.and
            (.act ⟨⟨"Unique_Pairing", false, 1⟩, [.var ⟨"x", .msg⟩]⟩ "i")
            (.act ⟨⟨"Unique_Pairing", false, 1⟩, [.var ⟨"x", .msg⟩]⟩ "j"))
          (.tpeq "i" "j"))))

/-- restriction platform_init: "All #i #j x y    . PlatformStart( x, y ) @ i & PlatformStart( x, y ) @ j ==> #i = #j" -/
def restriction_platform_init : Formula :=
  .all ⟨"i", .temp⟩ (
    .all ⟨"j", .temp⟩ (
      .all ⟨"x", .msg⟩ (
        .all ⟨"y", .msg⟩ (
          .imp
            (.and
              (.act ⟨⟨"PlatformStart", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i")
              (.act ⟨⟨"PlatformStart", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j"))
            (.tpeq "i" "j")))))

/-- restriction equality: "All #i    x y    . Eq( x, y ) @ i ==> x = y" -/
def restriction_equality : Formula :=
  .all ⟨"i", .temp⟩ (
    .all ⟨"x", .msg⟩ (
      .all ⟨"y", .msg⟩ (
        .imp
          (.act ⟨⟨"Eq", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i")
          (.eq (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩)))))

/-- restriction inequality: "All #i    x      . Neq( x, x ) @ i ==> F" -/
def restriction_inequality : Formula :=
  .all ⟨"i", .temp⟩ (
    .all ⟨"x", .msg⟩ (
      .not (.act ⟨⟨"Neq", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"x", .msg⟩]⟩ "i")))

/-- lemma functional_correctness: exists-trace
  "Ex #a #i #j #k #l #m #n #o #p #q #r #s #t #u .
      not( Ex C #k1 . IssuerKeyReveal( C )  @ k1 ) &
      not( Ex C #k2 . RevealEK( C )         @ k2 ) &
      not( Ex C #k3 . RevealTsk( C )        @ k3 ) &
      PlatformInit( ) @ a &
      IssuerJoinOne( ) @ i &
      ASJoinOne( ) @ j &
      PSJoinOne( ) @ k &
      ASJoinTwo( ) @ l &
      IssuerJoinTwo( ) @ m &
      ASJoinThree( ) @ n &
      PSJoinTwo( ) @ o &
      ASJoinFour( ) @ p &
      VerifierSignOne( ) @ q &
      ASSignOne( ) @ r &
      PSSignOne( ) @ s &
      ASSignTwo( ) @ t &
      VerifierVerifyOneWS( ) @ u &
      a < i &
      i < j &
      j < k &
      k < l &
      l < m &
      m < n &
      n < o &
      o < p &
      p < q &
      q < r &
      r < s &
      s < t &
      t < u &
      ( All #i #j x . UniqueExecJoin( x ) @ i & UniqueExecJoin( x ) @ j ==> #i = #j ) &
      ( All #i #j x . UniqueExecSign( x ) @ i & UniqueExecSign( x ) @ j ==> #i = #j )" -/
def lemma_functional_correctness : Formula :=
  .ex ⟨"a", .temp⟩ (
    .ex ⟨"i", .temp⟩ (
      .ex ⟨"j", .temp⟩ (
        .ex ⟨"k", .temp⟩ (
          .ex ⟨"l", .temp⟩ (
            .ex ⟨"m", .temp⟩ (
              .ex ⟨"n", .temp⟩ (
                .ex ⟨"o", .temp⟩ (
                  .ex ⟨"p", .temp⟩ (
                    .ex ⟨"q", .temp⟩ (
                      .ex ⟨"r", .temp⟩ (
                        .ex ⟨"s", .temp⟩ (
                          .ex ⟨"t", .temp⟩ (
                            .ex ⟨"u", .temp⟩ (
                              .and
                                (.and
                                  (.and
                                    (.and
                                      (.and
                                        (.and
                                          (.and
                                            (.and
                                              (.and
                                                (.and
                                                  (.and
                                                    (.and
                                                      (.and
                                                        (.and
                                                          (.and
                                                            (.and
                                                              (.and
                                                                (.and
                                                                  (.and
                                                                    (.and
                                                                      (.and
                                                                        (.and
                                                                          (.and
                                                                            (.and
                                                                              (.and
                                                                                (.and
                                                                                  (.and
                                                                                    (.and
                                                                                      (.and
                                                                                        (.and
                                                                                          (.and
                                                                                            (.not (.ex ⟨"C", .msg⟩ (
                                                                                                .ex ⟨"k1", .temp⟩ (
                                                                                                  .act ⟨⟨"IssuerKeyReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "k1"))))
                                                                                            (.not (.ex ⟨"C", .msg⟩ (
                                                                                                .ex ⟨"k2", .temp⟩ (
                                                                                                  .act ⟨⟨"RevealEK", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "k2")))))
                                                                                          (.not (.ex ⟨"C", .msg⟩ (
                                                                                              .ex ⟨"k3", .temp⟩ (
                                                                                                .act ⟨⟨"RevealTsk", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "k3")))))
                                                                                        (.act ⟨⟨"PlatformInit", false, 0⟩, []⟩ "a"))
                                                                                      (.act ⟨⟨"IssuerJoinOne", false, 0⟩, []⟩ "i"))
                                                                                    (.act ⟨⟨"ASJoinOne", false, 0⟩, []⟩ "j"))
                                                                                  (.act ⟨⟨"PSJoinOne", false, 0⟩, []⟩ "k"))
                                                                                (.act ⟨⟨"ASJoinTwo", false, 0⟩, []⟩ "l"))
                                                                              (.act ⟨⟨"IssuerJoinTwo", false, 0⟩, []⟩ "m"))
                                                                            (.act ⟨⟨"ASJoinThree", false, 0⟩, []⟩ "n"))
                                                                          (.act ⟨⟨"PSJoinTwo", false, 0⟩, []⟩ "o"))
                                                                        (.act ⟨⟨"ASJoinFour", false, 0⟩, []⟩ "p"))
                                                                      (.act ⟨⟨"VerifierSignOne", false, 0⟩, []⟩ "q"))
                                                                    (.act ⟨⟨"ASSignOne", false, 0⟩, []⟩ "r"))
                                                                  (.act ⟨⟨"PSSignOne", false, 0⟩, []⟩ "s"))
                                                                (.act ⟨⟨"ASSignTwo", false, 0⟩, []⟩ "t"))
                                                              (.act ⟨⟨"VerifierVerifyOneWS", false, 0⟩, []⟩ "u"))
                                                            (.tplt "a" "i"))
                                                          (.tplt "i" "j"))
                                                        (.tplt "j" "k"))
                                                      (.tplt "k" "l"))
                                                    (.tplt "l" "m"))
                                                  (.tplt "m" "n"))
                                                (.tplt "n" "o"))
                                              (.tplt "o" "p"))
                                            (.tplt "p" "q"))
                                          (.tplt "q" "r"))
                                        (.tplt "r" "s"))
                                      (.tplt "s" "t"))
                                    (.tplt "t" "u"))
                                  (.all ⟨"i", .temp⟩ (
                                    .all ⟨"j", .temp⟩ (
                                      .all ⟨"x", .msg⟩ (
                                        .imp
                                          (.and
                                            (.act ⟨⟨"UniqueExecJoin", false, 1⟩, [.var ⟨"x", .msg⟩]⟩ "i")
                                            (.act ⟨⟨"UniqueExecJoin", false, 1⟩, [.var ⟨"x", .msg⟩]⟩ "j"))
                                          (.tpeq "i" "j"))))))
                                (.all ⟨"i", .temp⟩ (
                                  .all ⟨"j", .temp⟩ (
                                    .all ⟨"x", .msg⟩ (
                                      .imp
                                        (.and
                                          (.act ⟨⟨"UniqueExecSign", false, 1⟩, [.var ⟨"x", .msg⟩]⟩ "i")
                                          (.act ⟨⟨"UniqueExecSign", false, 1⟩, [.var ⟨"x", .msg⟩]⟩ "j"))
                                        (.tpeq "i" "j")))))))))))))))))))

/-- lemma functional_correctness_dishonest_send: exists-trace
  "Ex V nv #j .
    Confirm( V, nv ) @ j & not( Ex #i . Send( V, nv ) @ i )" -/
def lemma_functional_correctness_dishonest_send : Formula :=
  .ex ⟨"V", .msg⟩ (
    .ex ⟨"nv", .msg⟩ (
      .ex ⟨"j", .temp⟩ (
        .and
          (.act ⟨⟨"Confirm", false, 2⟩, [.var ⟨"V", .msg⟩, .var ⟨"nv", .msg⟩]⟩ "j")
          (.not (.ex ⟨"i", .temp⟩ (
              .act ⟨⟨"Send", false, 2⟩, [.var ⟨"V", .msg⟩, .var ⟨"nv", .msg⟩]⟩ "i"))))))

/-- lemma functional_correctness_group_verification: exists-trace
  "Ex V V1 nv #i #j .
    Send( V, nv ) @ i & Confirm( V1, nv ) @ j & not( V = V1 )" -/
def lemma_functional_correctness_group_verification : Formula :=
  .ex ⟨"V", .msg⟩ (
    .ex ⟨"V1", .msg⟩ (
      .ex ⟨"nv", .msg⟩ (
        .ex ⟨"i", .temp⟩ (
          .ex ⟨"j", .temp⟩ (
            .and
              (.and
                (.act ⟨⟨"Send", false, 2⟩, [.var ⟨"V", .msg⟩, .var ⟨"nv", .msg⟩]⟩ "i")
                (.act ⟨⟨"Confirm", false, 2⟩, [.var ⟨"V1", .msg⟩, .var ⟨"nv", .msg⟩]⟩ "j"))
              (.not (.eq (.var ⟨"V", .msg⟩) (.var ⟨"V1", .msg⟩))))))))

/-- lemma aliveness: all-traces
  "All a b n #i .
    Commit( a, b, n ) @ i
    ==>
        ( Ex #j . Create( a ) @ j )
        | ( Ex C #r . IssuerKeyReveal( C )  @ r & Honest( C ) @ i )
        | ( Ex C #r . RevealEK( C ) @ r & Honest( C ) @ i )
        | ( Ex C #r . RevealTsk( C ) @ r & Honest( C ) @ i )" -/
def lemma_aliveness : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"n", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"n", .msg⟩]⟩ "i")
            (.or
              (.or
                (.or
                  (.ex ⟨"j", .temp⟩ (
                    .act ⟨⟨"Create", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "j"))
                  (.ex ⟨"C", .msg⟩ (
                    .ex ⟨"r", .temp⟩ (
                      .and
                        (.act ⟨⟨"IssuerKeyReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                        (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))
                (.ex ⟨"C", .msg⟩ (
                  .ex ⟨"r", .temp⟩ (
                    .and
                      (.act ⟨⟨"RevealEK", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))
              (.ex ⟨"C", .msg⟩ (
                .ex ⟨"r", .temp⟩ (
                  .and
                    (.act ⟨⟨"RevealTsk", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                    (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))))))

/-- lemma weak_agreement_any_reveal: all-traces
  "All a b n #i .
    Commit( a, b, n ) @ i
      ==>
          ( Ex n2 #j . Running( b, a, n2 ) @ j )
          | ( Ex C #r . IssuerKeyReveal( C )  @ r )
          | ( Ex C #r . RevealEK( C ) @ r  )
          | ( Ex C #r . RevealTsk( C ) @ r  )" -/
def lemma_weak_agreement_any_reveal : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"n", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"n", .msg⟩]⟩ "i")
            (.or
              (.or
                (.or
                  (.ex ⟨"n2", .msg⟩ (
                    .ex ⟨"j", .temp⟩ (
                      .act ⟨⟨"Running", false, 3⟩, [.var ⟨"b", .msg⟩, .var ⟨"a", .msg⟩, .var ⟨"n2", .msg⟩]⟩ "j")))
                  (.ex ⟨"C", .msg⟩ (
                    .ex ⟨"r", .temp⟩ (
                      .act ⟨⟨"IssuerKeyReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r"))))
                (.ex ⟨"C", .msg⟩ (
                  .ex ⟨"r", .temp⟩ (
                    .act ⟨⟨"RevealEK", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r"))))
              (.ex ⟨"C", .msg⟩ (
                .ex ⟨"r", .temp⟩ (
                  .act ⟨⟨"RevealTsk", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r"))))))))

/-- lemma weak_agreement: all-traces
  "All a b n #i .
    Commit( a, b, n ) @ i
      ==>
          ( Ex n2 #j . Running( b, a, n2 ) @ j )
          | ( Ex C #r . IssuerKeyReveal( C )  @ r & Honest( C ) @ i )
          | ( Ex C #r . RevealEK( C ) @ r & Honest( C ) @ i )
          | ( Ex C #r . RevealTsk( C ) @ r & Honest( C ) @ i )" -/
def lemma_weak_agreement : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"n", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"n", .msg⟩]⟩ "i")
            (.or
              (.or
                (.or
                  (.ex ⟨"n2", .msg⟩ (
                    .ex ⟨"j", .temp⟩ (
                      .act ⟨⟨"Running", false, 3⟩, [.var ⟨"b", .msg⟩, .var ⟨"a", .msg⟩, .var ⟨"n2", .msg⟩]⟩ "j")))
                  (.ex ⟨"C", .msg⟩ (
                    .ex ⟨"r", .temp⟩ (
                      .and
                        (.act ⟨⟨"IssuerKeyReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                        (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))
                (.ex ⟨"C", .msg⟩ (
                  .ex ⟨"r", .temp⟩ (
                    .and
                      (.act ⟨⟨"RevealEK", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))
              (.ex ⟨"C", .msg⟩ (
                .ex ⟨"r", .temp⟩ (
                  .and
                    (.act ⟨⟨"RevealTsk", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                    (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))))))

/-- lemma ni_agreement_any_reveal: all-traces
  "All a b n #i .
    Commit( a, b, n ) @ i
    ==>
          ( Ex #j . Running( b, a, n ) @ j )
          | ( Ex C #r . IssuerKeyReveal( C )  @ r )
          | ( Ex C #r . RevealEK( C ) @ r )
          | ( Ex C #r . RevealTsk( C ) @ r )" -/
def lemma_ni_agreement_any_reveal : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"n", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"n", .msg⟩]⟩ "i")
            (.or
              (.or
                (.or
                  (.ex ⟨"j", .temp⟩ (
                    .act ⟨⟨"Running", false, 3⟩, [.var ⟨"b", .msg⟩, .var ⟨"a", .msg⟩, .var ⟨"n", .msg⟩]⟩ "j"))
                  (.ex ⟨"C", .msg⟩ (
                    .ex ⟨"r", .temp⟩ (
                      .act ⟨⟨"IssuerKeyReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r"))))
                (.ex ⟨"C", .msg⟩ (
                  .ex ⟨"r", .temp⟩ (
                    .act ⟨⟨"RevealEK", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r"))))
              (.ex ⟨"C", .msg⟩ (
                .ex ⟨"r", .temp⟩ (
                  .act ⟨⟨"RevealTsk", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r"))))))))

/-- lemma ni_agreement: all-traces
  "All a b n #i .
    Commit( a, b, n ) @ i
    ==>
        ( Ex #j . Running( b, a, n ) @ j )
        | ( Ex C #r . IssuerKeyReveal( C )  @ r & Honest( C ) @ i )
        | ( Ex C #r . RevealEK( C ) @ r & Honest( C ) @ i )
        | ( Ex C #r . RevealTsk( C ) @ r & Honest( C ) @ i )" -/
def lemma_ni_agreement : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"n", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"n", .msg⟩]⟩ "i")
            (.or
              (.or
                (.or
                  (.ex ⟨"j", .temp⟩ (
                    .act ⟨⟨"Running", false, 3⟩, [.var ⟨"b", .msg⟩, .var ⟨"a", .msg⟩, .var ⟨"n", .msg⟩]⟩ "j"))
                  (.ex ⟨"C", .msg⟩ (
                    .ex ⟨"r", .temp⟩ (
                      .and
                        (.act ⟨⟨"IssuerKeyReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                        (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))
                (.ex ⟨"C", .msg⟩ (
                  .ex ⟨"r", .temp⟩ (
                    .and
                      (.act ⟨⟨"RevealEK", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))
              (.ex ⟨"C", .msg⟩ (
                .ex ⟨"r", .temp⟩ (
                  .and
                    (.act ⟨⟨"RevealTsk", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                    (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))))))

/-- lemma i_agreement: all-traces
  "All a b n #i .
    Commit( a, b, n ) @ i
    ==>
        ( Ex #j . Running( a, b, n ) @ j
        & #j < #i
        & not ( Ex a2 b2 #i2 . Commit( a2, b2, n ) @ i2
            & not ( #i2 = #i )))
              | ( Ex C #r . IssuerKeyReveal( C )  @ r & Honest( C ) @ i )
              | ( Ex C #r . RevealEK( C ) @ r & Honest( C ) @ i )
              | ( Ex C #r . RevealTsk( C ) @ r & Honest( C ) @ i )" -/
def lemma_i_agreement : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"n", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"n", .msg⟩]⟩ "i")
            (.or
              (.or
                (.or
                  (.ex ⟨"j", .temp⟩ (
                    .and
                      (.and
                        (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"n", .msg⟩]⟩ "j")
                        (.tplt "j" "i"))
                      (.not (.ex ⟨"a2", .msg⟩ (
                          .ex ⟨"b2", .msg⟩ (
                            .ex ⟨"i2", .temp⟩ (
                              .and
                                (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a2", .msg⟩, .var ⟨"b2", .msg⟩, .var ⟨"n", .msg⟩]⟩ "i2")
                                (.not (.tpeq "i2" "i")))))))))
                  (.ex ⟨"C", .msg⟩ (
                    .ex ⟨"r", .temp⟩ (
                      .and
                        (.act ⟨⟨"IssuerKeyReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                        (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))
                (.ex ⟨"C", .msg⟩ (
                  .ex ⟨"r", .temp⟩ (
                    .and
                      (.act ⟨⟨"RevealEK", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))
              (.ex ⟨"C", .msg⟩ (
                .ex ⟨"r", .temp⟩ (
                  .and
                    (.act ⟨⟨"RevealTsk", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                    (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))))))

/-- lemma secrecy_cre: all-traces
  "All A B x #i.
      Secret( A, B, x ) @ i
      ==>
        not( Ex #k. K( x ) @ k )
      | ( Ex C #r . IssuerKeyReveal( C )  @ r & Honest( C ) @ i )
      | ( Ex C #r . RevealEK( C ) @ r & Honest( C ) @ i )
      | ( Ex C #r . RevealTsk( C ) @ r & Honest( C ) @ i )" -/
def lemma_secrecy_cre : Formula :=
  .all ⟨"A", .msg⟩ (
    .all ⟨"B", .msg⟩ (
      .all ⟨"x", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Secret", false, 3⟩, [.var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"x", .msg⟩]⟩ "i")
            (.or
              (.or
                (.or
                  (.not (.ex ⟨"k", .temp⟩ (
                      .act ⟨⟨"K", true, 1⟩, [.var ⟨"x", .msg⟩]⟩ "k")))
                  (.ex ⟨"C", .msg⟩ (
                    .ex ⟨"r", .temp⟩ (
                      .and
                        (.act ⟨⟨"IssuerKeyReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                        (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))
                (.ex ⟨"C", .msg⟩ (
                  .ex ⟨"r", .temp⟩ (
                    .and
                      (.act ⟨⟨"RevealEK", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))
              (.ex ⟨"C", .msg⟩ (
                .ex ⟨"r", .temp⟩ (
                  .and
                    (.act ⟨⟨"RevealTsk", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                    (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))))))

/-- lemma can_be_deanonymised: exists-trace
  "Ex AS PS sigma tsk #i #j #k #l.
    (
      PlatformStart( AS, PS ) @ i
      &
      RevealPSTsk( PS, tsk ) @ j
      &
      ASSendFullSignature( AS, PS, sigma )@ k
      & DeAnonymised(PS, tsk, sigma) @ l
    )" -/
def lemma_can_be_deanonymised : Formula :=
  .ex ⟨"AS", .msg⟩ (
    .ex ⟨"PS", .msg⟩ (
      .ex ⟨"sigma", .msg⟩ (
        .ex ⟨"tsk", .msg⟩ (
          .ex ⟨"i", .temp⟩ (
            .ex ⟨"j", .temp⟩ (
              .ex ⟨"k", .temp⟩ (
                .ex ⟨"l", .temp⟩ (
                  .and
                    (.and
                      (.and
                        (.act ⟨⟨"PlatformStart", false, 2⟩, [.var ⟨"AS", .msg⟩, .var ⟨"PS", .msg⟩]⟩ "i")
                        (.act ⟨⟨"RevealPSTsk", false, 2⟩, [.var ⟨"PS", .msg⟩, .var ⟨"tsk", .msg⟩]⟩ "j"))
                      (.act ⟨⟨"ASSendFullSignature", false, 3⟩, [.var ⟨"AS", .msg⟩, .var ⟨"PS", .msg⟩, .var ⟨"sigma", .msg⟩]⟩ "k"))
                    (.act ⟨⟨"DeAnonymised", false, 3⟩, [.var ⟨"PS", .msg⟩, .var ⟨"tsk", .msg⟩, .var ⟨"sigma", .msg⟩]⟩ "l")))))))))

/-- lemma user_controlled_independent_link_tokens: all-traces
  "All k kP j jP #i .
    CompareLinkTokens( k, kP, j, jP ) @ i
    & not( j = jP )
    ==>
      not( k = kP )" -/
def lemma_user_controlled_independent_link_tokens : Formula :=
  .all ⟨"k", .msg⟩ (
    .all ⟨"kP", .msg⟩ (
      .all ⟨"j", .msg⟩ (
        .all ⟨"jP", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.and
                (.act ⟨⟨"CompareLinkTokens", false, 4⟩, [.var ⟨"k", .msg⟩, .var ⟨"kP", .msg⟩, .var ⟨"j", .msg⟩, .var ⟨"jP", .msg⟩]⟩ "i")
                (.not (.eq (.var ⟨"j", .msg⟩) (.var ⟨"jP", .msg⟩))))
              (.not (.eq (.var ⟨"k", .msg⟩) (.var ⟨"kP", .msg⟩))))))))

/-- theory ECC_DAA -/
def thy : Theory where
  name := "ECC_DAA"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"aenc", 2⟩, ⟨"adec", 2⟩, ⟨"pk", 1⟩, ⟨"accept", 0⟩, ⟨"H1", 1⟩, ⟨"H2", 6⟩, ⟨"H3", 5⟩, ⟨"H4", 8⟩, ⟨"PRF", 3⟩, ⟨"calcU", 1⟩, ⟨"MAC", 2⟩, ⟨"multp", 2⟩, ⟨"plus", 2⟩, ⟨"minus", 2⟩, ⟨"U", 2⟩, ⟨"verifyMAC", 3⟩, ⟨"s", 2⟩, ⟨"calcR1", 1⟩, ⟨"calcR2", 1⟩, ⟨"verifyCre", 5⟩, ⟨"verifyBlindCre", 5⟩, ⟨"checkAnon", 5⟩, ⟨"deanon", 0⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"adec", 2⟩ [.app ⟨"aenc", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"verifyMAC", 3⟩ [.var ⟨"m", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"m", .msg⟩, .var ⟨"k", .msg⟩], .var ⟨"k", .msg⟩], .app ⟨"accept", 0⟩ []⟩,
    ⟨.app ⟨"calcU", 1⟩ [.app ⟨"minus", 2⟩ [.app ⟨"multp", 2⟩ [.app ⟨"plus", 2⟩ [.var ⟨"uu", .msg⟩, .app ⟨"multp", 2⟩ [.app ⟨"H2", 6⟩ [.app ⟨"pk", 1⟩ [.var ⟨"sk_ek", .msg⟩], .var ⟨"P1", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]], .app ⟨"U", 2⟩ [.var ⟨"uu", .msg⟩, .var ⟨"P1", .msg⟩], .app ⟨"pk", 1⟩ [.var ⟨"isk", .msg⟩], .var ⟨"ni", .msg⟩], .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]]], .var ⟨"P1", .msg⟩], .app ⟨"multp", 2⟩ [.app ⟨"H2", 6⟩ [.app ⟨"pk", 1⟩ [.var ⟨"sk_ek", .msg⟩], .var ⟨"P1", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]], .app ⟨"U", 2⟩ [.var ⟨"uu", .msg⟩, .var ⟨"P1", .msg⟩], .app ⟨"pk", 1⟩ [.var ⟨"isk", .msg⟩], .var ⟨"ni", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]]]]], .app ⟨"U", 2⟩ [.var ⟨"uu", .msg⟩, .var ⟨"P1", .msg⟩]⟩,
    ⟨.app ⟨"verifyCre", 5⟩ [.app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]], .app ⟨"plus", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]], .app ⟨"multp", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"isk", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]]]], .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]], .app ⟨"pk", 1⟩ [.var ⟨"isk", .msg⟩]], .app ⟨"accept", 0⟩ []⟩,
    ⟨.app ⟨"verifyBlindCre", 5⟩ [.app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"plus", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]], .app ⟨"multp", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"isk", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]]]]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]]], .app ⟨"pk", 1⟩ [.var ⟨"isk", .msg⟩]], .app ⟨"accept", 0⟩ []⟩,
    ⟨.app ⟨"calcR1", 1⟩ [.app ⟨"minus", 2⟩ [.app ⟨"multp", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]], .var ⟨"J", .msg⟩], .app ⟨"multp", 2⟩ [.app ⟨"H4", 8⟩ [.app ⟨"H3", 5⟩ [.app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"plus", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]], .app ⟨"multp", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"isk", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]]]]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]]], .var ⟨"nv", .msg⟩], .var ⟨"m", .msg⟩, .var ⟨"J", .msg⟩, .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .var ⟨"J", .msg⟩], .var ⟨"bsn", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"J", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"randS1", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]]], .var ⟨"nt", .msg⟩], .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .var ⟨"J", .msg⟩]]]], .app ⟨"multp", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"J", .msg⟩]⟩,
    ⟨.app ⟨"calcR2", 1⟩ [.app ⟨"minus", 2⟩ [.app ⟨"multp", 2⟩ [.app ⟨"s", 2⟩ [.var ⟨"randS1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]]], .app ⟨"multp", 2⟩ [.app ⟨"H4", 8⟩ [.app ⟨"H3", 5⟩ [.app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"plus", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]], .app ⟨"multp", 2⟩ [.app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"isk", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"P1", .msg⟩, .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]]]]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]]], .var ⟨"nv", .msg⟩], .var ⟨"m", .msg⟩, .var ⟨"J", .msg⟩, .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .var ⟨"J", .msg⟩], .var ⟨"bsn", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"randS1", .msg⟩, .var ⟨"J", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"randS1", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]]], .var ⟨"nt", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]]]]]], .app ⟨"multp", 2⟩ [.var ⟨"randS1", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]]]⟩,
    ⟨.app ⟨"checkAnon", 5⟩ [.app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]], .app ⟨"multp", 2⟩ [.var ⟨"l", .msg⟩, .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .app ⟨"multp", 2⟩ [.var ⟨"isk", .msg⟩, .app ⟨"multp", 2⟩ [.var ⟨"creRandom", .msg⟩, .var ⟨"P1", .msg⟩]]]], .var ⟨"J", .msg⟩, .app ⟨"multp", 2⟩ [.app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩], .var ⟨"J", .msg⟩], .app ⟨"PRF", 3⟩ [.var ⟨"DAASeed", .msg⟩, .var ⟨"Ki", .msg⟩, .var ⟨"cnt", .msg⟩]], .app ⟨"deanon", 0⟩ []⟩}
  rules := {rule_ChanOut_S, rule_ChanIn_S, rule_ISSUER_SETUP, rule_ISSUER_KEY_REVEAL, rule_PLATFORM_CORRUPT, rule_REVEAL_TSK, rule_PLATFORM_SETUP, rule_ISSUER_JOIN_ONE, rule_AS_JOIN_ONE, rule_PS_JOIN_ONE, rule_AS_JOIN_TWO, rule_ISSUER_JOIN_TWO, rule_AS_JOIN_THREE, rule_PS_JOIN_TWO, rule_AS_JOIN_FOUR, rule_VERIFIER_SIGN_ONE, rule_AS_SIGN_ONE, rule_PS_SIGN_ONE, rule_AS_SIGN_TWO, rule_VERIFIER_VERIFY_ONE_WITH_STATE, rule_VERIFIER_VERIFY_ONE_NO_STATE, rule_LINK, rule_DEANONYMISE}
  restrictions := {restriction_issuer_init, restriction_unique_pairing, restriction_platform_init, restriction_equality, restriction_inequality}
  lemmata := {.existsTrace "functional_correctness" lemma_functional_correctness, .existsTrace "functional_correctness_dishonest_send" lemma_functional_correctness_dishonest_send, .existsTrace "functional_correctness_group_verification" lemma_functional_correctness_group_verification, .forallTrace "aliveness" lemma_aliveness, .forallTrace "weak_agreement_any_reveal" lemma_weak_agreement_any_reveal, .forallTrace "weak_agreement" lemma_weak_agreement, .forallTrace "ni_agreement_any_reveal" lemma_ni_agreement_any_reveal, .forallTrace "ni_agreement" lemma_ni_agreement, .forallTrace "i_agreement" lemma_i_agreement, .forallTrace "secrecy_cre" lemma_secrecy_cre, .existsTrace "can_be_deanonymised" lemma_can_be_deanonymised, .forallTrace "user_controlled_independent_link_tokens" lemma_user_controlled_independent_link_tokens}

/-! ## Lemma library -/

noncomputable def mVars : Term → List Var := Term.rec (motive_1 := fun _ => List Var) (motive_2 := fun _ => List Var)
  (fun _ => []) (fun v => [v]) (fun _ _ ih => ih) [] (fun _ _ a b => a ++ b)

noncomputable def mNoFresh : Term → Bool := Term.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
  (fun c => c.sort != .fresh) (fun _ => true) (fun _ _ ih => ih) true (fun _ _ a b => a && b)

def mRed : List String := ["fst", "snd", "adec", "verifyMAC", "calcU", "verifyCre", "verifyBlindCre", "calcR1", "calcR2", "checkAnon"]

noncomputable def mPlain : Term → Bool := Term.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
  (fun _ => true) (fun _ => true) (fun f _ ih => !mRed.contains f.name && ih) true (fun _ _ a b => a && b)

def mClean (n : String) (t : Term) : Prop := Term.const (.fresh n) ∉ t.subTerms

def mArgs (e : Equation) : List Term := match e.lhs with
  | .app _ ts => ts
  | _ => []

def mRoot (e : Equation) : FunctionSymbol := match e.lhs with
  | .app f _ => f
  | _ => ⟨"", 0⟩

noncomputable def mFn (f : FunctionSymbol) (ts : List Term) : Term := by
  classical
  exact if h : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app f ts then
    let e := Classical.choose h
    (e.rhs).subst (Classical.choose (Classical.choose_spec h).2)
  else .app f ts

noncomputable def mModel : Model := ⟨Term, Term.const, mFn⟩

noncomputable def mNorm (t : Term) : Term := mModel.eval (fun _ => .const (.pub "")) t

theorem m_nofresh_app : ∀ (f : FunctionSymbol) (ts : List Term), mNoFresh (.app f ts) = ts.all mNoFresh := by
  intro f ts
  induction ts with
  | nil => rfl
  | cons a ts ih => change (mNoFresh a && mNoFresh (.app f ts)) = (mNoFresh a && ts.all mNoFresh); rw [ih]

theorem m_vars_app : ∀ (f : FunctionSymbol) (ts : List Term), mVars (.app f ts) = ts.flatMap mVars := by
  intro f ts
  induction ts with
  | nil => rfl
  | cons a ts ih => change mVars a ++ mVars (.app f ts) = mVars a ++ ts.flatMap mVars; rw [ih]

theorem m_plain_app : ∀ (f : FunctionSymbol) (ts : List Term), mPlain (.app f ts) = (!mRed.contains f.name && ts.all mPlain) := by
  have aux (ts : List Term) : mPlain (.app ⟨"pair", 2⟩ ts) = ts.all mPlain := by
    induction ts with
    | nil => rfl
    | cons a ts ih => change (mPlain a && mPlain (.app ⟨"pair", 2⟩ ts)) = _; rw [ih]; rfl
  intro f ts
  change (!mRed.contains f.name && mPlain (.app ⟨"pair", 2⟩ ts)) = _
  rw [aux]

theorem m_eq_root : ∀ e ∈ thy.equations, e.lhs = .app (mRoot e) (mArgs e) ∧ mRed.contains (mRoot e).name = true := by
  intro e he
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h <;> subst e <;> exact ⟨rfl, rfl⟩

theorem m_eq_unique : ∀ e ∈ thy.equations, ∀ d ∈ thy.equations, mRoot e = mRoot d → e = d := by
  intro e he d hd h
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he hd
  rcases he with he|he|he|he|he|he|he|he|he|he <;> subst e <;> rcases hd with hd|hd|hd|hd|hd|hd|hd|hd|hd|hd <;> subst d <;> first | rfl | contradiction

theorem m_nofresh_mem : ∀ (t : Term), mNoFresh t = true → ∀ u ∈ t.subTerms, !u.isFreshName := by
  intro t
  refine Term.rec (motive_2 := fun ts => ts.all mNoFresh = true → ∀ u ∈ Term.argSubTerms ts, !u.isFreshName) ?_ ?_ ?_ ?_ ?_ t
  · intro c h u hu; simp [Term.subTerms] at hu; subst u; simpa [mNoFresh, Term.isFreshName] using h
  · intro v _ u hu; simp [Term.subTerms] at hu; subst u; rfl
  · intro f ts ih h u hu; rw [m_nofresh_app] at h; rcases (show u = .app f ts ∨ u ∈ Term.argSubTerms ts from hu) with rfl|hu; · rfl
    exact ih h u hu
  · simp [Term.argSubTerms]
  · intro a as ih ihs h u hu; simp only [List.all_cons, Bool.and_eq_true] at h
    exact (show u ∈ a.subTerms ∨ u ∈ Term.argSubTerms as from hu).elim (ih h.1 u) (ihs h.2 u)

theorem m_agree : ∀ (σ τ : Subst) (t : Term), t.subst σ = t.subst τ ↔ ∀ v ∈ mVars t, σ v = τ v := by
  intro σ τ t
  refine Term.rec (motive_2 := fun ts => ts.map (Term.subst σ) = ts.map (Term.subst τ) ↔ ∀ a ∈ ts, ∀ v ∈ mVars a, σ v = τ v) ?_ ?_ ?_ ?_ ?_ t
  · intro c; change (_ = _) ↔ ∀ v ∈ ([] : List Var), _; simp
  · intro v; change (σ v = τ v) ↔ ∀ w ∈ [v], _; simp
  · intro f ts ih; simp only [Term.subst_app', Term.app.injEq, true_and, m_vars_app, List.mem_flatMap]; rw [ih]; aesop
  · simp
  · intro a as ih ihs; simp only [List.map_cons, List.cons.injEq, ih, ihs, List.forall_mem_cons]

def mGood (t : Term) : Prop := t.wellSorted thy.sig ∧ t.sort ≼ .msg

instance mSigDec (f : FunctionSymbol) : Decidable (f ∈ thy.sig.symbols) := by
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff]
  infer_instance

noncomputable instance mGoodDec (t : Term) : Decidable (mGood t) := by
  refine Term.rec (motive_1 := fun t => Decidable (mGood t)) (motive_2 := fun ts => Decidable (∀ a ∈ ts, mGood a)) ?_ ?_ ?_ ?_ ?_ t
  · intro c; simp only [mGood, Term.wellSorted_const, Term.sort_const, true_and]; infer_instance
  · intro v; simp only [mGood, Term.wellSorted_var, Term.sort_var, true_and]; infer_instance
  · intro f ts ih
    letI := ih
    exact decidable_of_iff (f ∈ thy.sig.symbols ∧ f.arity = ts.length ∧ ∀ a ∈ ts, mGood a) (by simp [mGood, Term.wellSorted, and_comm])
  · exact isTrue (by simp)
  · intro a ts ih ihs
    letI := ih
    letI := ihs
    exact decidable_of_iff _ List.forall_mem_cons.symm

theorem m_fn_plain : ∀ (f : FunctionSymbol) (ts : List Term), mRed.contains f.name = false → mFn f ts = .app f ts := by
  intro f ts h
  unfold mFn
  split
  · rename_i hm
    obtain ⟨e, he, σ, hs⟩ := hm
    obtain ⟨hl, hr⟩ := m_eq_root e he
    rw [hl, Term.subst_app'] at hs
    have hf := (Term.app.inj hs).1
    rw [hf, h] at hr
    contradiction
  · rfl

theorem m_good_app : ∀ (f : FunctionSymbol) (ts : List Term), mGood (.app f ts) ↔ f ∈ thy.sig.symbols ∧ f.arity = ts.length ∧ ∀ t ∈ ts, mGood t := by
  intro f ts; simp [mGood, Term.wellSorted, and_comm]

def mSyms : List FunctionSymbol := [⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"aenc", 2⟩, ⟨"adec", 2⟩, ⟨"pk", 1⟩, ⟨"accept", 0⟩, ⟨"H1", 1⟩, ⟨"H2", 6⟩, ⟨"H3", 5⟩, ⟨"H4", 8⟩, ⟨"PRF", 3⟩, ⟨"calcU", 1⟩, ⟨"MAC", 2⟩, ⟨"multp", 2⟩, ⟨"plus", 2⟩, ⟨"minus", 2⟩, ⟨"U", 2⟩, ⟨"verifyMAC", 3⟩, ⟨"s", 2⟩, ⟨"calcR1", 1⟩, ⟨"calcR2", 1⟩, ⟨"verifyCre", 5⟩, ⟨"verifyBlindCre", 5⟩, ⟨"checkAnon", 5⟩, ⟨"deanon", 0⟩]

noncomputable instance (priority := high) mGoodFastDec (t : Term) : Decidable (mGood t) := by
  refine Term.rec (motive_1 := fun t => Decidable (mGood t)) (motive_2 := fun ts => Decidable (∀ a ∈ ts, mGood a)) ?_ ?_ ?_ ?_ ?_ t
  · intro c; exact decidable_of_iff ((c.sort ≼ .msg) = true) (by simp [mGood])
  · intro v; exact decidable_of_iff ((v.sort ≼ .msg) = true) (by simp [mGood])
  · intro f ts ih
    letI := ih
    exact decidable_of_iff (f ∈ mSyms ∧ f.arity = ts.length ∧ ∀ a ∈ ts, mGood a) (by rw [m_good_app]; simp [mSyms, thy])
  · exact isTrue (by simp)
  · intro a ts ih ihs
    letI := ih
    letI := ihs
    exact decidable_of_iff _ List.forall_mem_cons.symm

theorem m_clean_app : ∀ (n : String) (f : FunctionSymbol) (ts : List Term), mClean n (.app f ts) ↔ ∀ t ∈ ts, mClean n t := by
  intro n f ts
  have hl : ∀ us : List Term, Term.const (.fresh n) ∉ Term.argSubTerms us ↔ ∀ t ∈ us, mClean n t := by
    intro us
    induction us with
    | nil => simp [Term.argSubTerms]
    | cons a us ih => rw [List.forall_mem_cons, ← ih]; exact not_or
  change (¬(Term.const (.fresh n) = .app f ts ∨ Term.const (.fresh n) ∈ Term.argSubTerms ts)) ↔ _
  simp [hl]

theorem m_sub_good : ∀ (σ : Subst), σ.wellSorted thy.sig → ∀ t : Term, mGood t → mGood (t.subst σ) := by
  intro σ hσ t
  refine Term.rec (motive_2 := fun ts => (∀ a ∈ ts, mGood a) → ∀ a ∈ ts, mGood (a.subst σ)) ?_ ?_ ?_ ?_ ?_ t
  · intro c h; exact h
  · intro v h
    refine ⟨(hσ v).1, ?_⟩
    have hs := (hσ v).2
    have hv : v.sort ≼ .msg := h.2
    change (σ v).sort ≼ .msg
    cases h1 : (σ v).sort <;> cases h2 : v.sort <;> simp_all [TSort.subsort]
  · intro f ts ih h
    obtain ⟨hf, hn, ha⟩ := (m_good_app _ _).mp h
    simp only [Term.subst_app', m_good_app, List.length_map, hf, hn, true_and]
    intro a ha'; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha'; exact ih ha b hb
  · simp
  · intro a as ih ihs h; rw [List.forall_mem_cons] at h ⊢; exact ⟨ih h.1, ihs h.2⟩

theorem m_eq_data : ∀ e ∈ thy.equations, (∀ a ∈ mArgs e, mPlain a = true) ∧ mPlain e.rhs = true ∧ mNoFresh e.rhs = true ∧ (∀ v ∈ mVars e.lhs, v.sort = .msg) ∧ (∀ v ∈ mVars e.rhs, v ∈ mVars e.lhs) ∧ mGood e.lhs ∧ mGood e.rhs ∧ e.lhs.sort = e.rhs.sort := by
  intro e he
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h <;> subst e <;> decide

theorem m_good_vars : ∀ (σ : Subst) (t : Term), mGood (t.subst σ) → ∀ v ∈ mVars t, mGood (σ v) := by
  intro σ t
  refine Term.rec (motive_2 := fun ts => (∀ a ∈ ts, mGood (a.subst σ)) → ∀ a ∈ ts, ∀ v ∈ mVars a, mGood (σ v)) ?_ ?_ ?_ ?_ ?_ t
  · intro c _; change ∀ v ∈ ([] : List Var), _; simp
  · intro v h w hw; change w ∈ [v] at hw; simpa using (List.mem_singleton.mp hw) ▸ h
  · intro f ts ih h v hv
    rw [m_vars_app, List.mem_flatMap] at hv
    obtain ⟨a, ha, hv⟩ := hv
    apply ih _ a ha v hv
    intro b hb
    rw [Term.subst_app', m_good_app] at h
    exact h.2.2 _ (List.mem_map_of_mem hb)
  · simp
  · intro a as ih ihs h; rw [List.forall_mem_cons] at h ⊢; exact ⟨ih h.1, ihs h.2⟩

theorem m_fn_match : ∀ e ∈ thy.equations, ∀ σ : Subst, mFn (mRoot e) ((mArgs e).map (Term.subst σ)) = e.rhs.subst σ := by
  classical
  intro e he σ
  have hl := (m_eq_root e he).1
  have hs : e.lhs.subst σ = .app (mRoot e) ((mArgs e).map (Term.subst σ)) := by rw [hl, Term.subst_app']
  have h : ∃ d ∈ thy.equations, ∃ τ : Subst, d.lhs.subst τ = .app (mRoot e) ((mArgs e).map (Term.subst σ)) := ⟨e, he, σ, hs⟩
  unfold mFn
  rw [dif_pos h]
  let d := Classical.choose h
  have hd : d ∈ thy.equations := (Classical.choose_spec h).1
  let τ := Classical.choose (Classical.choose_spec h).2
  have ht : d.lhs.subst τ = .app (mRoot e) ((mArgs e).map (Term.subst σ)) := Classical.choose_spec (Classical.choose_spec h).2
  change d.rhs.subst τ = e.rhs.subst σ
  have hr : mRoot d = mRoot e := by
    rw [(m_eq_root d hd).1, Term.subst_app'] at ht
    exact (Term.app.inj ht).1
  have hde := m_eq_unique d hd e he hr
  rw [hde] at ht ⊢
  apply (m_agree τ σ e.rhs).mpr
  intro v hv
  exact (m_agree τ σ e.lhs).mp (ht.trans hs.symm) v ((m_eq_data e he).2.2.2.2.1 v hv)

theorem m_clean_subst : ∀ (n : String) (σ : Subst) (t : Term), mClean n (t.subst σ) ↔ mClean n t ∧ ∀ v ∈ mVars t, mClean n (σ v) := by
  intro n σ t
  refine Term.rec (motive_2 := fun ts => (∀ a ∈ ts, mClean n (a.subst σ)) ↔ (∀ a ∈ ts, mClean n a) ∧ (∀ a ∈ ts, ∀ v ∈ mVars a, mClean n (σ v))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; change mClean n (.const c) ↔ mClean n (.const c) ∧ ∀ v ∈ ([] : List Var), _; simp
  · intro v; change mClean n (σ v) ↔ mClean n (.var v) ∧ ∀ w ∈ [v], _; simp [mClean, Term.subTerms]
  · intro f ts ih
    simp only [Term.subst_app', m_clean_app, List.forall_mem_map, m_vars_app, List.mem_flatMap, forall_exists_index, and_imp]
    rw [ih]; aesop
  · simp
  · intro a as ih ihs
    simp only [List.forall_mem_cons, ih, ihs]
    tauto

theorem m_sub_id : ∀ t : Term, t.subst Term.var = t := by
  intro t
  refine Term.rec (motive_2 := fun ts => Term.substList Term.var ts = ts) ?_ ?_ ?_ ?_ ?_ t
  · intro; rfl
  · intro; rfl
  · intro f ts ih; exact congrArg (Term.app f) ih
  · rfl
  · intro a as ih ihs; change a.subst Term.var :: Term.substList Term.var as = _; rw [ih, ihs]

noncomputable abbrev mAlg : Model := ⟨Term, Term.const, mFn⟩

def mHasVar (r : Rule) (v : Var) : Prop := ∃ f ∈ r.prems, ∃ t ∈ f.args, v ∈ mVars t

def mRuleOK (r : Rule) : Prop :=
  (∀ f ∈ r.prems + r.acts + r.concs, ∀ t ∈ f.args, mNoFresh t = true) ∧
  (∀ f ∈ r.concs, f.symbol.name ≠ "Fr") ∧
  (∀ f ∈ r.prems, ∀ t ∈ f.args, mPlain t = true) ∧
  (∀ f ∈ r.concs, ∀ t ∈ f.args, mGood t ∧ ∀ v ∈ mVars t, v.sort = .pub ∨ mHasVar r v)

noncomputable instance mHasVarDec (r : Rule) (v : Var) : Decidable (mHasVar r v) :=
  @Multiset.decidableExistsMultiset _ _ _ (fun f => List.decidableBEx (fun t => v ∈ mVars t) f.args)

noncomputable instance mRuleOKDec (r : Rule) : Decidable (mRuleOK r) := by
  unfold mRuleOK; infer_instance

theorem m_fn_rewrite : ∀ e ∈ thy.equations, ∀ (σ : Subst) (f : FunctionSymbol) (ts : List Term), e.lhs.subst σ = .app f ts → mFn f ts = e.rhs.subst σ := by
  intro e he σ f ts h
  rw [(m_eq_root e he).1, Term.subst_app'] at h
  obtain ⟨rfl, rfl⟩ := Term.app.inj h
  exact m_fn_match e he σ

theorem m_nofresh_clean : ∀ (n : String) (t : Term), mNoFresh t = true → mClean n t := by
  intro n t ht hm
  have hh := m_nofresh_mem t ht (.const (.fresh n)) hm
  exact Bool.noConfusion hh

theorem m_fact_subterms : ∀ (f : Fact) (u : Term), u ∈ f.subTerms ↔ ∃ t ∈ f.args, u ∈ t.subTerms := by
  intro f u
  change u ∈ Term.argSubTerms f.args ↔ _
  generalize f.args = ts
  induction ts with
  | nil => simp [Term.argSubTerms]
  | cons a as ih => simp only [Term.argSubTerms, Set.mem_union, ih, List.mem_cons]; aesop

theorem m_rules_ok : ∀ r ∈ thy.protocol, mRuleOK r := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨f, hf, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel

theorem m_fn_clean : ∀ (n : String) (f : FunctionSymbol) (ts : List Term), (∀ t ∈ ts, mClean n t) → mClean n (mFn f ts) := by
  classical
  intro n f ts hclean
  have h : mClean n (.app f ts) := (m_clean_app n f ts).mpr hclean
  by_cases hm : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app f ts
  · obtain ⟨e, he, σ, hs⟩ := hm
    rw [m_fn_rewrite e he σ f ts hs]
    have h' : mClean n (e.lhs.subst σ) := hs ▸ h
    have hd := m_eq_data e he
    exact (m_clean_subst n σ e.rhs).mpr ⟨m_nofresh_clean n _ hd.2.2.1, fun v hv => ((m_clean_subst n σ e.lhs).mp h').2 v (hd.2.2.2.2.1 v hv)⟩
  · unfold mFn; rwa [dif_neg hm]

theorem m_eval_plain : ∀ (μ σ : Subst) (t : Term), mPlain t = true → mAlg.eval μ (t.subst σ) = t.subst (fun v => mAlg.eval μ (σ v)) := by
  intro μ σ t
  refine Term.rec (motive_2 := fun ts => (∀ a ∈ ts, mPlain a = true) → ts.map (fun a => mAlg.eval μ (a.subst σ)) = ts.map (Term.subst (fun v => mAlg.eval μ (σ v)))) ?_ ?_ ?_ ?_ ?_ t
  · intros; rfl
  · intros; rfl
  · intro f ts ih h
    rw [m_plain_app, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    rw [Term.subst_app', Model.eval_app mAlg μ, List.map_map]
    change mFn f (ts.map (fun a => mAlg.eval μ (a.subst σ))) = (Term.app f ts).subst _
    rw [m_fn_plain f _ h.1, Term.subst_app']
    exact congrArg (Term.app f) (ih h.2)
  · intros; rfl
  · intro a as ih ihs h; rw [List.forall_mem_cons] at h; simp only [List.map_cons, ih h.1, ihs h.2]

theorem m_fn_good : ∀ (f : FunctionSymbol) (ts : List Term), mGood (.app f ts) → mGood (mFn f ts) ∧ EqE thy.equations thy.sig (.app f ts) (mFn f ts) := by
  classical
  intro f ts hgood
  by_cases hm : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app f ts
  · obtain ⟨e, he, σ, hs⟩ := hm
    have hd := m_eq_data e he
    have hfn := m_fn_rewrite e he σ f ts hs
    let τ : Subst := fun v => if v ∈ mVars e.lhs then σ v else v.sort.default
    have hag (v : Var) (hv : v ∈ mVars e.lhs) : σ v = τ v := by simp [τ, hv]
    have hτ : τ.wellSorted thy.sig := by
      intro v
      by_cases hv : v ∈ mVars e.lhs
      · rw [← hag v hv, hd.2.2.2.1 v hv]
        apply m_good_vars σ e.lhs _ v hv
        rwa [hs]
      · simp only [τ, hv, if_false]
        exact ⟨TSort.default_wellSorted _ _, TSort.default_sort _⟩
    have hl := (m_agree σ τ e.lhs).mpr hag
    have hr := (m_agree σ τ e.rhs).mpr (fun v hv => hag v (hd.2.2.2.2.1 v hv))
    rw [hfn, hr, ← hs, hl]
    have hw : e.wellSorted thy.sig := ⟨hd.2.2.2.2.2.1.1, hd.2.2.2.2.2.2.1.1, hd.2.2.2.2.2.2.2⟩
    exact ⟨m_sub_good τ hτ e.rhs hd.2.2.2.2.2.2.1, EqE.ax e τ he hw hτ⟩
  · have hfn : mFn f ts = .app f ts := by unfold mFn; rw [dif_neg hm]
    rw [hfn]; exact ⟨hgood, .refl _⟩

theorem m_norm_app : ∀ (f : FunctionSymbol) (ts : List Term), mNorm (.app f ts) = mFn f (ts.map mNorm) := by
  intro f ts
  exact Model.eval_app mAlg (fun _ => .const (.pub "")) f ts

theorem m_fact_eq_arg : ∀ f g : Fact, Fact.EqE thy.equations thy.sig f g → ∀ t ∈ f.args, ∃ u ∈ g.args, EqE thy.equations thy.sig t u := by
  intro f g h
  have hl := h.2
  clear h
  generalize f.args = as at hl ⊢
  generalize g.args = bs at hl ⊢
  induction hl with
  | nil => simp
  | cons he hs ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_, List.mem_cons_self, he⟩
    · obtain ⟨u, hu, heu⟩ := ih t ht; exact ⟨u, List.mem_cons_of_mem _ hu, heu⟩

theorem m_model_sat : mAlg.Satisfies thy.equations := by
  intro e he ρ
  change mAlg.eval ρ e.lhs = mAlg.eval ρ e.rhs
  have hp (a : Term) (ha : mPlain a = true) : mAlg.eval ρ a = a.subst ρ := by
    simpa only [m_sub_id, Model.eval_var] using m_eval_plain ρ Term.var a ha
  calc
    _ = mFn (mRoot e) ((mArgs e).map (mAlg.eval ρ)) := by rw [(m_eq_root e he).1, Model.eval_app mAlg ρ]
    _ = mFn (mRoot e) ((mArgs e).map (Term.subst ρ)) := congrArg (mFn (mRoot e)) (List.map_congr_left (fun a ha => hp a ((m_eq_data e he).1 a ha)))
    _ = e.rhs.subst ρ := m_fn_match e he ρ
    _ = _ := (hp e.rhs (m_eq_data e he).2.1).symm

theorem m_norm_clean : ∀ (n : String) (t : Term), mClean n t → mClean n (mNorm t) := by
  intro n t
  refine Term.rec (motive_2 := fun ts => (∀ a ∈ ts, mClean n a) → ∀ a ∈ ts, mClean n (mNorm a)) ?_ ?_ ?_ ?_ ?_ t
  · intro c h; exact h
  · intro v _; change mClean n (.const (.pub "")); simp [mClean, Term.subTerms]
  · intro f ts ih h
    rw [m_norm_app]; apply m_fn_clean
    rw [List.forall_mem_map]
    exact ih ((m_clean_app n f ts).mp h)
  · simp
  · intro a as ih ihs h; rw [List.forall_mem_cons] at h ⊢; exact ⟨ih h.1, ihs h.2⟩

theorem m_norm_good : ∀ t : Term, t.isGround → mGood t → mGood (mNorm t) ∧ EqE thy.equations thy.sig t (mNorm t) := by
  intro t
  refine Term.rec (motive_2 := fun ts => (∀ a ∈ ts, a.isGround ∧ mGood a) → (∀ a ∈ ts, mGood (mNorm a)) ∧ List.Forall₂ (EqE thy.equations thy.sig) ts (ts.map mNorm)) ?_ ?_ ?_ ?_ ?_ t
  · intro c _ h; exact ⟨h, .refl _⟩
  · intro v h; contradiction
  · intro f ts ih hg hw
    have haws := (m_good_app _ _).mp hw
    have hag : ∀ a ∈ ts, a.isGround = true := List.all_eq_true.mp (by simpa only [Term.ground_app] using hg)
    obtain ⟨hh, hrel⟩ := ih (fun a ha => ⟨hag a ha, haws.2.2 a ha⟩)
    have hw' : mGood (.app f (ts.map mNorm)) := (m_good_app _ _).mpr ⟨haws.1, by simpa using haws.2.1, List.forall_mem_map.mpr hh⟩
    rw [m_norm_app]
    obtain ⟨hn, he⟩ := m_fn_good f _ hw'
    exact ⟨hn, (EqE.app f hrel hw.1 hw'.1).trans he⟩
  · intro _; exact ⟨by simp, .nil⟩
  · intro a as ih ihs h; rw [List.forall_mem_cons] at h
    obtain ⟨ha, hea⟩ := ih h.1.1 h.1.2
    obtain ⟨has, heas⟩ := ihs h.2
    exact ⟨List.forall_mem_cons.mpr ⟨ha, has⟩, .cons hea heas⟩

theorem m_msr1 : MSR1 thy.protocol := by
  intro r hr f hf t ht
  obtain ⟨a, ha, hat⟩ := (m_fact_subterms f t).mp ht
  exact m_nofresh_mem a ((m_rules_ok r hr).1 f hf a ha) t hat

theorem m_msr2 : MSR2 thy.protocol := by
  intro r hr t ht
  exact (m_rules_ok r hr).2.1 _ ht rfl

theorem m_norm_plain : ∀ (σ : Subst) (t : Term), mPlain t = true → mNorm (t.subst σ) = t.subst (fun v => mNorm (σ v)) := by
  intro σ t ht
  exact m_eval_plain (fun _ => .const (.pub "")) σ t ht

theorem m_norm_eq : ∀ {t u : Term}, EqE thy.equations thy.sig t u → mNorm t = mNorm u := by
  intro t u h
  exact Model.eval_sound m_model_sat (fun _ => .const (.pub "")) h

theorem m_is_pub : ∀ (σ : Subst), σ.valuation thy.sig → ∀ v : Var, v.sort = .pub → ∃ s, σ v = .const (.pub s) := by
  intro σ hσ v hv
  have hg := hσ.1 v
  have hs := (hσ.2 v).2
  rw [hv] at hs
  cases he : σ v with
  | const c => cases c <;> simp_all [TSort.subsort]
  | var w => simp [he] at hg
  | app f ts => simp [he, TSort.subsort] at hs

theorem m_concs_sub_eq : ∀ r : Rule, mRuleOK r → ∀ (σ τ : Subst), σ.wellSorted thy.sig → τ.wellSorted thy.sig → (∀ v, EqE thy.equations thy.sig (σ v) (τ v)) → (r.subst σ).concs.EqE thy.equations thy.sig (r.subst τ).concs := by
  intro r hr σ τ hσ hτ he
  simp only [Rule.subst_concs, FactMultiset.EqE, Multiset.rel_map]
  apply Multiset.rel_refl_of_refl_on
  intro f hf
  refine ⟨rfl, ?_⟩
  simp only [Fact.subst_args]
  apply EqE.subst_congList σ τ he f.args
  · intro t ht; exact (m_sub_good σ hσ t ((hr.2.2.2 f hf t ht).1)).1
  · intro t ht; exact (m_sub_good τ hτ t ((hr.2.2.2 f hf t ht).1)).1

theorem m_concs_clean : ∀ (r : Rule) (σ : Subst) (n : String), mRuleOK r → σ.valuation thy.sig → (∀ v, mHasVar r v → mClean n (mNorm (σ v))) → ∀ f ∈ (r.subst (fun v => mNorm (σ v))).concs, Term.const (.fresh n) ∉ f.subTerms := by
  intro r σ n hr hσ hvars f hf hsub
  rw [Rule.subst_concs, Multiset.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨u, hu, hnu⟩ := (m_fact_subterms _ _).mp hsub
  rw [Fact.subst_args, List.mem_map] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  apply (m_clean_subst n (fun v => mNorm (σ v)) t).mpr _ hnu
  refine ⟨m_nofresh_clean n t (hr.1 g (Multiset.mem_add.mpr (.inr hg)) t ht), ?_⟩
  intro v hv
  rcases (hr.2.2.2 g hg t ht).2 v hv with hvp|hvr
  · obtain ⟨s, hs⟩ := m_is_pub σ hσ v hvp
    rw [hs]
    change mClean n (.const (.pub s))
    simp [mClean, Term.subTerms]
  · exact hvars v hvr

theorem m_prem_clean : ∀ (r ρ : Rule) (σ : Subst) (n : String), mRuleOK r → (r.subst σ).prems.EqE thy.equations thy.sig ρ.prems → (∀ g ∈ ρ.prems, Term.const (.fresh n) ∉ g.subTerms) → ∀ v, mHasVar r v → mClean n (mNorm (σ v)) := by
  intro r ρ σ n hr he hc v hv
  obtain ⟨f, hf, t, ht, hvt⟩ := hv
  have hf' : f.subst σ ∈ (r.subst σ).prems := Multiset.mem_map.mpr ⟨f, hf, rfl⟩
  obtain ⟨g, hg, hfg⟩ := he.mem hf'
  have ht' : t.subst σ ∈ (f.subst σ).args := List.mem_map_of_mem ht
  obtain ⟨u, hu, htu⟩ := m_fact_eq_arg _ _ hfg _ ht'
  have huc : mClean n u := fun hh => hc g hg ((m_fact_subterms _ _).mpr ⟨u, hu, hh⟩)
  have hnorm := m_norm_clean n u huc
  rw [← m_norm_eq htu, m_norm_plain σ t (hr.2.2.1 f hf t ht)] at hnorm
  exact ((m_clean_subst n (fun w => mNorm (σ w)) t).mp hnorm).2 v hvt

theorem m_norm_subst : ∀ (σ : Subst), σ.valuation thy.sig → Subst.wellSorted thy.sig (fun v => mNorm (σ v)) ∧ ∀ v, EqE thy.equations thy.sig (σ v) (mNorm (σ v)) := by
  intro σ hσ
  have h (v : Var) : ((mNorm (σ v)).wellSorted thy.sig ∧ (mNorm (σ v)).sort ≼ v.sort) ∧ EqE thy.equations thy.sig (σ v) (mNorm (σ v)) := by
    have hg := hσ.1 v
    have hw := hσ.2 v
    cases he : σ v with
    | const c => rw [he] at hw; exact ⟨hw, .refl _⟩
    | var w => simp [he] at hg
    | app f ts =>
      rw [he] at hg hw
      have hv : v.sort = .msg := by have hh := hw.2; cases hvs : v.sort <;> simp_all [TSort.subsort]
      rw [hv] at hw ⊢
      exact m_norm_good _ hg hw
  exact ⟨fun v => (h v).1, fun v => (h v).2⟩

abbrev wInstr := String ⊕ (Rule × List (Var × Term))
def wInst : wInstr → Rule
 | .inl n => freshRule.subst (freshSubst n)
 | .inr (r, l) => r.subst (Subst.ofList l)
def wAdvance (S : FactMultiset) (i : wInstr) : FactMultiset :=
 S - lfacts (wInst i).prems + (wInst i).concs
def wAt (S : FactMultiset) (l : List wInstr) (k : Nat) : FactMultiset :=
 match k, l with
 | k+1, i :: is => wAt (wAdvance S i) is k
 | _, _ => S
def wValOK (l : List (Var × Term)) : Prop :=
 ∀ p ∈ l, p.2.isGround = true ∧ mGood p.2 ∧ p.2.sort ≼ p.1.sort
noncomputable instance (l : List (Var × Term)) : Decidable (wValOK l) := by unfold wValOK; infer_instance
def wAllow (r : Rule) : Prop := r ∈ thy.rules ∨ r = MD.out ∨ r = MD.inn
def wValid (S : FactMultiset) (i : wInstr) : Prop :=
 match i with
 | .inl _ => True
 | .inr (r, l) => wAllow r ∧ wValOK l ∧
   (∀ c ∈ (wInst i).concs, c.symbol.name ≠ "Fr") ∧
   lfacts (wInst i).prems ≤ S ∧ (∀ p ∈ pfacts (wInst i).prems, p ∈ S)
def wCheck (S : FactMultiset) : List wInstr → Prop
 | [] => True
 | i :: is => wValid S i ∧ wCheck (wAdvance S i) is
instance (r : Rule) : Decidable (wAllow r) := by
  letI : DecidableEq Rule := fun a b =>
    match a, b with
    | ⟨an, ap, aa, ac⟩, ⟨bn, bp, ba, bc⟩ => decidable_of_iff (an = bn ∧ ap = bp ∧ aa = ba ∧ ac = bc) (by simp [Rule.mk.injEq])
  simp only [wAllow, thy, Set.mem_insert_iff, Set.mem_singleton_iff]; infer_instance
noncomputable instance (S : FactMultiset) (i : wInstr) : Decidable (wValid S i) := by
  rcases i with n | ⟨r, l⟩ <;> unfold wValid <;> infer_instance
noncomputable instance (S : FactMultiset) (is : List wInstr) : Decidable (wCheck S is) := by
  induction is generalizing S with
  | nil => change Decidable True; infer_instance
  | cons i is ih => change Decidable (wValid S i ∧ wCheck (wAdvance S i) is); letI := ih (wAdvance S i); infer_instance
def wDistinct (a b : wInstr) : Prop :=
 match a,b with
 | .inl n, .inl m => n ≠ m
 | _, _ => True
instance (a b : wInstr) : Decidable (wDistinct a b) := by cases a <;> cases b <;> unfold wDistinct <;> infer_instance
def wExecution (l : List wInstr) : Execution l.length :=
 ⟨Vector.ofFn (fun i => wAt 0 l i.val), Vector.ofFn (fun i => wInst (l.get i))⟩

theorem w_at_valid : ∀ (l : List wInstr) (S : FactMultiset) (k : Nat) (h : k < l.length), wCheck S l → wValid (wAt S l k) l[k] ∧ wAt S l (k+1) = wAdvance (wAt S l k) l[k] := by
  intro l; induction l with
  | nil => simp
  | cons i l ih =>
    intro S k hk hc
    change wValid S i ∧ wCheck (wAdvance S i) l at hc
    cases k with
    | zero => exact ⟨hc.1, by cases l <;> rfl⟩
    | succ k => exact ih (wAdvance S i) k (by simpa using hk) hc.2

abbrev wF (n : String) : Term := .const (.fresh n)
abbrev wP (n : String) : Term := .const (.pub n)
abbrev wA (f : String) (ts : List Term) : Term := .app ⟨f, ts.length⟩ ts
abbrev wPair (a b : Term) := wA "pair" [a,b]
abbrev wPK (s : Term) := wA "pk" [s]
abbrev wMult (a b : Term) := wA "multp" [a,b]
abbrev wPlus (a b : Term) := wA "plus" [a,b]
abbrev wMinus (a b : Term) := wA "minus" [a,b]
abbrev wPack (ts : List Term) (z : Term) := ts.foldr wPair z
abbrev wM (n : String) (t : Term) : Var × Term := (⟨n,.msg⟩,t)
abbrev wB (n v : String) : Var × Term := (⟨n,.pub⟩,wP v)
abbrev wN (n v : String) : Var × Term := (⟨n,.fresh⟩,wF v)
abbrev wCmd (r : Rule) (l : List (Var × Term)) : wInstr := .inr (r,l)
abbrev wWire (t : Term) : List wInstr := [wCmd MD.out [wM "x.0" t], wCmd MD.inn [wM "x.0" t]]
abbrev wChannel (src dst : String) (t : Term) : List wInstr :=
 [wCmd rule_ChanOut_S [wB "A" src, wB "B" dst, wM "x" t], wCmd rule_ChanIn_S [wB "A" src, wB "B" dst, wM "x" t]]
abbrev wI := wB "I" "issuer"
abbrev wAS := wB "AS" "app"
abbrev wPS := wB "PS" "platform"
abbrev wV := wB "V" "verifier"
abbrev wIPK := wPK (wF "isk")
abbrev wEPK := wPK (wF "ek")
abbrev wReq := wA "aenc" [wPair (wP "ISSUER_REQ") (wPair (wF "km") (wF "ni")), wEPK]
abbrev wTsk := wA "PRF" [wF "seed",wF "ki",wF "cnt"]
abbrev wQ2 := wMult (wF "p1") wTsk
abbrev wU := wA "U" [wF "u",wF "p1"]
abbrev wH2 (u : Term) := wA "H2" [wEPK,wF "p1",wQ2,u,wIPK,wF "ni"]
abbrev wJoinV := wH2 wU
abbrev wJoinW := wPlus (wF "u") (wMult wJoinV wTsk)
abbrev wMacBody := wPack [wP "gamma", wF "p1", wQ2, wJoinV] wJoinW
abbrev wMac := wA "MAC" [wMacBody,wF "km"]
abbrev wResp (tag : String) := wPack [wP tag,wQ2,wJoinV,wJoinW] wMac
abbrev wCA := wMult (wF "cr") (wF "p1")
abbrev wCB := wMult (wF "isk") wCA
abbrev wCC := wPlus wCB (wMult (wMult (wF "cr") (wF "isk")) wQ2)
abbrev wCD := wMult wTsk wCB
abbrev wCredBody := wPack [wCA,wCB,wCC] wCD
abbrev wCredRaw := wPack [wCA,wCB] wCC
abbrev wCredEnc := wA "aenc" [wPair (wP "creI") wCredRaw,wEPK]
abbrev wCred := wPair (wP "cre") wCredBody
abbrev wChallenge := wPack [wP "V1",wF "nv"] (wF "m")
abbrev wBlind (t : Term) := wMult (wF "l") t
abbrev wSR := wBlind wCA
abbrev wSS := wBlind wCB
abbrev wST := wBlind wCC
abbrev wSW := wBlind wCD
abbrev wH3 := wA "H3" [wSR,wSS,wST,wSW,wF "nv"]
abbrev wSK := wMult wTsk (wF "J")
abbrev wR1 := wMult (wF "rand") (wF "J")
abbrev wR2 := wMult (wF "rand") wSS
abbrev wH4 (r1 r2 : Term) := wA "H4" [wH3,wF "m",wF "J",wSK,wF "bsn",r1,r2,wF "nt"]
abbrev wSH := wH4 wR1 wR2
abbrev wSResp := wA "s" [wF "rand",wTsk]
abbrev wSignReq := wPack [wF "sid",wP "PSSign",wH3,wF "J",wSS,wF "m"] (wF "bsn")
abbrev wSignResp := wPack [wF "sid",wP "PSSignResp",wSK,wSH,wSResp] (wF "nt")
abbrev wSigma := wPack [wP "sigma",wSR,wSS,wST,wSW,wF "J",wSK,wSH,wSResp,wF "nv"] (wF "nt")
abbrev wSigned := wPack [wP "sigma",wF "m"] wSigma
abbrev wJoinCommon : List (Var × Term) := [wM "Q2" wQ2, wM "v" wJoinV, wM "w" wJoinW]
abbrev wCredCommon : List (Var × Term) := [wM "A" wCA, wM "B" wCB, wM "C" wCC]
abbrev wKeyCommon : List (Var × Term) := [wM "DAASeed" (wF "seed"), wM "Ki" (wF "ki"), wM "cnt" (wF "cnt")]
abbrev wSigCommon : List (Var × Term) := [wM "R" wSR,wM "S" wSS,wM "T" wST,wM "W" wSW,wM "nv" (wF "nv"),wM "m" (wF "m")]

theorem w_local : ∀ (S : FactMultiset) (i : wInstr), wValid S i → Step thy.equations thy.sig thy.protocol S (wInst i) (wAdvance S i) ∧ (∀ x, (wAdvance S i - S) = {frFact x} → ∃ n, i = .inl n ∧ x = Term.const (.fresh n)) := by
  intro S i hv
  have hs : wAdvance S i = S - lfacts (wInst i).prems + (wInst i).concs := by rfl
  rcases i with n | ⟨r,l⟩
  · have he : wInst (.inl n) = ⟨"Fresh", 0, 0, {frFact (.const (.fresh n))}⟩ := by simp [wInst, freshRule, Rule.subst, freshSubst, frFact, Fact.subst]
    constructor
    · refine ⟨wInst (.inl n), ⟨freshRule, Set.mem_union_right _ rfl, freshSubst n, freshSubst_valuation n, rfl⟩, Rule.ground_subst (freshSubst_valuation (sig := thy.sig) n).1 _, Rule.EqE.refl _ _ _, fun _ => rfl, ?_, ?_, ?_⟩
      · rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)]; exact hs
      · simpa [he, lfacts] using (Multiset.zero_le S)
      · simp [he, pfacts, TamarinLib.set]
    · intro x h
      have he' : wAdvance S (.inl n) = S + {frFact (.const (.fresh n))} := by simp [wAdvance, he, lfacts]
      rw [he', Multiset.add_comm S, Multiset.add_sub_cancel_right] at h
      exact ⟨n, rfl, by simpa [frFact] using h.symm⟩
  · obtain ⟨hr, hl, hc, hpre, hp⟩ := hv
    have hσ : (Subst.ofList l).valuation thy.sig := Subst.valuation_ofList l (fun p hm => let h := hl p hm; ⟨h.1, h.2.1.1, h.2.2⟩)
    have hr' : r ∈ thy.protocol := by
      rcases hr with hr | rfl | rfl
      · exact Theory.mem_allRules_of_mem hr
      · exact Theory.md_mem_allRules (MD.out_mem _)
      · exact Theory.md_mem_allRules (MD.inn_mem _)
    constructor
    · refine ⟨wInst (.inr (r,l)), gri_of_mem _ hr' hσ, Rule.ground_subst hσ.1 _, Rule.EqE.refl _ _ _, fun _ => rfl, ?_, hpre, hp⟩
      rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)]; exact hs
    · intro x h
      exfalso
      have hm : frFact x ∈ wAdvance S (.inr (r,l)) - S := by rw [h]; simp
      have hz : Multiset.count (frFact x) (wInst (.inr (r,l))).concs = 0 := Multiset.count_eq_zero.2 (fun hm => hc _ hm rfl)
      rw [Multiset.mem_sub, hs, Multiset.count_add, Multiset.count_sub, hz] at hm
      omega

def wProgram : List wInstr :=
 [.inl "ki",.inl "p1",.inl "isk",.inl "bsn",
  wCmd rule_ISSUER_SETUP [wI,wN "Ki" "ki",wN "P1" "p1",wN "isk" "isk",wN "bottom" "bsn"],
  .inl "ek",wCmd rule_PLATFORM_SETUP [wAS,wPS,wN "sk_ek" "ek"],
  .inl "ni",.inl "km", wCmd rule_ISSUER_JOIN_ONE [wI,wAS,wPS,wN "ni" "ni",wN "km" "km",wM "ipk" wIPK,wM "pk_ek" wEPK]] ++
 wWire wReq ++ [wCmd rule_AS_JOIN_ONE [wAS,wPS,wM "km" (wF "km"),wM "ni" (wF "ni"),wM "pk_ek" wEPK]] ++
 wChannel "app" "platform" wReq ++
 [.inl "seed",.inl "cnt",.inl "u", wCmd rule_PS_JOIN_ONE [wAS,wPS,wI,wM "km" (wF "km"),wM "ni" (wF "ni"),wM "sk_ek" (wF "ek"),wN "DAASeed" "seed",wN "cnt" "cnt",wN "u" "u",wM "Ki" (wF "ki"),wM "ipk" wIPK,wM "P1" (wF "p1")]] ++
 wChannel "platform" "app" (wResp "PS_RESP_OUT") ++
 [wCmd rule_AS_JOIN_TWO ([wAS,wPS,wM "gamma" wMac] ++ wJoinCommon)] ++
 wWire (wResp "PS_RESP") ++
 [.inl "cr", wCmd rule_ISSUER_JOIN_TWO ([wI,wPS,wM "km" (wF "km"),wM "ni" (wF "ni"),wN "creRandom" "cr",wM "isk" (wF "isk"),wM "ipk" wIPK,wM "P1" (wF "p1"),wM "pk_ek" wEPK] ++ wJoinCommon)] ++
 wWire wCredEnc ++ [wCmd rule_AS_JOIN_THREE [wAS,wPS,wM "cre" wCredRaw,wM "pk_ek" wEPK]] ++
 wChannel "app" "platform" wCredEnc ++
 [wCmd rule_PS_JOIN_TWO ([wAS,wPS,wM "sk_ek" (wF "ek")] ++ wCredCommon ++ wKeyCommon)] ++
 wChannel "platform" "app" wCred ++
 [wCmd rule_AS_JOIN_FOUR ([wAS,wPS,wI,wM "ipk" wIPK,wM "D" wCD] ++ wCredCommon),
 .inl "nv",.inl "m", wCmd rule_VERIFIER_SIGN_ONE [wV,wN "nv" "nv",wN "m" "m"]] ++
 wWire wChallenge ++
 [.inl "J",.inl "l",.inl "sid", wCmd rule_AS_SIGN_ONE ([wAS,wPS,wI,wM "nv" (wF "nv"),wM "m" (wF "m"),wM "bsn" (wF "bsn"),wN "J" "J",wN "l" "l",wN "sid" "sid",wM "D" wCD] ++ wCredCommon)] ++
 wChannel "app" "platform" wSignReq ++
 [.inl "nt",.inl "rand",wCmd rule_PS_SIGN_ONE ([wAS,wPS,wN "J" "J",wN "sid" "sid",wM "bsn" (wF "bsn"),wN "nt" "nt",wN "randS1" "rand"] ++ wSigCommon ++ wKeyCommon)] ++
 wChannel "platform" "app" wSignResp ++
 [wCmd rule_AS_SIGN_TWO ([wAS,wPS,wN "J" "J",wN "sid" "sid",wM "K" wSK,wM "h" wSH,wN "randS1" "rand",wM "tsk" wTsk,wN "nt" "nt"] ++ wSigCommon)] ++
 wWire wSigned ++
 [wCmd rule_VERIFIER_VERIFY_ONE_WITH_STATE ([wI,wV,wM "bsn" (wF "bsn"),wM "ipk" wIPK,wM "J" (wF "J"),wM "K" wSK,wM "h" wSH,wM "randS1" (wF "rand"),wM "tsk" wTsk,wM "nt" (wF "nt")] ++ wSigCommon)]
abbrev wTrace := (wExecution wProgram).trace

theorem w_exec_ok : ∀ (l : List wInstr), wCheck 0 l → l.Pairwise wDistinct → (wExecution l).wellFormed thy.equations thy.sig thy.protocol := by
  intro l hc hd
  unfold Execution.wellFormed
  simp only [wExecution, Vector.getElem_ofFn]
  refine ⟨by cases l <;> rfl, ?_, ?_⟩
  · intro i hi
    have hv := w_at_valid l 0 i hi hc
    rw [hv.2]
    exact (w_local _ _ hv.1).1
  · intro i j x hi hj hne h1 h2
    have hvi := w_at_valid l 0 i hi hc
    have hvj := w_at_valid l 0 j hj hc
    rw [hvi.2] at h1
    rw [hvj.2] at h2
    rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at h1 h2
    obtain ⟨ni, hni, rfl⟩ := (w_local _ _ hvi.1).2 _ h1
    obtain ⟨nj, hnj, he⟩ := (w_local _ _ hvj.1).2 _ h2
    have hn : ni = nj := by simpa using he
    subst nj
    rw [List.pairwise_iff_getElem] at hd
    rcases lt_or_gt_of_ne hne with hh | hh
    · have hv := hd i j hi hj hh
      rw [hni, hnj] at hv
      exact hv rfl
    · have hv := hd j i hj hi hh
      rw [hni, hnj] at hv
      exact hv rfl

abbrev wVar (s : String) := Term.var ⟨s, .msg⟩
abbrev wEqFact (t u : Term) : Fact := ⟨⟨"Eq",false,2⟩,[t,u]⟩
abbrev wAccept := wA "accept" []
abbrev wVerifyMAC (m k : Term) := wA "verifyMAC" [m,wA "MAC" [m,k],k]
abbrev wCalcU (p q v w : Term) := wA "calcU" [wMinus (wMult w p) (wMult v q)]
abbrev wCalcR1 (s j h k : Term) := wA "calcR1" [wMinus (wMult s j) (wMult h k)]
abbrev wCalcR2 (s b h w : Term) := wA "calcR2" [wMinus (wMult s b) (wMult h w)]
abbrev wSymTsk := wA "PRF" [wVar "DAASeed",wVar "Ki",wVar "cnt"]
abbrev wSymQ := wMult (wVar "P1") wSymTsk
abbrev wSymU := wA "U" [wVar "uu",wVar "P1"]
abbrev wSymJV := wA "H2" [wPK (wVar "sk_ek"),wVar "P1",wSymQ,wSymU,wPK (wVar "isk"),wVar "ni"]
abbrev wSymJW := wPlus (wVar "uu") (wMult wSymJV wSymTsk)
abbrev wSymA := wMult (wVar "creRandom") (wVar "P1")
abbrev wSymB := wMult (wVar "isk") wSymA
abbrev wSymC := wPlus wSymB (wMult (wMult (wVar "creRandom") (wVar "isk")) wSymQ)
abbrev wSymD := wMult wSymTsk wSymB
abbrev wSymBlind (t : Term) := wMult (wVar "l") t
abbrev wSymS := wSymBlind wSymB
abbrev wSymW := wSymBlind wSymD
abbrev wSymH3 := wA "H3" [wSymBlind wSymA,wSymS,wSymBlind wSymC,wSymW,wVar "nv"]
abbrev wSymK := wMult wSymTsk (wVar "J")
abbrev wSymR1 := wMult (wVar "randS1") (wVar "J")
abbrev wSymR2 := wMult (wVar "randS1") wSymS
abbrev wSymSH := wA "H4" [wSymH3,wVar "m",wVar "J",wSymK,wVar "bsn",wSymR1,wSymR2,wVar "nt"]
abbrev wSymResp := wA "s" [wVar "randS1",wSymTsk]
def wAxMac : Equation := ⟨wVerifyMAC (wVar "m") (wVar "k"), wAccept⟩
def wAxU : Equation := ⟨wCalcU (wVar "P1") wSymQ wSymJV wSymJW, wSymU⟩
def wAxCre : Equation := ⟨wA "verifyCre" [wSymA,wSymB,wSymC,wSymD,wPK (wVar "isk")], wAccept⟩
def wAxBlind : Equation := ⟨wA "verifyBlindCre" [wSymBlind wSymA,wSymS,wSymBlind wSymC,wSymW,wPK (wVar "isk")], wAccept⟩
def wAxR1 : Equation := ⟨wCalcR1 wSymResp (wVar "J") wSymSH wSymK, wSymR1⟩
def wAxR2 : Equation := ⟨wCalcR2 wSymResp wSymS wSymSH wSymW, wSymR2⟩
abbrev wSubU := [wM "P1" (wF "p1"),wM "uu" (wF "u"),wM "isk" (wF "isk"),wM "sk_ek" (wF "ek"),wM "ni" (wF "ni")] ++ wKeyCommon
abbrev wSubCre := [wM "P1" (wF "p1"),wM "creRandom" (wF "cr"),wM "isk" (wF "isk"),wM "l" (wF "l")] ++ wKeyCommon
abbrev wSubSign := [wM "J" (wF "J"),wM "randS1" (wF "rand"),wM "nv" (wF "nv"),wM "m" (wF "m"),wM "nt" (wF "nt"),wM "bsn" (wF "bsn")] ++ wSubCre
abbrev wGU := wCalcU (wF "p1") wQ2 wJoinV wJoinW
abbrev wGR1 := wCalcR1 wSResp (wF "J") wSH wSK
abbrev wGR2 := wCalcR2 wSResp wSS wSH wSW
abbrev wEqList : List (Term × Term) := [
 (wVerifyMAC wMacBody (wF "km"),wAccept), (wJoinV,wH2 wGU),
 (wA "verifyCre" [wCA,wCB,wCC,wCD,wIPK],wAccept),
 (wA "verifyBlindCre" [wSR,wSS,wST,wSW,wIPK],wAccept), (wH4 wGR1 wGR2,wSH)]
def wEqAudit (i : wInstr) := ∀ g ∈ (wInst i).acts, g.symbol.name = "Eq" → g ∈ wEqList.map (fun p => wEqFact p.1 p.2)
instance (i : wInstr) : Decidable (wEqAudit i) := by unfold wEqAudit; infer_instance
def wSelected (s : String) : Bool := ["IssuerInit","PlatformStart","Unique_Pairing","UniqueExecJoin","UniqueExecSign"].contains s
def wIsConst : Term → Bool | .const _ => true | _ => false
def wUniqueRow (r : wInstr) : Prop := ∀ g ∈ (wInst r).acts, wSelected g.symbol.name = true → g.args.all wIsConst = true
instance (r : wInstr) : Decidable (wUniqueRow r) := by unfold wUniqueRow; infer_instance
def wSeparate (a b : wInstr) : Prop := ∀ f ∈ (wInst a).acts, wSelected f.symbol.name = true → f ∉ (wInst b).acts
instance (a b : wInstr) : Decidable (wSeparate a b) := by unfold wSeparate; infer_instance
def wNoReveals (r : wInstr) : Prop := ∀ g ∈ (wInst r).acts, g.symbol.name ∉ (["IssuerKeyReveal","RevealEK","RevealTsk"] : List String)
instance (r : wInstr) : Decidable (wNoReveals r) := by unfold wNoReveals; infer_instance
def wNeqFact : Fact := ⟨⟨"Neq", false, 2⟩, [wP "app", wP "platform"]⟩
def wNeqAudit (i : wInstr) := ∀ g ∈ (wInst i).acts, g.symbol.name = "Neq" → g = wNeqFact
instance (i : wInstr) : Decidable (wNeqAudit i) := by unfold wNeqAudit; infer_instance

theorem w_program_trace : thy.Traces wTrace := by
  refine ⟨wExecution wProgram, w_exec_ok _ ?_ ?_, rfl⟩
  · decide +kernel
  · decide +kernel

theorem w_inst_ax : ∀ (e : Equation) (l : List (Var × Term)), e ∈ thy.equations → wValOK l → EqE thy.equations thy.sig (e.lhs.subst (Subst.ofList l)) (e.rhs.subst (Subst.ofList l)) := by
  intro e l he hl
  have hd := m_eq_data e he
  exact EqE.ax e _ he ⟨hd.2.2.2.2.2.1.1, hd.2.2.2.2.2.2.1.1, hd.2.2.2.2.2.2.2⟩ (Subst.wellSorted_ofList l (fun p hp => ⟨(hl p hp).2.1.1, (hl p hp).2.2⟩))

theorem w_audit : (∀ r ∈ wProgram, wEqAudit r ∧ wUniqueRow r ∧ wNoReveals r ∧ wNeqAudit r) ∧ wProgram.Pairwise wSeparate := by
  decide +kernel

theorem w_const_eq : ∀ {f g : Fact}, f.args.all wIsConst = true → g.args.all wIsConst = true → Fact.EqE thy.equations thy.sig f g → f = g := by
  intro ⟨fs,fa⟩ ⟨gs,ga⟩ hf hg ⟨hs, he⟩
  change fs = gs at hs; subst gs
  congr 1
  change fa.all wIsConst = true at hf
  change ga.all wIsConst = true at hg
  change List.Forall₂ (EqE thy.equations thy.sig) fa ga at he
  induction he with
  | nil => rfl
  | @cons a b as bs hab _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hf hg
    have ht := m_norm_eq hab
    have h : a = b := by
      cases a <;> cases b <;> first | exact ht | simp [wIsConst] at hf hg
    rw [h, ih hf.2 hg.2]

theorem w_occurrence : ∀ (l : List wInstr) (f : Fact) (i : String) (θ : Valuation thy.sig), (Formula.act f i).sat thy.equations thy.sig (wExecution l).trace θ ↔ ∃ k : Nat, ∃ hk : k < l.length, θ.time i = (k : Rat) + 1 ∧ ∃ g ∈ (wInst l[k]).acts, Fact.EqE thy.equations thy.sig (f.subst θ.1) g := by
  intro l f i θ
  have hm (k : Nat) (hk : k < l.length) (g : Fact) : g ∈ ((wExecution l).trace)[k] ↔ g ∈ (wInst l[k]).acts := by
    simp only [Execution.trace, Vector.getElem_map, wExecution, Vector.getElem_ofFn]
    rfl
  unfold Formula.sat Fact.memE Trace.at
  constructor
  · rintro ⟨_, g, ⟨k, hk, ht, hg⟩, he⟩
    exact ⟨k, hk, ht, g, (hm k hk g).1 hg, he⟩
  · rintro ⟨k, hk, ht, g, hg, he⟩
    refine ⟨⟨k+1, ⟨by omega, hk⟩, by rw [ht]; push_cast; rfl⟩, g, ⟨k, hk, ht, (hm k hk g).2 hg⟩, he⟩

theorem w_eq_sound : ∀ p ∈ wEqList, EqE thy.equations thy.sig p.1 p.2 := by
  have hmac := w_inst_ax wAxMac [wM "m" wMacBody,wM "k" (wF "km")] (by simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (by decide +kernel)
  have hu : EqE thy.equations thy.sig wGU wU := w_inst_ax wAxU wSubU (by simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (by decide +kernel)
  have hcre := w_inst_ax wAxCre wSubCre (by simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff]; right; right; right; right; right; exact Or.inl rfl) (by decide +kernel)
  have hblind := w_inst_ax wAxBlind wSubCre (by simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff]; right; right; right; right; right; right; exact Or.inl rfl) (by decide +kernel)
  have hr1 : EqE thy.equations thy.sig wGR1 wR1 := w_inst_ax wAxR1 wSubSign (by simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff]; right; right; right; right; right; right; right; exact Or.inl rfl) (by decide +kernel)
  have hr2 : EqE thy.equations thy.sig wGR2 wR2 := w_inst_ax wAxR2 wSubSign (by simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff]; right; right; right; right; right; right; right; right; exact Or.inl rfl) (by decide +kernel)
  intro p hp
  simp only [wEqList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact hmac
  · exact EqE.app ⟨"H2",6⟩ (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons hu.symm (.cons (.refl _) (.cons (.refl _) .nil)))))) (show mGood wJoinV from by decide +kernel).1 (show mGood (wH2 wGU) from by decide +kernel).1
  · exact hcre
  · exact hblind
  · exact EqE.app ⟨"H4",8⟩ (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons hr1 (.cons hr2 (.cons (.refl _) .nil)))))))) (show mGood (wH4 wGR1 wGR2) from by decide +kernel).1 (show mGood wSH from by decide +kernel).1

theorem w_eq_occ : ∀ {θ : Valuation thy.sig} {x y : Term} {i : String}, (Formula.act (wEqFact x y) i).sat thy.equations thy.sig wTrace θ → EqE thy.equations thy.sig (x.subst θ.1) (y.subst θ.1) := by
  intro θ x y i h
  obtain ⟨k,hk,_,g,hg,he⟩ := (w_occurrence _ _ _ _).1 h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.1 ((w_audit.1 _ (List.getElem_mem hk)).1 g hg (by rw [← he.1]; rfl))
  have he' : EqE thy.equations thy.sig (x.subst θ.1) p.1 ∧ EqE thy.equations thy.sig (y.subst θ.1) p.2 := by simpa only [Fact.subst_args, List.map_cons, List.map_nil, Forall2.cons_iff, Forall2.nil_iff, and_true] using he.2
  exact he'.1.trans ((w_eq_sound p hp).trans he'.2.symm)

theorem w_absent : ∀ {θ : Valuation thy.sig} {f : Fact} {i : String}, f.symbol.name ∈ (["IssuerKeyReveal","RevealEK","RevealTsk"] : List String) → ¬ (Formula.act f i).sat thy.equations thy.sig wTrace θ := by
  intro θ f i hf hi
  obtain ⟨k,hk,_,g,hg,he⟩ := (w_occurrence _ _ _ _).1 hi
  exact (w_audit.1 _ (List.getElem_mem hk)).2.2.1 g hg (by rw [← he.1]; exact hf)

theorem w_neq_occ : ∀ {θ : Valuation thy.sig} {x : Term} {i : String}, ¬ (Formula.act ⟨⟨"Neq",false,2⟩,[x,x]⟩ i).sat thy.equations thy.sig wTrace θ := by
  intro θ x i h
  obtain ⟨k,hk,_,g,hg,he⟩ := (w_occurrence _ _ _ _).1 h
  have hne := (w_audit.1 _ (List.getElem_mem hk)).2.2.2 g hg (by rw [← he.1]; rfl)
  subst g
  have he' : EqE thy.equations thy.sig (x.subst θ.1) (wP "app") ∧ EqE thy.equations thy.sig (x.subst θ.1) (wP "platform") := by simpa only [wNeqFact, Fact.subst_args, List.map_cons, List.map_nil, Forall2.cons_iff, Forall2.nil_iff, and_true] using he.2
  have ht := m_norm_eq (he'.1.symm.trans he'.2)
  change wP "app" = wP "platform" at ht
  exact (by decide : wP "app" ≠ wP "platform") ht

def wTime (q : Rat) : Dom thy.sig .temp := ⟨tp q, ⟨q,rfl⟩, by simp [tp]⟩
abbrev wZero (s : String) : Fact := ⟨⟨s,false,0⟩,[]⟩
abbrev wOne (s : String) (t : Term) : Fact := ⟨⟨s,false,1⟩,[t]⟩
abbrev wTwo (s : String) (t u : Term) : Fact := ⟨⟨s,false,2⟩,[t,u]⟩
abbrev wTag (s : String) := wOne s (wVar "x")

theorem w_unique_occ : ∀ {θ : Valuation thy.sig} {f : Fact} {i j : String}, wSelected f.symbol.name = true → (Formula.act f i).sat thy.equations thy.sig wTrace θ → (Formula.act f j).sat thy.equations thy.sig wTrace θ → θ.time i = θ.time j := by
  intro θ f i j hf hi hj
  obtain ⟨k,hk,ht,g,hg,heg⟩ := (w_occurrence _ _ _ _).1 hi
  obtain ⟨l,hl,hs,b,hb,heb⟩ := (w_occurrence _ _ _ _).1 hj
  have hm := heg.symm.trans heb
  have hng : wSelected g.symbol.name = true := by rw [← heg.1]; exact hf
  have hnb : wSelected b.symbol.name = true := by rw [← heb.1]; exact hf
  have hg' := (w_audit.1 _ (List.getElem_mem hk)).2.1 g hg hng
  have hb' := (w_audit.1 _ (List.getElem_mem hl)).2.1 b hb hnb
  have hgb := w_const_eq hg' hb' hm
  have hd := List.pairwise_iff_getElem.1 w_audit.2
  have he : k = l := by
    rcases lt_trichotomy k l with h | h | h
    · exact False.elim ((hd k l hk hl h) g hg hng (hgb ▸ hb))
    · exact h
    · exact False.elim ((hd l k hl hk h) b hb hnb (hgb ▸ hg))
  rw [ht, hs, he]

theorem w_zero_occ : ∀ (θ : Valuation thy.sig) (i : String) (k : Nat) (hk : k < wProgram.length) (s : String), θ.1 ⟨i,.temp⟩ = tp ((k : Rat) + 1) → wZero s ∈ (wInst wProgram[k]).acts → (Formula.act (wZero s) i).sat thy.equations thy.sig wTrace θ := by
  intro θ i k hk s ht ha
  apply (w_occurrence _ _ _ _).2
  exact ⟨k,hk,Valuation.time_of_eq ht,_,ha,Fact.EqE.refl _ _ _⟩

theorem w_no_reveal_formula : ∀ (s t : String) (θ : Valuation thy.sig), s ∈ (["IssuerKeyReveal","RevealEK","RevealTsk"] : List String) → (Formula.not (.ex ⟨"C",.msg⟩ (.ex ⟨t,.temp⟩ (.act (wOne s (wVar "C")) t)))).sat thy.equations thy.sig wTrace θ := by
  intro s t θ hs h
  obtain ⟨x,i,hi⟩ := h
  exact w_absent (f := wOne s (wVar "C")) (i := t) hs hi

theorem w_admissible : thy.Admissible wTrace := by
  intro φ hφ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · intro θ i j h
    exact w_unique_occ (f := wZero "IssuerInit") (i := "i") (j := "j") (by decide) h.1 h.2
  · intro θ i j x h
    exact w_unique_occ (f := wTag "Unique_Pairing") (i := "i") (j := "j") (by decide) h.1 h.2
  · intro θ i j x y h
    exact w_unique_occ (f := wTwo "PlatformStart" (wVar "x") (wVar "y")) (i := "i") (j := "j") (by decide) h.1 h.2
  · intro θ i x y h
    exact w_eq_occ (x := wVar "x") (y := wVar "y") (i := "i") h
  · intro θ i x
    exact w_neq_occ (x := wVar "x") (i := "i")

theorem w_unique_formula : ∀ (s : String) (θ : Valuation thy.sig), wSelected s = true → (Formula.all ⟨"i",.temp⟩ (.all ⟨"j",.temp⟩ (.all ⟨"x",.msg⟩ (.imp (.and (.act (wTag s) "i") (.act (wTag s) "j")) (.tpeq "i" "j"))))).sat thy.equations thy.sig wTrace θ := by
  intro s θ hs i j x h
  exact w_unique_occ (f := wTag s) (i := "i") (j := "j") hs h.1 h.2

def dProgram : List wInstr := wProgram.take 54 ++ [wCmd rule_VERIFIER_VERIFY_ONE_NO_STATE ([wI,wB "V" "other-verifier",wM "bsn" (wF "bsn"),wM "ipk" wIPK,wM "J" (wF "J"),wM "K" wSK,wM "h" wSH,wM "randS1" (wF "rand"),wM "tsk" wTsk,wM "nt" (wF "nt")] ++ wSigCommon)]
abbrev dTrace := (wExecution dProgram).trace

theorem d_send_audit : ∀ r ∈ dProgram, ∀ g ∈ (wInst r).acts, g.symbol.name = "Send" → g = wTwo "Send" (wP "verifier") (wF "nv") := by
    decide +kernel

theorem d_audit : (∀ r ∈ dProgram, wEqAudit r ∧ wUniqueRow r ∧ wNeqAudit r) ∧ dProgram.Pairwise wSeparate := by
    constructor <;> decide +kernel

theorem d_program_trace : thy.Traces dTrace := by
    refine ⟨wExecution dProgram, w_exec_ok _ ?_ ?_, rfl⟩
    · decide +kernel
    · decide +kernel

def dVerifier : Dom thy.sig .msg := ⟨wP "other-verifier", ⟨rfl,rfl⟩, by simp⟩
def dNonce : Dom thy.sig .msg := ⟨wF "nv", ⟨rfl,rfl⟩, by simp⟩

theorem d_admissible : thy.Admissible dTrace := by
    have uniq : ∀ {θ : Valuation thy.sig} {f : Fact} {i j : String}, wSelected f.symbol.name = true → (Formula.act f i).sat thy.equations thy.sig dTrace θ → (Formula.act f j).sat thy.equations thy.sig dTrace θ → θ.time i = θ.time j := by
      intro θ f i j hf hi hj
      obtain ⟨k,hk,ht,g,hg,heg⟩ := (w_occurrence _ _ _ _).1 hi
      obtain ⟨l,hl,hs,b,hb,heb⟩ := (w_occurrence _ _ _ _).1 hj
      have hng : wSelected g.symbol.name = true := by rw [← heg.1]; exact hf
      have hnb : wSelected b.symbol.name = true := by rw [← heb.1]; exact hf
      have hg' := (d_audit.1 _ (List.getElem_mem hk)).2.1 g hg hng
      have hb' := (d_audit.1 _ (List.getElem_mem hl)).2.1 b hb hnb
      have hgb := w_const_eq hg' hb' (heg.symm.trans heb)
      have hd := List.pairwise_iff_getElem.1 d_audit.2
      have he : k = l := by
        rcases lt_trichotomy k l with h | h | h
        · exact False.elim ((hd k l hk hl h) g hg hng (hgb ▸ hb))
        · exact h
        · exact False.elim ((hd l k hl hk h) b hb hnb (hgb ▸ hg))
      rw [ht, hs, he]
    have eqs : ∀ {θ : Valuation thy.sig} {x y : Term} {i : String}, (Formula.act (wEqFact x y) i).sat thy.equations thy.sig dTrace θ → EqE thy.equations thy.sig (x.subst θ.1) (y.subst θ.1) := by
      intro θ x y i h
      obtain ⟨k,hk,_,g,hg,he⟩ := (w_occurrence _ _ _ _).1 h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.1 ((d_audit.1 _ (List.getElem_mem hk)).1 g hg (by rw [← he.1]; rfl))
      have he' : EqE thy.equations thy.sig (x.subst θ.1) p.1 ∧ EqE thy.equations thy.sig (y.subst θ.1) p.2 := by simpa only [Fact.subst_args, List.map_cons, List.map_nil, Forall2.cons_iff, Forall2.nil_iff, and_true] using he.2
      exact he'.1.trans ((w_eq_sound p hp).trans he'.2.symm)
    have neqs : ∀ {θ : Valuation thy.sig} {x : Term} {i : String}, ¬ (Formula.act (wTwo "Neq" x x) i).sat thy.equations thy.sig dTrace θ := by
      intro θ x i h
      obtain ⟨k,hk,_,g,hg,he⟩ := (w_occurrence _ _ _ _).1 h
      have hne := (d_audit.1 _ (List.getElem_mem hk)).2.2 g hg (by rw [← he.1]; rfl)
      subst g
      have he' : EqE thy.equations thy.sig (x.subst θ.1) (wP "app") ∧ EqE thy.equations thy.sig (x.subst θ.1) (wP "platform") := by simpa only [wNeqFact, Fact.subst_args, List.map_cons, List.map_nil, Forall2.cons_iff, Forall2.nil_iff, and_true] using he.2
      have ht := m_norm_eq (he'.1.symm.trans he'.2)
      change wP "app" = wP "platform" at ht
      exact (by decide : wP "app" ≠ wP "platform") ht
    intro φ hφ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl
    · intro θ i j h
      exact uniq (f := wZero "IssuerInit") (i := "i") (j := "j") (by decide) h.1 h.2
    · intro θ i j x h
      exact uniq (f := wTag "Unique_Pairing") (i := "i") (j := "j") (by decide) h.1 h.2
    · intro θ i j x y h
      exact uniq (f := wTwo "PlatformStart" (wVar "x") (wVar "y")) (i := "i") (j := "j") (by decide) h.1 h.2
    · intro θ i x y h
      exact eqs (x := wVar "x") (y := wVar "y") (i := "i") h
    · intro θ i x
      exact neqs (x := wVar "x") (i := "i")

abbrev anonSub := [wI,wPS,wM "bsn" (wF "bsn"),wM "ipk" wIPK,wM "J" (wF "J"),wM "K" wSK,wM "h" wSH,wM "randS1" (wF "rand"),wM "tsk" wTsk,wM "tsk1" wTsk,wM "nt" (wF "nt")] ++ wSigCommon

def anonProgram : List wInstr := wProgram.take 54 ++ [wCmd rule_REVEAL_TSK [wPS,wM "tsk" wTsk], wCmd rule_DEANONYMISE anonSub]
abbrev anonTrace := (wExecution anonProgram).trace

def anonAx : Equation := ⟨wA "checkAnon" [wSymS,wSymW,wVar "J",wSymK,wSymTsk], wA "deanon" []⟩
abbrev anonCheck := wA "checkAnon" [wSS,wSW,wF "J",wSK,wTsk]
abbrev anonEqList : List (Term × Term) := (anonCheck,wA "deanon" []) :: wEqList

def anonAudit (i : wInstr) := ∀ g ∈ (wInst i).acts, g.symbol.name = "Eq" → g ∈ anonEqList.map (fun p => wEqFact p.1 p.2)
instance (i : wInstr) : Decidable (anonAudit i) := by unfold anonAudit; infer_instance

def anonApp : Dom thy.sig .msg := ⟨wP "app", ⟨rfl,rfl⟩, by simp⟩
def anonPS : Dom thy.sig .msg := ⟨wP "platform", ⟨rfl,rfl⟩, by simp⟩
def anonSig : Dom thy.sig .msg := ⟨wSigma, ⟨rfl,rfl⟩, (show mGood wSigma from by decide +kernel).1⟩
def anonTsk : Dom thy.sig .msg := ⟨wTsk, ⟨rfl,rfl⟩, (show mGood wTsk from by decide +kernel).1⟩
abbrev anonThree (s : String) (a b c : Term) : Fact := ⟨⟨s,false,3⟩,[a,b,c]⟩

theorem anon_eq_sound : ∀ p ∈ anonEqList, EqE thy.equations thy.sig p.1 p.2 := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact w_inst_ax anonAx wSubSign (by simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))) (by decide +kernel)
  · exact w_eq_sound p hp

theorem anon_audit : (∀ r ∈ anonProgram, anonAudit r ∧ wUniqueRow r ∧ wNeqAudit r) ∧ anonProgram.Pairwise wSeparate := by
  constructor <;> decide +kernel

theorem anon_trace : thy.Traces anonTrace := by
  refine ⟨wExecution anonProgram, w_exec_ok _ ?_ ?_, rfl⟩
  · decide +kernel
  · decide +kernel

theorem anon_admissible : thy.Admissible anonTrace := by
  have uniq : ∀ {θ : Valuation thy.sig} {f : Fact} {i j : String}, wSelected f.symbol.name = true → (Formula.act f i).sat thy.equations thy.sig anonTrace θ → (Formula.act f j).sat thy.equations thy.sig anonTrace θ → θ.time i = θ.time j := by
    intro θ f i j hf hi hj
    obtain ⟨k,hk,ht,g,hg,heg⟩ := (w_occurrence _ _ _ _).1 hi
    obtain ⟨l,hl,hs,b,hb,heb⟩ := (w_occurrence _ _ _ _).1 hj
    have hng : wSelected g.symbol.name = true := by rw [← heg.1]; exact hf
    have hnb : wSelected b.symbol.name = true := by rw [← heb.1]; exact hf
    have hg' := (anon_audit.1 _ (List.getElem_mem hk)).2.1 g hg hng
    have hb' := (anon_audit.1 _ (List.getElem_mem hl)).2.1 b hb hnb
    have hgb := w_const_eq hg' hb' (heg.symm.trans heb)
    have hd := List.pairwise_iff_getElem.1 anon_audit.2
    have he : k = l := by
      rcases lt_trichotomy k l with h | h | h
      · exact False.elim ((hd k l hk hl h) g hg hng (hgb ▸ hb))
      · exact h
      · exact False.elim ((hd l k hl hk h) b hb hnb (hgb ▸ hg))
    rw [ht, hs, he]
  have eqs : ∀ {θ : Valuation thy.sig} {x y : Term} {i : String}, (Formula.act (wEqFact x y) i).sat thy.equations thy.sig anonTrace θ → EqE thy.equations thy.sig (x.subst θ.1) (y.subst θ.1) := by
    intro θ x y i h
    obtain ⟨k,hk,_,g,hg,he⟩ := (w_occurrence _ _ _ _).1 h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.1 ((anon_audit.1 _ (List.getElem_mem hk)).1 g hg (by rw [← he.1]; rfl))
    have he' : EqE thy.equations thy.sig (x.subst θ.1) p.1 ∧ EqE thy.equations thy.sig (y.subst θ.1) p.2 := by simpa only [Fact.subst_args, List.map_cons, List.map_nil, Forall2.cons_iff, Forall2.nil_iff, and_true] using he.2
    exact he'.1.trans ((anon_eq_sound p hp).trans he'.2.symm)
  have neqs : ∀ {θ : Valuation thy.sig} {x : Term} {i : String}, ¬ (Formula.act (wTwo "Neq" x x) i).sat thy.equations thy.sig anonTrace θ := by
    intro θ x i h
    obtain ⟨k,hk,_,g,hg,he⟩ := (w_occurrence _ _ _ _).1 h
    have hne := (anon_audit.1 _ (List.getElem_mem hk)).2.2 g hg (by rw [← he.1]; rfl)
    subst g
    have he' : EqE thy.equations thy.sig (x.subst θ.1) (wP "app") ∧ EqE thy.equations thy.sig (x.subst θ.1) (wP "platform") := by simpa only [wNeqFact, Fact.subst_args, List.map_cons, List.map_nil, Forall2.cons_iff, Forall2.nil_iff, and_true] using he.2
    have ht := m_norm_eq (he'.1.symm.trans he'.2)
    change wP "app" = wP "platform" at ht
    exact (by decide : wP "app" ≠ wP "platform") ht
  intro φ hφ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · intro θ i j h
    exact uniq (f := wZero "IssuerInit") (i := "i") (j := "j") (by decide) h.1 h.2
  · intro θ i j x h
    exact uniq (f := wTag "Unique_Pairing") (i := "i") (j := "j") (by decide) h.1 h.2
  · intro θ i j x y h
    exact uniq (f := wTwo "PlatformStart" (wVar "x") (wVar "y")) (i := "i") (j := "j") (by decide) h.1 h.2
  · intro θ i x y h
    exact eqs (x := wVar "x") (y := wVar "y") (i := "i") h
  · intro θ i x
    exact neqs (x := wVar "x") (i := "i")

noncomputable def aVars : Term → List Var := Term.rec (motive_1 := fun _ => List Var) (motive_2 := fun _ => List Var)
  (fun _ => []) (fun v => [v]) (fun f _ ih => if f.name = "pk" then [] else ih) [] (fun _ _ a b => a ++ b)

noncomputable def aClean (n : String) : Term → Prop := Term.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop)
  (fun c => c ≠ .fresh n) (fun _ => True) (fun f _ ih => f.name = "pk" ∨ ih) True (fun _ _ a b => a ∧ b)

noncomputable def aNF (f : Fact) : Fact := ⟨f.symbol, f.args.map mNorm⟩

def aHasVar (r : Rule) (v : Var) : Prop := ∃ f ∈ r.prems, ∃ t ∈ f.args, v ∈ aVars t

def aRuleOK (r : Rule) : Prop := ∀ f ∈ r.concs, ∀ t ∈ f.args, ∀ v ∈ aVars t, v.sort = .pub ∨ aHasVar r v

noncomputable instance (r : Rule) (v : Var) : Decidable (aHasVar r v) :=
  @Multiset.decidableExistsMultiset _ _ _ (fun f => List.decidableBEx (fun t => v ∈ aVars t) f.args)
noncomputable instance (r : Rule) : Decidable (aRuleOK r) := by unfold aRuleOK; infer_instance

abbrev aKey (tag : String) (I k : Term) : Fact := ⟨⟨tag,true,2⟩,[I,k]⟩
abbrev aSK (I : Term) (n : String) := aKey "F_IssuerSK" I (wF n)
abbrev aPK (I : Term) (n : String) := aKey "F_IssuerPK" I (wPK (wF n))
def aSeen (tr : List (List Fact)) (f : Fact) : Prop := ∃ acts ∈ tr, ∃ g ∈ acts, aNF g = f

def aFrBound (S : List Fact) (ns : List Term) : Prop :=
  (∀ f ∈ S, f.symbol.name = "Fr" → ∃ n : String, f = frFact (wF n)) ∧
  (∀ n : String, (S : Multiset Fact).count (frFact (wF n)) ≤ if wF n ∈ ns then 1 else 0)

def aAvailable (S : List Fact) (ns : List Term) : Prop :=
  ∀ n : String, (wF n ∉ ns ∨ frFact (wF n) ∈ S) →
    ∀ f ∈ S, f ≠ frFact (wF n) → ∀ t ∈ (aNF f).args, mClean n t

def aState (A : Term) (S : List Fact) (ns : List Term) : Prop :=
  (∀ f ∈ S, f.symbol.name = "St_ISSUER_JOIN_ONE" → (aNF f).args.head? ≠ some A) ∧
  (∀ f ∈ S, f.symbol.name = "F_IssuerPK" → ∃ I n, aNF f = aPK I n) ∧
  (∀ n : String, (∃ f ∈ S, aNF f = aPK A n) →
    wF n ∈ ns ∧ frFact (wF n) ∉ S ∧
    ∀ f ∈ S, aNF f ≠ aSK A n → ∀ t ∈ (aNF f).args, aClean n t)

def aStepAdmissible (acts : List Fact) : Prop :=
  ∀ g ∈ acts, g.symbol.name = "Eq" → ∀ t u, g.args = [t,u] → EqE thy.equations thy.sig t u

theorem a_vars_app : ∀ (f : FunctionSymbol) (ts : List Term), aVars (.app f ts) = if f.name = "pk" then [] else ts.flatMap aVars := by
  intro f ts
  change (if f.name = "pk" then [] else _) = _
  congr 1
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (aVars t ++ ·) ih

theorem a_fresh_val : ∀ (σ : Subst), σ.valuation thy.sig → ∀ v : Var, v.sort = .fresh → ∃ n, σ v = wF n := by
  intro σ hσ v hv
  have hg := hσ.1 v
  have hs := (hσ.2 v).2
  rw [hv] at hs
  cases he : σ v with
  | const c => cases c <;> simp_all [TSort.subsort, wF]
  | var w => simp [he] at hg
  | app f ts => simp [he, TSort.subsort] at hs

theorem a_clean_app : ∀ (n : String) (f : FunctionSymbol) (ts : List Term), aClean n (.app f ts) ↔ f.name = "pk" ∨ ∀ t ∈ ts, aClean n t := by
  intro n f ts
  change (_ ∨ _) ↔ _
  apply or_congr Iff.rfl
  induction ts with
  | nil => simp
  | cons t ts ih => change (aClean n t ∧ _) ↔ _; rw [ih, List.forall_mem_cons]

theorem a_clean_of_clean : ∀ (n : String) (t : Term), mClean n t → aClean n t := by
  intro n t
  refine Term.rec (motive_2 := fun ts => (∀ a ∈ ts, mClean n a) → (∀ a ∈ ts, aClean n a)) ?_ ?_ ?_ ?_ ?_ t
  · intro c; change _ → c ≠ .fresh n; simp [mClean, Term.subTerms, eq_comm]
  · intro v _; trivial
  · intro f ts ih h; exact (a_clean_app ..).mpr (Or.inr (ih ((m_clean_app ..).mp h)))
  · simp
  · intro a l ih ihs; simp only [List.forall_mem_cons]; exact fun h => ⟨ih h.1, ihs h.2⟩

theorem a_clean_subst : ∀ (n : String) (σ : Subst) (t : Term), aClean n (t.subst σ) ↔ aClean n t ∧ ∀ v ∈ aVars t, aClean n (σ v) := by
  intro n σ t
  refine Term.rec (motive_2 := fun ts => (∀ a ∈ ts, aClean n (a.subst σ)) ↔ (∀ a ∈ ts, aClean n a) ∧ (∀ a ∈ ts, ∀ v ∈ aVars a, aClean n (σ v))) ?_ ?_ ?_ ?_ ?_ t
  · intro c; change c ≠ .fresh n ↔ c ≠ .fresh n ∧ ∀ v ∈ ([] : List Var), _; simp
  · intro v; change aClean n (σ v) ↔ True ∧ ∀ w ∈ [v], _; simp
  · intro f ts ih
    by_cases hp : f.name = "pk"
    · simp [Term.subst_app', a_clean_app, a_vars_app, hp]
    · simp only [Term.subst_app', a_clean_app, a_vars_app, hp, false_or, if_false,
        List.forall_mem_map, List.mem_flatMap, forall_exists_index, and_imp]
      rw [ih]; aesop
  · simp
  · intro a as ih ihs
    simp only [List.forall_mem_cons, ih, ihs]
    tauto

theorem a_no_fr_concs : ∀ {r ρ : Rule}, r ∈ thy.protocol → (∀ (σ : Subst), ρ.EqE thy.equations thy.sig (r.subst σ) → ∀ c ∈ ρ.concs, c.symbol.name ≠ "Fr") := by
  intro r ρ hr σ he c hc h
  obtain ⟨d, hd, hcd⟩ := he.2.2.2.mem hc
  obtain ⟨e, he', rfl⟩ := Multiset.mem_map.mp hd
  exact (m_rules_ok r hr).2.1 e he' (by rw [← Fact.subst_symbol σ e, ← hcd.1]; exact h)

theorem a_nf_eq : ∀ {f g : Fact}, Fact.EqE thy.equations thy.sig f g → aNF f = aNF g := by
  intro ⟨s,ts⟩ ⟨r,us⟩ ⟨he,ht⟩
  change s = r at he
  subst r
  change List.Forall₂ (EqE thy.equations thy.sig) ts us at ht
  have hh : ts.map mNorm = us.map mNorm := by
    induction ht with
    | nil => rfl
    | cons h _ ih => simp [m_norm_eq h, ih]
  exact congrArg (TamarinLib.Fact.mk s) hh

theorem a_rhs_vars : ∀ e ∈ thy.equations, ∀ v ∈ aVars e.rhs, v ∈ aVars e.lhs := by
  intro e he
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h|h|h|h|h|h|h|h|h|h <;> subst e <;> decide +kernel

theorem a_rules_audit : ∀ r ∈ thy.protocol, r = rule_ISSUER_SETUP ∨ aRuleOK r := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨f, hf, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> first | exact Or.inl rfl | (right; decide +kernel)
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · right
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst f <;> decide +kernel

theorem a_step_count : ∀ {S S' : List Fact} {ρ : Rule} {r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → ∀ n : String, (S' : Multiset Fact).count (frFact (wF n)) = (S : Multiset Fact).count (frFact (wF n)) - (lfacts ρ.prems).count (frFact (wF n)) := by
  intro S S' ρ r σ h hr he n
  obtain ⟨_,_,_,_,_,hs,_,_⟩ := h
  have hzero :  Multiset.count (frFact (wF n)) ρ.concs = 0 := Multiset.count_eq_zero.mpr fun hm => a_no_fr_concs hr σ he _ hm rfl
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hs
  rw [hs, Multiset.count_add, Multiset.count_sub, hzero, Nat.add_zero]

theorem a_nf_constr : ∀ (f : FunctionSymbol) (ts : List Term), mRed.contains f.name = false → mNorm (.app f ts) = .app f (ts.map mNorm) := by
  intros; rw [m_norm_app, m_fn_plain _ _ ‹_›]

theorem a_nf_multiset : ∀ {M N : FactMultiset}, M.EqE thy.equations thy.sig N → M.map aNF = N.map aNF := by
  intro M N h
  change Multiset.Rel _ M N at h
  induction h with
  | zero => rfl
  | cons he _ ih => simp [a_nf_eq he, ih]

theorem a_prem : ∀ {S S' : List Fact} {ρ r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (r.subst σ) → ∀ f ∈ r.prems, ∃ p ∈ ρ.prems, p ∈ S ∧ aNF p = aNF (f.subst σ) := by
  intro S S' ρ r σ h he f hf
  obtain ⟨p,hp,hh⟩ := he.2.1.symm.mem (Multiset.mem_map.mpr ⟨f,hf,rfl⟩)
  exact ⟨p,hp,h.mem_prem hp,(a_nf_eq hh).symm⟩

theorem a_step_cases : ∀ {S S' : List Fact} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → (∃ r ∈ thy.protocol, ∃ σ : Subst, σ.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst σ)) ∨ (∃ n : String, ρ.acts = 0 ∧ (S' : Multiset Fact) = ↑S + {frFact (wF n)} ∧ NewFresh ↑S ↑S' (wF n)) := by
  intro S S' ρ h
  obtain ⟨ri, ⟨r, hr, σ, hv, rfl⟩, hg, he, hf, hs, hlin, hp⟩ := h
  rcases hr with h | h
  · exact Or.inl ⟨r,h,σ,hv,he⟩
  · right
    rw [Set.mem_singleton_iff] at h
    subst r
    have hρ := hf ⟨freshRule, rfl, σ, hv, rfl⟩
    obtain ⟨n, hn⟩ := a_fresh_val σ hv ⟨"x",.fresh⟩ rfl
    have heq : ρ = ⟨"Fresh",0,0,{frFact (wF n)}⟩ := by rw [hρ]; simp [freshRule, Rule.subst, frFact, Fact.subst, hn]
    have hh : (S' : Multiset Fact) = ↑S + {frFact (wF n)} := by
      rw [hs, heq]; simp [lfacts]
    refine ⟨n, by rw [heq], hh, ?_⟩
    rw [newFresh_iff, hh, Multiset.add_comm, Multiset.add_sub_cancel_right]

theorem a_fn_clean : ∀ (n : String) (f : FunctionSymbol) (ts : List Term), (f.name = "pk" ∨ ∀ t ∈ ts, aClean n t) → aClean n (mFn f ts) := by
  classical
  intro n f ts h
  have h' := (a_clean_app n f ts).mpr h
  by_cases hm : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app f ts
  · obtain ⟨e, he, σ, hs⟩ := hm
    rw [m_fn_rewrite e he σ f ts hs]
    have h'' : aClean n (e.lhs.subst σ) := hs ▸ h'
    exact (a_clean_subst n σ e.rhs).mpr ⟨a_clean_of_clean n _ (m_nofresh_clean n _ (m_eq_data e he).2.2.1), fun v hv => ((a_clean_subst n σ e.lhs).mp h'').2 v (a_rhs_vars e he v hv)⟩
  · unfold mFn; rwa [dif_neg hm]

theorem a_nf_fr : ∀ n : String, aNF (frFact (wF n)) = frFact (wF n) := by
  intro n; rfl

theorem a_clean_prem_vars : ∀ (r : Rule) (σ : Subst) (n : String), mRuleOK r → (∀ f ∈ r.prems, ∀ t ∈ (aNF (f.subst σ)).args, aClean n t) → ∀ v, aHasVar r v → aClean n (mNorm (σ v)) := by
  intro r σ n hr hc v ⟨f,hf,t,ht,hvt⟩
  have h := hc f hf _ (List.mem_map_of_mem (List.mem_map_of_mem ht))
  change aClean n (mNorm (t.subst σ)) at h
  rw [m_norm_plain σ t (hr.2.2.1 f hf t ht)] at h
  exact ((a_clean_subst n _ t).mp h).2 v hvt

theorem a_norm_clean : ∀ (n : String) (t : Term), aClean n t → aClean n (mNorm t) := by
  intro n t
  refine Term.rec (motive_2 := fun ts => (∀ t ∈ ts, aClean n t) → ∀ t ∈ ts.map mNorm, aClean n t) ?_ ?_ ?_ ?_ ?_ t
  · intro c h; exact h
  · intro v _; change Const.pub "" ≠ Const.fresh n; simp
  · intro f ts ih h; rw [m_norm_app]; apply a_fn_clean; exact ((a_clean_app ..).mp h).imp_right ih
  · simp
  · intro a ts ha hts h
    simp only [List.forall_mem_cons, List.map_cons] at h ⊢
    exact ⟨ha h.1, hts h.2⟩

theorem a_full_prem_vars : ∀ (r : Rule) (σ : Subst) (n : String), mRuleOK r → (∀ f ∈ r.prems, ∀ t ∈ (aNF (f.subst σ)).args, mClean n t) → ∀ v, mHasVar r v → mClean n (mNorm (σ v)) := by
  intro r σ n hr hc v ⟨f,hf,t,ht,hvt⟩
  have h := hc f hf _ (List.mem_map_of_mem (List.mem_map_of_mem ht))
  change mClean n (mNorm (t.subst σ)) at h
  rw [m_norm_plain σ t (hr.2.2.1 f hf t ht)] at h
  exact ((m_clean_subst n _ t).mp h).2 v hvt

def aOriginAudit (r : Rule) : Prop :=
  (r = rule_ISSUER_SETUP ∨ ∀ f ∈ r.concs, f.symbol.name ≠ "F_IssuerPK") ∧
  (r = rule_ISSUER_JOIN_ONE ∨ ∀ f ∈ r.concs, f.symbol.name ≠ "St_ISSUER_JOIN_ONE") ∧
  (r = rule_ISSUER_KEY_REVEAL ∨ r = rule_ISSUER_JOIN_TWO ∨ ∀ f ∈ r.prems, f.symbol.name ≠ "F_IssuerSK") ∧
  (r = rule_AS_JOIN_FOUR ∨ ∀ f ∈ r.acts, f.symbol.name ≠ "Commit")

abbrev aIssuerVar : Var := ⟨"I", .pub⟩
abbrev aIskVar : Var := ⟨"isk", .fresh⟩
abbrev aJoinState (σ : Subst) : Fact := ⟨⟨"St_ISSUER_JOIN_ONE", false, 4⟩,[σ aIssuerVar, σ ⟨"PS",.pub⟩, σ ⟨"km",.msg⟩, σ ⟨"ni",.msg⟩]⟩

def aUniState (A : Term) (tr : List (List Fact)) : Prop :=
  ¬ aSeen tr (wOne "Create" A) ∧ ¬ aSeen tr (wOne "IssuerKeyReveal" A)

def aTraceOK (tr : List (List Fact)) : Prop := ∀ acts ∈ tr, aStepAdmissible acts

theorem a_post_mem : ∀ {S S' : List Fact} {ρ r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (r.subst σ) → ∀ f ∈ S', f ∈ S ∨ ∃ g ∈ r.concs, aNF f = aNF (g.subst σ) := by
  intro S S' ρ r σ h he f hf
  rcases h.mem_succ hf with h | h
  · exact .inl h
  · obtain ⟨g,hg,heq⟩ := he.2.2.2.mem h
    rw [Rule.subst_concs, Multiset.mem_map] at hg
    obtain ⟨g,hg,rfl⟩ := hg
    exact .inr ⟨g,hg,a_nf_eq heq⟩

theorem a_acts_mem : ∀ {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (r.subst σ) → (∀ f ∈ acts, ∃ g ∈ r.acts, aNF f = aNF (g.subst σ)) ∧ (∀ g ∈ r.acts, ∃ f ∈ acts, Fact.EqE thy.equations thy.sig (g.subst σ) f) := by
  intro acts ρ r σ ha he
  have h := he.2.2.1
  rw [ha] at h
  constructor
  · intro f hf
    obtain ⟨g,hg,heq⟩ := h.mem (Multiset.mem_coe.mpr hf)
    rw [Rule.subst_acts, Multiset.mem_map] at hg
    obtain ⟨g,hg,rfl⟩ := hg
    exact ⟨g,hg,a_nf_eq heq⟩
  · intro g hg
    obtain ⟨f,hf,heq⟩ := h.symm.mem (Multiset.mem_map.mpr ⟨g,hg,rfl⟩)
    exact ⟨f,Multiset.mem_coe.mp hf,heq⟩

theorem a_origin_audit : ∀ r ∈ thy.protocol, aOriginAudit r := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨f, hf, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> (unfold aOriginAudit; refine ⟨?_,?_,?_,?_⟩ <;> first | exact .inl rfl | exact .inr (.inl rfl) | (right; decide +kernel) | (right; right; decide +kernel))
  · unfold aOriginAudit; refine ⟨.inr ?_,.inr ?_,.inr (.inr ?_),.inr ?_⟩ <;> decide
  · unfold aOriginAudit; refine ⟨.inr ?_,.inr ?_,.inr (.inr ?_),.inr ?_⟩ <;> decide
  · unfold aOriginAudit; refine ⟨.inr ?_,.inr ?_,.inr (.inr ?_),.inr ?_⟩ <;> decide
  · unfold aOriginAudit; refine ⟨.inr ?_,.inr ?_,.inr (.inr ?_),.inr ?_⟩ <;> decide
  · refine ⟨.inr ?_,.inr ?_,.inr (.inr ?_),.inr ?_⟩
    · simp [MD.fn,kFact]
    · simp [MD.fn,kFact]
    · simp [MD.fn,kFact]
    · simp [MD.fn]

theorem a_occ_sub_norm : ∀ {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (r.subst σ) → ∀ g ∈ r.acts, aSeen [acts] (aNF (g.subst σ)) := by
  intro acts ρ r σ ha he g hg
  obtain ⟨f,hf,hgf⟩ := (a_acts_mem ha he).2 g hg
  exact ⟨acts,by simp,f,hf,(a_nf_eq hgf).symm⟩

theorem a_setup_prems : ∀ {S S' : List Fact} {ρ : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_ISSUER_SETUP.subst σ) → σ.valuation thy.sig → (∀ f ∈ S, f.symbol.name = "Fr" → ∃ n : String, f = frFact (wF n)) → lfacts ρ.prems = [frFact (σ ⟨"Ki",.fresh⟩), frFact (σ ⟨"P1",.fresh⟩), frFact (σ ⟨"isk",.fresh⟩), frFact (σ ⟨"bottom",.fresh⟩)] := by
  intro S S' ρ σ h he hv hfr
  have hnf : ∀ f ∈ ρ.prems, ∃ n : String, f = frFact (wF n) := by
    intro f hf
    obtain ⟨g,hg,hfg⟩ := he.2.1.mem hf
    exact hfr f (h.mem_prem hf) (by rw [hfg.1]; simp [rule_ISSUER_SETUP, frFact] at hg; rcases hg with h|h|h|h <;> subst g <;> rfl)
  have hh : lfacts ρ.prems = ρ.prems := by
    apply Multiset.filter_eq_self.mpr
    intro f hf
    obtain ⟨_,rfl⟩ := hnf f hf
    rfl
  have hm := a_nf_multiset he.2.1
  have hm' : ρ.prems.map aNF = ρ.prems := calc
    _ = ρ.prems.map id := Multiset.map_congr rfl (fun f hf => by obtain ⟨_,rfl⟩ := hnf f hf; rfl)
    _ = _ := Multiset.map_id _
  rw [hh, ← hm', hm]
  obtain ⟨k,hk⟩ := a_fresh_val σ hv ⟨"Ki",.fresh⟩ rfl
  obtain ⟨p,hp⟩ := a_fresh_val σ hv ⟨"P1",.fresh⟩ rfl
  obtain ⟨i,hi⟩ := a_fresh_val σ hv ⟨"isk",.fresh⟩ rfl
  obtain ⟨b,hb⟩ := a_fresh_val σ hv ⟨"bottom",.fresh⟩ rfl
  simp [rule_ISSUER_SETUP, frFact, Fact.subst, hk,hp,hi,hb, aNF, mNorm, mModel]

theorem a_fr_decreases : ∀ {S S' : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → aFrBound S ns → aFrBound S' ns := by
  intro S S' ρ r σ ns h hr he hb
  constructor
  · intro f hf hn
    rcases h.mem_succ hf with ho | hc
    · exact hb.1 f ho hn
    · exact (a_no_fr_concs hr σ he f hc hn).elim
  · intro n; rw [a_step_count h hr he n]; exact (Nat.sub_le ..).trans (hb.2 n)

theorem a_aClean_concs : ∀ (r : Rule) (σ : Subst) (n : String), mRuleOK r → aRuleOK r → σ.valuation thy.sig → (∀ f ∈ r.prems, ∀ t ∈ (aNF (f.subst σ)).args, aClean n t) → ∀ f ∈ r.concs, ∀ t ∈ (aNF (f.subst σ)).args, aClean n t := by
  intro r σ n hr ha hv hp f hf t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hu
  change aClean n (mNorm (p.subst σ))
  rw [show mNorm (p.subst σ) = mNorm (p.subst (fun v => mNorm (σ v))) by
    exact m_norm_eq (EqE.subst_cong σ _ (m_norm_subst σ hv).2 p
      (m_sub_good σ hv.2 p (hr.2.2.2 f hf p hp').1).1
      (m_sub_good _ (m_norm_subst σ hv).1 p (hr.2.2.2 f hf p hp').1).1)]
  apply a_norm_clean
  apply (a_clean_subst n _ p).mpr
  refine ⟨a_clean_of_clean n p (m_nofresh_clean n p (hr.1 f (Multiset.mem_add.mpr (.inr hf)) p hp')), ?_⟩
  intro v hvm
  rcases ha f hf p hp' v hvm with hpub | hpre
  · obtain ⟨s,hs⟩ := m_is_pub σ hv v hpub
    rw [hs]; change Const.pub s ≠ Const.fresh n; simp
  · exact a_clean_prem_vars r σ n hr hp v hpre

def aSetupConcs (I : Term) (k p i b : String) : List Fact :=
 [aSK I i, aPK I i, aKey "F_IssuerKi" I (wF k), aKey "F_IssuerGenerator" I (wF p), aKey "F_BSN" I (wF b),
   wOne "Out" (wPack [wPK (wF i),wF k,wF p] (wF b))]

def aFreshPost (S S' : List Fact) (n : String) : Prop := (S' : Multiset Fact) = ↑S + {frFact (wF n)}

theorem a_full_concs : ∀ (r : Rule) (σ : Subst) (n : String), mRuleOK r → σ.valuation thy.sig → (∀ f ∈ r.prems, ∀ t ∈ (aNF (f.subst σ)).args, mClean n t) → ∀ f ∈ r.concs, ∀ t ∈ (aNF (f.subst σ)).args, mClean n t := by
  intro r σ n hr hv hp f hf t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hu
  change mClean n (mNorm (p.subst σ))
  rw [show mNorm (p.subst σ) = mNorm (p.subst (fun v => mNorm (σ v))) by
    exact m_norm_eq (EqE.subst_cong σ _ (m_norm_subst σ hv).2 p
      (m_sub_good σ hv.2 p (hr.2.2.2 f hf p hp').1).1
      (m_sub_good _ (m_norm_subst σ hv).1 p (hr.2.2.2 f hf p hp').1).1)]
  apply m_norm_clean
  intro hh
  apply m_concs_clean r σ n hr hv (a_full_prem_vars r σ n hr hp) (f.subst (fun v => mNorm (σ v))) (Multiset.mem_map.mpr ⟨f,hf,rfl⟩)
  exact (m_fact_subterms _ _).mpr ⟨_, List.mem_map_of_mem hp', hh⟩

theorem a_nf_const : ∀ c : Const, mNorm (.const c) = .const c := by
  intro c; rfl

theorem a_fresh_preservation : ∀ {S S' : List Fact} {ns : List Term} {n : String} {A : Term}, aFreshPost S S' n → wF n ∉ ns → aFrBound S ns → aAvailable S ns → aState A S ns → aFrBound S' (wF n :: ns) ∧ aAvailable S' (wF n :: ns) ∧ aState A S' (wF n :: ns) := by
  intro S S' ns n A hs hn hb hav hstate
  have hmem : ∀ f : Fact, f ∈ S' ↔ f ∈ S ∨ f = frFact (wF n) := by
    intro f; rw [← Multiset.mem_coe, hs]; simp
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_,?_⟩⟩
  · intro f hf hname
    rcases (hmem f).mp hf with ho|rfl
    · exact hb.1 f ho hname
    · exact ⟨n,rfl⟩
  · intro k
    change (S' : Multiset Fact).count _ ≤ _
    rw [hs, Multiset.count_add, Multiset.count_singleton]
    by_cases h : k = n
    · subst k; have hh := hb.2 n; simp [hn] at hh; simp [hh]
    · have hh : wF k ≠ wF n := by simpa [wF] using h
      have hf : frFact (wF k) ≠ frFact (wF n) := by simpa [frFact] using hh
      simpa [hh,hf] using hb.2 k
  · intro k hk f hf hne t ht
    have hav' : wF k ∉ ns ∨ frFact (wF k) ∈ S := by
      rcases hk with hh|hh
      · exact .inl fun hm => hh (List.mem_cons_of_mem _ hm)
      · rcases (hmem _).mp hh with ho|he
        · exact .inr ho
        · have : k = n := by simpa [frFact,wF] using he
          subst k; exact .inl hn
    rcases (hmem f).mp hf with ho|rfl
    · exact hav k hav' f ho hne t ht
    · rw [a_nf_fr] at ht
      simp only [frFact, List.mem_singleton] at ht
      subst t
      have hkn : k ≠ n := by rintro rfl; exact hne rfl
      simpa [mClean, Term.subTerms, wF, eq_comm] using hkn
  · intro f hf hname
    rcases (hmem f).mp hf with ho|rfl
    · exact hstate.1 f ho hname
    · simp [frFact] at hname
  · intro f hf hname
    rcases (hmem f).mp hf with ho|rfl
    · exact hstate.2.1 f ho hname
    · simp [frFact] at hname
  · intro k hprot
    obtain ⟨f,hf,he⟩ := hprot
    have ho : f ∈ S := by
      rcases (hmem f).mp hf with ho|rfl
      · exact ho
      · have hh := congrArg (fun g : Fact => g.symbol.name) he
        change "Fr" = "F_IssuerPK" at hh
        simp at hh
    obtain ⟨hk,hnot,hclean⟩ := hstate.2.2 k ⟨f,ho,he⟩
    have hkn : k ≠ n := fun h => hn (h ▸ hk)
    refine ⟨List.mem_cons_of_mem _ hk, ?_, ?_⟩
    · intro hh
      rcases (hmem _).mp hh with ho|he'
      · exact hnot ho
      · exact hkn (by simpa [frFact,wF] using he')
    · intro g hg hnsk t ht
      rcases (hmem g).mp hg with hold|rfl
      · exact hclean g hold hnsk t ht
      · rw [a_nf_fr] at ht
        simp only [frFact, List.mem_singleton] at ht
        subst t
        change Const.fresh n ≠ Const.fresh k
        simpa [eq_comm] using hkn

theorem a_setup_concs : ∀ (σ : Subst), σ.valuation thy.sig → ∃ k p i b : String, ∃ I : String, σ ⟨"Ki",.fresh⟩ = wF k ∧ σ ⟨"P1",.fresh⟩ = wF p ∧ σ aIskVar = wF i ∧ σ ⟨"bottom",.fresh⟩ = wF b ∧ σ aIssuerVar = wP I ∧ ∀ f ∈ rule_ISSUER_SETUP.concs, aNF (f.subst σ) ∈ aSetupConcs (wP I) k p i b := by
  intro σ hv
  obtain ⟨k,hk⟩ := a_fresh_val σ hv ⟨"Ki",.fresh⟩ rfl
  obtain ⟨p,hp⟩ := a_fresh_val σ hv ⟨"P1",.fresh⟩ rfl
  obtain ⟨i,hi⟩ := a_fresh_val σ hv aIskVar rfl
  obtain ⟨b,hb⟩ := a_fresh_val σ hv ⟨"bottom",.fresh⟩ rfl
  obtain ⟨I,hI⟩ := m_is_pub σ hv aIssuerVar rfl
  refine ⟨k,p,i,b,I,hk,hp,hi,hb,hI,?_⟩
  intro f hf
  change σ ⟨"isk",.fresh⟩ = _ at hi
  change σ ⟨"I",.pub⟩ = _ at hI
  simp only [rule_ISSUER_SETUP, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h|h|h|h|h|h <;> subst f <;> simp [aNF, Fact.subst, aSetupConcs, hk,hp,hi,hb,hI, a_nf_constr, mRed, a_nf_const]

theorem a_setup_rule_ok : aRuleOK rule_ISSUER_SETUP := by
  decide +kernel

theorem a_avail_preservation : ∀ {S S' : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → aAvailable S' ns := by
  intro S S' ρ r σ ns h hr he hv hb ha n hav f hf hnf t ht
  have hcount := a_step_count h hr he n
  have hb' := hb.2 n
  have hlin : lfacts ρ.prems ≤ (S : Multiset Fact) := by obtain ⟨_,_,_,_,_,_,hl,_⟩ := h; exact hl
  have hbound := Multiset.count_le_of_le (frFact (wF n)) hlin
  have hpre : frFact (wF n) ∉ ρ.prems := by
    intro hp
    have hp' : frFact (wF n) ∈ lfacts ρ.prems := Multiset.mem_filter.mpr ⟨hp,rfl⟩
    have hpos := Multiset.count_pos.mpr hp'
    rcases hav with hn | hs
    · rw [if_neg hn] at hb'; omega
    · have hc := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hs)
      by_cases hn : wF n ∈ ns
      · rw [if_pos hn] at hb'; omega
      · rw [if_neg hn] at hb'; omega
  have hav' : wF n ∉ ns ∨ frFact (wF n) ∈ S := by
    rcases hav with hn | hs
    · exact Or.inl hn
    · right; apply Multiset.mem_coe.mp; apply Multiset.count_pos.mp
      have hc := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hs)
      omega
  rcases a_post_mem h he f hf with ho | ⟨g,hg,hh⟩
  · exact ha n hav' f ho hnf t ht
  · rw [hh] at ht
    apply a_full_concs r σ n (m_rules_ok _ hr) hv ?_ g hg t ht
    intro p hp u hu
    obtain ⟨p',hpp,hpS,hpp'⟩ := a_prem h he p hp
    rw [← hpp'] at hu
    exact ha n hav' p' hpS (fun heq => hpre (heq ▸ hpp)) u hu

def aSeenE (tr : List (List Fact)) (f : Fact) : Prop := ∃ acts ∈ tr, ∃ g ∈ acts, Fact.EqE thy.equations thy.sig f g

def aNoSources (A : Term) (tr : List (List Fact)) : Prop :=
  ¬ aSeenE tr (wOne "Create" A) ∧ ¬ aSeenE tr (wOne "IssuerKeyReveal" A)

def aStepCheck (acts : List Fact) : Prop :=
  ∀ x y : Dom thy.sig .msg, aSeenE [acts] (wEqFact x.1 y.1) → EqE thy.equations thy.sig x.1 y.1

def aNoCommit (A : Term) (tr : List (List Fact)) : Prop :=
  ∀ acts ∈ tr, ∀ f ∈ acts, f.symbol.name = "Commit" → (aNF f).args.head? ≠ some A

theorem a_join_new_state : ∀ {A : Term} {acts : List Fact} {ρ : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (rule_ISSUER_JOIN_ONE.subst σ) → σ.valuation thy.sig → ¬aSeenE [acts] (wOne "Create" A) → ∀ f ∈ rule_ISSUER_JOIN_ONE.concs, f.symbol.name = "St_ISSUER_JOIN_ONE" → (aNF (f.subst σ)).args.head? ≠ some A := by
  intro A acts ρ σ ha he hv hno f hf hn
  obtain ⟨I,hI⟩ := m_is_pub σ hv aIssuerVar rfl
  change σ ⟨"I",.pub⟩ = _ at hI
  obtain ⟨g,hg,heq⟩ := (a_acts_mem ha he).2 (wOne "Create" (.var aIssuerVar)) (by simp [rule_ISSUER_JOIN_ONE])
  have hne : wP I ≠ A := by
    intro hh; apply hno; refine ⟨acts,by simp,g,hg,?_⟩
    simpa [Fact.subst, aIssuerVar,hI,hh] using heq
  simp only [rule_ISSUER_JOIN_ONE, Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h <;> subst f
  · simp at hn
  · simpa [aNF, Fact.subst, hI, a_nf_const] using hne

theorem a_setup_resource : ∀ {S S' : List Fact} {ρ : Rule} {σ : Subst} {ns : List Term} {k p i b : String}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_ISSUER_SETUP.subst σ) → σ.valuation thy.sig → aFrBound S ns → σ ⟨"Ki",.fresh⟩ = wF k → σ ⟨"P1",.fresh⟩ = wF p → σ aIskVar = wF i → σ ⟨"bottom",.fresh⟩ = wF b → wF i ∈ ns ∧ frFact (wF i) ∈ S ∧ frFact (wF i) ∉ S' ∧ k ≠ i ∧ p ≠ i ∧ b ≠ i := by
  intro S S' ρ σ ns k p i b h he hv hb hk hp hi hbot
  have hpre := a_setup_prems h he hv hb.1
  change σ ⟨"isk",.fresh⟩ = _ at hi
  rw [hk,hp,hi,hbot] at hpre
  have hlin : lfacts ρ.prems ≤ (S : Multiset Fact) := by obtain ⟨_,_,_,_,_,_,hl,_⟩ := h; exact hl
  have hc := Multiset.count_le_of_le (frFact (wF i)) hlin
  have hrd : rule_ISSUER_SETUP ∈ thy.protocol := Theory.mem_allRules_of_mem (by simp [thy])
  have hpost := a_step_count h hrd he i
  let x := frFact (wF i)
  let C := (S : Multiset Fact).count x
  let D := (S' : Multiset Fact).count x
  have hbn : C ≤ if wF i ∈ ns then 1 else 0 := hb.2 i
  change _ ≤ C at hc
  change D = C - _ at hpost
  rw [hpre] at hc hpost
  change Multiset.count x (frFact (wF k) ::ₘ frFact (wF p) ::ₘ x ::ₘ frFact (wF b) ::ₘ 0) ≤ C at hc
  change D = C - Multiset.count x (frFact (wF k) ::ₘ frFact (wF p) ::ₘ x ::ₘ frFact (wF b) ::ₘ 0) at hpost
  simp only [Multiset.count_cons,Multiset.count_zero,if_pos (show x = x from rfl), if_true] at hc hpost
  have hpos : 0 < C := by omega
  have hin : wF i ∈ ns := by by_contra hn; rw [if_neg hn] at hbn; omega
  rw [if_pos hin] at hbn
  refine ⟨hin, Multiset.mem_coe.mp (Multiset.count_pos.mp hpos), ?_, ?_, ?_, ?_⟩
  · intro hm; have hsp : 0 < D := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hm); omega
  all_goals intro hh; rw [hh] at hc; simp only [if_pos (show x = frFact (wF i) from rfl),if_true] at hc; omega

theorem a_exclude_sk : ∀ {A : Term} {S S' acts : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term} {n : String}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aState A S ns → ¬aSeenE [acts] (wOne "IssuerKeyReveal" A) → ∀ f ∈ r.prems, aNF (f.subst σ) ≠ aSK A n := by
  intro A S S' acts ρ r σ ns n h ha hr he hv hstate hno f hf hSK
  have hn : f.symbol.name = "F_IssuerSK" := congrArg (fun g : Fact => g.symbol.name) hSK
  obtain ⟨I,hvI⟩ := m_is_pub σ hv aIssuerVar rfl
  have hI (hs : f.args.head? = some (.var aIssuerVar)) : wP I = A := by
    have hh := congrArg (fun g : Fact => g.args.head?) hSK
    obtain ⟨t,ts,ht⟩ := List.exists_cons_of_ne_nil (l := f.args) (by intro he; simp [he] at hs)
    have ht' : t = .var aIssuerVar := by simpa [ht] using hs
    subst t
    simpa [aNF,Fact.subst,ht,hvI,a_nf_const] using hh
  rcases (a_origin_audit r hr).2.2.1 with hR|hJ|hOther
  · subst r
    have hs : f = aKey "F_IssuerSK" (.var aIssuerVar) (wVar "isk") := by simpa [rule_ISSUER_KEY_REVEAL] using hf
    have heI := hI (by rw [hs]; rfl)
    obtain ⟨g,hg,hge⟩ := (a_acts_mem ha he).2 (wOne "IssuerKeyReveal" (.var aIssuerVar)) (by simp [rule_ISSUER_KEY_REVEAL])
    exact hno ⟨acts,by simp,g,hg,by simpa [Fact.subst,hvI,heI] using hge⟩
  · subst r
    have hs : f.args.head? = some (.var aIssuerVar) := by
      simp only [rule_ISSUER_JOIN_TWO,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with h|h|h|h|h|h|h <;> subst f <;> first | rfl | (change _ = _ at hn; simp at hn)
    have heI := hI hs
    obtain ⟨p,hp,hpS,hpN⟩ := a_prem h he (aJoinState Term.var) (by simp [rule_ISSUER_JOIN_TWO, aJoinState, aIssuerVar])
    have hpName : p.symbol.name = "St_ISSUER_JOIN_ONE" := congrArg (fun g : Fact => g.symbol.name) hpN
    apply hstate.1 p hpS hpName
    rw [hpN]
    have hh : mNorm (σ aIssuerVar) = A := (congrArg mNorm hvI).trans ((a_nf_const _).trans heI)
    simpa [aNF,aJoinState,Fact.subst] using congrArg some hh
  · exact hOther f hf hn

theorem a_setup_pk_index : ∀ {I : Term} {k p i b : String} {f : Fact}, f ∈ aSetupConcs I k p i b → f.symbol.name = "F_IssuerPK" → f = aPK I i := by
  intro I k p i b f hf hn
  simp only [aSetupConcs,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h <;> subst f <;> first | rfl | (change _ = _ at hn; simp at hn)

theorem a_setup_safe : ∀ (I k p i b : String), k ≠ i → p ≠ i → b ≠ i → ∀ f ∈ aSetupConcs (wP I) k p i b, f ≠ aSK (wP I) i → ∀ t ∈ f.args, aClean i t := by
  intro I k p i b hk hp hb f hf hne t ht
  have hI : aClean i (wP I) := by change Const.pub I ≠ Const.fresh i; simp
  have hK : aClean i (wF k) := by change Const.fresh k ≠ Const.fresh i; simpa using hk
  have hP : aClean i (wF p) := by change Const.fresh p ≠ Const.fresh i; simpa using hp
  have hB : aClean i (wF b) := by change Const.fresh b ≠ Const.fresh i; simpa using hb
  have hPK : aClean i (wPK (wF i)) := (a_clean_app ..).mpr (.inl rfl)
  have hPair (x y : Term) (hx : aClean i x) (hy : aClean i y) : aClean i (wPair x y) :=
    (a_clean_app ..).mpr (.inr (by simp [hx,hy]))
  simp only [aSetupConcs,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h|h|h <;> subst f
  · exact (hne rfl).elim
  · change t ∈ [wP I,wPK (wF i)] at ht; simp at ht; rcases ht with rfl|rfl; exact hI; exact hPK
  · change t ∈ [wP I,wF k] at ht; simp at ht; rcases ht with rfl|rfl; exact hI; exact hK
  · change t ∈ [wP I,wF p] at ht; simp at ht; rcases ht with rfl|rfl; exact hI; exact hP
  · change t ∈ [wP I,wF b] at ht; simp at ht; rcases ht with rfl|rfl; exact hI; exact hB
  · change t ∈ [wPack [wPK (wF i),wF k,wF p] (wF b)] at ht
    rw [List.mem_singleton] at ht; subst t
    exact hPair _ _ hPK (hPair _ _ hK (hPair _ _ hP hB))

theorem a_verify_match : ∀ (a b c d ipk : Term), mFn ⟨"verifyCre",5⟩ [a,b,c,d,ipk] = wAccept → ∃ τ : Subst, b = wSymB.subst τ ∧ ipk = (wPK (wVar "isk")).subst τ := by
  classical
  intro a b c d ipk h
  by_cases hh : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app ⟨"verifyCre",5⟩ [a,b,c,d,ipk]
  · obtain ⟨e,he,τ,ht⟩ := hh
    have hr : (mRoot e).name = "verifyCre" := by
      rw [(m_eq_root e he).1,Term.subst_app'] at ht
      exact congrArg FunctionSymbol.name (Term.app.inj ht).1
    have heq : e = wAxCre := by
      simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
      rcases he with h|h|h|h|h|h|h|h|h|h <;> subst e <;> first | rfl | (simp [mRoot] at hr)
    subst e
    have hh' : List.map (Term.subst τ) [wSymA,wSymB,wSymC,wSymD,wPK (wVar "isk")] = [a,b,c,d,ipk] := Term.app.inj ht |>.2
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at hh'
    exact ⟨τ,hh'.2.1.symm,hh'.2.2.2.2.symm⟩
  · unfold mFn at h
    rw [dif_neg hh] at h
    have hh' := congrArg (fun t => match t with | .app f _ => f.name | _ => "") h
    change "verifyCre" = "accept" at hh'
    simp at hh'

theorem a_sub_dom : ∀ (σ : Subst), σ.valuation thy.sig → ∀ t : Term, mGood t → t.subst σ ∈ TSort.msg.dom ∧ (t.subst σ).wellSorted thy.sig := by
  intro σ hσ t ht
  have hw := m_sub_good σ hσ.2 t ht
  exact ⟨⟨hw.2,Term.ground_subst hσ.1 t⟩,hw.1⟩

abbrev aVerify := wA "verifyCre" [wVar "A",wVar "B",wVar "C",wVar "D",wVar "ipk"]
abbrev aCommitTemplate := anonThree "Commit" (.var aIssuerVar) (.var ⟨"PS",.pub⟩) (wPair (wP "creI") (wPack [wVar "A",wVar "B"] (wVar "C")))
def aRowHonest (acts : List Fact) : Prop := ∀ f ∈ acts, f.symbol.name = "Commit" → ∃ I : String, (aNF f).args.head? = some (wP I) ∧ aSeenE [acts] (wOne "Honest" (wP I))

theorem a_commit_row : ∀ {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → (∀ f ∈ acts, f.symbol.name = "Commit" → r = rule_AS_JOIN_FOUR ∧ ∃ I : String, σ aIssuerVar = wP I ∧ (aNF f).args.head? = some (wP I) ∧ aSeenE [acts] (wOne "Honest" (wP I))) := by
  intro acts ρ r σ ha hr he hv f hf hname
  obtain ⟨g,hg,hh⟩ := (a_acts_mem ha he).1 f hf
  have hgname : g.symbol.name = "Commit" := (congrArg (fun f : Fact => f.symbol.name) hh).symm.trans hname
  rcases (a_origin_audit r hr).2.2.2 with h | h
  · subst r
    obtain ⟨I,hI⟩ := m_is_pub σ hv aIssuerVar rfl
    refine ⟨rfl,I,hI,?_,?_⟩
    · have heq : g = aCommitTemplate := by
        simp only [rule_AS_JOIN_FOUR,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with h|h|h|h|h|h|h <;> subst g <;> first | rfl | (change _ = _ at hgname; simp at hgname)
      rw [hh,heq]
      have hI' : mNorm (σ aIssuerVar) = wP I := (congrArg mNorm hI).trans (a_nf_const _)
      exact congrArg some hI'
    · obtain ⟨f',hf',he'⟩ := (a_acts_mem ha he).2 (wOne "Honest" (.var aIssuerVar)) (by simp [rule_AS_JOIN_FOUR, aIssuerVar])
      exact ⟨acts,by simp,f',hf',by simpa [Fact.subst,hI] using he'⟩
  · exact (h g hg hgname).elim

theorem a_verify_sub_instance : ∀ {acts : List Fact} {ρ : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (rule_AS_JOIN_FOUR.subst σ) → σ.valuation thy.sig → aStepCheck acts → ∃ τ : Subst, mNorm (σ ⟨"B",.msg⟩) = wSymB.subst τ ∧ mNorm (σ ⟨"ipk",.msg⟩) = (wPK (wVar "isk")).subst τ := by
  intro acts ρ σ ha he hv hok
  let x : Dom thy.sig .msg := ⟨aVerify.subst σ,a_sub_dom σ hv aVerify (by decide +kernel)⟩
  let y : Dom thy.sig .msg := ⟨wAccept,⟨rfl,rfl⟩, (show mGood wAccept from by decide +kernel).1⟩
  obtain ⟨g,hg,heq⟩ := (a_acts_mem ha he).2 (wEqFact aVerify wAccept) (by simp [rule_AS_JOIN_FOUR])
  have hs : aSeenE [acts] (wEqFact x.1 y.1) := ⟨acts,by simp,g,hg,heq⟩
  have hnf := m_norm_eq (hok x y hs)
  change mNorm (aVerify.subst σ) = mNorm wAccept at hnf
  simp only [Term.subst_app',Term.subst_var',List.map_cons,List.map_nil,m_norm_app] at hnf
  have happ : mFn ⟨"accept",0⟩ [] = wAccept := m_fn_plain _ _ (by decide)
  exact a_verify_match _ _ _ _ _ (hnf.trans happ)

theorem a_state_preservation : ∀ {A : Term} {S S' acts : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → aState A S ns → aNoSources A [acts] → aState A S' ns := by
  intro A S S' acts ρ r σ ns h ha hr he hv hb hav hs hn
  have hnew : ∀ f ∈ S', f.symbol.name = "F_IssuerPK" → f ∈ S ∨ ∃ I k p i b : String, r = rule_ISSUER_SETUP ∧ σ ⟨"Ki",.fresh⟩ = wF k ∧ σ ⟨"P1",.fresh⟩ = wF p ∧ σ aIskVar = wF i ∧ σ ⟨"bottom",.fresh⟩ = wF b ∧ aNF f = aPK (wP I) i ∧ (∀ g ∈ r.concs, aNF (g.subst σ) ∈ aSetupConcs (wP I) k p i b) := by
    intro f hf hname
    rcases a_post_mem h he f hf with ho | ⟨g,hg,hh⟩
    · exact .inl ho
    · have hgname : g.symbol.name = "F_IssuerPK" := (congrArg (fun f : Fact => f.symbol.name) hh).symm.trans hname
      rcases (a_origin_audit r hr).1 with hsetup|hnever
      · subst r
        obtain ⟨k,p,i,b,I,hk,hp,hi,hb',_,hcs⟩ := a_setup_concs σ hv
        exact .inr ⟨I,k,p,i,b,rfl,hk,hp,hi,hb',hh.trans (a_setup_pk_index (hcs g hg) hgname),hcs⟩
      · exact (hnever g hg hgname).elim
  refine ⟨?_,?_,?_⟩
  · intro f hf hfName
    rcases a_post_mem h he f hf with ho | ⟨g,hg,hh⟩
    · exact hs.1 f ho hfName
    · have hgName : g.symbol.name = "St_ISSUER_JOIN_ONE" := (congrArg (fun f : Fact => f.symbol.name) hh).symm.trans hfName
      rw [hh]
      rcases (a_origin_audit r hr).2.1 with hjoin | hnever
      · subst r; exact a_join_new_state ha he hv hn.1 g hg hgName
      · exact (hnever g hg hgName).elim
  · intro f hf hname
    rcases hnew f hf hname with ho | ⟨I,k,p,i,b,_,_,_,_,_,hh,_⟩
    · exact hs.2.1 f ho hname
    · exact ⟨wP I,i,hh⟩
  · intro n ⟨f,hf,hfEq⟩
    have hfName : f.symbol.name = "F_IssuerPK" := congrArg (fun g : Fact => g.symbol.name) hfEq
    rcases hnew f hf hfName with ho | ⟨I,k,p,i,b,hr',hk,hp,hi,hb',hfPK,hcs⟩
    · obtain ⟨hns,hno,hclean⟩ := hs.2.2 n ⟨f,ho,hfEq⟩
      refine ⟨hns, ?_, ?_⟩
      · intro hh; rcases h.mem_succ hh with hold|hc
        · exact hno hold
        · exact a_no_fr_concs hr σ he _ hc rfl
      · intro g hg hnsk t ht
        rcases a_post_mem h he g hg with hold|⟨g',hg',hh⟩
        · exact hclean g hold hnsk t ht
        · rw [hh] at ht
          have hOK : aRuleOK r := by
            rcases a_rules_audit r hr with hEq | hOK
            · rw [hEq]; exact a_setup_rule_ok
            · exact hOK
          apply a_aClean_concs r σ n (m_rules_ok r hr) hOK hv ?_ g' hg' t ht
          intro p hp u hu
          obtain ⟨p',_,hpS,hpNF⟩ := a_prem h he p hp
          exact hclean p' hpS (fun heq => a_exclude_sk h ha hr he hv hs hn.2 p hp (hpNF.symm.trans heq)) u (hpNF.symm ▸ hu)
    · subst r
      have hh : aPK A n = aPK (wP I) i := hfEq.symm.trans hfPK
      have hparts : A = wP I ∧ n = i := by simpa [aKey,wPK,wA,wF] using hh
      obtain ⟨rfl,rfl⟩ := hparts
      obtain ⟨hns,hFr,hno,hki,hp1,hbot⟩ := a_setup_resource h he hv hb hk hp hi hb'
      refine ⟨hns,hno,?_⟩
      intro g hg hnsk t ht
      rcases a_post_mem h he g hg with hold|⟨g',hg',hh⟩
      · have hneq : g ≠ frFact (wF n) := fun hEq => hno (hEq ▸ hg)
        exact a_clean_of_clean n t (hav n (.inr hFr) g hold hneq t ht)
      · rw [hh] at ht hnsk
        exact a_setup_safe I k p n b hki hp1 hbot _ (hcs g' hg') hnsk t ht

theorem a_trace_check : ∀ (tr : List (List Fact)), thy.Admissible (Trace.ofLists tr) → ∀ acts ∈ tr, aStepCheck acts := by
  intro tr had acts ham x y hxy
  obtain ⟨row,hrow,g,hg,he⟩ := hxy
  simp only [List.mem_singleton] at hrow
  subst row
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp ham
  have h := had restriction_equality (by simp [thy]) (Valuation.ofList [] (by simp))
  simp only [restriction_equality,Formula.sat] at h
  specialize h (wTime ((k : Rat) + 1)) x y
  apply h
  change (Formula.act (wEqFact (wVar "x") (wVar "y")) "i").sat thy.equations thy.sig (Trace.ofLists tr) _
  apply (Formula.sat_act ..).2
  refine ⟨k,?_,acts,hk,g,hg,?_⟩
  · simp [Valuation.upd,Valuation.updSubst,wTime]
  · simpa [Fact.subst,Valuation.upd,Valuation.updSubst] using he

theorem a_nosources_sub : ∀ {A : Term} {u v : List (List Fact)}, (∀ acts ∈ u, acts ∈ v) → aNoSources A v → aNoSources A u := by
  intro A u v h hv
  constructor <;> rintro ⟨acts,ha,g,hg,he⟩
  · exact hv.1 ⟨acts,h acts ha,g,hg,he⟩
  · exact hv.2 ⟨acts,h acts ha,g,hg,he⟩

theorem a_rows_honest : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ acts ∈ tr, aRowHonest acts := by
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts h hst hacts hnf ih =>
    intro row hrow
    rcases List.mem_append.mp hrow with hold | hnew
    · exact ih row hold
    · have : row = acts := List.mem_singleton.mp hnew
      subst row
      rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hs,hn⟩
      · intro f hf hname
        obtain ⟨_,I,_,hfirst,hh⟩ := a_commit_row hacts hr he hv f hf hname
        exact ⟨I,hfirst,hh⟩
      · exact (hnf _ hn).elim
  | fresh acts x h hst hacts hfx hns ih =>
    intro row hrow
    rcases List.mem_append.mp hrow with hold | hnew
    · exact ih row hold
    · have : row = acts := List.mem_singleton.mp hnew
      subst row
      rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hs,hn⟩
      · exact (hst.not_newFresh (a_no_fr_concs hr σ he) _ hfx).elim
      · have hz : acts = [] := (Multiset.coe_eq_zero acts).mp (hacts.symm.trans ha)
        subst acts; simp [aRowHonest]

theorem a_commit_reject : ∀ {A : Term} {S S' acts : List Fact} {ρ : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (rule_AS_JOIN_FOUR.subst σ) → σ.valuation thy.sig → aState A S ns → aNoSources A [acts] → aStepCheck acts → σ aIssuerVar = A → False := by
  intro A S S' acts ρ σ ns h ha he hv hstate hno hok hA
  have hr : rule_AS_JOIN_FOUR ∈ thy.protocol := Theory.mem_allRules_of_mem (by simp [thy])
  let g := aKey "F_IssuerPK" (.var aIssuerVar) (wVar "ipk")
  obtain ⟨f,_,hfS,hf⟩ := a_prem h he g (by simp [g,rule_AS_JOIN_FOUR,aIssuerVar])
  have hname : f.symbol.name = "F_IssuerPK" := congrArg (fun p : Fact => p.symbol.name) hf
  obtain ⟨I,n,hpk⟩ := hstate.2.1 f hfS hname
  obtain ⟨j,hj⟩ := m_is_pub σ hv aIssuerVar rfl
  have hAid : mNorm (σ aIssuerVar) = A := (congrArg mNorm hj).trans ((a_nf_const _).trans (hj.symm.trans hA))
  have hpair := congrArg TamarinLib.Fact.args (hf.symm.trans hpk)
  change [mNorm (σ aIssuerVar), mNorm (σ ⟨"ipk",.msg⟩)] = [I,wPK (wF n)] at hpair
  have hI : A = I := hAid.symm.trans (List.cons.inj hpair).1
  subst I
  have hipk := (List.cons.inj (List.cons.inj hpair).2).1
  obtain ⟨_,_,hclean⟩ := hstate.2.2 n ⟨f,hfS,hpk⟩
  have hB : aClean n (mNorm (σ ⟨"B",.msg⟩)) := by
    apply a_clean_prem_vars _ σ n (m_rules_ok _ hr) ?_ _ (by decide +kernel)
    intro p hp u hu
    obtain ⟨p',_,hpS,hpNF⟩ := a_prem h he p hp
    exact hclean p' hpS (fun heq => a_exclude_sk h ha hr he hv hstate hno.2 p hp (hpNF.symm.trans heq)) u (hpNF.symm ▸ hu)
  obtain ⟨τ,hB',hpk'⟩ := a_verify_sub_instance ha he hv hok
  have htau : τ ⟨"isk",.msg⟩ = wF n := by
    have hh := hpk'.symm.trans hipk
    change Term.app ⟨"pk",1⟩ [τ ⟨"isk",.msg⟩] = Term.app ⟨"pk",1⟩ [wF n] at hh
    exact (List.cons.inj (Term.app.inj hh).2).1
  rw [hB'] at hB
  change aClean n (wMult (τ ⟨"isk",.msg⟩) (wMult (τ ⟨"creRandom",.msg⟩) (τ ⟨"P1",.msg⟩))) at hB
  rcases (a_clean_app ..).mp hB with hbad | hgood
  · change "multp" = "pk" at hbad; simp at hbad
  · have hh := hgood _ (List.mem_cons_self ..)
    rw [htau] at hh
    exact hh rfl

theorem a_run_safe : ∀ {S tr ns A}, Run thy.equations thy.sig thy.protocol S tr ns → (∀ acts ∈ tr, aStepCheck acts) → aNoSources A tr → aFrBound S ns ∧ aAvailable S ns ∧ aState A S ns ∧ aNoCommit A tr := by
  intro S tr ns A h
  induction h with
  | nil =>
    intro _ _
    exact ⟨by simp [aFrBound], by simp [aAvailable], by simp [aState], by simp [aNoCommit]⟩
  | @step S tr ns ρ S' acts h hst hacts hnf ih =>
    intro hok hno
    have hpre : ∀ row ∈ tr, row ∈ tr ++ [acts] := fun row hr => List.mem_append_left _ hr
    have hlast : ∀ row ∈ [acts], row ∈ tr ++ [acts] := fun row hr => List.mem_append_right _ hr
    obtain ⟨hb,hav,hs,hc⟩ := ih (fun row hr => hok row (hpre row hr)) (a_nosources_sub hpre hno)
    have hno' := a_nosources_sub hlast hno
    rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hS,hn⟩
    · refine ⟨a_fr_decreases hst hr he hb, a_avail_preservation hst hr he hv hb hav, a_state_preservation hst hacts hr he hv hb hav hs hno', ?_⟩
      intro row hrow f hf hname
      rcases List.mem_append.mp hrow with hold | hnew
      · exact hc row hold f hf hname
      · have hh : row = acts := List.mem_singleton.mp hnew
        subst row
        obtain ⟨rfl,I,hI,hfirst,hHon⟩ := a_commit_row hacts hr he hv f hf hname
        intro hEq
        have hA : wP I = A := Option.some.inj (hfirst.symm.trans hEq)
        exact a_commit_reject hst hacts he hv hs hno' (hok acts (by simp)) (hI.trans hA)
    · exact (hnf _ hn).elim
  | @fresh S tr ns ρ S' acts x h hst hacts hfx hns ih =>
    intro hok hno
    have hpre : ∀ row ∈ tr, row ∈ tr ++ [acts] := fun row hr => List.mem_append_left _ hr
    obtain ⟨hb,hav,hs,hc⟩ := ih (fun row hr => hok row (hpre row hr)) (a_nosources_sub hpre hno)
    rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hS,hn⟩
    · exact (hst.not_newFresh (a_no_fr_concs hr σ he) _ hfx).elim
    · have hx : x = wF n := by
        rw [newFresh_iff] at hfx hn
        have hh := Multiset.singleton_inj.mp (hfx.symm.trans hn)
        simpa [frFact] using hh
      subst x
      obtain ⟨hb',hav',hs'⟩ := a_fresh_preservation hS hns hb hav hs
      refine ⟨hb',hav',hs',?_⟩
      have hz : acts = [] := (Multiset.coe_eq_zero acts).mp (hacts.symm.trans ha)
      subst acts
      intro row hrow f hf hn
      rcases List.mem_append.mp hrow with hold | hnew
      · exact hc row hold f hf hn
      · have hh : row = [] := List.mem_singleton.mp hnew
        subst row; simp at hf

def bTag (s : String) (t : Term) : Prop := ∃ z, t = wPair (wP s) z

def bLock (K : Set String) (p k : Term) : Prop := bTag "creI" p ∧ ∃ n ∈ K, k = wPK (wF n)

noncomputable def bClean (P K : Set String) : Term → Prop := Term.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop × List Prop)
  (fun c => ∀ n ∈ P, c ≠ .fresh n) (fun _ => True)
  (fun f ts ih =>
    if f.name = "pk" then True else
    match ts with
    | [a,b] => if f.name = "multp" then ih.2.headD True else
        (f.name = "aenc" ∧ bLock K a b) ∨ ih.1
    | _ => ih.1)
  (True, []) (fun _ _ h ih => (h ∧ ih.1, h :: ih.2))

def bFact (A B : Term) (P K : Set String) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "F_IssuerSK", [i,k] => ∃ n, k = wF n ∧ (n ∈ P ↔ i = A)
  | "F_IssuerPK", [i,k] => ∃ n, k = wPK (wF n) ∧ (i = A → n ∈ P)
  | "F_PSEk", [i,k] => ∃ n, k = wF n ∧ (n ∈ K ↔ i ≠ B)
  | "F_PSPkEk", [i,k] => ∃ n, k = wPK (wF n) ∧ (n ∈ K ↔ i ≠ B)
  | "F_ASCre", _ => True
  | "Out_S", [src, dst, t] | "Sec", [src, dst, t] | "In_S", [src, dst, t] =>
      (src ≠ B ∧ bTag "cre" t) ∨ (bClean P K src ∧ bClean P K dst ∧ bClean P K t)
  | _, args => ∀ t ∈ args, bClean P K t

def bState (A B : Term) (P K : Set String) (S : List Fact) (ns : List Term) : Prop :=
  K ⊆ P ∧ (∀ n ∈ P, wF n ∈ ns ∧ frFact (wF n) ∉ S) ∧ ∀ f ∈ S, bFact A B P K (aNF f)

def bRunTag (A B : Term) (f : Fact) : Prop := f.symbol.name = "Running" ∧ ∃ t, (aNF f).args = [B,A,t]

def bNoSource (A B : Term) (tr : List (List Fact)) : Prop := ∀ acts ∈ tr, ∀ f ∈ acts,
  ¬ (f.symbol.name = "IssuerKeyReveal" ∨ f.symbol.name = "RevealEK" ∨ bRunTag A B f)

def bNoCommit (A B : Term) (tr : List (List Fact)) : Prop := ∀ acts ∈ tr, ∀ f ∈ acts,
  f.symbol.name = "Commit" → ¬ ∃ t, (aNF f).args = [A,B,t]

theorem b_clean_app : ∀ (P K : Set String) (f : FunctionSymbol) (ts : List Term), bClean P K (.app f ts) ↔ (if f.name = "pk" then True else match ts with | [a,b] => if f.name = "multp" then bClean P K a else (f.name = "aenc" ∧ bLock K a b) ∨ (bClean P K a ∧ bClean P K b) | _ => ∀ t ∈ ts, bClean P K t) := by
  intro P K f ts
  let R := Term.rec_1 (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop × List Prop)
    (fun c => ∀ n ∈ P, c ≠ .fresh n) (fun _ => True)
    (fun f ts ih => if f.name = "pk" then True else match ts with
      | [a,b] => if f.name = "multp" then ih.2.headD True else (f.name = "aenc" ∧ bLock K a b) ∨ ih.1
      | _ => ih.1) (True, []) (fun _ _ h ih => (h ∧ ih.1, h :: ih.2))
  have hfold : ∀ xs : List Term, (R xs).1 ↔ ∀ t ∈ xs, bClean P K t := by
    intro xs; induction xs with
    | nil => change True ↔ _; simp
    | cons x xs ih => change (bClean P K x ∧ (R xs).1) ↔ _; rw [ih]; simp
  by_cases hp : f.name = "pk"
  · unfold bClean; change (if f.name = "pk" then True else _) ↔ _; simp [hp]
  · cases ts with
    | nil => change (if f.name = "pk" then True else True) ↔ _; simp [hp]
    | cons a ts =>
      cases ts with
      | nil => change (if f.name = "pk" then True else bClean P K a ∧ True) ↔ _; simp [hp]
      | cons b ts =>
        cases ts with
        | nil => change (if f.name = "pk" then True else if f.name = "multp" then bClean P K a else (f.name = "aenc" ∧ bLock K a b) ∨ (bClean P K a ∧ bClean P K b ∧ True)) ↔ _; simp [hp]
        | cons c ts =>
          change (if f.name = "pk" then True else (R (a::b::c::ts)).1) ↔ (if f.name = "pk" then True else ∀ t ∈ a::b::c::ts, bClean P K t)
          rw [if_neg hp, if_neg hp]
          exact hfold (a::b::c::ts)

theorem b_const : (∀ (P K : Set String) s, bClean P K (wP s)) ∧ (∀ (P K : Set String) s, bClean P K (wF s) ↔ s ∉ P) := by
  constructor
  · intro P K s; change ∀ n ∈ P, Const.pub s ≠ .fresh n; simp
  · intro P K s; change (∀ n ∈ P, Const.fresh s ≠ .fresh n) ↔ s ∉ P
    constructor
    · exact fun h hs => h s hs rfl
    · intro h n hn he; cases he; exact h hn

theorem b_tag_pair : ∀ s x y, bTag s (wPair x y) ↔ x = wP s := by
  intro s x y
  constructor
  · rintro ⟨z,h⟩; exact (List.cons.inj (Term.app.inj h).2).1
  · rintro rfl; exact ⟨y,rfl⟩

theorem b_clean_build : ∀ {P K : Set String} (f : FunctionSymbol) (ts : List Term), (∀ t ∈ ts, bClean P K t) → bClean P K (.app f ts) := by
  intro P K f ts h
  rw [b_clean_app]
  split
  · trivial
  · split
    next a b =>
      have ha := h a (by simp)
      have hb := h b (by simp)
      split
      · exact ha
      · exact Or.inr ⟨ha,hb⟩
    next => exact h

theorem b_clean_extend : ∀ {P K P' K' : Set String}, P ⊆ P' → K ⊆ K' → ∀ t : Term, bClean P K t → (∀ n ∈ P', n ∉ P → mClean n t) → bClean P' K' t := by
  intro P K Q L hPQ hKL
  refine Term.rec (motive_1 := fun t => bClean P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → bClean Q L t) (motive_2 := fun ts => ∀ t ∈ ts, bClean P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → bClean Q L t) ?_ ?_ ?_ ?_ ?_
  · intro c hc hf n hn he
    by_cases hp : n ∈ P
    · exact hc n hp he
    · exact hf n hn hp (by rw [he]; exact Set.mem_singleton _)
  · intros; trivial
  · intro f ts ih hc hf
    have hf' : ∀ t ∈ ts, ∀ n ∈ Q, n ∉ P → mClean n t := fun t ht n hn hp => (m_clean_app n f ts).1 (hf n hn hp) t ht
    rw [b_clean_app] at hc ⊢
    by_cases hp : f.name = "pk"
    · simp [hp]
    simp only [if_neg hp] at hc ⊢
    cases ts with
    | nil => simp
    | cons a ts =>
      cases ts with
      | nil => simpa using ih a (by simp) (hc a (by simp)) (hf' a (by simp))
      | cons b ts =>
        cases ts with
        | nil =>
          by_cases hm : f.name = "multp"
          · simp only [if_pos hm] at hc ⊢; exact ih a (by simp) hc (hf' a (by simp))
          · simp only [if_neg hm] at hc ⊢
            rcases hc with ⟨hn,htag,n,hn',hk⟩ | ⟨ha,hb⟩
            · exact Or.inl ⟨hn,htag,n,hKL hn',hk⟩
            · exact Or.inr ⟨ih a (by simp) ha (hf' a (by simp)), ih b (by simp) hb (hf' b (by simp))⟩
        | cons c ts => exact fun t ht => ih t ht (hc t ht) (hf' t ht)
  · simp
  · intro a ts ha hs t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ha
    · exact hs t ht

theorem b_fn_safe : ∀ {P K : Set String}, K ⊆ P → ∀ (f : FunctionSymbol) (ts : List Term), (∀ t ∈ ts, bClean P K t) → bClean P K (mFn f ts) := by
  classical
  intro P K hKP f ts h
  by_cases hm : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app f ts
  · obtain ⟨e,he,σ,hs⟩ := hm
    rw [m_fn_rewrite e he σ f ts hs]
    obtain ⟨hroot,_⟩ := m_eq_root e he
    have hu : f = mRoot e ∧ ts = (mArgs e).map (Term.subst σ) := by
      rw [hroot,Term.subst_app'] at hs
      exact ⟨(Term.app.inj hs).1.symm,(Term.app.inj hs).2.symm⟩
    rw [hu.2] at h
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with he|he|he|he|he|he|he|he|he|he <;> subst e <;>
      simp [mArgs,b_clean_app] at h ⊢
    all_goals try tauto
    rcases h.1 with hl | hc
    · obtain ⟨_, n, hn, heq⟩ := hl
      have hh := (List.cons.inj (Term.app.inj heq).2).1
      have hk := h.2
      rw [hh] at hk
      exact False.elim ((b_const.2 P K n).1 hk (hKP hn))
    · exact hc
  · unfold mFn; rw [dif_neg hm]; exact b_clean_build _ _ h

def bPre (A B : Term) (P K : Set String) (r : Rule) (τ : Subst) := ∀ f ∈ r.prems, bFact A B P K (f.subst τ)
def bPost (A B : Term) (P K : Set String) (r : Rule) (τ : Subst) := ∀ f ∈ r.concs, bFact A B P K (f.subst τ)
def bVals (τ : Subst) := (∀ v : Var, v.sort = .pub → ∃ s, τ v = wP s) ∧ (∀ v : Var, v.sort = .fresh → ∃ s, τ v = wF s)
abbrev bPSEk (p : Term) (n : String) := aKey "F_PSEk" p (wF n)
abbrev bPSPk (p : Term) (n : String) := aKey "F_PSPkEk" p (wPK (wF n))
abbrev bAenc (p k : Term) := wA "aenc" [p,k]
abbrev bPSVar : Var := ⟨"PS",.pub⟩
abbrev bRunningTemplate (σ : Subst) : Fact := anonThree "Running" (σ bPSVar) (σ aIssuerVar) (wPair (wP "creI") (wPack [wMult (σ ⟨"creRandom",.fresh⟩) (σ ⟨"P1",.msg⟩), wMult (σ ⟨"isk",.msg⟩) (wMult (σ ⟨"creRandom",.fresh⟩) (σ ⟨"P1",.msg⟩))] (wPlus (wMult (σ ⟨"isk",.msg⟩) (wMult (σ ⟨"creRandom",.fresh⟩) (σ ⟨"P1",.msg⟩))) (wMult (wMult (σ ⟨"creRandom",.fresh⟩) (σ ⟨"isk",.msg⟩)) (σ ⟨"Q2",.msg⟩)))))

theorem b_fact_plain : ∀ (f : Fact) (σ : Subst), (∀ t ∈ f.args, mPlain t = true) → aNF (f.subst σ) = f.subst (fun v => mNorm (σ v)) := by
  intro ⟨sym,ts⟩ σ h
  change TamarinLib.Fact.mk sym ((ts.map (Term.subst σ)).map mNorm) = TamarinLib.Fact.mk sym (ts.map (Term.subst (fun v => mNorm (σ v))))
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  exact fun t ht => m_norm_plain σ t (h t ht)

theorem b_norm_vals : ∀ (σ : Subst), σ.valuation thy.sig → bVals (fun v => mNorm (σ v)) := by
  intro σ hv
  constructor
  · intro v hs; obtain ⟨n,hn⟩ := m_is_pub σ hv v hs
    exact ⟨n,(congrArg mNorm hn).trans (a_nf_const _)⟩
  · intro v hs; obtain ⟨n,hn⟩ := a_fresh_val σ hv v hs
    exact ⟨n,(congrArg mNorm hn).trans (a_nf_const _)⟩

theorem b_tag_simp : (∀ s x y, bTag s (.app ⟨"pair",2⟩ [x,y]) ↔ x = .const (.pub s)) ∧ (∀ s x y, ¬ bTag s (.app ⟨"aenc",2⟩ [x,y])) := by
  refine ⟨b_tag_pair,?_⟩
  intro s x y h; obtain ⟨z,hz⟩ := h
  have e := congrArg FunctionSymbol.name (Term.app.inj hz).1
  change "aenc" = "pair" at e; simp at e

theorem b_md_safe : ∀ {A B : Term} {P K : Set String} {r : Rule} {σ : Subst}, r ∈ MD.MDRules thy.sig → K ⊆ P → bVals (fun v => mNorm (σ v)) → bPre A B P K r (fun v => mNorm (σ v)) → ∀ f ∈ r.concs, bFact A B P K (aNF (f.subst σ)) := by
  intro A B P K r σ hr hKP hv hp f hf
  simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
  rcases hr with (((rfl|rfl|rfl|rfl))|⟨g,hg,rfl⟩)
  · simp [MD.out] at hf; subst f
    exact hp ⟨⟨"Out",false,1⟩,[MD.x 0]⟩ (by simp [MD.out])
  · simp [MD.inn] at hf; subst f
    exact hp (kFact (MD.x 0)) (by simp [MD.inn])
  · simp [MD.fresh] at hf; subst f
    exact hp (frFact (MD.x 0 .fresh)) (by simp [MD.fresh])
  · simp [MD.pub] at hf; subst f
    intro t ht
    have ht' : t = mNorm (σ ⟨"x.0",.pub⟩) := List.mem_singleton.mp ht
    obtain ⟨s,hs⟩ := hv.1 ⟨"x.0",.pub⟩ rfl
    change mNorm (σ ⟨"x.0",.pub⟩) = _ at hs
    rw [ht',hs]; exact b_const.1 P K s
  · simp [MD.fn] at hf; subst f
    have hFn : bClean P K (mNorm (.app g ((MD.args g.arity).map (Term.subst σ)))) := by
      rw [m_norm_app]
      apply b_fn_safe hKP
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      have h := hp (kFact u) (by simpa only [MD.fn,Multiset.mem_coe] using List.mem_map_of_mem (f := kFact) hu)
      have hh := h (u.subst (fun v => mNorm (σ v))) (by simp [Fact.subst,kFact])
      simp only [MD.args,List.mem_map] at hu
      obtain ⟨j,_,rfl⟩ := hu
      exact hh
    intro t ht
    simp [aNF,Fact.subst,kFact] at ht
    subst t
    exact hFn

theorem b_resource : ∀ {S S' : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term} {n : String}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → aFrBound S ns → (∃ g ∈ r.prems, aNF (g.subst σ) = frFact (wF n)) → wF n ∈ ns ∧ frFact (wF n) ∈ S ∧ frFact (wF n) ∉ S' := by
  intro S S' ρ r σ ns n h hr he hb ⟨g,hg,hgn⟩
  obtain ⟨f,hfp,hfs,hf⟩ := a_prem h he g hg
  have hh := hf.trans hgn
  obtain ⟨k,rfl⟩ := hb.1 f hfs (congrArg (fun f : Fact => f.symbol.name) hh)
  rw [a_nf_fr] at hh
  have hkn : k = n := by simpa [frFact,wF] using hh
  subst k
  have hc := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hfs)
  have hb' := hb.2 n
  have hn : wF n ∈ ns := by by_contra hn; rw [if_neg hn] at hb'; omega
  refine ⟨hn,hfs,?_⟩
  have hpost := a_step_count h hr he n
  have hp : frFact (wF n) ∈ lfacts ρ.prems := Multiset.mem_filter.mpr ⟨hfp,rfl⟩
  have hp' := Multiset.count_pos.mpr hp
  rw [if_pos hn] at hb'
  intro hm
  have hpos := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hm)
  omega

theorem b_pre_state : ∀ {A B : Term} {P K : Set String} {S S' : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → bState A B P K S ns → bPre A B P K r (fun v => mNorm (σ v)) := by
  intro A B P K S S' ρ r σ ns h hr he hs f hf
  obtain ⟨g,_,hg,hh⟩ := a_prem h he f hf
  have e := b_fact_plain f σ ((m_rules_ok r hr).2.2.1 f hf)
  rw [← e,← hh]; exact hs.2.2 g hg

theorem b_fact_extend : ∀ {A B : Term} {P K Q L : Set String} {f : Fact}, P ⊆ Q → K ⊆ L → bFact A B P K f → (∀ n ∈ Q, n ∉ P → ∀ t ∈ f.args, mClean n t) → (∀ n ∈ L, n ∉ K → ∀ t ∈ f.args, mClean n t) → bFact A B Q L f := by
  intro A B P K Q L f hp hk hf hP hK
  rw [bFact.eq_1] at hf ⊢
  generalize f.symbol.name = name at hf ⊢
  generalize f.args = args at hf hP hK ⊢
  split
  · obtain ⟨n,rfl,hn⟩ := hf
    refine ⟨n,rfl,⟨?_,fun hi => hp (hn.mpr hi)⟩⟩
    intro hq; by_cases h : n ∈ P
    · exact hn.mp h
    · exact (hP n hq h (wF n) (by simp) (Set.mem_singleton _)).elim
  · obtain ⟨n,rfl,hn⟩ := hf; exact ⟨n,rfl,fun hi => hp (hn hi)⟩
  · obtain ⟨n,rfl,hn⟩ := hf
    refine ⟨n,rfl,⟨?_,fun hi => hk (hn.mpr hi)⟩⟩
    intro hq; by_cases h : n ∈ K
    · exact hn.mp h
    · exact (hK n hq h (wF n) (by simp) (Set.mem_singleton _)).elim
  · obtain ⟨n,rfl,hn⟩ := hf
    refine ⟨n,rfl,⟨?_,fun hi => hk (hn.mpr hi)⟩⟩
    intro hq; by_cases h : n ∈ K
    · exact hn.mp h
    · have hh := hK n hq h (wPK (wF n)) (by simp)
      exact ((m_clean_app n ⟨"pk",1⟩ [wF n]).mp hh (wF n) (by simp) (Set.mem_singleton _)).elim
  · trivial
  · rcases hf with h|⟨hs,hd,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨b_clean_extend hp hk _ hs (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ hd (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ ht (fun n hn h => hP n hn h _ (by simp))⟩
  · rcases hf with h|⟨hs,hd,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨b_clean_extend hp hk _ hs (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ hd (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ ht (fun n hn h => hP n hn h _ (by simp))⟩
  · rcases hf with h|⟨hs,hd,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨b_clean_extend hp hk _ hs (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ hd (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ ht (fun n hn h => hP n hn h _ (by simp))⟩
  · rename_i h5 h1 h2 h3 h4 h6 h7 h8
    split at hf
    · exact (h1 _ _ rfl rfl).elim
    · exact (h2 _ _ rfl rfl).elim
    · exact (h3 _ _ rfl rfl).elim
    · exact (h4 _ _ rfl rfl).elim
    · exact (h5 rfl).elim
    · exact (h6 _ _ _ rfl rfl).elim
    · exact (h7 _ _ _ rfl rfl).elim
    · exact (h8 _ _ _ rfl rfl).elim
    · exact fun t ht => b_clean_extend hp hk t (hf t ht) (fun n hn h => hP n hn h t ht)

theorem b_join_one : ∀ {A B : Term} {P K : Set String} {τ : Subst}, bVals τ → bPre A B P K rule_ISSUER_JOIN_ONE τ → bPost A B P K rule_ISSUER_JOIN_ONE τ := by
  intro A B P K τ hv hp
  have hpub : ∀ s : String, bClean P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨n,hn⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [hn]; exact b_const.1 P K n
  simp [bPre,bPost,rule_ISSUER_JOIN_ONE,bFact,Fact.subst,b_clean_app,b_tag_simp.1,b_const.1,bLock,hpub,Multiset.mem_coe] at hp ⊢
  obtain ⟨n,hk,_⟩ := hp.2.2.1
  rw [hk]
  have hc : bClean P K (wPK (wF n)) := by simp [wPK,wA,b_clean_app]
  tauto

theorem b_ps_one : ∀ {A B : Term} {P K : Set String} {τ : Subst}, bVals τ → bPre A B P K rule_PS_JOIN_ONE τ → bPost A B P K rule_PS_JOIN_ONE τ := by
  intro A B P K τ hv hp
  have hpub : ∀ s : String, bClean P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨n,hn⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [hn]; exact b_const.1 P K n
  simp [bPre,bPost,rule_PS_JOIN_ONE,bFact,Fact.subst,b_clean_app,b_tag_simp.1,b_tag_simp.2,b_const.1,bLock,hpub,Multiset.mem_coe] at hp ⊢
  obtain ⟨n,hk,_⟩ := hp.2.2.2.2.2.1
  rw [hk]
  have hc : bClean P K (wPK (wF n)) := by simp [wPK,wA,b_clean_app]
  tauto

theorem b_ps_two : ∀ {A B : Term} {P K : Set String} {τ : Subst}, bVals τ → bPre A B P K rule_PS_JOIN_TWO τ → bPost A B P K rule_PS_JOIN_TWO τ := by
  intro A B P K τ hv hp
  have hpub : ∀ s : String, bClean P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨n,hn⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [hn]; exact b_const.1 P K n
  simp [bPre,bPost,rule_PS_JOIN_TWO,bFact,Fact.subst,b_clean_app,b_tag_simp.1,b_tag_simp.2,b_const.1,bLock,hpub,Multiset.mem_coe] at hp ⊢
  rcases hp with ⟨⟨n,hn,hs⟩ | hclean,⟨k,hk,hkn⟩,ht⟩
  · rw [hk] at hs
    have e : k = n := by simpa [wF] using hs
    subst k
    exact Or.inl (hkn.mp hn)
  · exact Or.inr ⟨hclean.1,hclean.2.1,hclean.2.2,ht⟩

theorem b_join_two : ∀ {A B : Term} {P K : Set String} {τ : Subst}, (τ aIssuerVar ≠ A ∨ τ bPSVar ≠ B) → bVals τ → bPre A B P K rule_ISSUER_JOIN_TWO τ → bPost A B P K rule_ISSUER_JOIN_TWO τ := by
  intro A B P K τ hRun hv hp
  have hpub : ∀ s : String, bClean P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨n,hn⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [hn]; exact b_const.1 P K n
  simp [bPre,bPost,rule_ISSUER_JOIN_TWO,bFact,Fact.subst,b_clean_app,b_tag_simp.1,b_const.1,bLock,hpub,Multiset.mem_coe] at hp ⊢
  obtain ⟨n,hk,hkn⟩ := hp.2.2.2.2.2.2
  rcases hRun with hi | hs
  · obtain ⟨i,his,hii⟩ := hp.2.2.2.1
    have hc : bClean P K (τ ⟨"isk",.msg⟩) := by rw [his]; exact (b_const.2 P K i).2 (fun hm => hi (hii.mp hm))
    exact Or.inr ⟨⟨hp.2.2.1,hc,hp.2.2.1⟩,hk ▸ (show bClean P K (wPK (wF n)) by simp [wPK,wA,b_clean_app])⟩
  · exact Or.inl ⟨n,hkn.mpr hs,hk⟩

theorem b_state_update : ∀ {A B : Term} {P K Q L : Set String} {S S' : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → bState A B P K S ns → aAvailable S ns → P ⊆ Q → K ⊆ L → L ⊆ Q → (∀ n ∈ L, n ∉ K → n ∉ P) → (∀ n ∈ Q, n ∉ P → wF n ∈ ns ∧ frFact (wF n) ∈ S ∧ frFact (wF n) ∉ S') → (∀ f ∈ r.concs, bFact A B Q L (aNF (f.subst σ))) → bState A B Q L S' ns := by
  intro A B P K Q L S S' ρ r σ ns h hr he hs hav hp hk hl hdif hnew hc
  refine ⟨hl,?_,?_⟩
  · intro n hn
    by_cases hn' : n ∈ P
    · obtain ⟨hns,hno⟩ := hs.2.1 n hn'
      refine ⟨hns,fun hs' => ?_⟩
      rcases h.mem_succ hs' with ho|hc'
      · exact hno ho
      · exact a_no_fr_concs hr σ he _ hc' rfl
    · obtain ⟨hns,_,hno⟩ := hnew n hn hn'; exact ⟨hns,hno⟩
  · intro f hf
    rcases a_post_mem h he f hf with ho|⟨g,hg,hh⟩
    · have hcl : ∀ n ∈ Q, n ∉ P → ∀ t ∈ (aNF f).args, mClean n t := by
        intro n hn hn' t ht
        obtain ⟨_,hFr,hno⟩ := hnew n hn hn'
        exact hav n (.inr hFr) f ho (fun heq => hno (heq ▸ hf)) t ht
      exact b_fact_extend hp hk (hs.2.2 f ho) hcl (fun n hn hn' => hcl n (hl hn) (hdif n hn hn'))
    · rw [hh]; exact hc g hg

theorem b_protocol_plain : ∀ r ∈ thy.rules, ∀ f ∈ r.concs, ∀ t ∈ f.args, mPlain t = true := by
  intro r hr
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel

theorem b_fresh : ∀ {A B : Term} {P K : Set String} {S S' : List Fact} {ns : List Term} {n : String}, aFreshPost S S' n → wF n ∉ ns → aFrBound S ns → aAvailable S ns → bState A B P K S ns → aFrBound S' (wF n :: ns) ∧ aAvailable S' (wF n :: ns) ∧ bState A B P K S' (wF n :: ns) := by
  intro A B P K S S' ns n hs hn hb hav hstate
  have hmem : ∀ f : Fact, f ∈ S' ↔ f ∈ S ∨ f = frFact (wF n) := by
    intro f; rw [← Multiset.mem_coe, hs]; simp
  refine ⟨⟨?_,?_⟩,?_,hstate.1,?_,?_⟩
  · intro f hf hname
    rcases (hmem f).mp hf with ho|rfl
    · exact hb.1 f ho hname
    · exact ⟨n,rfl⟩
  · intro k
    change (S' : Multiset Fact).count _ ≤ _
    rw [hs, Multiset.count_add, Multiset.count_singleton]
    by_cases h : k = n
    · subst k; have hh := hb.2 n; simp [hn] at hh; simp [hh]
    · have hh : wF k ≠ wF n := by simpa [wF] using h
      have hf : frFact (wF k) ≠ frFact (wF n) := by simpa [frFact] using hh
      simpa [hh,hf] using hb.2 k
  · intro k hk f hf hne t ht
    have hav' : wF k ∉ ns ∨ frFact (wF k) ∈ S := by
      rcases hk with hh|hh
      · exact .inl fun hm => hh (List.mem_cons_of_mem _ hm)
      · rcases (hmem _).mp hh with ho|he
        · exact .inr ho
        · have : k = n := by simpa [frFact,wF] using he
          subst k; exact .inl hn
    rcases (hmem f).mp hf with ho|rfl
    · exact hav k hav' f ho hne t ht
    · rw [a_nf_fr] at ht
      simp only [frFact, List.mem_singleton] at ht
      subst t
      have hkn : k ≠ n := by rintro rfl; exact hne rfl
      simpa [mClean, Term.subTerms, wF, eq_comm] using hkn
  · intro k hk
    obtain ⟨hkns,hno⟩ := hstate.2.1 k hk
    refine ⟨List.mem_cons_of_mem _ hkns,?_⟩
    intro hh; rcases (hmem _).mp hh with ho | eq
    · exact hno ho
    · have e : k = n := by simpa [frFact,wF] using eq
      exact hn (e ▸ hkns)
  · intro f hf
    rcases (hmem f).mp hf with ho|rfl
    · exact hstate.2.2 f ho
    · rw [a_nf_fr]
      intro t ht
      have e : t = wF n := List.mem_singleton.mp ht
      rw [e]
      exact (b_const.2 P K n).2 (fun hm => hn (hstate.2.1 n hm).1)

noncomputable def bGrow (P : Set String) (n : String) (h : Prop) : Set String := by classical exact if h then insert n P else P

theorem b_rules_safe : ∀ {A B : Term} {P K : Set String} {r : Rule} {τ : Subst}, r ∈ thy.rules → r ≠ rule_ISSUER_SETUP → r ≠ rule_PLATFORM_SETUP → r ≠ rule_ISSUER_KEY_REVEAL → r ≠ rule_PLATFORM_CORRUPT → (r = rule_ISSUER_JOIN_TWO → τ aIssuerVar ≠ A ∨ τ bPSVar ≠ B) → bVals τ → bPre A B P K r τ → bPost A B P K r τ := by
  intro A B P K r τ hr hIS hPS hIR hPR hRun hv hp
  have hpub : ∀ s : String, bClean P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨n,hn⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [hn]; exact b_const.1 P K n
  have hft : ∀ s t : String, τ ⟨s,.fresh⟩ ≠ (.const (.pub t) : Term) := by
    intro s t; obtain ⟨n,hn⟩ := hv.2 ⟨s,.fresh⟩ rfl; simp [hn,wF]
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  any_goals exact (hIS rfl).elim
  any_goals exact (hPS rfl).elim
  any_goals exact (hIR rfl).elim
  any_goals exact (hPR rfl).elim
  any_goals exact b_join_one hv hp
  any_goals exact b_ps_one hv hp
  any_goals exact b_join_two (hRun rfl) hv hp
  any_goals exact b_ps_two hv hp
  all_goals clear hIS hPS hIR hPR hRun hv
  all_goals simp [bPre,bPost,rule_ChanOut_S,rule_ChanIn_S,rule_REVEAL_TSK,rule_AS_JOIN_ONE,rule_AS_JOIN_TWO,rule_AS_JOIN_THREE,rule_AS_JOIN_FOUR,rule_VERIFIER_SIGN_ONE,rule_AS_SIGN_ONE,rule_PS_SIGN_ONE,rule_AS_SIGN_TWO,rule_VERIFIER_VERIFY_ONE_WITH_STATE,rule_VERIFIER_VERIFY_ONE_NO_STATE,rule_LINK,rule_DEANONYMISE,bFact,Fact.subst,b_clean_app,b_tag_simp.1,b_tag_simp.2,b_const.1,bLock,hft,hpub,Multiset.mem_coe] at hp ⊢
  all_goals tauto

theorem b_grow_mem : ∀ {P : Set String} {n m : String} {p : Prop}, m ∈ bGrow P n p ↔ m ∈ P ∨ m = n ∧ p := by
  classical
  intro P n m p
  by_cases h : p <;> simp [bGrow,h,Set.mem_insert_iff,or_comm]

theorem b_step_labels : ∀ {A B : Term} {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (r.subst σ) → bNoSource A B [acts] → r ≠ rule_ISSUER_KEY_REVEAL ∧ r ≠ rule_PLATFORM_CORRUPT ∧ (r = rule_ISSUER_JOIN_TWO → mNorm (σ aIssuerVar) ≠ A ∨ mNorm (σ bPSVar) ≠ B) := by
  classical
  intro A B acts ρ r σ ha he hno
  have hact := (a_acts_mem ha he).2
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    obtain ⟨g,hg,hge⟩ := hact (wOne "IssuerKeyReveal" (.var aIssuerVar)) (by simp [rule_ISSUER_KEY_REVEAL,aIssuerVar])
    exact hno acts (by simp) g hg (.inl (congrArg FactSymbol.name hge.1.symm))
  · rintro rfl
    obtain ⟨g,hg,hge⟩ := hact (wOne "RevealEK" (.var bPSVar)) (by simp [rule_PLATFORM_CORRUPT,bPSVar])
    exact hno acts (by simp) g hg (.inr (.inl (congrArg FactSymbol.name hge.1.symm)))
  · rintro rfl
    by_contra hh
    push_neg at hh
    let f := bRunningTemplate Term.var
    have hf : f ∈ rule_ISSUER_JOIN_TWO.acts := by simp [f, rule_ISSUER_JOIN_TWO, wPack, wPair, wPlus, wMult, wA, aIssuerVar,bPSVar,Multiset.mem_coe]
    obtain ⟨g,hg,hge⟩ := hact f hf
    have hn := a_nf_eq hge
    apply hno acts (by simp) g hg
    right; right
    refine ⟨congrArg FactSymbol.name hge.1.symm, ?_⟩
    rw [← hn]
    change ∃ t, [mNorm (σ bPSVar),mNorm (σ aIssuerVar),_] = [B,A,t]
    rw [hh.1,hh.2]
    exact ⟨_,rfl⟩

theorem b_good_acts : ∀ r ∈ thy.protocol, ∀ f ∈ r.acts, ∀ t ∈ f.args, mGood t := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel
  · simp [MD.out]
  · decide +kernel
  · simp [MD.fresh]
  · simp [MD.pub]
  · simp [MD.fn]

theorem b_commit_reject : ∀ {A B : Term} {P K : Set String} {acts : List Fact} {ρ : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (rule_AS_JOIN_FOUR.subst σ) → σ.valuation thy.sig → aStepCheck acts → bPre A B P K rule_AS_JOIN_FOUR (fun v => mNorm (σ v)) → mNorm (σ aIssuerVar) = A → mNorm (σ bPSVar) = B → False := by
  intro A B P K acts ρ σ ha he hv hok hp hi hs
  simp [bPre,rule_AS_JOIN_FOUR,bFact,Fact.subst,b_clean_app,b_tag_simp.1,b_const.1,Multiset.mem_coe] at hp
  change mNorm (σ ⟨"I",.pub⟩) = A at hi
  change mNorm (σ ⟨"PS",.pub⟩) = B at hs
  rw [hi,hs] at hp
  simp only [not_true_eq_false,false_and,false_or,true_implies] at hp
  obtain ⟨n,hn,hP⟩ := hp.2
  obtain ⟨τ,hB,hpk⟩ := a_verify_sub_instance ha he hv hok
  have hτ : τ ⟨"isk",.msg⟩ = wF n := (List.cons.inj (Term.app.inj (hpk.symm.trans hn)).2).1
  have hc := hp.1.2.2.2.1
  rw [hB] at hc
  change bClean P K (Term.app ⟨"multp",2⟩ [τ ⟨"isk",.msg⟩,wMult (τ ⟨"creRandom",.msg⟩) (τ ⟨"P1",.msg⟩)]) at hc
  have hcf : bClean P K (wF n) := by simpa [b_clean_app,hτ] using hc
  exact (b_const.2 P K n).1 hcf hP

theorem b_platform_setup : ∀ {A B : Term} {P K : Set String} {S S' : List Fact} {ρ : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_PLATFORM_SETUP.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → bState A B P K S ns → ∃ Q L, bState A B Q L S' ns := by
  intro A B P K S S' ρ σ ns h he hv hb hav hstate
  have hr0 : rule_PLATFORM_SETUP ∈ thy.rules := by simp [thy]
  have hr := Theory.mem_allRules_of_mem hr0
  obtain ⟨i,hi⟩ := a_fresh_val σ hv ⟨"sk_ek",.fresh⟩ rfl
  obtain ⟨ps,hps⟩ := m_is_pub σ hv ⟨"PS",.pub⟩ rfl
  obtain ⟨as',has⟩ := m_is_pub σ hv ⟨"AS",.pub⟩ rfl
  have hnorm : aNF ((frFact (.var ⟨"sk_ek",.fresh⟩)).subst σ) = frFact (wF i) := by simp [aNF, Fact.subst, frFact, hi, a_nf_const]
  obtain ⟨hns,hfr,hfr'⟩ := b_resource h hr he hb ⟨_,by simp [rule_PLATFORM_SETUP,frFact],hnorm⟩
  let Q := bGrow P i (wP ps ≠ B)
  let L := bGrow K i (wP ps ≠ B)
  have hiP : i ∉ P := fun hh => (hstate.2.1 i hh).2 hfr
  refine ⟨Q,L,b_state_update h hr he hstate hav (fun n hn => b_grow_mem.mpr (.inl hn)) (fun n hn => b_grow_mem.mpr (.inl hn)) ?_ ?_ ?_ ?_⟩
  · intro n hn
    rcases b_grow_mem.mp hn with hh | hh
    · exact b_grow_mem.mpr (.inl (hstate.1 hh))
    · exact b_grow_mem.mpr (.inr hh)
  · intro n hn hn'
    rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
    · exact (hn' hh).elim
    · exact hiP
  · intro n hn hn'
    rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
    · exact (hn' hh).elim
    · exact ⟨hns,hfr,hfr'⟩
  · have hmem : i ∈ L ↔ wP ps ≠ B := by simp [L,b_grow_mem,show i ∉ K from fun h => hiP (hstate.1 h)]
    intro f hf
    rw [b_fact_plain f σ (b_protocol_plain _ hr0 f hf)]
    simp only [rule_PLATFORM_SETUP,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with e|e|e|e|e|e <;> subst f <;> simp [Fact.subst,bFact,hi,hps,has,a_nf_const,b_clean_app,b_const.1,wPK,wA,wF] 
    all_goals exact hmem

theorem b_issuer_setup : ∀ {A B : Term} {P K : Set String} {S S' : List Fact} {ρ : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_ISSUER_SETUP.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → bState A B P K S ns → ∃ Q L, bState A B Q L S' ns := by
  intro A B P K S S' ρ σ ns h he hv hb hav hstate
  have hr : rule_ISSUER_SETUP ∈ thy.protocol := Theory.mem_allRules_of_mem (by simp [thy])
  obtain ⟨k,p,i,b,I,hk,hp,hi,hbot,hI,hc⟩ := a_setup_concs σ hv
  obtain ⟨hns,hfr,hfr',hki,hpi,hbi⟩ := a_setup_resource h he hv hb hk hp hi hbot
  let Q := bGrow P i (wP I = A)
  have hiP : i ∉ P := fun hh => (hstate.2.1 i hh).2 hfr
  refine ⟨Q,K,b_state_update h hr he hstate hav (fun n hn => b_grow_mem.mpr (.inl hn)) (fun _ hn => hn) (fun n hn => b_grow_mem.mpr (.inl (hstate.1 hn))) (fun _ hn hn' => (hn' hn).elim) ?_ ?_⟩
  · intro n hn hno
    rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
    · exact (hno hh).elim
    · exact ⟨hns,hfr,hfr'⟩
  · have hpre := b_pre_state h hr he hstate
    change σ ⟨"isk",.fresh⟩ = _ at hi
    simp [bPre,rule_ISSUER_SETUP,bFact,Fact.subst,Multiset.mem_coe,hk,hp,hi,hbot,a_nf_const,b_const.2] at hpre
    have hnot : ∀ t : String, t ∉ P → t ≠ i → t ∉ Q := fun t ht heq hh => (b_grow_mem.mp hh).elim ht (fun h => heq h.1)
    have hck := (b_const.2 Q K k).2 (hnot k hpre.1 hki)
    have hcp := (b_const.2 Q K p).2 (hnot p hpre.2.1 hpi)
    have hcb := (b_const.2 Q K b).2 (hnot b hpre.2.2.2 hbi)
    have hmem : i ∈ Q ↔ wP I = A := by simp [Q,b_grow_mem,hiP]
    intro f hf
    have hh := hc f hf
    simp only [aSetupConcs,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with e|e|e|e|e|e <;> rw [e]
    · exact ⟨i,rfl,hmem⟩
    · exact ⟨i,rfl,hmem.mpr⟩
    all_goals simp [bFact,aKey,wOne,wPack,wPair,wPK,wA,b_clean_app,b_const.1,hck,hcp,hcb]

def bTraceGood (tr : List (List Fact)) : Prop := ∀ acts ∈ tr, ∀ g ∈ acts, ∃ f, Fact.EqE thy.equations thy.sig f g ∧ ∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig

def bActionShape (f : Fact) : Prop :=
  (f.symbol.name = "IssuerKeyReveal" → f.symbol = ⟨"IssuerKeyReveal",false,1⟩ ∧ f.args.length = 1) ∧
  (f.symbol.name = "RevealEK" → f.symbol = ⟨"RevealEK",false,1⟩ ∧ f.args.length = 1) ∧
  (f.symbol.name = "Running" → f.symbol = ⟨"Running",false,3⟩ ∧ f.args.length = 3)

theorem b_step : ∀ {A B : Term} {P K : Set String} {S S' acts : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → bState A B P K S ns → bNoSource A B [acts] → (∃ Q L, bState A B Q L S' ns) := by
  classical
  intro A B P K S S' acts ρ r σ ns h ha hr he hv hb hav hstate hn
  by_cases hIS : r = rule_ISSUER_SETUP
  · subst r; exact b_issuer_setup h he hv hb hav hstate
  by_cases hPS : r = rule_PLATFORM_SETUP
  · subst r; exact b_platform_setup h he hv hb hav hstate
  obtain ⟨hIR,hPR,hRun⟩ := b_step_labels ha he hn
  have hp := b_pre_state h hr he hstate
  have hvals := b_norm_vals σ hv
  refine ⟨P,K,b_state_update h hr he hstate hav (fun _ hn => hn) (fun _ hn => hn) hstate.1 (fun _ hh hn' => (hn' hh).elim) (fun _ hh hn' => (hn' hh).elim) ?_⟩
  intro f hf
  rcases hr with hr0 | hrM
  · rw [b_fact_plain f σ (b_protocol_plain r hr0 f hf)]
    exact b_rules_safe hr0 hIS hPS hIR hPR hRun hvals hp f hf
  · exact b_md_safe hrM hstate.1 hvals hp f hf

theorem b_commit_row : ∀ {A B : Term} {P K : Set String} {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aStepCheck acts → bPre A B P K r (fun v => mNorm (σ v)) → bNoCommit A B [acts] := by
  intro A B P K acts ρ r σ ha hr he hv hok hp row hrow f hf hn ⟨t,ht⟩
  have hrow' := List.mem_singleton.mp hrow
  subst row
  obtain ⟨rfl,_,_,_,_⟩ := a_commit_row ha hr he hv f hf hn
  obtain ⟨g,hg,hh⟩ := (a_acts_mem ha he).1 f hf
  have hgname : g.symbol.name = "Commit" := (congrArg (fun f : Fact => f.symbol.name) hh).symm.trans hn
  have heq : g = aCommitTemplate := by
    simp only [rule_AS_JOIN_FOUR,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with e|e|e|e|e|e|e <;> subst g <;> first | rfl | (change _ = _ at hgname; simp at hgname)
  rw [hh,heq] at ht
  change [mNorm (σ aIssuerVar),mNorm (σ bPSVar),_] = [A,B,t] at ht
  exact b_commit_reject ha he hv hok hp (List.cons.inj ht).1 (List.cons.inj (List.cons.inj ht).2).1

theorem b_norm_dom : ∀ (d : Dom thy.sig .msg), EqE thy.equations thy.sig d.1 (mNorm d.1) := by
  intro ⟨t,ht,hw⟩
  let σ := Subst.ofList [(⟨"x",.msg⟩,t)]
  have hσ : σ.valuation thy.sig := Subst.valuation_ofList _ (by simpa using And.intro ht.2 (And.intro hw ht.1))
  have h := (m_norm_subst σ hσ).2 ⟨"x",.msg⟩
  simpa [σ] using h

theorem b_run_safe : ∀ {A B : Term} {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → (∀ acts ∈ tr, aStepCheck acts) → bNoSource A B tr → aFrBound S ns ∧ aAvailable S ns ∧ (∃ P K, bState A B P K S ns) ∧ bNoCommit A B tr := by
  intro A B S tr ns h
  induction h with
  | nil =>
    intro _ _
    refine ⟨by simp [aFrBound],by simp [aAvailable],⟨∅,∅,?_⟩,by simp [bNoCommit]⟩
    simp [bState]
  | @step S tr ns ρ S' acts h hst hacts hnf ih =>
    intro hok hn
    have hpre : ∀ row ∈ tr, row ∈ tr ++ [acts] := fun row hr => List.mem_append_left _ hr
    have hlast : ∀ row ∈ [acts], row ∈ tr ++ [acts] := fun row hr => List.mem_append_right _ hr
    obtain ⟨hb,hav,⟨P,K,hs⟩,hc⟩ := ih (fun row hr => hok row (hpre row hr)) (fun row hr => hn row (hpre row hr))
    rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hS,hf⟩
    · refine ⟨a_fr_decreases hst hr he hb, a_avail_preservation hst hr he hv hb hav, b_step hst hacts hr he hv hb hav hs (fun row hm => hn row (hlast row hm)), ?_⟩
      intro row hrow
      rcases List.mem_append.mp hrow with ho|hn'
      · exact hc row ho
      · exact b_commit_row hacts hr he hv (hok acts (by simp)) (b_pre_state hst hr he hs) row hn'
    · exact (hnf _ hf).elim
  | @fresh S tr ns ρ S' acts x h hst hacts hfx hns ih =>
    intro hok hn
    have hpre : ∀ row ∈ tr, row ∈ tr ++ [acts] := fun row hr => List.mem_append_left _ hr
    obtain ⟨hb,hav,⟨P,K,hs⟩,hc⟩ := ih (fun row hr => hok row (hpre row hr)) (fun row hr => hn row (hpre row hr))
    rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hS,hNew⟩
    · exact (hst.not_newFresh (a_no_fr_concs hr σ he) _ hfx).elim
    · have hx : x = wF n := by
        rw [newFresh_iff] at hfx hNew
        have hh := Multiset.singleton_inj.mp (hfx.symm.trans hNew)
        simpa [frFact] using hh
      subst x
      obtain ⟨hb',hav',hs'⟩ := b_fresh hS hns hb hav hs
      refine ⟨hb',hav',⟨P,K,hs'⟩,?_⟩
      have hz : acts = [] := (Multiset.coe_eq_zero acts).mp (hacts.symm.trans ha)
      subst acts
      intro row hrow f hf
      rcases List.mem_append.mp hrow with ho|hn'
      · exact hc row ho f hf
      · rw [List.mem_singleton.mp hn'] at hf; simp at hf

theorem b_action_shape : ∀ r ∈ thy.protocol, ∀ f ∈ r.acts, bActionShape f := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> simp only [bActionShape] <;> decide +kernel
  · simp [MD.out]
  · simp [MD.inn,bActionShape,kFact]
  · simp [MD.fresh]
  · simp [MD.pub]
  · simp [MD.fn]

theorem b_pick_running : ∀ {f g : Fact} {a b : Dom thy.sig .msg}, bActionShape f → Fact.EqE thy.equations thy.sig f g → (∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig) → bRunTag (mNorm a.1) (mNorm b.1) g → ∃ d : Dom thy.sig .msg, Fact.EqE thy.equations thy.sig (anonThree "Running" b.1 a.1 d.1) g := by
  intro f g a b hs he ht ⟨hn,t,ha⟩
  have hsym := (hs.2.2 ((congrArg FactSymbol.name he.1).trans hn)).1
  have hm := congrArg TamarinLib.Fact.args (a_nf_eq he)
  have hmap : f.args.map mNorm = [mNorm b.1,mNorm a.1,t] := hm.trans ha
  obtain ⟨b',l,hb',hb,hl⟩ := List.map_eq_cons_iff.mp hmap
  obtain ⟨a',l',ha',ha,hll⟩ := List.map_eq_cons_iff.mp hl
  obtain ⟨t',l'',ht',heq,hz⟩ := List.map_eq_cons_iff.mp hll
  have hnil : l'' = [] := List.map_eq_nil_iff.mp hz
  have hargs : f.args = [b',a',t'] := by rw [hb',ha',ht',hnil]
  let bd : Dom thy.sig .msg := ⟨b',ht b' (by rw [hargs]; simp)⟩
  let ad : Dom thy.sig .msg := ⟨a',ht a' (by rw [hargs]; simp)⟩
  let td : Dom thy.sig .msg := ⟨t',ht t' (by rw [hargs]; simp)⟩
  have heb := (b_norm_dom b).trans ((EqE.of_eq hb.symm).trans (b_norm_dom bd).symm)
  have hea := (b_norm_dom a).trans ((EqE.of_eq ha.symm).trans (b_norm_dom ad).symm)
  refine ⟨td,Fact.EqE.trans ⟨hsym.symm,?_⟩ he⟩
  rw [hargs]
  exact .cons heb (.cons hea (.cons (.refl _) .nil))

theorem b_pick_one : ∀ {f : Fact} {tag : String}, f.symbol = ⟨tag,false,1⟩ → f.args.length = 1 → (∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig) → ∃ d : Dom thy.sig .msg, f = wOne tag d.1 := by
  intro ⟨s,ts⟩ tag h hl ht
  change s = _ at h
  subst s
  change ts.length = 1 at hl
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hl
  exact ⟨⟨t,ht t (by simp)⟩,rfl⟩

theorem b_step_good : ∀ {S S' acts : List Fact} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → ∀ g ∈ acts, ∃ f, bActionShape f ∧ Fact.EqE thy.equations thy.sig f g ∧ ∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig := by
  intro S S' acts ρ h ha g hg
  rcases a_step_cases h with ⟨r,hr,σ,hv,he⟩ | ⟨n,hz,_,_⟩
  · have hg' : g ∈ ρ.acts := ha.symm ▸ (Multiset.mem_coe.mpr hg)
    obtain ⟨f,hf,heq⟩ := he.2.2.1.mem hg'
    simp only [Rule.subst_acts,Multiset.mem_map] at hf
    obtain ⟨f0,hf0,rfl⟩ := hf
    refine ⟨f0.subst σ,?_,heq.symm,?_⟩
    · simpa [bActionShape] using b_action_shape r hr f0 hf0
    · intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact a_sub_dom σ hv u (b_good_acts r hr f0 hf0 u hu)
  · have hz' := (Multiset.coe_eq_zero acts).mp (ha.symm.trans hz)
    subst acts; simp at hg

theorem b_run_good : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ row ∈ tr, ∀ g ∈ row, ∃ f, bActionShape f ∧ Fact.EqE thy.equations thy.sig f g ∧ ∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig := by
  intro S tr ns h
  have extend : ∀ {S S' row tr : List Fact} {trl : List (List Fact)} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑row → (∀ r ∈ trl, ∀ g ∈ r, ∃ f, bActionShape f ∧ Fact.EqE thy.equations thy.sig f g ∧ ∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig) → ∀ r ∈ trl ++ [row], ∀ g ∈ r, ∃ f, bActionShape f ∧ Fact.EqE thy.equations thy.sig f g ∧ ∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig := by
    intro S S' row unused trl ρ hst ha ih r hr g hg
    rcases List.mem_append.mp hr with ho|hn
    · exact ih r ho g hg
    · rw [List.mem_singleton.mp hn] at hg; exact b_step_good hst ha g hg
  induction h with
  | nil => simp
  | step acts h hst ha hnf ih => exact extend (tr := []) hst ha ih
  | fresh acts x h hst ha hfx hns ih => exact extend (tr := []) hst ha ih

theorem b_sources_from_commit : ∀ {S tr ns} (a b : Dom thy.sig .msg), Run thy.equations thy.sig thy.protocol S tr ns → (∀ acts ∈ tr, aStepCheck acts) → (∃ acts ∈ tr, ∃ g ∈ acts, g.symbol.name = "Commit" ∧ ∃ t, (aNF g).args = [mNorm a.1,mNorm b.1,t]) → (∃ d : Dom thy.sig .msg, aSeenE tr (anonThree "Running" b.1 a.1 d.1)) ∨ (∃ d : Dom thy.sig .msg, aSeenE tr (wOne "IssuerKeyReveal" d.1)) ∨ (∃ d : Dom thy.sig .msg, aSeenE tr (wOne "RevealEK" d.1)) := by
  classical
  intro S tr ns a b hRun hok ⟨row,hr,g,hg,hn,ht⟩
  by_contra hnone
  have hno : bNoSource (mNorm a.1) (mNorm b.1) tr := by
    intro r hrow g' hg' htag
    obtain ⟨f,hs,he,hd⟩ := b_run_good hRun r hrow g' hg'
    have hname := congrArg FactSymbol.name he.1
    apply hnone
    rcases htag with hI | hE | hR
    · right; left
      obtain ⟨hs',hl⟩ := hs.1 (hname.trans hI)
      obtain ⟨d,rfl⟩ := b_pick_one hs' hl hd
      exact ⟨d,r,hrow,g',hg',he⟩
    · right; right
      obtain ⟨hs',hl⟩ := hs.2.1 (hname.trans hE)
      obtain ⟨d,rfl⟩ := b_pick_one hs' hl hd
      exact ⟨d,r,hrow,g',hg',he⟩
    · left
      obtain ⟨d,he'⟩ := b_pick_running (a := a) (b := b) hs he hd hR
      exact ⟨d,r,hrow,g',hg',he'⟩
  exact (b_run_safe hRun hok hno).2.2.2 row hr g hg hn ht

def cFresh (t : Term) : Prop := ∃ n : String, t = wF n
def cPrf (t : Term) : Prop := ∃ a b c, t = wA "PRF" [a,b,c]
def cTsk (P : Set String) (t : Term) : Prop := ∃ n ∈ P, ∃ a b, t = wA "PRF" [wF n,a,b]
def cMarked (P : Set String) (t : Term) : Prop := ∃ p s, t = wMult p s ∧ cTsk P s
def cTail (P K : Set String) (t : Term) : Prop :=
  (∃ n ∈ K, ∃ a b c d e s, t = wMult (wA "H2" [wPK (wF n),a,b,c,d,e]) s) ∨
  (∃ n : String, ∃ r q, t = wMult (wMult r (wF n)) q ∧ ¬ cMarked P q)

def cNode (P K : Set String) (f : FunctionSymbol) (ts : List Term) (all : Prop) (each : List Prop) : Prop :=
  if f.name = "pk" then True else
  match ts, each with
  | [a,b], [ca,cb] =>
    if f.name = "multp" then ((ca ∨ cFresh a ∨ cPrf a) ∧ cb) ∨ (ca ∧ cFresh a ∧ cPrf b)
    else if f.name = "plus" then ca ∧ (cb ∨ cTail P K b)
    else if f.name = "s" then ca
    else all
  | _, _ => all

noncomputable def cClean (P K : Set String) : Term → Prop := Term.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop × List Prop)
  (fun c => ∀ n ∈ P, c ≠ .fresh n) (fun _ => True)
  (fun f ts ih => cNode P K f ts ih.1 ih.2) (True, []) (fun _ _ h ih => (h ∧ ih.1,h :: ih.2))

def cCred (P : Set String) (t : Term) : Prop := ∃ a b c s z, t = wPair (wP "cre") (wPack [a,b,c] (wMult s z)) ∧ cTsk P s

def cOrdered (A B : Term) (P K : Set String) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "F_IssuerSK", [i,k] => ∃ n, k = wF n ∧ (n ∈ P ↔ i = A)
  | "F_IssuerPK", [i,k] => ∃ n, k = wPK (wF n) ∧ (i = A → n ∈ P)
  | "F_PSEk", [i,k] => ∃ n, k = wF n ∧ (n ∈ K ↔ i = B) ∧ (i ≠ B → n ∉ P)
  | "F_PSPkEk", [i,k] => ∃ n, k = wPK (wF n) ∧ (n ∈ K ↔ i = B)
  | "F_PSTsk", [i,t] => (i = B ∧ cTsk P t) ∨ (i ≠ B ∧ cClean P K t)
  | "F_PSDaaSeed", _ => True
  | "F_IssuerGenerator", [i,t] => cFresh t ∧ cClean P K t
  | "Out_S", [src,dst,t] | "Sec", [src,dst,t] | "In_S", [src,dst,t] =>
     cClean P K src ∧ cClean P K dst ∧ cClean P K t ∧ (src ≠ B ∨ ¬ bTag "cre" t ∨ cCred P t)
  | _, args => ∀ t ∈ args, cClean P K t

def cState (A B : Term) (P K : Set String) (S : List Fact) (ns : List Term) : Prop :=
  K ⊆ P ∧ (∀ n ∈ P, wF n ∈ ns ∧ frFact (wF n) ∉ S) ∧ ∀ f ∈ S, cOrdered A B P K (aNF f)
def cPre (A B : Term) (P K : Set String) (r : Rule) (τ : Subst) := ∀ f ∈ r.prems, cOrdered A B P K (f.subst τ)
def cPost (A B : Term) (P K : Set String) (r : Rule) (τ : Subst) := ∀ f ∈ r.concs, cOrdered A B P K (f.subst τ)
def cLabel (tag : String) (p : Term) (f : Fact) := f.symbol.name = tag ∧ (aNF f).args = [p]
def cNoSource (A B : Term) (tr : List (List Fact)) : Prop := ∀ acts ∈ tr, ∀ f ∈ acts,
  ¬ (cLabel "IssuerKeyReveal" A f ∨ cLabel "RevealEK" B f ∨ cLabel "RevealTsk" B f ∨ bRunTag A B f)

theorem c_const : (∀ P K : Set String, ∀ s : String, cClean P K (wP s)) ∧ (∀ P K : Set String, ∀ n : String, cClean P K (wF n) ↔ n ∉ P) := by
    constructor
    · intro P K s; change ∀ n ∈ P, Const.pub s ≠ .fresh n; simp
    · intro P K s; change (∀ n ∈ P, Const.fresh s ≠ .fresh n) ↔ s ∉ P
      constructor
      · intro h hn; exact h s hn rfl
      · intro h n hn he; exact h ((Const.fresh.inj he).symm ▸ hn)

theorem c_clean_app : ∀ (P K : Set String) (f : FunctionSymbol) (ts : List Term), cClean P K (.app f ts) ↔ if f.name = "pk" then True else match ts with | [a,b] => if f.name = "multp" then ((cClean P K a ∨ cFresh a ∨ cPrf a) ∧ cClean P K b) ∨ (cClean P K a ∧ cFresh a ∧ cPrf b) else if f.name = "plus" then cClean P K a ∧ (cClean P K b ∨ cTail P K b) else if f.name = "s" then cClean P K a else cClean P K a ∧ cClean P K b | _ => ∀ t ∈ ts, cClean P K t := by
    intro P K f ts
    let R := Term.rec_1 (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop × List Prop)
      (fun c => ∀ n ∈ P, c ≠ .fresh n) (fun _ => True)
      (fun f ts ih => cNode P K f ts ih.1 ih.2) (True, []) (fun _ _ h ih => (h ∧ ih.1,h :: ih.2))
    have hfold : ∀ xs : List Term, (R xs).1 ↔ ∀ t ∈ xs, cClean P K t := by
      intro xs; induction xs with
      | nil => change True ↔ _; simp
      | cons x xs ih => change (cClean P K x ∧ (R xs).1) ↔ _; rw [ih]; simp
    change cNode P K f ts (R ts).1 (R ts).2 ↔ _
    cases ts with
    | nil => simp [cNode,R]
    | cons a ts =>
      cases ts with
      | nil => change (if f.name = "pk" then True else cClean P K a ∧ True) ↔ _; simp
      | cons b ts =>
        cases ts with
        | nil =>
          change cNode P K f [a,b] (cClean P K a ∧ cClean P K b ∧ True) [cClean P K a,cClean P K b] ↔ _
          simp [cNode]
        | cons c ts =>
          change (if f.name = "pk" then True else (R (a::b::c::ts)).1) ↔ (if f.name = "pk" then True else ∀ t ∈ a::b::c::ts, cClean P K t)
          simp only [hfold (a::b::c::ts)]

theorem c_tsk_unclean : ∀ {P K : Set String} {t : Term}, cTsk P t → ¬ cClean P K t := by
    rintro P K t ⟨n,hn,a,b,rfl⟩ hc
    have h := (c_clean_app P K ⟨"PRF",3⟩ [wF n,a,b]).1 hc
    exact (c_const.2 P K n).1 ((by simpa using h : cClean P K (wF n) ∧ cClean P K a ∧ cClean P K b).1) hn

theorem c_clean_build : ∀ (P K : Set String) (f : FunctionSymbol) (ts : List Term), (∀ t ∈ ts, cClean P K t) → cClean P K (.app f ts) := by
    intro P K f ts h
    rw [c_clean_app]; split
    · trivial
    · cases ts with
      | nil => simp
      | cons a ts => cases ts with
        | nil => simpa using h
        | cons b ts => cases ts with
          | nil =>
            have ha := h a (by simp)
            have hb := h b (by simp)
            dsimp only
            split; · tauto
            split; · tauto
            split <;> tauto
          | cons c ts => exact h

theorem c_label_steps : ∀ {A B : Term} {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (r.subst σ) → cNoSource A B [acts] → (r = rule_ISSUER_KEY_REVEAL → mNorm (σ aIssuerVar) ≠ A) ∧ (r = rule_PLATFORM_CORRUPT → mNorm (σ bPSVar) ≠ B) ∧ (r = rule_REVEAL_TSK → mNorm (σ bPSVar) ≠ B) ∧ (r = rule_ISSUER_JOIN_TWO → mNorm (σ aIssuerVar) ≠ A ∨ mNorm (σ bPSVar) ≠ B) := by
    classical
    intro A B acts ρ r σ ha he hno
    have hact := (a_acts_mem ha he).2
    have hone : ∀ tag p v, wOne tag (.var v) ∈ r.acts → mNorm (σ v) = p → ∃ g ∈ acts, cLabel tag p g := by
      intro tag p v hf h
      obtain ⟨g,hg,heq⟩ := hact _ hf
      refine ⟨g,hg,congrArg FactSymbol.name heq.1.symm,?_⟩
      rw [← a_nf_eq heq]
      exact congrArg (fun x => [x]) h
    refine ⟨?_,?_,?_,?_⟩
    · rintro rfl h
      obtain ⟨g,hg,hl⟩ := hone "IssuerKeyReveal" A aIssuerVar (by simp [rule_ISSUER_KEY_REVEAL,aIssuerVar]) h
      exact hno acts (by simp) g hg (.inl hl)
    · rintro rfl h
      obtain ⟨g,hg,hl⟩ := hone "RevealEK" B bPSVar (by simp [rule_PLATFORM_CORRUPT,bPSVar]) h
      exact hno acts (by simp) g hg (.inr (.inl hl))
    · rintro rfl h
      obtain ⟨g,hg,hl⟩ := hone "RevealTsk" B bPSVar (by simp [rule_REVEAL_TSK,bPSVar,Multiset.mem_coe]) h
      exact hno acts (by simp) g hg (.inr (.inr (.inl hl)))
    · rintro rfl
      by_contra hh
      push_neg at hh
      let f := bRunningTemplate Term.var
      have hf : f ∈ rule_ISSUER_JOIN_TWO.acts := by simp [f,rule_ISSUER_JOIN_TWO,wPack,wPair,wPlus,wMult,wA,aIssuerVar,bPSVar,Multiset.mem_coe]
      obtain ⟨g,hg,hge⟩ := hact f hf
      apply hno acts (by simp) g hg
      right; right; right
      refine ⟨congrArg FactSymbol.name hge.1.symm,?_⟩
      rw [← a_nf_eq hge]
      change ∃ t, [mNorm (σ bPSVar),mNorm (σ aIssuerVar),_] = [B,A,t]
      rw [hh.1,hh.2]; exact ⟨_,rfl⟩

theorem c_pub : ∀ {P K : Set String} {τ : Subst}, bVals τ → ∀ s : String, cClean P K (τ ⟨s,.pub⟩) := by
    intro P K τ hv s
    obtain ⟨n,hn⟩ := hv.1 ⟨s,.pub⟩ rfl
    rw [hn]; exact c_const.1 P K n

theorem c_matched_cre : ∀ {acts : List Fact} {ρ : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (rule_AS_JOIN_FOUR.subst σ) → σ.valuation thy.sig → aStepCheck acts → ∃ τ : Subst, mNorm (σ ⟨"C",.msg⟩) = wSymC.subst τ ∧ mNorm (σ ⟨"D",.msg⟩) = wSymD.subst τ ∧ mNorm (σ ⟨"ipk",.msg⟩) = (wPK (wVar "isk")).subst τ := by
    classical
    intro acts ρ σ ha he hv hok
    let x : Dom thy.sig .msg := ⟨aVerify.subst σ,a_sub_dom σ hv aVerify (by decide +kernel)⟩
    let y : Dom thy.sig .msg := ⟨wAccept,⟨rfl,rfl⟩, (show mGood wAccept from by decide +kernel).1⟩
    obtain ⟨g,hg,heq⟩ := (a_acts_mem ha he).2 (wEqFact aVerify wAccept) (by simp [rule_AS_JOIN_FOUR])
    have hs : aSeenE [acts] (wEqFact x.1 y.1) := ⟨acts,by simp,g,hg,heq⟩
    have hnf := m_norm_eq (hok x y hs)
    change mNorm (aVerify.subst σ) = mNorm wAccept at hnf
    simp only [Term.subst_app',Term.subst_var',List.map_cons,List.map_nil,m_norm_app] at hnf
    let xs := [mNorm (σ ⟨"A",.msg⟩),mNorm (σ ⟨"B",.msg⟩),mNorm (σ ⟨"C",.msg⟩),mNorm (σ ⟨"D",.msg⟩),mNorm (σ ⟨"ipk",.msg⟩)]
    change mFn ⟨"verifyCre",5⟩ xs = mFn ⟨"accept",0⟩ [] at hnf
    have happ : mFn ⟨"accept",0⟩ [] = wAccept := m_fn_plain _ _ (by decide)
    rw [happ] at hnf
    by_cases hh : ∃ e ∈ thy.equations, ∃ τ : Subst, e.lhs.subst τ = .app ⟨"verifyCre",5⟩ xs
    · obtain ⟨e,he,τ,ht⟩ := hh
      have hr : (mRoot e).name = "verifyCre" := by
        rw [(m_eq_root e he).1,Term.subst_app'] at ht
        exact congrArg FunctionSymbol.name (Term.app.inj ht).1
      have heq : e = wAxCre := by
        simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
        rcases he with h|h|h|h|h|h|h|h|h|h <;> subst e <;> first | rfl | (simp [mRoot] at hr)
      subst e
      have hh' := (Term.app.inj ht).2
      change List.map (Term.subst τ) [wSymA,wSymB,wSymC,wSymD,wPK (wVar "isk")] = xs at hh'
      simp only [xs,List.map_cons,List.map_nil,List.cons.injEq,and_true] at hh'
      exact ⟨τ,hh'.2.2.1.symm,hh'.2.2.2.1.symm,hh'.2.2.2.2.symm⟩
    · unfold mFn at hnf
      rw [dif_neg hh] at hnf
      have hh' := congrArg (fun t => match t with | .app f _ => f.name | _ => "") hnf
      change "verifyCre" = "accept" at hh'
      simp at hh'

theorem c_marked_extend_back : ∀ {P Q : Set String} {t : Term}, cMarked Q t → (∀ n ∈ Q, n ∉ P → mClean n t) → cMarked P t := by
    rintro P Q t ⟨p,s,rfl,n,hn,a,b,rfl⟩ h
    refine ⟨p,_,rfl,n,?_,a,b,rfl⟩
    by_contra hno
    have hh := h n hn hno
    have ht := (m_clean_app n ⟨"multp",2⟩ _).1 hh (wA "PRF" [wF n,a,b]) (by simp)
    exact (m_clean_app n ⟨"PRF",3⟩ _).1 ht (wF n) (by simp) (Set.mem_singleton _)

theorem c_pre_state : ∀ {A B : Term} {P K : Set String} {S S' : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → cState A B P K S ns → cPre A B P K r (fun v => mNorm (σ v)) := by
    intro A B P K S S' ρ r σ ns h hr he hs f hf
    obtain ⟨g,_,hg,hn⟩ := a_prem h he f hf
    have hcl := hs.2.2 g hg
    rw [hn,b_fact_plain f σ ((m_rules_ok r hr).2.2.1 f hf)] at hcl
    exact hcl

theorem c_clean_old : ∀ {P K : Set String} {t : Term}, (∀ n ∈ P, mClean n t) → cClean P K t := by
    intro P K t
    refine Term.rec (motive_1 := fun t => (∀ n ∈ P, mClean n t) → cClean P K t) (motive_2 := fun ts => ∀ t ∈ ts, (∀ n ∈ P, mClean n t) → cClean P K t) ?_ ?_ ?_ ?_ ?_ t
    · intro c h n hn e; exact h n hn (by rw [e]; exact Set.mem_singleton _)
    · intros; trivial
    · intro f ts ih h; exact c_clean_build P K f ts (fun t ht => ih t ht (fun n hn => (m_clean_app n f ts).1 (h n hn) t ht))
    · simp
    · intro a ts ha hs t ht; rcases List.mem_cons.mp ht with rfl|h; exact ha; exact hs t h

theorem c_size_arg : ∀ (f : FunctionSymbol) (ts : List Term) (t : Term), t ∈ ts → sizeOf t < sizeOf (Term.app f ts) := by
    intro f ts t ht
    have hh := List.sizeOf_lt_of_mem ht
    rw [Term.app.sizeOf_spec]; omega

theorem c_bad_credential : ∀ {P K : Set String} {r p q : Term} {n : String}, n ∈ P → cMarked P q → ¬ cClean P K (wPlus (wMult (wF n) (wMult r p)) (wMult (wMult r (wF n)) q)) := by
    intro P K r p q n hn hq h
    have ht : cTail P K (wMult (wMult r (wF n)) q) := by
      simpa [wPlus,wMult,wA,c_clean_app,cFresh,cPrf,c_const.2,hn] using (show cClean P K (wMult (wMult r (wF n)) q) ∨ cTail P K (wMult (wMult r (wF n)) q) from ((c_clean_app P K ⟨"plus",2⟩ _).1 h).2)
    rcases ht with ⟨k,hk,a,b,c,d,e,s,he⟩ | ⟨k,x,z,he,hz⟩
    · simp [wMult,wA] at he
    · have e := (List.cons.inj (List.cons.inj (Term.app.inj he).2).2).1
      exact hz (e ▸ hq)

theorem c_key_from_response : ∀ {P K : Set String} {n : String} {a b c d e u s : Term}, cTsk P s → cClean P K (wPlus u (wMult (wA "H2" [wPK (wF n),a,b,c,d,e]) s)) → n ∈ K := by
    intro P K n a b c d e u s hs h
    have ht : cTail P K (wMult (wA "H2" [wPK (wF n),a,b,c,d,e]) s) := by
      have h' : cClean P K (wMult (wA "H2" [wPK (wF n),a,b,c,d,e]) s) ∨ cTail P K (wMult (wA "H2" [wPK (wF n),a,b,c,d,e]) s) := ((c_clean_app P K ⟨"plus",2⟩ _).1 h).2
      simpa [wA,wMult,c_clean_app,cFresh,c_tsk_unclean hs] using h'
    rcases ht with ⟨k,hk,a',b',c',d',e',s',he⟩ | ⟨k,r,q,he,_⟩
    · have hx := (List.cons.inj (Term.app.inj (List.cons.inj (Term.app.inj he).2).1).2).1
      have hy := (List.cons.inj (Term.app.inj hx).2).1
      exact (Const.fresh.inj (Term.const.inj hy)).symm ▸ hk
    · simp [wMult,wA] at he

theorem c_clean_extend : ∀ {P K Q L : Set String}, P ⊆ Q → K ⊆ L → ∀ t, cClean P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → cClean Q L t := by
    intro P K Q L hPQ hKL
    refine Term.rec (motive_1 := fun t => cClean P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → cClean Q L t) (motive_2 := fun ts => ∀ t ∈ ts, cClean P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → cClean Q L t) ?_ ?_ ?_ ?_ ?_
    · intro c hc hf n hn he
      by_cases hp : n ∈ P
      · exact hc n hp he
      · exact hf n hn hp (by rw [he]; exact Set.mem_singleton _)
    · intros; trivial
    · intro f ts ih hc hf
      have hf' : ∀ t ∈ ts, ∀ n ∈ Q, n ∉ P → mClean n t := fun t ht n hn hp => (m_clean_app n f ts).1 (hf n hn hp) t ht
      have g : ∀ t ∈ ts, cClean P K t → cClean Q L t := fun t ht hc => ih t ht hc (hf' t ht)
      rw [c_clean_app] at hc ⊢
      by_cases hpk : f.name = "pk"
      · simp [hpk]
      simp only [if_neg hpk] at hc ⊢
      cases ts with
      | nil => simp
      | cons a ts => cases ts with
        | nil => simpa using g a (by simp) (hc a (by simp))
        | cons b ts => cases ts with
          | nil =>
            have ga := g a (by simp)
            have gb := g b (by simp)
            change (if f.name = "multp" then _ else _) at hc ⊢
            by_cases hm : f.name = "multp"
            · simp only [hm,if_true] at hc ⊢; tauto
            simp only [hm,if_false] at hc ⊢
            by_cases hp : f.name = "plus"
            · simp only [hp,if_true] at hc ⊢
              refine ⟨ga hc.1,?_⟩
              rcases hc.2 with hb| ⟨n,hn,a',b',c',d',e',s,he⟩ | ⟨n,r,q,he,hq⟩
              · exact .inl (gb hb)
              · exact .inr (.inl ⟨n,hKL hn,a',b',c',d',e',s,he⟩)
              · refine .inr (.inr ⟨n,r,q,he,?_⟩)
                intro hq'
                apply hq (c_marked_extend_back hq' ?_)
                intro n' hn' hp'
                have hcl := hf' b (by simp) n' hn' hp'
                rw [he] at hcl
                exact (m_clean_app n' ⟨"multp",2⟩ _).1 hcl q (by simp)
            simp only [hp,if_false] at hc ⊢
            by_cases hs : f.name = "s" <;> simp only [hs,if_true,if_false] at hc ⊢ <;> tauto
          | cons c ts => exact fun t ht => g t ht (hc t ht)
    · simp
    · intro a ts ha hs t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ha
      · exact hs t ht

theorem c_eq_check : ∀ {acts : List Fact} {ρ r : Rule} {σ : Subst} {x y : Term}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aStepCheck acts → wEqFact x y ∈ r.acts → mGood x → mGood y → mNorm (x.subst σ) = mNorm (y.subst σ) := by
    intro acts ρ r σ x y ha he hv hok hf hx hy
    let a : Dom thy.sig .msg := ⟨x.subst σ,a_sub_dom σ hv x hx⟩
    let b : Dom thy.sig .msg := ⟨y.subst σ,a_sub_dom σ hv y hy⟩
    obtain ⟨g,hg,heq⟩ := (a_acts_mem ha he).2 _ hf
    exact m_norm_eq (hok a b ⟨acts,by simp,g,hg,heq⟩)

theorem c_fresh_base : ∀ {S S' : List Fact} {ns : List Term} {n : String}, aFreshPost S S' n → wF n ∉ ns → aFrBound S ns → aAvailable S ns → aFrBound S' (wF n :: ns) ∧ aAvailable S' (wF n :: ns) := by
    intro S S' ns n hs hn hb hav
    have hmem : ∀ f : Fact, f ∈ S' ↔ f ∈ S ∨ f = frFact (wF n) := by intro f; rw [← Multiset.mem_coe,hs]; simp
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro f hf hname
      rcases (hmem f).mp hf with ho|rfl
      · exact hb.1 f ho hname
      · exact ⟨n,rfl⟩
    · intro k
      change (S' : Multiset Fact).count _ ≤ _
      rw [hs, Multiset.count_add, Multiset.count_singleton]
      by_cases h : k = n
      · subst k; have hh := hb.2 n; simp [hn] at hh; simp [hh]
      · have hh : wF k ≠ wF n := by simpa [wF] using h
        have hf : frFact (wF k) ≠ frFact (wF n) := by simpa [frFact] using hh
        simpa [hh,hf] using hb.2 k
    · intro k hk f hf hne t ht
      have hav' : wF k ∉ ns ∨ frFact (wF k) ∈ S := by
        rcases hk with hh|hh
        · exact .inl fun hm => hh (List.mem_cons_of_mem _ hm)
        · rcases (hmem _).mp hh with ho|he
          · exact .inr ho
          · have : k = n := by simpa [frFact,wF] using he
            subst k; exact .inl hn
      rcases (hmem f).mp hf with ho|rfl
      · exact hav k hav' f ho hne t ht
      · rw [a_nf_fr] at ht
        simp only [frFact,List.mem_singleton] at ht
        subst t
        have hkn : k ≠ n := by rintro rfl; exact hne rfl
        simpa [mClean,Term.subTerms,wF,eq_comm] using hkn

theorem c_tsk_extend : ∀ {P Q : Set String} {t : Term}, P ⊆ Q → cTsk P t → cTsk Q t := by
    rintro P Q t hp ⟨n,hn,a,b,he⟩; exact ⟨n,hp hn,a,b,he⟩

theorem c_heads : ∀ (P K : Set String), (∀ f ts, f.name ≠ "PRF" → ¬ cPrf (.app f ts)) ∧ (∀ f ts, ¬ cFresh (.app f ts)) ∧ (∀ f ts b, f.name ≠ "PRF" → (cClean P K (wMult (.app f ts) b) ↔ cClean P K (.app f ts) ∧ cClean P K b)) ∧ (∀ a b, cClean P K (wPlus a b) ↔ cClean P K a ∧ (cClean P K b ∨ cTail P K b)) ∧ (∀ a b, cClean P K (wA "s" [a,b]) ↔ cClean P K a) ∧ (∀ a b, cClean P K (wPair a b) ↔ cClean P K a ∧ cClean P K b) ∧ (∀ a b, cClean P K (bAenc a b) ↔ cClean P K a ∧ cClean P K b) ∧ (∀ a b, cClean P K (wMinus a b) ↔ cClean P K a ∧ cClean P K b) := by
    intro P K
    have hpr : ∀ f ts, f.name ≠ "PRF" → ¬ cPrf (.app f ts) := by
      rintro f ts h ⟨a,b,c,e⟩; exact h (congrArg FunctionSymbol.name (Term.app.inj e).1)
    have hf : ∀ f ts, ¬ cFresh (.app f ts) := by rintro f ts ⟨n,e⟩; cases e
    refine ⟨hpr,hf,?_,?_,?_,?_,?_,?_⟩
    · intro f ts b hn; change cClean P K (.app ⟨"multp",2⟩ [.app f ts,b]) ↔ _
      simp only [c_clean_app P K ⟨"multp",2⟩ [Term.app f ts,b],ite_false,ite_true,String.reduceEq,hf,hpr _ _ hn,or_false,false_and,and_false]
    all_goals intros; first | rfl | simp [wA,c_clean_app]

theorem c_state_update : ∀ {A B : Term} {P K Q L : Set String} {S S' : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → cState A B P K S ns → aAvailable S ns → P ⊆ Q → K ⊆ L → L ⊆ Q → (∀ n ∈ L, n ∉ K → n ∉ P) → (∀ n ∈ Q, n ∉ P → wF n ∈ ns ∧ frFact (wF n) ∈ S ∧ frFact (wF n) ∉ S') → (∀ {f}, f ∈ r.concs → cOrdered A B Q L (aNF (f.subst σ))) → (∀ {f}, f ∈ S → cOrdered A B P K (aNF f) → (∀ n ∈ Q, n ∉ P → ∀ t ∈ (aNF f).args, mClean n t) → cOrdered A B Q L (aNF f)) → cState A B Q L S' ns := by
    intro A B P K Q L S S' ρ r σ ns h hr he hs hav hp hk hl hdif hnew hc hext
    refine ⟨hl,?_,?_⟩
    · intro n hn
      by_cases hn' : n ∈ P
      · obtain ⟨hns,hno⟩ := hs.2.1 n hn'
        refine ⟨hns,fun hs' => ?_⟩
        rcases h.mem_succ hs' with ho|hc'
        · exact hno ho
        · exact a_no_fr_concs hr σ he _ hc' rfl
      · obtain ⟨hns,_,hno⟩ := hnew n hn hn'; exact ⟨hns,hno⟩
    · intro f hf
      rcases a_post_mem h he f hf with ho|⟨g,hg,hh⟩
      · apply hext ho (hs.2.2 f ho)
        intro n hn hn' t ht
        obtain ⟨_,hFr,hno⟩ := hnew n hn hn'
        exact hav n (.inr hFr) f ho (fun heq => hno (heq ▸ hf)) t ht
      · rw [hh]; exact hc hg

theorem c_reduce_easy : ∀ (P K : Set String) (σ : Subst), (∀ t ∈ (mArgs wAxU).map (Term.subst σ), cClean P K t) → cClean P K (wAxU.rhs.subst σ) := by
    intro P K σ h
    obtain ⟨_,_,hm,hp,_,_,_,hminus⟩ := c_heads P K
    have hy := h (wAxU.lhs.subst σ |> fun t => match t with | .app _ [u] => u | _ => t) (by simp [wAxU,mArgs,wCalcU,wA])
    change cClean P K (wMinus (wMult (wSymJW.subst σ) (σ ⟨"P1",.msg⟩)) (wMult (wSymJV.subst σ) (wSymQ.subst σ))) at hy
    have hl := (hminus _ _).1 hy |>.1
    change cClean P K (wMult (.app ⟨"plus",2⟩ _) _) at hl
    obtain ⟨hleft,hp1⟩ := (hm _ _ _ (by decide)).1 hl
    have huu := (hp _ _).1 hleft |>.1
    change cClean P K (wA "U" [σ ⟨"uu",.msg⟩,σ ⟨"P1",.msg⟩])
    exact c_clean_build P K _ _ (by simpa using And.intro huu hp1)

theorem c_commit_reject : ∀ {A B : Term} {P K : Set String} {acts : List Fact} {ρ : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (rule_AS_JOIN_FOUR.subst σ) → σ.valuation thy.sig → aStepCheck acts → cPre A B P K rule_AS_JOIN_FOUR (fun v => mNorm (σ v)) → mNorm (σ aIssuerVar) = A → mNorm (σ bPSVar) = B → False := by
    intro A B P K acts ρ σ ha he hv hok hp hi hs
    change mNorm (σ ⟨"I",.pub⟩) = A at hi
    change mNorm (σ ⟨"PS",.pub⟩) = B at hs
    simp [cPre,rule_AS_JOIN_FOUR,cOrdered,Fact.subst,c_clean_app,b_tag_simp.1,Multiset.mem_coe,hi,hs] at hp
    obtain ⟨n,hn,hP⟩ := hp.2
    obtain ⟨τ,hC,hD,hpk⟩ := c_matched_cre ha he hv hok
    have hh := hp.1.2.2.2
    obtain ⟨a,b,c,s,z,ht,hsk⟩ := hh
    have hτ : τ ⟨"isk",.msg⟩ = wF n := (List.cons.inj (Term.app.inj (hpk.symm.trans hn)).2).1
    have hlast : mNorm (σ ⟨"D",.msg⟩) = wMult s z := by
      simp only [wPack,List.foldr_cons,List.foldr_nil,wPair,wA,List.length_cons,List.length_nil,Term.app.injEq,List.cons.injEq,true_and,and_true] at ht
      exact ht.2.2.2
    have hs' : wSymTsk.subst τ = s := (List.cons.inj (Term.app.inj (hD.symm.trans hlast)).2).1
    have hm : cMarked P (wSymQ.subst τ) := ⟨τ ⟨"P1",.msg⟩,s,by change wMult (τ ⟨"P1",.msg⟩) (wSymTsk.subst τ) = _; rw [hs'],hsk⟩
    have hcl := hp.1.2.2.1.2.2.2.1
    rw [hC] at hcl
    apply c_bad_credential (K := K) (r := τ ⟨"creRandom",.msg⟩) (p := τ ⟨"P1",.msg⟩) hP hm
    simpa [wSymC,wSymB,wSymA,wPlus,wMult,wA,hτ] using hcl

theorem c_fresh : ∀ {A B : Term} {P K : Set String} {S S' : List Fact} {ns : List Term} {n : String}, aFreshPost S S' n → wF n ∉ ns → cState A B P K S ns → cState A B P K S' (wF n :: ns) := by
    intro A B P K S S' ns n hs hn hstate
    have hmem : ∀ f : Fact, f ∈ S' ↔ f ∈ S ∨ f = frFact (wF n) := by intro f; rw [← Multiset.mem_coe,hs]; simp
    refine ⟨hstate.1,?_,?_⟩
    · intro k hk
      obtain ⟨hkns,hno⟩ := hstate.2.1 k hk
      refine ⟨List.mem_cons_of_mem _ hkns,?_⟩
      intro hh; rcases (hmem _).mp hh with ho | eq
      · exact hno ho
      · have e : k = n := by simpa [frFact,wF] using eq
        exact hn (e ▸ hkns)
    · intro f hf
      rcases (hmem f).mp hf with ho|rfl
      · exact hstate.2.2 f ho
      · rw [a_nf_fr]
        intro t ht
        have e : t = wF n := List.mem_singleton.mp ht
        rw [e]
        exact (c_const.2 P K n).2 (fun hm => hn (hstate.2.1 n hm).1)

theorem c_fact_extend : ∀ {A B : Term} {P K Q L : Set String} {f : Fact}, P ⊆ Q → K ⊆ L → L ⊆ Q → (∀ n ∈ L, n ∉ K → n ∉ P) → cOrdered A B P K f → (∀ n ∈ Q, n ∉ P → ∀ t ∈ f.args, mClean n t) → cOrdered A B Q L f := by
    intro A B P K Q L f hp hk hl hd hf hc
    rw [cOrdered.eq_1] at hf ⊢
    generalize f.symbol.name = name at hf ⊢
    generalize f.args = args at hf hc ⊢
    have up : ∀ t ∈ args, cClean P K t → cClean Q L t := fun t ht hu => c_clean_extend hp hk t hu (fun n hn hno => hc n hn hno t ht)
    have notF : ∀ n, wF n ∈ args → n ∉ P → n ∉ Q := fun n ht hno hn => hc n hn hno _ ht (Set.mem_singleton _)
    have notPK : ∀ n, wPK (wF n) ∈ args → n ∉ K → n ∉ L := by
      intro n ht hno hn
      have hh := hc n (hl hn) (hd n hn hno) _ ht
      exact (m_clean_app n ⟨"pk",1⟩ _).1 hh (wF n) (by simp) (Set.mem_singleton _)
    have ch : ∀ src dst t : Term, args = [src,dst,t] →
      (cClean P K src ∧ cClean P K dst ∧ cClean P K t ∧ (src ≠ B ∨ ¬ bTag "cre" t ∨ cCred P t)) →
      (cClean Q L src ∧ cClean Q L dst ∧ cClean Q L t ∧ (src ≠ B ∨ ¬ bTag "cre" t ∨ cCred Q t)) := by
      rintro src dst t rfl ⟨hs,hd',ht,h⟩
      refine ⟨up _ (by simp) hs,up _ (by simp) hd',up _ (by simp) ht,?_⟩
      rcases h with h|h|⟨a,b,c,s,z,he,hsk⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨a,b,c,s,z,he,c_tsk_extend hp hsk⟩)
    split
    · obtain ⟨n,rfl,hn⟩ := hf
      exact ⟨n,rfl,⟨fun h => by_contra (fun hi => notF n (by simp) (fun e => hi (hn.mp e)) h), fun e => hp (hn.mpr e)⟩⟩
    · obtain ⟨n,rfl,hn⟩ := hf; exact ⟨n,rfl,fun e => hp (hn e)⟩
    · obtain ⟨n,rfl,hn,hn'⟩ := hf
      refine ⟨n,rfl,⟨?_,fun e => hk (hn.mpr e)⟩,fun e => notF n (by simp) (hn' e)⟩
      intro h; by_contra hi
      have hh := hd n h (fun e => hi (hn.mp e))
      exact notF n (by simp) hh (hl h)
    · obtain ⟨n,rfl,hn⟩ := hf
      exact ⟨n,rfl,⟨fun h => by_contra (fun hi => notPK n (by simp) (fun e => hi (hn.mp e)) h),fun e => hk (hn.mpr e)⟩⟩
    · rcases hf with ⟨e,ht⟩|⟨e,ht⟩
      · exact .inl ⟨e,c_tsk_extend hp ht⟩
      · exact .inr ⟨e,up _ (by simp) ht⟩
    · trivial
    · exact ⟨hf.1,up _ (by simp) hf.2⟩
    · exact ch _ _ _ rfl hf
    · exact ch _ _ _ rfl hf
    · exact ch _ _ _ rfl hf
    · split at hf
      all_goals first | exact fun t ht => up t ht (hf t ht) | (exfalso; solve_by_elim [rfl])

theorem c_reduce_sign : ∀ (P K : Set String) (σ : Subst), ((∀ t ∈ (mArgs wAxR1).map (Term.subst σ), cClean P K t) → cClean P K (wAxR1.rhs.subst σ)) ∧ ((∀ t ∈ (mArgs wAxR2).map (Term.subst σ), cClean P K t) → cClean P K (wAxR2.rhs.subst σ)) := by
    intro P K σ
    obtain ⟨_,_,hm,_,hs,_,_,hminus⟩ := c_heads P K
    have hhelp : ∀ j z : Term, cClean P K (wMinus (wMult (wSymResp.subst σ) j) z) → cClean P K (wMult (σ ⟨"randS1",.msg⟩) j) := by
      intro j z h
      have hl := (hminus _ _).1 h |>.1
      change cClean P K (wMult (.app ⟨"s",2⟩ _) j) at hl
      obtain ⟨hr,hj⟩ := (hm _ _ _ (by decide)).1 hl
      have ha := (hs _ _).1 hr
      exact c_clean_build P K _ _ (by simpa using And.intro ha hj)
    constructor <;> intro h
    · exact hhelp (σ ⟨"J",.msg⟩) (wMult (wSymSH.subst σ) (wSymK.subst σ)) (h _ List.mem_cons_self)
    · exact hhelp (wSymS.subst σ) (wMult (wSymSH.subst σ) (wSymW.subst σ)) (h _ List.mem_cons_self)

theorem c_platform_setup : ∀ {A B : Term} {P K : Set String} {S S' : List Fact} {ρ : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_PLATFORM_SETUP.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → cState A B P K S ns → ∃ Q L, cState A B Q L S' ns := by
    intro A B P K S S' ρ σ ns h he hv hb hav hstate
    have hr0 : rule_PLATFORM_SETUP ∈ thy.rules := by simp [thy]
    have hr := Theory.mem_allRules_of_mem hr0
    obtain ⟨i,hi⟩ := a_fresh_val σ hv ⟨"sk_ek",.fresh⟩ rfl
    obtain ⟨ps,hps⟩ := m_is_pub σ hv ⟨"PS",.pub⟩ rfl
    obtain ⟨as',has⟩ := m_is_pub σ hv ⟨"AS",.pub⟩ rfl
    have hnorm : aNF ((frFact (.var ⟨"sk_ek",.fresh⟩)).subst σ) = frFact (wF i) := by simp [aNF,Fact.subst,frFact,hi,a_nf_const]
    obtain ⟨hns,hfr,hfr'⟩ := b_resource h hr he hb ⟨_,by simp [rule_PLATFORM_SETUP,frFact],hnorm⟩
    let Q := bGrow P i (wP ps = B)
    let L := bGrow K i (wP ps = B)
    have hiP : i ∉ P := fun hh => (hstate.2.1 i hh).2 hfr
    have hp : P ⊆ Q := fun n hn => b_grow_mem.mpr (.inl hn)
    have hk : K ⊆ L := fun n hn => b_grow_mem.mpr (.inl hn)
    have hl : L ⊆ Q := by
      intro n hn; rcases b_grow_mem.mp hn with hh|hh
      · exact hp (hstate.1 hh)
      · exact b_grow_mem.mpr (.inr hh)
    have hd : ∀ n ∈ L, n ∉ K → n ∉ P := by
      intro n hn hn'; rcases b_grow_mem.mp hn with hh|⟨rfl,_⟩
      · exact (hn' hh).elim
      · exact hiP
    refine ⟨Q,L,c_state_update h hr he hstate hav hp hk hl hd ?_ ?_ (fun _ hf hcl => c_fact_extend hp hk hl hd hf hcl)⟩
    · intro n hn hn'
      rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
      · exact (hn' hh).elim
      · exact ⟨hns,hfr,hfr'⟩
    · have hmem : i ∈ L ↔ wP ps = B := by simp [L,b_grow_mem,show i ∉ K from fun h => hiP (hstate.1 h)]
      have hmem' : i ∈ Q ↔ wP ps = B := by simp [Q,b_grow_mem,hiP]
      intro f hf
      rw [b_fact_plain f σ (b_protocol_plain _ hr0 f hf)]
      simp only [rule_PLATFORM_SETUP,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with e|e|e|e|e|e <;> subst f <;> simp [Fact.subst,cOrdered,hi,hps,has,a_nf_const,c_clean_app,c_const.1,wPK,wA,wF,hmem]
      exact fun hp hi => hp (hmem'.mp hi)

theorem c_issuer_setup : ∀ {A B : Term} {P K : Set String} {S S' : List Fact} {ρ : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_ISSUER_SETUP.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → cState A B P K S ns → ∃ Q L, cState A B Q L S' ns := by
    intro A B P K S S' ρ σ ns h he hv hb hav hstate
    have hr : rule_ISSUER_SETUP ∈ thy.protocol := Theory.mem_allRules_of_mem (by simp [thy])
    obtain ⟨k,p,i,b,I,hk,hp,hi,hbot,hI,hc⟩ := a_setup_concs σ hv
    obtain ⟨hns,hfr,hfr',hki,hpi,hbi⟩ := a_setup_resource h he hv hb hk hp hi hbot
    let Q := bGrow P i (wP I = A)
    have hiP : i ∉ P := fun hh => (hstate.2.1 i hh).2 hfr
    have hPQ : P ⊆ Q := fun n hn => b_grow_mem.mpr (.inl hn)
    have hKQ : K ⊆ Q := fun n hn => hPQ (hstate.1 hn)
    have hd : ∀ n ∈ K, n ∉ K → n ∉ P := fun _ hn hn' => (hn' hn).elim
    refine ⟨Q,K,c_state_update h hr he hstate hav hPQ (fun _ hn => hn) hKQ hd ?_ ?_ (fun _ hf hcl => c_fact_extend hPQ (fun _ hn => hn) hKQ hd hf hcl)⟩
    · intro n hn hno
      rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
      · exact (hno hh).elim
      · exact ⟨hns,hfr,hfr'⟩
    · have hpre := c_pre_state h hr he hstate
      change σ ⟨"isk",.fresh⟩ = _ at hi
      simp [cPre,rule_ISSUER_SETUP,cOrdered,Fact.subst,Multiset.mem_coe,hk,hp,hi,hbot,a_nf_const,c_const.2] at hpre
      have hnot : ∀ t : String, t ∉ P → t ≠ i → t ∉ Q := fun t ht heq hh => (b_grow_mem.mp hh).elim ht (fun h => heq h.1)
      have hck := (c_const.2 Q K k).2 (hnot k hpre.1 hki)
      have hcp := (c_const.2 Q K p).2 (hnot p hpre.2.1 hpi)
      have hcb := (c_const.2 Q K b).2 (hnot b hpre.2.2.2 hbi)
      have hmem : i ∈ Q ↔ wP I = A := by simp [Q,b_grow_mem,hiP]
      intro f hf
      have hh := hc f hf
      simp only [aSetupConcs,List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with e|e|e|e|e|e <;> rw [e]
      · exact ⟨i,rfl,hmem⟩
      · exact ⟨i,rfl,hmem.mpr⟩
      all_goals simp [cOrdered,aKey,wOne,wPack,wPair,wPK,wA,c_clean_app,c_const.1,hck,hcp,hcb,cFresh]

theorem c_fn_reduce : ∀ e ∈ thy.equations, ∀ (P K : Set String) (σ : Subst), (∀ t ∈ (mArgs e).map (Term.subst σ), cClean P K t) → cClean P K (e.rhs.subst σ) := by
    intro e he P K σ h
    obtain ⟨_,_,_,_,_,hp,ha,_⟩ := c_heads P K
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hp _ _).1 (h _ List.mem_cons_self) |>.1
    · exact (hp _ _).1 (h _ List.mem_cons_self) |>.2
    · exact (ha _ _).1 (h _ List.mem_cons_self) |>.1
    · exact c_clean_build P K _ [] (by simp)
    · exact c_reduce_easy P K σ h
    · exact c_clean_build P K _ [] (by simp)
    · exact c_clean_build P K _ [] (by simp)
    · exact (c_reduce_sign P K σ).1 h
    · exact (c_reduce_sign P K σ).2 h
    · exact c_clean_build P K _ [] (by simp)

theorem c_calc_match : ∀ {P K : Set String} {n : String} {p q v w ipk ni : Term}, v = wA "H2" [wPK (wF n),p,q,mFn ⟨"calcU",1⟩ [wMinus (wMult w p) (wMult v q)],ipk,ni] → cClean P K w → cMarked P q → n ∈ K := by
    classical
    intro P K n p q v w ipk ni hv hw hq
    let z := wMinus (wMult w p) (wMult v q)
    by_cases h : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app ⟨"calcU",1⟩ [z]
    · obtain ⟨e,he,τ,ht⟩ := h
      have hr : (mRoot e).name = "calcU" := by
        rw [(m_eq_root e he).1,Term.subst_app'] at ht
        exact congrArg FunctionSymbol.name (Term.app.inj ht).1
      have heq : e = wAxU := by
        simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
        rcases he with h|h|h|h|h|h|h|h|h|h <;> subst e <;> first | rfl | (simp [mRoot] at hr)
      subst e
      have ht' : wMinus (wMult (wSymJW.subst τ) (τ ⟨"P1",.msg⟩)) (wMult (wSymJV.subst τ) (wSymQ.subst τ)) = z := (List.cons.inj (Term.app.inj ht).2).1
      have hargs := (Term.app.inj ht').2
      change [wMult (wSymJW.subst τ) (τ ⟨"P1",.msg⟩),wMult (wSymJV.subst τ) (wSymQ.subst τ)] = [wMult w p,wMult v q] at hargs
      have h1 := (List.cons.inj (Term.app.inj (List.cons.inj hargs).1).2).1
      have h2 := (Term.app.inj (List.cons.inj (List.cons.inj hargs).2).1).2
      change [wSymJV.subst τ,wSymQ.subst τ] = [v,q] at h2
      have hV := (List.cons.inj h2).1
      have hQ := (List.cons.inj (List.cons.inj h2).2).1
      obtain ⟨p',s,hqs,hs⟩ := hq
      have hS : wSymTsk.subst τ = s := (List.cons.inj (List.cons.inj (Term.app.inj (hQ.trans hqs)).2).2).1
      have hpk : wPK (τ ⟨"sk_ek",.msg⟩) = wPK (wF n) := (List.cons.inj (Term.app.inj (hV.trans hv)).2).1
      have hsk := (List.cons.inj (Term.app.inj hpk).2).1
      rw [← h1] at hw
      change cClean P K (wPlus (τ ⟨"uu",.msg⟩) (wMult (wA "H2" [wPK (τ ⟨"sk_ek",.msg⟩),τ ⟨"P1",.msg⟩,wSymQ.subst τ,wSymU.subst τ,wPK (τ ⟨"isk",.msg⟩),τ ⟨"ni",.msg⟩]) (wSymTsk.subst τ))) at hw
      rw [hsk,hS] at hw
      exact c_key_from_response hs hw
    · have hf : mFn ⟨"calcU",1⟩ [z] = .app ⟨"calcU",1⟩ [z] := by unfold mFn; rw [dif_neg h]
      change v = wA "H2" [wPK (wF n),p,q,mFn ⟨"calcU",1⟩ [z],ipk,ni] at hv
      rw [hf] at hv
      have h1 := c_size_arg ⟨"multp",2⟩ [v,q] v (by simp)
      have h2 := c_size_arg ⟨"minus",2⟩ [wMult w p,wMult v q] (wMult v q) (by simp)
      have h3 := c_size_arg ⟨"calcU",1⟩ [z] z (by simp)
      have h4 := c_size_arg ⟨"H2",6⟩ [wPK (wF n),p,q,.app ⟨"calcU",1⟩ [z],ipk,ni] (.app ⟨"calcU",1⟩ [z]) (by simp)
      change sizeOf v < sizeOf (wMult v q) at h1
      change sizeOf (wMult v q) < sizeOf z at h2
      have hh := h1.trans (h2.trans (h3.trans h4))
      change sizeOf v < sizeOf (wA "H2" [wPK (wF n),p,q,.app ⟨"calcU",1⟩ [z],ipk,ni]) at hh
      rw [← hv] at hh
      exact (Nat.lt_irrefl _ hh).elim

abbrev cJoinCheck (v : Var → Term) := wA "H2" [v ⟨"pk_ek",.msg⟩,v ⟨"P1",.msg⟩,v ⟨"Q2",.msg⟩,wCalcU (v ⟨"P1",.msg⟩) (v ⟨"Q2",.msg⟩) (v ⟨"v",.msg⟩) (v ⟨"w",.msg⟩),v ⟨"ipk",.msg⟩,v ⟨"ni",.msg⟩]
def cJoinReduced (τ : Subst) := τ ⟨"v",.msg⟩ = wA "H2" [τ ⟨"pk_ek",.msg⟩,τ ⟨"P1",.msg⟩,τ ⟨"Q2",.msg⟩,mFn ⟨"calcU",1⟩ [wMinus (wMult (τ ⟨"w",.msg⟩) (τ ⟨"P1",.msg⟩)) (wMult (τ ⟨"v",.msg⟩) (τ ⟨"Q2",.msg⟩))],τ ⟨"ipk",.msg⟩,τ ⟨"ni",.msg⟩]
abbrev cSeedVar : Var := ⟨"DAASeed",.fresh⟩

theorem c_fn_safe : ∀ (P K : Set String) (f : FunctionSymbol) (ts : List Term), (∀ t ∈ ts, cClean P K t) → cClean P K (mFn f ts) := by
    classical
    intro P K f ts h
    by_cases hm : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app f ts
    · obtain ⟨e,he,σ,hs⟩ := hm
      rw [m_fn_rewrite e he σ f ts hs]
      rw [(m_eq_root e he).1,Term.subst_app'] at hs
      rw [← (Term.app.inj hs).2] at h
      exact c_fn_reduce e he P K σ h
    · unfold mFn; rw [dif_neg hm]; exact c_clean_build _ _ _ _ h

theorem c_join_reduced : ∀ {acts : List Fact} {ρ : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (rule_ISSUER_JOIN_TWO.subst σ) → σ.valuation thy.sig → aStepCheck acts → cJoinReduced (fun v => mNorm (σ v)) := by
    intro acts ρ σ ha he hv hok
    have hf : wEqFact (wVar "v") (cJoinCheck Term.var) ∈ rule_ISSUER_JOIN_TWO.acts := by simp [rule_ISSUER_JOIN_TWO,Multiset.mem_coe]
    have hn := c_eq_check ha he hv hok hf (by decide +kernel) (by decide +kernel)
    simp only [cJoinCheck,wCalcU,wMinus,wMult,wA,Term.subst_app',Term.subst_var',List.map_cons,List.map_nil,m_norm_app,List.length_cons,List.length_nil] at hn
    rw [m_fn_plain ⟨"multp",2⟩ _ (by decide),m_fn_plain ⟨"multp",2⟩ _ (by decide),m_fn_plain ⟨"minus",2⟩ _ (by decide),m_fn_plain ⟨"H2",6⟩ _ (by decide)] at hn
    exact hn

theorem c_ps_join_two : ∀ {A B : Term} {P K : Set String} {τ : Subst}, bVals τ → cPre A B P K rule_PS_JOIN_TWO τ → cPost A B P K rule_PS_JOIN_TWO τ := by
    intro A B P K τ hv hp
    simp [cPre,cPost,rule_PS_JOIN_TWO,cOrdered,Fact.subst,c_clean_app,b_tag_simp.1,b_tag_simp.2,c_const.1,c_pub hv,Multiset.mem_coe] at hp ⊢
    let s := wA "PRF" [τ ⟨"DAASeed",.msg⟩,τ ⟨"Ki",.msg⟩,τ ⟨"cnt",.msg⟩]
    have h := hp.2.2
    have hb := hp.1.2.1
    have hd : cClean P K (wMult s (τ ⟨"B",.msg⟩)) := by
      have hpr : cPrf s := ⟨_,_,_,rfl⟩
      exact (c_clean_app P K ⟨"multp",2⟩ _).2 (.inl ⟨.inr (.inr hpr),hb⟩)
    refine ⟨⟨hp.1.1,hb,hp.1.2.2,?_⟩,?_⟩
    · simpa [s,wA,wMult,c_clean_app] using hd
    · rcases h with ⟨_,hs⟩|⟨hs,_⟩
      · exact .inr ⟨_,_,_,s,_,rfl,hs⟩
      · exact .inl hs

theorem c_md_safe : ∀ {A B : Term} {P K : Set String} {r : Rule} {σ : Subst}, r ∈ MD.MDRules thy.sig → bVals (fun v => mNorm (σ v)) → cPre A B P K r (fun v => mNorm (σ v)) → ∀ f ∈ r.concs, cOrdered A B P K (aNF (f.subst σ)) := by
    intro A B P K r σ hr hv hp f hf
    simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
    rcases hr with (((rfl|rfl|rfl|rfl))|⟨g,hg,rfl⟩)
    · simp [MD.out] at hf; subst f
      exact hp ⟨⟨"Out",false,1⟩,[MD.x 0]⟩ (by simp [MD.out])
    · simp [MD.inn] at hf; subst f
      exact hp (kFact (MD.x 0)) (by simp [MD.inn])
    · simp [MD.fresh] at hf; subst f
      exact hp (frFact (MD.x 0 .fresh)) (by simp [MD.fresh])
    · simp [MD.pub] at hf; subst f
      intro t ht
      have ht' : t = mNorm (σ ⟨"x.0",.pub⟩) := List.mem_singleton.mp ht
      rw [ht']; exact c_pub hv _
    · simp [MD.fn] at hf; subst f
      have hFn : cClean P K (mNorm (.app g ((MD.args g.arity).map (Term.subst σ)))) := by
        rw [m_norm_app]
        apply c_fn_safe
        intro a ha
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        have h := hp (kFact u) (by simpa only [MD.fn,Multiset.mem_coe] using List.mem_map_of_mem (f := kFact) hu)
        have hh := h (u.subst (fun v => mNorm (σ v))) (by simp [Fact.subst,kFact])
        simp only [MD.args,List.mem_map] at hu
        obtain ⟨j,_,rfl⟩ := hu
        exact hh
      intro t ht
      simp [aNF,Fact.subst,kFact] at ht
      subst t
      exact hFn

theorem c_join_two_post : ∀ {A B : Term} {P K : Set String} {τ : Subst}, (τ aIssuerVar ≠ A ∨ τ bPSVar ≠ B) → cJoinReduced τ → bVals τ → cPre A B P K rule_ISSUER_JOIN_TWO τ → cPost A B P K rule_ISSUER_JOIN_TWO τ := by
    intro A B P K τ hRun hEq hv hp
    simp [cPre,cPost,rule_ISSUER_JOIN_TWO,cOrdered,Fact.subst,c_clean_app,c_const.1,c_pub hv,Multiset.mem_coe] at hp ⊢
    obtain ⟨n,hk,hkn⟩ := hp.2.2.2.2.2.2
    obtain ⟨i,his,hii⟩ := hp.2.2.2.1
    have hcre := hp.2.2.1
    have hP1 := hp.2.2.2.2.2.1.2
    have hq := hp.1.1
    have hw := hp.1.2.2.1
    let rr := τ ⟨"creRandom",.fresh⟩
    let pp := τ ⟨"P1",.msg⟩
    let kk := τ ⟨"isk",.msg⟩
    let qq := τ ⟨"Q2",.msg⟩
    have hc : cClean P K (wMult rr pp) := c_clean_build _ _ _ _ (by simpa using And.intro hcre hP1)
    have hb : cClean P K (wMult kk (wMult rr pp)) := by
      exact (c_clean_app P K ⟨"multp",2⟩ _).2 (.inl ⟨.inr (.inl ⟨i,his⟩),hc⟩)
    have hpkey : cClean P K (τ ⟨"pk_ek",.msg⟩) := by rw [hk]; simp [wPK,wA,c_clean_app]
    have htail : cClean P K (wMult (wMult rr kk) qq) ∨ cTail P K (wMult (wMult rr kk) qq) := by
      by_cases hi : τ aIssuerVar = A
      · have hs : τ bPSVar ≠ B := hRun.resolve_left (not_not_intro hi)
        right; right
        refine ⟨i,rr,qq,by dsimp [kk]; rw [his],?_⟩
        intro hm
        unfold cJoinReduced at hEq
        rw [hk] at hEq
        exact hs (hkn.mp (c_calc_match hEq hw hm))
      · have hck : cClean P K kk := by dsimp [kk]; rw [his]; exact (c_const.2 P K i).2 (fun h => hi (hii.mp h))
        have hh : cClean P K (wMult rr kk) := c_clean_build _ _ _ _ (by simpa using And.intro hcre hck)
        exact .inl (c_clean_build _ _ _ _ (by simpa using And.intro hh hq))
    have hC := (c_heads P K).2.2.2.1 _ _ |>.2 ⟨hb,htail⟩
    have hh := And.intro (And.intro hc (And.intro hb hC)) hpkey
    simpa [rr,pp,kk,qq,wMult,wPlus,wA,c_clean_app] using hh

theorem c_fr_pairs : ∀ {S S' : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term} {n : String} {g₁ g₂ : Fact}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (r.subst σ) → aFrBound S ns → g₁ ≠ g₂ → g₁ ∈ r.prems → g₂ ∈ r.prems → aNF (g₁.subst σ) = frFact (wF n) → aNF (g₂.subst σ) = frFact (wF n) → False := by
    classical
    intro S S' ρ r σ ns n g₁ g₂ h he hb hne h₁ h₂ hn₁ hn₂
    let x := frFact (wF n)
    have H : ∀ f ∈ ρ.prems, aNF f = x → f = x := by
      intro f hf hx
      have hname : f.symbol.name = "Fr" := congrArg (fun z : Fact => z.symbol.name) hx
      obtain ⟨j,rfl⟩ := hb.1 f (h.mem_prem hf) hname
      rwa [a_nf_fr] at hx
    have hcount : (lfacts ρ.prems).count x = (ρ.prems.map aNF).count x := by
      conv_lhs => rw [← Multiset.map_id (lfacts ρ.prems),Multiset.count_map]
      rw [Multiset.count_map,lfacts,Multiset.filter_filter]
      congr 1
      apply Multiset.filter_congr
      intro f hf
      constructor
      · rintro ⟨e,_⟩; change x = f at e; subst f; exact (a_nf_fr n).symm
      · intro hs; have hfx : f = x := H f hf hs.symm; subst f; exact ⟨rfl,rfl⟩
    have hcount' : 2 ≤ (ρ.prems.map aNF).count x := by
      rw [a_nf_multiset he.2.1,Rule.subst_prems,Multiset.map_map,Multiset.count_map]
      have ht : g₁ ::ₘ g₂ ::ₘ (r.prems.erase g₁ |>.erase g₂) = r.prems := by
        rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne hne.symm).2 h₂),Multiset.cons_erase h₁]
      rw [← ht]
      let p := fun g => x = (aNF ∘ Fact.subst σ) g
      change 2 ≤ (Multiset.filter p _).card
      rw [Multiset.filter_cons_of_pos (p := p) _ hn₁.symm, Multiset.filter_cons_of_pos (p := p) _ hn₂.symm,Multiset.card_cons,Multiset.card_cons]
      omega
    have hlin : lfacts ρ.prems ≤ (S : Multiset Fact) := by obtain ⟨_,_,_,_,_,_,hl,_⟩ := h; exact hl
    have hle := Multiset.count_le_of_le x hlin
    have hb' : (S : Multiset Fact).count x ≤ 1 := (hb.2 n).trans (by split <;> omega)
    omega

theorem c_tsk_sign : ∀ {A B : Term} {P K : Set String} {τ : Subst}, bVals τ → cPre A B P K rule_PS_SIGN_ONE τ → cPost A B P K rule_PS_SIGN_ONE τ := by
    intro A B P K τ hv hp
    have hpub := c_pub (P := P) (K := K) hv
    have hft : ∀ s t : String, τ ⟨s,.fresh⟩ ≠ (.const (.pub t) : Term) := by
      intro s t; obtain ⟨n,hn⟩ := hv.2 ⟨s,.fresh⟩ rfl; simp [hn,wF]
    simp [cPre,cPost,rule_PS_SIGN_ONE,cOrdered,Fact.subst,c_clean_app,b_tag_simp.1,c_const.1,hpub,hft,Multiset.mem_coe] at hp ⊢
    have hpr : cPrf (.app ⟨"PRF",3⟩ [τ ⟨"DAASeed",.msg⟩,τ ⟨"Ki",.msg⟩,τ ⟨"cnt",.msg⟩]) := ⟨_,_,_,rfl⟩
    simp only [hpr,or_true,true_or,true_and,or_false]
    tauto

theorem c_commit_row : ∀ {A B : Term} {P K : Set String} {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aStepCheck acts → cPre A B P K r (fun v => mNorm (σ v)) → bNoCommit A B [acts] := by
    intro A B P K acts ρ r σ ha hr he hv hok hp row hrow f hf hn ⟨t,ht⟩
    have hrow' := List.mem_singleton.mp hrow
    subst row
    obtain ⟨rfl,_,_,_,_⟩ := a_commit_row ha hr he hv f hf hn
    obtain ⟨g,hg,hh⟩ := (a_acts_mem ha he).1 f hf
    have hgname : g.symbol.name = "Commit" := (congrArg (fun f : Fact => f.symbol.name) hh).symm.trans hn
    have heq : g = aCommitTemplate := by
      simp only [rule_AS_JOIN_FOUR,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with e|e|e|e|e|e|e <;> subst g <;> first | rfl | (change _ = _ at hgname; simp at hgname)
    rw [hh,heq] at ht
    change [mNorm (σ aIssuerVar),mNorm (σ bPSVar),_] = [A,B,t] at ht
    exact c_commit_reject ha he hv hok hp (List.cons.inj ht).1 (List.cons.inj (List.cons.inj ht).2).1

theorem c_label_eq : ∀ {tag : String} {p : Dom thy.sig .msg} {g : Fact}, cLabel tag (mNorm p.1) g → g.symbol = ⟨tag,false,1⟩ → (∃ f, Fact.EqE thy.equations thy.sig f g ∧ ∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig) → Fact.EqE thy.equations thy.sig (wOne tag p.1) g := by
    intro tag p g h hg ⟨f,he,ht⟩
    have hsym := he.1.trans hg
    have hm := congrArg TamarinLib.Fact.args (a_nf_eq he)
    have hmap : f.args.map mNorm = [mNorm p.1] := hm.trans h.2
    obtain ⟨p',l,hl,hp,hz⟩ := List.map_eq_cons_iff.mp hmap
    have hnil : l = [] := List.map_eq_nil_iff.mp hz
    have hargs : f.args = [p'] := by rw [hl,hnil]
    let pd : Dom thy.sig .msg := ⟨p',ht p' (by rw [hargs]; simp)⟩
    have heq := (b_norm_dom p).trans ((EqE.of_eq hp.symm).trans (b_norm_dom pd).symm)
    refine Fact.EqE.trans ⟨hsym.symm,?_⟩ he
    rw [hargs]; exact .cons heq .nil

theorem c_pre_except : ∀ {A B : Term} {P K Q : Set String} {S S' : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term} {seed : Fact} {n : String}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → aFrBound S ns → cState A B P K S ns → aAvailable S ns → seed ∈ r.prems → aNF (seed.subst σ) = frFact (wF n) → frFact (wF n) ∈ S → P ⊆ Q → (∀ j ∈ Q, j ∉ P → j = n) → ∀ f ∈ r.prems, f = seed ∨ cOrdered A B Q K (f.subst (fun v => mNorm (σ v))) := by
    classical
    intro A B P K Q S S' ρ r σ ns seed n h hr he hb hs hav hseed hnf hfr hPQ hd f hf
    by_cases hfe : f = seed
    · exact .inl hfe
    right
    obtain ⟨g,_,hg,hgn⟩ := a_prem h he f hf
    have hcl := hs.2.2 g hg
    have hneq : g ≠ frFact (wF n) := by
      rintro rfl
      exact c_fr_pairs h he hb hfe hf hseed (hgn.symm.trans (a_nf_fr n)) hnf
    have hl : ∀ j ∈ Q, j ∉ P → ∀ t ∈ (aNF g).args, mClean j t := by
      intro j hj hj'; rw [hd j hj hj']; exact hav n (.inr hfr) g hg hneq
    have h' := c_fact_extend hPQ (fun _ hn => hn) (fun _ hn => hPQ (hs.1 hn)) (fun _ h hn => (hn h).elim) hcl hl
    rwa [hgn,b_fact_plain f σ ((m_rules_ok r hr).2.2.1 f hf)] at h'

theorem c_reveal_audit : ∀ r ∈ thy.protocol, ∀ f ∈ r.acts, (f.symbol.name = "IssuerKeyReveal" ∨ f.symbol.name = "RevealEK" ∨ f.symbol.name = "RevealTsk") → f.symbol = ⟨f.symbol.name,false,1⟩ := by
    intro r hr
    rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨s,hs,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel
    · decide
    · decide
    · decide
    · decide
    · simp [MD.fn]

theorem c_reveal_symbol : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ row ∈ tr, ∀ g ∈ row, (g.symbol.name = "IssuerKeyReveal" ∨ g.symbol.name = "RevealEK" ∨ g.symbol.name = "RevealTsk") → g.symbol = ⟨g.symbol.name,false,1⟩ := by
    intro S tr ns h
    induction h with
    | nil => simp
    | @step S tr ns ρ S' acts h hst ha hnf ih
    | @fresh S tr ns ρ S' acts x h hst ha hfx hns ih =>
      intro row hrow g hg htag
      rcases List.mem_append.mp hrow with hm|hm
      · exact ih row hm g hg htag
      have hrow' := List.mem_singleton.mp hm
      subst row
      rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,hz,_,_⟩
      · obtain ⟨f,hf,hn⟩ := (a_acts_mem ha he).1 g hg
        have hs := congrArg TamarinLib.Fact.symbol hn
        change g.symbol = f.symbol at hs
        rw [hs] at htag ⊢
        exact c_reveal_audit r hr f hf htag
      · have hz' := (Multiset.coe_eq_zero acts).mp (ha.symm.trans hz)
        subst acts; simp at hg

def cBasic : Prop := ∀ {A B : Term} {P K : Set String} {r : Rule} {τ : Subst}, r ∈ thy.rules → r ≠ rule_ISSUER_SETUP → r ≠ rule_PLATFORM_SETUP → r ≠ rule_PS_JOIN_ONE → r ≠ rule_ISSUER_JOIN_TWO → r ≠ rule_PS_SIGN_ONE → (r = rule_ISSUER_KEY_REVEAL → τ aIssuerVar ≠ A) → (r = rule_PLATFORM_CORRUPT → τ bPSVar ≠ B) → (r = rule_REVEAL_TSK → τ bPSVar ≠ B) → bVals τ → cPre A B P K r τ → cPost A B P K r τ

def cSeedPost : Prop := ∀ {A B : Term} {P K : Set String} {τ : Subst} {n : String}, bVals τ → τ cSeedVar = wF n → (n ∈ P ↔ τ bPSVar = B) → (∀ f ∈ rule_PS_JOIN_ONE.prems, f = frFact (.var cSeedVar) ∨ cOrdered A B P K (f.subst τ)) → cPost A B P K rule_PS_JOIN_ONE τ

theorem c_ps_one_step : cSeedPost → ∀ {A B : Term} {P K : Set String} {S S' : List Fact} {ρ : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_PS_JOIN_ONE.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → cState A B P K S ns → ∃ Q L, cState A B Q L S' ns := by
    intro core A B P K S S' ρ σ ns h he hv hb hav hs
    have hr0 : rule_PS_JOIN_ONE ∈ thy.rules := by simp [thy]
    have hr := Theory.mem_allRules_of_mem hr0
    obtain ⟨n,hn⟩ := a_fresh_val σ hv cSeedVar rfl
    let τ : Subst := fun v => mNorm (σ v)
    have hτ : τ cSeedVar = wF n := by simp [τ,hn,a_nf_const]
    let seed := frFact (.var cSeedVar)
    have hseed : seed ∈ rule_PS_JOIN_ONE.prems := by simp [seed,rule_PS_JOIN_ONE,frFact,Multiset.mem_coe]
    have hnf : aNF (seed.subst σ) = frFact (wF n) := by simp [seed,frFact,Fact.subst,aNF,hn,a_nf_const]
    obtain ⟨hns,hfr,hfr'⟩ := b_resource h hr he hb ⟨seed,hseed,hnf⟩
    let Q := bGrow P n (τ bPSVar = B)
    have hnP : n ∉ P := fun h => (hs.2.1 n h).2 hfr
    have hPQ : P ⊆ Q := fun _ h => b_grow_mem.mpr (.inl h)
    have hKQ : K ⊆ Q := fun _ h => hPQ (hs.1 h)
    have hd : ∀ n ∈ K, n ∉ K → n ∉ P := fun _ h h' => (h' h).elim
    have hnew : ∀ j ∈ Q, j ∉ P → j = n := by
      intro j hj hj'; exact (b_grow_mem.mp hj).elim (fun ho => (hj' ho).elim) And.left
    have hpre := c_pre_except h hr he hb hs hav hseed hnf hfr hPQ hnew
    have hmem : n ∈ Q ↔ τ bPSVar = B := by simp [Q,b_grow_mem,hnP]
    have hc := core (A := A) (B := B) (P := Q) (K := K) (b_norm_vals σ hv) hτ hmem hpre
    refine ⟨Q,K,c_state_update h hr he hs hav hPQ (fun _ h => h) hKQ hd ?_ ?_ (fun _ hf hcl => c_fact_extend hPQ (fun _ h => h) hKQ hd hf hcl)⟩
    · intro j hj hj'; have e := hnew j hj hj'; subst j; exact ⟨hns,hfr,hfr'⟩
    · intro f hf; rw [b_fact_plain f σ (b_protocol_plain _ hr0 f hf)]; exact hc f hf

theorem c_step : cBasic → cSeedPost → ∀ {A B : Term} {P K : Set String} {S S' acts : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → cState A B P K S ns → cNoSource A B [acts] → aStepCheck acts → ∃ Q L, cState A B Q L S' ns := by
    classical
    intro basic seed A B P K S S' acts ρ r σ ns h ha hr he hv hb hav hstate hn hok
    by_cases hIS : r = rule_ISSUER_SETUP
    · subst r; exact c_issuer_setup h he hv hb hav hstate
    by_cases hPS : r = rule_PLATFORM_SETUP
    · subst r; exact c_platform_setup h he hv hb hav hstate
    by_cases hPJ : r = rule_PS_JOIN_ONE
    · subst r; exact c_ps_one_step seed h he hv hb hav hstate
    obtain ⟨hIR,hPR,hTR,hRun⟩ := c_label_steps ha he hn
    have hp := c_pre_state h hr he hstate
    have hvals := b_norm_vals σ hv
    refine ⟨P,K,c_state_update h hr he hstate hav (fun _ hn => hn) (fun _ hn => hn) hstate.1 (fun _ h h' => (h' h).elim) (fun _ h h' => (h' h).elim) ?_ (fun _ h _ => h)⟩
    intro f hf
    rcases hr with hr0 | hrM
    · rw [b_fact_plain f σ (b_protocol_plain r hr0 f hf)]
      by_cases hIJ : r = rule_ISSUER_JOIN_TWO
      · subst r; exact c_join_two_post (hRun rfl) (c_join_reduced ha he hv hok) hvals hp f hf
      by_cases hS : r = rule_PS_SIGN_ONE
      · subst r; exact c_tsk_sign hvals hp f hf
      exact basic hr0 hIS hPS hPJ hIJ hS hIR hPR hTR hvals hp f hf
    · exact c_md_safe hrM hvals hp f hf

theorem c_ps_one_post : cSeedPost := by
    set_option maxHeartbeats 3000000 in
     intro A B P K τ n hv hn hmem hp
     have hpub := c_pub (P := P) (K := K) hv
     have hp' := hp
     simp [rule_PS_JOIN_ONE,Multiset.mem_coe,frFact,cSeedVar,bPSVar,Fact.subst,cOrdered,c_clean_app,b_tag_simp.2,c_const.1,hpub] at hp'
     let P1 := τ ⟨"P1",.msg⟩
     let S := wA "PRF" [τ cSeedVar,τ ⟨"Ki",.msg⟩,τ ⟨"cnt",.fresh⟩]
     let Q := wMult P1 S
     let pk := wPK (τ ⟨"sk_ek",.msg⟩)
     let V := wA "H2" [pk,P1,Q,wA "U" [τ ⟨"u",.fresh⟩,P1],τ ⟨"ipk",.msg⟩,τ ⟨"ni",.msg⟩]
     let W := wPlus (τ ⟨"u",.fresh⟩) (wMult V S)
     have hu := hp'.2.2.2.2.2.2
     have hP1 := hp'.2.2.2.2.2.1
     have hcnt := hp'.2.1
     have hKi := hp'.2.2.1
     have hk := hp'.2.2.2.1
     have hipk := hp'.2.2.2.2.1
     have hkm := hp'.1.1
     have hni := hp'.1.2
     have hPk : cClean P K pk := by simp [pk,wPK,wA,c_clean_app]
     have hPRF : cPrf S := ⟨_,_,_,rfl⟩
     have hQ : cClean P K Q := (c_clean_app P K ⟨"multp",2⟩ _).2 (Or.inr ⟨hP1.2,hP1.1,hPRF⟩)
     have hIP : cClean P K (τ ⟨"ipk",.msg⟩) := by obtain ⟨j,hj,_⟩ := hipk; rw [hj]; simp [wPK,wA,c_clean_app]
     have hU : cClean P K (wA "U" [τ ⟨"u",.fresh⟩,P1]) := c_clean_build _ _ _ _ (by simpa using And.intro hu hP1.2)
     have hV : cClean P K V := c_clean_build _ _ _ _ (by simpa [V] using And.intro hPk ⟨hP1.2,hQ,hU,hIP,hni⟩)
     have hS : τ bPSVar ≠ B → cClean P K S := by
       intro h; exact c_clean_build _ _ _ _ (by simpa [S,hn] using And.intro ((c_const.2 P K n).2 (fun hn => h (hmem.mp hn))) ⟨hKi,hcnt⟩)
     have hW : cClean P K W := by
       apply (c_heads P K).2.2.2.1 _ _ |>.2
       refine ⟨hu,?_⟩
       by_cases h : τ bPSVar = B
       · obtain ⟨j,hj,hj'⟩ := hk
         have hpk : pk = wPK (wF j) := congrArg wPK hj
         exact Or.inr (Or.inl ⟨j,hj'.1.mpr h,_,_,_,_,_,S,by dsimp [V]; rw [hpk]⟩)
       · exact Or.inl (c_clean_build _ _ _ _ (by simpa using And.intro hV (hS h)))
     intro f hf
     simp only [rule_PS_JOIN_ONE,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
     rcases hf with e|e|e|e <;> subst f
     · let data := wPack [wP "PS_RESP_OUT",Q,V,W] (wA "MAC" [wPack [wP "gamma",P1,Q,V] W,τ ⟨"km",.msg⟩])
       change cClean P K (τ bPSVar) ∧ cClean P K (τ ⟨"AS",.pub⟩) ∧ cClean P K data ∧ (τ bPSVar ≠ B ∨ ¬ bTag "cre" data ∨ cCred P data)
       refine ⟨hpub _,hpub _,?_,Or.inr (Or.inl ?_)⟩
       · simp only [data,wPack,List.foldr_cons,List.foldr_nil,(c_heads P K).2.2.2.2.2.1]
         refine ⟨c_const.1 P K _,hQ,hV,hW,c_clean_build _ _ _ _ ?_⟩
         simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,wPack,List.foldr_cons,List.foldr_nil,(c_heads P K).2.2.2.2.2.1]
         exact ⟨⟨c_const.1 P K _,hP1.2,hQ,hV,hW⟩,hkm⟩
       · simp [data,wPack,wPair,wA,b_tag_simp.1]
     · trivial
     · change ∀ t ∈ [τ bPSVar,τ ⟨"cnt",.fresh⟩], cClean P K t
       simpa only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true] using And.intro (hpub "PS") hcnt
     · change (τ bPSVar = B ∧ cTsk P S) ∨ (τ bPSVar ≠ B ∧ cClean P K S)
       by_cases h : τ bPSVar = B
       · exact Or.inl ⟨h,n,hmem.mpr h,τ ⟨"Ki",.msg⟩,τ ⟨"cnt",.fresh⟩,by simp only [S,hn]⟩
       · exact Or.inr ⟨h,hS h⟩

theorem c_run_safe : cBasic → cSeedPost → ∀ {A B : Term} {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → (∀ acts ∈ tr, aStepCheck acts) → cNoSource A B tr → aFrBound S ns ∧ aAvailable S ns ∧ (∃ P K, cState A B P K S ns) ∧ bNoCommit A B tr := by
    intro basic seed A B S tr ns h
    induction h with
    | nil =>
      intro _ _
      refine ⟨by simp [aFrBound],by simp [aAvailable],⟨∅,∅,?_⟩,by simp [bNoCommit]⟩
      simp [cState]
    | @step S tr ns ρ S' acts h hst hacts hnf ih =>
      intro hok hn
      have hpre : ∀ row ∈ tr, row ∈ tr ++ [acts] := fun row hr => List.mem_append_left _ hr
      have hlast : ∀ row ∈ [acts], row ∈ tr ++ [acts] := fun row hr => List.mem_append_right _ hr
      obtain ⟨hb,hav,⟨P,K,hs⟩,hc⟩ := ih (fun row hr => hok row (hpre row hr)) (fun row hr => hn row (hpre row hr))
      rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hS,hf⟩
      · refine ⟨a_fr_decreases hst hr he hb, a_avail_preservation hst hr he hv hb hav, c_step basic seed hst hacts hr he hv hb hav hs (fun row hm => hn row (hlast row hm)) (hok acts (by simp)), ?_⟩
        intro row hrow
        rcases List.mem_append.mp hrow with ho|hn'
        · exact hc row ho
        · exact c_commit_row hacts hr he hv (hok acts (by simp)) (c_pre_state hst hr he hs) row hn'
      · exact (hnf _ hf).elim
    | @fresh S tr ns ρ S' acts x h hst hacts hfx hns ih =>
      intro hok hn
      have hpre : ∀ row ∈ tr, row ∈ tr ++ [acts] := fun row hr => List.mem_append_left _ hr
      obtain ⟨hb,hav,⟨P,K,hs⟩,hc⟩ := ih (fun row hr => hok row (hpre row hr)) (fun row hr => hn row (hpre row hr))
      rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hS,hNew⟩
      · exact (hst.not_newFresh (a_no_fr_concs hr σ he) _ hfx).elim
      · have hx : x = wF n := by
          rw [newFresh_iff] at hfx hNew
          have hh := Multiset.singleton_inj.mp (hfx.symm.trans hNew)
          simpa [frFact] using hh
        subst x
        obtain ⟨hb',hav'⟩ := c_fresh_base hS hns hb hav
        refine ⟨hb',hav',⟨P,K,c_fresh hS hns hs⟩,?_⟩
        have hz : acts = [] := (Multiset.coe_eq_zero acts).mp (hacts.symm.trans ha)
        subst acts
        intro row hrow f hf
        rcases List.mem_append.mp hrow with ho|hn'
        · exact hc row ho f hf
        · rw [List.mem_singleton.mp hn'] at hf; simp at hf

theorem c_honest_labels : ∀ {S tr ns} {A B : Term}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ row ∈ tr, ∀ f ∈ row, f.symbol.name = "Commit" → (∃ t, (aNF f).args = [A,B,t]) → (∃ g ∈ row, g.symbol = ⟨"Honest",false,1⟩ ∧ cLabel "Honest" A g) ∧ (∃ g ∈ row, g.symbol = ⟨"Honest",false,1⟩ ∧ cLabel "Honest" B g) := by
    intro S tr ns A B h
    induction h with
    | nil => simp
    | @step S tr ns ρ S' acts h hst ha hnf ih
    | @fresh S tr ns ρ S' acts x h hst ha hfx hns ih =>
      intro row hrow f hf hn ht
      rcases List.mem_append.mp hrow with hm|hm
      · exact ih row hm f hf hn ht
      have hrow' := List.mem_singleton.mp hm
      subst row
      rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,hz,_,_⟩
      · obtain ⟨rfl,_,_,_,_⟩ := a_commit_row ha hr he hv f hf hn
        obtain ⟨g,hg,hh⟩ := (a_acts_mem ha he).1 f hf
        have hgname : g.symbol.name = "Commit" := (congrArg (fun f : Fact => f.symbol.name) hh).symm.trans hn
        have heq : g = aCommitTemplate := by
          simp only [rule_AS_JOIN_FOUR,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
          rcases hg with e|e|e|e|e|e|e <;> subst g <;> first | rfl | (change _ = _ at hgname; simp at hgname)
        obtain ⟨t,ht⟩ := ht
        rw [hh,heq] at ht
        change [mNorm (σ aIssuerVar),mNorm (σ bPSVar),_] = [A,B,t] at ht
        have hhelp : ∀ p v, wOne "Honest" (.var v) ∈ rule_AS_JOIN_FOUR.acts → mNorm (σ v) = p → ∃ g ∈ acts, g.symbol = ⟨"Honest",false,1⟩ ∧ cLabel "Honest" p g := by
          intro p v hv' hv''
          obtain ⟨g,hg,heq'⟩ := (a_acts_mem ha he).2 _ hv'
          have hs : g.symbol = ⟨"Honest",false,1⟩ := heq'.1.symm
          refine ⟨g,hg,hs,congrArg FactSymbol.name hs,?_⟩
          rw [← a_nf_eq heq']
          exact congrArg (fun x => [x]) hv''
        exact ⟨hhelp A aIssuerVar (by simp [rule_AS_JOIN_FOUR,aIssuerVar,Multiset.mem_coe]) (List.cons.inj ht).1,hhelp B bPSVar (by simp [rule_AS_JOIN_FOUR,bPSVar,Multiset.mem_coe]) (List.cons.inj (List.cons.inj ht).2).1⟩
      · have hz' := (Multiset.coe_eq_zero acts).mp (ha.symm.trans hz)
        subst acts; simp at hf

def nLock (N : Term) (P K : Set String) (p k : Term) : Prop := bTag "creI" p ∧ ∃ n ∈ P, k = wPK (wF n) ∧ (n ∈ K ∨ p ≠ N)

def nPass (B N src t : Term) : Prop := ∃ a b c d, t = wPair (wP "cre") (wPack [a,b,c] d) ∧ (src ≠ B ∨ wPair (wP "creI") (wPack [a,b] c) ≠ N)

noncomputable def nClean (N : Term) (P K : Set String) : Term → Prop := Term.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop × List Prop)
  (fun c => ∀ n ∈ P, c ≠ .fresh n) (fun _ => True)
  (fun f ts ih => if f.name = "pk" then True else match ts, ih.2 with
    | [a,b], [ca,cb] => if f.name = "multp" then ca else (f.name = "aenc" ∧ nLock N P K a b) ∨ (ca ∧ cb)
    | _, _ => ih.1)
  (True, []) (fun _ _ h ih => (h ∧ ih.1,h :: ih.2))

def nFact (A B N : Term) (P K : Set String) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "F_IssuerSK", [i,k] => ∃ n, k = wF n ∧ (n ∈ P ↔ i = A)
  | "F_IssuerPK", [i,k] => ∃ n, k = wPK (wF n) ∧ (i = A → n ∈ P)
  | "F_PSEk", [i,k] => ∃ n, k = wF n ∧ n ∈ P ∧ (n ∈ K ↔ i ≠ B)
  | "F_PSPkEk", [i,k] => ∃ n, k = wPK (wF n) ∧ n ∈ P ∧ (n ∈ K ↔ i ≠ B)
  | "F_ASCre", _ => True
  | "Out_S", [src, dst, t] | "Sec", [src, dst, t] | "In_S", [src, dst, t] =>
      nPass B N src t ∨ (nClean N P K src ∧ nClean N P K dst ∧ nClean N P K t)
  | _, args => ∀ t ∈ args, nClean N P K t

def nState (A B N : Term) (P K : Set String) (S : List Fact) (ns : List Term) : Prop :=
  (∀ n ∈ P, wF n ∈ ns ∧ frFact (wF n) ∉ S) ∧ ∀ f ∈ S, nFact A B N P K (aNF f)
def nPre (A B N : Term) (P K : Set String) (r : Rule) (τ : Subst) := ∀ f ∈ r.prems, nFact A B N P K (f.subst τ)
def nPost (A B N : Term) (P K : Set String) (r : Rule) (τ : Subst) := ∀ f ∈ r.concs, nFact A B N P K (f.subst τ)
def nNoSource (A B N : Term) (tr : List (List Fact)) : Prop := ∀ row ∈ tr, ∀ f ∈ row,
  ¬ (f.symbol.name = "IssuerKeyReveal" ∨ f.symbol.name = "RevealEK" ∨ (aNF f = anonThree "Running" B A N))
def nNoCommit (A B N : Term) (tr : List (List Fact)) : Prop := ∀ row ∈ tr, ∀ f ∈ row, aNF f ≠ anonThree "Commit" A B N
abbrev nPayload (τ : Subst) : Term := (bRunningTemplate τ).args[2]!

theorem n_pass_tag : ∀ {B N src t}, nPass B N src t → bTag "cre" t := by
  rintro B N src t ⟨a,b,c,d,rfl,h⟩; exact ⟨_,rfl⟩

theorem n_const : (∀ (N : Term) (P K : Set String) s, nClean N P K (wP s)) ∧ (∀ (N : Term) (P K : Set String) s, nClean N P K (wF s) ↔ s ∉ P) := by
  constructor
  · intro N P K s; change ∀ n ∈ P, Const.pub s ≠ .fresh n; simp
  · intro N P K s; change (∀ n ∈ P, Const.fresh s ≠ .fresh n) ↔ s ∉ P
    constructor
    · exact fun h hs => h s hs rfl
    · intro h n hn he; cases he; exact h hn

theorem n_pre : ∀ {A B N P K S S' ρ r σ ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → nState A B N P K S ns → nPre A B N P K r (fun v => mNorm (σ v)) := by
  intro A B N P K S S' ρ r σ ns hs hr he hi f hf
  obtain ⟨p,_,hm,hh⟩ := a_prem hs he f hf
  rw [← b_fact_plain f σ ((m_rules_ok r hr).2.2.1 f hf), ← hh]
  exact hi.2 p hm

theorem n_clean_app : ∀ (N : Term) (P K : Set String) (f : FunctionSymbol) (ts : List Term), nClean N P K (.app f ts) ↔ (if f.name = "pk" then True else match ts with | [a,b] => if f.name = "multp" then nClean N P K a else (f.name = "aenc" ∧ nLock N P K a b) ∨ (nClean N P K a ∧ nClean N P K b) | _ => ∀ t ∈ ts, nClean N P K t) := by
  intro N P K f ts
  let R := Term.rec_1 (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop × List Prop) (fun c => ∀ n ∈ P, c ≠ .fresh n) (fun _ => True) (fun f ts ih => if f.name = "pk" then True else match ts, ih.2 with | [a,b], [ca,cb] => if f.name = "multp" then ca else (f.name = "aenc" ∧ nLock N P K a b) ∨ (ca ∧ cb) | _, _ => ih.1) (True, []) (fun _ _ h ih => (h ∧ ih.1,h :: ih.2))
  have hfold : ∀ xs : List Term, (R xs).1 ↔ ∀ t ∈ xs, nClean N P K t := by
    intro xs; induction xs with
    | nil => change True ↔ _; simp
    | cons x xs ih => change (nClean N P K x ∧ (R xs).1) ↔ _; rw [ih]; simp
  by_cases hp : f.name = "pk"
  · unfold nClean; change (if f.name = "pk" then True else _) ↔ _; simp [hp]
  · cases ts with
    | nil => change (if f.name = "pk" then True else True) ↔ _; simp [hp]
    | cons a ts =>
      cases ts with
      | nil => change (if f.name = "pk" then True else nClean N P K a ∧ True) ↔ _; simp [hp]
      | cons b ts =>
        cases ts with
        | nil => rfl
        | cons c ts =>
          change (if f.name = "pk" then True else (R (a::b::c::ts)).1) ↔ (if f.name = "pk" then True else ∀ t ∈ a::b::c::ts, nClean N P K t)
          rw [if_neg hp, if_neg hp]; exact hfold (a::b::c::ts)

theorem n_pass_shape : (∀ B N src a b c d, nPass B N src (wPair (wP "cre") (wPack [a,b,c] d)) ↔ src ≠ B ∨ wPair (wP "creI") (wPack [a,b] c) ≠ N) ∧ (∀ B N src x y, ¬ bTag "cre" (wPair x y) → ¬ nPass B N src (wPair x y)) ∧ (∀ B N src x y, ¬ nPass B N src (bAenc x y)) := by
  refine ⟨?_, fun B N src x y h hp => h (n_pass_tag hp), fun B N src x y hp => b_tag_simp.2 _ _ _ (n_pass_tag hp)⟩
  intro B N src a b c d
  simp [nPass,wPack,wPair,wA]

theorem n_fn_safe : ∀ {N P K} (f : FunctionSymbol) (ts : List Term), (∀ t ∈ ts, nClean N P K t) → nClean N P K (mFn f ts) := by
  classical
  intro N P K f ts h
  by_cases hm : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app f ts
  · obtain ⟨e,he,σ,hs⟩ := hm
    rw [m_fn_rewrite e he σ f ts hs]
    obtain ⟨hroot,_⟩ := m_eq_root e he
    rw [hroot,Term.subst_app'] at hs
    rw [← (Term.app.inj hs).2] at h
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with he|he|he|he|he|he|he|he|he|he <;> subst e <;> simp [mArgs,n_clean_app] at h ⊢
    all_goals try tauto
    rcases h.1 with hl | hc
    · obtain ⟨_, n, hn, heq, _⟩ := hl
      have hh := (List.cons.inj (Term.app.inj heq).2).1
      have hk := h.2
      rw [hh] at hk
      exact False.elim ((n_const.2 N P K n).1 hk hn)
    · exact hc
  · unfold mFn; rw [dif_neg hm, n_clean_app]; split
    · trivial
    · split
      next a b =>
        have ha := h a (by simp)
        have hb := h b (by simp)
        split
        · exact ha
        · exact Or.inr ⟨ha,hb⟩
      next => exact h

theorem n_pass_non : ∀ B N src x y, x ≠ wP "cre" → ¬ nPass B N src (.app ⟨"pair",2⟩ [x,y]) := by
  intro B N src x y hx hp
  exact hx ((b_tag_simp.1 _ _ _).mp (n_pass_tag hp))

theorem n_clean_extend : ∀ {N P K Q L}, P ⊆ Q → K ⊆ L → ∀ t : Term, nClean N P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → nClean N Q L t := by
  intro N P K Q L hPQ hKL
  refine Term.rec (motive_1 := fun t => nClean N P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → nClean N Q L t) (motive_2 := fun ts => ∀ t ∈ ts, nClean N P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → nClean N Q L t) ?_ ?_ ?_ ?_ ?_
  · intro c hc hf n hn he
    by_cases hp : n ∈ P
    · exact hc n hp he
    · exact hf n hn hp (by rw [he]; exact Set.mem_singleton _)
  · intros; trivial
  · intro f ts ih hc hf
    have hf' : ∀ t ∈ ts, ∀ n ∈ Q, n ∉ P → mClean n t := fun t ht n hn hp => (m_clean_app n f ts).1 (hf n hn hp) t ht
    rw [n_clean_app] at hc ⊢
    by_cases hp : f.name = "pk"
    · simp [hp]
    simp only [if_neg hp] at hc ⊢
    cases ts with
    | nil => simp
    | cons a ts =>
      cases ts with
      | nil => simpa using ih a (by simp) (hc a (by simp)) (hf' a (by simp))
      | cons b ts =>
        cases ts with
        | nil =>
          by_cases hm : f.name = "multp"
          · simp only [if_pos hm] at hc ⊢; exact ih a (by simp) hc (hf' a (by simp))
          · simp only [if_neg hm] at hc ⊢
            rcases hc with ⟨hn,htag,n,hn',hk,hd⟩ | ⟨ha,hb⟩
            · exact Or.inl ⟨hn,htag,n,hPQ hn',hk,hd.imp (fun h => hKL h) id⟩
            · exact Or.inr ⟨ih a (by simp) ha (hf' a (by simp)), ih b (by simp) hb (hf' b (by simp))⟩
        | cons c ts => exact fun t ht => ih t ht (hc t ht) (hf' t ht)
  · simp
  · intro a ts ha hs t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ha
    · exact hs t ht

theorem n_labels : ∀ {A B N : Term} {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (r.subst σ) → nNoSource A B N [acts] → r ≠ rule_ISSUER_KEY_REVEAL ∧ r ≠ rule_PLATFORM_CORRUPT ∧ (r = rule_ISSUER_JOIN_TWO → mNorm (σ aIssuerVar) ≠ A ∨ mNorm (σ bPSVar) ≠ B ∨ nPayload (fun v => mNorm (σ v)) ≠ N) := by
  classical
  intro A B N acts ρ r σ ha he hno
  have hact := (a_acts_mem ha he).2
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    obtain ⟨g,hg,hge⟩ := hact (wOne "IssuerKeyReveal" (.var aIssuerVar)) (by simp [rule_ISSUER_KEY_REVEAL,aIssuerVar])
    exact hno acts (by simp) g hg (.inl (congrArg FactSymbol.name hge.1.symm))
  · rintro rfl
    obtain ⟨g,hg,hge⟩ := hact (wOne "RevealEK" (.var bPSVar)) (by simp [rule_PLATFORM_CORRUPT,bPSVar])
    exact hno acts (by simp) g hg (.inr (.inl (congrArg FactSymbol.name hge.1.symm)))
  · rintro rfl
    by_contra hh
    push_neg at hh
    let f := bRunningTemplate Term.var
    have hf : f ∈ rule_ISSUER_JOIN_TWO.acts := by simp [f,rule_ISSUER_JOIN_TWO,wPack,wPair,wPlus,wMult,wA,aIssuerVar,bPSVar,Multiset.mem_coe]
    obtain ⟨g,hg,hge⟩ := hact f hf
    apply hno acts (by simp) g hg
    right; right
    rw [← a_nf_eq hge, b_fact_plain f σ (by dsimp [f]; decide +kernel)]
    change anonThree "Running" (mNorm (σ bPSVar)) (mNorm (σ aIssuerVar)) (nPayload (fun v => mNorm (σ v))) = _
    rw [hh.1, hh.2.1, hh.2.2]

theorem n_md_safe : ∀ {A B N : Term} {P K : Set String} {r : Rule} {σ : Subst}, r ∈ MD.MDRules thy.sig → bVals (fun v => mNorm (σ v)) → nPre A B N P K r (fun v => mNorm (σ v)) → ∀ f ∈ r.concs, nFact A B N P K (aNF (f.subst σ)) := by
  intro A B N P K r σ hr hv hp f hf
  simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
  rcases hr with (((rfl|rfl|rfl|rfl))|⟨g,hg,rfl⟩)
  · simp [MD.out] at hf; subst f
    exact hp ⟨⟨"Out",false,1⟩,[MD.x 0]⟩ (by simp [MD.out])
  · simp [MD.inn] at hf; subst f
    exact hp (kFact (MD.x 0)) (by simp [MD.inn])
  · simp [MD.fresh] at hf; subst f
    exact hp (frFact (MD.x 0 .fresh)) (by simp [MD.fresh])
  · simp [MD.pub] at hf; subst f
    intro t ht
    have ht' : t = mNorm (σ ⟨"x.0",.pub⟩) := List.mem_singleton.mp ht
    obtain ⟨s,hs⟩ := hv.1 ⟨"x.0",.pub⟩ rfl
    change mNorm (σ ⟨"x.0",.pub⟩) = _ at hs
    rw [ht',hs]; exact n_const.1 N P K s
  · simp [MD.fn] at hf; subst f
    have hFn : nClean N P K (mNorm (.app g ((MD.args g.arity).map (Term.subst σ)))) := by
      rw [m_norm_app]
      apply n_fn_safe
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      have h := hp (kFact u) (by simpa only [MD.fn,Multiset.mem_coe] using List.mem_map_of_mem (f := kFact) hu)
      have hh := h (u.subst (fun v => mNorm (σ v))) (by simp [Fact.subst,kFact])
      simp only [MD.args,List.mem_map] at hu
      obtain ⟨j,_,rfl⟩ := hu
      exact hh
    intro t ht
    simp [aNF,Fact.subst,kFact] at ht
    subst t
    exact hFn

theorem n_fact_extend : ∀ {A B N P K Q L} {f : Fact}, P ⊆ Q → K ⊆ L → nFact A B N P K f → (∀ n ∈ Q, n ∉ P → ∀ t ∈ f.args, mClean n t) → (∀ n ∈ L, n ∉ K → ∀ t ∈ f.args, mClean n t) → nFact A B N Q L f := by
  intro A B N P K Q L f hp hk hf hP hK
  rw [nFact.eq_1] at hf ⊢
  generalize f.symbol.name = name at hf ⊢
  generalize f.args = args at hf hP hK ⊢
  split
  · obtain ⟨n,rfl,hn⟩ := hf
    refine ⟨n,rfl,⟨?_,fun hi => hp (hn.mpr hi)⟩⟩
    intro hq; by_cases h : n ∈ P
    · exact hn.mp h
    · exact (hP n hq h (wF n) (by simp) (Set.mem_singleton _)).elim
  · obtain ⟨n,rfl,hn⟩ := hf; exact ⟨n,rfl,fun hi => hp (hn hi)⟩
  · obtain ⟨n,rfl,hp',hn⟩ := hf
    refine ⟨n,rfl,hp hp',⟨?_,fun hi => hk (hn.mpr hi)⟩⟩
    intro hq; by_cases h : n ∈ K
    · exact hn.mp h
    · exact (hK n hq h (wF n) (by simp) (Set.mem_singleton _)).elim
  · obtain ⟨n,rfl,hp',hn⟩ := hf
    refine ⟨n,rfl,hp hp',⟨?_,fun hi => hk (hn.mpr hi)⟩⟩
    intro hq; by_cases h : n ∈ K
    · exact hn.mp h
    · have hh := hK n hq h (wPK (wF n)) (by simp)
      exact ((m_clean_app n ⟨"pk",1⟩ [wF n]).mp hh (wF n) (by simp) (Set.mem_singleton _)).elim
  · trivial
  · rcases hf with h|⟨hs,hd,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨n_clean_extend hp hk _ hs (fun n hn h => hP n hn h _ (by simp)), n_clean_extend hp hk _ hd (fun n hn h => hP n hn h _ (by simp)), n_clean_extend hp hk _ ht (fun n hn h => hP n hn h _ (by simp))⟩
  · rcases hf with h|⟨hs,hd,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨n_clean_extend hp hk _ hs (fun n hn h => hP n hn h _ (by simp)), n_clean_extend hp hk _ hd (fun n hn h => hP n hn h _ (by simp)), n_clean_extend hp hk _ ht (fun n hn h => hP n hn h _ (by simp))⟩
  · rcases hf with h|⟨hs,hd,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨n_clean_extend hp hk _ hs (fun n hn h => hP n hn h _ (by simp)), n_clean_extend hp hk _ hd (fun n hn h => hP n hn h _ (by simp)), n_clean_extend hp hk _ ht (fun n hn h => hP n hn h _ (by simp))⟩
  · rename_i h5 h1 h2 h3 h4 h6 h7 h8
    split at hf
    · exact (h1 _ _ rfl rfl).elim
    · exact (h2 _ _ rfl rfl).elim
    · exact (h3 _ _ rfl rfl).elim
    · exact (h4 _ _ rfl rfl).elim
    · exact (h5 rfl).elim
    · exact (h6 _ _ _ rfl rfl).elim
    · exact (h7 _ _ _ rfl rfl).elim
    · exact (h8 _ _ _ rfl rfl).elim
    · exact fun t ht => n_clean_extend hp hk t (hf t ht) (fun n hn h => hP n hn h t ht)

theorem n_join_two : ∀ {A B N P K} {τ : Subst}, (τ aIssuerVar ≠ A ∨ τ bPSVar ≠ B ∨ nPayload τ ≠ N) → bVals τ → nPre A B N P K rule_ISSUER_JOIN_TWO τ → nPost A B N P K rule_ISSUER_JOIN_TWO τ := by
  intro A B N P K τ hRun hv hp
  have hpub : ∀ s : String, nClean N P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨n,hn⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [hn]; exact n_const.1 N P K n
  simp [nPre,nPost,rule_ISSUER_JOIN_TWO,nFact,Fact.subst,n_clean_app,b_tag_simp.1,n_const.1,nLock,hpub,Multiset.mem_coe] at hp ⊢
  obtain ⟨n,hk,hpn,hkn⟩ := hp.2.2.2.2.2.2
  rcases hRun with hi | hs | ht
  · obtain ⟨i,his,hii⟩ := hp.2.2.2.1
    have hc : nClean N P K (τ ⟨"isk",.msg⟩) := by rw [his]; exact (n_const.2 N P K i).2 (fun hm => hi (hii.mp hm))
    exact Or.inr ⟨⟨hp.2.2.1,hc,hp.2.2.1⟩,hk ▸ (show nClean N P K (wPK (wF n)) by simp [wPK,wA,n_clean_app])⟩
  · exact Or.inl ⟨n,hpn,hk,Or.inl (hkn.mpr hs)⟩
  · exact Or.inl ⟨n,hpn,hk,Or.inr ht⟩

theorem n_pass_raw : ∀ B N src a b c d, nPass B N src (.app ⟨"pair",2⟩ [.const (.pub "cre"), .app ⟨"pair",2⟩ [a,.app ⟨"pair",2⟩ [b,.app ⟨"pair",2⟩ [c,d]]]]) ↔ src ≠ B ∨ Term.app ⟨"pair",2⟩ [.const (.pub "creI"), .app ⟨"pair",2⟩ [a,.app ⟨"pair",2⟩ [b,c]]] ≠ N := by
  exact n_pass_shape.1

theorem n_pass_enc : ∀ B N src x y, ¬ nPass B N src (.app ⟨"aenc",2⟩ [x,y]) := by
  exact n_pass_shape.2.2

theorem n_state_update : ∀ {A B N P K Q L S S' ρ r σ ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → nState A B N P K S ns → aAvailable S ns → P ⊆ Q → K ⊆ L → (∀ n ∈ L, n ∉ K → n ∈ Q ∧ n ∉ P) → (∀ n ∈ Q, n ∉ P → wF n ∈ ns ∧ frFact (wF n) ∈ S ∧ frFact (wF n) ∉ S') → (∀ f ∈ r.concs, nFact A B N Q L (aNF (f.subst σ))) → nState A B N Q L S' ns := by
  intro A B N P K Q L S S' ρ r σ ns h hr he hs hav hp hk hdif hnew hc
  refine ⟨?_,?_⟩
  · intro n hn
    by_cases hn' : n ∈ P
    · obtain ⟨hns,hno⟩ := hs.1 n hn'
      refine ⟨hns,fun hs' => ?_⟩
      rcases h.mem_succ hs' with ho|hc'
      · exact hno ho
      · exact a_no_fr_concs hr σ he _ hc' rfl
    · obtain ⟨hns,_,hno⟩ := hnew n hn hn'; exact ⟨hns,hno⟩
  · intro f hf
    rcases a_post_mem h he f hf with ho|⟨g,hg,hh⟩
    · have hcl : ∀ n ∈ Q, n ∉ P → ∀ t ∈ (aNF f).args, mClean n t := by
        intro n hn hn' t ht
        obtain ⟨_,hFr,hno⟩ := hnew n hn hn'
        exact hav n (.inr hFr) f ho (fun heq => hno (heq ▸ hf)) t ht
      exact n_fact_extend hp hk (hs.2 f ho) hcl (fun n hn hn' => hcl n (hdif n hn hn').1 (hdif n hn hn').2)
    · rw [hh]; exact hc g hg

theorem n_fresh : ∀ {A B N P K S S' ns n}, aFreshPost S S' n → wF n ∉ ns → aFrBound S ns → aAvailable S ns → nState A B N P K S ns → aFrBound S' (wF n :: ns) ∧ aAvailable S' (wF n :: ns) ∧ nState A B N P K S' (wF n :: ns) := by
  intro A B N P K S S' ns n hs hn hb hav hstate
  have hmem : ∀ f : Fact, f ∈ S' ↔ f ∈ S ∨ f = frFact (wF n) := by
    intro f; rw [← Multiset.mem_coe, hs]; simp
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro f hf hname
    rcases (hmem f).mp hf with ho|rfl
    · exact hb.1 f ho hname
    · exact ⟨n,rfl⟩
  · intro k
    change (S' : Multiset Fact).count _ ≤ _
    rw [hs, Multiset.count_add, Multiset.count_singleton]
    by_cases h : k = n
    · subst k; have hh := hb.2 n; simp [hn] at hh; simp [hh]
    · have hh : wF k ≠ wF n := by simpa [wF] using h
      have hf : frFact (wF k) ≠ frFact (wF n) := by simpa [frFact] using hh
      simpa [hh,hf] using hb.2 k
  · intro k hk f hf hne t ht
    have hav' : wF k ∉ ns ∨ frFact (wF k) ∈ S := by
      rcases hk with hh|hh
      · exact .inl fun hm => hh (List.mem_cons_of_mem _ hm)
      · rcases (hmem _).mp hh with ho|he
        · exact .inr ho
        · have : k = n := by simpa [frFact,wF] using he
          subst k; exact .inl hn
    rcases (hmem f).mp hf with ho|rfl
    · exact hav k hav' f ho hne t ht
    · rw [a_nf_fr] at ht
      simp only [frFact, List.mem_singleton] at ht
      subst t
      have hkn : k ≠ n := by rintro rfl; exact hne rfl
      simpa [mClean, Term.subTerms, wF, eq_comm] using hkn
  · intro k hk
    obtain ⟨hkns,hno⟩ := hstate.1 k hk
    refine ⟨List.mem_cons_of_mem _ hkns,?_⟩
    intro hh; rcases (hmem _).mp hh with ho | eq
    · exact hno ho
    · have e : k = n := by simpa [frFact,wF] using eq
      exact hn (e ▸ hkns)
  · intro f hf
    rcases (hmem f).mp hf with ho|rfl
    · exact hstate.2 f ho
    · rw [a_nf_fr]
      intro t ht
      have e : t = wF n := List.mem_singleton.mp ht
      rw [e]
      exact (n_const.2 N P K n).2 (fun hm => hn (hstate.1 n hm).1)

theorem n_commit_row : ∀ {A B N P K} {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aStepCheck acts → nPre A B N P K r (fun v => mNorm (σ v)) → nNoCommit A B N [acts] := by
  intro A B N P K acts ρ r σ ha hr he hv hok hp row hrow f hf ht
  have hrow' := List.mem_singleton.mp hrow
  subst row
  have hn : f.symbol.name = "Commit" := congrArg (fun f : Fact => f.symbol.name) ht
  obtain ⟨rfl,_,_,_,_⟩ := a_commit_row ha hr he hv f hf hn
  obtain ⟨g,hg,hh⟩ := (a_acts_mem ha he).1 f hf
  have hgname : g.symbol.name = "Commit" := (congrArg (fun f : Fact => f.symbol.name) hh).symm.trans hn
  have heq : g = aCommitTemplate := by
    simp only [rule_AS_JOIN_FOUR,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with e|e|e|e|e|e|e <;> subst g <;> first | rfl | (change _ = _ at hgname; simp at hgname)
  rw [hh,heq,b_fact_plain aCommitTemplate σ (by decide +kernel)] at ht
  have hargs := congrArg Fact.args ht
  change [mNorm (σ ⟨"I",.pub⟩),mNorm (σ ⟨"PS",.pub⟩),Term.app ⟨"pair",2⟩ [.const (.pub "creI"),.app ⟨"pair",2⟩ [mNorm (σ ⟨"A",.msg⟩),.app ⟨"pair",2⟩ [mNorm (σ ⟨"B",.msg⟩),mNorm (σ ⟨"C",.msg⟩)]]]] = [A,B,N] at hargs
  simp only [List.cons.injEq, and_true] at hargs
  simp [nPre,rule_AS_JOIN_FOUR,nFact,Fact.subst,n_clean_app,n_pass_raw,n_const.1,Multiset.mem_coe,hargs.1,hargs.2.1,hargs.2.2] at hp
  obtain ⟨n,hn,hP⟩ := hp.2
  obtain ⟨τ,hB,hpk⟩ := a_verify_sub_instance ha he hv hok
  have hτ : τ ⟨"isk",.msg⟩ = wF n := (List.cons.inj (Term.app.inj (hpk.symm.trans hn)).2).1
  have hc := hp.1.2.2.2.1
  rw [hB] at hc
  change nClean N P K (Term.app ⟨"multp",2⟩ [τ ⟨"isk",.msg⟩,wMult (τ ⟨"creRandom",.msg⟩) (τ ⟨"P1",.msg⟩)]) at hc
  have hcf : nClean N P K (wF n) := by simpa [n_clean_app,hτ] using hc
  exact (n_const.2 N P K n).1 hcf hP

theorem n_ps_two : ∀ {A B N P K} {τ : Subst}, bVals τ → nPre A B N P K rule_PS_JOIN_TWO τ → nPost A B N P K rule_PS_JOIN_TWO τ := by
  intro A B N P K τ hv hp
  have hpub : ∀ s : String, nClean N P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨n,hn⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [hn]; exact n_const.1 N P K n
  simp [nPre,nPost,rule_PS_JOIN_TWO,nFact,Fact.subst,n_clean_app,b_tag_simp.1,n_pass_raw,n_pass_enc,n_const.1,nLock,hpub,Multiset.mem_coe] at hp ⊢
  rcases hp with ⟨⟨n,hpn,hs,hd⟩ | hclean,⟨k,hk,hpk,hkn⟩,ht⟩
  · rw [hk] at hs
    have e : k = n := by simpa [wF] using hs
    subst k
    exact Or.inl (hd.imp hkn.mp id)
  · exact Or.inr ⟨hclean.1,hclean.2.1,hclean.2.2,ht⟩

theorem n_platform_setup : ∀ {A B N P K S S' ρ} {σ : Subst} {ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_PLATFORM_SETUP.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → K ⊆ P → nState A B N P K S ns → ∃ Q L, L ⊆ Q ∧ nState A B N Q L S' ns := by
  intro A B N P K S S' ρ σ ns h he hv hb hav hKP hstate
  have hr0 : rule_PLATFORM_SETUP ∈ thy.rules := by simp [thy]
  have hr := Theory.mem_allRules_of_mem hr0
  obtain ⟨i,hi⟩ := a_fresh_val σ hv ⟨"sk_ek",.fresh⟩ rfl
  obtain ⟨ps,hps⟩ := m_is_pub σ hv ⟨"PS",.pub⟩ rfl
  obtain ⟨as',has⟩ := m_is_pub σ hv ⟨"AS",.pub⟩ rfl
  have hnorm : aNF ((frFact (.var ⟨"sk_ek",.fresh⟩)).subst σ) = frFact (wF i) := by simp [aNF, Fact.subst, frFact, hi, a_nf_const]
  obtain ⟨hns,hfr,hfr'⟩ := b_resource h hr he hb ⟨_,by simp [rule_PLATFORM_SETUP,frFact],hnorm⟩
  let Q := bGrow P i True
  let L := bGrow K i (wP ps ≠ B)
  have hiP : i ∉ P := fun hh => (hstate.1 i hh).2 hfr
  have hiK : i ∉ K := fun h => hiP (hKP h)
  have hQ : i ∈ Q := b_grow_mem.mpr (.inr ⟨rfl,trivial⟩)
  refine ⟨Q,L,?_,n_state_update h hr he hstate hav (fun n hn => b_grow_mem.mpr (.inl hn)) (fun n hn => b_grow_mem.mpr (.inl hn)) ?_ ?_ ?_⟩
  · intro n hn
    rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
    · exact b_grow_mem.mpr (.inl (hKP hh))
    · exact hQ
  · intro n hn hn'
    rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
    · exact (hn' hh).elim
    · exact ⟨hQ,hiP⟩
  · intro n hn hn'
    rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
    · exact (hn' hh).elim
    · exact ⟨hns,hfr,hfr'⟩
  · have hmem : i ∈ L ↔ wP ps ≠ B := by simp [L,b_grow_mem,hiK]
    intro f hf
    rw [b_fact_plain f σ (b_protocol_plain _ hr0 f hf)]
    simp only [rule_PLATFORM_SETUP,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with e|e|e|e|e|e <;> subst f <;> simp [Fact.subst,nFact,hi,hps,has,a_nf_const,n_clean_app,n_const.1,wPK,wA,wF]
    all_goals exact ⟨hQ,hmem⟩

theorem n_issuer_setup : ∀ {A B N P K S S' ρ} {σ : Subst} {ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_ISSUER_SETUP.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → K ⊆ P → nState A B N P K S ns → ∃ Q L, L ⊆ Q ∧ nState A B N Q L S' ns := by
  intro A B N P K S S' ρ σ ns h he hv hb hav hKP hstate
  have hr : rule_ISSUER_SETUP ∈ thy.protocol := Theory.mem_allRules_of_mem (by simp [thy])
  obtain ⟨k,p,i,b,I,hk,hp,hi,hbot,hI,hc⟩ := a_setup_concs σ hv
  obtain ⟨hns,hfr,hfr',hki,hpi,hbi⟩ := a_setup_resource h he hv hb hk hp hi hbot
  let Q := bGrow P i (wP I = A)
  have hiP : i ∉ P := fun hh => (hstate.1 i hh).2 hfr
  refine ⟨Q,K,(fun n hn => b_grow_mem.mpr (.inl (hKP hn))),n_state_update h hr he hstate hav (fun n hn => b_grow_mem.mpr (.inl hn)) (fun _ hn => hn) (fun _ hn hn' => (hn' hn).elim) ?_ ?_⟩
  · intro n hn hno
    rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
    · exact (hno hh).elim
    · exact ⟨hns,hfr,hfr'⟩
  · have hpre := n_pre h hr he hstate
    change σ ⟨"isk",.fresh⟩ = _ at hi
    simp [nPre,rule_ISSUER_SETUP,nFact,Fact.subst,Multiset.mem_coe,hk,hp,hi,hbot,a_nf_const,n_const.2] at hpre
    have hnot : ∀ t : String, t ∉ P → t ≠ i → t ∉ Q := fun t ht heq hh => (b_grow_mem.mp hh).elim ht (fun h => heq h.1)
    have hck := (n_const.2 N Q K k).2 (hnot k hpre.1 hki)
    have hcp := (n_const.2 N Q K p).2 (hnot p hpre.2.1 hpi)
    have hcb := (n_const.2 N Q K b).2 (hnot b hpre.2.2.2 hbi)
    have hmem : i ∈ Q ↔ wP I = A := by simp [Q,b_grow_mem,hiP]
    intro f hf
    have hh := hc f hf
    simp only [aSetupConcs,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with e|e|e|e|e|e <;> rw [e]
    · exact ⟨i,rfl,hmem⟩
    · exact ⟨i,rfl,hmem.mpr⟩
    all_goals simp [nFact,aKey,wOne,wPack,wPair,wPK,wA,n_clean_app,n_const.1,hck,hcp,hcb]

theorem n_rules_safe : ∀ {A B N P K} {r : Rule} {τ : Subst}, r ∈ thy.rules → r ≠ rule_ISSUER_SETUP → r ≠ rule_PLATFORM_SETUP → r ≠ rule_ISSUER_KEY_REVEAL → r ≠ rule_PLATFORM_CORRUPT → (r = rule_ISSUER_JOIN_TWO → τ aIssuerVar ≠ A ∨ τ bPSVar ≠ B ∨ nPayload τ ≠ N) → bVals τ → nPre A B N P K r τ → nPost A B N P K r τ := by
  intro A B N P K r τ hr hIS hPS hIR hPR hRun hv hp
  have hpub : ∀ s : String, nClean N P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨n,hn⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [hn]; exact n_const.1 N P K n
  have hft : ∀ s t : String, τ ⟨s,.fresh⟩ ≠ (.const (.pub t) : Term) := by
    intro s t; obtain ⟨n,hn⟩ := hv.2 ⟨s,.fresh⟩ rfl; simp [hn,wF]
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  any_goals exact (hIS rfl).elim
  any_goals exact (hPS rfl).elim
  any_goals exact (hIR rfl).elim
  any_goals exact (hPR rfl).elim
  any_goals exact n_join_two (hRun rfl) hv hp
  any_goals exact n_ps_two hv hp
  all_goals clear hIS hPS hIR hPR hRun hv
  all_goals simp [nPre,nPost,rule_ISSUER_JOIN_ONE,rule_PS_JOIN_ONE,rule_ChanOut_S,rule_ChanIn_S,rule_REVEAL_TSK,rule_AS_JOIN_ONE,rule_AS_JOIN_TWO,rule_AS_JOIN_THREE,rule_AS_JOIN_FOUR,rule_VERIFIER_SIGN_ONE,rule_AS_SIGN_ONE,rule_PS_SIGN_ONE,rule_AS_SIGN_TWO,rule_VERIFIER_VERIFY_ONE_WITH_STATE,rule_VERIFIER_VERIFY_ONE_NO_STATE,rule_LINK,rule_DEANONYMISE,nFact,Fact.subst,n_clean_app,b_tag_simp.1,n_pass_non,n_pass_enc,n_const.1,nLock,hft,hpub,wP,Multiset.mem_coe] at hp ⊢
  all_goals try tauto
  all_goals first | obtain ⟨n,hk,_⟩ := hp.2.2.1 | obtain ⟨n,hk,_⟩ := hp.2.2.2.2.2.1
  all_goals rw [hk]
  all_goals have hc : nClean N P K (wPK (wF n)) := by simp [wPK,wA,n_clean_app]
  all_goals tauto

theorem n_source_occ : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ {row : List Fact} {g : Fact} {tag : String}, row ∈ tr → g ∈ row → (tag = "IssuerKeyReveal" ∨ tag = "RevealEK") → g.symbol.name = tag → ∃ d : Dom thy.sig .msg, aSeenE tr (wOne tag d.1) := by
  intro S tr ns h row g tag hr hg htag hname
  obtain ⟨f,hs,he,hw⟩ := b_run_good h row hr g hg
  have hnm := (congrArg FactSymbol.name he.1).trans hname
  have hshape : f.symbol = ⟨tag,false,1⟩ ∧ f.args.length = 1 := by
    rcases htag with rfl|rfl
    · exact hs.1 hnm
    · exact hs.2.1 hnm
  obtain ⟨d,rfl⟩ := b_pick_one hshape.1 hshape.2 hw
  exact ⟨d,row,hr,g,hg,he⟩

theorem n_nf_args_bridge : ∀ {ts us : List Term}, (∀ t ∈ ts, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig) → (∀ u ∈ us, u ∈ TSort.msg.dom ∧ u.wellSorted thy.sig) → ts.map mNorm = us.map mNorm → List.Forall₂ (EqE thy.equations thy.sig) ts us := by
  intro ts
  induction ts with
  | nil =>
    intro us _ _ h
    have hh : us = [] := List.map_eq_nil_iff.mp h.symm
    subst us; exact .nil
  | cons t ts ih =>
    intro us ht hu h
    cases us with
    | nil => simp at h
    | cons u us =>
      simp only [List.map_cons,List.cons.injEq] at h
      have hT := b_norm_dom (⟨t,ht t (by simp)⟩ : Dom thy.sig .msg)
      have hU := b_norm_dom (⟨u,hu u (by simp)⟩ : Dom thy.sig .msg)
      exact .cons (hT.trans ((EqE.of_eq h.1).trans hU.symm)) (ih (fun x hx => ht x (List.mem_cons_of_mem _ hx)) (fun x hx => hu x (List.mem_cons_of_mem _ hx)) h.2)

theorem n_step : ∀ {A B N P K} {S S' acts : List Fact} {ρ r : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → K ⊆ P → nState A B N P K S ns → nNoSource A B N [acts] → (∃ Q L, L ⊆ Q ∧ nState A B N Q L S' ns) := by
  intro A B N P K S S' acts ρ r σ ns h ha hr he hv hb hav hKP hstate hn
  by_cases hIS : r = rule_ISSUER_SETUP
  · subst r; exact n_issuer_setup h he hv hb hav hKP hstate
  by_cases hPS : r = rule_PLATFORM_SETUP
  · subst r; exact n_platform_setup h he hv hb hav hKP hstate
  obtain ⟨hIR,hPR,hRun⟩ := n_labels ha he hn
  have hp := n_pre h hr he hstate
  have hvals := b_norm_vals σ hv
  refine ⟨P,K,hKP,n_state_update h hr he hstate hav (fun _ hn => hn) (fun _ hn => hn) (fun _ hh hn' => (hn' hh).elim) (fun _ hh hn' => (hn' hh).elim) ?_⟩
  intro f hf
  rcases hr with hr0 | hrM
  · rw [b_fact_plain f σ (b_protocol_plain r hr0 f hf)]
    exact n_rules_safe hr0 hIS hPS hIR hPR hRun hvals hp f hf
  · exact n_md_safe hrM hvals hp f hf

theorem n_run_safe : ∀ {A B N S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → (∀ acts ∈ tr, aStepCheck acts) → nNoSource A B N tr → aFrBound S ns ∧ aAvailable S ns ∧ (∃ P K, K ⊆ P ∧ nState A B N P K S ns) ∧ nNoCommit A B N tr := by
  intro A B N S tr ns h
  induction h with
  | nil =>
    intro _ _
    refine ⟨by simp [aFrBound],by simp [aAvailable],⟨∅,∅,fun _ h => h,?_⟩,by simp [nNoCommit]⟩
    simp [nState]
  | @step S tr ns ρ S' acts h hst hacts hnf ih =>
    intro hok hn
    have hpre : ∀ row ∈ tr, row ∈ tr ++ [acts] := fun row hr => List.mem_append_left _ hr
    have hlast : ∀ row ∈ [acts], row ∈ tr ++ [acts] := fun row hr => List.mem_append_right _ hr
    obtain ⟨hb,hav,⟨P,K,hKP,hs⟩,hc⟩ := ih (fun row hr => hok row (hpre row hr)) (fun row hr => hn row (hpre row hr))
    rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hS,hf⟩
    · refine ⟨a_fr_decreases hst hr he hb, a_avail_preservation hst hr he hv hb hav, n_step hst hacts hr he hv hb hav hKP hs (fun row hm => hn row (hlast row hm)), ?_⟩
      intro row hrow
      rcases List.mem_append.mp hrow with ho|hn'
      · exact hc row ho
      · exact n_commit_row hacts hr he hv (hok acts (by simp)) (n_pre hst hr he hs) row hn'
    · exact (hnf _ hf).elim
  | @fresh S tr ns ρ S' acts x h hst hacts hfx hns ih =>
    intro hok hn
    have hpre : ∀ row ∈ tr, row ∈ tr ++ [acts] := fun row hr => List.mem_append_left _ hr
    obtain ⟨hb,hav,⟨P,K,hKP,hs⟩,hc⟩ := ih (fun row hr => hok row (hpre row hr)) (fun row hr => hn row (hpre row hr))
    rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hS,hNew⟩
    · exact (hst.not_newFresh (a_no_fr_concs hr σ he) _ hfx).elim
    · have hx : x = wF n := by
        rw [newFresh_iff] at hfx hNew
        have hh := Multiset.singleton_inj.mp (hfx.symm.trans hNew)
        simpa [frFact] using hh
      subst x
      obtain ⟨hb',hav',hs'⟩ := n_fresh hS hns hb hav hs
      refine ⟨hb',hav',⟨P,K,hKP,hs'⟩,?_⟩
      have hz : acts = [] := (Multiset.coe_eq_zero acts).mp (hacts.symm.trans ha)
      subst acts
      intro row hrow f hf
      rcases List.mem_append.mp hrow with ho|hn'
      · exact hc row ho f hf
      · rw [List.mem_singleton.mp hn'] at hf; simp at hf

theorem n_running_occ : ∀ {S tr ns} (a b c : Dom thy.sig .msg), Run thy.equations thy.sig thy.protocol S tr ns → ∀ {row : List Fact} {g : Fact}, row ∈ tr → g ∈ row → aNF g = anonThree "Running" (mNorm b.1) (mNorm a.1) (mNorm c.1) → aSeenE tr (anonThree "Running" b.1 a.1 c.1) := by
  intro S tr ns a b c h row g hr hg heq
  obtain ⟨f,_,he,hw⟩ := b_run_good h row hr g hg
  let x := anonThree "Running" b.1 a.1 c.1
  have hh : aNF x = aNF f := heq.symm.trans (a_nf_eq he).symm
  have hsym := congrArg TamarinLib.Fact.symbol hh
  have hargs := congrArg TamarinLib.Fact.args hh
  have hass : ∀ t ∈ x.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig := by
    intro t ht
    simp only [x,anonThree,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · exact b.2
    · exact a.2
    · exact c.2
  have hx : Fact.EqE thy.equations thy.sig x f := ⟨hsym, n_nf_args_bridge (ts := x.args) (us := f.args) hass hw hargs⟩
  exact ⟨row,hr,g,hg,hx.trans he⟩

def jTail (T : Term) (P K : Set String) (t : Term) : Prop :=
  (∃ n ∈ K, ∃ a b c d e s, t = wMult (wA "H2" [wPK (wF n),a,b,c,d,e]) s) ∨
  (∃ n : String, ∃ r q, t = wMult (wMult r (wF n)) q ∧ (¬ cMarked P q ∨ t ≠ T))

noncomputable def jClean (T : Term) (P K : Set String) : Term → Prop := Term.rec (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop × List Prop)
  (fun c => ∀ n ∈ P, c ≠ .fresh n) (fun _ => True)
  (fun f ts ih => if f.name = "pk" then True else
    match ts, ih.2 with
    | [a,b], [ca,cb] =>
      if f.name = "multp" then ((ca ∨ cFresh a ∨ cPrf a) ∧ cb) ∨ (ca ∧ cFresh a ∧ cPrf b)
      else if f.name = "plus" then ca ∧ (cb ∨ jTail T P K b)
      else if f.name = "s" then ca else ih.1
    | _, _ => ih.1)
  (True, []) (fun _ _ h ih => (h ∧ ih.1,h :: ih.2))

def jFact (T A B : Term) (P K : Set String) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "F_IssuerSK", [i,k] => ∃ n, k = wF n ∧ (n ∈ P ↔ i = A)
  | "F_IssuerPK", [i,k] => ∃ n, k = wPK (wF n) ∧ (i = A → n ∈ P)
  | "F_PSEk", [i,k] => ∃ n, k = wF n ∧ (n ∈ K ↔ i = B) ∧ (i ≠ B → n ∉ P)
  | "F_PSPkEk", [i,k] => ∃ n, k = wPK (wF n) ∧ (n ∈ K ↔ i = B)
  | "F_PSTsk", [i,t] => (i = B ∧ cTsk P t) ∨ (i ≠ B ∧ jClean T P K t)
  | "F_PSDaaSeed", _ => True
  | "F_IssuerGenerator", [i,t] => cFresh t ∧ jClean T P K t
  | "Out_S", [src,dst,t] | "Sec", [src,dst,t] | "In_S", [src,dst,t] =>
     jClean T P K src ∧ jClean T P K dst ∧ jClean T P K t ∧ (src ≠ B ∨ ¬ bTag "cre" t ∨ cCred P t)
  | _, args => ∀ t ∈ args, jClean T P K t

def jState (T A B : Term) (P K : Set String) (S : List Fact) (ns : List Term) : Prop :=
  K ⊆ P ∧ (∀ n ∈ P, wF n ∈ ns ∧ frFact (wF n) ∉ S) ∧ ∀ f ∈ S, jFact T A B P K (aNF f)
def jPre (T A B : Term) (P K : Set String) (r : Rule) (τ : Subst) := ∀ f ∈ r.prems, jFact T A B P K (f.subst τ)
def jPost (T A B : Term) (P K : Set String) (r : Rule) (τ : Subst) := ∀ f ∈ r.concs, jFact T A B P K (f.subst τ)
def jNoSource (A B N : Term) (tr : List (List Fact)) : Prop := ∀ row ∈ tr, ∀ f ∈ row,
  ¬ (cLabel "IssuerKeyReveal" A f ∨ cLabel "RevealEK" B f ∨ cLabel "RevealTsk" B f ∨ aNF f = anonThree "Running" B A N)

abbrev jPayload (p r i q : Term) := wPair (wP "creI") (wPack [wMult r p,wMult i (wMult r p)] (wPlus (wMult i (wMult r p)) (wMult (wMult r i) q)))

theorem j_clean_app : ∀ (T : Term) (P K : Set String) (f : FunctionSymbol) (ts : List Term), jClean T P K (.app f ts) ↔ if f.name = "pk" then True else match ts with | [a,b] => if f.name = "multp" then ((jClean T P K a ∨ cFresh a ∨ cPrf a) ∧ jClean T P K b) ∨ (jClean T P K a ∧ cFresh a ∧ cPrf b) else if f.name = "plus" then jClean T P K a ∧ (jClean T P K b ∨ jTail T P K b) else if f.name = "s" then jClean T P K a else jClean T P K a ∧ jClean T P K b | _ => ∀ t ∈ ts, jClean T P K t := by
    intro T P K f ts
    let R := Term.rec_1 (motive_1 := fun _ => Prop) (motive_2 := fun _ => Prop × List Prop)
      (fun c => ∀ n ∈ P, c ≠ .fresh n) (fun _ => True)
      (fun f ts ih => if f.name = "pk" then True else
        match ts, ih.2 with
        | [a,b], [ca,cb] => if f.name = "multp" then ((ca ∨ cFresh a ∨ cPrf a) ∧ cb) ∨ (ca ∧ cFresh a ∧ cPrf b) else if f.name = "plus" then ca ∧ (cb ∨ jTail T P K b) else if f.name = "s" then ca else ih.1
        | _, _ => ih.1)
      (True, []) (fun _ _ h ih => (h ∧ ih.1,h :: ih.2))
    have hf : ∀ xs : List Term, (R xs).1 ↔ ∀ t ∈ xs, jClean T P K t := by
      intro xs; induction xs with
      | nil => change True ↔ _; simp
      | cons x xs ih => change (jClean T P K x ∧ (R xs).1) ↔ _; rw [ih]; simp
    cases ts with
    | nil => change (if f.name = "pk" then True else True) ↔ _; simp
    | cons a ts => cases ts with
      | nil => change (if f.name = "pk" then True else jClean T P K a ∧ True) ↔ _; simp
      | cons b ts => cases ts with
        | nil =>
          change (if f.name = "pk" then True else if f.name = "multp" then ((jClean T P K a ∨ cFresh a ∨ cPrf a) ∧ jClean T P K b) ∨ (jClean T P K a ∧ cFresh a ∧ cPrf b) else if f.name = "plus" then jClean T P K a ∧ (jClean T P K b ∨ jTail T P K b) else if f.name = "s" then jClean T P K a else jClean T P K a ∧ jClean T P K b ∧ True) ↔ _
          split <;> simp_all only [if_true,if_false,and_true]
        | cons c ts =>
          change (if f.name = "pk" then True else (R (a::b::c::ts)).1) ↔ (if f.name = "pk" then True else ∀ t ∈ a::b::c::ts, jClean T P K t)
          simp only [hf (a::b::c::ts)]

theorem j_const : (∀ T P K s, jClean T P K (wP s)) ∧ (∀ T P K n, jClean T P K (wF n) ↔ n ∉ P) := by
    constructor
    · intro T P K s n hn h; cases h
    · intro T P K n; change (∀ m ∈ P, Const.fresh n ≠ Const.fresh m) ↔ _
      constructor
      · intro h hn; exact h n hn rfl
      · intro h m hm eq; exact h (Const.fresh.inj eq ▸ hm)

theorem j_clean_extend : ∀ {T P K Q L}, P ⊆ Q → K ⊆ L → ∀ t, jClean T P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → jClean T Q L t := by
    intro T P K Q L hPQ hKL
    refine Term.rec (motive_1 := fun t => jClean T P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → jClean T Q L t) (motive_2 := fun ts => ∀ t ∈ ts, jClean T P K t → (∀ n ∈ Q, n ∉ P → mClean n t) → jClean T Q L t) ?_ ?_ ?_ ?_ ?_
    · intro c hc hf n hn he
      by_cases hp : n ∈ P
      · exact hc n hp he
      · exact hf n hn hp (by rw [he]; exact Set.mem_singleton _)
    · intros; trivial
    · intro f ts ih hc hf
      have g : ∀ t ∈ ts, jClean T P K t → jClean T Q L t := fun t ht hc => ih t ht hc (fun n hn hp => (m_clean_app n f ts).1 (hf n hn hp) t ht)
      rw [j_clean_app] at hc ⊢
      by_cases hpk : f.name = "pk"
      · simp [hpk]
      simp only [if_neg hpk] at hc ⊢
      cases ts with
      | nil => simp
      | cons a ts => cases ts with
        | nil => exact fun t ht => g t ht (hc t ht)
        | cons b ts => cases ts with
          | nil =>
            have ga := g a (by simp)
            have gb := g b (by simp)
            change (if f.name = "multp" then _ else _) at hc ⊢
            by_cases hm : f.name = "multp"
            · simp only [hm,if_true] at hc ⊢; tauto
            simp only [hm,if_false] at hc ⊢
            by_cases hp : f.name = "plus"
            · simp only [hp,if_true] at hc ⊢
              refine ⟨ga hc.1,?_⟩
              rcases hc.2 with hb| ⟨n,hn,a',b',c',d',e',s,he⟩ | ⟨n,r,q,he,hq|hd⟩
              · exact .inl (gb hb)
              · exact .inr (.inl ⟨n,hKL hn,a',b',c',d',e',s,he⟩)
              · refine .inr (.inr ⟨n,r,q,he,.inl ?_⟩)
                intro hq'
                apply hq (c_marked_extend_back hq' ?_)
                intro n' hn' hp'
                have hcl := (m_clean_app n' f _).1 (hf n' hn' hp') b (by simp)
                rw [he] at hcl
                exact (m_clean_app n' ⟨"multp",2⟩ _).1 hcl q (by simp)
              · exact .inr (.inr ⟨n,r,q,he,.inr hd⟩)
            simp only [hp,if_false] at hc ⊢
            by_cases hs : f.name = "s" <;> simp only [hs,if_true,if_false] at hc ⊢ <;> tauto
          | cons c ts => exact fun t ht => g t ht (hc t ht)
    · simp
    · intro a ts ha hs t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact ha
      · exact hs t ht

theorem j_pre : ∀ {T A B P K S S' ρ r σ ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → jState T A B P K S ns → jPre T A B P K r (fun v => mNorm (σ v)) := by
    intro T A B P K S S' ρ r σ ns h hr he hs f hf
    obtain ⟨g,_,hg,hn⟩ := a_prem h he f hf
    have hcl := hs.2.2 g hg
    rwa [hn,b_fact_plain f σ ((m_rules_ok r hr).2.2.1 f hf)] at hcl

theorem j_build : ∀ T P K f ts, (∀ t ∈ ts, jClean T P K t) → jClean T P K (.app f ts) := by
    intro T P K f ts h
    rw [j_clean_app]
    split
    · trivial
    · split
      · rename_i a b
        have ha := h a (by simp)
        have hb := h b (by simp)
        split
        · exact .inl ⟨.inl ha,hb⟩
        · split
          · exact ⟨ha,.inl hb⟩
          · split
            · exact ha
            · exact ⟨ha,hb⟩
      · exact h

theorem j_heads : ∀ T P K, (∀ f ts b, f.name ≠ "PRF" → (jClean T P K (wMult (.app f ts) b) ↔ jClean T P K (.app f ts) ∧ jClean T P K b)) ∧ (∀ a b, jClean T P K (wPlus a b) ↔ jClean T P K a ∧ (jClean T P K b ∨ jTail T P K b)) ∧ (∀ a b, jClean T P K (wA "s" [a,b]) ↔ jClean T P K a) ∧ (∀ a b, jClean T P K (wPair a b) ↔ jClean T P K a ∧ jClean T P K b) ∧ (∀ a b, jClean T P K (bAenc a b) ↔ jClean T P K a ∧ jClean T P K b) ∧ (∀ a b, jClean T P K (wMinus a b) ↔ jClean T P K a ∧ jClean T P K b) := by
    intro T P K
    obtain ⟨hpr,hf,_⟩ := c_heads P K
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro f ts b hn
      simp [wMult,wA,j_clean_app,hf,hpr _ _ hn]
    all_goals intros; first | rfl | simp [wA,j_clean_app]

theorem j_update : ∀ {T A B P K Q L S S' ρ r σ ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → jState T A B P K S ns → aAvailable S ns → P ⊆ Q → K ⊆ L → L ⊆ Q → (∀ n ∈ L, n ∉ K → n ∉ P) → (∀ n ∈ Q, n ∉ P → wF n ∈ ns ∧ frFact (wF n) ∈ S ∧ frFact (wF n) ∉ S') → (∀ f ∈ r.concs, jFact T A B Q L (aNF (f.subst σ))) → (∀ f ∈ S, jFact T A B P K (aNF f) → (∀ n ∈ Q, n ∉ P → ∀ t ∈ (aNF f).args, mClean n t) → jFact T A B Q L (aNF f)) → jState T A B Q L S' ns := by
    intro T A B P K Q L S S' ρ r σ ns h hr he hs hav hp hk hl hdif hnew hc hext
    refine ⟨hl,?_,?_⟩
    · intro n hn
      by_cases hn' : n ∈ P
      · obtain ⟨hns,hno⟩ := hs.2.1 n hn'
        refine ⟨hns,fun hs' => ?_⟩
        rcases h.mem_succ hs' with ho|hc'
        · exact hno ho
        · exact a_no_fr_concs hr σ he _ hc' rfl
      · obtain ⟨hns,_,hno⟩ := hnew n hn hn'; exact ⟨hns,hno⟩
    · intro f hf
      rcases a_post_mem h he f hf with ho|⟨g,hg,hh⟩
      · apply hext f ho (hs.2.2 f ho)
        intro n hn hn' t ht
        obtain ⟨_,hFr,hno⟩ := hnew n hn hn'
        exact hav n (.inr hFr) f ho (fun heq => hno (heq ▸ hf)) t ht
      · rw [hh]; exact hc g hg

theorem j_fresh : ∀ {T A B P K S S' ns n}, aFreshPost S S' n → wF n ∉ ns → jState T A B P K S ns → jState T A B P K S' (wF n :: ns) := by
    intro T A B P K S S' ns n hs hn hstate
    have hmem : ∀ f : Fact, f ∈ S' ↔ f ∈ S ∨ f = frFact (wF n) := by intro f; rw [← Multiset.mem_coe,hs]; simp
    refine ⟨hstate.1,?_,?_⟩
    · intro k hk
      obtain ⟨hkns,hno⟩ := hstate.2.1 k hk
      refine ⟨List.mem_cons_of_mem _ hkns,?_⟩
      intro hh; rcases (hmem _).mp hh with ho | eq
      · exact hno ho
      · have e : k = n := by simpa [frFact,wF] using eq
        exact hn (e ▸ hkns)
    · intro f hf
      rcases (hmem f).mp hf with ho|rfl
      · exact hstate.2.2 f ho
      · rw [a_nf_fr]
        intro t ht
        rw [List.mem_singleton.mp ht]
        exact (j_const.2 T P K n).2 (fun hm => hn (hstate.2.1 n hm).1)

theorem j_fact_extend : ∀ {T A B P K Q L f}, P ⊆ Q → K ⊆ L → L ⊆ Q → (∀ n ∈ L, n ∉ K → n ∉ P) → jFact T A B P K f → (∀ n ∈ Q, n ∉ P → ∀ t ∈ f.args, mClean n t) → jFact T A B Q L f := by
    intro T A B P K Q L f hp hk hl hd hf hc
    rw [jFact.eq_1] at hf ⊢
    generalize f.symbol.name = name at hf ⊢
    generalize f.args = args at hf hc ⊢
    have up : ∀ t ∈ args, jClean T P K t → jClean T Q L t := fun t ht hu => j_clean_extend hp hk t hu (fun n hn hno => hc n hn hno t ht)
    have notF : ∀ n, wF n ∈ args → n ∉ P → n ∉ Q := fun n ht hno hn => hc n hn hno _ ht (Set.mem_singleton _)
    have notPK : ∀ n, wPK (wF n) ∈ args → n ∉ K → n ∉ L := by
      intro n ht hno hn
      exact (m_clean_app n ⟨"pk",1⟩ _).1 (hc n (hl hn) (hd n hn hno) _ ht) (wF n) (by simp) (Set.mem_singleton _)
    have ch : ∀ src dst t : Term, args = [src,dst,t] →
      (jClean T P K src ∧ jClean T P K dst ∧ jClean T P K t ∧ (src ≠ B ∨ ¬ bTag "cre" t ∨ cCred P t)) →
      (jClean T Q L src ∧ jClean T Q L dst ∧ jClean T Q L t ∧ (src ≠ B ∨ ¬ bTag "cre" t ∨ cCred Q t)) := by
      rintro src dst t rfl ⟨hs,hd',ht,h⟩
      refine ⟨up _ (by simp) hs,up _ (by simp) hd',up _ (by simp) ht,?_⟩
      rcases h with h|h|⟨a,b,c,s,z,he,hsk⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨a,b,c,s,z,he,c_tsk_extend hp hsk⟩)
    split
    · obtain ⟨n,rfl,hn⟩ := hf
      exact ⟨n,rfl,⟨fun h => by_contra (fun hi => notF n (by simp) (fun e => hi (hn.mp e)) h), fun e => hp (hn.mpr e)⟩⟩
    · obtain ⟨n,rfl,hn⟩ := hf; exact ⟨n,rfl,fun e => hp (hn e)⟩
    · obtain ⟨n,rfl,hn,hn'⟩ := hf
      refine ⟨n,rfl,⟨?_,fun e => hk (hn.mpr e)⟩,fun e => notF n (by simp) (hn' e)⟩
      intro h; by_contra hi
      exact notF n (by simp) (hd n h (fun e => hi (hn.mp e))) (hl h)
    · obtain ⟨n,rfl,hn⟩ := hf
      exact ⟨n,rfl,⟨fun h => by_contra (fun hi => notPK n (by simp) (fun e => hi (hn.mp e)) h),fun e => hk (hn.mpr e)⟩⟩
    · rcases hf with ⟨e,ht⟩|⟨e,ht⟩
      · exact .inl ⟨e,c_tsk_extend hp ht⟩
      · exact .inr ⟨e,up _ (by simp) ht⟩
    · trivial
    · exact ⟨hf.1,up _ (by simp) hf.2⟩
    · exact ch _ _ _ rfl hf
    · exact ch _ _ _ rfl hf
    · exact ch _ _ _ rfl hf
    · split at hf
      all_goals first | exact fun t ht => up t ht (hf t ht) | (exfalso; solve_by_elim [rfl])

theorem j_bad_credential : ∀ {P K : Set String} {r p q : Term} {n : String}, n ∈ P → cMarked P q → ¬ jClean (wMult (wMult r (wF n)) q) P K (wPlus (wMult (wF n) (wMult r p)) (wMult (wMult r (wF n)) q)) := by
    intro P K r p q n hn hq h
    let T := wMult (wMult r (wF n)) q
    have ht : jTail T P K T := by
      simpa [T,wPlus,wMult,wA,j_clean_app,cFresh,cPrf,j_const.2,hn] using (show jClean T P K T ∨ jTail T P K T from ((j_clean_app T P K ⟨"plus",2⟩ _).1 h).2)
    rcases ht with ⟨k,hk,a,b,c,d,e,s,he⟩ | ⟨k,x,z,he,hz|hne⟩
    · simp [T,wMult,wA] at he
    · have e := (List.cons.inj (List.cons.inj (Term.app.inj he).2).2).1
      exact hz (e ▸ hq)
    · exact hne rfl

theorem j_matched_cre : ∀ {acts : List Fact} {ρ : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (rule_AS_JOIN_FOUR.subst σ) → σ.valuation thy.sig → aStepCheck acts → ∃ τ : Subst, mNorm (σ ⟨"A",.msg⟩) = wSymA.subst τ ∧ mNorm (σ ⟨"B",.msg⟩) = wSymB.subst τ ∧ mNorm (σ ⟨"C",.msg⟩) = wSymC.subst τ ∧ mNorm (σ ⟨"D",.msg⟩) = wSymD.subst τ ∧ mNorm (σ ⟨"ipk",.msg⟩) = (wPK (wVar "isk")).subst τ := by
    classical
    intro acts ρ σ ha he hv hok
    have hn := c_eq_check ha he hv hok (x := aVerify) (y := wAccept) (by simp [rule_AS_JOIN_FOUR]) (by decide +kernel) (by decide +kernel)
    simp only [Term.subst_app',Term.subst_var',List.map_cons,List.map_nil,m_norm_app] at hn
    let xs := [mNorm (σ ⟨"A",.msg⟩),mNorm (σ ⟨"B",.msg⟩),mNorm (σ ⟨"C",.msg⟩),mNorm (σ ⟨"D",.msg⟩),mNorm (σ ⟨"ipk",.msg⟩)]
    change mFn ⟨"verifyCre",5⟩ xs = mFn ⟨"accept",0⟩ [] at hn
    rw [m_fn_plain ⟨"accept",0⟩ [] (by decide)] at hn
    by_cases hh : ∃ e ∈ thy.equations, ∃ τ : Subst, e.lhs.subst τ = .app ⟨"verifyCre",5⟩ xs
    · obtain ⟨e,he,τ,ht⟩ := hh
      have hr : (mRoot e).name = "verifyCre" := by
        rw [(m_eq_root e he).1,Term.subst_app'] at ht
        exact congrArg FunctionSymbol.name (Term.app.inj ht).1
      have heq : e = wAxCre := by
        simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
        rcases he with h|h|h|h|h|h|h|h|h|h <;> subst e <;> first | rfl | (simp [mRoot] at hr)
      subst e
      have hh' := (Term.app.inj ht).2.symm
      change xs = List.map (Term.subst τ) [wSymA,wSymB,wSymC,wSymD,wPK (wVar "isk")] at hh'
      exact ⟨τ,by simpa only [xs,List.map_cons,List.map_nil,List.cons.injEq,and_true] using hh'⟩
    · unfold mFn at hn
      rw [dif_neg hh] at hn
      have hh' := congrArg (fun t => match t with | .app f _ => f.name | _ => "") hn
      change "verifyCre" = "accept" at hh'
      simp at hh'

theorem j_calc_match : ∀ {T P K n p q v w ipk ni}, v = wA "H2" [wPK (wF n),p,q,mFn ⟨"calcU",1⟩ [wMinus (wMult w p) (wMult v q)],ipk,ni] → jClean T P K w → (∃ s, q = wMult p s) ∧ (cMarked P q → n ∈ K) := by
    classical
    intro T P K n p q v w ipk ni hv hw
    let z := wMinus (wMult w p) (wMult v q)
    by_cases h : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app ⟨"calcU",1⟩ [z]
    · obtain ⟨e,he,τ,ht⟩ := h
      have hr : (mRoot e).name = "calcU" := by
        rw [(m_eq_root e he).1,Term.subst_app'] at ht
        exact congrArg FunctionSymbol.name (Term.app.inj ht).1
      have heq : e = wAxU := by
        simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
        rcases he with h|h|h|h|h|h|h|h|h|h <;> subst e <;> first | rfl | (simp [mRoot] at hr)
      subst e
      have ht' : wMinus (wMult (wSymJW.subst τ) (τ ⟨"P1",.msg⟩)) (wMult (wSymJV.subst τ) (wSymQ.subst τ)) = z := (List.cons.inj (Term.app.inj ht).2).1
      have hargs := (Term.app.inj ht').2
      change [wMult (wSymJW.subst τ) (τ ⟨"P1",.msg⟩),wMult (wSymJV.subst τ) (wSymQ.subst τ)] = [wMult w p,wMult v q] at hargs
      have h1 := (Term.app.inj (List.cons.inj hargs).1).2
      have hW := (List.cons.inj h1).1
      have hp := (List.cons.inj (List.cons.inj h1).2).1
      have h2 := (Term.app.inj (List.cons.inj (List.cons.inj hargs).2).1).2
      change [wSymJV.subst τ,wSymQ.subst τ] = [v,q] at h2
      have hV := (List.cons.inj h2).1
      have hQ := (List.cons.inj (List.cons.inj h2).2).1
      refine ⟨⟨wSymTsk.subst τ,?_⟩,?_⟩
      · rw [← hQ,← hp]; rfl
      · rintro ⟨p',s,hqs,hs⟩
        have hS : wSymTsk.subst τ = s := (List.cons.inj (List.cons.inj (Term.app.inj (hQ.trans hqs)).2).2).1
        have hpk : wPK (τ ⟨"sk_ek",.msg⟩) = wPK (wF n) := (List.cons.inj (Term.app.inj (hV.trans hv)).2).1
        have hsk := (List.cons.inj (Term.app.inj hpk).2).1
        rw [← hW] at hw
        change jClean T P K (wPlus (τ ⟨"uu",.msg⟩) (wMult (wA "H2" [wPK (τ ⟨"sk_ek",.msg⟩),τ ⟨"P1",.msg⟩,wSymQ.subst τ,wSymU.subst τ,wPK (τ ⟨"isk",.msg⟩),τ ⟨"ni",.msg⟩]) (wSymTsk.subst τ))) at hw
        rw [hsk,hS] at hw
        have hnc : ¬ jClean T P K s := by
          obtain ⟨k,hk,a,b,rfl⟩ := hs
          simp [wA,j_clean_app,j_const.2,hk]
        rcases ((j_heads T P K).2.1 _ _).1 hw |>.2 with hc | ht
        · have hb := ((j_heads T P K).1 ⟨"H2",6⟩ _ _ (by decide)).1 hc |>.2
          exact (hnc hb).elim
        · rcases ht with ⟨k,hk,a,b,c,d,e,z,he⟩ | ⟨k,r,q,he,_⟩
          · have hx := (List.cons.inj (Term.app.inj (List.cons.inj (Term.app.inj he).2).1).2).1
            have hy := (List.cons.inj (Term.app.inj hx).2).1
            exact (Const.fresh.inj (Term.const.inj hy)).symm ▸ hk
          · simp [wMult,wA] at he
    · have hf : mFn ⟨"calcU",1⟩ [z] = .app ⟨"calcU",1⟩ [z] := by unfold mFn; rw [dif_neg h]
      change v = wA "H2" [wPK (wF n),p,q,mFn ⟨"calcU",1⟩ [z],ipk,ni] at hv
      rw [hf] at hv
      have h1 := c_size_arg ⟨"multp",2⟩ [v,q] v (by simp)
      have h2 := c_size_arg ⟨"minus",2⟩ [wMult w p,wMult v q] (wMult v q) (by simp)
      have h3 := c_size_arg ⟨"calcU",1⟩ [z] z (by simp)
      have h4 := c_size_arg ⟨"H2",6⟩ [wPK (wF n),p,q,.app ⟨"calcU",1⟩ [z],ipk,ni] (.app ⟨"calcU",1⟩ [z]) (by simp)
      change sizeOf v < sizeOf (wMult v q) at h1
      change sizeOf (wMult v q) < sizeOf z at h2
      have hh := h1.trans (h2.trans (h3.trans h4))
      change sizeOf v < sizeOf (wA "H2" [wPK (wF n),p,q,.app ⟨"calcU",1⟩ [z],ipk,ni]) at hh
      rw [← hv] at hh
      exact (Nat.lt_irrefl _ hh).elim

theorem j_fn_safe : ∀ T P K f ts, (∀ t ∈ ts, jClean T P K t) → jClean T P K (mFn f ts) := by
    classical
    intro T P K f ts h
    by_cases hm : ∃ e ∈ thy.equations, ∃ σ : Subst, e.lhs.subst σ = .app f ts
    · obtain ⟨e,he,σ,hs⟩ := hm
      rw [m_fn_rewrite e he σ f ts hs]
      rw [(m_eq_root e he).1,Term.subst_app'] at hs
      rw [← (Term.app.inj hs).2] at h
      obtain ⟨hm,hplus,hs,hpair,ha,hminus⟩ := j_heads T P K
      have hsign : ∀ j z : Term, jClean T P K (wMinus (wMult (wSymResp.subst σ) j) z) → jClean T P K (wMult (σ ⟨"randS1",.msg⟩) j) := by
        intro j z hz
        have hl := (hminus _ _).1 hz |>.1
        change jClean T P K (wMult (.app ⟨"s",2⟩ _) j) at hl
        obtain ⟨hr,hj⟩ := (hm _ _ _ (by decide)).1 hl
        have hrr := (hs _ _).1 hr
        exact j_build T P K _ _ (by simpa using And.intro hrr hj)
      simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (hpair _ _).1 (h _ List.mem_cons_self) |>.1
      · exact (hpair _ _).1 (h _ List.mem_cons_self) |>.2
      · exact (ha _ _).1 (h _ List.mem_cons_self) |>.1
      · exact j_build T P K _ [] (by simp)
      · change _ at h
        have hy := h _ List.mem_cons_self
        change jClean T P K (wMinus (wMult (wSymJW.subst σ) (σ ⟨"P1",.msg⟩)) (wMult (wSymJV.subst σ) (wSymQ.subst σ))) at hy
        have hl := (hminus _ _).1 hy |>.1
        change jClean T P K (wMult (.app ⟨"plus",2⟩ _) _) at hl
        obtain ⟨hleft,hp1⟩ := (hm _ _ _ (by decide)).1 hl
        have huu := (hplus _ _).1 hleft |>.1
        exact j_build T P K ⟨"U",2⟩ [σ ⟨"uu",.msg⟩,σ ⟨"P1",.msg⟩] (by simpa using And.intro huu hp1)
      · exact j_build T P K _ [] (by simp)
      · exact j_build T P K _ [] (by simp)
      · exact hsign (σ ⟨"J",.msg⟩) (wMult (wSymSH.subst σ) (wSymK.subst σ)) (h _ List.mem_cons_self)
      · exact hsign (wSymS.subst σ) (wMult (wSymSH.subst σ) (wSymW.subst σ)) (h _ List.mem_cons_self)
      · exact j_build T P K _ [] (by simp)
    · unfold mFn; rw [dif_neg hm]; exact j_build T P K _ _ h

theorem j_md : ∀ {T A B P K r σ}, r ∈ MD.MDRules thy.sig → bVals (fun v => mNorm (σ v)) → jPre T A B P K r (fun v => mNorm (σ v)) → (∀ f ts, (∀ t ∈ ts, jClean T P K t) → jClean T P K (mFn f ts)) → ∀ f ∈ r.concs, jFact T A B P K (aNF (f.subst σ)) := by
    intro T A B P K r σ hr hv hp hFun f hf
    simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
    rcases hr with (((rfl|rfl|rfl|rfl))|⟨g,hg,rfl⟩)
    · simp [MD.out] at hf; subst f
      exact hp ⟨⟨"Out",false,1⟩,[MD.x 0]⟩ (by simp [MD.out])
    · simp [MD.inn] at hf; subst f
      exact hp (kFact (MD.x 0)) (by simp [MD.inn])
    · simp [MD.fresh] at hf; subst f
      exact hp (frFact (MD.x 0 .fresh)) (by simp [MD.fresh])
    · simp [MD.pub] at hf; subst f
      intro t ht
      have ht' : t = mNorm (σ ⟨"x.0",.pub⟩) := List.mem_singleton.mp ht
      obtain ⟨s,hs⟩ := hv.1 ⟨"x.0",.pub⟩ rfl
      change mNorm (σ ⟨"x.0",.pub⟩) = wP s at hs
      rw [ht',hs]; exact j_const.1 _ _ _ _
    · simp [MD.fn] at hf; subst f
      have hFn : jClean T P K (mNorm (.app g ((MD.args g.arity).map (Term.subst σ)))) := by
        rw [m_norm_app]
        apply hFun
        intro a ha
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        have h := hp (kFact u) (by simpa only [MD.fn,Multiset.mem_coe] using List.mem_map_of_mem (f := kFact) hu)
        have hh := h (u.subst (fun v => mNorm (σ v))) (by simp [Fact.subst,kFact])
        simp only [MD.args,List.mem_map] at hu
        obtain ⟨j,_,rfl⟩ := hu
        exact hh
      intro t ht
      simp [aNF,Fact.subst,kFact] at ht
      subst t
      exact hFn

theorem j_labels : ∀ {A B N : Term} {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → ρ.EqE thy.equations thy.sig (r.subst σ) → jNoSource A B N [acts] → (r = rule_ISSUER_KEY_REVEAL → mNorm (σ aIssuerVar) ≠ A) ∧ (r = rule_PLATFORM_CORRUPT → mNorm (σ bPSVar) ≠ B) ∧ (r = rule_REVEAL_TSK → mNorm (σ bPSVar) ≠ B) ∧ (r = rule_ISSUER_JOIN_TWO → mNorm (σ aIssuerVar) ≠ A ∨ mNorm (σ bPSVar) ≠ B ∨ nPayload (fun v => mNorm (σ v)) ≠ N) := by
    classical
    intro A B N acts ρ r σ ha he hno
    have hact := (a_acts_mem ha he).2
    have hone : ∀ tag p v, wOne tag (.var v) ∈ r.acts → mNorm (σ v) = p → ∃ g ∈ acts, cLabel tag p g := by
      intro tag p v hf h
      obtain ⟨g,hg,heq⟩ := hact _ hf
      refine ⟨g,hg,congrArg FactSymbol.name heq.1.symm,?_⟩
      rw [← a_nf_eq heq]
      exact congrArg (fun x => [x]) h
    refine ⟨?_,?_,?_,?_⟩
    · rintro rfl h
      obtain ⟨g,hg,hl⟩ := hone "IssuerKeyReveal" A aIssuerVar (by simp [rule_ISSUER_KEY_REVEAL,aIssuerVar]) h
      exact hno acts (by simp) g hg (.inl hl)
    · rintro rfl h
      obtain ⟨g,hg,hl⟩ := hone "RevealEK" B bPSVar (by simp [rule_PLATFORM_CORRUPT,bPSVar]) h
      exact hno acts (by simp) g hg (.inr (.inl hl))
    · rintro rfl h
      obtain ⟨g,hg,hl⟩ := hone "RevealTsk" B bPSVar (by simp [rule_REVEAL_TSK,bPSVar,Multiset.mem_coe]) h
      exact hno acts (by simp) g hg (.inr (.inr (.inl hl)))
    · rintro rfl
      by_contra hh
      push_neg at hh
      let f := bRunningTemplate Term.var
      have hf : f ∈ rule_ISSUER_JOIN_TWO.acts := by simp [f,rule_ISSUER_JOIN_TWO,wPack,wPair,wPlus,wMult,wA,aIssuerVar,bPSVar,Multiset.mem_coe]
      obtain ⟨g,hg,hge⟩ := hact f hf
      apply hno acts (by simp) g hg
      right; right; right
      rw [← a_nf_eq hge, b_fact_plain f σ (by dsimp [f]; decide +kernel)]
      change anonThree "Running" (mNorm (σ bPSVar)) (mNorm (σ aIssuerVar)) (nPayload (fun v => mNorm (σ v))) = _
      rw [hh.1, hh.2.1, hh.2.2]

theorem j_join_two : ∀ {A B P K τ p0 r0 i0 s0}, (τ aIssuerVar ≠ A ∨ τ bPSVar ≠ B ∨ nPayload τ ≠ jPayload p0 r0 i0 (wMult p0 s0)) → cJoinReduced τ → jPre (wMult (wMult r0 i0) (wMult p0 s0)) A B P K rule_ISSUER_JOIN_TWO τ → jPost (wMult (wMult r0 i0) (wMult p0 s0)) A B P K rule_ISSUER_JOIN_TWO τ := by
    classical
    intro A B P K τ p0 r0 i0 s0 hRun hEq hp
    let T := wMult (wMult r0 i0) (wMult p0 s0)
    change jPre T A B P K rule_ISSUER_JOIN_TWO τ at hp
    change jPost T A B P K rule_ISSUER_JOIN_TWO τ
    simp [jPre,jPost,rule_ISSUER_JOIN_TWO,jFact,Fact.subst,j_clean_app,j_const.1,Multiset.mem_coe] at hp ⊢
    obtain ⟨n,hk,hkn⟩ := hp.2.2.2.2.2.2
    obtain ⟨i,his,hii⟩ := hp.2.2.2.1
    have hcre := hp.2.2.1
    have hP1 := hp.2.2.2.2.2.1.2
    have hq := hp.1.1
    have hw := hp.1.2.2.1
    let rr := τ ⟨"creRandom",.fresh⟩
    let pp := τ ⟨"P1",.msg⟩
    let kk := τ ⟨"isk",.msg⟩
    let qq := τ ⟨"Q2",.msg⟩
    have hc : jClean T P K (wMult rr pp) := j_build _ _ _ _ _ (by simpa using And.intro hcre hP1)
    have hb : jClean T P K (wMult kk (wMult rr pp)) := (j_clean_app T P K ⟨"multp",2⟩ _).2 (.inl ⟨.inr (.inl ⟨i,his⟩),hc⟩)
    have hpkey : jClean T P K (τ ⟨"pk_ek",.msg⟩) := by rw [hk]; simp [wPK,wA,j_clean_app]
    have htail : jClean T P K (wMult (wMult rr kk) qq) ∨ jTail T P K (wMult (wMult rr kk) qq) := by
      by_cases hi : τ aIssuerVar = A
      · right; right
        refine ⟨i,rr,qq,by dsimp [kk]; rw [his],?_⟩
        by_contra hbad
        push_neg at hbad
        unfold cJoinReduced at hEq
        rw [hk] at hEq
        obtain ⟨⟨s,hs⟩,hkey⟩ := j_calc_match hEq hw
        have hps := hkn.mp (hkey hbad.1)
        have ht : (rr = r0 ∧ kk = i0) ∧ (pp = p0 ∧ s = s0) := by
          have hh := hbad.2
          change wMult (wMult rr kk) qq = wMult (wMult r0 i0) (wMult p0 s0) at hh
          rw [show qq = wMult pp s from hs] at hh
          simpa [wMult,wA] using hh
        have hpay : nPayload τ = jPayload p0 r0 i0 (wMult p0 s0) := by
          change jPayload pp rr kk qq = _
          rw [show qq = wMult pp s from hs,ht.1.1,ht.1.2,ht.2.1,ht.2.2]
        exact hRun.elim (fun h => h hi) (fun h => h.elim (fun h => h hps) (fun h => h hpay))
      · have hck : jClean T P K kk := by dsimp [kk]; rw [his]; exact (j_const.2 T P K i).2 (fun h => hi (hii.mp h))
        have hh : jClean T P K (wMult rr kk) := j_build _ _ _ _ _ (by simpa using And.intro hcre hck)
        exact .inl (j_build _ _ _ _ _ (by simpa using And.intro hh hq))
    have hC := (j_heads T P K).2.1 _ _ |>.2 ⟨hb,htail⟩
    have hh := And.intro (And.intro hc (And.intro hb hC)) hpkey
    simpa [rr,pp,kk,qq,wMult,wPlus,wA,j_clean_app] using hh

theorem j_seed_post : ∀ {T A B P K τ n}, bVals τ → τ cSeedVar = wF n → (n ∈ P ↔ τ bPSVar = B) → (∀ f ∈ rule_PS_JOIN_ONE.prems, f = frFact (.var cSeedVar) ∨ jFact T A B P K (f.subst τ)) → jPost T A B P K rule_PS_JOIN_ONE τ := by
    intro T A B P K τ n hv hn hmem hp
    have hpub : ∀ s : String, jClean T P K (τ ⟨s,.pub⟩) := by
      intro s; obtain ⟨p,he⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [he]; exact j_const.1 _ _ _ _
    have hp' := hp
    simp [rule_PS_JOIN_ONE,Multiset.mem_coe,frFact,cSeedVar,bPSVar,Fact.subst,jFact,j_clean_app,b_tag_simp.2,j_const.1,hpub] at hp'
    let P1 := τ ⟨"P1",.msg⟩
    let S := wA "PRF" [τ cSeedVar,τ ⟨"Ki",.msg⟩,τ ⟨"cnt",.fresh⟩]
    let Q := wMult P1 S
    let pk := wPK (τ ⟨"sk_ek",.msg⟩)
    let V := wA "H2" [pk,P1,Q,wA "U" [τ ⟨"u",.fresh⟩,P1],τ ⟨"ipk",.msg⟩,τ ⟨"ni",.msg⟩]
    let W := wPlus (τ ⟨"u",.fresh⟩) (wMult V S)
    have hu := hp'.2.2.2.2.2.2
    have hP1 := hp'.2.2.2.2.2.1
    have hcnt := hp'.2.1
    have hKi := hp'.2.2.1
    have hk := hp'.2.2.2.1
    have hipk := hp'.2.2.2.2.1
    have hkm := hp'.1.1
    have hni := hp'.1.2
    have hPk : jClean T P K pk := by simp [pk,wPK,wA,j_clean_app]
    have hPRF : cPrf S := ⟨_,_,_,rfl⟩
    have hQ : jClean T P K Q := (j_clean_app T P K ⟨"multp",2⟩ _).2 (Or.inr ⟨hP1.2,hP1.1,hPRF⟩)
    have hIP : jClean T P K (τ ⟨"ipk",.msg⟩) := by obtain ⟨j,hj,_⟩ := hipk; rw [hj]; simp [wPK,wA,j_clean_app]
    have hU : jClean T P K (wA "U" [τ ⟨"u",.fresh⟩,P1]) := j_build _ _ _ _ _ (by simpa using And.intro hu hP1.2)
    have hV : jClean T P K V := j_build _ _ _ _ _ (by simpa [V] using And.intro hPk ⟨hP1.2,hQ,hU,hIP,hni⟩)
    have hS : τ bPSVar ≠ B → jClean T P K S := by
      intro h; exact j_build _ _ _ _ _ (by simpa [S,hn] using And.intro ((j_const.2 T P K n).2 (fun hn => h (hmem.mp hn))) ⟨hKi,hcnt⟩)
    have hW : jClean T P K W := by
      apply (j_heads T P K).2.1 _ _ |>.2
      refine ⟨hu,?_⟩
      by_cases h : τ bPSVar = B
      · obtain ⟨j,hj,hj'⟩ := hk
        have hpk : pk = wPK (wF j) := congrArg wPK hj
        exact Or.inr (Or.inl ⟨j,hj'.1.mpr h,_,_,_,_,_,S,by dsimp [V]; rw [hpk]⟩)
      · exact Or.inl (j_build _ _ _ _ _ (by simpa using And.intro hV (hS h)))
    intro f hf
    simp only [rule_PS_JOIN_ONE,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with e|e|e|e <;> subst f
    · let data := wPack [wP "PS_RESP_OUT",Q,V,W] (wA "MAC" [wPack [wP "gamma",P1,Q,V] W,τ ⟨"km",.msg⟩])
      change jClean T P K (τ bPSVar) ∧ jClean T P K (τ ⟨"AS",.pub⟩) ∧ jClean T P K data ∧ (τ bPSVar ≠ B ∨ ¬ bTag "cre" data ∨ cCred P data)
      refine ⟨hpub _,hpub _,?_,Or.inr (Or.inl ?_)⟩
      · simp only [data,wPack,List.foldr_cons,List.foldr_nil,(j_heads T P K).2.2.2.1]
        refine ⟨j_const.1 T P K _,hQ,hV,hW,j_build _ _ _ _ _ ?_⟩
        simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true,wPack,List.foldr_cons,List.foldr_nil,(j_heads T P K).2.2.2.1]
        exact ⟨⟨j_const.1 T P K _,hP1.2,hQ,hV,hW⟩,hkm⟩
      · simp [data,wPack,wPair,wA,b_tag_simp.1]
    · trivial
    · change ∀ t ∈ [τ bPSVar,τ ⟨"cnt",.fresh⟩], jClean T P K t
      simpa only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true] using And.intro (hpub "PS") hcnt
    · change (τ bPSVar = B ∧ cTsk P S) ∨ (τ bPSVar ≠ B ∧ jClean T P K S)
      by_cases h : τ bPSVar = B
      · exact Or.inl ⟨h,n,hmem.mpr h,τ ⟨"Ki",.msg⟩,τ ⟨"cnt",.fresh⟩,by simp only [S,hn]⟩
      · exact Or.inr ⟨h,hS h⟩

theorem j_seed_step : ∀ {T A B P K S S' ρ} {σ : Subst} {ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_PS_JOIN_ONE.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → jState T A B P K S ns → ∃ Q L, jState T A B Q L S' ns := by
    intro T A B P K S S' ρ σ ns h he hv hb hav hs
    have hr0 : rule_PS_JOIN_ONE ∈ thy.rules := by simp [thy]
    have hr := Theory.mem_allRules_of_mem hr0
    obtain ⟨n,hn⟩ := a_fresh_val σ hv cSeedVar rfl
    let τ : Subst := fun v => mNorm (σ v)
    have hτ : τ cSeedVar = wF n := by simp [τ,hn,a_nf_const]
    let seed := frFact (.var cSeedVar)
    have hseed : seed ∈ rule_PS_JOIN_ONE.prems := by simp [seed,rule_PS_JOIN_ONE,frFact,Multiset.mem_coe]
    have hnf : aNF (seed.subst σ) = frFact (wF n) := by simp [seed,frFact,Fact.subst,aNF,hn,a_nf_const]
    obtain ⟨hns,hfr,hfr'⟩ := b_resource h hr he hb ⟨seed,hseed,hnf⟩
    let Q := bGrow P n (τ bPSVar = B)
    have hnP : n ∉ P := fun h => (hs.2.1 n h).2 hfr
    have hPQ : P ⊆ Q := fun _ h => b_grow_mem.mpr (.inl h)
    have hKQ : K ⊆ Q := fun _ h => hPQ (hs.1 h)
    have hd : ∀ n ∈ K, n ∉ K → n ∉ P := fun _ h h' => (h' h).elim
    have hnew : ∀ j ∈ Q, j ∉ P → j = n := by
      intro j hj hj'; exact (b_grow_mem.mp hj).elim (fun ho => (hj' ho).elim) And.left
    have hpre : ∀ f ∈ rule_PS_JOIN_ONE.prems, f = seed ∨ jFact T A B Q K (f.subst τ) := by
      intro f hf
      by_cases hfe : f = seed
      · exact .inl hfe
      right
      obtain ⟨g,_,hg,hgn⟩ := a_prem h he f hf
      have hneq : g ≠ frFact (wF n) := by
        rintro rfl
        exact c_fr_pairs h he hb hfe hf hseed (hgn.symm.trans (a_nf_fr n)) hnf
      have hl : ∀ j ∈ Q, j ∉ P → ∀ t ∈ (aNF g).args, mClean j t := by
        intro j hj hj'; rw [hnew j hj hj']; exact hav n (.inr hfr) g hg hneq
      have h' := j_fact_extend hPQ (fun _ hn => hn) hKQ hd (hs.2.2 g hg) hl
      rwa [hgn,b_fact_plain f σ ((m_rules_ok _ hr).2.2.1 f hf)] at h'
    have hmem : n ∈ Q ↔ τ bPSVar = B := by simp [Q,b_grow_mem,hnP]
    have hc := j_seed_post (T := T) (A := A) (B := B) (P := Q) (K := K) (b_norm_vals σ hv) hτ hmem hpre
    refine ⟨Q,K,j_update h hr he hs hav hPQ (fun _ h => h) hKQ hd ?_ ?_ (fun _ _ hf hcl => j_fact_extend hPQ (fun _ hn => hn) hKQ hd hf hcl)⟩
    · intro j hj hj'; have e := hnew j hj hj'; subst j; exact ⟨hns,hfr,hfr'⟩
    · intro f hf; rw [b_fact_plain f σ (b_protocol_plain _ hr0 f hf)]; exact hc f hf

theorem j_platform_setup : ∀ {T A B P K S S' ρ} {σ : Subst} {ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_PLATFORM_SETUP.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → jState T A B P K S ns → ∃ Q L, jState T A B Q L S' ns := by
    intro T A B P K S S' ρ σ ns h he hv hb hav hstate
    have hr0 : rule_PLATFORM_SETUP ∈ thy.rules := by simp [thy]
    have hr := Theory.mem_allRules_of_mem hr0
    obtain ⟨i,hi⟩ := a_fresh_val σ hv ⟨"sk_ek",.fresh⟩ rfl
    obtain ⟨ps,hps⟩ := m_is_pub σ hv ⟨"PS",.pub⟩ rfl
    obtain ⟨as',has⟩ := m_is_pub σ hv ⟨"AS",.pub⟩ rfl
    have hnorm : aNF ((frFact (.var ⟨"sk_ek",.fresh⟩)).subst σ) = frFact (wF i) := by simp [aNF,Fact.subst,frFact,hi,a_nf_const]
    obtain ⟨hns,hfr,hfr'⟩ := b_resource h hr he hb ⟨_,by simp [rule_PLATFORM_SETUP,frFact],hnorm⟩
    let Q := bGrow P i (wP ps = B)
    let L := bGrow K i (wP ps = B)
    have hiP : i ∉ P := fun hh => (hstate.2.1 i hh).2 hfr
    have hp : P ⊆ Q := fun n hn => b_grow_mem.mpr (.inl hn)
    have hk : K ⊆ L := fun n hn => b_grow_mem.mpr (.inl hn)
    have hl : L ⊆ Q := by
      intro n hn; rcases b_grow_mem.mp hn with hh|hh
      · exact hp (hstate.1 hh)
      · exact b_grow_mem.mpr (.inr hh)
    have hd : ∀ n ∈ L, n ∉ K → n ∉ P := by
      intro n hn hn'; rcases b_grow_mem.mp hn with hh|⟨rfl,_⟩
      · exact (hn' hh).elim
      · exact hiP
    refine ⟨Q,L,j_update h hr he hstate hav hp hk hl hd ?_ ?_ (fun _ _ hf hcl => j_fact_extend hp hk hl hd hf hcl)⟩
    · intro n hn hn'
      rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
      · exact (hn' hh).elim
      · exact ⟨hns,hfr,hfr'⟩
    · have hmem : i ∈ L ↔ wP ps = B := by simp [L,b_grow_mem,show i ∉ K from fun h => hiP (hstate.1 h)]
      have hmem' : i ∈ Q ↔ wP ps = B := by simp [Q,b_grow_mem,hiP]
      intro f hf
      rw [b_fact_plain f σ (b_protocol_plain _ hr0 f hf)]
      simp only [rule_PLATFORM_SETUP,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with e|e|e|e|e|e <;> subst f <;> simp [Fact.subst,jFact,hi,hps,has,a_nf_const,j_clean_app,j_const.1,wPK,wA,wF,hmem]
      exact fun hp hi => hp (hmem'.mp hi)

theorem j_issuer_setup : ∀ {T A B P K S S' ρ} {σ : Subst} {ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_ISSUER_SETUP.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → jState T A B P K S ns → ∃ Q L, jState T A B Q L S' ns := by
    intro T A B P K S S' ρ σ ns h he hv hb hav hstate
    have hr : rule_ISSUER_SETUP ∈ thy.protocol := Theory.mem_allRules_of_mem (by simp [thy])
    obtain ⟨k,p,i,b,I,hk,hp,hi,hbot,hI,hc⟩ := a_setup_concs σ hv
    obtain ⟨hns,hfr,hfr',hki,hpi,hbi⟩ := a_setup_resource h he hv hb hk hp hi hbot
    let Q := bGrow P i (wP I = A)
    have hiP : i ∉ P := fun hh => (hstate.2.1 i hh).2 hfr
    have hPQ : P ⊆ Q := fun n hn => b_grow_mem.mpr (.inl hn)
    have hKQ : K ⊆ Q := fun n hn => hPQ (hstate.1 hn)
    have hd : ∀ n ∈ K, n ∉ K → n ∉ P := fun _ hn hn' => (hn' hn).elim
    refine ⟨Q,K,j_update h hr he hstate hav hPQ (fun _ hn => hn) hKQ hd ?_ ?_ (fun _ _ hf hcl => j_fact_extend hPQ (fun _ hn => hn) hKQ hd hf hcl)⟩
    · intro n hn hno
      rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
      · exact (hno hh).elim
      · exact ⟨hns,hfr,hfr'⟩
    · have hpre := j_pre h hr he hstate
      change σ ⟨"isk",.fresh⟩ = _ at hi
      simp [jPre,rule_ISSUER_SETUP,jFact,Fact.subst,Multiset.mem_coe,hk,hp,hi,hbot,a_nf_const,j_const.2] at hpre
      have hnot : ∀ t : String, t ∉ P → t ≠ i → t ∉ Q := fun t ht heq hh => (b_grow_mem.mp hh).elim ht (fun h => heq h.1)
      have hck := (j_const.2 T Q K k).2 (hnot k hpre.1 hki)
      have hcp := (j_const.2 T Q K p).2 (hnot p hpre.2.1 hpi)
      have hcb := (j_const.2 T Q K b).2 (hnot b hpre.2.2.2 hbi)
      have hmem : i ∈ Q ↔ wP I = A := by simp [Q,b_grow_mem,hiP]
      intro f hf
      have hh := hc f hf
      simp only [aSetupConcs,List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with e|e|e|e|e|e <;> rw [e]
      · exact ⟨i,rfl,hmem⟩
      · exact ⟨i,rfl,hmem.mpr⟩
      all_goals simp [jFact,aKey,wOne,wPack,wPair,wPK,wA,j_clean_app,j_const.1,hck,hcp,hcb,cFresh]

theorem j_commit_row : ∀ {A B N : Term} {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aStepCheck acts → (∀ p x i s, N = jPayload p x i (wMult p s) → ∃ P K, jPre (wMult (wMult x i) (wMult p s)) A B P K r (fun v => mNorm (σ v))) → nNoCommit A B N [acts] := by
    intro A B N acts ρ r σ ha hr he hv hok hpre row hrow f hf ht
    have hrow' := List.mem_singleton.mp hrow
    subst row
    have hn : f.symbol.name = "Commit" := congrArg (fun f : Fact => f.symbol.name) ht
    obtain ⟨rfl,_,_,_,_⟩ := a_commit_row ha hr he hv f hf hn
    obtain ⟨g,hg,hh⟩ := (a_acts_mem ha he).1 f hf
    have hgname : g.symbol.name = "Commit" := (congrArg (fun f : Fact => f.symbol.name) hh).symm.trans hn
    have heq : g = aCommitTemplate := by
      simp only [rule_AS_JOIN_FOUR,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with e|e|e|e|e|e|e <;> subst g <;> first | rfl | (change _ = _ at hgname; simp at hgname)
    rw [hh,heq,b_fact_plain aCommitTemplate σ (by decide +kernel)] at ht
    have hargs := congrArg Fact.args ht
    change [mNorm (σ ⟨"I",.pub⟩),mNorm (σ ⟨"PS",.pub⟩),wPair (wP "creI") (wPack [mNorm (σ ⟨"A",.msg⟩),mNorm (σ ⟨"B",.msg⟩)] (mNorm (σ ⟨"C",.msg⟩)))] = [A,B,N] at hargs
    simp only [List.cons.injEq, and_true] at hargs
    obtain ⟨τ,hA,hB,hC,hD,hpk⟩ := j_matched_cre ha he hv hok
    let p := τ ⟨"P1",.msg⟩
    let x := τ ⟨"creRandom",.msg⟩
    let i := τ ⟨"isk",.msg⟩
    let s := wSymTsk.subst τ
    have hn' := hargs.2.2.symm
    rw [hA,hB,hC] at hn'
    change N = jPayload p x i (wMult p s) at hn'
    obtain ⟨P,K,hp⟩ := hpre p x i s hn'
    simp [jPre,rule_AS_JOIN_FOUR,jFact,Fact.subst,j_clean_app,b_tag_simp.1,Multiset.mem_coe,hargs.1,hargs.2.1] at hp
    obtain ⟨n,hn,hP⟩ := hp.2
    obtain ⟨a,b,c,s',z,ht,hsk⟩ := hp.1.2.2.2
    have hτ : i = wF n := (List.cons.inj (Term.app.inj (hpk.symm.trans hn)).2).1
    have hlast : mNorm (σ ⟨"D",.msg⟩) = wMult s' z := by
      simp only [wPack,List.foldr_cons,List.foldr_nil,wPair,wA,List.length_cons,List.length_nil,Term.app.injEq,List.cons.injEq,true_and,and_true] at ht
      exact ht.2.2.2
    have hs' : s = s' := (List.cons.inj (Term.app.inj (hD.symm.trans hlast)).2).1
    have hm : cMarked P (wMult p s) := ⟨p,s',by rw [hs'],hsk⟩
    have hcl := hp.1.2.2.1.2.2.2.1
    rw [hC] at hcl
    change jClean (wMult (wMult x i) (wMult p s)) P K (wPlus (wMult i (wMult x p)) (wMult (wMult x i) (wMult p s))) at hcl
    rw [hτ] at hcl
    exact j_bad_credential hP hm hcl

def jBasic : Prop := ∀ {T A B P K r τ}, r ∈ thy.rules → r ≠ rule_ISSUER_SETUP → r ≠ rule_PLATFORM_SETUP → r ≠ rule_PS_JOIN_ONE → r ≠ rule_ISSUER_JOIN_TWO → (r = rule_ISSUER_KEY_REVEAL → τ aIssuerVar ≠ A) → (r = rule_PLATFORM_CORRUPT → τ bPSVar ≠ B) → (r = rule_REVEAL_TSK → τ bPSVar ≠ B) → bVals τ → jPre T A B P K r τ → jPost T A B P K r τ

def jFamily (A B N : Term) (S : List Fact) (ns : List Term) : Prop :=
  ∀ p x i s, N = jPayload p x i (wMult p s) → ∃ P K, jState (wMult (wMult x i) (wMult p s)) A B P K S ns

theorem j_step : jBasic → ∀ {A B N P K S S' ρ r} {acts : List Fact} {σ : Subst} {ns p x i s}, N = jPayload p x i (wMult p s) → LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → jState (wMult (wMult x i) (wMult p s)) A B P K S ns → jNoSource A B N [acts] → aStepCheck acts → ∃ Q L, jState (wMult (wMult x i) (wMult p s)) A B Q L S' ns := by
    classical
    intro basic A B N P K S S' ρ r acts σ ns p x i s hN h ha hr he hv hb hav hstate hn hok
    subst N
    by_cases hIS : r = rule_ISSUER_SETUP
    · subst r; exact j_issuer_setup h he hv hb hav hstate
    by_cases hPS : r = rule_PLATFORM_SETUP
    · subst r; exact j_platform_setup h he hv hb hav hstate
    by_cases hPJ : r = rule_PS_JOIN_ONE
    · subst r; exact j_seed_step h he hv hb hav hstate
    obtain ⟨hIR,hPR,hTR,hRun⟩ := j_labels ha he hn
    have hp := j_pre h hr he hstate
    have hvals := b_norm_vals σ hv
    refine ⟨P,K,j_update h hr he hstate hav (fun _ hn => hn) (fun _ hn => hn) hstate.1 (fun _ h h' => (h' h).elim) (fun _ h h' => (h' h).elim) ?_ (fun _ _ h _ => h)⟩
    intro f hf
    rcases hr with hr0 | hrM
    · rw [b_fact_plain f σ (b_protocol_plain r hr0 f hf)]
      by_cases hIJ : r = rule_ISSUER_JOIN_TWO
      · subst r; exact j_join_two (hRun rfl) (c_join_reduced ha he hv hok) hp f hf
      exact basic hr0 hIS hPS hPJ hIJ hIR hPR hTR hvals hp f hf
    · exact j_md hrM hvals hp (j_fn_safe _ _ _) f hf

theorem j_run_safe : jBasic → ∀ {A B N S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → (∀ acts ∈ tr, aStepCheck acts) → jNoSource A B N tr → aFrBound S ns ∧ aAvailable S ns ∧ jFamily A B N S ns ∧ nNoCommit A B N tr := by
    intro basic A B N S tr ns h
    induction h with
    | nil =>
      intro _ _
      refine ⟨by simp [aFrBound],by simp [aAvailable],?_,by simp [nNoCommit]⟩
      intro p x i s he
      exact ⟨∅,∅,by simp [jState]⟩
    | @step S tr ns ρ S' acts h hst hacts hnf ih =>
      intro hok hn
      have hpre : ∀ row ∈ tr, row ∈ tr ++ [acts] := fun row hr => List.mem_append_left _ hr
      have hlast : ∀ row ∈ [acts], row ∈ tr ++ [acts] := fun row hr => List.mem_append_right _ hr
      obtain ⟨hb,hav,hs,hc⟩ := ih (fun row hr => hok row (hpre row hr)) (fun row hr => hn row (hpre row hr))
      rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hS,hf⟩
      · refine ⟨a_fr_decreases hst hr he hb, a_avail_preservation hst hr he hv hb hav,?_,?_⟩
        · intro p x i s hN
          obtain ⟨P,K,hstate⟩ := hs p x i s hN
          exact j_step basic hN hst hacts hr he hv hb hav hstate (fun row hm => hn row (hlast row hm)) (hok acts (by simp))
        · intro row hrow
          rcases List.mem_append.mp hrow with ho|hn'
          · exact hc row ho
          · refine j_commit_row hacts hr he hv (hok acts (by simp)) ?_ row hn'
            intro p x i s hN
            obtain ⟨P,K,hstate⟩ := hs p x i s hN
            exact ⟨P,K,j_pre hst hr he hstate⟩
      · exact (hnf _ hf).elim
    | @fresh S tr ns ρ S' acts x h hst hacts hfx hns ih =>
      intro hok hn
      have hpre : ∀ row ∈ tr, row ∈ tr ++ [acts] := fun row hr => List.mem_append_left _ hr
      obtain ⟨hb,hav,hs,hc⟩ := ih (fun row hr => hok row (hpre row hr)) (fun row hr => hn row (hpre row hr))
      rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,ha,hS,hNew⟩
      · exact (hst.not_newFresh (a_no_fr_concs hr σ he) _ hfx).elim
      · have hx : x = wF n := by
          rw [newFresh_iff] at hfx hNew
          have hh := Multiset.singleton_inj.mp (hfx.symm.trans hNew)
          simpa [frFact] using hh
        subst x
        obtain ⟨hb',hav'⟩ := c_fresh_base hS hns hb hav
        refine ⟨hb',hav',?_,?_⟩
        · intro p x i s hN
          obtain ⟨P,K,hstate⟩ := hs p x i s hN
          exact ⟨P,K,j_fresh hS hns hstate⟩
        · have hz : acts = [] := (Multiset.coe_eq_zero acts).mp (hacts.symm.trans ha)
          subst acts
          intro row hrow f hf
          rcases List.mem_append.mp hrow with ho|hn'
          · exact hc row ho f hf
          · rw [List.mem_singleton.mp hn'] at hf; simp at hf

def sFact (B : Term) (P K : Set String) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "F_PSEk", [i,k] => ∃ n, k = wF n ∧ (n ∈ P ↔ i = B) ∧ (n ∈ K ↔ i = B)
  | "F_PSPkEk", [i,k] => ∃ n, k = wPK (wF n) ∧ (n ∈ K ↔ i = B)
  | "F_ASCre", _ => True
  | "Out_S", [src,dst,t] | "Sec", [src,dst,t] | "In_S", [src,dst,t] =>
    (src = B ∧ bTag "cre" t) ∨ (bClean P K src ∧ bClean P K dst ∧ bClean P K t)
  | _, args => ∀ t ∈ args, bClean P K t

def sState (B : Term) (P K : Set String) (S : List Fact) (ns : List Term) : Prop :=
  K ⊆ P ∧ (∀ n ∈ P, wF n ∈ ns ∧ frFact (wF n) ∉ S) ∧ ∀ f ∈ S, sFact B P K (aNF f)
def sPre (B : Term) (P K : Set String) (r : Rule) (τ : Subst) := ∀ f ∈ r.prems, sFact B P K (f.subst τ)
def sPost (B : Term) (P K : Set String) (r : Rule) (τ : Subst) := ∀ f ∈ r.concs, sFact B P K (f.subst τ)
def sNoEK (B : Term) (tr : List (List Fact)) := ∀ row ∈ tr, ∀ g ∈ row, ¬ cLabel "RevealEK" B g

def sRow (B : Term) (P K : Set String) (row : List Fact) : Prop := ∀ g ∈ row,
  (∀ t, aNF g = kFact t → bClean P K t) ∧
  (∀ i z, aNF g = anonThree "Running" B i (wPair (wP "creI") z) →
    ∃ n ∈ P, ∃ p b c, z = wPack [wMult (wF n) p,b] c)

theorem s_pre_state : ∀ {B P K S S' ρ r σ ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → sState B P K S ns → sPre B P K r (fun v => mNorm (σ v)) := by
  intro B P K S S' ρ r σ ns h hr he hs f hf
  obtain ⟨g,_,hg,hh⟩ := a_prem h he f hf
  rw [← b_fact_plain f σ ((m_rules_ok r hr).2.2.1 f hf),← hh]
  exact hs.2.2 g hg

theorem s_basic : ∀ {B P K r τ}, r ∈ thy.rules → r ≠ rule_PLATFORM_SETUP → r ≠ rule_ISSUER_JOIN_TWO → (r = rule_PLATFORM_CORRUPT → τ bPSVar ≠ B) → bVals τ → sPre B P K r τ → sPost B P K r τ := by
  intro B P K r τ hr hPS hIJ hPR hv hp
  have hpub : ∀ s : String, bClean P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨n,hn⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [hn]; exact b_const.1 P K n
  have hft : ∀ s t : String, τ ⟨s,.fresh⟩ ≠ (.const (.pub t) : Term) := by
    intro s t; obtain ⟨n,hn⟩ := hv.2 ⟨s,.fresh⟩ rfl; simp [hn,wF]
  have hpk : ∀ t, bClean P K (wPK t) := by intro t; simp [wPK,wA,b_clean_app]
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  any_goals exact (hPS rfl).elim
  any_goals exact (hIJ rfl).elim
  all_goals clear hPS hIJ hv
  all_goals simp [sPre,sPost,rule_ChanOut_S,rule_ChanIn_S,rule_ISSUER_SETUP,rule_ISSUER_KEY_REVEAL,rule_PLATFORM_CORRUPT,rule_ISSUER_JOIN_ONE,rule_REVEAL_TSK,rule_AS_JOIN_ONE,rule_PS_JOIN_ONE,rule_AS_JOIN_TWO,rule_AS_JOIN_THREE,rule_PS_JOIN_TWO,rule_AS_JOIN_FOUR,rule_VERIFIER_SIGN_ONE,rule_AS_SIGN_ONE,rule_PS_SIGN_ONE,rule_AS_SIGN_TWO,rule_VERIFIER_VERIFY_ONE_WITH_STATE,rule_VERIFIER_VERIFY_ONE_NO_STATE,rule_LINK,rule_DEANONYMISE,sFact,Fact.subst,b_clean_app,b_tag_simp.1,b_tag_simp.2,b_const.1,bLock,hft,hpub,Multiset.mem_coe] at hp ⊢
  all_goals try tauto
  all_goals first
    | (obtain ⟨⟨n,hn,hp',_⟩,⟨m,hm,_⟩⟩ := hp; rw [hn,hm,b_const.2]; exact ⟨fun h => hPR rfl (hp'.mp h),hpk _⟩)
    | (obtain ⟨n,hn,_⟩ := hp.2.2.1; rw [hn]; have hh := hpk (wF n); tauto)
    | (obtain ⟨n,hn,_,_⟩ := hp.2.2.2.2.2.1; rw [hn]; have hh := hpk (wF n); tauto)
    | skip
  rcases hp with ⟨⟨n,hn,he⟩ | hc,⟨m,hm,_,hmem⟩,ht⟩
  · rw [hm] at he
    have e : m = n := by simpa [wF,wPK,wA] using he
    subst m
    exact .inl (hmem.mp hn)
  · exact .inr ⟨hc.1,hc.2.1,hc.2.2,ht⟩

def sRunning (B : Term) (P : Set String) (tr : List (List Fact)) : Prop := ∀ row ∈ tr, ∀ g ∈ row, ∀ i z,
  aNF g = anonThree "Running" B i (wPair (wP "creI") z) → ∃ n ∈ P, ∃ p b c, z = wPack [wMult (wF n) p,b] c

abbrev sRandom : Var := ⟨"creRandom",.fresh⟩
abbrev sEk : Var := ⟨"sk_ek",.fresh⟩

def sKnowledge (S : List Fact) (tr : List (List Fact)) : Prop := ∀ row ∈ tr, ∀ g ∈ row, ∀ t, aNF g = kFact t → ∃ p ∈ S, p.symbol.persistent = true ∧ aNF p = kFact t

theorem s_md : ∀ {B P K r σ}, r ∈ MD.MDRules thy.sig → K ⊆ P → bVals (fun v => mNorm (σ v)) → sPre B P K r (fun v => mNorm (σ v)) → ∀ f ∈ r.concs, sFact B P K (aNF (f.subst σ)) := by
  intro B P K r σ hr hKP hv hp f hf
  have hp' : bPre B B P K r (fun v => mNorm (σ v)) := by
    intro g hg
    have h := hp g hg
    simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
    rcases hr with ((rfl|rfl|rfl|rfl)|⟨u,hu,rfl⟩)
    · simp [MD.out] at hg; subst g; exact h
    · simp [MD.inn] at hg; subst g; exact h
    · simp [MD.fresh] at hg; subst g; exact h
    · simp [MD.pub] at hg
    · simp only [MD.fn,Multiset.mem_coe,List.mem_map] at hg
      obtain ⟨t,_,rfl⟩ := hg
      exact h
  have h := b_md_safe hr hKP hv hp' f hf
  simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
  rcases hr with ((rfl|rfl|rfl|rfl)|⟨u,hu,rfl⟩) <;> simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hf <;> subst f <;> exact h

theorem s_fact_extend : ∀ {B : Term} {P K Q L : Set String} {f : Fact}, P ⊆ Q → K ⊆ L → sFact B P K f → (∀ n ∈ Q, n ∉ P → ∀ t ∈ f.args, mClean n t) → (∀ n ∈ L, n ∉ K → ∀ t ∈ f.args, mClean n t) → sFact B Q L f := by
  intro B P K Q L f hp hk hf hP hK
  rw [sFact.eq_1] at hf ⊢
  generalize f.symbol.name = name at hf ⊢
  generalize f.args = args at hf hP hK ⊢
  split
  · obtain ⟨n,rfl,hp',hk'⟩ := hf
    refine ⟨n,rfl,⟨?_,fun h => hp (hp'.mpr h)⟩,⟨?_,fun h => hk (hk'.mpr h)⟩⟩
    · intro h; by_cases h' : n ∈ P
      · exact hp'.mp h'
      · exact (hP n h h' (wF n) (by simp) (Set.mem_singleton _)).elim
    · intro h; by_cases h' : n ∈ K
      · exact hk'.mp h'
      · exact (hK n h h' (wF n) (by simp) (Set.mem_singleton _)).elim
  · obtain ⟨n,rfl,hn⟩ := hf
    refine ⟨n,rfl,⟨?_,fun hi => hk (hn.mpr hi)⟩⟩
    intro hq; by_cases h : n ∈ K
    · exact hn.mp h
    · have hh := hK n hq h (wPK (wF n)) (by simp)
      exact ((m_clean_app n ⟨"pk",1⟩ [wF n]).mp hh (wF n) (by simp) (Set.mem_singleton _)).elim
  · trivial
  · rcases hf with h|⟨hs,hd,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨b_clean_extend hp hk _ hs (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ hd (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ ht (fun n hn h => hP n hn h _ (by simp))⟩
  · rcases hf with h|⟨hs,hd,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨b_clean_extend hp hk _ hs (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ hd (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ ht (fun n hn h => hP n hn h _ (by simp))⟩
  · rcases hf with h|⟨hs,hd,ht⟩
    · exact Or.inl h
    · exact Or.inr ⟨b_clean_extend hp hk _ hs (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ hd (fun n hn h => hP n hn h _ (by simp)), b_clean_extend hp hk _ ht (fun n hn h => hP n hn h _ (by simp))⟩
  · rename_i h3 h1 h2 h4 h5 h6
    split at hf
    · exact (h1 _ _ rfl rfl).elim
    · exact (h2 _ _ rfl rfl).elim
    · exact (h3 rfl).elim
    · exact (h4 _ _ _ rfl rfl).elim
    · exact (h5 _ _ _ rfl rfl).elim
    · exact (h6 _ _ _ rfl rfl).elim
    · exact fun t ht => b_clean_extend hp hk t (hf t ht) (fun n hn h => hP n hn h t ht)

theorem s_update : ∀ {B P K Q L S S' ρ r σ ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → sState B P K S ns → aAvailable S ns → P ⊆ Q → K ⊆ L → L ⊆ Q → (∀ n ∈ L, n ∉ K → n ∉ P) → (∀ n ∈ Q, n ∉ P → wF n ∈ ns ∧ frFact (wF n) ∈ S ∧ frFact (wF n) ∉ S') → (∀ f ∈ r.concs, sFact B Q L (aNF (f.subst σ))) → sState B Q L S' ns := by
  intro B P K Q L S S' ρ r σ ns h hr he hs hav hp hk hl hdif hnew hc
  refine ⟨hl,?_,?_⟩
  · intro n hn
    by_cases hn' : n ∈ P
    · obtain ⟨hns,hno⟩ := hs.2.1 n hn'
      refine ⟨hns,fun hs' => ?_⟩
      rcases h.mem_succ hs' with ho|hc'
      · exact hno ho
      · exact a_no_fr_concs hr σ he _ hc' rfl
    · obtain ⟨hns,_,hno⟩ := hnew n hn hn'; exact ⟨hns,hno⟩
  · intro f hf
    rcases a_post_mem h he f hf with ho|⟨g,hg,hh⟩
    · have hcl : ∀ n ∈ Q, n ∉ P → ∀ t ∈ (aNF f).args, mClean n t := by
        intro n hn hn' t ht
        obtain ⟨_,hFr,hno⟩ := hnew n hn hn'
        exact hav n (.inr hFr) f ho (fun heq => hno (heq ▸ hf)) t ht
      exact s_fact_extend hp hk (hs.2.2 f ho) hcl (fun n hn hn' => hcl n (hl hn) (hdif n hn hn'))
    · rw [hh]; exact hc g hg

theorem s_persistent : ∀ {S S' : List Fact} {ρ : Rule}, LStep thy.equations thy.sig thy.protocol S ρ S' → ∀ p ∈ S, p.symbol.persistent = true → p ∈ S' := by
  intro S S' ρ h p hp hpers
  obtain ⟨_,_,_,_,_,hS,_,_⟩ := h
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hS
  apply Multiset.mem_coe.mp
  rw [hS,Multiset.mem_add]
  left
  rw [Multiset.mem_sub,Multiset.count_eq_zero.mpr,Multiset.count_pos]
  · exact Multiset.mem_coe.mpr hp
  · simp [lfacts,hpers]

theorem s_join_post : ∀ {B P K Q τ}, (τ bPSVar ≠ B → Q = P) → sPre B P K rule_ISSUER_JOIN_TWO τ → sPost B Q K rule_ISSUER_JOIN_TWO τ := by
  intro B P K Q τ hQ hp
  have hpkey : ∀ P t, bClean P K (wPK t) := by intro P t; simp [wPK,wA,b_clean_app]
  simp [sPre,sPost,rule_ISSUER_JOIN_TWO,sFact,Fact.subst,b_clean_app,b_tag_simp.1,b_const.1,bLock,Multiset.mem_coe] at hp ⊢
  obtain ⟨n,hn,hmem⟩ := hp.2.2.2.2.2.2
  by_cases hb : τ bPSVar = B
  · exact .inl ⟨n,hmem.mpr hb,hn⟩
  · rw [hQ hb]
    exact .inr ⟨⟨hp.2.2.1,hp.2.2.2.1.2,hp.2.2.1⟩,hn ▸ hpkey P _⟩

theorem s_know_row : ∀ {S S' acts : List Fact} {ρ r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → sKnowledge S' [acts] := by
  intro S S' acts ρ r σ h ha hr he row hrow g hg t ht
  have er := List.mem_singleton.mp hrow
  subst row
  obtain ⟨f,hf,hnf⟩ := (a_acts_mem ha he).1 g hg
  have hname : f.symbol.name = "K" := congrArg (fun f : Fact => f.symbol.name) (hnf.symm.trans ht)
  have hi : r = MD.inn := by
    have no (h : ∀ f ∈ r.acts, f.symbol.name ≠ "K") : r = MD.inn := (h f hf hname).elim
    rcases Theory.mem_allRules.mp hr with h0|rfl|rfl|rfl|rfl|⟨sym,hs,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h0
      rcases h0 with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst r <;> exact no (by decide +kernel)
    all_goals first | rfl | (apply no; first | decide +kernel | simp [MD.fn])
  subst r
  have hfp : f ∈ MD.inn.prems := hf
  obtain ⟨p,_,hp,hpn⟩ := a_prem h he f hfp
  have hpp : p.symbol.persistent = true := by rw [show p.symbol = (aNF p).symbol from rfl, hpn, ← hnf, ht]; rfl
  exact ⟨p,s_persistent h p hp hpp,hpp,hpn.trans (hnf.symm.trans ht)⟩

theorem s_running_row : ∀ {B P} {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → (r = rule_ISSUER_JOIN_TWO → mNorm (σ bPSVar) = B → ∃ n ∈ P, mNorm (σ sRandom) = wF n) → sRunning B P [acts] := by
  intro B P acts ρ r σ ha hr he hres row hrow g hg i z h
  have e := List.mem_singleton.mp hrow
  subst row
  obtain ⟨f,hf,hnf⟩ := (a_acts_mem ha he).1 g hg
  have hname : f.symbol.name = "Running" := congrArg (fun f : Fact => f.symbol.name) (hnf.symm.trans h)
  have hjoin : r = rule_ISSUER_JOIN_TWO := by
    have no (h : ∀ f ∈ r.acts, f.symbol.name ≠ "Running") : r = rule_ISSUER_JOIN_TWO := (h f hf hname).elim
    rcases Theory.mem_allRules.mp hr with h0|rfl|rfl|rfl|rfl|⟨sym,hs,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h0
      rcases h0 with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst r <;> first | rfl | exact no (by decide +kernel)
    all_goals apply no; first | decide +kernel | simp [MD.fn]
  subst r
  let f0 := bRunningTemplate Term.var
  have hfe : f = f0 := by
    simp only [rule_ISSUER_JOIN_TWO, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with e|e|e|e|e|e|e <;> subst f <;> first | rfl | (change _ = _ at hname; simp at hname)
  rw [hnf,hfe,b_fact_plain f0 σ (by dsimp [f0]; decide +kernel)] at h
  have hargs := congrArg Fact.args h
  change [mNorm (σ bPSVar),mNorm (σ aIssuerVar),nPayload (fun v => mNorm (σ v))] = [B,i,wPair (wP "creI") z] at hargs
  obtain ⟨n,hn,hs⟩ := hres rfl (List.cons.inj hargs).1
  have hz := (List.cons.inj (List.cons.inj (List.cons.inj hargs).2).2).1
  change wPair (wP "creI") (wPack [wMult (mNorm (σ sRandom)) _,_] _) = wPair (wP "creI") z at hz
  rw [hs] at hz
  exact ⟨n,hn,_,_,_,(List.cons.inj (List.cons.inj (Term.app.inj hz).2).2).1.symm⟩

theorem s_platform : ∀ {B P K S S' ρ} {σ : Subst} {ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_PLATFORM_SETUP.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → sState B P K S ns → ∃ Q L, P ⊆ Q ∧ sState B Q L S' ns := by
  intro B P K S S' ρ σ ns h he hv hb hav hstate
  have hr0 : rule_PLATFORM_SETUP ∈ thy.rules := by simp [thy]
  have hr := Theory.mem_allRules_of_mem hr0
  obtain ⟨i,hi⟩ := a_fresh_val σ hv sEk rfl
  obtain ⟨ps,hps⟩ := m_is_pub σ hv bPSVar rfl
  obtain ⟨as',has⟩ := m_is_pub σ hv ⟨"AS",.pub⟩ rfl
  have hnorm : aNF ((frFact (.var sEk)).subst σ) = frFact (wF i) := by simp [aNF, Fact.subst, frFact, hi, a_nf_const]
  obtain ⟨hns,hfr,hfr'⟩ := b_resource h hr he hb ⟨_,by simp [rule_PLATFORM_SETUP,frFact],hnorm⟩
  let Q := bGrow P i (wP ps = B)
  let L := bGrow K i (wP ps = B)
  have hiP : i ∉ P := fun hh => (hstate.2.1 i hh).2 hfr
  have hPQ : P ⊆ Q := fun _ hn => b_grow_mem.mpr (.inl hn)
  refine ⟨Q,L,hPQ,s_update h hr he hstate hav hPQ (fun n hn => b_grow_mem.mpr (.inl hn)) ?_ ?_ ?_ ?_⟩
  · intro n hn
    rcases b_grow_mem.mp hn with hh | hh
    · exact hPQ (hstate.1 hh)
    · exact b_grow_mem.mpr (.inr hh)
  · intro n hn hn'
    rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
    · exact (hn' hh).elim
    · exact hiP
  · intro n hn hn'
    rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
    · exact (hn' hh).elim
    · exact ⟨hns,hfr,hfr'⟩
  · have hmem : i ∈ L ↔ wP ps = B := by simp [L,b_grow_mem,show i ∉ K from fun h => hiP (hstate.1 h)]
    have hmem' : i ∈ Q ↔ wP ps = B := by simp [Q,b_grow_mem,hiP]
    intro f hf
    rw [b_fact_plain f σ (b_protocol_plain _ hr0 f hf)]
    simp only [rule_PLATFORM_SETUP,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with e|e|e|e|e|e <;> subst f <;> simp [Fact.subst,sFact,hi,hps,has,a_nf_const,b_clean_app,b_const.1,wPK,wA,wF]
    · exact ⟨hmem',hmem⟩
    · exact hmem

theorem s_join : ∀ {B P K S S' ρ} {σ : Subst} {ns}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_ISSUER_JOIN_TWO.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → sState B P K S ns → ∃ Q, P ⊆ Q ∧ sState B Q K S' ns ∧ (mNorm (σ bPSVar) = B → ∃ n ∈ Q, mNorm (σ sRandom) = wF n) := by
  intro B P K S S' ρ σ ns h he hv hb hav hstate
  have hr0 : rule_ISSUER_JOIN_TWO ∈ thy.rules := by simp [thy]
  have hr := Theory.mem_allRules_of_mem hr0
  obtain ⟨i,hi⟩ := a_fresh_val σ hv sRandom rfl
  have hnorm : aNF ((frFact (.var sRandom)).subst σ) = frFact (wF i) := by simp [aNF,Fact.subst,frFact,hi,a_nf_const]
  obtain ⟨hns,hfr,hfr'⟩ := b_resource h hr he hb ⟨_,by simp [rule_ISSUER_JOIN_TWO,frFact],hnorm⟩
  let τ : Subst := fun v => mNorm (σ v)
  let Q := bGrow P i (τ bPSVar = B)
  have hPQ : P ⊆ Q := fun _ hn => b_grow_mem.mpr (.inl hn)
  refine ⟨Q,hPQ,s_update h hr he hstate hav hPQ (fun _ h => h) (fun _ h => hPQ (hstate.1 h)) (fun _ h hn => (hn h).elim) ?_ ?_,?_⟩
  · intro n hn hn'
    rcases b_grow_mem.mp hn with hh | ⟨rfl,_⟩
    · exact (hn' hh).elim
    · exact ⟨hns,hfr,hfr'⟩
  · intro f hf
    rw [b_fact_plain f σ (b_protocol_plain _ hr0 f hf)]
    exact s_join_post (fun hh => by classical simp [Q,bGrow,τ,hh]) (s_pre_state h hr he hstate) f hf
  · intro hh
    exact ⟨i,b_grow_mem.mpr (.inr ⟨rfl,hh⟩),by rw [hi]; exact a_nf_const _⟩

theorem s_fresh : ∀ {B P K S S' ns n}, aFreshPost S S' n → wF n ∉ ns → sState B P K S ns → sState B P K S' (wF n :: ns) := by
  intro B P K S S' ns n hs hn hstate
  have hmem : ∀ f : Fact, f ∈ S' ↔ f ∈ S ∨ f = frFact (wF n) := by
    intro f; rw [← Multiset.mem_coe, hs]; simp
  refine ⟨hstate.1,?_,?_⟩
  · intro k hk
    obtain ⟨hkns,hno⟩ := hstate.2.1 k hk
    refine ⟨List.mem_cons_of_mem _ hkns,?_⟩
    intro hh; rcases (hmem _).mp hh with ho | eq
    · exact hno ho
    · have e : k = n := by simpa [frFact,wF] using eq
      exact hn (e ▸ hkns)
  · intro f hf
    rcases (hmem f).mp hf with ho|rfl
    · exact hstate.2.2 f ho
    · rw [a_nf_fr]
      intro t ht
      rw [show t = wF n from List.mem_singleton.mp ht]
      exact (b_const.2 P K n).2 (fun hm => hn (hstate.2.1 n hm).1)

theorem s_secret_row : ∀ {A B x} {acts : List Fact} {ρ r : Rule} {σ : Subst}, ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → ∀ g ∈ acts, aNF g = anonThree "Secret" A B x → ∃ c ∈ acts, aNF c = anonThree "Commit" A B (wPair (wP "creI") x) := by
  intro A B x acts ρ r σ ha hr he g hg h
  obtain ⟨f,hf,hnf⟩ := (a_acts_mem ha he).1 g hg
  have hname : f.symbol.name = "Secret" := congrArg (fun f : Fact => f.symbol.name) (hnf.symm.trans h)
  have hj : r = rule_AS_JOIN_FOUR := by
    have no (h : ∀ f ∈ r.acts, f.symbol.name ≠ "Secret") : r = rule_AS_JOIN_FOUR := (h f hf hname).elim
    rcases Theory.mem_allRules.mp hr with h0|rfl|rfl|rfl|rfl|⟨sym,hs,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h0
      rcases h0 with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst r <;> first | rfl | exact no (by decide +kernel)
    all_goals apply no; first | decide +kernel | simp [MD.fn]
  subst r
  let f0 := anonThree "Secret" (.var aIssuerVar) (.var bPSVar) (wPack [wVar "A",wVar "B"] (wVar "C"))
  have hfe : f = f0 := by
    simp only [rule_AS_JOIN_FOUR, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with e|e|e|e|e|e|e <;> subst f <;> first | rfl | (change _ = _ at hname; simp at hname)
  rw [hnf,hfe,b_fact_plain f0 σ (by dsimp [f0]; decide +kernel)] at h
  have hargs := congrArg Fact.args h
  obtain ⟨c,hc,hce⟩ := (a_acts_mem ha he).2 aCommitTemplate (by decide +kernel)
  refine ⟨c,hc,?_⟩
  rw [← a_nf_eq hce,b_fact_plain aCommitTemplate σ (by decide +kernel)]
  change [mNorm (σ aIssuerVar),mNorm (σ bPSVar),wPack [mNorm (σ ⟨"A",.msg⟩),mNorm (σ ⟨"B",.msg⟩)] (mNorm (σ ⟨"C",.msg⟩))] = [A,B,x] at hargs
  simp only [List.cons.injEq,and_true] at hargs
  change anonThree "Commit" (mNorm (σ aIssuerVar)) (mNorm (σ bPSVar)) (wPair (wP "creI") (wPack [mNorm (σ ⟨"A",.msg⟩),mNorm (σ ⟨"B",.msg⟩)] (mNorm (σ ⟨"C",.msg⟩)))) = _
  rw [hargs.1,hargs.2.1,hargs.2.2]

theorem s_step : ∀ {B P K S S' ρ r ns} {acts : List Fact} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = ↑acts → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → aFrBound S ns → aAvailable S ns → sState B P K S ns → sNoEK B [acts] → ∃ Q L, P ⊆ Q ∧ sState B Q L S' ns ∧ sRunning B Q [acts] := by
  intro B P K S S' ρ r ns acts σ h ha hr he hv hb hav hs hn
  by_cases hP : r = rule_PLATFORM_SETUP
  · subst r
    obtain ⟨Q,L,hPQ,hSt⟩ := s_platform h he hv hb hav hs
    exact ⟨Q,L,hPQ,hSt,s_running_row ha hr he (fun h _ => (show rule_PLATFORM_SETUP ≠ rule_ISSUER_JOIN_TWO from by intro e; exact (by decide : "PLATFORM_SETUP" ≠ "ISSUER_JOIN_TWO") (congrArg Rule.name e)) h |>.elim)⟩
  by_cases hJ : r = rule_ISSUER_JOIN_TWO
  · subst r
    obtain ⟨Q,hPQ,hSt,hRun⟩ := s_join h he hv hb hav hs
    exact ⟨Q,K,hPQ,hSt,s_running_row ha hr he (fun _ => hRun)⟩
  have hNo : r = rule_PLATFORM_CORRUPT → mNorm (σ bPSVar) ≠ B := by
    rintro rfl hel
    let g := wOne "RevealEK" (.var bPSVar)
    obtain ⟨f,hf,hg⟩ := (a_acts_mem ha he).2 g (by simp [g,rule_PLATFORM_CORRUPT])
    apply hn acts (by simp) f hf
    refine ⟨congrArg FactSymbol.name hg.1.symm,?_⟩
    rw [← a_nf_eq hg]
    change [mNorm (σ bPSVar)] = [B]
    rw [hel]
  refine ⟨P,K,fun _ h => h,s_update h hr he hs hav (fun _ h => h) (fun _ h => h) hs.1 (fun _ h hn => (hn h).elim) (fun _ h hn => (hn h).elim) ?_,s_running_row ha hr he (fun h _ => (hJ h).elim)⟩
  intro f hf
  have hp := s_pre_state h hr he hs
  have hvals := b_norm_vals σ hv
  rcases hr with hr0 | hrM
  · rw [b_fact_plain f σ (b_protocol_plain r hr0 f hf)]
    exact s_basic hr0 hP hJ hNo hvals hp f hf
  · exact s_md hrM hs.1 hvals hp f hf

theorem s_secret_commit : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ row ∈ tr, ∀ g ∈ row, ∀ A B x, aNF g = anonThree "Secret" A B x → ∃ c ∈ row, aNF c = anonThree "Commit" A B (wPair (wP "creI") x) := by
  intro S tr ns h
  induction h with
  | nil => simp
  | @step S tr ns ρ S' acts h hst ha hnf ih =>
    intro row hr g hg A B x he
    rcases List.mem_append.mp hr with h0|h1
    · exact ih row h0 g hg A B x he
    · have eq := List.mem_singleton.mp h1; subst row
      rcases a_step_cases hst with ⟨r,hr,σ,_,hE⟩|⟨n,_,_,hn⟩
      · exact s_secret_row ha hr hE g hg he
      · exact (hnf _ hn).elim
  | @fresh S tr ns ρ S' acts x h hst ha hfx hns ih =>
    intro row hr g hg A B y he
    rcases List.mem_append.mp hr with h0|h1
    · exact ih row h0 g hg A B y he
    · have eq := List.mem_singleton.mp h1; subst row
      rcases a_step_cases hst with ⟨r,hr,σ,_,hE⟩|⟨n,hz,_,_⟩
      · exact s_secret_row ha hr hE g hg he
      · have he' : acts = [] := by simpa using ha.symm.trans hz
        subst acts
        simp at hg

theorem s_run : ∀ {B S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → sNoEK B tr → aFrBound S ns ∧ aAvailable S ns ∧ ∃ P K, sState B P K S ns ∧ sRunning B P tr ∧ sKnowledge S tr := by
  intro B S tr ns h
  induction h with
  | nil =>
    intro _
    refine ⟨by simp [aFrBound],by simp [aAvailable],∅,∅,by simp [sState],by simp [sRunning],by simp [sKnowledge]⟩
  | @step S tr ns ρ S' acts h hst ha hnf ih =>
    intro hn
    obtain ⟨hb,hav,P,K,hs,hR,hK⟩ := ih (fun row hr => hn row (List.mem_append_left _ hr))
    rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,hz,hS,hNew⟩
    · obtain ⟨Q,L,hPQ,hs',hR'⟩ := s_step hst ha hr he hv hb hav hs (fun row hh => hn row (List.mem_append_right _ hh))
      have hK' := s_know_row hst ha hr he
      refine ⟨a_fr_decreases hst hr he hb,a_avail_preservation hst hr he hv hb hav,Q,L,hs',?_,?_⟩
      · intro row hrow g hg i z ht
        rcases List.mem_append.mp hrow with ho|hl
        · obtain ⟨n,hn,p,b,c,he'⟩ := hR row ho g hg i z ht
          exact ⟨n,hPQ hn,p,b,c,he'⟩
        · exact hR' row hl g hg i z ht
      · intro row hrow g hg t ht
        rcases List.mem_append.mp hrow with ho|hl
        · obtain ⟨p,hp,hpp,he'⟩ := hK row ho g hg t ht
          exact ⟨p,s_persistent hst p hp hpp,hpp,he'⟩
        · exact hK' row hl g hg t ht
    · exact (hnf _ hNew).elim
  | @fresh S tr ns ρ S' acts x h hst ha hfx hns ih =>
    intro hn
    obtain ⟨hb,hav,P,K,hs,hR,hK⟩ := ih (fun row hr => hn row (List.mem_append_left _ hr))
    rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,hz,hS,hNew⟩
    · exact (hst.not_newFresh (a_no_fr_concs hr σ he) _ hfx).elim
    · have hx : x = wF n := by
        rw [newFresh_iff] at hfx hNew
        simpa [frFact] using Multiset.singleton_inj.mp (hfx.symm.trans hNew)
      subst x
      have hz' : acts = [] := by simpa using ha.symm.trans hz
      subst acts
      obtain ⟨hb',hav'⟩ := c_fresh_base hS hns hb hav
      refine ⟨hb',hav',P,K,s_fresh hS hns hs,?_,?_⟩
      · intro row hrow g hg i z ht
        rcases List.mem_append.mp hrow with ho|hl
        · exact hR row ho g hg i z ht
        · have he := List.mem_singleton.mp hl
          subst row
          simp at hg
      · intro row hrow g hg t ht
        rcases List.mem_append.mp hrow with ho|hl
        · obtain ⟨p,hp,hpp,he'⟩ := hK row ho g hg t ht
          exact ⟨p,s_persistent hst p hp hpp,hpp,he'⟩
        · have he := List.mem_singleton.mp hl
          subst row
          simp at hg

theorem s_exclude : ∀ {S tr ns} {A B x : Term}, jBasic → Run thy.equations thy.sig thy.protocol S tr ns → (∀ acts ∈ tr, aStepCheck acts) → (∀ row ∈ tr, ∀ g ∈ row, ¬ (cLabel "IssuerKeyReveal" A g ∨ cLabel "RevealEK" B g ∨ cLabel "RevealTsk" B g)) → (∃ row ∈ tr, ∃ g ∈ row, aNF g = anonThree "Secret" A B x) → (∀ row ∈ tr, ∀ g ∈ row, aNF g ≠ kFact x) := by
  intro S tr ns A B x hj hRun hcheck hn ⟨row,hr,g,hg,he⟩ rK hrK gK hgK heK
  have hKE : sNoEK B tr := fun r hr f hf h => hn r hr f hf (.inr (.inl h))
  obtain ⟨c,hc,hce⟩ := s_secret_commit hRun row hr g hg A B x he
  have hR : ∃ row' ∈ tr, ∃ g' ∈ row', aNF g' = anonThree "Running" B A (wPair (wP "creI") x) := by
    classical
    by_contra hh
    have hs : jNoSource A B (wPair (wP "creI") x) tr := by
      intro r hr f hf h
      rcases h with h|h|h|h
      · exact hn r hr f hf (.inl h)
      · exact hn r hr f hf (.inr (.inl h))
      · exact hn r hr f hf (.inr (.inr h))
      · exact hh ⟨r,hr,f,hf,h⟩
    exact (j_run_safe hj hRun hcheck hs).2.2.2 row hr c hc hce
  obtain ⟨r,hr',f,hf,hfe⟩ := hR
  obtain ⟨_,_,P,K,hS,hR,hK⟩ := s_run hRun hKE
  obtain ⟨n,hn',p,b,c',hx⟩ := hR r hr' f hf A x hfe
  obtain ⟨pK,hpK,_,hpk⟩ := hK rK hrK gK hgK x heK
  have hC := hS.2.2 pK hpK
  rw [hpk] at hC
  have hxC : bClean P K x := hC x (by simp [kFact])
  rw [hx] at hxC
  simp [wPack,wPair,wMult,wA,b_clean_app] at hxC
  exact (b_const.2 P K n).mp hxC.1 hn'

abbrev lTable := Term → Term → Prop

def lMsg (M : lTable) : Term → Prop
  | .app ⟨"pair",2⟩ [sid, .app ⟨"pair",2⟩ [.const (.pub "PSSign"), .app ⟨"pair",2⟩ [.app ⟨"H3",5⟩ [_,_,_,_,_], .app ⟨"pair",2⟩ [j,_]]]] => M sid j
  | .app ⟨"pair",2⟩ [sid, .app ⟨"pair",2⟩ [.const (.pub "PSSignResp"), .app ⟨"pair",2⟩ [k,_]]] => ∃ t j, k = wMult t j ∧ M sid j
  | _ => True

def lSig : Term → Prop
  | .app ⟨"pair",2⟩ [.const (.pub "sigma"), .app ⟨"pair",2⟩ [_, .app ⟨"pair",2⟩ [_, .app ⟨"pair",2⟩ [_, .app ⟨"pair",2⟩ [_, .app ⟨"pair",2⟩ [j, .app ⟨"pair",2⟩ [k,_]]]]]]] => ∃ t, k = wMult t j
  | _ => True

def lFact (M : lTable) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "Out_S", [_,_,t] | "Sec", [_,_,t] | "In_S", [_,_,t] => lMsg M t
  | "St_AS_SIGN_ONE", [sid,_,_,_,_,_,j,_,_] => M sid j
  | "Sigma", [t] => lSig t
  | _, _ => True

def lFunc (M : lTable) : Prop := ∀ s j j', M s j → M s j' → j = j'
def lSupport (M : lTable) (S : List Fact) (ns : List Term) : Prop :=
  ∀ s j, M s j → ∃ n, s = wF n ∧ wF n ∈ ns ∧ frFact (wF n) ∉ S

def lExtend (M : lTable) (s j : Term) : lTable := fun u v => M u v ∨ (u = s ∧ v = j)

def lPre (M : lTable) (r : Rule) (τ : Subst) := ∀ f ∈ r.prems, lFact M (f.subst τ)
def lPost (M : lTable) (r : Rule) (τ : Subst) := ∀ f ∈ r.concs, lFact M (f.subst τ)

def lState (S : List Fact) (ns : List Term) := aFrBound S ns ∧ ∃ M, lFunc M ∧ lSupport M S ns ∧ ∀ f ∈ S, lFact M (aNF f)

def lRow (acts : List Fact) := ∀ g ∈ acts, g.symbol.name = "CompareLinkTokens" → ∀ k kp j jp,
   (aNF g).args = [k,kp,j,jp] → k = kp → j = jp

def lIrrel (s : String) : Prop := s ∉ (["Out_S","Sec","In_S","St_AS_SIGN_ONE","Sigma"] : List String)
instance (s : String) : Decidable (lIrrel s) := by unfold lIrrel; infer_instance

abbrev lSid : Var := ⟨"sid",.fresh⟩
abbrev lJ : Var := ⟨"J",.fresh⟩

theorem l_pre_from_state : ∀ {S S' : List Fact} {ρ r : Rule} {σ : Subst} {M : lTable}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → (∀ f ∈ S, lFact M (aNF f)) → lPre M r (fun v => mNorm (σ v)) := by
  intro S S' ρ r σ M h hr he hs f hf
  obtain ⟨g,_,hg,hh⟩ := a_prem h he f hf
  rw [← b_fact_plain f σ ((m_rules_ok r hr).2.2.1 f hf), ← hh]
  exact hs g hg

theorem l_irrel_true : ∀ (M : lTable) (f : Fact), lIrrel f.symbol.name → lFact M f := by
  intro M f h
  unfold lFact
  split <;> first | trivial | (simp_all [lIrrel])

theorem l_sign_one_post : ∀ {M : lTable} {τ : Subst}, M (τ lSid) (τ lJ) → lPost M rule_AS_SIGN_ONE τ := by
  intro M τ h f hf
  simp only [rule_AS_SIGN_ONE, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;> exact h

theorem l_ps_sign_post : ∀ {M : lTable} {τ : Subst}, lPre M rule_PS_SIGN_ONE τ → lPost M rule_PS_SIGN_ONE τ := by
  intro M τ h
  have hj : M (τ lSid) (τ lJ) := h _ (Multiset.mem_coe.mpr List.mem_cons_self)
  intro f hf
  simp only [rule_PS_SIGN_ONE, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst f
  exact ⟨wA "PRF" [τ ⟨"DAASeed",.msg⟩, τ ⟨"Ki",.msg⟩, τ ⟨"cnt",.msg⟩],τ lJ,rfl,hj⟩

theorem l_monotone : ∀ {M N : lTable}, (∀ s j, M s j → N s j) → ∀ f, lFact M f → lFact N f := by
  intro M N h f
  have hm : ∀ t, lMsg M t → lMsg N t := by
    intro t; unfold lMsg
    split
    · exact h _ _
    · rintro ⟨a,j,ha,hj⟩; exact ⟨a,j,ha,h _ _ hj⟩
    · exact id
  unfold lFact
  split <;> first | exact hm _ | exact h _ _ | exact id

theorem l_as_sign_two_post : ∀ {M : lTable} {τ : Subst}, lFunc M → lPre M rule_AS_SIGN_TWO τ → lPost M rule_AS_SIGN_TWO τ := by
  intro M τ hfun h
  obtain ⟨t,j,hk,hj⟩ : ∃ t j, τ ⟨"K",.msg⟩ = wMult t j ∧ M (τ lSid) j := h _ (Multiset.mem_coe.mpr List.mem_cons_self)
  have hs : M (τ lSid) (τ lJ) := h _ (Multiset.mem_coe.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
  have he := hfun _ _ _ hj hs
  intro f hf
  simp only [rule_AS_SIGN_TWO, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨t, hk.trans (congrArg (wMult t) he)⟩
  · exact True.intro

theorem l_support_step : ∀ {M : lTable} {S S' : List Fact} {ns : List Term} {ρ r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → lSupport M S ns → lSupport M S' ns := by
  intro M S S' ns ρ r σ h hr he hs s j hj
  obtain ⟨n,hn,hns,hfr⟩ := hs s j hj
  refine ⟨n,hn,hns,?_⟩
  intro hmem
  have hcount := a_step_count h hr he n
  rw [Multiset.count_eq_zero.mpr (fun hm => hfr (Multiset.mem_coe.mp hm)), Nat.zero_sub] at hcount
  exact (Multiset.count_eq_zero.mp hcount) (Multiset.mem_coe.mpr hmem)

theorem l_md_post : ∀ {M : lTable} {r : Rule} {σ : Subst}, r ∈ MD.MDRules thy.sig → ∀ f ∈ r.concs, lFact M (aNF (f.subst σ)) := by
  intro M r σ hr f hf
  apply l_irrel_true
  change lIrrel f.symbol.name
  simp only [MD.MDRules, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image] at hr
  rcases hr with ((rfl | rfl | rfl | rfl) | ⟨s,_,rfl⟩)
  all_goals simp only [MD.fn, MD.out, MD.inn, MD.fresh, MD.pub, Multiset.mem_singleton] at hf
  all_goals subst f; first | decide | (change lIrrel "K"; decide)

theorem l_link_same : ∀ {M : lTable} {τ : Subst}, lPre M rule_LINK τ → τ ⟨"K",.msg⟩ = τ ⟨"KP",.msg⟩ → τ ⟨"J",.msg⟩ = τ ⟨"JP",.msg⟩ := by
  intro M τ hp he
  obtain ⟨t,ht⟩ : ∃ t, τ ⟨"K",.msg⟩ = wMult t (τ ⟨"J",.msg⟩) := hp _ (Multiset.mem_coe.mpr List.mem_cons_self)
  obtain ⟨u,hu⟩ : ∃ u, τ ⟨"KP",.msg⟩ = wMult u (τ ⟨"JP",.msg⟩) := hp _ (Multiset.mem_coe.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
  have h := ht.symm.trans (he.trans hu)
  simp only [wMult,wA, Term.app.injEq, List.cons.injEq, and_true] at h
  exact h.2.2

theorem l_support_fresh : ∀ {M : lTable} {S S' : List Fact} {ns : List Term} {n : String}, aFreshPost S S' n → wF n ∉ ns → lSupport M S ns → lSupport M S' (wF n :: ns) := by
  intro M S S' ns n hs hn hM s j hsj
  obtain ⟨m,hm,hmn,hmS⟩ := hM s j hsj
  refine ⟨m,hm,List.mem_cons_of_mem _ hmn,?_⟩
  intro h
  rw [← Multiset.mem_coe,hs,Multiset.mem_add, Multiset.mem_singleton] at h
  rcases h with h | h
  · exact hmS (Multiset.mem_coe.mp h)
  · have : m = n := by simpa [frFact,wF] using h
    subst m; exact hn hmn

theorem l_sign_one_resource : ∀ {S S' : List Fact} {ρ : Rule} {σ : Subst} {ns : List Term}, LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.EqE thy.equations thy.sig (rule_AS_SIGN_ONE.subst σ) → σ.valuation thy.sig → aFrBound S ns → ∃ n, mNorm (σ lSid) = wF n ∧ wF n ∈ ns ∧ frFact (wF n) ∈ S ∧ frFact (wF n) ∉ S' := by
  intro S S' ρ σ ns h he hv hb
  obtain ⟨n,hn⟩ := a_fresh_val σ hv lSid rfl
  refine ⟨n,by rw [hn]; rfl,?_⟩
  apply b_resource h (Theory.mem_allRules_of_mem (by simp [thy])) he hb
  refine ⟨frFact (.var lSid), ?_, ?_⟩
  · simp [rule_AS_SIGN_ONE,lSid,frFact,Multiset.mem_coe]
  · change (⟨_,[mNorm (σ lSid)]⟩ : Fact) = _
    rw [hn]; rfl

theorem l_table_insert : ∀ {M : lTable} {S S' : List Fact} {ns : List Term} {n : String} {j : Term}, lFunc M → lSupport M S ns → lSupport M S' ns → wF n ∈ ns → frFact (wF n) ∈ S → frFact (wF n) ∉ S' → lFunc (lExtend M (wF n) j) ∧ lSupport (lExtend M (wF n) j) S' ns := by
  intro M S S' ns n j hfun hS hS' hn hfr hnfr
  have hnot : ∀ z, ¬ M (wF n) z := by
    intro z hz
    obtain ⟨m,hm,_,hmf⟩ := hS _ _ hz
    rw [← hm] at hmf
    exact hmf hfr
  constructor
  · intro s u v hu hv
    rcases hu with hl | ⟨rfl,rfl⟩ <;> rcases hv with hr | ⟨hs,rfl⟩
    · exact hfun _ _ _ hl hr
    · exact (hnot _ (hs ▸ hl)).elim
    · exact (hnot _ hr).elim
    · rfl
  · intro s u hu
    rcases hu with ho | ⟨rfl,rfl⟩
    · exact hS' _ _ ho
    · exact ⟨n,rfl,hn,hnfr⟩

theorem l_origin : ∀ {r : Rule}, r ∈ thy.protocol → r = rule_LINK ∨ ∀ f ∈ r.acts, f.symbol.name ≠ "CompareLinkTokens" := by
  intro r hr
  rcases hr with hr | hm
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> first | (exact Or.inl rfl) | (right; decide +kernel)
  · right
    simp only [MD.MDRules, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image] at hm
    rcases hm with ((rfl | rfl | rfl | rfl) | ⟨s,_,rfl⟩)
    all_goals intro f hf
    all_goals simp [MD.fn,MD.out,MD.inn,MD.fresh,MD.pub] at hf
    subst f; decide

def lMsgF (M : lTable) (t : Term) : Prop := (∃ n u, t = wPair (wF n) u) → lMsg M t

def lFactF (M : lTable) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "Out_S", [_,_,t] | "Sec", [_,_,t] | "In_S", [_,_,t] => lMsgF M t
  | "St_AS_SIGN_ONE", [sid,_,_,_,_,_,j,_,_] => M sid j
  | "Sigma", [t] => lSig t
  | _, _ => True

def lPreF (M : lTable) (r : Rule) (τ : Subst) := ∀ f ∈ r.prems, lFactF M (f.subst τ)
def lPostF (M : lTable) (r : Rule) (τ : Subst) := ∀ f ∈ r.concs, lFactF M (f.subst τ)
def lStateF (S : List Fact) (ns : List Term) := aFrBound S ns ∧ ∃ M, lFunc M ∧ lSupport M S ns ∧ ∀ f ∈ S, lFactF M (aNF f)

abbrev lChannel (tag : String) (s d t : Term) : Fact := anonThree tag s d t
abbrev lCompare (k kp j jp : Term) : Fact := ⟨⟨"CompareLinkTokens",false,4⟩,[k,kp,j,jp]⟩

theorem l_state_pre : ∀ {S S' : List Fact} {ρ r : Rule} {σ : Subst} {M : lTable}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → (∀ f ∈ S, lFactF M (aNF f)) → lPreF M r (fun v => mNorm (σ v)) := by
  intro S S' ρ r σ M h hr he hs f hf
  obtain ⟨g,_,hg,hh⟩ := a_prem h he f hf
  rw [← b_fact_plain f σ ((m_rules_ok r hr).2.2.1 f hf), ← hh]
  exact hs g hg

theorem l_irrelF : ∀ (M : lTable) (f : Fact), lIrrel f.symbol.name → lFactF M f := by
  intro M f h
  unfold lFactF
  split <;> first | trivial | (simp_all [lIrrel])

theorem l_monotoneF : ∀ {M N : lTable}, (∀ s j, M s j → N s j) → ∀ f, lFactF M f → lFactF N f := by
  intro M N h f
  have hm : ∀ t, lMsg M t → lMsg N t := by
    intro t; unfold lMsg
    split
    · exact h _ _
    · rintro ⟨a,j,ha,hj⟩; exact ⟨a,j,ha,h _ _ hj⟩
    · exact id
  have hf : ∀ t, lMsgF M t → lMsgF N t := fun t q e => hm t (q e)
  unfold lFactF
  split <;> first | exact hf _ | exact h _ _ | exact id

theorem l_as_sign_oneF : ∀ {M : lTable} {τ : Subst}, M (τ lSid) (τ lJ) → lPostF M rule_AS_SIGN_ONE τ := by
  intro M τ h f hf
  simp only [rule_AS_SIGN_ONE, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · intro _; exact h
  · exact h

theorem l_ps_signF : ∀ {M : lTable} {τ : Subst}, bVals τ → lPreF M rule_PS_SIGN_ONE τ → lPostF M rule_PS_SIGN_ONE τ := by
  intro M τ hv h
  obtain ⟨n,hn⟩ := hv.2 lSid rfl
  have hj : M (τ lSid) (τ lJ) := h _ (Multiset.mem_coe.mpr List.mem_cons_self) ⟨n,_,congrArg (fun t => wPair t _) hn⟩
  intro f hf
  simp only [rule_PS_SIGN_ONE, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst f
  intro _
  exact ⟨wA "PRF" [τ ⟨"DAASeed",.msg⟩, τ ⟨"Ki",.msg⟩, τ ⟨"cnt",.msg⟩],τ lJ,rfl,hj⟩

theorem l_as_sign_twoF : ∀ {M : lTable} {τ : Subst}, bVals τ → lFunc M → lPreF M rule_AS_SIGN_TWO τ → lPostF M rule_AS_SIGN_TWO τ := by
  intro M τ hv hfun h
  obtain ⟨n,hn⟩ := hv.2 lSid rfl
  obtain ⟨t,j,hk,hj⟩ : ∃ t j, τ ⟨"K",.msg⟩ = wMult t j ∧ M (τ lSid) j := h _ (Multiset.mem_coe.mpr List.mem_cons_self) ⟨n,_,congrArg (fun t => wPair t _) hn⟩
  have hs : M (τ lSid) (τ lJ) := h _ (Multiset.mem_coe.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
  have he := hfun _ _ _ hj hs
  intro f hf
  simp only [rule_AS_SIGN_TWO, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨t, hk.trans (congrArg (wMult t) he)⟩
  · exact True.intro

theorem l_md_postF : ∀ {M : lTable} {r : Rule} {σ : Subst}, r ∈ MD.MDRules thy.sig → ∀ f ∈ r.concs, lFactF M (aNF (f.subst σ)) := by
  intro M r σ hr f hf
  apply l_irrelF
  change lIrrel f.symbol.name
  simp only [MD.MDRules, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image] at hr
  rcases hr with ((rfl | rfl | rfl | rfl) | ⟨s,_,rfl⟩)
  all_goals simp only [MD.fn, MD.out, MD.inn, MD.fresh, MD.pub, Multiset.mem_singleton] at hf
  all_goals subst f; first | decide | (change lIrrel "K"; decide)

theorem l_link_sameF : ∀ {M : lTable} {τ : Subst}, lPreF M rule_LINK τ → τ ⟨"K",.msg⟩ = τ ⟨"KP",.msg⟩ → τ ⟨"J",.msg⟩ = τ ⟨"JP",.msg⟩ := by
  intro M τ hp he
  obtain ⟨t,ht⟩ : ∃ t, τ ⟨"K",.msg⟩ = wMult t (τ ⟨"J",.msg⟩) := hp _ (Multiset.mem_coe.mpr List.mem_cons_self)
  obtain ⟨u,hu⟩ : ∃ u, τ ⟨"KP",.msg⟩ = wMult u (τ ⟨"JP",.msg⟩) := hp _ (Multiset.mem_coe.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
  have h := ht.symm.trans (he.trans hu)
  simp only [wMult,wA, Term.app.injEq, List.cons.injEq, and_true] at h
  exact h.2.2

theorem l_proto_postF : ∀ {M : lTable} {r : Rule} {τ : Subst}, r ∈ thy.rules → r ≠ rule_AS_SIGN_ONE → bVals τ → lFunc M → lPreF M r τ → lPostF M r τ := by
  intro M r τ hr hn hv hfun hp
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  all_goals
    first
    | exact (hn rfl).elim
    | exact l_as_sign_twoF hv hfun hp
    | exact l_ps_signF hv hp
    | (intro f hf; simp only [rule_ChanOut_S, rule_ChanIn_S, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf; subst f; change lMsgF M (τ ⟨"x",.msg⟩); exact hp _ (Multiset.mem_coe.mpr List.mem_cons_self))
    | (intro f hf; simp only [rule_PS_JOIN_ONE, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with (rfl|rfl|rfl|rfl) <;> first | exact True.intro | (rintro ⟨n,u,he⟩; simp [wPair,wA] at he))
    | (intro f hf; simp only [rule_AS_JOIN_ONE, rule_AS_JOIN_THREE, rule_PS_JOIN_TWO, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf; subst f; rintro ⟨n,u,he⟩; simp [wPair,wA] at he)
    | (intro f hf; apply l_irrelF; change lIrrel f.symbol.name; revert f; decide +kernel)

theorem l_row_step : ∀ {S S' : List Fact} {acts : List Fact} {ρ r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → ρ.acts = ↑acts → lStateF S [] ∨ False → True := by
  intros; trivial

theorem l_compare_row : ∀ {acts : List Fact} {ρ r : Rule} {σ : Subst} {M : lTable}, r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → ρ.acts = ↑acts → lPreF M r (fun v => mNorm (σ v)) → lRow acts := by
  intro acts ρ r σ M hr he ha hp f hf hn k kp j jp hargs hk
  obtain ⟨g,hg,hfg⟩ := (a_acts_mem ha he).1 f hf
  have hgn : g.symbol.name = "CompareLinkTokens" := (congrArg (fun f : Fact => f.symbol.name) hfg).symm.trans hn
  rcases l_origin hr with rfl | hno
  swap
  · exact (hno g hg hgn).elim
  have hgt : g = lCompare (wVar "K") (wVar "KP") (wVar "J") (wVar "JP") := by simpa [rule_LINK, Multiset.mem_coe] using hg
  subst g
  have ha' : [mNorm (σ ⟨"K",.msg⟩),mNorm (σ ⟨"KP",.msg⟩),mNorm (σ ⟨"J",.msg⟩),mNorm (σ ⟨"JP",.msg⟩)] = [k,kp,j,jp] := (congrArg Fact.args hfg).symm.trans hargs
  simp only [List.cons.injEq, and_true] at ha'
  rcases ha' with ⟨rfl,rfl,rfl,rfl⟩
  exact l_link_sameF hp hk

theorem l_trace_fact : ∀ {n} {tr : Trace n} {L : List (List Fact)} {q : Rat} {f : Fact}, tr.toList = L.map actSet → f ∈ tr.at q → ∃ row ∈ L, f ∈ row := by
  intro n tr L q f ht hm
  obtain ⟨i,hi,_,hf⟩ := hm
  have hvec : tr[i] ∈ tr.toList := by
    have hi' : i < tr.toList.length := by simpa using hi
    rw [← Vector.getElem_toList hi']
    exact List.getElem_mem hi'
  rw [ht, List.mem_map] at hvec
  obtain ⟨row,hrow,he⟩ := hvec
  rw [← he] at hf
  exact ⟨row,hrow,Multiset.mem_coe.mp hf⟩

theorem l_advance_state : ∀ {S S' : List Fact} {ns : List Term} {ρ r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ρ S' → r ∈ thy.protocol → ρ.EqE thy.equations thy.sig (r.subst σ) → σ.valuation thy.sig → lStateF S ns → lStateF S' ns := by
  intro S S' ns ρ r σ h hr he hv hs
  obtain ⟨hb,M,hm,hsm,hfacts⟩ := hs
  refine ⟨a_fr_decreases h hr he hb,?_⟩
  have hsup := l_support_step h hr he hsm
  let τ : Subst := fun v => mNorm (σ v)
  have hfinish : ∀ N : lTable, lFunc N → lSupport N S' ns → (∀ s j, M s j → N s j) → (∀ g ∈ r.concs, lFactF N (aNF (g.subst σ))) → ∃ Q, lFunc Q ∧ lSupport Q S' ns ∧ ∀ f ∈ S', lFactF Q (aNF f) := by
    intro N hn hn' hmn hpost
    refine ⟨N,hn,hn',?_⟩
    intro f hf
    rcases a_post_mem h he f hf with ho | ⟨g,hg,hh⟩
    · exact l_monotoneF hmn _ (hfacts f ho)
    · rw [hh]; exact hpost g hg
  by_cases hr' : r ∈ thy.rules
  · have bridge : ∀ {N : lTable}, lPostF N r τ → ∀ g ∈ r.concs, lFactF N (aNF (g.subst σ)) := by
      intro N hpost g hg; rw [b_fact_plain g σ (b_protocol_plain r hr' g hg)]; exact hpost g hg
    by_cases hsign : r = rule_AS_SIGN_ONE
    · subst r
      obtain ⟨n,hn,hns,hfr,hnfr⟩ := l_sign_one_resource h he hv hb
      let N := lExtend M (wF n) (τ lJ)
      have ht : lFunc N ∧ lSupport N S' ns := l_table_insert hm hsm hsup hns hfr hnfr
      apply hfinish N ht.1 ht.2 (fun _ _ h => Or.inl h)
      apply bridge; apply l_as_sign_oneF
      exact Or.inr ⟨hn,rfl⟩
    · apply hfinish M hm hsup (fun _ _ h => h)
      exact bridge (l_proto_postF hr' hsign (b_norm_vals σ hv) hm (l_state_pre h hr he hfacts))
  · have hmd : r ∈ MD.MDRules thy.sig := hr.resolve_left hr'
    exact hfinish M hm hsup (fun _ _ h => h) (l_md_postF hmd)

theorem l_fresh_state : ∀ {S S' : List Fact} {ns : List Term} {n : String}, aFreshPost S S' n → wF n ∉ ns → lStateF S ns → lStateF S' (wF n :: ns) := by
  intro S S' ns n h hn hs
  obtain ⟨hb,M,hM,hsm,hf⟩ := hs
  have hmem : ∀ f : Fact, f ∈ S' ↔ f ∈ S ∨ f = frFact (wF n) := by intro f; rw [← Multiset.mem_coe,h]; simp
  refine ⟨⟨?_,?_⟩, M, hM, l_support_fresh h hn hsm, ?_⟩
  · intro f hf hname
    rcases (hmem f).mp hf with ho|rfl
    · exact hb.1 f ho hname
    · exact ⟨n,rfl⟩
  · intro k
    change (S' : Multiset Fact).count _ ≤ _
    rw [h, Multiset.count_add, Multiset.count_singleton]
    by_cases he : k = n
    · subst k; have hh := hb.2 n; simp [hn] at hh; simp [hh]
    · have hh : wF k ≠ wF n := by simpa [wF] using he
      have hfr : frFact (wF k) ≠ frFact (wF n) := by simpa [frFact] using hh
      simpa [hh,hfr] using hb.2 k
  · intro f hS
    rcases (hmem f).mp hS with ho | rfl
    · exact hf f ho
    · rw [a_nf_fr]; exact True.intro

theorem l_run : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → lStateF S ns ∧ ∀ row ∈ tr, lRow row := by
  intro S tr ns h
  induction h with
  | nil =>
    refine ⟨⟨⟨by simp,by simp⟩, fun _ _ => False, ?_, ?_, by simp⟩, by simp⟩
    · intro s j j' h; exact h.elim
    · intro s j h; exact h.elim
  | @step S tr ns ρ S' acts h hst ha hnf ih =>
    rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,_,_,hf⟩
    · refine ⟨l_advance_state hst hr he hv ih.1,?_⟩
      intro row hrow
      rcases List.mem_append.mp hrow with ho | hh
      · exact ih.2 row ho
      · obtain rfl := List.mem_singleton.mp hh
        obtain ⟨_,M,_,_,hfacts⟩ := ih.1
        exact l_compare_row hr he ha (l_state_pre hst hr he hfacts)
    · exact (hnf _ hf).elim
  | @fresh S tr ns ρ S' acts x h hst ha hfx hns ih =>
    rcases a_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨n,hz,hs,hf⟩
    · exact (hst.not_newFresh (a_no_fr_concs hr σ he) x hfx).elim
    · rw [newFresh_iff] at hfx hf
      have hx : x = wF n := by simpa [frFact] using hfx.symm.trans hf
      subst x
      have he : acts = [] := (Multiset.coe_eq_zero acts).mp (ha.symm.trans hz)
      subst acts
      refine ⟨l_fresh_state hs hns ih.1,?_⟩
      intro row hrow
      rcases List.mem_append.mp hrow with ho | hh
      · exact ih.2 row ho
      · have erow := List.mem_singleton.mp hh
        subst row; intro g hg; cases hg

theorem MSR_verified : thy.MSR := by
  classical
  refine ⟨m_msr1, m_msr2, ?_⟩
  intro ρ hρ ρ' hEq t hall
  obtain ⟨f, hf, htf, hfr⟩ := hall _ (FactMultiset.EqE.refl _ _ _)
  have htf' : ∃ n : String, t = .const (.fresh n) := by
    cases t with
    | const c => cases c <;> simp_all [Term.isFreshName]
    | var v => contradiction
    | app g ts => contradiction
  obtain ⟨n, rfl⟩ := htf'
  by_contra hn
  have hc (g : Fact) (hg : g ∈ ρ'.prems) : Term.const (.fresh n) ∉ g.subTerms :=
    fun ht => hn ⟨g, hg, ht, rfl⟩
  obtain ⟨r, hr, σ, hσ, rfl⟩ := hρ
  have hok := m_rules_ok r hr
  obtain ⟨hw, hvals⟩ := m_norm_subst σ hσ
  let τ : Subst := fun v => mNorm (σ v)
  have he := m_concs_sub_eq r hok σ τ hσ.2 hw hvals
  obtain ⟨g, hg, htg, -⟩ := hall _ (hEq.2.2.2.symm.trans he)
  exact m_concs_clean r σ n hok hσ (m_prem_clean r ρ' σ n hok hEq.2.1 hc) g hg htg

namespace functional_correctness_verified_aux
theorem w_and_intro {θ : Valuation thy.sig} {φ ψ : Formula} (hφ : φ.sat thy.equations thy.sig wTrace θ) (hψ : ψ.sat thy.equations thy.sig wTrace θ) : (Formula.and φ ψ).sat thy.equations thy.sig wTrace θ := ⟨hφ,hψ⟩
end functional_correctness_verified_aux

open functional_correctness_verified_aux in
theorem functional_correctness_verified : thy.ExistsTrace lemma_functional_correctness := by
  refine ⟨_, wTrace, w_program_trace, w_admissible, ?_⟩
  intro θ
  unfold lemma_functional_correctness
  refine ⟨wTime 7, wTime 10, wTime 13, wTime 19, wTime 22, wTime 26, wTime 29, wTime 32, wTime 35, wTime 38, wTime 44, wTime 49, wTime 52, wTime 55, ?_⟩
  repeat' apply w_and_intro
  · exact w_no_reveal_formula "IssuerKeyReveal" "k1" _ (by decide)
  · exact w_no_reveal_formula "RevealEK" "k2" _ (by decide)
  · exact w_no_reveal_formula "RevealTsk" "k3" _ (by decide)
  · exact w_zero_occ _ "a" 6 (by decide) "PlatformInit" (by change tp 7 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "i" 9 (by decide) "IssuerJoinOne" (by change tp 10 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "j" 12 (by decide) "ASJoinOne" (by change tp 13 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "k" 18 (by decide) "PSJoinOne" (by change tp 19 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "l" 21 (by decide) "ASJoinTwo" (by change tp 22 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "m" 25 (by decide) "IssuerJoinTwo" (by change tp 26 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "n" 28 (by decide) "ASJoinThree" (by change tp 29 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "o" 31 (by decide) "PSJoinTwo" (by change tp 32 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "p" 34 (by decide) "ASJoinFour" (by change tp 35 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "q" 37 (by decide) "VerifierSignOne" (by change tp 38 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "r" 43 (by decide) "ASSignOne" (by change tp 44 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "s" 48 (by decide) "PSSignOne" (by change tp 49 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "t" 51 (by decide) "ASSignTwo" (by change tp 52 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · exact w_zero_occ _ "u" 54 (by decide) "VerifierVerifyOneWS" (by change tp 55 = tp _; rw [tp_inj]; decide +kernel) (by decide +kernel)
  · change (7 : Rat) < 10; decide
  · change (10 : Rat) < 13; decide
  · change (13 : Rat) < 19; decide
  · change (19 : Rat) < 22; decide
  · change (22 : Rat) < 26; decide
  · change (26 : Rat) < 29; decide
  · change (29 : Rat) < 32; decide
  · change (32 : Rat) < 35; decide
  · change (35 : Rat) < 38; decide
  · change (38 : Rat) < 44; decide
  · change (44 : Rat) < 49; decide
  · change (49 : Rat) < 52; decide
  · change (52 : Rat) < 55; decide
  · exact w_unique_formula "UniqueExecJoin" _ (by decide)
  · exact w_unique_formula "UniqueExecSign" _ (by decide)

theorem functional_correctness_dishonest_send_verified : thy.ExistsTrace lemma_functional_correctness_dishonest_send := by
    refine ⟨_, dTrace, d_program_trace, d_admissible, ?_⟩
    intro θ
    unfold lemma_functional_correctness_dishonest_send
    refine ⟨dVerifier, dNonce, wTime 55, ?_, ?_⟩
    · apply (w_occurrence dProgram _ "j" _).2
      refine ⟨54, by decide +kernel, ?_, wTwo "Confirm" (wP "other-verifier") (wF "nv"), by decide +kernel, ?_⟩
      · change (55 : Rat) = (54 : Nat) + 1
        decide +kernel
      · exact Fact.EqE.refl _ _ _
    · rintro ⟨i, hi⟩
      obtain ⟨k,hk,_,g,hg,he⟩ := (w_occurrence _ _ _ _).1 hi
      have hsend := d_send_audit _ (List.getElem_mem hk) g hg (by rw [← he.1]; rfl)
      subst g
      have he' : Fact.EqE thy.equations thy.sig (wTwo "Send" (wP "other-verifier") (wF "nv")) (wTwo "Send" (wP "verifier") (wF "nv")) := he
      have h := w_const_eq (by decide) (by decide) he'
      exact (by decide : wTwo "Send" (wP "other-verifier") (wF "nv") ≠ wTwo "Send" (wP "verifier") (wF "nv")) h

theorem functional_correctness_group_verification_verified : thy.ExistsTrace lemma_functional_correctness_group_verification := by
    refine ⟨_, dTrace, d_program_trace, d_admissible, ?_⟩
    intro θ
    unfold lemma_functional_correctness_group_verification
    let v : Dom thy.sig .msg := ⟨wP "verifier", ⟨rfl,rfl⟩, by simp⟩
    refine ⟨v, dVerifier, dNonce, wTime 38, wTime 55, ⟨?_, ?_⟩, ?_⟩
    · apply (w_occurrence dProgram _ "i" _).2
      refine ⟨37, by decide +kernel, ?_, wTwo "Send" (wP "verifier") (wF "nv"), by decide +kernel, ?_⟩
      · change (38 : Rat) = (37 : Nat) + 1
        decide +kernel
      · exact Fact.EqE.refl _ _ _
    · apply (w_occurrence dProgram _ "j" _).2
      refine ⟨54, by decide +kernel, ?_, wTwo "Confirm" (wP "other-verifier") (wF "nv"), by decide +kernel, ?_⟩
      · change (55 : Rat) = (54 : Nat) + 1
        decide +kernel
      · exact Fact.EqE.refl _ _ _
    · change ¬ EqE thy.equations thy.sig (wP "verifier") (wP "other-verifier")
      intro h
      have he := m_norm_eq h
      change wP "verifier" = wP "other-verifier" at he
      exact (by decide : wP "verifier" ≠ wP "other-verifier") he

theorem aliveness_verified : thy.AllTraces lemma_aliveness := by
  classical
  intro n tr htr had
  obtain ⟨S,trl,ns,hRun,hList⟩ := (Theory.traces_iff_run thy tr).mp htr
  have hn : n = trl.length := by simpa using congrArg List.length hList
  subst n
  have ht : tr = Trace.ofLists trl := Vector.toList_inj.mp (hList.trans (Trace.ofLists_toList trl).symm)
  subst tr
  intro θ
  unfold lemma_aliveness
  intro a b c i hc
  let τ := (((θ.upd ⟨"a",.msg⟩ a).upd ⟨"b",.msg⟩ b).upd ⟨"n",.msg⟩ c).upd ⟨"i",.temp⟩ i
  change (Formula.act (anonThree "Commit" (wVar "a") (wVar "b") (wVar "n")) "i").sat thy.equations thy.sig (Trace.ofLists trl) τ at hc
  obtain ⟨k,hk,acts,hacts,f,hf,hCommit⟩ := (Formula.sat_act ..).mp hc
  have hm := acts_mem_of_getElem? hacts
  have hfName : f.symbol.name = "Commit" := congrArg FactSymbol.name hCommit.1.symm
  obtain ⟨I,hFirst,hHonest⟩ := a_rows_honest hRun acts hm f hf hfName
  have hav : τ.1 ⟨"a",.msg⟩ = a.1 := by simp [τ,Valuation.upd,Valuation.updSubst]
  have haNF : mNorm a.1 = wP I := by
    have h := congrArg (fun g : Fact => g.args.head?) (a_nf_eq hCommit)
    rw [hFirst] at h
    change some (mNorm (τ.1 ⟨"a",.msg⟩)) = some (wP I) at h
    exact hav ▸ Option.some.inj h
  have haE : EqE thy.equations thy.sig a.1 (wP I) := by
    have h := (m_norm_subst τ.1 τ.2).2 ⟨"a",.msg⟩
    rwa [hav,haNF] at h
  by_cases hCreate : aSeenE trl (wOne "Create" (wP I))
  · left; left; left
    obtain ⟨row,hrow,g,hg,hgE⟩ := hCreate
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hrow
    refine ⟨wTime ((j : Rat) + 1),?_⟩
    change (Formula.act (wOne "Create" (wVar "a")) "j").sat thy.equations thy.sig (Trace.ofLists trl) (τ.upd ⟨"j",.temp⟩ (wTime ((j : Rat) + 1)))
    apply (Formula.sat_act ..).2
    refine ⟨j, by simp [wTime,Valuation.upd,Valuation.updSubst],row,hj,g,hg,?_⟩
    have he : Fact.EqE thy.equations thy.sig (wOne "Create" a.1) (wOne "Create" (wP I)) := ⟨rfl,.cons haE .nil⟩
    simpa [Fact.subst, Valuation.upd_val, hav] using he.trans hgE
  · have hReveal : aSeenE trl (wOne "IssuerKeyReveal" (wP I)) := by
      by_contra hNo
      have hs := a_run_safe hRun (a_trace_check trl had) (show aNoSources (wP I) trl from ⟨hCreate,hNo⟩)
      exact hs.2.2.2 acts hm f hf hfName hFirst
    left; left; right
    let domI : Dom thy.sig .msg := ⟨wP I,⟨rfl,rfl⟩,by simp⟩
    obtain ⟨row,hrow,g,hg,hgE⟩ := hReveal
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hrow
    refine ⟨domI,wTime ((j : Rat) + 1), ?_, ?_⟩
    · change (Formula.act (wOne "IssuerKeyReveal" (wVar "C")) "r").sat thy.equations thy.sig (Trace.ofLists trl) ((τ.upd ⟨"C",.msg⟩ domI).upd ⟨"r",.temp⟩ (wTime ((j : Rat) + 1)))
      apply (Formula.sat_act ..).2
      refine ⟨j,by simp [wTime,Valuation.upd,Valuation.updSubst],row,hj,g,hg,?_⟩
      simpa [Fact.subst, Valuation.upd_val, domI] using hgE
    · change (Formula.act (wOne "Honest" (wVar "C")) "i").sat thy.equations thy.sig (Trace.ofLists trl) ((τ.upd ⟨"C",.msg⟩ domI).upd ⟨"r",.temp⟩ (wTime ((j : Rat) + 1)))
      obtain ⟨row',hrow',g',hg',hE'⟩ := hHonest
      have hh : row' = acts := List.mem_singleton.mp hrow'
      subst row'
      apply (Formula.sat_act ..).2
      refine ⟨k,?_,acts,hacts,g',hg',?_⟩
      · simpa [Valuation.upd_val] using hk
      · simpa [Fact.subst, Valuation.upd_val, domI] using hE'

theorem weak_agreement_any_reveal_verified : thy.AllTraces lemma_weak_agreement_any_reveal := by
  classical
  intro n tr htr had
  obtain ⟨S,trl,ns,hRun,hList⟩ := (Theory.traces_iff_run thy tr).mp htr
  have hn : n = trl.length := by simpa using congrArg List.length hList
  subst n
  have ht : tr = Trace.ofLists trl := Vector.toList_inj.mp (hList.trans (Trace.ofLists_toList trl).symm)
  subst tr
  intro θ
  unfold lemma_weak_agreement_any_reveal
  intro a b c i hi
  let τ := (((θ.upd ⟨"a",.msg⟩ a).upd ⟨"b",.msg⟩ b).upd ⟨"n",.msg⟩ c).upd ⟨"i",.temp⟩ i
  change (Formula.act (anonThree "Commit" (wVar "a") (wVar "b") (wVar "n")) "i").sat thy.equations thy.sig (Trace.ofLists trl) τ at hi
  obtain ⟨k,hk,acts,hacts,f,hf,he⟩ := (Formula.sat_act ..).mp hi
  have hm := acts_mem_of_getElem? hacts
  have hname : f.symbol.name = "Commit" := congrArg FactSymbol.name he.1.symm
  have hav : τ.1 ⟨"a",.msg⟩ = a.1 := by simp [τ,Valuation.upd_val]
  have hbv : τ.1 ⟨"b",.msg⟩ = b.1 := by simp [τ,Valuation.upd_val]
  have hcv : τ.1 ⟨"n",.msg⟩ = c.1 := by simp [τ,Valuation.upd_val]
  have hargs := congrArg TamarinLib.Fact.args (a_nf_eq he)
  change [mNorm (τ.1 ⟨"a",.msg⟩),mNorm (τ.1 ⟨"b",.msg⟩),mNorm (τ.1 ⟨"n",.msg⟩)] = (aNF f).args at hargs
  rw [hav,hbv,hcv] at hargs
  have hsrc := b_sources_from_commit a b hRun (a_trace_check trl had) ⟨acts,hm,f,hf,hname,mNorm c.1,hargs.symm⟩
  rcases hsrc with h | h | h
  · left; left; left
    obtain ⟨d,row,hrow,g,hg,hge⟩ := h
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hrow
    refine ⟨d,wTime ((j : Rat) + 1),?_⟩
    change (Formula.act (anonThree "Running" (wVar "b") (wVar "a") (wVar "n2")) "j").sat thy.equations thy.sig (Trace.ofLists trl) ((τ.upd ⟨"n2",.msg⟩ d).upd ⟨"j",.temp⟩ (wTime ((j : Rat) + 1)))
    apply (Formula.sat_act ..).2
    refine ⟨j, by simp [Valuation.upd_val,wTime],row,hj,g,hg,?_⟩
    simpa [Fact.subst,Valuation.upd_val,hav,hbv] using hge
  · left; left; right
    obtain ⟨d,row,hrow,g,hg,hge⟩ := h
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hrow
    refine ⟨d,wTime ((j : Rat) + 1),?_⟩
    change (Formula.act (wOne "IssuerKeyReveal" (wVar "C")) "r").sat thy.equations thy.sig (Trace.ofLists trl) ((τ.upd ⟨"C",.msg⟩ d).upd ⟨"r",.temp⟩ (wTime ((j : Rat) + 1)))
    apply (Formula.sat_act ..).2
    refine ⟨j, by simp [Valuation.upd_val,wTime],row,hj,g,hg,?_⟩
    simpa [Fact.subst,Valuation.upd_val] using hge
  · left; right
    obtain ⟨d,row,hrow,g,hg,hge⟩ := h
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hrow
    refine ⟨d,wTime ((j : Rat) + 1),?_⟩
    change (Formula.act (wOne "RevealEK" (wVar "C")) "r").sat thy.equations thy.sig (Trace.ofLists trl) ((τ.upd ⟨"C",.msg⟩ d).upd ⟨"r",.temp⟩ (wTime ((j : Rat) + 1)))
    apply (Formula.sat_act ..).2
    refine ⟨j, by simp [Valuation.upd_val,wTime],row,hj,g,hg,?_⟩
    simpa [Fact.subst,Valuation.upd_val] using hge

namespace weak_agreement_verified_aux
set_option maxHeartbeats 5000000
theorem c_basic_post : cBasic := by
  intro A B P K r τ hr hIS hPS hPJ hIJ hPSig hIR hPR hTR hv hp
  have hpub := c_pub (P := P) (K := K) hv
  have hft : ∀ s t : String, τ ⟨s,.fresh⟩ ≠ (.const (.pub t) : Term) := by
    intro s t; obtain ⟨n,hn⟩ := hv.2 ⟨s,.fresh⟩ rfl; simp [hn,wF]
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  any_goals exact (hIS rfl).elim
  any_goals exact (hPS rfl).elim
  any_goals exact (hPJ rfl).elim
  any_goals exact (hIJ rfl).elim
  any_goals exact (hPSig rfl).elim
  any_goals exact c_ps_join_two hv hp
  all_goals clear hIS hPS hPJ hIJ hPSig
  all_goals simp [cPre,cPost,rule_ChanOut_S,rule_ChanIn_S,rule_ISSUER_KEY_REVEAL,rule_PLATFORM_CORRUPT,rule_ISSUER_JOIN_ONE,rule_REVEAL_TSK,rule_AS_JOIN_ONE,rule_AS_JOIN_TWO,rule_AS_JOIN_THREE,rule_AS_JOIN_FOUR,rule_VERIFIER_SIGN_ONE,rule_AS_SIGN_ONE,rule_AS_SIGN_TWO,rule_VERIFIER_VERIFY_ONE_WITH_STATE,rule_VERIFIER_VERIFY_ONE_NO_STATE,rule_LINK,rule_DEANONYMISE,cOrdered,Fact.subst,c_clean_app,b_tag_simp.1,b_tag_simp.2,c_const.1,hft,hpub,Multiset.mem_coe] at hp ⊢
  all_goals try tauto
  all_goals first
    | (obtain ⟨n,hn,hni⟩ := hp; rw [hn,c_const.2]; exact fun h => hIR rfl (hni.mp h))
    | (obtain ⟨⟨n,hn,_,hni⟩,⟨m,hm,_⟩⟩ := hp; rw [hn,hm,c_const.2]; exact ⟨hni (hPR rfl),by simp [wPK,wA,c_clean_app]⟩)
    | exact (hp.resolve_left (fun h => hTR rfl h.1)).2
    | (obtain ⟨n,hn,_⟩ := hp.2.2.1; rw [hn]; exact ⟨⟨⟨hp.2.1,hp.1⟩,by simp [wPK,wA,c_clean_app]⟩,hp.2.1,hp.1⟩)
end weak_agreement_verified_aux

open weak_agreement_verified_aux in
theorem weak_agreement_verified : thy.AllTraces lemma_weak_agreement := by
    classical
    intro n tr htr had
    obtain ⟨S,trl,ns,hRun,hList⟩ := (Theory.traces_iff_run thy tr).mp htr
    have hn : n = trl.length := by simpa using congrArg List.length hList
    subst n
    have ht : tr = Trace.ofLists trl := Vector.toList_inj.mp (hList.trans (Trace.ofLists_toList trl).symm)
    subst tr
    intro θ
    unfold lemma_weak_agreement
    intro a b c i hi
    let τ := (((θ.upd ⟨"a",.msg⟩ a).upd ⟨"b",.msg⟩ b).upd ⟨"n",.msg⟩ c).upd ⟨"i",.temp⟩ i
    change (Formula.act (anonThree "Commit" (wVar "a") (wVar "b") (wVar "n")) "i").sat thy.equations thy.sig (Trace.ofLists trl) τ at hi
    obtain ⟨k,hk,acts,hacts,f,hf,he⟩ := (Formula.sat_act ..).mp hi
    have hm := acts_mem_of_getElem? hacts
    have hname : f.symbol.name = "Commit" := congrArg FactSymbol.name he.1.symm
    have hav : τ.1 ⟨"a",.msg⟩ = a.1 := by simp [τ,Valuation.upd_val]
    have hbv : τ.1 ⟨"b",.msg⟩ = b.1 := by simp [τ,Valuation.upd_val]
    have hcv : τ.1 ⟨"n",.msg⟩ = c.1 := by simp [τ,Valuation.upd_val]
    have hargs := congrArg TamarinLib.Fact.args (a_nf_eq he)
    change [mNorm (τ.1 ⟨"a",.msg⟩),mNorm (τ.1 ⟨"b",.msg⟩),mNorm (τ.1 ⟨"n",.msg⟩)] = (aNF f).args at hargs
    rw [hav,hbv,hcv] at hargs
    have hC : ∃ t, (aNF f).args = [mNorm a.1,mNorm b.1,t] := ⟨mNorm c.1,hargs.symm⟩
    obtain ⟨honA,honB⟩ := c_honest_labels hRun acts hm f hf hname hC
    have hgood : ∀ row ∈ trl, ∀ g ∈ row, ∃ f, Fact.EqE thy.equations thy.sig f g ∧ ∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig := by
      intro row hrow g hg
      obtain ⟨f,_,heq,hd⟩ := b_run_good hRun row hrow g hg
      exact ⟨f,heq,hd⟩
    have hReveal : ∀ (tag : String) (d : Dom thy.sig .msg) (row : List Fact) (g : Fact), row ∈ trl → g ∈ row →
        g.symbol = ⟨tag,false,1⟩ → cLabel tag (mNorm d.1) g →
        (∃ p ∈ acts, p.symbol = ⟨"Honest",false,1⟩ ∧ cLabel "Honest" (mNorm d.1) p) →
        (Formula.ex ⟨"C",.msg⟩ (.ex ⟨"r",.temp⟩ (.and (.act (wOne tag (wVar "C")) "r") (.act (wOne "Honest" (wVar "C")) "i")))).sat thy.equations thy.sig (Trace.ofLists trl) τ := by
      intro tag d row g hrow hg hs hl hh
      obtain ⟨p,hp,hps,hpl⟩ := hh
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hrow
      refine ⟨d,wTime ((j : Rat) + 1),?_⟩
      let υ := (τ.upd ⟨"C",.msg⟩ d).upd ⟨"r",.temp⟩ (wTime ((j : Rat) + 1))
      change (Formula.act (wOne tag (wVar "C")) "r").sat thy.equations thy.sig (Trace.ofLists trl) υ ∧ (Formula.act (wOne "Honest" (wVar "C")) "i").sat thy.equations thy.sig (Trace.ofLists trl) υ
      constructor <;> apply (Formula.sat_act ..).2
      · refine ⟨j,by simp [υ,wTime],row,hj,g,hg,?_⟩
        simpa [Fact.subst,υ] using c_label_eq (p := d) hl hs (hgood row hrow g hg)
      · refine ⟨k,by simpa [υ] using hk,acts,hacts,p,hp,?_⟩
        simpa [Fact.subst,υ] using c_label_eq (p := d) hpl hps (hgood acts hm p hp)
    by_contra hnone
    have hno : cNoSource (mNorm a.1) (mNorm b.1) trl := by
      intro row hrow g hg hl
      apply hnone
      rcases hl with hI|hE|hT|hR
      · left; left; right
        exact hReveal "IssuerKeyReveal" a row g hrow hg (by simpa only [hI.1] using c_reveal_symbol hRun row hrow g hg (.inl hI.1)) hI honA
      · left; right
        exact hReveal "RevealEK" b row g hrow hg (by simpa only [hE.1] using c_reveal_symbol hRun row hrow g hg (.inr (.inl hE.1))) hE honB
      · right
        exact hReveal "RevealTsk" b row g hrow hg (by simpa only [hT.1] using c_reveal_symbol hRun row hrow g hg (.inr (.inr hT.1))) hT honB
      · left; left; left
        obtain ⟨fg,hshape,hge,hd⟩ := b_run_good hRun row hrow g hg
        obtain ⟨d,hge'⟩ := b_pick_running (a := a) (b := b) hshape hge hd hR
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hrow
        refine ⟨d,wTime ((j : Rat) + 1),?_⟩
        change (Formula.act (anonThree "Running" (wVar "b") (wVar "a") (wVar "n2")) "j").sat thy.equations thy.sig (Trace.ofLists trl) ((τ.upd ⟨"n2",.msg⟩ d).upd ⟨"j",.temp⟩ (wTime ((j : Rat) + 1)))
        apply (Formula.sat_act ..).2
        refine ⟨j,by simp [wTime],row,hj,g,hg,?_⟩
        simpa [Fact.subst,hav,hbv] using hge'
    exact (c_run_safe c_basic_post c_ps_one_post hRun (a_trace_check trl had) hno).2.2.2 acts hm f hf hname hC

theorem ni_agreement_any_reveal_verified : thy.AllTraces lemma_ni_agreement_any_reveal := by
  classical
  intro n tr htr had
  obtain ⟨S,trl,ns,hRun,hList⟩ := (Theory.traces_iff_run thy tr).mp htr
  have hn : n = trl.length := by simpa using congrArg List.length hList
  subst n
  have ht : tr = Trace.ofLists trl := Vector.toList_inj.mp (hList.trans (Trace.ofLists_toList trl).symm)
  subst tr
  intro θ
  unfold lemma_ni_agreement_any_reveal
  intro a b c i hi
  let τ := (((θ.upd ⟨"a",.msg⟩ a).upd ⟨"b",.msg⟩ b).upd ⟨"n",.msg⟩ c).upd ⟨"i",.temp⟩ i
  change (Formula.act (anonThree "Commit" (wVar "a") (wVar "b") (wVar "n")) "i").sat thy.equations thy.sig (Trace.ofLists trl) τ at hi
  obtain ⟨k,hk,acts,hacts,f,hf,he⟩ := (Formula.sat_act ..).mp hi
  have hm := acts_mem_of_getElem? hacts
  have hav : τ.1 ⟨"a",.msg⟩ = a.1 := by simp [τ,Valuation.upd_val]
  have hbv : τ.1 ⟨"b",.msg⟩ = b.1 := by simp [τ,Valuation.upd_val]
  have hcv : τ.1 ⟨"n",.msg⟩ = c.1 := by simp [τ,Valuation.upd_val]
  have hcommit : aNF f = anonThree "Commit" (mNorm a.1) (mNorm b.1) (mNorm c.1) := by
    rw [← a_nf_eq he]
    change anonThree "Commit" (mNorm (τ.1 ⟨"a",.msg⟩)) (mNorm (τ.1 ⟨"b",.msg⟩)) (mNorm (τ.1 ⟨"n",.msg⟩)) = _
    rw [hav,hbv,hcv]
  have hsrc : ∃ row ∈ trl, ∃ g ∈ row, g.symbol.name = "IssuerKeyReveal" ∨ g.symbol.name = "RevealEK" ∨ aNF g = anonThree "Running" (mNorm b.1) (mNorm a.1) (mNorm c.1) := by
    by_contra h
    have hno : nNoSource (mNorm a.1) (mNorm b.1) (mNorm c.1) trl := fun row hr g hg hu => h ⟨row,hr,g,hg,hu⟩
    exact (n_run_safe hRun (a_trace_check trl had) hno).2.2.2 acts hm f hf hcommit
  obtain ⟨row,hr,g,hg,hrev|hrev|hrun⟩ := hsrc
  · left; left; right
    obtain ⟨d,row',hr',g',hg',he'⟩ := n_source_occ hRun hr hg (Or.inl rfl) hrev
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr'
    refine ⟨d,wTime ((j : Rat) + 1),?_⟩
    change (Formula.act (wOne "IssuerKeyReveal" (wVar "C")) "r").sat thy.equations thy.sig (Trace.ofLists trl) ((τ.upd ⟨"C",.msg⟩ d).upd ⟨"r",.temp⟩ (wTime ((j : Rat) + 1)))
    apply (Formula.sat_act ..).2
    refine ⟨j, by simp [Valuation.upd_val,wTime],row',hj,g',hg',?_⟩
    simpa [Fact.subst,Valuation.upd_val] using he'
  · left; right
    obtain ⟨d,row',hr',g',hg',he'⟩ := n_source_occ hRun hr hg (Or.inr rfl) hrev
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr'
    refine ⟨d,wTime ((j : Rat) + 1),?_⟩
    change (Formula.act (wOne "RevealEK" (wVar "C")) "r").sat thy.equations thy.sig (Trace.ofLists trl) ((τ.upd ⟨"C",.msg⟩ d).upd ⟨"r",.temp⟩ (wTime ((j : Rat) + 1)))
    apply (Formula.sat_act ..).2
    refine ⟨j, by simp [Valuation.upd_val,wTime],row',hj,g',hg',?_⟩
    simpa [Fact.subst,Valuation.upd_val] using he'
  · left; left; left
    obtain ⟨row',hr',g',hg',he'⟩ := n_running_occ a b c hRun hr hg hrun
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr'
    refine ⟨wTime ((j : Rat) + 1),?_⟩
    change (Formula.act (anonThree "Running" (wVar "b") (wVar "a") (wVar "n")) "j").sat thy.equations thy.sig (Trace.ofLists trl) (τ.upd ⟨"j",.temp⟩ (wTime ((j : Rat) + 1)))
    apply (Formula.sat_act ..).2
    refine ⟨j, by simp [Valuation.upd_val,wTime],row',hj,g',hg',?_⟩
    simpa [Fact.subst,Valuation.upd_val,hav,hbv,hcv] using he'

namespace ni_agreement_verified_aux
set_option maxHeartbeats 5000000

theorem j_basic_post : jBasic := by
  intro T A B P K r τ hr hIS hPS hPJ hIJ hIR hPR hTR hv hp
  have hpub : ∀ s : String, jClean T P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨p,he⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [he]; exact j_const.1 _ _ _ _
  have hft : ∀ s t : String, τ ⟨s,.fresh⟩ ≠ (.const (.pub t) : Term) := by
    intro s t; obtain ⟨n,hn⟩ := hv.2 ⟨s,.fresh⟩ rfl; simp [hn,wF]
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  any_goals exact (hIS rfl).elim
  any_goals exact (hPS rfl).elim
  any_goals exact (hPJ rfl).elim
  any_goals exact (hIJ rfl).elim
  all_goals clear hIS hPS hPJ hIJ
  all_goals simp [jPre,jPost,rule_ChanOut_S,rule_ChanIn_S,rule_ISSUER_KEY_REVEAL,rule_PLATFORM_CORRUPT,rule_ISSUER_JOIN_ONE,rule_REVEAL_TSK,rule_AS_JOIN_ONE,rule_AS_JOIN_TWO,rule_AS_JOIN_THREE,rule_AS_JOIN_FOUR,rule_VERIFIER_SIGN_ONE,rule_AS_SIGN_ONE,rule_AS_SIGN_TWO,rule_VERIFIER_VERIFY_ONE_WITH_STATE,rule_VERIFIER_VERIFY_ONE_NO_STATE,rule_LINK,rule_DEANONYMISE,rule_PS_JOIN_TWO,rule_PS_SIGN_ONE,jFact,Fact.subst,j_clean_app,b_tag_simp.1,b_tag_simp.2,j_const.1,hft,hpub,Multiset.mem_coe] at hp ⊢
  all_goals try tauto
  all_goals first
    | (obtain ⟨n,hn,hni⟩ := hp; rw [hn,j_const.2]; exact fun h => hIR rfl (hni.mp h))
    | (obtain ⟨⟨n,hn,_,hni⟩,⟨m,hm,_⟩⟩ := hp; rw [hn,hm,j_const.2]; exact ⟨hni (hPR rfl),by simp [wPK,wA,j_clean_app]⟩)
    | exact (hp.resolve_left (fun h => hTR rfl h.1)).2
    | (obtain ⟨n,hn,_⟩ := hp.2.2.1; rw [hn]; exact ⟨⟨⟨hp.2.1,hp.1⟩,by simp [wPK,wA,j_clean_app]⟩,hp.2.1,hp.1⟩)
    | (have hpr : cPrf (.app ⟨"PRF",3⟩ [τ ⟨"DAASeed",.msg⟩,τ ⟨"Ki",.msg⟩,τ ⟨"cnt",.msg⟩]) := ⟨_,_,_,rfl⟩; simp only [hpr,or_true,true_or,true_and,or_false]; tauto)
    | skip
  let s := wA "PRF" [τ ⟨"DAASeed",.msg⟩,τ ⟨"Ki",.msg⟩,τ ⟨"cnt",.msg⟩]
  have hb := hp.1.2.1
  have hd : jClean T P K (wMult s (τ ⟨"B",.msg⟩)) := (j_clean_app T P K ⟨"multp",2⟩ _).2 (.inl ⟨.inr (.inr ⟨_,_,_,rfl⟩),hb⟩)
  refine ⟨⟨hp.1.1,hb,hp.1.2.2,by simpa [s,wA,wMult,j_clean_app] using hd⟩,?_⟩
  rcases hp.2.2 with ⟨_,hs⟩|⟨hs,_⟩
  · exact .inr ⟨_,_,_,s,_,rfl,hs⟩
  · exact .inl hs
end ni_agreement_verified_aux

open ni_agreement_verified_aux in
theorem ni_agreement_verified : thy.AllTraces lemma_ni_agreement := by
    classical
    intro n tr htr had
    obtain ⟨S,trl,ns,hRun,hList⟩ := (Theory.traces_iff_run thy tr).mp htr
    have hn : n = trl.length := by simpa using congrArg List.length hList
    subst n
    have ht : tr = Trace.ofLists trl := Vector.toList_inj.mp (hList.trans (Trace.ofLists_toList trl).symm)
    subst tr
    intro θ
    unfold lemma_ni_agreement
    intro a b c i hi
    let τ := (((θ.upd ⟨"a",.msg⟩ a).upd ⟨"b",.msg⟩ b).upd ⟨"n",.msg⟩ c).upd ⟨"i",.temp⟩ i
    change (Formula.act (anonThree "Commit" (wVar "a") (wVar "b") (wVar "n")) "i").sat thy.equations thy.sig (Trace.ofLists trl) τ at hi
    obtain ⟨k,hk,acts,hacts,f,hf,he⟩ := (Formula.sat_act ..).mp hi
    have hm := acts_mem_of_getElem? hacts
    have hname : f.symbol.name = "Commit" := congrArg FactSymbol.name he.1.symm
    have hav : τ.1 ⟨"a",.msg⟩ = a.1 := by simp [τ,Valuation.upd_val]
    have hbv : τ.1 ⟨"b",.msg⟩ = b.1 := by simp [τ,Valuation.upd_val]
    have hcv : τ.1 ⟨"n",.msg⟩ = c.1 := by simp [τ,Valuation.upd_val]
    have hCommit : aNF f = anonThree "Commit" (mNorm a.1) (mNorm b.1) (mNorm c.1) := by
      rw [← a_nf_eq he]
      change anonThree "Commit" (mNorm (τ.1 ⟨"a",.msg⟩)) (mNorm (τ.1 ⟨"b",.msg⟩)) (mNorm (τ.1 ⟨"n",.msg⟩)) = _
      rw [hav,hbv,hcv]
    have hC : ∃ t, (aNF f).args = [mNorm a.1,mNorm b.1,t] := ⟨mNorm c.1, congrArg Fact.args hCommit⟩
    obtain ⟨honA,honB⟩ := c_honest_labels hRun acts hm f hf hname hC
    have hgood : ∀ row ∈ trl, ∀ g ∈ row, ∃ f, Fact.EqE thy.equations thy.sig f g ∧ ∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig := by
      intro row hrow g hg
      obtain ⟨f,_,heq,hd⟩ := b_run_good hRun row hrow g hg
      exact ⟨f,heq,hd⟩
    have hReveal : ∀ (tag : String) (d : Dom thy.sig .msg) (row : List Fact) (g : Fact), row ∈ trl → g ∈ row →
        g.symbol = ⟨tag,false,1⟩ → cLabel tag (mNorm d.1) g →
        (∃ p ∈ acts, p.symbol = ⟨"Honest",false,1⟩ ∧ cLabel "Honest" (mNorm d.1) p) →
        (Formula.ex ⟨"C",.msg⟩ (.ex ⟨"r",.temp⟩ (.and (.act (wOne tag (wVar "C")) "r") (.act (wOne "Honest" (wVar "C")) "i")))).sat thy.equations thy.sig (Trace.ofLists trl) τ := by
      intro tag d row g hrow hg hs hl hh
      obtain ⟨p,hp,hps,hpl⟩ := hh
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hrow
      refine ⟨d,wTime ((j : Rat) + 1),?_⟩
      let υ := (τ.upd ⟨"C",.msg⟩ d).upd ⟨"r",.temp⟩ (wTime ((j : Rat) + 1))
      change (Formula.act (wOne tag (wVar "C")) "r").sat thy.equations thy.sig (Trace.ofLists trl) υ ∧ (Formula.act (wOne "Honest" (wVar "C")) "i").sat thy.equations thy.sig (Trace.ofLists trl) υ
      constructor <;> apply (Formula.sat_act ..).2
      · refine ⟨j,by simp [υ,wTime],row,hj,g,hg,?_⟩
        simpa [Fact.subst,υ] using c_label_eq (p := d) hl hs (hgood row hrow g hg)
      · refine ⟨k,by simpa [υ] using hk,acts,hacts,p,hp,?_⟩
        simpa [Fact.subst,υ] using c_label_eq (p := d) hpl hps (hgood acts hm p hp)
    by_contra hnone
    have hno : jNoSource (mNorm a.1) (mNorm b.1) (mNorm c.1) trl := by
      intro row hrow g hg hl
      apply hnone
      rcases hl with hI|hE|hT|hR
      · left; left; right
        exact hReveal "IssuerKeyReveal" a row g hrow hg (by simpa only [hI.1] using c_reveal_symbol hRun row hrow g hg (.inl hI.1)) hI honA
      · left; right
        exact hReveal "RevealEK" b row g hrow hg (by simpa only [hE.1] using c_reveal_symbol hRun row hrow g hg (.inr (.inl hE.1))) hE honB
      · right
        exact hReveal "RevealTsk" b row g hrow hg (by simpa only [hT.1] using c_reveal_symbol hRun row hrow g hg (.inr (.inr hT.1))) hT honB
      · left; left; left
        obtain ⟨rr,hr,g',hg',hge⟩ := n_running_occ a b c hRun hrow hg hR
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
        refine ⟨wTime ((j : Rat) + 1),?_⟩
        change (Formula.act (anonThree "Running" (wVar "b") (wVar "a") (wVar "n")) "j").sat thy.equations thy.sig (Trace.ofLists trl) (τ.upd ⟨"j",.temp⟩ (wTime ((j : Rat) + 1)))
        apply (Formula.sat_act ..).2
        refine ⟨j,by simp [wTime],rr,hj,g',hg',?_⟩
        simpa [Fact.subst,hav,hbv,hcv] using hge
    exact (j_run_safe j_basic_post hRun (a_trace_check trl had) hno).2.2.2 acts hm f hf hCommit

namespace i_agreement_falsified_aux
set_option maxHeartbeats 5000000

private abbrev iaPayload := wPair (wP "creI") wCredRaw
private abbrev iaRunning := anonThree "Running" (wP "platform") (wP "issuer") iaPayload

private def iaAudit (r : wInstr) : Prop :=
  ∀ g ∈ (wInst r).acts, g.symbol.name = "Running" → g = iaRunning

private instance (r : wInstr) : Decidable (iaAudit r) := by
  unfold iaAudit
  infer_instance

private theorem iaRunningAudit : ∀ r ∈ wProgram, iaAudit r := by
  decide +kernel

private theorem iaNoRunning {θ : Valuation thy.sig} {i : String}
    (hsub : (anonThree "Running" (wVar "a") (wVar "b") (wVar "n")).subst θ.1 =
      anonThree "Running" (wP "issuer") (wP "platform") iaPayload) :
    ¬ (Formula.act (anonThree "Running" (wVar "a") (wVar "b") (wVar "n")) i).sat
      thy.equations thy.sig wTrace θ := by
  intro h
  obtain ⟨k,hk,_,g,hg,he⟩ := (w_occurrence _ _ _ _).1 h
  have hgname : g.symbol.name = "Running" := (congrArg FactSymbol.name he.1).symm
  rw [hsub, iaRunningAudit _ (List.getElem_mem hk) g hg hgname] at he
  have he' : EqE thy.equations thy.sig (wP "issuer") (wP "platform") := by
    exact ((Forall2.cons_iff _).mp he.2).1
  have hc := m_norm_eq he'
  change wP "issuer" = wP "platform" at hc
  exact (by decide : wP "issuer" ≠ wP "platform") hc
end i_agreement_falsified_aux

open i_agreement_falsified_aux in
theorem i_agreement_falsified : ¬ thy.AllTraces lemma_i_agreement := by
    intro h
    let θ : Valuation thy.sig := ⟨Subst.ofList [], Subst.valuation_ofList _ (by simp)⟩
    let a : Dom thy.sig .msg := ⟨wP "issuer", ⟨rfl,rfl⟩, by simp⟩
    let b : Dom thy.sig .msg := ⟨wP "platform", ⟨rfl,rfl⟩, by simp⟩
    let c : Dom thy.sig .msg := ⟨iaPayload, ⟨rfl,rfl⟩, (show mGood iaPayload from by decide +kernel).1⟩
    have hsat := h _ wTrace w_program_trace w_admissible θ
    unfold lemma_i_agreement at hsat
    specialize hsat a b c (wTime 35)
    have hc : (Formula.act (anonThree "Commit" (wVar "a") (wVar "b") (wVar "n")) "i").sat
        thy.equations thy.sig wTrace ((((θ.upd ⟨"a",.msg⟩ a).upd ⟨"b",.msg⟩ b).upd ⟨"n",.msg⟩ c).upd ⟨"i",.temp⟩ (wTime 35)) := by
      apply (w_occurrence _ _ _ _).2
      refine ⟨34, by decide +kernel, ?_, anonThree "Commit" (wP "issuer") (wP "platform") iaPayload,
        by decide +kernel, ?_⟩
      · change (35 : Rat) = (34 : Nat) + 1
        decide +kernel
      · exact Fact.EqE.refl _ _ _
    rcases hsat hc with ((⟨j,hj⟩ | ⟨C,r,hr⟩) | ⟨C,r,hr⟩) | ⟨C,r,hr⟩
    · exact iaNoRunning (i := "j") (by rfl) hj.1.1
    · exact w_absent (f := wOne "IssuerKeyReveal" (wVar "C")) (i := "r") (by decide) hr.1
    · exact w_absent (f := wOne "RevealEK" (wVar "C")) (i := "r") (by decide) hr.1
    · exact w_absent (f := wOne "RevealTsk" (wVar "C")) (i := "r") (by decide) hr.1

namespace secrecy_cre_verified_aux
set_option maxHeartbeats 5000000 in
theorem s_j_basic : jBasic := by
  intro T A B P K r τ hr hIS hPS hPJ hIJ hIR hPR hTR hv hp
  have hpub : ∀ s : String, jClean T P K (τ ⟨s,.pub⟩) := by
    intro s; obtain ⟨p,he⟩ := hv.1 ⟨s,.pub⟩ rfl; rw [he]; exact j_const.1 _ _ _ _
  have hft : ∀ s t : String, τ ⟨s,.fresh⟩ ≠ (.const (.pub t) : Term) := by
    intro s t; obtain ⟨n,hn⟩ := hv.2 ⟨s,.fresh⟩ rfl; simp [hn,wF]
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  any_goals exact (hIS rfl).elim
  any_goals exact (hPS rfl).elim
  any_goals exact (hPJ rfl).elim
  any_goals exact (hIJ rfl).elim
  all_goals clear hIS hPS hPJ hIJ
  all_goals simp [jPre,jPost,rule_ChanOut_S,rule_ChanIn_S,rule_ISSUER_KEY_REVEAL,rule_PLATFORM_CORRUPT,rule_ISSUER_JOIN_ONE,rule_REVEAL_TSK,rule_AS_JOIN_ONE,rule_AS_JOIN_TWO,rule_AS_JOIN_THREE,rule_AS_JOIN_FOUR,rule_VERIFIER_SIGN_ONE,rule_AS_SIGN_ONE,rule_AS_SIGN_TWO,rule_VERIFIER_VERIFY_ONE_WITH_STATE,rule_VERIFIER_VERIFY_ONE_NO_STATE,rule_LINK,rule_DEANONYMISE,rule_PS_JOIN_TWO,rule_PS_SIGN_ONE,jFact,Fact.subst,j_clean_app,b_tag_simp.1,b_tag_simp.2,j_const.1,hft,hpub,Multiset.mem_coe] at hp ⊢
  all_goals try tauto
  all_goals first
    | (obtain ⟨n,hn,hni⟩ := hp; rw [hn,j_const.2]; exact fun h => hIR rfl (hni.mp h))
    | (obtain ⟨⟨n,hn,_,hni⟩,⟨m,hm,_⟩⟩ := hp; rw [hn,hm,j_const.2]; exact ⟨hni (hPR rfl),by simp [wPK,wA,j_clean_app]⟩)
    | exact (hp.resolve_left (fun h => hTR rfl h.1)).2
    | (obtain ⟨n,hn,_⟩ := hp.2.2.1; rw [hn]; exact ⟨⟨⟨hp.2.1,hp.1⟩,by simp [wPK,wA,j_clean_app]⟩,hp.2.1,hp.1⟩)
    | (have hpr : cPrf (.app ⟨"PRF",3⟩ [τ ⟨"DAASeed",.msg⟩,τ ⟨"Ki",.msg⟩,τ ⟨"cnt",.msg⟩]) := ⟨_,_,_,rfl⟩; simp only [hpr,or_true,true_or,true_and,or_false]; tauto)
    | skip
  let s := wA "PRF" [τ ⟨"DAASeed",.msg⟩,τ ⟨"Ki",.msg⟩,τ ⟨"cnt",.msg⟩]
  have hb := hp.1.2.1
  have hd : jClean T P K (wMult s (τ ⟨"B",.msg⟩)) := (j_clean_app T P K ⟨"multp",2⟩ _).2 (.inl ⟨.inr (.inr ⟨_,_,_,rfl⟩),hb⟩)
  refine ⟨⟨hp.1.1,hb,hp.1.2.2,by simpa [s,wA,wMult,j_clean_app] using hd⟩,?_⟩
  rcases hp.2.2 with ⟨_,hs⟩|⟨hs,_⟩
  · exact .inr ⟨_,_,_,s,_,rfl,hs⟩
  · exact .inl hs

set_option maxHeartbeats 3000000
end secrecy_cre_verified_aux

open secrecy_cre_verified_aux in
theorem secrecy_cre_verified : thy.AllTraces lemma_secrecy_cre := by
  classical
  intro n tr ht had
  obtain ⟨S,trl,ns,hRun,hList⟩ := (Theory.traces_iff_run thy tr).mp ht
  have hn : n = trl.length := by simpa using congrArg List.length hList
  subst n
  have ht : tr = Trace.ofLists trl := Vector.toList_inj.mp (hList.trans (Trace.ofLists_toList trl).symm)
  subst tr
  intro θ
  unfold lemma_secrecy_cre
  intro a b x i hi
  let τ := (((θ.upd ⟨"A",.msg⟩ a).upd ⟨"B",.msg⟩ b).upd ⟨"x",.msg⟩ x).upd ⟨"i",.temp⟩ i
  change (Formula.act (anonThree "Secret" (wVar "A") (wVar "B") (wVar "x")) "i").sat thy.equations thy.sig (Trace.ofLists trl) τ at hi
  obtain ⟨k,hk,acts,hacts,f,hf,he⟩ := (Formula.sat_act ..).mp hi
  have hm := acts_mem_of_getElem? hacts
  have hSec : aNF f = anonThree "Secret" (mNorm a.1) (mNorm b.1) (mNorm x.1) := by
    rw [← a_nf_eq he]
    change anonThree "Secret" (mNorm (τ.1 ⟨"A",.msg⟩)) (mNorm (τ.1 ⟨"B",.msg⟩)) (mNorm (τ.1 ⟨"x",.msg⟩)) = _
    simp [τ]
  obtain ⟨c,hc,hce⟩ := s_secret_commit hRun acts hm f hf _ _ _ hSec
  have hname : c.symbol.name = "Commit" := congrArg (fun f : Fact => f.symbol.name) hce
  obtain ⟨honA,honB⟩ := c_honest_labels hRun acts hm c hc hname ⟨_,congrArg Fact.args hce⟩
  have hgood : ∀ row ∈ trl, ∀ g ∈ row, ∃ f, Fact.EqE thy.equations thy.sig f g ∧ ∀ t ∈ f.args, t ∈ TSort.msg.dom ∧ t.wellSorted thy.sig := by
    intro row hr g hg
    obtain ⟨f,_,he,hd⟩ := b_run_good hRun row hr g hg
    exact ⟨f,he,hd⟩
  have hReveal : ∀ (tag : String) (d : Dom thy.sig .msg) (row : List Fact) (g : Fact), row ∈ trl → g ∈ row →
      g.symbol = ⟨tag,false,1⟩ → cLabel tag (mNorm d.1) g →
      (∃ p ∈ acts, p.symbol = ⟨"Honest",false,1⟩ ∧ cLabel "Honest" (mNorm d.1) p) →
      (Formula.ex ⟨"C",.msg⟩ (.ex ⟨"r",.temp⟩ (.and (.act (wOne tag (wVar "C")) "r") (.act (wOne "Honest" (wVar "C")) "i")))).sat thy.equations thy.sig (Trace.ofLists trl) τ := by
    intro tag d row g hr hg hs hl hh
    obtain ⟨p,hp,hps,hpl⟩ := hh
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
    refine ⟨d,wTime ((j : Rat) + 1),?_⟩
    let υ := (τ.upd ⟨"C",.msg⟩ d).upd ⟨"r",.temp⟩ (wTime ((j : Rat) + 1))
    change (Formula.act (wOne tag (wVar "C")) "r").sat thy.equations thy.sig (Trace.ofLists trl) υ ∧ (Formula.act (wOne "Honest" (wVar "C")) "i").sat thy.equations thy.sig (Trace.ofLists trl) υ
    constructor <;> apply (Formula.sat_act ..).2
    · refine ⟨j,by simp [υ,wTime],row,hj,g,hg,?_⟩
      simpa [Fact.subst,υ] using c_label_eq (p := d) hl hs (hgood row hr g hg)
    · refine ⟨k,by simpa [υ] using hk,acts,hacts,p,hp,?_⟩
      simpa [Fact.subst,υ] using c_label_eq (p := d) hpl hps (hgood acts hm p hp)
  by_contra hnone
  have hno : ∀ row ∈ trl, ∀ g ∈ row, ¬ (cLabel "IssuerKeyReveal" (mNorm a.1) g ∨ cLabel "RevealEK" (mNorm b.1) g ∨ cLabel "RevealTsk" (mNorm b.1) g) := by
    intro row hr g hg hl
    apply hnone
    rcases hl with hI|hE|hT
    · left; left; right
      exact hReveal "IssuerKeyReveal" a row g hr hg (by simpa only [hI.1] using c_reveal_symbol hRun row hr g hg (.inl hI.1)) hI honA
    · left; right
      exact hReveal "RevealEK" b row g hr hg (by simpa only [hE.1] using c_reveal_symbol hRun row hr g hg (.inr (.inl hE.1))) hE honB
    · right
      exact hReveal "RevealTsk" b row g hr hg (by simpa only [hT.1] using c_reveal_symbol hRun row hr g hg (.inr (.inr hT.1))) hT honB
  apply hnone
  left; left; left
  rintro ⟨j,hj⟩
  let υ := τ.upd ⟨"k",.temp⟩ j
  change (Formula.act (kFact (wVar "x")) "k").sat thy.equations thy.sig (Trace.ofLists trl) υ at hj
  obtain ⟨l,_,row,hrow,g,hg,hge⟩ := (Formula.sat_act ..).mp hj
  have hK : aNF g = kFact (mNorm x.1) := by
    rw [← a_nf_eq hge]
    change kFact (mNorm (υ.1 ⟨"x",.msg⟩)) = _
    simp [υ,τ]
  exact s_exclude s_j_basic hRun (a_trace_check trl had) hno ⟨acts,hm,f,hf,hSec⟩ row (acts_mem_of_getElem? hrow) g hg hK

theorem can_be_deanonymised_verified : thy.ExistsTrace lemma_can_be_deanonymised := by
  refine ⟨_, anonTrace, anon_trace, anon_admissible, ?_⟩
  intro θ
  unfold lemma_can_be_deanonymised
  refine ⟨anonApp, anonPS, anonSig, anonTsk, wTime 7, wTime 55, wTime 52, wTime 56, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · apply (w_occurrence anonProgram _ "i" _).2
    refine ⟨6, by decide +kernel, ?_, wTwo "PlatformStart" (wP "app") (wP "platform"), by decide +kernel, Fact.EqE.refl _ _ _⟩
    change (7 : Rat) = (6 : Nat) + 1
    decide +kernel
  · apply (w_occurrence anonProgram _ "j" _).2
    refine ⟨54, by decide +kernel, ?_, wTwo "RevealPSTsk" (wP "platform") wTsk, by decide +kernel, Fact.EqE.refl _ _ _⟩
    change (55 : Rat) = (54 : Nat) + 1
    decide +kernel
  · apply (w_occurrence anonProgram _ "k" _).2
    refine ⟨51, by decide +kernel, ?_, anonThree "ASSendFullSignature" (wP "app") (wP "platform") wSigma, by decide +kernel, Fact.EqE.refl _ _ _⟩
    change (52 : Rat) = (51 : Nat) + 1
    decide +kernel
  · apply (w_occurrence anonProgram _ "l" _).2
    refine ⟨55, by decide +kernel, ?_, anonThree "DeAnonymised" (wP "platform") wTsk wSigma, by decide +kernel, Fact.EqE.refl _ _ _⟩
    change (56 : Rat) = (55 : Nat) + 1
    decide +kernel

theorem user_controlled_independent_link_tokens_verified : thy.AllTraces lemma_user_controlled_independent_link_tokens := by
  intro n tr htr _
  obtain ⟨S,L,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).1 htr
  simp only [lemma_user_controlled_independent_link_tokens, Formula.holds, Formula.sat]
  intro θ k kp j jp i h hk
  obtain ⟨g,hg,hge⟩ := h.1.2
  have hfg : Fact.EqE thy.equations thy.sig (lCompare k.1 kp.1 j.1 jp.1) g := by
    simpa [Fact.subst, Valuation.updSubst, Var.mk.injEq] using hge
  obtain ⟨row,hrow,hgm⟩ := l_trace_fact ht hg
  have hargs : (aNF g).args = [mNorm k.1,mNorm kp.1,mNorm j.1,mNorm jp.1] := (congrArg Fact.args (a_nf_eq hfg)).symm
  have hgn : g.symbol.name = "CompareLinkTokens" := (congrArg FactSymbol.name hfg.1).symm
  have hk' : EqE thy.equations thy.sig k.1 kp.1 := by
    simpa [Valuation.updSubst, Var.mk.injEq] using hk
  have hj := (l_run hr).2 row hrow g hgm hgn _ _ _ _ hargs (m_norm_eq hk')
  apply h.2
  have he : EqE thy.equations thy.sig j.1 jp.1 := (b_norm_dom j).trans ((EqE.of_eq hj).trans (b_norm_dom jp).symm)
  simpa [Valuation.updSubst, Var.mk.injEq] using he

end LM_ECC_DAA

#print axioms LM_ECC_DAA.MSR_verified
#print axioms LM_ECC_DAA.functional_correctness_verified
#print axioms LM_ECC_DAA.functional_correctness_dishonest_send_verified
#print axioms LM_ECC_DAA.functional_correctness_group_verification_verified
#print axioms LM_ECC_DAA.aliveness_verified
#print axioms LM_ECC_DAA.weak_agreement_any_reveal_verified
#print axioms LM_ECC_DAA.weak_agreement_verified
#print axioms LM_ECC_DAA.ni_agreement_any_reveal_verified
#print axioms LM_ECC_DAA.ni_agreement_verified
#print axioms LM_ECC_DAA.i_agreement_falsified
#print axioms LM_ECC_DAA.secrecy_cre_verified
#print axioms LM_ECC_DAA.can_be_deanonymised_verified
#print axioms LM_ECC_DAA.user_controlled_independent_link_tokens_verified
