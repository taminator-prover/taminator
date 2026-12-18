import TamarinLib
open TamarinLib

namespace LM_Handover5G_N2

/-- Tamarin rule:
  rule send_secure:
    [ SndS(~cid,A,B,m) ]
  -->
    [ Sec(~cid,A,B,m) ]
-/

def rule_send_secure : Rule where
  name := "send_secure"
  prems := ([⟨⟨"SndS", false, 4⟩, [.var ⟨"cid", .fresh⟩, .var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Sec", false, 4⟩, [.var ⟨"cid", .fresh⟩, .var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule receive_secure:
    [ Sec(~cid,A,B,m) ]
  -->
    [ RcvS(~cid,A,B,m) ]
-/

def rule_receive_secure : Rule where
  name := "receive_secure"
  prems := ([⟨⟨"Sec", false, 4⟩, [.var ⟨"cid", .fresh⟩, .var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid", .fresh⟩, .var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule secureChannel_compromised_in:
    [ In(<~cid,A,B,x>) ]
  --[ Rev(A,'secureChannel')
    , Rev(B,'secureChannel')
    , Injected(x)
    ]->
    [ Sec(~cid,A,B,x) ]
-/

def rule_secureChannel_compromised_in : Rule where
  name := "secureChannel_compromised_in"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"cid", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"A", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"B", .msg⟩, .var ⟨"x", .msg⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"Rev", false, 2⟩, [.var ⟨"A", .msg⟩, .const (.pub "secureChannel")]⟩,
     ⟨⟨"Rev", false, 2⟩, [.var ⟨"B", .msg⟩, .const (.pub "secureChannel")]⟩,
     ⟨⟨"Injected", false, 1⟩, [.var ⟨"x", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Sec", false, 4⟩, [.var ⟨"cid", .fresh⟩, .var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"x", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule secureChannel_compromised_out:
    [ Sec(~cid,A,B,m) ]
  --[ Rev(B,'secureChannel')
    , Rev(A,'secureChannel')
    ]->
    [ Out(<~cid,m>) ]
-/

def rule_secureChannel_compromised_out : Rule where
  name := "secureChannel_compromised_out"
  prems := ([⟨⟨"Sec", false, 4⟩, [.var ⟨"cid", .fresh⟩, .var ⟨"A", .msg⟩, .var ⟨"B", .msg⟩, .var ⟨"m", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Rev", false, 2⟩, [.var ⟨"B", .msg⟩, .const (.pub "secureChannel")]⟩,
     ⟨⟨"Rev", false, 2⟩, [.var ⟨"A", .msg⟩, .const (.pub "secureChannel")]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"cid", .fresh⟩, .var ⟨"m", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule init_CN:
    [ Fr(~CN_ID) ]
  --[ CoreNetwork(~CN_ID) ]->
    [ !CN(~CN_ID)
    , Out(~CN_ID) ]
-/

def rule_init_CN : Rule where
  name := "init_CN"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"CN", true, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule init_HN:
    [ Fr(~sk_HN)
    , Fr(~HN_ID) ]
  --[ HomeNetwork(~HN_ID)
    , SKHN(~sk_HN)
    ]->
    [ !HSS(~HN_ID, ~sk_HN)
    , !Pk(~HN_ID, pk(~sk_HN))
    , Out(<~HN_ID, pk(~sk_HN)>) ]
-/

def rule_init_HN : Rule where
  name := "init_HN"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"sk_HN", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"HN_ID", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"SKHN", false, 1⟩, [.var ⟨"sk_HN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"HSS", true, 2⟩, [.var ⟨"HN_ID", .fresh⟩, .var ⟨"sk_HN", .fresh⟩]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"HN_ID", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"sk_HN", .fresh⟩]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"HN_ID", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"sk_HN", .fresh⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule init_RAN:
    [ Fr(~RAN_ID) ]
  --[ RadioAccessNetwork(~RAN_ID) ]->
    [ !NG_RAN(~RAN_ID)
    , Out(~RAN_ID) ]
-/

def rule_init_RAN : Rule where
  name := "init_RAN"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"RAN_ID", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"RAN_ID", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"NG_RAN", true, 1⟩, [.var ⟨"RAN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.var ⟨"RAN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule create_UE:
    [ Fr(~SUPI)
    , Fr(~PEI)
    , !CN(~CN_ID) ]
  --[ UserEquipment(~SUPI) ]->
    [ !UE(~SUPI, ~PEI, ~CN_ID) ]
-/

def rule_create_UE : Rule where
  name := "create_UE"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"PEI", .fresh⟩]⟩,
     ⟨⟨"CN", true, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"UE", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"PEI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule init_UE:
    let
      K_AMF = KDF(~K_SEAF, ~SUPI)
      K_gNB = KDF(K_AMF, 'MAX_NAS_COUNT')
      NH = KDF(K_AMF, K_gNB)
      NCC = '0'
    in
    [ !UE(~SUPI, ~PEI, ~CN_ID)
    , !CN(~CN_ID)
    , !HSS(~HN_ID, ~sk_HN)
    , !NG_RAN(~SRAN_ID)
    , !NG_RAN(~TRAN_ID)
    , Fr(~K_SEAF)
    , Fr(~GUTI_5G)
    , Fr(~PDU_SESSION_ID) ]
  --[ Subscribe(~SUPI, ~SRAN_ID)
    , HomeNet(~SUPI, ~HN_ID)
    , CreateValues(<~SUPI, ~K_SEAF, K_AMF>)
    , CreatePDUSession(~PDU_SESSION_ID, <~CN_ID, ~SUPI, ~SRAN_ID>)
    , KeyDerived(<'K_AMF', K_AMF>, ~K_SEAF, K_AMF, ~SUPI)
    , KeyDerived(<'K_gNB', K_gNB>, ~K_SEAF, K_AMF, ~SUPI)
    , Init('K_SEAF', ~K_SEAF)
    , Init('K_AMF', K_AMF)
    , Init('SUPI', ~SUPI)
    , GUTI(~GUTI_5G)
    , HN(~HN_ID)
    , SEAF(~K_SEAF)
    , SUPI(~SUPI)
    , PDU(~PDU_SESSION_ID)
    ]->
    [ !Ltk_sym(~SUPI, ~CN_ID, <'K_SEAF', ~K_SEAF>)
    , Session_key(~SUPI, ~CN_ID, <'K_AMF', K_AMF>)
    , Session_key(~SUPI, ~SRAN_ID, <'K_gNB', K_gNB>)
    , Intermediate_key(~SUPI, ~SRAN_ID, ~CN_ID, <'NH', NH>)
    , PDU_Session(~PDU_SESSION_ID, ~CN_ID, ~SUPI, ~SRAN_ID)
    , St_1_SRAN(~SRAN_ID, K_gNB, ~PDU_SESSION_ID, ~TRAN_ID)
    , St_1_UE(~SUPI, ~GUTI_5G, ~K_SEAF, ~K_SEAF, K_AMF, K_gNB, K_gNB, NCC, ~SRAN_ID, ~CN_ID, ~HN_ID)
    , St_1_CN(~CN_ID, ~K_SEAF, K_AMF, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID, NH, NCC, ~HN_ID) ]
-/

def rule_init_UE : Rule where
  name := "init_UE"
  prems := ([⟨⟨"UE", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"PEI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"CN", true, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"HSS", true, 2⟩, [.var ⟨"HN_ID", .fresh⟩, .var ⟨"sk_HN", .fresh⟩]⟩,
     ⟨⟨"NG_RAN", true, 1⟩, [.var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"NG_RAN", true, 1⟩, [.var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"K_SEAF", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"GUTI_5G", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Subscribe", false, 2⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"HomeNet", false, 2⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"CreateValues", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩]]]]⟩,
     ⟨⟨"CreatePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]]]⟩,
     ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩]], .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")]], .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"Init", false, 2⟩, [.const (.pub "K_SEAF"), .var ⟨"K_SEAF", .fresh⟩]⟩,
     ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩]]⟩,
     ⟨⟨"Init", false, 2⟩, [.const (.pub "SUPI"), .var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"GUTI", false, 1⟩, [.var ⟨"GUTI_5G", .fresh⟩]⟩,
     ⟨⟨"HN", false, 1⟩, [.var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"SEAF", false, 1⟩, [.var ⟨"K_SEAF", .fresh⟩]⟩,
     ⟨⟨"SUPI", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"PDU", false, 1⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Ltk_sym", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"K_SEAF", .fresh⟩]]⟩,
     ⟨⟨"Session_key", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩]]]⟩,
     ⟨⟨"Session_key", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")]]]⟩,
     ⟨⟨"Intermediate_key", false, 4⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NH"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")]]]]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"St_1_SRAN", false, 4⟩, [.var ⟨"SRAN_ID", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")], .var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"St_1_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")], .const (.pub "0"), .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"St_1_CN", false, 9⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")]], .const (.pub "0"), .var ⟨"HN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule connect_networks_N2:
    [ !NG_RAN(~RAN_ID)
    , !CN(~CN_ID)
    , Fr(~cid_N2) ]
  --[ OnlyOnce(~RAN_ID, ~CN_ID)
    , CID(~cid_N2)
    ]->
    [ !N2(~cid_N2, ~RAN_ID, ~CN_ID) ]
-/

def rule_connect_networks_N2 : Rule where
  name := "connect_networks_N2"
  prems := ([⟨⟨"NG_RAN", true, 1⟩, [.var ⟨"RAN_ID", .fresh⟩]⟩,
     ⟨⟨"CN", true, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"cid_N2", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"OnlyOnce", false, 2⟩, [.var ⟨"RAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"CID", false, 1⟩, [.var ⟨"cid_N2", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"RAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule reveal_sk_HN:
  	[ !HSS(~HN_ID, ~sk_HN) ]
  --[ Rev(~HN_ID, <'SK_HN', ~sk_HN>) ]->
  	[ Out(~sk_HN) ]
-/

def rule_reveal_sk_HN : Rule where
  name := "reveal_sk_HN"
  prems := ([⟨⟨"HSS", true, 2⟩, [.var ⟨"HN_ID", .fresh⟩, .var ⟨"sk_HN", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Rev", false, 2⟩, [.var ⟨"HN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "SK_HN"), .var ⟨"sk_HN", .fresh⟩]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"sk_HN", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule reveal_supi:
    [ !Ltk_sym(~SUPI, ~CN_ID, <'K_SEAF', ~K_SEAF>) ]
  --[ Rev(~SUPI, <'SUPI', ~SUPI>)
    , Rev(~CN_ID, <'SUPI', ~SUPI>)
    ]->
    [ Out(~SUPI) ]
-/

def rule_reveal_supi : Rule where
  name := "reveal_supi"
  prems := ([⟨⟨"Ltk_sym", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"K_SEAF", .fresh⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Rev", false, 2⟩, [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "SUPI"), .var ⟨"SUPI", .fresh⟩]]⟩,
     ⟨⟨"Rev", false, 2⟩, [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "SUPI"), .var ⟨"SUPI", .fresh⟩]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule reveal_ltk_k_seaf:
    [ !Ltk_sym(~SUPI, ~CN_ID, <'K_SEAF', ~K_SEAF>) ]
  --[ Rev(~SUPI, <'K_SEAF', ~K_SEAF>)
    , Rev(~CN_ID, <'K_SEAF', ~K_SEAF>)
    ]->
    [ Out(~K_SEAF) ]
-/

def rule_reveal_ltk_k_seaf : Rule where
  name := "reveal_ltk_k_seaf"
  prems := ([⟨⟨"Ltk_sym", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"K_SEAF", .fresh⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Rev", false, 2⟩, [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"K_SEAF", .fresh⟩]]⟩,
     ⟨⟨"Rev", false, 2⟩, [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"K_SEAF", .fresh⟩]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"K_SEAF", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule reveal_session_key_k_amf:
    [ Session_key(~SUPI, ~CN_ID, <'K_AMF', K_AMF>) ]
  --[ Rev(~SUPI, <'K_AMF', K_AMF>)
    , Rev(~CN_ID, <'K_AMF', K_AMF>)
    ]->
    [ Out(K_AMF) ]
-/

def rule_reveal_session_key_k_amf : Rule where
  name := "reveal_session_key_k_amf"
  prems := ([⟨⟨"Session_key", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Rev", false, 2⟩, [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"K_AMF", .msg⟩]]⟩,
     ⟨⟨"Rev", false, 2⟩, [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"K_AMF", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule reveal_session_key_k_gnb:
    [ Session_key(~SUPI, ~RAN_ID, <'K_gNB', K_gNB>) ]
  --[ Rev(~SUPI, <'K_gNB', K_gNB>)
    , Rev(~RAN_ID, <'K_gNB', K_gNB>)
    ]->
    [ Out(K_gNB) ]
-/

def rule_reveal_session_key_k_gnb : Rule where
  name := "reveal_session_key_k_gnb"
  prems := ([⟨⟨"Session_key", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"RAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .var ⟨"K_gNB", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Rev", false, 2⟩, [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .var ⟨"K_gNB", .msg⟩]]⟩,
     ⟨⟨"Rev", false, 2⟩, [.var ⟨"RAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .var ⟨"K_gNB", .msg⟩]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"K_gNB", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule reveal_intermediate_key_nh:
    [ Intermediate_key(~SUPI, ~RAN_ID, ~CN_ID, <'NH', NH>) ]
  --[ Rev(~SUPI, <'NH', NH>)
    , Rev(~RAN_ID, <'NH', NH>)
    , Rev(~CN_ID, <'NH', NH>)
    ]->
    [ Out(NH) ]
-/

def rule_reveal_intermediate_key_nh : Rule where
  name := "reveal_intermediate_key_nh"
  prems := ([⟨⟨"Intermediate_key", false, 4⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"RAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NH"), .var ⟨"NH", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Rev", false, 2⟩, [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NH"), .var ⟨"NH", .msg⟩]]⟩,
     ⟨⟨"Rev", false, 2⟩, [.var ⟨"RAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NH"), .var ⟨"NH", .msg⟩]]⟩,
     ⟨⟨"Rev", false, 2⟩, [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NH"), .var ⟨"NH", .msg⟩]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"NH", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule sran_snd_ho_req:
    let
      S2TTC = <'SRAN', ~SRAN_ID>
      msgOut = <'ho_req', ~TRAN_ID, S2TTC, ~PDU_SESSION_ID>
    in
    [ St_1_SRAN(~SRAN_ID, K_gNB, ~PDU_SESSION_ID, ~TRAN_ID)
    , !N2(~cid_N2, ~SRAN_ID, ~CN_ID) ]
  -->
    [ St_2_SRAN(~SRAN_ID, K_gNB, ~TRAN_ID, ~PDU_SESSION_ID)
    , SndS(~cid_N2, ~SRAN_ID, ~CN_ID, msgOut) ]
-/

def rule_sran_snd_ho_req : Rule where
  name := "sran_snd_ho_req"
  prems := ([⟨⟨"St_1_SRAN", false, 4⟩, [.var ⟨"SRAN_ID", .fresh⟩, .var ⟨"K_gNB", .msg⟩, .var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"St_2_SRAN", false, 4⟩, [.var ⟨"SRAN_ID", .fresh⟩, .var ⟨"K_gNB", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID", .fresh⟩]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "ho_req"), .app ⟨"pair", 2⟩ [.var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "SRAN"), .var ⟨"SRAN_ID", .fresh⟩], .var ⟨"PDU_SESSION_ID", .fresh⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_fwd_ho_req_hkd_old_kamf:
    let
      NH_fresh = KDF(K_AMF, NH)
      K_gNB_star = KDF(NH_fresh, ~TRAN_ID)
      K_AMF_change_flag = '0'
      NASC = <'NASC', K_AMF_change_flag>
      S2TTC = <'SRAN', ~SRAN_ID>
      msgIn = <'ho_req', ~TRAN_ID, S2TTC, ~PDU_SESSION_ID_SRAN>
      msgOut = <'ho_req', NH_fresh, NCC+'1', NASC, S2TTC, ~PDU_SESSION_ID_SRAN>
    in
    [ St_1_CN(~CN_ID, ~K_SEAF, K_AMF, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, NH, NCC, ~HN_ID)
    , !N2(~cid_N2_SRAN, ~SRAN_ID, ~CN_ID)
    , !N2(~cid_N2_TRAN, ~TRAN_ID, ~CN_ID)
    , PDU_Session(~PDU_SESSION_ID_SRAN, ~CN_ID, ~SUPI, ~SRAN_ID)
    , Fr(~PDU_SESSION_ID_TRAN)
    , RcvS(~cid_N2_SRAN, ~SRAN_ID, ~CN_ID, msgIn)
    , In(NCC) ]
  --[
      SessionHandover(<~SRAN_ID, ~TRAN_ID>, K_AMF, K_AMF, K_gNB_star)
    , NoRekeyingCN(K_AMF, K_gNB_star)
    , Running(~CN_ID, ~SUPI, <'UE','CN',<'K_AMF',K_AMF>>)
    , UsePDUSession(~PDU_SESSION_ID_SRAN, <~CN_ID, ~SUPI, ~SRAN_ID>)
    , CreatePDUSession(~PDU_SESSION_ID_TRAN, <~CN_ID, ~SUPI, ~TRAN_ID>)
    , PDU(~PDU_SESSION_ID_TRAN)
    ]->
    [ St_2_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, NASC, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH_fresh, NCC+'1', ~HN_ID)
    , Intermediate_key(~SUPI, ~TRAN_ID, ~CN_ID, <'NH', NH_fresh>)
    , Session_key(~SUPI, ~TRAN_ID, <'K_gNB', K_gNB_star>)
    , PDU_Session(~PDU_SESSION_ID_SRAN, ~CN_ID, ~SUPI, ~SRAN_ID)
    , PDU_Session(~PDU_SESSION_ID_TRAN, ~CN_ID, ~SUPI, ~TRAN_ID)
    , SndS(~cid_N2_TRAN, ~CN_ID, ~TRAN_ID, msgOut) ]
-/

def rule_cn_fwd_ho_req_hkd_old_kamf : Rule where
  name := "cn_fwd_ho_req_hkd_old_kamf"
  prems := ([⟨⟨"St_1_CN", false, 9⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2_SRAN", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2_TRAN", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2_SRAN", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "ho_req"), .app ⟨"pair", 2⟩ [.var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "SRAN"), .var ⟨"SRAN_ID", .fresh⟩], .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩]]]]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"NCC", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩], .var ⟨"K_AMF", .msg⟩, .var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩], .var ⟨"TRAN_ID", .fresh⟩]]⟩,
     ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩], .var ⟨"TRAN_ID", .fresh⟩]]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"K_AMF", .msg⟩]]]]⟩,
     ⟨⟨"UsePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]]]⟩,
     ⟨⟨"CreatePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩]]]⟩,
     ⟨⟨"PDU", false, 1⟩, [.var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_2_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩], .var ⟨"TRAN_ID", .fresh⟩], .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NASC"), .const (.pub "0")], .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"NCC", .msg⟩, .const (.pub "1")], .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Intermediate_key", false, 4⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NH"), .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩]]]⟩,
     ⟨⟨"Session_key", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩], .var ⟨"TRAN_ID", .fresh⟩]]]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2_TRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "ho_req"), .app ⟨"pair", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"NCC", .msg⟩, .const (.pub "1")], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NASC"), .const (.pub "0")], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "SRAN"), .var ⟨"SRAN_ID", .fresh⟩], .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_fwd_ho_req_hkd_new_kamf:
    let
      K_AMF_new = KDF(K_AMF, '0x01')
      K_gNB_new = KDF(K_AMF_new, 'MAX_NAS_COUNT')
      NH_fresh = KDF(K_AMF_new, K_gNB_new)
      K_gNB_star = KDF(K_gNB_new, ~TRAN_ID)
      K_AMF_change_flag = '1'
      NASC = <'NASC', K_AMF_change_flag>
      S2TTC = <'SRAN', ~SRAN_ID>
      msgIn = <'ho_req', ~TRAN_ID, S2TTC, ~PDU_SESSION_ID_SRAN>
      msgOut = <'ho_req', K_gNB_new, '0', NASC, S2TTC, ~PDU_SESSION_ID_SRAN>
    in
    [ St_1_CN(~CN_ID, ~K_SEAF, K_AMF, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, NH, NCC, ~HN_ID)
    , !UE(~SUPI, ~PEI, ~CN_ID)
    , !N2(~cid_N2_SRAN, ~SRAN_ID, ~CN_ID)
    , !N2(~cid_N2_TRAN, ~TRAN_ID, ~CN_ID)
    , PDU_Session(~PDU_SESSION_ID_SRAN, ~CN_ID, ~SUPI, ~SRAN_ID)
    , Fr(~PDU_SESSION_ID_TRAN)
    , RcvS(~cid_N2_SRAN, ~SRAN_ID, ~CN_ID, msgIn)
    , In(NCC) ]
  --[
      SessionHandover(<~SRAN_ID, ~TRAN_ID>, K_AMF, K_AMF_new, K_gNB_star)
    , RekeyingCN(K_AMF_new, K_gNB_star)
    , KeyDerived(<'K_AMF', K_AMF_new>, ~K_SEAF, K_AMF, ~SUPI)
    , Running(~CN_ID, ~SUPI, <'UE','CN',<'K_AMF',K_AMF_new>>)
    , UsePDUSession(~PDU_SESSION_ID_SRAN, <~CN_ID, ~SUPI, ~SRAN_ID>)
    , CreatePDUSession(~PDU_SESSION_ID_TRAN, <~CN_ID, ~SUPI, ~TRAN_ID>)
    , CreateValues(<~SUPI, ~K_SEAF, K_AMF_new>)
    ]->
    [ St_2_CN(~CN_ID, ~K_SEAF, K_AMF_new, K_gNB_star, ~SRAN_ID, ~TRAN_ID, NASC, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH_fresh, '0', ~HN_ID)
    , Intermediate_key(~SUPI, ~TRAN_ID, ~CN_ID, <'NH', NH_fresh>)
    , Intermediate_key(~SUPI, ~TRAN_ID, ~CN_ID, <'NH', K_gNB_new>)
    , Session_key(~SUPI, ~CN_ID, <'K_AMF', K_AMF_new>)
    , Session_key(~SUPI, ~TRAN_ID, <'K_gNB', K_gNB_star>)
    , PDU_Session(~PDU_SESSION_ID_SRAN, ~CN_ID, ~SUPI, ~SRAN_ID)
    , PDU_Session(~PDU_SESSION_ID_TRAN, ~CN_ID, ~SUPI, ~TRAN_ID)
    , SndS(~cid_N2_TRAN, ~CN_ID, ~TRAN_ID, msgOut) ]
-/

def rule_cn_fwd_ho_req_hkd_new_kamf : Rule where
  name := "cn_fwd_ho_req_hkd_new_kamf"
  prems := ([⟨⟨"St_1_CN", false, 9⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"UE", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"PEI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2_SRAN", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2_TRAN", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2_SRAN", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "ho_req"), .app ⟨"pair", 2⟩ [.var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "SRAN"), .var ⟨"SRAN_ID", .fresh⟩], .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩]]]]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"NCC", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩], .var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .var ⟨"TRAN_ID", .fresh⟩]]⟩,
     ⟨⟨"RekeyingCN", false, 2⟩, [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .var ⟨"TRAN_ID", .fresh⟩]]⟩,
     ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")]], .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")]]]]]⟩,
     ⟨⟨"UsePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]]]⟩,
     ⟨⟨"CreatePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩]]]⟩,
     ⟨⟨"CreateValues", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")]]]]⟩] : List Fact)
  concs := ([⟨⟨"St_2_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .var ⟨"TRAN_ID", .fresh⟩], .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NASC"), .const (.pub "1")], .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")]], .const (.pub "0"), .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Intermediate_key", false, 4⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NH"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")]]]]⟩,
     ⟨⟨"Intermediate_key", false, 4⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NH"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")]]]⟩,
     ⟨⟨"Session_key", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")]]]⟩,
     ⟨⟨"Session_key", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .var ⟨"TRAN_ID", .fresh⟩]]]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2_TRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "ho_req"), .app ⟨"pair", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .app ⟨"pair", 2⟩ [.const (.pub "0"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NASC"), .const (.pub "1")], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "SRAN"), .var ⟨"SRAN_ID", .fresh⟩], .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule tran_rcv_ho_req_snd_ack:
    let
      K_gNB_star = KDF(NH, ~TRAN_ID)
      NASC = <'NASC', K_AMF_change_flag>
      T2STC = <'TRAN', ~TRAN_ID>
      msgIn = <'ho_req', NH, NCC, NASC, S2TTC, ~PDU_SESSION_ID>
      msgOut = <'ho_req_ack', NCC, NASC, T2STC, ~PDU_SESSION_ID>
    in
    [ PDU_Session(~PDU_SESSION_ID, ~CN_ID, ~SUPI, ~SRAN_ID)
    , !N2(~cid_N2, ~TRAN_ID, ~CN_ID)
    , RcvS(~cid_N2, ~CN_ID, ~TRAN_ID, msgIn)
    , In(K_AMF_change_flag)
    , In(NCC) ]
  --[
      Running(~TRAN_ID, ~SUPI, <'UE','TRAN',<'K_gNB_star',K_gNB_star>>)
    , UsePDUSession(~PDU_SESSION_ID, <~CN_ID, ~SUPI, ~SRAN_ID>)
    ]->
    [ St_1_TRAN(~TRAN_ID, K_gNB_star, ~SRAN_ID, ~PDU_SESSION_ID)
    , PDU_Session(~PDU_SESSION_ID, ~CN_ID, ~SUPI, ~SRAN_ID)
    , SndS(~cid_N2, ~TRAN_ID, ~CN_ID, msgOut) ]
-/

def rule_tran_rcv_ho_req_snd_ack : Rule where
  name := "tran_rcv_ho_req_snd_ack"
  prems := ([⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "ho_req"), .app ⟨"pair", 2⟩ [.var ⟨"NH", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"NCC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NASC"), .var ⟨"K_AMF_change_flag", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"S2TTC", .msg⟩, .var ⟨"PDU_SESSION_ID", .fresh⟩]]]]]]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"K_AMF_change_flag", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"NCC", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Running", false, 3⟩, [.var ⟨"TRAN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .app ⟨"KDF", 2⟩ [.var ⟨"NH", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩]]]]]⟩,
     ⟨⟨"UsePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"St_1_TRAN", false, 4⟩, [.var ⟨"TRAN_ID", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"NH", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩], .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "ho_req_ack"), .app ⟨"pair", 2⟩ [.var ⟨"NCC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NASC"), .var ⟨"K_AMF_change_flag", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .var ⟨"TRAN_ID", .fresh⟩], .var ⟨"PDU_SESSION_ID", .fresh⟩]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_rcv_ho_req_ack:
    let
      msgIn = <'ho_req_ack', NCC, NASC, T2STC, ~PDU_SESSION_ID_SRAN>
    in
    [ St_2_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, NASC, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , !N2(~cid_N2, ~TRAN_ID, ~CN_ID)
    , RcvS(~cid_N2, ~TRAN_ID, ~CN_ID, msgIn) ]
  --[
      HandoverPreparationDone(K_AMF, K_gNB_star)
    ]->
    [ St_3_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, T2STC, NASC, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID) ]
-/

def rule_cn_rcv_ho_req_ack : Rule where
  name := "cn_rcv_ho_req_ack"
  prems := ([⟨⟨"St_2_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"NASC", .msg⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "ho_req_ack"), .app ⟨"pair", 2⟩ [.var ⟨"NCC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"NASC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"T2STC", .msg⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩]]]]]⟩] : List Fact)
  acts := ([⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_3_CN", false, 13⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"T2STC", .msg⟩, .var ⟨"NASC", .msg⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_snd_ho_cmd:
    let
      NASC = <'NASC', K_AMF_change_flag>
      T2STC = <'TRAN', ~TRAN_ID>
      msgOut = <'ho_cmd', NCC, NASC, T2STC, ~PDU_SESSION_ID_SRAN>
    in
    [ St_3_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, T2STC, NASC, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , PDU_Session(~PDU_SESSION_ID_SRAN, ~CN_ID, ~SUPI, ~SRAN_ID)
    , !N2(~cid_N2, ~SRAN_ID, ~CN_ID)
    , In(K_AMF_change_flag)
    , In(NCC) ]
  --[
      UsePDUSession(~PDU_SESSION_ID_SRAN, <~CN_ID, ~SUPI, ~SRAN_ID>)
    ]->
    [ St_4_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , PDU_Session(~PDU_SESSION_ID_SRAN, ~CN_ID, ~SUPI, ~SRAN_ID)
    , SndS(~cid_N2, ~CN_ID, ~SRAN_ID, msgOut) ]
-/

def rule_cn_snd_ho_cmd : Rule where
  name := "cn_snd_ho_cmd"
  prems := ([⟨⟨"St_3_CN", false, 13⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .var ⟨"TRAN_ID", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NASC"), .var ⟨"K_AMF_change_flag", .msg⟩], .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"K_AMF_change_flag", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"NCC", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"UsePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"St_4_CN", false, 11⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "ho_cmd"), .app ⟨"pair", 2⟩ [.var ⟨"NCC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NASC"), .var ⟨"K_AMF_change_flag", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .var ⟨"TRAN_ID", .fresh⟩], .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule sran_fwd_ho_cmd_snd_uplink_ran_status_transfer:
    let
      NASC = <'NASC', K_AMF_change_flag>
      UEC = <'TRAN', ~TRAN_ID>
      msgIn = <'ho_cmd', NCC, NASC, T2STC, ~PDU_SESSION_ID>
      msgOutUE = <'ho_cmd', NCC, NASC, UEC>
      msgOutCN = <'uplink_ran_status_transfer'>
    in
    [ St_2_SRAN(~SRAN_ID, K_gNB, ~TRAN_ID, ~PDU_SESSION_ID)
    , !N2(~cid_N2, ~SRAN_ID, ~CN_ID)
    , RcvS(~cid_N2, ~CN_ID, ~SRAN_ID, msgIn)
    , In(K_AMF_change_flag)
    , In(NCC) ]
  -->
    [ St_3_SRAN(~SRAN_ID, K_gNB)
    , Out(senc(msgOutUE, K_gNB))
    , SndS(~cid_N2, ~SRAN_ID, ~CN_ID, msgOutCN) ]
-/

def rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer : Rule where
  name := "sran_fwd_ho_cmd_snd_uplink_ran_status_transfer"
  prems := ([⟨⟨"St_2_SRAN", false, 4⟩, [.var ⟨"SRAN_ID", .fresh⟩, .var ⟨"K_gNB", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "ho_cmd"), .app ⟨"pair", 2⟩ [.var ⟨"NCC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NASC"), .var ⟨"K_AMF_change_flag", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"T2STC", .msg⟩, .var ⟨"PDU_SESSION_ID", .fresh⟩]]]]]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"K_AMF_change_flag", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"NCC", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"St_3_SRAN", false, 2⟩, [.var ⟨"SRAN_ID", .fresh⟩, .var ⟨"K_gNB", .msg⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "ho_cmd"), .app ⟨"pair", 2⟩ [.var ⟨"NCC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NASC"), .var ⟨"K_AMF_change_flag", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .var ⟨"TRAN_ID", .fresh⟩]]]], .var ⟨"K_gNB", .msg⟩]]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .const (.pub "uplink_ran_status_transfer")]⟩] : List Fact)

/-- Tamarin rule:
  rule ue_rcv_ho_cmd_old_kamf:
    let
      NH_fresh = KDF(K_AMF, KDF(K_AMF, NH))
      K_gNB_star = KDF(NH_fresh, ~TRAN_ID)
      K_AMF_change_flag = '0'
      NASC = <'NASC', K_AMF_change_flag>
      UEC = <'TRAN', ~TRAN_ID>
      NCC_in = NCC+'1'
      msgIn = <'ho_cmd', NCC_in, NASC, UEC>
    in
    [ St_1_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB, NH, NCC, ~SRAN_ID, ~CN_ID, ~HN_ID)
    , !UE(~SUPI, ~PEI, ~CN_ID)
    , In(senc(msgIn, K_gNB)) ]
  --[
      NoRekeyingUE(K_AMF, K_gNB_star)
    , KeyDerived(<'K_gNB_star', K_gNB_star>, ~K_SEAF, K_AMF, ~SUPI)
    , Bind(<'K_gNB_star', K_gNB_star>, NH_fresh)
    , Running(~SUPI, ~CN_ID, <'CN','UE',<'K_AMF',K_AMF>>)
    , Commit(~SUPI, ~CN_ID, <'UE','CN',<'K_AMF',K_AMF>>)
    , Running(~SUPI, ~TRAN_ID, <'TRAN','UE',<'K_gNB_star',K_gNB_star>>)
    , Commit(~SUPI, ~TRAN_ID, <'UE','TRAN',<'K_gNB_star',K_gNB_star>>)
    , Honest(~TRAN_ID)
    , Honest(~SRAN_ID)
    , Honest(~SUPI)
    , Honest(~CN_ID)
    , Secret(<'K_gNB', K_gNB>)
    , GUTI(~GUTI_5G)
    , HN(~HN_ID)
    , SEAF(~K_SEAF)
    , SUPI(~SUPI)
    , UseValues(<~SUPI, ~K_SEAF, K_AMF>)
    ]->
    [ St_2_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH_fresh, NCC_in, ~TRAN_ID, ~CN_ID, ~HN_ID) ]
-/

def rule_ue_rcv_ho_cmd_old_kamf : Rule where
  name := "ue_rcv_ho_cmd_old_kamf"
  prems := ([⟨⟨"St_1_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"UE", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"PEI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "ho_cmd"), .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"NCC", .msg⟩, .const (.pub "1")], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NASC"), .const (.pub "0")], .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .var ⟨"TRAN_ID", .fresh⟩]]]], .var ⟨"K_gNB", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩]], .var ⟨"TRAN_ID", .fresh⟩]]⟩,
     ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩]], .var ⟨"TRAN_ID", .fresh⟩]], .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"Bind", false, 2⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩]], .var ⟨"TRAN_ID", .fresh⟩]], .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩]]]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"K_AMF", .msg⟩]]]]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"K_AMF", .msg⟩]]]]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩]], .var ⟨"TRAN_ID", .fresh⟩]]]]]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩]], .var ⟨"TRAN_ID", .fresh⟩]]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .var ⟨"K_gNB", .msg⟩]]⟩,
     ⟨⟨"GUTI", false, 1⟩, [.var ⟨"GUTI_5G", .fresh⟩]⟩,
     ⟨⟨"HN", false, 1⟩, [.var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"SEAF", false, 1⟩, [.var ⟨"K_SEAF", .fresh⟩]⟩,
     ⟨⟨"SUPI", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"UseValues", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"St_2_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩]], .var ⟨"TRAN_ID", .fresh⟩], .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .var ⟨"NH", .msg⟩]], .app ⟨"union", 2⟩ [.var ⟨"NCC", .msg⟩, .const (.pub "1")], .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ue_rcv_ho_cmd_new_kamf:
    let
      K_AMF_new = KDF(K_AMF, '0x01')
      K_gNB_new = KDF(K_AMF_new, 'MAX_NAS_COUNT')
      NH_fresh = KDF(K_AMF_new, K_gNB_new)
      K_gNB_star = KDF(K_gNB_new, ~TRAN_ID)
      K_AMF_change_flag = '1'
      NASC = <'NASC', K_AMF_change_flag>
      UEC = <'TRAN', ~TRAN_ID>
      NCC_in = '0'
      msgIn = <'ho_cmd', NCC_in, NASC, UEC>
    in
    [ St_1_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB, NH, NCC, ~SRAN_ID, ~CN_ID, ~HN_ID)
    , !UE(~SUPI, ~PEI, ~CN_ID)
    , In(senc(msgIn, K_gNB)) ]
  --[
      RekeyingUE(K_AMF_new, K_gNB_star)
    , KeyDerived(<'K_AMF', K_AMF_new>, ~K_SEAF, K_AMF, ~SUPI)
    , KeyDerived(<'K_gNB_star', K_gNB_star>, ~K_SEAF, K_AMF_new, ~SUPI)
    , Bind(<'K_gNB_star', K_gNB_star>, K_gNB_new)
    , Running(~SUPI, ~CN_ID, <'CN','UE',<'K_AMF',K_AMF_new>>)
    , Commit(~SUPI, ~CN_ID, <'UE','CN',<'K_AMF',K_AMF_new>>)
    , Running(~SUPI, ~TRAN_ID, <'TRAN','UE',<'K_gNB_star',K_gNB_star>>)
    , Commit(~SUPI, ~TRAN_ID, <'UE','TRAN',<'K_gNB_star',K_gNB_star>>)
    , Honest(~TRAN_ID)
    , Honest(~SRAN_ID)
    , Honest(~SUPI)
    , Honest(~CN_ID)
    , Secret(<'K_gNB', K_gNB>)
    , GUTI(~GUTI_5G)
    , HN(~HN_ID)
    , SEAF(~K_SEAF)
    , SUPI(~SUPI)
    , UseValues(<~SUPI, ~K_SEAF, K_AMF>)
    ]->
    [ St_2_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF_new, K_gNB_star, NH_fresh, NCC_in, ~TRAN_ID, ~CN_ID, ~HN_ID) ]
-/

def rule_ue_rcv_ho_cmd_new_kamf : Rule where
  name := "ue_rcv_ho_cmd_new_kamf"
  prems := ([⟨⟨"St_1_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"UE", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"PEI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "ho_cmd"), .app ⟨"pair", 2⟩ [.const (.pub "0"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NASC"), .const (.pub "1")], .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .var ⟨"TRAN_ID", .fresh⟩]]]], .var ⟨"K_gNB", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"RekeyingUE", false, 2⟩, [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .var ⟨"TRAN_ID", .fresh⟩]]⟩,
     ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")]], .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .var ⟨"TRAN_ID", .fresh⟩]], .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"Bind", false, 2⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .var ⟨"TRAN_ID", .fresh⟩]], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")]]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")]]]]]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")]]]]]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .var ⟨"TRAN_ID", .fresh⟩]]]]]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .var ⟨"TRAN_ID", .fresh⟩]]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .var ⟨"K_gNB", .msg⟩]]⟩,
     ⟨⟨"GUTI", false, 1⟩, [.var ⟨"GUTI_5G", .fresh⟩]⟩,
     ⟨⟨"HN", false, 1⟩, [.var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"SEAF", false, 1⟩, [.var ⟨"K_SEAF", .fresh⟩]⟩,
     ⟨⟨"SUPI", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"UseValues", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"St_2_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")], .var ⟨"TRAN_ID", .fresh⟩], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_AMF", .msg⟩, .const (.pub "0x01")], .const (.pub "MAX_NAS_COUNT")]], .const (.pub "0"), .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer:
    let
      msgIn = <'uplink_ran_status_transfer'>
      msgOut = <'downlink_ran_status_transfer'>
    in
    [ St_4_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , !N2(~cid_N2_SRAN, ~SRAN_ID, ~CN_ID)
    , !N2(~cid_N2_TRAN, ~TRAN_ID, ~CN_ID)
    , RcvS(~cid_N2_SRAN, ~SRAN_ID, ~CN_ID, msgIn) ]
  -->
    [ St_5_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , SndS(~cid_N2_TRAN, ~CN_ID, ~TRAN_ID, msgOut) ]
-/

def rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer : Rule where
  name := "cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer"
  prems := ([⟨⟨"St_4_CN", false, 11⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2_SRAN", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2_TRAN", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2_SRAN", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .const (.pub "uplink_ran_status_transfer")]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"St_5_CN", false, 11⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2_TRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .const (.pub "downlink_ran_status_transfer")]⟩] : List Fact)

/-- Tamarin rule:
  rule ue_snd_ho_confirm:
    let
      msgOut = <'handover_confirm'>
    in
    [ St_2_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID) ]
  -->
    [ St_3_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , Out(senc(msgOut, K_gNB_star)) ]
-/

def rule_ue_snd_ho_confirm : Rule where
  name := "ue_snd_ho_confirm"
  prems := ([⟨⟨"St_2_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"St_3_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "handover_confirm"), .var ⟨"K_gNB_star", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify:
    let
      msgInCN = <'downlink_ran_status_transfer'>
      msgInUE = <'handover_confirm'>
      msgOut = <'handover_notify'>
    in
    [ St_1_TRAN(~TRAN_ID, K_gNB_star, ~SRAN_ID, ~PDU_SESSION_ID)
    , !N2(~cid_N2, ~TRAN_ID, ~CN_ID)
    , PDU_Session(~PDU_SESSION_ID, ~CN_ID, ~SUPI, ~SRAN_ID)
    , RcvS(~cid_N2, ~CN_ID, ~TRAN_ID, msgInCN)
    , In(senc(msgInUE, K_gNB_star)) ]
  --[
      Commit(~TRAN_ID, ~SUPI, <'TRAN','UE',<'K_gNB_star',K_gNB_star>>)
    , Honest(~TRAN_ID)
    , Honest(~SRAN_ID)
    , Honest(~SUPI)
    , Honest(~CN_ID)
    , UsePDUSession(~PDU_SESSION_ID, <~CN_ID, ~SUPI, ~SRAN_ID>)
    ]->
    [ St_2_TRAN(~TRAN_ID, K_gNB_star, ~SRAN_ID)
    , PDU_Session(~PDU_SESSION_ID, ~CN_ID, ~SUPI, ~SRAN_ID)
    , SndS(~cid_N2, ~TRAN_ID, ~CN_ID, msgOut) ]
-/

def rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify : Rule where
  name := "tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify"
  prems := ([⟨⟨"St_1_TRAN", false, 4⟩, [.var ⟨"TRAN_ID", .fresh⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .const (.pub "downlink_ran_status_transfer")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "handover_confirm"), .var ⟨"K_gNB_star", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Commit", false, 3⟩, [.var ⟨"TRAN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"K_gNB_star", .msg⟩]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"UsePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"St_2_TRAN", false, 3⟩, [.var ⟨"TRAN_ID", .fresh⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .const (.pub "handover_notify")]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_rcv_ho_notify:
    let
      msgIn = <'handover_notify'>
    in
    [ St_5_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , !N2(~cid_N2, ~TRAN_ID, ~CN_ID)
    , RcvS(~cid_N2, ~TRAN_ID, ~CN_ID, msgIn) ]
  --[
      HandoverExecutionDone('1', K_AMF, K_gNB_star)
    ]->
    [ St_6_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID) ]
-/

def rule_cn_rcv_ho_notify : Rule where
  name := "cn_rcv_ho_notify"
  prems := ([⟨⟨"St_5_CN", false, 11⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .const (.pub "handover_notify")]⟩] : List Fact)
  acts := ([⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_6_CN", false, 11⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule ue_snd_registration_req:
    let
      msgOut = <'MRU', ~GUTI_5G>
    in
    [ St_3_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID) ]
  --[
      GUTI_SND(~GUTI_5G)
    ]->
    [ St_4_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , Out(senc(msgOut, K_gNB_star)) ]
-/

def rule_ue_snd_registration_req : Rule where
  name := "ue_snd_registration_req"
  prems := ([⟨⟨"St_3_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"GUTI_SND", false, 1⟩, [.var ⟨"GUTI_5G", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_4_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "MRU"), .var ⟨"GUTI_5G", .fresh⟩], .var ⟨"K_gNB_star", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule tran_fwd_registration_req:
    let
      msgIn = <'MRU', GUTI_5G>
      msgOut = <'MRU', GUTI_5G>
    in
    [ St_2_TRAN(~TRAN_ID, K_gNB_star, ~SRAN_ID)
    , !N2(~cid_N2, ~TRAN_ID, ~CN_ID)
    , In(senc(msgIn, K_gNB_star)) ]
  --[
      GUTI_RCV(GUTI_5G)
    ]->
    [ St_3_TRAN(~TRAN_ID, K_gNB_star, ~SRAN_ID)
    , SndS(~cid_N2, ~TRAN_ID, ~CN_ID, msgOut) ]
-/

def rule_tran_fwd_registration_req : Rule where
  name := "tran_fwd_registration_req"
  prems := ([⟨⟨"St_2_TRAN", false, 3⟩, [.var ⟨"TRAN_ID", .fresh⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "MRU"), .var ⟨"GUTI_5G", .msg⟩], .var ⟨"K_gNB_star", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"GUTI_RCV", false, 1⟩, [.var ⟨"GUTI_5G", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_3_TRAN", false, 3⟩, [.var ⟨"TRAN_ID", .fresh⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "MRU"), .var ⟨"GUTI_5G", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_rcv_registration_req_snd_registration_accept:
    let
      msgIn = <'MRU', GUTI_5G>
      msgOut = <'registration_accept'>
    in
    [ St_6_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , !N2(~cid_N2, ~TRAN_ID, ~CN_ID)
    , RcvS(~cid_N2, ~TRAN_ID, ~CN_ID, msgIn) ]
  --[
      GUTI_RCV(GUTI_5G)
    ]->
    [ St_7_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , Out(senc(msgOut, K_AMF)) ]
-/

def rule_cn_rcv_registration_req_snd_registration_accept : Rule where
  name := "cn_rcv_registration_req_snd_registration_accept"
  prems := ([⟨⟨"St_6_CN", false, 11⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "MRU"), .var ⟨"GUTI_5G", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"GUTI_RCV", false, 1⟩, [.var ⟨"GUTI_5G", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_7_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "registration_accept"), .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_snd_identity_req_suci:
    let
      msgIn = <'MRU', GUTI_5G>
      msgOut = <'identity_request', 'suci'>
    in
    [ St_6_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , !N2(~cid_N2, ~TRAN_ID, ~CN_ID)
    , RcvS(~cid_N2, ~TRAN_ID, ~CN_ID, msgIn) ]
  --[
      IdentityRequestSUCI(K_AMF, K_gNB_star)
    , GUTI_RCV(GUTI_5G)
    ]->
    [ St_6a_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , Out(senc(msgOut, K_AMF)) ]
-/

def rule_cn_snd_identity_req_suci : Rule where
  name := "cn_snd_identity_req_suci"
  prems := ([⟨⟨"St_6_CN", false, 11⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "MRU"), .var ⟨"GUTI_5G", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩]⟩,
     ⟨⟨"GUTI_RCV", false, 1⟩, [.var ⟨"GUTI_5G", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_6a_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "identity_request"), .const (.pub "suci")], .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule ue_rcv_identity_req_suci_snd_rsp:
    let
      SUCI = <aenc(<~SUPI, ~R>, pk_HN), ~HN_ID>
      msgIn = <'identity_request', 'suci'>
      msgOut = <'identity_response', SUCI>
    in
    [ St_4_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , !HSS(~HN_ID, ~sk_HN)
    , !Pk(~HN_ID, pk_HN)
    , Fr(~R)
    , In(senc(msgIn, K_AMF)) ]
  --[
      SendSUCI(~SUPI, ~sk_HN)
    ]->
    [ St_4a_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , Out(senc(msgOut, K_AMF)) ]
-/

def rule_ue_rcv_identity_req_suci_snd_rsp : Rule where
  name := "ue_rcv_identity_req_suci_snd_rsp"
  prems := ([⟨⟨"St_4_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"HSS", true, 2⟩, [.var ⟨"HN_ID", .fresh⟩, .var ⟨"sk_HN", .fresh⟩]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"HN_ID", .fresh⟩, .var ⟨"pk_HN", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"R", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "identity_request"), .const (.pub "suci")], .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"SendSUCI", false, 2⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"sk_HN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_4a_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "identity_response"), .app ⟨"pair", 2⟩ [.app ⟨"aenc", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"R", .fresh⟩], .var ⟨"pk_HN", .msg⟩], .var ⟨"HN_ID", .fresh⟩]], .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_rcv_identity_rsp_suci_snd_identity_req_pei:
    let
      SUCI = <conc_supi, ~HN_ID>
      msgIn = <'identity_response', SUCI>
      msgOut = <'identity_request', 'pei'>
    in
    [ St_6a_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , In(senc(msgIn, K_AMF)) ]
  --[
      IdentityResponseSUCI(K_AMF, K_gNB_star)
    , IdentityRequestPEI(K_AMF, K_gNB_star)
    ]->
    [ St_6b_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , Out(senc(msgOut, K_AMF)) ]
-/

def rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei : Rule where
  name := "cn_rcv_identity_rsp_suci_snd_identity_req_pei"
  prems := ([⟨⟨"St_6a_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "identity_response"), .app ⟨"pair", 2⟩ [.var ⟨"conc_supi", .msg⟩, .var ⟨"HN_ID", .fresh⟩]], .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩]⟩,
     ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_6b_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "identity_request"), .const (.pub "pei")], .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule ue_rcv_identity_req_pei_snd_rsp:
    let
      msgIn = <'identity_request', 'pei'>
      msgOut = <'identity_response', ~PEI>
    in
    [ St_4a_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , !UE(~SUPI, ~PEI, ~CN_ID)
    , In(senc(msgIn, K_AMF)) ]
  -->
    [ St_4b_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , Out(senc(msgOut, K_AMF)) ]
-/

def rule_ue_rcv_identity_req_pei_snd_rsp : Rule where
  name := "ue_rcv_identity_req_pei_snd_rsp"
  prems := ([⟨⟨"St_4a_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"UE", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"PEI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "identity_request"), .const (.pub "pei")], .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"St_4b_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "identity_response"), .var ⟨"PEI", .fresh⟩], .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_rcv_identity_rsp_pei_snd_registration_accept:
    let
      msgIn = <'identity_response', PEI>
      msgOut = <'registration_accept'>
    in
    [ St_6b_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , In(senc(msgIn, K_AMF)) ]
  --[
      IdentityResponsePEI(K_AMF, K_gNB_star)
    ]->
    [ St_7_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , Out(senc(msgOut, K_AMF)) ]
-/

def rule_cn_rcv_identity_rsp_pei_snd_registration_accept : Rule where
  name := "cn_rcv_identity_rsp_pei_snd_registration_accept"
  prems := ([⟨⟨"St_6b_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "identity_response"), .var ⟨"PEI", .msg⟩], .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_7_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "registration_accept"), .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule ue_rcv_registration_accept_snd_registration_complete_1:
    let
      msgIn = <'registration_accept'>
      msgOut = <'registration_complete'>
    in
    [ St_4b_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , In(senc(msgIn, K_AMF)) ]
  --[
      IdentityRequestsDone(K_AMF, K_gNB_star)
    ]->
    [ St_5_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , Out(senc(msgOut, K_AMF)) ]
-/

def rule_ue_rcv_registration_accept_snd_registration_complete_1 : Rule where
  name := "ue_rcv_registration_accept_snd_registration_complete_1"
  prems := ([⟨⟨"St_4b_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "registration_accept"), .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_5_UE", false, 6⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "registration_complete"), .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule ue_rcv_registration_accept_snd_registration_complete_2:
    let
      msgIn = <'registration_accept'>
      msgOut = <'registration_complete'>
    in
    [ St_4_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB_star, NH, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , In(senc(msgIn, K_AMF)) ]
  --[
      NoIdentityRequests(K_AMF, K_gNB_star)
    ]->
    [ St_5_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , Out(senc(msgOut, K_AMF)) ]
-/

def rule_ue_rcv_registration_accept_snd_registration_complete_2 : Rule where
  name := "ue_rcv_registration_accept_snd_registration_complete_2"
  prems := ([⟨⟨"St_4_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "registration_accept"), .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"St_5_UE", false, 6⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "registration_complete"), .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_rcv_registration_complete_snd_rrc_iai:
    let
      msgIn = <'registration_complete'>
      msgOut = <'rrc_inactive_assistance_information'>
    in
    [ St_7_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , !N2(~cid_N2, ~TRAN_ID, ~CN_ID)
    , PDU_Session(~PDU_SESSION_ID_SRAN, ~CN_ID, ~SUPI, ~SRAN_ID)
    , In(senc(msgIn, K_AMF)) ]
  --[
      MobilityRegistrationUpdateDone(K_AMF, K_gNB_star)
    , Commit(~CN_ID, ~SUPI, <'CN','UE',<'K_AMF',K_AMF>>)
    , Honest(~TRAN_ID)
    , Honest(~SRAN_ID)
    , Honest(~SUPI)
    , Honest(~CN_ID)
    , UsePDUSession(~PDU_SESSION_ID_SRAN, <~CN_ID, ~SUPI, ~SRAN_ID>)
    ]->
    [ St_8_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , PDU_Session(~PDU_SESSION_ID_SRAN, ~CN_ID, ~SUPI, ~SRAN_ID)
    , SndS(~cid_N2, ~CN_ID, ~TRAN_ID, msgOut) ]
-/

def rule_cn_rcv_registration_complete_snd_rrc_iai : Rule where
  name := "cn_rcv_registration_complete_snd_rrc_iai"
  prems := ([⟨⟨"St_7_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "registration_complete"), .var ⟨"K_AMF", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"K_AMF", .msg⟩]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"UsePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"St_8_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .const (.pub "rrc_inactive_assistance_information")]⟩] : List Fact)

/-- Tamarin rule:
  rule tran_rcv_rrc_iai:
    let
      msgIn = <'rrc_inactive_assistance_information'>
    in
    [ St_3_TRAN(~TRAN_ID, K_gNB_star, ~SRAN_ID)
    , !N2(~cid_N2, ~TRAN_ID, ~CN_ID)
    , RcvS(~cid_N2, ~CN_ID, ~TRAN_ID, msgIn) ]
  -->
    [ St_4_TRAN(~TRAN_ID, ~SRAN_ID) ]
-/

def rule_tran_rcv_rrc_iai : Rule where
  name := "tran_rcv_rrc_iai"
  prems := ([⟨⟨"St_3_TRAN", false, 3⟩, [.var ⟨"TRAN_ID", .fresh⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .const (.pub "rrc_inactive_assistance_information")]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"St_4_TRAN", false, 2⟩, [.var ⟨"TRAN_ID", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_snd_ue_context_release_cmd:
    let
      msgOut = <'ue_context_release_command'>
    in
    [ St_8_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , !N2(~cid_N2, ~SRAN_ID, ~CN_ID) ]
  -->
    [ St_9_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , SndS(~cid_N2, ~CN_ID, ~SRAN_ID, msgOut) ]
-/

def rule_cn_snd_ue_context_release_cmd : Rule where
  name := "cn_snd_ue_context_release_cmd"
  prems := ([⟨⟨"St_8_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"St_9_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .const (.pub "ue_context_release_command")]⟩] : List Fact)

/-- Tamarin rule:
  rule sran_rcv_ue_context_release_cmd_snd_complete:
    let
      msgIn = <'ue_context_release_command'>
      msgOut = <'ue_context_release_complete'>
    in
    [ St_3_SRAN(~SRAN_ID, K_gNB)
    , !N2(~cid_N2, ~SRAN_ID, ~CN_ID)
    , RcvS(~cid_N2, ~CN_ID, ~SRAN_ID, msgIn) ]
  -->
    [ SndS(~cid_N2, ~SRAN_ID, ~CN_ID, msgOut) ]
-/

def rule_sran_rcv_ue_context_release_cmd_snd_complete : Rule where
  name := "sran_rcv_ue_context_release_cmd_snd_complete"
  prems := ([⟨⟨"St_3_SRAN", false, 2⟩, [.var ⟨"SRAN_ID", .fresh⟩, .var ⟨"K_gNB", .msg⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .const (.pub "ue_context_release_command")]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"SndS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .const (.pub "ue_context_release_complete")]⟩] : List Fact)

/-- Tamarin rule:
  rule cn_rcv_ue_context_release_complete:
    let
      msgIn = <'ue_context_release_complete'>
    in
    [ St_9_CN(~CN_ID, ~K_SEAF, K_AMF, K_gNB_star, GUTI_5G, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_SRAN, ~PDU_SESSION_ID_TRAN, NH, NCC, ~HN_ID)
    , !N2(~cid_N2, ~SRAN_ID, ~CN_ID)
    , PDU_Session(~PDU_SESSION_ID_SRAN, ~CN_ID, ~SUPI, ~SRAN_ID)
    , RcvS(~cid_N2, ~SRAN_ID, ~CN_ID, msgIn) ]
  --[
      HandoverExecutionDone('2', K_AMF, K_gNB_star)
    , UseValues(<~SUPI, ~K_SEAF, K_AMF>)
    , Secret(<'K_SEAF', ~K_SEAF>)
    , Secret(<'K_AMF', K_AMF>)
    , Secret(<'K_gNB_star', K_gNB_star>)
    , Secret(<'SUPI', ~SUPI>)
    , Honest(~TRAN_ID)
    , Honest(~SRAN_ID)
    , Honest(~SUPI)
    , Honest(~CN_ID)
    , Honest(~HN_ID)
    , UsePDUSession(~PDU_SESSION_ID_SRAN, <~CN_ID, ~SUPI, ~SRAN_ID>)
    ]->
    [ St_10_CN(~CN_ID, K_AMF, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID_TRAN, ~HN_ID)
    , PDU_Session(~PDU_SESSION_ID_SRAN, ~CN_ID, ~SUPI, ~SRAN_ID) ]
-/

def rule_cn_rcv_ue_context_release_complete : Rule where
  name := "cn_rcv_ue_context_release_complete"
  prems := ([⟨⟨"St_9_CN", false, 12⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩, .var ⟨"GUTI_5G", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"NH", .msg⟩, .var ⟨"NCC", .msg⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"N2", true, 3⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"RcvS", false, 4⟩, [.var ⟨"cid_N2", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .const (.pub "ue_context_release_complete")]⟩] : List Fact)
  acts := ([⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"K_AMF", .msg⟩, .var ⟨"K_gNB_star", .msg⟩]⟩,
     ⟨⟨"UseValues", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"K_AMF", .msg⟩]]]⟩,
     ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"K_SEAF", .fresh⟩]]⟩,
     ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"K_AMF", .msg⟩]]⟩,
     ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"K_gNB_star", .msg⟩]]⟩,
     ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "SUPI"), .var ⟨"SUPI", .fresh⟩]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"UsePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]]]⟩] : List Fact)
  concs := ([⟨⟨"St_10_CN", false, 6⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_AMF", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID_TRAN", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID_SRAN", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule init_next_handover:
    let
      K_AMF = KDF(~K_SEAF, ~SUPI)
      K_gNB = KDF(K_AMF, 'MAX_NAS_COUNT')
      NH = KDF(K_AMF, K_gNB)
      NCC = '0'
    in
    [ St_4_TRAN(~TRAN_ID, ~SRAN_ID)
    , St_5_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , St_10_CN(~CN_ID, K_AMF_OLD, ~SRAN_ID, ~TRAN_ID, ~PDU_SESSION_ID, ~HN_ID)
    , !NG_RAN(~RAN_ID)
    , !UE(~SUPI, ~PEI, ~CN_ID)
    , PDU_Session(~PDU_SESSION_ID, ~CN_ID, ~SUPI, ~TRAN_ID)
    , Fr(~K_SEAF) ]
  --[
      HandoverInit(<~SRAN_ID, ~TRAN_ID>, K_AMF_OLD, K_AMF)
    , ResetValues(<~SUPI, ~K_SEAF, K_AMF>)
    , Reset(~K_SEAF_initial, ~SUPI)
    , UsePDUSession(~PDU_SESSION_ID, <~CN_ID, ~SUPI, ~TRAN_ID>)
    , KeyDerived(<'K_AMF', K_AMF>, ~K_SEAF, K_AMF, ~SUPI)
    , KeyDerived(<'K_gNB', K_gNB>, ~K_SEAF, K_AMF, ~SUPI)
    , GUTI(~GUTI_5G)
    , SEAF(~K_SEAF)
    , SUPI(~SUPI)
    ]->
    [ !Ltk_sym(~SUPI, ~CN_ID, <'K_SEAF', ~K_SEAF>)
    , Session_key(~SUPI, ~CN_ID, <'K_AMF', K_AMF>)
    , Session_key(~SUPI, ~TRAN_ID, <'K_gNB', K_gNB>)
    , Intermediate_key(~SUPI, ~TRAN_ID, ~CN_ID, <'NH', NH>)
    , PDU_Session(~PDU_SESSION_ID, ~CN_ID, ~SUPI, ~TRAN_ID)
    , St_1_SRAN(~TRAN_ID, K_gNB, ~PDU_SESSION_ID, ~RAN_ID)
    , St_1_UE(~SUPI, ~GUTI_5G, ~K_SEAF_initial, ~K_SEAF, K_AMF, K_gNB, K_gNB, NCC, ~TRAN_ID, ~CN_ID, ~HN_ID)
    , St_1_CN(~CN_ID, ~K_SEAF, K_AMF, ~TRAN_ID, ~RAN_ID, ~PDU_SESSION_ID, NH, NCC, ~HN_ID) ]
-/

def rule_init_next_handover : Rule where
  name := "init_next_handover"
  prems := ([⟨⟨"St_4_TRAN", false, 2⟩, [.var ⟨"TRAN_ID", .fresh⟩, .var ⟨"SRAN_ID", .fresh⟩]⟩,
     ⟨⟨"St_5_UE", false, 6⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"St_10_CN", false, 6⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_AMF_OLD", .msg⟩, .var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"NG_RAN", true, 1⟩, [.var ⟨"RAN_ID", .fresh⟩]⟩,
     ⟨⟨"UE", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"PEI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"K_SEAF", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"HandoverInit", false, 3⟩, [.app ⟨"pair", 2⟩ [.var ⟨"SRAN_ID", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩], .var ⟨"K_AMF_OLD", .msg⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩]]⟩,
     ⟨⟨"ResetValues", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩]]]]⟩,
     ⟨⟨"Reset", false, 2⟩, [.var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"UsePDUSession", false, 2⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩]]]⟩,
     ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩]], .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")]], .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .var ⟨"SUPI", .fresh⟩]⟩,
     ⟨⟨"GUTI", false, 1⟩, [.var ⟨"GUTI_5G", .fresh⟩]⟩,
     ⟨⟨"SEAF", false, 1⟩, [.var ⟨"K_SEAF", .fresh⟩]⟩,
     ⟨⟨"SUPI", false, 1⟩, [.var ⟨"SUPI", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Ltk_sym", true, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"K_SEAF", .fresh⟩]]⟩,
     ⟨⟨"Session_key", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩]]]⟩,
     ⟨⟨"Session_key", false, 3⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")]]]⟩,
     ⟨⟨"Intermediate_key", false, 4⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NH"), .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")]]]]⟩,
     ⟨⟨"PDU_Session", false, 4⟩, [.var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"SUPI", .fresh⟩, .var ⟨"TRAN_ID", .fresh⟩]⟩,
     ⟨⟨"St_1_SRAN", false, 4⟩, [.var ⟨"TRAN_ID", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")], .var ⟨"PDU_SESSION_ID", .fresh⟩, .var ⟨"RAN_ID", .fresh⟩]⟩,
     ⟨⟨"St_1_UE", false, 11⟩, [.var ⟨"SUPI", .fresh⟩, .var ⟨"GUTI_5G", .fresh⟩, .var ⟨"K_SEAF_initial", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")], .const (.pub "0"), .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"CN_ID", .fresh⟩, .var ⟨"HN_ID", .fresh⟩]⟩,
     ⟨⟨"St_1_CN", false, 9⟩, [.var ⟨"CN_ID", .fresh⟩, .var ⟨"K_SEAF", .fresh⟩, .app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .var ⟨"TRAN_ID", .fresh⟩, .var ⟨"RAN_ID", .fresh⟩, .var ⟨"PDU_SESSION_ID", .fresh⟩, .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .app ⟨"KDF", 2⟩ [.app ⟨"KDF", 2⟩ [.var ⟨"K_SEAF", .fresh⟩, .var ⟨"SUPI", .fresh⟩], .const (.pub "MAX_NAS_COUNT")]], .const (.pub "0"), .var ⟨"HN_ID", .fresh⟩]⟩] : List Fact)

/-- restriction OnlyOnce: "All p q #i #j. OnlyOnce(p, q)@i & OnlyOnce(p, q)@j ==> #i = #j" -/
def restriction_OnlyOnce : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"q", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .all ⟨"j", .temp⟩ (
          .imp
            (.and
              (.act ⟨⟨"OnlyOnce", false, 2⟩, [.var ⟨"p", .msg⟩, .var ⟨"q", .msg⟩]⟩ "i")
              (.act ⟨⟨"OnlyOnce", false, 2⟩, [.var ⟨"p", .msg⟩, .var ⟨"q", .msg⟩]⟩ "j"))
            (.tpeq "i" "j")))))

/-- restriction GUTInotSEAF: "All p #i #j. GUTI(p)@i & SEAF(p)@j ==> F" -/
def restriction_GUTInotSEAF : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .not (.and
            (.act ⟨⟨"GUTI", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "i")
            (.act ⟨⟨"SEAF", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "j")))))

/-- restriction GUTInotSUPI: "All p #i #j. GUTI(p)@i & SUPI(p)@j ==> F" -/
def restriction_GUTInotSUPI : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .not (.and
            (.act ⟨⟨"GUTI", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "i")
            (.act ⟨⟨"SUPI", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "j")))))

/-- restriction GUTInotSKHN: "All p #i #j. GUTI(p)@i & SKHN(p)@j ==> F" -/
def restriction_GUTInotSKHN : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .not (.and
            (.act ⟨⟨"GUTI", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "i")
            (.act ⟨⟨"SKHN", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "j")))))

/-- restriction SEAFnotSUPI: "All p #i #j. SEAF(p)@i & SUPI(p)@j ==> F" -/
def restriction_SEAFnotSUPI : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .not (.and
            (.act ⟨⟨"SEAF", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "i")
            (.act ⟨⟨"SUPI", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "j")))))

/-- restriction SEAFnotHN: "All p #i #j. SEAF(p)@i & HN(p)@j ==> F" -/
def restriction_SEAFnotHN : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .not (.and
            (.act ⟨⟨"SEAF", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "i")
            (.act ⟨⟨"HN", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "j")))))

/-- restriction CIDnotSUPI: "All p #i #j. CID(p)@i & SUPI(p)@j ==> F" -/
def restriction_CIDnotSUPI : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .not (.and
            (.act ⟨⟨"CID", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "i")
            (.act ⟨⟨"SUPI", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "j")))))

/-- restriction PDUnotSUPI: "All p #i #j. PDU(p)@i & SUPI(p)@j ==> F" -/
def restriction_PDUnotSUPI : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .not (.and
            (.act ⟨⟨"PDU", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "i")
            (.act ⟨⟨"SUPI", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "j")))))

/-- restriction SKHNnotSUPI: "All p #i #j. SKHN(p)@i & SUPI(p)@j ==> F" -/
def restriction_SKHNnotSUPI : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .not (.and
            (.act ⟨⟨"SKHN", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "i")
            (.act ⟨⟨"SUPI", false, 1⟩, [.var ⟨"p", .msg⟩]⟩ "j")))))

/-- lemma executability_old_kamf_no_id_req: exists-trace
  "Ex x y
         s t
         #i1 #i2
         #i3 #i4
         #j1 #j2 #j3
         #j4 #j5 #j6 #j7
      .
         Init('K_AMF',x)@i1
       & RadioAccessNetwork(s)@i2
       & RadioAccessNetwork(t)@i3
       & SessionHandover(<s, t>, x, x, y)@i4
       & NoRekeyingCN(x,y)@j1
       & HandoverPreparationDone(x,y)@j2
       & NoRekeyingUE(x,y)@j3
       & HandoverExecutionDone('1',x,y)@j4
       & NoIdentityRequests(x,y)@j5
       & MobilityRegistrationUpdateDone(x,y)@j6
       & HandoverExecutionDone('2',x,y)@j7
       & not (Ex X data #r. Rev(X,data)@r)
       & not (Ex a b #k. IdentityRequestSUCI(a,b)@k)
       & not (Ex a b #k. IdentityResponseSUCI(a,b)@k)
       & not (Ex a b #k. IdentityRequestPEI(a,b)@k)
       & not (Ex a b #k. IdentityResponsePEI(a,b)@k)
       & not (Ex a b #k. RekeyingCN(a,b)@k)
       & not (Ex a b #k. RekeyingUE(a,b)@k)
       & not (Ex a b #k. IdentityRequestsDone(a,b)@k)
       & (All a #k. Init('K_AMF',a)@k ==> #k = #i1)
       & (All a #k. RadioAccessNetwork(a)@k ==> #k = #i2 | #k = #i3)
       & (All a b c d #k. SessionHandover(a,b,c,d)@k ==> #k = #i4)
       & (All a b #k. NoRekeyingCN(a,b)@k ==> #k = #j1)
       & (All a b #k. HandoverPreparationDone(a,b)@k ==> #k = #j2)
       & (All a b #k. NoRekeyingUE(a,b)@k ==> #k = #j3)
       & (All a b #k. HandoverExecutionDone('1',a,b)@k ==> #k = #j4)
       & (All a b #k. NoIdentityRequests(a,b)@k ==> #k = #j5)
       & (All a b #k. MobilityRegistrationUpdateDone(a,b)@k ==> #k = #j6)
       & (All a b #k. HandoverExecutionDone('2',a,b)@k ==> #k = #j7)
       & (All a b #k1 #k2. CoreNetwork(a)@k1
                         & CoreNetwork(b)@k2 ==> #k1 = #k2)
       & (All a b #k1 #k2. HomeNetwork(a)@k1
                         & HomeNetwork(b)@k2 ==> #k1 = #k2)
       & (All a b #k1 #k2. UserEquipment(a)@k1
                         & UserEquipment(b)@k2 ==> #k1 = #k2)
       & (All a b c d #k1 #k2. Subscribe(a,b)@k1
                             & Subscribe(c,d)@k2 ==> #k1 = #k2)" -/
def lemma_executability_old_kamf_no_id_req : Formula :=
  .ex ⟨"x", .msg⟩ (
    .ex ⟨"y", .msg⟩ (
      .ex ⟨"s", .msg⟩ (
        .ex ⟨"t", .msg⟩ (
          .ex ⟨"i1", .temp⟩ (
            .ex ⟨"i2", .temp⟩ (
              .ex ⟨"i3", .temp⟩ (
                .ex ⟨"i4", .temp⟩ (
                  .ex ⟨"j1", .temp⟩ (
                    .ex ⟨"j2", .temp⟩ (
                      .ex ⟨"j3", .temp⟩ (
                        .ex ⟨"j4", .temp⟩ (
                          .ex ⟨"j5", .temp⟩ (
                            .ex ⟨"j6", .temp⟩ (
                              .ex ⟨"j7", .temp⟩ (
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
                                                                                              (.and
                                                                                                (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"x", .msg⟩]⟩ "i1")
                                                                                                (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"s", .msg⟩]⟩ "i2"))
                                                                                              (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i3"))
                                                                                            (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x", .msg⟩, .var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i4"))
                                                                                          (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j1"))
                                                                                        (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j2"))
                                                                                      (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j3"))
                                                                                    (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j4"))
                                                                                  (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j5"))
                                                                                (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j6"))
                                                                              (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j7"))
                                                                            (.not (.ex ⟨"X", .msg⟩ (
                                                                                .ex ⟨"data", .msg⟩ (
                                                                                  .ex ⟨"r", .temp⟩ (
                                                                                    .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "r"))))))
                                                                          (.not (.ex ⟨"a", .msg⟩ (
                                                                              .ex ⟨"b", .msg⟩ (
                                                                                .ex ⟨"k", .temp⟩ (
                                                                                  .act ⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                        (.not (.ex ⟨"a", .msg⟩ (
                                                                            .ex ⟨"b", .msg⟩ (
                                                                              .ex ⟨"k", .temp⟩ (
                                                                                .act ⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                      (.not (.ex ⟨"a", .msg⟩ (
                                                                          .ex ⟨"b", .msg⟩ (
                                                                            .ex ⟨"k", .temp⟩ (
                                                                              .act ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                    (.not (.ex ⟨"a", .msg⟩ (
                                                                        .ex ⟨"b", .msg⟩ (
                                                                          .ex ⟨"k", .temp⟩ (
                                                                            .act ⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                  (.not (.ex ⟨"a", .msg⟩ (
                                                                      .ex ⟨"b", .msg⟩ (
                                                                        .ex ⟨"k", .temp⟩ (
                                                                          .act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                (.not (.ex ⟨"a", .msg⟩ (
                                                                    .ex ⟨"b", .msg⟩ (
                                                                      .ex ⟨"k", .temp⟩ (
                                                                        .act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                              (.not (.ex ⟨"a", .msg⟩ (
                                                                  .ex ⟨"b", .msg⟩ (
                                                                    .ex ⟨"k", .temp⟩ (
                                                                      .act ⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                            (.all ⟨"a", .msg⟩ (
                                                              .all ⟨"k", .temp⟩ (
                                                                .imp
                                                                  (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"a", .msg⟩]⟩ "k")
                                                                  (.tpeq "k" "i1")))))
                                                          (.all ⟨"a", .msg⟩ (
                                                            .all ⟨"k", .temp⟩ (
                                                              .imp
                                                                (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k")
                                                                (.or
                                                                  (.tpeq "k" "i2")
                                                                  (.tpeq "k" "i3"))))))
                                                        (.all ⟨"a", .msg⟩ (
                                                          .all ⟨"b", .msg⟩ (
                                                            .all ⟨"c", .msg⟩ (
                                                              .all ⟨"d", .msg⟩ (
                                                                .all ⟨"k", .temp⟩ (
                                                                  .imp
                                                                    (.act ⟨⟨"SessionHandover", false, 4⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩, .var ⟨"d", .msg⟩]⟩ "k")
                                                                    (.tpeq "k" "i4"))))))))
                                                      (.all ⟨"a", .msg⟩ (
                                                        .all ⟨"b", .msg⟩ (
                                                          .all ⟨"k", .temp⟩ (
                                                            .imp
                                                              (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                              (.tpeq "k" "j1"))))))
                                                    (.all ⟨"a", .msg⟩ (
                                                      .all ⟨"b", .msg⟩ (
                                                        .all ⟨"k", .temp⟩ (
                                                          .imp
                                                            (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                            (.tpeq "k" "j2"))))))
                                                  (.all ⟨"a", .msg⟩ (
                                                    .all ⟨"b", .msg⟩ (
                                                      .all ⟨"k", .temp⟩ (
                                                        .imp
                                                          (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                          (.tpeq "k" "j3"))))))
                                                (.all ⟨"a", .msg⟩ (
                                                  .all ⟨"b", .msg⟩ (
                                                    .all ⟨"k", .temp⟩ (
                                                      .imp
                                                        (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                        (.tpeq "k" "j4"))))))
                                              (.all ⟨"a", .msg⟩ (
                                                .all ⟨"b", .msg⟩ (
                                                  .all ⟨"k", .temp⟩ (
                                                    .imp
                                                      (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                      (.tpeq "k" "j5"))))))
                                            (.all ⟨"a", .msg⟩ (
                                              .all ⟨"b", .msg⟩ (
                                                .all ⟨"k", .temp⟩ (
                                                  .imp
                                                    (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                    (.tpeq "k" "j6"))))))
                                          (.all ⟨"a", .msg⟩ (
                                            .all ⟨"b", .msg⟩ (
                                              .all ⟨"k", .temp⟩ (
                                                .imp
                                                  (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                  (.tpeq "k" "j7"))))))
                                        (.all ⟨"a", .msg⟩ (
                                          .all ⟨"b", .msg⟩ (
                                            .all ⟨"k1", .temp⟩ (
                                              .all ⟨"k2", .temp⟩ (
                                                .imp
                                                  (.and
                                                    (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                    (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                  (.tpeq "k1" "k2")))))))
                                      (.all ⟨"a", .msg⟩ (
                                        .all ⟨"b", .msg⟩ (
                                          .all ⟨"k1", .temp⟩ (
                                            .all ⟨"k2", .temp⟩ (
                                              .imp
                                                (.and
                                                  (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                  (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                (.tpeq "k1" "k2")))))))
                                    (.all ⟨"a", .msg⟩ (
                                      .all ⟨"b", .msg⟩ (
                                        .all ⟨"k1", .temp⟩ (
                                          .all ⟨"k2", .temp⟩ (
                                            .imp
                                              (.and
                                                (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                              (.tpeq "k1" "k2")))))))
                                  (.all ⟨"a", .msg⟩ (
                                    .all ⟨"b", .msg⟩ (
                                      .all ⟨"c", .msg⟩ (
                                        .all ⟨"d", .msg⟩ (
                                          .all ⟨"k1", .temp⟩ (
                                            .all ⟨"k2", .temp⟩ (
                                              .imp
                                                (.and
                                                  (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k1")
                                                  (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"c", .msg⟩, .var ⟨"d", .msg⟩]⟩ "k2"))
                                                (.tpeq "k1" "k2")))))))))))))))))))))))

/-- lemma executability_old_kamf_id_req: exists-trace
  "Ex x y
         s t
         #i1 #i2 #i3 #i4
         #j1 #j2 #j3 #j4 #j5
         #j6 #j7 #j8 #j9 #j10 #j11
      .
         Init('K_AMF',x)@i1
       & RadioAccessNetwork(s)@i2
       & RadioAccessNetwork(t)@i3
       & SessionHandover(<s, t>, x, x, y)@i4
       & NoRekeyingCN(x,y)@j1
       & HandoverPreparationDone(x,y)@j2
       & NoRekeyingUE(x,y)@j3
       & HandoverExecutionDone('1',x,y)@j4
       & IdentityRequestSUCI(x,y)@j5
       & IdentityResponseSUCI(x,y)@j6
       & IdentityRequestPEI(x,y)@j7
       & IdentityResponsePEI(x,y)@j8
       & IdentityRequestsDone(x,y)@j9
       & MobilityRegistrationUpdateDone(x,y)@j10
       & HandoverExecutionDone('2',x,y)@j11
       & not (Ex X data #r. Rev(X,data)@r)
       & not (Ex a b #k. RekeyingCN(a,b)@k)
       & not (Ex a b #k. RekeyingUE(a,b)@k)
       & not (Ex a b #k. NoIdentityRequests(a,b)@k)
       & (All a #k. Init('K_AMF',a)@k ==> #k = #i1)
       & (All a #k. RadioAccessNetwork(a)@k ==> #k = #i2 | #k = #i3)
       & (All a1 a2 a3 a4 #k. SessionHandover(a1, a2, a3, a4)@k ==> #k = #i4)
       & (All a b #k. NoRekeyingCN(a,b)@k ==> #k = #j1)
       & (All a b #k. HandoverPreparationDone(a,b)@k ==> #k = #j2)
       & (All a b #k. NoRekeyingUE(a,b)@k ==> #k = #j3)
       & (All a b #k. HandoverExecutionDone('1',a,b)@k ==> #k = #j4)
       & (All a b #k. IdentityRequestSUCI(a,b)@k ==> #k = #j5)
       & (All a b #k. IdentityResponseSUCI(a,b)@k ==> #k = #j6)
       & (All a b #k. IdentityRequestPEI(a,b)@k ==> #k = #j7)
       & (All a b #k. IdentityResponsePEI(a,b)@k ==> #k = #j8)
       & (All a b #k. IdentityRequestsDone(a,b)@k ==> #k = #j9)
       & (All a b #k. MobilityRegistrationUpdateDone(a,b)@k ==> #k = #j10)
       & (All a b #k. HandoverExecutionDone('2',a,b)@k ==> #k = #j11)
       & (All a1 a2 #k1 #k2. CoreNetwork(a1)@k1
                           & CoreNetwork(a2)@k2 ==> #k1 = #k2)
       & (All a1 a2 #k1 #k2. HomeNetwork(a1)@k1
                           & HomeNetwork(a2)@k2 ==> #k1 = #k2)
       & (All a1 a2 #k1 #k2. UserEquipment(a1)@k1
                           & UserEquipment(a2)@k2 ==> #k1 = #k2)
       & (All a1 a2 a3 a4 #k1 #k2. Subscribe(a1,a2)@k1
                                 & Subscribe(a3,a4)@k2 ==> #k1 = #k2)" -/
def lemma_executability_old_kamf_id_req : Formula :=
  .ex ⟨"x", .msg⟩ (
    .ex ⟨"y", .msg⟩ (
      .ex ⟨"s", .msg⟩ (
        .ex ⟨"t", .msg⟩ (
          .ex ⟨"i1", .temp⟩ (
            .ex ⟨"i2", .temp⟩ (
              .ex ⟨"i3", .temp⟩ (
                .ex ⟨"i4", .temp⟩ (
                  .ex ⟨"j1", .temp⟩ (
                    .ex ⟨"j2", .temp⟩ (
                      .ex ⟨"j3", .temp⟩ (
                        .ex ⟨"j4", .temp⟩ (
                          .ex ⟨"j5", .temp⟩ (
                            .ex ⟨"j6", .temp⟩ (
                              .ex ⟨"j7", .temp⟩ (
                                .ex ⟨"j8", .temp⟩ (
                                  .ex ⟨"j9", .temp⟩ (
                                    .ex ⟨"j10", .temp⟩ (
                                      .ex ⟨"j11", .temp⟩ (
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
                                                                                                      (.and
                                                                                                        (.and
                                                                                                          (.and
                                                                                                            (.and
                                                                                                              (.and
                                                                                                                (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"x", .msg⟩]⟩ "i1")
                                                                                                                (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"s", .msg⟩]⟩ "i2"))
                                                                                                              (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i3"))
                                                                                                            (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x", .msg⟩, .var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i4"))
                                                                                                          (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j1"))
                                                                                                        (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j2"))
                                                                                                      (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j3"))
                                                                                                    (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j4"))
                                                                                                  (.act ⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j5"))
                                                                                                (.act ⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j6"))
                                                                                              (.act ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j7"))
                                                                                            (.act ⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j8"))
                                                                                          (.act ⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j9"))
                                                                                        (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j10"))
                                                                                      (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "j11"))
                                                                                    (.not (.ex ⟨"X", .msg⟩ (
                                                                                        .ex ⟨"data", .msg⟩ (
                                                                                          .ex ⟨"r", .temp⟩ (
                                                                                            .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "r"))))))
                                                                                  (.not (.ex ⟨"a", .msg⟩ (
                                                                                      .ex ⟨"b", .msg⟩ (
                                                                                        .ex ⟨"k", .temp⟩ (
                                                                                          .act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                (.not (.ex ⟨"a", .msg⟩ (
                                                                                    .ex ⟨"b", .msg⟩ (
                                                                                      .ex ⟨"k", .temp⟩ (
                                                                                        .act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                              (.not (.ex ⟨"a", .msg⟩ (
                                                                                  .ex ⟨"b", .msg⟩ (
                                                                                    .ex ⟨"k", .temp⟩ (
                                                                                      .act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                            (.all ⟨"a", .msg⟩ (
                                                                              .all ⟨"k", .temp⟩ (
                                                                                .imp
                                                                                  (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"a", .msg⟩]⟩ "k")
                                                                                  (.tpeq "k" "i1")))))
                                                                          (.all ⟨"a", .msg⟩ (
                                                                            .all ⟨"k", .temp⟩ (
                                                                              .imp
                                                                                (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k")
                                                                                (.or
                                                                                  (.tpeq "k" "i2")
                                                                                  (.tpeq "k" "i3"))))))
                                                                        (.all ⟨"a1", .msg⟩ (
                                                                          .all ⟨"a2", .msg⟩ (
                                                                            .all ⟨"a3", .msg⟩ (
                                                                              .all ⟨"a4", .msg⟩ (
                                                                                .all ⟨"k", .temp⟩ (
                                                                                  .imp
                                                                                    (.act ⟨⟨"SessionHandover", false, 4⟩, [.var ⟨"a1", .msg⟩, .var ⟨"a2", .msg⟩, .var ⟨"a3", .msg⟩, .var ⟨"a4", .msg⟩]⟩ "k")
                                                                                    (.tpeq "k" "i4"))))))))
                                                                      (.all ⟨"a", .msg⟩ (
                                                                        .all ⟨"b", .msg⟩ (
                                                                          .all ⟨"k", .temp⟩ (
                                                                            .imp
                                                                              (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                              (.tpeq "k" "j1"))))))
                                                                    (.all ⟨"a", .msg⟩ (
                                                                      .all ⟨"b", .msg⟩ (
                                                                        .all ⟨"k", .temp⟩ (
                                                                          .imp
                                                                            (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                            (.tpeq "k" "j2"))))))
                                                                  (.all ⟨"a", .msg⟩ (
                                                                    .all ⟨"b", .msg⟩ (
                                                                      .all ⟨"k", .temp⟩ (
                                                                        .imp
                                                                          (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                          (.tpeq "k" "j3"))))))
                                                                (.all ⟨"a", .msg⟩ (
                                                                  .all ⟨"b", .msg⟩ (
                                                                    .all ⟨"k", .temp⟩ (
                                                                      .imp
                                                                        (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                        (.tpeq "k" "j4"))))))
                                                              (.all ⟨"a", .msg⟩ (
                                                                .all ⟨"b", .msg⟩ (
                                                                  .all ⟨"k", .temp⟩ (
                                                                    .imp
                                                                      (.act ⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                      (.tpeq "k" "j5"))))))
                                                            (.all ⟨"a", .msg⟩ (
                                                              .all ⟨"b", .msg⟩ (
                                                                .all ⟨"k", .temp⟩ (
                                                                  .imp
                                                                    (.act ⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                    (.tpeq "k" "j6"))))))
                                                          (.all ⟨"a", .msg⟩ (
                                                            .all ⟨"b", .msg⟩ (
                                                              .all ⟨"k", .temp⟩ (
                                                                .imp
                                                                  (.act ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                  (.tpeq "k" "j7"))))))
                                                        (.all ⟨"a", .msg⟩ (
                                                          .all ⟨"b", .msg⟩ (
                                                            .all ⟨"k", .temp⟩ (
                                                              .imp
                                                                (.act ⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                (.tpeq "k" "j8"))))))
                                                      (.all ⟨"a", .msg⟩ (
                                                        .all ⟨"b", .msg⟩ (
                                                          .all ⟨"k", .temp⟩ (
                                                            .imp
                                                              (.act ⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                              (.tpeq "k" "j9"))))))
                                                    (.all ⟨"a", .msg⟩ (
                                                      .all ⟨"b", .msg⟩ (
                                                        .all ⟨"k", .temp⟩ (
                                                          .imp
                                                            (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                            (.tpeq "k" "j10"))))))
                                                  (.all ⟨"a", .msg⟩ (
                                                    .all ⟨"b", .msg⟩ (
                                                      .all ⟨"k", .temp⟩ (
                                                        .imp
                                                          (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                          (.tpeq "k" "j11"))))))
                                                (.all ⟨"a1", .msg⟩ (
                                                  .all ⟨"a2", .msg⟩ (
                                                    .all ⟨"k1", .temp⟩ (
                                                      .all ⟨"k2", .temp⟩ (
                                                        .imp
                                                          (.and
                                                            (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩ "k1")
                                                            (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩ "k2"))
                                                          (.tpeq "k1" "k2")))))))
                                              (.all ⟨"a1", .msg⟩ (
                                                .all ⟨"a2", .msg⟩ (
                                                  .all ⟨"k1", .temp⟩ (
                                                    .all ⟨"k2", .temp⟩ (
                                                      .imp
                                                        (.and
                                                          (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩ "k1")
                                                          (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩ "k2"))
                                                        (.tpeq "k1" "k2")))))))
                                            (.all ⟨"a1", .msg⟩ (
                                              .all ⟨"a2", .msg⟩ (
                                                .all ⟨"k1", .temp⟩ (
                                                  .all ⟨"k2", .temp⟩ (
                                                    .imp
                                                      (.and
                                                        (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩ "k1")
                                                        (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩ "k2"))
                                                      (.tpeq "k1" "k2")))))))
                                          (.all ⟨"a1", .msg⟩ (
                                            .all ⟨"a2", .msg⟩ (
                                              .all ⟨"a3", .msg⟩ (
                                                .all ⟨"a4", .msg⟩ (
                                                  .all ⟨"k1", .temp⟩ (
                                                    .all ⟨"k2", .temp⟩ (
                                                      .imp
                                                        (.and
                                                          (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a1", .msg⟩, .var ⟨"a2", .msg⟩]⟩ "k1")
                                                          (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a3", .msg⟩, .var ⟨"a4", .msg⟩]⟩ "k2"))
                                                        (.tpeq "k1" "k2")))))))))))))))))))))))))))

/-- lemma executability_new_kamf_no_id_req: exists-trace
  "Ex x0 x1
         y1
         s t
         #i1 #i2
         #i3 #i4
         #j1 #j2 #j3
         #j4 #j5 #j6 #j7
      .
         Init('K_AMF',x0)@i1
       & RadioAccessNetwork(s)@i2
       & RadioAccessNetwork(t)@i3
       & SessionHandover(<s, t>, x0, x1, y1)@i4
       & RekeyingCN(x1,y1)@j1
       & HandoverPreparationDone(x1,y1)@j2
       & RekeyingUE(x1,y1)@j3
       & HandoverExecutionDone('1',x1,y1)@j4
       & NoIdentityRequests(x1,y1)@j5
       & MobilityRegistrationUpdateDone(x1,y1)@j6
       & HandoverExecutionDone('2',x1,y1)@j7
       & not (Ex X data #r. Rev(X,data)@r)
       & not (Ex a b #k. IdentityRequestSUCI(a,b)@k)
       & not (Ex a b #k. IdentityResponseSUCI(a,b)@k)
       & not (Ex a b #k. IdentityRequestPEI(a,b)@k)
       & not (Ex a b #k. IdentityResponsePEI(a,b)@k)
       & not (Ex a b #k. NoRekeyingCN(a,b)@k)
       & not (Ex a b #k. NoRekeyingUE(a,b)@k)
       & not (Ex a b #k. IdentityRequestsDone(a,b)@k)
       & not (x0 = x1)
       & (All a #k. Init('K_AMF',a)@k ==> #k = #i1)
       & (All a #k. RadioAccessNetwork(a)@k ==> #k = #i2 | #k = #i3)
       & (All a1 a2 a3 a4 #k. SessionHandover(a1, a2, a3, a4)@k ==> #k = #i4)
       & (All a b #k. RekeyingCN(a,b)@k ==> #k = #j1)
       & (All a b #k. HandoverPreparationDone(a,b)@k ==> #k = #j2)
       & (All a b #k. RekeyingUE(a,b)@k ==> #k = #j3)
       & (All a b #k. HandoverExecutionDone('1',a,b)@k ==> #k = #j4)
       & (All a b #k. NoIdentityRequests(a,b)@k ==> #k = #j5)
       & (All a b #k. MobilityRegistrationUpdateDone(a,b)@k ==> #k = #j6)
       & (All a b #k. HandoverExecutionDone('2',a,b)@k ==> #k = #j7)
       & (All a1 a2 #k1 #k2. CoreNetwork(a1)@k1
                           & CoreNetwork(a2)@k2 ==> #k1 = #k2)
       & (All a1 a2 #k1 #k2. HomeNetwork(a1)@k1
                           & HomeNetwork(a2)@k2 ==> #k1 = #k2)
       & (All a1 a2 #k1 #k2. UserEquipment(a1)@k1
                           & UserEquipment(a2)@k2 ==> #k1 = #k2)
       & (All a1 a2 a3 a4 #k1 #k2. Subscribe(a1,a2)@k1
                                 & Subscribe(a3,a4)@k2 ==> #k1 = #k2)" -/
def lemma_executability_new_kamf_no_id_req : Formula :=
  .ex ⟨"x0", .msg⟩ (
    .ex ⟨"x1", .msg⟩ (
      .ex ⟨"y1", .msg⟩ (
        .ex ⟨"s", .msg⟩ (
          .ex ⟨"t", .msg⟩ (
            .ex ⟨"i1", .temp⟩ (
              .ex ⟨"i2", .temp⟩ (
                .ex ⟨"i3", .temp⟩ (
                  .ex ⟨"i4", .temp⟩ (
                    .ex ⟨"j1", .temp⟩ (
                      .ex ⟨"j2", .temp⟩ (
                        .ex ⟨"j3", .temp⟩ (
                          .ex ⟨"j4", .temp⟩ (
                            .ex ⟨"j5", .temp⟩ (
                              .ex ⟨"j6", .temp⟩ (
                                .ex ⟨"j7", .temp⟩ (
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
                                                                                                (.and
                                                                                                  (.and
                                                                                                    (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"x0", .msg⟩]⟩ "i1")
                                                                                                    (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"s", .msg⟩]⟩ "i2"))
                                                                                                  (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i3"))
                                                                                                (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x0", .msg⟩, .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "i4"))
                                                                                              (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j1"))
                                                                                            (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j2"))
                                                                                          (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j3"))
                                                                                        (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j4"))
                                                                                      (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j5"))
                                                                                    (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j6"))
                                                                                  (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j7"))
                                                                                (.not (.ex ⟨"X", .msg⟩ (
                                                                                    .ex ⟨"data", .msg⟩ (
                                                                                      .ex ⟨"r", .temp⟩ (
                                                                                        .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "r"))))))
                                                                              (.not (.ex ⟨"a", .msg⟩ (
                                                                                  .ex ⟨"b", .msg⟩ (
                                                                                    .ex ⟨"k", .temp⟩ (
                                                                                      .act ⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                            (.not (.ex ⟨"a", .msg⟩ (
                                                                                .ex ⟨"b", .msg⟩ (
                                                                                  .ex ⟨"k", .temp⟩ (
                                                                                    .act ⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                          (.not (.ex ⟨"a", .msg⟩ (
                                                                              .ex ⟨"b", .msg⟩ (
                                                                                .ex ⟨"k", .temp⟩ (
                                                                                  .act ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                        (.not (.ex ⟨"a", .msg⟩ (
                                                                            .ex ⟨"b", .msg⟩ (
                                                                              .ex ⟨"k", .temp⟩ (
                                                                                .act ⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                      (.not (.ex ⟨"a", .msg⟩ (
                                                                          .ex ⟨"b", .msg⟩ (
                                                                            .ex ⟨"k", .temp⟩ (
                                                                              .act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                    (.not (.ex ⟨"a", .msg⟩ (
                                                                        .ex ⟨"b", .msg⟩ (
                                                                          .ex ⟨"k", .temp⟩ (
                                                                            .act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                  (.not (.ex ⟨"a", .msg⟩ (
                                                                      .ex ⟨"b", .msg⟩ (
                                                                        .ex ⟨"k", .temp⟩ (
                                                                          .act ⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                (.not (.eq (.var ⟨"x0", .msg⟩) (.var ⟨"x1", .msg⟩))))
                                                              (.all ⟨"a", .msg⟩ (
                                                                .all ⟨"k", .temp⟩ (
                                                                  .imp
                                                                    (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"a", .msg⟩]⟩ "k")
                                                                    (.tpeq "k" "i1")))))
                                                            (.all ⟨"a", .msg⟩ (
                                                              .all ⟨"k", .temp⟩ (
                                                                .imp
                                                                  (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k")
                                                                  (.or
                                                                    (.tpeq "k" "i2")
                                                                    (.tpeq "k" "i3"))))))
                                                          (.all ⟨"a1", .msg⟩ (
                                                            .all ⟨"a2", .msg⟩ (
                                                              .all ⟨"a3", .msg⟩ (
                                                                .all ⟨"a4", .msg⟩ (
                                                                  .all ⟨"k", .temp⟩ (
                                                                    .imp
                                                                      (.act ⟨⟨"SessionHandover", false, 4⟩, [.var ⟨"a1", .msg⟩, .var ⟨"a2", .msg⟩, .var ⟨"a3", .msg⟩, .var ⟨"a4", .msg⟩]⟩ "k")
                                                                      (.tpeq "k" "i4"))))))))
                                                        (.all ⟨"a", .msg⟩ (
                                                          .all ⟨"b", .msg⟩ (
                                                            .all ⟨"k", .temp⟩ (
                                                              .imp
                                                                (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                (.tpeq "k" "j1"))))))
                                                      (.all ⟨"a", .msg⟩ (
                                                        .all ⟨"b", .msg⟩ (
                                                          .all ⟨"k", .temp⟩ (
                                                            .imp
                                                              (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                              (.tpeq "k" "j2"))))))
                                                    (.all ⟨"a", .msg⟩ (
                                                      .all ⟨"b", .msg⟩ (
                                                        .all ⟨"k", .temp⟩ (
                                                          .imp
                                                            (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                            (.tpeq "k" "j3"))))))
                                                  (.all ⟨"a", .msg⟩ (
                                                    .all ⟨"b", .msg⟩ (
                                                      .all ⟨"k", .temp⟩ (
                                                        .imp
                                                          (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                          (.tpeq "k" "j4"))))))
                                                (.all ⟨"a", .msg⟩ (
                                                  .all ⟨"b", .msg⟩ (
                                                    .all ⟨"k", .temp⟩ (
                                                      .imp
                                                        (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                        (.tpeq "k" "j5"))))))
                                              (.all ⟨"a", .msg⟩ (
                                                .all ⟨"b", .msg⟩ (
                                                  .all ⟨"k", .temp⟩ (
                                                    .imp
                                                      (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                      (.tpeq "k" "j6"))))))
                                            (.all ⟨"a", .msg⟩ (
                                              .all ⟨"b", .msg⟩ (
                                                .all ⟨"k", .temp⟩ (
                                                  .imp
                                                    (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                    (.tpeq "k" "j7"))))))
                                          (.all ⟨"a1", .msg⟩ (
                                            .all ⟨"a2", .msg⟩ (
                                              .all ⟨"k1", .temp⟩ (
                                                .all ⟨"k2", .temp⟩ (
                                                  .imp
                                                    (.and
                                                      (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩ "k1")
                                                      (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩ "k2"))
                                                    (.tpeq "k1" "k2")))))))
                                        (.all ⟨"a1", .msg⟩ (
                                          .all ⟨"a2", .msg⟩ (
                                            .all ⟨"k1", .temp⟩ (
                                              .all ⟨"k2", .temp⟩ (
                                                .imp
                                                  (.and
                                                    (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩ "k1")
                                                    (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩ "k2"))
                                                  (.tpeq "k1" "k2")))))))
                                      (.all ⟨"a1", .msg⟩ (
                                        .all ⟨"a2", .msg⟩ (
                                          .all ⟨"k1", .temp⟩ (
                                            .all ⟨"k2", .temp⟩ (
                                              .imp
                                                (.and
                                                  (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩ "k1")
                                                  (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩ "k2"))
                                                (.tpeq "k1" "k2")))))))
                                    (.all ⟨"a1", .msg⟩ (
                                      .all ⟨"a2", .msg⟩ (
                                        .all ⟨"a3", .msg⟩ (
                                          .all ⟨"a4", .msg⟩ (
                                            .all ⟨"k1", .temp⟩ (
                                              .all ⟨"k2", .temp⟩ (
                                                .imp
                                                  (.and
                                                    (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a1", .msg⟩, .var ⟨"a2", .msg⟩]⟩ "k1")
                                                    (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a3", .msg⟩, .var ⟨"a4", .msg⟩]⟩ "k2"))
                                                  (.tpeq "k1" "k2"))))))))))))))))))))))))

/-- lemma executability_new_kamf_id_req: exists-trace
  "Ex x0 x1
         y1
         s t
         #i1 #i2 #i3 #i4
         #j1 #j2 #j3 #j4 #j5
         #j6 #j7 #j8 #j9 #j10 #j11
      .
         Init('K_AMF',x0)@i1
       & RadioAccessNetwork(s)@i2
       & RadioAccessNetwork(t)@i3
       & SessionHandover(<s, t>, x0, x1, y1)@i4
       & RekeyingCN(x1,y1)@j1
       & HandoverPreparationDone(x1,y1)@j2
       & RekeyingUE(x1,y1)@j3
       & HandoverExecutionDone('1',x1,y1)@j4
       & IdentityRequestSUCI(x1,y1)@j5
       & IdentityResponseSUCI(x1,y1)@j6
       & IdentityRequestPEI(x1,y1)@j7
       & IdentityResponsePEI(x1,y1)@j8
       & IdentityRequestsDone(x1,y1)@j9
       & MobilityRegistrationUpdateDone(x1,y1)@j10
       & HandoverExecutionDone('2',x1,y1)@j11
       & not (Ex X data #r. Rev(X,data)@r)
       & not (Ex a b #k. NoRekeyingCN(a,b)@k)
       & not (Ex a b #k. NoRekeyingUE(a,b)@k)
       & not (Ex a b #k. NoIdentityRequests(a,b)@k)
       & not (x0 = x1)
       & (All a #k. Init('K_AMF',a)@k ==> #k = #i1)
       & (All a #k. RadioAccessNetwork(a)@k ==> #k = #i2 | #k = #i3)
       & (All a1 a2 a3 a4 #k. SessionHandover(a1, a2, a3, a4)@k ==> #k = #i4)
       & (All a b #k. RekeyingCN(a,b)@k ==> #k = #j1)
       & (All a b #k. HandoverPreparationDone(a,b)@k ==> #k = #j2)
       & (All a b #k. RekeyingUE(a,b)@k ==> #k = #j3)
       & (All a b #k. HandoverExecutionDone('1',a,b)@k ==> #k = #j4)
       & (All a b #k. IdentityRequestSUCI(a,b)@k ==> #k = #j5)
       & (All a b #k. IdentityResponseSUCI(a,b)@k ==> #k = #j6)
       & (All a b #k. IdentityRequestPEI(a,b)@k ==> #k = #j7)
       & (All a b #k. IdentityResponsePEI(a,b)@k ==> #k = #j8)
       & (All a b #k. IdentityRequestsDone(a,b)@k ==> #k = #j9)
       & (All a b #k. MobilityRegistrationUpdateDone(a,b)@k ==> #k = #j10)
       & (All a b #k. HandoverExecutionDone('2',a,b)@k ==> #k = #j11)
       & (All a1 a2 #k1 #k2. CoreNetwork(a1)@k1
                           & CoreNetwork(a2)@k2 ==> #k1 = #k2)
       & (All a1 a2 #k1 #k2. HomeNetwork(a1)@k1
                           & HomeNetwork(a2)@k2 ==> #k1 = #k2)
       & (All a1 a2 #k1 #k2. UserEquipment(a1)@k1
                           & UserEquipment(a2)@k2 ==> #k1 = #k2)
       & (All a1 a2 a3 a4 #k1 #k2. Subscribe(a1,a2)@k1
                                 & Subscribe(a3,a4)@k2 ==> #k1 = #k2)" -/
def lemma_executability_new_kamf_id_req : Formula :=
  .ex ⟨"x0", .msg⟩ (
    .ex ⟨"x1", .msg⟩ (
      .ex ⟨"y1", .msg⟩ (
        .ex ⟨"s", .msg⟩ (
          .ex ⟨"t", .msg⟩ (
            .ex ⟨"i1", .temp⟩ (
              .ex ⟨"i2", .temp⟩ (
                .ex ⟨"i3", .temp⟩ (
                  .ex ⟨"i4", .temp⟩ (
                    .ex ⟨"j1", .temp⟩ (
                      .ex ⟨"j2", .temp⟩ (
                        .ex ⟨"j3", .temp⟩ (
                          .ex ⟨"j4", .temp⟩ (
                            .ex ⟨"j5", .temp⟩ (
                              .ex ⟨"j6", .temp⟩ (
                                .ex ⟨"j7", .temp⟩ (
                                  .ex ⟨"j8", .temp⟩ (
                                    .ex ⟨"j9", .temp⟩ (
                                      .ex ⟨"j10", .temp⟩ (
                                        .ex ⟨"j11", .temp⟩ (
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
                                                                                                        (.and
                                                                                                          (.and
                                                                                                            (.and
                                                                                                              (.and
                                                                                                                (.and
                                                                                                                  (.and
                                                                                                                    (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"x0", .msg⟩]⟩ "i1")
                                                                                                                    (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"s", .msg⟩]⟩ "i2"))
                                                                                                                  (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i3"))
                                                                                                                (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x0", .msg⟩, .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "i4"))
                                                                                                              (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j1"))
                                                                                                            (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j2"))
                                                                                                          (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j3"))
                                                                                                        (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j4"))
                                                                                                      (.act ⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j5"))
                                                                                                    (.act ⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j6"))
                                                                                                  (.act ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j7"))
                                                                                                (.act ⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j8"))
                                                                                              (.act ⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j9"))
                                                                                            (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j10"))
                                                                                          (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j11"))
                                                                                        (.not (.ex ⟨"X", .msg⟩ (
                                                                                            .ex ⟨"data", .msg⟩ (
                                                                                              .ex ⟨"r", .temp⟩ (
                                                                                                .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "r"))))))
                                                                                      (.not (.ex ⟨"a", .msg⟩ (
                                                                                          .ex ⟨"b", .msg⟩ (
                                                                                            .ex ⟨"k", .temp⟩ (
                                                                                              .act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                    (.not (.ex ⟨"a", .msg⟩ (
                                                                                        .ex ⟨"b", .msg⟩ (
                                                                                          .ex ⟨"k", .temp⟩ (
                                                                                            .act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                  (.not (.ex ⟨"a", .msg⟩ (
                                                                                      .ex ⟨"b", .msg⟩ (
                                                                                        .ex ⟨"k", .temp⟩ (
                                                                                          .act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                (.not (.eq (.var ⟨"x0", .msg⟩) (.var ⟨"x1", .msg⟩))))
                                                                              (.all ⟨"a", .msg⟩ (
                                                                                .all ⟨"k", .temp⟩ (
                                                                                  .imp
                                                                                    (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"a", .msg⟩]⟩ "k")
                                                                                    (.tpeq "k" "i1")))))
                                                                            (.all ⟨"a", .msg⟩ (
                                                                              .all ⟨"k", .temp⟩ (
                                                                                .imp
                                                                                  (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k")
                                                                                  (.or
                                                                                    (.tpeq "k" "i2")
                                                                                    (.tpeq "k" "i3"))))))
                                                                          (.all ⟨"a1", .msg⟩ (
                                                                            .all ⟨"a2", .msg⟩ (
                                                                              .all ⟨"a3", .msg⟩ (
                                                                                .all ⟨"a4", .msg⟩ (
                                                                                  .all ⟨"k", .temp⟩ (
                                                                                    .imp
                                                                                      (.act ⟨⟨"SessionHandover", false, 4⟩, [.var ⟨"a1", .msg⟩, .var ⟨"a2", .msg⟩, .var ⟨"a3", .msg⟩, .var ⟨"a4", .msg⟩]⟩ "k")
                                                                                      (.tpeq "k" "i4"))))))))
                                                                        (.all ⟨"a", .msg⟩ (
                                                                          .all ⟨"b", .msg⟩ (
                                                                            .all ⟨"k", .temp⟩ (
                                                                              .imp
                                                                                (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                (.tpeq "k" "j1"))))))
                                                                      (.all ⟨"a", .msg⟩ (
                                                                        .all ⟨"b", .msg⟩ (
                                                                          .all ⟨"k", .temp⟩ (
                                                                            .imp
                                                                              (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                              (.tpeq "k" "j2"))))))
                                                                    (.all ⟨"a", .msg⟩ (
                                                                      .all ⟨"b", .msg⟩ (
                                                                        .all ⟨"k", .temp⟩ (
                                                                          .imp
                                                                            (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                            (.tpeq "k" "j3"))))))
                                                                  (.all ⟨"a", .msg⟩ (
                                                                    .all ⟨"b", .msg⟩ (
                                                                      .all ⟨"k", .temp⟩ (
                                                                        .imp
                                                                          (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                          (.tpeq "k" "j4"))))))
                                                                (.all ⟨"a", .msg⟩ (
                                                                  .all ⟨"b", .msg⟩ (
                                                                    .all ⟨"k", .temp⟩ (
                                                                      .imp
                                                                        (.act ⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                        (.tpeq "k" "j5"))))))
                                                              (.all ⟨"a", .msg⟩ (
                                                                .all ⟨"b", .msg⟩ (
                                                                  .all ⟨"k", .temp⟩ (
                                                                    .imp
                                                                      (.act ⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                      (.tpeq "k" "j6"))))))
                                                            (.all ⟨"a", .msg⟩ (
                                                              .all ⟨"b", .msg⟩ (
                                                                .all ⟨"k", .temp⟩ (
                                                                  .imp
                                                                    (.act ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                    (.tpeq "k" "j7"))))))
                                                          (.all ⟨"a", .msg⟩ (
                                                            .all ⟨"b", .msg⟩ (
                                                              .all ⟨"k", .temp⟩ (
                                                                .imp
                                                                  (.act ⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                  (.tpeq "k" "j8"))))))
                                                        (.all ⟨"a", .msg⟩ (
                                                          .all ⟨"b", .msg⟩ (
                                                            .all ⟨"k", .temp⟩ (
                                                              .imp
                                                                (.act ⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                (.tpeq "k" "j9"))))))
                                                      (.all ⟨"a", .msg⟩ (
                                                        .all ⟨"b", .msg⟩ (
                                                          .all ⟨"k", .temp⟩ (
                                                            .imp
                                                              (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                              (.tpeq "k" "j10"))))))
                                                    (.all ⟨"a", .msg⟩ (
                                                      .all ⟨"b", .msg⟩ (
                                                        .all ⟨"k", .temp⟩ (
                                                          .imp
                                                            (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                            (.tpeq "k" "j11"))))))
                                                  (.all ⟨"a1", .msg⟩ (
                                                    .all ⟨"a2", .msg⟩ (
                                                      .all ⟨"k1", .temp⟩ (
                                                        .all ⟨"k2", .temp⟩ (
                                                          .imp
                                                            (.and
                                                              (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩ "k1")
                                                              (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩ "k2"))
                                                            (.tpeq "k1" "k2")))))))
                                                (.all ⟨"a1", .msg⟩ (
                                                  .all ⟨"a2", .msg⟩ (
                                                    .all ⟨"k1", .temp⟩ (
                                                      .all ⟨"k2", .temp⟩ (
                                                        .imp
                                                          (.and
                                                            (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩ "k1")
                                                            (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩ "k2"))
                                                          (.tpeq "k1" "k2")))))))
                                              (.all ⟨"a1", .msg⟩ (
                                                .all ⟨"a2", .msg⟩ (
                                                  .all ⟨"k1", .temp⟩ (
                                                    .all ⟨"k2", .temp⟩ (
                                                      .imp
                                                        (.and
                                                          (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩ "k1")
                                                          (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩ "k2"))
                                                        (.tpeq "k1" "k2")))))))
                                            (.all ⟨"a1", .msg⟩ (
                                              .all ⟨"a2", .msg⟩ (
                                                .all ⟨"a3", .msg⟩ (
                                                  .all ⟨"a4", .msg⟩ (
                                                    .all ⟨"k1", .temp⟩ (
                                                      .all ⟨"k2", .temp⟩ (
                                                        .imp
                                                          (.and
                                                            (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a1", .msg⟩, .var ⟨"a2", .msg⟩]⟩ "k1")
                                                            (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a3", .msg⟩, .var ⟨"a4", .msg⟩]⟩ "k2"))
                                                          (.tpeq "k1" "k2"))))))))))))))))))))))))))))

/-- lemma executability_old_kamf_old_kamf_no_id_req: exists-trace
  "Ex x1 x2
         y1 y2
         s t
         #i1 #i2 #i3
         #i4 #i5 #i6
         #j1 #j2 #j3
         #j4 #j5 #j6 #j7
         #l1 #l2 #l3
         #l4 #l5 #l6 #l7
      .
         Init('K_AMF',x1)@i1
       & RadioAccessNetwork(s)@i2
       & RadioAccessNetwork(t)@i3
       & SessionHandover(<s, t>, x1, x1, y1)@i4
       & HandoverInit(<s, t>, x1, x2)@i5
       & SessionHandover(<t, s>, x2, x2, y2)@i6
       & NoRekeyingCN(x1,y1)@j1
       & HandoverPreparationDone(x1,y1)@j2
       & NoRekeyingUE(x1,y1)@j3
       & HandoverExecutionDone('1',x1,y1)@j4
       & NoIdentityRequests(x1,y1)@j5
       & MobilityRegistrationUpdateDone(x1,y1)@j6
       & HandoverExecutionDone('2',x1,y1)@j7
       & NoRekeyingCN(x2,y2)@l1
       & HandoverPreparationDone(x2,y2)@l2
       & NoRekeyingUE(x2,y2)@l3
       & HandoverExecutionDone('1',x2,y2)@l4
       & NoIdentityRequests(x2,y2)@l5
       & MobilityRegistrationUpdateDone(x2,y2)@l6
       & HandoverExecutionDone('2',x2,y2)@l7
       & not (Ex X data #r. Rev(X,data)@r)
       & not (y1 = y2)
       & not (Ex a b #k. IdentityRequestSUCI(a,b)@k)
       & not (Ex a b #k. IdentityResponseSUCI(a,b)@k)
       & not (Ex a b #k. IdentityRequestPEI(a,b)@k)
       & not (Ex a b #k. IdentityResponsePEI(a,b)@k)
       & not (Ex a b #k. RekeyingCN(a,b)@k)
       & not (Ex a b #k. RekeyingUE(a,b)@k)
       & not (Ex a b #k. IdentityRequestsDone(a,b)@k)
       & #i4 < #i5
       & #i5 < #i6
       & #j1 < #l1
       & #j2 < #l2
       & #j3 < #l3
       & #j4 < #l4
       & #j5 < #l5
       & #j6 < #l6
       & #j7 < #l7
       & (All a #k. Init('K_AMF',a)@k ==> #k = #i1)
       & (All a #k. RadioAccessNetwork(a)@k ==> #k = #i2 | #k = #i3)
       & (All a b c #k. HandoverInit(a,b,c)@k ==> #k = #i5)
       & (All a b c d #k. SessionHandover(a,b,c,d)@k ==> #k = #i4 | #k = #i6)
       & (All a b #k. NoRekeyingCN(a,b)@k ==> #k = #j1 | #k = #l1)
       & (All a b #k. HandoverPreparationDone(a,b)@k ==> #k = #j2 | #k = #l2)
       & (All a b #k. NoRekeyingUE(a,b)@k ==> #k = #j3 | #k = #l3)
       & (All a b #k. HandoverExecutionDone('1',a,b)@k ==> #k = #j4 | #k = #l4)
       & (All a b #k. NoIdentityRequests(a,b)@k ==> #k = #j5 | #k = #l5)
       & (All a b #k. MobilityRegistrationUpdateDone(a,b)@k ==> #k = #j6 | #k = #l6)
       & (All a b #k. HandoverExecutionDone('2',a,b)@k ==> #k = #j7 | #k = #l7)
       & (All a b #k1 #k2. CoreNetwork(a)@k1
                         & CoreNetwork(b)@k2 ==> #k1 = #k2)
       & (All a b #k1 #k2. HomeNetwork(a)@k1
                         & HomeNetwork(b)@k2 ==> #k1 = #k2)
       & (All a b #k1 #k2. UserEquipment(a)@k1
                         & UserEquipment(b)@k2 ==> #k1 = #k2)
       & (All a b c d #k1 #k2. Subscribe(a,b)@k1
                             & Subscribe(c,d)@k2 ==> #k1 = #k2)" -/
def lemma_executability_old_kamf_old_kamf_no_id_req : Formula :=
  .ex ⟨"x1", .msg⟩ (
    .ex ⟨"x2", .msg⟩ (
      .ex ⟨"y1", .msg⟩ (
        .ex ⟨"y2", .msg⟩ (
          .ex ⟨"s", .msg⟩ (
            .ex ⟨"t", .msg⟩ (
              .ex ⟨"i1", .temp⟩ (
                .ex ⟨"i2", .temp⟩ (
                  .ex ⟨"i3", .temp⟩ (
                    .ex ⟨"i4", .temp⟩ (
                      .ex ⟨"i5", .temp⟩ (
                        .ex ⟨"i6", .temp⟩ (
                          .ex ⟨"j1", .temp⟩ (
                            .ex ⟨"j2", .temp⟩ (
                              .ex ⟨"j3", .temp⟩ (
                                .ex ⟨"j4", .temp⟩ (
                                  .ex ⟨"j5", .temp⟩ (
                                    .ex ⟨"j6", .temp⟩ (
                                      .ex ⟨"j7", .temp⟩ (
                                        .ex ⟨"l1", .temp⟩ (
                                          .ex ⟨"l2", .temp⟩ (
                                            .ex ⟨"l3", .temp⟩ (
                                              .ex ⟨"l4", .temp⟩ (
                                                .ex ⟨"l5", .temp⟩ (
                                                  .ex ⟨"l6", .temp⟩ (
                                                    .ex ⟨"l7", .temp⟩ (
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
                                                                                                                                                              (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"x1", .msg⟩]⟩ "i1")
                                                                                                                                                              (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"s", .msg⟩]⟩ "i2"))
                                                                                                                                                            (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i3"))
                                                                                                                                                          (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x1", .msg⟩, .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "i4"))
                                                                                                                                                        (.act ⟨⟨"HandoverInit", false, 3⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x1", .msg⟩, .var ⟨"x2", .msg⟩]⟩ "i5"))
                                                                                                                                                      (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"t", .msg⟩, .var ⟨"s", .msg⟩], .var ⟨"x2", .msg⟩, .var ⟨"x2", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "i6"))
                                                                                                                                                    (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j1"))
                                                                                                                                                  (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j2"))
                                                                                                                                                (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j3"))
                                                                                                                                              (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j4"))
                                                                                                                                            (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j5"))
                                                                                                                                          (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j6"))
                                                                                                                                        (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j7"))
                                                                                                                                      (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l1"))
                                                                                                                                    (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l2"))
                                                                                                                                  (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l3"))
                                                                                                                                (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x2", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l4"))
                                                                                                                              (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l5"))
                                                                                                                            (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l6"))
                                                                                                                          (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x2", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l7"))
                                                                                                                        (.not (.ex ⟨"X", .msg⟩ (
                                                                                                                            .ex ⟨"data", .msg⟩ (
                                                                                                                              .ex ⟨"r", .temp⟩ (
                                                                                                                                .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "r"))))))
                                                                                                                      (.not (.eq (.var ⟨"y1", .msg⟩) (.var ⟨"y2", .msg⟩))))
                                                                                                                    (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                        .ex ⟨"b", .msg⟩ (
                                                                                                                          .ex ⟨"k", .temp⟩ (
                                                                                                                            .act ⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                                  (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                      .ex ⟨"b", .msg⟩ (
                                                                                                                        .ex ⟨"k", .temp⟩ (
                                                                                                                          .act ⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                                (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                    .ex ⟨"b", .msg⟩ (
                                                                                                                      .ex ⟨"k", .temp⟩ (
                                                                                                                        .act ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                              (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                  .ex ⟨"b", .msg⟩ (
                                                                                                                    .ex ⟨"k", .temp⟩ (
                                                                                                                      .act ⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                            (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                .ex ⟨"b", .msg⟩ (
                                                                                                                  .ex ⟨"k", .temp⟩ (
                                                                                                                    .act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                          (.not (.ex ⟨"a", .msg⟩ (
                                                                                                              .ex ⟨"b", .msg⟩ (
                                                                                                                .ex ⟨"k", .temp⟩ (
                                                                                                                  .act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                        (.not (.ex ⟨"a", .msg⟩ (
                                                                                                            .ex ⟨"b", .msg⟩ (
                                                                                                              .ex ⟨"k", .temp⟩ (
                                                                                                                .act ⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                      (.tplt "i4" "i5"))
                                                                                                    (.tplt "i5" "i6"))
                                                                                                  (.tplt "j1" "l1"))
                                                                                                (.tplt "j2" "l2"))
                                                                                              (.tplt "j3" "l3"))
                                                                                            (.tplt "j4" "l4"))
                                                                                          (.tplt "j5" "l5"))
                                                                                        (.tplt "j6" "l6"))
                                                                                      (.tplt "j7" "l7"))
                                                                                    (.all ⟨"a", .msg⟩ (
                                                                                      .all ⟨"k", .temp⟩ (
                                                                                        .imp
                                                                                          (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"a", .msg⟩]⟩ "k")
                                                                                          (.tpeq "k" "i1")))))
                                                                                  (.all ⟨"a", .msg⟩ (
                                                                                    .all ⟨"k", .temp⟩ (
                                                                                      .imp
                                                                                        (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k")
                                                                                        (.or
                                                                                          (.tpeq "k" "i2")
                                                                                          (.tpeq "k" "i3"))))))
                                                                                (.all ⟨"a", .msg⟩ (
                                                                                  .all ⟨"b", .msg⟩ (
                                                                                    .all ⟨"c", .msg⟩ (
                                                                                      .all ⟨"k", .temp⟩ (
                                                                                        .imp
                                                                                          (.act ⟨⟨"HandoverInit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩]⟩ "k")
                                                                                          (.tpeq "k" "i5")))))))
                                                                              (.all ⟨"a", .msg⟩ (
                                                                                .all ⟨"b", .msg⟩ (
                                                                                  .all ⟨"c", .msg⟩ (
                                                                                    .all ⟨"d", .msg⟩ (
                                                                                      .all ⟨"k", .temp⟩ (
                                                                                        .imp
                                                                                          (.act ⟨⟨"SessionHandover", false, 4⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩, .var ⟨"d", .msg⟩]⟩ "k")
                                                                                          (.or
                                                                                            (.tpeq "k" "i4")
                                                                                            (.tpeq "k" "i6")))))))))
                                                                            (.all ⟨"a", .msg⟩ (
                                                                              .all ⟨"b", .msg⟩ (
                                                                                .all ⟨"k", .temp⟩ (
                                                                                  .imp
                                                                                    (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                    (.or
                                                                                      (.tpeq "k" "j1")
                                                                                      (.tpeq "k" "l1")))))))
                                                                          (.all ⟨"a", .msg⟩ (
                                                                            .all ⟨"b", .msg⟩ (
                                                                              .all ⟨"k", .temp⟩ (
                                                                                .imp
                                                                                  (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                  (.or
                                                                                    (.tpeq "k" "j2")
                                                                                    (.tpeq "k" "l2")))))))
                                                                        (.all ⟨"a", .msg⟩ (
                                                                          .all ⟨"b", .msg⟩ (
                                                                            .all ⟨"k", .temp⟩ (
                                                                              .imp
                                                                                (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                (.or
                                                                                  (.tpeq "k" "j3")
                                                                                  (.tpeq "k" "l3")))))))
                                                                      (.all ⟨"a", .msg⟩ (
                                                                        .all ⟨"b", .msg⟩ (
                                                                          .all ⟨"k", .temp⟩ (
                                                                            .imp
                                                                              (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                              (.or
                                                                                (.tpeq "k" "j4")
                                                                                (.tpeq "k" "l4")))))))
                                                                    (.all ⟨"a", .msg⟩ (
                                                                      .all ⟨"b", .msg⟩ (
                                                                        .all ⟨"k", .temp⟩ (
                                                                          .imp
                                                                            (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                            (.or
                                                                              (.tpeq "k" "j5")
                                                                              (.tpeq "k" "l5")))))))
                                                                  (.all ⟨"a", .msg⟩ (
                                                                    .all ⟨"b", .msg⟩ (
                                                                      .all ⟨"k", .temp⟩ (
                                                                        .imp
                                                                          (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                          (.or
                                                                            (.tpeq "k" "j6")
                                                                            (.tpeq "k" "l6")))))))
                                                                (.all ⟨"a", .msg⟩ (
                                                                  .all ⟨"b", .msg⟩ (
                                                                    .all ⟨"k", .temp⟩ (
                                                                      .imp
                                                                        (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                        (.or
                                                                          (.tpeq "k" "j7")
                                                                          (.tpeq "k" "l7")))))))
                                                              (.all ⟨"a", .msg⟩ (
                                                                .all ⟨"b", .msg⟩ (
                                                                  .all ⟨"k1", .temp⟩ (
                                                                    .all ⟨"k2", .temp⟩ (
                                                                      .imp
                                                                        (.and
                                                                          (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                          (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                        (.tpeq "k1" "k2")))))))
                                                            (.all ⟨"a", .msg⟩ (
                                                              .all ⟨"b", .msg⟩ (
                                                                .all ⟨"k1", .temp⟩ (
                                                                  .all ⟨"k2", .temp⟩ (
                                                                    .imp
                                                                      (.and
                                                                        (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                        (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                      (.tpeq "k1" "k2")))))))
                                                          (.all ⟨"a", .msg⟩ (
                                                            .all ⟨"b", .msg⟩ (
                                                              .all ⟨"k1", .temp⟩ (
                                                                .all ⟨"k2", .temp⟩ (
                                                                  .imp
                                                                    (.and
                                                                      (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                      (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                    (.tpeq "k1" "k2")))))))
                                                        (.all ⟨"a", .msg⟩ (
                                                          .all ⟨"b", .msg⟩ (
                                                            .all ⟨"c", .msg⟩ (
                                                              .all ⟨"d", .msg⟩ (
                                                                .all ⟨"k1", .temp⟩ (
                                                                  .all ⟨"k2", .temp⟩ (
                                                                    .imp
                                                                      (.and
                                                                        (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k1")
                                                                        (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"c", .msg⟩, .var ⟨"d", .msg⟩]⟩ "k2"))
                                                                      (.tpeq "k1" "k2"))))))))))))))))))))))))))))))))))

/-- lemma executability_old_kamf_new_kamf_no_id_req: exists-trace
  "Ex x1 x2 x3
         y1 y2
         s t
         #i1 #i2 #i3
         #i4 #i5 #i6
         #j1 #j2 #j3
         #j4 #j5 #j6 #j7
         #l1 #l2  #l3
         #l4 #l5 #l6 #l7
      .
         Init('K_AMF',x1)@i1
       & RadioAccessNetwork(s)@i2
       & RadioAccessNetwork(t)@i3
       & SessionHandover(<s, t>, x1, x1, y1)@i4
       & HandoverInit(<s, t>, x1, x2)@i5
       & SessionHandover(<t, s>, x2, x3, y2)@i6
       & NoRekeyingCN(x1,y1)@j1
       & HandoverPreparationDone(x1,y1)@j2
       & NoRekeyingUE(x1,y1)@j3
       & HandoverExecutionDone('1',x1,y1)@j4
       & NoIdentityRequests(x1,y1)@j5
       & MobilityRegistrationUpdateDone(x1,y1)@j6
       & HandoverExecutionDone('2',x1,y1)@j7
       & RekeyingCN(x3,y2)@l1
       & HandoverPreparationDone(x3,y2)@l2
       & RekeyingUE(x3,y2)@l3
       & HandoverExecutionDone('1',x3,y2)@l4
       & NoIdentityRequests(x3,y2)@l5
       & MobilityRegistrationUpdateDone(x3,y2)@l6
       & HandoverExecutionDone('2',x3,y2)@l7
       & not (Ex X data #r. Rev(X,data)@r)
       & not (y1 = y2)
       & not (Ex a b #k. IdentityRequestSUCI(a,b)@k)
       & not (Ex a b #k. IdentityResponseSUCI(a,b)@k)
       & not (Ex a b #k. IdentityRequestPEI(a,b)@k)
       & not (Ex a b #k. IdentityResponsePEI(a,b)@k)
       & not (Ex a b #k. IdentityRequestsDone(a,b)@k)
       & #i4 < #i5
       & #i5 < #i6
       & #j1 < #l1
       & #j2 < #l2
       & #j3 < #l3
       & #j4 < #l4
       & #j5 < #l5
       & #j6 < #l6
       & #j7 < #l7
       & (All a #k. Init('K_AMF',a)@k ==> #k = #i1)
       & (All a #k. RadioAccessNetwork(a)@k ==> #k = #i2 | #k = #i3)
       & (All a b c #k. HandoverInit(a,b,c)@k ==> #k = #i5)
       & (All a b c d #k. SessionHandover(a,b,c,d)@k ==> #k = #i4 | #k = #i6)
       & (All a b #k. NoRekeyingCN(a,b)@k ==> #k = #j1)
       & (All a b #k. RekeyingCN(a,b)@k ==> #k = #l1)
       & (All a b #k. HandoverPreparationDone(a,b)@k ==> #k = #j2 | #k = #l2)
       & (All a b #k. NoRekeyingUE(a,b)@k ==> #k = #j3)
       & (All a b #k. RekeyingUE(a,b)@k ==> #k = #l3)
       & (All a b #k. HandoverExecutionDone('1',a,b)@k ==> #k = #j4 | #k = #l4)
       & (All a b #k. NoIdentityRequests(a,b)@k ==> #k = #j5 | #k = #l5)
       & (All a b #k. MobilityRegistrationUpdateDone(a,b)@k ==> #k = #j6 | #k = #l6)
       & (All a b #k. HandoverExecutionDone('2',a,b)@k ==> #k = #j7 | #k = #l7)
       & (All a b #k1 #k2. CoreNetwork(a)@k1
                         & CoreNetwork(b)@k2 ==> #k1 = #k2)
       & (All a b #k1 #k2. HomeNetwork(a)@k1
                         & HomeNetwork(b)@k2 ==> #k1 = #k2)
       & (All a b #k1 #k2. UserEquipment(a)@k1
                         & UserEquipment(b)@k2 ==> #k1 = #k2)
       & (All a b c d #k1 #k2. Subscribe(a,b)@k1
                             & Subscribe(c,d)@k2 ==> #k1 = #k2)" -/
def lemma_executability_old_kamf_new_kamf_no_id_req : Formula :=
  .ex ⟨"x1", .msg⟩ (
    .ex ⟨"x2", .msg⟩ (
      .ex ⟨"x3", .msg⟩ (
        .ex ⟨"y1", .msg⟩ (
          .ex ⟨"y2", .msg⟩ (
            .ex ⟨"s", .msg⟩ (
              .ex ⟨"t", .msg⟩ (
                .ex ⟨"i1", .temp⟩ (
                  .ex ⟨"i2", .temp⟩ (
                    .ex ⟨"i3", .temp⟩ (
                      .ex ⟨"i4", .temp⟩ (
                        .ex ⟨"i5", .temp⟩ (
                          .ex ⟨"i6", .temp⟩ (
                            .ex ⟨"j1", .temp⟩ (
                              .ex ⟨"j2", .temp⟩ (
                                .ex ⟨"j3", .temp⟩ (
                                  .ex ⟨"j4", .temp⟩ (
                                    .ex ⟨"j5", .temp⟩ (
                                      .ex ⟨"j6", .temp⟩ (
                                        .ex ⟨"j7", .temp⟩ (
                                          .ex ⟨"l1", .temp⟩ (
                                            .ex ⟨"l2", .temp⟩ (
                                              .ex ⟨"l3", .temp⟩ (
                                                .ex ⟨"l4", .temp⟩ (
                                                  .ex ⟨"l5", .temp⟩ (
                                                    .ex ⟨"l6", .temp⟩ (
                                                      .ex ⟨"l7", .temp⟩ (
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
                                                                                                                                                                (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"x1", .msg⟩]⟩ "i1")
                                                                                                                                                                (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"s", .msg⟩]⟩ "i2"))
                                                                                                                                                              (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i3"))
                                                                                                                                                            (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x1", .msg⟩, .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "i4"))
                                                                                                                                                          (.act ⟨⟨"HandoverInit", false, 3⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x1", .msg⟩, .var ⟨"x2", .msg⟩]⟩ "i5"))
                                                                                                                                                        (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"t", .msg⟩, .var ⟨"s", .msg⟩], .var ⟨"x2", .msg⟩, .var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "i6"))
                                                                                                                                                      (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j1"))
                                                                                                                                                    (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j2"))
                                                                                                                                                  (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j3"))
                                                                                                                                                (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j4"))
                                                                                                                                              (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j5"))
                                                                                                                                            (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j6"))
                                                                                                                                          (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x1", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j7"))
                                                                                                                                        (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l1"))
                                                                                                                                      (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l2"))
                                                                                                                                    (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l3"))
                                                                                                                                  (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l4"))
                                                                                                                                (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l5"))
                                                                                                                              (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l6"))
                                                                                                                            (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l7"))
                                                                                                                          (.not (.ex ⟨"X", .msg⟩ (
                                                                                                                              .ex ⟨"data", .msg⟩ (
                                                                                                                                .ex ⟨"r", .temp⟩ (
                                                                                                                                  .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "r"))))))
                                                                                                                        (.not (.eq (.var ⟨"y1", .msg⟩) (.var ⟨"y2", .msg⟩))))
                                                                                                                      (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                          .ex ⟨"b", .msg⟩ (
                                                                                                                            .ex ⟨"k", .temp⟩ (
                                                                                                                              .act ⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                                    (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                        .ex ⟨"b", .msg⟩ (
                                                                                                                          .ex ⟨"k", .temp⟩ (
                                                                                                                            .act ⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                                  (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                      .ex ⟨"b", .msg⟩ (
                                                                                                                        .ex ⟨"k", .temp⟩ (
                                                                                                                          .act ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                                (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                    .ex ⟨"b", .msg⟩ (
                                                                                                                      .ex ⟨"k", .temp⟩ (
                                                                                                                        .act ⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                              (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                  .ex ⟨"b", .msg⟩ (
                                                                                                                    .ex ⟨"k", .temp⟩ (
                                                                                                                      .act ⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                            (.tplt "i4" "i5"))
                                                                                                          (.tplt "i5" "i6"))
                                                                                                        (.tplt "j1" "l1"))
                                                                                                      (.tplt "j2" "l2"))
                                                                                                    (.tplt "j3" "l3"))
                                                                                                  (.tplt "j4" "l4"))
                                                                                                (.tplt "j5" "l5"))
                                                                                              (.tplt "j6" "l6"))
                                                                                            (.tplt "j7" "l7"))
                                                                                          (.all ⟨"a", .msg⟩ (
                                                                                            .all ⟨"k", .temp⟩ (
                                                                                              .imp
                                                                                                (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"a", .msg⟩]⟩ "k")
                                                                                                (.tpeq "k" "i1")))))
                                                                                        (.all ⟨"a", .msg⟩ (
                                                                                          .all ⟨"k", .temp⟩ (
                                                                                            .imp
                                                                                              (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k")
                                                                                              (.or
                                                                                                (.tpeq "k" "i2")
                                                                                                (.tpeq "k" "i3"))))))
                                                                                      (.all ⟨"a", .msg⟩ (
                                                                                        .all ⟨"b", .msg⟩ (
                                                                                          .all ⟨"c", .msg⟩ (
                                                                                            .all ⟨"k", .temp⟩ (
                                                                                              .imp
                                                                                                (.act ⟨⟨"HandoverInit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩]⟩ "k")
                                                                                                (.tpeq "k" "i5")))))))
                                                                                    (.all ⟨"a", .msg⟩ (
                                                                                      .all ⟨"b", .msg⟩ (
                                                                                        .all ⟨"c", .msg⟩ (
                                                                                          .all ⟨"d", .msg⟩ (
                                                                                            .all ⟨"k", .temp⟩ (
                                                                                              .imp
                                                                                                (.act ⟨⟨"SessionHandover", false, 4⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩, .var ⟨"d", .msg⟩]⟩ "k")
                                                                                                (.or
                                                                                                  (.tpeq "k" "i4")
                                                                                                  (.tpeq "k" "i6")))))))))
                                                                                  (.all ⟨"a", .msg⟩ (
                                                                                    .all ⟨"b", .msg⟩ (
                                                                                      .all ⟨"k", .temp⟩ (
                                                                                        .imp
                                                                                          (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                          (.tpeq "k" "j1"))))))
                                                                                (.all ⟨"a", .msg⟩ (
                                                                                  .all ⟨"b", .msg⟩ (
                                                                                    .all ⟨"k", .temp⟩ (
                                                                                      .imp
                                                                                        (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                        (.tpeq "k" "l1"))))))
                                                                              (.all ⟨"a", .msg⟩ (
                                                                                .all ⟨"b", .msg⟩ (
                                                                                  .all ⟨"k", .temp⟩ (
                                                                                    .imp
                                                                                      (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                      (.or
                                                                                        (.tpeq "k" "j2")
                                                                                        (.tpeq "k" "l2")))))))
                                                                            (.all ⟨"a", .msg⟩ (
                                                                              .all ⟨"b", .msg⟩ (
                                                                                .all ⟨"k", .temp⟩ (
                                                                                  .imp
                                                                                    (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                    (.tpeq "k" "j3"))))))
                                                                          (.all ⟨"a", .msg⟩ (
                                                                            .all ⟨"b", .msg⟩ (
                                                                              .all ⟨"k", .temp⟩ (
                                                                                .imp
                                                                                  (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                  (.tpeq "k" "l3"))))))
                                                                        (.all ⟨"a", .msg⟩ (
                                                                          .all ⟨"b", .msg⟩ (
                                                                            .all ⟨"k", .temp⟩ (
                                                                              .imp
                                                                                (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                (.or
                                                                                  (.tpeq "k" "j4")
                                                                                  (.tpeq "k" "l4")))))))
                                                                      (.all ⟨"a", .msg⟩ (
                                                                        .all ⟨"b", .msg⟩ (
                                                                          .all ⟨"k", .temp⟩ (
                                                                            .imp
                                                                              (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                              (.or
                                                                                (.tpeq "k" "j5")
                                                                                (.tpeq "k" "l5")))))))
                                                                    (.all ⟨"a", .msg⟩ (
                                                                      .all ⟨"b", .msg⟩ (
                                                                        .all ⟨"k", .temp⟩ (
                                                                          .imp
                                                                            (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                            (.or
                                                                              (.tpeq "k" "j6")
                                                                              (.tpeq "k" "l6")))))))
                                                                  (.all ⟨"a", .msg⟩ (
                                                                    .all ⟨"b", .msg⟩ (
                                                                      .all ⟨"k", .temp⟩ (
                                                                        .imp
                                                                          (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                          (.or
                                                                            (.tpeq "k" "j7")
                                                                            (.tpeq "k" "l7")))))))
                                                                (.all ⟨"a", .msg⟩ (
                                                                  .all ⟨"b", .msg⟩ (
                                                                    .all ⟨"k1", .temp⟩ (
                                                                      .all ⟨"k2", .temp⟩ (
                                                                        .imp
                                                                          (.and
                                                                            (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                            (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                          (.tpeq "k1" "k2")))))))
                                                              (.all ⟨"a", .msg⟩ (
                                                                .all ⟨"b", .msg⟩ (
                                                                  .all ⟨"k1", .temp⟩ (
                                                                    .all ⟨"k2", .temp⟩ (
                                                                      .imp
                                                                        (.and
                                                                          (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                          (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                        (.tpeq "k1" "k2")))))))
                                                            (.all ⟨"a", .msg⟩ (
                                                              .all ⟨"b", .msg⟩ (
                                                                .all ⟨"k1", .temp⟩ (
                                                                  .all ⟨"k2", .temp⟩ (
                                                                    .imp
                                                                      (.and
                                                                        (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                        (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                      (.tpeq "k1" "k2")))))))
                                                          (.all ⟨"a", .msg⟩ (
                                                            .all ⟨"b", .msg⟩ (
                                                              .all ⟨"c", .msg⟩ (
                                                                .all ⟨"d", .msg⟩ (
                                                                  .all ⟨"k1", .temp⟩ (
                                                                    .all ⟨"k2", .temp⟩ (
                                                                      .imp
                                                                        (.and
                                                                          (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k1")
                                                                          (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"c", .msg⟩, .var ⟨"d", .msg⟩]⟩ "k2"))
                                                                        (.tpeq "k1" "k2")))))))))))))))))))))))))))))))))))

/-- lemma executability_new_kamf_new_kamf_no_id_req: exists-trace
  "Ex x1 x2 x3 x4
         y1 y2
         s t
         #i1 #i2 #i3
         #i4 #i5 #i6
         #j1 #j2 #j3
         #j4 #j5 #j6 #j7
         #l1 #l2 #l3
         #l4 #l5 #l6 #l7
      .
         Init('K_AMF',x1)@i1
       & RadioAccessNetwork(s)@i2
       & RadioAccessNetwork(t)@i3
       & SessionHandover(<s, t>, x1, x2, y1)@i4
       & HandoverInit(<s, t>, x2, x3)@i5
       & SessionHandover(<t, s>, x3, x4, y2)@i6
       & RekeyingCN(x2,y1)@j1
       & HandoverPreparationDone(x2,y1)@j2
       & RekeyingUE(x2,y1)@j3
       & HandoverExecutionDone('1',x2,y1)@j4
       & NoIdentityRequests(x2,y1)@j5
       & MobilityRegistrationUpdateDone(x2,y1)@j6
       & HandoverExecutionDone('2',x2,y1)@j7
       & RekeyingCN(x4,y2)@l1
       & HandoverPreparationDone(x4,y2)@l2
       & RekeyingUE(x4,y2)@l3
       & HandoverExecutionDone('1',x4,y2)@l4
       & NoIdentityRequests(x4,y2)@l5
       & MobilityRegistrationUpdateDone(x4,y2)@l6
       & HandoverExecutionDone('2',x4,y2)@l7
       & not (Ex X data #r. Rev(X,data)@r)
       & not (y1 = y2)
       & not (Ex a b #k. IdentityRequestSUCI(a,b)@k)
       & not (Ex a b #k. IdentityResponseSUCI(a,b)@k)
       & not (Ex a b #k. IdentityRequestPEI(a,b)@k)
       & not (Ex a b #k. IdentityResponsePEI(a,b)@k)
       & not (Ex a b #k. IdentityRequestsDone(a,b)@k)
       & #i4 < #i5
       & #i5 < #i6
       & #j1 < #l1
       & #j2 < #l2
       & #j3 < #l3
       & #j4 < #l4
       & #j5 < #l5
       & #j6 < #l6
       & #j7 < #l7
       & (All a #k. Init('K_AMF',a)@k ==> #k = #i1)
       & (All a #k. RadioAccessNetwork(a)@k ==> #k = #i2 | #k = #i3)
       & (All a b c #k. HandoverInit(a,b,c)@k ==> #k = #i5)
       & (All a b c d #k. SessionHandover(a,b,c,d)@k ==> #k = #i4 | #k = #i6)
       & (All a b #k. RekeyingCN(a,b)@k ==> #k = #j1 | #k = l1)
       & (All a b #k. HandoverPreparationDone(a,b)@k ==> #k = #j2 | #k = l2)
       & (All a b #k. RekeyingUE(a,b)@k ==> #k = #j3 | #k = l3)
       & (All a b #k. HandoverExecutionDone('1',a,b)@k ==> #k = #j4 | #k = l4)
       & (All a b #k. NoIdentityRequests(a,b)@k ==> #k = #j5 | #k = l5)
       & (All a b #k. MobilityRegistrationUpdateDone(a,b)@k ==> #k = #j6 | #k = l6)
       & (All a b #k. HandoverExecutionDone('2',a,b)@k ==> #k = #j7 | #k = l7)
       & (All a b #k1 #k2. CoreNetwork(a)@k1
                         & CoreNetwork(b)@k2 ==> #k1 = #k2)
       & (All a b #k1 #k2. HomeNetwork(a)@k1
                         & HomeNetwork(b)@k2 ==> #k1 = #k2)
       & (All a b #k1 #k2. UserEquipment(a)@k1
                         & UserEquipment(b)@k2 ==> #k1 = #k2)
       & (All a b c d #k1 #k2. Subscribe(a,b)@k1
                             & Subscribe(c,d)@k2 ==> #k1 = #k2)" -/
def lemma_executability_new_kamf_new_kamf_no_id_req : Formula :=
  .ex ⟨"x1", .msg⟩ (
    .ex ⟨"x2", .msg⟩ (
      .ex ⟨"x3", .msg⟩ (
        .ex ⟨"x4", .msg⟩ (
          .ex ⟨"y1", .msg⟩ (
            .ex ⟨"y2", .msg⟩ (
              .ex ⟨"s", .msg⟩ (
                .ex ⟨"t", .msg⟩ (
                  .ex ⟨"i1", .temp⟩ (
                    .ex ⟨"i2", .temp⟩ (
                      .ex ⟨"i3", .temp⟩ (
                        .ex ⟨"i4", .temp⟩ (
                          .ex ⟨"i5", .temp⟩ (
                            .ex ⟨"i6", .temp⟩ (
                              .ex ⟨"j1", .temp⟩ (
                                .ex ⟨"j2", .temp⟩ (
                                  .ex ⟨"j3", .temp⟩ (
                                    .ex ⟨"j4", .temp⟩ (
                                      .ex ⟨"j5", .temp⟩ (
                                        .ex ⟨"j6", .temp⟩ (
                                          .ex ⟨"j7", .temp⟩ (
                                            .ex ⟨"l1", .temp⟩ (
                                              .ex ⟨"l2", .temp⟩ (
                                                .ex ⟨"l3", .temp⟩ (
                                                  .ex ⟨"l4", .temp⟩ (
                                                    .ex ⟨"l5", .temp⟩ (
                                                      .ex ⟨"l6", .temp⟩ (
                                                        .ex ⟨"l7", .temp⟩ (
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
                                                                                                                                                              (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"x1", .msg⟩]⟩ "i1")
                                                                                                                                                              (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"s", .msg⟩]⟩ "i2"))
                                                                                                                                                            (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i3"))
                                                                                                                                                          (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x1", .msg⟩, .var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "i4"))
                                                                                                                                                        (.act ⟨⟨"HandoverInit", false, 3⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x2", .msg⟩, .var ⟨"x3", .msg⟩]⟩ "i5"))
                                                                                                                                                      (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"t", .msg⟩, .var ⟨"s", .msg⟩], .var ⟨"x3", .msg⟩, .var ⟨"x4", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "i6"))
                                                                                                                                                    (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j1"))
                                                                                                                                                  (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j2"))
                                                                                                                                                (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j3"))
                                                                                                                                              (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j4"))
                                                                                                                                            (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j5"))
                                                                                                                                          (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j6"))
                                                                                                                                        (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j7"))
                                                                                                                                      (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"x4", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l1"))
                                                                                                                                    (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x4", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l2"))
                                                                                                                                  (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"x4", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l3"))
                                                                                                                                (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x4", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l4"))
                                                                                                                              (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"x4", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l5"))
                                                                                                                            (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x4", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l6"))
                                                                                                                          (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x4", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l7"))
                                                                                                                        (.not (.ex ⟨"X", .msg⟩ (
                                                                                                                            .ex ⟨"data", .msg⟩ (
                                                                                                                              .ex ⟨"r", .temp⟩ (
                                                                                                                                .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "r"))))))
                                                                                                                      (.not (.eq (.var ⟨"y1", .msg⟩) (.var ⟨"y2", .msg⟩))))
                                                                                                                    (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                        .ex ⟨"b", .msg⟩ (
                                                                                                                          .ex ⟨"k", .temp⟩ (
                                                                                                                            .act ⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                                  (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                      .ex ⟨"b", .msg⟩ (
                                                                                                                        .ex ⟨"k", .temp⟩ (
                                                                                                                          .act ⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                                (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                    .ex ⟨"b", .msg⟩ (
                                                                                                                      .ex ⟨"k", .temp⟩ (
                                                                                                                        .act ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                              (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                  .ex ⟨"b", .msg⟩ (
                                                                                                                    .ex ⟨"k", .temp⟩ (
                                                                                                                      .act ⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                            (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                .ex ⟨"b", .msg⟩ (
                                                                                                                  .ex ⟨"k", .temp⟩ (
                                                                                                                    .act ⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                          (.tplt "i4" "i5"))
                                                                                                        (.tplt "i5" "i6"))
                                                                                                      (.tplt "j1" "l1"))
                                                                                                    (.tplt "j2" "l2"))
                                                                                                  (.tplt "j3" "l3"))
                                                                                                (.tplt "j4" "l4"))
                                                                                              (.tplt "j5" "l5"))
                                                                                            (.tplt "j6" "l6"))
                                                                                          (.tplt "j7" "l7"))
                                                                                        (.all ⟨"a", .msg⟩ (
                                                                                          .all ⟨"k", .temp⟩ (
                                                                                            .imp
                                                                                              (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"a", .msg⟩]⟩ "k")
                                                                                              (.tpeq "k" "i1")))))
                                                                                      (.all ⟨"a", .msg⟩ (
                                                                                        .all ⟨"k", .temp⟩ (
                                                                                          .imp
                                                                                            (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k")
                                                                                            (.or
                                                                                              (.tpeq "k" "i2")
                                                                                              (.tpeq "k" "i3"))))))
                                                                                    (.all ⟨"a", .msg⟩ (
                                                                                      .all ⟨"b", .msg⟩ (
                                                                                        .all ⟨"c", .msg⟩ (
                                                                                          .all ⟨"k", .temp⟩ (
                                                                                            .imp
                                                                                              (.act ⟨⟨"HandoverInit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩]⟩ "k")
                                                                                              (.tpeq "k" "i5")))))))
                                                                                  (.all ⟨"a", .msg⟩ (
                                                                                    .all ⟨"b", .msg⟩ (
                                                                                      .all ⟨"c", .msg⟩ (
                                                                                        .all ⟨"d", .msg⟩ (
                                                                                          .all ⟨"k", .temp⟩ (
                                                                                            .imp
                                                                                              (.act ⟨⟨"SessionHandover", false, 4⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩, .var ⟨"d", .msg⟩]⟩ "k")
                                                                                              (.or
                                                                                                (.tpeq "k" "i4")
                                                                                                (.tpeq "k" "i6")))))))))
                                                                                (.all ⟨"a", .msg⟩ (
                                                                                  .all ⟨"b", .msg⟩ (
                                                                                    .all ⟨"k", .temp⟩ (
                                                                                      .imp
                                                                                        (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                        (.or
                                                                                          (.tpeq "k" "j1")
                                                                                          (.tpeq "k" "l1")))))))
                                                                              (.all ⟨"a", .msg⟩ (
                                                                                .all ⟨"b", .msg⟩ (
                                                                                  .all ⟨"k", .temp⟩ (
                                                                                    .imp
                                                                                      (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                      (.or
                                                                                        (.tpeq "k" "j2")
                                                                                        (.tpeq "k" "l2")))))))
                                                                            (.all ⟨"a", .msg⟩ (
                                                                              .all ⟨"b", .msg⟩ (
                                                                                .all ⟨"k", .temp⟩ (
                                                                                  .imp
                                                                                    (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                    (.or
                                                                                      (.tpeq "k" "j3")
                                                                                      (.tpeq "k" "l3")))))))
                                                                          (.all ⟨"a", .msg⟩ (
                                                                            .all ⟨"b", .msg⟩ (
                                                                              .all ⟨"k", .temp⟩ (
                                                                                .imp
                                                                                  (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                  (.or
                                                                                    (.tpeq "k" "j4")
                                                                                    (.tpeq "k" "l4")))))))
                                                                        (.all ⟨"a", .msg⟩ (
                                                                          .all ⟨"b", .msg⟩ (
                                                                            .all ⟨"k", .temp⟩ (
                                                                              .imp
                                                                                (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                (.or
                                                                                  (.tpeq "k" "j5")
                                                                                  (.tpeq "k" "l5")))))))
                                                                      (.all ⟨"a", .msg⟩ (
                                                                        .all ⟨"b", .msg⟩ (
                                                                          .all ⟨"k", .temp⟩ (
                                                                            .imp
                                                                              (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                              (.or
                                                                                (.tpeq "k" "j6")
                                                                                (.tpeq "k" "l6")))))))
                                                                    (.all ⟨"a", .msg⟩ (
                                                                      .all ⟨"b", .msg⟩ (
                                                                        .all ⟨"k", .temp⟩ (
                                                                          .imp
                                                                            (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                            (.or
                                                                              (.tpeq "k" "j7")
                                                                              (.tpeq "k" "l7")))))))
                                                                  (.all ⟨"a", .msg⟩ (
                                                                    .all ⟨"b", .msg⟩ (
                                                                      .all ⟨"k1", .temp⟩ (
                                                                        .all ⟨"k2", .temp⟩ (
                                                                          .imp
                                                                            (.and
                                                                              (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                              (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                            (.tpeq "k1" "k2")))))))
                                                                (.all ⟨"a", .msg⟩ (
                                                                  .all ⟨"b", .msg⟩ (
                                                                    .all ⟨"k1", .temp⟩ (
                                                                      .all ⟨"k2", .temp⟩ (
                                                                        .imp
                                                                          (.and
                                                                            (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                            (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                          (.tpeq "k1" "k2")))))))
                                                              (.all ⟨"a", .msg⟩ (
                                                                .all ⟨"b", .msg⟩ (
                                                                  .all ⟨"k1", .temp⟩ (
                                                                    .all ⟨"k2", .temp⟩ (
                                                                      .imp
                                                                        (.and
                                                                          (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                          (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                        (.tpeq "k1" "k2")))))))
                                                            (.all ⟨"a", .msg⟩ (
                                                              .all ⟨"b", .msg⟩ (
                                                                .all ⟨"c", .msg⟩ (
                                                                  .all ⟨"d", .msg⟩ (
                                                                    .all ⟨"k1", .temp⟩ (
                                                                      .all ⟨"k2", .temp⟩ (
                                                                        .imp
                                                                          (.and
                                                                            (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k1")
                                                                            (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"c", .msg⟩, .var ⟨"d", .msg⟩]⟩ "k2"))
                                                                          (.tpeq "k1" "k2"))))))))))))))))))))))))))))))))))))

/-- lemma executability_new_kamf_old_kamf_no_id_req: exists-trace
  "Ex x1 x2 x3
         y1 y2
         s t
         #i1 #i2 #i3
         #i4 #i5 #i6
         #j1 #j2 #j3
         #j4 #j5 #j6 #j7
         #l1 #l2 #l3
         #l4 #l5 #l6 #l7
      .
         Init('K_AMF',x1)@i1
       & RadioAccessNetwork(s)@i2
       & RadioAccessNetwork(t)@i3
       & SessionHandover(<s, t>, x1, x2, y1)@i4
       & HandoverInit(<s, t>, x2, x3)@i5
       & SessionHandover(<t, s>, x3, x3, y2)@i6
       & RekeyingCN(x2,y1)@j1
       & HandoverPreparationDone(x2,y1)@j2
       & RekeyingUE(x2,y1)@j3
       & HandoverExecutionDone('1',x2,y1)@j4
       & NoIdentityRequests(x2,y1)@j5
       & MobilityRegistrationUpdateDone(x2,y1)@j6
       & HandoverExecutionDone('2',x2,y1)@j7
       & NoRekeyingCN(x3,y2)@l1
       & HandoverPreparationDone(x3,y2)@l2
       & NoRekeyingUE(x3,y2)@l3
       & HandoverExecutionDone('1',x3,y2)@l4
       & NoIdentityRequests(x3,y2)@l5
       & MobilityRegistrationUpdateDone(x3,y2)@l6
       & HandoverExecutionDone('2',x3,y2)@l7
       & not (Ex X data #r. Rev(X,data)@r)
       & not (y1 = y2)
       & not (Ex a b #k. IdentityRequestSUCI(a,b)@k)
       & not (Ex a b #k. IdentityResponseSUCI(a,b)@k)
       & not (Ex a b #k. IdentityRequestPEI(a,b)@k)
       & not (Ex a b #k. IdentityResponsePEI(a,b)@k)
       & not (Ex a b #k. IdentityRequestsDone(a,b)@k)
       & #i4 < #i5
       & #i5 < #i6
       & #j1 < #l1
       & #j2 < #l2
       & #j3 < #l3
       & #j4 < #l4
       & #j5 < #l5
       & #j6 < #l6
       & #j7 < #l7
       & (All a #k. Init('K_AMF',a)@k ==> #k = #i1)
       & (All a #k. RadioAccessNetwork(a)@k ==> #k = #i2 | #k = #i3)
       & (All a b c #k. HandoverInit(a,b,c)@k ==> #k = #i5)
       & (All a b c d #k. SessionHandover(a,b,c,d)@k ==> #k = #i4 | #k = #i6)
       & (All a b #k. NoRekeyingCN(a,b)@k ==> #k = #l1)
       & (All a b #k. RekeyingCN(a,b)@k ==> #k = #j1)
       & (All a b #k. HandoverPreparationDone(a,b)@k ==> #k = #j2 | #k = #l2)
       & (All a b #k. RekeyingUE(a,b)@k ==> #k = #j3)
       & (All a b #k. NoRekeyingUE(a,b)@k ==> #k = #l3)
       & (All a b #k. HandoverExecutionDone('1',a,b)@k ==> #k = #j4 | #k = #l4)
       & (All a b #k. NoIdentityRequests(a,b)@k ==> #k = #j5 | #k = #l5)
       & (All a b #k. MobilityRegistrationUpdateDone(a,b)@k ==> #k = #j6 | #k = #l6)
       & (All a b #k. HandoverExecutionDone('2',a,b)@k ==> #k = #j7 | #k = #l7)
       & (All a b #k1 #k2. CoreNetwork(a)@k1
                         & CoreNetwork(b)@k2 ==> #k1 = #k2)
       & (All a b #k1 #k2. HomeNetwork(a)@k1
                         & HomeNetwork(b)@k2 ==> #k1 = #k2)
       & (All a b #k1 #k2. UserEquipment(a)@k1
                         & UserEquipment(b)@k2 ==> #k1 = #k2)
       & (All a b c d #k1 #k2. Subscribe(a,b)@k1
                             & Subscribe(c,d)@k2 ==> #k1 = #k2)" -/
def lemma_executability_new_kamf_old_kamf_no_id_req : Formula :=
  .ex ⟨"x1", .msg⟩ (
    .ex ⟨"x2", .msg⟩ (
      .ex ⟨"x3", .msg⟩ (
        .ex ⟨"y1", .msg⟩ (
          .ex ⟨"y2", .msg⟩ (
            .ex ⟨"s", .msg⟩ (
              .ex ⟨"t", .msg⟩ (
                .ex ⟨"i1", .temp⟩ (
                  .ex ⟨"i2", .temp⟩ (
                    .ex ⟨"i3", .temp⟩ (
                      .ex ⟨"i4", .temp⟩ (
                        .ex ⟨"i5", .temp⟩ (
                          .ex ⟨"i6", .temp⟩ (
                            .ex ⟨"j1", .temp⟩ (
                              .ex ⟨"j2", .temp⟩ (
                                .ex ⟨"j3", .temp⟩ (
                                  .ex ⟨"j4", .temp⟩ (
                                    .ex ⟨"j5", .temp⟩ (
                                      .ex ⟨"j6", .temp⟩ (
                                        .ex ⟨"j7", .temp⟩ (
                                          .ex ⟨"l1", .temp⟩ (
                                            .ex ⟨"l2", .temp⟩ (
                                              .ex ⟨"l3", .temp⟩ (
                                                .ex ⟨"l4", .temp⟩ (
                                                  .ex ⟨"l5", .temp⟩ (
                                                    .ex ⟨"l6", .temp⟩ (
                                                      .ex ⟨"l7", .temp⟩ (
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
                                                                                                                                                                (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"x1", .msg⟩]⟩ "i1")
                                                                                                                                                                (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"s", .msg⟩]⟩ "i2"))
                                                                                                                                                              (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i3"))
                                                                                                                                                            (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x1", .msg⟩, .var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "i4"))
                                                                                                                                                          (.act ⟨⟨"HandoverInit", false, 3⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩], .var ⟨"x2", .msg⟩, .var ⟨"x3", .msg⟩]⟩ "i5"))
                                                                                                                                                        (.act ⟨⟨"SessionHandover", false, 4⟩, [.app ⟨"pair", 2⟩ [.var ⟨"t", .msg⟩, .var ⟨"s", .msg⟩], .var ⟨"x3", .msg⟩, .var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "i6"))
                                                                                                                                                      (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j1"))
                                                                                                                                                    (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j2"))
                                                                                                                                                  (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j3"))
                                                                                                                                                (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j4"))
                                                                                                                                              (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j5"))
                                                                                                                                            (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j6"))
                                                                                                                                          (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x2", .msg⟩, .var ⟨"y1", .msg⟩]⟩ "j7"))
                                                                                                                                        (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l1"))
                                                                                                                                      (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l2"))
                                                                                                                                    (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l3"))
                                                                                                                                  (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l4"))
                                                                                                                                (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l5"))
                                                                                                                              (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l6"))
                                                                                                                            (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"x3", .msg⟩, .var ⟨"y2", .msg⟩]⟩ "l7"))
                                                                                                                          (.not (.ex ⟨"X", .msg⟩ (
                                                                                                                              .ex ⟨"data", .msg⟩ (
                                                                                                                                .ex ⟨"r", .temp⟩ (
                                                                                                                                  .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "r"))))))
                                                                                                                        (.not (.eq (.var ⟨"y1", .msg⟩) (.var ⟨"y2", .msg⟩))))
                                                                                                                      (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                          .ex ⟨"b", .msg⟩ (
                                                                                                                            .ex ⟨"k", .temp⟩ (
                                                                                                                              .act ⟨⟨"IdentityRequestSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                                    (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                        .ex ⟨"b", .msg⟩ (
                                                                                                                          .ex ⟨"k", .temp⟩ (
                                                                                                                            .act ⟨⟨"IdentityResponseSUCI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                                  (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                      .ex ⟨"b", .msg⟩ (
                                                                                                                        .ex ⟨"k", .temp⟩ (
                                                                                                                          .act ⟨⟨"IdentityRequestPEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                                (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                    .ex ⟨"b", .msg⟩ (
                                                                                                                      .ex ⟨"k", .temp⟩ (
                                                                                                                        .act ⟨⟨"IdentityResponsePEI", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                              (.not (.ex ⟨"a", .msg⟩ (
                                                                                                                  .ex ⟨"b", .msg⟩ (
                                                                                                                    .ex ⟨"k", .temp⟩ (
                                                                                                                      .act ⟨⟨"IdentityRequestsDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k"))))))
                                                                                                            (.tplt "i4" "i5"))
                                                                                                          (.tplt "i5" "i6"))
                                                                                                        (.tplt "j1" "l1"))
                                                                                                      (.tplt "j2" "l2"))
                                                                                                    (.tplt "j3" "l3"))
                                                                                                  (.tplt "j4" "l4"))
                                                                                                (.tplt "j5" "l5"))
                                                                                              (.tplt "j6" "l6"))
                                                                                            (.tplt "j7" "l7"))
                                                                                          (.all ⟨"a", .msg⟩ (
                                                                                            .all ⟨"k", .temp⟩ (
                                                                                              .imp
                                                                                                (.act ⟨⟨"Init", false, 2⟩, [.const (.pub "K_AMF"), .var ⟨"a", .msg⟩]⟩ "k")
                                                                                                (.tpeq "k" "i1")))))
                                                                                        (.all ⟨"a", .msg⟩ (
                                                                                          .all ⟨"k", .temp⟩ (
                                                                                            .imp
                                                                                              (.act ⟨⟨"RadioAccessNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k")
                                                                                              (.or
                                                                                                (.tpeq "k" "i2")
                                                                                                (.tpeq "k" "i3"))))))
                                                                                      (.all ⟨"a", .msg⟩ (
                                                                                        .all ⟨"b", .msg⟩ (
                                                                                          .all ⟨"c", .msg⟩ (
                                                                                            .all ⟨"k", .temp⟩ (
                                                                                              .imp
                                                                                                (.act ⟨⟨"HandoverInit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩]⟩ "k")
                                                                                                (.tpeq "k" "i5")))))))
                                                                                    (.all ⟨"a", .msg⟩ (
                                                                                      .all ⟨"b", .msg⟩ (
                                                                                        .all ⟨"c", .msg⟩ (
                                                                                          .all ⟨"d", .msg⟩ (
                                                                                            .all ⟨"k", .temp⟩ (
                                                                                              .imp
                                                                                                (.act ⟨⟨"SessionHandover", false, 4⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩, .var ⟨"d", .msg⟩]⟩ "k")
                                                                                                (.or
                                                                                                  (.tpeq "k" "i4")
                                                                                                  (.tpeq "k" "i6")))))))))
                                                                                  (.all ⟨"a", .msg⟩ (
                                                                                    .all ⟨"b", .msg⟩ (
                                                                                      .all ⟨"k", .temp⟩ (
                                                                                        .imp
                                                                                          (.act ⟨⟨"NoRekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                          (.tpeq "k" "l1"))))))
                                                                                (.all ⟨"a", .msg⟩ (
                                                                                  .all ⟨"b", .msg⟩ (
                                                                                    .all ⟨"k", .temp⟩ (
                                                                                      .imp
                                                                                        (.act ⟨⟨"RekeyingCN", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                        (.tpeq "k" "j1"))))))
                                                                              (.all ⟨"a", .msg⟩ (
                                                                                .all ⟨"b", .msg⟩ (
                                                                                  .all ⟨"k", .temp⟩ (
                                                                                    .imp
                                                                                      (.act ⟨⟨"HandoverPreparationDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                      (.or
                                                                                        (.tpeq "k" "j2")
                                                                                        (.tpeq "k" "l2")))))))
                                                                            (.all ⟨"a", .msg⟩ (
                                                                              .all ⟨"b", .msg⟩ (
                                                                                .all ⟨"k", .temp⟩ (
                                                                                  .imp
                                                                                    (.act ⟨⟨"RekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                    (.tpeq "k" "j3"))))))
                                                                          (.all ⟨"a", .msg⟩ (
                                                                            .all ⟨"b", .msg⟩ (
                                                                              .all ⟨"k", .temp⟩ (
                                                                                .imp
                                                                                  (.act ⟨⟨"NoRekeyingUE", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                  (.tpeq "k" "l3"))))))
                                                                        (.all ⟨"a", .msg⟩ (
                                                                          .all ⟨"b", .msg⟩ (
                                                                            .all ⟨"k", .temp⟩ (
                                                                              .imp
                                                                                (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "1"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                                (.or
                                                                                  (.tpeq "k" "j4")
                                                                                  (.tpeq "k" "l4")))))))
                                                                      (.all ⟨"a", .msg⟩ (
                                                                        .all ⟨"b", .msg⟩ (
                                                                          .all ⟨"k", .temp⟩ (
                                                                            .imp
                                                                              (.act ⟨⟨"NoIdentityRequests", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                              (.or
                                                                                (.tpeq "k" "j5")
                                                                                (.tpeq "k" "l5")))))))
                                                                    (.all ⟨"a", .msg⟩ (
                                                                      .all ⟨"b", .msg⟩ (
                                                                        .all ⟨"k", .temp⟩ (
                                                                          .imp
                                                                            (.act ⟨⟨"MobilityRegistrationUpdateDone", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                            (.or
                                                                              (.tpeq "k" "j6")
                                                                              (.tpeq "k" "l6")))))))
                                                                  (.all ⟨"a", .msg⟩ (
                                                                    .all ⟨"b", .msg⟩ (
                                                                      .all ⟨"k", .temp⟩ (
                                                                        .imp
                                                                          (.act ⟨⟨"HandoverExecutionDone", false, 3⟩, [.const (.pub "2"), .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k")
                                                                          (.or
                                                                            (.tpeq "k" "j7")
                                                                            (.tpeq "k" "l7")))))))
                                                                (.all ⟨"a", .msg⟩ (
                                                                  .all ⟨"b", .msg⟩ (
                                                                    .all ⟨"k1", .temp⟩ (
                                                                      .all ⟨"k2", .temp⟩ (
                                                                        .imp
                                                                          (.and
                                                                            (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                            (.act ⟨⟨"CoreNetwork", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                          (.tpeq "k1" "k2")))))))
                                                              (.all ⟨"a", .msg⟩ (
                                                                .all ⟨"b", .msg⟩ (
                                                                  .all ⟨"k1", .temp⟩ (
                                                                    .all ⟨"k2", .temp⟩ (
                                                                      .imp
                                                                        (.and
                                                                          (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                          (.act ⟨⟨"HomeNetwork", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                        (.tpeq "k1" "k2")))))))
                                                            (.all ⟨"a", .msg⟩ (
                                                              .all ⟨"b", .msg⟩ (
                                                                .all ⟨"k1", .temp⟩ (
                                                                  .all ⟨"k2", .temp⟩ (
                                                                    .imp
                                                                      (.and
                                                                        (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "k1")
                                                                        (.act ⟨⟨"UserEquipment", false, 1⟩, [.var ⟨"b", .msg⟩]⟩ "k2"))
                                                                      (.tpeq "k1" "k2")))))))
                                                          (.all ⟨"a", .msg⟩ (
                                                            .all ⟨"b", .msg⟩ (
                                                              .all ⟨"c", .msg⟩ (
                                                                .all ⟨"d", .msg⟩ (
                                                                  .all ⟨"k1", .temp⟩ (
                                                                    .all ⟨"k2", .temp⟩ (
                                                                      .imp
                                                                        (.and
                                                                          (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "k1")
                                                                          (.act ⟨⟨"Subscribe", false, 2⟩, [.var ⟨"c", .msg⟩, .var ⟨"d", .msg⟩]⟩ "k2"))
                                                                        (.tpeq "k1" "k2")))))))))))))))))))))))))))))))))))

/-- lemma injectiveagreement_ue_cn_k_amf: all-traces
  "All a b q #i. Commit(a,b,<'UE','CN',<'K_AMF',q>>)@i
      ==> (Ex #j. Running(b,a,<'UE','CN',<'K_AMF',q>>)@j
           & not (Ex a2 b2 #i2. Commit(a2,b2,<'UE','CN',<'K_AMF',q>>)@i2
             & not (#i2 = #i))
           ) | (Ex X data #k. Rev(X,data)@k & Honest(X)@i)" -/
def lemma_injectiveagreement_ue_cn_k_amf : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"q", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩]]]]⟩ "i")
            (.or
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"b", .msg⟩, .var ⟨"a", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩]]]]⟩ "j")
                  (.not (.ex ⟨"a2", .msg⟩ (
                      .ex ⟨"b2", .msg⟩ (
                        .ex ⟨"i2", .temp⟩ (
                          .and
                            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a2", .msg⟩, .var ⟨"b2", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩]]]]⟩ "i2")
                            (.not (.tpeq "i2" "i")))))))))
              (.ex ⟨"X", .msg⟩ (
                .ex ⟨"data", .msg⟩ (
                  .ex ⟨"k", .temp⟩ (
                    .and
                      (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "k")
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))))))))

/-- lemma injectiveagreement_cn_ue_k_amf: all-traces
  "All a b q #i. Commit(a,b,<'CN','UE',<'K_AMF',q>>)@i
      ==> (Ex #j. Running(b,a,<'CN','UE',<'K_AMF',q>>)@j
           & not (Ex a2 b2 #i2. Commit(a2,b2,<'CN','UE',<'K_AMF',q>>)@i2
             & not (#i2 = #i))
           ) | (Ex X data #k. Rev(X,data)@k & Honest(X)@i)" -/
def lemma_injectiveagreement_cn_ue_k_amf : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"q", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩]]]]⟩ "i")
            (.or
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"b", .msg⟩, .var ⟨"a", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩]]]]⟩ "j")
                  (.not (.ex ⟨"a2", .msg⟩ (
                      .ex ⟨"b2", .msg⟩ (
                        .ex ⟨"i2", .temp⟩ (
                          .and
                            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a2", .msg⟩, .var ⟨"b2", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "CN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩]]]]⟩ "i2")
                            (.not (.tpeq "i2" "i")))))))))
              (.ex ⟨"X", .msg⟩ (
                .ex ⟨"data", .msg⟩ (
                  .ex ⟨"k", .temp⟩ (
                    .and
                      (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "k")
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))))))))

/-- lemma injectiveagreement_ue_tran_k_gnb_star: all-traces
  "All a b r #i. Commit(a,b,<'UE','TRAN',<'K_gNB_star',r>>)@i
     ==> (Ex #j. Running(b,a,<'UE','TRAN',<'K_gNB_star',r>>)@j
          & not (Ex a2 b2 #i2. Commit(a2,b2,<'UE','TRAN',<'K_gNB_star',r>>)@i2
            & not (#i2 = #i))
          ) | (Ex X data #k. Rev(X,data)@k & Honest(X)@i)" -/
def lemma_injectiveagreement_ue_tran_k_gnb_star : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"r", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"r", .msg⟩]]]]⟩ "i")
            (.or
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"b", .msg⟩, .var ⟨"a", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"r", .msg⟩]]]]⟩ "j")
                  (.not (.ex ⟨"a2", .msg⟩ (
                      .ex ⟨"b2", .msg⟩ (
                        .ex ⟨"i2", .temp⟩ (
                          .and
                            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a2", .msg⟩, .var ⟨"b2", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"r", .msg⟩]]]]⟩ "i2")
                            (.not (.tpeq "i2" "i")))))))))
              (.ex ⟨"X", .msg⟩ (
                .ex ⟨"data", .msg⟩ (
                  .ex ⟨"k", .temp⟩ (
                    .and
                      (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "k")
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))))))))

/-- lemma injectiveagreement_tran_ue_k_gnb_star: all-traces
  "All a b r #i. Commit(a,b,<'TRAN','UE',<'K_gNB_star',r>>)@i
      ==> (Ex #j. Running(b,a,<'TRAN','UE',<'K_gNB_star',r>>)@j
           & not (Ex a2 b2 #i2. Commit(a2,b2,<'TRAN','UE',<'K_gNB_star',r>>)@i2
             & not (#i2 = #i))
           ) | (Ex X data #k. Rev(X,data)@k & Honest(X)@i)" -/
def lemma_injectiveagreement_tran_ue_k_gnb_star : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"r", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"r", .msg⟩]]]]⟩ "i")
            (.or
              (.ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"b", .msg⟩, .var ⟨"a", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"r", .msg⟩]]]]⟩ "j")
                  (.not (.ex ⟨"a2", .msg⟩ (
                      .ex ⟨"b2", .msg⟩ (
                        .ex ⟨"i2", .temp⟩ (
                          .and
                            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"a2", .msg⟩, .var ⟨"b2", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "TRAN"), .app ⟨"pair", 2⟩ [.const (.pub "UE"), .app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"r", .msg⟩]]]]⟩ "i2")
                            (.not (.tpeq "i2" "i")))))))))
              (.ex ⟨"X", .msg⟩ (
                .ex ⟨"data", .msg⟩ (
                  .ex ⟨"k", .temp⟩ (
                    .and
                      (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .var ⟨"data", .msg⟩]⟩ "k")
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))))))))

/-- lemma secret_supi: all-traces
  "All s #i. Secret(<'SUPI',s>)@i
      ==> (not (Ex #j. K(s)@j))
           | (Ex X #j. Rev(X,<'SUPI',s>)@j & Honest(X)@i)
           | (Ex p #j. SendSUCI(s,p)@j
              & (Ex X #k. Rev(X,<'SK_HN',p>)@k))" -/
def lemma_secret_supi : Formula :=
  .all ⟨"s", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .imp
        (.act ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "SUPI"), .var ⟨"s", .msg⟩]]⟩ "i")
        (.or
          (.or
            (.not (.ex ⟨"j", .temp⟩ (
                .act ⟨⟨"K", true, 1⟩, [.var ⟨"s", .msg⟩]⟩ "j")))
            (.ex ⟨"X", .msg⟩ (
              .ex ⟨"j", .temp⟩ (
                .and
                  (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "SUPI"), .var ⟨"s", .msg⟩]]⟩ "j")
                  (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i")))))
          (.ex ⟨"p", .msg⟩ (
            .ex ⟨"j", .temp⟩ (
              .and
                (.act ⟨⟨"SendSUCI", false, 2⟩, [.var ⟨"s", .msg⟩, .var ⟨"p", .msg⟩]⟩ "j")
                (.ex ⟨"X", .msg⟩ (
                  .ex ⟨"k", .temp⟩ (
                    .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "SK_HN"), .var ⟨"p", .msg⟩]]⟩ "k")))))))))

/-- lemma secret_k_seaf: all-traces
  "All p #i. Secret(<'K_SEAF',p>)@i
      ==> (not (Ex #j. K(p)@j))
           | (Ex X #j. Rev(X,<'K_SEAF',p>)@j & Honest(X)@i)" -/
def lemma_secret_k_seaf : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .imp
        (.act ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"p", .msg⟩]]⟩ "i")
        (.or
          (.not (.ex ⟨"j", .temp⟩ (
              .act ⟨⟨"K", true, 1⟩, [.var ⟨"p", .msg⟩]⟩ "j")))
          (.ex ⟨"X", .msg⟩ (
            .ex ⟨"j", .temp⟩ (
              .and
                (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"p", .msg⟩]]⟩ "j")
                (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i")))))))

/-- lemma secret_k_amf: all-traces
  "All p q r s #i #j.
          Secret(<'K_AMF',q>)@i
        & KeyDerived(<'K_AMF',q>,p,r,s)@j
        ==> (not (Ex #k. K(q)@k))
             | (Ex X #k. Rev(X,<'K_AMF',q>)@k & Honest(X)@i)
             | (Ex X #k. Rev(X,<'K_AMF',r>)@k & Honest(X)@i)
             | ((Ex X #k. Rev(X,<'K_SEAF',p>)@k & Honest(X)@i)
                 & ((Ex X #j. Rev(X,<'SUPI',s>)@j & Honest(X)@i)
                     | (Ex t #j. SendSUCI(s,t)@j
                        & (Ex X #k. Rev(X,<'SK_HN',t>)@k))))" -/
def lemma_secret_k_amf : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"q", .msg⟩ (
      .all ⟨"r", .msg⟩ (
        .all ⟨"s", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .all ⟨"j", .temp⟩ (
              .imp
                (.and
                  (.act ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩]]⟩ "i")
                  (.act ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩], .var ⟨"p", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"s", .msg⟩]⟩ "j"))
                (.or
                  (.or
                    (.or
                      (.not (.ex ⟨"k", .temp⟩ (
                          .act ⟨⟨"K", true, 1⟩, [.var ⟨"q", .msg⟩]⟩ "k")))
                      (.ex ⟨"X", .msg⟩ (
                        .ex ⟨"k", .temp⟩ (
                          .and
                            (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩]]⟩ "k")
                            (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i")))))
                    (.ex ⟨"X", .msg⟩ (
                      .ex ⟨"k", .temp⟩ (
                        .and
                          (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"r", .msg⟩]]⟩ "k")
                          (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i")))))
                  (.and
                    (.ex ⟨"X", .msg⟩ (
                      .ex ⟨"k", .temp⟩ (
                        .and
                          (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"p", .msg⟩]]⟩ "k")
                          (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))
                    (.or
                      (.ex ⟨"X", .msg⟩ (
                        .ex ⟨"j", .temp⟩ (
                          .and
                            (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "SUPI"), .var ⟨"s", .msg⟩]]⟩ "j")
                            (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))
                      (.ex ⟨"t", .msg⟩ (
                        .ex ⟨"j", .temp⟩ (
                          .and
                            (.act ⟨⟨"SendSUCI", false, 2⟩, [.var ⟨"s", .msg⟩, .var ⟨"t", .msg⟩]⟩ "j")
                            (.ex ⟨"X", .msg⟩ (
                              .ex ⟨"k", .temp⟩ (
                                .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "SK_HN"), .var ⟨"t", .msg⟩]]⟩ "k")))))))))))))))

/-- lemma secret_k_gnb: all-traces
  "All p q r s #i #j.
          Secret(<'K_gNB',r>)@i
        & KeyDerived(<'K_gNB',r>,p,q,s)@j
        ==> (not (Ex #k. K(r)@k))
             | (Ex X #k. Rev(X,<'K_gNB',r>)@k & Honest(X)@i)
             | (Ex a b c #k. KeyDerived(<'K_AMF',q>,a,b,c)@k
                & ((Ex X #k. Rev(X,<'K_AMF',q>)@k & Honest(X)@i)
                    | (Ex X #k. Rev(X,<'K_AMF',b>)@k & Honest(X)@i)))
             | ((Ex X #k. Rev(X,<'K_SEAF',p>)@k & Honest(X)@i)
                 & ((Ex X #j. Rev(X,<'SUPI',s>)@j & Honest(X)@i)
                     | (Ex d #j. SendSUCI(s,d)@j
                        & (Ex X #k. Rev(X,<'SK_HN',d>)@k))))" -/
def lemma_secret_k_gnb : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"q", .msg⟩ (
      .all ⟨"r", .msg⟩ (
        .all ⟨"s", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .all ⟨"j", .temp⟩ (
              .imp
                (.and
                  (.act ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .var ⟨"r", .msg⟩]]⟩ "i")
                  (.act ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .var ⟨"r", .msg⟩], .var ⟨"p", .msg⟩, .var ⟨"q", .msg⟩, .var ⟨"s", .msg⟩]⟩ "j"))
                (.or
                  (.or
                    (.or
                      (.not (.ex ⟨"k", .temp⟩ (
                          .act ⟨⟨"K", true, 1⟩, [.var ⟨"r", .msg⟩]⟩ "k")))
                      (.ex ⟨"X", .msg⟩ (
                        .ex ⟨"k", .temp⟩ (
                          .and
                            (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .var ⟨"r", .msg⟩]]⟩ "k")
                            (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i")))))
                    (.ex ⟨"a", .msg⟩ (
                      .ex ⟨"b", .msg⟩ (
                        .ex ⟨"c", .msg⟩ (
                          .ex ⟨"k", .temp⟩ (
                            .and
                              (.act ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩], .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩]⟩ "k")
                              (.or
                                (.ex ⟨"X", .msg⟩ (
                                  .ex ⟨"k", .temp⟩ (
                                    .and
                                      (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩]]⟩ "k")
                                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))
                                (.ex ⟨"X", .msg⟩ (
                                  .ex ⟨"k", .temp⟩ (
                                    .and
                                      (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"b", .msg⟩]]⟩ "k")
                                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i")))))))))))
                  (.and
                    (.ex ⟨"X", .msg⟩ (
                      .ex ⟨"k", .temp⟩ (
                        .and
                          (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"p", .msg⟩]]⟩ "k")
                          (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))
                    (.or
                      (.ex ⟨"X", .msg⟩ (
                        .ex ⟨"j", .temp⟩ (
                          .and
                            (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "SUPI"), .var ⟨"s", .msg⟩]]⟩ "j")
                            (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))
                      (.ex ⟨"d", .msg⟩ (
                        .ex ⟨"j", .temp⟩ (
                          .and
                            (.act ⟨⟨"SendSUCI", false, 2⟩, [.var ⟨"s", .msg⟩, .var ⟨"d", .msg⟩]⟩ "j")
                            (.ex ⟨"X", .msg⟩ (
                              .ex ⟨"k", .temp⟩ (
                                .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "SK_HN"), .var ⟨"d", .msg⟩]]⟩ "k")))))))))))))))

/-- lemma secret_k_gnb_star: all-traces
  "All p q r s t #i #j.
          Secret(<'K_gNB_star',r>)@i
        & KeyDerived(<'K_gNB_star',r>,p,q,s)@j
        & Bind(<'K_gNB_star',r>,t)@j
        ==> (not (Ex #k. K(r)@k))
             | (Ex X #k. Rev(X,<'K_gNB',r>)@k & Honest(X)@i)
             | (Ex a b c #k. KeyDerived(<'K_AMF',q>,a,b,c)@k
                & ((Ex X #k. Rev(X,<'K_AMF',q>)@k & Honest(X)@i)
                    | (Ex X #k. Rev(X,<'K_AMF',b>)@k & Honest(X)@i)))
             | ((Ex X #k. Rev(X,<'K_SEAF',p>)@k & Honest(X)@i)
                 & ((Ex X #j. Rev(X,<'SUPI',s>)@j & Honest(X)@i)
                     | (Ex d #j. SendSUCI(s,d)@j
                        & (Ex X #k. Rev(X,<'SK_HN',d>)@k))))
             | (Ex X #k. Rev(X,<'NH',t>)@k & Honest(X)@i)
             | (Ex X #k. Rev(X,'secureChannel')@k & Honest(X)@i)" -/
def lemma_secret_k_gnb_star : Formula :=
  .all ⟨"p", .msg⟩ (
    .all ⟨"q", .msg⟩ (
      .all ⟨"r", .msg⟩ (
        .all ⟨"s", .msg⟩ (
          .all ⟨"t", .msg⟩ (
            .all ⟨"i", .temp⟩ (
              .all ⟨"j", .temp⟩ (
                .imp
                  (.and
                    (.and
                      (.act ⟨⟨"Secret", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"r", .msg⟩]]⟩ "i")
                      (.act ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"r", .msg⟩], .var ⟨"p", .msg⟩, .var ⟨"q", .msg⟩, .var ⟨"s", .msg⟩]⟩ "j"))
                    (.act ⟨⟨"Bind", false, 2⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_gNB_star"), .var ⟨"r", .msg⟩], .var ⟨"t", .msg⟩]⟩ "j"))
                  (.or
                    (.or
                      (.or
                        (.or
                          (.or
                            (.not (.ex ⟨"k", .temp⟩ (
                                .act ⟨⟨"K", true, 1⟩, [.var ⟨"r", .msg⟩]⟩ "k")))
                            (.ex ⟨"X", .msg⟩ (
                              .ex ⟨"k", .temp⟩ (
                                .and
                                  (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_gNB"), .var ⟨"r", .msg⟩]]⟩ "k")
                                  (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i")))))
                          (.ex ⟨"a", .msg⟩ (
                            .ex ⟨"b", .msg⟩ (
                              .ex ⟨"c", .msg⟩ (
                                .ex ⟨"k", .temp⟩ (
                                  .and
                                    (.act ⟨⟨"KeyDerived", false, 4⟩, [.app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩], .var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩, .var ⟨"c", .msg⟩]⟩ "k")
                                    (.or
                                      (.ex ⟨"X", .msg⟩ (
                                        .ex ⟨"k", .temp⟩ (
                                          .and
                                            (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"q", .msg⟩]]⟩ "k")
                                            (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))
                                      (.ex ⟨"X", .msg⟩ (
                                        .ex ⟨"k", .temp⟩ (
                                          .and
                                            (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_AMF"), .var ⟨"b", .msg⟩]]⟩ "k")
                                            (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i")))))))))))
                        (.and
                          (.ex ⟨"X", .msg⟩ (
                            .ex ⟨"k", .temp⟩ (
                              .and
                                (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "K_SEAF"), .var ⟨"p", .msg⟩]]⟩ "k")
                                (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))
                          (.or
                            (.ex ⟨"X", .msg⟩ (
                              .ex ⟨"j", .temp⟩ (
                                .and
                                  (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "SUPI"), .var ⟨"s", .msg⟩]]⟩ "j")
                                  (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))
                            (.ex ⟨"d", .msg⟩ (
                              .ex ⟨"j", .temp⟩ (
                                .and
                                  (.act ⟨⟨"SendSUCI", false, 2⟩, [.var ⟨"s", .msg⟩, .var ⟨"d", .msg⟩]⟩ "j")
                                  (.ex ⟨"X", .msg⟩ (
                                    .ex ⟨"k", .temp⟩ (
                                      .act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "SK_HN"), .var ⟨"d", .msg⟩]]⟩ "k")))))))))
                      (.ex ⟨"X", .msg⟩ (
                        .ex ⟨"k", .temp⟩ (
                          .and
                            (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "NH"), .var ⟨"t", .msg⟩]]⟩ "k")
                            (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i")))))
                    (.ex ⟨"X", .msg⟩ (
                      .ex ⟨"k", .temp⟩ (
                        .and
                          (.act ⟨⟨"Rev", false, 2⟩, [.var ⟨"X", .msg⟩, .const (.pub "secureChannel")]⟩ "k")
                          (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"X", .msg⟩]⟩ "i"))))))))))))

/-- theory Handover5G_N2 -/
def thy : Theory where
  name := "Handover5G_N2"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"aenc", 2⟩, ⟨"adec", 2⟩, ⟨"pk", 1⟩, ⟨"senc", 2⟩, ⟨"sdec", 2⟩, ⟨"union", 2⟩, ⟨"KDF", 2⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"adec", 2⟩ [.app ⟨"aenc", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"sdec", 2⟩ [.app ⟨"senc", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.1", .msg⟩]⟩,
    ⟨.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩}
  rules := {rule_send_secure, rule_receive_secure, rule_secureChannel_compromised_in, rule_secureChannel_compromised_out, rule_init_CN, rule_init_HN, rule_init_RAN, rule_create_UE, rule_init_UE, rule_connect_networks_N2, rule_reveal_sk_HN, rule_reveal_supi, rule_reveal_ltk_k_seaf, rule_reveal_session_key_k_amf, rule_reveal_session_key_k_gnb, rule_reveal_intermediate_key_nh, rule_sran_snd_ho_req, rule_cn_fwd_ho_req_hkd_old_kamf, rule_cn_fwd_ho_req_hkd_new_kamf, rule_tran_rcv_ho_req_snd_ack, rule_cn_rcv_ho_req_ack, rule_cn_snd_ho_cmd, rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, rule_ue_rcv_ho_cmd_old_kamf, rule_ue_rcv_ho_cmd_new_kamf, rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, rule_ue_snd_ho_confirm, rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, rule_cn_rcv_ho_notify, rule_ue_snd_registration_req, rule_tran_fwd_registration_req, rule_cn_rcv_registration_req_snd_registration_accept, rule_cn_snd_identity_req_suci, rule_ue_rcv_identity_req_suci_snd_rsp, rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei, rule_ue_rcv_identity_req_pei_snd_rsp, rule_cn_rcv_identity_rsp_pei_snd_registration_accept, rule_ue_rcv_registration_accept_snd_registration_complete_1, rule_ue_rcv_registration_accept_snd_registration_complete_2, rule_cn_rcv_registration_complete_snd_rrc_iai, rule_tran_rcv_rrc_iai, rule_cn_snd_ue_context_release_cmd, rule_sran_rcv_ue_context_release_cmd_snd_complete, rule_cn_rcv_ue_context_release_complete, rule_init_next_handover}
  restrictions := {restriction_OnlyOnce, restriction_GUTInotSEAF, restriction_GUTInotSUPI, restriction_GUTInotSKHN, restriction_SEAFnotSUPI, restriction_SEAFnotHN, restriction_CIDnotSUPI, restriction_PDUnotSUPI, restriction_SKHNnotSUPI}
  lemmata := {.existsTrace "executability_old_kamf_no_id_req" lemma_executability_old_kamf_no_id_req, .existsTrace "executability_old_kamf_id_req" lemma_executability_old_kamf_id_req, .existsTrace "executability_new_kamf_no_id_req" lemma_executability_new_kamf_no_id_req, .existsTrace "executability_new_kamf_id_req" lemma_executability_new_kamf_id_req, .existsTrace "executability_old_kamf_old_kamf_no_id_req" lemma_executability_old_kamf_old_kamf_no_id_req, .existsTrace "executability_old_kamf_new_kamf_no_id_req" lemma_executability_old_kamf_new_kamf_no_id_req, .existsTrace "executability_new_kamf_new_kamf_no_id_req" lemma_executability_new_kamf_new_kamf_no_id_req, .existsTrace "executability_new_kamf_old_kamf_no_id_req" lemma_executability_new_kamf_old_kamf_no_id_req, .forallTrace "injectiveagreement_ue_cn_k_amf" lemma_injectiveagreement_ue_cn_k_amf, .forallTrace "injectiveagreement_cn_ue_k_amf" lemma_injectiveagreement_cn_ue_k_amf, .forallTrace "injectiveagreement_ue_tran_k_gnb_star" lemma_injectiveagreement_ue_tran_k_gnb_star, .forallTrace "injectiveagreement_tran_ue_k_gnb_star" lemma_injectiveagreement_tran_ue_k_gnb_star, .forallTrace "secret_supi" lemma_secret_supi, .forallTrace "secret_k_seaf" lemma_secret_k_seaf, .forallTrace "secret_k_amf" lemma_secret_k_amf, .forallTrace "secret_k_gnb" lemma_secret_k_gnb, .forallTrace "secret_k_gnb_star" lemma_secret_k_gnb_star}

/-! ## Lemma library -/

def msOk (t : Term) : Prop := t.wellSorted thy.sig ∧ t.sort ≼ .msg

def msNames : Term → List String
  | .const (.fresh n) => [n]
  | .app _ ts => ts.flatMap msNames
  | _ => []

def msCan (n : String) (t : Term) : Prop := ∃ u, msOk u ∧ n ∉ msNames u ∧ EqE thy.equations thy.sig t u

def msVars : Term → List Var
  | .var v => [v]
  | .const _ => []
  | .app _ ts => ts.flatMap msVars

def msSymbols : List FunctionSymbol := [⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"aenc", 2⟩, ⟨"adec", 2⟩, ⟨"pk", 1⟩, ⟨"senc", 2⟩, ⟨"sdec", 2⟩, ⟨"union", 2⟩, ⟨"KDF", 2⟩]

def msTemplate : Term → Bool
  | .var v => v.sort != .temp
  | .const (.pub _) => true
  | .app f ts => decide (f ∈ msSymbols) && (f.arity == ts.length) && (ts.map msTemplate).all id
  | _ => false

def msTop (ts : List Term) : List Var := ts.filterMap (fun t => match t with | .var v => some v | _ => none)

def msExtract (base : List Var) : Term → List Var
  | .var v => [v]
  | .app ⟨"pair", 2⟩ [a,b] => msExtract base a ++ msExtract base b
  | .app ⟨"senc", 2⟩ [a, .var v] => if v ∈ base then msExtract base a else []
  | _ => []

def msTerms (fs : List Fact) : List Term := fs.flatMap Fact.args

def msCheck (p c : List Fact) : Bool :=
  let ps := msTerms p
  let cs := msTerms c
  ps.all msTemplate && cs.all msTemplate && (cs.flatMap msVars).all (fun v => decide (v ∈ ps.flatMap (msExtract (msTop ps))))

theorem ms_sort_trans : ∀ a b c : TSort, a ≼ b → b ≼ c → a ≼ c := by
  intro a b c; cases a <;> cases b <;> cases c <;> decide

theorem ms_names_iff : ∀ t : Term, ∀ n : String, n ∈ msNames t ↔ Term.const (.fresh n) ∈ t.subTerms := by
  refine Term.rec (motive_2 := fun ts => ∀ n : String, n ∈ ts.flatMap msNames ↔ Term.const (.fresh n) ∈ Term.argSubTerms ts) ?_ ?_ ?_ ?_ ?_
  · intro c n; cases c <;> simp [msNames, Term.subTerms, eq_comm]
  · intro v n; simp [msNames, Term.subTerms]
  · intro f ts ih n; simpa [msNames, Term.subTerms] using ih n
  · intro n; simp [Term.argSubTerms]
  · intro a ts ih ihs n; simp [Term.argSubTerms, ih, ihs]

theorem ms_sym : ∀ f : FunctionSymbol, f ∈ msSymbols ↔ f ∈ thy.sig.symbols := by
  intro f; simp [msSymbols, thy]

theorem ms_subst_comp : ∀ (σ τ : Subst) (t : Term), (t.subst σ).subst τ = t.subst (fun v => (σ v).subst τ) := by
  intro σ τ
  refine Term.rec (motive_2 := fun ts => (ts.map (Term.subst σ)).map (Term.subst τ) = ts.map (Term.subst (fun v => (σ v).subst τ))) ?_ ?_ ?_ ?_ ?_
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih; simp only [Term.subst_app']; rw [ih]
  · rfl
  · intro a as ha hs; simp only [List.map_cons, ha, hs]

theorem ms_ok_subst : ∀ (σ : Subst), σ.wellSorted thy.sig → ∀ t : Term, msOk t → msOk (t.subst σ) := by
  intro σ hs
  refine Term.rec (motive_2 := fun ts => ∀ t ∈ ts, msOk t → msOk (t.subst σ)) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => h
  · intro v hv; exact ⟨(hs v).1, ms_sort_trans _ _ _ (hs v).2 hv.2⟩
  · intro f ts ih h
    obtain ⟨hf, hl, ha⟩ := (Term.wellSorted_app _ _ _).mp h.1
    rw [Term.subst_app']
    refine ⟨(Term.wellSorted_app _ _ _).mpr ⟨hf, by simpa using hl, ?_⟩, rfl⟩
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact ⟨(ih t ht ⟨(ha t ht).2, (ha t ht).1⟩).2, (ih t ht ⟨(ha t ht).2, (ha t ht).1⟩).1⟩
  · simp
  · intro a as ha hs t ht; rcases List.mem_cons.mp ht with rfl | ht
    · exact ha
    · exact hs t ht

theorem ms_template_ok : ∀ (σ : Subst) (t : Term), msTemplate t = true → (∀ v ∈ msVars t, msOk (σ v)) → msOk (t.subst σ) := by
  intro σ
  apply msTemplate.induct
  · intro v _ h; exact h v (by simp [msVars])
  · intro a _ _; exact ⟨by simp, rfl⟩
  · intro f ts ih ht h
    simp only [msTemplate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ht
    rw [Term.subst_app']
    refine ⟨(Term.wellSorted_app _ _ _).mpr ⟨(ms_sym f).mp ht.1.1, by simpa using ht.1.2, ?_⟩, rfl⟩
    intro u hu
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    have hv : ∀ v ∈ msVars a, msOk (σ v) := fun v hv => h v (by rw [msVars]; exact List.mem_flatMap.mpr ⟨a,ha,hv⟩)
    have H := ih a ha (ht.2 _ (List.mem_map_of_mem ha)) hv
    exact ⟨H.2,H.1⟩
  · intro t h₁ h₂ h₃ ht; simp [msTemplate.eq_4 t h₁ h₂ h₃] at ht

theorem ms_subst_sort : ∀ (σ : Subst), σ.wellSorted thy.sig → ∀ t : Term, (t.subst σ).sort ≼ t.sort := by
  intro σ h t; cases t
  · exact TSort.subsort_refl _
  · exact (h _).2
  · rfl

def msCheckPub (p c : List Fact) : Bool :=
  let ps := msTerms p
  let cs := msTerms c
  ps.all msTemplate && cs.all msTemplate && (cs.flatMap msVars).all (fun v => (v.sort == .pub) || decide (v ∈ ps.flatMap (msExtract (msTop ps))))

theorem ms_template_vars : ∀ (t : Term), msTemplate t = true → ∀ v ∈ msVars t, v.sort ≼ .msg := by
  apply msTemplate.induct
  · intro v ht w hw
    simp [msVars] at hw; subst w
    cases h : v.sort <;> simp_all [msTemplate, TSort.subsort]
  · intro a _ w; simp [msVars]
  · intro f ts ih ht v hv
    rw [msVars] at hv
    obtain ⟨a,ha,hv⟩ := List.mem_flatMap.mp hv
    simp only [msTemplate, Bool.and_eq_true, List.all_eq_true] at ht
    exact ih a ha (ht.2 _ (List.mem_map_of_mem ha)) v hv
  · intro t h₁ h₂ h₃ ht; simp [msTemplate.eq_4 t h₁ h₂ h₃] at ht

theorem ms_can_app : ∀ n (f : FunctionSymbol) (ts : List Term), f ∈ thy.sig.symbols → f.arity = ts.length → (∀ t ∈ ts, msOk t ∧ msCan n t) → msCan n (.app f ts) := by
  intro n f ts hf hl h
  have L : ∃ us, List.Forall₂ (EqE thy.equations thy.sig) ts us ∧ (∀ u ∈ us, msOk u ∧ n ∉ msNames u) := by
    clear hl
    induction ts with
    | nil => exact ⟨[], .nil, by simp⟩
    | cons a as ih =>
      obtain ⟨u,hu,hn,he⟩ := (h a (by simp)).2
      obtain ⟨us,hes,hus⟩ := ih (fun t ht => h t (by simp [ht]))
      exact ⟨u::us, .cons he hes, by simpa using ⟨⟨hu,hn⟩,hus⟩⟩
  obtain ⟨us,he,hu⟩ := L
  have wt : (Term.app f ts).wellSorted thy.sig := (Term.wellSorted_app _ _ _).mpr ⟨hf,hl,fun t ht => ⟨(h t ht).1.2,(h t ht).1.1⟩⟩
  have wu : (Term.app f us).wellSorted thy.sig := (Term.wellSorted_app _ _ _).mpr ⟨hf,hl.trans (Forall2.length_eq he),fun u hx => ⟨(hu u hx).1.2,(hu u hx).1.1⟩⟩
  refine ⟨.app f us, ⟨wu,rfl⟩, ?_, EqE.app f he wt wu⟩
  rw [msNames]
  intro hm
  obtain ⟨u,hum,hn⟩ := List.mem_flatMap.mp hm
  exact (hu u hum).2 hn

theorem ms_extracted_rules : ∀ r ∈ thy.protocol, ∃ p c : List Fact, r.prems = ↑p ∧ r.concs = ↑c ∧ msCheckPub p c = true := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with hp | ho | hi | hf | hu | ⟨f, hf, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> (refine ⟨_, _, rfl, rfl, ?_⟩; cbv)
  · subst r; refine ⟨[⟨⟨"Out",false,1⟩,[MD.x 0]⟩], [kFact (MD.x 0)], rfl, rfl, ?_⟩; cbv
  · subst r; refine ⟨[kFact (MD.x 0)], [⟨⟨"In",false,1⟩,[MD.x 0]⟩], rfl, rfl, ?_⟩; cbv
  · subst r; refine ⟨[frFact (MD.x 0 .fresh)], [kFact (MD.x 0 .fresh)], rfl, rfl, ?_⟩; cbv
  · subst r; refine ⟨[], [kFact (MD.x 0 .pub)], rfl, rfl, ?_⟩; cbv
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with h|h|h|h|h|h|h|h|h|h <;> subst f <;> (refine ⟨_, [kFact (.app _ (MD.args _))], rfl, rfl, ?_⟩; cbv)

theorem ms_id_subst : ∀ t : Term, t.subst Term.var = t := by
  refine Term.rec (motive_2 := fun ts => ts.map (Term.subst Term.var) = ts) ?_ ?_ ?_ ?_ ?_
  · intro c; rfl
  · intro v; rfl
  · intro f ts ih; rw [Term.subst_app, ih]
  · rfl
  · intro a as ha hs; simp only [List.map_cons,ha,hs]

theorem ms_eq_ok : ∀ {t u}, EqE thy.equations thy.sig t u → ∀ (σ : Subst), σ.wellSorted thy.sig → (msOk (t.subst σ) ↔ msOk (u.subst σ)) := by
  intro t u h
  refine EqE.rec (motive_1 := fun t u _ => ∀ (σ : Subst), σ.wellSorted thy.sig → (msOk (t.subst σ) ↔ msOk (u.subst σ))) (motive_2 := fun _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ trivial (fun _ _ _ _ => trivial) h
  · intros; rfl
  · intro _ _ _ ih σ hs; exact (ih σ hs).symm
  · intro _ _ _ _ _ ih1 ih2 σ hs; exact (ih1 σ hs).trans (ih2 σ hs)
  · intro f ts us he ht hu _ σ hs
    exact iff_of_true (ms_ok_subst σ hs _ ⟨ht,rfl⟩) (ms_ok_subst σ hs _ ⟨hu,rfl⟩)
  · intro τ t u _ ht ih σ hs
    rw [ms_subst_comp, ms_subst_comp]
    apply ih
    intro v
    have hv := ht v
    constructor
    · change ((τ v).subst σ).wellSorted thy.sig
      cases htv : τ v with
      | const c => exact Term.wellSorted_const _ _
      | var w => exact (hs w).1
      | app f ts =>
        have hw : msOk (.app f ts) := ⟨htv ▸ hv.1, rfl⟩
        exact (ms_ok_subst σ hs _ hw).1
    · exact ms_sort_trans _ _ _ (ms_subst_sort σ hs _) hv.2
  · intro e he hw σ hs
    have hsort : e.lhs.sort ≼ .msg := by
      simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with h|h|h|h|h|h <;> subst e <;> rfl
    exact iff_of_true (ms_ok_subst σ hs _ ⟨hw.1,hsort⟩) (ms_ok_subst σ hs _ ⟨hw.2.1,hw.2.2 ▸ hsort⟩)

theorem ms_proj : ∀ a b : Term, msOk a → msOk b → EqE thy.equations thy.sig (.app ⟨"fst",1⟩ [.app ⟨"pair",2⟩ [a,b]]) a ∧ EqE thy.equations thy.sig (.app ⟨"snd",1⟩ [.app ⟨"pair",2⟩ [a,b]]) b ∧ EqE thy.equations thy.sig (.app ⟨"sdec",2⟩ [.app ⟨"senc",2⟩ [a,b],b]) a := by
  intro a b ha hb
  let x : Term := .var ⟨"x.1", .msg⟩
  let y : Term := .var ⟨"x.2", .msg⟩
  let ls : List (Var × Term) := [(⟨"x.1",.msg⟩,a),(⟨"x.2",.msg⟩,b)]
  have hs : (Subst.ofList ls).wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa [ls, msOk] using And.intro ha hb)
  let e1 : Equation := ⟨.app ⟨"fst",1⟩ [.app ⟨"pair",2⟩ [x,y]],x⟩
  let e2 : Equation := ⟨.app ⟨"snd",1⟩ [.app ⟨"pair",2⟩ [x,y]],y⟩
  let e3 : Equation := ⟨.app ⟨"sdec",2⟩ [.app ⟨"senc",2⟩ [x,y],y],x⟩
  refine ⟨?_,?_,?_⟩
  · exact EqE.ax e1 _ (by simp [e1,x,y,thy]) (by simp [e1,x,y,Equation.wellSorted, Term.wellSorted,thy]) hs
  · exact EqE.ax e2 _ (by simp [e2,x,y,thy]) (by simp [e2,x,y,Equation.wellSorted, Term.wellSorted,thy]) hs
  · exact EqE.ax e3 _ (by simp [e3,x,y,thy]) (by simp [e3,x,y,Equation.wellSorted, Term.wellSorted,thy]) hs

theorem ms_can_ok : ∀ {t u}, EqE thy.equations thy.sig t u → msOk t → msOk u := by
  intro t u he ht
  have hh := ms_eq_ok he Term.var (fun v => ⟨Term.wellSorted_var _ _,TSort.subsort_refl _⟩)
  simp only [ms_id_subst] at hh
  exact hh.mp ht

theorem ms_can_template : ∀ n (σ : Subst) t, msTemplate t = true → (∀ v ∈ msVars t, msOk (σ v) ∧ msCan n (σ v)) → msCan n (t.subst σ) := by
  intro n σ
  apply msTemplate.induct
  · intro v _ h; exact (h v (by simp [msVars])).2
  · intro a _ _; exact ⟨.const (.pub a), ⟨by simp,rfl⟩, by simp [msNames], .refl _⟩
  · intro f ts ih ht h
    simp only [msTemplate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ht
    rw [Term.subst_app']
    refine ms_can_app n f _ ((ms_sym f).mp ht.1.1) (by simpa using ht.1.2) ?_
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    have haT := ht.2 _ (List.mem_map_of_mem ha)
    have hV : ∀ v ∈ msVars a, msOk (σ v) ∧ msCan n (σ v) := fun v hv => h v (by rw [msVars]; exact List.mem_flatMap.mpr ⟨a,ha,hv⟩)
    exact ⟨ms_template_ok σ a haT (fun v hv => (hV v hv).1), ih a ha haT hV⟩
  · intro t h₁ h₂ h₃ ht; simp [msTemplate.eq_4 t h₁ h₂ h₃] at ht

theorem ms_rule_clean : ∀ r ∈ thy.protocol, ∃ fs cs : List Fact, r.prems + r.acts + r.concs = ↑fs ∧ r.concs = ↑cs ∧ (msTerms fs).flatMap msNames = [] ∧ cs.all (fun f => f.symbol.name != "Fr") = true := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with hp | ho | hi | hf | hu | ⟨f, hf, rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> (refine ⟨_, _, rfl, rfl, ?_, ?_⟩ <;> cbv)
  · subst r; refine ⟨[⟨⟨"Out",false,1⟩,[MD.x 0]⟩, kFact (MD.x 0)], [kFact (MD.x 0)], rfl, rfl, ?_, ?_⟩ <;> cbv
  · subst r; refine ⟨[kFact (MD.x 0), kFact (MD.x 0), ⟨⟨"In",false,1⟩,[MD.x 0]⟩], [⟨⟨"In",false,1⟩,[MD.x 0]⟩], rfl, rfl, ?_, ?_⟩ <;> cbv
  · subst r; refine ⟨[frFact (MD.x 0 .fresh), kFact (MD.x 0 .fresh)], [kFact (MD.x 0 .fresh)], rfl, rfl, ?_, ?_⟩ <;> cbv
  · subst r; refine ⟨[kFact (MD.x 0 .pub)], [kFact (MD.x 0 .pub)], rfl, rfl, ?_, ?_⟩ <;> cbv
  · suffices ∀ g ∈ thy.sig.symbols, (msTerms ((MD.args g.arity).map kFact ++ [kFact (.app g (MD.args g.arity))])).flatMap msNames = [] by
      refine ⟨_, _, rfl, rfl, ?_, rfl⟩
      simpa only [List.append_nil] using this f hf
    intro g hg
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with h|h|h|h|h|h|h|h|h|h <;> subst g <;> cbv

theorem ms_list_match : ∀ {ts us : List Term}, List.Forall₂ (EqE thy.equations thy.sig) ts us → ∀ t ∈ ts, ∃ u ∈ us, EqE thy.equations thy.sig t u := by
  intro ts us h
  induction h with
  | nil => simp
  | cons e es ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact ⟨_,List.mem_cons_self,e⟩
    · obtain ⟨u,hu,he⟩ := ih t ht
      exact ⟨u,List.mem_cons_of_mem _ hu,he⟩

theorem ms_fact_names : ∀ (f : Fact) n, Term.const (.fresh n) ∈ f.subTerms ↔ n ∈ f.args.flatMap msNames := by
  intro f n
  unfold Fact.subTerms
  induction f.args with
  | nil => simp [Term.argSubTerms]
  | cons a as ih => simp [Term.argSubTerms, ih, ms_names_iff]

theorem ms_can_transfer : ∀ {n t u}, EqE thy.equations thy.sig t u → msCan n t → msCan n u := by
  rintro n t u he ⟨v,hv,hn,h⟩; exact ⟨v,hv,hn,he.symm.trans h⟩

theorem ms_src_ok : ∀ {n t}, msCan n t → msOk t := by
  rintro n t ⟨u,hu,_,he⟩; exact ms_can_ok he.symm hu

theorem ms_can_public : ∀ n (σ : Subst), σ.valuation thy.sig → ∀ v : Var, v.sort = .pub → msCan n (σ v) := by
  intro n σ hs v hv
  have hg := hs.1 v
  have hw := (hs.2 v).2
  rw [hv] at hw
  cases h : σ v with
  | var w => simp [h] at hg
  | app f ts => simp [h, TSort.subsort] at hw
  | const c =>
    cases c with
    | pub a => exact ⟨_,⟨by simp,rfl⟩,by simp [msNames],.refl _⟩
    | fresh a => simp [h,TSort.subsort] at hw
    | time q => simp [h,TSort.subsort] at hw

theorem ms2_safe : MSR2 thy.protocol := by
  intro r hr t ht
  obtain ⟨fs,cs,_,hcs,_,hn⟩ := ms_rule_clean r hr
  rw [hcs, Multiset.mem_coe] at ht
  have H := List.all_eq_true.mp hn _ ht
  simpa [frFact] using H

theorem ms1_safe : MSR1 thy.protocol := by
  intro r hr f hf t ht
  obtain ⟨fs,cs,hfs,_,hn,_⟩ := ms_rule_clean r hr
  rw [hfs, Multiset.mem_coe] at hf
  cases t with
  | var v => rfl
  | app g ts => rfl
  | const c =>
    cases c with
    | pub s => rfl
    | time q => rfl
    | fresh n =>
      exfalso
      obtain ⟨a,ha,han⟩ := List.mem_flatMap.mp ((ms_fact_names f n).mp ht)
      have hh : n ∈ (msTerms fs).flatMap msNames := List.mem_flatMap.mpr ⟨a, List.mem_flatMap.mpr ⟨f,hf,ha⟩,han⟩
      simpa [hn] using hh

theorem ms_conc_repr : ∀ n (C : FactMultiset), (∀ f ∈ C, ∀ t ∈ f.args, msCan n t) → ∃ D : FactMultiset, C.EqE thy.equations thy.sig D ∧ ∀ f ∈ D, Term.const (.fresh n) ∉ f.subTerms := by
  intro n C
  have aux : ∀ ts : List Term, (∀ t ∈ ts, msCan n t) → ∃ us, List.Forall₂ (EqE thy.equations thy.sig) ts us ∧ ∀ u ∈ us, n ∉ msNames u := by
    intro ts; induction ts with
    | nil => exact fun _ => ⟨[],.nil,by simp⟩
    | cons a as ihA =>
      intro hf
      obtain ⟨u,_,hn,he⟩ := hf a (by simp)
      obtain ⟨us,hes,hus⟩ := ihA (fun t ht => hf t (by simp [ht]))
      exact ⟨u::us,.cons he hes,by simpa using And.intro hn hus⟩
  induction C using Multiset.induction_on with
  | empty => exact fun _ => ⟨0,FactMultiset.EqE.refl _ _ _,by simp⟩
  | cons f C ih =>
    intro h
    obtain ⟨us,he,hu⟩ := aux f.args (h f (by simp))
    obtain ⟨D,heD,hD⟩ := ih (fun g hg => h g (by simp [hg]))
    let g : Fact := ⟨f.symbol,us⟩
    refine ⟨g ::ₘ D, Multiset.Rel.cons ⟨rfl,he⟩ heD, ?_⟩
    intro k hk hn
    rcases Multiset.mem_cons.mp hk with rfl|hk
    · obtain ⟨u,hum,hun⟩ := List.mem_flatMap.mp ((ms_fact_names g n).mp hn)
      exact hu u hum hun
    · exact hD k hk hn

theorem ms_extract_sound : ∀ n (σ : Subst) (base : List Var), (∀ v ∈ base, msCan n (σ v)) → ∀ t, msCan n (t.subst σ) → ∀ v ∈ msExtract base t, msCan n (σ v) := by
  intro n σ base hb
  apply msExtract.induct base
  · intro v hc w hw
    simp [msExtract] at hw; subst w; exact hc
  · intro a b iha ihb hc v hv
    simp only [msExtract, List.mem_append] at hv
    simp only [Term.subst_app', List.map_cons, List.map_nil] at hc
    have ho := ms_src_ok hc
    have hh := ((Term.wellSorted_app _ _ _).mp ho.1).2.2
    have wa : msOk (a.subst σ) := ⟨(hh _ (by simp)).2,(hh _ (by simp)).1⟩
    have wb : msOk (b.subst σ) := ⟨(hh _ (by simp)).2,(hh _ (by simp)).1⟩
    rcases hv with hv|hv
    · apply iha _ v hv
      apply ms_can_transfer (ms_proj _ _ wa wb).1
      refine ms_can_app n ⟨"fst",1⟩ _ (by simp [thy]) rfl ?_
      intro u hu; simp only [List.mem_singleton] at hu; subst u; exact ⟨ho,hc⟩
    · apply ihb _ v hv
      apply ms_can_transfer (ms_proj _ _ wa wb).2.1
      refine ms_can_app n ⟨"snd",1⟩ _ (by simp [thy]) rfl ?_
      intro u hu; simp only [List.mem_singleton] at hu; subst u; exact ⟨ho,hc⟩
  · intro a w hw ih hc v hv
    simp only [msExtract, if_pos hw] at hv
    simp only [Term.subst_app', Term.subst_var', List.map_cons, List.map_nil] at hc
    have ho := ms_src_ok hc
    have hh := ((Term.wellSorted_app _ _ _).mp ho.1).2.2
    have wa : msOk (a.subst σ) := ⟨(hh _ (by simp)).2,(hh _ (by simp)).1⟩
    have hkey := hb w hw
    have wb := ms_src_ok hkey
    apply ih _ v hv
    apply ms_can_transfer (ms_proj _ _ wa wb).2.2
    refine ms_can_app n ⟨"sdec",2⟩ _ (by simp [thy]) rfl ?_
    intro u hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl|rfl
    · exact ⟨ho,hc⟩
    · exact ⟨wb,hkey⟩
  · intro a w hw hc v hv; simp [msExtract, hw] at hv
  · intro t h₁ h₂ h₃ hc v hv; simp [msExtract.eq_4 base t h₁ h₂ h₃] at hv

structure WRule where
  r : Rule
  p : List Fact
  a : List Fact
  c : List Fact
  hp : r.prems = (p : Multiset Fact)
  ha : r.acts = (a : Multiset Fact)
  hc : r.concs = (c : Multiset Fact)
  hr : r ∈ thy.protocol

def wRule (r : Rule) (p a c : List Fact) (hp : r.prems = (p : Multiset Fact) := by rfl)
    (ha : r.acts = (a : Multiset Fact) := by rfl) (hc : r.concs = (c : Multiset Fact) := by rfl)
    (hr : r ∈ thy.protocol := by first | exact Theory.md_mem_allRules (MD.out_mem _) | exact Theory.md_mem_allRules (MD.inn_mem _) | exact Theory.md_mem_allRules (MD.pub_mem _) | exact Theory.mem_allRules_of_mem (by simp [thy])) : WRule :=
  ⟨r,p,a,c,hp,ha,hc,hr⟩

inductive WCmd where
  | fresh (n : String)
  | fire (r : WRule) (l : List (Var × Term))

def wLp (r : WRule) (l : List (Var × Term)) : List Fact := (r.p.filter (fun f => !f.symbol.persistent)).map (Fact.subst (Subst.ofList l))

def wNext (s : List Fact) : WCmd → List Fact
  | .fresh n => s ++ [frFact (.const (.fresh n))]
  | .fire r l => s.diff (wLp r l) ++ r.c.map (Fact.subst (Subst.ofList l))

def wNs (ns : List Term) : WCmd → List Term
  | .fresh n => .const (.fresh n) :: ns
  | .fire _ _ => ns

def wActs : WCmd → List Fact
  | .fresh _ => []
  | .fire r l => r.a.map (Fact.subst (Subst.ofList l))

def wSorted : Term → Bool
  | .app f ts => decide (f ∈ msSymbols) && (f.arity == ts.length) && (ts.map (fun t => (t.sort ≼ .msg) && wSorted t)).all id
  | _ => true

def wStepCheck (s : List Fact) (ns : List Term) : WCmd → Bool
  | .fresh n => !(ns.contains (.const (.fresh n)))
  | .fire r l =>
    l.all (fun p => p.2.isGround && wSorted p.2 && (p.2.sort ≼ p.1.sort)) &&
    decide ((s : Multiset Fact) = (wLp r l : Multiset Fact) + (s.diff (wLp r l) : Multiset Fact)) &&
    (r.p.all (fun p => !p.symbol.persistent || s.contains (p.subst (Subst.ofList l)))) &&
    (r.c.all (fun f => f.symbol.name != "Fr"))

def wChecks (s : List Fact) (ns : List Term) : List WCmd → Bool
  | [] => true
  | c :: cs => wStepCheck s ns c && wChecks (wNext s c) (wNs ns c) cs

def wState (s : List Fact) (cs : List WCmd) := cs.foldl wNext s

def wNames (ns : List Term) (cs : List WCmd) := cs.foldl wNs ns

def wF (n : String) : Term := .const (.fresh n)
def wP (n : String) : Term := .const (.pub n)
def wBin (f : String) (a b : Term) : Term := .app ⟨f, 2⟩ [a,b]
def wPair := wBin "pair"
def wKdf := wBin "KDF"
def wEnc := wBin "senc"
def wBind (fs : List (String × String)) (ms : List (String × Term)) : List (Var × Term) :=
  fs.map (fun (v,n) => (⟨v,.fresh⟩, wF n)) ++ ms.map (fun (v,t) => (⟨v,.msg⟩,t))
def wMDOut (t : Term) : WCmd := .fire (wRule MD.out _ _ _) (wBind [] [("x.0",t)])
def wMDIn (t : Term) : WCmd := .fire (wRule MD.inn _ _ _) (wBind [] [("x.0",t)])
def wMDPub (n : String) : WCmd := .fire (wRule MD.pub _ _ _) [(⟨"x.0",.pub⟩,wP n)]
def wMDFn2 (f : String) (a b : Term) (h : (⟨f, 2⟩ : FunctionSymbol) ∈ thy.sig.symbols := by simp [thy]) : WCmd :=
  .fire (wRule (MD.fn ⟨f,2⟩) _ _ _ (hr := Theory.md_mem_allRules (MD.fn_mem h))) (wBind [] [("x.0",a),("x.1",b)])
def wSend (cid : String) (a b m : Term) : WCmd := .fire (wRule rule_send_secure _ _ _) (wBind [("cid",cid)] [("A",a),("B",b),("m",m)])
def wRecv (cid : String) (a b m : Term) : WCmd := .fire (wRule rule_receive_secure _ _ _) (wBind [("cid",cid)] [("A",a),("B",b),("m",m)])

def wC := wF "cn"
def wS := wF "source"
def wT := wF "target"
def wX := wKdf (wF "seaf") (wF "supi")
def wG := wKdf wX (wP "MAX_NAS_COUNT")
def wH := wKdf wX (wKdf wX wG)
def wY := wKdf wH wT
def wCount := wBin "union" (wP "0") (wP "1")
def wNasc := wPair (wP "NASC") (wP "0")
def wSourceTag := wPair (wP "SRAN") wS
def wTargetTag := wPair (wP "TRAN") wT
def wReqS := wPair (wP "ho_req") (wPair wT (wPair wSourceTag (wF "pduS")))
def wReqT := wPair (wP "ho_req") (wPair wH (wPair wCount (wPair wNasc (wPair wSourceTag (wF "pduS")))))
def wAck := wPair (wP "ho_req_ack") (wPair wCount (wPair wNasc (wPair wTargetTag (wF "pduS"))))
def wCommand := wPair (wP "ho_cmd") (wPair wCount (wPair wNasc (wPair wTargetTag (wF "pduS"))))
def wUECmd := wEnc (wPair (wP "ho_cmd") (wPair wCount (wPair wNasc wTargetTag))) wG
def wConfirm := wEnc (wP "handover_confirm") wY
def wMRU := wPair (wP "MRU") (wF "guti")
def wAccept := wEnc (wP "registration_accept") wX
def wComplete := wEnc (wP "registration_complete") wX
def wUp := wP "uplink_ran_status_transfer"
def wDown := wP "downlink_ran_status_transfer"
def wNotify := wP "handover_notify"
def wIAI := wP "rrc_inactive_assistance_information"
def wRelCmd := wP "ue_context_release_command"
def wRelDone := wP "ue_context_release_complete"
def wSetup : List WCmd := [
  .fresh "cn", .fire (wRule rule_init_CN _ _ _) (wBind [("CN_ID","cn")] []),
  .fresh "sk", .fresh "hn", .fire (wRule rule_init_HN _ _ _) (wBind [("sk_HN","sk"),("HN_ID","hn")] []),
  .fresh "source", .fire (wRule rule_init_RAN _ _ _) (wBind [("RAN_ID","source")] []),
  .fresh "target", .fire (wRule rule_init_RAN _ _ _) (wBind [("RAN_ID","target")] []),
  .fresh "supi", .fresh "pei", .fire (wRule rule_create_UE _ _ _) (wBind [("SUPI","supi"),("PEI","pei"),("CN_ID","cn")] []),
  .fresh "seaf", .fresh "guti", .fresh "pduS",
  .fire (wRule rule_init_UE _ _ _) (wBind [("SUPI","supi"),("PEI","pei"),("CN_ID","cn"),("HN_ID","hn"),("sk_HN","sk"),("SRAN_ID","source"),("TRAN_ID","target"),("K_SEAF","seaf"),("GUTI_5G","guti"),("PDU_SESSION_ID","pduS")] []),
  .fresh "cidS", .fire (wRule rule_connect_networks_N2 _ _ _) (wBind [("RAN_ID","source"),("CN_ID","cn"),("cid_N2","cidS")] []),
  .fresh "cidT", .fire (wRule rule_connect_networks_N2 _ _ _) (wBind [("RAN_ID","target"),("CN_ID","cn"),("cid_N2","cidT")] []),
  wMDPub "0", wMDPub "1", wMDFn2 "union" (wP "0") (wP "1")]

def wPrep : List WCmd := [
  .fire (wRule rule_sran_snd_ho_req _ _ _) (wBind [("SRAN_ID","source"),("TRAN_ID","target"),("CN_ID","cn"),("cid_N2","cidS"),("PDU_SESSION_ID","pduS")] [("K_gNB",wG)]),
  wSend "cidS" wS wC wReqS, wRecv "cidS" wS wC wReqS,
  .fresh "pduT", wMDIn (wP "0"),
  .fire (wRule rule_cn_fwd_ho_req_hkd_old_kamf _ _ _) (wBind [("CN_ID","cn"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID_SRAN","pduS"),("PDU_SESSION_ID_TRAN","pduT"),("HN_ID","hn"),("cid_N2_SRAN","cidS"),("cid_N2_TRAN","cidT"),("SUPI","supi")] [("K_AMF",wX),("NH",wKdf wX wG),("NCC",wP "0")]),
  wSend "cidT" wC wT wReqT, wRecv "cidT" wC wT wReqT,
  wMDIn (wP "0"), wMDIn wCount,
  .fire (wRule rule_tran_rcv_ho_req_snd_ack _ _ _) (wBind [("PDU_SESSION_ID","pduS"),("CN_ID","cn"),("SUPI","supi"),("SRAN_ID","source"),("TRAN_ID","target"),("cid_N2","cidT")] [("NH",wH),("NCC",wCount),("K_AMF_change_flag",wP "0"),("S2TTC",wSourceTag)]),
  wSend "cidT" wT wC wAck, wRecv "cidT" wT wC wAck,
  .fire (wRule rule_cn_rcv_ho_req_ack _ _ _) (wBind [("CN_ID","cn"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID_SRAN","pduS"),("PDU_SESSION_ID_TRAN","pduT"),("HN_ID","hn"),("cid_N2","cidT")] [("K_AMF",wX),("K_gNB_star",wY),("NASC",wNasc),("NH",wH),("NCC",wCount),("T2STC",wTargetTag)]),
  wMDIn (wP "0"), wMDIn wCount,
  .fire (wRule rule_cn_snd_ho_cmd _ _ _) (wBind [("CN_ID","cn"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID_SRAN","pduS"),("PDU_SESSION_ID_TRAN","pduT"),("HN_ID","hn"),("cid_N2","cidS"),("SUPI","supi")] [("K_AMF",wX),("K_gNB_star",wY),("K_AMF_change_flag",wP "0"),("NH",wH),("NCC",wCount)]),
  wSend "cidS" wC wS wCommand, wRecv "cidS" wC wS wCommand,
  wMDIn (wP "0"), wMDIn wCount,
  .fire (wRule rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer _ _ _) (wBind [("CN_ID","cn"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID","pduS"),("cid_N2","cidS")] [("K_gNB",wG),("K_AMF_change_flag",wP "0"),("NCC",wCount),("T2STC",wTargetTag)])]

def wFinish : List WCmd := [
  wMDOut wUECmd, wMDIn wUECmd,
  .fire (wRule rule_ue_rcv_ho_cmd_old_kamf _ _ _) (wBind [("SUPI","supi"),("PEI","pei"),("GUTI_5G","guti"),("K_SEAF_initial","seaf"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("CN_ID","cn"),("HN_ID","hn")] [("K_AMF",wX),("K_gNB",wG),("NH",wG),("NCC",wP "0")]),
  wSend "cidS" wS wC wUp, wRecv "cidS" wS wC wUp,
  .fire (wRule rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer _ _ _) (wBind [("CN_ID","cn"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID_SRAN","pduS"),("PDU_SESSION_ID_TRAN","pduT"),("HN_ID","hn"),("cid_N2_SRAN","cidS"),("cid_N2_TRAN","cidT")] [("K_AMF",wX),("K_gNB_star",wY),("NH",wH),("NCC",wCount)]),
  wSend "cidT" wC wT wDown, wRecv "cidT" wC wT wDown,
  .fire (wRule rule_ue_snd_ho_confirm _ _ _) (wBind [("SUPI","supi"),("GUTI_5G","guti"),("K_SEAF_initial","seaf"),("K_SEAF","seaf"),("TRAN_ID","target"),("CN_ID","cn"),("HN_ID","hn")] [("K_AMF",wX),("K_gNB_star",wY),("NH",wH),("NCC",wCount)]),
  wMDOut wConfirm, wMDIn wConfirm,
  .fire (wRule rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify _ _ _) (wBind [("TRAN_ID","target"),("SRAN_ID","source"),("PDU_SESSION_ID","pduS"),("cid_N2","cidT"),("CN_ID","cn"),("SUPI","supi")] [("K_gNB_star",wY)]),
  wSend "cidT" wT wC wNotify, wRecv "cidT" wT wC wNotify,
  .fire (wRule rule_cn_rcv_ho_notify _ _ _) (wBind [("CN_ID","cn"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID_SRAN","pduS"),("PDU_SESSION_ID_TRAN","pduT"),("HN_ID","hn"),("cid_N2","cidT")] [("K_AMF",wX),("K_gNB_star",wY),("NH",wH),("NCC",wCount)]),
  .fire (wRule rule_ue_snd_registration_req _ _ _) (wBind [("SUPI","supi"),("GUTI_5G","guti"),("K_SEAF_initial","seaf"),("K_SEAF","seaf"),("TRAN_ID","target"),("CN_ID","cn"),("HN_ID","hn")] [("K_AMF",wX),("K_gNB_star",wY),("NH",wH),("NCC",wCount)]),
  wMDOut (wEnc wMRU wY), wMDIn (wEnc wMRU wY),
  .fire (wRule rule_tran_fwd_registration_req _ _ _) (wBind [("TRAN_ID","target"),("SRAN_ID","source"),("cid_N2","cidT"),("CN_ID","cn")] [("K_gNB_star",wY),("GUTI_5G",wF "guti")]),
  wSend "cidT" wT wC wMRU, wRecv "cidT" wT wC wMRU,
  .fire (wRule rule_cn_rcv_registration_req_snd_registration_accept _ _ _) (wBind [("CN_ID","cn"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID_SRAN","pduS"),("PDU_SESSION_ID_TRAN","pduT"),("HN_ID","hn"),("cid_N2","cidT")] [("K_AMF",wX),("K_gNB_star",wY),("NH",wH),("NCC",wCount),("GUTI_5G",wF "guti")]),
  wMDOut wAccept, wMDIn wAccept,
  .fire (wRule rule_ue_rcv_registration_accept_snd_registration_complete_2 _ _ _) (wBind [("SUPI","supi"),("GUTI_5G","guti"),("K_SEAF_initial","seaf"),("K_SEAF","seaf"),("TRAN_ID","target"),("CN_ID","cn"),("HN_ID","hn")] [("K_AMF",wX),("K_gNB_star",wY),("NH",wH),("NCC",wCount)]),
  wMDOut wComplete, wMDIn wComplete,
  .fire (wRule rule_cn_rcv_registration_complete_snd_rrc_iai _ _ _) (wBind [("CN_ID","cn"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID_SRAN","pduS"),("PDU_SESSION_ID_TRAN","pduT"),("HN_ID","hn"),("cid_N2","cidT"),("SUPI","supi")] [("K_AMF",wX),("K_gNB_star",wY),("NH",wH),("NCC",wCount),("GUTI_5G",wF "guti")]),
  wSend "cidT" wC wT wIAI, wRecv "cidT" wC wT wIAI,
  .fire (wRule rule_tran_rcv_rrc_iai _ _ _) (wBind [("TRAN_ID","target"),("SRAN_ID","source"),("cid_N2","cidT"),("CN_ID","cn")] [("K_gNB_star",wY)]),
  .fire (wRule rule_cn_snd_ue_context_release_cmd _ _ _) (wBind [("CN_ID","cn"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID_SRAN","pduS"),("PDU_SESSION_ID_TRAN","pduT"),("HN_ID","hn"),("cid_N2","cidS")] [("K_AMF",wX),("K_gNB_star",wY),("NH",wH),("NCC",wCount),("GUTI_5G",wF "guti")]),
  wSend "cidS" wC wS wRelCmd, wRecv "cidS" wC wS wRelCmd,
  .fire (wRule rule_sran_rcv_ue_context_release_cmd_snd_complete _ _ _) (wBind [("CN_ID","cn"),("SRAN_ID","source"),("cid_N2","cidS")] [("K_gNB",wG)]),
  wSend "cidS" wS wC wRelDone, wRecv "cidS" wS wC wRelDone,
  .fire (wRule rule_cn_rcv_ue_context_release_complete _ _ _) (wBind [("CN_ID","cn"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID_SRAN","pduS"),("PDU_SESSION_ID_TRAN","pduT"),("HN_ID","hn"),("cid_N2","cidS"),("SUPI","supi")] [("K_AMF",wX),("K_gNB_star",wY),("NH",wH),("NCC",wCount),("GUTI_5G",wF "guti")])]

def wScript := wSetup ++ wPrep ++ wFinish
def wTrace := wScript.map wActs

def wPositions (name : String) (first : Option Term := none) : List Nat :=
  (wTrace.zipIdx).filterMap (fun (acts,i) => if acts.any (fun g => g.symbol.name == name && (match first with | none => true | some t => g.args.head? == some t)) then some i else none)

def wAtName (name : String) : List Term := (wTrace.flatten.filter (fun g => g.symbol.name == name)).flatMap Fact.args

theorem wSorted_ok : ∀ t : Term, wSorted t = true → t.wellSorted thy.sig := by
  intro t
  induction t using Term.rec (motive_2 := fun ts => ∀ t ∈ ts, wSorted t = true → t.wellSorted thy.sig) with
  | const c => simp
  | var v => simp
  | app f ts ih =>
    intro h
    simp only [wSorted, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    refine (Term.wellSorted_app _ _ _).2 ⟨(ms_sym f).1 h.1.1, h.1.2, ?_⟩
    intro t ht
    have ht' := List.all_eq_true.1 h.2 _ (List.mem_map_of_mem ht)
    simp only [id, Bool.and_eq_true] at ht'
    exact ⟨ht'.1, ih t ht ht'.2⟩
  | nil => rename_i t h _; cases h
  | cons t ts ih ihs =>
    rename_i a ha hw
    rcases List.mem_cons.1 ha with rfl | h
    · exact ih hw
    · exact ihs _ h hw

inductive WVal where
  | atom : Const → WVal
  | pair : WVal → WVal → WVal

def wModelFn : String → List WVal → WVal
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] => a
  | "snd", [.pair _ b] => b
  | "aenc", [a,_] | "senc", [a,_] | "sdec", [a,_] | "adec", [a,_] => a
  | _, _ => .atom (.pub "")
def wModel : Model := ⟨WVal, WVal.atom, fun f => wModelFn f.name⟩
def wRows (name : String) : List (Nat × List Term) :=
  wTrace.zipIdx.flatMap (fun (acts,i) => (acts.filter (fun g => g.symbol.name == name)).map (fun g => (i,g.args)))

theorem w_step : ∀ (s : List Fact) (tr : List (List Fact)) (ns : List Term) (c : WCmd), Run thy.equations thy.sig thy.protocol s tr ns → wStepCheck s ns c = true → Run thy.equations thy.sig thy.protocol (wNext s c) (tr ++ [wActs c]) (wNs ns c) := by
  intro s tr ns c run h
  cases c with
  | fresh n =>
    apply Run.freshValue n run
    unfold wStepCheck at h
    simpa [List.contains_iff_mem] using h
  | fire r l =>
    simp only [wStepCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hv,hl⟩,hp⟩,hc⟩
    refine Run.step_exact r.r (Subst.ofList l) (s.diff (wLp r l)) run r.hr (Subst.valuation_ofList l ?_) ?_ ?_ ?_ ?_ ?_
    · intro p hm
      have := List.all_eq_true.1 hv p hm
      simp only [Bool.and_eq_true] at this
      exact ⟨this.1.1, wSorted_ok _ this.1.2, this.2⟩
    · simpa only [wLp, lfacts, r.hp, Multiset.filter_coe, Multiset.map_coe, Bool.decide_coe] using hl
    · intro p hm hpers
      rw [r.hp, Multiset.mem_coe] at hm
      simpa [hpers, List.contains_iff_mem] using List.all_eq_true.1 hp p hm
    · rw [r.ha, Multiset.map_coe]; rfl
    · rw [r.hc, Multiset.map_coe, Multiset.coe_add]; rfl
    · intro f hf
      rw [r.hc, Multiset.mem_coe] at hf
      simpa using List.all_eq_true.1 hc f hf

theorem w_model : wModel.Satisfies thy.equations := by
  intro e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem w_const_eq : ∀ {a b : Const}, EqE thy.equations thy.sig (.const a) (.const b) → a = b := by
  intro a b h
  have he := Model.eval_sound w_model (fun _ => WVal.atom (.pub "")) h
  exact WVal.atom.inj he

theorem w_row : ∀ {i as g}, wTrace[i]? = some as → g ∈ as → (i,g.args) ∈ wRows g.symbol.name := by
  intro i acts g hi hg
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  apply List.mem_flatMap.2
  refine ⟨(wTrace[i],i), ?_, ?_⟩
  · apply List.mem_iff_getElem.2
    refine ⟨i, by simpa, ?_⟩
    simp [List.getElem_zipIdx]
  · exact List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simp⟩, rfl⟩

noncomputable def wSortedFast : Term → Bool := Term.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
  (fun _ => true) (fun _ => true) (fun f ts ih => decide (f ∈ msSymbols) && (f.arity == ts.length) && ih)
  true (fun t _ ih ihs => ((t.sort ≼ .msg) && ih) && ihs)

noncomputable def wSortedList : List Term → Bool := Term.rec_1 (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
  (fun _ => true) (fun _ => true) (fun f ts ih => decide (f ∈ msSymbols) && (f.arity == ts.length) && ih)
  true (fun t _ ih ihs => ((t.sort ≼ .msg) && ih) && ihs)

noncomputable def wStepFast (s : List Fact) (ns : List Term) : WCmd → Bool
  | .fresh n => !(ns.contains (.const (.fresh n)))
  | .fire r l =>
    l.all (fun p => p.2.isGround && wSortedFast p.2 && (p.2.sort ≼ p.1.sort)) &&
    s.isPerm (wLp r l ++ s.diff (wLp r l)) &&
    (r.p.all (fun p => !p.symbol.persistent || s.contains (p.subst (Subst.ofList l)))) &&
    (r.c.all (fun f => f.symbol.name != "Fr"))
noncomputable def wChecksFast (s : List Fact) (ns : List Term) : List WCmd → Bool
  | [] => true
  | c :: cs => wStepFast s ns c && wChecksFast (wNext s c) (wNs ns c) cs

theorem w_sort_fast : ∀ t : Term, wSortedFast t = wSorted t := by
  intro t
  induction t using Term.rec (motive_2 := fun ts => wSortedList ts = (ts.map (fun t => (t.sort ≼ .msg) && wSorted t)).all id) with
  | const c => simp [wSorted, wSortedFast]
  | var v => simp [wSorted, wSortedFast]
  | app f ts ih =>
    rw [wSorted]
    change (_ && _ && wSortedList ts) = (_ && _ && _)
    rw [ih]
  | nil => rfl
  | cons t ts ih hs =>
    change (((t.sort ≼ .msg) && wSortedFast t) && wSortedList ts) = (((t.sort ≼ .msg) && wSorted t) && (ts.map _).all id)
    rw [ih, hs]

def wFact (name : String) (args : List Term) : Fact := ⟨⟨name,false,args.length⟩,args⟩
def wIx (name : String) : List Nat := (wRows name).map Prod.fst
def wFT (name : String) : List (Option Term) := (wRows name).map (fun row => row.2.head?)
def wTime (n : Nat) : Dom thy.sig .temp := ⟨tp ((n : Rat) + 1), ⟨_,rfl⟩, by simp [tp]⟩
def wDom (t : Term) (hg : t.isGround = true := by rfl) (hs : (t.sort ≼ .msg) = true := by rfl) (hw : t.wellSorted thy.sig := by simp [thy, Term.wellSorted, wBin, wKdf, wX, wY, wH, wG, wT, wS, wF, wP]) : Dom thy.sig .msg := ⟨t,⟨hs,hg⟩,hw⟩

theorem w_sat_row : ∀ {f i θ}, (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → ∃ (n : Nat) (args : List Term), θ.time i = (n : Rat) + 1 ∧ (n,args) ∈ wRows f.symbol.name ∧ List.Forall₂ (EqE thy.equations thy.sig) (f.args.map (Term.subst θ.1)) args := by
  intro f i θ h
  obtain ⟨n,ht,acts,ha,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
  refine ⟨n,g.args,Valuation.time_of_eq ht,?_,he.2⟩
  have hs : f.symbol = g.symbol := he.1
  rw [hs]
  exact w_row ha hg

theorem w_run : ∀ (cs : List WCmd) (s : List Fact) (tr : List (List Fact)) (ns : List Term), Run thy.equations thy.sig thy.protocol s tr ns → wChecksFast s ns cs = true → Run thy.equations thy.sig thy.protocol (wState s cs) (tr ++ cs.map wActs) (wNames ns cs) := by
  intro cs
  induction cs with
  | nil =>
    intro s tr ns h _
    simpa [wState,wNames] using h
  | cons c cs ih =>
    intro s tr ns h hc
    simp only [wChecksFast, Bool.and_eq_true] at hc
    obtain ⟨hf,ht⟩ := hc
    have hs : wStepCheck s ns c = true := by
      cases c with
      | fresh n => exact hf
      | fire r l =>
        simp only [wStepFast, w_sort_fast, Bool.and_eq_true, List.isPerm_iff] at hf
        simp only [wStepCheck, Bool.and_eq_true, decide_eq_true_eq, Multiset.coe_add, Multiset.coe_eq_coe]
        exact hf
    simpa only [wState, wNames, List.foldl_cons, List.map_cons, List.append_assoc, List.singleton_append] using
      ih _ _ _ (w_step s tr ns c h hs) ht

def wHeadDiff (a b : List Term) : Bool :=
  match a,b with
  | .const x :: _, .const y :: _ => x != y
  | _,_ => false

def wDisjoint (a b : String) : Bool :=
  (wRows a).all (fun p => (wRows b).all (fun q => wHeadDiff p.2 q.2))
def wFirstOnce (a : String) : Bool :=
  (wRows a).all (fun p => (wRows a).all (fun q => p.1 == q.1 || wHeadDiff p.2 q.2))

theorem w_sat_ix : ∀ {f i θ}, (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → ∃ n : Nat, n ∈ wIx f.symbol.name ∧ θ.time i = (n : Rat) + 1 := by
  intro f i θ h
  obtain ⟨n,args,ht,hm,_⟩ := w_sat_row h
  exact ⟨n,List.mem_map.2 ⟨(n,args),hm,rfl⟩,ht⟩

theorem w_sat_here : ∀ (n : Nat) (g : Fact) {f i θ}, θ.1 ⟨i,.temp⟩ = tp ((n : Rat) + 1) → f.subst θ.1 = g → g ∈ (wTrace[n]?).getD [] → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ := by
  intro n g f i θ ht hf hg
  apply (Formula.sat_act _ _ _ _ _ _).2
  cases ha : wTrace[n]? with
  | none => simp [ha] at hg
  | some acts => exact ⟨n,ht,acts,ha,g,by simpa [ha] using hg,Fact.EqE.of_eq hf⟩

def wTagged (name : String) (c : Const) : List Nat :=
  (wRows name).filterMap (fun p => if p.2.head? == some (.const c) then some p.1 else none)
def wConstHeads (name : String) : Bool := (wRows name).all (fun p => match p.2 with | .const _ :: _ => true | _ => false)

theorem w_trace_run : Run thy.equations thy.sig thy.protocol (wState [] wScript) wTrace (wNames [] wScript) := by
  have h : wChecksFast [] [] wScript = true := by rfl
  exact w_run wScript [] [] [] .nil h

theorem w_sat_tag : ∀ {a c ts i θ}, wConstHeads a = true → (Formula.act (wFact a (.const c :: ts)) i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → ∃ n : Nat, n ∈ wTagged a c ∧ θ.time i = (n : Rat) + 1 := by
  intro a c ts i θ hh h
  obtain ⟨n,args,ht,hm,he⟩ := w_sat_row h
  change (n,args) ∈ wRows a at hm
  have hh' := List.all_eq_true.1 hh _ hm
  refine ⟨n,List.mem_filterMap.2 ⟨(n,args),hm,?_⟩,ht⟩
  cases args with
  | nil => cases hh'
  | cons t ts' =>
    cases t with
    | var v => cases hh'
    | app f us => cases hh'
    | const d =>
      change List.Forall₂ (EqE thy.equations thy.sig) (.const c :: ts.map (Term.subst θ.1)) (.const d :: ts') at he
      have hcd := w_const_eq ((Forall2.cons_iff _).1 he).1
      subst d
      simp

theorem w_head_conflict : ∀ {t ts us a b}, wHeadDiff a b = true → List.Forall₂ (EqE thy.equations thy.sig) (t :: ts) a → List.Forall₂ (EqE thy.equations thy.sig) (t :: us) b → False := by
  intro t ts us a b hd h1 h2
  cases a with
  | nil => simp [wHeadDiff] at hd
  | cons a as =>
    cases b with
    | nil => simp [wHeadDiff] at hd
    | cons b bs =>
      cases a <;> cases b <;> simp [wHeadDiff] at hd
      exact hd (w_const_eq (EqE.trans ((Forall2.cons_iff _).1 h1).1.symm ((Forall2.cons_iff _).1 h2).1))

theorem w_no_common : ∀ {a b i j θ t ts us}, wDisjoint a b = true → (Formula.act (wFact a (t :: ts)) i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → (Formula.act (wFact b (t :: us)) j).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → False := by
  intro a b i j θ t ts us h h1 h2
  obtain ⟨n,ps,_,hp,he1⟩ := w_sat_row h1
  obtain ⟨m,qs,_,hq,he2⟩ := w_sat_row h2
  exact w_head_conflict (List.all_eq_true.1 (List.all_eq_true.1 h (n,ps) hp) (m,qs) hq) he1 he2

theorem w_at_single : ∀ {f i θ n}, wIx f.symbol.name = [n] → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → θ.time i = (n : Rat) + 1 := by
  intro f i θ n hn h
  obtain ⟨k,hk,ht⟩ := w_sat_ix h
  rw [hn, List.mem_singleton] at hk
  simpa only [hk] using ht

theorem w_once : ∀ {a i j θ t ts us}, wFirstOnce a = true → (Formula.act (wFact a (t :: ts)) i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → (Formula.act (wFact a (t :: us)) j).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → θ.time i = θ.time j := by
  intro a i j θ t ts us h h1 h2
  obtain ⟨n,ps,ht,hp,he1⟩ := w_sat_row h1
  obtain ⟨m,qs,hu,hq,he2⟩ := w_sat_row h2
  have hv := List.all_eq_true.1 (List.all_eq_true.1 h (n,ps) hp) (m,qs) hq
  simp only [Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with rfl | hd
  · exact ht.trans hu.symm
  · exact (w_head_conflict hd he1 he2).elim

theorem w_absent : ∀ {f i θ}, wIx f.symbol.name = [] → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → False := by
  intro f i θ hn h
  obtain ⟨k,hk,_⟩ := w_sat_ix h
  rw [hn] at hk
  exact List.not_mem_nil hk

theorem w_at_two : ∀ {f i θ k l}, wIx f.symbol.name = [k,l] → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → θ.time i = (k : Rat) + 1 ∨ θ.time i = (l : Rat) + 1 := by
  intro f i θ k l hw h
  obtain ⟨n,hm,ht⟩ := w_sat_ix h
  rw [hw] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact Or.inl ht
  · exact Or.inr ht

theorem w_at_tag : ∀ {a c ts i θ n}, wConstHeads a = true → wTagged a c = [n] → (Formula.act (wFact a (.const c :: ts)) i).sat thy.equations thy.sig (Trace.ofLists wTrace) θ → θ.time i = (n : Rat) + 1 := by
  intro a c ts i θ n hc ht h
  obtain ⟨k,hk,hw⟩ := w_sat_tag hc h
  rw [ht, List.mem_singleton] at hk
  simpa only [hk] using hw

theorem w_restrictions : thy.Admissible (Trace.ofLists wTrace) := by
  intro φ hφ θ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [restriction_OnlyOnce, Formula.sat.eq_4, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_11]
    intro p q i j h
    exact w_once (a := "OnlyOnce") (t := .var ⟨"p",.msg⟩) (ts := [.var ⟨"q",.msg⟩]) (us := [.var ⟨"q",.msg⟩]) (by rfl) h.1 h.2
  all_goals
    simp only [restriction_GUTInotSEAF, restriction_GUTInotSUPI, restriction_GUTInotSKHN, restriction_SEAFnotSUPI, restriction_SEAFnotHN, restriction_CIDnotSUPI, restriction_PDUnotSUPI, restriction_SKHNnotSUPI, Formula.sat.eq_4, Formula.sat.eq_7, Formula.sat.eq_9]
    intro p i j h
    refine w_no_common (t := .var ⟨"p",.msg⟩) (ts := []) (us := []) ?_ h.1 h.2
    rfl

def wiReq (tag : String) := wEnc (wPair (wP "identity_request") (wP tag)) wX
def wiRsp (data : Term) := wEnc (wPair (wP "identity_response") data) wX
def wiPk := Term.app ⟨"pk",1⟩ [wF "sk"]
def wiSuci := wBin "aenc" (wPair (wF "supi") (wF "random")) wiPk
def wiU : List (String × String) := [("SUPI","supi"),("GUTI_5G","guti"),("K_SEAF_initial","seaf"),("K_SEAF","seaf"),("TRAN_ID","target"),("CN_ID","cn"),("HN_ID","hn")]
def wiC : List (String × String) := [("CN_ID","cn"),("K_SEAF","seaf"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID_SRAN","pduS"),("PDU_SESSION_ID_TRAN","pduT"),("HN_ID","hn")]
def wiKeys : List (String × Term) := [("K_AMF",wX),("K_gNB_star",wY),("NH",wH),("NCC",wCount)]
def wiCM := wiKeys ++ [("GUTI_5G",wF "guti")]
def wiIdentity : List WCmd := [
  .fire (wRule rule_cn_snd_identity_req_suci _ _ _) (wBind (wiC ++ [("cid_N2","cidT")]) wiCM),
  wMDOut (wiReq "suci"), wMDIn (wiReq "suci"), .fresh "random",
  .fire (wRule rule_ue_rcv_identity_req_suci_snd_rsp _ _ _) (wBind (wiU ++ [("sk_HN","sk"),("R","random")]) (wiKeys ++ [("pk_HN",wiPk)])),
  wMDOut (wiRsp (wPair wiSuci (wF "hn"))), wMDIn (wiRsp (wPair wiSuci (wF "hn"))),
  .fire (wRule rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei _ _ _) (wBind wiC (wiCM ++ [("conc_supi",wiSuci)])),
  wMDOut (wiReq "pei"), wMDIn (wiReq "pei"),
  .fire (wRule rule_ue_rcv_identity_req_pei_snd_rsp _ _ _) (wBind (wiU ++ [("PEI","pei")]) wiKeys),
  wMDOut (wiRsp (wF "pei")), wMDIn (wiRsp (wF "pei")),
  .fire (wRule rule_cn_rcv_identity_rsp_pei_snd_registration_accept _ _ _) (wBind wiC (wiCM ++ [("PEI",wF "pei")])),
  wMDOut wAccept, wMDIn wAccept,
  .fire (wRule rule_ue_rcv_registration_accept_snd_registration_complete_1 _ _ _) (wBind wiU wiKeys)]
def wiScript := wSetup ++ wPrep ++ wFinish.take 21 ++ wiIdentity ++ wFinish.drop 25
def wiTrace := wiScript.map wActs

def wxRows (tr : List (List Fact)) (name : String) : List (Nat × List Term) :=
  tr.zipIdx.flatMap (fun (acts,i) => (acts.filter (fun g => g.symbol.name == name)).map (fun g => (i,g.args)))
def wxIx (tr : List (List Fact)) (name : String) := (wxRows tr name).map Prod.fst
def wxDisjoint (tr : List (List Fact)) (a b : String) : Bool :=
  (wxRows tr a).all (fun p => (wxRows tr b).all (fun q => wHeadDiff p.2 q.2))
def wxFirstOnce (tr : List (List Fact)) (a : String) : Bool :=
  (wxRows tr a).all (fun p => (wxRows tr a).all (fun q => p.1 == q.1 || wHeadDiff p.2 q.2))
def wxTagged (tr : List (List Fact)) (name : String) (c : Const) : List Nat :=
  (wxRows tr name).filterMap (fun p => if p.2.head? == some (.const c) then some p.1 else none)
def wxConstHeads (tr : List (List Fact)) (name : String) : Bool := (wxRows tr name).all (fun p => match p.2 with | .const _ :: _ => true | _ => false)
abbrev wxSat (tr : List (List Fact)) (f : Fact) (i : String) (θ : Valuation thy.sig) : Prop :=
  (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists tr) θ

theorem wx_sat_here : ∀ {tr} (n : Nat) (g : Fact) {f i θ}, θ.1 ⟨i,.temp⟩ = tp ((n : Rat) + 1) → f.subst θ.1 = g → g ∈ (tr[n]?).getD [] → wxSat tr f i θ := by
    intro tr n g f i θ ht hf hg
    apply (Formula.sat_act _ _ _ _ _ _).2
    cases ha : tr[n]? with
    | none => simp [ha] at hg
    | some acts => exact ⟨n,ht,acts,ha,g,by simpa [ha] using hg,Fact.EqE.of_eq hf⟩

theorem wx_sat_row : ∀ {tr f i θ}, wxSat tr f i θ → ∃ (n : Nat) (args : List Term), θ.time i = (n : Rat) + 1 ∧ (n,args) ∈ wxRows tr f.symbol.name ∧ List.Forall₂ (EqE thy.equations thy.sig) (f.args.map (Term.subst θ.1)) args := by
    intro tr f i θ h
    obtain ⟨n,ht,acts,ha,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
    refine ⟨n,g.args,Valuation.time_of_eq ht,?_,he.2⟩
    have hs : f.symbol = g.symbol := he.1
    rw [hs]
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    apply List.mem_flatMap.2
    refine ⟨(tr[n],n), ?_, ?_⟩
    · apply List.mem_iff_getElem.2
      refine ⟨n, by simpa, ?_⟩
      simp [List.getElem_zipIdx]
    · exact List.mem_map.2 ⟨g, List.mem_filter.2 ⟨hg, by simp⟩, rfl⟩

theorem wx_at : ∀ {tr f i θ ns}, wxIx tr f.symbol.name = ns → wxSat tr f i θ → ∃ n ∈ ns, θ.time i = (n : Rat) + 1 := by
    intro tr f i θ ns hns h
    obtain ⟨n,args,ht,hm,_⟩ := wx_sat_row h
    exact ⟨n,hns ▸ List.mem_map.2 ⟨(n,args),hm,rfl⟩,ht⟩

theorem wx_at_tag : ∀ {tr a c ts i θ n}, wxConstHeads tr a = true → wxTagged tr a c = [n] → wxSat tr (wFact a (.const c :: ts)) i θ → θ.time i = (n : Rat) + 1 := by
    intro tr a c ts i θ k hh hk h
    obtain ⟨n,args,ht,hm,he⟩ := wx_sat_row h
    change (n,args) ∈ wxRows tr a at hm
    have hh' := List.all_eq_true.1 hh _ hm
    have hn : n ∈ wxTagged tr a c := by
      refine List.mem_filterMap.2 ⟨(n,args),hm,?_⟩
      cases args with
      | nil => cases hh'
      | cons t ts' =>
        cases t with
        | var v => cases hh'
        | app f us => cases hh'
        | const d =>
          change List.Forall₂ (EqE thy.equations thy.sig) (.const c :: ts.map (Term.subst θ.1)) (.const d :: ts') at he
          have hcd := w_const_eq ((Forall2.cons_iff _).1 he).1
          subst d
          simp
    rw [hk, List.mem_singleton] at hn
    simpa only [hn] using ht

theorem wx_no_common : ∀ {tr a b i j θ t ts us}, wxDisjoint tr a b = true → wxSat tr (wFact a (t :: ts)) i θ → wxSat tr (wFact b (t :: us)) j θ → False := by
    intro tr a b i j θ t ts us h h1 h2
    obtain ⟨n,ps,_,hp,he1⟩ := wx_sat_row h1
    obtain ⟨m,qs,_,hq,he2⟩ := wx_sat_row h2
    exact w_head_conflict (List.all_eq_true.1 (List.all_eq_true.1 h (n,ps) hp) (m,qs) hq) he1 he2

theorem wx_once : ∀ {tr a i j θ t ts us}, wxFirstOnce tr a = true → wxSat tr (wFact a (t :: ts)) i θ → wxSat tr (wFact a (t :: us)) j θ → θ.time i = θ.time j := by
    intro tr a i j θ t ts us h h1 h2
    obtain ⟨n,ps,ht,hp,he1⟩ := wx_sat_row h1
    obtain ⟨m,qs,hu,hq,he2⟩ := wx_sat_row h2
    have hv := List.all_eq_true.1 (List.all_eq_true.1 h (n,ps) hp) (m,qs) hq
    simp only [Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with rfl | hd
    · exact ht.trans hu.symm
    · exact (w_head_conflict hd he1 he2).elim

theorem wi_run : Run thy.equations thy.sig thy.protocol (wState [] wiScript) wiTrace (wNames [] wiScript) := by
    set_option maxRecDepth 6000 in
    set_option maxHeartbeats 4000000 in
    have h : wChecksFast [] [] wiScript = true := by rfl
    exact w_run wiScript [] [] [] .nil h

theorem wx_at_two : ∀ {tr f i θ k l}, wxIx tr f.symbol.name = [k,l] → wxSat tr f i θ → θ.time i = (k : Rat) + 1 ∨ θ.time i = (l : Rat) + 1 := by
    intro tr f i θ k l hw h
    obtain ⟨n,hm,ht⟩ := wx_at hw h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact Or.inl ht
    · exact Or.inr ht

theorem wx_at_single : ∀ {tr f i θ n}, wxIx tr f.symbol.name = [n] → wxSat tr f i θ → θ.time i = (n : Rat) + 1 := by
    intro tr f i θ n hn h
    obtain ⟨k,hk,ht⟩ := wx_at hn h
    rw [List.mem_singleton] at hk
    simpa only [hk] using ht

theorem wi_restrictions : thy.Admissible (Trace.ofLists wiTrace) := by
    intro φ hφ θ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [restriction_OnlyOnce, Formula.sat.eq_4, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_11]
      intro p q i j h
      exact wx_once (a := "OnlyOnce") (t := .var ⟨"p",.msg⟩) (ts := [.var ⟨"q",.msg⟩]) (us := [.var ⟨"q",.msg⟩]) (by rfl) h.1 h.2
    all_goals
      simp only [restriction_GUTInotSEAF, restriction_GUTInotSUPI, restriction_GUTInotSKHN, restriction_SEAFnotSUPI, restriction_SEAFnotHN, restriction_CIDnotSUPI, restriction_PDUnotSUPI, restriction_SKHNnotSUPI, Formula.sat.eq_4, Formula.sat.eq_7, Formula.sat.eq_9]
      intro p i j h
      refine wx_no_common (t := .var ⟨"p",.msg⟩) (ts := []) (us := []) ?_ h.1 h.2
      rfl

theorem wx_absent : ∀ {tr f i θ}, wxIx tr f.symbol.name = [] → wxSat tr f i θ → False := by
    intro tr f i θ hn h
    obtain ⟨k,hk,_⟩ := wx_at hn h
    exact List.not_mem_nil hk

def wnX := wKdf wX (wP "0x01")
def wnBase := wKdf wnX (wP "MAX_NAS_COUNT")
def wnH := wKdf wnX wnBase
def wnY := wKdf wnBase wT
def wnCount := wP "0"
def wnFlag := wP "1"
def wnNasc := wPair (wP "NASC") wnFlag
def wnReqT := wPair (wP "ho_req") (wPair wnBase (wPair wnCount (wPair wnNasc (wPair wSourceTag (wF "pduS")))))
def wnAck := wPair (wP "ho_req_ack") (wPair wnCount (wPair wnNasc (wPair wTargetTag (wF "pduS"))))
def wnCommand := wPair (wP "ho_cmd") (wPair wnCount (wPair wnNasc (wPair wTargetTag (wF "pduS"))))
def wnUECmd := wEnc (wPair (wP "ho_cmd") (wPair wnCount (wPair wnNasc wTargetTag))) wG
def wnPrep : List WCmd := wPrep.take 5 ++ [
  .fire (wRule rule_cn_fwd_ho_req_hkd_new_kamf _ _ _) (wBind (wiC ++ [("cid_N2_SRAN","cidS"),("cid_N2_TRAN","cidT"),("SUPI","supi"),("PEI","pei")]) [("K_AMF",wX),("NH",wKdf wX wG),("NCC",wP "0")]),
  wSend "cidT" wC wT wnReqT, wRecv "cidT" wC wT wnReqT,
  wMDIn wnFlag, wMDIn wnCount,
  .fire (wRule rule_tran_rcv_ho_req_snd_ack _ _ _) (wBind [("PDU_SESSION_ID","pduS"),("CN_ID","cn"),("SUPI","supi"),("SRAN_ID","source"),("TRAN_ID","target"),("cid_N2","cidT")] [("NH",wnBase),("NCC",wnCount),("K_AMF_change_flag",wnFlag),("S2TTC",wSourceTag)]),
  wSend "cidT" wT wC wnAck, wRecv "cidT" wT wC wnAck,
  .fire (wRule rule_cn_rcv_ho_req_ack _ _ _) (wBind (wiC ++ [("cid_N2","cidT")]) [("K_AMF",wnX),("K_gNB_star",wnY),("NASC",wnNasc),("NH",wnH),("NCC",wnCount),("T2STC",wTargetTag)]),
  wMDIn wnFlag, wMDIn wnCount,
  .fire (wRule rule_cn_snd_ho_cmd _ _ _) (wBind (wiC ++ [("cid_N2","cidS"),("SUPI","supi")]) [("K_AMF",wnX),("K_gNB_star",wnY),("K_AMF_change_flag",wnFlag),("NH",wnH),("NCC",wnCount)]),
  wSend "cidS" wC wS wnCommand, wRecv "cidS" wC wS wnCommand,
  wMDIn wnFlag, wMDIn wnCount,
  .fire (wRule rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer _ _ _) (wBind [("CN_ID","cn"),("SRAN_ID","source"),("TRAN_ID","target"),("PDU_SESSION_ID","pduS"),("cid_N2","cidS")] [("K_gNB",wG),("K_AMF_change_flag",wnFlag),("NCC",wnCount),("T2STC",wTargetTag)])]

def wnValue (t : Term) : Term :=
  if t = wX then wnX else
  if t = wH then wnH else
  if t = wY then wnY else
  if t = wCount then wnCount else
  if t = wConfirm then wEnc (wP "handover_confirm") wnY else
  if t = wEnc wMRU wY then wEnc wMRU wnY else
  if t = wAccept then wEnc (wP "registration_accept") wnX else
  if t = wComplete then wEnc (wP "registration_complete") wnX else t

def wnChange : WCmd → WCmd
  | .fire r l => .fire r (l.map (fun (v,t) => (v,wnValue t)))
  | .fresh n => .fresh n

def wnFinish : List WCmd := [
  wMDOut wnUECmd, wMDIn wnUECmd,
  .fire (wRule rule_ue_rcv_ho_cmd_new_kamf _ _ _) (wBind (wiU ++ [("SRAN_ID","source"),("PEI","pei")]) [("K_AMF",wX),("K_gNB",wG),("NH",wG),("NCC",wP "0")])]
  ++ (wFinish.drop 3).map wnChange

def wnScript := wSetup ++ wnPrep ++ wnFinish
def wnTrace := wnScript.map wActs

def wnModel : Model := ⟨WVal, WVal.atom, fun f vs => if f.name = "KDF" then wModelFn "pair" vs else wModelFn f.name vs⟩

theorem wn_x_distinct : ¬ EqE thy.equations thy.sig wX wnX := by
  have hm : wnModel.Satisfies thy.equations := by
    intro e he ρ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  apply Model.not_eqE hm (fun _ => WVal.atom (.pub ""))
  change WVal.pair (WVal.atom (.fresh "seaf")) (WVal.atom (.fresh "supi")) ≠ WVal.pair (WVal.pair (WVal.atom (.fresh "seaf")) (WVal.atom (.fresh "supi"))) (WVal.atom (.pub "0x01"))
  intro h
  cases h

theorem wn_restrictions : thy.Admissible (Trace.ofLists wnTrace) := by
  intro φ hφ θ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [restriction_OnlyOnce, Formula.sat.eq_4, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_11]
    intro p q i j h
    exact wx_once (a := "OnlyOnce") (t := .var ⟨"p",.msg⟩) (ts := [.var ⟨"q",.msg⟩]) (us := [.var ⟨"q",.msg⟩]) (by rfl) h.1 h.2
  all_goals
    simp only [restriction_GUTInotSEAF, restriction_GUTInotSUPI, restriction_GUTInotSKHN, restriction_SEAFnotSUPI, restriction_SEAFnotHN, restriction_CIDnotSUPI, restriction_PDUnotSUPI, restriction_SKHNnotSUPI, Formula.sat.eq_4, Formula.sat.eq_7, Formula.sat.eq_9]
    intro p i j h
    refine wx_no_common (t := .var ⟨"p",.msg⟩) (ts := []) (us := []) ?_ h.1 h.2
    rfl

theorem wn_run : Run thy.equations thy.sig thy.protocol (wState [] wnScript) wnTrace (wNames [] wnScript) := by
  set_option maxRecDepth 6000 in
  set_option maxHeartbeats 4000000 in
  have h : wChecksFast [] [] wnScript = true := by rfl
  exact w_run wnScript [] [] [] .nil h

def wniValue (t : Term) : Term :=
  if t = wiReq "suci" then wEnc (wPair (wP "identity_request") (wP "suci")) wnX else
  if t = wiReq "pei" then wEnc (wPair (wP "identity_request") (wP "pei")) wnX else
  if t = wiRsp (wPair wiSuci (wF "hn")) then wEnc (wPair (wP "identity_response") (wPair wiSuci (wF "hn"))) wnX else
  if t = wiRsp (wF "pei") then wEnc (wPair (wP "identity_response") (wF "pei")) wnX else
  wnValue t

def wniChange : WCmd → WCmd
  | .fire r l => .fire r (l.map (fun (v,t) => (v,wniValue t)))
  | .fresh n => .fresh n

def wniScript := wSetup ++ wnPrep ++ wnFinish.take 21 ++ wiIdentity.map wniChange ++ wnFinish.drop 25

def wniTrace := wniScript.map wActs

theorem wni_restrictions : thy.Admissible (Trace.ofLists wniTrace) := by
  intro φ hφ θ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [restriction_OnlyOnce, Formula.sat.eq_4, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_11]
    intro p q i j h
    exact wx_once (a := "OnlyOnce") (t := .var ⟨"p",.msg⟩) (ts := [.var ⟨"q",.msg⟩]) (us := [.var ⟨"q",.msg⟩]) (by rfl) h.1 h.2
  all_goals
    simp only [restriction_GUTInotSEAF, restriction_GUTInotSUPI, restriction_GUTInotSKHN, restriction_SEAFnotSUPI, restriction_SEAFnotHN, restriction_CIDnotSUPI, restriction_PDUnotSUPI, restriction_SKHNnotSUPI, Formula.sat.eq_4, Formula.sat.eq_7, Formula.sat.eq_9]
    intro p i j h
    refine wx_no_common (t := .var ⟨"p",.msg⟩) (ts := []) (us := []) ?_ h.1 h.2
    rfl

theorem wni_run : Run thy.equations thy.sig thy.protocol (wState [] wniScript) wniTrace (wNames [] wniScript) := by
  set_option maxRecDepth 6000 in
  set_option maxHeartbeats 4000000 in
  have h : wChecksFast [] [] wniScript = true := by rfl
  exact w_run wniScript [] [] [] .nil h

def woName : String → String
  | "source" => "target"
  | "target" => "source"
  | "cidS" => "cidT"
  | "cidT" => "cidS"
  | "pduS" => "pduT"
  | "pduT" => "pduU"
  | "seaf" => "seaf2"
  | n => n

noncomputable def woTerm : Term → Term := Term.rec (motive_1 := fun _ => Term) (motive_2 := fun _ => List Term)
  (fun c => match c with | .fresh n => wF (woName n) | _ => .const c)
  Term.var (fun f _ ts => .app f ts) [] (fun _ _ t ts => t :: ts)

noncomputable def woCmd : WCmd → WCmd
  | .fresh n => .fresh (woName n)
  | .fire r l => .fire r (l.map (fun (v,t) => (v, if v = ⟨"K_SEAF_initial",.fresh⟩ then t else woTerm t)))

def woReset : List WCmd := [
  .fresh "seaf2",
  .fire (wRule rule_init_next_handover _ _ _) (wBind [("SRAN_ID","source"),("TRAN_ID","target"),("SUPI","supi"),("GUTI_5G","guti"),("K_SEAF_initial","seaf"),("CN_ID","cn"),("HN_ID","hn"),("RAN_ID","source"),("PEI","pei"),("PDU_SESSION_ID","pduT"),("K_SEAF","seaf2")] [("K_AMF_OLD",wX)])]

noncomputable def woScript := wScript ++ woReset ++ (wPrep ++ wFinish).map woCmd
noncomputable def woTrace := woScript.map wActs

def woX := wKdf (wF "seaf2") (wF "supi")
def woG := wKdf woX (wP "MAX_NAS_COUNT")
def woY := wKdf (wKdf woX (wKdf woX woG)) wS

theorem wo_run : Run thy.equations thy.sig thy.protocol (wState [] woScript) woTrace (wNames [] woScript) := by
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 10000000 in
  have h : wChecksFast [] [] woScript = true := by rfl
  exact w_run woScript [] [] [] .nil h

theorem wo_at_tag_two : ∀ {tr a c ts i θ k l}, wxConstHeads tr a = true → wxTagged tr a c = [k,l] → wxSat tr (wFact a (.const c :: ts)) i θ → θ.time i = (k : Rat) + 1 ∨ θ.time i = (l : Rat) + 1 := by
  intro tr a c ts i θ k l hh hk h
  obtain ⟨n,args,ht,hm,he⟩ := wx_sat_row h
  change (n,args) ∈ wxRows tr a at hm
  have hh' := List.all_eq_true.1 hh _ hm
  have hn : n ∈ wxTagged tr a c := by
    refine List.mem_filterMap.2 ⟨(n,args),hm,?_⟩
    cases args with
    | nil => cases hh'
    | cons t ts' =>
      cases t with
      | var v => cases hh'
      | app f us => cases hh'
      | const d =>
        change List.Forall₂ (EqE thy.equations thy.sig) (.const c :: ts.map (Term.subst θ.1)) (.const d :: ts') at he
        have hcd := w_const_eq ((Forall2.cons_iff _).1 he).1
        subst d
        simp
  have hn' : n = k ∨ n = l := by simpa [hk] using hn
  rcases hn' with rfl | rfl
  · exact Or.inl ht
  · exact Or.inr ht

theorem wo_y_distinct : ¬ EqE thy.equations thy.sig wY woY := by
  have hm : wnModel.Satisfies thy.equations := by
    intro e he ρ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  apply Model.not_eqE hm (fun _ => WVal.atom (.pub ""))
  change WVal.pair _ (WVal.atom (.fresh "target")) ≠ WVal.pair _ (WVal.atom (.fresh "source"))
  intro h
  have hh := WVal.atom.inj (WVal.pair.inj h).2
  exact (by decide : Const.fresh "target" ≠ Const.fresh "source") hh

theorem wo_restrictions : thy.Admissible (Trace.ofLists woTrace) := by
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 10000000 in
  intro φ hφ θ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [restriction_OnlyOnce, Formula.sat.eq_4, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_11]
    intro p q i j h
    exact wx_once (a := "OnlyOnce") (t := .var ⟨"p",.msg⟩) (ts := [.var ⟨"q",.msg⟩]) (us := [.var ⟨"q",.msg⟩]) rfl h.1 h.2
  all_goals
    simp only [restriction_GUTInotSEAF, restriction_GUTInotSUPI, restriction_GUTInotSKHN, restriction_SEAFnotSUPI, restriction_SEAFnotHN, restriction_CIDnotSUPI, restriction_PDUnotSUPI, restriction_SKHNnotSUPI, Formula.sat.eq_4, Formula.sat.eq_7, Formula.sat.eq_9]
    intro p i j h
    exact wx_no_common (t := .var ⟨"p",.msg⟩) (ts := []) (us := []) rfl h.1 h.2

theorem wo_time_lt : ∀ {θ : Valuation thy.sig} {i j : String} {n m : Nat}, θ.1 ⟨i,.temp⟩ = tp ((n : Rat) + 1) → θ.1 ⟨j,.temp⟩ = tp ((m : Rat) + 1) → ((n : Rat) + 1) < ((m : Rat) + 1) → θ.time i < θ.time j := by
  intro θ i j n m hi hj h
  rw [Valuation.time_of_eq hi, Valuation.time_of_eq hj]
  exact h

noncomputable def wonScript := wScript ++ woReset ++ (wnPrep ++ wnFinish).map woCmd
noncomputable def wonTrace := wonScript.map wActs
def wonX := wKdf woX (wP "0x01")
def wonY := wKdf (wKdf wonX (wP "MAX_NAS_COUNT")) wS

theorem won_y_distinct : ¬ EqE thy.equations thy.sig wY wonY := by
    have hm : wnModel.Satisfies thy.equations := by
      intro e he ρ
      simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    apply Model.not_eqE hm (fun _ => WVal.atom (.pub ""))
    change WVal.pair _ (WVal.atom (.fresh "target")) ≠ WVal.pair _ (WVal.atom (.fresh "source"))
    intro h
    have hh := WVal.atom.inj (WVal.pair.inj h).2
    exact (by decide : Const.fresh "target" ≠ Const.fresh "source") hh

theorem won_restrictions : thy.Admissible (Trace.ofLists wonTrace) := by
    set_option maxRecDepth 12000 in
    set_option maxHeartbeats 10000000 in
    intro φ hφ θ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [restriction_OnlyOnce, Formula.sat.eq_4, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_11]
      intro p q i j h
      exact wx_once (a := "OnlyOnce") (t := .var ⟨"p",.msg⟩) (ts := [.var ⟨"q",.msg⟩]) (us := [.var ⟨"q",.msg⟩]) rfl h.1 h.2
    all_goals
      simp only [restriction_GUTInotSEAF, restriction_GUTInotSUPI, restriction_GUTInotSKHN, restriction_SEAFnotSUPI, restriction_SEAFnotHN, restriction_CIDnotSUPI, restriction_PDUnotSUPI, restriction_SKHNnotSUPI, Formula.sat.eq_4, Formula.sat.eq_7, Formula.sat.eq_9]
      intro p i j h
      exact wx_no_common (t := .var ⟨"p",.msg⟩) (ts := []) (us := []) rfl h.1 h.2

theorem won_run : Run thy.equations thy.sig thy.protocol (wState [] wonScript) wonTrace (wNames [] wonScript) := by
    set_option maxRecDepth 12000 in
    set_option maxHeartbeats 10000000 in
    have h : wChecksFast [] [] wonScript = true := by rfl
    exact w_run wonScript [] [] [] .nil h

def wnnReset : List WCmd := woReset.map (fun c => match c with
  | .fresh n => .fresh n
  | .fire r l => .fire r (l.map (fun (v,t) => (v, if v = ⟨"K_AMF_OLD",.msg⟩ then wnX else t))))
noncomputable def wnnScript := wnScript ++ wnnReset ++ (wnPrep ++ wnFinish).map woCmd
noncomputable def wnnTrace := wnnScript.map wActs

theorem wnn_y_distinct : ¬ EqE thy.equations thy.sig wnY wonY := by
  have hm : wnModel.Satisfies thy.equations := by
    intro e he ρ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  apply Model.not_eqE hm (fun _ => WVal.atom (.pub ""))
  change WVal.pair _ (WVal.atom (.fresh "target")) ≠ WVal.pair _ (WVal.atom (.fresh "source"))
  intro h
  exact (by decide : Const.fresh "target" ≠ Const.fresh "source") (WVal.atom.inj (WVal.pair.inj h).2)

theorem wnn_restrictions : thy.Admissible (Trace.ofLists wnnTrace) := by
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 10000000 in
  intro φ hφ θ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [restriction_OnlyOnce, Formula.sat.eq_4, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_11]
    intro p q i j h
    exact wx_once (a := "OnlyOnce") (t := .var ⟨"p",.msg⟩) (ts := [.var ⟨"q",.msg⟩]) (us := [.var ⟨"q",.msg⟩]) rfl h.1 h.2
  all_goals
    simp only [restriction_GUTInotSEAF, restriction_GUTInotSUPI, restriction_GUTInotSKHN, restriction_SEAFnotSUPI, restriction_SEAFnotHN, restriction_CIDnotSUPI, restriction_PDUnotSUPI, restriction_SKHNnotSUPI, Formula.sat.eq_4, Formula.sat.eq_7, Formula.sat.eq_9]
    intro p i j h
    exact wx_no_common (t := .var ⟨"p",.msg⟩) (ts := []) (us := []) rfl h.1 h.2

theorem wnn_run : Run thy.equations thy.sig thy.protocol (wState [] wnnScript) wnnTrace (wNames [] wnnScript) := by
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 10000000 in
  have h : wChecksFast [] [] wnnScript = true := by rfl
  exact w_run wnnScript [] [] [] .nil h

noncomputable def wnoScript := wnScript ++ wnnReset ++ (wPrep ++ wFinish).map woCmd
noncomputable def wnoTrace := wnoScript.map wActs

theorem wno_y_distinct : ¬ EqE thy.equations thy.sig wnY woY := by
  have hm : wnModel.Satisfies thy.equations := by
    intro e he ρ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  apply Model.not_eqE hm (fun _ => WVal.atom (.pub ""))
  change WVal.pair _ (WVal.atom (.fresh "target")) ≠ WVal.pair _ (WVal.atom (.fresh "source"))
  intro h
  exact (by decide : Const.fresh "target" ≠ Const.fresh "source") (WVal.atom.inj (WVal.pair.inj h).2)

theorem wno_restrictions : thy.Admissible (Trace.ofLists wnoTrace) := by
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 10000000 in
  intro φ hφ θ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [restriction_OnlyOnce, Formula.sat.eq_4, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_11]
    intro p q i j h
    exact wx_once (a := "OnlyOnce") (t := .var ⟨"p",.msg⟩) (ts := [.var ⟨"q",.msg⟩]) (us := [.var ⟨"q",.msg⟩]) rfl h.1 h.2
  all_goals
    simp only [restriction_GUTInotSEAF, restriction_GUTInotSUPI, restriction_GUTInotSKHN, restriction_SEAFnotSUPI, restriction_SEAFnotHN, restriction_CIDnotSUPI, restriction_PDUnotSUPI, restriction_SKHNnotSUPI, Formula.sat.eq_4, Formula.sat.eq_7, Formula.sat.eq_9]
    intro p i j h
    exact wx_no_common (t := .var ⟨"p",.msg⟩) (ts := []) (us := []) rfl h.1 h.2

theorem wno_run : Run thy.equations thy.sig thy.protocol (wState [] wnoScript) wnoTrace (wNames [] wnoScript) := by
  set_option maxRecDepth 12000 in
  set_option maxHeartbeats 10000000 in
  have h : wChecksFast [] [] wnoScript = true := by rfl
  exact w_run wnoScript [] [] [] .nil h

structure AgFact (V : Type) where
  symbol : FactSymbol
  args : List V
  deriving DecidableEq

def agEval (M : Model) (ρ : Var → M.V) (f : Fact) : AgFact M.V := ⟨f.symbol, f.args.map (M.eval ρ)⟩
def agInst (M : Model) (ρ : Var → M.V) (fs : Multiset Fact) : Multiset (AgFact M.V) := fs.map (agEval M ρ)
def agLin {V : Type} (fs : Multiset (AgFact V)) := fs.filter (fun f => !f.symbol.persistent)
def agFr {V : Type} (v : V) : AgFact V := ⟨⟨"Fr", false, 1⟩, [v]⟩
inductive AgRun (M : Model) : Multiset (AgFact M.V) → List (Multiset (AgFact M.V)) → List Const → Prop
  | nil : AgRun M 0 [] []
  | step {s t ns} (r : Rule) (σ : Subst) (ρ : Var → M.V) (rest : Multiset (AgFact M.V)) :
      r ∈ thy.protocol → σ.valuation thy.sig → (∀ v, ρ v = M.eval ρ (σ v)) →
      AgRun M s t ns → s = agLin (agInst M ρ r.prems) + rest →
      (∀ f ∈ agInst M ρ r.prems, f.symbol.persistent = true → f ∈ s) →
      AgRun M (rest + agInst M ρ r.concs) (t ++ [agInst M ρ r.acts]) ns
  | fresh {s t ns} (n : String) : AgRun M s t ns → Const.fresh n ∉ ns →
      AgRun M (s + {agFr (M.const (.fresh n))}) (t ++ [0]) (.fresh n :: ns)

theorem agEval_eq : ∀ (M : Model) (hM : M.Satisfies thy.equations) (ρ : Var → M.V) {f g : Fact}, Fact.EqE thy.equations thy.sig f g → agEval M ρ f = agEval M ρ g := by
  intro M hM ρ f g h
  have H : ∀ {a b}, List.Forall₂ (EqE thy.equations thy.sig) a b → a.map (M.eval ρ) = b.map (M.eval ρ) := by
    intro a b Hab
    induction Hab with
    | nil => rfl
    | cons he _ ih => simp only [List.map_cons, Model.eval_sound hM ρ he, ih]
  unfold agEval
  rw [h.1, H h.2]

theorem agEval_ground : ∀ (M : Model) (ρ τ : Var → M.V) (t : Term), t.isGround = true → M.eval ρ t = M.eval τ t := by
  intro M ρ τ t
  apply Term.rec (motive_1 := fun t => t.isGround = true → M.eval ρ t = M.eval τ t) (motive_2 := fun ts => Term.isGroundList ts = true → M.evalList ρ ts = M.evalList τ ts) <;> clear t
  · intros; rfl
  · intro v h; simp at h
  · intro f ts ih h
    change M.fn f (M.evalList ρ ts) = M.fn f (M.evalList τ ts)
    rw [ih h]
  · intros; rfl
  · intro t ts ih ihs h
    change (t.isGround && Term.isGroundList ts) = true at h
    rw [Bool.and_eq_true] at h
    change M.eval ρ t :: M.evalList ρ ts = M.eval τ t :: M.evalList τ ts
    rw [ih h.1, ihs h.2]

theorem agInst_subst : ∀ (M : Model) (ρ : Var → M.V) (σ : Subst) (fs : Multiset Fact), agInst M ρ (fs.map (Fact.subst σ)) = agInst M (fun v => M.eval ρ (σ v)) fs := by
  intro M ρ σ fs
  unfold agInst
  rw [Multiset.map_map]
  congr 1
  funext f
  simp [Function.comp_def, agEval, List.map_map, Model.eval_subst]

theorem agInst_lin : ∀ (M : Model) (ρ : Var → M.V) (fs : Multiset Fact), agInst M ρ (lfacts fs) = agLin (agInst M ρ fs) := by
  intro M ρ fs
  simp only [agInst, agLin, lfacts, Multiset.filter_map]
  rfl

inductive AgV where
  | atom : Const → AgV
  | pair : AgV → AgV → AgV
  | kdf : AgV → AgV → AgV
  | enc : AgV → AgV → AgV
  | aenc : AgV → AgV → AgV
  | pk : AgV → AgV
  | other : AgV
  deriving DecidableEq, Inhabited

def agOp : String → List AgV → AgV
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] => a
  | "snd", [.pair _ b] => b
  | "KDF", [a,b] => .kdf a b
  | "senc", [a,b] => .enc a b
  | "aenc", [a,b] => .aenc a b
  | "pk", [a] => .pk a
  | "sdec", [.enc a k,b] => if k = b then a else .other
  | "adec", [.aenc a (.pk k),b] => if k = b then a else .other
  | _, _ => .other

def agModel : Model := ⟨AgV, AgV.atom, fun f => agOp f.name⟩
def agF (n : String) : AgV := .atom (.fresh n)
def agP (n : String) : AgV := .atom (.pub n)
def agBase (s u : String) := AgV.kdf (agF s) (agF u)
def agNew (s u : String) := AgV.kdf (agBase s u) (agP "0x01")
def agGnb (s u : String) := AgV.kdf (agBase s u) (agP "MAX_NAS_COUNT")

theorem agFresh_of_val : ∀ {σ : Subst} (h : σ.valuation thy.sig) (v : Var), v.sort = .fresh → ∃ n, σ v = wF n := by
  intro σ h v hv
  have hg := h.1 v
  have hs := (h.2 v).2
  rw [hv] at hs
  cases ht : σ v with
  | const c => cases c <;> simp_all [Term.sort, TSort.subsort, wF]
  | app f as => simp_all [Term.sort, TSort.subsort]
  | var v => simp_all

theorem agPub_of_val : ∀ {σ : Subst} (h : σ.valuation thy.sig) (v : Var), v.sort = .pub → ∃ n, σ v = wP n := by
  intro σ h v hv
  have hg := h.1 v
  have hs := (h.2 v).2
  rw [hv] at hs
  cases ht : σ v with
  | const c => cases c <;> simp_all [Term.sort, TSort.subsort, wP]
  | app f as => simp_all [Term.sort, TSort.subsort]
  | var v => simp_all

theorem agInst_eq : ∀ (M : Model) (hM : M.Satisfies thy.equations) (ρ : Var → M.V) {f g : FactMultiset}, f.EqE thy.equations thy.sig g → agInst M ρ f = agInst M ρ g := by
  intro M hM ρ f g h
  change Multiset.Rel _ f g at h
  induction h with
  | zero => rfl
  | cons he _ ih => unfold agInst at ih ⊢; simp only [Multiset.map_cons, agEval_eq M hM ρ he, ih]

theorem ag_lift_step : ∀ (M : Model) (hM : M.Satisfies thy.equations) (τ : Var → M.V) {S S' acts : List Fact} {tr ns ri}, AgRun M (agInst M τ ↑S) tr ns → LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh ↑S ↑S' x) → AgRun M (agInst M τ ↑S') (tr ++ [agInst M τ ↑acts]) ns := by
  intro M hM τ S S' acts tr ns ri hp hs ha hn
  classical
  obtain ⟨r,⟨r0,h0,σ,hσ,rfl⟩, hg,he,hfr,hS',hle,hpers⟩ := hs
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hS'
  rcases h0 with h0 | h0
  · let ρ : Var → M.V := fun v => M.eval τ (σ v)
    have hfix : ∀ v, ρ v = M.eval ρ (σ v) := fun v => agEval_ground M τ ρ (σ v) (hσ.1 v)
    have hpre : agInst M τ ri.prems = agInst M ρ r0.prems := (agInst_eq M hM τ he.2.1).trans (agInst_subst M τ σ _)
    have hacts : agInst M τ ↑acts = agInst M ρ r0.acts := (congrArg (agInst M τ) ha.symm).trans ((agInst_eq M hM τ he.2.2.1).trans (agInst_subst M τ σ _))
    have hconc : agInst M τ ri.concs = agInst M ρ r0.concs := (agInst_eq M hM τ he.2.2.2).trans (agInst_subst M τ σ _)
    let rest : FactMultiset := ↑S - lfacts ri.prems
    have hrest : (S : FactMultiset) = lfacts ri.prems + rest := by
      rw [Multiset.add_comm]; exact (Multiset.sub_add_cancel hle).symm
    have hrest' : agInst M τ ↑S = agLin (agInst M ρ r0.prems) + agInst M τ rest := by
      calc
        _ = agInst M τ (lfacts ri.prems + rest) := congrArg _ hrest
        _ = _ := by rw [show agInst M τ (lfacts ri.prems + rest) = agInst M τ (lfacts ri.prems) + agInst M τ rest from Multiset.map_add _ _ _, agInst_lin, hpre]
    rw [hacts]
    have hh : agInst M τ ↑S' = agInst M τ rest + agInst M ρ r0.concs := by
      rw [hS']; change agInst M τ (rest + ri.concs) = _
      rw [show agInst M τ (rest + ri.concs) = agInst M τ rest + agInst M τ ri.concs from Multiset.map_add _ _ _, hconc]
    rw [hh]
    refine .step r0 σ ρ _ h0 hσ hfix hp hrest' ?_
    intro f hf hfp
    rw [← hpre] at hf
    obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
    exact Multiset.mem_map.2 ⟨g,hpers (Multiset.mem_filter.2 ⟨hg,hfp⟩),rfl⟩
  · have her := hfr ⟨r0,h0,σ,hσ,rfl⟩
    rw [Set.mem_singleton_iff] at h0
    subst r0
    have hri : ri = ⟨"Fresh",0,0,{frFact (σ ⟨"x",.fresh⟩)}⟩ := her
    rw [hri] at hS'
    simp [lfacts] at hS'
    have hh : NewFresh (↑S) (↑S') (σ ⟨"x",.fresh⟩) := by
      rw [newFresh_iff, hS', Multiset.add_comm, Multiset.add_sub_cancel_right]
    exact False.elim (hn _ hh)

theorem agModel_sound : agModel.Satisfies thy.equations := by
  intro e he ρ
  change Var → AgV at ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
  all_goals change (if ρ ⟨"x.2",.msg⟩ = ρ ⟨"x.2",.msg⟩ then ρ ⟨"x.1",.msg⟩ else AgV.other) = ρ ⟨"x.1",.msg⟩; simp

def agSeedOf : AgV → Option String
  | .kdf (.atom (.fresh s)) (.atom (.fresh _)) => some s
  | .kdf (.kdf (.atom (.fresh s)) (.atom (.fresh _))) (.atom (.pub "0x01")) => some s
  | _ => none

def agCredit (s : String) (f : AgFact AgV) : Bool :=
  if f.symbol.name = "Fr" then f.args == [agF s]
  else if f.symbol.name = "St_1_UE" then f.args[3]? == some (agF s) else false

def agUse (s : String) (f : AgFact AgV) : Bool :=
  if f.symbol.name = "Commit" then
    match f.args with
    | [_,_,.pair (.atom (.pub "UE")) (.pair (.atom (.pub "CN")) (.pair (.atom (.pub "K_AMF")) k))] => agSeedOf k == some s
    | _ => false
  else false

def agWellUE (f : AgFact AgV) : Prop :=
  f.symbol.name = "St_1_UE" → ∃ seaf supi, f.args[0]? = some (agF supi) ∧ f.args[3]? = some (agF seaf) ∧ f.args[4]? = some (agBase seaf supi)

def agUseCount (s : String) (t : List (Multiset (AgFact AgV))) : Nat := (t.map (fun a => a.countP (fun f => agUse s f = true))).sum

theorem ag_lift_fresh : ∀ (M : Model) (hM : M.Satisfies thy.equations) (τ : Var → M.V) {S S' acts : List Fact} {tr ns ri x}, AgRun M (agInst M τ ↑S) tr ns → LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = (acts : Multiset Fact) → NewFresh ↑S ↑S' x → x ∉ ns.map Term.const → ∃ n, wF n = x ∧ AgRun M (agInst M τ ↑S') (tr ++ [agInst M τ ↑acts]) (.fresh n :: ns) := by
  intro M hM τ S S' acts tr ns ri x hp hs ha hx hn
  classical
  obtain ⟨r,⟨r0,h0,σ,hσ,rfl⟩, hg,he,hfr,hS',hle,hpers⟩ := hs
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hS'
  rcases h0 with h0 | h0
  · exfalso
    have hc : ∀ c ∈ ri.concs, c.symbol.name ≠ "Fr" := by
      intro c hmc
      obtain ⟨g,hg,hcg⟩ := he.2.2.2.mem hmc
      obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.1 hg
      rw [hcg.1, Fact.subst_symbol]
      obtain ⟨_,cs,_,hcs,_,hn⟩ := ms_rule_clean r0 h0
      rw [hcs, Multiset.mem_coe] at hf
      simpa using (List.all_eq_true.1 hn f hf)
    exact LStep.not_newFresh ⟨_,⟨r0,Or.inl h0,σ,hσ,rfl⟩,hg,he,hfr,by rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)]; exact hS',hle,hpers⟩ hc x hx
  · have her := hfr ⟨r0,h0,σ,hσ,rfl⟩
    rw [Set.mem_singleton_iff] at h0
    subst r0
    obtain ⟨n,hnv⟩ := agFresh_of_val hσ ⟨"x",.fresh⟩ rfl
    have hri : ri = ⟨"Fresh",0,0,{frFact (wF n)}⟩ := her.trans (by simp [freshRule, Rule.subst, Fact.subst, frFact, hnv])
    rw [hri] at hS' ha
    simp [lfacts] at hS'
    have hxe : wF n = x := by
      rw [newFresh_iff, hS', Multiset.add_comm, Multiset.add_sub_cancel_right] at hx
      simpa [frFact] using hx
    refine ⟨n,hxe,?_⟩
    have hca : agInst M τ ↑acts = 0 := by rw [← ha]; rfl
    rw [hca, hS']
    unfold agInst
    rw [Multiset.map_add, Multiset.map_singleton]
    exact AgRun.fresh n hp (fun H => hn (hxe ▸ List.mem_map.mpr ⟨.fresh n,H,rfl⟩))

theorem ag_val_fresh : ∀ (M : Model) {σ : Subst} {ρ : Var → M.V}, σ.valuation thy.sig → (∀ v, ρ v = M.eval ρ (σ v)) → ∀ name, ∃ n, ρ ⟨name,.fresh⟩ = M.const (.fresh n) := by
  intro M σ ρ hσ hρ name
  obtain ⟨n,hn⟩ := agFresh_of_val hσ ⟨name,.fresh⟩ rfl
  exact ⟨n, (hρ _).trans (congrArg (M.eval ρ) hn)⟩

theorem ag_mem_prem : ∀ {M : Model} {ρ : Var → M.V} {r : Rule} {s rest : Multiset (AgFact M.V)}, s = agLin (agInst M ρ r.prems) + rest → (∀ f ∈ agInst M ρ r.prems, f.symbol.persistent = true → f ∈ s) → ∀ f ∈ r.prems, agEval M ρ f ∈ s := by
  intro M ρ r s rest hs hp f hf
  have hfm : agEval M ρ f ∈ agInst M ρ r.prems := Multiset.mem_map.2 ⟨_,hf,rfl⟩
  by_cases h : f.symbol.persistent = true
  · exact hp _ hfm h
  · rw [hs]; exact Multiset.mem_add.2 (.inl (Multiset.mem_filter.2 ⟨hfm,by simpa [agEval] using h⟩))

theorem ag_lift_run : ∀ (M : Model) (hM : M.Satisfies thy.equations) (τ : Var → M.V) {s : List Fact} {t : List (List Fact)} {ns : List Term}, Run thy.equations thy.sig thy.protocol s t ns → ∃ cs, ns = cs.map Term.const ∧ AgRun M (agInst M τ ↑s) (t.map (fun as : List Fact => agInst M τ (as : Multiset Fact))) cs := by
  intro M hM τ s t ns hr
  induction hr with
  | nil => exact ⟨[],rfl,.nil⟩
  | step acts hp hs ha hn ih =>
    obtain ⟨cs,rfl,hcs⟩ := ih
    rw [List.map_append]
    exact ⟨cs,rfl,ag_lift_step M hM τ hcs hs ha hn⟩
  | fresh acts x hp hs ha hf hn ih =>
    obtain ⟨cs,rfl,hcs⟩ := ih
    obtain ⟨n,rfl,hnr⟩ := ag_lift_fresh M hM τ hcs hs ha hf hn
    rw [List.map_append]
    exact ⟨.fresh n :: cs,rfl,hnr⟩

def agCreditKey (s : String) (f : AgFact AgV) : Bool :=
  if f.symbol.name = "Fr" then f.args == [agF s]
  else if f.symbol.name = "St_1_UE" then (f.args[4]?.bind agSeedOf) == some s else false

abbrev agRF := fun (ρ : Var → AgV) (r : Rule) => agInst agModel ρ r.concs
abbrev agRA := fun (ρ : Var → AgV) (r : Rule) => agInst agModel ρ r.acts
abbrev agRP := fun (ρ : Var → AgV) (r : Rule) => agLin (agInst agModel ρ r.prems)

theorem ag_seed_new : ∀ (k : AgV) (s : String), agSeedOf (.kdf k (agP "0x01")) = some s → agSeedOf k = some s := by
  intro k s h
  cases k <;> try (simp [agP, agSeedOf] at h)
  rename_i a b
  cases a <;> try (simp [agP, agSeedOf] at h)
  rename_i a
  cases a <;> try (simp [agP, agSeedOf] at h)
  cases b <;> try (simp [agP, agSeedOf] at h)
  rename_i b
  cases b <;> simp_all [agP, agSeedOf]

theorem ag_seed_base : ∀ s u, agSeedOf (AgV.kdf (agF s) (agF u)) = some s := by
  intros; rfl

def agKeyData : AgV → Option AgV
  | .pair a (.pair b (.pair c k)) => if a = agP "UE" ∧ b = agP "CN" ∧ c = agP "K_AMF" then some k else none
  | _ => none

def agUseKey (s : String) (f : AgFact AgV) : Bool :=
  f.symbol.name == "Commit" && (f.args[2]?.bind (fun t => (agKeyData t).bind agSeedOf)) == some s

def agKeyCount (s : String) (t : List (Multiset (AgFact AgV))) : Nat := (t.map (fun a => a.countP (fun f => agUseKey s f = true))).sum

theorem ag_credit_step : ∀ (s : String) (ρ : Var → AgV) (r : Rule), r ∈ thy.protocol → (∃ k, ρ ⟨"K_SEAF",.fresh⟩ = agF k) → (∃ u, ρ ⟨"SUPI",.fresh⟩ = agF u) → (agRF ρ r).countP (fun f => agCreditKey s f = true) + (agRA ρ r).countP (fun f => agUseKey s f = true) ≤ (agRP ρ r).countP (fun f => agCreditKey s f = true) := by
  intro s ρ r hr hk hu
  obtain ⟨k,hk⟩ := hk
  obtain ⟨u,hu⟩ := hu
  rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
    all_goals unfold agRF agRA agRP
    all_goals simp (config := {decide := true}) only [rule_send_secure, rule_receive_secure, rule_secureChannel_compromised_in, rule_secureChannel_compromised_out, rule_init_CN, rule_init_HN, rule_init_RAN, rule_create_UE, rule_init_UE, rule_connect_networks_N2, rule_reveal_sk_HN, rule_reveal_supi, rule_reveal_ltk_k_seaf, rule_reveal_session_key_k_amf, rule_reveal_session_key_k_gnb, rule_reveal_intermediate_key_nh, rule_sran_snd_ho_req, rule_cn_fwd_ho_req_hkd_old_kamf, rule_cn_fwd_ho_req_hkd_new_kamf, rule_tran_rcv_ho_req_snd_ack, rule_cn_rcv_ho_req_ack, rule_cn_snd_ho_cmd, rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, rule_ue_rcv_ho_cmd_old_kamf, rule_ue_rcv_ho_cmd_new_kamf, rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, rule_ue_snd_ho_confirm, rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, rule_cn_rcv_ho_notify, rule_ue_snd_registration_req, rule_tran_fwd_registration_req, rule_cn_rcv_registration_req_snd_registration_accept, rule_cn_snd_identity_req_suci, rule_ue_rcv_identity_req_suci_snd_rsp, rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei, rule_ue_rcv_identity_req_pei_snd_rsp, rule_cn_rcv_identity_rsp_pei_snd_registration_accept, rule_ue_rcv_registration_accept_snd_registration_complete_1, rule_ue_rcv_registration_accept_snd_registration_complete_2, rule_cn_rcv_registration_complete_snd_rrc_iai, rule_tran_rcv_rrc_iai, rule_cn_snd_ue_context_release_cmd, rule_sran_rcv_ue_context_release_cmd_snd_complete, rule_cn_rcv_ue_context_release_complete, rule_init_next_handover, agInst, agLin, Multiset.map_coe, Multiset.filter_coe, Multiset.coe_countP, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, List.countP_cons, List.countP_nil, agUseKey, agCreditKey, agEval, Model.eval_app, Model.eval_var, Model.eval_const, agModel, agOp, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.bind_some, hk, hu, decide_eq_true_eq, Bool.not_true, Bool.not_false, if_false, if_true, Nat.zero_add, Nat.add_zero, Nat.zero_le, ag_seed_base, beq_iff_eq, AgV.atom.injEq, Const.fresh.injEq, List.cons.injEq, Option.some.injEq, and_true, false_and, true_and]
    all_goals try (simp (config := {decide := true}) [List.countP_cons, agKeyData, agP, agF, ag_seed_base]; done)
    all_goals try (split <;> omega)
    all_goals by_cases hh : agSeedOf (.kdf (ρ ⟨"K_AMF",.msg⟩) (agP "0x01")) = some s
    all_goals first | (have hh' := ag_seed_new _ s hh; simp [agP] at hh; simp [hh, hh', agKeyData, agP]) | (simp [agP] at hh; simp [hh, agKeyData, agP])
  all_goals exact Nat.zero_le _

def agSCount (s : String) (st : Multiset (AgFact AgV)) : Nat := st.countP (fun f => agCreditKey s f = true)
def agACount (s : String) (st : Multiset (AgFact AgV)) : Nat := st.countP (fun f => agUseKey s f = true)

theorem ag_scount_add : ∀ seed a b, agSCount seed (a + b) = agSCount seed a + agSCount seed b := by
  intros; exact Multiset.countP_add _ _ _

theorem ag_key_count_snoc : ∀ seed tr a, agKeyCount seed (tr ++ [a]) = agKeyCount seed tr + agACount seed a := by
  intros; simp [agKeyCount, agACount, List.sum_append]

theorem ag_scount_fresh : ∀ seed n, agSCount seed {agFr (agF n)} = if n = seed then 1 else 0 := by
  intro seed n
  unfold agSCount
  change Multiset.countP (fun f => agCreditKey seed f = true) (agFr (agF n) ::ₘ 0) = _
  rw [Multiset.countP_cons, Multiset.countP_zero]
  simp [agCreditKey, agFr, agF]

theorem ag_credit_all : ∀ (s : String) {st tr ns}, AgRun agModel st tr ns → agSCount s st + agKeyCount s tr ≤ if Const.fresh s ∈ ns then 1 else 0 := by
  intro seed st tr ns hr
  induction hr with
  | nil => change 0 ≤ _; omega
  | step r σ ρ rest hmem hσ hfix _ hrest hper ih =>
    have hloc : agSCount seed (agRF ρ r) + agACount seed (agRA ρ r) ≤ agSCount seed (agRP ρ r) := ag_credit_step seed ρ r hmem (ag_val_fresh agModel hσ hfix _) (ag_val_fresh agModel hσ hfix _)
    rw [hrest] at ih
    erw [ag_scount_add] at ih
    erw [ag_scount_add, ag_key_count_snoc]
    change agSCount seed (agRP ρ r) + agSCount seed rest + _ ≤ _ at ih
    change agSCount seed rest + agSCount seed (agRF ρ r) + (_ + agACount seed (agRA ρ r)) ≤ _
    omega
  | fresh n hp hn ih =>
    erw [ag_scount_add, ag_key_count_snoc, show agACount seed 0 = 0 from rfl, Nat.add_zero]
    change agSCount seed _ + agSCount seed {agFr (agF n)} + _ ≤ _
    rw [ag_scount_fresh]
    by_cases h : n = seed
    · subst n; simp [hn] at ih; simp; omega
    · have h' : seed ≠ n := Ne.symm h
      simpa [h, h'] using ih

theorem ag_commit_sources : ∀ r ∈ thy.protocol, r = rule_ue_rcv_ho_cmd_old_kamf ∨ r = rule_ue_rcv_ho_cmd_new_kamf ∨ r = rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify ∨ r = rule_cn_rcv_registration_complete_snd_rrc_iai ∨ (∀ f ∈ r.acts, f.symbol.name ≠ "Commit") := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (.inl rfl))) | exact .inr (.inr (.inr (.inr (by decide))))
  all_goals right; right; right; right; first | decide | (intro g hg; have : g ∈ (0 : FactMultiset) := hg; simp at this)

theorem ag_ue_sources : ∀ r ∈ thy.protocol, r = rule_init_UE ∨ r = rule_init_next_handover ∨ (∀ f ∈ r.concs, f.symbol.name ≠ "St_1_UE") := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (by decide))
  all_goals right; right; first | decide | (intro g hg; obtain rfl := Multiset.mem_singleton.1 hg; exact (by decide : "K" ≠ "St_1_UE"))

theorem ag_run_well_ue : ∀ {st tr ns}, AgRun agModel st tr ns → ∀ f ∈ st, agWellUE f := by
  intro st tr ns h
  induction h with
  | nil => simp
  | fresh n h hn ih =>
    intro f hf
    erw [Multiset.mem_add] at hf
    rcases hf with h | h
    · exact ih f h
    · have h' : f = agFr (agF n) := Multiset.mem_singleton.mp h
      subst f
      simp [agWellUE,agFr]
  | step r σ ρ rest hr hσ hρ hp hs hper ih =>
    intro f hf
    erw [Multiset.mem_add] at hf
    rcases hf with h | h
    · exact ih f (by rw [hs]; exact Multiset.mem_add.mpr (.inr h))
    · obtain ⟨g,hg,rfl⟩ := (Multiset.mem_map.1 h)
      intro hn
      rcases ag_ue_sources r hr with rfl | rfl | hx
      · simp only [rule_init_UE, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [agEval] at hn
        obtain ⟨a,ha⟩ := ag_val_fresh agModel hσ hρ "SUPI"
        obtain ⟨k,hk⟩ := ag_val_fresh agModel hσ hρ "K_SEAF"
        refine ⟨k,a,?_⟩
        change some (ρ ⟨"SUPI",.fresh⟩) = _ ∧ some (ρ ⟨"K_SEAF",.fresh⟩) = _ ∧ some (AgV.kdf (ρ ⟨"K_SEAF",.fresh⟩) (ρ ⟨"SUPI",.fresh⟩)) = _
        erw [ha, hk]; exact ⟨rfl,rfl,rfl⟩
      · simp only [rule_init_next_handover, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [agEval] at hn
        obtain ⟨a,ha⟩ := ag_val_fresh agModel hσ hρ "SUPI"
        obtain ⟨k,hk⟩ := ag_val_fresh agModel hσ hρ "K_SEAF"
        refine ⟨k,a,?_⟩
        change some (ρ ⟨"SUPI",.fresh⟩) = _ ∧ some (ρ ⟨"K_SEAF",.fresh⟩) = _ ∧ some (AgV.kdf (ρ ⟨"K_SEAF",.fresh⟩) (ρ ⟨"SUPI",.fresh⟩)) = _
        erw [ha, hk]; exact ⟨rfl,rfl,rfl⟩
      · exact False.elim (hx g hg hn)

def agActKey (f : AgFact AgV) : Option AgV := f.args[2]?.bind agKeyData

def agCommitGood (f : AgFact AgV) : Prop := f.symbol.name = "Commit" → ∀ k, agActKey f = some k → ∃ n, agSeedOf k = some n
def agPref (r : Rule) (ρ : Var → AgV) (st : Multiset (AgFact AgV)) : Prop := ∀ f ∈ r.prems, agEval agModel ρ f ∈ st

theorem ag_commit_base : ∀ (ρ : Var → AgV) (st : Multiset (AgFact AgV)) r, (r = rule_ue_rcv_ho_cmd_old_kamf ∨ r = rule_ue_rcv_ho_cmd_new_kamf) → agPref r ρ st → (∀ f ∈ st, agWellUE f) → ∃ s u, ρ ⟨"K_AMF",.msg⟩ = agBase s u := by
  intro ρ st r hr hp hw
  let f : Fact := ⟨⟨"St_1_UE",false,11⟩, [.var ⟨"SUPI",.fresh⟩,.var ⟨"GUTI_5G",.fresh⟩,.var ⟨"K_SEAF_initial",.fresh⟩,.var ⟨"K_SEAF",.fresh⟩,.var ⟨"K_AMF",.msg⟩,.var ⟨"K_gNB",.msg⟩,.var ⟨"NH",.msg⟩,.var ⟨"NCC",.msg⟩,.var ⟨"SRAN_ID",.fresh⟩,.var ⟨"CN_ID",.fresh⟩,.var ⟨"HN_ID",.fresh⟩]⟩
  have hf : f ∈ r.prems := by
    rcases hr with rfl | rfl <;> exact Multiset.mem_coe.2 List.mem_cons_self
  obtain ⟨s,u,_,_,hk⟩ := hw _ (hp f hf) rfl
  exact ⟨s,u,Option.some.inj hk⟩

theorem ag_commit_step_good : ∀ r ∈ thy.protocol, ∀ (ρ : Var → AgV) st, agPref r ρ st → (∀ f ∈ st, agWellUE f) → ∀ f ∈ agRA ρ r, agCommitGood f := by
  intro r hr ρ st hp hw f hf hn k hk
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
  rcases ag_commit_sources r hr with rfl | rfl | rfl | rfl | h
  · obtain ⟨s,u,hsu⟩ := ag_commit_base ρ st _ (.inl rfl) hp hw
    simp only [rule_ue_rcv_ho_cmd_old_kamf, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [agEval] at hn
    · change agKeyData (.pair (agP "UE") (.pair (agP "CN") (.pair (agP "K_AMF") (ρ ⟨"K_AMF",.msg⟩)))) = some k at hk
      simp [agKeyData] at hk
      subst k
      exact ⟨s,hsu ▸ rfl⟩
    · change agKeyData (.pair (agP "UE") (.pair (agP "TRAN") (.pair (agP "K_gNB_star") (.kdf (.kdf (ρ ⟨"K_AMF",.msg⟩) (.kdf (ρ ⟨"K_AMF",.msg⟩) (ρ ⟨"NH",.msg⟩))) (ρ ⟨"TRAN_ID",.fresh⟩))))) = some k at hk
      simp [agKeyData, agP] at hk
  · obtain ⟨s,u,hsu⟩ := ag_commit_base ρ st _ (.inr rfl) hp hw
    simp only [rule_ue_rcv_ho_cmd_new_kamf, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [agEval] at hn
    · change agKeyData (.pair (agP "UE") (.pair (agP "CN") (.pair (agP "K_AMF") (.kdf (ρ ⟨"K_AMF",.msg⟩) (agP "0x01"))))) = some k at hk
      simp [agKeyData] at hk
      subst k
      exact ⟨s,hsu ▸ rfl⟩
    · change agKeyData (.pair (agP "UE") (.pair (agP "TRAN") (.pair (agP "K_gNB_star") (.kdf (.kdf (.kdf (ρ ⟨"K_AMF",.msg⟩) (agP "0x01")) (agP "MAX_NAS_COUNT")) (ρ ⟨"TRAN_ID",.fresh⟩))))) = some k at hk
      simp [agKeyData, agP] at hk
  · simp only [rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [agEval] at hn
    change agKeyData (.pair (agP "TRAN") (.pair (agP "UE") (.pair (agP "K_gNB_star") (ρ ⟨"K_gNB_star",.msg⟩)))) = some k at hk
    simp [agKeyData, agP] at hk
  · simp only [rule_cn_rcv_registration_complete_snd_rrc_iai, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [agEval] at hn
    change agKeyData (.pair (agP "CN") (.pair (agP "UE") (.pair (agP "K_AMF") (ρ ⟨"K_AMF",.msg⟩)))) = some k at hk
    simp [agKeyData, agP] at hk
  · exact False.elim (h g hg hn)

theorem ag_commit_good_all : ∀ {st tr ns}, AgRun agModel st tr ns → ∀ a ∈ tr, ∀ f ∈ a, agCommitGood f := by
  intro st tr ns hr
  induction hr with
  | nil => simp
  | fresh n h hn ih =>
    intro a ha f hf
    rw [List.mem_append] at ha
    rcases ha with h | h
    · exact ih a h f hf
    · have : a = 0 := List.mem_singleton.mp h
      subst a; exact (Multiset.notMem_zero _ hf).elim
  | step r σ ρ rest hmem hσ hfix hp hs hper ih =>
    intro a ha f hf
    rw [List.mem_append] at ha
    rcases ha with h | h
    · exact ih a h f hf
    · have : a = agRA ρ r := List.mem_singleton.mp h
      subst a
      exact ag_commit_step_good r hmem ρ _ (ag_mem_prem hs hper) (ag_run_well_ue hp) f hf

theorem ag_one_pos : ∀ (seed : String) (tr : List (Multiset (AgFact AgV))) (i j : Nat) (a b : Multiset (AgFact AgV)), agKeyCount seed tr ≤ 1 → tr[i]? = some a → tr[j]? = some b → 0 < agACount seed a → 0 < agACount seed b → i = j := by
  intro seed tr
  induction tr with
  | nil => intro i j a b h hi; simp at hi
  | cons p ps ih =>
    intro i j a b h hi hj ha hb
    change agACount seed p + agKeyCount seed ps ≤ 1 at h
    have hle : ∀ q : Nat, ∀ z, ps[q]? = some z → agACount seed z ≤ agKeyCount seed ps := by
      intro q z hz
      have hm := List.mem_of_getElem? hz
      clear ih h hi hj ha hb i j a b q hz p
      induction ps with
      | nil => simp at hm
      | cons o os ih =>
        change _ ≤ agACount seed o + agKeyCount seed os
        rcases List.mem_cons.1 hm with rfl | hm
        · omega
        · have := ih hm; omega
    cases i <;> cases j
    · rfl
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi hj
      subst a; have := hle _ _ hj; omega
    · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi hj
      subst b; have := hle _ _ hi; omega
    · apply congrArg Nat.succ
      apply ih _ _ a b (by omega) hi hj ha hb

def agTagged (name : String) (a b q : Term) : Fact := wFact name [a,b,wPair (wP "UE") (wPair (wP "CN") (wPair (wP "K_AMF") q))]

def agAt (tr : List (List Fact)) (i : Nat) (f : Fact) : Prop := ∃ acts, tr[i]? = some acts ∧ ∃ g ∈ acts, Fact.EqE thy.equations thy.sig f g

theorem ag_commit_injective_index : ∀ {st tr ns}, Run thy.equations thy.sig thy.protocol st tr ns → ∀ {i j a b a' b' q}, agAt tr i (agTagged "Commit" a b q) → agAt tr j (agTagged "Commit" a' b' q) → i = j := by
  intro st tr ns hr i j a b a' b' q hi hj
  let ρ : Var → AgV := fun _ => .other
  obtain ⟨cas,_,har⟩ := ag_lift_run agModel agModel_sound ρ hr
  let tr' := tr.map (fun as : List Fact => agInst agModel ρ (as : Multiset Fact))
  change AgRun agModel _ tr' cas at har
  obtain ⟨as,has,g,hg,he⟩ := hi
  obtain ⟨bs,hbs,g',hg',he'⟩ := hj
  have mk : ∀ {i : Nat} {as : List Fact} {a b : Term} {g : Fact}, tr[i]? = some as → g ∈ as → Fact.EqE thy.equations thy.sig (agTagged "Commit" a b q) g →
      tr'[i]? = some (agInst agModel ρ (as : Multiset Fact)) ∧ agEval agModel ρ (agTagged "Commit" a b q) ∈ agInst agModel ρ (as : Multiset Fact) := by
    intro n fs u v f hfs hf hfe
    refine ⟨by simp [tr',List.getElem?_map,hfs],?_⟩
    rw [agEval_eq _ agModel_sound ρ hfe]
    exact Multiset.mem_map.2 ⟨f,Multiset.mem_coe.2 hf,rfl⟩
  obtain ⟨hi',hfi⟩ := mk has hg he
  obtain ⟨hj',hfj⟩ := mk hbs hg' he'
  let qv : AgV := agModel.eval ρ q
  have hshape : ∀ a b, agActKey (agEval agModel ρ (agTagged "Commit" a b q)) = some qv := by
    intro a b
    change (if agP "UE" = agP "UE" ∧ agP "CN" = agP "CN" ∧ agP "K_AMF" = agP "K_AMF" then some qv else none) = some qv
    simp
  obtain ⟨s,hs⟩ := ag_commit_good_all har _ (List.mem_of_getElem? hi') _ hfi rfl qv (hshape _ _)
  have hp : ∀ a b (fs : Multiset (AgFact AgV)), agEval agModel ρ (agTagged "Commit" a b q) ∈ fs → 0 < agACount s fs := by
    intro a b fs hf
    apply Multiset.countP_pos.mpr
    refine ⟨_,hf,?_⟩
    change ((true && ((agActKey (agEval agModel ρ (agTagged "Commit" a b q))).bind agSeedOf == some s)) = true)
    simp [hshape,hs]
  have htotal := ag_credit_all s har
  have hbound : agKeyCount s tr' ≤ 1 := by split at htotal <;> omega
  exact ag_one_pos s tr' i j _ _ hbound hi' hj' (hp a b _ hfi) (hp a' b' _ hfj)

def agOrigin : Prop := ∀ (st : List Fact) (tr : List (List Fact)) ns,
  Run thy.equations thy.sig thy.protocol st tr ns → thy.Admissible (Trace.ofLists tr) →
  ∀ (a b q : Dom thy.sig .msg) i, agAt tr i (agTagged "Commit" a.1 b.1 q.1) →
  (∃ j, agAt tr j (agTagged "Running" b.1 a.1 q.1)) ∨
  (∃ (X data : Dom thy.sig .msg) (k : Nat), agAt tr k (wFact "Rev" [X.1,data.1]) ∧ agAt tr i (wFact "Honest" [X.1]))

def agVal (θ : Valuation thy.sig) (a b q : Dom thy.sig .msg) (i : Dom thy.sig .temp) :=
  (((θ.upd ⟨"a",.msg⟩ a).upd ⟨"b",.msg⟩ b).upd ⟨"q",.msg⟩ q).upd ⟨"i",.temp⟩ i

def agTagForm (name a b q : String) : Fact := agTagged name (.var ⟨a,.msg⟩) (.var ⟨b,.msg⟩) (.var ⟨q,.msg⟩)

theorem ag_formula_from_origin : agOrigin → thy.AllTraces lemma_injectiveagreement_ue_cn_k_amf := by
  intro hor n tr htr had θ
  obtain ⟨st,trl,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).mp htr
  have hlen := congrArg List.length ht
  simp at hlen
  subst n
  have htv : tr = Trace.ofLists trl := Vector.toList_inj.mp (ht.trans (Trace.ofLists_toList _).symm)
  subst tr
  simp only [lemma_injectiveagreement_ue_cn_k_amf, Formula.sat]
  intro a b q i hc
  let v := agVal θ a b q i
  change wxSat trl (agTagForm "Commit" "a" "b" "q") "i" v at hc
  obtain ⟨ix,hit,hi⟩ := (Formula.sat_act _ _ _ _ _ _).mp hc
  have hi' : agAt trl ix (agTagged "Commit" a.1 b.1 q.1) := hi
  rcases hor st trl ns hr had a b q ix hi' with hrun | hrev
  · left
    obtain ⟨j,hj⟩ := hrun
    refine ⟨wTime j, ?_, ?_⟩
    · change wxSat trl (agTagForm "Running" "b" "a" "q") "j" (v.upd ⟨"j",.temp⟩ (wTime j))
      exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨j,rfl,hj⟩
    · rintro ⟨a2,b2,i2,hc2,hn⟩
      let v' := (((v.upd ⟨"j",.temp⟩ (wTime j)).upd ⟨"a2",.msg⟩ a2).upd ⟨"b2",.msg⟩ b2).upd ⟨"i2",.temp⟩ i2
      change ¬ v'.time "i2" = v'.time "i" at hn
      change wxSat trl (agTagForm "Commit" "a2" "b2" "q") "i2" v' at hc2
      obtain ⟨ix2,hit2,hi2⟩ := (Formula.sat_act _ _ _ _ _ _).mp hc2
      have hi2' : agAt trl ix2 (agTagged "Commit" a2.1 b2.1 q.1) := hi2
      have ht' : v'.1 ⟨"i",.temp⟩ = tp ((ix : Rat) + 1) := hit
      exact hn ((Valuation.time_of_eq hit2).trans ((congrArg (fun n : Nat => (n : Rat) + 1) (ag_commit_injective_index hr hi2' hi')).trans (Valuation.time_of_eq ht').symm))
  · right
    obtain ⟨X,data,k,hk,hh⟩ := hrev
    refine ⟨X,data,wTime k, ?_, ?_⟩
    · change wxSat trl (wFact "Rev" [.var ⟨"X",.msg⟩,.var ⟨"data",.msg⟩]) "k" (((v.upd ⟨"X",.msg⟩ X).upd ⟨"data",.msg⟩ data).upd ⟨"k",.temp⟩ (wTime k))
      exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨k,rfl,hk⟩
    · let v' := ((v.upd ⟨"X",.msg⟩ X).upd ⟨"data",.msg⟩ data).upd ⟨"k",.temp⟩ (wTime k)
      change wxSat trl (wFact "Honest" [.var ⟨"X",.msg⟩]) "i" v'
      exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨ix,(show v'.1 ⟨"i",.temp⟩ = _ from hit),hh⟩

theorem ag_origin_from_formula : thy.AllTraces lemma_injectiveagreement_ue_cn_k_amf → agOrigin := by
  intro h st tr ns hr had a b q i hi
  let θ : Valuation thy.sig := ⟨Subst.ofList [],Subst.valuation_ofList _ (by simp)⟩
  let v := agVal θ a b q (wTime i)
  have hh := h _ _ (Theory.traces_of_run hr) had θ
  simp only [lemma_injectiveagreement_ue_cn_k_amf, Formula.sat] at hh
  have ha : wxSat tr (agTagForm "Commit" "a" "b" "q") "i" v := (Formula.sat_act _ _ _ _ _ _).mpr ⟨i,rfl,hi⟩
  rcases hh a b q (wTime i) ha with ⟨j,hj,_⟩ | ⟨X,data,k,hk,hon⟩
  · left
    change wxSat tr (agTagForm "Running" "b" "a" "q") "j" (v.upd ⟨"j",.temp⟩ j) at hj
    obtain ⟨ix,_,hix⟩ := (Formula.sat_act _ _ _ _ _ _).mp hj
    exact ⟨ix,hix⟩
  · right
    let v' := ((v.upd ⟨"X",.msg⟩ X).upd ⟨"data",.msg⟩ data).upd ⟨"k",.temp⟩ k
    change wxSat tr (wFact "Rev" [.var ⟨"X",.msg⟩,.var ⟨"data",.msg⟩]) "k" v' at hk
    change wxSat tr (wFact "Honest" [.var ⟨"X",.msg⟩]) "i" v' at hon
    obtain ⟨ix,_,hix⟩ := (Formula.sat_act _ _ _ _ _ _).mp hk
    obtain ⟨ix',hit,hi'⟩ := (Formula.sat_act _ _ _ _ _ _).mp hon
    change tp ((i : Rat) + 1) = tp ((ix' : Rat) + 1) at hit
    have he : i + 1 = ix' + 1 := by exact_mod_cast (tp_inj.mp hit)
    have : i = ix' := by omega
    subst ix'
    exact ⟨X,data,ix,hix,hi'⟩

theorem ag_origin_iff : thy.AllTraces lemma_injectiveagreement_ue_cn_k_amf ↔ agOrigin := by
  exact ⟨ag_origin_from_formula, ag_formula_from_origin⟩

abbrev HoMsg := {t : Term // msOk t}

def hoSetoid : Setoid HoMsg where
  r a b := EqE thy.equations thy.sig a.1 b.1
  iseqv := ⟨fun _ => .refl _, fun h => .symm h, fun h g => .trans h g⟩

abbrev HoQ := Quotient hoSetoid

noncomputable def hoRep (q : HoQ) : HoMsg := q.out

def hoConst (c : Const) : HoMsg := match c with
  | .pub n => ⟨.const (.pub n), ⟨by simp, rfl⟩⟩
  | .fresh n => ⟨.const (.fresh n), ⟨by simp, rfl⟩⟩
  | .time _ => ⟨.const (.pub ""), ⟨by simp, rfl⟩⟩

noncomputable def hoApp (f : FunctionSymbol) (qs : List HoQ) : HoMsg := by
  classical
  exact if h : f ∈ thy.sig.symbols ∧ f.arity = qs.length then
    ⟨.app f (qs.map (fun q => (hoRep q).1)), ⟨by
      rw [Term.wellSorted_app]
      refine ⟨h.1, by simpa using h.2, ?_⟩
      intro a ha
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨(hoRep q).2.2,(hoRep q).2.1⟩,rfl⟩⟩
    else hoConst (.pub "")

noncomputable def hoQM : Model := ⟨HoQ, fun c => Quotient.mk _ (hoConst c), fun f qs => Quotient.mk _ (hoApp f qs)⟩

theorem ho_app_mk : ∀ (f : FunctionSymbol) (as : List HoMsg) (h : msOk (.app f (as.map Subtype.val))), hoQM.fn f (as.map (Quotient.mk hoSetoid)) = Quotient.mk hoSetoid ⟨.app f (as.map Subtype.val), h⟩ := by
    classical
    intro f as h
    have wf := (Term.wellSorted_app _ _ _).mp h.1
    let qs : List HoQ := as.map (Quotient.mk hoSetoid)
    have hlen : qs.length = as.length := List.length_map _
    have hc : f ∈ thy.sig.symbols ∧ f.arity = qs.length := ⟨wf.1, (wf.2.1.trans (List.length_map _)).trans hlen.symm⟩
    change Quotient.mk hoSetoid (hoApp f qs) = _
    unfold hoApp
    split
    next hh =>
      apply Quotient.sound
      let hq : HoQ → Term := fun q => (hoRep q).1
      change EqE thy.equations thy.sig (.app f (qs.map hq)) (.app f _)
      apply EqE.app f _ _ h.1
      · have he : ∀ (as' : List HoMsg), List.Forall₂ (EqE thy.equations thy.sig) ((as'.map (Quotient.mk hoSetoid)).map hq) (as'.map Subtype.val) := by
          intro as'
          induction as' with
          | nil => exact .nil
          | cons a bs ih => exact .cons (Quotient.exact (Quotient.out_eq (Quotient.mk hoSetoid a))) ih
        exact he as
      · rw [Term.wellSorted_app]
        refine ⟨hc.1,hc.2.trans (List.length_map hq).symm,?_⟩
        intro a ha
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
        exact ⟨(hoRep q).2.2,(hoRep q).2.1⟩
    next hn => exact False.elim (hn hc)

theorem ho_eval_sub : ∀ (ρ : Var → HoQ) (σ : Subst) (hσ : ∀ v, ∃ h : msOk (σ v), ρ v = Quotient.mk hoSetoid ⟨σ v,h⟩) (t : Term), msOk t → ∃ h : msOk (t.subst σ), hoQM.eval ρ t = Quotient.mk hoSetoid ⟨t.subst σ,h⟩ := by
    intro ρ σ hσ
    refine Term.rec (motive_1 := fun t => msOk t → ∃ h : msOk (t.subst σ), hoQM.eval ρ t = Quotient.mk hoSetoid ⟨t.subst σ,h⟩) (motive_2 := fun ts => (∀ t ∈ ts, msOk t) → ∃ (as : List HoMsg), as.map Subtype.val = ts.map (Term.subst σ) ∧ as.map (Quotient.mk hoSetoid) = ts.map (hoQM.eval ρ)) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      cases c with
      | time q => exact False.elim (by have hh := hc.2; contradiction)
      | fresh n => exact ⟨hc,rfl⟩
      | pub n => exact ⟨hc,rfl⟩
    · intro v _
      exact hσ v
    · intro f ts ih ht
      obtain ⟨hf,hl,ha⟩ := (Term.wellSorted_app _ _ _).mp ht.1
      obtain ⟨as,hv,hq⟩ := ih (fun t hm => ⟨(ha t hm).2,(ha t hm).1⟩)
      have hw : msOk (.app f (as.map Subtype.val)) := by
        refine ⟨(Term.wellSorted_app _ _ _).mpr ⟨hf,hl.trans ((List.length_map (Term.subst σ)).symm.trans (congrArg List.length hv.symm)),?_⟩,rfl⟩
        intro a hm
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
        exact ⟨u.2.2,u.2.1⟩
      have hv' : (Term.app f ts).subst σ = .app f (as.map Subtype.val) := by rw [Term.subst_app',hv]
      refine ⟨hv'.symm ▸ hw,?_⟩
      exact (Model.eval_app hoQM ρ f ts).trans ((congrArg (hoQM.fn f) hq.symm).trans ((ho_app_mk f as hw).trans (congrArg (Quotient.mk hoSetoid) (Subtype.ext hv'.symm))))
    · intro _
      exact ⟨[],rfl,rfl⟩
    · intro t ts iht ihs h
      obtain ⟨ht,he⟩ := iht (h t (by simp))
      obtain ⟨as,hv,hq⟩ := ihs (fun t ht => h t (by simp [ht]))
      exact ⟨⟨t.subst σ,ht⟩ :: as, congrArg (List.cons (t.subst σ)) hv, congrArg₂ List.cons he.symm hq⟩

theorem ho_q_sound : hoQM.Satisfies thy.equations := by
    classical
    intro e he ρ
    let σ : Subst := fun v => if v.sort = .msg then (hoRep (ρ v)).1 else v.sort.default
    have hσ : σ.wellSorted thy.sig := by
      intro v
      dsimp [σ]
      split
      next h => exact ⟨(hoRep (ρ v)).2.1,h ▸ (show ((hoRep (ρ v)).1.sort ≼ .msg) = true from (hoRep (ρ v)).2.2)⟩
      next _ => exact ⟨TSort.default_wellSorted _ _, TSort.default_sort _⟩
    let τ : Subst := fun v => (hoRep (ρ v)).1
    have hτ : ∀ v, ∃ h : msOk (τ v), ρ v = Quotient.mk hoSetoid ⟨τ v,h⟩ := fun v => ⟨(hoRep (ρ v)).2,(Quotient.out_eq (ρ v)).symm⟩
    have hw : e.wellSorted thy.sig ∧ msOk e.lhs ∧ msOk e.rhs ∧ e.lhs.subst σ = e.lhs.subst τ ∧ e.rhs.subst σ = e.rhs.subst τ := by
      simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Equation.wellSorted,msOk,thy,Term.wellSorted,Term.sort,σ,τ]
    obtain ⟨hl,hel⟩ := ho_eval_sub ρ τ hτ e.lhs hw.2.1
    obtain ⟨hr,her⟩ := ho_eval_sub ρ τ hτ e.rhs hw.2.2.1
    exact hel.trans ((Quotient.sound (show EqE thy.equations thy.sig (e.lhs.subst τ) (e.rhs.subst τ) from hw.2.2.2.1 ▸ hw.2.2.2.2 ▸ EqE.ax e σ he hw.1 hσ)).trans her.symm)

inductive HoEvent (M : Model) where
  | rule (r : Rule) (ρ : Var → M.V)
  | fresh (n : String)

inductive HoRun (M : Model) : Multiset (AgFact M.V) → List (HoEvent M) → List Const → Prop
  | nil : HoRun M 0 [] []
  | step {s t ns} (r : Rule) (σ : Subst) (ρ : Var → M.V) (rest : Multiset (AgFact M.V)) :
      r ∈ thy.protocol → σ.valuation thy.sig → (∀ v, ρ v = M.eval ρ (σ v)) →
      HoRun M s t ns → s = agLin (agInst M ρ r.prems) + rest →
      (∀ f ∈ agInst M ρ r.prems, f.symbol.persistent = true → f ∈ s) →
      HoRun M (rest + agInst M ρ r.concs) (t ++ [.rule r ρ]) ns
  | fresh {s t ns} (n : String) : HoRun M s t ns → Const.fresh n ∉ ns →
      HoRun M (s + {agFr (M.const (.fresh n))}) (t ++ [.fresh n]) (.fresh n :: ns)

def hoEventActs (M : Model) : HoEvent M → Multiset (AgFact M.V)
  | .rule r ρ => agInst M ρ r.acts
  | .fresh _ => 0

structure HoBoot (V : Type) where
  seed : V
  supi : V
  core : V
  source : V
  pdu : V
  deriving DecidableEq

noncomputable def hoBoot (M : Model) : HoEvent M → Option (HoBoot M.V)
  | .fresh _ => none
  | .rule r ρ => by
    classical
    exact if r = rule_init_UE then
      some ⟨ρ ⟨"K_SEAF",.fresh⟩, ρ ⟨"SUPI",.fresh⟩, ρ ⟨"CN_ID",.fresh⟩, ρ ⟨"SRAN_ID",.fresh⟩, ρ ⟨"PDU_SESSION_ID",.fresh⟩⟩
    else if r = rule_init_next_handover then
      some ⟨ρ ⟨"K_SEAF",.fresh⟩, ρ ⟨"SUPI",.fresh⟩, ρ ⟨"CN_ID",.fresh⟩, ρ ⟨"TRAN_ID",.fresh⟩, ρ ⟨"PDU_SESSION_ID",.fresh⟩⟩
    else none

noncomputable def hoBoots (M : Model) (t : List (HoEvent M)) := t.filterMap (hoBoot M)

def hoFutureArg {V : Type} (f : AgFact V) : Option V :=
  match f.symbol.name with
  | "St_2_CN" | "St_3_CN" | "St_4_CN" | "St_5_CN" | "St_6_CN" | "St_6a_CN" | "St_6b_CN" | "St_7_CN" | "St_8_CN" | "St_9_CN" | "St_10_CN" =>
    f.args[match f.symbol.name with
    | "St_2_CN" => 8 | "St_3_CN" => 9 | "St_4_CN" | "St_5_CN" | "St_6_CN" => 7 | "St_10_CN" => 4 | _ => 8]?
  | _ => none

def hoCredit {V : Type} [DecidableEq V] (seed : Bool) (x : V) (f : AgFact V) : Bool :=
  if f.symbol.name = "Fr" then f.args == [x]
  else !seed && hoFutureArg f == some x

noncomputable def hoDebit (M : Model) [DecidableEq M.V] (seed : Bool) (x : M.V) (e : HoEvent M) : Nat :=
  match hoBoot M e with
  | none => 0
  | some b => if (if seed then b.seed else b.pdu) = x then 1 else 0

noncomputable def hoTally (M : Model) [DecidableEq M.V] (seed : Bool) (x : M.V) (t : List (HoEvent M)) : Nat :=
  (t.map (hoDebit M seed x)).sum

def hoBootName (M : Model) : HoEvent M → Option (HoBoot M.V)
  | .fresh _ => none
  | .rule r ρ =>
    if r.name = "init_UE" then
      some ⟨ρ ⟨"K_SEAF",.fresh⟩, ρ ⟨"SUPI",.fresh⟩, ρ ⟨"CN_ID",.fresh⟩, ρ ⟨"SRAN_ID",.fresh⟩, ρ ⟨"PDU_SESSION_ID",.fresh⟩⟩
    else if r.name = "init_next_handover" then
      some ⟨ρ ⟨"K_SEAF",.fresh⟩, ρ ⟨"SUPI",.fresh⟩, ρ ⟨"CN_ID",.fresh⟩, ρ ⟨"TRAN_ID",.fresh⟩, ρ ⟨"PDU_SESSION_ID",.fresh⟩⟩
    else none

noncomputable def hoSpend (M : Model) [DecidableEq M.V] (seed : Bool) (x : M.V) (e : HoEvent M) : Nat :=
  match hoBootName M e with
  | none => 0
  | some b => if (if seed then b.seed else b.pdu) = x then 1 else 0

noncomputable def hoSpent (M : Model) [DecidableEq M.V] (seed : Bool) (x : M.V) (t : List (HoEvent M)) : Nat :=
  (t.map (hoSpend M seed x)).sum

def hoTokens (M : Model) [DecidableEq M.V] (seed : Bool) (x : M.V) (st : Multiset (AgFact M.V)) : Nat := st.countP (fun f => hoCredit seed x f = true)

theorem ho_credit_rule : ∀ (M : Model) [DecidableEq M.V] (seed : Bool) (x : M.V) (r : Rule) (ρ : Var → M.V), r ∈ thy.protocol → hoTokens M seed x (agInst M ρ r.concs) + hoSpend M seed x (.rule r ρ) ≤ hoTokens M seed x (agLin (agInst M ρ r.prems)) := by
    intro M _ seed x r ρ hr
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals cases seed
      all_goals simp (config := {decide := true}) only [rule_send_secure, rule_receive_secure, rule_secureChannel_compromised_in, rule_secureChannel_compromised_out, rule_init_CN, rule_init_HN, rule_init_RAN, rule_create_UE, rule_init_UE, rule_connect_networks_N2, rule_reveal_sk_HN, rule_reveal_supi, rule_reveal_ltk_k_seaf, rule_reveal_session_key_k_amf, rule_reveal_session_key_k_gnb, rule_reveal_intermediate_key_nh, rule_sran_snd_ho_req, rule_cn_fwd_ho_req_hkd_old_kamf, rule_cn_fwd_ho_req_hkd_new_kamf, rule_tran_rcv_ho_req_snd_ack, rule_cn_rcv_ho_req_ack, rule_cn_snd_ho_cmd, rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, rule_ue_rcv_ho_cmd_old_kamf, rule_ue_rcv_ho_cmd_new_kamf, rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, rule_ue_snd_ho_confirm, rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, rule_cn_rcv_ho_notify, rule_ue_snd_registration_req, rule_tran_fwd_registration_req, rule_cn_rcv_registration_req_snd_registration_accept, rule_cn_snd_identity_req_suci, rule_ue_rcv_identity_req_suci_snd_rsp, rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei, rule_ue_rcv_identity_req_pei_snd_rsp, rule_cn_rcv_identity_rsp_pei_snd_registration_accept, rule_ue_rcv_registration_accept_snd_registration_complete_1, rule_ue_rcv_registration_accept_snd_registration_complete_2, rule_cn_rcv_registration_complete_snd_rrc_iai, rule_tran_rcv_rrc_iai, rule_cn_snd_ue_context_release_cmd, rule_sran_rcv_ue_context_release_cmd_snd_complete, rule_cn_rcv_ue_context_release_complete, rule_init_next_handover, hoTokens, hoSpend, hoBootName, agInst, agLin, Multiset.map_coe, Multiset.filter_coe, Multiset.coe_countP, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, List.countP_cons, List.countP_nil, hoCredit, agEval, hoFutureArg, Model.eval_var, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, beq_iff_eq, List.cons.injEq, and_true, Option.some.injEq, reduceCtorEq, if_false, if_true, Bool.false_eq_true, Nat.zero_add, Nat.add_zero, Nat.zero_le, Nat.le_refl]
      all_goals simp (config := {decide := true}) [List.countP_cons, hoFutureArg, Model.eval_var] <;> omega
    · cases seed <;> exact Nat.zero_le _
    · cases seed <;> exact Nat.zero_le _
    · cases seed <;> exact Nat.zero_le _
    · cases seed <;> exact Nat.zero_le _
    · have hf' := (ms_sym f).mpr hf
      have hn : (MD.fn f).name ≠ "init_UE" ∧ (MD.fn f).name ≠ "init_next_handover" := by
        simp [msSymbols] at hf'
        rcases hf' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hzero : hoSpend M seed x (.rule (MD.fn f) ρ) = 0 := by simp [hoSpend,hoBootName, hn.1,hn.2]
      have hzero' : hoTokens M seed x (agInst M ρ (MD.fn f).concs) = 0 := by cases seed <;> rfl
      rw [hzero,hzero']; exact Nat.zero_le _

theorem ho_credit_run : ∀ (M : Model) [DecidableEq M.V], (∀ {n m : String}, M.const (.fresh n) = M.const (.fresh m) → n = m) → ∀ seed n {st tr ns}, HoRun M st tr ns → hoTokens M seed (M.const (.fresh n)) st + hoSpent M seed (M.const (.fresh n)) tr ≤ if Const.fresh n ∈ ns then 1 else 0 := by
    intro M _ hinj seed n st tr ns hh
    let x := M.const (.fresh n)
    change hoTokens M seed x st + hoSpent M seed x tr ≤ _
    have hadd : ∀ a b, hoTokens M seed x (a+b) = hoTokens M seed x a + hoTokens M seed x b := fun a b => Multiset.countP_add _ a b
    have hsnoc : ∀ t e, hoSpent M seed x (t ++ [e]) = hoSpent M seed x t + hoSpend M seed x e := by intros; simp [hoSpent]
    induction hh with
    | nil => simp [hoTokens,hoSpent]
    | step r σ ρ rest hr hv hρ hh hs hp ih =>
      rw [hadd,hsnoc]
      rw [hs,hadd] at ih
      have hc := ho_credit_rule M seed x r ρ hr
      omega
    | fresh m hh hm ih =>
      rw [hadd,hsnoc]
      have hd : hoSpend M seed x (.fresh m) = 0 := rfl
      rw [hd,Nat.add_zero]
      have he : M.const (.fresh m) = x ↔ m = n := ⟨hinj,by intro h; subst m; rfl⟩
      have ht : hoTokens M seed x {agFr (M.const (.fresh m))} = if m = n then 1 else 0 := by
        change (Multiset.countP (fun f => hoCredit seed x f = true) (([agFr (M.const (.fresh m))] : List _) : Multiset _)) = _
        rw [Multiset.coe_countP,List.countP_cons]
        simp [hoCredit,agFr,he]
      rw [ht]
      by_cases hn : m = n
      · subst m; simp [hm] at ih; simp; omega
      · have hn' : n ≠ m := Ne.symm hn
        simpa [hn,hn'] using ih

noncomputable instance : DecidableEq HoQ := Classical.decEq _

inductive HoV where
  | atom : Const → HoV
  | pair : HoV → HoV → HoV
  | kdf : HoV → HoV → HoV
  | enc : HoV → HoV → HoV
  | aenc : HoV → HoV → HoV
  | pk : HoV → HoV
  | residual : HoQ → HoV

noncomputable instance : DecidableEq HoV := Classical.decEq _

noncomputable def hoQ : HoV → HoQ
  | .atom c => hoQM.const c
  | .pair a b => hoQM.fn ⟨"pair",2⟩ [hoQ a,hoQ b]
  | .kdf a b => hoQM.fn ⟨"KDF",2⟩ [hoQ a,hoQ b]
  | .enc a b => hoQM.fn ⟨"senc",2⟩ [hoQ a,hoQ b]
  | .aenc a b => hoQM.fn ⟨"aenc",2⟩ [hoQ a,hoQ b]
  | .pk a => hoQM.fn ⟨"pk",1⟩ [hoQ a]
  | .residual q => q

noncomputable def hoOp : FunctionSymbol → List HoV → HoV
  | ⟨"pair",2⟩, [a,b] => .pair a b
  | ⟨"fst",1⟩, [.pair a _] => a
  | ⟨"snd",1⟩, [.pair _ b] => b
  | ⟨"KDF",2⟩, [a,b] => .kdf a b
  | ⟨"senc",2⟩, [a,b] => .enc a b
  | ⟨"aenc",2⟩, [a,b] => .aenc a b
  | ⟨"pk",1⟩, [a] => .pk a
  | f@⟨"sdec",2⟩, [.enc a k,b] => if hoQ k = hoQ b then a else .residual (hoQM.fn f [hoQ (.enc a k), hoQ b])
  | f@⟨"adec",2⟩, [.aenc a (.pk k),b] => if hoQ k = hoQ b then a else .residual (hoQM.fn f [hoQ (.aenc a (.pk k)), hoQ b])
  | f, vs => .residual (hoQM.fn f (vs.map hoQ))

noncomputable def hoModel : Model := ⟨HoV, HoV.atom, hoOp⟩
def hoF (n : String) : HoV := .atom (.fresh n)
def hoP (n : String) : HoV := .atom (.pub n)
def hoBase (s u : HoV) := HoV.kdf s u
def hoNew (k : HoV) := HoV.kdf k (hoP "0x01")
def hoGnb (k : HoV) := HoV.kdf k (hoP "MAX_NAS_COUNT")

theorem ho_q_laws : ∀ (x y z : HoQ), hoQM.fn ⟨"fst",1⟩ [hoQM.fn ⟨"pair",2⟩ [x,y]] = x ∧ hoQM.fn ⟨"snd",1⟩ [hoQM.fn ⟨"pair",2⟩ [x,y]] = y ∧ hoQM.fn ⟨"adec",2⟩ [hoQM.fn ⟨"aenc",2⟩ [x,hoQM.fn ⟨"pk",1⟩ [y]],y] = x ∧ hoQM.fn ⟨"sdec",2⟩ [hoQM.fn ⟨"senc",2⟩ [x,y],y] = x ∧ hoQM.fn ⟨"union",2⟩ [x,y] = hoQM.fn ⟨"union",2⟩ [y,x] ∧ hoQM.fn ⟨"union",2⟩ [hoQM.fn ⟨"union",2⟩ [x,y],z] = hoQM.fn ⟨"union",2⟩ [x,hoQM.fn ⟨"union",2⟩ [y,z]] := by
    intro x y z
    let ρ : Var → HoQ := fun v => if v.name = "x.1" then x else if v.name = "x.2" then y else z
    have h : ∀ e ∈ thy.equations, hoQM.eval ρ e.lhs = hoQM.eval ρ e.rhs := fun e he => ho_q_sound e he ρ
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff,or_imp,forall_and,forall_eq] at h
    exact h

theorem ho_sound : hoModel.Satisfies thy.equations := by
    intro e he ρ
    change Var → HoV at ρ
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · change (if hoQ (ρ ⟨"x.2",.msg⟩) = hoQ (ρ ⟨"x.2",.msg⟩) then ρ ⟨"x.1",.msg⟩ else _) = ρ ⟨"x.1",.msg⟩
      simp
    · change (if hoQ (ρ ⟨"x.2",.msg⟩) = hoQ (ρ ⟨"x.2",.msg⟩) then ρ ⟨"x.1",.msg⟩ else _) = ρ ⟨"x.1",.msg⟩
      simp
    · exact congrArg HoV.residual (ho_q_laws (hoQ (ρ ⟨"x.1",.msg⟩)) (hoQ (ρ ⟨"x.2",.msg⟩)) (hoQ (ρ ⟨"x.3",.msg⟩))).2.2.2.2.1
    · exact congrArg HoV.residual (ho_q_laws (hoQ (ρ ⟨"x.1",.msg⟩)) (hoQ (ρ ⟨"x.2",.msg⟩)) (hoQ (ρ ⟨"x.3",.msg⟩))).2.2.2.2.2

theorem ho_op_q : ∀ (f : FunctionSymbol) (vs : List HoV), hoQ (hoOp f vs) = hoQM.fn f (vs.map hoQ) := by
    intro f vs
    unfold hoOp
    split <;> try rfl
    · exact (ho_q_laws _ _ (hoQM.const (.pub ""))).1.symm
    · exact (ho_q_laws _ _ (hoQM.const (.pub ""))).2.1.symm
    · split
      next h =>
        rename_i a k b
        exact (ho_q_laws (hoQ a) (hoQ k) (hoQM.const (.pub ""))).2.2.2.1.symm.trans (congrArg (fun (v : HoQ) => hoQM.fn ⟨"sdec",2⟩ [hoQ (.enc a k),v]) h)
      next h => rfl
    · split
      next h =>
        rename_i a k b
        exact (ho_q_laws (hoQ a) (hoQ k) (hoQM.const (.pub ""))).2.2.1.symm.trans (congrArg (fun (v : HoQ) => hoQM.fn ⟨"adec",2⟩ [hoQ (.aenc a (.pk k)),v]) h)
      next h => rfl

theorem ho_eval_q : ∀ (ρ : Var → HoV) (t : Term), hoQ (hoModel.eval ρ t) = hoQM.eval (fun v => hoQ (ρ v)) t := by
    intro ρ
    refine Term.rec (motive_1 := fun t => hoQ (hoModel.eval ρ t) = hoQM.eval (fun v => hoQ (ρ v)) t) (motive_2 := fun ts => (ts.map (fun t => hoQ (hoModel.eval ρ t))) = ts.map (hoQM.eval (fun v => hoQ (ρ v)))) ?_ ?_ ?_ ?_ ?_
    · intro c; cases c <;> rfl
    · intro v; rfl
    · intro f ts ih
      refine (congrArg hoQ (Model.eval_app hoModel ρ f ts)).trans ((ho_op_q f _).trans ?_)
      exact (congrArg (fun (l : List HoQ) => hoQM.fn f l) (List.map_map.trans ih)).trans (Model.eval_app hoQM (fun v => hoQ (ρ v)) f ts).symm
    · rfl
    · intro t ts iht ihs; exact congrArg₂ List.cons iht ihs

theorem ho_ground_subst_id : ∀ (σ : Subst) (t : Term), t.isGround = true → t.subst σ = t := by
    intro σ
    refine Term.rec (motive_1 := fun t => t.isGround = true → t.subst σ = t) (motive_2 := fun ts => Term.isGroundList ts = true → Term.substList σ ts = ts) ?_ ?_ ?_ ?_ ?_
    · intro c _; rfl
    · intro v h; contradiction
    · intro f ts ih h; exact congrArg (Term.app f) (ih h)
    · intro _; rfl
    · intro t ts iht ihs h
      change (t.isGround && Term.isGroundList ts) = true at h
      simp only [Bool.and_eq_true] at h
      exact congrArg₂ List.cons (iht h.1) (ihs h.2)

theorem ho_reflect : ∀ {t u : Term}, msOk t → msOk u → t.isGround = true → u.isGround = true → hoModel.eval (fun _ => hoP "") t = hoModel.eval (fun _ => hoP "") u → EqE thy.equations thy.sig t u := by
    intro t u ht hu htg hug he
    let σ : Subst := fun _ => wP ""
    let ρ : Var → HoQ := fun _ => hoQ (hoP "")
    have hσ : ∀ v, ∃ h : msOk (σ v), ρ v = Quotient.mk hoSetoid ⟨σ v,h⟩ := fun _ => ⟨(hoConst (.pub "")).2,rfl⟩
    obtain ⟨ht',hqt⟩ := ho_eval_sub ρ σ hσ t ht
    obtain ⟨hu',hqu⟩ := ho_eval_sub ρ σ hσ u hu
    have he' := (ho_eval_q (fun _ => hoP "") t).symm.trans ((congrArg hoQ he).trans (ho_eval_q (fun _ => hoP "") u))
    have hh := hqt.symm.trans (he'.trans hqu)
    have heq : EqE thy.equations thy.sig (t.subst σ) (u.subst σ) := Quotient.exact hh
    rwa [ho_ground_subst_id σ t htg, ho_ground_subst_id σ u hug] at heq

theorem ho_record_step : ∀ (M : Model) (hM : M.Satisfies thy.equations) (τ : Var → M.V) {S S' acts : List Fact} {tr ns ri}, HoRun M (agInst M τ ↑S) tr ns → LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = (acts : Multiset Fact) → (∀ x, ¬ NewFresh ↑S ↑S' x) → ∃ e, hoEventActs M e = agInst M τ ↑acts ∧ HoRun M (agInst M τ ↑S') (tr ++ [e]) ns := by
    intro M hM τ S S' acts tr ns ri hp hs ha hn
    classical
    obtain ⟨r,⟨r0,h0,σ,hσ,rfl⟩, hg,he,hfr,hS',hle,hpers⟩ := hs
    rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hS'
    rcases h0 with h0 | h0
    · let ρ : Var → M.V := fun v => M.eval τ (σ v)
      have hfix : ∀ v, ρ v = M.eval ρ (σ v) := fun v => agEval_ground M τ ρ (σ v) (hσ.1 v)
      have hpre : agInst M τ ri.prems = agInst M ρ r0.prems := (agInst_eq M hM τ he.2.1).trans (agInst_subst M τ σ _)
      have hacts : agInst M τ ↑acts = agInst M ρ r0.acts := (congrArg (agInst M τ) ha.symm).trans ((agInst_eq M hM τ he.2.2.1).trans (agInst_subst M τ σ _))
      have hconc : agInst M τ ri.concs = agInst M ρ r0.concs := (agInst_eq M hM τ he.2.2.2).trans (agInst_subst M τ σ _)
      let rest : FactMultiset := ↑S - lfacts ri.prems
      have hrest : (S : FactMultiset) = lfacts ri.prems + rest := by
        rw [Multiset.add_comm]; exact (Multiset.sub_add_cancel hle).symm
      have hrest' : agInst M τ ↑S = agLin (agInst M ρ r0.prems) + agInst M τ rest := by
        calc
          _ = agInst M τ (lfacts ri.prems + rest) := congrArg _ hrest
          _ = _ := by rw [show agInst M τ (lfacts ri.prems + rest) = agInst M τ (lfacts ri.prems) + agInst M τ rest from Multiset.map_add _ _ _, agInst_lin, hpre]
      have hh : agInst M τ ↑S' = agInst M τ rest + agInst M ρ r0.concs := by
        rw [hS']; change agInst M τ (rest + ri.concs) = _
        rw [show agInst M τ (rest + ri.concs) = agInst M τ rest + agInst M τ ri.concs from Multiset.map_add _ _ _, hconc]
      refine ⟨.rule r0 ρ,hacts.symm,?_⟩
      rw [hh]
      refine .step r0 σ ρ _ h0 hσ hfix hp hrest' ?_
      intro f hf hfp
      rw [← hpre] at hf
      obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hf
      exact Multiset.mem_map.2 ⟨g,hpers (Multiset.mem_filter.2 ⟨hg,hfp⟩),rfl⟩
    · have her := hfr ⟨r0,h0,σ,hσ,rfl⟩
      rw [Set.mem_singleton_iff] at h0
      subst r0
      have hri : ri = ⟨"Fresh",0,0,{frFact (σ ⟨"x",.fresh⟩)}⟩ := her
      rw [hri] at hS'
      simp [lfacts] at hS'
      have hh : NewFresh (↑S) (↑S') (σ ⟨"x",.fresh⟩) := by
        rw [newFresh_iff, hS', Multiset.add_comm, Multiset.add_sub_cancel_right]
      exact False.elim (hn _ hh)

theorem ho_record_fresh : ∀ (M : Model) (hM : M.Satisfies thy.equations) (τ : Var → M.V) {S S' acts : List Fact} {tr ns ri x}, HoRun M (agInst M τ ↑S) tr ns → LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = (acts : Multiset Fact) → NewFresh ↑S ↑S' x → x ∉ ns.map Term.const → ∃ n, wF n = x ∧ hoEventActs M (.fresh n) = agInst M τ ↑acts ∧ HoRun M (agInst M τ ↑S') (tr ++ [.fresh n]) (.fresh n :: ns) := by
    intro M hM τ S S' acts tr ns ri x hp hs ha hx hn
    classical
    obtain ⟨r,⟨r0,h0,σ,hσ,rfl⟩, hg,he,hfr,hS',hle,hpers⟩ := hs
    rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hS'
    rcases h0 with h0 | h0
    · exfalso
      have hc : ∀ c ∈ ri.concs, c.symbol.name ≠ "Fr" := by
        intro c hmc
        obtain ⟨g,hg,hcg⟩ := he.2.2.2.mem hmc
        obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.1 hg
        rw [hcg.1, Fact.subst_symbol]
        obtain ⟨_,cs,_,hcs,_,hn⟩ := ms_rule_clean r0 h0
        rw [hcs, Multiset.mem_coe] at hf
        simpa using (List.all_eq_true.1 hn f hf)
      exact LStep.not_newFresh ⟨_,⟨r0,Or.inl h0,σ,hσ,rfl⟩,hg,he,hfr,by rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)]; exact hS',hle,hpers⟩ hc x hx
    · have her := hfr ⟨r0,h0,σ,hσ,rfl⟩
      rw [Set.mem_singleton_iff] at h0
      subst r0
      obtain ⟨n,hnv⟩ := agFresh_of_val hσ ⟨"x",.fresh⟩ rfl
      have hri : ri = ⟨"Fresh",0,0,{frFact (wF n)}⟩ := her.trans (by simp [freshRule, Rule.subst, Fact.subst, frFact, hnv])
      rw [hri] at hS' ha
      simp [lfacts] at hS'
      have hxe : wF n = x := by
        rw [newFresh_iff, hS', Multiset.add_comm, Multiset.add_sub_cancel_right] at hx
        simpa [frFact] using hx
      refine ⟨n,hxe,by rw [← ha]; rfl,?_⟩
      rw [hS']
      unfold agInst
      rw [Multiset.map_add, Multiset.map_singleton]
      exact HoRun.fresh n hp (fun H => hn (hxe ▸ List.mem_map.mpr ⟨.fresh n,H,rfl⟩))

theorem ho_record_run : ∀ (M : Model) (hM : M.Satisfies thy.equations) (τ : Var → M.V) {s : List Fact} {t : List (List Fact)} {ns : List Term}, Run thy.equations thy.sig thy.protocol s t ns → ∃ cs es, ns = cs.map Term.const ∧ HoRun M (agInst M τ ↑s) es cs ∧ es.map (hoEventActs M) = t.map (fun as : List Fact => agInst M τ (as : Multiset Fact)) := by
    intro M hM τ s t ns hr
    induction hr with
    | nil => exact ⟨[],[],rfl,.nil,rfl⟩
    | step acts hp hs ha hn ih =>
      obtain ⟨cs,es,rfl,hcs,he⟩ := ih
      obtain ⟨e,hea,her⟩ := ho_record_step M hM τ hcs hs ha hn
      exact ⟨cs,es ++ [e],rfl,her,by simp only [List.map_append,List.map_cons,List.map_nil,he,hea]⟩
    | fresh acts x hp hs ha hf hn ih =>
      obtain ⟨cs,es,rfl,hcs,he⟩ := ih
      obtain ⟨n,rfl,hea,her⟩ := ho_record_fresh M hM τ hcs hs ha hf hn
      exact ⟨.fresh n :: cs,es ++ [.fresh n],rfl,her,by simp only [List.map_append,List.map_cons,List.map_nil,he,hea]⟩

theorem ho_boot_unique : ∀ (M : Model) [DecidableEq M.V], (∀ {n m : String}, M.const (.fresh n) = M.const (.fresh m) → n = m) → ∀ {st tr ns}, HoRun M st tr ns → ∀ (seed : Bool) (n : String) {e₁ e₂ : HoEvent M} {a b : HoBoot M.V}, e₁ ∈ tr → e₂ ∈ tr → hoBootName M e₁ = some a → hoBootName M e₂ = some b → (if seed then a.seed else a.pdu) = M.const (.fresh n) → (if seed then b.seed else b.pdu) = M.const (.fresh n) → a = b := by
    intro M _ hi st tr ns hr seed n e₁ e₂ a b h₁ h₂ ha hb hx hy
    have hbound := ho_credit_run M hi seed n hr
    have hle : hoSpent M seed (M.const (.fresh n)) tr ≤ 1 := by split at hbound <;> omega
    let d := hoSpend M seed (M.const (.fresh n))
    have hd₁ : d e₁ = 1 := by simp [d,hoSpend,ha,hx]
    have hd₂ : d e₂ = 1 := by simp [d,hoSpend,hb,hy]
    have lbound : ∀ (l : List Nat) (m : Nat), m ∈ l → m ≤ l.sum := by
      intro l m
      induction l with
      | nil => simp
      | cons a l ih =>
        intro h
        rcases List.mem_cons.mp h with rfl | h
        · simp
        · have := ih h
          simp only [List.sum_cons]; omega
    have helper : ∀ (l : List (HoEvent M)), (l.map d).sum ≤ 1 → e₁ ∈ l → e₂ ∈ l → e₁ = e₂ := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih =>
        intro hs hp hq
        simp only [List.map_cons,List.sum_cons] at hs
        rcases List.mem_cons.mp hp with rfl | h₁'
        · rcases List.mem_cons.mp hq with rfl | h₂'
          · rfl
          · have := lbound (l.map d) (d e₂) (List.mem_map_of_mem h₂')
            omega
        · rcases List.mem_cons.mp hq with rfl | h₂'
          · have := lbound (l.map d) (d e₁) (List.mem_map_of_mem h₁')
            omega
          · exact ih (by omega) h₁' h₂'
    have he := helper tr hle h₁ h₂
    exact Option.some.inj (ha.symm.trans (he ▸ hb))

def hoBootRel (b : HoBoot HoV) (f : AgFact HoV) : Prop :=
  let k := hoBase b.seed b.supi
  let g := hoGnb k
  match f.symbol.name, f.args with
  | "St_1_UE", [u,guti,initial,s,amf,gnb,nh,ncc,a,c,hn] =>
    u = b.supi ∧ s = b.seed ∧ amf = k ∧ gnb = g ∧ nh = g ∧ ncc = hoP "0" ∧ a = b.source ∧ c = b.core
  | "St_1_SRAN", [a,gnb,p,t] | "St_2_SRAN", [a,gnb,t,p] =>
    a = b.source ∧ gnb = g ∧ p = b.pdu
  | "St_1_CN", [c,s,amf,a,t,p,nh,ncc,hn] =>
    c = b.core ∧ s = b.seed ∧ amf = k ∧ a = b.source ∧ p = b.pdu ∧ nh = .kdf k g ∧ ncc = hoP "0"
  | _, _ => False

def hoStartup (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  f.symbol.name ∈ (["St_1_UE","St_1_SRAN","St_2_SRAN","St_1_CN"] : List String) →
  ∃ e ∈ es, ∃ b, hoBootName hoModel e = some b ∧ hoBootRel b f

abbrev hoFVar (name : String) : Term := .var ⟨name,.fresh⟩
abbrev hoMVar (name : String) : Term := .var ⟨name,.msg⟩
noncomputable abbrev hoRf (ρ : Var → HoV) (r : Rule) := agInst hoModel ρ r.concs
noncomputable abbrev hoRa (ρ : Var → HoV) (r : Rule) := agInst hoModel ρ r.acts
abbrev hoPref (r : Rule) (ρ : Var → HoV) (st : Multiset (AgFact HoV)) : Prop := ∀ f ∈ r.prems, agEval hoModel ρ f ∈ st

theorem ho_startup_sources : ∀ r ∈ thy.protocol, r = rule_init_UE ∨ r = rule_init_next_handover ∨ r = rule_sran_snd_ho_req ∨ ∀ f ∈ r.concs, f.symbol.name ∉ (["St_1_UE","St_1_SRAN","St_2_SRAN","St_1_CN"] : List String) := by
    intro r hr
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (by decide)))
    · exact .inr (.inr (.inr (by decide)))
    · exact .inr (.inr (.inr (by decide)))
    · exact .inr (.inr (.inr (by decide)))
    · exact .inr (.inr (.inr (by decide)))
    · refine .inr (.inr (.inr ?_))
      intro g hg
      have h : g = kFact (.app f (MD.args f.arity)) := Multiset.mem_singleton.mp hg
      subst g
      change "K" ∉ (["St_1_UE","St_1_SRAN","St_2_SRAN","St_1_CN"] : List String)
      decide

theorem ho_startup_step : ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV) (st : Multiset (AgFact HoV)) es, hoPref r ρ st → (∀ f ∈ st, hoStartup es f) → ∀ f ∈ hoRf ρ r, hoStartup (es ++ [.rule r ρ]) f := by
    intro r hr ρ st es hp ih f hf hn
    obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hf
    rcases ho_startup_sources r hr with rfl | rfl | rfl | h
    · refine ⟨.rule rule_init_UE ρ,by simp,⟨ρ ⟨"K_SEAF",.fresh⟩,ρ ⟨"SUPI",.fresh⟩,ρ ⟨"CN_ID",.fresh⟩,ρ ⟨"SRAN_ID",.fresh⟩,ρ ⟨"PDU_SESSION_ID",.fresh⟩⟩,rfl,?_⟩
      simp only [rule_init_UE,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) [agEval] at hn
      · exact ⟨rfl,rfl,rfl⟩
      · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · refine ⟨.rule rule_init_next_handover ρ,by simp,⟨ρ ⟨"K_SEAF",.fresh⟩,ρ ⟨"SUPI",.fresh⟩,ρ ⟨"CN_ID",.fresh⟩,ρ ⟨"TRAN_ID",.fresh⟩,ρ ⟨"PDU_SESSION_ID",.fresh⟩⟩,rfl,?_⟩
      simp only [rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) [agEval] at hn
      · exact ⟨rfl,rfl,rfl⟩
      · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · let p : Fact := wFact "St_1_SRAN" [hoFVar "SRAN_ID",hoMVar "K_gNB",hoFVar "PDU_SESSION_ID",hoFVar "TRAN_ID"]
      have hpm := hp p (by decide)
      have hpn : (agEval hoModel ρ p).symbol.name ∈ (["St_1_UE","St_1_SRAN","St_2_SRAN","St_1_CN"] : List String) := by change "St_1_SRAN" ∈ _; simp
      obtain ⟨e,he,b,hb,hh⟩ := ih _ hpm hpn
      refine ⟨e,List.mem_append_left _ he,b,hb,?_⟩
      simp only [rule_sran_snd_ho_req,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl
      · exact hh
      · simp (config := {decide := true}) [agEval] at hn
    · exact (h g hg hn).elim

theorem ho_startup_run : ∀ {st es ns}, HoRun hoModel st es ns → ∀ f ∈ st, hoStartup es f := by
    intro st es ns h
    have mono : ∀ {es f e}, hoStartup es f → hoStartup (es ++ [e]) f := by
      rintro es f e h hn
      obtain ⟨e',he',b,hb,hr⟩ := h hn
      exact ⟨e',List.mem_append_left _ he',b,hb,hr⟩
    induction h with
    | nil => simp
    | step r σ ρ rest hr hσ hρ h hs hp ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with hrest | hc
      · exact mono (ih f (by rw [hs]; exact Multiset.mem_add.mpr (.inr hrest)))
      · exact ho_startup_step r hr ρ _ _ (ag_mem_prem hs hp) ih f hc
    | fresh n h hn ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with h | h
      · exact mono (ih f h)
      · have hf' := Multiset.mem_singleton.mp h
        subst f
        intro hf
        change "Fr" ∈ (["St_1_UE","St_1_SRAN","St_2_SRAN","St_1_CN"] : List String) at hf
        exact False.elim ((by decide : "Fr" ∉ (["St_1_UE","St_1_SRAN","St_2_SRAN","St_1_CN"] : List String)) hf)

theorem ho_rule_act_template : ∀ r ∈ thy.protocol, ∀ f ∈ r.acts, ∀ t ∈ f.args, msTemplate t = true := by
    intro r hr
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals simp (config := {decide := true}) only [rule_send_secure, rule_receive_secure, rule_secureChannel_compromised_in, rule_secureChannel_compromised_out, rule_init_CN, rule_init_HN, rule_init_RAN, rule_create_UE, rule_init_UE, rule_connect_networks_N2, rule_reveal_sk_HN, rule_reveal_supi, rule_reveal_ltk_k_seaf, rule_reveal_session_key_k_amf, rule_reveal_session_key_k_gnb, rule_reveal_intermediate_key_nh, rule_sran_snd_ho_req, rule_cn_fwd_ho_req_hkd_old_kamf, rule_cn_fwd_ho_req_hkd_new_kamf, rule_tran_rcv_ho_req_snd_ack, rule_cn_rcv_ho_req_ack, rule_cn_snd_ho_cmd, rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer, rule_ue_rcv_ho_cmd_old_kamf, rule_ue_rcv_ho_cmd_new_kamf, rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer, rule_ue_snd_ho_confirm, rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify, rule_cn_rcv_ho_notify, rule_ue_snd_registration_req, rule_tran_fwd_registration_req, rule_cn_rcv_registration_req_snd_registration_accept, rule_cn_snd_identity_req_suci, rule_ue_rcv_identity_req_suci_snd_rsp, rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei, rule_ue_rcv_identity_req_pei_snd_rsp, rule_cn_rcv_identity_rsp_pei_snd_registration_accept, rule_ue_rcv_registration_accept_snd_registration_complete_1, rule_ue_rcv_registration_accept_snd_registration_complete_2, rule_cn_rcv_registration_complete_snd_rrc_iai, rule_tran_rcv_rrc_iai, rule_cn_snd_ue_context_release_cmd, rule_sran_rcv_ue_context_release_cmd_snd_complete, rule_cn_rcv_ue_context_release_complete, rule_init_next_handover, Multiset.mem_coe, List.forall_mem_cons, List.not_mem_nil, forall_const, IsEmpty.forall_iff, false_implies, and_true, msTemplate, List.map_cons,List.map_nil,List.all_cons,List.all_nil, id, msSymbols]
      all_goals simp (config := {decide := true})
    · exact fun _ h => False.elim (Multiset.notMem_zero _ h)
    · simp (config := {decide := true}) [MD.inn,kFact,MD.x,msTemplate]
    · exact fun _ h => False.elim (Multiset.notMem_zero _ h)
    · exact fun _ h => False.elim (Multiset.notMem_zero _ h)
    · exact fun _ h => False.elim (Multiset.notMem_zero _ h)

theorem ho_action_outcome : ∀ {S S' : List Fact} {ri : Rule} {acts : List Fact}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = (acts : Multiset Fact) → ∀ f ∈ acts, f.isGround ∧ ∀ t ∈ f.args, msOk t := by
    intro S S' ri acts h ha f hf
    obtain ⟨r,⟨r₀,h₀,σ,hσ,rfl⟩,hgr,he,hfr,_,_,_⟩ := h
    have hm : f ∈ ri.acts := by rw [ha]; exact Multiset.mem_coe.mpr hf
    refine ⟨hgr f (by simp [hm]),?_⟩
    rcases h₀ with h₀ | h₀
    · obtain ⟨g,hg,hfg⟩ := he.2.2.1.mem hm
      obtain ⟨g₀,hg₀,rfl⟩ := Multiset.mem_map.mp hg
      have left : ∀ {xs ys : List Term}, List.Forall₂ (EqE thy.equations thy.sig) xs ys → ∀ t ∈ xs, ∃ u ∈ ys, EqE thy.equations thy.sig t u := by
        intro xs ys hs
        induction hs with
        | nil => simp
        | @cons a b l m hab hl ih =>
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨b,by simp,hab⟩
          · obtain ⟨u,hu,he⟩ := ih t ht
            exact ⟨u,List.mem_cons_of_mem _ hu,he⟩
      intro t ht
      obtain ⟨u,hu,heq⟩ := left hfg.2 t ht
      obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.mp hu
      have hp := ho_rule_act_template r₀ h₀ g₀ hg₀ u₀ hu₀
      apply ms_can_ok heq.symm
      refine ms_template_ok σ u₀ hp ?_
      intro v hv
      have hs := ms_template_vars u₀ hp v hv
      exact ⟨(hσ.2 v).1,ms_sort_trans _ _ _ (hσ.2 v).2 hs⟩
    · rw [Set.mem_singleton_iff] at h₀
      subst r₀
      rw [hfr ⟨freshRule,rfl,σ,hσ,rfl⟩] at hm
      exact False.elim (Multiset.notMem_zero _ hm)

theorem ho_run_well_acts : ∀ {s t ns}, Run thy.equations thy.sig thy.protocol s t ns → ∀ acts ∈ t, ∀ f ∈ acts, f.isGround ∧ ∀ x ∈ f.args, msOk x := by
    intro s t ns h
    induction h with
    | nil => simp
    | step acts hp hs ha hn ih =>
      intro a ha' f hf
      rcases List.mem_append.mp ha' with h | h
      · exact ih a h f hf
      · have he := List.mem_singleton.mp h
        subst a
        exact ho_action_outcome hs ha f hf
    | fresh acts x hp hs ha hf hn ih =>
      intro a ha' f hf'
      rcases List.mem_append.mp ha' with h | h
      · exact ih a h f hf'
      · have he := List.mem_singleton.mp h
        subst a
        exact ho_action_outcome hs ha f hf'

def hoGoodFact (f : Fact) : Prop := f.isGround ∧ ∀ x ∈ f.args, msOk x

noncomputable abbrev hoEval := agEval hoModel (fun _ => hoP "")
noncomputable abbrev hoEvalMs := agInst hoModel (fun _ => hoP "")

def hoAFact (name : String) (vs : List HoV) : AgFact HoV := ⟨⟨name,false,vs.length⟩,vs⟩
def hoTag (k : HoV) := HoV.pair (hoP "UE") (.pair (hoP "CN") (.pair (hoP "K_AMF") k))
def hoSigned (name : String) (a b k : HoV) : AgFact HoV := hoAFact name [a,b,hoTag k]

def hoAbstractOrigin : Prop := ∀ (st : Multiset (AgFact HoV)) es ns, HoRun hoModel st es ns →
  ∀ (e : HoEvent hoModel) (a b k : HoV), e ∈ es → hoSigned "Commit" a b k ∈ hoEventActs hoModel e →
  (∃ e' ∈ es, hoSigned "Running" b a k ∈ hoEventActs hoModel e') ∨
  (∃ e' ∈ es, ∃ x d, hoAFact "Rev" [x,d] ∈ hoEventActs hoModel e' ∧ hoAFact "Honest" [x] ∈ hoEventActs hoModel e)

theorem ho_fact_reflect : ∀ {f g}, hoGoodFact f → hoGoodFact g → hoEval f = hoEval g → Fact.EqE thy.equations thy.sig f g := by
    intro f g hf hg he
    refine ⟨congrArg AgFact.symbol he,?_⟩
    have hh := congrArg AgFact.args he
    change f.args.map (hoModel.eval (fun _ => hoP "")) = g.args.map (hoModel.eval (fun _ => hoP "")) at hh
    have haux : ∀ (xs ys : List Term), (∀ t ∈ xs, t.isGround = true ∧ msOk t) → (∀ t ∈ ys, t.isGround = true ∧ msOk t) → xs.map (hoModel.eval (fun _ => hoP "")) = ys.map (hoModel.eval (fun _ => hoP "")) → List.Forall₂ (EqE thy.equations thy.sig) xs ys := by
      intro xs
      induction xs with
      | nil => intro ys; cases ys <;> simp
      | cons x xs ih =>
        intro ys hx hy hm
        cases ys with
        | nil => contradiction
        | cons y ys =>
          have hm' := List.cons.inj hm
          have h1 := hx x (by simp)
          have h2 := hy y (by simp)
          exact .cons (ho_reflect h1.2 h2.2 h1.1 h2.1 hm'.1) (ih ys (fun t ht => hx t (by simp [ht])) (fun t ht => hy t (by simp [ht])) hm'.2)
    exact haux _ _ (fun t ht => ⟨hf.1 t ht,hf.2 t ht⟩) (fun t ht => ⟨hg.1 t ht,hg.2 t ht⟩) hh

theorem ho_event_index : ∀ {es : List (HoEvent hoModel)} {tr : List (List Fact)}, es.map (hoEventActs hoModel) = tr.map (fun as : List Fact => hoEvalMs (as : Multiset Fact)) → ∀ {i : Nat} {e : HoEvent hoModel} {as : List Fact}, es[i]? = some e → tr[i]? = some as → hoEventActs hoModel e = hoEvalMs (as : Multiset Fact) := by
    intro es tr h i e as he ha
    have hh := congrArg (fun l : List (Multiset (AgFact HoV)) => l[i]?) h
    change (es.map (hoEventActs hoModel))[i]? = (tr.map (fun as : List Fact => hoEvalMs (as : Multiset Fact)))[i]? at hh
    simp only [List.getElem?_map,he,ha,Option.map_some,Option.some.injEq] at hh
    exact hh

theorem ho_event_trace : ∀ {es : List (HoEvent hoModel)} {tr : List (List Fact)}, es.map (hoEventActs hoModel) = tr.map (fun as : List Fact => hoEvalMs (as : Multiset Fact)) → es.length = tr.length := by
    intro es tr h
    have hh := congrArg List.length h
    change (es.map (hoEventActs hoModel)).length = (tr.map (fun as : List Fact => hoEvalMs (as : Multiset Fact))).length at hh
    rwa [List.length_map,List.length_map] at hh

theorem ho_read_event : ∀ {es : List (HoEvent hoModel)} {tr : List (List Fact)}, es.map (hoEventActs hoModel) = tr.map (fun as : List Fact => hoEvalMs (as : Multiset Fact)) → ∀ {i : Nat} {e : HoEvent hoModel} {f : AgFact HoV}, es[i]? = some e → f ∈ hoEventActs hoModel e → ∃ as g, tr[i]? = some as ∧ g ∈ as ∧ hoEval g = f := by
    intro es tr he i e f hi hf
    obtain ⟨hn,_⟩ := List.getElem?_eq_some_iff.mp hi
    have hi' : i < tr.length := (ho_event_trace he) ▸ hn
    have ht : tr[i]? = some tr[i] := List.getElem?_eq_getElem hi'
    have hh := ho_event_index he hi ht
    rw [hh] at hf
    obtain ⟨g,hg,hgf⟩ := Multiset.mem_map.mp hf
    exact ⟨tr[i],g,ht,Multiset.mem_coe.mp hg,hgf⟩

theorem ho_tag_good : ∀ (name : String) (a b q : Dom thy.sig .msg), hoGoodFact (agTagged name a.1 b.1 q.1) := by
    intro name a b q
    have hg := fun x : Dom thy.sig .msg => x.2.1.2
    have hw := fun x : Dom thy.sig .msg => x.2.2
    have hs := fun x : Dom thy.sig .msg => x.2.1.1
    constructor
    · simp [Fact.isGround,agTagged,wFact,wPair,wBin,wP,hg]
    · simp [agTagged,wFact,wPair,wBin,wP,msOk,Term.wellSorted,thy,hw,hs]
      exact ⟨hw a,hw b,hw q⟩

theorem ho_rev_read : ∀ {f : Fact} {x d : HoV}, hoEval f = hoAFact "Rev" [x,d] → ∃ u v, f = wFact "Rev" [u,v] ∧ hoModel.eval (fun _ => hoP "") u = x ∧ hoModel.eval (fun _ => hoP "") v = d := by
    intro f x d h
    have hs : f.symbol = ⟨"Rev",false,2⟩ := congrArg AgFact.symbol h
    have hargs : f.args.map (hoModel.eval (fun _ => hoP "")) = [x,d] := congrArg AgFact.args h
    cases f with
    | mk sym args =>
      change sym = _ at hs
      subst sym
      change args.map _ = _ at hargs
      rcases args with a | ⟨a,as⟩
      · contradiction
      rcases as with as | ⟨b,bs⟩
      · have hh := (List.cons.inj hargs).2; contradiction
      cases bs with
      | nil =>
        have hh := List.cons.inj hargs
        exact ⟨a,b,rfl,hh.1,(List.cons.inj hh.2).1⟩
      | cons c cs =>
        have hh := (List.cons.inj (List.cons.inj hargs).2).2
        change _ :: _ = [] at hh
        contradiction

theorem ho_origin_reduce : hoAbstractOrigin → thy.AllTraces lemma_injectiveagreement_ue_cn_k_amf := by
    intro h
    apply ag_formula_from_origin
    intro st tr ns hr had a b q i hci
    obtain ⟨acts,hia,g,hg,hge⟩ := hci
    obtain ⟨cs,es,_,he,het⟩ := ho_record_run hoModel ho_sound (fun _ => hoP "") hr
    have hi := (List.getElem?_eq_some_iff.mp hia).1
    have hie : i < es.length := (ho_event_trace het).symm ▸ hi
    have hget : es[i]? = some es[i] := List.getElem?_eq_getElem hie
    have hiMem := List.mem_of_getElem? hget
    have hacts := ho_event_index het hget hia
    let ae := hoModel.eval (fun _ => hoP "") a.1
    let be := hoModel.eval (fun _ => hoP "") b.1
    let qe := hoModel.eval (fun _ => hoP "") q.1
    have hca : hoSigned "Commit" ae be qe ∈ hoEventActs hoModel es[i] := by
      rw [hacts]
      exact Multiset.mem_map.mpr ⟨g,Multiset.mem_coe.mpr hg,(agEval_eq hoModel ho_sound (fun _ => hoP "") hge).symm⟩
    rcases h _ _ _ he es[i] ae be qe hiMem hca with ⟨e',he',hrun⟩ | ⟨e',he',x,d,hrev,hhon⟩
    · obtain ⟨j,hj⟩ := List.getElem?_of_mem he'
      obtain ⟨as,f,hjas,hjf,hf⟩ := ho_read_event het hj hrun
      refine .inl ⟨j,as,hjas,f,hjf,?_⟩
      exact ho_fact_reflect (ho_tag_good "Running" b a q) (ho_run_well_acts hr _ (List.mem_of_getElem? hjas) _ hjf) hf.symm
    · obtain ⟨j,hj⟩ := List.getElem?_of_mem he'
      obtain ⟨as,f,hjas,hjf,hf⟩ := ho_read_event het hj hrev
      obtain ⟨u,v,rfl,hu,hv⟩ := ho_rev_read hf
      have hgood := ho_run_well_acts hr _ (List.mem_of_getElem? hjas) _ hjf
      have hgu := hgood.1 u (by simp [wFact])
      have hgv := hgood.1 v (by simp [wFact])
      have hwu := hgood.2 u (by simp [wFact])
      have hwv := hgood.2 v (by simp [wFact])
      let U : Dom thy.sig .msg := ⟨u,⟨hwu.2,hgu⟩,hwu.1⟩
      let V : Dom thy.sig .msg := ⟨v,⟨hwv.2,hgv⟩,hwv.1⟩
      obtain ⟨ias,z,hias,hiz,hz⟩ := ho_read_event het hget hhon
      refine .inr ⟨U,V,j,⟨as,hjas,_,hjf,Fact.EqE.refl _ _ _⟩,ias,hias,z,hiz,?_⟩
      change Fact.EqE thy.equations thy.sig (wFact "Honest" [u]) z
      have hh : hoEval (wFact "Honest" [u]) = hoAFact "Honest" [x] := congrArg (fun v : HoV => hoAFact "Honest" [v]) hu
      exact ho_fact_reflect ⟨by simp [Fact.isGround,wFact,hgu],by simp [wFact,hwu]⟩ (ho_run_well_acts hr _ (List.mem_of_getElem? hias) _ hiz) (hh.trans hz.symm)

def hoAT (b : HoBoot HoV) (rekey : Bool) : HoV :=
  let k := hoBase b.seed b.supi
  if rekey then hoNew k else k

def hoBootGnb (b : HoBoot HoV) : HoV := hoGnb (hoBase b.seed b.supi)

def hoHonestContext (b : HoBoot HoV) : List HoV := [b.supi,b.core,b.source]

def hoBootIn (b : HoBoot HoV) (es : List (HoEvent hoModel)) : Prop :=
  ∃ e ∈ es, hoBootName hoModel e = some b

def hoAuthorized (b : HoBoot HoV) (rekey : Bool) (es : List (HoEvent hoModel)) : Prop :=
  (∃ e ∈ es, hoSigned "Running" b.core b.supi (hoAT b rekey) ∈ hoEventActs hoModel e) ∨
  (∃ e ∈ es, ∃ x ∈ hoHonestContext b, ∃ d, hoAFact "Rev" [x,d] ∈ hoEventActs hoModel e)

def hoNascFlag (rekey : Bool) : HoV := hoP (if rekey then "1" else "0")

def hoCmdPlain (rekey : Bool) (data rest : HoV) : HoV :=
  .pair (hoP "ho_cmd") (.pair data (.pair (.pair (hoP "NASC") (hoNascFlag rekey)) rest))

def hoCommandOrigin : Prop := ∀ nn es (st : Multiset (AgFact HoV)), HoRun hoModel st es nn →
  ∀ (b : HoBoot HoV) (rekey : Bool) (data rest : HoV), hoBootIn b es →
  hoAFact "In" [.enc (hoCmdPlain rekey data rest) (hoBootGnb b)] ∈ st → hoAuthorized b rekey es

def hoUERule (rekey : Bool) : Rule := if rekey then rule_ue_rcv_ho_cmd_new_kamf else rule_ue_rcv_ho_cmd_old_kamf
abbrev hoFV (ρ : Var → HoV) (name : String) := ρ ⟨name,.fresh⟩
abbrev hoMV (ρ : Var → HoV) (name : String) := ρ ⟨name,.msg⟩
noncomputable def hoUnion (a b : HoV) : HoV := hoOp ⟨"union",2⟩ [a,b]

def hoUEState (ρ : Var → HoV) := hoAFact "St_1_UE" [hoFV ρ "SUPI",hoFV ρ "GUTI_5G",hoFV ρ "K_SEAF_initial",hoFV ρ "K_SEAF",hoMV ρ "K_AMF",hoMV ρ "K_gNB",hoMV ρ "NH",hoMV ρ "NCC",hoFV ρ "SRAN_ID",hoFV ρ "CN_ID",hoFV ρ "HN_ID"]

noncomputable def hoUEData (rekey : Bool) (ρ : Var → HoV) : HoV := if rekey then hoP "0" else hoUnion (hoMV ρ "NCC") (hoP "1")
def hoUETarget (ρ : Var → HoV) := HoV.pair (hoP "TRAN") (hoFV ρ "TRAN_ID")
def hoUEKey (rekey : Bool) (ρ : Var → HoV) := if rekey then hoNew (hoMV ρ "K_AMF") else hoMV ρ "K_AMF"

theorem ho_commit_ue_view : ∀ (ρ : Var → HoV) (rekey : Bool) (a b k : HoV), hoSigned "Commit" a b k ∈ hoRa ρ (hoUERule rekey) → a = hoFV ρ "SUPI" ∧ b = hoFV ρ "CN_ID" ∧ k = hoUEKey rekey ρ := by
    intro ρ rekey a b k h
    have hn : hoP "TRAN" ≠ hoP "CN" := by intro h; have hh := Const.pub.inj (HoV.atom.inj h); exact (by decide : "TRAN" ≠ "CN") hh
    obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp h
    have hs : f.symbol.name = "Commit" := congrArg (fun g : AgFact HoV => g.symbol.name) he
    have hh := congrArg (fun g : AgFact HoV => g.args) he
    cases rekey
    · simp only [hoUERule,Bool.false_eq_true,if_false,rule_ue_rcv_ho_cmd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hs
      · change [hoFV ρ "SUPI",hoFV ρ "CN_ID",hoTag (hoMV ρ "K_AMF")] = [a,b,hoTag k] at hh
        simp only [List.cons.injEq,hoTag,HoV.pair.injEq,true_and,and_true] at hh
        exact ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩
      · change _ :: _ :: HoV.pair (hoP "UE") (.pair (hoP "TRAN") _) :: [] = [a,b,hoTag k] at hh
        exact False.elim (hn (HoV.pair.inj ((HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj hh).2).2).1)).2)).1)
    · simp only [hoUERule,if_true,rule_ue_rcv_ho_cmd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hs
      · change [hoFV ρ "SUPI",hoFV ρ "CN_ID",hoTag (hoNew (hoMV ρ "K_AMF"))] = [a,b,hoTag k] at hh
        simp only [List.cons.injEq,hoTag,HoV.pair.injEq,true_and,and_true] at hh
        exact ⟨hh.1.symm,hh.2.1.symm,hh.2.2.symm⟩
      · change _ :: _ :: HoV.pair (hoP "UE") (.pair (hoP "TRAN") _) :: [] = [a,b,hoTag k] at hh
        exact False.elim (hn (HoV.pair.inj ((HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj hh).2).2).1)).2)).1)

theorem ho_ue_premises : ∀ (ρ : Var → HoV) (r : Bool) st, hoPref (hoUERule r) ρ st → hoUEState ρ ∈ st ∧ hoAFact "In" [.enc (hoCmdPlain r (hoUEData r ρ) (hoUETarget ρ)) (hoMV ρ "K_gNB")] ∈ st := by
    intro ρ r st hp
    let f : Fact := wFact "St_1_UE" [hoFVar "SUPI",hoFVar "GUTI_5G",hoFVar "K_SEAF_initial",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB",hoMVar "NH",hoMVar "NCC",hoFVar "SRAN_ID",hoFVar "CN_ID",hoFVar "HN_ID"]
    let t := wPair (wP "TRAN") (hoFVar "TRAN_ID")
    cases r
    · let m := wPair (wP "ho_cmd") (wPair (wBin "union" (hoMVar "NCC") (wP "1")) (wPair (wPair (wP "NASC") (wP "0")) t))
      let g := wFact "In" [wEnc m (hoMVar "K_gNB")]
      exact ⟨hp f (by decide),hp g (by decide)⟩
    · let m := wPair (wP "ho_cmd") (wPair (wP "0") (wPair (wPair (wP "NASC") (wP "1")) t))
      let g := wFact "In" [wEnc m (hoMVar "K_gNB")]
      exact ⟨hp f (by decide),hp g (by decide)⟩

theorem ho_commit_shape : ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV) a b k, hoSigned "Commit" a b k ∈ hoEventActs hoModel (.rule r ρ) → ∃ rekey, r = hoUERule rekey := by
    intro r hr ρ a b k hc
    change hoSigned "Commit" a b k ∈ hoRa ρ r at hc
    rcases ag_commit_sources r hr with rfl | rfl | rfl | rfl | hh
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
    · exfalso
      obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp hc
      have hh : f.symbol.name = "Commit" := congrArg (fun f : AgFact HoV => f.symbol.name) he
      simp only [rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hh
      have hx : hoP "TRAN" = hoP "UE" := (HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj (congrArg AgFact.args he)).2).2).1)).1
      exact (by decide : "TRAN" ≠ "UE") (Const.pub.inj (HoV.atom.inj hx))
    · exfalso
      obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp hc
      have hh : f.symbol.name = "Commit" := congrArg (fun f : AgFact HoV => f.symbol.name) he
      simp only [rule_cn_rcv_registration_complete_snd_rrc_iai,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hh
      have hx : hoP "CN" = hoP "UE" := (HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj (congrArg AgFact.args he)).2).2).1)).1
      exact (by decide : "CN" ≠ "UE") (Const.pub.inj (HoV.atom.inj hx))
    · obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp hc
      exact False.elim (hh f hf (congrArg (fun f : AgFact HoV => f.symbol.name) he))

theorem ho_command_suffices : hoCommandOrigin → hoAbstractOrigin := by
    unfold hoAbstractOrigin
    intro h st es ns hr
    refine HoRun.rec (motive := fun _ es _ _ => ∀ (e : HoEvent hoModel) (a b k : HoV), e ∈ es → hoSigned "Commit" a b k ∈ hoEventActs hoModel e → (∃ e' ∈ es, hoSigned "Running" b a k ∈ hoEventActs hoModel e') ∨ (∃ e' ∈ es, ∃ x d, hoAFact "Rev" [x,d] ∈ hoEventActs hoModel e' ∧ hoAFact "Honest" [x] ∈ hoEventActs hoModel e)) ?_ ?_ ?_ hr
    · simp
    · intro s t ns r σ ρ rest hr hv hρ hrun hs hp ih e a b k he hc
      rcases List.mem_append.mp he with he | he
      · rcases ih e a b k he hc with ⟨e',hh,ha⟩ | ⟨e',hh,x,d,ha,hx⟩
        · exact .inl ⟨e',List.mem_append_left _ hh,ha⟩
        · exact .inr ⟨e',List.mem_append_left _ hh,x,d,ha,hx⟩
      · have he' := List.mem_singleton.mp he
        subst e
        obtain ⟨rekey,rfl⟩ := ho_commit_shape r hr ρ a b k hc
        obtain ⟨ha,hb,hk⟩ := ho_commit_ue_view ρ rekey a b k hc
        obtain ⟨hue,hin⟩ := ho_ue_premises ρ rekey s (ag_mem_prem hs hp)
        obtain ⟨e',he',boot,hboot,hrel⟩ := ho_startup_run hrun _ hue (by change "St_1_UE" ∈ _; simp)
        change hoFV ρ "SUPI" = boot.supi ∧ hoFV ρ "K_SEAF" = boot.seed ∧ hoMV ρ "K_AMF" = hoBase boot.seed boot.supi ∧ hoMV ρ "K_gNB" = hoBootGnb boot ∧ hoMV ρ "NH" = hoBootGnb boot ∧ hoMV ρ "NCC" = hoP "0" ∧ hoFV ρ "SRAN_ID" = boot.source ∧ hoFV ρ "CN_ID" = boot.core at hrel
        obtain ⟨hu,hse,hx,hg,hnh,hn,hso,hcn⟩ := hrel
        rw [hg] at hin
        rcases h _ _ _ hrun boot rekey _ _ ⟨e',he',hboot⟩ hin with ⟨ev,hm,hrun'⟩ | ⟨ev,hm,y,hy,d,hd⟩
        · have hh : k = hoAT boot rekey := by rw [hk]; simp [hoUEKey,hoAT,hx]
          rw [ha.trans hu,hb.trans hcn,hh]
          exact .inl ⟨ev,List.mem_append_left _ hm,hrun'⟩
        · refine .inr ⟨ev,List.mem_append_left _ hm,y,d,hd,?_⟩
          change _ ∈ hoRa ρ (hoUERule rekey)
          simp only [hoHonestContext,List.mem_cons,List.not_mem_nil,or_false] at hy
          rcases hy with rfl|rfl|rfl
          · rw [← hu]
            refine Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "SUPI"],?_,rfl⟩
            cases rekey <;> decide
          · rw [← hcn]
            refine Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "CN_ID"],?_,rfl⟩
            cases rekey <;> decide
          · rw [← hso]
            refine Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "SRAN_ID"],?_,rfl⟩
            cases rekey <;> decide
    · intro s t ns n hrun hn ih e a b k he hc
      rcases List.mem_append.mp he with he | he
      · rcases ih e a b k he hc with ⟨e',hh,ha⟩ | ⟨e',hh,x,d,ha,hx⟩
        · exact .inl ⟨e',List.mem_append_left _ hh,ha⟩
        · exact .inr ⟨e',List.mem_append_left _ hh,x,d,ha,hx⟩
      · have he' := List.mem_singleton.mp he
        subst e
        exact False.elim (Multiset.notMem_zero _ hc)

noncomputable def hoFrUse (M : Model) [DecidableEq M.V] (x : M.V) : HoEvent M → Nat
  | .fresh _ => 0
  | .rule r ρ => hoTokens M true x (agLin (agInst M ρ r.prems))

noncomputable def hoFrSpent (M : Model) [DecidableEq M.V] (x : M.V) (es : List (HoEvent M)) := (es.map (hoFrUse M x)).sum

def hoNoRev (b : HoBoot HoV) (es : List (HoEvent hoModel)) : Prop :=
  ∀ e ∈ es, ∀ x ∈ hoHonestContext b, ∀ d, hoAFact "Rev" [x,d] ∉ hoEventActs hoModel e

def hoHasRunning (b : HoBoot HoV) (rekey : Bool) (es : List (HoEvent hoModel)) : Prop :=
  ∃ e ∈ es, hoSigned "Running" b.core b.supi (hoAT b rekey) ∈ hoEventActs hoModel e

theorem ho_nonfresh_tokens : ∀ (M : Model) [DecidableEq M.V] (x : M.V) (r : Rule) (ρ : Var → M.V), r ∈ thy.protocol → hoTokens M true x (agInst M ρ r.concs) = 0 := by
    intro M _ x r ρ hr
    obtain ⟨l,cs,hl,hcr,hclean,hcs⟩ := ms_rule_clean r hr
    have hz : ∀ f ∈ agInst M ρ r.concs, ¬ (hoCredit true x f = true) := by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hf
      rw [hcr,Multiset.mem_coe] at hg
      have he : g.symbol.name ≠ "Fr" := by simpa using List.all_eq_true.mp hcs g hg
      simp [hoCredit,agEval,he]
    change Multiset.countP (fun f => hoCredit true x f = true) (agInst M ρ r.concs) = 0
    exact Multiset.countP_eq_zero.mpr hz

theorem ho_fr_credit : ∀ (M : Model) [DecidableEq M.V], (∀ {n m : String}, M.const (.fresh n) = M.const (.fresh m) → n = m) → ∀ n {st tr ns}, HoRun M st tr ns → hoTokens M true (M.const (.fresh n)) st + hoFrSpent M (M.const (.fresh n)) tr ≤ if Const.fresh n ∈ ns then 1 else 0 := by
    intro M _ hinj n st tr ns hh
    let x := M.const (.fresh n)
    change hoTokens M true x st + hoFrSpent M x tr ≤ _
    have hadd : ∀ a b, hoTokens M true x (a+b) = hoTokens M true x a + hoTokens M true x b := fun a b => Multiset.countP_add _ a b
    have hsnoc : ∀ t e, hoFrSpent M x (t ++ [e]) = hoFrSpent M x t + hoFrUse M x e := by intros; simp [hoFrSpent]
    induction hh with
    | nil => simp [hoTokens,hoFrSpent]
    | step r σ ρ rest hr hv hρ hh hs hp ih =>
      rw [hadd,hsnoc,ho_nonfresh_tokens M x r ρ hr,hoFrUse,Nat.add_zero]
      rw [hs,hadd] at ih
      omega
    | fresh m hh hm ih =>
      rw [hadd,hsnoc,hoFrUse,Nat.add_zero]
      have he : M.const (.fresh m) = x ↔ m = n := ⟨hinj,by intro h; subst m; rfl⟩
      have ht : hoTokens M true x {agFr (M.const (.fresh m))} = if m = n then 1 else 0 := by
        change (Multiset.countP (fun f => hoCredit true x f = true) (([agFr (M.const (.fresh m))] : List _) : Multiset _)) = _
        rw [Multiset.coe_countP,List.countP_cons]
        simp [hoCredit,agFr,he]
      rw [ht]
      by_cases hn : m = n
      · subst m; simp [hm] at ih; simp; omega
      · have hn' : n ≠ m := Ne.symm hn
        simpa [hn,hn'] using ih

structure HoPdu where
  id : HoV
  core : HoV
  supi : HoV
  ran : HoV

def hoFwd (rekey : Bool) : Rule := if rekey then rule_cn_fwd_ho_req_hkd_new_kamf else rule_cn_fwd_ho_req_hkd_old_kamf

def hoPduCreation : HoEvent hoModel → Option HoPdu
  | .fresh _ => none
  | .rule r ρ =>
    if r.name = "init_UE" then some ⟨hoFV ρ "PDU_SESSION_ID",hoFV ρ "CN_ID",hoFV ρ "SUPI",hoFV ρ "SRAN_ID"⟩
    else if r.name = "cn_fwd_ho_req_hkd_old_kamf" || r.name = "cn_fwd_ho_req_hkd_new_kamf" then
      some ⟨hoFV ρ "PDU_SESSION_ID_TRAN",hoFV ρ "CN_ID",hoFV ρ "SUPI",hoFV ρ "TRAN_ID"⟩
    else none

def hoPduFact (p : HoPdu) := hoAFact "PDU_Session" [p.id,p.core,p.supi,p.ran]
def hoPduOfBoot (b : HoBoot HoV) : HoPdu := ⟨b.pdu,b.core,b.supi,b.source⟩
def hoPduOrigin (es : List (HoEvent hoModel)) (p : HoPdu) : Prop := ∃ e ∈ es, hoPduCreation e = some p

def hoPduView (f : AgFact HoV) : Option HoPdu := if f.symbol.name = "PDU_Session" then
  match f.args with
  | [i,c,u,a] => some ⟨i,c,u,a⟩
  | _ => none
  else none

theorem ho_event_positive_unique : ∀ {A : Type} (d : A → Nat) (tr : List A) (x y : A), (tr.map d).sum ≤ 1 → x ∈ tr → y ∈ tr → 0 < d x → 0 < d y → x = y := by
    intro A d tr x y hsum hx hy hd he
    have lbound : ∀ (l : List Nat) (m : Nat), m ∈ l → m ≤ l.sum := by
      intro l m
      induction l with
      | nil => simp
      | cons a l ih =>
        intro h
        rcases List.mem_cons.mp h with rfl | h
        · simp
        · have := ih h
          simp only [List.sum_cons]; omega
    induction tr with
    | nil => contradiction
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons] at hsum
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · have := lbound (l.map d) (d y) (List.mem_map_of_mem hy')
          omega
      · rcases List.mem_cons.mp hy with rfl | hy'
        · have := lbound (l.map d) (d x) (List.mem_map_of_mem hx')
          omega
        · exact ih (by omega) hx' hy'

theorem ho_creation_view : ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV) p, hoPduCreation (.rule r ρ) = some p → ∃ (v : String), p.id = hoFV ρ v ∧ frFact (hoFVar v) ∈ r.prems := by
    intro r hr ρ p h
    have hcases : r = rule_init_UE ∨ r = rule_cn_fwd_ho_req_hkd_old_kamf ∨ r = rule_cn_fwd_ho_req_hkd_new_kamf ∨ (r.name ≠ "init_UE" ∧ r.name ≠ "cn_fwd_ho_req_hkd_old_kamf" ∧ r.name ≠ "cn_fwd_ho_req_hkd_new_kamf") := by
      rcases Theory.mem_allRules.mp hr with h' | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
      · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h'
        rcases h' with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst r
        all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (by decide)))
      · exact .inr (.inr (.inr (by decide)))
      · exact .inr (.inr (.inr (by decide)))
      · exact .inr (.inr (.inr (by decide)))
      · exact .inr (.inr (.inr (by decide)))
      · have h' := (ms_sym f).mpr hf
        simp [msSymbols] at h'
        rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact .inr (.inr (.inr (by decide)))
    rcases hcases with rfl|rfl|rfl|⟨h₁,h₂,h₃⟩
    · have he := Option.some.inj h
      subst p
      exact ⟨"PDU_SESSION_ID",rfl,by decide⟩
    · have he := Option.some.inj h
      subst p
      exact ⟨"PDU_SESSION_ID_TRAN",rfl,by decide⟩
    · have he := Option.some.inj h
      subst p
      exact ⟨"PDU_SESSION_ID_TRAN",rfl,by decide⟩
    · simp [hoPduCreation,h₁,h₂,h₃] at h

theorem ho_event_valid : ∀ (M : Model) {s es ns}, HoRun M s es ns → ∀ (r : Rule) (ρ : Var → M.V), HoEvent.rule r ρ ∈ es → r ∈ thy.protocol ∧ ∃ (σ : Subst), σ.valuation thy.sig ∧ ∀ v, ρ v = M.eval ρ (σ v) := by
    intro M s es ns h
    refine HoRun.rec (motive := fun _ es _ _ => ∀ (r : Rule) (ρ : Var → M.V), HoEvent.rule r ρ ∈ es → r ∈ thy.protocol ∧ ∃ (σ : Subst), σ.valuation thy.sig ∧ ∀ v, ρ v = M.eval ρ (σ v)) ?_ ?_ ?_ h
    · simp
    · intro s' e' ns' r σ ρ rest hr hσ hρ hp hs hper ih a b hab
      rcases List.mem_append.mp hab with h | h
      · exact ih a b h
      · have he := HoEvent.rule.inj (List.mem_singleton.mp h)
        rcases he with ⟨rfl,rfl⟩
        exact ⟨hr,σ,hσ,hρ⟩
    · intro s' es' ns' n hp hn ih r ρ hmem
      rcases List.mem_append.mp hmem with h | h
      · exact ih r ρ h
      · have he := List.mem_singleton.mp h
        contradiction

theorem ho_creation_once : ∀ {st es ns}, HoRun hoModel st es ns → ∀ {p q}, hoPduOrigin es p → hoPduOrigin es q → p.id = q.id → p = q := by
    classical
    letI : DecidableEq hoModel.V := Classical.decEq _
    intro st es ns hr p q ⟨e,he,hp⟩ ⟨f,hf,hq⟩ h
    have hv : ∀ (e : HoEvent hoModel) (p : HoPdu), e ∈ es → hoPduCreation e = some p → (∃ n, p.id = hoF n) ∧ 0 < hoFrUse hoModel p.id e := by
      intro e p he hp
      cases e with
      | fresh n => contradiction
      | rule r ρ =>
        obtain ⟨hr',σ,hσ,hρ⟩ := ho_event_valid hoModel hr r ρ he
        obtain ⟨v,hv,hfr⟩ := ho_creation_view r hr' ρ p hp
        obtain ⟨n,hn⟩ := ag_val_fresh hoModel hσ hρ v
        refine ⟨⟨n,hv.trans hn⟩,?_⟩
        change 0 < hoTokens hoModel true p.id (agLin (agInst hoModel ρ r.prems))
        unfold hoTokens
        apply Multiset.countP_pos.mpr
        refine ⟨agFr p.id,?_ ,?_⟩
        · apply Multiset.mem_filter.mpr
          refine ⟨Multiset.mem_map.mpr ⟨frFact (hoFVar v),hfr,?_⟩,rfl⟩
          exact congrArg agFr hv.symm
        · simp [hoCredit,agFr]
    obtain ⟨⟨n,hn⟩,hd₁⟩ := hv e p he hp
    obtain ⟨_,hd₂⟩ := hv f q hf hq
    rw [← h] at hd₂
    have hcred := ho_fr_credit hoModel (fun he => Const.fresh.inj (HoV.atom.inj he)) n hr
    have hs : hoFrSpent hoModel p.id es ≤ 1 := by
      rw [hn]; change hoFrSpent hoModel (hoModel.const (.fresh n)) es ≤ 1
      split at hcred <;> omega
    have hef := ho_event_positive_unique (hoFrUse hoModel p.id) es e f hs he hf hd₁ hd₂
    exact Option.some.inj (hp.symm.trans (hef ▸ hq))

theorem ho_pdu_rule : ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV) f p, f ∈ hoRf ρ r → hoPduView f = some p → hoPduCreation (.rule r ρ) = some p ∨ ∃ g ∈ r.prems, hoPduView (agEval hoModel ρ g) = some p := by
    intro r hr ρ f p hm hview
    obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp hm
    clear hm
    have hn : f.symbol.name = "PDU_Session" := by
      by_contra h
      simp [hoPduView,agEval,h] at hview
    let p1 := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "SRAN_ID"]
    let p2 := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID_SRAN",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "SRAN_ID"]
    let p3 := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "TRAN_ID"]
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      all_goals repeat' first | (rcases hf with hf | hf; try subst f) | subst f
      all_goals try simp (config := {decide := true}) at hn
      all_goals first | exact .inl hview | (refine .inr ⟨p1,?_,hview⟩; decide) | (refine .inr ⟨p2,?_,hview⟩; decide) | (refine .inr ⟨p3,?_,hview⟩; decide)
    · have h : ∀ f ∈ MD.out.concs, f.symbol.name ≠ "PDU_Session" := by decide
      exact False.elim (h f hf hn)
    · have h : ∀ f ∈ MD.inn.concs, f.symbol.name ≠ "PDU_Session" := by decide
      exact False.elim (h f hf hn)
    · have h : ∀ f ∈ MD.fresh.concs, f.symbol.name ≠ "PDU_Session" := by decide
      exact False.elim (h f hf hn)
    · have h : ∀ f ∈ MD.pub.concs, f.symbol.name ≠ "PDU_Session" := by decide
      exact False.elim (h f hf hn)
    · have h : f = kFact (.app g (MD.args g.arity)) := Multiset.mem_singleton.mp hf
      subst f
      exact False.elim ((by decide : "K" ≠ "PDU_Session") hn)

theorem ho_pdu_run : ∀ {st es ns}, HoRun hoModel st es ns → ∀ f ∈ st, ∀ p, hoPduView f = some p → hoPduOrigin es p := by
    intro st es ns hr
    induction hr with
    | nil => simp
    | @step s t l r σ ρ rest hr hv hρ hrun hs hp ih =>
      intro f hf p hview
      have h : hoPduOrigin t p ∨ hoPduCreation (.rule r ρ) = some p := by
        rcases Multiset.mem_add.mp hf with h | h
        · exact .inl (ih f (by rw [hs]; exact Multiset.mem_add.mpr (.inr h)) p hview)
        · rcases ho_pdu_rule r hr ρ f p h hview with h | ⟨g,hg,hv⟩
          · exact .inr h
          · exact .inl (ih _ (ag_mem_prem hs hp g hg) p hv)
      rcases h with ⟨e,he,hp⟩ | h
      · exact ⟨e,List.mem_append_left _ he,hp⟩
      · exact ⟨.rule r ρ,by simp,h⟩
    | fresh n hr hn ih =>
      intro f hf p hview
      rcases Multiset.mem_add.mp hf with h | h
      · obtain ⟨e,he,hp⟩ := ih f h p hview
        exact ⟨e,List.mem_append_left _ he,hp⟩
      · have hh := Multiset.mem_singleton.mp h
        subst f
        contradiction

def hoCNBoot (b : HoBoot HoV) (r : Bool) (ρ : Var → HoV) : Prop :=
  hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoFV ρ "SRAN_ID" = b.source ∧ hoFV ρ "PDU_SESSION_ID_SRAN" = b.pdu ∧ hoMV ρ "K_AMF" = hoAT b r

def hoCNStage (es : List (HoEvent hoModel)) (b : HoBoot HoV) (flag : HoV) : Prop :=
  hoBootIn b es ∧ ∃ r : Bool, flag = hoNascFlag r ∧ hoHasRunning b r es

def hoCmdView : HoV → Option (HoV × HoV)
  | .pair (.atom (.pub "ho_cmd")) (.pair _ (.pair (.pair (.atom (.pub "NASC")) flag) (.pair _ p))) => some (flag,p)
  | _ => none

def hoSecureOrigin (es : List (HoEvent hoModel)) (source : HoV) (msg : HoV) : Prop :=
  ∀ flag p, hoCmdView msg = some (flag,p) →
  (∃ b : HoBoot HoV, b.pdu = p ∧ hoCNStage es b flag) ∨ (∃ e ∈ es, ∃ d, hoAFact "Rev" [source,d] ∈ hoEventActs hoModel e)

def hoRoute (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  match f.symbol.name, f.args with
  | "St_2_CN", [c,s,k,g,a,t,nasc,p,q,nh,ncc,hn]
  | "St_3_CN", [c,s,k,g,a,t,tag,nasc,p,q,nh,ncc,hn] =>
    ∃ b : HoBoot HoV, b.pdu = p ∧ ∃ flag, nasc = .pair (hoP "NASC") flag ∧ hoCNStage es b flag
  | "SndS", [cid,c,a,m] | "Sec", [cid,c,a,m] | "RcvS", [cid,c,a,m] => hoSecureOrigin es a m
  | _,_ => True

def hoSranState (ρ : Var → HoV) := hoAFact "St_2_SRAN" [hoFV ρ "SRAN_ID",hoMV ρ "K_gNB",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID"]

def hoStateCN (ρ : Var → HoV) := hoAFact "St_1_CN" [hoFV ρ "CN_ID",hoFV ρ "K_SEAF",hoMV ρ "K_AMF",hoFV ρ "SRAN_ID",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID_SRAN",hoMV ρ "NH",hoMV ρ "NCC",hoFV ρ "HN_ID"]

def hoSessionPdu (ρ : Var → HoV) : HoPdu := ⟨hoFV ρ "PDU_SESSION_ID_SRAN",hoFV ρ "CN_ID",hoFV ρ "SUPI",hoFV ρ "SRAN_ID"⟩

def hoBootPdu (b : HoBoot HoV) (es : List (HoEvent hoModel)) : Prop := hoPduOrigin es (hoPduOfBoot b)

def hoLink (es : List (HoEvent hoModel)) (b : HoBoot HoV) : Prop := hoBootIn b es ∧ hoBootPdu b es

theorem ho_boot_rule : ∀ r ∈ thy.protocol, r = rule_init_UE ∨ r = rule_init_next_handover ∨ (r.name ≠ "init_UE" ∧ r.name ≠ "init_next_handover") := by
    intro r hr
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (by decide))
    · exact .inr (.inr (by decide))
    · exact .inr (.inr (by decide))
    · exact .inr (.inr (by decide))
    · exact .inr (.inr (by decide))
    · have h' := (ms_sym f).mpr hf
      simp [msSymbols] at h'
      rcases h' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact .inr (.inr (by decide))

theorem ho_boot_event_view : ∀ {st es ns} (h : HoRun hoModel st es ns) {e : HoEvent hoModel} {b : HoBoot HoV}, e ∈ es → hoBootName hoModel e = some b → (∃ n, b.seed = hoF n) ∧ (∃ n, b.supi = hoF n) ∧ (∃ n, b.pdu = hoF n) ∧ ∃ r ρ, e = .rule r ρ ∧ (r = rule_init_UE ∨ r = rule_init_next_handover) ∧ b.seed = hoFV ρ "K_SEAF" := by
    intro st es ns h e b he hb
    cases e with
    | fresh n => contradiction
    | rule r ρ =>
      obtain ⟨hr,σ,hσ,hρ⟩ := ho_event_valid hoModel h r ρ he
      have hf : ∀ v, ∃ n, hoFV ρ v = hoF n := ag_val_fresh hoModel hσ hρ
      rcases ho_boot_rule r hr with rfl | rfl | ⟨h1,h2⟩
      · have hh := Option.some.inj hb
        subst b
        exact ⟨hf _,hf _,hf _,_,_,rfl,.inl rfl,rfl⟩
      · have hh := Option.some.inj hb
        subst b
        exact ⟨hf _,hf _,hf _,_,_,rfl,.inr rfl,rfl⟩
      · simp [hoBootName,h1,h2] at hb

theorem ho_boot_link : ∀ {st es ns}, HoRun hoModel st es ns → ∀ b, hoBootIn b es → hoBootPdu b es := by
    intro st es ns h
    refine HoRun.rec (motive := fun _ es _ _ => ∀ b, hoBootIn b es → hoBootPdu b es) ?_ ?_ ?_ h
    · rintro b ⟨e,he,_⟩; cases he
    · intro s t ns r σ ρ rest hr hσ hρ hrun hs hp ih b hb
      obtain ⟨e,he,hb⟩ := hb
      rcases List.mem_append.mp he with he | he
      · obtain ⟨e',he',hcre⟩ := ih b ⟨e,he,hb⟩
        exact ⟨e',List.mem_append_left _ he',hcre⟩
      · have he' := List.mem_singleton.mp he
        subst e
        rcases ho_boot_rule r hr with rfl | rfl | ⟨h1,h2⟩
        · have hh := Option.some.inj hb
          subst b
          exact ⟨.rule rule_init_UE ρ,by simp,rfl⟩
        · have hh := Option.some.inj hb
          subst b
          let p := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "TRAN_ID"]
          have hmem := ag_mem_prem hs hp p (by decide)
          obtain ⟨e',he',hm⟩ := ho_pdu_run hrun _ hmem _ rfl
          exact ⟨e',List.mem_append_left _ he',hm⟩
        · simp [hoBootName,h1,h2] at hb
    · intro s t ns n hrun hn ih b ⟨e,he,hb⟩
      rcases List.mem_append.mp he with he | he
      · obtain ⟨e',he',hcre⟩ := ih b ⟨e,he,hb⟩
        exact ⟨e',List.mem_append_left _ he',hcre⟩
      · have he' := List.mem_singleton.mp he
        subst e
        contradiction

theorem ho_cn_stage : ∀ {st es ns}, HoRun hoModel st es ns → ∀ (ρ : Var → HoV) (k : Bool), hoPref (hoFwd k) ρ st → ∃ b : HoBoot HoV, b.pdu = hoFV ρ "PDU_SESSION_ID_SRAN" ∧ hoCNStage (es ++ [.rule (hoFwd k) ρ]) b (hoNascFlag k) := by
    intro st es ns h ρ k hp
    let fc := wFact "St_1_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID_SRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
    let fp := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID_SRAN",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "SRAN_ID"]
    have hc : hoStateCN ρ ∈ st := hp fc (by cases k <;> decide)
    have hpd : hoPduFact (hoSessionPdu ρ) ∈ st := hp fp (by cases k <;> decide)
    obtain ⟨e,he,b,hb,hr⟩ := ho_startup_run h _ hc (by change "St_1_CN" ∈ _; simp)
    change hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoMV ρ "K_AMF" = hoBase b.seed b.supi ∧ hoFV ρ "SRAN_ID" = b.source ∧ hoFV ρ "PDU_SESSION_ID_SRAN" = b.pdu ∧ _ at hr
    obtain ⟨hcn,hseed,hk,hsrc,hpdu,_⟩ := hr
    have hh := ho_creation_once h (ho_pdu_run h _ hpd _ rfl) (ho_boot_link h b ⟨e,he,hb⟩) hpdu
    have hu : hoFV ρ "SUPI" = b.supi := congrArg HoPdu.supi hh
    refine ⟨b,hpdu.symm,⟨e,List.mem_append_left _ he,hb⟩,k,rfl,.rule (hoFwd k) ρ,by simp,?_⟩
    change hoSigned "Running" b.core b.supi (hoAT b k) ∈ hoRa ρ (hoFwd k)
    rw [← hcn,← hu]
    cases k
    · let f := agTagged "Running" (hoFVar "CN_ID") (hoFVar "SUPI") (hoMVar "K_AMF")
      refine Multiset.mem_map.mpr ⟨f,by decide,?_⟩
      change hoSigned "Running" (hoFV ρ "CN_ID") (hoFV ρ "SUPI") (hoMV ρ "K_AMF") = _
      rw [hk]; rfl
    · let f := agTagged "Running" (hoFVar "CN_ID") (hoFVar "SUPI") (wKdf (hoMVar "K_AMF") (wP "0x01"))
      refine Multiset.mem_map.mpr ⟨f,by decide,?_⟩
      change hoSigned "Running" (hoFV ρ "CN_ID") (hoFV ρ "SUPI") (hoNew (hoMV ρ "K_AMF")) = _
      rw [hk]; rfl

theorem ho_route_mono : ∀ {es fs : List (HoEvent hoModel)}, (∀ e ∈ es, e ∈ fs) → ∀ f, hoRoute es f → hoRoute fs f := by
    intro es fs hm f hf
    have hboot : ∀ b, hoBootIn b es → hoBootIn b fs := by rintro b ⟨e,he,hb⟩; exact ⟨e,hm e he,hb⟩
    have hstage : ∀ b a, hoCNStage es b a → hoCNStage fs b a := by
      rintro b a ⟨hb,k,hk,e,he,hr⟩
      exact ⟨hboot b hb,k,hk,e,hm e he,hr⟩
    have hsec : ∀ a m, hoSecureOrigin es a m → hoSecureOrigin fs a m := by
      intro a m hh k p hv
      rcases hh k p hv with ⟨b,hp,hs⟩ | ⟨e,he,d,hd⟩
      · exact .inl ⟨b,hp,hstage b k hs⟩
      · exact .inr ⟨e,hm e he,d,hd⟩
    unfold hoRoute at hf ⊢
    split at hf <;> try simp_all only []
    all_goals first | (obtain ⟨b,hp,k,hk,hs⟩ := hf; exact ⟨b,hp,k,hk,hstage b k hs⟩) | (exact hsec _ _ hf) | trivial

theorem ho_route_step : ∀ {st es ns}, HoRun hoModel st es ns → ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV), hoPref r ρ st → (∀ f ∈ st, hoRoute es f) → ∀ f ∈ hoRf ρ r, hoRoute (es ++ [.rule r ρ]) f := by
    intro st es ns hrun r hr ρ hp ih f hm
    obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hm
    clear hm
    have hprior : ∀ f ∈ r.prems, hoRoute (es ++ [.rule r ρ]) (agEval hoModel ρ f) := fun f hf => ho_route_mono (fun e he => List.mem_append_left _ he) _ (ih _ (hp f hf))
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      all_goals repeat' first | (rcases hg with hg | hg; try subst g) | subst g
      all_goals try exact True.intro
      all_goals try (intro a p hv; contradiction)
      · let g := wFact "SndS" [hoFVar "cid",hoMVar "A",hoMVar "B",hoMVar "m"]
        exact hprior g (by decide)
      · let g := wFact "Sec" [hoFVar "cid",hoMVar "A",hoMVar "B",hoMVar "m"]
        exact hprior g (by decide)
      · intro k p hv
        refine .inr ⟨.rule rule_secureChannel_compromised_in ρ,by simp,hoP "secureChannel",?_⟩
        change _ ∈ hoRa ρ _
        exact Multiset.mem_map.mpr ⟨wFact "Rev" [hoMVar "B",wP "secureChannel"],by decide,rfl⟩
      · obtain ⟨b,hb,hst⟩ := ho_cn_stage hrun ρ false hp
        exact ⟨b,hb,hoNascFlag false,rfl,hst⟩
      · obtain ⟨b,hb,hst⟩ := ho_cn_stage hrun ρ true hp
        exact ⟨b,hb,hoNascFlag true,rfl,hst⟩
      · let g := wFact "St_2_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB_star",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoMVar "NASC",hoFVar "PDU_SESSION_ID_SRAN",hoFVar "PDU_SESSION_ID_TRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
        exact hprior g (by decide)
      · let tag := wPair (wP "TRAN") (hoFVar "TRAN_ID")
        let nasc := wPair (wP "NASC") (hoMVar "K_AMF_change_flag")
        let g := wFact "St_3_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB_star",hoFVar "SRAN_ID",hoFVar "TRAN_ID",tag,nasc,hoFVar "PDU_SESSION_ID_SRAN",hoFVar "PDU_SESSION_ID_TRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
        obtain ⟨b,hb,flag,hf,hstage⟩ := hprior g (by decide)
        have hfl : hoMV ρ "K_AMF_change_flag" = flag := (HoV.pair.inj hf).2
        intro a p hv
        have he : (hoMV ρ "K_AMF_change_flag",hoFV ρ "PDU_SESSION_ID_SRAN") = (a,p) := Option.some.inj hv
        cases he
        exact .inl ⟨b,hb,hfl.symm ▸ hstage⟩
    · have h := Multiset.mem_singleton.mp hg
      subst g; exact True.intro
    · have h := Multiset.mem_singleton.mp hg
      subst g; exact True.intro
    · have h := Multiset.mem_singleton.mp hg
      subst g; exact True.intro
    · have h := Multiset.mem_singleton.mp hg
      subst g; exact True.intro
    · have h : g = kFact (.app fn (MD.args fn.arity)) := Multiset.mem_singleton.mp hg
      subst g; exact True.intro

theorem ho_route_run : ∀ {st es ns}, HoRun hoModel st es ns → ∀ f ∈ st, hoRoute es f := by
    intro st es ns h
    induction h with
    | nil => simp
    | step r σ ρ rest hr hv hρ hrun hs hp ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with h | h
      · exact ho_route_mono (fun e he => List.mem_append_left _ he) f (ih f (by rw [hs]; exact Multiset.mem_add.mpr (.inr h)))
      · exact ho_route_step hrun r hr ρ (ag_mem_prem hs hp) ih f h
    | fresh n hr hn ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with h | h
      · exact ho_route_mono (fun e he => List.mem_append_left _ he) f (ih f h)
      · have hh := Multiset.mem_singleton.mp h
        subst f
        trivial

def hoPlainFlag : HoV → Option HoV
  | .pair (.atom (.pub "ho_cmd")) (.pair _ (.pair (.pair (.atom (.pub "NASC")) x) _)) => some x
  | _ => none

def hoSafe (b : HoBoot HoV) (rekey : Bool) : HoV → Prop
  | .atom c => HoV.atom c ≠ b.seed
  | .pair a c => hoSafe b rekey a ∧ hoSafe b rekey c
  | .kdf a c => HoV.kdf a c ≠ hoAT b false ∧ HoV.kdf a c ≠ hoAT b true ∧ HoV.kdf a c ≠ hoBootGnb b
  | .enc a k => hoSafe b rekey a ∧ (k = hoBootGnb b → hoPlainFlag a ≠ some (hoNascFlag rekey))
  | .aenc a _ => hoSafe b rekey a
  | .pk _ | .residual _ => True

def hoSafeCmd (b : HoBoot HoV) (rekey : Bool) (a c : HoV) := hoSafe b rekey (hoCmdPlain rekey a c)

def hoSelect (xs : List HoV) (ids : List Nat) := ids.filterMap (fun i => xs[i]?)

noncomputable def hoView (b : HoBoot HoV) (rekey : Bool) (f : AgFact HoV) : Prop :=
  let ok := hoSafe b rekey
  let a := f.args
  match f.symbol.name with
  | "Out" | "In" | "K" | "CN" | "NG_RAN" | "HSS" | "Pk" | "UE" | "N2" | "PDU_Session" => ∀ x ∈ a, ok x
  | "SndS" | "Sec" | "RcvS" => ∀ x ∈ hoSelect a [0,1,2,3], ok x
  | "Session_key" => match a with
    | [u,_,.pair _ k] => ok k ∨ u = b.supi
    | _ => True
  | "Ltk_sym" => match a with
    | [u,_,.pair _ k] => ok u ∧ (ok k ∨ u = b.supi)
    | _ => True
  | "Intermediate_key" => ∀ x ∈ hoSelect a [3], ok x
  | "St_1_SRAN" => ∀ x ∈ hoSelect a [0,2,3], ok x
  | "St_2_SRAN" => ∀ x ∈ hoSelect a [0,2,3], ok x
  | "St_1_UE" | "St_2_UE" | "St_3_UE" | "St_4_UE" | "St_4a_UE" | "St_4b_UE" => ∀ x ∈ hoSelect a [0,1,8,9,10], ok x
  | "St_5_UE" => ∀ x ∈ hoSelect a [0,1,3,4,5], ok x
  | "St_1_CN" => ∀ x ∈ hoSelect a [0,3,4,5,6,7,8], ok x
  | "St_2_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10,11], ok x
  | "St_3_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10,11,12], ok x
  | "St_4_CN" | "St_5_CN" | "St_6_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10], ok x
  | "St_6a_CN" | "St_6b_CN" | "St_7_CN" | "St_8_CN" | "St_9_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10,11], ok x
  | "St_10_CN" => ∀ x ∈ hoSelect a [0,2,3,4,5], ok x
  | "St_1_TRAN" => ∀ x ∈ hoSelect a [0,2,3], ok x
  | "St_2_TRAN" | "St_3_TRAN" => ∀ x ∈ hoSelect a [0,2], ok x
  | "St_4_TRAN" => ∀ x ∈ a, ok x
  | _ => True

def hoAllowed (b : HoBoot HoV) (rekey : Bool) (es : List (HoEvent hoModel)) : Prop := ¬ hoAuthorized b rekey es

theorem ho_q_equates_ground : ∀ (ρ : Var → HoV) {t u : Term}, msOk t → msOk u → t.isGround = true → u.isGround = true → hoQ (hoModel.eval ρ t) = hoQ (hoModel.eval ρ u) → hoModel.eval ρ t = hoModel.eval ρ u := by
    intro ρ t u ht hu htg hug he
    let σ : Subst := fun _ => wP ""
    let τ : Var → HoQ := fun _ => hoQ (hoP "")
    have hs : ∀ v, ∃ h : msOk (σ v), τ v = Quotient.mk hoSetoid ⟨σ v,h⟩ := fun _ => ⟨(hoConst (.pub "")).2,rfl⟩
    obtain ⟨ht',hqt⟩ := ho_eval_sub τ σ hs t ht
    obtain ⟨hu',hqu⟩ := ho_eval_sub τ σ hs u hu
    let τ' : Var → HoQ := fun v => hoQ (ρ v)
    have hall : hoQM.eval τ t = hoQM.eval τ u := (agEval_ground hoQM τ τ' t htg).trans (((ho_eval_q ρ t).symm.trans (he.trans (ho_eval_q ρ u))).trans (agEval_ground hoQM τ' τ u hug))
    have hh : EqE thy.equations thy.sig (t.subst σ) (u.subst σ) := Quotient.exact (hqt.symm.trans (hall.trans hqu))
    rw [ho_ground_subst_id σ t htg,ho_ground_subst_id σ u hug] at hh
    exact Model.eval_sound ho_sound ρ hh

theorem ho_key_sep : ∀ (b : HoBoot HoV) (r : Bool) (x y : HoV), (∃ s, b.seed = hoF s) → (∃ u, b.supi = hoF u) → hoSafe b r x → hoSafe b r (.kdf x y) := by
    intro b r x y ⟨s,hs⟩ ⟨u,hu⟩ hx
    change HoV.kdf x y ≠ hoBase b.seed b.supi ∧ HoV.kdf x y ≠ hoNew (hoBase b.seed b.supi) ∧ HoV.kdf x y ≠ hoBootGnb b
    refine ⟨?_,?_,?_⟩
    · intro h
      have he := (HoV.kdf.inj h).1
      rw [he,hs] at hx
      exact hx hs.symm
    · intro h
      have he := (HoV.kdf.inj h).1
      rw [he] at hx
      exact hx.1 rfl
    · intro h
      have he := (HoV.kdf.inj h).1
      rw [he] at hx
      exact hx.1 rfl

theorem ho_boot_match : ∀ {st es ns}, HoRun hoModel st es ns → ∀ (seed : Bool) (b c : HoBoot HoV), hoBootIn b es → hoBootIn c es → (if seed then b.seed else b.pdu) = (if seed then c.seed else c.pdu) → b = c := by
    classical
    letI : DecidableEq hoModel.V := Classical.decEq _
    intro st es ns hr seed b c ⟨e,he,hb⟩ ⟨f,hf,hc⟩ h
    obtain ⟨hs,_,hp,_⟩ := ho_boot_event_view hr he hb
    have hval : ∃ n, (if seed then b.seed else b.pdu) = hoF n := by cases seed <;> assumption
    obtain ⟨n,hn⟩ := hval
    exact ho_boot_unique hoModel (fun he => Const.fresh.inj (HoV.atom.inj he)) hr seed n he hf hb hc hn (h.symm.trans hn)

theorem ho_filtered_double : ∀ {A B : Type} (g : A → B) (P Q : B → Prop) [DecidablePred P] [DecidablePred Q] {s : Multiset A} {a c : A} {f : B}, a ::ₘ c ::ₘ 0 ≤ s → g a = f → g c = f → P f → Q f → 2 ≤ ((s.map g).filter P).countP Q := by
    intro A B g P Q _ _ s a c f hs ha hc hp hq
    rw [Multiset.countP_eq_card_filter]
    have hh := Multiset.card_le_card (Multiset.filter_le_filter (p := Q) (Multiset.filter_le_filter (p := P) (Multiset.map_le_map (f := g) hs)))
    have he : (((a ::ₘ c ::ₘ 0).map g).filter P |>.filter Q).card = 2 := by
      simp only [Multiset.map_cons,Multiset.map_zero,ha,hc,Multiset.filter_cons_of_pos (p := P) _ hp,Multiset.filter_zero,Multiset.filter_cons_of_pos (p := Q) _ hq,Multiset.card_cons,Multiset.card_zero]
    exact he ▸ hh

theorem ho_guard_fresh : ∀ {st es ns}, HoRun hoModel st es ns → ∀ (b : HoBoot HoV), hoBootIn b es → ∀ (r : Rule) (ρ : Var → HoV) (v : String), .rule r ρ ∈ es → frFact (hoFVar v) ∈ r.prems → v ≠ "K_SEAF" → hoFV ρ v ≠ b.seed := by
    classical
    letI : DecidableEq hoModel.V := Classical.decEq _
    intro st es ns hr b ⟨ev,hev,hboot⟩ r ρ v he hfr hv hbad
    obtain ⟨⟨n,hn⟩,_,_,r',ρ',rfl,hbr,hseed⟩ := ho_boot_event_view hr hev hboot
    let d := hoFrUse hoModel b.seed
    have hcred := ho_fr_credit hoModel (fun h => Const.fresh.inj (HoV.atom.inj h)) n hr
    have hsum : (es.map d).sum ≤ 1 := by
      change hoFrSpent hoModel b.seed es ≤ 1
      rw [hn]
      change hoFrSpent hoModel (hoModel.const (.fresh n)) es ≤ 1
      split at hcred <;> omega
    have hm : ∀ (r : Rule) (ρ : Var → HoV) (x : String), frFact (hoFVar x) ∈ r.prems → hoFV ρ x = b.seed → 0 < d (.rule r ρ) := by
      intro r ρ x hx heq
      change 0 < hoTokens hoModel true b.seed (agLin (agInst hoModel ρ r.prems))
      apply Multiset.countP_pos.mpr
      refine ⟨agFr b.seed,Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨frFact (hoFVar x),hx,congrArg agFr heq⟩,rfl⟩,?_⟩
      simp [hoCredit,agFr]
    have hf' : frFact (hoFVar "K_SEAF") ∈ r'.prems := by rcases hbr with rfl|rfl <;> decide
    have hEq := ho_event_positive_unique d es (.rule r ρ) (.rule r' ρ') hsum he hev (hm r ρ v hfr hbad) (hm r' ρ' "K_SEAF" hf' hseed.symm)
    obtain ⟨rfl,rfl⟩ := HoEvent.rule.inj hEq
    let a := frFact (hoFVar v)
    let c := frFact (hoFVar "K_SEAF")
    have hac : c ≠ a := by
      intro h; apply hv
      have hh : [hoFVar "K_SEAF"] = [hoFVar v] := congrArg Fact.args h
      exact (congrArg Var.name (Term.var.inj (List.cons.inj hh).1)).symm
    have hsub : a ::ₘ c ::ₘ 0 ≤ r.prems := by
      rw [← Multiset.cons_erase hfr]
      apply Multiset.cons_le_cons
      exact Multiset.singleton_le.mpr ((Multiset.mem_erase_of_ne hac).mpr hf')
    have hupper : d (.rule r ρ) ≤ 1 := by
      have hbound : ∀ (l : List Nat) (x : Nat), x ∈ l → x ≤ l.sum := by
        intro l x
        induction l with
        | nil => simp
        | cons a l ih =>
          intro hh; rcases List.mem_cons.mp hh with rfl | hh
          · simp
          · have := ih hh; simp only [List.sum_cons]; omega
      exact (hbound _ _ (List.mem_map_of_mem he)).trans hsum
    have hlow : 2 ≤ d (.rule r ρ) := by
      change 2 ≤ hoTokens hoModel true b.seed (agLin (agInst hoModel ρ r.prems))
      unfold hoTokens agLin agInst
      refine ho_filtered_double (agEval hoModel ρ) _ _ hsub (f := agFr b.seed) (congrArg agFr hbad) (congrArg agFr hseed.symm) rfl ?_
      simp [hoCredit,agFr]
    omega

def hoVF (b : HoBoot HoV) (k : Bool) (ρ : Var → HoV) (f : Fact) : Prop := hoView b k (agEval hoModel ρ f)

def hoVC (b : HoBoot HoV) (k : Bool) (ρ : Var → HoV) (r : Rule) : Prop := ∀ f ∈ r.concs, hoVF b k ρ f

def hoVP (b : HoBoot HoV) (k : Bool) (ρ : Var → HoV) (r : Rule) : Prop := ∀ f ∈ r.prems, hoVF b k ρ f

def hoSame (es fs : List (HoEvent hoModel)) : Prop := ∀ e ∈ es, e ∈ fs

theorem ho_safe_ops : ∀ (b : HoBoot HoV) k, (∃ n, b.seed = hoF n) → (∃ n, b.supi = hoF n) → ∀ f : FunctionSymbol, ∀ xs : List HoV, (∀ x ∈ xs, hoSafe b k x) → hoSafe b k (hoOp f xs) := by
    intro b k hs hu f xs hx
    have hkey : ∀ x, hoSafe b k x → x ≠ hoBootGnb b := by intro x h he; subst x; exact h.2.2 rfl
    unfold hoOp
    split
    · exact ⟨hx _ List.mem_cons_self,hx _ (by simp)⟩
    · rename_i a c
      exact (hx (.pair a c) List.mem_cons_self).1
    · rename_i a c
      exact (hx (.pair a c) List.mem_cons_self).2
    · exact ho_key_sep b k _ _ hs hu (hx _ List.mem_cons_self)
    · exact ⟨hx _ List.mem_cons_self,fun h => (hkey _ (hx _ (by simp)) h).elim⟩
    · rename_i a c; exact hx a List.mem_cons_self
    · trivial
    · rename_i a c d
      split
      · exact (hx (.enc a c) List.mem_cons_self).1
      · trivial
    · rename_i a c d
      split
      · exact hx (.aenc a (.pk c)) List.mem_cons_self
      · trivial
    · trivial

theorem ho_safe_pub : ∀ (b : HoBoot HoV) k, (∃ n, b.seed = hoF n) → ∀ s, hoSafe b k (hoP s) := by
    rintro b k ⟨n,hn⟩ s
    change hoP s ≠ b.seed
    rw [hn]
    intro he
    have hh := HoV.atom.inj he
    contradiction

theorem ho_cn_view : ∀ {st es ns}, HoRun hoModel st es ns → ∀ (ρ : Var → HoV) (k : Bool), hoPref (hoFwd k) ρ st → ∃ b : HoBoot HoV, hoBootIn b es ∧ hoFV ρ "SUPI" = b.supi ∧ hoMV ρ "K_AMF" = hoBase b.seed b.supi ∧ hoMV ρ "NH" = HoV.kdf (hoBase b.seed b.supi) (hoBootGnb b) := by
    intro st es ns h ρ k hp
    let fc := wFact "St_1_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID_SRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
    let fp := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID_SRAN",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "SRAN_ID"]
    have hc : hoStateCN ρ ∈ st := hp fc (by cases k <;> decide)
    have hpd : hoPduFact (hoSessionPdu ρ) ∈ st := hp fp (by cases k <;> decide)
    obtain ⟨e,he,b,hb,hr⟩ := ho_startup_run h _ hc (by change "St_1_CN" ∈ _; simp)
    change hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoMV ρ "K_AMF" = hoBase b.seed b.supi ∧ hoFV ρ "SRAN_ID" = b.source ∧ hoFV ρ "PDU_SESSION_ID_SRAN" = b.pdu ∧ hoMV ρ "NH" = HoV.kdf (hoBase b.seed b.supi) (hoBootGnb b) ∧ _ at hr
    obtain ⟨hcn,hseed,hk,hsrc,hpdu,hnh,_⟩ := hr
    have hh := ho_creation_once h (ho_pdu_run h _ hpd _ rfl) (ho_boot_link h b ⟨e,he,hb⟩) hpdu
    exact ⟨b,⟨e,he,hb⟩,congrArg HoPdu.supi hh,hk,hnh⟩

theorem ho_allowed_mono : ∀ {es fs b k}, hoSame es fs → hoAllowed b k fs → hoAllowed b k es := by
    intro es fs b k hm hn h
    apply hn
    rcases h with ⟨e,he,ha⟩ | ⟨e,he,x,hx,d,ha⟩
    · exact .inl ⟨e,hm e he,ha⟩
    · exact .inr ⟨e,hm e he,x,hx,d,ha⟩

theorem ho_sran_output : ∀ {st es ns}, HoRun hoModel st es ns → ∀ {fs : List (HoEvent hoModel)} {sf nf} (hfin : HoRun hoModel sf fs nf), hoSame es fs → ∀ (b : HoBoot HoV) k, hoBootIn b fs → hoAllowed b k fs → ∀ (ρ : Var → HoV), hoPref rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer ρ st → (hoMV ρ "K_gNB" = hoBootGnb b → hoMV ρ "K_AMF_change_flag" ≠ hoNascFlag k) := by
    intro st es ns hrun fs sf nf hfin hm b k hb hn ρ hp hkey hflag
    let p := wFact "St_2_SRAN" [hoFVar "SRAN_ID",hoMVar "K_gNB",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID"]
    let nasc := wPair (wP "NASC") (hoMVar "K_AMF_change_flag")
    let m := wPair (wP "ho_cmd") (wPair (hoMVar "NCC") (wPair nasc (wPair (hoMVar "T2STC") (hoFVar "PDU_SESSION_ID"))))
    let f := wFact "RcvS" [hoFVar "cid_N2",hoFVar "CN_ID",hoFVar "SRAN_ID",m]
    have hsr : hoSranState ρ ∈ st := hp p (by decide)
    obtain ⟨e,he,c,hc,hrel⟩ := ho_startup_run hrun _ hsr (by change "St_2_SRAN" ∈ _; simp)
    change hoFV ρ "SRAN_ID" = c.source ∧ hoMV ρ "K_gNB" = hoBootGnb c ∧ hoFV ρ "PDU_SESSION_ID" = c.pdu at hrel
    obtain ⟨ha,hg,hd⟩ := hrel
    have hsb : c.seed = b.seed := (HoV.kdf.inj (HoV.kdf.inj (hg.symm.trans hkey)).1).1
    have heq := ho_boot_match hfin true c b ⟨e,hm e he,hc⟩ hb hsb
    subst c
    have hroute := ho_route_run hrun _ (hp f (by decide))
    change hoSecureOrigin es (hoFV ρ "SRAN_ID") (hoModel.eval ρ m) at hroute
    rcases hroute (hoMV ρ "K_AMF_change_flag") (hoFV ρ "PDU_SESSION_ID") rfl with ⟨c,hc,hs⟩ | ⟨e',he',d,hrev⟩
    · obtain ⟨hc',k',hfl,hs⟩ := hs
      have hcp : c.pdu = b.pdu := hc.trans hd
      have hcb := ho_boot_match hfin false c b (by obtain ⟨e',he',hu⟩ := hc'; exact ⟨e',hm e' he',hu⟩) hb hcp
      subst c
      have hk : k' = k := by
        have hx := Const.pub.inj (HoV.atom.inj (hfl.symm.trans hflag))
        cases k' <;> cases k <;> first | rfl | (exfalso; exact (by decide : "1" ≠ "0") hx) | (exfalso; exact (by decide : "0" ≠ "1") hx)
      subst k'
      obtain ⟨ev,hv,hrv⟩ := hs
      exact hn (.inl ⟨ev,hm ev hv,hrv⟩)
    · exact hn (.inr ⟨e',hm e' he',b.source,by simp [hoHonestContext],d,ha ▸ hrev⟩)

def hoGuard (b : HoBoot HoV) (ρ : Var → HoV) (r : Rule) : Prop := ∀ v, frFact (hoFVar v) ∈ r.prems → v ≠ "K_SEAF" → hoFV ρ v ≠ b.seed

def hoBootPair (b : HoBoot HoV) (ρ : Var → HoV) : Prop := hoFV ρ "K_SEAF" = b.seed → hoFV ρ "SUPI" = b.supi

def hoInputKeys (b : HoBoot HoV) (ρ : Var → HoV) : Prop := ∃ c : HoBoot HoV,
  (c.seed = b.seed → c.supi = b.supi) ∧ hoFV ρ "SUPI" = c.supi ∧ hoMV ρ "K_AMF" = hoBase c.seed c.supi ∧ hoMV ρ "NH" = HoV.kdf (hoBase c.seed c.supi) (hoBootGnb c)

def hoFlagGuard (b : HoBoot HoV) (k : Bool) (ρ : Var → HoV) : Prop := hoMV ρ "K_gNB" = hoBootGnb b → hoMV ρ "K_AMF_change_flag" ≠ hoNascFlag k

def hoRevGuard (b : HoBoot HoV) (ρ : Var → HoV) (r : Rule) : Prop := ∀ u d, hoAFact "Rev" [u,d] ∈ hoRa ρ r → u ≠ b.supi

theorem ho_key_shape_helpers : ∀ (b : HoBoot HoV) (k : Bool), (∃ u, b.supi = hoF u) → (∃ s, b.seed = hoF s) → (∀ x y z, hoSafe b k (.kdf x (.kdf y z))) ∧ (∀ x y z w, hoSafe b k (.kdf (.kdf (.kdf x y) z) w)) := by
    rintro b k ⟨u,hu⟩ ⟨s,hs⟩
    constructor
    · intro x y z
      refine ⟨?_,?_,?_⟩ <;> intro h
      · have hh : HoV.kdf y z = b.supi := (HoV.kdf.inj h).2
        rw [hu] at hh; cases hh
      · have hh : HoV.kdf y z = hoP "0x01" := (HoV.kdf.inj h).2
        cases hh
      · have hh : HoV.kdf y z = hoP "MAX_NAS_COUNT" := (HoV.kdf.inj h).2
        cases hh
    · intro x y z w
      refine ⟨?_,?_,?_⟩ <;> intro h
      · have hh : HoV.kdf (.kdf x y) z = b.seed := (HoV.kdf.inj h).1
        rw [hs] at hh; cases hh
      · have hh : HoV.kdf x y = b.seed := (HoV.kdf.inj (HoV.kdf.inj h).1).1
        rw [hs] at hh; cases hh
      · have hh : HoV.kdf x y = b.seed := (HoV.kdf.inj (HoV.kdf.inj h).1).1
        rw [hs] at hh; cases hh

theorem ho_derive_view_inputs : ∀ {st es ns} (h : HoRun hoModel st es ns) {fs sf nf} (hf : HoRun hoModel sf fs nf), hoSame es fs → ∀ b k, hoBootIn b fs → hoAllowed b k fs → ∀ r ρ, r ∈ thy.protocol → .rule r ρ ∈ fs → hoPref r ρ st → (∃ n, b.seed = hoF n) ∧ (∃ n, b.supi = hoF n) ∧ (∀ v, ∃ n, hoFV ρ v = hoF n) ∧ hoGuard b ρ r ∧ (r = rule_init_UE ∨ r = rule_init_next_handover → hoBootPair b ρ) ∧ (r = hoFwd false ∨ r = hoFwd true → hoInputKeys b ρ) ∧ (r = rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer → hoFlagGuard b k ρ) ∧ hoRevGuard b ρ r := by
    intro st es ns h fs sf nf hf hm b k hb ha r ρ hr he hp
    have hb' := hb
    obtain ⟨e,he',hboot⟩ := hb'
    obtain ⟨hs,hu,_,_⟩ := ho_boot_event_view hf he' hboot
    obtain ⟨_,σ,hσ,hρ⟩ := ho_event_valid hoModel hf r ρ he
    refine ⟨hs,hu,ag_val_fresh hoModel hσ hρ,fun v => ho_guard_fresh hf b hb r ρ v he,?_,?_,?_,?_⟩
    · intro hcase heq
      rcases hcase with rfl|rfl
      · let c : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
        exact congrArg HoBoot.supi (ho_boot_match hf true c b ⟨_,he,rfl⟩ hb heq)
      · let c : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
        exact congrArg HoBoot.supi (ho_boot_match hf true c b ⟨_,he,rfl⟩ hb heq)
    · intro hcase
      have hh : ∃ k', r = hoFwd k' := hcase.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
      obtain ⟨k',rfl⟩ := hh
      obtain ⟨c,⟨f,hf',hc⟩,h1,h2,h3⟩ := ho_cn_view h ρ k' hp
      exact ⟨c,fun heq => congrArg HoBoot.supi (ho_boot_match hf true c b ⟨f,hm f hf',hc⟩ hb heq),h1,h2,h3⟩
    · intro heq; subst r
      exact ho_sran_output h hf hm b k hb ha ρ hp
    · intro u d hm heq
      subst u
      exact ha (.inr ⟨.rule r ρ,he,b.supi,by simp [hoHonestContext],d,hm⟩)

theorem ho_view_md : ∀ b k (ρ : Var → HoV) r, r ∈ MD.MDRules thy.sig → (∃ n, b.seed = hoF n) → (∃ n, b.supi = hoF n) → (∃ n, ρ ⟨"x.0",.pub⟩ = hoP n) → (∃ n, hoFV ρ "x.0" = hoF n) → hoGuard b ρ r → hoVP b k ρ r → hoVC b k ρ r := by
    intro b k ρ r hr hs hu hpub hf hguard hp
    have hcases : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, MD.fn f = r := by
      simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc] using hr
    rcases hcases with rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
    · intro f hf
      have he := Multiset.mem_singleton.mp hf
      subst f
      exact hp (wFact "Out" [MD.x 0]) (by decide)
    · intro f hf
      have he := Multiset.mem_singleton.mp hf
      subst f
      exact hp (kFact (MD.x 0)) (by decide)
    · intro f hmem
      have he := Multiset.mem_singleton.mp hmem
      subst f
      have hh := hguard "x.0" (by decide) (by decide)
      obtain ⟨n,hn⟩ := hf
      change ∀ x : HoV, x ∈ [hoFV ρ "x.0"] → hoSafe b k x
      rw [hn] at hh ⊢
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact hh
    · intro f hmem
      have he := Multiset.mem_singleton.mp hmem
      subst f
      obtain ⟨n,hn⟩ := hpub
      change ∀ x : HoV, x ∈ [ρ ⟨"x.0",.pub⟩] → hoSafe b k x
      rw [hn]
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact ho_safe_pub b k hs n
    · intro f hmem
      have he : f = kFact (.app fn (MD.args fn.arity)) := Multiset.mem_singleton.mp hmem
      subst f
      change ∀ x : HoV, x ∈ [hoModel.eval ρ (.app fn (MD.args fn.arity))] → hoSafe b k x
      intro x hx
      rw [List.mem_singleton.mp hx]
      have he := Model.eval_app hoModel ρ fn (MD.args fn.arity)
      exact he.symm ▸ ho_safe_ops b k hs hu fn _ (by
        intro x hx
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
        have hh : kFact t ∈ (MD.fn fn).prems := Multiset.mem_coe.mpr (List.mem_map_of_mem ht)
        exact hp _ hh _ List.mem_cons_self)

theorem ho_owner_keys : ∀ b k (ρ : Var → HoV), (∃ n, b.seed = hoF n) → (∃ n, b.supi = hoF n) → (∀ n, ∃ m, hoFV ρ n = hoF m) → hoBootPair b ρ → (hoSafe b k (hoFV ρ "K_SEAF") ∨ hoFV ρ "SUPI" = b.supi) ∧ (hoSafe b k (hoBase (hoFV ρ "K_SEAF") (hoFV ρ "SUPI")) ∨ hoFV ρ "SUPI" = b.supi) ∧ (hoSafe b k (hoGnb (hoBase (hoFV ρ "K_SEAF") (hoFV ρ "SUPI"))) ∨ hoFV ρ "SUPI" = b.supi) := by
    intro b k ρ hs hu hv hp
    by_cases he : hoFV ρ "K_SEAF" = b.seed
    · exact ⟨Or.inr (hp he),Or.inr (hp he),Or.inr (hp he)⟩
    · obtain ⟨n,hn⟩ := hv "K_SEAF"
      have ha : hoSafe b k (hoFV ρ "K_SEAF") := by rw [hn] at he ⊢; exact he
      have hb := ho_key_sep b k _ (hoFV ρ "SUPI") hs hu ha
      exact ⟨Or.inl ha,Or.inl hb,Or.inl (ho_key_sep b k _ (hoP "MAX_NAS_COUNT") hs hu hb)⟩

def hoProtocolView : Prop := ∀ (b : HoBoot HoV) (k : Bool) (ρ : Var → HoV) (r : Rule), r ∈ thy.rules → (∃ n, b.seed = hoF n) → (∃ n, b.supi = hoF n) → (∀ v, ∃ n, hoFV ρ v = hoF n) → hoGuard b ρ r → (r = rule_init_UE ∨ r = rule_init_next_handover → hoBootPair b ρ) → (r = hoFwd false ∨ r = hoFwd true → hoInputKeys b ρ) → (r = rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer → hoFlagGuard b k ρ) → hoRevGuard b ρ r → hoVP b k ρ r → hoVC b k ρ r

theorem ho_command_from_view : hoProtocolView → hoCommandOrigin := by
    intro hv
    have aux : ∀ {st es ns}, HoRun hoModel st es ns → ∀ {fs sf nf}, HoRun hoModel sf fs nf → hoSame es fs → ∀ b k, hoBootIn b fs → hoAllowed b k fs → ∀ f ∈ st, hoView b k f := by
      intro st es ns h
      induction h with
      | nil => simp
      | @step s t ns r σ ρ rest hr hσ hρ hp hs hper ih =>
        intro fs sf nf hf hm b k hb ha f hmem
        have hm' : hoSame t fs := fun e he => hm e (List.mem_append_left _ he)
        have hprior := ih hf hm' b k hb ha
        rcases Multiset.mem_add.mp hmem with h | h
        · exact hprior f (by rw [hs]; exact Multiset.mem_add.mpr (.inr h))
        · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp h
          have hpre : hoPref r ρ s := ag_mem_prem hs hper
          obtain ⟨hseed,hu,hvals,hfr,hb',hcn,hflag,hrev⟩ := ho_derive_view_inputs hp hf hm' b k hb ha r ρ hr (hm _ (by simp)) hpre
          have hview : hoVP b k ρ r := fun g hg => hprior _ (hpre g hg)
          rcases hr with h | h
          · exact hv b k ρ r h hseed hu hvals hfr hb' hcn hflag hrev hview g hg
          · obtain ⟨n,hn⟩ := agPub_of_val hσ ⟨"x.0",.pub⟩ rfl
            have he : ρ ⟨"x.0",.pub⟩ = hoP n := (hρ _).trans (congrArg (hoModel.eval ρ) hn)
            exact ho_view_md b k ρ r h hseed hu ⟨n,he⟩ (hvals _) hfr hview g hg
      | fresh n hr hn ih =>
        intro fs sf nf hf hm b k hb ha f hmem
        rcases Multiset.mem_add.mp hmem with h | h
        · exact ih hf (fun e he => hm e (List.mem_append_left _ he)) b k hb ha f h
        · have he := Multiset.mem_singleton.mp h
          subst f
          trivial
    intro ns es st hr b k a c hb hin
    by_contra hn
    have hs := aux hr hr (fun _ h => h) b k hb hn _ hin
    have hh : hoSafe b k (.enc (hoCmdPlain k a c) (hoBootGnb b)) := hs _ List.mem_cons_self
    apply hh.2 rfl
    cases k <;> rfl

theorem ho_forward_keys_safe : ∀ b k ρ, (∃ n, b.seed = hoF n) → (∃ n, b.supi = hoF n) → hoInputKeys b ρ → (hoSafe b k (hoNew (hoMV ρ "K_AMF")) ∨ hoFV ρ "SUPI" = b.supi) ∧ hoSafe b k (HoV.kdf (hoNew (hoMV ρ "K_AMF")) (hoP "MAX_NAS_COUNT")) ∧ hoSafe b k (HoV.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH")) := by
    intro b k ρ hs hu ⟨c,hmatch,hsub,hx,hnh⟩
    obtain ⟨hd,hd'⟩ := ho_key_shape_helpers b k hu hs
    rw [hx,hnh,hsub]
    refine ⟨?_,hd' _ _ _ _,hd _ _ _⟩
    by_cases he : c.seed = b.seed
    · exact Or.inr (hmatch he)
    · refine Or.inl ⟨?_,?_,?_⟩ <;> intro h
      · obtain ⟨s,hs⟩ := hs
        have hh : hoBase c.seed c.supi = b.seed := (HoV.kdf.inj h).1
        rw [hs] at hh; cases hh
      · exact he (HoV.kdf.inj (HoV.kdf.inj h).1).1
      · have hh : "0x01" = "MAX_NAS_COUNT" := Const.pub.inj (HoV.atom.inj (HoV.kdf.inj h).2)
        exact (by decide : "0x01" ≠ "MAX_NAS_COUNT") hh

theorem ho_reveal_guard : ∀ (b : HoBoot HoV) (ρ : Var → HoV) (r : Rule) (u x : Term), hoRevGuard b ρ r → wFact "Rev" [u,x] ∈ r.acts → hoModel.eval ρ u ≠ b.supi := by
    intro b ρ r u x hr hm
    apply hr _ (hoModel.eval ρ x)
    exact Multiset.mem_map.mpr ⟨_,hm,rfl⟩

def hcTag (k : HoV) := HoV.pair (hoP "CN") (.pair (hoP "UE") (.pair (hoP "K_AMF") k))
def hcSigned (name : String) (a b k : HoV) : AgFact HoV := hoAFact name [a,b,hcTag k]
def hcTagged (name : String) (a b q : Term) : Fact := wFact name [a,b,wPair (wP "CN") (wPair (wP "UE") (wPair (wP "K_AMF") q))]
def hcFinal := rule_cn_rcv_registration_complete_snd_rrc_iai
def hcReg := hoP "registration_complete"
def hcCNSlots (name : String) : List Nat :=
  match name with
  | "St_1_CN" => [0,1,2,3,5]
  | "St_2_CN" => [0,1,2,4,7]
  | "St_3_CN" | "St_4_CN" | "St_5_CN" | "St_6_CN" => [0,1,2,4,8-1]
  | "St_6a_CN" | "St_6b_CN" | "St_7_CN" => [0,1,2,5,7]
  | _ => []
def hcCNData (f : AgFact HoV) := hoSelect f.args (hcCNSlots f.symbol.name)
def hcUEData (f : AgFact HoV) : List HoV :=
  match f.symbol.name with
  | "St_2_UE" | "St_3_UE" | "St_4_UE" | "St_4a_UE" | "St_4b_UE" => hoSelect f.args [0,9,4]
  | _ => []
def hcCNInv (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  ∀ c s k a p, hcCNData f = [c,s,k,a,p] → ∃ b : HoBoot HoV, hoBootIn b es ∧ c = b.core ∧ s = b.seed ∧ a = b.source ∧ p = b.pdu ∧ ∃ rekey, k = hoAT b rekey
def hcUEInv (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  ∀ u c k, hcUEData f = [u,c,k] → ∃ b : HoBoot HoV, hoBootIn b es ∧ u = b.supi ∧ c = b.core ∧ ∃ rekey, k = hoAT b rekey ∧ ∃ e ∈ es, hcSigned "Running" u c k ∈ hoEventActs hoModel e

def hcData (f : AgFact HoV) :=
  hoSelect f.args (if f.symbol.name = "St_3_CN" then [0,1,2,4,8] else if f.symbol.name ∈ (["St_4_CN","St_5_CN","St_6_CN"] : List String) then [0,1,2,4,6] else hcCNSlots f.symbol.name)
def hcLine (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  ∀ c s k a p, hcData f = [c,s,k,a,p] → ∃ b : HoBoot HoV, hoBootIn b es ∧ c = b.core ∧ s = b.seed ∧ a = b.source ∧ p = b.pdu ∧ ∃ rekey, k = hoAT b rekey
abbrev hcR := fun (es : List (HoEvent hoModel)) (u c k : HoV) => ∃ e ∈ es, hcSigned "Running" u c k ∈ hoEventActs hoModel e
def hcSkip (r : Rule) : Prop := r ≠ rule_init_UE ∧ r ≠ rule_init_next_handover ∧ r ≠ hoFwd false ∧ r ≠ hoFwd true ∧ r ≠ hoUERule false ∧ r ≠ hoUERule true

theorem hc_copy : ∀ r ∈ thy.protocol, hcSkip r → ∀ (ρ : Var → HoV) f, f ∈ r.concs → (hcData (agEval hoModel ρ f) = [] ∨ ∃ g ∈ r.prems, hcData (agEval hoModel ρ f) = hcData (agEval hoModel ρ g)) ∧ (hcUEData (agEval hoModel ρ f) = [] ∨ ∃ g ∈ r.prems, hcUEData (agEval hoModel ρ f) = hcUEData (agEval hoModel ρ g)) := by
    intro r hr hx ρ f hf
    rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨g,hg,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals try solve | exact (hx.1 rfl).elim | exact (hx.2.1 rfl).elim | exact (hx.2.2.1 rfl).elim | exact (hx.2.2.2.1 rfl).elim | exact (hx.2.2.2.2.1 rfl).elim | exact (hx.2.2.2.2.2 rfl).elim
      all_goals simp only [hcFinal,rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      all_goals rcases hf with rfl | rfl | rfl
      all_goals constructor <;> first | exact Or.inl rfl | (apply Or.inr; exact ⟨_, Multiset.mem_coe.mpr List.mem_cons_self, rfl⟩)
    all_goals simp only [MD.out,MD.inn,MD.pub,MD.fresh,MD.fn,Multiset.mem_singleton] at hf
    all_goals subst f
    all_goals exact ⟨.inl rfl,.inl rfl⟩

theorem hc_newline : ∀ {es f} (b : HoBoot HoV) (r : Bool), hoBootIn b es → hcData f = [b.core,b.seed,hoAT b r,b.source,b.pdu] → hcLine es f := by
    intro es f b r hb hf c s k a p he
    have hh := hf.symm.trans he
    simp only [List.cons.injEq,and_true] at hh
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hh
    exact ⟨b,hb,rfl,rfl,rfl,rfl,r,rfl⟩

def hcSafe (b : HoBoot HoV) (r : Bool) : HoV → Prop
  | .atom c => HoV.atom c ≠ b.seed
  | .pair a c => hcSafe b r a ∧ hcSafe b r c
  | .kdf a c => hoSafe b false (.kdf a c)
  | .enc a k => hcSafe b r a ∧ (a = hcReg → k ≠ hoAT b r)
  | .aenc a _ => hcSafe b r a
  | .pk _ | .residual _ => True
noncomputable def hcView (b : HoBoot HoV) (rekey : Bool) (f : AgFact HoV) : Prop :=
  let ok := hcSafe b rekey
  let a := f.args
  match f.symbol.name with
  | "Out" | "In" | "K" | "CN" | "NG_RAN" | "HSS" | "Pk" | "UE" | "N2" | "PDU_Session" => ∀ x ∈ a, ok x
  | "SndS" | "Sec" | "RcvS" => ∀ x ∈ hoSelect a [0,1,2,3], ok x
  | "Session_key" => match a with
    | [u,_,.pair _ k] => ok k ∨ u = b.supi
    | _ => True
  | "Ltk_sym" => match a with
    | [u,_,.pair _ k] => ok u ∧ (ok k ∨ u = b.supi)
    | _ => True
  | "Intermediate_key" => ∀ x ∈ hoSelect a [3], ok x
  | "St_1_SRAN" | "St_2_SRAN" => ∀ x ∈ hoSelect a [0,2,3], ok x
  | "St_1_UE" | "St_2_UE" | "St_3_UE" | "St_4_UE" | "St_4a_UE" | "St_4b_UE" => ∀ x ∈ hoSelect a [0,1,8,9,10], ok x
  | "St_5_UE" => ∀ x ∈ hoSelect a [0,1,3,4,5], ok x
  | "St_1_CN" => ∀ x ∈ hoSelect a [0,3,4,5,6,7,8], ok x
  | "St_2_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10,11], ok x
  | "St_3_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10,11,12], ok x
  | "St_4_CN" | "St_5_CN" | "St_6_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10], ok x
  | "St_6a_CN" | "St_6b_CN" | "St_7_CN" | "St_8_CN" | "St_9_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10,11], ok x
  | "St_10_CN" => ∀ x ∈ hoSelect a [0,2,3,4,5], ok x
  | "St_1_TRAN" => ∀ x ∈ hoSelect a [0,2,3], ok x
  | "St_2_TRAN" | "St_3_TRAN" => ∀ x ∈ hoSelect a [0,2], ok x
  | "St_4_TRAN" => ∀ x ∈ a, ok x
  | _ => True
def hcCompleteRule (b : Bool) := if b then rule_ue_rcv_registration_accept_snd_registration_complete_1 else rule_ue_rcv_registration_accept_snd_registration_complete_2
def hcVP (b : HoBoot HoV) (k : Bool) (ρ : Var → HoV) (r : Rule) : Prop := ∀ f ∈ r.prems, hcView b k (agEval hoModel ρ f)
def hcVC (b : HoBoot HoV) (k : Bool) (ρ : Var → HoV) (r : Rule) : Prop := ∀ f ∈ r.concs, hcView b k (agEval hoModel ρ f)
def hcNoRev (es : List (HoEvent hoModel)) (u : HoV) := ∀ e ∈ es, ∀ d, hoAFact "Rev" [u,d] ∉ hoEventActs hoModel e

theorem hc_ue_special : ∀ {st es ns}, HoRun hoModel st es ns → ∀ k ρ, hoPref (hoUERule k) ρ st → ∀ f ∈ (hoUERule k).concs, hcLine (es ++ [.rule (hoUERule k) ρ]) (agEval hoModel ρ f) ∧ hcUEInv (es ++ [.rule (hoUERule k) ρ]) (agEval hoModel ρ f) := by
    intro st es ns hr k ρ hp f hf
    have hh : hoUEState ρ ∈ st := hp (wFact "St_1_UE" [hoFVar "SUPI",hoFVar "GUTI_5G",hoFVar "K_SEAF_initial",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB",hoMVar "NH",hoMVar "NCC",hoFVar "SRAN_ID",hoFVar "CN_ID",hoFVar "HN_ID"]) (by cases k <;> decide)
    obtain ⟨e,he,b,hb,hv⟩ := ho_startup_run hr _ hh (by change "St_1_UE" ∈ _; simp)
    change hoFV ρ "SUPI" = b.supi ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoMV ρ "K_AMF" = hoBase b.seed b.supi ∧ _ ∧ _ ∧ _ ∧ _ ∧ hoFV ρ "CN_ID" = b.core at hv
    obtain ⟨hu,hs,hk,_,_,_,_,hc⟩ := hv
    have hb' : hoBootIn b (es ++ [.rule (hoUERule k) ρ]) := ⟨e,List.mem_append_left _ he,hb⟩
    have hrun : hcSigned "Running" (hoFV ρ "SUPI") (hoFV ρ "CN_ID") (hoUEKey k ρ) ∈ hoEventActs hoModel (.rule (hoUERule k) ρ) := by
      change _ ∈ hoRa ρ (hoUERule k)
      cases k
      · let f := hcTagged "Running" (hoFVar "SUPI") (hoFVar "CN_ID") (hoMVar "K_AMF")
        exact Multiset.mem_map.mpr ⟨f,(by decide : f ∈ rule_ue_rcv_ho_cmd_old_kamf.acts),rfl⟩
      · let f := hcTagged "Running" (hoFVar "SUPI") (hoFVar "CN_ID") (wKdf (hoMVar "K_AMF") (wP "0x01"))
        exact Multiset.mem_map.mpr ⟨f,(by decide : f ∈ rule_ue_rcv_ho_cmd_new_kamf.acts),rfl⟩
    constructor
    · intro c s x a p h
      cases k <;> have heq := Multiset.mem_coe.mp hf <;> rw [List.mem_singleton] at heq <;> subst f <;> contradiction
    · intro u c x h
      have heq : [hoFV ρ "SUPI",hoFV ρ "CN_ID",hoUEKey k ρ] = [u,c,x] := by
        cases k <;> have heq := Multiset.mem_coe.mp hf <;> rw [List.mem_singleton] at heq <;> subst f <;> exact h
      simp only [List.cons.injEq,and_true] at heq
      obtain ⟨rfl,rfl,rfl⟩ := heq
      exact ⟨b,hb',hu,hc,k,by cases k <;> first | exact hk | exact congrArg hoNew hk,.rule (hoUERule k) ρ,by simp,hrun⟩

theorem hc_special : ∀ {st es ns}, HoRun hoModel st es ns → ∀ r ρ, hoPref r ρ st → ¬ hcSkip r → ∀ f ∈ r.concs, hcLine (es ++ [.rule r ρ]) (agEval hoModel ρ f) ∧ hcUEInv (es ++ [.rule r ρ]) (agEval hoModel ρ f) := by
    classical
    intro st es ns hr r ρ hp hx f hf
    have hh : (r = rule_init_UE ∨ r = rule_init_next_handover) ∨ (∃ k, r = hoFwd k) ∨ (∃ k, r = hoUERule k) := by
      by_contra h
      apply hx
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro he <;> subst r
      · exact h (.inl (.inl rfl))
      · exact h (.inl (.inr rfl))
      · exact h (.inr (.inl ⟨false,rfl⟩))
      · exact h (.inr (.inl ⟨true,rfl⟩))
      · exact h (.inr (.inr ⟨false,rfl⟩))
      · exact h (.inr (.inr ⟨true,rfl⟩))
    rcases hh with (rfl|rfl) | (⟨k,rfl⟩ | ⟨k,rfl⟩)
    · let b : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
      have hb : hoBootIn b (es ++ [.rule rule_init_UE ρ]) := ⟨.rule rule_init_UE ρ,by simp,rfl⟩
      simp only [rule_init_UE,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> first | exact hc_newline b false hb rfl | (simp only [hcLine,hcUEInv]; intros; contradiction)
    · let b : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
      have hb : hoBootIn b (es ++ [.rule rule_init_next_handover ρ]) := ⟨.rule rule_init_next_handover ρ,by simp,rfl⟩
      simp only [rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor <;> first | exact hc_newline b false hb rfl | (simp only [hcLine,hcUEInv]; intros; contradiction)
    · have hh : hoStateCN ρ ∈ st := hp (wFact "St_1_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID_SRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]) (by cases k <;> decide)
      obtain ⟨e,he,b,hb,hv⟩ := ho_startup_run hr _ hh (by change "St_1_CN" ∈ _; simp)
      change hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoMV ρ "K_AMF" = hoBase b.seed b.supi ∧ hoFV ρ "SRAN_ID" = b.source ∧ hoFV ρ "PDU_SESSION_ID_SRAN" = b.pdu ∧ _ at hv
      obtain ⟨hc,hs,hk,ha,hp',_⟩ := hv
      have hb' : hoBootIn b (es ++ [.rule (hoFwd k) ρ]) := ⟨e,List.mem_append_left _ he,hb⟩
      cases k
      · change f ∈ rule_cn_fwd_ho_req_hkd_old_kamf.concs at hf
        simp only [rule_cn_fwd_ho_req_hkd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> constructor
        all_goals try solve | simp only [hcLine,hcUEInv]; intros; contradiction
        apply hc_newline b false hb'
        change [hoFV ρ "CN_ID",hoFV ρ "K_SEAF",hoMV ρ "K_AMF",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID_SRAN"] = _
        rw [hc,hs,hk,ha,hp']; rfl
      · change f ∈ rule_cn_fwd_ho_req_hkd_new_kamf.concs at hf
        simp only [rule_cn_fwd_ho_req_hkd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> constructor
        all_goals try solve | simp only [hcLine,hcUEInv]; intros; contradiction
        apply hc_newline b true hb'
        change [hoFV ρ "CN_ID",hoFV ρ "K_SEAF",hoNew (hoMV ρ "K_AMF"),hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID_SRAN"] = _
        rw [hc,hs,hk,ha,hp']; rfl
    · exact hc_ue_special hr k ρ hp f hf

theorem hc_line_run : ∀ {st es ns}, HoRun hoModel st es ns → ∀ f ∈ st, hcLine es f ∧ hcUEInv es f := by
    classical
    have mono : ∀ {es fs f}, hoSame es fs → (hcLine es f ∧ hcUEInv es f) → hcLine fs f ∧ hcUEInv fs f := by
      intro es fs f hm h
      constructor
      · intro c s k a p he
        obtain ⟨b,⟨e,he',hb⟩,h⟩ := h.1 c s k a p he
        exact ⟨b,⟨e,hm e he',hb⟩,h⟩
      · intro u c k he
        obtain ⟨b,⟨e,he',hb⟩,hu,hc,r,hk,e',he'',hr⟩ := h.2 u c k he
        exact ⟨b,⟨e,hm e he',hb⟩,hu,hc,r,hk,e',hm e' he'',hr⟩
    intro st es ns h
    induction h with
    | nil => simp
    | @step s t ns r σ ρ rest hr hσ hρ hp hs hper ih =>
      intro f h
      have hm : hoSame t (t ++ [.rule r ρ]) := fun _ => List.mem_append_left _
      have hv : hoPref r ρ s := ag_mem_prem hs hper
      rcases Multiset.mem_add.mp h with h|h
      · exact mono hm (ih f (by rw [hs]; exact Multiset.mem_add.mpr (.inr h)))
      · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp h
        by_cases hh : hcSkip r
        · obtain ⟨h1,h2⟩ := hc_copy r hr hh ρ g hg
          constructor
          · rcases h1 with he | ⟨p,hp',he⟩
            · intro c s k a p h; rw [he] at h; contradiction
            · intro c s k a q h; exact (mono hm (ih _ (hv p hp'))).1 c s k a q (he.symm.trans h)
          · rcases h2 with he | ⟨p,hp',he⟩
            · intro u c k h; rw [he] at h; contradiction
            · intro u c k h; exact (mono hm (ih _ (hv p hp'))).2 u c k (he.symm.trans h)
        · exact hc_special hp r ρ hv hh g hg
    | fresh n hp hn ih =>
      intro f h
      rcases Multiset.mem_add.mp h with h|h
      · exact mono (fun _ => List.mem_append_left _) (ih _ h)
      · obtain rfl := Multiset.mem_singleton.mp h
        constructor <;> (simp only [hcLine,hcUEInv]; intros; contradiction)

def hcProtocol : Prop := ∀ b k ρ r, r ∈ thy.rules → (∃ n, b.seed = hoF n) → (∃ n, b.supi = hoF n) → (∀ v, ∃ n, hoFV ρ v = hoF n) → hoGuard b ρ r → (r = rule_init_UE ∨ r = rule_init_next_handover → hoBootPair b ρ) → (r = hoFwd false ∨ r = hoFwd true → hoInputKeys b ρ) → (r = hcCompleteRule false ∨ r = hcCompleteRule true → hoMV ρ "K_AMF" ≠ hoAT b k) → hoRevGuard b ρ r → hcVP b k ρ r → hcVC b k ρ r
noncomputable def hcToken (x : HoV) (f : AgFact HoV) : Bool :=
  if f.symbol.name = "Fr" then f.args == [x]
  else if f.symbol.name ∈ (["St_1_CN","St_2_CN","St_3_CN","St_4_CN","St_5_CN","St_6_CN","St_6a_CN","St_6b_CN","St_7_CN"] : List String) then f.args[1]? == some x else false
noncomputable def hcCount (x : HoV) (st : Multiset (AgFact HoV)) := st.countP (fun f => hcToken x f = true)
noncomputable def hcSpend (x : HoV) (e : HoEvent hoModel) : Nat := match e with
  | .rule r ρ => if r.name = "cn_rcv_registration_complete_snd_rrc_iai" ∧ hoFV ρ "K_SEAF" = x then 1 else 0
  | .fresh _ => 0
noncomputable def hcSpent (x : HoV) (es : List (HoEvent hoModel)) := (es.map (hcSpend x)).sum

theorem hc_key_seed : ∀ (b c : HoBoot HoV) k l, (∃ n, b.seed = hoF n) → (∃ n, c.seed = hoF n) → hoAT b k = hoAT c l → b.seed = c.seed := by
    intro b c k l ⟨n,hn⟩ ⟨m,hm⟩ h
    cases k <;> cases l
    · exact (HoV.kdf.inj h).1
    · have hh : b.seed = hoBase c.seed c.supi := (HoV.kdf.inj h).1
      rw [hn] at hh; cases hh
    · have hh : hoBase b.seed b.supi = c.seed := (HoV.kdf.inj h).1
      rw [hm] at hh; cases hh
    · exact (HoV.kdf.inj (HoV.kdf.inj h).1).1

theorem hc_safe_ops : ∀ b k, (∃ n, b.seed = hoF n) → ∀ f xs, (∀ x ∈ xs, hcSafe b k x) → hcSafe b k (hoOp f xs) := by
    intro b k hs f xs hx
    have hsep : ∀ x, hcSafe b k x → x ≠ hoAT b k := by
      intro x h he; subst x
      cases k
      · change hoAT b false ≠ hoAT b false ∧ _ at h; exact h.1 rfl
      · change _ ∧ hoAT b true ≠ hoAT b true ∧ _ at h; exact h.2.1 rfl
    have hkd : ∀ x y, hcSafe b k x → hcSafe b k (.kdf x y) := by
      intro x y h
      have ha : x ≠ b.seed := by
        intro he; subst x
        obtain ⟨n,hn⟩ := hs; rw [hn] at h
        exact h hn.symm
      change HoV.kdf x y ≠ hoAT b false ∧ HoV.kdf x y ≠ hoAT b true ∧ HoV.kdf x y ≠ hoBootGnb b
      refine ⟨fun he => ha (HoV.kdf.inj he).1,?_,?_⟩ <;> intro he
      all_goals have hh : x = hoAT b false := (HoV.kdf.inj he).1
      all_goals rw [hh] at h
      all_goals have h' : hoAT b false ≠ hoAT b false ∧ _ := h
      all_goals exact h'.1 rfl
    unfold hoOp
    split
    · exact ⟨hx _ List.mem_cons_self,hx _ (by simp)⟩
    · rename_i a c; exact (hx (.pair a c) List.mem_cons_self).1
    · rename_i a c; exact (hx (.pair a c) List.mem_cons_self).2
    · exact hkd _ _ (hx _ List.mem_cons_self)
    · exact ⟨hx _ List.mem_cons_self,fun _ => hsep _ (hx _ (by simp))⟩
    · rename_i a c; exact hx a List.mem_cons_self
    · trivial
    · rename_i a c d; split
      · exact (hx (.enc a c) List.mem_cons_self).1
      · trivial
    · rename_i a c d; split
      · exact hx (.aenc a (.pk c)) List.mem_cons_self
      · trivial
    · trivial

theorem hc_complete_view : ∀ {st es ns}, HoRun hoModel st es ns → ∀ k ρ, hoPref (hcCompleteRule k) ρ st → ∃ b : HoBoot HoV, hoBootIn b es ∧ hcR es b.supi b.core (hoMV ρ "K_AMF") ∧ ∃ l, hoMV ρ "K_AMF" = hoAT b l := by
    intro st es ns h k ρ hp
    let f := wFact (if k then "St_4b_UE" else "St_4_UE") [hoFVar "SUPI",hoFVar "GUTI_5G",hoFVar "K_SEAF_initial",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB_star",hoMVar "NH",hoMVar "NCC",hoFVar "TRAN_ID",hoFVar "CN_ID",hoFVar "HN_ID"]
    have hf : f ∈ (hcCompleteRule k).prems := by cases k <;> decide
    have he : hcUEData (agEval hoModel ρ f) = [hoFV ρ "SUPI",hoFV ρ "CN_ID",hoMV ρ "K_AMF"] := by cases k <;> rfl
    obtain ⟨b,hb,hu,hc,l,hk,hr⟩ := (hc_line_run h _ (hp f hf)).2 _ _ _ he
    exact ⟨b,hb,hu ▸ hc ▸ hr,l,hk⟩

theorem hc_cn_view : ∀ {st es ns}, HoRun hoModel st es ns → ∀ ρ, hoPref hcFinal ρ st → ∃ b : HoBoot HoV, hoBootIn b es ∧ hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "SUPI" = b.supi ∧ hoFV ρ "K_SEAF" = b.seed ∧ ∃ k, hoMV ρ "K_AMF" = hoAT b k := by
    intro st es ns h ρ hp
    let f := wFact "St_7_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB_star",hoMVar "GUTI_5G",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID_SRAN",hoFVar "PDU_SESSION_ID_TRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
    let p := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID_SRAN",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "SRAN_ID"]
    obtain ⟨b,hb,hc,hs,ha,hp',k,hk⟩ := (hc_line_run h _ (hp f (by decide))).1 (hoFV ρ "CN_ID") (hoFV ρ "K_SEAF") (hoMV ρ "K_AMF") (hoFV ρ "SRAN_ID") (hoFV ρ "PDU_SESSION_ID_SRAN") rfl
    have hh := ho_creation_once h (ho_pdu_run h _ (hp p (by decide)) (hoSessionPdu ρ) rfl) (ho_boot_link h b hb) hp'
    exact ⟨b,hb,hc,congrArg HoPdu.supi hh,hs,k,hk⟩

theorem hc_md : ∀ b k (ρ : Var → HoV) r, r ∈ MD.MDRules thy.sig → (∃ n, b.seed = hoF n) → (∃ n, ρ ⟨"x.0",.pub⟩ = hoP n) → (∃ n, hoFV ρ "x.0" = hoF n) → hoGuard b ρ r → hcVP b k ρ r → hcVC b k ρ r := by
    intro b k ρ r hr hs hpub hf hguard hp
    have hcases : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, MD.fn f = r := by
      simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc] using hr
    rcases hcases with rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
    · intro f hf
      have he := Multiset.mem_singleton.mp hf
      subst f
      exact hp (wFact "Out" [MD.x 0]) (by decide)
    · intro f hf
      have he := Multiset.mem_singleton.mp hf
      subst f
      exact hp (kFact (MD.x 0)) (by decide)
    · intro f hmem
      have he := Multiset.mem_singleton.mp hmem
      subst f
      have hh := hguard "x.0" (by decide) (by decide)
      obtain ⟨n,hn⟩ := hf
      change ∀ x : HoV, x ∈ [hoFV ρ "x.0"] → hcSafe b k x
      rw [hn] at hh ⊢
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact hh
    · intro f hmem
      have he := Multiset.mem_singleton.mp hmem
      subst f
      obtain ⟨n,hn⟩ := hpub
      change ∀ x : HoV, x ∈ [ρ ⟨"x.0",.pub⟩] → hcSafe b k x
      rw [hn]
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact ho_safe_pub b false hs n
    · intro f hmem
      have he : f = kFact (.app fn (MD.args fn.arity)) := Multiset.mem_singleton.mp hmem
      subst f
      change ∀ x : HoV, x ∈ [hoModel.eval ρ (.app fn (MD.args fn.arity))] → hcSafe b k x
      intro x hx
      rw [List.mem_singleton.mp hx]
      have he := Model.eval_app hoModel ρ fn (MD.args fn.arity)
      exact he.symm ▸ hc_safe_ops b k hs fn _ (by
        intro x hx
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
        have hh : kFact t ∈ (MD.fn fn).prems := Multiset.mem_coe.mpr (List.mem_map_of_mem ht)
        exact hp _ hh _ List.mem_cons_self)

def hcBudget : Prop := ∀ (x : HoV) r ρ, r ∈ thy.protocol → hcCount x (hoRf ρ r) + hcSpend x (.rule r ρ) ≤ hcCount x (agLin (agInst hoModel ρ r.prems))
def hcAOrigin : Prop := ∀ st es ns, HoRun hoModel st es ns → ∀ (i : Nat) e a b q, es[i]? = some e → hcSigned "Commit" a b q ∈ hoEventActs hoModel e → hcR es b a q ∨ (∃ e' ∈ es, ∃ x d, hoAFact "Rev" [x,d] ∈ hoEventActs hoModel e' ∧ hoAFact "Honest" [x] ∈ hoEventActs hoModel e)
def hcAInj : Prop := ∀ st es ns, HoRun hoModel st es ns → ∀ (i j : Nat) e e' a b a' b' q, es[i]? = some e → es[j]? = some e' → hcSigned "Commit" a b q ∈ hoEventActs hoModel e → hcSigned "Commit" a' b' q ∈ hoEventActs hoModel e' → i = j
def hcSrc (es : List (HoEvent hoModel)) (ρ : Var → HoV) := ∃ b : HoBoot HoV, hoBootIn b es ∧ hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "SUPI" = b.supi ∧ hoFV ρ "K_SEAF" = b.seed ∧ ∃ k, hoMV ρ "K_AMF" = hoAT b k

theorem hc_secret_run : hcProtocol → ∀ {st es ns}, HoRun hoModel st es ns → ∀ {fs sf nf}, HoRun hoModel sf fs nf → hoSame es fs → ∀ b k, hoBootIn b fs → hcNoRev fs b.supi → ¬ hcR fs b.supi b.core (hoAT b k) → ∀ f ∈ st, hcView b k f := by
    intro hv st es ns h
    induction h with
    | nil => simp
    | @step s t ns r σ ρ rest hr hσ hρ hp hs hper ih =>
      intro fs sf nf hf hm b k hb hnr hrun f hmem
      have hm' : hoSame t fs := fun e he => hm e (List.mem_append_left _ he)
      have he : HoEvent.rule r ρ ∈ fs := hm _ (by simp)
      have hprior := ih hf hm' b k hb hnr hrun
      rcases Multiset.mem_add.mp hmem with h | h
      · exact hprior f (by rw [hs]; exact Multiset.mem_add.mpr (.inr h))
      · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp h
        have hpre : hoPref r ρ s := ag_mem_prem hs hper
        obtain ⟨e,he',hboot⟩ := hb
        obtain ⟨hseed,hu,_,_⟩ := ho_boot_event_view hf he' hboot
        have hvals : ∀ v, ∃ n, hoFV ρ v = hoF n := ag_val_fresh hoModel hσ hρ
        have hfr : hoGuard b ρ r := fun v => ho_guard_fresh hf b ⟨e,he',hboot⟩ r ρ v he
        have hview : hcVP b k ρ r := fun g hg => hprior _ (hpre g hg)
        rcases hr with h | h
        · refine hv b k ρ r h hseed hu hvals hfr ?_ ?_ ?_ ?_ hview g hg
          · intro hcase heq
            rcases hcase with rfl|rfl
            · let c : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
              exact congrArg HoBoot.supi (ho_boot_match hf true c b ⟨_,he,rfl⟩ ⟨e,he',hboot⟩ heq)
            · let c : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
              exact congrArg HoBoot.supi (ho_boot_match hf true c b ⟨_,he,rfl⟩ ⟨e,he',hboot⟩ heq)
          · intro hcase
            obtain ⟨k',rfl⟩ : ∃ k', r = hoFwd k' := hcase.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
            obtain ⟨c,⟨d,hd,hc⟩,h1,h2,h3⟩ := ho_cn_view hp ρ k' hpre
            exact ⟨c,fun heq => congrArg HoBoot.supi (ho_boot_match hf true c b ⟨d,hm' d hd,hc⟩ ⟨e,he',hboot⟩ heq),h1,h2,h3⟩
          · intro hcase heq
            obtain ⟨z,rfl⟩ : ∃ z, r = hcCompleteRule z := hcase.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
            obtain ⟨c,⟨d,hd,hc⟩,⟨v,hv,hr⟩,l,hk⟩ := hc_complete_view hp z ρ hpre
            have hs' := (ho_boot_event_view hp hd hc).1
            have hmatch := ho_boot_match hf true c b ⟨d,hm' d hd,hc⟩ ⟨e,he',hboot⟩ (hc_key_seed c b l k hs' hseed (hk.symm.trans heq))
            subst c
            exact hrun ⟨v,hm' v hv,heq ▸ hr⟩
          · intro u d hm' heq
            subst u
            exact hnr _ he d hm'
        · obtain ⟨n,hn⟩ := agPub_of_val hσ ⟨"x.0",.pub⟩ rfl
          have hq : ρ ⟨"x.0",.pub⟩ = hoP n := (hρ _).trans (congrArg (hoModel.eval ρ) hn)
          exact hc_md b k ρ r h hseed ⟨n,hq⟩ (hvals _) hfr hview g hg
    | fresh n hr hn ih =>
      intro fs sf nf hf hm b k hb ha hrun f hmem
      rcases Multiset.mem_add.mp hmem with h | h
      · exact ih hf (fun e he => hm e (List.mem_append_left _ he)) b k hb ha hrun f h
      · obtain rfl := Multiset.mem_singleton.mp h
        trivial

theorem hc_single_pos : ∀ {A : Type} (d : A → Nat) (es : List A) (i j : Nat) (a b : A), (es.map d).sum ≤ 1 → es[i]? = some a → es[j]? = some b → 0 < d a → 0 < d b → i = j := by
    intro A d es
    have hle : ∀ (t : List A) (e : A), e ∈ t → d e ≤ (t.map d).sum := by
      intro t e he
      induction t with
      | nil => contradiction
      | cons p ps ih =>
        rcases List.mem_cons.mp he with rfl|h
        · simp
        · have := ih h; simp only [List.map_cons,List.sum_cons]; omega
    induction es with
    | nil => intro i j a b h hi; simp at hi
    | cons p ps ih =>
      intro i j a b h hi hj ha hb
      simp only [List.map_cons,List.sum_cons] at h
      cases i <;> cases j
      · rfl
      · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi hj
        subst a; have := hle ps b (List.mem_of_getElem? hj); omega
      · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hi hj
        subst b; have := hle ps a (List.mem_of_getElem? hi); omega
      · apply congrArg Nat.succ
        apply ih _ _ a b (by omega) hi hj ha hb

theorem hc_commit_rule : ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV) a b k, hcSigned "Commit" a b k ∈ hoEventActs hoModel (.rule r ρ) → r = hcFinal ∧ a = hoFV ρ "CN_ID" ∧ b = hoFV ρ "SUPI" ∧ k = hoMV ρ "K_AMF" := by
    intro r hr ρ a b k hc
    change hcSigned "Commit" a b k ∈ hoRa ρ r at hc
    obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp hc
    have hh : f.symbol.name = "Commit" := congrArg (fun f : AgFact HoV => f.symbol.name) he
    rcases ag_commit_sources r hr with rfl | rfl | rfl | rfl | hnone
    · exfalso
      simp only [rule_ue_rcv_ho_cmd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hh
      all_goals have hx : hoP "UE" = hoP "CN" := (HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj (congrArg AgFact.args he)).2).2).1)).1
      all_goals exact (by decide : "UE" ≠ "CN") (Const.pub.inj (HoV.atom.inj hx))
    · exfalso
      simp only [rule_ue_rcv_ho_cmd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hh
      all_goals have hx : hoP "UE" = hoP "CN" := (HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj (congrArg AgFact.args he)).2).2).1)).1
      all_goals exact (by decide : "UE" ≠ "CN") (Const.pub.inj (HoV.atom.inj hx))
    · exfalso
      simp only [rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hh
      have hx : hoP "TRAN" = hoP "CN" := (HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj (congrArg AgFact.args he)).2).2).1)).1
      exact (by decide : "TRAN" ≠ "CN") (Const.pub.inj (HoV.atom.inj hx))
    · simp only [rule_cn_rcv_registration_complete_snd_rrc_iai,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hh
      have hd : [hoFV ρ "CN_ID",hoFV ρ "SUPI",hcTag (hoMV ρ "K_AMF")] = [a,b,hcTag k] := congrArg AgFact.args he
      simp only [List.cons.injEq,and_true] at hd
      obtain ⟨rfl,rfl,hq⟩ := hd
      exact ⟨rfl,rfl,rfl,((HoV.pair.inj (HoV.pair.inj (HoV.pair.inj hq).2).2).2).symm⟩
    · exact (hnone f hf hh).elim

theorem hc_commit_src : ∀ {st es ns}, HoRun hoModel st es ns → ∀ e a b q, e ∈ es → hcSigned "Commit" a b q ∈ hoEventActs hoModel e → ∃ ρ, e = .rule hcFinal ρ ∧ hcSrc es ρ ∧ a = hoFV ρ "CN_ID" ∧ b = hoFV ρ "SUPI" ∧ q = hoMV ρ "K_AMF" := by
    intro st es ns h
    induction h with
    | nil => simp
    | @step s t ns r σ ρ rest hr hσ hρ hp hs hper ih =>
      intro e a b q he hc
      rcases List.mem_append.mp he with he|he
      · obtain ⟨ν,he',⟨c,⟨f,hf,hboot⟩,hx⟩,hy⟩ := ih e a b q he hc
        exact ⟨ν,he',⟨c,⟨f,List.mem_append_left _ hf,hboot⟩,hx⟩,hy⟩
      · have he' := List.mem_singleton.mp he
        subst e
        obtain ⟨rfl,ha,hb,hq⟩ := hc_commit_rule r hr ρ a b q hc
        obtain ⟨c,⟨f,hf,hboot⟩,hx⟩ := hc_cn_view hp ρ (ag_mem_prem hs hper)
        exact ⟨ρ,rfl,⟨c,⟨f,List.mem_append_left _ hf,hboot⟩,hx⟩,ha,hb,hq⟩
    | fresh n hp hn ih =>
      intro e a b q he hc
      rcases List.mem_append.mp he with he|he
      · obtain ⟨ν,he',⟨c,⟨f,hf,hboot⟩,hx⟩,hy⟩ := ih e a b q he hc
        exact ⟨ν,he',⟨c,⟨f,List.mem_append_left _ hf,hboot⟩,hx⟩,hy⟩
      · have he' := List.mem_singleton.mp he
        subst e
        exact (Multiset.notMem_zero _ hc).elim

theorem hc_origin : hcProtocol → hcAOrigin := by
    classical
    intro hproto st es ns hr i e a b q hi hc
    have aux : ∀ {sp ep np}, HoRun hoModel sp ep np → hoSame ep es → ∀ ev a b q, ev ∈ ep → hcSigned "Commit" a b q ∈ hoEventActs hoModel ev → hcR es b a q ∨ (∃ e' ∈ es, ∃ x d, hoAFact "Rev" [x,d] ∈ hoEventActs hoModel e' ∧ hoAFact "Honest" [x] ∈ hoEventActs hoModel ev) := by
      intro sp ep np hr'
      induction hr' with
      | nil => simp
      | @step s t ns r σ ρ rest hrr hσ hρ hp hs hper ih =>
        intro hm ev a b q he hc
        have hm' : hoSame t es := fun e he => hm e (List.mem_append_left _ he)
        rcases List.mem_append.mp he with h|h
        · exact ih hm' ev a b q h hc
        · have he' := List.mem_singleton.mp h
          subst ev
          obtain ⟨rfl,rfl,rfl,rfl⟩ := hc_commit_rule r hrr ρ a b q hc
          have hpre : hoPref hcFinal ρ s := ag_mem_prem hs hper
          obtain ⟨c,⟨f,hf,hboot⟩,hcn,hu,hseed,k,hk⟩ := hc_cn_view hp ρ hpre
          rw [hu,hcn,hk]
          by_cases hh : hcR es c.supi c.core (hoAT c k)
          · exact .inl hh
          by_cases hn : hcNoRev es c.supi
          · exfalso
            let p := wFact "In" [wEnc (wP "registration_complete") (hoMVar "K_AMF")]
            have hsafe := hc_secret_run hproto hp hr hm' c k ⟨f,hm' f hf,hboot⟩ hn hh _ (hpre p (by decide))
            have hv : hcSafe c k (.enc hcReg (hoMV ρ "K_AMF")) := hsafe _ List.mem_cons_self
            exact hv.2 rfl hk
          · unfold hcNoRev at hn
            push_neg at hn
            obtain ⟨v,hv,d,hd⟩ := hn
            refine .inr ⟨v,hv,c.supi,d,hd,?_⟩
            let p := wFact "Honest" [hoFVar "SUPI"]
            change _ ∈ hoRa ρ hcFinal
            exact Multiset.mem_map.mpr ⟨p,(by decide : p ∈ hcFinal.acts),congrArg (fun x => hoAFact "Honest" [x]) hu⟩
      | fresh n hp hn ih =>
        intro hm ev a b q he hc
        rcases List.mem_append.mp he with h|h
        · exact ih (fun e he => hm e (List.mem_append_left _ he)) ev a b q h hc
        · have hh := List.mem_singleton.mp h
          subst ev; exact (Multiset.notMem_zero _ hc).elim
    exact aux hr (fun _ e => e) e a b q (List.mem_of_getElem? hi) hc

theorem hc_count_run : hcBudget → ∀ n {st es ns}, HoRun hoModel st es ns → hcCount (hoF n) st + hcSpent (hoF n) es ≤ if Const.fresh n ∈ ns then 1 else 0 := by
    intro hb n st es ns hh
    let x := hoF n
    change hcCount x st + hcSpent x es ≤ _
    have hadd : ∀ a b : Multiset (AgFact hoModel.V), hcCount x (a+b) = hcCount x a + hcCount x b := by
      intro a b
      unfold hcCount
      exact Multiset.countP_add _ _ _
    have hsnoc : ∀ (t : List (HoEvent hoModel)) e, hcSpent x (t ++ [e]) = hcSpent x t + hcSpend x e := by intros; simp [hcSpent]
    induction hh with
    | nil => exact Nat.zero_le _
    | step r σ ρ rest hr hv hρ hh hs hp ih =>
      rw [hadd,hsnoc]
      rw [hs,hadd] at ih
      have hc := hb x r ρ hr
      change hcCount x (agInst hoModel ρ r.concs) + hcSpend x (.rule r ρ) ≤ hcCount x (agLin (agInst hoModel ρ r.prems)) at hc
      exact le_trans (by omega : _ ≤ hcCount x (agLin (agInst hoModel ρ r.prems)) + hcCount x rest + _) ih
    | fresh m hh hm ih =>
      rw [hadd,hsnoc]
      have hd : hcSpend x (.fresh m) = 0 := rfl
      rw [hd,Nat.add_zero]
      have he : hoF m = x ↔ m = n := ⟨fun h => Const.fresh.inj (HoV.atom.inj h),by intro h; subst m; rfl⟩
      have ht : hcCount x {agFr (hoModel.const (.fresh m))} = if m = n then 1 else 0 := by
        change (Multiset.countP (fun f => hcToken x f = true) (([agFr (hoF m)] : List _) : Multiset _)) = _
        rw [Multiset.coe_countP,List.countP_cons]
        simp [hcToken,agFr,he]
      erw [ht]
      by_cases hn : m = n
      · subst m; simp [hm] at ih; simp; omega
      · have hn' : n ≠ m := Ne.symm hn
        simpa [hn,hn'] using ih

theorem hc_inj : hcBudget → hcAInj := by
    intro hb st es ns h i j e e' a b a' b' q hi hj hc hc'
    obtain ⟨ρ,rfl,⟨c,⟨f,hf,hboot⟩,_,_,hs,k,hk⟩,_,_,hq⟩ := hc_commit_src h e a b q (List.mem_of_getElem? hi) hc
    obtain ⟨ν,rfl,⟨d,⟨g,hg,hboot'⟩,_,_,hs',l,hk'⟩,_,_,hq'⟩ := hc_commit_src h e' a' b' q (List.mem_of_getElem? hj) hc'
    have hseed := (ho_boot_event_view h hf hboot).1
    have hseed' := (ho_boot_event_view h hg hboot').1
    have he := hc_key_seed c d k l hseed hseed' ((hq.trans hk).symm.trans (hq'.trans hk'))
    obtain ⟨n,hn⟩ := hseed
    have hcnt := hc_count_run hb n h
    have hh : hcSpent (hoF n) es ≤ 1 := by split at hcnt <;> omega
    have h1 : 0 < hcSpend (hoF n) (.rule hcFinal ρ) := by simp [hcSpend,hcFinal,rule_cn_rcv_registration_complete_snd_rrc_iai,hs,hn]
    have h2 : 0 < hcSpend (hoF n) (.rule hcFinal ν) := by simp [hcSpend,hcFinal,rule_cn_rcv_registration_complete_snd_rrc_iai,hs',← he,hn]
    exact hc_single_pos _ es i j _ _ hh hi hj h1 h2

def hcOrigin : Prop := ∀ (st : List Fact) (tr : List (List Fact)) ns, Run thy.equations thy.sig thy.protocol st tr ns → ∀ (a b q : Dom thy.sig .msg) i, agAt tr i (hcTagged "Commit" a.1 b.1 q.1) → (∃ j, agAt tr j (hcTagged "Running" b.1 a.1 q.1)) ∨ (∃ (X data : Dom thy.sig .msg) (k : Nat), agAt tr k (wFact "Rev" [X.1,data.1]) ∧ agAt tr i (wFact "Honest" [X.1]))
def hcInj : Prop := ∀ (st : List Fact) (tr : List (List Fact)) ns, Run thy.equations thy.sig thy.protocol st tr ns → ∀ (a b c d q : Dom thy.sig .msg) i j, agAt tr i (hcTagged "Commit" a.1 b.1 q.1) → agAt tr j (hcTagged "Commit" c.1 d.1 q.1) → i = j
def hcTagForm (name a b q : String) := hcTagged name (.var ⟨a,.msg⟩) (.var ⟨b,.msg⟩) (.var ⟨q,.msg⟩)

theorem hc_tag_good : ∀ name (a b q : Dom thy.sig .msg), hoGoodFact (hcTagged name a.1 b.1 q.1) := by
    intro name a b q
    have hg := fun x : Dom thy.sig .msg => x.2.1.2
    have hw := fun x : Dom thy.sig .msg => x.2.2
    have hs := fun x : Dom thy.sig .msg => x.2.1.1
    constructor
    · simp [Fact.isGround,hcTagged,wFact,wPair,wBin,wP,hg]
    · simp [hcTagged,wFact,wPair,wBin,wP,msOk,Term.wellSorted,thy,hw,hs]
      exact ⟨hw a,hw b,hw q⟩

theorem hc_count_lists : ∀ x (ρ : Var → hoModel.V) (l : List Fact), hcCount x (agInst hoModel ρ ↑l) = (l.map (agEval hoModel ρ)).countP (hcToken x) ∧ hcCount x (agLin (agInst hoModel ρ ↑l)) = ((l.filter (fun f => !f.symbol.persistent)).map (agEval hoModel ρ)).countP (hcToken x) := by
    intro x ρ l
    have h : ∀ a : List (AgFact HoV), hcCount x ↑a = a.countP (hcToken x) := by
      intro a
      unfold hcCount
      rw [Multiset.coe_countP]
      congr 1
    constructor
    · exact h _
    · exact (congrArg (hcCount x) (agInst_lin hoModel ρ (l : Multiset Fact))).symm.trans (h _)

theorem hc_reduce_inj : hcAInj → hcInj := by
    intro h st tr ns hr a b c d q i j hi hj
    obtain ⟨cs,es,_,he,het⟩ := ho_record_run hoModel ho_sound (fun _ => hoP "") hr
    let ev := hoModel.eval (fun _ => hoP "")
    have aux : ∀ (a b : Dom thy.sig .msg) i, agAt tr i (hcTagged "Commit" a.1 b.1 q.1) → ∃ e, es[i]? = some e ∧ hcSigned "Commit" (ev a.1) (ev b.1) (ev q.1) ∈ hoEventActs hoModel e := by
      intro a b i hi
      obtain ⟨acts,hia,g,hg,hge⟩ := hi
      have hie : i < es.length := (ho_event_trace het).symm ▸ (List.getElem?_eq_some_iff.mp hia).1
      have hget : es[i]? = some es[i] := List.getElem?_eq_getElem hie
      refine ⟨es[i],hget,?_⟩
      rw [ho_event_index het hget hia]
      exact Multiset.mem_map.mpr ⟨g,Multiset.mem_coe.mpr hg,(agEval_eq hoModel ho_sound (fun _ => hoP "") hge).symm⟩
    obtain ⟨e,hie,hc⟩ := aux a b i hi
    obtain ⟨f,hjf,hc'⟩ := aux c d j hj
    exact h _ _ _ he i j e f _ _ _ _ _ hie hjf hc hc'

theorem hc_reduce_origin : hcAOrigin → hcOrigin := by
    intro h st tr ns hr a b q i hci
    obtain ⟨acts,hia,g,hg,hge⟩ := hci
    obtain ⟨cs,es,_,he,het⟩ := ho_record_run hoModel ho_sound (fun _ => hoP "") hr
    have hi := (List.getElem?_eq_some_iff.mp hia).1
    have hie : i < es.length := (ho_event_trace het).symm ▸ hi
    have hget : es[i]? = some es[i] := List.getElem?_eq_getElem hie
    have hacts := ho_event_index het hget hia
    let ae := hoModel.eval (fun _ => hoP "") a.1
    let be := hoModel.eval (fun _ => hoP "") b.1
    let qe := hoModel.eval (fun _ => hoP "") q.1
    have hca : hcSigned "Commit" ae be qe ∈ hoEventActs hoModel es[i] := by
      rw [hacts]
      exact Multiset.mem_map.mpr ⟨g,Multiset.mem_coe.mpr hg,(agEval_eq hoModel ho_sound (fun _ => hoP "") hge).symm⟩
    rcases h _ _ _ he i es[i] ae be qe hget hca with ⟨e',he',hrun⟩ | ⟨e',he',x,d,hrev,hhon⟩
    · obtain ⟨j,hj⟩ := List.getElem?_of_mem he'
      obtain ⟨as,f,hjas,hjf,hf⟩ := ho_read_event het hj hrun
      refine .inl ⟨j,as,hjas,f,hjf,?_⟩
      exact ho_fact_reflect (hc_tag_good "Running" b a q) (ho_run_well_acts hr _ (List.mem_of_getElem? hjas) _ hjf) hf.symm
    · obtain ⟨j,hj⟩ := List.getElem?_of_mem he'
      obtain ⟨as,f,hjas,hjf,hf⟩ := ho_read_event het hj hrev
      obtain ⟨u,v,rfl,hu,hv⟩ := ho_rev_read hf
      have hgood := ho_run_well_acts hr _ (List.mem_of_getElem? hjas) _ hjf
      have hgu := hgood.1 u (by simp [wFact])
      have hgv := hgood.1 v (by simp [wFact])
      have hwu := hgood.2 u (by simp [wFact])
      have hwv := hgood.2 v (by simp [wFact])
      let U : Dom thy.sig .msg := ⟨u,⟨hwu.2,hgu⟩,hwu.1⟩
      let V : Dom thy.sig .msg := ⟨v,⟨hwv.2,hgv⟩,hwv.1⟩
      obtain ⟨ias,z,hias,hiz,hz⟩ := ho_read_event het hget hhon
      refine .inr ⟨U,V,j,⟨as,hjas,_,hjf,Fact.EqE.refl _ _ _⟩,ias,hias,z,hiz,?_⟩
      change Fact.EqE thy.equations thy.sig (wFact "Honest" [u]) z
      have hh : hoEval (wFact "Honest" [u]) = hoAFact "Honest" [x] := congrArg (fun v : HoV => hoAFact "Honest" [v]) hu
      exact ho_fact_reflect ⟨by simp [Fact.isGround,wFact,hgu],by simp [wFact,hwu]⟩ (ho_run_well_acts hr _ (List.mem_of_getElem? hias) _ hiz) (hh.trans hz.symm)

theorem hc_formula : hcOrigin → hcInj → thy.AllTraces lemma_injectiveagreement_cn_ue_k_amf := by
    intro hor hinj n tr htr had θ
    obtain ⟨st,trl,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).mp htr
    have hlen := congrArg List.length ht
    simp at hlen
    subst n
    have htv : tr = Trace.ofLists trl := Vector.toList_inj.mp (ht.trans (Trace.ofLists_toList _).symm)
    subst tr
    simp only [lemma_injectiveagreement_cn_ue_k_amf, Formula.sat]
    intro a b q i hc
    let v := agVal θ a b q i
    change wxSat trl (hcTagForm "Commit" "a" "b" "q") "i" v at hc
    obtain ⟨ix,hit,hi⟩ := (Formula.sat_act _ _ _ _ _ _).mp hc
    have hi' : agAt trl ix (hcTagged "Commit" a.1 b.1 q.1) := hi
    rcases hor st trl ns hr a b q ix hi' with hrun | hrev
    · left
      obtain ⟨j,hj⟩ := hrun
      refine ⟨wTime j, ?_, ?_⟩
      · change wxSat trl (hcTagForm "Running" "b" "a" "q") "j" (v.upd ⟨"j",.temp⟩ (wTime j))
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨j,rfl,hj⟩
      · rintro ⟨a2,b2,i2,hc2,hn⟩
        let v' := (((v.upd ⟨"j",.temp⟩ (wTime j)).upd ⟨"a2",.msg⟩ a2).upd ⟨"b2",.msg⟩ b2).upd ⟨"i2",.temp⟩ i2
        change ¬ v'.time "i2" = v'.time "i" at hn
        change wxSat trl (hcTagForm "Commit" "a2" "b2" "q") "i2" v' at hc2
        obtain ⟨ix2,hit2,hi2⟩ := (Formula.sat_act _ _ _ _ _ _).mp hc2
        have hi2' : agAt trl ix2 (hcTagged "Commit" a2.1 b2.1 q.1) := hi2
        have ht' : v'.1 ⟨"i",.temp⟩ = tp ((ix : Rat) + 1) := hit
        exact hn ((Valuation.time_of_eq hit2).trans ((congrArg (fun n : Nat => (n : Rat) + 1) (hinj st trl ns hr a2 b2 a b q ix2 ix hi2' hi')).trans (Valuation.time_of_eq ht').symm))
    · right
      obtain ⟨X,data,k,hk,hh⟩ := hrev
      refine ⟨X,data,wTime k, ?_, ?_⟩
      · change wxSat trl (wFact "Rev" [.var ⟨"X",.msg⟩,.var ⟨"data",.msg⟩]) "k" (((v.upd ⟨"X",.msg⟩ X).upd ⟨"data",.msg⟩ data).upd ⟨"k",.temp⟩ (wTime k))
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨k,rfl,hk⟩
      · let v' := ((v.upd ⟨"X",.msg⟩ X).upd ⟨"data",.msg⟩ data).upd ⟨"k",.temp⟩ (wTime k)
        change wxSat trl (wFact "Honest" [.var ⟨"X",.msg⟩]) "i" v'
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨ix,(show v'.1 ⟨"i",.temp⟩ = _ from hit),hh⟩

theorem hc_nat_count_cons : ∀ (x : HoV) (a : AgFact HoV) l, (a :: l).countP (hcToken x) = l.countP (hcToken x) + (if hcToken x a then 1 else 0) := by
    intros; apply List.countP_cons

theorem hc_eval_plain : ∀ (ρ : Var → hoModel.V) (c : Const) (a b : Term), hoModel.eval ρ (.const c) = .atom c ∧ hoModel.eval ρ (.app ⟨"pair",2⟩ [a,b]) = .pair (hoModel.eval ρ a) (hoModel.eval ρ b) ∧ hoModel.eval ρ (.app ⟨"senc",2⟩ [a,b]) = .enc (hoModel.eval ρ a) (hoModel.eval ρ b) ∧ hoModel.eval ρ (.app ⟨"aenc",2⟩ [a,b]) = .aenc (hoModel.eval ρ a) (hoModel.eval ρ b) ∧ hoModel.eval ρ (.app ⟨"KDF",2⟩ [a,b]) = .kdf (hoModel.eval ρ a) (hoModel.eval ρ b) ∧ hoModel.eval ρ (.app ⟨"pk",1⟩ [a]) = .pk (hoModel.eval ρ a) ∧ hoModel.eval ρ (.app ⟨"union",2⟩ [a,b]) = hoUnion (hoModel.eval ρ a) (hoModel.eval ρ b) := by
    intros; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem hc_counts_raw : ∀ x (ρ : Var → hoModel.V) (l : List Fact), hcCount x (agInst hoModel ρ ↑l) = l.countP (fun f => hcToken x (agEval hoModel ρ f)) ∧ hcCount x (agLin (agInst hoModel ρ ↑l)) = l.countP (fun f => hcToken x (agEval hoModel ρ f) && !f.symbol.persistent) := by
    intro x ρ l
    obtain ⟨h1,h2⟩ := hc_count_lists x ρ l
    exact ⟨h1.trans List.countP_map,h2.trans (List.countP_map.trans List.countP_filter)⟩

theorem hc_view_irrel : ∀ b k (ρ : Var → hoModel.V) (f : Fact), f.symbol.name ∈ (["Fr","St_3_SRAN"] : List String) → hcView b k (agEval hoModel ρ f) := by
    intro b k ρ ⟨sym,args⟩ h
    rcases sym with ⟨s,p,n⟩
    change s ∈ _ at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> trivial

theorem hc_get_one : ∀ (a b : HoV) (l : List HoV), (a :: b :: l)[1]? = some b := by
    intros; rfl

theorem hc_get_one_m : ∀ (a b : hoModel.V) (l : List hoModel.V), (a :: b :: l)[1]? = some b := by
    intros; rfl

theorem hc_budget : hcBudget := by
    intro x r ρ hr
    change hcCount x (agInst hoModel ρ r.concs) + hcSpend x (.rule r ρ) ≤ _
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals try solve | exact Nat.zero_le _
      all_goals simp only [rule_init_UE,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_cn_rcv_ho_notify,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_init_next_handover]
      all_goals rw [(hc_counts_raw x ρ _).1,(hc_counts_raw x ρ _).2]
      all_goals simp (config := {decide := true}) only [hcSpend,List.countP_cons,List.countP_nil,hcToken,agEval,List.map_cons,List.map_nil,if_true,if_false,reduceCtorEq,Bool.false_eq_true,Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,Nat.add_zero,Nat.zero_add,Nat.zero_le,Nat.le_refl,false_and,true_and]
      all_goals try solve | exact Nat.le_refl _
      all_goals let m := if (some (hoFV ρ "K_SEAF") == some x) = true then 1 else 0
      all_goals try solve | (change m ≤ _ + m; omega) | (change m ≤ m + _; omega) | (change m ≤ _ + m + _; omega)
      all_goals have hA : m = (if hoFV ρ "K_SEAF" = x then 1 else 0) := by dsimp only [m]; simp
      all_goals have hB : (if ([hoFV ρ "K_SEAF"] == [x]) = true then 1 else 0) = m := by rw [hA]; simp
      all_goals first
        | (change m ≤ _ + _ + (if ([hoFV ρ "K_SEAF"] == [x]) = true then 1 else 0); rw [hB]; omega)
        | (change m ≤ (if ([hoFV ρ "K_SEAF"] == [x]) = true then 1 else 0); rw [hB])
        | (change (if hoFV ρ "K_SEAF" = x then 1 else 0) ≤ m; rw [hA])
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem hc_view_erased : ∀ b k (ρ : Var → hoModel.V) (p : Bool) (n : Nat) (ts : List Term), (hcView b k (agEval hoModel ρ ⟨⟨"Fr",p,n⟩,ts⟩) ↔ True) ∧ (hcView b k (agEval hoModel ρ ⟨⟨"St_3_SRAN",p,n⟩,ts⟩) ↔ True) := by
    intros; exact ⟨Iff.rfl,Iff.rfl⟩

theorem hc_view_split : ∀ (b : HoBoot HoV) k (ρ : Var → hoModel.V) (fs : List Fact), (∀ f ∈ (fs : Multiset Fact), hcView b k (agEval hoModel ρ f)) ↔ (fs.map (fun f => hcView b k (agEval hoModel ρ f))).foldr And True := by
    intro b k ρ fs
    induction fs with
    | nil => simp
    | cons f fs ih => simpa only [Multiset.mem_coe,List.forall_mem_cons,List.map_cons,List.foldr_cons] using and_congr Iff.rfl ih

def htTag (k : HoV) := HoV.pair (hoP "UE") (.pair (hoP "TRAN") (.pair (hoP "K_gNB_star") k))
def htSigned (name : String) (a b k : HoV) := hoAFact name [a,b,htTag k]
def htTagged (name : String) (a b q : Term) := wFact name [a,b,wPair (wP "UE") (wPair (wP "TRAN") (wPair (wP "K_gNB_star") q))]
def htNH (b : HoBoot HoV) (k : Bool) : HoV :=
  let amf := hoBase b.seed b.supi
  if k then .kdf (hoNew amf) (hoP "MAX_NAS_COUNT") else .kdf amf (.kdf amf (hoBootGnb b))
def htStar (b : HoBoot HoV) (k : Bool) (t : HoV) := HoV.kdf (htNH b k) t
def htRev (es : List (HoEvent hoModel)) (x : HoV) := ∃ e ∈ es, ∃ d, hoAFact "Rev" [x,d] ∈ hoEventActs hoModel e
def htRunning (es : List (HoEvent hoModel)) (b : HoBoot HoV) (k : Bool) (t : HoV) :=
  ∃ e ∈ es, htSigned "Running" t b.supi (htStar b k t) ∈ hoEventActs hoModel e
def htAllowed (es : List (HoEvent hoModel)) (b : HoBoot HoV) (k : Bool) (t : HoV) :=
  ¬htRunning es b k t ∧ ∀ x ∈ hoHonestContext b, ¬htRev es x

def htReq (es : List (HoEvent hoModel)) (c p flag nh : HoV) :=
  htRev es c ∨ ∃ b, hoBootIn b es ∧ b.core = c ∧ b.pdu = p ∧ ∃ k, flag = hoNascFlag k ∧ nh = htNH b k
def htAck (es : List (HoEvent hoModel)) (c p flag t : HoV) :=
  htRev es c ∨ ∃ b, hoBootIn b es ∧ b.core = c ∧ b.pdu = p ∧ ∃ k, flag = hoNascFlag k ∧ htRunning es b k t

def htPacket (es : List (HoEvent hoModel)) (a b m : HoV) : Prop :=
  match m with
  | .pair (.atom (.pub "ho_req")) (.pair nh (.pair _ (.pair (.pair (.atom (.pub "NASC")) flag) (.pair _ p)))) => htReq es a p flag nh
  | .pair (.atom (.pub "ho_req_ack")) (.pair _ (.pair (.pair (.atom (.pub "NASC")) flag) (.pair _ p))) => htAck es b p flag a
  | .pair (.atom (.pub "ho_cmd")) (.pair _ (.pair (.pair (.atom (.pub "NASC")) flag) (.pair (.pair (.atom (.pub "TRAN")) t) p))) => htAck es a p flag t
  | _ => True

def htRoute (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  match f.symbol.name, f.args with
  | "SndS", [_,a,b,m] | "Sec", [_,a,b,m] | "RcvS", [_,a,b,m] => htPacket es a b m
  | "St_3_CN", [c,_,_,_,_,t,_,.pair (.atom (.pub "NASC")) flag,p,_,_,_,_] => htAck es c p flag t
  | _,_ => True

def htFwdSrc (b : HoBoot HoV) (ρ : Var → HoV) :=
  hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "PDU_SESSION_ID_SRAN" = b.pdu ∧ hoMV ρ "K_AMF" = hoBase b.seed b.supi ∧ hoMV ρ "NH" = .kdf (hoBase b.seed b.supi) (hoBootGnb b)

def htRoute2 (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  match f.symbol.name, f.args with
  | "SndS", [_,a,b,m] | "Sec", [_,a,b,m] | "RcvS", [_,a,b,m] => htPacket es a b m
  | "St_3_CN", [c,_,_,_,_,t,_,nasc,p,_,_,_,_] => ∀ flag, nasc = .pair (hoP "NASC") flag → htAck es c p flag t
  | _,_ => True

def htPktReq (nh ncc flag tag p : HoV) := HoV.pair (hoP "ho_req") (.pair nh (.pair ncc (.pair (.pair (hoP "NASC") flag) (.pair tag p))))
def htPktAck (ncc nasc tag p : HoV) := HoV.pair (hoP "ho_req_ack") (.pair ncc (.pair nasc (.pair tag p)))
def htPktCmd (ncc flag t p : HoV) := HoV.pair (hoP "ho_cmd") (.pair ncc (.pair (.pair (hoP "NASC") flag) (.pair (.pair (hoP "TRAN") t) p)))
def htAckRule := rule_tran_rcv_ho_req_snd_ack

theorem ht_fwd_source : ∀ {st es ns}, HoRun hoModel st es ns → ∀ (ρ : Var → HoV) (k : Bool), hoPref (hoFwd k) ρ st → ∃ b, hoBootIn b es ∧ htFwdSrc b ρ := by
  intro st es ns h ρ k hp
  let fc := wFact "St_1_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID_SRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
  have hc : hoStateCN ρ ∈ st := hp fc (by cases k <;> decide)
  obtain ⟨e,he,b,hb,hr⟩ := ho_startup_run h _ hc (by change "St_1_CN" ∈ _; simp)
  change hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoMV ρ "K_AMF" = hoBase b.seed b.supi ∧ hoFV ρ "SRAN_ID" = b.source ∧ hoFV ρ "PDU_SESSION_ID_SRAN" = b.pdu ∧ hoMV ρ "NH" = HoV.kdf (hoBase b.seed b.supi) (hoBootGnb b) ∧ _ at hr
  exact ⟨b,⟨e,he,hb⟩,hr.1,hr.2.2.2.2.1,hr.2.2.1,hr.2.2.2.2.2.1⟩

theorem ht_route_mono : ∀ {es fs : List (HoEvent hoModel)}, hoSame es fs → ∀ f, htRoute2 es f → htRoute2 fs f := by
  intro es fs hm
  have rev : ∀ x, htRev es x → htRev fs x := by rintro x ⟨e,he,d,hd⟩; exact ⟨e,hm e he,d,hd⟩
  have boot : ∀ b, hoBootIn b es → hoBootIn b fs := by rintro b ⟨e,he,hb⟩; exact ⟨e,hm e he,hb⟩
  have ack : ∀ c p k t, htAck es c p k t → htAck fs c p k t := by
    rintro c p k t (h | ⟨b,h,hc,hp,k',hk,e,he,ha⟩)
    · exact .inl (rev _ h)
    · exact .inr ⟨b,boot _ h,hc,hp,k',hk,e,hm e he,ha⟩
  have req : ∀ c p k t, htReq es c p k t → htReq fs c p k t := by
    rintro c p k t (h | ⟨b,h,hc,hp,k',hk,ha⟩)
    · exact .inl (rev _ h)
    · exact .inr ⟨b,boot _ h,hc,hp,k',hk,ha⟩
  have packet : ∀ a b m, htPacket es a b m → htPacket fs a b m := by
    intro a b m
    unfold htPacket
    split <;> first | apply req | apply ack | exact id
  intro f
  unfold htRoute2
  split <;> first | apply packet | (intro h flag hf; exact ack _ _ _ _ (h flag hf)) | exact id

theorem ht_inj_star : ∀ (b c : HoBoot HoV) (k l : Bool) (t u : HoV), htStar b k t = htStar c l u → hoAT b k = hoAT c l := by
  intro b c k l t u h
  have hn := (HoV.kdf.inj h).1
  clear h
  cases k <;> cases l
  · exact (HoV.kdf.inj hn).1
  · have hh := (HoV.kdf.inj hn).2
    cases hh
  · have hh := (HoV.kdf.inj hn).2
    cases hh
  · exact (HoV.kdf.inj hn).1

theorem ht_flag_inj : ∀ {k l : Bool}, hoNascFlag k = hoNascFlag l → k = l := by
  intro k l h
  cases k <;> cases l <;> first | rfl | (have hh := Const.pub.inj (HoV.atom.inj h); contradiction)

theorem ht_ptran : ∀ {st es ns}, HoRun hoModel st es ns → ∀ ρ, hoPref htAckRule ρ st → (∀ f ∈ st, htRoute2 es f) → htAck (es ++ [.rule htAckRule ρ]) (hoFV ρ "CN_ID") (hoFV ρ "PDU_SESSION_ID") (hoMV ρ "K_AMF_change_flag") (hoFV ρ "TRAN_ID") := by
  intro st es ns h ρ hp hi
  let p := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "SRAN_ID"]
  let m := wPair (wP "ho_req") (wPair (hoMVar "NH") (wPair (hoMVar "NCC") (wPair (wPair (wP "NASC") (hoMVar "K_AMF_change_flag")) (wPair (hoMVar "S2TTC") (hoFVar "PDU_SESSION_ID")))))
  let f := wFact "RcvS" [hoFVar "cid_N2",hoFVar "CN_ID",hoFVar "TRAN_ID",m]
  have hh := hi _ (hp f (by decide))
  change htReq es (hoFV ρ "CN_ID") (hoFV ρ "PDU_SESSION_ID") (hoMV ρ "K_AMF_change_flag") (hoMV ρ "NH") at hh
  rcases hh with ⟨e,he,d,hd⟩ | ⟨b,hb,hc,hpdu,k,hflag,hnh⟩
  · exact .inl ⟨e,List.mem_append_left _ he,d,hd⟩
  · let pp : HoPdu := ⟨hoFV ρ "PDU_SESSION_ID",hoFV ρ "CN_ID",hoFV ρ "SUPI",hoFV ρ "SRAN_ID"⟩
    have hh := ho_creation_once h (ho_pdu_run h _ (hp p (by decide)) pp rfl) (ho_boot_link h b hb) hpdu.symm
    have hu : hoFV ρ "SUPI" = b.supi := congrArg HoPdu.supi hh
    obtain ⟨e,he,hb⟩ := hb
    refine .inr ⟨b,⟨e,List.mem_append_left _ he,hb⟩,hc,hpdu,k,hflag,.rule htAckRule ρ,by simp,?_⟩
    change _ ∈ hoRa ρ htAckRule
    let act := wFact "Running" [hoFVar "TRAN_ID",hoFVar "SUPI",wPair (wP "UE") (wPair (wP "TRAN") (wPair (wP "K_gNB_star") (wKdf (hoMVar "NH") (hoFVar "TRAN_ID"))))]
    refine Multiset.mem_map.mpr ⟨act,by decide,?_⟩
    change htSigned "Running" (hoFV ρ "TRAN_ID") (hoFV ρ "SUPI") (.kdf (hoMV ρ "NH") (hoFV ρ "TRAN_ID")) = _
    rw [hu,hnh]; rfl

theorem ht_packet_rev : ∀ es a b m, htRev es a → htRev es b → htPacket es a b m := by
  intro es a b m ha hb
  unfold htPacket
  split <;> first | exact .inl ha | exact .inl hb | trivial

theorem ht_route_step : ∀ {st es ns}, HoRun hoModel st es ns → ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV), (∀ v, ∃ n, hoFV ρ v = hoF n) → hoPref r ρ st → (∀ f ∈ st, htRoute2 es f) → ∀ f ∈ hoRf ρ r, htRoute2 (es ++ [.rule r ρ]) f := by
  intro st es ns hrun r hr ρ hv hp ih f hm
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hm
  clear hm
  have hprior : ∀ f ∈ r.prems, htRoute2 (es ++ [.rule r ρ]) (agEval hoModel ρ f) := fun f hf => ht_route_mono (fun e he => List.mem_append_left _ he) _ (ih _ (hp f hf))
  rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
    all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    all_goals repeat' first | (rcases hg with hg | hg; try subst g) | subst g
    all_goals try exact True.intro
    · let g := wFact "SndS" [hoFVar "cid",hoMVar "A",hoMVar "B",hoMVar "m"]
      exact hprior g (by decide)
    · let g := wFact "Sec" [hoFVar "cid",hoMVar "A",hoMVar "B",hoMVar "m"]
      exact hprior g (by decide)
    · apply ht_packet_rev
      · refine ⟨.rule rule_secureChannel_compromised_in ρ,by simp,hoP "secureChannel",?_⟩
        change _ ∈ hoRa ρ rule_secureChannel_compromised_in
        exact Multiset.mem_map.mpr ⟨wFact "Rev" [hoMVar "A",wP "secureChannel"],by decide,rfl⟩
      · refine ⟨.rule rule_secureChannel_compromised_in ρ,by simp,hoP "secureChannel",?_⟩
        change _ ∈ hoRa ρ rule_secureChannel_compromised_in
        exact Multiset.mem_map.mpr ⟨wFact "Rev" [hoMVar "B",wP "secureChannel"],by decide,rfl⟩
    · obtain ⟨n,hn⟩ := hv "PDU_SESSION_ID"
      change htPacket _ _ _ (.pair (hoP "ho_req") (.pair (hoFV ρ "TRAN_ID") (.pair (.pair (hoP "SRAN") (hoFV ρ "SRAN_ID")) (hoFV ρ "PDU_SESSION_ID"))))
      rw [hn]; exact True.intro
    · obtain ⟨b,⟨e,he,hb⟩,hc,hpdu,hk,hnh⟩ := ht_fwd_source hrun ρ false hp
      change htReq _ _ _ (hoNascFlag false) (.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH"))
      exact .inr ⟨b,⟨e,List.mem_append_left _ he,hb⟩,hc.symm,hpdu.symm,false,rfl,by rw [hk,hnh]; rfl⟩
    · obtain ⟨b,⟨e,he,hb⟩,hc,hpdu,hk,hnh⟩ := ht_fwd_source hrun ρ true hp
      change htReq _ _ _ (hoNascFlag true) (.kdf (hoNew (hoMV ρ "K_AMF")) (hoP "MAX_NAS_COUNT"))
      exact .inr ⟨b,⟨e,List.mem_append_left _ he,hb⟩,hc.symm,hpdu.symm,true,rfl,by rw [hk]; rfl⟩
    · exact ht_ptran hrun ρ hp ih
    · intro flag hfl
      let m := wPair (wP "ho_req_ack") (wPair (hoMVar "NCC") (wPair (hoMVar "NASC") (wPair (hoMVar "T2STC") (hoFVar "PDU_SESSION_ID_SRAN"))))
      let f := wFact "RcvS" [hoFVar "cid_N2",hoFVar "TRAN_ID",hoFVar "CN_ID",m]
      have hh := hprior f (by decide)
      change htPacket _ (hoFV ρ "TRAN_ID") (hoFV ρ "CN_ID") (htPktAck (hoMV ρ "NCC") (hoMV ρ "NASC") (hoMV ρ "T2STC") (hoFV ρ "PDU_SESSION_ID_SRAN")) at hh
      change hoMV ρ "NASC" = .pair (hoP "NASC") flag at hfl
      rw [hfl] at hh
      exact hh
    · let tag := wPair (wP "TRAN") (hoFVar "TRAN_ID")
      let nasc := wPair (wP "NASC") (hoMVar "K_AMF_change_flag")
      let g := wFact "St_3_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB_star",hoFVar "SRAN_ID",hoFVar "TRAN_ID",tag,nasc,hoFVar "PDU_SESSION_ID_SRAN",hoFVar "PDU_SESSION_ID_TRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
      exact (hprior g (by decide)) (hoMV ρ "K_AMF_change_flag") rfl
  · have h := Multiset.mem_singleton.mp hg; subst g; exact True.intro
  · have h := Multiset.mem_singleton.mp hg; subst g; exact True.intro
  · have h := Multiset.mem_singleton.mp hg; subst g; exact True.intro
  · have h := Multiset.mem_singleton.mp hg; subst g; exact True.intro
  · have h : g = kFact (.app fn (MD.args fn.arity)) := Multiset.mem_singleton.mp hg
    subst g; exact True.intro

def htCmdTarget : HoV → Option HoV
  | .pair (.atom (.pub "ho_cmd")) (.pair _ (.pair (.pair (.atom (.pub "NASC")) _) (.pair (.atom (.pub "TRAN")) t))) => some t
  | _ => none

def htSafe (b : HoBoot HoV) (k : Bool) (target : HoV) : HoV → Prop
  | .atom c => HoV.atom c ≠ b.seed
  | .pair a c => htSafe b k target a ∧ htSafe b k target c
  | .kdf a c => hoSafe b k (.kdf a c)
  | .enc a j => htSafe b k target a ∧ (j = hoBootGnb b → hoPlainFlag a = some (hoNascFlag k) → htCmdTarget a ≠ some target)
  | .aenc a _ => htSafe b k target a
  | .pk _ | .residual _ => True

noncomputable def htView (b : HoBoot HoV) (rekey : Bool) (target : HoV) (f : AgFact HoV) : Prop :=
  let ok := htSafe b rekey target
  let a := f.args
  match f.symbol.name with
  | "Out" | "In" | "K" | "CN" | "NG_RAN" | "HSS" | "Pk" | "UE" | "N2" | "PDU_Session" => ∀ x ∈ a, ok x
  | "SndS" | "Sec" | "RcvS" => ∀ x ∈ hoSelect a [0,1,2,3], ok x
  | "Session_key" => match a with
    | [u,_,.pair _ k] => ok k ∨ u = b.supi
    | _ => True
  | "Ltk_sym" => match a with
    | [u,_,.pair _ k] => ok u ∧ (ok k ∨ u = b.supi)
    | _ => True
  | "Intermediate_key" => ∀ x ∈ hoSelect a [3], ok x
  | "St_1_SRAN" | "St_2_SRAN" => ∀ x ∈ hoSelect a [0,2,3], ok x
  | "St_1_UE" | "St_2_UE" | "St_3_UE" | "St_4_UE" | "St_4a_UE" | "St_4b_UE" => ∀ x ∈ hoSelect a [0,1,8,9,10], ok x
  | "St_5_UE" => ∀ x ∈ hoSelect a [0,1,3,4,5], ok x
  | "St_1_CN" => ∀ x ∈ hoSelect a [0,3,4,5,6,7,8], ok x
  | "St_2_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10,11], ok x
  | "St_3_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10,11,12], ok x
  | "St_4_CN" | "St_5_CN" | "St_6_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10], ok x
  | "St_6a_CN" | "St_6b_CN" | "St_7_CN" | "St_8_CN" | "St_9_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,10,11], ok x
  | "St_10_CN" => ∀ x ∈ hoSelect a [0,2,3,4,5], ok x
  | "St_1_TRAN" => ∀ x ∈ hoSelect a [0,2,3], ok x
  | "St_2_TRAN" | "St_3_TRAN" => ∀ x ∈ hoSelect a [0,2], ok x
  | "St_4_TRAN" => ∀ x ∈ a, ok x
  | _ => True

def htGuard (b : HoBoot HoV) (k : Bool) (t : HoV) (ρ : Var → HoV) : Prop :=
  hoMV ρ "K_gNB" = hoBootGnb b → hoMV ρ "K_AMF_change_flag" = hoNascFlag k → hoFV ρ "TRAN_ID" ≠ t

def htVP (b : HoBoot HoV) (k : Bool) (t : HoV) (ρ : Var → HoV) (r : Rule) := ∀ f ∈ r.prems, htView b k t (agEval hoModel ρ f)
def htVC (b : HoBoot HoV) (k : Bool) (t : HoV) (ρ : Var → HoV) (r : Rule) := ∀ f ∈ r.concs, htView b k t (agEval hoModel ρ f)

theorem ht_route_run : ∀ {st es ns}, HoRun hoModel st es ns → ∀ f ∈ st, htRoute2 es f := by
  intro st es ns h
  induction h with
  | nil => simp
  | @step s es ns r σ ρ rest hr hσ hρ h hs hp ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact ht_route_mono (fun e he => List.mem_append_left _ he) f (ih f (hs.symm ▸ Multiset.mem_add.mpr (.inr hf)))
    · exact ht_route_step h r hr ρ (ag_val_fresh hoModel hσ hρ) (ag_mem_prem hs hp) ih f hf
  | fresh n h hn ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact ht_route_mono (fun e he => List.mem_append_left _ he) f (ih f hf)
    · rw [Multiset.mem_singleton.mp hf]; exact True.intro

theorem ht_commit_sources : ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV) a b k, htSigned "Commit" a b k ∈ hoRa ρ r → ∃ rekey, r = hoUERule rekey := by
  intro r hr ρ a b k hc
  have hn₁ : hoP "TRAN" ≠ hoP "UE" := by intro h; have hh := Const.pub.inj (HoV.atom.inj h); contradiction
  have hn₂ : hoP "CN" ≠ hoP "UE" := by intro h; have hh := Const.pub.inj (HoV.atom.inj h); contradiction
  rcases ag_commit_sources r hr with rfl | rfl | rfl | rfl | hh
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩
  all_goals obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp hc
  all_goals have hs : f.symbol.name = "Commit" := congrArg (fun g : AgFact HoV => g.symbol.name) he
  all_goals have ha := congrArg (fun g : AgFact HoV => g.args) he
  · simp only [rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hs
    exact (hn₁ (HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj ha).2).2).1)).1).elim
  · simp only [rule_cn_rcv_registration_complete_snd_rrc_iai,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hs
    exact (hn₂ (HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj ha).2).2).1)).1).elim
  · exact (hh f hf hs).elim

theorem ht_safe_ops : ∀ (b : HoBoot HoV) k t, (∃ n, b.seed = hoF n) → ∀ f : FunctionSymbol, ∀ xs : List HoV, (∀ x ∈ xs, htSafe b k t x) → htSafe b k t (hoOp f xs) := by
  intro b k t hs f xs hx
  have hkey : ∀ x, htSafe b k t x → x ≠ hoBootGnb b := by intro x h he; subst x; exact h.2.2 rfl
  have hsep : ∀ x y, htSafe b k t x → htSafe b k t (.kdf x y) := by
    intro x y h
    change hoSafe b k (.kdf x y)
    refine ⟨?_,?_,?_⟩
    · intro he
      have e := (HoV.kdf.inj he).1
      obtain ⟨s,hs⟩ := hs
      rw [e,hs] at h
      exact h hs.symm
    · intro he
      have e := (HoV.kdf.inj he).1
      rw [e] at h
      exact h.1 rfl
    · intro he
      have e := (HoV.kdf.inj he).1
      rw [e] at h
      exact h.1 rfl
  unfold hoOp
  split
  · exact ⟨hx _ List.mem_cons_self,hx _ (by simp)⟩
  · rename_i a c; exact (hx (.pair a c) List.mem_cons_self).1
  · rename_i a c; exact (hx (.pair a c) List.mem_cons_self).2
  · exact hsep _ _ (hx _ List.mem_cons_self)
  · exact ⟨hx _ List.mem_cons_self,fun h => (hkey _ (hx _ (by simp)) h).elim⟩
  · rename_i a c; exact hx a List.mem_cons_self
  · trivial
  · rename_i a c d
    split
    · exact (hx (.enc a c) List.mem_cons_self).1
    · trivial
  · rename_i a c d
    split
    · exact hx (.aenc a (.pk c)) List.mem_cons_self
    · trivial
  · trivial

def htEventTarget : HoEvent hoModel → HoV
  | .fresh _ => hoP ""
  | .rule r ρ => if r.name = "init_UE" then hoFV ρ "TRAN_ID" else hoFV ρ "RAN_ID"
def htLink (es : List (HoEvent hoModel)) (p c t : HoV) : Prop :=
  ∃ e ∈ es, ∃ b, hoBootName hoModel e = some b ∧ b.pdu = p ∧ b.core = c ∧ htEventTarget e = t
def htCmdAlign (es : List (HoEvent hoModel)) (a b : HoV) : HoV → Prop
  | .pair (.atom (.pub "ho_cmd")) (.pair _ (.pair (.pair (.atom (.pub "NASC")) _) (.pair tag p))) =>
    htRev es b ∨ ∃ t, tag = .pair (hoP "TRAN") t ∧ htLink es p a t
  | _ => True
def htAlign (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  match f.symbol.name,f.args with
  | "St_1_SRAN", [_,_,p,t] | "St_2_SRAN", [_,_,t,p] => ∃ c, htLink es p c t
  | "St_1_CN", [c,_,_,_,t,p,_,_,_] | "St_2_CN", [c,_,_,_,_,t,_,p,_,_,_,_] | "St_3_CN", [c,_,_,_,_,t,_,_,p,_,_,_,_] => htLink es p c t
  | "SndS", [_,a,b,m] | "Sec", [_,a,b,m] | "RcvS", [_,a,b,m] => htCmdAlign es a b m
  | _,_ => True

theorem ht_md : ∀ b k t (ρ : Var → HoV) r, r ∈ MD.MDRules thy.sig → (∃ n, b.seed = hoF n) → (∃ n, ρ ⟨"x.0",.pub⟩ = hoP n) → (∃ n, hoFV ρ "x.0" = hoF n) → hoGuard b ρ r → htVP b k t ρ r → htVC b k t ρ r := by
  intro b k t ρ r hr hs hpub hf hguard hp
  have hcases : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, MD.fn f = r := by
    simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc] using hr
  rcases hcases with rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
  · intro f hf
    have he := Multiset.mem_singleton.mp hf
    subst f
    exact hp (wFact "Out" [MD.x 0]) (by decide)
  · intro f hf
    have he := Multiset.mem_singleton.mp hf
    subst f
    exact hp (kFact (MD.x 0)) (by decide)
  · intro f hmem
    have he := Multiset.mem_singleton.mp hmem
    subst f
    have hh := hguard "x.0" (by decide) (by decide)
    obtain ⟨n,hn⟩ := hf
    change ∀ x : HoV, x ∈ [hoFV ρ "x.0"] → htSafe b k t x
    rw [hn] at hh ⊢
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact hh
  · intro f hmem
    have he := Multiset.mem_singleton.mp hmem
    subst f
    obtain ⟨n,hn⟩ := hpub
    change ∀ x : HoV, x ∈ [ρ ⟨"x.0",.pub⟩] → htSafe b k t x
    rw [hn]
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact ho_safe_pub b k hs n
  · intro f hmem
    have he : f = kFact (.app fn (MD.args fn.arity)) := Multiset.mem_singleton.mp hmem
    subst f
    change ∀ x : HoV, x ∈ [hoModel.eval ρ (.app fn (MD.args fn.arity))] → htSafe b k t x
    intro x hx
    rw [List.mem_singleton.mp hx]
    have he := Model.eval_app hoModel ρ fn (MD.args fn.arity)
    exact he.symm ▸ ht_safe_ops b k t hs fn _ (by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      have hh : kFact u ∈ (MD.fn fn).prems := Multiset.mem_coe.mpr (List.mem_map_of_mem hu)
      exact hp _ hh _ List.mem_cons_self)

theorem ht_align_mono : ∀ {es fs : List (HoEvent hoModel)}, hoSame es fs → ∀ f, htAlign es f → htAlign fs f := by
  intro es fs hm
  have rev : ∀ x, htRev es x → htRev fs x := by rintro x ⟨e,he,d,hd⟩; exact ⟨e,hm e he,d,hd⟩
  have link : ∀ p c t, htLink es p c t → htLink fs p c t := by
    rintro p c t ⟨e,he,b,hb,hp,hc,ht⟩
    exact ⟨e,hm e he,b,hb,hp,hc,ht⟩
  have cmd : ∀ a b m, htCmdAlign es a b m → htCmdAlign fs a b m := by
    intro a b m
    unfold htCmdAlign
    split
    · rintro (h | ⟨t,h,hl⟩)
      · exact .inl (rev _ h)
      · exact .inr ⟨t,h,link _ _ _ hl⟩
    · exact id
  intro f
  unfold htAlign
  split <;> first | apply cmd | apply link | (rintro ⟨c,hc⟩; exact ⟨c,link _ _ _ hc⟩) | exact id

theorem ht_commit_view : ∀ (ρ : Var → HoV) (k : Bool) a b x, htSigned "Commit" a b x ∈ hoRa ρ (hoUERule k) → a = hoFV ρ "SUPI" ∧ b = hoFV ρ "TRAN_ID" ∧ x = (if k then HoV.kdf (.kdf (hoNew (hoMV ρ "K_AMF")) (hoP "MAX_NAS_COUNT")) b else .kdf (.kdf (hoMV ρ "K_AMF") (.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH"))) b) := by
  intro ρ k a b x h
  have hn : hoP "CN" ≠ hoP "TRAN" := by intro h; have hh := Const.pub.inj (HoV.atom.inj h); contradiction
  obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp h
  have hs : f.symbol.name = "Commit" := congrArg (fun g : AgFact HoV => g.symbol.name) he
  have hh := congrArg (fun g : AgFact HoV => g.args) he
  cases k
  · simp only [hoUERule,Bool.false_eq_true,if_false,rule_ue_rcv_ho_cmd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hs
    · exact (hn (HoV.pair.inj ((HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj hh).2).2).1)).2)).1).elim
    · change [hoFV ρ "SUPI",hoFV ρ "TRAN_ID",htTag (.kdf (.kdf (hoMV ρ "K_AMF") (.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH"))) (hoFV ρ "TRAN_ID"))] = [a,b,htTag x] at hh
      simp only [List.cons.injEq,htTag,HoV.pair.injEq,true_and,and_true] at hh
      rw [← hh.2.1]; exact ⟨hh.1.symm,rfl,hh.2.2.symm⟩
  · simp only [hoUERule,if_true,rule_ue_rcv_ho_cmd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) at hs
    · exact (hn (HoV.pair.inj ((HoV.pair.inj ((List.cons.inj (List.cons.inj (List.cons.inj hh).2).2).1)).2)).1).elim
    · change [hoFV ρ "SUPI",hoFV ρ "TRAN_ID",htTag (.kdf (.kdf (hoNew (hoMV ρ "K_AMF")) (hoP "MAX_NAS_COUNT")) (hoFV ρ "TRAN_ID"))] = [a,b,htTag x] at hh
      simp only [List.cons.injEq,htTag,HoV.pair.injEq,true_and,and_true] at hh
      rw [← hh.2.1]; exact ⟨hh.1.symm,rfl,hh.2.2.symm⟩

theorem ht_link_unique : ∀ {st es ns}, HoRun hoModel st es ns → ∀ {p c t c' t'}, htLink es p c t → htLink es p c' t' → c = c' ∧ t = t' := by
  classical
  intro st es ns h p c t c' t' ⟨e,he,b,hb,hp,hc,ht⟩ ⟨f,hf,d,hd,hp',hc',ht'⟩
  obtain ⟨_,_,⟨n,hn⟩,_⟩ := ho_boot_event_view h he hb
  have hi : ∀ {n m : String}, hoModel.const (.fresh n) = hoModel.const (.fresh m) → n = m := fun h => Const.fresh.inj (HoV.atom.inj h)
  let x := hoModel.const (.fresh n)
  have hn' : b.pdu = x := hn
  have hd' : d.pdu = x := hp'.trans (hp.symm.trans hn')
  have hbound := ho_credit_run hoModel hi false n h
  change hoTokens hoModel false x st + hoSpent hoModel false x es ≤ _ at hbound
  have hle : hoSpent hoModel false x es ≤ 1 := by split at hbound <;> omega
  let debit := hoSpend hoModel false x
  have hd₁ : debit e = 1 := by simp [debit,hoSpend,hb,hn']
  have hd₂ : debit f = 1 := by simp [debit,hoSpend,hd,hd']
  have hef := ho_event_positive_unique debit es e f hle he hf (by omega) (by omega)
  subst f
  have hbd := Option.some.inj (hb.symm.trans hd)
  subst d
  exact ⟨hc.symm.trans hc', ht.symm.trans ht'⟩

theorem ht_align_step : ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV) (st : Multiset (AgFact HoV)) es, hoPref r ρ st → (∀ f ∈ st, htAlign es f) → ∀ f ∈ hoRf ρ r, htAlign (es ++ [.rule r ρ]) f := by
  intro r hr ρ st es hp ih f hm
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hm
  have hprior : ∀ f ∈ r.prems, htAlign (es ++ [.rule r ρ]) (agEval hoModel ρ f) := fun f hf => ht_align_mono (fun e he => List.mem_append_left _ he) _ (ih _ (hp f hf))
  rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
    all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    all_goals repeat' first | (rcases hg with hg | hg; try subst g) | subst g
    all_goals try exact True.intro
    · let g := wFact "SndS" [hoFVar "cid",hoMVar "A",hoMVar "B",hoMVar "m"]
      exact hprior g (by decide)
    · let g := wFact "Sec" [hoFVar "cid",hoMVar "A",hoMVar "B",hoMVar "m"]
      exact hprior g (by decide)
    · have hr : htRev (es ++ [.rule rule_secureChannel_compromised_in ρ]) (hoMV ρ "B") := by
        refine ⟨.rule rule_secureChannel_compromised_in ρ,by simp,hoP "secureChannel",?_⟩
        change _ ∈ hoRa ρ rule_secureChannel_compromised_in
        exact Multiset.mem_map.mpr ⟨wFact "Rev" [hoMVar "B",wP "secureChannel"],by decide,rfl⟩
      change htCmdAlign _ _ (hoMV ρ "B") (hoMV ρ "x")
      unfold htCmdAlign
      split <;> first | exact .inl hr | trivial
    · exact ⟨hoFV ρ "CN_ID",.rule rule_init_UE ρ,by simp,_,rfl,rfl,rfl,rfl⟩
    · exact ⟨.rule rule_init_UE ρ,by simp,_,rfl,rfl,rfl,rfl⟩
    · exact hprior (wFact "St_1_SRAN" [hoFVar "SRAN_ID",hoMVar "K_gNB",hoFVar "PDU_SESSION_ID",hoFVar "TRAN_ID"]) (by decide)
    · let g := wFact "St_1_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID_SRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
      exact hprior g (by decide)
    · let g := wFact "St_1_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID_SRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
      exact hprior g (by decide)
    · let g := wFact "St_2_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB_star",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoMVar "NASC",hoFVar "PDU_SESSION_ID_SRAN",hoFVar "PDU_SESSION_ID_TRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
      exact hprior g (by decide)
    · let tag := wPair (wP "TRAN") (hoFVar "TRAN_ID")
      let nasc := wPair (wP "NASC") (hoMVar "K_AMF_change_flag")
      let g := wFact "St_3_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB_star",hoFVar "SRAN_ID",hoFVar "TRAN_ID",tag,nasc,hoFVar "PDU_SESSION_ID_SRAN",hoFVar "PDU_SESSION_ID_TRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
      exact .inr ⟨hoFV ρ "TRAN_ID",rfl,hprior g (by decide)⟩
    · exact ⟨hoFV ρ "CN_ID",.rule rule_init_next_handover ρ,by simp,_,rfl,rfl,rfl,rfl⟩
    · exact ⟨.rule rule_init_next_handover ρ,by simp,_,rfl,rfl,rfl,rfl⟩
  · have h := Multiset.mem_singleton.mp hg; subst g; exact True.intro
  · have h := Multiset.mem_singleton.mp hg; subst g; exact True.intro
  · have h := Multiset.mem_singleton.mp hg; subst g; exact True.intro
  · have h := Multiset.mem_singleton.mp hg; subst g; exact True.intro
  · have h : g = kFact (.app fn (MD.args fn.arity)) := Multiset.mem_singleton.mp hg
    subst g; exact True.intro

theorem ht_align_run : ∀ {st es ns}, HoRun hoModel st es ns → ∀ f ∈ st, htAlign es f := by
  intro st es ns h
  induction h with
  | nil => simp
  | @step s es ns r σ ρ rest hr hσ hρ h hs hp ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact ht_align_mono (fun e he => List.mem_append_left _ he) f (ih f (hs.symm ▸ Multiset.mem_add.mpr (.inr hf)))
    · exact ht_align_step r hr ρ s es (ag_mem_prem hs hp) ih f hf
  | fresh n h hn ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact ht_align_mono (fun e he => List.mem_append_left _ he) f (ih f hf)
    · rw [Multiset.mem_singleton.mp hf]; exact True.intro

theorem ht_ue_companion : ∀ (ρ : Var → HoV) (k : Bool), hoSigned "Commit" (hoFV ρ "SUPI") (hoFV ρ "CN_ID") (hoUEKey k ρ) ∈ hoRa ρ (hoUERule k) ∧ ∀ (b : HoBoot HoV), hoFV ρ "SUPI" = b.supi → hoFV ρ "CN_ID" = b.core → hoFV ρ "SRAN_ID" = b.source → ∀ x ∈ hoHonestContext b, hoAFact "Honest" [x] ∈ hoRa ρ (hoUERule k) := by
  intro ρ k
  constructor
  · let f := agTagged "Commit" (hoFVar "SUPI") (hoFVar "CN_ID") (if k then wKdf (hoMVar "K_AMF") (wP "0x01") else hoMVar "K_AMF")
    exact Multiset.mem_map.mpr ⟨f,by cases k <;> decide,by cases k <;> rfl⟩
  · intro b hu hc ha x hx
    simp only [hoHonestContext,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · rw [← hu]; exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "SUPI"],by cases k <;> decide,rfl⟩
    · rw [← hc]; exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "CN_ID"],by cases k <;> decide,rfl⟩
    · rw [← ha]; exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "SRAN_ID"],by cases k <;> decide,rfl⟩

def htProtocol : Prop := ∀ (b : HoBoot HoV) k t (ρ : Var → HoV) (r : Rule), r ∈ thy.rules → (∃ n, b.seed = hoF n) → (∃ n, b.supi = hoF n) → (∀ v, ∃ n, hoFV ρ v = hoF n) → hoGuard b ρ r → (r = rule_init_UE ∨ r = rule_init_next_handover → hoBootPair b ρ) → (r = hoFwd false ∨ r = hoFwd true → hoInputKeys b ρ) → (r = rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer → htGuard b k t ρ) → hoRevGuard b ρ r → htVP b k t ρ r → htVC b k t ρ r

def htOrigin : Prop := ∀ (st : List Fact) (tr : List (List Fact)) ns, Run thy.equations thy.sig thy.protocol st tr ns → ∀ (a b q : Dom thy.sig .msg) i, agAt tr i (htTagged "Commit" a.1 b.1 q.1) → (∃ j, agAt tr j (htTagged "Running" b.1 a.1 q.1)) ∨ (∃ (X data : Dom thy.sig .msg) (k : Nat), agAt tr k (wFact "Rev" [X.1,data.1]) ∧ agAt tr i (wFact "Honest" [X.1]))
def htInj : Prop := ∀ (st : List Fact) (tr : List (List Fact)) ns, Run thy.equations thy.sig thy.protocol st tr ns → ∀ (a b c d q : Dom thy.sig .msg) i j, agAt tr i (htTagged "Commit" a.1 b.1 q.1) → agAt tr j (htTagged "Commit" c.1 d.1 q.1) → i = j
def htTagForm (name a b q : String) := htTagged name (.var ⟨a,.msg⟩) (.var ⟨b,.msg⟩) (.var ⟨q,.msg⟩)
def htVal (θ : Valuation thy.sig) (a b q : Dom thy.sig .msg) (i : Dom thy.sig .temp) := (((θ.upd ⟨"a",.msg⟩ a).upd ⟨"b",.msg⟩ b).upd ⟨"r",.msg⟩ q).upd ⟨"i",.temp⟩ i

theorem ht_formula : htOrigin → htInj → thy.AllTraces lemma_injectiveagreement_ue_tran_k_gnb_star := by
  intro hor hinj n tr htr had θ
  obtain ⟨st,trl,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).mp htr
  have hlen := congrArg List.length ht
  simp at hlen
  subst n
  have htv : tr = Trace.ofLists trl := Vector.toList_inj.mp (ht.trans (Trace.ofLists_toList _).symm)
  subst tr
  simp only [lemma_injectiveagreement_ue_tran_k_gnb_star, Formula.sat]
  intro a b q i hc
  let v := htVal θ a b q i
  change wxSat trl (htTagForm "Commit" "a" "b" "r") "i" v at hc
  obtain ⟨ix,hit,hi⟩ := (Formula.sat_act _ _ _ _ _ _).mp hc
  have hi' : agAt trl ix (htTagged "Commit" a.1 b.1 q.1) := hi
  rcases hor st trl ns hr a b q ix hi' with hrun | hrev
  · left
    obtain ⟨j,hj⟩ := hrun
    refine ⟨wTime j, ?_, ?_⟩
    · change wxSat trl (htTagForm "Running" "b" "a" "r") "j" (v.upd ⟨"j",.temp⟩ (wTime j))
      exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨j,rfl,hj⟩
    · rintro ⟨a2,b2,i2,hc2,hn⟩
      let v' := (((v.upd ⟨"j",.temp⟩ (wTime j)).upd ⟨"a2",.msg⟩ a2).upd ⟨"b2",.msg⟩ b2).upd ⟨"i2",.temp⟩ i2
      change ¬ v'.time "i2" = v'.time "i" at hn
      change wxSat trl (htTagForm "Commit" "a2" "b2" "r") "i2" v' at hc2
      obtain ⟨ix2,hit2,hi2⟩ := (Formula.sat_act _ _ _ _ _ _).mp hc2
      have hi2' : agAt trl ix2 (htTagged "Commit" a2.1 b2.1 q.1) := hi2
      have ht' : v'.1 ⟨"i",.temp⟩ = tp ((ix : Rat) + 1) := hit
      exact hn ((Valuation.time_of_eq hit2).trans ((congrArg (fun n : Nat => (n : Rat) + 1) (hinj st trl ns hr a2 b2 a b q ix2 ix hi2' hi')).trans (Valuation.time_of_eq ht').symm))
  · right
    obtain ⟨X,data,k,hk,hh⟩ := hrev
    refine ⟨X,data,wTime k, ?_, ?_⟩
    · change wxSat trl (wFact "Rev" [.var ⟨"X",.msg⟩,.var ⟨"data",.msg⟩]) "k" (((v.upd ⟨"X",.msg⟩ X).upd ⟨"data",.msg⟩ data).upd ⟨"k",.temp⟩ (wTime k))
      exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨k,rfl,hk⟩
    · let v' := ((v.upd ⟨"X",.msg⟩ X).upd ⟨"data",.msg⟩ data).upd ⟨"k",.temp⟩ (wTime k)
      change wxSat trl (wFact "Honest" [.var ⟨"X",.msg⟩]) "i" v'
      exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨ix,(show v'.1 ⟨"i",.temp⟩ = _ from hit),hh⟩

theorem ht_sran_guard : ∀ {st es ns}, HoRun hoModel st es ns → ∀ {fs sf nf}, HoRun hoModel sf fs nf → hoSame es fs → ∀ b k t, hoBootIn b fs → htAllowed fs b k t → ∀ ρ, hoPref rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer ρ st → htGuard b k t ρ := by
  intro st es ns hrun fs sf nf hfin hm b k t hb hn ρ hp hkey hflag htarget
  let p := wFact "St_2_SRAN" [hoFVar "SRAN_ID",hoMVar "K_gNB",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID"]
  let nasc := wPair (wP "NASC") (hoMVar "K_AMF_change_flag")
  let m := wPair (wP "ho_cmd") (wPair (hoMVar "NCC") (wPair nasc (wPair (hoMVar "T2STC") (hoFVar "PDU_SESSION_ID"))))
  let f := wFact "RcvS" [hoFVar "cid_N2",hoFVar "CN_ID",hoFVar "SRAN_ID",m]
  have hsr : hoSranState ρ ∈ st := hp p (by decide)
  obtain ⟨e,he,c,hc,hrel⟩ := ho_startup_run hrun _ hsr (by change "St_2_SRAN" ∈ _; simp)
  change hoFV ρ "SRAN_ID" = c.source ∧ hoMV ρ "K_gNB" = hoBootGnb c ∧ hoFV ρ "PDU_SESSION_ID" = c.pdu at hrel
  obtain ⟨ha,hg,hd⟩ := hrel
  have hsb : c.seed = b.seed := (HoV.kdf.inj (HoV.kdf.inj (hg.symm.trans hkey)).1).1
  have heq := ho_boot_match hfin true c b ⟨e,hm e he,hc⟩ hb hsb
  subst c
  have hchan := hp f (by decide)
  have hroute := ht_route_run hrun _ hchan
  have halign := ht_align_run hrun _ hchan
  let msg : HoV := .pair (hoP "ho_cmd") (.pair (hoMV ρ "NCC") (.pair (.pair (hoP "NASC") (hoMV ρ "K_AMF_change_flag")) (.pair (hoMV ρ "T2STC") (hoFV ρ "PDU_SESSION_ID"))))
  change htPacket es (hoFV ρ "CN_ID") (hoFV ρ "SRAN_ID") msg at hroute
  change htRev es (hoFV ρ "SRAN_ID") ∨ ∃ u, hoMV ρ "T2STC" = .pair (hoP "TRAN") u ∧ htLink es (hoFV ρ "PDU_SESSION_ID") (hoFV ρ "CN_ID") u at halign
  rcases halign with ⟨ev,hev,d,hr⟩ | ⟨u,hu,hl⟩
  · exact hn.2 b.source (by simp [hoHonestContext]) ⟨ev,hm ev hev,d,ha ▸ hr⟩
  · have hsa := ht_align_run hrun _ hsr
    change ∃ c, htLink es (hoFV ρ "PDU_SESSION_ID") c (hoFV ρ "TRAN_ID") at hsa
    obtain ⟨c,hc'⟩ := hsa
    have htu := (ht_link_unique hrun hl hc').2.trans htarget
    obtain ⟨ev,hev,c',hcb,hcp,hcc,_⟩ := hl
    have hcb' := ho_boot_match hfin false c' b ⟨ev,hm ev hev,hcb⟩ hb (hcp.trans hd)
    subst c'
    dsimp only [msg] at hroute
    rw [hu] at hroute
    change htAck es (hoFV ρ "CN_ID") (hoFV ρ "PDU_SESSION_ID") (hoMV ρ "K_AMF_change_flag") u at hroute
    rcases hroute with ⟨ev,hev,d,hr⟩ | ⟨c',⟨ev,hev,hcb⟩,_,hcp,k',hf,ev',hev',hact⟩
    · exact hn.2 b.core (by simp [hoHonestContext]) ⟨ev,hm ev hev,d,hcc.symm ▸ hr⟩
    · have hcb' := ho_boot_match hfin false c' b ⟨ev,hm ev hev,hcb⟩ hb (hcp.trans hd)
      subst c'
      have hkk := ht_flag_inj (hf.symm.trans hflag)
      subst k'; subst u
      exact hn.1 ⟨ev',hm ev' hev',hact⟩

theorem ht_context : ∀ {st es ns}, HoRun hoModel st es ns → ∀ ρ k a t q, hoPref (hoUERule k) ρ st → htSigned "Commit" a t q ∈ hoRa ρ (hoUERule k) → ∃ b, hoBootIn b es ∧ a = b.supi ∧ t = hoFV ρ "TRAN_ID" ∧ q = htStar b k t ∧ hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "SRAN_ID" = b.source ∧ hoUEKey k ρ = hoAT b k ∧ hoAFact "In" [.enc (hoCmdPlain k (hoUEData k ρ) (hoUETarget ρ)) (hoBootGnb b)] ∈ st := by
  intro st es ns h ρ k a t q hp hc
  obtain ⟨ha,ht,hq⟩ := ht_commit_view ρ k a t q hc
  obtain ⟨hue,hin⟩ := ho_ue_premises ρ k st hp
  obtain ⟨e,he,b,hb,hh⟩ := ho_startup_run h _ hue (by change "St_1_UE" ∈ _; simp)
  change hoFV ρ "SUPI" = b.supi ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoMV ρ "K_AMF" = hoBase b.seed b.supi ∧ hoMV ρ "K_gNB" = hoBootGnb b ∧ hoMV ρ "NH" = hoBootGnb b ∧ hoMV ρ "NCC" = hoP "0" ∧ hoFV ρ "SRAN_ID" = b.source ∧ hoFV ρ "CN_ID" = b.core at hh
  obtain ⟨hu,_,hk,hg,hnh,_,hs,hcn⟩ := hh
  refine ⟨b,⟨e,he,hb⟩,ha.trans hu,ht,?_,hcn,hs,?_,hg ▸ hin⟩
  · rw [hq,hk,hnh]; cases k <;> rfl
  · rw [hoUEKey,hk]; rfl

theorem ht_view_run : htProtocol → ∀ {st es ns}, HoRun hoModel st es ns → ∀ {fs sf nf}, HoRun hoModel sf fs nf → hoSame es fs → ∀ b k t, hoBootIn b fs → htAllowed fs b k t → ∀ f ∈ st, htView b k t f := by
  intro hv st es ns h
  induction h with
  | nil => simp
  | @step s es ns r σ ρ rest hr hσ hρ hp hs hper ih =>
    intro fs sf nf hf hm b k t hb ha f hmem
    have hm' : hoSame es fs := fun e he => hm e (List.mem_append_left _ he)
    have hprior := ih hf hm' b k t hb ha
    rcases Multiset.mem_add.mp hmem with h | h
    · exact hprior f (by rw [hs]; exact Multiset.mem_add.mpr (.inr h))
    · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp h
      have hpre : hoPref r ρ s := ag_mem_prem hs hper
      have he : HoEvent.rule r ρ ∈ fs := hm _ (by simp)
      have ⟨e,he',hboot⟩ := hb
      obtain ⟨hseed,hu,_,_⟩ := ho_boot_event_view hf he' hboot
      have hvals := ag_val_fresh hoModel hσ hρ
      have hfr : hoGuard b ρ r := fun v => ho_guard_fresh hf b hb r ρ v he
      have hb' : r = rule_init_UE ∨ r = rule_init_next_handover → hoBootPair b ρ := by
        intro hcase heq
        rcases hcase with rfl|rfl
        · let c : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
          exact congrArg HoBoot.supi (ho_boot_match hf true c b ⟨_,he,rfl⟩ hb heq)
        · let c : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
          exact congrArg HoBoot.supi (ho_boot_match hf true c b ⟨_,he,rfl⟩ hb heq)
      have hcn : r = hoFwd false ∨ r = hoFwd true → hoInputKeys b ρ := by
        intro hcase
        obtain ⟨k',rfl⟩ : ∃ k', r = hoFwd k' := hcase.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
        obtain ⟨c,⟨f,hf',hc⟩,h1,h2,h3⟩ := ho_cn_view hp ρ k' hpre
        exact ⟨c,fun heq => congrArg HoBoot.supi (ho_boot_match hf true c b ⟨f,hm' f hf',hc⟩ hb heq),h1,h2,h3⟩
      have hflag : r = rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer → htGuard b k t ρ := by
        intro h; subst r
        exact ht_sran_guard hp hf hm' b k t hb ha ρ hpre
      have hrev : hoRevGuard b ρ r := by
        intro u d hact heq
        subst u
        exact ha.2 b.supi (by simp [hoHonestContext]) ⟨.rule r ρ,he,d,hact⟩
      have hview : htVP b k t ρ r := fun g hg => hprior _ (hpre g hg)
      rcases hr with h | h
      · exact hv b k t ρ r h hseed hu hvals hfr hb' hcn hflag hrev hview g hg
      · obtain ⟨n,hn⟩ := agPub_of_val hσ ⟨"x.0",.pub⟩ rfl
        have he : ρ ⟨"x.0",.pub⟩ = hoP n := (hρ _).trans (congrArg (hoModel.eval ρ) hn)
        exact ht_md b k t ρ r h hseed ⟨n,he⟩ (hvals _) hfr hview g hg
  | fresh n hr hn ih =>
    intro fs sf nf hf hm b k t hb ha f hmem
    rcases Multiset.mem_add.mp hmem with h | h
    · exact ih hf (fun e he => hm e (List.mem_append_left _ he)) b k t hb ha f h
    · rw [Multiset.mem_singleton.mp h]; trivial

theorem ht_tag_good : ∀ name (a b q : Dom thy.sig .msg), hoGoodFact (htTagged name a.1 b.1 q.1) := by
  intro name a b q
  have aok := a.2.2; have bok := b.2.2; have qok := q.2.2
  have ag := a.2.1.2; have bg := b.2.1.2; have qg := q.2.1.2
  have as' := a.2.1.1; have bs' := b.2.1.1; have qs := q.2.1.1
  constructor
  · simp [htTagged,wFact,Fact.isGround,wPair,wBin,wP,ag,bg,qg]
  · simp only [thy] at aok bok qok
    simp [htTagged,wFact,msOk,wPair,wBin,wP,thy,Term.wellSorted,aok,bok,qok,as',bs',qs]

theorem ht_core_fresh : ∀ {s es ns}, HoRun hoModel s es ns → ∀ b, hoBootIn b es → ∃ n, b.core = hoF n := by
  intro s es ns h b ⟨e,he,hb⟩
  obtain ⟨_,_,_,r,ρ,rfl,hh,_⟩ := ho_boot_event_view h he hb
  obtain ⟨_,σ,hσ,hρ⟩ := ho_event_valid hoModel h r ρ he
  rcases hh with rfl|rfl <;> have hcore : b.core = hoFV ρ "CN_ID" := (congrArg HoBoot.core (Option.some.inj hb : _ = b)).symm
  all_goals rw [hcore]; exact ag_val_fresh hoModel hσ hρ "CN_ID"

theorem ht_read_commit : ∀ {es : List (HoEvent hoModel)} {tr : List (List Fact)}, es.map (hoEventActs hoModel) = tr.map (fun as : List Fact => hoEvalMs (as : Multiset Fact)) → ∀ (a b q : Dom thy.sig .msg) i, agAt tr i (htTagged "Commit" a.1 b.1 q.1) → ∃ e, es[i]? = some e ∧ htSigned "Commit" (hoModel.eval (fun _ => hoP "") a.1) (hoModel.eval (fun _ => hoP "") b.1) (hoModel.eval (fun _ => hoP "") q.1) ∈ hoEventActs hoModel e := by
  intro es tr het a b q i hi
  obtain ⟨acts,hia,g,hg,hge⟩ := hi
  have hie : i < es.length := (ho_event_trace het).symm ▸ (List.getElem?_eq_some_iff.mp hia).1
  have hget : es[i]? = some es[i] := List.getElem?_eq_getElem hie
  refine ⟨es[i],hget,?_⟩
  rw [ho_event_index het hget hia]
  exact Multiset.mem_map.mpr ⟨g,Multiset.mem_coe.mpr hg,(agEval_eq hoModel ho_sound (fun _ => hoP "") hge).symm⟩

theorem ht_find_context : ∀ {st es ns}, HoRun hoModel st es ns → ∀ e a t q, e ∈ es → htSigned "Commit" a t q ∈ hoEventActs hoModel e → ∃ s ps cs ρ k b, HoRun hoModel s ps cs ∧ hoSame ps es ∧ e = .rule (hoUERule k) ρ ∧ hoBootIn b ps ∧ a = b.supi ∧ t = hoFV ρ "TRAN_ID" ∧ q = htStar b k t ∧ hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "SRAN_ID" = b.source ∧ hoUEKey k ρ = hoAT b k ∧ hoAFact "In" [.enc (hoCmdPlain k (hoUEData k ρ) (hoUETarget ρ)) (hoBootGnb b)] ∈ s := by
  intro st es ns h
  induction h with
  | nil => simp
  | @step s es ns r σ ρ rest hr hσ hρ h hs hp ih =>
    intro e a t q he hc
    rcases List.mem_append.mp he with he | he
    · obtain ⟨s',ps,cs,τ,k,b,hp,hm,hE,hc⟩ := ih e a t q he hc
      exact ⟨s',ps,cs,τ,k,b,hp,fun e he => List.mem_append_left _ (hm e he),hE,hc⟩
    · have he' := List.mem_singleton.mp he
      subst e
      change htSigned "Commit" a t q ∈ hoRa ρ r at hc
      obtain ⟨k,rfl⟩ := ht_commit_sources r hr ρ a t q hc
      obtain ⟨b,hb,ha,ht,hq,hc',hso,hk,hin⟩ := ht_context h ρ k a t q (ag_mem_prem hs hp) hc
      exact ⟨s,es,ns,ρ,k,b,h,fun e he => List.mem_append_left _ he,rfl,hb,ha,ht,hq,hc',hso,hk,hin⟩
  | fresh n h hn ih =>
    intro e a t q he hc
    rcases List.mem_append.mp he with he | he
    · obtain ⟨s',ps,cs,τ,k,b,hp,hm,hE,hc⟩ := ih e a t q he hc
      exact ⟨s',ps,cs,τ,k,b,hp,fun e he => List.mem_append_left _ (hm e he),hE,hc⟩
    · have he' := List.mem_singleton.mp he
      subst e
      exact False.elim (Multiset.notMem_zero _ hc)

def htAmfTerm (seed supi : String) (k : Bool) : Term := if k then wKdf (wKdf (wF seed) (wF supi)) (wP "0x01") else wKdf (wF seed) (wF supi)
def htAmfDom (seed supi : String) (k : Bool) : Dom thy.sig .msg := wDom (htAmfTerm seed supi k) (by cases k <;> rfl) (by cases k <;> rfl) (by cases k <;> simp [htAmfTerm,wKdf,wF,wP,wBin,thy,Term.wellSorted])

theorem ht_companion_key : ∀ {st es ns} {i : Nat} {e : HoEvent hoModel}, HoRun hoModel st es ns → es[i]? = some e → ∀ a t q, htSigned "Commit" a t q ∈ hoEventActs hoModel e → ∃ b k seed supi core, b.seed = hoF seed ∧ b.supi = hoF supi ∧ b.core = hoF core ∧ q = htStar b k t ∧ hoSigned "Commit" a (hoF core) (hoAT b k) ∈ hoEventActs hoModel e := by
  intro st es ns i e hr hi a t q hc
  obtain ⟨s,ps,cs,ρ,k,b,hp,hm,hE,hboot,ha,ht,hq,hcn,hso,hkey,hin⟩ := ht_find_context hr e a t q (List.mem_of_getElem? hi) hc
  have ⟨e',he',hboot'⟩ := hboot
  obtain ⟨⟨seed,hs⟩,⟨supi,hu⟩,_,_⟩ := ho_boot_event_view hp he' hboot'
  obtain ⟨core,hc'⟩ := ht_core_fresh hp b hboot
  refine ⟨b,k,seed,supi,core,hs,hu,hc',hq,?_⟩
  have hsu : a = hoFV ρ "SUPI" := (ht_commit_view ρ k _ _ _ (hE ▸ hc)).1
  rw [hE,hsu,← hc',← hcn,← hkey]
  exact (ht_ue_companion ρ k).1

theorem ht_origin : htProtocol → htOrigin := by
  classical
  intro hprot st tr ns hr a b q i hci
  obtain ⟨cs,es,_,he,het⟩ := ho_record_run hoModel ho_sound (fun _ => hoP "") hr
  let ev := hoModel.eval (fun _ => hoP "")
  obtain ⟨e,hget,hc⟩ := ht_read_commit het a b q i hci
  obtain ⟨s,ps,ns',ρ,k,boot,hp,hm,hE,hboot,ha,hb,hq,hcn,hso,_,hin⟩ := ht_find_context he e (ev a.1) (ev b.1) (ev q.1) (List.mem_of_getElem? hget) hc
  by_cases hrun : htRunning es boot k (ev b.1)
  · obtain ⟨e',he',ha'⟩ := hrun
    rw [← hq,← ha] at ha'
    obtain ⟨j,hj⟩ := List.getElem?_of_mem he'
    obtain ⟨as,f,hjas,hjf,hf⟩ := ho_read_event het hj ha'
    refine .inl ⟨j,as,hjas,f,hjf,?_⟩
    exact ho_fact_reflect (ht_tag_good "Running" b a q) (ho_run_well_acts hr _ (List.mem_of_getElem? hjas) _ hjf) hf.symm
  · by_cases hrs : ∃ x ∈ hoHonestContext boot, htRev es x
    · obtain ⟨x,hx,e',he',d,hrev⟩ := hrs
      have hhon : hoAFact "Honest" [x] ∈ hoEventActs hoModel e := by
        rw [hE]
        exact (ht_ue_companion ρ k).2 boot ((ht_commit_view ρ k _ _ _ (hE ▸ hc)).1.symm.trans ha) hcn hso x hx
      obtain ⟨j,hj⟩ := List.getElem?_of_mem he'
      obtain ⟨as,f,hjas,hjf,hf⟩ := ho_read_event het hj hrev
      obtain ⟨u,v,rfl,hu,hv⟩ := ho_rev_read hf
      have hgood := ho_run_well_acts hr _ (List.mem_of_getElem? hjas) _ hjf
      have hgu := hgood.1 u (by simp [wFact])
      have hgv := hgood.1 v (by simp [wFact])
      have hwu := hgood.2 u (by simp [wFact])
      have hwv := hgood.2 v (by simp [wFact])
      let U : Dom thy.sig .msg := ⟨u,⟨hwu.2,hgu⟩,hwu.1⟩
      let V : Dom thy.sig .msg := ⟨v,⟨hwv.2,hgv⟩,hwv.1⟩
      obtain ⟨ias,z,hias,hiz,hz⟩ := ho_read_event het hget hhon
      refine .inr ⟨U,V,j,⟨as,hjas,_,hjf,Fact.EqE.refl _ _ _⟩,ias,hias,z,hiz,?_⟩
      change Fact.EqE thy.equations thy.sig (wFact "Honest" [u]) z
      have hh : hoEval (wFact "Honest" [u]) = hoAFact "Honest" [x] := congrArg (fun v : HoV => hoAFact "Honest" [v]) hu
      exact ho_fact_reflect ⟨by simp [Fact.isGround,wFact,hgu],by simp [wFact,hwu]⟩ (ho_run_well_acts hr _ (List.mem_of_getElem? hias) _ hiz) (hh.trans hz.symm)
    · exfalso
      obtain ⟨e',he',hboot⟩ := hboot
      have hallow : htAllowed es boot k (ev b.1) := ⟨hrun,fun x hx h => hrs ⟨x,hx,h⟩⟩
      have hv := ht_view_run hprot hp he hm boot k (ev b.1) ⟨e',hm e' he',hboot⟩ hallow _ hin
      have hs : htSafe boot k (ev b.1) (.enc (hoCmdPlain k (hoUEData k ρ) (hoUETarget ρ)) (hoBootGnb boot)) := hv _ List.mem_cons_self
      apply hs.2 rfl (by cases k <;> rfl)
      exact congrArg some hb.symm

theorem ht_amf_at : ∀ {tr st ns} {es : List (HoEvent hoModel)} {i : Nat} {e : HoEvent hoModel}, Run thy.equations thy.sig thy.protocol st tr ns → es.map (hoEventActs hoModel) = tr.map (fun as : List Fact => hoEvalMs (as : Multiset Fact)) → es[i]? = some e → ∀ (a b q : Dom thy.sig .msg), hoSigned "Commit" (hoModel.eval (fun _ => hoP "") a.1) (hoModel.eval (fun _ => hoP "") b.1) (hoModel.eval (fun _ => hoP "") q.1) ∈ hoEventActs hoModel e → agAt tr i (agTagged "Commit" a.1 b.1 q.1) := by
  intro tr st ns es i e hr het hi a b q hc
  obtain ⟨as,f,has,hf,he⟩ := ho_read_event het hi hc
  exact ⟨as,has,f,hf,ho_fact_reflect (ho_tag_good "Commit" a b q) (ho_run_well_acts hr _ (List.mem_of_getElem? has) _ hf) he.symm⟩

theorem ht_injective : htInj := by
  intro st tr ns hr a b c d q i j hi hj
  obtain ⟨cs,es,_,he,het⟩ := ho_record_run hoModel ho_sound (fun _ => hoP "") hr
  obtain ⟨e,hie,hc⟩ := ht_read_commit het a b q i hi
  obtain ⟨f,hjf,hd⟩ := ht_read_commit het c d q j hj
  obtain ⟨ba,k,s,u,ca,hs,hu,hca,hqa,ha⟩ := ht_companion_key he hie _ _ _ hc
  obtain ⟨bb,l,ss,uu,cb,hss,huu,hcb,hqb,hb⟩ := ht_companion_key he hjf _ _ _ hd
  have hh := ht_inj_star ba bb k l _ _ (hqa.symm.trans hqb)
  let Q := htAmfDom s u k
  let A : Dom thy.sig .msg := wDom (wF ca)
  let B : Dom thy.sig .msg := wDom (wF cb)
  have hQ : hoModel.eval (fun _ => hoP "") Q.1 = hoAT ba k := by
    rw [hoAT,hs,hu]; cases k <;> rfl
  have ha' := ht_amf_at hr het hie a A Q (by rw [hQ]; exact ha)
  have hb' := ht_amf_at hr het hjf c B Q (by rw [hQ,hh]; exact hb)
  exact ag_commit_injective_index hr ha' hb'

def hjFinal := rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify
def hjTag (k : HoV) := HoV.pair (hoP "TRAN") (.pair (hoP "UE") (.pair (hoP "K_gNB_star") k))
def hjSigned (name : String) (a b k : HoV) := hoAFact name [a,b,hjTag k]
def hjTagged (name : String) (a b q : Term) := wFact name [a,b,wPair (wP "TRAN") (wPair (wP "UE") (wPair (wP "K_gNB_star") q))]
def hjTagForm (name a b q : String) := hjTagged name (.var ⟨a,.msg⟩) (.var ⟨b,.msg⟩) (.var ⟨q,.msg⟩)
def hjRunning (es : List (HoEvent hoModel)) (a b k : HoV) := ∃ e ∈ es, hjSigned "Running" a b k ∈ hoEventActs hoModel e
def hjUEHist (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  ∀ u t k, f.symbol.name = "St_2_UE" → f.args[0]? = some u → f.args[8]? = some t → f.args[5]? = some k → hjRunning es u t k
def hjPdu (ρ : Var → HoV) : HoPdu := ⟨hoFV ρ "PDU_SESSION_ID",hoFV ρ "CN_ID",hoFV ρ "SUPI",hoFV ρ "SRAN_ID"⟩
def hjState (ρ : Var → HoV) := hoAFact "St_1_TRAN" [hoFV ρ "TRAN_ID",hoMV ρ "K_gNB_star",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"]
def hjTranHist (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  ∀ t q a p, f.symbol.name = "St_1_TRAN" → f.args = [t,q,a,p] →
    ∃ z : HoPdu, z.id = p ∧ z.ran = a ∧ hoPduOrigin es z ∧
      (htRev es z.core ∨ ∃ b k, hoBootIn b es ∧ hoPduOfBoot b = z ∧ q = htStar b k t)
def hjRoot : HoV → HoV
  | .kdf a _ => hjRoot a
  | .atom c => .atom c
  | _ => hoP ""
def hjPlain := hoP "handover_confirm"
def hjSafe (b : HoBoot HoV) (bar : Option HoV) : HoV → Prop
  | .atom c => HoV.atom c ≠ b.seed
  | .pair a d => hjSafe b bar a ∧ hjSafe b bar d
  | .kdf a _ => hjRoot a ≠ b.seed
  | .enc a k => hjSafe b bar a ∧ (a = hjPlain → some k ≠ bar)
  | .aenc a _ => hjSafe b bar a
  | .pk _ | .residual _ => True

def hjSecure (b : HoBoot HoV) (bar : Option HoV) (a m : HoV) : Prop :=
  hjSafe b bar m ∨ ∃ nh nc flag tag p, m = htPktReq nh nc flag tag p ∧ a = b.core ∧ hjSafe b bar nc ∧ hjSafe b bar flag ∧ hjSafe b bar tag ∧ hjSafe b bar p

noncomputable def hjView (b : HoBoot HoV) (bar : Option HoV) (f : AgFact HoV) : Prop :=
  let ok := hjSafe b bar
  let a := f.args
  match f.symbol.name with
  | "Out" | "In" | "K" | "CN" | "NG_RAN" | "HSS" | "Pk" | "UE" | "N2" | "PDU_Session" => ∀ x ∈ a, ok x
  | "SndS" | "Sec" | "RcvS" => match a with
    | [cid,s,d,m] => ok cid ∧ ok s ∧ ok d ∧ hjSecure b bar s m
    | _ => True
  | "Session_key" | "Ltk_sym" => match a with
    | [u,_,.pair _ k] => ok u ∧ (ok k ∨ u = b.supi)
    | _ => True
  | "Intermediate_key" => match a with
    | [u,_,_,.pair _ k] => ok u ∧ (ok k ∨ u = b.supi)
    | _ => True
  | "St_1_SRAN" | "St_2_SRAN" => ∀ x ∈ hoSelect a [0,2,3], ok x
  | "St_1_UE" | "St_2_UE" | "St_3_UE" | "St_4_UE" | "St_4a_UE" | "St_4b_UE" => ∀ x ∈ hoSelect a [0,1,8,9,10], ok x
  | "St_5_UE" => ∀ x ∈ hoSelect a [0,1,3,4,5], ok x
  | "St_1_CN" => ∀ x ∈ hoSelect a [0,3,4,5,7,8], ok x
  | "St_2_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,10,11], ok x
  | "St_3_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,11,12], ok x
  | "St_4_CN" | "St_5_CN" | "St_6_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,9,10], ok x
  | "St_6a_CN" | "St_6b_CN" | "St_7_CN" | "St_8_CN" | "St_9_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,10,11], ok x
  | "St_10_CN" => ∀ x ∈ hoSelect a [0,2,3,4,5], ok x
  | "St_1_TRAN" => ∀ x ∈ hoSelect a [0,2,3], ok x
  | "St_2_TRAN" | "St_3_TRAN" => ∀ x ∈ hoSelect a [0,2], ok x
  | "St_4_TRAN" => ∀ x ∈ a, ok x
  | _ => True

def hjVP b bar ρ (r : Rule) := ∀ f ∈ r.prems, hjView b bar (agEval hoModel ρ f)
def hjVC b bar ρ (r : Rule) := ∀ f ∈ r.concs, hjView b bar (agEval hoModel ρ f)
def hjInput (b : HoBoot HoV) (ρ : Var → HoV) := ∃ c : HoBoot HoV,
  (c.seed = b.seed → c.supi = b.supi ∧ c.core = b.core) ∧ hoFV ρ "SUPI" = c.supi ∧ htFwdSrc c ρ

def hjProtocol : Prop := ∀ (b : HoBoot HoV) bar (ρ : Var → HoV) (r : Rule), r ∈ thy.rules → (∃ n, b.seed = hoF n) → hoGuard b ρ r → (r = rule_init_UE ∨ r = rule_init_next_handover → hoBootPair b ρ) → (r = hoFwd false ∨ r = hoFwd true → hjInput b ρ) → (r = rule_ue_snd_ho_confirm → some (hoMV ρ "K_gNB_star") ≠ bar) → hoRevGuard b ρ r → (r = rule_secureChannel_compromised_out → hoMV ρ "A" ≠ b.core) → hjVP b bar ρ r → hjVC b bar ρ r

theorem hj_vsplit : ∀ (b : HoBoot HoV) bar (ρ : Var → hoModel.V) (fs : List Fact), (∀ f ∈ (fs : Multiset Fact), hjView b bar (agEval hoModel ρ f)) ↔ (fs.map (fun f => hjView b bar (agEval hoModel ρ f))).foldr And True := by
    intro b k ρ fs
    induction fs with
    | nil => simp
    | cons f fs ih => simpa only [Multiset.mem_coe,List.forall_mem_cons,List.map_cons,List.foldr_cons] using and_congr Iff.rfl ih

theorem hj_safe_root : ∀ b bar x, (∃ n, b.seed = hoF n) → hjSafe b bar x → hjRoot x ≠ b.seed := by
    intro b bar x hs h
    obtain ⟨n,hn⟩ := hs
    cases x <;> first | exact h | simp [hjRoot,hn,hoP,hoF]

theorem hj_safe_ops : ∀ b bar, (∃ n, b.seed = hoF n) → (∀ x, bar = some x → hjRoot x = b.seed) → ∀ f xs, (∀ x ∈ xs, hjSafe b bar x) → hjSafe b bar (hoOp f xs) := by
    intro b bar hs ht f xs hx
    have hsep : ∀ x, hjSafe b bar x → some x ≠ bar := fun x h e => hj_safe_root b bar x hs h (ht x e.symm)
    unfold hoOp
    split
    · exact ⟨hx _ List.mem_cons_self,hx _ (by simp)⟩
    · rename_i a c; exact (hx (.pair a c) List.mem_cons_self).1
    · rename_i a c; exact (hx (.pair a c) List.mem_cons_self).2
    · exact hj_safe_root b bar _ hs (hx _ List.mem_cons_self)
    · exact ⟨hx _ List.mem_cons_self,fun _ => hsep _ (hx _ (by simp))⟩
    · rename_i a c; exact hx a List.mem_cons_self
    · trivial
    · rename_i a c d; split
      · exact (hx (.enc a c) List.mem_cons_self).1
      · trivial
    · rename_i a c d; split
      · exact hx (.aenc a (.pk c)) List.mem_cons_self
      · trivial
    · trivial

theorem hj_commit_view : ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV) a b k, hjSigned "Commit" a b k ∈ hoRa ρ r → r = hjFinal ∧ a = hoFV ρ "TRAN_ID" ∧ b = hoFV ρ "SUPI" ∧ k = hoMV ρ "K_gNB_star" := by
    intro r hr ρ a b k hc
    rcases ag_commit_sources r hr with rfl | rfl | rfl | rfl | hh
    all_goals obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp hc
    all_goals have hs : f.symbol.name = "Commit" := congrArg (fun g : AgFact HoV => g.symbol.name) he
    all_goals have ha := congrArg (fun g : AgFact HoV => g.args) he
    all_goals try solve | exact (hh f hf hs).elim
    all_goals simp only [rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_registration_complete_snd_rrc_iai,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    all_goals repeat (rcases hf with h | hf; swap; try subst f)
    all_goals try subst f
    all_goals try (simp (config := {decide := true}) at hs; done)
    all_goals simp (config := {decide := true}) only [agEval,hjSigned,hoAFact,hjTag,List.map_cons,List.map_nil,Model.eval_var,Model.eval_app,Model.eval_const,List.cons.injEq,hoModel,hoOp,wP,hoP,HoV.pair.injEq,HoV.atom.injEq,Const.pub.injEq,false_and,true_and,and_true,and_false] at ha
    exact ⟨rfl,ha.1.symm,ha.2.1.symm,ha.2.2.symm⟩

theorem hj_sec_tag : ∀ b bar a n x, n ≠ "ho_req" → (hjSecure b bar a (.pair (hoP n) x) ↔ hjSafe b bar (.pair (hoP n) x)) := by
    intro b bar a n x hn
    refine ⟨?_,Or.inl⟩
    rintro (h | ⟨u,v,w,y,z,h,_,_⟩)
    · exact h
    · exact (hn (Const.pub.inj (HoV.atom.inj (HoV.pair.inj h).1))).elim

theorem hj_safe_pub : ∀ b bar, (∃ n, b.seed = hoF n) → ∀ s, hjSafe b bar (hoP s) := by
    rintro b bar ⟨n,hn⟩ s
    simp [hjSafe,hn,hoP,hoF]

theorem hj_root_star : ∀ b k t, hjRoot (htStar b k t) = hjRoot b.seed ∧ hjRoot (htNH b k) = hjRoot b.seed := by
    intro b k t; cases k <;> exact ⟨rfl,rfl⟩

theorem hj_md : ∀ b bar (ρ : Var → HoV) r, r ∈ MD.MDRules thy.sig → (∃ n, b.seed = hoF n) → (∀ x, bar = some x → hjRoot x = b.seed) → (∃ n, ρ ⟨"x.0",.pub⟩ = hoP n) → (∃ n, hoFV ρ "x.0" = hoF n) → hoGuard b ρ r → hjVP b bar ρ r → hjVC b bar ρ r := by
    intro b k ρ r hr hs ht hpub hf hguard hp
    have hcases : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, MD.fn f = r := by
      simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc] using hr
    rcases hcases with rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
    · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
      exact hp (wFact "Out" [MD.x 0]) (by decide)
    · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
      exact hp (kFact (MD.x 0)) (by decide)
    · intro f hmem; obtain rfl := Multiset.mem_singleton.mp hmem
      have hh := hguard "x.0" (by decide) (by decide)
      obtain ⟨n,hn⟩ := hf
      change ∀ x : HoV, x ∈ [hoFV ρ "x.0"] → hjSafe b k x
      rw [hn] at hh ⊢
      intro x hx; rw [List.mem_singleton.mp hx]; exact hh
    · intro f hmem; obtain rfl := Multiset.mem_singleton.mp hmem
      obtain ⟨n,hn⟩ := hpub
      change ∀ x : HoV, x ∈ [ρ ⟨"x.0",.pub⟩] → hjSafe b k x
      rw [hn]
      intro x hx; rw [List.mem_singleton.mp hx]
      obtain ⟨m,hm⟩ := hs
      simp [hjSafe,hoP,hoF,hm]
    · intro f hmem
      have he : f = kFact (.app fn (MD.args fn.arity)) := Multiset.mem_singleton.mp hmem
      subst f
      change ∀ x : HoV, x ∈ [hoModel.eval ρ (.app fn (MD.args fn.arity))] → hjSafe b k x
      intro x hx; rw [List.mem_singleton.mp hx]
      have he := Model.eval_app hoModel ρ fn (MD.args fn.arity)
      exact he.symm ▸ hj_safe_ops b k hs ht fn _ (by
        intro x hx
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        have hh : kFact u ∈ (MD.fn fn).prems := Multiset.mem_coe.mpr (List.mem_map_of_mem hu)
        exact hp _ hh _ List.mem_cons_self)

theorem hj_tag_good : ∀ name (a b q : Dom thy.sig .msg), hoGoodFact (hjTagged name a.1 b.1 q.1) := by
    intro name a b q
    have aok := a.2.2; have bok := b.2.2; have qok := q.2.2
    have ag := a.2.1.2; have bg := b.2.1.2; have qg := q.2.1.2
    have as' := a.2.1.1; have bs' := b.2.1.1; have qs := q.2.1.1
    constructor
    · simp [hjTagged,wFact,Fact.isGround,wPair,wBin,wP,ag,bg,qg]
    · simp only [thy] at aok bok qok
      simp [hjTagged,wFact,msOk,wPair,wBin,wP,thy,Term.wellSorted,aok,bok,qok,as',bs',qs]

theorem hj_sources : ∀ r ∈ thy.protocol, ∀ f ∈ r.concs, (f.symbol.name = "St_1_TRAN" → r = htAckRule) ∧ (f.symbol.name = "St_2_UE" → r = hoUERule false ∨ r = hoUERule true) := by
    intro r hr
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals intro g hg
      all_goals constructor
      all_goals first | (intro; exact rfl) | (intro; exact Or.inl rfl) | (intro; exact Or.inr rfl) | (intro he; exact False.elim (((by decide : ∀ f ∈ _, f.symbol.name ≠ _) g hg) he))
    all_goals intro g hg
    all_goals obtain rfl := Multiset.mem_singleton.mp hg
    all_goals constructor <;> intro he <;> first | exact ((by decide : "K" ≠ _) he).elim | exact ((by decide : "In" ≠ _) he).elim

def hjReqTm (ρ : Var → HoV) := htPktReq (hoMV ρ "NH") (hoMV ρ "NCC") (hoMV ρ "K_AMF_change_flag") (hoMV ρ "S2TTC") (hoFV ρ "PDU_SESSION_ID")
def hjReqF := wFact "RcvS" [hoFVar "cid_N2",hoFVar "CN_ID",hoFVar "TRAN_ID",wPair (wP "ho_req") (wPair (hoMVar "NH") (wPair (hoMVar "NCC") (wPair (wPair (wP "NASC") (hoMVar "K_AMF_change_flag")) (wPair (hoMVar "S2TTC") (hoFVar "PDU_SESSION_ID")))))]
def hjPduF := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "SRAN_ID"]
def hjStF := wFact "St_1_TRAN" [hoFVar "TRAN_ID",hoMVar "K_gNB_star",hoFVar "SRAN_ID",hoFVar "PDU_SESSION_ID"]
def hjCfF := wFact "In" [wEnc (wP "handover_confirm") (hoMVar "K_gNB_star")]
def hjUEF := wFact "St_2_UE" [hoFVar "SUPI",hoFVar "GUTI_5G",hoFVar "K_SEAF_initial",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB_star",hoMVar "NH",hoMVar "NCC",hoFVar "TRAN_ID",hoFVar "CN_ID",hoFVar "HN_ID"]
def hjUEK (ρ : Var → HoV) (k : Bool) := if k then
  HoV.kdf (.kdf (hoNew (hoMV ρ "K_AMF")) (hoP "MAX_NAS_COUNT")) (hoFV ρ "TRAN_ID") else
  HoV.kdf (.kdf (hoMV ρ "K_AMF") (.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH"))) (hoFV ρ "TRAN_ID")
def hjNoRev (b : HoBoot HoV) (fs : List (HoEvent hoModel)) := ¬ htRev fs b.supi ∧ ¬ htRev fs b.core
def hjNoRunning (bar : Option HoV) (fs : List (HoEvent hoModel)) := ∀ a b q, bar = some q → ¬ hjRunning fs a b q

def hjUEHist2 (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  ∀ u t k, f.symbol.name = "St_2_UE" → f.args[0]? = some u → f.args[8]? = some t → f.args[5]? = some k →
    ∃ e ∈ es, hjSigned "Running" u t k ∈ hoEventActs hoModel e ∧ htSigned "Commit" u t k ∈ hoEventActs hoModel e

def hjBarOk (b : HoBoot HoV) (bar : Option HoV) (fs : List (HoEvent hoModel)) :=
  ∀ e ∈ fs, ∀ u t q, bar = some q → hjSigned "Running" u t q ∈ hoEventActs hoModel e → htSigned "Commit" u t q ∉ hoEventActs hoModel e

theorem hj_tran_hist : ∀ {st es ns}, HoRun hoModel st es ns → ∀ f ∈ st, hjTranHist es f := by
    have mono : ∀ {es fs}, hoSame es fs → ∀ f, hjTranHist es f → hjTranHist fs f := by
      intro es fs hm f h t q a p hn ha
      obtain ⟨z,hi,hr,⟨e,he,hz⟩,hh⟩ := h t q a p hn ha
      refine ⟨z,hi,hr,⟨e,hm e he,hz⟩,?_⟩
      rcases hh with ⟨g,hg,d,hd⟩ | ⟨b,k,⟨g,hg,hb⟩,h1,h2⟩
      · exact .inl ⟨g,hm g hg,d,hd⟩
      · exact .inr ⟨b,k,⟨g,hm g hg,hb⟩,h1,h2⟩
    intro st es ns h
    induction h with
    | nil => simp
    | fresh n h hn ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact mono (fun e he => List.mem_append_left _ he) f (ih f hf)
      · obtain rfl := Multiset.mem_singleton.mp hf
        intro _ _ _ _ he; exact ((by decide : "Fr" ≠ "St_1_TRAN") he).elim
    | step r σ ρ rest hr hv he h hs hp ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact mono (fun e he => List.mem_append_left _ he) f (ih f (hs ▸ Multiset.mem_add.mpr (.inr hf)))
      · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hf
        apply mono (fun e he => List.mem_append_left _ he)
        intro t q a p hn hargs
        have hr' := (hj_sources r hr g hg).1 hn
        subst r
        simp only [htAckRule,rule_tran_rcv_ho_req_snd_ack,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl | rfl | rfl
        · have hargs' : [hoFV ρ "TRAN_ID", HoV.kdf (hoMV ρ "NH") (hoFV ρ "TRAN_ID"),hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"] = [t,q,a,p] := hargs
          simp only [List.cons.injEq,and_true] at hargs'
          obtain ⟨rfl,rfl,rfl,rfl⟩ := hargs'
          have hpre : hoPref htAckRule ρ _ := ag_mem_prem hs hp
          have hpo := ho_pdu_run h _ (hpre hjPduF (by decide)) (hjPdu ρ) rfl
          have hroute : htReq _ (hoFV ρ "CN_ID") (hoFV ρ "PDU_SESSION_ID") (hoMV ρ "K_AMF_change_flag") (hoMV ρ "NH") := ht_route_run h _ (hpre hjReqF (by decide))
          refine ⟨hjPdu ρ,rfl,rfl,hpo,?_⟩
          rcases hroute with hv | ⟨b,hb,hcore,hid,k,hflag,hnh⟩
          · exact .inl hv
          · have hpd := ho_creation_once h (ho_boot_link h b hb) hpo hid
            exact .inr ⟨b,k,hb,hpd,congrArg (fun x => HoV.kdf x (hoFV ρ "TRAN_ID")) hnh⟩
        · exact ((by decide : "PDU_Session" ≠ "St_1_TRAN") hn).elim
        · exact ((by decide : "SndS" ≠ "St_1_TRAN") hn).elim

theorem hj_ue_acts : ∀ (ρ : Var → HoV) (k : Bool), hjSigned "Running" (hoFV ρ "SUPI") (hoFV ρ "TRAN_ID") (hjUEK ρ k) ∈ hoEventActs hoModel (.rule (hoUERule k) ρ) ∧ htSigned "Commit" (hoFV ρ "SUPI") (hoFV ρ "TRAN_ID") (hjUEK ρ k) ∈ hoEventActs hoModel (.rule (hoUERule k) ρ) := by
    intro ρ k
    let key := if k then wKdf (wKdf (wKdf (hoMVar "K_AMF") (wP "0x01")) (wP "MAX_NAS_COUNT")) (hoFVar "TRAN_ID") else wKdf (wKdf (hoMVar "K_AMF") (wKdf (hoMVar "K_AMF") (hoMVar "NH"))) (hoFVar "TRAN_ID")
    cases k <;> constructor
    all_goals change _ ∈ hoRa ρ (hoUERule _)
    · apply Multiset.mem_map.mpr
      exact ⟨hjTagged "Running" (hoFVar "SUPI") (hoFVar "TRAN_ID") key,by decide,rfl⟩
    · apply Multiset.mem_map.mpr
      exact ⟨htTagged "Commit" (hoFVar "SUPI") (hoFVar "TRAN_ID") key,by decide,rfl⟩
    · apply Multiset.mem_map.mpr
      exact ⟨hjTagged "Running" (hoFVar "SUPI") (hoFVar "TRAN_ID") key,by decide,rfl⟩
    · apply Multiset.mem_map.mpr
      exact ⟨htTagged "Commit" (hoFVar "SUPI") (hoFVar "TRAN_ID") key,by decide,rfl⟩

theorem hj_ue_hist2 : ∀ {st es ns}, HoRun hoModel st es ns → ∀ f ∈ st, hjUEHist2 es f := by
    intro st es ns h
    induction h with
    | nil => simp
    | fresh n h hn ih =>
      intro f hf u t k hn' h1 h2 h3
      rcases Multiset.mem_add.mp hf with hf | hf
      · obtain ⟨e,he,hh⟩ := ih f hf u t k hn' h1 h2 h3
        exact ⟨e,List.mem_append_left _ he,hh⟩
      · obtain rfl := Multiset.mem_singleton.mp hf
        exact ((by decide : "Fr" ≠ "St_2_UE") hn').elim
    | step r σ ρ rest hr hv he h hs hp ih =>
      intro f hf u t key hn' h1 h2 h3
      rcases Multiset.mem_add.mp hf with hf | hf
      · obtain ⟨e,he,hh⟩ := ih f (hs ▸ Multiset.mem_add.mpr (.inr hf)) u t key hn' h1 h2 h3
        exact ⟨e,List.mem_append_left _ he,hh⟩
      · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hf
        obtain ⟨k,rfl⟩ : ∃ k, r = hoUERule k := ((hj_sources r hr g hg).2 hn').elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
        cases k
        all_goals simp only [hoUERule,Bool.false_eq_true,if_false,if_true,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,Multiset.mem_coe,List.mem_singleton] at hg
        all_goals subst g
        all_goals have hu := Option.some.inj (show some (hoFV ρ "SUPI") = some u from h1)
        all_goals have ht := Option.some.inj (show some (hoFV ρ "TRAN_ID") = some t from h2)
        · have hkey := Option.some.inj (show some (hjUEK ρ false) = some key from h3)
          subst u; subst t; subst key
          exact ⟨.rule _ ρ,by simp,hj_ue_acts ρ false⟩
        · have hkey := Option.some.inj (show some (hjUEK ρ true) = some key from h3)
          subst u; subst t; subst key
          exact ⟨.rule _ ρ,by simp,hj_ue_acts ρ true⟩

theorem hj_init_key : ∀ b bar ρ, (∀ v, ∃ n, hoFV ρ v = hoF n) → hoBootPair b ρ → (hoFV ρ "K_SEAF" ≠ b.seed ∨ hoFV ρ "SUPI" = b.supi) ∧ (hjSafe b bar (hoFV ρ "K_SEAF") ∨ hoFV ρ "SUPI" = b.supi) := by
    intro b bar ρ hv hb
    by_cases h : hoFV ρ "K_SEAF" = b.seed
    · exact ⟨.inr (hb h),.inr (hb h)⟩
    · refine ⟨.inl h,.inl ?_⟩
      obtain ⟨n,hn⟩ := hv "K_SEAF"
      rw [hn] at h ⊢; exact h

theorem hj_forward_key : ∀ b (ρ : Var → HoV), hjInput b ρ → (∀ c : HoBoot HoV, hoMV ρ "K_AMF" = hoBase c.seed c.supi → hjRoot c.seed = c.seed) → (hjRoot (hoMV ρ "K_AMF") ≠ b.seed ∨ (hoFV ρ "SUPI" = b.supi ∧ hoFV ρ "CN_ID" = b.core)) := by
    intro b ρ
    rintro ⟨c,hc,hu,hcore,_,hamf,_⟩ hh
    by_cases he : c.seed = b.seed
    · exact .inr ⟨hu.trans (hc he).1,hcore.trans (hc he).2⟩
    · exact .inl (by rw [hamf]; change hjRoot c.seed ≠ b.seed; rw [hh c hamf]; exact he)

theorem hj_view_simp : ∀ b bar (ρ : Var → hoModel.V) (n : Nat) (p : Bool) (xs : List Term), (hjView b bar (agEval hoModel ρ ⟨⟨"Fr",p,n⟩,xs⟩) ↔ True) ∧ (hjView b bar (agEval hoModel ρ ⟨⟨"St_3_SRAN",p,n⟩,xs⟩) ↔ True) := by
    intros; exact ⟨Iff.rfl,Iff.rfl⟩

theorem hj_prefix : ∀ {st es ns}, HoRun hoModel st es ns → ∀ (i : Nat) (e : HoEvent hoModel), es[i]? = some e → (∃ n, e = .fresh n) ∨ ∃ s ps cs r ρ, HoRun hoModel s ps cs ∧ hoSame ps es ∧ e = .rule r ρ ∧ r ∈ thy.protocol ∧ hoPref r ρ s := by
    intro st es ns h
    induction h with
    | nil => simp
    | step r σ ρ rest hr hv he h hs hp ih =>
      intro i e hi
      rw [List.getElem?_append] at hi
      split at hi
      · rcases ih i e hi with hf | ⟨s,p,c,r',ρ',h1,h2,h3,h4,h5⟩
        · exact .inl hf
        · exact .inr ⟨s,p,c,r',ρ',h1,fun e he => List.mem_append_left _ (h2 e he),h3,h4,h5⟩
      · have hm := List.mem_of_getElem? hi
        simp only [List.mem_singleton] at hm
        subst e
        exact .inr ⟨_,_,_,r,ρ,h,fun e he => List.mem_append_left _ he,rfl,hr,ag_mem_prem hs hp⟩
    | fresh n h hn ih =>
      intro i e hi
      rw [List.getElem?_append] at hi
      split at hi
      · rcases ih i e hi with hf | ⟨s,p,c,r',ρ',h1,h2,h3,h4,h5⟩
        · exact .inl hf
        · exact .inr ⟨s,p,c,r',ρ',h1,fun e he => List.mem_append_left _ (h2 e he),h3,h4,h5⟩
      · exact .inl ⟨n,List.mem_singleton.mp (List.mem_of_getElem? hi)⟩

set_option maxHeartbeats 6000000

def hjSpentAt (x : HoV) (e : HoEvent hoModel) : Prop :=
  ∃ (ρ : Var → HoV), e = .rule hjFinal ρ ∧ hjRoot (hoMV ρ "K_gNB_star") = x

theorem hj_final_prem : ∀ (ρ : Var → HoV) s, hoPref hjFinal ρ s → hjState ρ ∈ s ∧ hoPduFact (hjPdu ρ) ∈ s ∧ hoAFact "In" [.enc hjPlain (hoMV ρ "K_gNB_star")] ∈ s := by
    intro ρ s h
    exact ⟨h hjStF (by decide),h hjPduF (by decide),h hjCfF (by decide)⟩

theorem hj_final_context : ∀ {st es ns}, HoRun hoModel st es ns → ∀ (ρ : Var → HoV), hoPref hjFinal ρ st → htRev es (hoFV ρ "CN_ID") ∨ ∃ b k, hoBootIn b es ∧ hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "SUPI" = b.supi ∧ hoMV ρ "K_gNB_star" = htStar b k (hoFV ρ "TRAN_ID") := by
    intro st es ns h ρ hp
    obtain ⟨hst,hpdu,_⟩ := hj_final_prem ρ st hp
    obtain ⟨z,hi,ha,hz,hh⟩ := hj_tran_hist h _ hst _ _ _ _ rfl rfl
    have hpo := ho_pdu_run h _ hpdu (hjPdu ρ) rfl
    have hEq := ho_creation_once h hz hpo hi
    subst z
    rcases hh with hr | ⟨b,k,hb,hp,hy⟩
    · exact .inl hr
    · exact .inr ⟨b,k,hb,(congrArg HoPdu.core hp).symm,(congrArg HoPdu.supi hp).symm,hy⟩

def hjSecureRun : Prop := ∀ {st es ns fs sf nf}, HoRun hoModel st es ns → HoRun hoModel sf fs nf → hoSame es fs → ∀ b bar, hoBootIn b fs → hjNoRev b fs → hjBarOk b bar fs → (∀ x, bar = some x → hjRoot x = b.seed) → ∀ f ∈ st, hjView b bar f
def hjUnique : Prop := ∀ {st es ns}, HoRun hoModel st es ns → ∀ b, hoBootIn b es → hjNoRev b es → ∀ (i j : Nat) (e e' : HoEvent hoModel), es[i]? = some e → es[j]? = some e' → hjSpentAt b.seed e → hjSpentAt b.seed e' → i = j
def hjAbstract : Prop := ∀ {st es ns}, HoRun hoModel st es ns → ∀ (i : Nat) (e : HoEvent hoModel) a b q, es[i]? = some e → hjSigned "Commit" a b q ∈ hoEventActs hoModel e → (hjRunning es b a q ∧ ∀ (j : Nat) (e' : HoEvent hoModel) a' b', es[j]? = some e' → hjSigned "Commit" a' b' q ∈ hoEventActs hoModel e' → i = j) ∨ ∃ e' ∈ es, ∃ x d, hoAFact "Rev" [x,d] ∈ hoEventActs hoModel e' ∧ hoAFact "Honest" [x] ∈ hoEventActs hoModel e

theorem hj_bar_ok : ∀ {st es ns}, HoRun hoModel st es ns → ∀ (b : HoBoot HoV) k t, hoBootIn b es → ¬ hjRunning es b.supi t (htStar b k t) → hjBarOk b (some (htStar b k t)) es := by
    intro st es ns h b k t hb hno e he u v q heq hrun hc
    have hq := Option.some.inj heq
    subst q
    obtain ⟨s,ps,cs,ρ,l,c,hpre,hsub,hev,hcb,hu,hv,hkey,hco,hsrc,hck,hin⟩ := ht_find_context h e u v _ he hc
    have hbc : hoBootIn c es := by obtain ⟨f,hf,hg⟩ := hcb; exact ⟨f,hsub _ hf,hg⟩
    have hs := congrArg hjRoot hkey
    obtain ⟨f,hf,hg⟩ := hb
    obtain ⟨seed,hsd⟩ := (ho_boot_event_view h hf hg).1
    obtain ⟨g,hg',hh⟩ := hbc
    obtain ⟨seed',hsd'⟩ := (ho_boot_event_view h hg' hh).1
    rw [(hj_root_star b k t).1,(hj_root_star c l v).1] at hs
    have hr1 : hjRoot b.seed = b.seed := by rw [hsd]; rfl
    have hr2 : hjRoot c.seed = c.seed := by rw [hsd']; rfl
    rw [hr1,hr2] at hs
    have heq' : b = c := ho_boot_match h true b c ⟨f,hf,hg⟩ ⟨g,hg',hh⟩ hs
    subst c
    have htv : t = v := (HoV.kdf.inj hkey).2
    exact hno ⟨e,he,by rw [hu,←htv] at hrun; exact hrun⟩

theorem hj_honest : ∀ (ρ : Var → HoV), hoAFact "Honest" [hoFV ρ "CN_ID"] ∈ hoRa ρ hjFinal ∧ hoAFact "Honest" [hoFV ρ "SUPI"] ∈ hoRa ρ hjFinal := by
    intro ρ; constructor
    · exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "CN_ID"],by decide,rfl⟩
    · exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "SUPI"],by decide,rfl⟩

theorem hj_abstract_reduce : hjSecureRun → hjUnique → hjAbstract := by
    intro hsec hun st es ns h i e a u q hei hact
    rcases hj_prefix h i e hei with ⟨n,rfl⟩ | ⟨s,ps,cs,r,ρ,hpre,hsub,rfl,hr,hp⟩
    · exact (Multiset.notMem_zero _ hact).elim
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hj_commit_view r hr ρ a u q hact
    have hrev : ∀ x, htRev es x → hoAFact "Honest" [x] ∈ hoRa ρ hjFinal → ∃ e' ∈ es, ∃ x d, hoAFact "Rev" [x,d] ∈ hoEventActs hoModel e' ∧ hoAFact "Honest" [x] ∈ hoEventActs hoModel (.rule hjFinal ρ) := by
      rintro x ⟨f,hf,d,hd⟩ hx
      exact ⟨f,hf,x,d,hd,hx⟩
    rcases hj_final_context hpre ρ hp with ⟨f,hf,d,hd⟩ | ⟨b,k,hb,hcore,hu,hq⟩
    · exact .inr (hrev _ ⟨f,hsub _ hf,d,hd⟩ (hj_honest ρ).1)
    have hbe : hoBootIn b es := by obtain ⟨f,hf,hg⟩ := hb; exact ⟨f,hsub _ hf,hg⟩
    by_cases hrCore : htRev es b.core
    · exact Or.inr (hrev _ (hcore.symm ▸ hrCore) (hj_honest ρ).1)
    by_cases hrU : htRev es b.supi
    · exact Or.inr (hrev _ (hu.symm ▸ hrU) (hj_honest ρ).2)
    left
    obtain ⟨f,hf,hg⟩ := hbe
    have hroot : hjRoot (hoMV ρ "K_gNB_star") = b.seed := by
      rw [hq,(hj_root_star b k _).1]
      obtain ⟨n,hn⟩ := (ho_boot_event_view h hf hg).1
      rw [hn]; rfl
    refine ⟨?_,?_⟩
    · rw [hu,hq]
      by_contra hno
      have hbar := hj_bar_ok h b k _ ⟨f,hf,hg⟩ hno
      have hv := hsec hpre h hsub b (some (htStar b k (hoFV ρ "TRAN_ID"))) ⟨f,hf,hg⟩ ⟨hrU,hrCore⟩ hbar (by
        intro x hx; obtain rfl := Option.some.inj hx; exact hq ▸ hroot) _ (hj_final_prem ρ s hp).2.2
      have hf' : hjSafe b (some (htStar b k (hoFV ρ "TRAN_ID"))) (.enc hjPlain (hoMV ρ "K_gNB_star")) := hv _ List.mem_cons_self
      exact hf'.2 rfl (congrArg some hq)
    · intro j e' a' u' hej hh
      cases e' with
      | fresh n => exact (Multiset.notMem_zero _ hh).elim
      | rule r ρ' =>
        have hr := (ho_event_valid hoModel h r ρ' (List.mem_of_getElem? hej)).1
        obtain ⟨rfl,_,_,heq⟩ := hj_commit_view r hr ρ' a' u' _ hh
        exact hun h b ⟨f,hf,hg⟩ ⟨hrU,hrCore⟩ i j _ _ hei hej ⟨ρ,rfl,hroot⟩ ⟨ρ',rfl,heq ▸ hroot⟩

theorem hj_message_eval : ∀ (ρ : Var → HoV) c a b, hoModel.eval ρ (.const c) = HoV.atom c ∧ hoModel.eval ρ (.var ⟨a,.msg⟩) = hoMV ρ a ∧ hoModel.eval ρ (.var ⟨a,.fresh⟩) = hoFV ρ a ∧ hjRoot (HoV.kdf (hoMV ρ a) (hoFV ρ b)) = hjRoot (hoMV ρ a) := by
    intros; exact ⟨rfl,rfl,rfl,rfl⟩

noncomputable def hjToken (x : HoV) (f : AgFact HoV) : Bool := by
  classical
  exact decide (match f.symbol.name,f.args with
  | "Fr",[a] => a = x
  | "St_1_CN",[_,a,_,_,_,_,_,_,_] => a = x
  | "St_1_TRAN",[_,q,_,_] => hjRoot q = x
  | "SndS",[_,_,_,m] | "Sec",[_,_,_,m] | "RcvS",[_,_,_,m] => match m with
    | .pair (.atom (.pub "ho_req")) (.pair nh (.pair _ (.pair (.pair (.atom (.pub "NASC")) _) (.pair _ _)))) => hjRoot nh = x
    | _ => False
  | _,_ => False)
noncomputable def hjCount (x : HoV) (st : Multiset (AgFact HoV)) := st.countP (fun f => hjToken x f = true)

theorem hj_read_commit : ∀ {es : List (HoEvent hoModel)} {tr : List (List Fact)}, es.map (hoEventActs hoModel) = tr.map (fun as : List Fact => hoEvalMs (as : Multiset Fact)) → ∀ (a b q : Dom thy.sig .msg) i, agAt tr i (hjTagged "Commit" a.1 b.1 q.1) → ∃ e, es[i]? = some e ∧ hjSigned "Commit" (hoModel.eval (fun _ => hoP "") a.1) (hoModel.eval (fun _ => hoP "") b.1) (hoModel.eval (fun _ => hoP "") q.1) ∈ hoEventActs hoModel e := by
    intro es tr hm a b q i h
    obtain ⟨as,has,g,hg,he⟩ := h
    have hi := (List.getElem?_eq_some_iff.mp has).1
    have hie : i < es.length := by rw [ho_event_trace hm]; exact hi
    refine ⟨es[i],List.getElem?_eq_getElem hie,?_⟩
    rw [ho_event_index hm (List.getElem?_eq_getElem hie) has]
    exact Multiset.mem_map.mpr ⟨g,Multiset.mem_coe.mpr hg,(agEval_eq hoModel ho_sound _ he).symm⟩

theorem hj_selected_safe : ∀ b bar (xs : List HoV), (∀ (x : HoV), x ∈ xs → hjSafe b bar x) ↔ (xs.map (hjSafe b bar)).foldr And True := by
    intro b bar xs; induction xs with
    | nil => simp
    | cons a as ih => simp only [List.forall_mem_cons,List.map_cons,List.foldr_cons,ih]

theorem hj_token_k : ∀ x (t : HoV), hjToken x (hoAFact "K" [t]) = false := by
    classical
    intros; unfold hjToken; exact decide_eq_false id

def hjForwardGuard (b : HoBoot HoV) (ρ : Var → HoV) := hjRoot (hoMV ρ "K_AMF") ≠ b.seed ∨ (hoFV ρ "SUPI" = b.supi ∧ hoFV ρ "CN_ID" = b.core)
def hjProtocol2 : Prop := ∀ (b : HoBoot HoV) bar (ρ : Var → hoModel.V) (r : Rule), r ∈ thy.rules → (∃ n, b.seed = hoF n) → (∀ v, ∃ n, hoFV ρ v = hoF n) → hoGuard b ρ r → (r = rule_init_UE ∨ r = rule_init_next_handover → hoBootPair b ρ) → (r = hoFwd false ∨ r = hoFwd true → hjForwardGuard b ρ) → (r = rule_ue_snd_ho_confirm → some (hoMV ρ "K_gNB_star") ≠ bar) → hoRevGuard b ρ r → (r = rule_secureChannel_compromised_out → hoMV ρ "A" ≠ b.core) → hjVP b bar ρ r → hjVC b bar ρ r

theorem hj_safe_req_parts : ∀ b bar a n c f t p, hjSecure b bar a (htPktReq n c f t p) → hjSafe b bar c ∧ hjSafe b bar f ∧ hjSafe b bar t ∧ hjSafe b bar p := by
    rintro b bar a n c f t p (h | ⟨n',c',f',t',p',he,_,hh⟩)
    · exact ⟨h.2.2.1,h.2.2.2.1.2,h.2.2.2.2.1,h.2.2.2.2.2⟩
    · simp only [htPktReq,HoV.pair.injEq,true_and] at he
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
      exact hh

theorem hj_safe_req_make : ∀ b bar a n c f t p, (hjSafe b bar n ∨ a = b.core) → hjSafe b bar c → hjSafe b bar f → hjSafe b bar t → hjSafe b bar p → (∃ s,b.seed = hoF s) → hjSecure b bar a (htPktReq n c f t p) := by
    intro b bar a n c f t p h hc hf ht hp hs
    have hpub := hj_safe_pub b bar hs
    rcases h with hn | ha
    · exact .inl ⟨hpub "ho_req",hn,hc,⟨hpub "NASC",hf⟩,ht,hp⟩
    · exact .inr ⟨n,c,f,t,p,rfl,ha,hc,hf,ht,hp⟩

theorem hj_safe_short_req : ∀ b bar a t p, (∃ n, p = hoF n) → hjSecure b bar a (.pair (hoP "ho_req") (.pair t (.pair (.pair (hoP "SRAN") a) p))) → hjSafe b bar t ∧ hjSafe b bar a ∧ hjSafe b bar p := by
    rintro b bar a t p ⟨n,rfl⟩ (h | ⟨nh,nc,fl,tg,pp,h,_,_⟩)
    · exact ⟨h.2.1,h.2.2.1.2,h.2.2.2⟩
    · simp [htPktReq,HoV.pair.injEq,hoF] at h

def hjConcrete : Prop := ∀ {s tr ns}, Run thy.equations thy.sig thy.protocol s tr ns → ∀ (a b q : Dom thy.sig .msg) i, agAt tr i (hjTagged "Commit" a.1 b.1 q.1) → ((∃ j, agAt tr j (hjTagged "Running" b.1 a.1 q.1)) ∧ ∀ (a' b' : Dom thy.sig .msg) j, agAt tr j (hjTagged "Commit" a'.1 b'.1 q.1) → i = j) ∨ (∃ (X data : Dom thy.sig .msg) (k : Nat), agAt tr k (wFact "Rev" [X.1,data.1]) ∧ agAt tr i (wFact "Honest" [X.1]))

theorem hj_formula : hjConcrete → thy.AllTraces lemma_injectiveagreement_tran_ue_k_gnb_star := by
    intro hc0 n tr htr had θ
    obtain ⟨st,trl,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).mp htr
    have hlen := congrArg List.length ht
    simp at hlen
    subst n
    have htv : tr = Trace.ofLists trl := Vector.toList_inj.mp (ht.trans (Trace.ofLists_toList _).symm)
    subst tr
    simp only [lemma_injectiveagreement_tran_ue_k_gnb_star, Formula.sat]
    intro a b q i hc
    let v := htVal θ a b q i
    change wxSat trl (hjTagForm "Commit" "a" "b" "r") "i" v at hc
    obtain ⟨ix,hit,hi⟩ := (Formula.sat_act _ _ _ _ _ _).mp hc
    have hi' : agAt trl ix (hjTagged "Commit" a.1 b.1 q.1) := hi
    rcases hc0 hr a b q ix hi' with ⟨⟨j,hj⟩,hinj⟩ | ⟨X,data,k,hk,hh⟩
    · left
      refine ⟨wTime j, ?_, ?_⟩
      · change wxSat trl (hjTagForm "Running" "b" "a" "r") "j" (v.upd ⟨"j",.temp⟩ (wTime j))
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨j,rfl,hj⟩
      · rintro ⟨a2,b2,i2,hc2,hn⟩
        let v' := (((v.upd ⟨"j",.temp⟩ (wTime j)).upd ⟨"a2",.msg⟩ a2).upd ⟨"b2",.msg⟩ b2).upd ⟨"i2",.temp⟩ i2
        change ¬ v'.time "i2" = v'.time "i" at hn
        change wxSat trl (hjTagForm "Commit" "a2" "b2" "r") "i2" v' at hc2
        obtain ⟨ix2,hit2,hi2⟩ := (Formula.sat_act _ _ _ _ _ _).mp hc2
        have hi2' : agAt trl ix2 (hjTagged "Commit" a2.1 b2.1 q.1) := hi2
        have ht' : v'.1 ⟨"i",.temp⟩ = tp ((ix : Rat) + 1) := hit
        exact hn ((Valuation.time_of_eq hit2).trans ((congrArg (fun n : Nat => (n : Rat) + 1) (hinj a2 b2 ix2 hi2').symm).trans (Valuation.time_of_eq ht').symm))
    · right
      refine ⟨X,data,wTime k, ?_, ?_⟩
      · change wxSat trl (wFact "Rev" [.var ⟨"X",.msg⟩,.var ⟨"data",.msg⟩]) "k" (((v.upd ⟨"X",.msg⟩ X).upd ⟨"data",.msg⟩ data).upd ⟨"k",.temp⟩ (wTime k))
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨k,rfl,hk⟩
      · let v' := ((v.upd ⟨"X",.msg⟩ X).upd ⟨"data",.msg⟩ data).upd ⟨"k",.temp⟩ (wTime k)
        change wxSat trl (wFact "Honest" [.var ⟨"X",.msg⟩]) "i" v'
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨ix,(show v'.1 ⟨"i",.temp⟩ = _ from hit),hh⟩

theorem hj_concrete : hjAbstract → hjConcrete := by
    intro h st tr ns hr a b q i hci
    obtain ⟨cs,es,_,he,het⟩ := ho_record_run hoModel ho_sound (fun _ => hoP "") hr
    obtain ⟨e,hget,hca⟩ := hj_read_commit het a b q i hci
    rcases h he i e _ _ _ hget hca with ⟨⟨e',he',hrun⟩,hinj⟩ | ⟨e',he',x,d,hrev,hhon⟩
    · obtain ⟨j,hj⟩ := List.getElem?_of_mem he'
      obtain ⟨as,f,hjas,hjf,hf⟩ := ho_read_event het hj hrun
      refine .inl ⟨⟨j,as,hjas,f,hjf,?_⟩,?_⟩
      · exact ho_fact_reflect (hj_tag_good "Running" b a q) (ho_run_well_acts hr _ (List.mem_of_getElem? hjas) _ hjf) hf.symm
      · intro a' b' j' hc
        obtain ⟨e'',hj',hc'⟩ := hj_read_commit het a' b' q j' hc
        exact hinj j' e'' _ _ hj' hc'
    · obtain ⟨j,hj⟩ := List.getElem?_of_mem he'
      obtain ⟨as,f,hjas,hjf,hf⟩ := ho_read_event het hj hrev
      obtain ⟨u,v,rfl,hu,hv⟩ := ho_rev_read hf
      have hgood := ho_run_well_acts hr _ (List.mem_of_getElem? hjas) _ hjf
      have hgu := hgood.1 u (by simp [wFact])
      have hgv := hgood.1 v (by simp [wFact])
      have hwu := hgood.2 u (by simp [wFact])
      have hwv := hgood.2 v (by simp [wFact])
      let U : Dom thy.sig .msg := ⟨u,⟨hwu.2,hgu⟩,hwu.1⟩
      let V : Dom thy.sig .msg := ⟨v,⟨hwv.2,hgv⟩,hwv.1⟩
      obtain ⟨ias,z,hias,hiz,hz⟩ := ho_read_event het hget hhon
      refine .inr ⟨U,V,j,⟨as,hjas,_,hjf,Fact.EqE.refl _ _ _⟩,ias,hias,z,hiz,?_⟩
      change Fact.EqE thy.equations thy.sig (wFact "Honest" [u]) z
      have hh : hoEval (wFact "Honest" [u]) = hoAFact "Honest" [x] := congrArg (fun v : HoV => hoAFact "Honest" [v]) hu
      exact ho_fact_reflect ⟨by simp [Fact.isGround,wFact,hgu],by simp [wFact,hwu]⟩ (ho_run_well_acts hr _ (List.mem_of_getElem? hias) _ hiz) (hh.trans hz.symm)

theorem hj_norm : ∀ (ρ : Var → HoV) (c : Const) (a b : Term) (v : Var), (hoModel.eval ρ (.const c) : HoV) = .atom c ∧ hoModel.eval ρ (.var v) = ρ v ∧ hoModel.eval ρ (.app ⟨"pair",2⟩ [a,b]) = HoV.pair (hoModel.eval ρ a) (hoModel.eval ρ b) ∧ hoModel.eval ρ (.app ⟨"KDF",2⟩ [a,b]) = HoV.kdf (hoModel.eval ρ a) (hoModel.eval ρ b) ∧ hoModel.eval ρ (.app ⟨"senc",2⟩ [a,b]) = HoV.enc (hoModel.eval ρ a) (hoModel.eval ρ b) ∧ hoModel.eval ρ (.app ⟨"aenc",2⟩ [a,b]) = HoV.aenc (hoModel.eval ρ a) (hoModel.eval ρ b) ∧ hoModel.eval ρ (.app ⟨"pk",1⟩ [a]) = HoV.pk (hoModel.eval ρ a) ∧ hoModel.eval ρ (.app ⟨"union",2⟩ [a,b]) = hoUnion (hoModel.eval ρ a) (hoModel.eval ρ b) := by
    intros; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem hj_eval_all : ∀ (ρ : Var → hoModel.V) (fs : List Fact), (fs.map (agEval hoModel ρ) : List (AgFact HoV)) = fs.map (fun f => ⟨f.symbol, f.args.map (hoModel.eval ρ)⟩) := by
    intros; rfl

theorem hj_budget_count_le : ∀ {l : List (HoEvent hoModel)} {d : HoEvent hoModel → Nat} {i j : Nat} {e e' : HoEvent hoModel}, l[i]? = some e → l[j]? = some e' → 0 < d e → 0 < d e' → (l.map d).sum ≤ 1 → i = j := by
    have aux : ∀ (xs : List Nat) (n : Nat), n ∈ xs → n ≤ xs.sum := by
      intro xs n h; induction xs with
      | nil => simp at h
      | cons x xs ih =>
        simp only [List.mem_cons] at h
        simp only [List.sum_cons]
        rcases h with rfl | h
        · omega
        · have := ih h; omega
    intro l d i j e e' hi hj hp hq hle
    induction l generalizing i j with
    | nil => simp at hi
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons] at hle
      cases i <;> cases j
      · rfl
      · simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at hi hj
        subst x
        have := aux (xs.map d) (d e') (List.mem_map.mpr ⟨_,List.mem_of_getElem? hj,rfl⟩)
        omega
      · simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at hi hj
        subst x
        have := aux (xs.map d) (d e) (List.mem_map.mpr ⟨_,List.mem_of_getElem? hi,rfl⟩)
        omega
      · simp only [List.getElem?_cons_succ] at hi hj
        exact congrArg Nat.succ (ih hi hj (by omega))

theorem hj_sec_run : hjProtocol2 → hjSecureRun := by
    intro hprot st es ns fs sf nf h hall hsub b bar hb hn hbar hrt
    have hs : ∃ n, b.seed = hoF n := by
      obtain ⟨e,he,heb⟩ := hb
      exact (ho_boot_event_view hall he heb).1
    induction h with
    | nil => simp
    | fresh n h hnn ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact ih (fun e he => hsub e (List.mem_append_left _ he)) f hf
      · obtain rfl := Multiset.mem_singleton.mp hf; trivial
    | @step s ps cs r σ ρ rest hr hσ hρ h hs' hp ih =>
      have hmem : HoEvent.rule r ρ ∈ fs := hsub _ (by simp)
      have hps : hoSame ps fs := fun e he => hsub e (List.mem_append_left _ he)
      have hv := ag_val_fresh hoModel hσ hρ
      have hg : hoGuard b ρ r := fun v => ho_guard_fresh hall b hb r ρ v hmem
      have hpre : hoPref r ρ s := ag_mem_prem hs' hp
      have hview : hjVP b bar ρ r := fun f hf => ih hps _ (hpre f hf)
      have hcon : hjVC b bar ρ r := by
        rcases hr with hr | hr
        · apply hprot b bar ρ r hr hs hv hg _ _ _ _ _ hview
          · intro hwhich he
            have hc : ∃ c, hoBootIn c fs ∧ c.seed = hoFV ρ "K_SEAF" ∧ c.supi = hoFV ρ "SUPI" := by
              rcases hwhich with rfl | rfl
              all_goals exact ⟨_,⟨.rule _ ρ,hmem,by rfl⟩,rfl,rfl⟩
            obtain ⟨c,hc,hcs,hcu⟩ := hc
            have hcb := ho_boot_match hall true c b hc hb (hcs.trans he)
            exact hcu.symm.trans (congrArg HoBoot.supi hcb)
          · intro hw
            obtain ⟨k,rfl⟩ : ∃ k, r = hoFwd k := hw.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
            obtain ⟨c,⟨d,hd,hdc⟩,hc⟩ := ht_fwd_source h ρ k hpre
            have hcf : hoBootIn c fs := ⟨d,hps _ hd,hdc⟩
            by_cases hcb : c.seed = b.seed
            · have he := ho_boot_match hall true c b hcf hb hcb
              subst c
              obtain ⟨z,hz,hu,hkey,hnkey⟩ := ho_cn_view h ρ k hpre
              exact .inr ⟨hu.trans (HoV.kdf.inj (hkey.symm.trans hc.2.2.1)).2,hc.1⟩
            · left; rw [hc.2.2.1]; change hjRoot c.seed ≠ b.seed
              obtain ⟨n,hn'⟩ := (ho_boot_event_view h hd hdc).1
              rw [hn'] at hcb ⊢; exact hcb
          · rintro rfl hbad
            have hm := hpre hjUEF (by decide)
            obtain ⟨e,he,he1,he2⟩ := hj_ue_hist2 h _ hm (hoFV ρ "SUPI") (hoFV ρ "TRAN_ID") (hoMV ρ "K_gNB_star") rfl rfl rfl rfl
            exact hbar e (hps e he) _ _ _ hbad.symm he1 he2
          · intro u d hh he; subst u; exact hn.1 ⟨_,hmem,d,hh⟩
          · rintro rfl he
            apply hn.2
            refine ⟨.rule rule_secureChannel_compromised_out ρ,hmem,hoP "secureChannel",?_⟩
            rw [← he]
            change _ ∈ hoRa ρ rule_secureChannel_compromised_out
            exact Multiset.mem_map.mpr ⟨wFact "Rev" [hoMVar "A",wP "secureChannel"],by decide,rfl⟩
        · exact hj_md b bar ρ r hr hs hrt (agPub_of_val hσ _ rfl |>.elim fun n hn => ⟨n,by rw [hρ _,hn]; rfl⟩) (hv "x.0") hg hview
      intro f hf
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact ih hps _ (hs' ▸ Multiset.mem_add.mpr (.inr hf))
      · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hf
        exact hcon g hg

def hjRules : List Rule := [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover]

theorem hj_reveal_sup : ∀ b (ρ : Var → HoV) r, hoRevGuard b ρ r → (r = rule_reveal_ltk_k_seaf ∨ r = rule_reveal_session_key_k_amf ∨ r = rule_reveal_session_key_k_gnb ∨ r = rule_reveal_intermediate_key_nh) → hoFV ρ "SUPI" ≠ b.supi := by
    intro b ρ r hr h
    rcases h with rfl | rfl | rfl | rfl
    · exact ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_SEAF") (hoFVar "K_SEAF")) hr (by decide)
    · exact ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_AMF") (hoMVar "K_AMF")) hr (by decide)
    · exact ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_gNB") (hoMVar "K_gNB")) hr (by decide)
    · exact ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "NH") (hoMVar "NH")) hr (by decide)

noncomputable def hjDebit (x : HoV) (e : HoEvent hoModel) : Nat := by
  classical
  exact if hjSpentAt x e then 1 else 0
noncomputable def hjSpent (x : HoV) (es : List (HoEvent hoModel)) := (es.map (hjDebit x)).sum

def hjPacketRoot (x m : HoV) : Prop := ∃ nh c f t p, m = htPktReq nh c f t p ∧ hjRoot nh = x

def hjRuleGuard (x : HoV) (r : Rule) (ρ : Var → HoV) : Prop :=
  (r = rule_secureChannel_compromised_in → ¬ hjPacketRoot x (hoMV ρ "x")) ∧
  (r = rule_sran_snd_ho_req → ∃ n, hoFV ρ "PDU_SESSION_ID" = hoF n) ∧
  (r = hoFwd false ∨ r = hoFwd true → hjRoot (hoMV ρ "K_AMF") = hoFV ρ "K_SEAF")

def hjBudget : Prop := ∀ x r ρ, r ∈ thy.protocol → hjRuleGuard x r ρ → hjCount x (hoRf ρ r) + hjDebit x (.rule r ρ) ≤ hjCount x (agLin (agInst hoModel ρ r.prems))

theorem hj_token_root : ∀ x a b c m, hjToken x (hoAFact "Sec" [a,b,c,m]) = true ↔ hjPacketRoot x m := by
    classical
    intros x a b c m
    unfold hjToken hjPacketRoot
    change (decide (match m with | .pair (.atom (.pub "ho_req")) (.pair nh (.pair _ (.pair (.pair (.atom (.pub "NASC")) _) (.pair _ _)))) => hjRoot nh = x | _ => False) = true) ↔ _
    rw [decide_eq_true_eq]
    split
    · rename_i nh nc f t p
      constructor
      · intro h; exact ⟨nh,nc,f,t,p,rfl,h⟩
      · rintro ⟨nh',nc',f',t',p',h,hr⟩
        simp only [htPktReq,HoV.pair.injEq,true_and] at h
        rw [h.2.1]; exact hr
    · rename_i h
      refine ⟨False.elim,?_⟩
      rintro ⟨nh,c,f,t,p,rfl,hr⟩
      exact h nh c f t p rfl

theorem hj_count_raw : ∀ x (ρ : Var → hoModel.V) (l : List Fact), hjCount x (agInst hoModel ρ ↑l) = l.countP (fun f => hjToken x (agEval hoModel ρ f)) ∧ hjCount x (agLin (agInst hoModel ρ ↑l)) = l.countP (fun f => hjToken x (agEval hoModel ρ f) && !f.symbol.persistent) := by
    intro x ρ l
    have h : ∀ a : List (AgFact HoV), hjCount x ↑a = a.countP (hjToken x) := by
      intro a; unfold hjCount; rw [Multiset.coe_countP]; congr 1
    exact ⟨(h _).trans List.countP_map,(congrArg (hjCount x) (agInst_lin hoModel ρ (l : Multiset Fact))).symm.trans ((h _).trans (List.countP_map.trans List.countP_filter))⟩

theorem hj_nonboot : ∀ x r (ρ : Var → HoV), r ≠ hjFinal → hjDebit x (.rule r ρ) = 0 := by
    classical
    intro x r ρ hn; unfold hjDebit
    rw [if_neg]
    rintro ⟨p,h,_⟩; exact hn (HoEvent.rule.inj h).1

theorem hj_no_packet : ∀ b bar m, (∃ n,b.seed = hoF n) → hjSafe b bar m → ¬ hjPacketRoot b.seed m := by
    rintro b bar m hseed hs ⟨nh,c,f,t,p,rfl,hr⟩
    exact hj_safe_root b bar nh hseed hs.2.1 hr

theorem hj_debit_pos : ∀ x e, 0 < hjDebit x e ↔ hjSpentAt x e := by
    classical
    intro x e; unfold hjDebit; split <;> simp_all

theorem hj_count_add : ∀ x a b, hjCount x (a + b) = hjCount x a + hjCount x b := by
    intros; exact Multiset.countP_add _ _ _

theorem hj_count_add_m : ∀ x (a b : Multiset (AgFact hoModel.V)), hjCount x (a + b) = hjCount x a + hjCount x b := by
    intros; exact hj_count_add _ _ _

theorem hj_match_no : ∀ x m, ¬ hjPacketRoot x m → ¬ (match m with | .pair (.atom (.pub "ho_req")) (.pair nh (.pair _ (.pair (.pair (.atom (.pub "NASC")) _) (.pair _ _)))) => hjRoot nh = x | _ => False) := by
    intro x m hn
    split
    · rename_i nh c f t p; exact fun h => hn ⟨nh,c,f,t,p,rfl,h⟩
    · exact id

theorem hj_token_rules : ∀ x (ρ : Var → hoModel.V) r, r ∈ thy.rules → hjRuleGuard x r ρ → hjCount x (hoRf ρ r) + (if r.name = hjFinal.name then (if hjRoot (hoMV ρ "K_gNB_star") = x then 1 else 0) else 0) ≤ hjCount x (agLin (agInst hoModel ρ r.prems)) := by
    classical
    intro x ρ r hr hg
    change hjCount x (agInst hoModel ρ r.concs) + _ ≤ _
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
    all_goals try (have hin := hg.1 rfl)
    all_goals try (obtain ⟨p,hp⟩ := hg.2.1 rfl)
    all_goals try (have hroot := hg.2.2 (Or.inl rfl))
    all_goals try (have hroot := hg.2.2 (Or.inr rfl))
    all_goals clear hg
    all_goals simp only [hjFinal,rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover]
    all_goals rw [(hj_count_raw x ρ _).1,(hj_count_raw x ρ _).2]
    all_goals simp only [List.countP_cons,List.countP_nil,agEval,List.map_cons,List.map_nil]
    all_goals change Var → HoV at ρ
    all_goals dsimp only [hoModel,Model.eval,Model.evalList,hoOp,Fact.symbol,FactSymbol.persistent]
    all_goals try simp only [hoFV,hoMV] at *
    all_goals try rw [hp]
    all_goals simp (config := {decide := true}) [hjToken,hjRoot,hoF,hoAFact]
    all_goals try rw [hroot]
    all_goals first | exact hj_match_no _ _ hin | omega | exact Nat.zero_le _

theorem hj_budget_rule : hjBudget := by
    classical
    intro x r ρ hr hg
    have hd : hjDebit x (.rule r ρ) = if r = hjFinal then (if hjRoot (hoMV ρ "K_gNB_star") = x then 1 else 0) else 0 := by
      unfold hjDebit
      have h : hjSpentAt x (.rule r ρ) ↔ r = hjFinal ∧ hjRoot (hoMV ρ "K_gNB_star") = x := by
        constructor
        · rintro ⟨p,h,hh⟩
          obtain ⟨hr,hp⟩ := HoEvent.rule.inj h
          subst p; exact ⟨hr,hh⟩
        · rintro ⟨rfl,hh⟩; exact ⟨ρ,rfl,hh⟩
      rw [h]
      by_cases hh : r = hjFinal <;> simp [hh]
    rw [hd]
    have hzero : ∀ (r : Rule) t, r.name ≠ hjFinal.name → r.concs = {t} → hjToken x (agEval hoModel ρ t) = false → hjCount x (hoRf ρ r) + (if r = hjFinal then (if hjRoot (hoMV ρ "K_gNB_star") = x then 1 else 0) else 0) ≤ hjCount x (agLin (agInst hoModel ρ r.prems)) := by
      intro r t hne hco ht
      change hjCount x (agInst hoModel ρ r.concs) + _ ≤ _
      rw [if_neg (fun e => hne (congrArg Rule.name e)),hco]
      change hjCount x (agInst hoModel ρ ([t] : Multiset Fact)) + 0 ≤ _
      rw [(hj_count_raw x ρ [t]).1]
      simp [ht]
    rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · have hh : r.name = hjFinal.name ↔ r = hjFinal := by
        constructor
        · intro h
          simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
          rcases hr with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst r
          all_goals first | rfl | exact ((by decide : _ ≠ hjFinal.name) h).elim
        · exact congrArg Rule.name
      simpa only [hh] using hj_token_rules x ρ r hr hg
    · apply hzero MD.out _ (by decide) rfl
      dsimp [agEval, MD.out, kFact, hjToken]; exact decide_eq_false id
    · apply hzero MD.inn _ (by decide) rfl
      dsimp [agEval, MD.inn, hjToken]; exact decide_eq_false id
    · apply hzero MD.fresh _ (by decide) rfl
      dsimp [agEval, MD.fresh, kFact, hjToken]; exact decide_eq_false id
    · apply hzero MD.pub _ (by decide) rfl
      dsimp [agEval, MD.pub, kFact, hjToken]; exact decide_eq_false id
    · have hname : (MD.fn f).name ≠ hjFinal.name := by
        intro h
        have h' := congrArg String.toList h
        change ("MD_" ++ f.name).toList = _ at h'
        rw [String.toList_append] at h'
        have hh := congrArg List.head? h'
        change some 'M' = some 't' at hh
        cases hh
      apply hzero (MD.fn f) _ hname rfl
      change hjToken x ⟨⟨"K",true,1⟩,[_]⟩ = false
      dsimp [hjToken]; exact decide_eq_false id

theorem hj_budget_run : hjBudget → hjSecureRun → hjUnique := by
    intro hb hsec st es ns hr b hbi hnr
    obtain ⟨fs,hfs,hfb⟩ := hbi
    obtain ⟨n,hn⟩ := (ho_boot_event_view hr hfs hfb).1
    have aux : ∀ st' es' ns', HoRun hoModel st' es' ns' → hoSame es' es → hjCount b.seed st' + hjSpent b.seed es' ≤ if Const.fresh n ∈ ns' then 1 else 0 := by
      intro st' es' ns' h
      induction h with
      | nil => intro; exact Nat.zero_le _
      | @step s ps cs r σ ρ rest hrr hσ hρ hpre hst hper ih =>
        intro hsub
        have hps : hoSame ps es := fun e he => hsub e (List.mem_append_left _ he)
        have hprev := ih hps
        have hp : hoPref r ρ s := ag_mem_prem hst hper
        have hv := ag_val_fresh hoModel hσ hρ
        have hguard : hjRuleGuard b.seed r ρ := by
          constructor
          · rintro rfl
            let f := wFact "In" [wPair (hoFVar "cid") (wPair (hoMVar "A") (wPair (hoMVar "B") (hoMVar "x")))]
            have hh := hsec hpre hr hps b none ⟨fs,hfs,hfb⟩ hnr (by intro e he u t q heq; cases heq) (by intro x hx; cases hx) _ (hp f (by decide))
            have hsaf : hjSafe b none (.pair (hoFV ρ "cid") (.pair (hoMV ρ "A") (.pair (hoMV ρ "B") (hoMV ρ "x")))) := hh _ List.mem_cons_self
            exact hj_no_packet b none _ ⟨n,hn⟩ hsaf.2.2.2
          · refine ⟨fun _ => hv "PDU_SESSION_ID",?_⟩
            intro hcases
            obtain ⟨k,rfl⟩ : ∃ k, r = hoFwd k := hcases.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
            obtain ⟨e,he,d,hd,hrel⟩ := ho_startup_run hpre _ (hp (wFact "St_1_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID_SRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]) (by cases k <;> decide)) (by decide : "St_1_CN" ∈ _)
            have hh : hoFV ρ "K_SEAF" = d.seed ∧ hoMV ρ "K_AMF" = hoBase d.seed d.supi := ⟨hrel.2.1,hrel.2.2.1⟩
            rw [hh.2,hh.1]
            obtain ⟨m,hm⟩ := (ho_boot_event_view hpre he hd).1
            rw [hm]; rfl
        have hbudget : hjCount b.seed (agInst hoModel ρ r.concs) + hjDebit b.seed (.rule r ρ) ≤ hjCount b.seed (agLin (agInst hoModel ρ r.prems)) := hb b.seed r ρ hrr hguard
        rw [hst] at hprev
        rw [hj_count_add_m] at hprev ⊢
        change hjCount b.seed (agLin (agInst hoModel ρ r.prems)) + hjCount b.seed rest + hjSpent b.seed ps ≤ _ at hprev
        simp only [hjSpent,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at hprev ⊢
        omega
      | @fresh s ps cs m hpre hnew ih =>
        intro hsub
        have hprev := ih (fun e he => hsub e (List.mem_append_left _ he))
        have hf : hjDebit b.seed (.fresh m) = 0 := by
          classical
          simp [hjDebit,hjSpentAt]
        rw [show hjSpent b.seed (ps ++ [.fresh m]) = hjSpent b.seed ps by simp [hjSpent,hf],hj_count_add_m]
        have ht : hjCount b.seed ({agFr (hoModel.const (.fresh m))} : Multiset (AgFact hoModel.V)) = if m = n then 1 else 0 := by
          classical
          have h : hjToken b.seed (agFr (hoModel.const (.fresh m))) = true ↔ m = n := by
            rw [hn]
            unfold hjToken
            change (decide (HoV.atom (.fresh m) = HoV.atom (.fresh n)) = true) ↔ _
            simp
          change Multiset.countP (fun a => hjToken b.seed a = true) (agFr (hoModel.const (.fresh m)) ::ₘ 0) = _
          simp only [Multiset.countP_cons,Multiset.countP_zero,Nat.zero_add,h]
        rw [ht]
        by_cases he : m = n
        · subst m
          simp [hnew] at hprev
          simp
          omega
        · have he' : Const.fresh n ≠ Const.fresh m := fun h => he (Const.fresh.inj h).symm
          simp [he,he']; exact hprev
    have hsum := aux st es ns hr (fun e he => he)
    have hle : hjSpent b.seed es ≤ 1 := by split at hsum <;> omega
    intro i j e e' hi hj h1 h2
    exact hj_budget_count_le hi hj ((hj_debit_pos _ _).2 h1) ((hj_debit_pos _ _).2 h2) hle

def suUsed (es : List (HoEvent hoModel)) (r : Rule) (v : String) (x : HoV) :=
  ∃ ρ, HoEvent.rule r ρ ∈ es ∧ hoFV ρ v = x

def suOwner (es : List (HoEvent hoModel)) (x : HoV) := suUsed es rule_create_UE "SUPI" x

def suHome (es : List (HoEvent hoModel)) (id key : HoV) :=
  ∃ ρ, HoEvent.rule rule_init_HN ρ ∈ es ∧ hoFV ρ "HN_ID" = id ∧ hoFV ρ "sk_HN" = key

def suHist (es : List (HoEvent hoModel)) (f : AgFact HoV) : Prop :=
  match f.symbol.name with
  | "UE" | "St_1_UE" | "St_2_UE" | "St_3_UE" | "St_4_UE" | "St_4a_UE" | "St_4b_UE" | "St_5_UE" =>
    ∀ x, f.args[0]? = some x → suOwner es x
  | "PDU_Session" => ∀ x, f.args[2]? = some x → suOwner es x
  | "HSS" => ∀ id key, f.args = [id,key] → suHome es id key
  | "Pk" => ∀ id pk, f.args = [id,pk] → ∃ key, pk = .pk key ∧ suHome es id key
  | _ => True

def suRev (es : List (HoEvent hoModel)) (tag : String) (x : HoV) :=
  ∃ e ∈ es, ∃ id, hoAFact "Rev" [id,.pair (hoP tag) x] ∈ hoEventActs hoModel e

def suSent (es : List (HoEvent hoModel)) (u key : HoV) :=
  ∃ e ∈ es, hoAFact "SendSUCI" [u,key] ∈ hoEventActs hoModel e

def suBad (es : List (HoEvent hoModel)) (u x : HoV) :=
  x = u ∨ (suUsed es rule_init_HN "sk_HN" x ∧ ¬ suRev es "SK_HN" x)

def suSafe (bad : HoV → Prop) : HoV → Prop
  | .atom c => ¬ bad (.atom c)
  | .pair a b => suSafe bad a ∧ suSafe bad b
  | .enc a _ => suSafe bad a
  | .aenc a k => suSafe bad a ∨ ∃ x, k = .pk x ∧ bad x
  | _ => True

def suView (bad : HoV → Prop) (f : AgFact HoV) : Prop :=
  let a := f.args
  let ok := suSafe bad
  match f.symbol.name with
  | "Out" | "In" | "K" | "CN" | "NG_RAN" | "N2" | "SndS" | "Sec" | "RcvS" => ∀ x ∈ a, ok x
  | "HSS" | "Ltk_sym" | "St_1_TRAN" => ∀ x ∈ hoSelect a [0 + (if f.symbol.name = "Ltk_sym" then 2 else 0), (if f.symbol.name = "St_1_TRAN" then 2 else 0), (if f.symbol.name = "St_1_TRAN" then 3 else 0)], ok x
  | "UE" => ∀ x ∈ hoSelect a [1,2], ok x
  | "PDU_Session" => ∀ x ∈ hoSelect a [0,1,3], ok x
  | "Session_key" => ∀ x ∈ hoSelect a [2], ok x
  | "Intermediate_key" => ∀ x ∈ hoSelect a [3], ok x
  | "St_1_SRAN" | "St_2_SRAN" => ∀ x ∈ hoSelect a [0,2,3], ok x
  | "St_1_UE" | "St_2_UE" | "St_3_UE" | "St_4_UE" | "St_4a_UE" | "St_4b_UE" => ∀ x ∈ hoSelect a [1,8,9,10], ok x
  | "St_5_UE" => ∀ x ∈ hoSelect a [1,3,4,5], ok x
  | "St_1_CN" => ∀ x ∈ hoSelect a [0,3,4,5,7,8], ok x
  | "St_2_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,10,11], ok x
  | "St_3_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,9,11,12], ok x
  | "St_4_CN" | "St_5_CN" | "St_6_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,9,10], ok x
  | "St_6a_CN" | "St_6b_CN" | "St_7_CN" | "St_8_CN" | "St_9_CN" => ∀ x ∈ hoSelect a [0,4,5,6,7,8,10,11], ok x
  | "St_10_CN" => ∀ x ∈ hoSelect a [0,2,3,4,5], ok x
  | "St_2_TRAN" | "St_3_TRAN" => ∀ x ∈ hoSelect a [0,2], ok x
  | "St_4_TRAN" => ∀ x ∈ a, ok x
  | _ => True

def suGuard (bad : HoV → Prop) (r : Rule) (ρ : Var → HoV) :=
  ∀ v, frFact (hoFVar v) ∈ r.prems → ¬ (r = rule_create_UE ∧ v = "SUPI") → ¬ (r = rule_init_HN ∧ v = "sk_HN") → suSafe bad (hoFV ρ v)

def suPrem (bad : HoV → Prop) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.prems, suView bad (agEval hoModel ρ f)
def suConc (bad : HoV → Prop) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.concs, suView bad (agEval hoModel ρ f)

def suSlots (n : String) : List Nat :=
  match n with
  | "HSS" => [0]
  | "Ltk_sym" | "Session_key" => [2]
  | "Intermediate_key" => [3]
  | "UE" => [1,2]
  | "PDU_Session" | "St_1_TRAN" => [0,1,3].filter (fun i => n != "St_1_TRAN" || i != 1) ++ (if n = "St_1_TRAN" then [2] else [])
  | "St_1_SRAN" | "St_2_SRAN" => [0,2,3]
  | "St_1_UE" | "St_2_UE" | "St_3_UE" | "St_4_UE" | "St_4a_UE" | "St_4b_UE" => [1,8,9,10]
  | "St_5_UE" => [1,3,4,5]
  | "St_1_CN" => [0,3,4,5,7,8]
  | "St_2_CN" => [0,4,5,6,7,8,10,11]
  | "St_3_CN" => [0,4,5,6,7,8,9,11,12]
  | "St_4_CN" | "St_5_CN" | "St_6_CN" => [0,4,5,6,7,9,10]
  | "St_6a_CN" | "St_6b_CN" | "St_7_CN" | "St_8_CN" | "St_9_CN" => [0,4,5,6,7,8,10,11]
  | "St_10_CN" => [0,2,3,4,5]
  | "St_2_TRAN" | "St_3_TRAN" => [0,2]
  | _ => []

def suV (bad : HoV → Prop) (f : AgFact HoV) : Prop :=
  ∀ x ∈ (match f.symbol.name with
  | "Out" | "In" | "K" | "CN" | "NG_RAN" | "N2" | "SndS" | "Sec" | "RcvS" | "St_4_TRAN" => f.args
  | n => hoSelect f.args (suSlots n)), suSafe bad x

def suVP (bad : HoV → Prop) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.prems, suV bad (agEval hoModel ρ f)
def suVC (bad : HoV → Prop) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.concs, suV bad (agEval hoModel ρ f)

noncomputable def suOp (f : FunctionSymbol) (vs : List HoV) : HoV :=
  match f,vs with
  | ⟨"adec",2⟩,[.aenc a (.pk k),b] => if k = b then a else .residual (hoQM.fn f (vs.map hoQ))
  | _,_ => hoOp f vs
noncomputable def suModel : Model := ⟨HoV,HoV.atom,suOp⟩
abbrev SuEvent := HoEvent suModel
noncomputable abbrev suEval (ρ : Var → HoV) := agEval suModel ρ
noncomputable abbrev suInst (ρ : Var → HoV) := agInst suModel ρ
def suU (es : List SuEvent) (r : Rule) (v : String) (x : HoV) := ∃ ρ, HoEvent.rule r ρ ∈ es ∧ hoFV ρ v = x
def suO (es : List SuEvent) (x : HoV) := suU es rule_create_UE "SUPI" x
def suH (es : List SuEvent) (id key : HoV) := ∃ ρ, HoEvent.rule rule_init_HN ρ ∈ es ∧ hoFV ρ "HN_ID" = id ∧ hoFV ρ "sk_HN" = key
def suHist2 (es : List SuEvent) (f : AgFact HoV) : Prop :=
  match f.symbol.name with
  | "UE" | "St_1_UE" | "St_2_UE" | "St_3_UE" | "St_4_UE" | "St_4a_UE" | "St_4b_UE" | "St_5_UE" =>
    ∀ x, f.args[0]? = some x → suO es x
  | "PDU_Session" => ∀ x, f.args[2]? = some x → suO es x
  | "HSS" => ∀ id key, f.args = [id,key] → suH es id key
  | "Pk" => ∀ id pk, f.args = [id,pk] → ∃ key, pk = .pk key ∧ suH es id key
  | _ => True
noncomputable abbrev suActs := hoEventActs suModel
def suRevs (es : List SuEvent) (tag : String) (x : HoV) := ∃ e ∈ es, ∃ id, hoAFact "Rev" [id,.pair (hoP tag) x] ∈ suActs e
def suSends (es : List SuEvent) (u key : HoV) := ∃ e ∈ es, hoAFact "SendSUCI" [u,key] ∈ suActs e
def suB (es : List SuEvent) (u x : HoV) := x = u ∨ (suU es rule_init_HN "sk_HN" x ∧ ¬ suRevs es "SK_HN" x)
def suP (bad : HoV → Prop) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.prems, suV bad (suEval ρ f)
def suC (bad : HoV → Prop) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.concs, suV bad (suEval ρ f)
abbrev suEnv : Var → HoV := fun _ => hoP ""

theorem su_use_unique : ∀ (M : Model) [DecidableEq M.V], (∀ {n m : String}, M.const (.fresh n) = M.const (.fresh m) → n = m) → ∀ {st es ns}, HoRun M st es ns → ∀ r q (ρ τ : Var → M.V) v w, HoEvent.rule r ρ ∈ es → HoEvent.rule q τ ∈ es → frFact (hoFVar v) ∈ r.prems → frFact (hoFVar w) ∈ q.prems → ρ ⟨v,.fresh⟩ = τ ⟨w,.fresh⟩ → r = q ∧ ρ = τ ∧ v = w := by
    classical
    intro M _ hinj st es ns hr r q ρ τ v w he hq hv hw hx
    obtain ⟨_,σ,hσ,hρ⟩ := ho_event_valid M hr r ρ he
    obtain ⟨n,hn⟩ := ag_val_fresh M hσ hρ v
    let x := ρ ⟨v,.fresh⟩
    let d := hoFrUse M x
    have hcred := ho_fr_credit M hinj n hr
    have hsum : (es.map d).sum ≤ 1 := by
      change hoFrSpent M (ρ ⟨v,.fresh⟩) es ≤ 1
      rw [hn]
      split at hcred <;> omega
    have hm : ∀ (s : Rule) (ζ : Var → M.V) (y : String), frFact (hoFVar y) ∈ s.prems → ζ ⟨y,.fresh⟩ = x → 0 < d (.rule s ζ) := by
      intro s ζ y hy hyx
      change 0 < hoTokens M true x (agLin (agInst M ζ s.prems))
      apply Multiset.countP_pos.mpr
      refine ⟨agFr x,Multiset.mem_filter.mpr ⟨Multiset.mem_map.mpr ⟨frFact (hoFVar y),hy,congrArg agFr hyx⟩,rfl⟩,?_⟩
      simp [hoCredit,agFr]
    have hEq := ho_event_positive_unique d es (.rule r ρ) (.rule q τ) hsum he hq (hm r ρ v hv rfl) (hm q τ w hw hx.symm)
    obtain ⟨rfl,rfl⟩ := HoEvent.rule.inj hEq
    refine ⟨rfl,rfl,?_⟩
    by_contra hne
    let a := frFact (hoFVar v)
    let c := frFact (hoFVar w)
    have hac : c ≠ a := by
      intro h; apply hne
      have hh : [hoFVar w] = [hoFVar v] := congrArg Fact.args h
      exact (congrArg Var.name (Term.var.inj (List.cons.inj hh).1)).symm
    have hsub : a ::ₘ c ::ₘ 0 ≤ r.prems := by
      rw [← Multiset.cons_erase hv]
      apply Multiset.cons_le_cons
      exact Multiset.singleton_le.mpr ((Multiset.mem_erase_of_ne hac).mpr hw)
    have hupper : d (.rule r ρ) ≤ 1 := by
      have hbound : ∀ (l : List Nat) (y : Nat), y ∈ l → y ≤ l.sum := by
        intro l y
        induction l with
        | nil => simp
        | cons z l ih =>
          intro hh; rcases List.mem_cons.mp hh with rfl | hh
          · simp
          · have := ih hh; simp only [List.sum_cons]; omega
      exact (hbound _ _ (List.mem_map_of_mem he)).trans hsum
    have hlow : 2 ≤ d (.rule r ρ) := by
      change 2 ≤ hoTokens M true x (agLin (agInst M ρ r.prems))
      unfold hoTokens agLin agInst
      refine ho_filtered_double (agEval M ρ) _ _ hsub (f := agFr x) rfl (congrArg agFr hx.symm) rfl ?_
      simp [hoCredit,agFr]
    omega

theorem su_op_q : ∀ f xs, hoQ (suOp f xs) = hoQM.fn f (xs.map hoQ) := by
    intro f xs
    unfold suOp
    split
    · rename_i a k b
      split
      · rename_i h
        subst b
        exact (ho_q_laws (hoQ a) (hoQ k) (hoQM.const (.pub ""))).2.2.1.symm
      · rfl
    · exact ho_op_q _ _

theorem su_safe_ops : ∀ (bad : HoV → Prop), (∀ x, bad x → ∃ n, x = hoF n) → ∀ f xs, (∀ x ∈ xs, suSafe bad x) → suSafe bad (suOp f xs) := by
    intro bad hat f xs hx
    have hsep : ∀ x, suSafe bad x → ¬ bad x := by
      intro x h hb; obtain ⟨n,rfl⟩ := hat x hb; exact h hb
    unfold suOp
    split
    · rename_i a k b
      split
      · rename_i hh
        rcases hx (.aenc a (.pk k)) List.mem_cons_self with hp | ⟨j,hj,hbad⟩
        · exact hp
        · have hkj := HoV.pk.inj hj
          subst j; subst b
          exact False.elim (hsep k (hx k (by simp)) hbad)
      · trivial
    · rename_i hskip
      unfold hoOp
      split
      · exact ⟨hx _ List.mem_cons_self,hx _ (by simp)⟩
      · rename_i a b; exact (hx (.pair a b) List.mem_cons_self).1
      · rename_i a b; exact (hx (.pair a b) List.mem_cons_self).2
      · trivial
      · rename_i a b; exact hx a List.mem_cons_self
      · rename_i a b; exact Or.inl (hx a List.mem_cons_self)
      · trivial
      · rename_i a k b; split
        · exact hx (.enc a k) List.mem_cons_self
        · trivial
      · exact (hskip _ _ _ rfl rfl).elim
      · trivial

theorem su_eval_q : ∀ (ρ : Var → HoV) (t : Term), hoQ (suModel.eval ρ t) = hoQM.eval (fun v => hoQ (ρ v)) t := by
    intro ρ
    refine Term.rec (motive_1 := fun t => hoQ (suModel.eval ρ t) = hoQM.eval (fun v => hoQ (ρ v)) t) (motive_2 := fun ts => (ts.map (fun t => hoQ (suModel.eval ρ t))) = ts.map (hoQM.eval (fun v => hoQ (ρ v)))) ?_ ?_ ?_ ?_ ?_
    · intro c; cases c <;> rfl
    · intro v; rfl
    · intro f ts ih
      refine (congrArg hoQ (Model.eval_app suModel ρ f ts)).trans ((su_op_q f _).trans ?_)
      exact (congrArg (fun (l : List HoQ) => hoQM.fn f l) (List.map_map.trans ih)).trans (Model.eval_app hoQM (fun v => hoQ (ρ v)) f ts).symm
    · rfl
    · intro t ts iht ihs; exact congrArg₂ List.cons iht ihs

theorem su_sound : suModel.Satisfies thy.equations := by
    intro e he ρ
    change Var → HoV at ρ
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · change (if ρ ⟨"x.2",.msg⟩ = ρ ⟨"x.2",.msg⟩ then ρ ⟨"x.1",.msg⟩ else _) = ρ ⟨"x.1",.msg⟩
      simp
    · change (if hoQ (ρ ⟨"x.2",.msg⟩) = hoQ (ρ ⟨"x.2",.msg⟩) then ρ ⟨"x.1",.msg⟩ else _) = ρ ⟨"x.1",.msg⟩
      simp
    · exact congrArg HoV.residual (ho_q_laws (hoQ (ρ ⟨"x.1",.msg⟩)) (hoQ (ρ ⟨"x.2",.msg⟩)) (hoQ (ρ ⟨"x.3",.msg⟩))).2.2.2.2.1
    · exact congrArg HoV.residual (ho_q_laws (hoQ (ρ ⟨"x.1",.msg⟩)) (hoQ (ρ ⟨"x.2",.msg⟩)) (hoQ (ρ ⟨"x.3",.msg⟩))).2.2.2.2.2

theorem su_atom_of_use : ∀ {st es ns}, HoRun suModel st es ns → ∀ r v x, suU es r v x → ∃ n, x = hoF n := by
    intro st es ns hr r v x ⟨ρ,he,hx⟩
    obtain ⟨_,σ,hσ,hρ⟩ := ho_event_valid suModel hr r ρ he
    obtain ⟨n,hn⟩ := ag_val_fresh suModel hσ hρ v
    exact ⟨n,hx.symm.trans hn⟩

theorem su_vsplit : ∀ (bad : HoV → Prop) (ρ : Var → suModel.V) (fs : List Fact), (∀ f ∈ (fs : Multiset Fact), suV bad (suEval ρ f)) ↔ (fs.map (fun f => suV bad (suEval ρ f))).foldr And True := by
    intro b ρ fs
    induction fs with
    | nil => simp
    | cons f fs ih => simpa only [Multiset.mem_coe,List.forall_mem_cons,List.map_cons,List.foldr_cons] using and_congr Iff.rfl ih

theorem su_hsplit : ∀ (es : List SuEvent) (ρ : Var → suModel.V) (fs : List Fact), (∀ f ∈ (fs : Multiset Fact), suHist2 es (suEval ρ f)) ↔ (fs.map (fun f => suHist2 es (suEval ρ f))).foldr And True := by
    intro es ρ fs
    induction fs with
    | nil => simp
    | cons f fs ih => simpa only [Multiset.mem_coe,List.forall_mem_cons,List.map_cons,List.foldr_cons] using and_congr Iff.rfl ih

theorem su_hist_mono : ∀ {es fs : List SuEvent}, (∀ e ∈ es, e ∈ fs) → ∀ f, suHist2 es f → suHist2 fs f := by
    intro es fs hs f hf
    unfold suHist2 at *
    split at hf <;> try split <;> try simp_all
    all_goals first | trivial | (intro x hx; obtain ⟨ρ,h,e⟩ := hf x hx; exact ⟨ρ, hs _ h,e⟩) | (intro i k hk; obtain ⟨ρ,h,h1,h2⟩ := hf i k hk; exact ⟨ρ,hs _ h,h1,h2⟩) | (intro i pk hk; obtain ⟨k,hk',ρ,h,h1,h2⟩ := hf i pk hk; exact ⟨k,hk',ρ,hs _ h,h1,h2⟩)

theorem su_reflect : ∀ {t u : Term}, msOk t → msOk u → t.isGround = true → u.isGround = true → suModel.eval suEnv t = suModel.eval suEnv u → EqE thy.equations thy.sig t u := by
    intro t u ht hu htg hug he
    let σ : Subst := fun _ => wP ""
    let ρ : Var → HoQ := fun _ => hoQ (hoP "")
    have hσ : ∀ v, ∃ h : msOk (σ v), ρ v = Quotient.mk hoSetoid ⟨σ v,h⟩ := fun _ => ⟨(hoConst (.pub "")).2,rfl⟩
    obtain ⟨ht',hqt⟩ := ho_eval_sub ρ σ hσ t ht
    obtain ⟨hu',hqu⟩ := ho_eval_sub ρ σ hσ u hu
    have he' := (su_eval_q suEnv t).symm.trans ((congrArg hoQ he).trans (su_eval_q suEnv u))
    have hh := hqt.symm.trans (he'.trans hqu)
    have heq : EqE thy.equations thy.sig (t.subst σ) (u.subst σ) := Quotient.exact hh
    rwa [ho_ground_subst_id σ t htg, ho_ground_subst_id σ u hug] at heq

theorem su_guard : ∀ {st es ns}, HoRun suModel st es ns → ∀ u, suO es u → ∀ r (ρ : Var → suModel.V), HoEvent.rule r ρ ∈ es → suGuard (suB es u) r ρ := by
    classical
    letI : DecidableEq suModel.V := Classical.decEq _
    intro st es ns hr u hu r ρ he v hv h1 h2
    obtain ⟨σ,hσ,hρ⟩ := (ho_event_valid suModel hr r ρ he).2
    obtain ⟨n,hn⟩ := ag_val_fresh suModel hσ hρ v
    have hn' : hoFV ρ v = hoF n := hn
    rw [hn']
    change ¬ suB es u (hoF n)
    intro hb
    rw [← hn'] at hb
    have hi : ∀ {n m : String}, suModel.const (.fresh n) = suModel.const (.fresh m) → n = m := fun h => Const.fresh.inj (HoV.atom.inj h)
    rcases hb with hb | ⟨hb,_⟩
    · obtain ⟨τ,ht,hte⟩ := hu
      obtain ⟨hrq,_,hvq⟩ := su_use_unique suModel hi hr r rule_create_UE ρ τ v "SUPI" he ht hv (by decide) (hb.trans hte.symm)
      exact h1 ⟨hrq,hvq⟩
    · obtain ⟨τ,ht,hte⟩ := hb
      obtain ⟨hrq,_,hvq⟩ := su_use_unique suModel hi hr r rule_init_HN ρ τ v "sk_HN" he ht hv (by decide) hte.symm
      exact h2 ⟨hrq,hvq⟩

theorem su_md : ∀ (bad : HoV → Prop) (ρ : Var → suModel.V) r, r ∈ MD.MDRules thy.sig → (∀ x, bad x → ∃ n, x = hoF n) → (∃ n, ρ ⟨"x.0",.pub⟩ = hoP n) → suGuard bad r ρ → suP bad r ρ → suC bad r ρ := by
    intro bad ρ r hr hat hpub hg hp
    have hc : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, MD.fn f = r := by
      simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc] using hr
    rcases hc with rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
    · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
      exact hp (wFact "Out" [MD.x 0]) (by decide)
    · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
      exact hp (kFact (MD.x 0)) (by decide)
    · intro f hmem; obtain rfl := Multiset.mem_singleton.mp hmem
      change ∀ x : HoV, x ∈ [hoFV ρ "x.0"] → suSafe bad x
      intro x hx; rw [List.mem_singleton.mp hx]
      exact hg "x.0" (by decide) (fun h => (by decide : MD.fresh.name ≠ rule_create_UE.name) (congrArg Rule.name h.1)) (fun h => (by decide : MD.fresh.name ≠ rule_init_HN.name) (congrArg Rule.name h.1))
    · intro f hmem; obtain rfl := Multiset.mem_singleton.mp hmem
      obtain ⟨n,hn⟩ := hpub
      change ∀ x : HoV, x ∈ [ρ ⟨"x.0",.pub⟩] → suSafe bad x
      rw [hn]
      intro x hx; rw [List.mem_singleton.mp hx]
      intro hb; obtain ⟨m,hm⟩ := hat _ hb
      cases hm
    · intro f hmem
      have he : f = kFact (.app fn (MD.args fn.arity)) := Multiset.mem_singleton.mp hmem
      subst f
      change ∀ x : HoV, x ∈ [suModel.eval ρ (.app fn (MD.args fn.arity))] → suSafe bad x
      intro x hx; rw [List.mem_singleton.mp hx]
      rw [Model.eval_app]
      apply su_safe_ops bad hat
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      have hh : kFact u ∈ (MD.fn fn).prems := Multiset.mem_coe.mpr (List.mem_map_of_mem hu)
      exact hp _ hh _ List.mem_cons_self

theorem su_hist_rule : ∀ (es : List SuEvent) r (ρ : Var → suModel.V), r ∈ thy.protocol → (∀ f ∈ r.prems, suHist2 (es ++ [.rule r ρ]) (suEval ρ f)) → ∀ f ∈ r.concs, suHist2 (es ++ [.rule r ρ]) (suEval ρ f) := by
    intro es r ρ hr hp
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,su_hsplit,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hp ⊢
      all_goals simp (config := {decide := true}) [suHist2,agEval,hoFV] at hp ⊢
      all_goals try solve | tauto
      · have hm : HoEvent.rule rule_init_HN ρ ∈ es ++ [.rule rule_init_HN ρ] := by simp
        constructor
        · intro id key he
          change [hoFV ρ "HN_ID",hoFV ρ "sk_HN"] = [id,key] at he
          simp only [List.cons.injEq, and_true] at he
          exact ⟨ρ,hm,he.1,he.2⟩
        · intro id pk he
          change [hoFV ρ "HN_ID",HoV.pk (hoFV ρ "sk_HN")] = [id,pk] at he
          simp only [List.cons.injEq, and_true] at he
          exact ⟨_,he.2.symm,ρ,hm,he.1,rfl⟩
      · intro x hx
        change suO (es ++ [.rule rule_create_UE ρ]) x
        change some (hoFV ρ "SUPI") = some x at hx
        exact ⟨ρ,by simp,Option.some.inj hx⟩
    all_goals intro f hf; obtain rfl := Multiset.mem_singleton.mp hf; trivial

theorem su_home_unique : ∀ {st es ns}, HoRun suModel st es ns → ∀ id k l, suH es id k → suH es id l → k = l := by
    classical
    letI : DecidableEq suModel.V := Classical.decEq _
    intro st es ns hr id k l ⟨ρ,hρ,hi,hk⟩ ⟨τ,hτ,hj,hl⟩
    have hinj : ∀ {n m : String}, suModel.const (.fresh n) = suModel.const (.fresh m) → n = m := fun h => Const.fresh.inj (HoV.atom.inj h)
    obtain ⟨_,rfl,_⟩ := su_use_unique suModel hinj hr rule_init_HN rule_init_HN ρ τ "HN_ID" "HN_ID" hρ hτ (by decide) (by decide) (hi.trans hj.symm)
    exact hk.symm.trans hl

theorem su_owner_ne_home : ∀ {st es ns}, HoRun suModel st es ns → ∀ x, suO es x → ¬ suU es rule_init_HN "sk_HN" x := by
    classical
    letI : DecidableEq suModel.V := Classical.decEq _
    intro st es ns hr x ⟨ρ,hρ,hx⟩ ⟨τ,hτ,hy⟩
    have hinj : ∀ {n m : String}, suModel.const (.fresh n) = suModel.const (.fresh m) → n = m := fun h => Const.fresh.inj (HoV.atom.inj h)
    obtain ⟨h,_,_⟩ := su_use_unique suModel hinj hr rule_create_UE rule_init_HN ρ τ "SUPI" "sk_HN" hρ hτ (by decide) (by decide) (hx.trans hy.symm)
    exact (by decide : rule_create_UE.name ≠ rule_init_HN.name) (congrArg Rule.name h)

theorem su_fact_reflect : ∀ {f g}, hoGoodFact f → hoGoodFact g → suEval suEnv f = suEval suEnv g → Fact.EqE thy.equations thy.sig f g := by
    intro f g hf hg he
    refine ⟨congrArg AgFact.symbol he,?_⟩
    have hh := congrArg AgFact.args he
    change f.args.map (suModel.eval suEnv) = g.args.map (suModel.eval suEnv) at hh
    have haux : ∀ (xs ys : List Term), (∀ t ∈ xs, t.isGround = true ∧ msOk t) → (∀ t ∈ ys, t.isGround = true ∧ msOk t) → xs.map (suModel.eval suEnv) = ys.map (suModel.eval suEnv) → List.Forall₂ (EqE thy.equations thy.sig) xs ys := by
      intro xs
      induction xs with
      | nil => intro ys; cases ys <;> simp
      | cons x xs ih =>
        intro ys hx hy hm
        cases ys with
        | nil => contradiction
        | cons y ys =>
          have hm' := List.cons.inj hm
          have h1 := hx x (by simp)
          have h2 := hy y (by simp)
          exact .cons (su_reflect h1.2 h2.2 h1.1 h2.1 hm'.1) (ih ys (fun t ht => hx t (by simp [ht])) (fun t ht => hy t (by simp [ht])) hm'.2)
    exact haux _ _ (fun t ht => ⟨hf.1 t ht,hf.2 t ht⟩) (fun t ht => ⟨hg.1 t ht,hg.2 t ht⟩) hh

theorem su_hist_run : ∀ {st es ns}, HoRun suModel st es ns → ∀ f ∈ st, suHist2 es f := by
    intro st es ns h
    induction h with
    | nil => simp
    | fresh n h hn ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact su_hist_mono (fun e he => List.mem_append_left _ he) _ (ih _ hf)
      · obtain rfl := Multiset.mem_singleton.mp hf; trivial
    | @step s es ns r σ ρ rest hr hσ hρ h hs hp ih =>
      intro f hf
      have hm : ∀ e ∈ es, e ∈ es ++ [HoEvent.rule r ρ] := fun e he => List.mem_append_left _ he
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact su_hist_mono hm _ (ih _ (hs ▸ Multiset.mem_add.mpr (.inr hf)))
      · change f ∈ r.concs.map (suEval ρ) at hf
        obtain ⟨g,hg,hgf⟩ := Multiset.mem_map.mp hf
        rw [← hgf]
        exact su_hist_rule es r ρ hr (fun g hg => su_hist_mono hm _ (ih _ (ag_mem_prem hs hp g hg))) g hg

theorem su_events_rule : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, (∃ n, e = HoEvent.fresh n) ∨ ∃ s ps cs r ρ, HoRun suModel s ps cs ∧ (∀ d ∈ ps, d ∈ es) ∧ e = .rule r ρ ∧ r ∈ thy.protocol ∧ ∀ f ∈ r.prems, suEval ρ f ∈ s := by
    intro st es ns h
    induction h with
    | nil => simp
    | step r σ ρ rest hr hv he h hs hp ih =>
      intro e hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases ih e hm with hf | ⟨s,p,c,r',ρ',h1,h2,h3,h4,h5⟩
        · exact .inl hf
        · exact .inr ⟨s,p,c,r',ρ',h1,fun e he => List.mem_append_left _ (h2 e he),h3,h4,h5⟩
      · obtain rfl := List.mem_singleton.mp hm
        exact .inr ⟨_,_,_,r,ρ,h,fun e he => List.mem_append_left _ he,rfl,hr,ag_mem_prem hs hp⟩
    | fresh n h hn ih =>
      intro e hm
      rcases List.mem_append.mp hm with hm | hm
      · rcases ih e hm with hf | ⟨s,p,c,r',ρ',h1,h2,h3,h4,h5⟩
        · exact .inl hf
        · exact .inr ⟨s,p,c,r',ρ',h1,fun e he => List.mem_append_left _ (h2 e he),h3,h4,h5⟩
      · exact .inl ⟨n,List.mem_singleton.mp hm⟩

theorem su_dom_facts : ∀ name (xs : List (Dom thy.sig .msg)), hoGoodFact (wFact name (xs.map Subtype.val)) := by
    intro name xs
    constructor
    · intro t ht
      change t ∈ xs.map Subtype.val at ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact u.2.1.2
    · intro t ht
      change t ∈ xs.map Subtype.val at ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      exact ⟨u.2.2,u.2.1.1⟩

theorem su_guard_n : ∀ bad r ρ, suGuard bad r ρ → ∀ v, frFact (hoFVar v) ∈ r.prems → ¬ (r.name = "create_UE" ∧ v = "SUPI") → ¬ (r.name = "init_HN" ∧ v = "sk_HN") → suSafe bad (hoFV ρ v) := by
    intro bad r ρ hg v hv h1 h2
    exact hg v hv (fun ⟨h,he⟩ => h1 ⟨congrArg Rule.name h,he⟩) (fun ⟨h,he⟩ => h2 ⟨congrArg Rule.name h,he⟩)

theorem su_protocol : ∀ (bad : HoV → Prop) (ρ : Var → HoV) r, r ∈ thy.rules → (∀ s, ¬ bad (.atom (.pub s))) → suGuard bad r ρ → (r = rule_reveal_supi → suSafe bad (hoFV ρ "SUPI")) → (r = rule_reveal_sk_HN → suSafe bad (hoFV ρ "sk_HN")) → (r = rule_ue_rcv_identity_req_suci_snd_rsp → suSafe bad (.aenc (.pair (hoFV ρ "SUPI") (hoFV ρ "R")) (hoMV ρ "pk_HN"))) → suP bad r ρ → suC bad r ρ := by
    intro bad ρ r hr hpub hg hu hk ha hp
    have hg := su_guard_n _ _ _ hg
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
    all_goals try have hsupi := hu rfl
    all_goals try have hsk := hk rfl
    all_goals try have haenc := ha rfl
    all_goals clear hu hk ha
    all_goals try have hc := hg "CN_ID" (by decide) (by decide) (by decide)
    all_goals try have hh := hg "HN_ID" (by decide) (by decide) (by decide)
    all_goals try have hr := hg "RAN_ID" (by decide) (by decide) (by decide)
    all_goals try have hpei := hg "PEI" (by decide) (by decide) (by decide)
    all_goals try have hseaf := hg "K_SEAF" (by decide) (by decide) (by decide)
    all_goals try have hguti := hg "GUTI_5G" (by decide) (by decide) (by decide)
    all_goals try have hpdu := hg "PDU_SESSION_ID" (by decide) (by decide) (by decide)
    all_goals try have hpdut := hg "PDU_SESSION_ID_TRAN" (by decide) (by decide) (by decide)
    all_goals try have hcid := hg "cid_N2" (by decide) (by decide) (by decide)
    all_goals clear hg
    all_goals unfold suP at hp; unfold suC
    all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,su_vsplit,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hp ⊢
    all_goals simp (config := {decide := true}) [suV,suSlots,hoSelect,suEval,agEval,suModel,Model.eval,Model.evalList,suOp,hoOp,List.getElem?_cons_succ,List.forall_mem_cons,suSafe,hpub] at hp ⊢
    all_goals try (simp only [hoFV,hoMV,suSafe] at haenc)
    all_goals try (simp only [hoFV,hoMV] at *)
    all_goals tauto

theorem su_known_rule : ∀ r ∈ thy.protocol, ∀ (ρ : Var → suModel.V) u, (⟨⟨"K",true,1⟩,[u]⟩ : AgFact HoV) ∈ suActs (.rule r ρ) → suEval ρ (kFact (MD.x 0)) ∈ suInst ρ r.prems ∧ ρ ⟨"x.0",.msg⟩ = u ∧ r = MD.inn := by
    intro r hr ρ u h
    change _ ∈ r.acts.map (suEval ρ) at h
    obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp h
    have hn : f.symbol.name = "K" := congrArg (fun g => g.symbol.name) he
    rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> exact False.elim ((by decide : ∀ f ∈ _, f.symbol.name ≠ "K") f hf hn)
    all_goals try (simp only [MD.out,MD.fresh,MD.pub,MD.fn,Multiset.notMem_zero] at hf)
    obtain rfl := Multiset.mem_singleton.mp hf
    exact ⟨Multiset.mem_singleton_self _, (List.cons.inj (congrArg AgFact.args he)).1, rfl⟩

theorem su_secret_source : ∀ r ∈ thy.protocol, ∀ (ρ : Var → suModel.V) u, hoAFact "Secret" [.pair (hoP "SUPI") u] ∈ suActs (.rule r ρ) → r = rule_cn_rcv_ue_context_release_complete ∧ hoFV ρ "SUPI" = u ∧ hoAFact "Honest" [u] ∈ suActs (.rule r ρ) := by
    intro r hr ρ u h
    change _ ∈ r.acts.map (suEval ρ) at h
    obtain ⟨f,hf,hf'⟩ := Multiset.mem_map.mp h
    have hn : f.symbol.name = "Secret" := congrArg (fun x => x.symbol.name) hf'
    rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals try solve | exact False.elim ((by decide : ∀ f ∈ _, f.symbol.name ≠ "Secret") f hf hn)
      all_goals simp only [rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_ue_context_release_complete,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      all_goals repeat' first | (rcases hf with hf | hf; try subst f) | subst f
      all_goals try solve | exact False.elim ((by decide : _ ≠ "Secret") hn)
      all_goals have hh := congrArg AgFact.args hf'
      all_goals have he := HoV.pair.inj (List.cons.inj hh).1
      all_goals try solve | exact False.elim ((by decide : _ ≠ "SUPI") (Const.pub.inj (HoV.atom.inj he.1)))
      have hu : hoFV ρ "SUPI" = u := he.2
      refine ⟨rfl,hu,?_⟩
      rw [← hu]
      change _ ∈ rule_cn_rcv_ue_context_release_complete.acts.map (suEval ρ)
      exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "SUPI"],by decide,rfl⟩
    all_goals try (simp only [MD.out,MD.fresh,MD.pub,MD.fn,Multiset.notMem_zero] at hf)
    all_goals obtain rfl := Multiset.mem_singleton.mp hf; exact False.elim ((by decide : _ ≠ "Secret") hn)

theorem su_pair_dom : ∀ (a b : Dom thy.sig .msg), ∃ d : Dom thy.sig .msg, d.1 = wPair a.1 b.1 := by
    intro a b
    refine ⟨⟨wPair a.1 b.1, ⟨rfl,?_⟩,?_⟩,rfl⟩
    · simp [wPair,wBin,a.2.1.2,b.2.1.2]
    · rw [wPair,wBin,Term.wellSorted_app]
      refine ⟨by simp [thy],rfl,?_⟩
      intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨a.2.1.1,a.2.2⟩
      · exact ⟨b.2.1.1,b.2.2⟩

theorem su_ltk_sources : ∀ r ∈ thy.protocol, ∀ f ∈ r.concs, f.symbol.name = "Ltk_sym" → r = rule_init_UE ∨ r = rule_init_next_handover := by
    intro r hr
    rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals first | (intros; exact .inl rfl) | (intros; exact .inr rfl) | (intro f hf hn; exact False.elim ((by decide : ∀ f ∈ _, f.symbol.name ≠ "Ltk_sym") f hf hn))
    all_goals intro f hf hn; obtain rfl := Multiset.mem_singleton.mp hf; first | (change "K" = "Ltk_sym" at hn; contradiction) | (change "In" = "Ltk_sym" at hn; contradiction)

theorem su_read : ∀ {es : List SuEvent} {tr : List (List Fact)}, es.map suActs = tr.map (fun as : List Fact => suInst suEnv (as : Multiset Fact)) → ∀ {i : Nat} {e : SuEvent} {f : AgFact suModel.V}, es[i]? = some e → f ∈ suActs e → ∃ as g, tr[i]? = some as ∧ g ∈ as ∧ suEval suEnv g = f := by
    intro es tr he i e f hi hf
    have hh := congrArg (fun xs : List (Multiset (AgFact suModel.V)) => xs[i]?) he
    change (es.map suActs)[i]? = (tr.map (fun as : List Fact => suInst suEnv (as : Multiset Fact)))[i]? at hh
    simp only [List.getElem?_map,hi,Option.map_some] at hh
    cases ht : tr[i]? with
    | none => simp [ht] at hh
    | some as =>
      rw [ht,Option.map_some,Option.some.injEq] at hh
      rw [hh] at hf
      change f ∈ (as : Multiset Fact).map (suEval suEnv) at hf
      obtain ⟨g,hg,hge⟩ := Multiset.mem_map.mp hf
      exact ⟨as,g,rfl,Multiset.mem_coe.mp hg,hge⟩

def suLtkF := (⟨⟨"Ltk_sym",true,3⟩,[hoFVar "SUPI",hoFVar "CN_ID",wPair (wP "K_SEAF") (hoFVar "K_SEAF")]⟩ : Fact)
def suHssF := (⟨⟨"HSS",true,2⟩,[hoFVar "HN_ID",hoFVar "sk_HN"]⟩ : Fact)
def suPkF := (⟨⟨"Pk",true,2⟩,[hoFVar "HN_ID",hoMVar "pk_HN"]⟩ : Fact)
def suUE4F := wFact "St_4_UE" [hoFVar "SUPI",hoFVar "GUTI_5G",hoFVar "K_SEAF_initial",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB_star",hoMVar "NH",hoMVar "NCC",hoFVar "TRAN_ID",hoFVar "CN_ID",hoFVar "HN_ID"]
def suReleaseF := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID_SRAN",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "SRAN_ID"]
def suNo (es : List SuEvent) (u : HoV) := ¬ suRevs es "SUPI" u ∧ ∀ k, suSends es u k → ¬ suRevs es "SK_HN" k
abbrev suHasPrem (ρ : Var → suModel.V) (r : Rule) (st : Multiset (AgFact suModel.V)) := ∀ f ∈ r.prems, suEval ρ f ∈ st

theorem su_abstract_at : ∀ {es : List SuEvent} {tr : List (List Fact)}, es.map suActs = tr.map (fun as : List Fact => suInst suEnv (as : Multiset Fact)) → ∀ i f, agAt tr i f → ∃ e, es[i]? = some e ∧ suEval suEnv f ∈ suActs e := by
    intro es tr he i f ⟨as,hi,g,hg,hfg⟩
    have hh := congrArg (fun xs : List (Multiset (AgFact suModel.V)) => xs[i]?) he
    change (es.map suActs)[i]? = (tr.map (fun as : List Fact => suInst suEnv (as : Multiset Fact)))[i]? at hh
    simp only [List.getElem?_map,hi,Option.map_some] at hh
    cases ht : es[i]? with
    | none => simp [ht] at hh
    | some e =>
      rw [ht,Option.map_some,Option.some.injEq] at hh
      refine ⟨e,rfl,?_⟩
      have heq : suEval suEnv f = suEval suEnv g := agEval_eq suModel su_sound suEnv hfg
      rw [hh,heq]
      exact Multiset.mem_map.mpr ⟨g,Multiset.mem_coe.mpr hg,rfl⟩

theorem su_ltk_owner : ∀ {st es ns}, HoRun suModel st es ns → ∀ f ∈ st, f.symbol.name = "Ltk_sym" → ∀ u, f.args[0]? = some u → suO es u := by
    intro st es ns h
    induction h with
    | nil => simp
    | fresh n h hn ih =>
      intro f hf hname u hu
      rcases Multiset.mem_add.mp hf with hf | hf
      · obtain ⟨ρ,he,hρ⟩ := ih f hf hname u hu
        exact ⟨ρ,List.mem_append_left _ he,hρ⟩
      · obtain rfl := Multiset.mem_singleton.mp hf
        change "Fr" = "Ltk_sym" at hname; contradiction
    | @step s es ns r σ ρ rest hr hσ hρ h hs hp ih =>
      intro f hf hname u hu
      rcases Multiset.mem_add.mp hf with hf | hf
      · obtain ⟨ζ,he,hζ⟩ := ih f (hs ▸ Multiset.mem_add.mpr (.inr hf)) hname u hu
        exact ⟨ζ,List.mem_append_left _ he,hζ⟩
      · change f ∈ r.concs.map (suEval ρ) at hf
        obtain ⟨g,hg,hgf⟩ := Multiset.mem_map.mp hf
        rw [← hgf] at hname hu
        have hgn : g.symbol.name = "Ltk_sym" := hname
        rcases su_ltk_sources r hr g hg hgn with rfl | rfl
        all_goals
          have hgu : g = ⟨⟨"Ltk_sym",true,3⟩,[hoFVar "SUPI",hoFVar "CN_ID",wPair (wP "K_SEAF") (hoFVar "K_SEAF")]⟩ := by
            simp only [rule_init_UE,rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
            rcases hg with h|h|h|h|h|h|h|h <;> subst g <;> first | rfl | contradiction
          subst g
          have hmem := ag_mem_prem hs hp (⟨⟨"UE",true,3⟩,[hoFVar "SUPI",hoFVar "PEI",hoFVar "CN_ID"]⟩ : Fact) (by decide)
          have hh := su_hist_run h _ hmem
          change ∀ x, some (hoFV ρ "SUPI") = some x → suO es x at hh
          obtain ⟨ζ,he,hζ⟩ := hh u hu
          exact ⟨ζ,List.mem_append_left _ he,hζ⟩

theorem su_supi_out : ∀ {st ps ns sf es nf} (ρ : Var → suModel.V) u, HoRun suModel st ps ns → HoRun suModel sf es nf → (∀ e ∈ ps, e ∈ es) → HoEvent.rule rule_reveal_supi ρ ∈ es → suNo es u → suHasPrem ρ rule_reveal_supi st → suSafe (suB es u) (hoFV ρ "SUPI") := by
    intro st ps ns sf es nf ρ u hp hr hm he hno hprem
    obtain ⟨σ,hσ,hρ⟩ := (ho_event_valid suModel hr _ _ he).2
    obtain ⟨n,hn⟩ := ag_val_fresh suModel hσ hρ "SUPI"
    change hoFV ρ "SUPI" = hoF n at hn
    rw [hn]; change ¬ suB es u (hoF n)
    intro hb; rw [← hn] at hb
    have ha : hoAFact "Rev" [hoFV ρ "SUPI",.pair (hoP "SUPI") (hoFV ρ "SUPI")] ∈ suActs (.rule rule_reveal_supi ρ) := by
      change _ ∈ rule_reveal_supi.acts.map (suEval ρ)
      exact Multiset.mem_map.mpr ⟨wFact "Rev" [hoFVar "SUPI",wPair (wP "SUPI") (hoFVar "SUPI")],by decide,rfl⟩
    rcases hb with hb | ⟨hb,_⟩
    · exact hno.1 ⟨_,he,_,hb ▸ ha⟩
    · obtain ⟨τ,hτ,ht⟩ := su_ltk_owner hp _ (hprem suLtkF (by decide)) rfl (hoFV ρ "SUPI") rfl
      exact su_owner_ne_home hr _ ⟨τ,hm _ hτ,ht⟩ hb

theorem su_sk_out : ∀ {st es ns} (ρ : Var → suModel.V) u, HoRun suModel st es ns → suO es u → HoEvent.rule rule_reveal_sk_HN ρ ∈ es → suSafe (suB es u) (hoFV ρ "sk_HN") := by
    intro st es ns ρ u hr hu he
    obtain ⟨σ,hσ,hρ⟩ := (ho_event_valid suModel hr _ _ he).2
    obtain ⟨n,hn⟩ := ag_val_fresh suModel hσ hρ "sk_HN"
    change hoFV ρ "sk_HN" = hoF n at hn
    rw [hn]; change ¬ suB es u (hoF n)
    intro hb; rw [← hn] at hb
    have ha : hoAFact "Rev" [hoFV ρ "HN_ID",.pair (hoP "SK_HN") (hoFV ρ "sk_HN")] ∈ suActs (.rule rule_reveal_sk_HN ρ) := by
      change _ ∈ rule_reveal_sk_HN.acts.map (suEval ρ)
      exact Multiset.mem_map.mpr ⟨wFact "Rev" [hoFVar "HN_ID",wPair (wP "SK_HN") (hoFVar "sk_HN")],by decide,rfl⟩
    rcases hb with hb | ⟨_,hbad⟩
    · rcases su_events_rule hr _ he with ⟨m,hm⟩ | ⟨sp,ps,cs,r,ζ,hp,hsub,heq,_,hpre⟩
      · cases hm
      · obtain ⟨rfl,rfl⟩ := HoEvent.rule.inj heq
        have hh := su_hist_run hp _ (hpre suHssF (by decide))
        change ∀ id key : HoV, [hoFV ρ "HN_ID",hoFV ρ "sk_HN"] = [id,key] → suH ps id key at hh
        obtain ⟨τ,ht,_,hk⟩ := hh _ _ rfl
        exact su_owner_ne_home hr u hu ⟨τ,hsub _ ht,hk.trans hb⟩
    · exact hbad ⟨_,he,_,ha⟩

theorem su_suci_safe : ∀ {st ps ns sf es nf} (ρ : Var → suModel.V) u, HoRun suModel st ps ns → HoRun suModel sf es nf → (∀ e ∈ ps, e ∈ es) → HoEvent.rule rule_ue_rcv_identity_req_suci_snd_rsp ρ ∈ es → suNo es u → suHasPrem ρ rule_ue_rcv_identity_req_suci_snd_rsp st → suGuard (suB es u) rule_ue_rcv_identity_req_suci_snd_rsp ρ → suSafe (suB es u) (.aenc (.pair (hoFV ρ "SUPI") (hoFV ρ "R")) (hoMV ρ "pk_HN")) := by
    classical
    intro st ps ns sf es nf ρ u hp hr hm he hno hprem hg
    change (suSafe (suB es u) (hoFV ρ "SUPI") ∧ suSafe (suB es u) (hoFV ρ "R")) ∨ _
    by_cases hu : hoFV ρ "SUPI" = u
    · right
      have hh := su_hist_run hp _ (hprem suHssF (by decide))
      have hk := su_hist_run hp _ (hprem suPkF (by decide))
      change ∀ id key : HoV, [hoFV ρ "HN_ID",hoFV ρ "sk_HN"] = [id,key] → suH ps id key at hh
      change ∀ id key : HoV, [hoFV ρ "HN_ID",hoMV ρ "pk_HN"] = [id,key] → ∃ sk, key = .pk sk ∧ suH ps id sk at hk
      obtain ⟨k,hpk,hkh⟩ := hk _ _ rfl
      have hsh := hh _ _ rfl
      have hsame := su_home_unique hp _ _ _ hkh hsh
      subst k
      refine ⟨_,hpk,Or.inr ⟨?_,?_⟩⟩
      · obtain ⟨τ,hτ,_,ht⟩ := hsh
        exact ⟨τ,hm _ hτ,ht⟩
      · apply hno.2
        refine ⟨_,he,?_⟩
        rw [← hu]
        change _ ∈ rule_ue_rcv_identity_req_suci_snd_rsp.acts.map (suEval ρ)
        exact Multiset.mem_map.mpr ⟨wFact "SendSUCI" [hoFVar "SUPI",hoFVar "sk_HN"],by decide,rfl⟩
    · left
      refine ⟨?_,su_guard_n _ _ _ hg "R" (by decide) (by decide) (by decide)⟩
      obtain ⟨σ,hσ,hρ⟩ := (ho_event_valid suModel hr _ _ he).2
      obtain ⟨n,hn⟩ := ag_val_fresh suModel hσ hρ "SUPI"
      change hoFV ρ "SUPI" = hoF n at hn
      rw [hn]; change ¬ suB es u (hoF n)
      intro hb; rw [← hn] at hb
      rcases hb with hb | ⟨hb,_⟩
      · exact hu hb
      · have hh := su_hist_run hp _ (hprem suUE4F (by decide))
        change ∀ x : HoV, some (hoFV ρ "SUPI") = some x → suO ps x at hh
        obtain ⟨τ,hτ,ht⟩ := hh _ rfl
        exact su_owner_ne_home hr _ ⟨τ,hm _ hτ,ht⟩ hb

theorem su_read_good : ∀ {s tr ns}, Run thy.equations thy.sig thy.protocol s tr ns → ∀ {es : List SuEvent}, es.map suActs = tr.map (fun as : List Fact => suInst suEnv (as : Multiset Fact)) → ∀ {i e f}, es[i]? = some e → hoGoodFact f → suEval suEnv f ∈ suActs e → agAt tr i f := by
    intro s tr ns hr es ht i e f hi hf ha
    obtain ⟨as,g,has,hg,hge⟩ := su_read ht hi ha
    exact ⟨as,has,g,hg,su_fact_reflect hf (ho_run_well_acts hr _ (List.mem_of_getElem? has) _ hg) hge.symm⟩

theorem su_secret_owner : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, ∀ u, hoAFact "Secret" [.pair (hoP "SUPI") u] ∈ suActs e → suO es u ∧ hoAFact "Honest" [u] ∈ suActs e := by
    intro st es ns hr e he u ha
    rcases su_events_rule hr e he with ⟨n,rfl⟩ | ⟨s,ps,cs,r,ρ,hp,hm,rfl,hr',hpr⟩
    · exact False.elim (Multiset.notMem_zero _ ha)
    · obtain ⟨rfl,hu,hh⟩ := su_secret_source r hr' ρ u ha
      have hf := su_hist_run hp _ (hpr suReleaseF (by decide))
      change ∀ x : HoV, some (hoFV ρ "SUPI") = some x → suO ps x at hf
      obtain ⟨τ,hτ,hτ'⟩ := hf u (congrArg some hu)
      exact ⟨⟨τ,hm _ hτ,hτ'⟩,hh⟩

theorem su_run_safe : ∀ {st ps ns sf es nf}, HoRun suModel st ps ns → HoRun suModel sf es nf → (∀ e ∈ ps, e ∈ es) → ∀ u, suO es u → suNo es u → ∀ f ∈ st, suV (suB es u) f := by
    intro st ps ns sf es nf hp hr hm u hu hn
    have hat : ∀ x, suB es u x → ∃ n, x = hoF n := by
      intro x h
      rcases h with h | ⟨h,_⟩
      · subst x; exact su_atom_of_use hr _ _ _ hu
      · exact su_atom_of_use hr _ _ _ h
    have hpub : ∀ s, ¬ suB es u (.atom (.pub s)) := by
      intro s h; obtain ⟨n,h⟩ := hat _ h; cases h
    induction hp with
    | nil => simp
    | fresh n hp hns ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact ih (fun e he => hm e (List.mem_append_left _ he)) f hf
      · obtain rfl := Multiset.mem_singleton.mp hf
        exact (fun x hx => False.elim (List.not_mem_nil hx))
    | @step s ps ns r σ ρ rest hp hσ hρ h hs hpers ih =>
      intro f hf
      have hm' : ∀ e ∈ ps, e ∈ es := fun e he => hm e (List.mem_append_left _ he)
      have he : HoEvent.rule r ρ ∈ es := hm _ (by simp)
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact ih hm' f (hs ▸ Multiset.mem_add.mpr (.inr hf))
      · change f ∈ r.concs.map (suEval ρ) at hf
        obtain ⟨g,hg,hgf⟩ := Multiset.mem_map.mp hf
        rw [← hgf]
        have hg' := su_guard hr u hu r ρ he
        have hpr : suHasPrem ρ r s := ag_mem_prem hs hpers
        have hps : suP (suB es u) r ρ := fun f hf => ih hm' _ (hpr f hf)
        have hcc : suC (suB es u) r ρ := by
          rcases hp with hp | hp
          · apply su_protocol _ _ _ hp hpub hg' _ _ _ hps
            · intro heq; subst r; exact su_supi_out ρ u h hr hm' he hn hpr
            · intro heq; subst r; exact su_sk_out ρ u hr hu he
            · intro heq; subst r; exact su_suci_safe ρ u h hr hm' he hn hpr hg'
          · apply su_md _ _ _ hp hat _ hg' hps
            obtain ⟨n,hn⟩ := agPub_of_val hσ ⟨"x.0",.pub⟩ rfl
            exact ⟨n,(hρ _).trans (congrArg (suModel.eval ρ) hn)⟩
        exact hcc g hg

theorem su_no_known : ∀ {st es ns}, HoRun suModel st es ns → ∀ u, suO es u → suNo es u → ∀ e ∈ es, (⟨⟨"K",true,1⟩,[u]⟩ : AgFact HoV) ∉ suActs e := by
    intro st es ns hr u hu hn e he hk
    rcases su_events_rule hr e he with ⟨n,rfl⟩ | ⟨s,ps,cs,r,ρ,hp,hm,rfl,hr',hpr⟩
    · exact Multiset.notMem_zero _ hk
    · obtain ⟨_,hv,rfl⟩ := su_known_rule r hr' ρ u hk
      have hs := su_run_safe hp hr hm u hu hn _ (hpr (kFact (MD.x 0)) (by decide))
      change ∀ x : HoV, x ∈ [ρ ⟨"x.0",.msg⟩] → suSafe (suB es u) x at hs
      have hsafe := hs u (hv ▸ List.mem_cons_self)
      obtain ⟨n,hun⟩ := su_atom_of_use hr _ _ _ hu
      have hb : suB es u u := .inl rfl
      rw [hun] at hb hsafe
      exact hsafe hb

theorem su_dom_good_pair : ∀ name tag (u : Dom thy.sig .msg) (l : List (Dom thy.sig .msg)), hoGoodFact (wFact name (l.map Subtype.val ++ [wPair (wP tag) u.1])) := by
    intro name tag u l
    obtain ⟨p,hp⟩ := su_pair_dom (wDom (wP tag)) u
    change p.1 = wPair (wP tag) u.1 at hp
    have hh := su_dom_facts name (l ++ [p])
    rw [List.map_append,List.map_cons,List.map_nil,hp] at hh
    exact hh

theorem su_idx : ∀ {n} (tr : Trace n), thy.Traces tr → ∃ (s : List Fact) (l : List (List Fact)) (ns : List Term), ∃ h : l.length = n, Run thy.equations thy.sig thy.protocol s l ns ∧ h ▸ Trace.ofLists l = tr := by
    intro n tr htr
    obtain ⟨s,l,ns,hr,hl⟩ := (Theory.traces_iff_run _ _).mp htr
    have hlen : l.length = n := by simpa using (congrArg List.length hl).symm
    refine ⟨s,l,ns,hlen,hr,?_⟩
    cases hlen
    apply Vector.toList_inj.mp
    exact hl.symm

theorem su_good_dom : ∀ {f t}, hoGoodFact f → t ∈ f.args → ∃ u : Dom thy.sig .msg, u.1 = t := by
    intro f t hf ht
    have hw := hf.2 t ht
    exact ⟨⟨t,⟨hw.2,hf.1 t ht⟩,hw.1⟩,rfl⟩

def suTagF (name tag : String) (xs : List Term) (t : Term) := wFact name (xs ++ [wPair (wP tag) t])
def suConcrete : Prop := ∀ {st tr ns}, Run thy.equations thy.sig thy.protocol st tr ns → ∀ (s : Dom thy.sig .msg) (i : Nat), agAt tr i (suTagF "Secret" "SUPI" [] s.1) → ((¬ ∃ j, agAt tr j (kFact s.1)) ∨ (∃ (X : Dom thy.sig .msg) (j : Nat), agAt tr j (suTagF "Rev" "SUPI" [X.1] s.1) ∧ agAt tr i (wFact "Honest" [X.1]))) ∨ (∃ (p : Dom thy.sig .msg) (j : Nat), agAt tr j (wFact "SendSUCI" [s.1,p.1]) ∧ ∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (suTagF "Rev" "SK_HN" [X.1] p.1))
def suVal (θ : Valuation thy.sig) (s : Dom thy.sig .msg) (i : Dom thy.sig .temp) := (θ.upd ⟨"s",.msg⟩ s).upd ⟨"i",.temp⟩ i

theorem su_read_binary : ∀ {g : Fact} {name : String} {x y : HoV}, suEval suEnv g = hoAFact name [x,y] → ∃ t u, g = wFact name [t,u] ∧ suModel.eval suEnv t = x ∧ suModel.eval suEnv u = y := by
    intro g name x y h
    obtain ⟨s,args⟩ := g
    have hs := congrArg AgFact.symbol h
    have ha := congrArg AgFact.args h
    change s = ⟨name,false,2⟩ at hs
    change args.map (suModel.eval suEnv) = [x,y] at ha
    cases args with
    | nil => contradiction
    | cons a ts =>
      have hh := List.cons.inj ha
      cases ts with
      | nil => have hz : ([] : List HoV) = [y] := hh.2; cases hz
      | cons b bs =>
        have hh' := List.cons.inj hh.2
        cases bs with
        | nil => exact ⟨a,b,by cases hs; rfl,hh.1,hh'.1⟩
        | cons c cs => have hz : suModel.eval suEnv c :: cs.map (suModel.eval suEnv) = [] := hh'.2; cases hz

theorem su_read_suci : ∀ {st tr ns} {es : List SuEvent}, Run thy.equations thy.sig thy.protocol st tr ns → es.map suActs = tr.map (fun as : List Fact => suInst suEnv (as : Multiset Fact)) → ∀ (s : Dom thy.sig .msg) k, suSends es (suModel.eval suEnv s.1) k → ∃ (p : Dom thy.sig .msg) (j : Nat), agAt tr j (wFact "SendSUCI" [s.1,p.1]) ∧ suModel.eval suEnv p.1 = k := by
    intro st tr ns es hr ht s k ⟨e,he,hact⟩
    obtain ⟨j,hj⟩ := List.getElem?_of_mem he
    obtain ⟨as,g,has,hg,hge⟩ := su_read ht hj hact
    obtain ⟨u,t,rfl,hu,hk⟩ := su_read_binary hge
    obtain ⟨p,hp⟩ := su_good_dom (ho_run_well_acts hr _ (List.mem_of_getElem? has) _ hg) (show t ∈ (wFact "SendSUCI" [u,t]).args from List.mem_cons_of_mem _ List.mem_cons_self)
    refine ⟨p,j,?_,by rwa [hp]⟩
    apply su_read_good hr ht hj (su_dom_facts "SendSUCI" [s,p])
    change hoAFact "SendSUCI" [suModel.eval suEnv s.1,suModel.eval suEnv p.1] ∈ suActs e
    rwa [hp,hk]

theorem su_rev_self : ∀ {st es ns}, HoRun suModel st es ns → ∀ u, suRevs es "SUPI" u → ∃ e ∈ es, hoAFact "Rev" [u,.pair (hoP "SUPI") u] ∈ suActs e := by
    intro st es ns hr u ⟨e,he,id,hrev⟩
    rcases su_events_rule hr e he with ⟨n,rfl⟩ | ⟨s,ps,cs,r,ρ,hp,hm,rfl,hpr,_⟩
    · exact False.elim (Multiset.notMem_zero _ hrev)
    change _ ∈ r.acts.map (suEval ρ) at hrev
    obtain ⟨f,hf,hf'⟩ := Multiset.mem_map.mp hrev
    have hn : f.symbol.name = "Rev" := congrArg (fun x => x.symbol.name) hf'
    rcases Theory.mem_allRules.mp hpr with hpr | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hpr
      rcases hpr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals try solve | exact False.elim ((by decide : ∀ f ∈ _, f.symbol.name ≠ "Rev") f hf hn)
      all_goals simp only [rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      all_goals repeat' first | (rcases hf with hf | hf; try subst f) | subst f
      all_goals try solve | exact False.elim ((by decide : _ ≠ "Rev") hn)
      all_goals have hh := (List.cons.inj (List.cons.inj (congrArg AgFact.args hf')).2).1
      all_goals try solve | (have hbad := HoV.pair.inj hh; exact False.elim ((by decide : _ ≠ "SUPI") (Const.pub.inj (HoV.atom.inj hbad.1)))) | (change HoV.atom _ = HoV.pair _ _ at hh; cases hh)
      all_goals have hu : hoFV ρ "SUPI" = u := (HoV.pair.inj hh).2
      all_goals refine ⟨_,he,?_⟩
      all_goals rw [← hu]
      all_goals change _ ∈ rule_reveal_supi.acts.map (suEval ρ)
      all_goals exact Multiset.mem_map.mpr ⟨wFact "Rev" [hoFVar "SUPI",wPair (wP "SUPI") (hoFVar "SUPI")],by decide,rfl⟩
    all_goals try (simp only [MD.out,MD.fresh,MD.pub,MD.fn,Multiset.notMem_zero] at hf)
    all_goals obtain rfl := Multiset.mem_singleton.mp hf; exact False.elim ((by decide : _ ≠ "Rev") hn)

theorem su_rev_concrete : ∀ {st tr ns} {es : List SuEvent}, Run thy.equations thy.sig thy.protocol st tr ns → es.map suActs = tr.map (fun as : List Fact => suInst suEnv (as : Multiset Fact)) → ∀ tag (s : Dom thy.sig .msg) x j e, es[j]? = some e → hoAFact "Rev" [x,.pair (hoP tag) (suModel.eval suEnv s.1)] ∈ suActs e → ∃ X : Dom thy.sig .msg, suModel.eval suEnv X.1 = x ∧ agAt tr j (suTagF "Rev" tag [X.1] s.1) := by
    intro st tr ns es hr ht tag s x j e hj hrev
    obtain ⟨as,g,has,hg,hge⟩ := su_read ht hj hrev
    obtain ⟨t,d,rfl,hx,hd⟩ := su_read_binary hge
    obtain ⟨X,hX⟩ := su_good_dom (ho_run_well_acts hr _ (List.mem_of_getElem? has) _ hg) (show t ∈ (wFact "Rev" [t,d]).args from List.mem_cons_self)
    refine ⟨X,by rwa [hX],?_⟩
    apply su_read_good hr ht hj (su_dom_good_pair "Rev" tag s [X])
    change hoAFact "Rev" [suModel.eval suEnv X.1,.pair (hoP tag) (suModel.eval suEnv s.1)] ∈ suActs e
    rwa [hX,hx]

theorem su_concrete : suConcrete := by
    classical
    intro st tr ns hr s i hsec
    obtain ⟨cs,es,_,he,ht⟩ := ho_record_run suModel su_sound suEnv hr
    obtain ⟨e,hi,ha⟩ := su_abstract_at ht i _ hsec
    let u := suModel.eval suEnv s.1
    have ha' : hoAFact "Secret" [.pair (hoP "SUPI") u] ∈ suActs e := ha
    obtain ⟨hu,hh⟩ := su_secret_owner he e (List.mem_of_getElem? hi) u ha'
    by_cases hrev : suRevs es "SUPI" u
    · obtain ⟨e',hm,hself⟩ := su_rev_self he u hrev
      obtain ⟨j,hj⟩ := List.getElem?_of_mem hm
      obtain ⟨X,hX,hj'⟩ := su_rev_concrete hr ht "SUPI" s u j e' hj hself
      refine .inl (.inr ⟨X,j,hj',?_⟩)
      apply su_read_good hr ht hi (su_dom_facts "Honest" [X])
      change hoAFact "Honest" [suModel.eval suEnv X.1] ∈ suActs e
      rwa [hX]
    by_cases hs : ∃ k, suSends es u k ∧ suRevs es "SK_HN" k
    · obtain ⟨k,hs,hsk⟩ := hs
      obtain ⟨p,j,hj,hp⟩ := su_read_suci hr ht s k hs
      obtain ⟨e',hmem,x,hrev'⟩ := hsk
      obtain ⟨l,hl⟩ := List.getElem?_of_mem hmem
      obtain ⟨X,_,hl'⟩ := su_rev_concrete hr ht "SK_HN" p x l e' hl (hp.symm ▸ hrev')
      exact .inr ⟨p,j,hj,X,l,hl'⟩
    · refine .inl (.inl ?_)
      rintro ⟨j,hj⟩
      obtain ⟨e',hj',hk⟩ := su_abstract_at ht j _ hj
      have hno : suNo es u := ⟨hrev,fun k hk hl => hs ⟨k,hk,hl⟩⟩
      exact su_no_known he u hu hno e' (List.mem_of_getElem? hj') hk

theorem su_formula : suConcrete → thy.AllTraces lemma_secret_supi := by
    intro hc n tr htr had θ
    obtain ⟨st,trl,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).mp htr
    have hlen := congrArg List.length ht
    simp at hlen
    subst n
    have htv : tr = Trace.ofLists trl := Vector.toList_inj.mp (ht.trans (Trace.ofLists_toList _).symm)
    subst tr
    simp only [lemma_secret_supi,Formula.sat]
    intro s i ha
    let v := suVal θ s i
    change wxSat trl (suTagF "Secret" "SUPI" [] (hoMVar "s")) "i" v at ha
    obtain ⟨ix,hit,hi⟩ := (Formula.sat_act _ _ _ _ _ _).mp ha
    have hi' : agAt trl ix (suTagF "Secret" "SUPI" [] s.1) := hi
    rcases hc hr s ix hi' with (hno | ⟨X,j,hj,hh⟩) | ⟨p,j,hj,X,k,hk⟩
    · left; left
      rintro ⟨j,hj⟩
      change wxSat trl (kFact (hoMVar "s")) "j" (v.upd ⟨"j",.temp⟩ j) at hj
      obtain ⟨jx,_,hj'⟩ := (Formula.sat_act _ _ _ _ _ _).mp hj
      exact hno ⟨jx,hj'⟩
    · left; right
      refine ⟨X,wTime j,?_,?_⟩
      · change wxSat trl (suTagF "Rev" "SUPI" [hoMVar "X"] (hoMVar "s")) "j" ((v.upd ⟨"X",.msg⟩ X).upd ⟨"j",.temp⟩ (wTime j))
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨j,rfl,hj⟩
      · change wxSat trl (wFact "Honest" [hoMVar "X"]) "i" ((v.upd ⟨"X",.msg⟩ X).upd ⟨"j",.temp⟩ (wTime j))
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨ix,hit,hh⟩
    · right
      let v' := (v.upd ⟨"p",.msg⟩ p).upd ⟨"j",.temp⟩ (wTime j)
      refine ⟨p,wTime j,?_,X,wTime k,?_⟩
      · change wxSat trl (wFact "SendSUCI" [hoMVar "s",hoMVar "p"]) "j" v'
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨j,rfl,hj⟩
      · change wxSat trl (suTagF "Rev" "SK_HN" [hoMVar "X"] (hoMVar "p")) "k" ((v'.upd ⟨"X",.msg⟩ X).upd ⟨"k",.temp⟩ (wTime k))
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨k,rfl,hk⟩

def seBoot (es : List SuEvent) (c x : HoV) : Prop :=
  ∃ r, ∃ ρ : Var → suModel.V, (r = rule_init_UE ∨ r = rule_init_next_handover) ∧ HoEvent.rule r ρ ∈ es ∧ hoFV ρ "CN_ID" = c ∧ hoFV ρ "K_SEAF" = x

def seSlots (n : String) : List Nat :=
  match n with
  | "Ltk_sym" | "HSS" => [0,1]
  | "UE" => [0,1,2]
  | "PDU_Session" => [0,1,2,3]
  | "St_1_UE" | "St_2_UE" | "St_3_UE" | "St_4_UE" | "St_4a_UE" | "St_4b_UE" | "St_5_UE" => 0 :: suSlots n
  | _ => suSlots n

def seV (bad : HoV → Prop) (f : AgFact HoV) : Prop :=
  ∀ x ∈ (match f.symbol.name with
  | "Out" | "In" | "K" | "CN" | "NG_RAN" | "N2" | "SndS" | "Sec" | "RcvS" | "St_4_TRAN" => f.args
  | n => hoSelect f.args (seSlots n)), suSafe bad x

def seP (bad : HoV → Prop) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.prems, seV bad (suEval ρ f)
def seC (bad : HoV → Prop) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.concs, seV bad (suEval ρ f)

def seGuard (bad : HoV → Prop) (r : Rule) (ρ : Var → HoV) : Prop :=
  ∀ v, frFact (hoFVar v) ∈ r.prems → ¬ ((r.name = "init_UE" ∨ r.name = "init_next_handover") ∧ v = "K_SEAF") → suSafe bad (hoFV ρ v)

def seCNNames : List String := ["St_1_CN","St_2_CN","St_3_CN","St_4_CN","St_5_CN","St_6_CN","St_6a_CN","St_6b_CN","St_7_CN","St_8_CN","St_9_CN"]

def seData (f : AgFact HoV) : List HoV :=
  if f.symbol.name = "Ltk_sym" then
    match f.args with | [_,c,.pair _ x] => [c,x] | _ => []
  else if f.symbol.name ∈ seCNNames then f.args.take 2 else []

def seHist (es : List SuEvent) (f : AgFact HoV) : Prop := ∀ c x, seData f = [c,x] → seBoot es c x

def seRelease := rule_cn_rcv_ue_context_release_complete

def seConcrete : Prop := ∀ {st tr ns}, Run thy.equations thy.sig thy.protocol st tr ns → ∀ (p : Dom thy.sig .msg) (i : Nat), agAt tr i (suTagF "Secret" "K_SEAF" [] p.1) → (¬ ∃ j, agAt tr j (kFact p.1)) ∨ (∃ (X : Dom thy.sig .msg) (j : Nat), agAt tr j (suTagF "Rev" "K_SEAF" [X.1] p.1) ∧ agAt tr i (wFact "Honest" [X.1]))

def seVal (θ : Valuation thy.sig) (p : Dom thy.sig .msg) (i : Dom thy.sig .temp) := (θ.upd ⟨"p",.msg⟩ p).upd ⟨"i",.temp⟩ i

theorem se_split : ∀ (P : Fact → Prop) (fs : List Fact), (∀ f ∈ (fs : Multiset Fact), P f) ↔ (fs.map P).foldr And True := by
    intro P fs
    induction fs with
    | nil => simp
    | cons f fs ih => simp only [Multiset.mem_coe, List.forall_mem_cons, List.map_cons, List.foldr_cons] at ih ⊢; rw [ih]

theorem se_guard : ∀ {st es ns}, HoRun suModel st es ns → ∀ c x, seBoot es c x → ∀ r (ρ : Var → suModel.V), HoEvent.rule r ρ ∈ es → seGuard (fun y => y = x) r ρ := by
    classical
    letI : DecidableEq suModel.V := Classical.decEq _
    intro st es ns hr c x hb r ρ he v hv hskip
    obtain ⟨q,τ,hq,ht,_,htx⟩ := hb
    obtain ⟨σ,hσ,hρ⟩ := (ho_event_valid suModel hr r ρ he).2
    obtain ⟨n,hn⟩ := ag_val_fresh suModel hσ hρ v
    change hoFV ρ v = hoF n at hn
    rw [hn]
    change hoF n ≠ x
    intro hx
    have hi : ∀ {n m : String}, suModel.const (.fresh n) = suModel.const (.fresh m) → n = m := fun h => Const.fresh.inj (HoV.atom.inj h)
    have hqf : frFact (hoFVar "K_SEAF") ∈ q.prems := by rcases hq with rfl|rfl <;> decide
    obtain ⟨rfl,_,rfl⟩ := su_use_unique suModel hi hr r q ρ τ v "K_SEAF" he ht hv hqf (hn.trans (hx.trans htx.symm))
    apply hskip
    exact ⟨hq.elim (fun h => .inl (congrArg Rule.name h)) (fun h => .inr (congrArg Rule.name h)),rfl⟩

theorem se_formula : seConcrete → thy.AllTraces lemma_secret_k_seaf := by
    intro hc n tr htr had θ
    obtain ⟨st,trl,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).mp htr
    have hlen := congrArg List.length ht
    simp at hlen
    subst n
    have htv : tr = Trace.ofLists trl := Vector.toList_inj.mp (ht.trans (Trace.ofLists_toList _).symm)
    subst tr
    simp only [lemma_secret_k_seaf,Formula.sat]
    intro p i ha
    let v := seVal θ p i
    change wxSat trl (suTagF "Secret" "K_SEAF" [] (hoMVar "p")) "i" v at ha
    obtain ⟨ix,hit,hi⟩ := (Formula.sat_act _ _ _ _ _ _).mp ha
    have hi' : agAt trl ix (suTagF "Secret" "K_SEAF" [] p.1) := hi
    rcases hc hr p ix hi' with hno | ⟨X,j,hj,hh⟩
    · left
      rintro ⟨j,hj⟩
      change wxSat trl (kFact (hoMVar "p")) "j" (v.upd ⟨"j",.temp⟩ j) at hj
      obtain ⟨jx,_,hj'⟩ := (Formula.sat_act _ _ _ _ _ _).mp hj
      exact hno ⟨jx,hj'⟩
    · right
      refine ⟨X,wTime j,?_,?_⟩
      · change wxSat trl (suTagF "Rev" "K_SEAF" [hoMVar "X"] (hoMVar "p")) "j" ((v.upd ⟨"X",.msg⟩ X).upd ⟨"j",.temp⟩ (wTime j))
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨j,rfl,hj⟩
      · change wxSat trl (wFact "Honest" [hoMVar "X"]) "i" ((v.upd ⟨"X",.msg⟩ X).upd ⟨"j",.temp⟩ (wTime j))
        exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨ix,hit,hh⟩

theorem se_source : ∀ r ∈ thy.protocol, ∀ (ρ : Var → suModel.V) u, hoAFact "Secret" [.pair (hoP "K_SEAF") u] ∈ suActs (.rule r ρ) → r = seRelease ∧ hoFV ρ "K_SEAF" = u ∧ hoAFact "Honest" [hoFV ρ "CN_ID"] ∈ suActs (.rule r ρ) := by
    intro r hr ρ u h
    change _ ∈ r.acts.map (suEval ρ) at h
    obtain ⟨f,hf,hf'⟩ := Multiset.mem_map.mp h
    have hn : f.symbol.name = "Secret" := congrArg (fun x => x.symbol.name) hf'
    rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals try solve | exact False.elim ((by decide : ∀ f ∈ _, f.symbol.name ≠ "Secret") f hf hn)
      all_goals simp only [rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_ue_context_release_complete,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      all_goals repeat' first | (rcases hf with hf | hf; try subst f) | subst f
      all_goals try solve | exact False.elim ((by decide : _ ≠ "Secret") hn)
      all_goals have hh := congrArg AgFact.args hf'
      all_goals have he := HoV.pair.inj (List.cons.inj hh).1
      all_goals try solve | exact False.elim ((by decide : _ ≠ "K_SEAF") (Const.pub.inj (HoV.atom.inj he.1)))
      refine ⟨rfl,he.2,?_⟩
      change _ ∈ seRelease.acts.map (suEval ρ)
      exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "CN_ID"],by decide,rfl⟩
    all_goals try (simp only [MD.out,MD.fresh,MD.pub,MD.fn,Multiset.notMem_zero] at hf)
    all_goals obtain rfl := Multiset.mem_singleton.mp hf; exact False.elim ((by decide : _ ≠ "Secret") hn)

theorem se_md : ∀ (bad : HoV → Prop) (ρ : Var → suModel.V) r, r ∈ MD.MDRules thy.sig → (∀ x, bad x → ∃ n, x = hoF n) → (∃ n, ρ ⟨"x.0",.pub⟩ = hoP n) → seGuard bad r ρ → seP bad r ρ → seC bad r ρ := by
    intro bad ρ r hr hat hpub hg hp
    have hc : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, MD.fn f = r := by
      simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc] using hr
    rcases hc with rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
    · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
      exact hp (wFact "Out" [MD.x 0]) (by decide)
    · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
      exact hp (kFact (MD.x 0)) (by decide)
    · intro f hmem; obtain rfl := Multiset.mem_singleton.mp hmem
      change ∀ x : HoV, x ∈ [hoFV ρ "x.0"] → suSafe bad x
      intro x hx; rw [List.mem_singleton.mp hx]
      exact hg "x.0" (by decide) (by decide)
    · intro f hmem; obtain rfl := Multiset.mem_singleton.mp hmem
      obtain ⟨n,hn⟩ := hpub
      change ∀ x : HoV, x ∈ [ρ ⟨"x.0",.pub⟩] → suSafe bad x
      rw [hn]
      intro x hx; rw [List.mem_singleton.mp hx]
      intro hb; obtain ⟨m,hm⟩ := hat _ hb
      cases hm
    · intro f hmem
      have he : f = kFact (.app fn (MD.args fn.arity)) := Multiset.mem_singleton.mp hmem
      subst f
      change ∀ x : HoV, x ∈ [suModel.eval ρ (.app fn (MD.args fn.arity))] → suSafe bad x
      intro x hx; rw [List.mem_singleton.mp hx]
      rw [Model.eval_app]
      apply su_safe_ops bad hat
      intro x hx
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      have hh : kFact u ∈ (MD.fn fn).prems := Multiset.mem_coe.mpr (List.mem_map_of_mem hu)
      exact hp _ hh _ List.mem_cons_self

theorem se_eval_pair : ∀ (ρ : Var → suModel.V) a b, suModel.eval ρ (.app ⟨"pair",2⟩ [a,b]) = HoV.pair (suModel.eval ρ a) (suModel.eval ρ b) := by
    intros; rfl

theorem se_boot_fresh : ∀ {st es ns}, HoRun suModel st es ns → ∀ c x, seBoot es c x → ∃ n, x = hoF n := by
    intro st es ns hr c x h
    obtain ⟨r,ρ,_,he,_,h⟩ := h
    exact su_atom_of_use hr r "K_SEAF" x ⟨ρ,he,h⟩

theorem se_boot_unique : ∀ {st es ns}, HoRun suModel st es ns → ∀ c d x, seBoot es c x → seBoot es d x → c = d := by
    classical
    letI : DecidableEq suModel.V := Classical.decEq _
    intro st es ns hr c d x h₁ h₂
    obtain ⟨r,ρ,hr',he,hc,hx⟩ := h₁
    obtain ⟨q,τ,hq',ht,hd,hy⟩ := h₂
    have hi : ∀ {n m : String}, suModel.const (.fresh n) = suModel.const (.fresh m) → n = m := fun h => Const.fresh.inj (HoV.atom.inj h)
    have hrf : frFact (hoFVar "K_SEAF") ∈ r.prems := by rcases hr' with rfl|rfl <;> decide
    have hqf : frFact (hoFVar "K_SEAF") ∈ q.prems := by rcases hq' with rfl|rfl <;> decide
    obtain ⟨_,rfl,_⟩ := su_use_unique suModel hi hr r q ρ τ "K_SEAF" "K_SEAF" he ht hrf hqf (hx.trans hy.symm)
    exact hc.symm.trans hd

theorem se_hist_mono : ∀ {es ps : List SuEvent}, (∀ e ∈ ps, e ∈ es) → ∀ f, seHist ps f → seHist es f := by
    intro es ps hm f hf c x hx
    obtain ⟨r,ρ,h1,h2,h3,h4⟩ := hf c x hx
    exact ⟨r,ρ,h1,hm _ h2,h3,h4⟩

theorem se_protocol : ∀ (bad : HoV → Prop) (ρ : Var → HoV) r, r ∈ thy.rules → (∀ s, ¬ bad (.atom (.pub s))) → seGuard bad r ρ → (r = rule_reveal_ltk_k_seaf → suSafe bad (hoFV ρ "K_SEAF")) → seP bad r ρ → seC bad r ρ := by
    intro bad ρ r hr hpub hg hk hp
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
    all_goals try have hkey := hk rfl
    all_goals clear hk
    all_goals try have hc := hg "CN_ID" (by decide) (by decide)
    all_goals try have hh := hg "HN_ID" (by decide) (by decide)
    all_goals try have hr := hg "RAN_ID" (by decide) (by decide)
    all_goals try have hsk := hg "sk_HN" (by decide) (by decide)
    all_goals try have hs := hg "SUPI" (by decide) (by decide)
    all_goals try have hpei := hg "PEI" (by decide) (by decide)
    all_goals try have hR := hg "R" (by decide) (by decide)
    all_goals try have hguti := hg "GUTI_5G" (by decide) (by decide)
    all_goals try have hpdu := hg "PDU_SESSION_ID" (by decide) (by decide)
    all_goals try have hpdut := hg "PDU_SESSION_ID_TRAN" (by decide) (by decide)
    all_goals try have hcid := hg "cid_N2" (by decide) (by decide)
    all_goals clear hg
    all_goals unfold seP at hp; unfold seC
    all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,se_split,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hp ⊢
    all_goals simp (config := {decide := true}) [seV,seSlots,suSlots,hoSelect,suEval,agEval,suModel,Model.eval,Model.evalList,suOp,hoOp,List.getElem?_cons_succ,List.forall_mem_cons,suSafe,hpub] at hp ⊢
    all_goals try simp only [hoFV,hoMV] at *
    all_goals tauto

def seNo (es : List SuEvent) (c x : HoV) : Prop := ∀ e ∈ es, hoAFact "Rev" [c,.pair (hoP "K_SEAF") x] ∉ suActs e

def seReleasePrem : Fact := wFact "St_9_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB_star",hoMVar "GUTI_5G",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID_SRAN",hoFVar "PDU_SESSION_ID_TRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]

theorem se_reveal_act : ∀ (ρ : Var → suModel.V), hoAFact "Rev" [hoFV ρ "CN_ID",.pair (hoP "K_SEAF") (hoFV ρ "K_SEAF")] ∈ suActs (.rule rule_reveal_ltk_k_seaf ρ) := by
    intro ρ
    change _ ∈ rule_reveal_ltk_k_seaf.acts.map (suEval ρ)
    exact Multiset.mem_map.mpr ⟨suTagF "Rev" "K_SEAF" [hoFVar "CN_ID"] (hoFVar "K_SEAF"),by decide,rfl⟩

theorem se_hist_step : ∀ (es : List SuEvent) r (ρ : Var → suModel.V), r ∈ thy.protocol → (∀ f ∈ r.prems, seHist (es ++ [.rule r ρ]) (suEval ρ f)) → ∀ f ∈ r.concs, seHist (es ++ [.rule r ρ]) (suEval ρ f) := by
    intro es r ρ hr hp
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals have hb : seBoot (es ++ [HoEvent.rule rule_init_UE ρ]) (hoFV ρ "CN_ID") (hoFV ρ "K_SEAF") := ⟨rule_init_UE,ρ,.inl rfl,by simp,rfl,rfl⟩
      all_goals have hb' : seBoot (es ++ [HoEvent.rule rule_init_next_handover ρ]) (hoFV ρ "CN_ID") (hoFV ρ "K_SEAF") := ⟨rule_init_next_handover,ρ,.inr rfl,by simp,rfl,rfl⟩
      all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,se_split,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hp ⊢
      all_goals simp (config := {decide := true}) [seHist,seData,seCNNames,agEval,hoFV,and_imp] at hp ⊢
      all_goals try solve | tauto
      all_goals constructor <;> intro c x he
      all_goals change [hoFV ρ "CN_ID",hoFV ρ "K_SEAF"] = [c,x] at he
      all_goals obtain ⟨hc,hx⟩ := List.cons.inj he
      all_goals rw [← hc, ← (List.cons.inj hx).1]
      all_goals first | exact hb | exact hb'
    all_goals intro f hf; obtain rfl := Multiset.mem_singleton.mp hf; intro c x h; cases h

theorem se_hist_run : ∀ {st es ns}, HoRun suModel st es ns → ∀ f ∈ st, seHist es f := by
    intro st es ns h
    induction h with
    | nil => simp
    | fresh n h hn ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact se_hist_mono (fun e he => List.mem_append_left _ he) _ (ih _ hf)
      · obtain rfl := Multiset.mem_singleton.mp hf
        intro c x hh; cases hh
    | @step s es ns r σ ρ rest hr hσ hρ h hs hp ih =>
      intro f hf
      have hm : ∀ e ∈ es, e ∈ es ++ [HoEvent.rule r ρ] := fun e he => List.mem_append_left _ he
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact se_hist_mono hm _ (ih _ (hs ▸ Multiset.mem_add.mpr (.inr hf)))
      · change f ∈ r.concs.map (suEval ρ) at hf
        obtain ⟨g,hg,hgf⟩ := Multiset.mem_map.mp hf
        rw [← hgf]
        exact se_hist_step es r ρ hr (fun g hg => se_hist_mono hm _ (ih _ (ag_mem_prem hs hp g hg))) g hg

theorem se_reveal_safe : ∀ {st ps ns sf es nf} (ρ : Var → suModel.V) c x, HoRun suModel st ps ns → HoRun suModel sf es nf → (∀ e ∈ ps, e ∈ es) → HoEvent.rule rule_reveal_ltk_k_seaf ρ ∈ es → seBoot es c x → seNo es c x → suHasPrem ρ rule_reveal_ltk_k_seaf st → suSafe (fun y => y = x) (hoFV ρ "K_SEAF") := by
    intro st ps ns sf es nf ρ c x hp hr hm he hb hn hpr
    obtain ⟨σ,hσ,hρ⟩ := (ho_event_valid suModel hr _ _ he).2
    obtain ⟨n,hx⟩ := ag_val_fresh suModel hσ hρ "K_SEAF"
    change hoFV ρ "K_SEAF" = hoF n at hx
    rw [hx]
    change hoF n ≠ x
    intro h
    have hk := hx.trans h
    have hl := se_hist_run hp _ (hpr suLtkF (by decide)) (hoFV ρ "CN_ID") (hoFV ρ "K_SEAF") rfl
    obtain ⟨q,τ,hq,ht,hc,htx⟩ := hl
    have hb' : seBoot es (hoFV ρ "CN_ID") x := ⟨q,τ,hq,hm _ ht,hc,htx.trans hk⟩
    have hc' := se_boot_unique hr _ _ _ hb' hb
    have ha := se_reveal_act ρ
    rw [hc',hk] at ha
    exact hn _ he ha

theorem se_secret_boot : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, ∀ x, hoAFact "Secret" [.pair (hoP "K_SEAF") x] ∈ suActs e → ∃ c, seBoot es c x ∧ hoAFact "Honest" [c] ∈ suActs e := by
    intro st es ns hr e he x ha
    rcases su_events_rule hr e he with ⟨n,rfl⟩ | ⟨s,ps,cs,r,ρ,hp,hm,rfl,hr',hpr⟩
    · exact False.elim (Multiset.notMem_zero _ ha)
    · obtain ⟨rfl,hx,hh⟩ := se_source r hr' ρ x ha
      have hh' := se_hist_run hp _ (hpr seReleasePrem (by decide)) (hoFV ρ "CN_ID") (hoFV ρ "K_SEAF") rfl
      obtain ⟨q,τ,hq,ht,hc,hx'⟩ := hh'
      exact ⟨_,⟨q,τ,hq,hm _ ht,hc,hx'.trans hx⟩,hh⟩

theorem se_run_safe : ∀ {st ps ns sf es nf}, HoRun suModel st ps ns → HoRun suModel sf es nf → (∀ e ∈ ps, e ∈ es) → ∀ c x, seBoot es c x → seNo es c x → ∀ f ∈ st, seV (fun y => y = x) f := by
    intro st ps ns sf es nf hp hr hm c x hb hn
    obtain ⟨n,hx⟩ := se_boot_fresh hr c x hb
    have hat : ∀ y, y = x → ∃ n, y = hoF n := fun y h => ⟨n,h.trans hx⟩
    have hpub : ∀ s, HoV.atom (.pub s) ≠ x := by intro s h; have he := h.trans hx; cases he
    induction hp with
    | nil => simp
    | fresh n hp hns ih =>
      intro f hf
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact ih (fun e he => hm e (List.mem_append_left _ he)) f hf
      · obtain rfl := Multiset.mem_singleton.mp hf
        exact (fun y hy => False.elim (List.not_mem_nil hy))
    | @step s ps ns r σ ρ rest hp hσ hρ h hs hpers ih =>
      intro f hf
      have hm' : ∀ e ∈ ps, e ∈ es := fun e he => hm e (List.mem_append_left _ he)
      have he : HoEvent.rule r ρ ∈ es := hm _ (by simp)
      rcases Multiset.mem_add.mp hf with hf | hf
      · exact ih hm' f (hs ▸ Multiset.mem_add.mpr (.inr hf))
      · change f ∈ r.concs.map (suEval ρ) at hf
        obtain ⟨g,hg,hgf⟩ := Multiset.mem_map.mp hf
        rw [← hgf]
        have hg' := se_guard hr c x hb r ρ he
        have hpr : suHasPrem ρ r s := ag_mem_prem hs hpers
        have hps : seP (fun y => y = x) r ρ := fun f hf => ih hm' _ (hpr f hf)
        have hcc : seC (fun y => y = x) r ρ := by
          rcases hp with hp | hp
          · apply se_protocol _ _ _ hp hpub hg' _ hps
            intro heq; subst r
            exact se_reveal_safe ρ c x h hr hm' he hb hn hpr
          · apply se_md _ _ _ hp hat _ hg' hps
            obtain ⟨n,hn⟩ := agPub_of_val hσ ⟨"x.0",.pub⟩ rfl
            exact ⟨n,(hρ _).trans (congrArg (suModel.eval ρ) hn)⟩
        exact hcc g hg

abbrev AmBootIn (b : HoBoot HoV) (es : List SuEvent) : Prop := ∃ e ∈ es, hoBootName suModel e = some b

def amPduCreation : SuEvent → Option HoPdu
  | .fresh _ => none
  | .rule r ρ => hoPduCreation (.rule r ρ)
def amPduOrigin (es : List SuEvent) (p : HoPdu) : Prop := ∃ e ∈ es, amPduCreation e = some p

def amData (f : AgFact HoV) : List HoV := if f.symbol.name = "St_8_CN" || f.symbol.name = "St_9_CN" then hoSelect f.args [0,1,2,5,7] else hcData f

def amLine (es : List SuEvent) (f : AgFact HoV) : Prop := ∀ c s k a p, amData f = [c,s,k,a,p] → ∃ b : HoBoot HoV, AmBootIn b es ∧ c = b.core ∧ s = b.seed ∧ a = b.source ∧ p = b.pdu ∧ ∃ rekey, k = hoAT b rekey

def amInputs (es : List SuEvent) (ρ : Var → HoV) : Prop := ∃ b : HoBoot HoV, AmBootIn b es ∧ hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoFV ρ "SRAN_ID" = b.source ∧ hoFV ρ "PDU_SESSION_ID_SRAN" = b.pdu ∧ hoMV ρ "K_AMF" = hoBase b.seed b.supi ∧ hoMV ρ "NH" = HoV.kdf (hoBase b.seed b.supi) (hoBootGnb b)

def amKey (b : HoBoot HoV) := hoBase b.seed b.supi
def amNKey (b : HoBoot HoV) := hoNew (amKey b)
def amSession (es : List SuEvent) (f : AgFact HoV) : Prop := ∀ u c k, f = ⟨⟨"Session_key",false,3⟩,[u,c,.pair (hoP "K_AMF") k]⟩ → ∃ b : HoBoot HoV, AmBootIn b es ∧ c = b.core ∧ ∃ rekey, k = hoAT b rekey

def amStartup (es : List SuEvent) (f : AgFact HoV) : Prop := f.symbol.name ∈ (["St_1_UE","St_1_SRAN","St_2_SRAN","St_1_CN"] : List String) → ∃ b : HoBoot HoV, AmBootIn b es ∧ hoBootRel b f

def amNoAmf (es : List SuEvent) (b : HoBoot HoV) (k : Bool) : Prop :=
  (∀ e ∈ es, hoAFact "Rev" [b.core,.pair (hoP "K_AMF") (amKey b)] ∉ suActs e) ∧
  (k = true → ∀ e ∈ es, hoAFact "Rev" [b.core,.pair (hoP "K_AMF") (amNKey b)] ∉ suActs e)

def amSafe (b : HoBoot HoV) (k : Bool) : HoV → Prop
  | .pair a d => amSafe b k a ∧ amSafe b k d
  | .kdf a d => HoV.kdf a d ≠ amKey b ∧ (k = true → HoV.kdf a d ≠ amNKey b)
  | .enc a _ | .aenc a _ => amSafe b k a
  | _ => True

def amV (b : HoBoot HoV) (k : Bool) (f : AgFact HoV) : Prop :=
  let a := f.args
  let ok := amSafe b k
  match f.symbol.name, a with
  | "Session_key", [_,_,.pair tag key] => tag ≠ hoP "K_AMF" → ok key
  | n, _ => ∀ x ∈ (if n ∈ (["Out","In","K","CN","NG_RAN","N2","SndS","Sec","RcvS","St_4_TRAN"] : List String) then a else hoSelect a (seSlots n)), ok x

def amP (b : HoBoot HoV) (k : Bool) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.prems, amV b k (suEval ρ f)
def amC (b : HoBoot HoV) (k : Bool) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.concs, amV b k (suEval ρ f)

def amAtomBlocked (b : HoBoot HoV) (xs : List HoV) : Prop := ¬ (b.seed ∈ xs ∧ b.supi ∈ xs)

theorem am_boot_views : ∀ {st es ns}, HoRun suModel st es ns → ∀ b, AmBootIn b es → (∃ n, b.seed = hoF n) ∧ (∃ n, b.supi = hoF n) ∧ seBoot es b.core b.seed := by
  intro st es ns hr b ⟨e,he,hb⟩
  cases e with
  | fresh n => contradiction
  | rule r ρ =>
    obtain ⟨hr',σ,hσ,hρ⟩ := ho_event_valid suModel hr r ρ he
    have hs := ag_val_fresh suModel hσ hρ "K_SEAF"
    have hu := ag_val_fresh suModel hσ hρ "SUPI"
    rcases ho_boot_rule r hr' with rfl | rfl | ⟨h1,h2⟩
    · have h := Option.some.inj hb
      subst b
      exact ⟨hs,hu,_,ρ,.inl rfl,he,rfl,rfl⟩
    · have h := Option.some.inj hb
      subst b
      exact ⟨hs,hu,_,ρ,.inr rfl,he,rfl,rfl⟩
    · simp [hoBootName,h1,h2] at hb

theorem am_startup_run : ∀ {st es ns}, HoRun suModel st es ns → ∀ f ∈ st, amStartup es f := by
  intro st es ns h
  have mono : ∀ {es f} {e : SuEvent}, amStartup es f → amStartup (es ++ [e]) f := by
    rintro es f e h hn
    obtain ⟨b,⟨e',he',hb⟩,hr⟩ := h hn
    exact ⟨b,⟨e',List.mem_append_left _ he',hb⟩,hr⟩
  induction h with
  | nil => simp
  | step r σ ρ rest hr hσ hρ h hs hp ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hrest | hc
    · exact mono (ih f (by rw [hs]; exact Multiset.mem_add.mpr (.inr hrest)))
    · intro hn
      obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hc
      rcases ho_startup_sources r hr with rfl | rfl | rfl | hx
      · refine ⟨⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩,⟨.rule rule_init_UE ρ,by simp,rfl⟩,?_⟩
        simp only [rule_init_UE,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) [agEval] at hn
        · exact ⟨rfl,rfl,rfl⟩
        · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
        · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · refine ⟨⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩,⟨.rule rule_init_next_handover ρ,by simp,rfl⟩,?_⟩
        simp only [rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp (config := {decide := true}) [agEval] at hn
        · exact ⟨rfl,rfl,rfl⟩
        · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
        · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · let p : Fact := wFact "St_1_SRAN" [hoFVar "SRAN_ID",hoMVar "K_gNB",hoFVar "PDU_SESSION_ID",hoFVar "TRAN_ID"]
        have hpm := ag_mem_prem hs hp p (by decide)
        have hpn : (suEval ρ p).symbol.name ∈ (["St_1_UE","St_1_SRAN","St_2_SRAN","St_1_CN"] : List String) := by change "St_1_SRAN" ∈ _; simp
        obtain ⟨b,hb,hh⟩ := mono (ih _ hpm) hpn
        refine ⟨b,hb,?_⟩
        simp only [rule_sran_snd_ho_req,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl|rfl
        · exact hh
        · simp (config := {decide := true}) [agEval] at hn
      · exact (hx g hg hn).elim
  | fresh n h hn ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with h | h
    · exact mono (ih f h)
    · have hf' := Multiset.mem_singleton.mp h
      subst f
      exact fun h => False.elim ((by decide : "Fr" ∉ (["St_1_UE","St_1_SRAN","St_2_SRAN","St_1_CN"] : List String)) h)

theorem am_pdu_once : ∀ {st es ns}, HoRun suModel st es ns → ∀ {p q}, amPduOrigin es p → amPduOrigin es q → p.id = q.id → p = q := by
  classical
  letI : DecidableEq suModel.V := Classical.decEq _
  intro st es ns hr p q ⟨e,he,hp⟩ ⟨f,hf,hq⟩ h
  have hv : ∀ (e : SuEvent) (p : HoPdu), e ∈ es → amPduCreation e = some p → (∃ n, p.id = hoF n) ∧ 0 < hoFrUse suModel p.id e := by
    intro e p he hp
    cases e with
    | fresh n => contradiction
    | rule r ρ =>
      obtain ⟨hr',σ,hσ,hρ⟩ := ho_event_valid suModel hr r ρ he
      obtain ⟨v,hv,hfr⟩ := ho_creation_view r hr' ρ p hp
      obtain ⟨n,hn⟩ := ag_val_fresh suModel hσ hρ v
      refine ⟨⟨n,hv.trans hn⟩,?_⟩
      change 0 < hoTokens suModel true p.id (agLin (agInst suModel ρ r.prems))
      unfold hoTokens
      apply Multiset.countP_pos.mpr
      refine ⟨agFr p.id,?_ ,?_⟩
      · apply Multiset.mem_filter.mpr
        refine ⟨Multiset.mem_map.mpr ⟨frFact (hoFVar v),hfr,?_⟩,rfl⟩
        exact congrArg agFr hv.symm
      · simp [hoCredit,agFr]
  obtain ⟨⟨n,hn⟩,hd₁⟩ := hv e p he hp
  obtain ⟨_,hd₂⟩ := hv f q hf hq
  rw [← h] at hd₂
  have hcred := ho_fr_credit suModel (fun he => Const.fresh.inj (HoV.atom.inj he)) n hr
  have hs : hoFrSpent suModel p.id es ≤ 1 := by
    rw [hn]; change hoFrSpent suModel (suModel.const (.fresh n)) es ≤ 1
    split at hcred <;> omega
  have hef := ho_event_positive_unique (hoFrUse suModel p.id) es e f hs he hf hd₁ hd₂
  exact Option.some.inj (hp.symm.trans (hef ▸ hq))

theorem am_safe_ops : ∀ b k f xs, (∀ x ∈ xs, amSafe b k x) → amAtomBlocked b xs → amSafe b k (suOp f xs) := by
  intro b k f xs hx hb
  unfold suOp
  split
  · rename_i a j c
    split
    · exact hx (.aenc a (.pk j)) List.mem_cons_self
    · trivial
  · rename_i hskip
    unfold hoOp
    split
    · exact ⟨hx _ List.mem_cons_self,hx _ (by simp)⟩
    · rename_i a d; exact (hx (.pair a d) List.mem_cons_self).1
    · rename_i a d; exact (hx (.pair a d) List.mem_cons_self).2
    · rename_i a d
      change HoV.kdf a d ≠ amKey b ∧ (k = true → HoV.kdf a d ≠ amNKey b)
      constructor
      · intro h
        obtain ⟨ha,hd⟩ := HoV.kdf.inj h
        exact hb ⟨ha ▸ List.mem_cons_self,hd ▸ (by simp : d ∈ [a,d])⟩
      · intro _ h
        exact (hx a List.mem_cons_self |> fun ha => (show amSafe b k (amKey b) from (HoV.kdf.inj h).1 ▸ ha)).1 rfl
    · rename_i a d; exact hx a List.mem_cons_self
    · rename_i a d; exact hx a List.mem_cons_self
    · trivial
    · rename_i a j c; split
      · exact hx (.enc a j) List.mem_cons_self
      · trivial
    · exact (hskip _ _ _ rfl rfl).elim
    · trivial

theorem am_rule_list : ∀ r : Rule, r ∈ thy.rules ↔ r ∈ hjRules := by
  intro r
  simp only [thy, hjRules,Set.mem_insert_iff,Set.mem_singleton_iff,List.mem_cons,List.not_mem_nil,or_false]

def amSlots (n : String) : List Nat := if n = "St_8_CN" || n = "St_9_CN" then [0,1,2,5,7] else if n = "St_3_CN" then [0,1,2,4,8] else if n ∈ (["St_4_CN","St_5_CN","St_6_CN"] : List String) then [0,1,2,4,6] else hcCNSlots n

def amSelect {A : Type} (l : List A) (ids : List Nat) := ids.filterMap (fun i => l[i]?)
def amTmData (f : Fact) := amSelect f.args (amSlots f.symbol.name)
def amCNRule (r : Rule) := r = rule_init_UE ∨ r = rule_init_next_handover ∨ r = hoFwd false ∨ r = hoFwd true

def amDeriv (p q r u : HoV) := hoAFact "KeyDerived" [.pair (hoP "K_AMF") q,p,r,u]
def amSec (q : HoV) := hoAFact "Secret" [.pair (hoP "K_AMF") q]
def amRAmf (c q : HoV) := hoAFact "Rev" [c,.pair (hoP "K_AMF") q]
def amRS (c p : HoV) := hoAFact "Rev" [c,.pair (hoP "K_SEAF") p]
def amHon (c : HoV) := hoAFact "Honest" [c]
def amSecretData (es : List SuEvent) (e : SuEvent) (q : HoV) := ∃ b k, AmBootIn b es ∧ q = hoAT b k ∧ amHon b.core ∈ suActs e ∧ amHon b.supi ∈ suActs e

def amDerivData (es : List SuEvent) (p q r u : HoV) := ∃ b k, AmBootIn b es ∧ p = b.seed ∧ q = hoAT b k ∧ r = amKey b ∧ u = b.supi

def amNoLeak (es : List SuEvent) (b : HoBoot HoV) := seNo es b.core b.seed ∨ suNo es b.supi

def amNoRevs (es : List SuEvent) (b : HoBoot HoV) (k : Bool) := amNoAmf es b k ∧ amNoLeak es b

theorem am_inputs : ∀ {st es ns}, HoRun suModel st es ns → ∀ (ρ : Var → HoV) k, suHasPrem ρ (hoFwd k) st → amInputs es ρ := by
  intro st es ns hr ρ k hp
  let f := wFact "St_1_CN" [hoFVar "CN_ID",hoFVar "K_SEAF",hoMVar "K_AMF",hoFVar "SRAN_ID",hoFVar "TRAN_ID",hoFVar "PDU_SESSION_ID_SRAN",hoMVar "NH",hoMVar "NCC",hoFVar "HN_ID"]
  have hf : f ∈ (hoFwd k).prems := by cases k <;> decide
  obtain ⟨b,hb,hh⟩ := am_startup_run hr _ (hp f hf) (by change "St_1_CN" ∈ _; decide)
  exact ⟨b,hb,hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.1,hh.2.2.2.2.2.1⟩

theorem am_boot_match : ∀ {st es ns}, HoRun suModel st es ns → ∀ b d, AmBootIn b es → AmBootIn d es → b.seed = d.seed → b = d := by
  classical
  letI : DecidableEq suModel.V := Classical.decEq _
  intro st es ns hr b d ⟨e,he,hbe⟩ ⟨f,hf,hdf⟩ h
  obtain ⟨n,hn⟩ := (am_boot_views hr b ⟨e,he,hbe⟩).1
  exact ho_boot_unique suModel (fun he => Const.fresh.inj (HoV.atom.inj he)) hr true n he hf hbe hdf hn (h.symm.trans hn)

theorem am_data_eval : ∀ (ρ : Var → HoV) (f : Fact), amData (suEval ρ f) = (amTmData f).map (suModel.eval ρ) := by
  intro ρ f
  let ev : Term → HoV := suModel.eval ρ
  have h (xs : List Term) (is : List Nat) : hoSelect (xs.map ev) is = (amSelect xs is).map ev := by
    unfold hoSelect amSelect
    rw [List.map_filterMap]
    apply List.filterMap_congr
    intro i hi
    exact List.getElem?_map
  unfold amData amTmData amSlots hcData
  change (if (decide (f.symbol.name = "St_8_CN") || decide (f.symbol.name = "St_9_CN")) then hoSelect (f.args.map ev) [0,1,2,5,7] else hoSelect (f.args.map ev) _) = _
  split <;> exact h _ _

theorem am_pdu_rule : ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV) g, g ∈ r.concs → ∀ p, hoPduView (suEval ρ g) = some p → amPduCreation (.rule r ρ) = some p ∨ ∃ d ∈ r.prems, hoPduView (suEval ρ d) = some p := by
  intro r hr ρ g hg p h
  have he : ∀ (f : Fact), (∀ x ∈ f.args, (match x with | .var _ => true | _ => false) = true) → suEval ρ f = agEval hoModel ρ f := by
    intro f hf
    apply congrArg (AgFact.mk f.symbol)
    apply List.map_congr_left
    intro x hx
    have hh := hf x hx
    cases x <;> first | rfl | contradiction
  have hh : ∀ r ∈ hjRules, ∀ f ∈ r.prems + r.concs, f.symbol.name = "PDU_Session" → ∀ x ∈ f.args, (match x with | .var _ => true | _ => false) = true := by decide
  have shape : ∀ f ∈ r.prems + r.concs, f.symbol.name = "PDU_Session" → ∀ x ∈ f.args, (match x with | .var _ => true | _ => false) = true := by
    rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨fn,hfn,rfl⟩
    · exact hh _ ((am_rule_list _).mp hr)
    · decide
    · decide
    · decide
    · decide
    · intro f hf hn
      simp only [MD.fn,Multiset.mem_add,Multiset.mem_coe,List.mem_map,Multiset.mem_singleton] at hf
      rcases hf with ⟨_,_,rfl⟩ | rfl <;> exact False.elim ((by decide : "K" ≠ "PDU_Session") hn)
  have getName : ∀ (f : AgFact HoV), hoPduView f = some p → f.symbol.name = "PDU_Session" := by
    intro f h
    unfold hoPduView at h
    split at h <;> first | assumption | contradiction
  have hn : g.symbol.name = "PDU_Session" := getName _ h
  rw [he g (shape g (Multiset.mem_add.mpr (.inr hg)) hn)] at h
  rcases ho_pdu_rule r hr ρ _ p (Multiset.mem_map.mpr ⟨g,hg,rfl⟩) h with h | ⟨d,hd,hv⟩
  · exact .inl h
  · have hdn : d.symbol.name = "PDU_Session" := getName _ hv
    exact .inr ⟨d,hd,(he d (shape d (Multiset.mem_add.mpr (.inl hd)) hdn)).symm ▸ hv⟩

theorem am_hard_atoms : ∀ {s ps cs st es ns}, HoRun suModel s ps cs → HoRun suModel st es ns → (∀ e ∈ ps, e ∈ es) → ∀ b, AmBootIn b es → suO es b.supi → amNoLeak es b → ∀ (ρ : Var → HoV) f, suHasPrem ρ (MD.fn f) s → amAtomBlocked b ((MD.args f.arity).map (suModel.eval ρ)) := by
  intro s ps cs st es ns hp hr hm b hb hu hn ρ f hpre ⟨hs,hg⟩
  obtain ⟨⟨n,hseed⟩,⟨m,hsupi⟩,hboot⟩ := am_boot_views hr b hb
  have hmem : ∀ x ∈ (MD.args f.arity).map (suModel.eval ρ), (⟨⟨"K",true,1⟩,[x]⟩ : AgFact HoV) ∈ s := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact hpre (kFact t) (Multiset.mem_coe.mpr (List.mem_map_of_mem ht))
  rcases hn with hn | hn
  · have h := se_run_safe hp hr hm b.core b.seed hboot hn _ (hmem _ hs)
    have h' := h b.seed (by exact List.mem_cons_self)
    rw [hseed] at h'
    exact h' rfl
  · have h := su_run_safe hp hr hm b.supi hu hn _ (hmem _ hg)
    have h' := h b.supi (by exact List.mem_cons_self)
    have hbad : suB es b.supi b.supi := Or.inl rfl
    rw [hsupi] at h' hbad
    exact h' hbad

theorem am_key_match : ∀ {st es ns}, HoRun suModel st es ns → ∀ b d k j, AmBootIn b es → AmBootIn d es → hoAT b k = hoAT d j → b = d ∧ k = j := by
  intro st es ns hr b d k j hb hd h
  obtain ⟨x,hx⟩ := (am_boot_views hr b hb).1
  obtain ⟨y,hy⟩ := (am_boot_views hr d hd).1
  have hh : b.seed = d.seed ∧ k = j := by
    cases k <;> cases j <;> simp [hoAT,hoBase,hoNew,hx,hy,hoF] at h ⊢ <;> tauto
  exact ⟨am_boot_match hr b d hb hd hh.1,hh.2⟩

theorem am_pdu_run : ∀ {st es ns}, HoRun suModel st es ns → ∀ f ∈ st, ∀ p, hoPduView f = some p → amPduOrigin es p := by
  intro st es ns hr
  induction hr with
  | nil => simp
  | @step s t l r σ ρ rest hr hv hρ hrun hs hp ih =>
    intro f hf p hview
    have h : amPduOrigin t p ∨ amPduCreation (.rule r ρ) = some p := by
      rcases Multiset.mem_add.mp hf with h | h
      · exact .inl (ih f (by rw [hs]; exact Multiset.mem_add.mpr (.inr h)) p hview)
      · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp h
        rcases am_pdu_rule r hr ρ g hg p hview with h | ⟨g,hg,hv⟩
        · exact .inr h
        · exact .inl (ih _ (ag_mem_prem hs hp g hg) p hv)
    rcases h with ⟨e,he,hp⟩ | h
    · exact ⟨e,List.mem_append_left _ he,hp⟩
    · exact ⟨.rule r ρ,by simp,h⟩
  | fresh n hr hn ih =>
    intro f hf p hview
    rcases Multiset.mem_add.mp hf with h | h
    · obtain ⟨e,he,hp⟩ := ih f h p hview
      exact ⟨e,List.mem_append_left _ he,hp⟩
    · have hh := Multiset.mem_singleton.mp h
      subst f
      contradiction

theorem am_boot_pdu : ∀ {st es ns}, HoRun suModel st es ns → ∀ b, AmBootIn b es → amPduOrigin es (hoPduOfBoot b) := by
  intro st es ns hr b ⟨e,he,hb⟩
  rcases su_events_rule hr e he with ⟨n,rfl⟩ | ⟨s,ps,cs,r,ρ,hp,hm,rfl,hr',hpr⟩
  · contradiction
  rcases ho_boot_rule r hr' with rfl | rfl | ⟨h1,h2⟩
  · obtain rfl := (Option.some.inj hb).symm
    exact ⟨_,he,rfl⟩
  · obtain rfl := (Option.some.inj hb).symm
    let p := wFact "PDU_Session" [hoFVar "PDU_SESSION_ID",hoFVar "CN_ID",hoFVar "SUPI",hoFVar "TRAN_ID"]
    obtain ⟨e',he',hm'⟩ := am_pdu_run hp _ (hpr p (by decide)) _ rfl
    exact ⟨e',hm _ he',hm'⟩
  · simp [hoBootName,h1,h2] at hb

theorem am_cn_copy : ∀ r ∈ thy.protocol, r.name ∉ (["init_UE","init_next_handover","cn_fwd_ho_req_hkd_old_kamf","cn_fwd_ho_req_hkd_new_kamf"] : List String) → ∀ f ∈ r.concs, amTmData f = [] ∨ ∃ g ∈ r.prems, amTmData f = amTmData g := by
  intro r hr hnr f hf
  rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨fn,hfn,rfl⟩
  · have hh := (am_rule_list r).mp hr
    simp only [hjRules,List.mem_cons,List.not_mem_nil,or_false] at hh
    have h : amTmData f = [] ∨ amTmData f ∈ r.prems.map amTmData := by
      rcases hh with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
      all_goals first | (exfalso; exact hnr (by decide)) | (revert f; decide)
    rcases h with h | h
    · exact .inl h
    · obtain ⟨g,hg,he⟩ := Multiset.mem_map.mp h
      exact .inr ⟨g,hg,he.symm⟩
  all_goals have he := Multiset.mem_singleton.mp hf; subst f; exact .inl rfl

theorem am_md : ∀ b k (ρ : Var → HoV) r, r ∈ MD.MDRules thy.sig → (∀ n, ∃ m, hoFV ρ n = hoF m) → (∃ n, ρ ⟨"x.0",.pub⟩ = hoP n) → (∀ f, r = MD.fn f → amAtomBlocked b ((MD.args f.arity).map (suModel.eval ρ))) → amP b k r ρ → amC b k r ρ := by
  intro b k ρ r hr hfr hpub hb hp
  have hc : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, MD.fn f = r := by
    simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc] using hr
  rcases hc with rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    exact hp (wFact "Out" [MD.x 0]) (by decide)
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    exact hp (kFact (MD.x 0)) (by decide)
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    obtain ⟨n,hn⟩ := hfr "x.0"
    change ∀ x : HoV, x ∈ [hoFV ρ "x.0"] → amSafe b k x
    rw [hn]; intro x hx; rw [List.mem_singleton.mp hx]; trivial
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    obtain ⟨n,hn⟩ := hpub
    change ∀ x : HoV, x ∈ [ρ ⟨"x.0",.pub⟩] → amSafe b k x
    rw [hn]; intro x hx; rw [List.mem_singleton.mp hx]; trivial
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    change ∀ x : HoV, x ∈ [suModel.eval ρ (.app fn (MD.args fn.arity))] → amSafe b k x
    intro x hx; rw [List.mem_singleton.mp hx]
    rw [Model.eval_app suModel ρ]
    apply am_safe_ops b k fn _ _ (hb fn rfl)
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    exact hp (kFact t) (Multiset.mem_coe.mpr (List.mem_map_of_mem ht)) _ List.mem_cons_self

theorem am_cn_special : ∀ {st es ns}, HoRun suModel st es ns → ∀ r (ρ : Var → HoV), suHasPrem ρ r st → amCNRule r → ∀ f ∈ r.concs, amLine (es ++ [.rule r ρ]) (suEval ρ f) := by
  intro st es ns hr r ρ hp h f hf
  have make : ∀ (r : Rule) (f : Fact) (b : HoBoot HoV) k, AmBootIn b (es ++ [.rule r ρ]) → amData (suEval ρ f) = [b.core,b.seed,hoAT b k,b.source,b.pdu] → amLine (es ++ [.rule r ρ]) (suEval ρ f) := by
    intro r f b k hb he c s a m p hh
    have h := he.symm.trans hh
    simp only [List.cons.injEq,and_true] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
    exact ⟨b,hb,rfl,rfl,rfl,rfl,k,rfl⟩
  have fwd : ∀ k f, suHasPrem ρ (hoFwd k) st → f ∈ (hoFwd k).concs → amLine (es ++ [.rule (hoFwd k) ρ]) (suEval ρ f) := by
    intro k f hpre hf
    obtain ⟨b,⟨e,he,hb⟩,hc,hs,ha,hp,hkey,hnh⟩ := am_inputs hr ρ k hpre
    have hb' : AmBootIn b (es ++ [.rule (hoFwd k) ρ]) := ⟨e,List.mem_append_left _ he,hb⟩
    cases k
    · change f ∈ rule_cn_fwd_ho_req_hkd_old_kamf.concs at hf
      simp only [rule_cn_fwd_ho_req_hkd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
      · exact make _ _ b false hb' (by change [hoFV ρ "CN_ID",hoFV ρ "K_SEAF",hoMV ρ "K_AMF",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID_SRAN"] = _; rw [hc,hs,ha,hp,hkey]; rfl)
      all_goals intro c s a m p h; contradiction
    · change f ∈ rule_cn_fwd_ho_req_hkd_new_kamf.concs at hf
      simp only [rule_cn_fwd_ho_req_hkd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact make _ _ b true hb' (by change [hoFV ρ "CN_ID",hoFV ρ "K_SEAF",hoNew (hoMV ρ "K_AMF"),hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID_SRAN"] = _; rw [hc,hs,ha,hp,hkey]; rfl)
      all_goals intro c s a m p h; contradiction
  rcases h with rfl|rfl|rfl|rfl
  · let b : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
    have hb : AmBootIn b (es ++ [.rule rule_init_UE ρ]) := ⟨.rule rule_init_UE ρ,by simp,rfl⟩
    simp only [rule_init_UE,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (intro c s a m p h; contradiction) | exact make _ _ b false hb rfl
  · let b : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
    have hb : AmBootIn b (es ++ [.rule rule_init_next_handover ρ]) := ⟨.rule rule_init_next_handover ρ,by simp,rfl⟩
    simp only [rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (intro c s a m p h; contradiction) | exact make _ _ b false hb rfl
  · exact fwd false f hp hf
  · exact fwd true f hp hf

theorem am_cn_names : ∀ r ∈ thy.protocol, ¬ amCNRule r → r.name ∉ (["init_UE","init_next_handover","cn_fwd_ho_req_hkd_old_kamf","cn_fwd_ho_req_hkd_new_kamf"] : List String) := by
  intro r hr h hn
  rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
  · have hh := (am_rule_list r).mp hr
    simp only [hjRules,List.mem_cons,List.not_mem_nil,or_false] at hh
    repeat' first | (rcases hh with hh|hh; try subst r) | subst r
    all_goals first | exact h (.inl rfl) | exact h (.inr (.inl rfl)) | exact h (.inr (.inr (.inl rfl))) | exact h (.inr (.inr (.inr rfl))) | exact (by decide : ¬ _ ∈ _) hn
  · exact (by decide : ¬ _ ∈ _) hn
  · exact (by decide : ¬ _ ∈ _) hn
  · exact (by decide : ¬ _ ∈ _) hn
  · exact (by decide : ¬ _ ∈ _) hn
  · have hs := (ms_sym f).mpr hf
    simp only [msSymbols,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (by decide : ¬ _ ∈ _) hn

theorem am_safe_shapes : ∀ b k, (∃ n, b.seed = hoF n) → (∃ n, b.supi = hoF n) → (∀ a c d, amSafe b k (.kdf a (.kdf c d))) ∧ (∀ a c d e, amSafe b k (.kdf (.kdf (.kdf a c) d) e)) ∧ (∀ a c n, amSafe b k (.kdf (.kdf a c) (hoF n))) ∧ (∀ a c, amSafe b k (.kdf (.kdf a c) (hoP "MAX_NAS_COUNT"))) := by
  intro b k ⟨n,hn⟩ ⟨m,hm⟩
  simp (config := {decide := true}) [amSafe,amKey,amNKey,hoBase,hoNew,hn,hm,hoF,hoP]

theorem am_select_fresh : ∀ b k (ρ : Var → HoV), (∀ v, ∃ n, hoFV ρ v = hoF n) → ∀ v, amSafe b k (hoFV ρ v) := by
  intro b k ρ hf v
  obtain ⟨n,hn⟩ := hf v
  rw [hn]; trivial

theorem am_line_run : ∀ {st es ns}, HoRun suModel st es ns → ∀ f ∈ st, amLine es f := by
  intro st es ns hr
  have mono : ∀ {es f} {e : SuEvent}, amLine es f → amLine (es ++ [e]) f := by
    intro es f e h c s k a p he
    obtain ⟨b,⟨e',hm,hb⟩,hh⟩ := h c s k a p he
    exact ⟨b,⟨e',List.mem_append_left _ hm,hb⟩,hh⟩
  induction hr with
  | nil => simp
  | step r σ ρ rest hr hv hρ hrun hs hp ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact mono (ih _ (by rw [hs]; exact Multiset.mem_add.mpr (.inr hf)))
    · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hf
      by_cases h : amCNRule r
      · exact am_cn_special hrun r ρ (ag_mem_prem hs hp) h g hg
      · rcases am_cn_copy r hr (am_cn_names r hr h) g hg with h | ⟨d,hd,he⟩
        · intro c s k a p hh
          have he := am_data_eval ρ g
          rw [h] at he
          have hh' := he.symm.trans hh
          change ([] : List HoV) = _ at hh'
          contradiction
        · have he' : amData (suEval ρ g) = amData (suEval ρ d) := (am_data_eval ρ g).trans ((congrArg (List.map (suModel.eval ρ)) he).trans (am_data_eval ρ d).symm)
          intro c s k a p hh
          exact mono (ih _ (ag_mem_prem hs hp d hd)) c s k a p (he'.symm.trans hh)
  | fresh n hr hn ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact mono (ih f hf)
    · obtain rfl := Multiset.mem_singleton.mp hf
      intro c s k a p h; contradiction

theorem am_sess_sources : ∀ r ∈ thy.protocol, r = rule_init_UE ∨ r = rule_init_next_handover ∨ r = hoFwd false ∨ r = hoFwd true ∨ ∀ f ∈ r.concs, f.symbol.name ≠ "Session_key" := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with h|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
  · have h := (am_rule_list r).mp h
    simp only [hjRules,List.mem_cons,List.not_mem_nil,or_false] at h
    repeat' first | (rcases h with h|h; try subst r) | subst r
    all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (.inl rfl))) | exact .inr (.inr (.inr (.inr (by decide))))
  all_goals right; right; right; right; intro g hg; obtain rfl := Multiset.mem_singleton.mp hg; first | decide | exact (by decide : "K" ≠ "Session_key")

def amTagAt {A : Type} (a : List HoV) (i : Nat) (fallback : A) (get : HoV → A) : A := ((a[i]?).map get).getD fallback
def amTagName (a : List HoV) (i : Nat) : String := amTagAt a i "" (fun x => match x with | .pair (.atom (.pub tag)) _ => tag | _ => "")
def amLift (es fs : List SuEvent) := ∀ e ∈ es, e ∈ fs

def amConcrete : Prop := ∀ {st tr ns}, Run thy.equations thy.sig thy.protocol st tr ns → ∀ (p q r u : Dom thy.sig .msg) (i j : Nat),
  agAt tr i (suTagF "Secret" "K_AMF" [] q.1) → agAt tr j (wFact "KeyDerived" [wPair (wP "K_AMF") q.1,p.1,r.1,u.1]) →
  (((¬ ∃ k, agAt tr k (kFact q.1)) ∨ (∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (suTagF "Rev" "K_AMF" [X.1] q.1) ∧ agAt tr i (wFact "Honest" [X.1]))) ∨ (∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (suTagF "Rev" "K_AMF" [X.1] r.1) ∧ agAt tr i (wFact "Honest" [X.1]))) ∨
  ((∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (suTagF "Rev" "K_SEAF" [X.1] p.1) ∧ agAt tr i (wFact "Honest" [X.1])) ∧ ((∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (suTagF "Rev" "SUPI" [X.1] u.1) ∧ agAt tr i (wFact "Honest" [X.1])) ∨ ∃ (t : Dom thy.sig .msg) (j : Nat), agAt tr j (wFact "SendSUCI" [u.1,t.1]) ∧ ∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (suTagF "Rev" "SK_HN" [X.1] t.1)))

theorem am_release : ∀ {st es ns}, HoRun suModel st es ns → ∀ (ρ : Var → HoV), suHasPrem ρ seRelease st → ∃ b k, AmBootIn b es ∧ hoMV ρ "K_AMF" = hoAT b k ∧ hoFV ρ "CN_ID" = b.core ∧ hoFV ρ "SUPI" = b.supi := by
  intro st es ns hr ρ hp
  obtain ⟨b,hb,hc,hs,ha,hp',k,hk⟩ := am_line_run hr _ (hp seReleasePrem (by decide)) _ _ _ _ _ rfl
  have hpd := am_pdu_run hr _ (hp suReleaseF (by decide)) _ (show hoPduView (suEval ρ suReleaseF) = some (hoSessionPdu ρ) from rfl)
  have hbp := am_boot_pdu hr b hb
  have hu := congrArg HoPdu.supi (am_pdu_once hr hpd hbp hp')
  exact ⟨b,k,hb,hk,hc,hu⟩

theorem am_protocol : ∀ b k (ρ : Var → HoV) r, r ∈ thy.rules → (∃ n, b.seed = hoF n) → (∃ n, b.supi = hoF n) → (∀ v, ∃ n, hoFV ρ v = hoF n) → (r = hoFwd false → ∃ a d, hoMV ρ "NH" = .kdf a d) → (r = rule_reveal_session_key_k_amf → amSafe b k (hoMV ρ "K_AMF")) → amP b k r ρ → amC b k r ρ := by
  intro b k ρ r hr hs hu hfr hnh hkey hp
  obtain ⟨hkdf,hnest,hfresh,hmax⟩ := am_safe_shapes b k hs hu
  have haf := am_select_fresh b k ρ hfr
  have ht : ∀ a c, amSafe b k (.kdf (.kdf a c) (hoFV ρ "TRAN_ID")) := by
    intro a c; obtain ⟨n,hn⟩ := hfr "TRAN_ID"; rw [hn]; exact hfresh a c n
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  repeat' first | (rcases hr with hr|hr; try subst r) | subst r
  all_goals try have hkey' := hkey rfl
  all_goals try obtain ⟨a,d,hnh'⟩ := hnh rfl
  all_goals clear hkey hnh hfr hfresh hs hu
  all_goals unfold amP at hp; unfold amC
  all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,se_split,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hp ⊢
  all_goals simp (config := {decide := true}) [amV,seSlots,suSlots,hoSelect,suEval,agEval,suModel,Model.eval,Model.evalList,suOp,hoOp,List.getElem?_cons_succ,List.forall_mem_cons,hoP] at hp ⊢
  all_goals simp only [hoFV,hoMV,hoP] at *
  all_goals try rw [hnh']
  all_goals try simp only [amSafe.eq_1,amSafe.eq_3,amSafe.eq_4] at hp ⊢
  all_goals first | tauto | (repeat' (first | constructor | solve | assumption | exact haf _ | exact hkdf _ _ _ | exact hnest _ _ _ _ | exact ht _ _ | exact hmax _ _ | trivial); tauto)

theorem am_act_classes : ∀ r ∈ thy.protocol, (r = seRelease ∨ r = hoUERule false ∨ r = hoUERule true ∨ ∀ f ∈ r.acts, f.symbol.name ≠ "Secret") ∧ (r = rule_init_UE ∨ r = rule_init_next_handover ∨ r = hoFwd true ∨ r = hoUERule true ∨ r = hoUERule false ∨ ∀ f ∈ r.acts, f.symbol.name ≠ "KeyDerived") := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with h|rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
  · have h := (am_rule_list r).mp h
    simp only [hjRules,List.mem_cons,List.not_mem_nil,or_false] at h
    repeat' first | (rcases h with h|h; try subst r) | subst r
    all_goals constructor
    all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr (.inl rfl)) | exact .inr (.inr (.inr (.inl rfl))) | exact .inr (.inr (.inr (.inr (.inl rfl)))) | exact .inr (.inr (.inr (by decide))) | exact .inr (.inr (.inr (.inr (.inr (by decide)))))
  all_goals constructor
  all_goals first | (refine .inr (.inr (.inr ?_)); intro g hg; first | (obtain rfl := Multiset.mem_singleton.mp hg; decide) | exact False.elim (Multiset.notMem_zero g hg)) | (refine .inr (.inr (.inr (.inr (.inr ?_)))); intro g hg; first | (obtain rfl := Multiset.mem_singleton.mp hg; decide) | exact False.elim (Multiset.notMem_zero g hg))

theorem am_sess_rule : ∀ {st es ns}, HoRun suModel st es ns → ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV), suHasPrem ρ r st → ∀ f ∈ r.concs, amSession (es ++ [.rule r ρ]) (suEval ρ f) := by
  intro st es ns hr r hr' ρ hp f hf
  have make : ∀ (r : Rule) f b k u, AmBootIn b (es ++ [.rule r ρ]) → suEval ρ f = (⟨⟨"Session_key",false,3⟩,[u,b.core,.pair (hoP "K_AMF") (hoAT b k)]⟩ : AgFact HoV) → amSession (es ++ [.rule r ρ]) (suEval ρ f) := by
    intro r f b k u hb he u' c q h
    rw [he] at h
    simp only [AgFact.mk.injEq,List.cons.injEq,HoV.pair.injEq,and_true,true_and] at h
    obtain ⟨_,rfl,rfl⟩ := h
    exact ⟨b,hb,rfl,k,rfl⟩
  rcases am_sess_sources r hr' with rfl|rfl|hOld|hNew|hh
  · let b : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
    have hb : AmBootIn b (es ++ [.rule rule_init_UE ρ]) := ⟨.rule rule_init_UE ρ,by simp,rfl⟩
    simp only [rule_init_UE,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact make _ _ b false b.supi hb rfl | (intro u c k h; exfalso; have h' := congrArg (fun f : AgFact HoV => f.symbol.name) h; dsimp only [suEval,agEval] at h'; revert h'; decide) | (intro u c k h; have h' := congrArg (fun f : AgFact HoV => amTagName f.args 2) h; exact (by decide : "K_gNB" ≠ "K_AMF") h' |>.elim)
  · let b : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
    have hb : AmBootIn b (es ++ [.rule rule_init_next_handover ρ]) := ⟨.rule rule_init_next_handover ρ,by simp,rfl⟩
    simp only [rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact make _ _ b false b.supi hb rfl | (intro u c k h; exfalso; have h' := congrArg (fun f : AgFact HoV => f.symbol.name) h; dsimp only [suEval,agEval] at h'; revert h'; decide) | (intro u c k h; have h' := congrArg (fun f : AgFact HoV => amTagName f.args 2) h; exact (by decide : "K_gNB" ≠ "K_AMF") h' |>.elim)
  · subst r
    change f ∈ rule_cn_fwd_ho_req_hkd_old_kamf.concs at hf
    simp only [rule_cn_fwd_ho_req_hkd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | (intro u c k h; exfalso; have h' := congrArg (fun f : AgFact HoV => f.symbol.name) h; dsimp only [suEval,agEval] at h'; revert h'; decide) | (intro u c k h; have h' := congrArg (fun f : AgFact HoV => amTagName f.args 2) h; exact (by decide : "K_gNB" ≠ "K_AMF") h' |>.elim)
  · subst r
    obtain ⟨b,⟨e,he,hb⟩,hc,hs,ha,hp',hk,hnh⟩ := am_inputs hr ρ true hp
    have hb' : AmBootIn b (es ++ [.rule (hoFwd true) ρ]) := ⟨e,List.mem_append_left _ he,hb⟩
    change f ∈ rule_cn_fwd_ho_req_hkd_new_kamf.concs at hf
    simp only [rule_cn_fwd_ho_req_hkd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | (intro u c k h; exfalso; have h' := congrArg (fun f : AgFact HoV => f.symbol.name) h; dsimp only [suEval,agEval] at h'; revert h'; decide) | (intro u c k h; have h' := congrArg (fun f : AgFact HoV => amTagName f.args 2) h; exact (by decide : "K_gNB" ≠ "K_AMF") h' |>.elim) | (apply make _ _ b true (hoFV ρ "SUPI") hb'; change (⟨_,[hoFV ρ "SUPI",hoFV ρ "CN_ID",.pair (hoP "K_AMF") (hoNew (hoMV ρ "K_AMF"))]⟩ : AgFact HoV) = _; rw [hc,hk]; rfl)
  · intro u c k h
    exact (hh f hf (congrArg (fun f : AgFact HoV => f.symbol.name) h)).elim

theorem am_secret : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, ∀ q, amSec q ∈ suActs e → amSecretData es e q ∧ (∀ b k, AmBootIn b es → q = hoAT b k → suO es b.supi) := by
  intro st es ns hr e he q hq
  rcases su_events_rule hr e he with ⟨n,rfl⟩|⟨s,ps,cs,r,ρ,hpr,hm,rfl,hr',hp⟩
  · exact False.elim (Multiset.notMem_zero _ hq)
  obtain ⟨f,hf,hh⟩ := Multiset.mem_map.mp hq
  have hn : f.symbol.name = "Secret" := congrArg (fun f : AgFact HoV => f.symbol.name) hh
  have ht := congrArg (fun f : AgFact HoV => amTagName f.args 0) hh
  rcases (am_act_classes r hr').1 with rfl|h|h|h
  · have hdata : f.args = [wPair (wP "K_AMF") (hoMVar "K_AMF")] := by
      simp only [seRelease,rule_cn_rcv_ue_context_release_complete,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      repeat' first | (rcases hf with hf|hf; try subst f) | subst f
      all_goals first | rfl | (exfalso; dsimp only at hn; revert hn; decide) | exact ((by decide : "K_SEAF" ≠ "K_AMF") ht).elim | exact ((by decide : "K_gNB_star" ≠ "K_AMF") ht).elim | exact ((by decide : "SUPI" ≠ "K_AMF") ht).elim
    have eq : q = hoMV ρ "K_AMF" := by
      have hx := congrArg (fun f : AgFact HoV => f.args) hh
      change f.args.map (suModel.eval ρ) = [.pair (hoP "K_AMF") q] at hx
      rw [hdata] at hx
      exact (HoV.pair.inj (List.cons.inj hx).1).2.symm
    obtain ⟨b,k,⟨d,hd,hboot⟩,hk,hc,hu⟩ := am_release hpr ρ hp
    have hb : AmBootIn b es := ⟨d,hm d hd,hboot⟩
    refine ⟨⟨b,k,hb,eq.trans hk,?_,?_⟩,?_⟩
    · rw [← hc]; exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "CN_ID"],(by decide : _ ∈ seRelease.acts),rfl⟩
    · rw [← hu]; exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "SUPI"],(by decide : _ ∈ seRelease.acts),rfl⟩
    · intro b' k' hb' hq'
      have hsu : suO es b.supi := by
        apply (su_secret_owner hr _ he b.supi ?_).1
        rw [← hu]
        exact Multiset.mem_map.mpr ⟨suTagF "Secret" "SUPI" [] (hoFVar "SUPI"),(by decide : _ ∈ seRelease.acts),rfl⟩
      have hbEq := (am_key_match hr b' b k' k hb' hb (hq'.symm.trans (eq.trans hk))).1
      exact hbEq.symm ▸ hsu
  · subst r
    change f ∈ rule_ue_rcv_ho_cmd_old_kamf.acts at hf
    simp only [rule_ue_rcv_ho_cmd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals exfalso
    all_goals first | (dsimp only at hn; revert hn; decide) | exact (by decide : "K_gNB" ≠ "K_AMF") ht
  · subst r
    change f ∈ rule_ue_rcv_ho_cmd_new_kamf.acts at hf
    simp only [rule_ue_rcv_ho_cmd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals exfalso
    all_goals first | (dsimp only at hn; revert hn; decide) | exact (by decide : "K_gNB" ≠ "K_AMF") ht
  · exact (h f hf hn).elim

theorem am_session_run : ∀ {st es ns}, HoRun suModel st es ns → ∀ f ∈ st, amSession es f := by
  intro st es ns hr
  have mono : ∀ {es f} {e : SuEvent}, amSession es f → amSession (es ++ [e]) f := by
    intro es f e h u c k hh
    obtain ⟨b,⟨d,hd,hb⟩,hc⟩ := h u c k hh
    exact ⟨b,⟨d,List.mem_append_left _ hd,hb⟩,hc⟩
  induction hr with
  | nil => simp
  | step r σ ρ rest hr hv hρ hrun hs hp ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact mono (ih _ (by rw [hs]; exact Multiset.mem_add.mpr (.inr hf)))
    · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hf
      exact am_sess_rule hrun r hr ρ (ag_mem_prem hs hp) g hg
  | fresh n hr hn ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact mono (ih f hf)
    · obtain rfl := Multiset.mem_singleton.mp hf
      intro u c k h
      exact ((by decide : "Fr" ≠ "Session_key") (congrArg (fun f : AgFact HoV => f.symbol.name) h)).elim

theorem am_formula : amConcrete → thy.AllTraces lemma_secret_k_amf := by
  intro hc n tr htr had θ
  obtain ⟨st,trl,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).mp htr
  have hlen := congrArg List.length ht
  simp at hlen
  subst n
  have htv : tr = Trace.ofLists trl := Vector.toList_inj.mp (ht.trans (Trace.ofLists_toList _).symm)
  subst tr
  simp only [lemma_secret_k_amf,Formula.sat]
  intro p q r u i j hh
  obtain ⟨hi,hj⟩ := hh
  obtain ⟨ni,hti,hi⟩ := (Formula.sat_act ..).mp (show wxSat trl (suTagF "Secret" "K_AMF" [] (hoMVar "q")) "i" _ from hi)
  obtain ⟨nj,htj,hj⟩ := (Formula.sat_act ..).mp (show wxSat trl (wFact "KeyDerived" [wPair (wP "K_AMF") (hoMVar "q"),hoMVar "p",hoMVar "r",hoMVar "s"]) "j" _ from hj)
  rcases hc hr p q r u ni nj hi hj with ((h | ⟨x,k,hk,hh⟩) | ⟨x,k,hk,hh⟩) | ⟨⟨x,k,hk,hh⟩,⟨y,l,hl,hy⟩ | ⟨t,l,hl,y,m,hm⟩⟩
  · left; left; left
    rintro ⟨k,hk⟩
    obtain ⟨m,_,hm⟩ := (Formula.sat_act ..).mp (show wxSat trl (kFact (hoMVar "q")) "k" _ from hk)
    exact h ⟨m,hm⟩
  · refine .inl (.inl (.inr ⟨x,wTime k,?_,?_⟩))
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_AMF" [hoMVar "X"] (hoMVar "q")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
  · refine .inl (.inr ⟨x,wTime k,?_,?_⟩)
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_AMF" [hoMVar "X"] (hoMVar "r")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
  · refine .inr ⟨⟨x,wTime k,?_,?_⟩,.inl ⟨y,wTime l,?_,?_⟩⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_SEAF" [hoMVar "X"] (hoMVar "p")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "SUPI" [hoMVar "X"] (hoMVar "s")) "j" _).mpr ⟨l,rfl,hl⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hy⟩
  · refine .inr ⟨⟨x,wTime k,?_,?_⟩,.inr ⟨t,wTime l,?_,y,wTime m,?_⟩⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_SEAF" [hoMVar "X"] (hoMVar "p")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
    · exact (Formula.sat_act _ _ trl (wFact "SendSUCI" [hoMVar "s",hoMVar "t"]) "j" _).mpr ⟨l,rfl,hl⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "SK_HN" [hoMVar "X"] (hoMVar "t")) "k" _).mpr ⟨m,rfl,hm⟩

theorem am_derived : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, ∀ p q r u, amDeriv p q r u ∈ suActs e → amDerivData es p q r u := by
  intro st es ns hr e he p q v u hq
  rcases su_events_rule hr e he with ⟨n,rfl⟩|⟨s,ps,cs,r,ρ,hpr,hm,rfl,hr',hp⟩
  · exact False.elim (Multiset.notMem_zero _ hq)
  obtain ⟨f,hf,hh⟩ := Multiset.mem_map.mp hq
  have hn : f.symbol.name = "KeyDerived" := congrArg (fun f : AgFact HoV => f.symbol.name) hh
  have ht := congrArg (fun f : AgFact HoV => amTagName f.args 0) hh
  have make : ∀ (b : HoBoot HoV) k, AmBootIn b es → suEval ρ f = amDeriv b.seed (hoAT b k) (amKey b) b.supi → amDerivData es p q v u := by
    intro b k hb h
    have h' := congrArg (fun f : AgFact HoV => f.args) (hh.symm.trans h)
    change [.pair (hoP "K_AMF") q,p,v,u] = [.pair (hoP "K_AMF") (hoAT b k),b.seed,amKey b,b.supi] at h'
    simp only [List.cons.injEq,HoV.pair.injEq,true_and,and_true] at h'
    exact ⟨b,k,hb,h'.2.1,h'.1,h'.2.2.1,h'.2.2.2⟩
  rcases (am_act_classes r hr').2 with rfl|rfl|h|h|h|h
  · let b : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
    have hb : AmBootIn b es := ⟨.rule rule_init_UE ρ,he,rfl⟩
    simp only [rule_init_UE,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals first | exact make b false hb rfl | (exfalso; dsimp only at hn; revert hn; decide) | exact ((by decide : "K_gNB" ≠ "K_AMF") ht).elim
  · let b : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
    have hb : AmBootIn b es := ⟨.rule rule_init_next_handover ρ,he,rfl⟩
    simp only [rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals first | exact make b false hb rfl | (exfalso; dsimp only at hn; revert hn; decide) | exact ((by decide : "K_gNB" ≠ "K_AMF") ht).elim
  · subst r
    obtain ⟨b,⟨e,he,hb⟩,hc,hs,ha,hp',hk,hnh⟩ := am_inputs hpr ρ true hp
    have hb' : AmBootIn b es := ⟨e,hm e he,hb⟩
    have hpd := am_pdu_run hpr _ (hp suReleaseF (by decide)) _ (show hoPduView (suEval ρ suReleaseF) = some (hoSessionPdu ρ) from rfl)
    have hpu : hoFV ρ "SUPI" = b.supi := congrArg HoPdu.supi (am_pdu_once hpr hpd (am_boot_pdu hpr b ⟨e,he,hb⟩) hp')
    change f ∈ rule_cn_fwd_ho_req_hkd_new_kamf.acts at hf
    simp only [rule_cn_fwd_ho_req_hkd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals first | (exfalso; dsimp only at hn; revert hn; decide) | (apply make b true hb'; change amDeriv (hoFV ρ "K_SEAF") (hoNew (hoMV ρ "K_AMF")) (hoMV ρ "K_AMF") (hoFV ρ "SUPI") = _; rw [hs,hk,hpu]; rfl)
  · subst r
    let g := wFact "St_1_UE" [hoFVar "SUPI",hoFVar "GUTI_5G",hoFVar "K_SEAF_initial",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB",hoMVar "NH",hoMVar "NCC",hoFVar "SRAN_ID",hoFVar "CN_ID",hoFVar "HN_ID"]
    obtain ⟨b,⟨e,he,hb⟩,hrel⟩ := am_startup_run hpr _ (hp g (by decide)) (by change "St_1_UE" ∈ _; decide)
    have hrel' : hoFV ρ "SUPI" = b.supi ∧ hoFV ρ "GUTI_5G" = hoFV ρ "GUTI_5G" ∨ False := .inl ⟨hrel.1,rfl⟩
    have hu : hoFV ρ "SUPI" = b.supi := hrel.1
    have hs : hoFV ρ "K_SEAF" = b.seed := hrel.2.1
    have hk : hoMV ρ "K_AMF" = amKey b := hrel.2.2.1
    have hb' : AmBootIn b es := ⟨e,hm e he,hb⟩
    change f ∈ rule_ue_rcv_ho_cmd_new_kamf.acts at hf
    simp only [rule_ue_rcv_ho_cmd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals first | (exfalso; dsimp only at hn; revert hn; decide) | exact ((by decide : "K_gNB_star" ≠ "K_AMF") ht).elim | (apply make b true hb'; change amDeriv (hoFV ρ "K_SEAF") (hoNew (hoMV ρ "K_AMF")) (hoMV ρ "K_AMF") (hoFV ρ "SUPI") = _; rw [hs,hk,hu]; rfl)
  · subst r
    change f ∈ rule_ue_rcv_ho_cmd_old_kamf.acts at hf
    simp only [rule_ue_rcv_ho_cmd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals exfalso
    all_goals first | (dsimp only at hn; revert hn; decide) | exact (by decide : "K_gNB_star" ≠ "K_AMF") ht
  · exact (h f hf hn).elim

theorem am_reveal_safe : ∀ {s ps cs st es ns}, HoRun suModel s ps cs → HoRun suModel st es ns → amLift ps es → ∀ b k, AmBootIn b es → amNoAmf es b k → ∀ (ρ : Var → HoV), HoEvent.rule rule_reveal_session_key_k_amf ρ ∈ es → suHasPrem ρ rule_reveal_session_key_k_amf s → amSafe b k (hoMV ρ "K_AMF") := by
  intro s ps cs st es ns hp hr hm b k hb hn ρ he hpre
  let f : Fact := wFact "Session_key" [hoFVar "SUPI",hoFVar "CN_ID",wPair (wP "K_AMF") (hoMVar "K_AMF")]
  obtain ⟨d,⟨e,hem,hed⟩,hd,l,hl⟩ := am_session_run hp _ (hpre f (by decide)) _ _ _ rfl
  have hd' : AmBootIn d es := ⟨e,hm e hem,hed⟩
  have hrev : amRAmf d.core (hoAT d l) ∈ suActs (.rule rule_reveal_session_key_k_amf ρ) := by
    rw [← hd, ← hl]
    exact Multiset.mem_map.mpr ⟨suTagF "Rev" "K_AMF" [hoFVar "CN_ID"] (hoMVar "K_AMF"),(by decide : _ ∈ rule_reveal_session_key_k_amf.acts),rfl⟩
  have hbase : hoAT d l ≠ amKey b := by
    intro h
    have hh := (am_key_match hr d b l false hd' hb h).1
    subst d
    exact hn.1 _ he (h ▸ hrev)
  have hnew : k = true → hoAT d l ≠ amNKey b := by
    intro hk h
    have hh := (am_key_match hr d b l true hd' hb h).1
    subst d
    exact hn.2 hk _ he (h ▸ hrev)
  change hoMV ρ "K_AMF" = hoAT d l at hl
  rw [hl]
  cases l <;> exact ⟨hbase,hnew⟩

theorem am_run_safe : ∀ {s ps cs st es ns}, HoRun suModel s ps cs → HoRun suModel st es ns → amLift ps es → ∀ b k, AmBootIn b es → suO es b.supi → amNoRevs es b k → ∀ f ∈ s, amV b k f := by
  intro s ps cs st es ns hp hr hm b k hb hu hn
  obtain ⟨hseed,hsupi,hboot⟩ := am_boot_views hr b hb
  induction hp with
  | nil => simp
  | fresh n hp hns ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact ih (fun e he => hm e (List.mem_append_left _ he)) f hf
    · obtain rfl := Multiset.mem_singleton.mp hf
      exact fun x hx => (List.not_mem_nil hx).elim
  | @step s ps ns r σ ρ rest hp hσ hρ h hs hpers ih =>
    intro f hf
    have hm' : amLift ps es := fun e he => hm e (List.mem_append_left _ he)
    have he : HoEvent.rule r ρ ∈ es := hm _ (by simp)
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact ih hm' f (hs ▸ Multiset.mem_add.mpr (.inr hf))
    · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hf
      have hpr : suHasPrem ρ r s := ag_mem_prem hs hpers
      have hps : amP b k r ρ := fun f hf => ih hm' _ (hpr f hf)
      have hav := ag_val_fresh suModel hσ hρ
      have hcc : amC b k r ρ := by
        rcases hp with hp | hp
        · apply am_protocol b k ρ r hp hseed hsupi hav _ _ hps
          · intro heq; subst r
            obtain ⟨d,_,_,_,_,_,_,hd⟩ := am_inputs h ρ false hpr
            exact ⟨_,_,hd⟩
          · intro heq; subst r
            exact am_reveal_safe h hr hm' b k hb hn.1 ρ he hpr
        · apply am_md b k ρ r hp hav _ _ hps
          · obtain ⟨n,hn⟩ := agPub_of_val hσ ⟨"x.0",.pub⟩ rfl
            exact ⟨n,(hρ _).trans (congrArg (suModel.eval ρ) hn)⟩
          · intro f hf; subst r
            exact am_hard_atoms h hr hm' b hb hu hn.2 ρ f hpr
      exact hcc g hg

theorem am_match_secret : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, ∀ e' ∈ es, ∀ p q r u, amSec q ∈ suActs e → amDeriv p q r u ∈ suActs e' → ∃ b k, AmBootIn b es ∧ p = b.seed ∧ q = hoAT b k ∧ r = amKey b ∧ u = b.supi ∧ amHon b.core ∈ suActs e ∧ amHon b.supi ∈ suActs e ∧ suO es b.supi := by
  intro st es ns hr e he e' he' p q r u ha hd
  obtain ⟨⟨b,k,hb,hk,hc,hu⟩,ho⟩ := am_secret hr e he q ha
  obtain ⟨d,l,hd',hp,hl,hr',hu'⟩ := am_derived hr e' he' p q r u hd
  obtain ⟨heq,hkl⟩ := am_key_match hr d b l k hd' hb (hl.symm.trans hk)
  subst d
  exact ⟨b,k,hb,hp,hk,hr',hu',hc,hu,ho b k hb hk⟩

theorem am_no_known : ∀ {st es ns}, HoRun suModel st es ns → ∀ b k, AmBootIn b es → suO es b.supi → amNoRevs es b k → ∀ e ∈ es, (⟨⟨"K",true,1⟩,[hoAT b k]⟩ : AgFact HoV) ∉ suActs e := by
  intro st es ns hr b k hb hu hn e he hk
  rcases su_events_rule hr e he with ⟨n,rfl⟩ | ⟨s,ps,cs,r,ρ,hp,hm,rfl,hr',hpr⟩
  · exact Multiset.notMem_zero _ hk
  obtain ⟨_,heq,rfl⟩ := su_known_rule r hr' ρ (hoAT b k) hk
  have hv := am_run_safe hp hr hm b k hb hu hn _ (hpr (kFact (MD.x 0)) (by decide))
  have ht : amSafe b k (ρ ⟨"x.0",.msg⟩) := hv _ List.mem_cons_self
  rw [heq] at ht
  cases k
  · exact ht.1 rfl
  · exact ht.2 rfl rfl

theorem am_reveal_back : ∀ {st tr ns} {es : List SuEvent}, Run thy.equations thy.sig thy.protocol st tr ns → es.map suActs = tr.map (fun as : List Fact => suInst suEnv (as : Multiset Fact)) → ∀ e (i : Nat), es[i]? = some e → ∀ (p : Dom thy.sig .msg) tag c, amHon c ∈ suActs e → (∃ e' ∈ es, hoAFact "Rev" [c,.pair (hoP tag) (suModel.eval suEnv p.1)] ∈ suActs e') → ∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (suTagF "Rev" tag [X.1] p.1) ∧ agAt tr i (wFact "Honest" [X.1]) := by
  intro st tr ns es hr ht e i hi p tag c hc ⟨d,hd,hrev⟩
  obtain ⟨j,hj⟩ := List.getElem?_of_mem hd
  obtain ⟨X,hX,hj'⟩ := su_rev_concrete hr ht tag p c j d hj hrev
  refine ⟨X,j,hj',?_⟩
  apply su_read_good hr ht hi (su_dom_facts "Honest" [X])
  change amHon (suModel.eval suEnv X.1) ∈ suActs e
  rwa [hX]

def ggSafe (b : HoBoot HoV) : HoV → Prop
  | .pair a d => ggSafe b a ∧ ggSafe b d
  | .kdf a d => HoV.kdf a d ≠ hoBootGnb b
  | .enc a _ | .aenc a _ => ggSafe b a
  | _ => True

def ggV (b : HoBoot HoV) (f : AgFact HoV) : Prop :=
  let a := f.args
  let ok := ggSafe b
  match f.symbol.name, a with
  | "Session_key", [u,_,.pair tag key] => ok key ∨ (tag = hoP "K_gNB" ∧ u = b.supi)
  | n, _ => ∀ x ∈ (if n ∈ (["Out","In","K","CN","NG_RAN","N2","SndS","Sec","RcvS","St_4_TRAN"] : List String) then a else hoSelect a (seSlots n)), ok x

def ggP (b : HoBoot HoV) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.prems, ggV b (suEval ρ f)
def ggC (b : HoBoot HoV) (r : Rule) (ρ : Var → HoV) := ∀ f ∈ r.concs, ggV b (suEval ρ f)
def ggSec (q : HoV) := hoAFact "Secret" [.pair (hoP "K_gNB") q]
def ggDeriv (p q r u : HoV) := hoAFact "KeyDerived" [.pair (hoP "K_gNB") r,p,q,u]
def ggRev (u r : HoV) := hoAFact "Rev" [u,.pair (hoP "K_gNB") r]
def ggNo (es : List SuEvent) (b : HoBoot HoV) := ∀ e ∈ es, ggRev b.supi (hoBootGnb b) ∉ suActs e
def ggState := wFact "St_1_UE" [hoFVar "SUPI",hoFVar "GUTI_5G",hoFVar "K_SEAF_initial",hoFVar "K_SEAF",hoMVar "K_AMF",hoMVar "K_gNB",hoMVar "NH",hoMVar "NCC",hoFVar "SRAN_ID",hoFVar "CN_ID",hoFVar "HN_ID"]

theorem gg_safe_ops : ∀ b f xs, (∀ x ∈ xs, ggSafe b x) → (∀ x ∈ xs, amSafe b false x) → ggSafe b (suOp f xs) := by
  intro b f xs hx hm
  unfold suOp
  split
  · rename_i a j c
    split
    · exact hx (.aenc a (.pk j)) List.mem_cons_self
    · trivial
  · rename_i hskip
    unfold hoOp
    split
    · exact ⟨hx _ List.mem_cons_self,hx _ (by simp)⟩
    · rename_i a d; exact (hx (.pair a d) List.mem_cons_self).1
    · rename_i a d; exact (hx (.pair a d) List.mem_cons_self).2
    · rename_i a d
      change HoV.kdf a d ≠ hoBootGnb b
      intro h
      have ha := hm a List.mem_cons_self
      rw [(HoV.kdf.inj h).1] at ha
      exact ha.1 rfl
    · rename_i a d; exact hx a List.mem_cons_self
    · rename_i a d; exact hx a List.mem_cons_self
    · trivial
    · rename_i a j c; split
      · exact hx (.enc a j) List.mem_cons_self
      · trivial
    · exact (hskip _ _ _ rfl rfl).elim
    · trivial

theorem gg_shapes : ∀ b, (∃ n, b.seed = hoF n) → (∀ a d e, ggSafe b (.kdf a (.kdf d e))) ∧ (∀ a d n, ggSafe b (.kdf (.kdf a d) (hoF n))) ∧ (∀ a d e j, ggSafe b (.kdf (.kdf (.kdf a d) e) j)) ∧ (∀ a, ggSafe b (.kdf a (hoP "0x01"))) ∧ (∀ a d, ggSafe b (.kdf (hoF a) (hoF d))) ∧ (∀ a d, ggSafe b (hoGnb (hoBase a d)) ∨ d = b.supi) := by
  intro b hs
  obtain ⟨n,hn⟩ := hs
  have he : hoBootGnb b = .kdf (.kdf (hoF n) b.supi) (hoP "MAX_NAS_COUNT") := by simp only [hoBootGnb,hoGnb,hoBase,hn]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro a d e; simp [ggSafe,he,hoP]
  · intro a d j; simp [ggSafe,he,hoF,hoP]
  · intro a d e j; simp [ggSafe,he,hoF]
  · intro a; simp [ggSafe,he,hoP]
  · intro a d; simp [ggSafe,he,hoF,hoP]
  · intro a d
    by_cases h : d = b.supi
    · exact .inr h
    · exact .inl (fun heq => h ((HoV.kdf.inj (HoV.kdf.inj heq).1).2))

theorem gg_md : ∀ b (ρ : Var → HoV) r, r ∈ MD.MDRules thy.sig → (∀ n, ∃ m, hoFV ρ n = hoF m) → (∃ n, ρ ⟨"x.0",.pub⟩ = hoP n) → amP b false r ρ → ggP b r ρ → ggC b r ρ := by
  intro b ρ r hr hfr hpub hm hp
  have hc : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, MD.fn f = r := by
    simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc] using hr
  rcases hc with rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    exact hp (wFact "Out" [MD.x 0]) (by decide)
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    exact hp (kFact (MD.x 0)) (by decide)
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    obtain ⟨n,hn⟩ := hfr "x.0"
    change ∀ x : HoV, x ∈ [hoFV ρ "x.0"] → ggSafe b x
    rw [hn]; intro x hx; rw [List.mem_singleton.mp hx]; trivial
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    obtain ⟨n,hn⟩ := hpub
    change ∀ x : HoV, x ∈ [ρ ⟨"x.0",.pub⟩] → ggSafe b x
    rw [hn]; intro x hx; rw [List.mem_singleton.mp hx]; trivial
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    change ∀ x : HoV, x ∈ [suModel.eval ρ (.app fn (MD.args fn.arity))] → ggSafe b x
    intro x hx; rw [List.mem_singleton.mp hx, Model.eval_app suModel ρ]
    apply gg_safe_ops b fn
    · intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact hp (kFact t) (Multiset.mem_coe.mpr (List.mem_map_of_mem ht)) _ List.mem_cons_self
    · intro x hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
      exact hm (kFact t) (Multiset.mem_coe.mpr (List.mem_map_of_mem ht)) _ List.mem_cons_self

theorem gg_secret : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, ∀ q, ggSec q ∈ suActs e → ∃ b, AmBootIn b es ∧ q = hoBootGnb b ∧ amHon b.core ∈ suActs e ∧ amHon b.supi ∈ suActs e ∧ suO es b.supi := by
  intro st es ns hr e he q hq
  rcases su_events_rule hr e he with ⟨n,rfl⟩|⟨s,ps,cs,r,ρ,hpr,hm,rfl,hr',hp⟩
  · exact False.elim (Multiset.notMem_zero _ hq)
  obtain ⟨f,hf,hh⟩ := Multiset.mem_map.mp hq
  have hn : f.symbol.name = "Secret" := congrArg (fun f : AgFact HoV => f.symbol.name) hh
  have ht : amTagName (suEval ρ f).args 0 = "K_gNB" := congrArg (fun f : AgFact HoV => amTagName f.args 0) hh
  have hmaker : (∀ x, x ∈ r.acts → x.symbol.name = "Secret" → x.args = [wPair (wP "K_gNB") (hoMVar "K_gNB")]) → (ggState ∈ r.prems) → wFact "Honest" [hoFVar "CN_ID"] ∈ r.acts → wFact "Honest" [hoFVar "SUPI"] ∈ r.acts → ∃ b, AmBootIn b es ∧ q = hoBootGnb b ∧ amHon b.core ∈ suActs (.rule r ρ) ∧ amHon b.supi ∈ suActs (.rule r ρ) ∧ suO es b.supi := by
    intro hd hst hc hu
    have eq : q = hoMV ρ "K_gNB" := by
      have hx := congrArg (fun f : AgFact HoV => f.args) hh
      change f.args.map (suModel.eval ρ) = [.pair (hoP "K_gNB") q] at hx
      rw [hd f hf hn] at hx
      exact (HoV.pair.inj (List.cons.inj hx).1).2.symm
    obtain ⟨b,⟨d,hd',hb⟩,hl⟩ := am_startup_run hpr _ (hp ggState hst) (by change "St_1_UE" ∈ _; decide)
    have hs : hoFV ρ "SUPI" = b.supi := hl.1
    have hg : hoMV ρ "K_gNB" = hoBootGnb b := hl.2.2.2.1
    have hcore : hoFV ρ "CN_ID" = b.core := hl.2.2.2.2.2.2.2
    refine ⟨b,⟨d,hm d hd',hb⟩,eq.trans hg,?_,?_,?_⟩
    · rw [← hcore]; exact Multiset.mem_map.mpr ⟨_,hc,rfl⟩
    · rw [← hs]; exact Multiset.mem_map.mpr ⟨_,hu,rfl⟩
    · have hf' := su_hist_run hpr _ (hp ggState hst)
      change ∀ x : HoV, some (hoFV ρ "SUPI") = some x → suO ps x at hf'
      obtain ⟨τ,hτ,hτ'⟩ := hf' b.supi (congrArg some hs)
      exact ⟨τ,hm _ hτ,hτ'⟩
  rcases (am_act_classes r hr').1 with rfl|h|h|h
  · simp only [seRelease,rule_cn_rcv_ue_context_release_complete,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals exfalso
    all_goals first | (revert hn; decide) | exact ((by decide : "K_SEAF" ≠ "K_gNB") ht) | exact ((by decide : "K_AMF" ≠ "K_gNB") ht) | exact ((by decide : "K_gNB_star" ≠ "K_gNB") ht) | exact ((by decide : "SUPI" ≠ "K_gNB") ht)
  · subst r
    apply hmaker _ (by decide) (by decide) (by decide)
    intro x hx hn'
    simp only [hoUERule, Bool.false_eq_true, if_false, rule_ue_rcv_ho_cmd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hx
    repeat' first | (rcases hx with hx|hx; try subst x) | subst x
    all_goals first | rfl | (exfalso; revert hn'; decide)
  · subst r
    apply hmaker _ (by decide) (by decide) (by decide)
    intro x hx hn'
    change x ∈ rule_ue_rcv_ho_cmd_new_kamf.acts at hx
    simp only [rule_ue_rcv_ho_cmd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hx
    repeat' first | (rcases hx with hx|hx; try subst x) | subst x
    all_goals first | rfl | (exfalso; revert hn'; decide)
  · exact (h f hf hn).elim

theorem gg_derived : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, ∀ p q r u, ggDeriv p q r u ∈ suActs e → ∃ b, AmBootIn b es ∧ p = b.seed ∧ q = amKey b ∧ r = hoBootGnb b ∧ u = b.supi ∧ amDeriv p q q u ∈ suActs e := by
  intro st es ns hr e he p q v u hv
  rcases su_events_rule hr e he with ⟨n,rfl⟩|⟨s,ps,cs,r,ρ,hpr,hm,rfl,hr',hp⟩
  · exact False.elim (Multiset.notMem_zero _ hv)
  obtain ⟨f,hf,hh⟩ := Multiset.mem_map.mp hv
  have hn : f.symbol.name = "KeyDerived" := congrArg (fun f : AgFact HoV => f.symbol.name) hh
  have ht : amTagName (suEval ρ f).args 0 = "K_gNB" := congrArg (fun f : AgFact HoV => amTagName f.args 0) hh
  have make : ∀ b, AmBootIn b es → suEval ρ f = ggDeriv b.seed (amKey b) (hoBootGnb b) b.supi → amDeriv b.seed (amKey b) (amKey b) b.supi ∈ suActs (.rule r ρ) → ∃ b, AmBootIn b es ∧ p = b.seed ∧ q = amKey b ∧ v = hoBootGnb b ∧ u = b.supi ∧ amDeriv p q q u ∈ suActs (.rule r ρ) := by
    intro b hb h hd
    have h' := congrArg (fun f : AgFact HoV => f.args) (hh.symm.trans h)
    change [.pair (hoP "K_gNB") v,p,q,u] = [.pair (hoP "K_gNB") (hoBootGnb b),b.seed,amKey b,b.supi] at h'
    simp only [List.cons.injEq,HoV.pair.injEq,true_and,and_true] at h'
    exact ⟨b,hb,h'.2.1,h'.2.2.1,h'.1,h'.2.2.2,by rwa [h'.2.1,h'.2.2.1,h'.2.2.2]⟩
  let af := wFact "KeyDerived" [wPair (wP "K_AMF") (wKdf (hoFVar "K_SEAF") (hoFVar "SUPI")),hoFVar "K_SEAF",wKdf (hoFVar "K_SEAF") (hoFVar "SUPI"),hoFVar "SUPI"]
  rcases (am_act_classes r hr').2 with rfl|rfl|h|h|h|h
  · let b : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "SRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
    have hb : AmBootIn b es := ⟨.rule rule_init_UE ρ,he,rfl⟩
    have ha : amDeriv b.seed (amKey b) (amKey b) b.supi ∈ suActs (.rule rule_init_UE ρ) :=
      Multiset.mem_map.mpr ⟨af,(by decide : af ∈ rule_init_UE.acts),rfl⟩
    simp only [rule_init_UE,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals first | exact make b hb rfl ha | (exfalso; revert hn; decide) | exact ((by decide : "K_AMF" ≠ "K_gNB") ht).elim
  · let b : HoBoot HoV := ⟨hoFV ρ "K_SEAF",hoFV ρ "SUPI",hoFV ρ "CN_ID",hoFV ρ "TRAN_ID",hoFV ρ "PDU_SESSION_ID"⟩
    have hb : AmBootIn b es := ⟨.rule rule_init_next_handover ρ,he,rfl⟩
    have ha : amDeriv b.seed (amKey b) (amKey b) b.supi ∈ suActs (.rule rule_init_next_handover ρ) :=
      Multiset.mem_map.mpr ⟨af,(by decide : af ∈ rule_init_next_handover.acts),rfl⟩
    simp only [rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals first | exact make b hb rfl ha | (exfalso; revert hn; decide) | exact ((by decide : "K_AMF" ≠ "K_gNB") ht).elim
  · subst r
    change f ∈ rule_cn_fwd_ho_req_hkd_new_kamf.acts at hf
    simp only [rule_cn_fwd_ho_req_hkd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals first | (exfalso; revert hn; decide) | exact ((by decide : "K_AMF" ≠ "K_gNB") ht).elim
  · subst r
    change f ∈ rule_ue_rcv_ho_cmd_new_kamf.acts at hf
    simp only [rule_ue_rcv_ho_cmd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals first | (exfalso; revert hn; decide) | exact ((by decide : "K_AMF" ≠ "K_gNB") ht).elim | exact ((by decide : "K_gNB_star" ≠ "K_gNB") ht).elim
  · subst r
    change f ∈ rule_ue_rcv_ho_cmd_old_kamf.acts at hf
    simp only [rule_ue_rcv_ho_cmd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' first | (rcases hf with hf|hf; try subst f) | subst f
    all_goals first | (exfalso; revert hn; decide) | exact ((by decide : "K_gNB_star" ≠ "K_gNB") ht).elim
  · exact (h f hf hn).elim

theorem gg_protocol : ∀ b (ρ : Var → HoV) r, r ∈ thy.rules → (∃ n, b.seed = hoF n) → (∃ n, b.supi = hoF n) → (∀ v, ∃ n, hoFV ρ v = hoF n) → (r = hoFwd false → ∃ a d, hoMV ρ "NH" = .kdf a d) → (r = rule_reveal_session_key_k_gnb → hoFV ρ "SUPI" = b.supi → ggSafe b (hoMV ρ "K_gNB")) → ggP b r ρ → ggC b r ρ := by
  intro b ρ r hr hs hu hfr hnh hkey hp
  obtain ⟨hkdf,hfresh,hnest,hnew,hbase,hgnb⟩ := gg_shapes b hs
  have hnewmax : ∀ a, ggSafe b (.kdf (.kdf a (hoP "0x01")) (hoP "MAX_NAS_COUNT")) := by
    obtain ⟨n,hn⟩ := hu
    intro a
    simp [ggSafe,hoBootGnb,hoGnb,hoBase,hn,hoP,hoF]
  have haf : ∀ v, ggSafe b (hoFV ρ v) := fun v => by obtain ⟨n,hn⟩ := hfr v; rw [hn]; trivial
  have hb : ggSafe b (.kdf (hoFV ρ "K_SEAF") (hoFV ρ "SUPI")) := by
    obtain ⟨a,ha⟩ := hfr "K_SEAF"; obtain ⟨d,hd⟩ := hfr "SUPI"; rw [ha,hd]; exact hbase a d
  have ht : ∀ a c, ggSafe b (.kdf (.kdf a c) (hoFV ρ "TRAN_ID")) := by
    intro a c; obtain ⟨n,hn⟩ := hfr "TRAN_ID"; rw [hn]; exact hfresh a c n
  have hh := hgnb (hoFV ρ "K_SEAF") (hoFV ρ "SUPI")
  change ggSafe b (.kdf (.kdf (hoFV ρ "K_SEAF") (hoFV ρ "SUPI")) (hoP "MAX_NAS_COUNT")) ∨ _ at hh
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  repeat' first | (rcases hr with hr|hr; try subst r) | subst r
  all_goals try have hkey' := hkey rfl
  all_goals try obtain ⟨a,d,hnh'⟩ := hnh rfl
  all_goals clear hkey hnh hfr hfresh hs hu hbase hgnb
  all_goals unfold ggP at hp; unfold ggC
  all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,se_split,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hp ⊢
  all_goals simp (config := {decide := true}) [ggV,seSlots,suSlots,hoSelect,suEval,agEval,suModel,Model.eval,Model.evalList,suOp,hoOp,List.getElem?_cons_succ,List.forall_mem_cons,hoP] at hp ⊢
  all_goals simp only [hoFV,hoMV,hoP] at *
  all_goals try rw [hnh']
  all_goals try simp only [ggSafe.eq_1,ggSafe.eq_3,ggSafe.eq_4] at hp ⊢
  all_goals first | tauto | (repeat' (first | solve | assumption | exact haf _ | exact hkdf _ _ _ | exact hnest _ _ _ _ | exact ht _ _ | exact hnew _ | exact hnewmax _ | trivial | constructor); tauto)

theorem gg_match_secret : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, ∀ d ∈ es, ∀ p q r u, ggSec r ∈ suActs e → ggDeriv p q r u ∈ suActs d → ∃ b, AmBootIn b es ∧ p = b.seed ∧ q = amKey b ∧ r = hoBootGnb b ∧ u = b.supi ∧ amHon b.core ∈ suActs e ∧ amHon b.supi ∈ suActs e ∧ suO es b.supi ∧ amDeriv p q q u ∈ suActs d := by
  intro st es ns h e he d hd p q r u hsec hder
  obtain ⟨b,hb,hr,hc,hu,ho⟩ := gg_secret h e he r hsec
  obtain ⟨b',hb',hp,hq,hr',hs,ham⟩ := gg_derived h d hd p q r u hder
  have hk : hoBootGnb b = hoBootGnb b' := hr.symm.trans hr'
  have hseed : b.seed = b'.seed := (HoV.kdf.inj (HoV.kdf.inj hk).1).1
  have hbEq := am_boot_match h b b' hb hb' hseed
  subst b'
  exact ⟨b,hb,hp,hq,hr,hs,hc,hu,ho,ham⟩

def ggDeriveF (tag : String) (p q r u : Term) := wFact "KeyDerived" [wPair (wP tag) r,p,q,u]
def ggExc (tr : List (List Fact)) (i : Nat) (tag : String) (p : Dom thy.sig .msg) : Prop := ∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (suTagF "Rev" tag [X.1] p.1) ∧ agAt tr i (wFact "Honest" [X.1])
def ggSuci (tr : List (List Fact)) (u : Dom thy.sig .msg) : Prop := ∃ (t : Dom thy.sig .msg) (j : Nat), agAt tr j (wFact "SendSUCI" [u.1,t.1]) ∧ ∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (suTagF "Rev" "SK_HN" [X.1] t.1)
def ggConcrete : Prop := ∀ {st tr ns}, Run thy.equations thy.sig thy.protocol st tr ns → ∀ (p q r u : Dom thy.sig .msg) (i j : Nat),
  agAt tr i (suTagF "Secret" "K_gNB" [] r.1) → agAt tr j (ggDeriveF "K_gNB" p.1 q.1 r.1 u.1) →
  (((¬ ∃ k, agAt tr k (kFact r.1)) ∨ ggExc tr i "K_gNB" r) ∨ (∃ (a b c : Dom thy.sig .msg) (k : Nat), agAt tr k (ggDeriveF "K_AMF" a.1 b.1 q.1 c.1) ∧ (ggExc tr i "K_AMF" q ∨ ggExc tr i "K_AMF" b))) ∨
  (ggExc tr i "K_SEAF" p ∧ (ggExc tr i "SUPI" u ∨ ggSuci tr u))

theorem gg_sess_shape : ∀ {st es ns}, HoRun suModel st es ns → ∀ u a k, (⟨⟨"Session_key",false,3⟩,[u,a,.pair (hoP "K_gNB") k]⟩ : AgFact HoV) ∈ st → ∃ x y, k = .kdf x y := by
  intro st es ns hr
  induction hr with
  | nil => intro u a k h; exact (Multiset.notMem_zero _ h).elim
  | fresh n hr hns ih =>
    intro u a k h
    rcases Multiset.mem_add.mp h with h|h
    · exact ih u a k h
    · have hn := congrArg (fun f : AgFact HoV => f.symbol.name) (Multiset.mem_singleton.mp h)
      exact ((by decide : "Session_key" ≠ "Fr") hn).elim
  | @step st es ns r σ ρ rest hr hσ hρ h hs hp ih =>
    intro u a k hk
    rcases Multiset.mem_add.mp hk with hk|hk
    · exact ih u a k (hs ▸ Multiset.mem_add.mpr (.inr hk))
    · obtain ⟨f,hf,hk⟩ := Multiset.mem_map.mp hk
      have hn : f.symbol.name = "Session_key" := congrArg (fun f : AgFact HoV => f.symbol.name) hk
      have ht : amTagName (suEval ρ f).args 2 = "K_gNB" := congrArg (fun f : AgFact HoV => amTagName f.args 2) hk
      have hh := congrArg (fun f : AgFact HoV => f.args[2]?) hk
      rcases am_sess_sources r hr with rfl|rfl|ho|hn'|hno
      · simp only [rule_init_UE,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
        repeat' first | (rcases hf with hf|hf; try subst f) | subst f
        all_goals first | (exfalso; revert hn; decide) | exact ((by decide : "K_AMF" ≠ "K_gNB") ht).elim | (exact ⟨_,_, (HoV.pair.inj (Option.some.inj hh)).2.symm⟩)
      · simp only [rule_init_next_handover,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
        repeat' first | (rcases hf with hf|hf; try subst f) | subst f
        all_goals first | (exfalso; revert hn; decide) | exact ((by decide : "K_AMF" ≠ "K_gNB") ht).elim | (exact ⟨_,_, (HoV.pair.inj (Option.some.inj hh)).2.symm⟩)
      · subst r
        change f ∈ rule_cn_fwd_ho_req_hkd_old_kamf.concs at hf
        simp only [rule_cn_fwd_ho_req_hkd_old_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
        repeat' first | (rcases hf with hf|hf; try subst f) | subst f
        all_goals first | (exfalso; revert hn; decide) | (exact ⟨_,_, (HoV.pair.inj (Option.some.inj hh)).2.symm⟩)
      · subst r
        change f ∈ rule_cn_fwd_ho_req_hkd_new_kamf.concs at hf
        simp only [rule_cn_fwd_ho_req_hkd_new_kamf,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
        repeat' first | (rcases hf with hf|hf; try subst f) | subst f
        all_goals first | (exfalso; revert hn; decide) | exact ((by decide : "K_AMF" ≠ "K_gNB") ht).elim | (exact ⟨_,_, (HoV.pair.inj (Option.some.inj hh)).2.symm⟩)
      · exact (hno f hf hn).elim

theorem gg_run_safe : ∀ {s ps cs st es ns}, HoRun suModel s ps cs → HoRun suModel st es ns → amLift ps es → ∀ b, AmBootIn b es → suO es b.supi → amNoRevs es b false → ggNo es b → ∀ f ∈ s, ggV b f := by
  intro s ps cs st es ns hp hr hm b hb hu hn hg
  obtain ⟨hseed,hsupi,_⟩ := am_boot_views hr b hb
  induction hp with
  | nil => simp
  | fresh n hp hns ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact ih (fun e he => hm e (List.mem_append_left _ he)) f hf
    · obtain rfl := Multiset.mem_singleton.mp hf
      exact fun x hx => (List.not_mem_nil hx).elim
  | @step s ps ns r σ ρ rest hp hσ hρ h hs hpers ih =>
    intro f hf
    have hm' : amLift ps es := fun e he => hm e (List.mem_append_left _ he)
    have he : HoEvent.rule r ρ ∈ es := hm _ (by simp)
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact ih hm' f (hs ▸ Multiset.mem_add.mpr (.inr hf))
    · obtain ⟨g,hg',rfl⟩ := Multiset.mem_map.mp hf
      have hpr : suHasPrem ρ r s := ag_mem_prem hs hpers
      have hps : ggP b r ρ := fun f hf => ih hm' _ (hpr f hf)
      have hav := ag_val_fresh suModel hσ hρ
      have hcc : ggC b r ρ := by
        rcases hp with hp | hp
        · apply gg_protocol b ρ r hp hseed hsupi hav _ _ hps
          · intro heq; subst r
            obtain ⟨d,_,_,_,_,_,_,hd⟩ := am_inputs h ρ false hpr
            exact ⟨_,_,hd⟩
          · intro heq hu'; subst r
            let f := wFact "Session_key" [hoFVar "SUPI",hoFVar "RAN_ID",wPair (wP "K_gNB") (hoMVar "K_gNB")]
            obtain ⟨x,y,hxy⟩ := gg_sess_shape h (hoFV ρ "SUPI") (hoFV ρ "RAN_ID") (hoMV ρ "K_gNB") (hpr f (by decide))
            have hrev : ggRev (hoFV ρ "SUPI") (hoMV ρ "K_gNB") ∈ suActs (.rule rule_reveal_session_key_k_gnb ρ) :=
              Multiset.mem_map.mpr ⟨suTagF "Rev" "K_gNB" [hoFVar "SUPI"] (hoMVar "K_gNB"),(by decide : _ ∈ rule_reveal_session_key_k_gnb.acts),rfl⟩
            change ggSafe b (hoMV ρ "K_gNB")
            rw [hxy]
            change HoV.kdf x y ≠ hoBootGnb b
            intro hh
            exact hg _ he (by simpa only [hu',hxy,hh] using hrev)
        · apply gg_md b ρ r hp hav _ _ hps
          · obtain ⟨n,hn⟩ := agPub_of_val hσ ⟨"x.0",.pub⟩ rfl
            exact ⟨n,(hρ _).trans (congrArg (suModel.eval ρ) hn)⟩
          · intro f hf
            exact am_run_safe h hr hm' b false hb hu hn _ (hpr f hf)
      exact hcc g hg'

theorem gg_formula : ggConcrete → thy.AllTraces lemma_secret_k_gnb := by
  intro hc n tr htr had θ
  obtain ⟨st,trl,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).mp htr
  have hlen := congrArg List.length ht
  simp at hlen
  subst n
  have htv : tr = Trace.ofLists trl := Vector.toList_inj.mp (ht.trans (Trace.ofLists_toList _).symm)
  subst tr
  simp only [lemma_secret_k_gnb,Formula.sat]
  intro p q r u i j hh
  obtain ⟨hi,hj⟩ := hh
  obtain ⟨ni,hti,hi⟩ := (Formula.sat_act ..).mp (show wxSat trl (suTagF "Secret" "K_gNB" [] (hoMVar "r")) "i" _ from hi)
  obtain ⟨nj,htj,hj⟩ := (Formula.sat_act ..).mp (show wxSat trl (ggDeriveF "K_gNB" (hoMVar "p") (hoMVar "q") (hoMVar "r") (hoMVar "s")) "j" _ from hj)
  rcases hc hr p q r u ni nj hi hj with ((h | ⟨x,k,hk,hh⟩) | ⟨a,b,c,k,hk,hrev⟩) | ⟨⟨x,k,hk,hh⟩,⟨y,l,hl,hy⟩ | ⟨t,l,hl,y,m,hm⟩⟩
  · left; left; left
    rintro ⟨k,hk⟩
    obtain ⟨m,_,hm⟩ := (Formula.sat_act ..).mp (show wxSat trl (kFact (hoMVar "r")) "k" _ from hk)
    exact h ⟨m,hm⟩
  · refine .inl (.inl (.inr ⟨x,wTime k,?_,?_⟩))
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_gNB" [hoMVar "X"] (hoMVar "r")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
  · refine .inl (.inr ⟨a,b,c,wTime k,?_,?_⟩)
    · exact (Formula.sat_act _ _ trl (ggDeriveF "K_AMF" (hoMVar "a") (hoMVar "b") (hoMVar "q") (hoMVar "c")) "k" _).mpr ⟨k,rfl,hk⟩
    · rcases hrev with ⟨x,l,hl,hh⟩ | ⟨x,l,hl,hh⟩
      · refine .inl ⟨x,wTime l,?_,?_⟩
        · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_AMF" [hoMVar "X"] (hoMVar "q")) "k" _).mpr ⟨l,rfl,hl⟩
        · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
      · refine .inr ⟨x,wTime l,?_,?_⟩
        · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_AMF" [hoMVar "X"] (hoMVar "b")) "k" _).mpr ⟨l,rfl,hl⟩
        · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
  · refine .inr ⟨⟨x,wTime k,?_,?_⟩,.inl ⟨y,wTime l,?_,?_⟩⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_SEAF" [hoMVar "X"] (hoMVar "p")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "SUPI" [hoMVar "X"] (hoMVar "s")) "j" _).mpr ⟨l,rfl,hl⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hy⟩
  · refine .inr ⟨⟨x,wTime k,?_,?_⟩,.inr ⟨t,wTime l,?_,y,wTime m,?_⟩⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_SEAF" [hoMVar "X"] (hoMVar "p")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
    · exact (Formula.sat_act _ _ trl (wFact "SendSUCI" [hoMVar "s",hoMVar "d"]) "j" _).mpr ⟨l,rfl,hl⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "SK_HN" [hoMVar "X"] (hoMVar "d")) "k" _).mpr ⟨m,rfl,hm⟩

def gsSlots (n : String) : List Nat :=
  if n ∈ (["St_2_CN","St_3_CN","St_4_CN","St_5_CN","St_6_CN","St_6a_CN","St_6b_CN","St_7_CN","St_8_CN","St_9_CN"] : List String) then [0,2,3,5 + (if n ∈ (["St_6a_CN","St_6b_CN","St_7_CN","St_8_CN","St_9_CN"] : List String) then 1 else 0)] else []
def gsData (f : Fact) := amSelect f.args (gsSlots f.symbol.name)
def gsLine (es : List SuEvent) (f : AgFact HoV) : Prop :=
  ∀ c q r t, amSelect f.args (gsSlots f.symbol.name) = [c,q,r,t] → ∃ b k, AmBootIn b es ∧ c = b.core ∧ q = hoAT b k ∧ r = htStar b k t
def gsDer (p q r u : HoV) := hoAFact "KeyDerived" [.pair (hoP "K_gNB_star") r,p,q,u]
def gsBind (r t : HoV) := hoAFact "Bind" [.pair (hoP "K_gNB_star") r,t]
def gsSec (r : HoV) := hoAFact "Secret" [.pair (hoP "K_gNB_star") r]
def gsK (b : HoBoot HoV) (k : Bool) (t v : HoV) := v ≠ htNH b k ∧ v ≠ htStar b k t
def gsSafe (b : HoBoot HoV) (k : Bool) (t : HoV) : HoV → Prop
  | .pair a d => gsSafe b k t a ∧ gsSafe b k t d
  | .kdf a d => gsK b k t (.kdf a d)
  | .enc a _ | .aenc a _ => gsSafe b k t a
  | _ => True
def gsPacket (b : HoBoot HoV) (k : Bool) (t a m : HoV) : Prop :=
  gsSafe b k t m ∨ ∃ nh nc flag tag p, m = htPktReq nh nc flag tag p ∧ a = b.core ∧ gsSafe b k t nc ∧ gsSafe b k t flag ∧ gsSafe b k t tag ∧ gsSafe b k t p
def gsVault (b : HoBoot HoV) (k : Bool) (t : HoV) (tag : String) (u v : HoV) : Prop :=
  gsSafe b k t v ∨ (u = b.supi ∧ v = (if tag = "NH" then htNH b k else htStar b k t))
def gsV (b : HoBoot HoV) (k : Bool) (t : HoV) (f : AgFact HoV) : Prop :=
  let a := f.args; let ok := gsSafe b k t
  match f.symbol.name,a with
  | "SndS", [cid,s,d,m] | "Sec", [cid,s,d,m] | "RcvS", [cid,s,d,m] => ok cid ∧ ok s ∧ ok d ∧ gsPacket b k t s m
  | "Session_key", [u,_,.pair (.atom (.pub "K_gNB")) v] => gsVault b k t "K_gNB" u v
  | "Intermediate_key", [u,_,_,.pair (.atom (.pub "NH")) v] => gsVault b k t "NH" u v
  | n, _ => ∀ x ∈ (if n ∈ (["Out","In","K","CN","NG_RAN","N2","St_4_TRAN"] : List String) then a else hoSelect a ((if n = "Intermediate_key" then [] else seSlots n).filter (fun _ => n != "Session_key"))), ok x
def gsP b k t (ρ : Var → HoV) (r : Rule) := ∀ f ∈ r.prems, gsV b k t (suEval ρ f)
def gsC b k t (ρ : Var → HoV) (r : Rule) := ∀ f ∈ r.concs, gsV b k t (suEval ρ f)
def gsNoRev (es : List SuEvent) (b : HoBoot HoV) (k : Bool) (t : HoV) :=
  (∀ e ∈ es, ggRev b.supi (htStar b k t) ∉ suActs e) ∧
  (∀ e ∈ es, hoAFact "Rev" [b.supi,.pair (hoP "NH") (htNH b k)] ∉ suActs e) ∧
  (∀ e ∈ es, hoAFact "Rev" [b.core,hoP "secureChannel"] ∉ suActs e)

theorem gs_copy : ∀ r ∈ thy.protocol, r ≠ hoFwd false → r ≠ hoFwd true → ∀ f ∈ r.concs, gsData f = [] ∨ ∃ g ∈ r.prems, gsData f = gsData g := by
  intro r hr ho hn f hf
  rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨fn,hfn,rfl⟩
  · have hh := (am_rule_list r).mp hr
    simp only [hjRules,List.mem_cons,List.not_mem_nil,or_false] at hh
    have h : gsData f = [] ∨ gsData f ∈ r.prems.map gsData := by
      repeat' first | (rcases hh with hh|hh; try subst r) | subst r
      all_goals first | exact (ho rfl).elim | exact (hn rfl).elim | (revert f; decide)
    rcases h with h | h
    · exact .inl h
    · obtain ⟨g,hg,he⟩ := Multiset.mem_map.mp h
      exact .inr ⟨g,hg,he.symm⟩
  all_goals have he := Multiset.mem_singleton.mp hf; subst f; exact .inl rfl

theorem gs_req_parts : ∀ b k t a n c f d p, gsPacket b k t a (htPktReq n c f d p) → gsSafe b k t c ∧ gsSafe b k t f ∧ gsSafe b k t d ∧ gsSafe b k t p := by
  rintro b k t a n c f d p (h | ⟨n',c',f',d',p',he,_,hh⟩)
  · exact ⟨h.2.2.1,h.2.2.2.1.2,h.2.2.2.2.1,h.2.2.2.2.2⟩
  · simp only [htPktReq,HoV.pair.injEq,true_and] at he
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := he
    exact hh

theorem gs_safe_ops : ∀ b k t f xs, (∀ x ∈ xs, gsSafe b k t x) → (∀ x ∈ xs, amSafe b k x) → gsSafe b k t (suOp f xs) := by
  intro b k t f xs hx hm
  unfold suOp
  split
  · rename_i a j c
    split
    · exact hx (.aenc a (.pk j)) List.mem_cons_self
    · trivial
  · rename_i hskip
    unfold hoOp
    split
    · exact ⟨hx _ List.mem_cons_self,hx _ (by simp)⟩
    · rename_i a d; exact (hx (.pair a d) List.mem_cons_self).1
    · rename_i a d; exact (hx (.pair a d) List.mem_cons_self).2
    · rename_i a d
      change gsK b k t (.kdf a d)
      constructor
      · intro h
        have ha := hm a List.mem_cons_self
        cases k
        · rw [(HoV.kdf.inj h).1] at ha
          exact ha.1 rfl
        · rw [(HoV.kdf.inj h).1] at ha
          exact ha.2 rfl rfl
      · intro h
        have ha := hx a List.mem_cons_self
        rw [(HoV.kdf.inj h).1] at ha
        cases k <;> exact ha.1 rfl
    · rename_i a d; exact hx a List.mem_cons_self
    · rename_i a d; exact hx a List.mem_cons_self
    · trivial
    · rename_i a j c; split
      · exact hx (.enc a j) List.mem_cons_self
      · trivial
    · exact (hskip _ _ _ rfl rfl).elim
    · trivial

theorem gs_md : ∀ b k t (ρ : Var → HoV) r, r ∈ MD.MDRules thy.sig → (∀ n, ∃ m, hoFV ρ n = hoF m) → (∃ n, ρ ⟨"x.0",.pub⟩ = hoP n) → amP b k r ρ → gsP b k t ρ r → gsC b k t ρ r := by
  intro b k t ρ r hr hfr hpub hm hp
  have hc : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, MD.fn f = r := by
    simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc] using hr
  rcases hc with rfl | rfl | rfl | rfl | ⟨fn,hfn,rfl⟩
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    exact hp (wFact "Out" [MD.x 0]) (by decide)
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    exact hp (kFact (MD.x 0)) (by decide)
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    obtain ⟨n,hn⟩ := hfr "x.0"
    change ∀ x : HoV, x ∈ [hoFV ρ "x.0"] → gsSafe b k t x
    rw [hn]; intro x hx; rw [List.mem_singleton.mp hx]; trivial
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    obtain ⟨n,hn⟩ := hpub
    change ∀ x : HoV, x ∈ [ρ ⟨"x.0",.pub⟩] → gsSafe b k t x
    rw [hn]; intro x hx; rw [List.mem_singleton.mp hx]; trivial
  · intro f hf; obtain rfl := Multiset.mem_singleton.mp hf
    change ∀ x : HoV, x ∈ [suModel.eval ρ (.app fn (MD.args fn.arity))] → gsSafe b k t x
    intro x hx; rw [List.mem_singleton.mp hx, Model.eval_app suModel ρ]
    apply gs_safe_ops b k t fn
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact hp (kFact v) (Multiset.mem_coe.mpr (List.mem_map_of_mem hv)) _ List.mem_cons_self
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact hm (kFact v) (Multiset.mem_coe.mpr (List.mem_map_of_mem hv)) _ List.mem_cons_self

theorem gs_nh_inj : ∀ b d k l, (∃ s, b.seed = hoF s) → (∃ s, d.seed = hoF s) → htNH b k = htNH d l → b.seed = d.seed ∧ k = l := by
  rintro b d k l ⟨s,hs⟩ ⟨u,hu⟩ h
  cases k <;> cases l <;> simp_all [htNH,hoBootGnb,hoNew,hoGnb,hoBase,hoF,hoP]

theorem gs_shapes : ∀ b k n, (∃ s, b.seed = hoF s) → (∃ u, b.supi = hoF u) → let ok := gsSafe b k (hoF n); (∀ a, ok (.atom a)) ∧ (∀ a d, ok (.kdf (.atom a) d)) ∧ (∀ a d, ok (.kdf (.kdf a d) (hoP "MAX_NAS_COUNT")) ∨ k = true) ∧ (∀ a, ok (.kdf a (hoP "0x01"))) ∧ (∀ a d, ok (.kdf (.kdf (.atom a) d) (.kdf (.kdf (.atom a) d) (hoP "MAX_NAS_COUNT")))) ∧ (∀ a d, ok (.kdf (.kdf (.kdf (.atom a) d) (hoP "0x01")) (.kdf (.kdf (.kdf (.atom a) d) (hoP "0x01")) (hoP "MAX_NAS_COUNT")))) := by
  rintro b k n ⟨s,hs⟩ ⟨u,hu⟩
  cases k <;> simp [gsSafe,gsK,htNH,htStar,hoBootGnb,hoNew,hoBase,hoGnb,hoF,hoP,hs,hu]

theorem gs_packet_safe : ∀ b k t a m, a ≠ b.core → gsPacket b k t a m → gsSafe b k t m := by
  rintro b k t a m h (hs | ⟨_,_,_,_,_,_,hc,_⟩)
  · exact hs
  · exact (h hc).elim

theorem gs_sep : ∀ b d k l n m, htNH b k ≠ htStar d l (hoF n) ∧ htStar b k (hoF m) ≠ htNH d l := by
  intro b d k l n m
  cases k <;> cases l <;> simp [htNH,htStar,hoF,hoP]

theorem gs_line_run : ∀ {st es ns}, HoRun suModel st es ns → ∀ f ∈ st, gsLine es f := by
  intro st es ns hr
  have ev (ρ : Var → HoV) (f : Fact) : amSelect (suEval ρ f).args (gsSlots f.symbol.name) = (gsData f).map (suModel.eval ρ) := by
    unfold gsData amSelect
    rw [List.map_filterMap]
    apply List.filterMap_congr
    intro i hi
    exact List.getElem?_map
  have mono : ∀ {es f} {e : SuEvent}, gsLine es f → gsLine (es ++ [e]) f := by
    intro es f e h c q r t he
    obtain ⟨b,k,⟨e',hm,hb⟩,hh⟩ := h c q r t he
    exact ⟨b,k,⟨e',List.mem_append_left _ hm,hb⟩,hh⟩
  induction hr with
  | nil => simp
  | fresh n hr hn ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact mono (ih f hf)
    · obtain rfl := Multiset.mem_singleton.mp hf
      intro c q r t h; contradiction
  | step r σ ρ rest hr hv hρ hrun hs hp ih =>
    intro f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact mono (ih _ (by rw [hs]; exact Multiset.mem_add.mpr (.inr hf)))
    · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hf
      by_cases h : r = hoFwd false ∨ r = hoFwd true
      · rcases h with rfl|rfl
        · obtain ⟨b,⟨e,he,hb⟩,hc,_,_,_,ha,hn⟩ := am_inputs hrun ρ false (ag_mem_prem hs hp)
          intro c q v t hv
          have hw := (ev ρ g).symm.trans hv
          have hg' := (by decide : ∀ g ∈ (hoFwd false).concs, gsData g = [] ∨ gsData g = [hoFVar "CN_ID",hoMVar "K_AMF",wKdf (wKdf (hoMVar "K_AMF") (hoMVar "NH")) (hoFVar "TRAN_ID"),hoFVar "TRAN_ID"]) g hg
          rcases hg' with hg'|hg' <;> rw [hg'] at hw
          · contradiction
          change [hoFV ρ "CN_ID",hoMV ρ "K_AMF",HoV.kdf (.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH")) (hoFV ρ "TRAN_ID"),hoFV ρ "TRAN_ID"] = _ at hw
          rw [hc,ha,hn] at hw
          cases hw
          exact ⟨b,false,⟨e,List.mem_append_left _ he,hb⟩,rfl,rfl,rfl⟩
        · obtain ⟨b,⟨e,he,hb⟩,hc,_,_,_,ha,_⟩ := am_inputs hrun ρ true (ag_mem_prem hs hp)
          intro c q v t hv
          have hw := (ev ρ g).symm.trans hv
          let key := wKdf (hoMVar "K_AMF") (wP "0x01")
          have hg' := (by decide +revert : ∀ g ∈ (hoFwd true).concs, gsData g = [] ∨ gsData g = [hoFVar "CN_ID",key,wKdf (wKdf key (wP "MAX_NAS_COUNT")) (hoFVar "TRAN_ID"),hoFVar "TRAN_ID"]) g hg
          rcases hg' with hg'|hg' <;> rw [hg'] at hw
          · contradiction
          change [hoFV ρ "CN_ID",hoNew (hoMV ρ "K_AMF"),HoV.kdf (.kdf (hoNew (hoMV ρ "K_AMF")) (hoP "MAX_NAS_COUNT")) (hoFV ρ "TRAN_ID"),hoFV ρ "TRAN_ID"] = _ at hw
          rw [hc,ha] at hw
          cases hw
          exact ⟨b,true,⟨e,List.mem_append_left _ he,hb⟩,rfl,rfl,rfl⟩
      · rcases gs_copy r hr (fun h' => h (.inl h')) (fun h' => h (.inr h')) g hg with he | ⟨d,hd,he⟩
        · intro c q v t hv
          have hw := (ev ρ g).symm.trans hv
          rw [he] at hw
          contradiction
        · intro c q v t hv
          exact mono (ih _ (ag_mem_prem hs hp d hd)) c q v t ((ev ρ d).trans (by rw [← he]; exact (ev ρ g).symm.trans hv))

theorem gs_packet_build : ∀ b k t a nh nc fl tag p, (gsSafe b k t nh ∨ a = b.core) → gsSafe b k t nc → gsSafe b k t fl → gsSafe b k t tag → gsSafe b k t p → gsPacket b k t a (htPktReq nh nc fl tag p) := by
  intro b k t a nh nc fl tag p h hc hf ht hp
  rcases h with hs|he
  · exact .inl ⟨trivial,hs,hc,⟨trivial,hf⟩,ht,hp⟩
  · exact .inr ⟨nh,nc,fl,tag,p,rfl,he,hc,hf,ht,hp⟩

theorem gs_amf_shape : ∀ b d k l n, (∃ s, b.seed = hoF s) → (∃ s, d.seed = hoF s) → gsSafe b k (hoF n) (hoAT d l) := by
  rintro b d k l n ⟨s,hs⟩ ⟨u,hu⟩
  cases k <;> cases l <;> simp [gsSafe,gsK,htNH,htStar,hoAT,hoBootGnb,hoNew,hoGnb,hoBase,hoF,hoP,hs,hu]

theorem gs_fwd_vals : ∀ {st es ns}, HoRun suModel st es ns → ∀ b d k l n m, AmBootIn b es → AmBootIn d es → (gsSafe b k (hoF n) (htNH d l) ∨ d.core = b.core) ∧ gsVault b k (hoF n) "NH" d.supi (htNH d l) ∧ gsVault b k (hoF n) "K_gNB" d.supi (htStar d l (hoF m)) := by
  intro st es ns hr b d k l n m hb hd
  obtain ⟨hs,_,_⟩ := am_boot_views hr b hb
  obtain ⟨ht,_,_⟩ := am_boot_views hr d hd
  have hn : htNH d l = htNH b k → d = b := fun h => am_boot_match hr d b hd hb (gs_nh_inj d b l k ht hs h).1
  have hstar : htStar d l (hoF m) = htStar b k (hoF n) → d = b := fun h => (am_key_match hr d b l k hd hb (ht_inj_star d b l k _ _ h)).1
  have safeNh : gsSafe b k (hoF n) (htNH d l) ↔ gsK b k (hoF n) (htNH d l) := by cases l <;> rfl
  have safeStar : gsSafe b k (hoF n) (htStar d l (hoF m)) ↔ gsK b k (hoF n) (htStar d l (hoF m)) := Iff.rfl
  refine ⟨?_,?_,?_⟩
  · by_cases h : htNH d l = htNH b k
    · exact .inr (congrArg HoBoot.core (hn h))
    · exact .inl (safeNh.mpr ⟨h,(gs_sep d b l k n m).1⟩)
  · by_cases h : htNH d l = htNH b k
    · exact .inr ⟨congrArg HoBoot.supi (hn h),h⟩
    · exact .inl (safeNh.mpr ⟨h,(gs_sep d b l k n m).1⟩)
  · by_cases h : htStar d l (hoF m) = htStar b k (hoF n)
    · exact .inr ⟨congrArg HoBoot.supi (hstar h),h⟩
    · exact .inl (safeStar.mpr ⟨(gs_sep d b l k n m).2,h⟩)

theorem gs_protocol : ∀ b k n (ρ : Var → HoV) r, r ∈ thy.rules → (∃ s, b.seed = hoF s) → (∃ u, b.supi = hoF u) → (∀ v, ∃ m, hoFV ρ v = hoF m) → (r = hoFwd false ∨ r = hoFwd true → gsC b k (hoF n) ρ r) → (r = rule_secureChannel_compromised_out → hoMV ρ "A" ≠ b.core) → (r = rule_reveal_session_key_k_amf → gsSafe b k (hoF n) (hoMV ρ "K_AMF")) → (r = rule_reveal_session_key_k_gnb → ¬ (hoFV ρ "SUPI" = b.supi ∧ hoMV ρ "K_gNB" = htStar b k (hoF n))) → (r = rule_reveal_intermediate_key_nh → ¬ (hoFV ρ "SUPI" = b.supi ∧ hoMV ρ "NH" = htNH b k)) → gsP b k (hoF n) ρ r → gsC b k (hoF n) ρ r := by
  intro b k n ρ r hr hs hu hfr hfw hsc ha hg hn hp
  obtain ⟨hat,_,_,_,hnh,_⟩ := gs_shapes b k n hs hu
  have hf : ∀ v, gsSafe b k (hoF n) (hoFV ρ v) := by intro v; obtain ⟨m,hm⟩ := hfr v; rw [hm]; trivial
  have hbg : gsSafe b k (hoF n) (.kdf (.kdf (hoFV ρ "K_SEAF") (hoFV ρ "SUPI")) (hoP "MAX_NAS_COUNT")) := by
    obtain ⟨m,hm⟩ := hfr "K_SEAF"
    obtain ⟨s,hs'⟩ := hs
    cases k <;> simp [gsSafe,gsK,hoBootGnb,hoGnb,hoBase,htStar,htNH,hoNew,hoP,hoF,hm,hs']
  have hbn : gsSafe b k (hoF n) (.kdf (.kdf (hoFV ρ "K_SEAF") (hoFV ρ "SUPI")) (.kdf (.kdf (hoFV ρ "K_SEAF") (hoFV ρ "SUPI")) (hoP "MAX_NAS_COUNT"))) := by
    obtain ⟨m,hm⟩ := hfr "K_SEAF"; rw [hm]; exact hnh _ _
  clear hnh
  have hrules := (am_rule_list r).mp hr
  simp only [hjRules,List.mem_cons,List.not_mem_nil,or_false] at hrules
  repeat' first | (rcases hrules with hrules|hrules; try subst r) | subst r
  all_goals try solve | exact hfw (.inl rfl) | exact hfw (.inr rfl)
  all_goals try have hsc' := hsc rfl
  all_goals try have ha' := ha rfl
  all_goals try have hg' := hg rfl
  all_goals try have hn' := hn rfl
  all_goals clear hfw hsc ha hg hn hr
  all_goals unfold gsP at hp; unfold gsC
  all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,se_split,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hp ⊢
  all_goals simp (config := {decide := true}) [gsV,seSlots,suSlots,hoSelect,suEval,agEval,suModel,Model.eval,Model.evalList,suOp,hoOp,List.getElem?_cons_succ,List.forall_mem_cons,hoP] at hp ⊢
  all_goals simp only [hoFV,hoMV,hoP] at *
  all_goals try have htmp := gs_req_parts b k (hoF n) (hoFV ρ "CN_ID") (hoMV ρ "NH") (hoMV ρ "NCC") (hoMV ρ "K_AMF_change_flag") (hoMV ρ "S2TTC") (hoFV ρ "PDU_SESSION_ID") (by tauto)
  all_goals try have htmp := gs_packet_safe b k (hoF n) (hoMV ρ "A") (hoMV ρ "m") hsc' (by tauto)
  all_goals try simp (config := {decide := true}) only [gsVault,gsSafe.eq_1,gsSafe.eq_3,gsSafe.eq_4,gsSafe.eq_5,hoP,if_pos,if_neg] at hp ⊢
  all_goals try solve | tauto
  all_goals repeat' apply And.intro
  all_goals try solve | tauto | exact hf _ | exact hbg | exact hbn | trivial | exact .inl hbg | exact .inl hbn
  all_goals try solve | (apply Or.inl; simp only [gsSafe.eq_1,gsSafe.eq_3,gsSafe.eq_4,gsSafe.eq_5]; tauto)
  all_goals try solve | (simp [gsPacket,gsSafe,htPktReq,hoP] at hp ⊢; tauto)
  all_goals try solve | (obtain ⟨m,hm⟩ := hfr "TRAN_ID"; simp [hoFV] at hm; simp [gsPacket,gsSafe,htPktReq,hoP,hoF,hm] at hp ⊢; tauto)

theorem gs_secret_rule : ∀ r ∈ thy.protocol, ∀ (ρ : Var → HoV) x, gsSec x ∈ suActs (.rule r ρ) → r = seRelease ∧ x = hoMV ρ "K_gNB_star" := by
  intro r hr ρ x hx
  obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp hx
  have hn : f.symbol.name = "Secret" := congrArg (fun f : AgFact HoV => f.symbol.name) he
  have ht : amTagName (f.args.map (suModel.eval ρ)) 0 = "K_gNB_star" := congrArg (fun f : AgFact HoV => amTagName f.args 0) he
  rcases (am_act_classes r hr).1 with rfl|h|h|h
  · have htest := (by decide : ∀ f ∈ seRelease.acts, f.symbol.name = "Secret" → f.args = [wPair (wP "K_gNB_star") (hoMVar "K_gNB_star")] ∨ f.args = [wPair (wP "K_SEAF") (hoFVar "K_SEAF")] ∨ f.args = [wPair (wP "K_AMF") (hoMVar "K_AMF")] ∨ f.args = [wPair (wP "SUPI") (hoFVar "SUPI")]) f hf hn
    rcases htest with h|h|h|h
    · have ha := congrArg (fun f : AgFact HoV => f.args) he
      change f.args.map (suModel.eval ρ) = _ at ha
      rw [h] at ha
      exact ⟨rfl,(HoV.pair.inj (List.cons.inj ha).1).2.symm⟩
    all_goals rw [h] at ht
    · exact ((by decide : "K_SEAF" ≠ "K_gNB_star") ht).elim
    · exact ((by decide : "K_AMF" ≠ "K_gNB_star") ht).elim
    · exact ((by decide : "SUPI" ≠ "K_gNB_star") ht).elim
  · subst r
    have h' := (by decide : ∀ f ∈ rule_ue_rcv_ho_cmd_old_kamf.acts, f.symbol.name = "Secret" → f.args = [wPair (wP "K_gNB") (hoMVar "K_gNB")]) f hf hn
    rw [h'] at ht; exact False.elim ((by decide : "K_gNB" ≠ "K_gNB_star") ht)
  · subst r
    have h' := (by decide : ∀ f ∈ rule_ue_rcv_ho_cmd_new_kamf.acts, f.symbol.name = "Secret" → f.args = [wPair (wP "K_gNB") (hoMVar "K_gNB")]) f hf hn
    rw [h'] at ht; exact False.elim ((by decide : "K_gNB" ≠ "K_gNB_star") ht)
  · exact (h _ hf hn).elim

theorem gs_secret : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, ∀ r, gsSec r ∈ suActs e → ∃ b k n, AmBootIn b es ∧ suO es b.supi ∧ r = htStar b k (hoF n) ∧ amHon b.core ∈ suActs e ∧ amHon b.supi ∈ suActs e ∧ amSec (hoAT b k) ∈ suActs e := by
  intro st es ns hr e he r hsec
  rcases su_events_rule hr e he with ⟨n,rfl⟩ | ⟨s,ps,cs,rr,ρ,hp,hm,rfl,hrr,hpr⟩
  · exact (Multiset.notMem_zero _ hsec).elim
  obtain ⟨rfl,hr'⟩ := gs_secret_rule rr hrr ρ r hsec
  obtain ⟨b,k,hb,hq,hc,hu⟩ := am_release hp ρ hpr
  obtain ⟨d,l,hd,hcd,hqd,hrd⟩ := gs_line_run hp _ (hpr seReleasePrem (by decide)) (hoFV ρ "CN_ID") (hoMV ρ "K_AMF") (hoMV ρ "K_gNB_star") (hoFV ρ "TRAN_ID") rfl
  obtain ⟨rfl,rfl⟩ := am_key_match hp b d k l hb hd (hq.symm.trans hqd)
  obtain ⟨σ,hσ,hρ⟩ := (ho_event_valid suModel hr seRelease ρ he).2
  obtain ⟨n,hn⟩ := ag_val_fresh suModel hσ hρ "TRAN_ID"
  change hoFV ρ "TRAN_ID" = hoF n at hn
  have hb' : AmBootIn b es := by obtain ⟨e',he',hh⟩ := hb; exact ⟨e',hm e' he',hh⟩
  have hown := su_hist_run hp _ (hpr suReleaseF (by decide)) (hoFV ρ "SUPI") rfl
  obtain ⟨ρ',hρ',hh'⟩ := hown
  refine ⟨b,k,n,hb',⟨ρ',hm _ hρ',hh'.trans hu⟩,hr'.trans (hrd.trans (congrArg (htStar b k) hn)),?_,?_,?_⟩
  · rw [← hc]; exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "CN_ID"],(by decide : _ ∈ seRelease.acts),rfl⟩
  · rw [← hu]; exact Multiset.mem_map.mpr ⟨wFact "Honest" [hoFVar "SUPI"],(by decide : _ ∈ seRelease.acts),rfl⟩
  · rw [← hq]; exact Multiset.mem_map.mpr ⟨suTagF "Secret" "K_AMF" [] (hoMVar "K_AMF"),(by decide : _ ∈ seRelease.acts),rfl⟩

theorem gs_bind_sources : ∀ r ∈ thy.protocol, r = hoUERule false ∨ r = hoUERule true ∨ ∀ f ∈ r.acts, f.symbol.name ≠ "Bind" := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with hr|rfl|rfl|rfl|rfl|⟨fn,hfn,rfl⟩
  · have hh := (am_rule_list r).mp hr
    simp only [hjRules,List.mem_cons,List.not_mem_nil,or_false] at hh
    repeat' first | (rcases hh with hh|hh; try subst r) | subst r
    all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact Or.inr (Or.inr (by decide))
  all_goals exact Or.inr (Or.inr (by first | decide | simp [MD.fn]))

theorem gs_fwd : ∀ {s ps cs st es ns}, HoRun suModel s ps cs → HoRun suModel st es ns → amLift ps es → ∀ b k n l (ρ : Var → HoV), AmBootIn b es → (∀ v, ∃ m, hoFV ρ v = hoF m) → suHasPrem ρ (hoFwd l) s → gsP b k (hoF n) ρ (hoFwd l) → gsC b k (hoF n) ρ (hoFwd l) := by
  intro s ps cs st es ns hp hr hm b k n l ρ hb hfr hpr hps
  obtain ⟨m,ht⟩ := hfr "TRAN_ID"
  obtain ⟨d,hd,hc,_,_,hpid,hkey,hnh⟩ := am_inputs hp ρ l hpr
  have hpdu : suReleaseF ∈ (hoFwd l).prems := by cases l <;> decide
  have hpd := am_pdu_run hp _ (hpr suReleaseF hpdu) _ (show hoPduView (suEval ρ suReleaseF) = some (hoSessionPdu ρ) from rfl)
  have hu : hoFV ρ "SUPI" = d.supi := congrArg HoPdu.supi (am_pdu_once hp hpd (am_boot_pdu hp d hd) hpid)
  have hd' : AmBootIn d es := by obtain ⟨e,he,hh⟩ := hd; exact ⟨e,hm e he,hh⟩
  obtain ⟨hpkt,hn,hs⟩ := gs_fwd_vals hr b d k l n m hb hd'
  obtain ⟨he,_,_⟩ := am_boot_views hr d hd'
  obtain ⟨hb',_,_⟩ := am_boot_views hr b hb
  have hnew : gsSafe b k (hoF n) (.kdf (hoNew (amKey d)) (htNH d true)) := by
    obtain ⟨a,ha⟩ := he
    obtain ⟨_,_,_,_,_,h⟩ := gs_shapes b k n hb' (am_boot_views hr b hb).2.1
    change gsSafe b k (hoF n) (.kdf (hoNew (amKey d)) (.kdf (hoNew (amKey d)) (hoP "MAX_NAS_COUNT")))
    simpa only [amKey,hoNew,hoBase,ha,hoF] using h (.fresh a) d.supi
  have hf : ∀ v, gsSafe b k (hoF n) (hoFV ρ v) := by intro v; obtain ⟨a,ha⟩ := hfr v; rw [ha]; trivial
  cases l
  all_goals unfold gsP at hps; unfold gsC
  all_goals simp only [hoFwd,Bool.false_eq_true,if_false,if_true,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,se_split,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hps ⊢
  all_goals simp (config := {decide := true}) [gsV,seSlots,suSlots,hoSelect,suEval,agEval,suModel,Model.eval,Model.evalList,suOp,hoOp,List.getElem?_cons_succ,List.forall_mem_cons,hoP] at hps ⊢
  all_goals simp only [hoFV,hoMV,hoP] at hc hu hkey hnh ht hf
  all_goals simp only [hc,hu,hkey,hnh,ht] at hps ⊢
  all_goals repeat' apply And.intro
  all_goals try solve | tauto | exact hf _ | trivial | exact hn | exact hs | exact Or.inl hnew
  all_goals apply gs_packet_build <;> first | exact hpkt | trivial | (exact ⟨trivial,by tauto⟩) | tauto

theorem gs_ue_rel : ∀ (ρ : Var → HoV) k b, hoBootRel b (suEval ρ ggState) → hjUEK ρ k = htStar b k (hoFV ρ "TRAN_ID") ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoUEKey k ρ = hoAT b k ∧ hoFV ρ "SUPI" = b.supi := by
  intro ρ k b h
  change hoFV ρ "SUPI" = b.supi ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoMV ρ "K_AMF" = amKey b ∧ hoMV ρ "K_gNB" = hoBootGnb b ∧ hoMV ρ "NH" = hoBootGnb b ∧ _ at h
  obtain ⟨hu,hs,hk,_,hn,_⟩ := h
  cases k <;> simp [hjUEK,hoUEKey,htStar,htNH,hoAT,hk,hn,hs,hu,amKey]

theorem gs_amf_boot : ∀ {st es ns}, HoRun suModel st es ns → ∀ b, AmBootIn b es → ∃ e ∈ es, amDeriv b.seed (amKey b) (amKey b) b.supi ∈ suActs e := by
  intro st es ns hr b ⟨e,he,hb⟩
  cases e with
  | fresh n => contradiction
  | rule rr ρ =>
    have hrr := (ho_event_valid suModel hr rr ρ he).1
    rcases ho_boot_rule rr hrr with rfl|rfl|hh
    · cases hb
      exact ⟨_,he,Multiset.mem_map.mpr ⟨ggDeriveF "K_AMF" (hoFVar "K_SEAF") (wKdf (hoFVar "K_SEAF") (hoFVar "SUPI")) (wKdf (hoFVar "K_SEAF") (hoFVar "SUPI")) (hoFVar "SUPI"),(by decide : _ ∈ rule_init_UE.acts),rfl⟩⟩
    · cases hb
      exact ⟨_,he,Multiset.mem_map.mpr ⟨ggDeriveF "K_AMF" (hoFVar "K_SEAF") (wKdf (hoFVar "K_SEAF") (hoFVar "SUPI")) (wKdf (hoFVar "K_SEAF") (hoFVar "SUPI")) (hoFVar "SUPI"),(by decide : _ ∈ rule_init_next_handover.acts),rfl⟩⟩
    · simp [hoBootName,hh.1,hh.2] at hb

theorem gs_ue_args : ∀ (ρ : Var → HoV) k p q r s t, gsDer p q r s ∈ suActs (.rule (hoUERule k) ρ) → gsBind r t ∈ suActs (.rule (hoUERule k) ρ) → p = hoFV ρ "K_SEAF" ∧ q = hoUEKey k ρ ∧ r = hjUEK ρ k ∧ s = hoFV ρ "SUPI" ∧ t = (if k then HoV.kdf (hoNew (hoMV ρ "K_AMF")) (hoP "MAX_NAS_COUNT") else HoV.kdf (hoMV ρ "K_AMF") (.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH"))) := by
  intro ρ k p q r s t hd hb
  obtain ⟨f,hf,he⟩ := Multiset.mem_map.mp hd
  obtain ⟨g,hg,he'⟩ := Multiset.mem_map.mp hb
  have hnf : f.symbol.name = "KeyDerived" := congrArg (fun f : AgFact HoV => f.symbol.name) he
  have hng : g.symbol.name = "Bind" := congrArg (fun f : AgFact HoV => f.symbol.name) he'
  have htf : amTagName (f.args.map (suModel.eval ρ)) 0 = "K_gNB_star" := congrArg (fun f : AgFact HoV => amTagName f.args 0) he
  have hfa : f.args.map (suModel.eval ρ) = [.pair (hoP "K_gNB_star") r,p,q,s] := congrArg AgFact.args he
  have hga : g.args.map (suModel.eval ρ) = [.pair (hoP "K_gNB_star") r,t] := congrArg AgFact.args he'
  cases k
  · have hh := (by decide : ∀ f ∈ (hoUERule false).acts, f.symbol.name = "KeyDerived" → f.args = [wPair (wP "K_gNB_star") (wKdf (wKdf (hoMVar "K_AMF") (wKdf (hoMVar "K_AMF") (hoMVar "NH"))) (hoFVar "TRAN_ID")),hoFVar "K_SEAF",hoMVar "K_AMF",hoFVar "SUPI"]) _ hf hnf
    have hh' := (by decide : ∀ g ∈ (hoUERule false).acts, g.symbol.name = "Bind" → g.args = [wPair (wP "K_gNB_star") (wKdf (wKdf (hoMVar "K_AMF") (wKdf (hoMVar "K_AMF") (hoMVar "NH"))) (hoFVar "TRAN_ID")),wKdf (hoMVar "K_AMF") (wKdf (hoMVar "K_AMF") (hoMVar "NH"))]) g hg hng
    rw [hh] at hfa; rw [hh'] at hga
    change [.pair (hoP "K_gNB_star") (hjUEK ρ false),hoFV ρ "K_SEAF",hoUEKey false ρ,hoFV ρ "SUPI"] = _ at hfa
    change [.pair (hoP "K_gNB_star") (hjUEK ρ false),HoV.kdf (hoMV ρ "K_AMF") (.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH"))] = _ at hga
    simp only [List.cons.injEq,HoV.pair.injEq,true_and,and_true] at hfa hga
    exact ⟨hfa.2.1.symm,hfa.2.2.1.symm,hfa.1.symm,hfa.2.2.2.symm,hga.2.symm⟩
  · let a := hoMVar "K_AMF"
    let new := wKdf a (wP "0x01")
    let nb := wKdf new (wP "MAX_NAS_COUNT")
    have test : ∀ f ∈ (hoUERule true).acts, f.symbol.name = "KeyDerived" → f.args = [wPair (wP "K_gNB_star") (wKdf nb (hoFVar "TRAN_ID")),hoFVar "K_SEAF",new,hoFVar "SUPI"] ∨ f.args = [wPair (wP "K_AMF") new,hoFVar "K_SEAF",a,hoFVar "SUPI"] := by dsimp [nb,new,a]; decide
    have test' : ∀ g ∈ (hoUERule true).acts, g.symbol.name = "Bind" → g.args = [wPair (wP "K_gNB_star") (wKdf nb (hoFVar "TRAN_ID")),nb] := by dsimp [nb,new,a]; decide
    have hh' := test' g hg hng
    rcases test f hf hnf with hh|hh
    · rw [hh] at hfa; rw [hh'] at hga
      change [.pair (hoP "K_gNB_star") (hjUEK ρ true),hoFV ρ "K_SEAF",hoUEKey true ρ,hoFV ρ "SUPI"] = _ at hfa
      change [.pair (hoP "K_gNB_star") (hjUEK ρ true),HoV.kdf (hoNew (hoMV ρ "K_AMF")) (hoP "MAX_NAS_COUNT")] = _ at hga
      simp only [List.cons.injEq,HoV.pair.injEq,true_and,and_true] at hfa hga
      exact ⟨hfa.2.1.symm,hfa.2.2.1.symm,hfa.1.symm,hfa.2.2.2.symm,hga.2.symm⟩
    · rw [hh] at htf; exact ((by decide : "K_AMF" ≠ "K_gNB_star") htf).elim

theorem gs_run_safe : ∀ {s ps cs st es ns}, HoRun suModel s ps cs → HoRun suModel st es ns → amLift ps es → ∀ b k n, AmBootIn b es → suO es b.supi → amNoRevs es b k → gsNoRev es b k (hoF n) → ∀ f ∈ s, gsV b k (hoF n) f := by
  intro s ps cs st es ns hp hr
  induction hp with
  | nil => simp
  | fresh a hp hn ih =>
    intro hm b k n hb hu ha hg f hf
    rcases Multiset.mem_add.mp hf with hf | hf
    · exact ih (fun e he => hm _ (List.mem_append_left _ he)) b k n hb hu ha hg _ hf
    · obtain rfl := Multiset.mem_singleton.mp hf; change ∀ x : HoV, x ∈ ([] : List HoV) → _; simp
  | step r σ ρ rest hrr hσ hρ hp hs hpers ih =>
    intro hm b k n hb hu ha hg f hf
    have hm' : amLift _ es := fun e he => hm _ (List.mem_append_left _ he)
    have hpr := ag_mem_prem hs hpers
    have hvp : gsP b k (hoF n) ρ r := fun d hd => ih hm' b k n hb hu ha hg _ (hpr _ hd)
    rcases Multiset.mem_add.mp hf with hf|hf
    · exact ih hm' b k n hb hu ha hg _ (by rw [hs]; exact Multiset.mem_add.mpr (.inr hf))
    obtain ⟨d,hd,rfl⟩ := Multiset.mem_map.mp hf
    have hfr := ag_val_fresh suModel hσ hρ
    have hstep : HoEvent.rule r ρ ∈ es := hm _ (by simp)
    rcases hrr with hprot|hmd
    · apply gs_protocol b k n ρ r hprot (am_boot_views hr b hb).1 (am_boot_views hr b hb).2.1 hfr _ _ _ _ _ hvp d hd
      · rintro (rfl|rfl)
        · exact gs_fwd hp hr hm' b k n false ρ hb hfr hpr hvp
        · exact gs_fwd hp hr hm' b k n true ρ hb hfr hpr hvp
      · rintro rfl heq
        apply hg.2.2 _ hstep
        rw [← heq]
        exact Multiset.mem_map.mpr ⟨wFact "Rev" [hoMVar "A",wP "secureChannel"],(by decide : _ ∈ rule_secureChannel_compromised_out.acts),rfl⟩
      · rintro rfl
        let p := wFact "Session_key" [hoFVar "SUPI",hoFVar "CN_ID",wPair (wP "K_AMF") (hoMVar "K_AMF")]
        obtain ⟨bb,hh,_,l,he⟩ := am_session_run hp _ (hpr p (by decide)) _ _ _ rfl
        change hoMV ρ "K_AMF" = hoAT bb l at he
        rw [he]
        exact gs_amf_shape b bb k l n (am_boot_views hr b hb).1 (am_boot_views hp bb hh).1
      · rintro rfl ⟨he₁,he₂⟩
        apply hg.1 _ hstep
        rw [← he₁,← he₂]
        exact Multiset.mem_map.mpr ⟨suTagF "Rev" "K_gNB" [hoFVar "SUPI"] (hoMVar "K_gNB"),(by decide : _ ∈ rule_reveal_session_key_k_gnb.acts),rfl⟩
      · rintro rfl ⟨he₁,he₂⟩
        apply hg.2.1 _ hstep
        rw [← he₁,← he₂]
        exact Multiset.mem_map.mpr ⟨suTagF "Rev" "NH" [hoFVar "SUPI"] (hoMVar "NH"),(by decide : _ ∈ rule_reveal_intermediate_key_nh.acts),rfl⟩
    · have hpub : ∃ n, ρ ⟨"x.0",.pub⟩ = hoP n := by
        obtain ⟨n,hn⟩ := agPub_of_val hσ ⟨"x.0",.pub⟩ rfl
        refine ⟨n,(hρ _).trans ?_⟩
        rw [hn]; rfl
      exact gs_md b k (hoF n) ρ r hmd hfr hpub (fun p h => am_run_safe hp hr hm' b k hb hu ha _ (hpr _ h)) hvp d hd

theorem gs_no_known : ∀ {st es ns}, HoRun suModel st es ns → ∀ b k n, AmBootIn b es → suO es b.supi → amNoRevs es b k → gsNoRev es b k (hoF n) → ∀ e ∈ es, (⟨⟨"K",true,1⟩,[htStar b k (hoF n)]⟩ : AgFact HoV) ∉ suActs e := by
  intro st es ns hr b k n hb hu ha hg e he hk
  rcases su_events_rule hr e he with ⟨n,rfl⟩ | ⟨s,ps,cs,r,ρ,hp,hm,rfl,hr',hpr⟩
  · exact Multiset.notMem_zero _ hk
  obtain ⟨_,heq,rfl⟩ := su_known_rule r hr' ρ _ hk
  have hv := gs_run_safe hp hr hm b k n hb hu ha hg _ (hpr (kFact (MD.x 0)) (by decide))
  have ht : gsSafe b k (hoF n) (ρ ⟨"x.0",.msg⟩) := hv _ List.mem_cons_self
  rw [heq] at ht
  exact ht.2 rfl

theorem gs_derived : ∀ {st es ns}, HoRun suModel st es ns → ∀ e ∈ es, ∀ p q r u t, gsDer p q r u ∈ suActs e → gsBind r t ∈ suActs e → ∃ b k n, AmBootIn b es ∧ p = b.seed ∧ q = hoAT b k ∧ r = htStar b k (hoF n) ∧ u = b.supi ∧ t = htNH b k ∧ (∃ e' ∈ es, amDeriv b.seed q (amKey b) b.supi ∈ suActs e') := by
  intro st es ns hr e he p q r u t hd ht
  rcases su_events_rule hr e he with ⟨a,rfl⟩ | ⟨s,ps,cs,rr,ρ,hp,hm,rfl,hrr,hpr⟩
  · exact (Multiset.notMem_zero _ ht).elim
  have hcases : ∃ k, rr = hoUERule k := by
    rcases gs_bind_sources rr hrr with h|h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
    · obtain ⟨f,hf,hf'⟩ := Multiset.mem_map.mp ht
      exact (h f hf (congrArg (fun g : AgFact HoV => g.symbol.name) hf')).elim
  obtain ⟨k,rfl⟩ := hcases
  obtain ⟨hseed,hq,hkey,hu,ht'⟩ := gs_ue_args ρ k p q r u t hd ht
  have hpre : ggState ∈ (hoUERule k).prems := by cases k <;> decide
  obtain ⟨b,⟨e,he',hb⟩,hrel⟩ := am_startup_run hp _ (hpr ggState hpre) (show "St_1_UE" ∈ (["St_1_UE","St_1_SRAN","St_2_SRAN","St_1_CN"] : List String) from by decide)
  obtain ⟨hstar,hs,ham,hus⟩ := gs_ue_rel ρ k b hrel
  obtain ⟨σ,hσ,hρ⟩ := (ho_event_valid suModel hr (hoUERule k) ρ he).2
  obtain ⟨n,hn⟩ := ag_val_fresh suModel hσ hρ "TRAN_ID"
  change hoFV ρ "TRAN_ID" = hoF n at hn
  have hb' : AmBootIn b es := ⟨e,hm e he',hb⟩
  have hh : r = htStar b k (hoF n) := hkey.trans (hstar.trans (congrArg (htStar b k) hn))
  have ht'' : t = htNH b k := by
    have eq : HoV.kdf t (hoFV ρ "TRAN_ID") = r := by rw [ht',hkey]; cases k <;> rfl
    exact (HoV.kdf.inj (eq.trans hh)).1
  refine ⟨b,k,n,hb',hseed.trans hs,hq.trans ham,hh,hu.trans hus,ht'',?_⟩
  rw [hq,ham]
  cases k
  · exact gs_amf_boot hr b hb'
  · refine ⟨_,he,?_⟩
    have hbase : hoMV ρ "K_AMF" = amKey b := by
      change hoFV ρ "SUPI" = b.supi ∧ hoFV ρ "K_SEAF" = b.seed ∧ hoMV ρ "K_AMF" = amKey b ∧ _ at hrel
      exact hrel.2.2.1
    change amDeriv b.seed (hoNew (amKey b)) (amKey b) b.supi ∈ suActs _
    rw [← hs,← hus,← hbase]
    exact Multiset.mem_map.mpr ⟨ggDeriveF "K_AMF" (hoFVar "K_SEAF") (hoMVar "K_AMF") (wKdf (hoMVar "K_AMF") (wP "0x01")) (hoFVar "SUPI"),(by decide : _ ∈ rule_ue_rcv_ho_cmd_new_kamf.acts),rfl⟩

theorem gs_read_amf : ∀ {st tr ns} {es : List SuEvent}, Run thy.equations thy.sig thy.protocol st tr ns → es.map suActs = tr.map (fun as : List Fact => suInst suEnv (as : Multiset Fact)) → ∀ (q : Dom thy.sig .msg) p r u j e, es[j]? = some e → amDeriv p (suModel.eval suEnv q.1) r u ∈ suActs e → ∃ (a b c : Dom thy.sig .msg), agAt tr j (ggDeriveF "K_AMF" a.1 b.1 q.1 c.1) ∧ suModel.eval suEnv b.1 = r := by
  intro st tr ns es hr ht q p r u j e hj hd
  obtain ⟨as,g,has,hg,he⟩ := su_read ht hj hd
  obtain ⟨hground,hws⟩ := ho_run_well_acts hr as (List.mem_of_getElem? has) g hg
  have ha := congrArg (fun f : AgFact HoV => f.args) he
  change g.args.map (suModel.eval suEnv) = [.pair (hoP "K_AMF") (suModel.eval suEnv q.1),p,r,u] at ha
  have hlen := congrArg List.length ha
  rw [List.length_map] at hlen
  change g.args.length = 4 at hlen
  obtain ⟨k,a,b,c,hargs⟩ : ∃ k a b c, g.args = [k,a,b,c] := by
    generalize hh : g.args = xs at hlen ⊢
    rcases xs with _|⟨k,_|⟨a,_|⟨b,_|⟨c,_|⟨d,l⟩⟩⟩⟩⟩ <;> simp at hlen
    exact ⟨k,a,b,c,rfl⟩
  simp only [hargs,List.map_cons,List.map_nil] at ha
  have ha1 := (List.cons.inj (List.cons.inj ha).2).1
  have hb1 := (List.cons.inj (List.cons.inj (List.cons.inj ha).2).2).1
  have hc1 := (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj ha).2).2).2).1
  have mk : ∀ x ∈ g.args, ∃ d : Dom thy.sig .msg, d.1 = x := by
    intro x hx
    exact ⟨⟨x,⟨(hws x hx).2,hground x hx⟩,(hws x hx).1⟩,rfl⟩
  obtain ⟨aa,haa⟩ := mk a (by simp [hargs]); obtain ⟨bb,hbb⟩ := mk b (by simp [hargs]); obtain ⟨cc,hcc⟩ := mk c (by simp [hargs])
  refine ⟨aa,bb,cc,?_,by rw [hbb]; exact hb1⟩
  have good : hoGoodFact (ggDeriveF "K_AMF" aa.1 bb.1 q.1 cc.1) := by
    obtain ⟨dq,hq⟩ := su_pair_dom (wDom (wP "K_AMF")) q
    change dq.1 = wPair (wP "K_AMF") q.1 at hq
    simpa [ggDeriveF,hq] using (su_dom_facts "KeyDerived" [dq,aa,bb,cc])
  refine su_read_good hr ht hj good ?_
  change amDeriv (suModel.eval suEnv aa.1) (suModel.eval suEnv q.1) (suModel.eval suEnv bb.1) (suModel.eval suEnv cc.1) ∈ suActs e
  rw [haa,hbb,hcc,ha1,hb1,hc1]
  exact hd

def gsBindF (r t : Term) := wFact "Bind" [wPair (wP "K_gNB_star") r,t]
def gsConcrete : Prop := ∀ {st tr ns}, Run thy.equations thy.sig thy.protocol st tr ns → ∀ (p q r u t : Dom thy.sig .msg) (i j : Nat),
  agAt tr i (suTagF "Secret" "K_gNB_star" [] r.1) → agAt tr j (ggDeriveF "K_gNB_star" p.1 q.1 r.1 u.1) → agAt tr j (gsBindF r.1 t.1) →
  (((((¬ ∃ k, agAt tr k (kFact r.1)) ∨ ggExc tr i "K_gNB" r) ∨ (∃ (a b c : Dom thy.sig .msg) (k : Nat), agAt tr k (ggDeriveF "K_AMF" a.1 b.1 q.1 c.1) ∧ (ggExc tr i "K_AMF" q ∨ ggExc tr i "K_AMF" b))) ∨
  (ggExc tr i "K_SEAF" p ∧ (ggExc tr i "SUPI" u ∨ ggSuci tr u))) ∨ ggExc tr i "NH" t) ∨
  (∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (wFact "Rev" [X.1,wP "secureChannel"]) ∧ agAt tr i (wFact "Honest" [X.1]))

theorem gs_secure_back : ∀ {st tr ns} {es : List SuEvent}, Run thy.equations thy.sig thy.protocol st tr ns → es.map suActs = tr.map (fun as : List Fact => suInst suEnv (as : Multiset Fact)) → ∀ e (i : Nat) c, es[i]? = some e → amHon c ∈ suActs e → (∃ e' ∈ es, hoAFact "Rev" [c,hoP "secureChannel"] ∈ suActs e') → ∃ (X : Dom thy.sig .msg) (k : Nat), agAt tr k (wFact "Rev" [X.1,wP "secureChannel"]) ∧ agAt tr i (wFact "Honest" [X.1]) := by
  intro st tr ns es hr ht e i c hi hh ⟨e',he',hrev⟩
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp he'
  obtain ⟨as,g,ha,hg,he⟩ := su_read ht hk hrev
  obtain ⟨u,v,rfl,hu,hv⟩ := su_read_binary he
  have good := (ho_run_well_acts hr as (List.mem_of_getElem? ha) _ hg)
  have hu' : u ∈ (wFact "Rev" [u,v]).args := by simp [wFact]
  let X : Dom thy.sig .msg := ⟨u,⟨(good.2 u hu').2,good.1 u hu'⟩,(good.2 u hu').1⟩
  refine ⟨X,k,?_,?_⟩
  · apply su_read_good hr ht hk (su_dom_facts "Rev" [X,wDom (wP "secureChannel")])
    change hoAFact "Rev" [suModel.eval suEnv u,hoP "secureChannel"] ∈ suActs e'
    rwa [hu]
  · apply su_read_good hr ht hi (su_dom_facts "Honest" [X])
    change amHon (suModel.eval suEnv u) ∈ suActs e
    rwa [hu]

theorem gs_concrete : gsConcrete := by
  classical
  intro st tr ns hr p q r u t i j hi hj ht
  obtain ⟨cs,es,_,hm,he⟩ := ho_record_run suModel su_sound suEnv hr
  obtain ⟨ei,hei,hs⟩ := su_abstract_at he i _ hi
  obtain ⟨ej,hej,hd⟩ := su_abstract_at he j _ hj
  obtain ⟨ek,hek,hbind⟩ := su_abstract_at he j _ ht
  have hh : ek = ej := Option.some.inj (hek.symm.trans hej)
  subst ek
  change gsSec (suModel.eval suEnv r.1) ∈ suActs ei at hs
  change gsDer (suModel.eval suEnv p.1) (suModel.eval suEnv q.1) (suModel.eval suEnv r.1) (suModel.eval suEnv u.1) ∈ suActs ej at hd
  change gsBind (suModel.eval suEnv r.1) (suModel.eval suEnv t.1) ∈ suActs ej at hbind
  obtain ⟨b,k,n,hb,hu,hrk,hc,hus,_⟩ := gs_secret hm ei (List.mem_of_getElem? hei) _ hs
  obtain ⟨d,l,m,hd',hp,hq,hrd,hdus,hhnh,hkd⟩ := gs_derived hm ej (List.mem_of_getElem? hej) _ _ _ _ _ hd hbind
  obtain ⟨rfl,rfl⟩ := am_key_match hm b d k l hb hd' (ht_inj_star b d k l _ _ (hrk.symm.trans hrd))
  by_cases hchan : ∃ e ∈ es, hoAFact "Rev" [b.core,hoP "secureChannel"] ∈ suActs e
  · exact .inr (gs_secure_back hr he ei i b.core hei hc hchan)
  by_cases hnh : ∃ e ∈ es, hoAFact "Rev" [b.supi,.pair (hoP "NH") (htNH b k)] ∈ suActs e
  · left; right
    exact am_reveal_back hr he ei i hei t "NH" b.supi hus (by rwa [hhnh])
  by_cases hgnb : ∃ e ∈ es, ggRev b.supi (htStar b k (hoF n)) ∈ suActs e
  · left; left; left; left; right
    exact am_reveal_back hr he ei i hei r "K_gNB" b.supi hus (by rwa [hrk])
  have gs : gsNoRev es b k (hoF n) := ⟨fun e h h' => hgnb ⟨e,h,h'⟩,fun e h h' => hnh ⟨e,h,h'⟩,fun e h h' => hchan ⟨e,h,h'⟩⟩
  by_cases ham : amNoAmf es b k
  · by_cases hleak : amNoLeak es b
    · left; left; left; left; left
      rintro ⟨z,hz⟩
      obtain ⟨e,he',hk⟩ := su_abstract_at he z _ hz
      change (⟨⟨"K",true,1⟩,[suModel.eval suEnv r.1]⟩ : AgFact HoV) ∈ suActs e at hk
      rw [hrk] at hk
      exact gs_no_known hm b k n hb hu ⟨ham,hleak⟩ gs e (List.mem_of_getElem? he') hk
    · left; left; right
      have hse : ∃ e ∈ es, amRS b.core b.seed ∈ suActs e := by
        by_contra! h; exact hleak (.inl h)
      have hex := am_reveal_back hr he ei i hei p "K_SEAF" b.core hc (by rwa [hp])
      refine ⟨hex,?_⟩
      have hsu : ¬ suNo es b.supi := fun h => hleak (.inr h)
      unfold suNo at hsu
      push_neg at hsu
      by_cases hsu' : suRevs es "SUPI" b.supi
      · left
        exact am_reveal_back hr he ei i hei u "SUPI" b.supi hus (by rw [hdus]; exact su_rev_self hm _ hsu')
      · right
        obtain ⟨key,hsend,hrev⟩ := hsu hsu'
        obtain ⟨dd,jj,hjj,hval⟩ := su_read_suci hr he u key (by rwa [hdus])
        obtain ⟨e',hm',x,hx⟩ := hrev
        obtain ⟨kk,hkk⟩ := List.mem_iff_getElem?.mp hm'
        obtain ⟨X,_,hxx⟩ := su_rev_concrete hr he "SK_HN" dd x kk e' hkk (by rwa [hval])
        exact ⟨dd,jj,hjj,X,kk,hxx⟩
  · left; left; left; right
    obtain ⟨e',hm',hder⟩ := hkd
    obtain ⟨z,hz⟩ := List.mem_iff_getElem?.mp hm'
    obtain ⟨aa,bb,cc,hh,hbb⟩ := gs_read_amf hr he q b.seed (amKey b) b.supi z e' hz hder
    refine ⟨aa,bb,cc,z,hh,?_⟩
    by_cases hbase : ∃ e ∈ es, amRAmf b.core (amKey b) ∈ suActs e
    · right
      exact am_reveal_back hr he ei i hei bb "K_AMF" b.core hc (by rwa [hbb])
    · left
      have hnew : ∃ e ∈ es, amRAmf b.core (hoAT b k) ∈ suActs e := by
        by_contra! h
        apply ham
        refine ⟨fun e h' hh => hbase ⟨e,h',hh⟩,?_⟩
        rintro rfl e h' hh
        exact h e h' hh
      exact am_reveal_back hr he ei i hei q "K_AMF" b.core hc (by rwa [hq])

theorem MSR_verified : thy.MSR := by
  refine ⟨ms1_safe, ms2_safe, ?_⟩
  intro ρ hρ ρ' he t hc
  obtain ⟨f, hf, htf, hfresh⟩ := hc _ (FactMultiset.EqE.refl _ _ _)
  have hnm : ∃ n : String, t = .const (.fresh n) := by
    cases t with
    | const c => cases c <;> simp_all [Term.isFreshName]
    | var v => simp [Term.isFreshName] at hfresh
    | app g ts => simp [Term.isFreshName] at hfresh
  obtain ⟨n,rfl⟩ := hnm
  classical
  by_contra hn
  obtain ⟨r,hr,σ,hs,rfl⟩ := hρ
  obtain ⟨p,c,hp,hc',hcheck⟩ := ms_extracted_rules r hr
  simp only [msCheckPub, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcheck
  have hpre : ∀ a ∈ msTerms p, msCan n (a.subst σ) := by
    intro a ha
    have hw := ms_template_ok σ a (hcheck.1.1 a ha) (fun v hv => ⟨(hs.2 v).1,ms_sort_trans _ _ _ (hs.2 v).2 (ms_template_vars a (hcheck.1.1 a ha) v hv)⟩)
    obtain ⟨g,hg,ha⟩ := List.mem_flatMap.mp ha
    have hgp : g.subst σ ∈ (r.subst σ).prems := by
      rw [Rule.subst_prems, hp]
      exact Multiset.mem_map.mpr ⟨g,Multiset.mem_coe.mpr hg,rfl⟩
    obtain ⟨g',hg',heg⟩ := he.2.1.mem hgp
    obtain ⟨u,hu,heu⟩ := ms_list_match heg.2 _ (List.mem_map_of_mem ha)
    refine ⟨u,ms_can_ok heu hw,?_ ,heu⟩
    intro hnu
    apply hn
    exact ⟨g',hg',(ms_fact_names g' n).mpr (List.mem_flatMap.mpr ⟨u,hu,hnu⟩),rfl⟩
  have htop : ∀ v ∈ msTop (msTerms p), msCan n (σ v) := by
    intro v hv
    obtain ⟨a,ha,hh⟩ := List.mem_filterMap.mp hv
    cases a with
    | const d => simp at hh
    | var w =>
      have e : w = v := Option.some.inj hh
      subst w
      exact hpre _ ha
    | app g ts => simp at hh
  have hcCan : ∀ g ∈ (r.subst σ).concs, ∀ u ∈ g.args, msCan n u := by
    intro g hg u hu
    rw [Rule.subst_concs, hc', Multiset.mem_map] at hg
    obtain ⟨g,hg,rfl⟩ := hg
    rw [Multiset.mem_coe] at hg
    rw [Fact.subst_args] at hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    have ham : a ∈ msTerms c := List.mem_flatMap.mpr ⟨g,hg,ha⟩
    apply ms_can_template _ _ _ (hcheck.1.2 a ham)
    intro v hv
    have hext := hcheck.2 v (List.mem_flatMap.mpr ⟨a,ham,hv⟩)
    have hcan : msCan n (σ v) := by
      rcases hext with hpub | hx
      · exact ms_can_public n σ hs v hpub
      · obtain ⟨b,hb,hv'⟩ := List.mem_flatMap.mp hx
        exact ms_extract_sound n σ _ htop b (hpre b hb) v hv'
    exact ⟨ms_src_ok hcan,hcan⟩
  obtain ⟨D,hD,hDfree⟩ := ms_conc_repr n _ hcCan
  obtain ⟨g,hg,hng,_⟩ := hc D (he.2.2.2.symm.trans hD)
  exact hDfree g hg hng

namespace executability_old_kamf_no_id_req_verified_aux
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
end executability_old_kamf_no_id_req_verified_aux

open executability_old_kamf_no_id_req_verified_aux in
theorem executability_old_kamf_no_id_req_verified : thy.ExistsTrace lemma_executability_old_kamf_no_id_req := by
  refine ⟨_, Trace.ofLists wTrace, Theory.traces_of_run w_trace_run, w_restrictions, ?_⟩
  intro θ
  unfold lemma_executability_old_kamf_no_id_req
  refine ⟨wDom wX, wDom wY, wDom wS, wDom wT, wTime 15, wTime 6, wTime 8, wTime 28, wTime 28, wTime 36, wTime 47, wTime 59, wTime 69, wTime 72, wTime 82, ?_⟩
  repeat' (rw [Formula.sat.eq_7]; constructor)
  all_goals try simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_11]
  · exact w_sat_here 15 (wFact "Init" [wP "K_AMF", wX]) rfl rfl (by decide)
  · exact w_sat_here 6 (wFact "RadioAccessNetwork" [wS]) rfl rfl (by decide)
  · exact w_sat_here 8 (wFact "RadioAccessNetwork" [wT]) rfl rfl (by decide)
  · exact w_sat_here 28 (wFact "SessionHandover" [wPair wS wT,wX,wX,wY]) rfl rfl (by decide)
  · exact w_sat_here 28 (wFact "NoRekeyingCN" [wX,wY]) rfl rfl (by decide)
  · exact w_sat_here 36 (wFact "HandoverPreparationDone" [wX,wY]) rfl rfl (by decide)
  · exact w_sat_here 47 (wFact "NoRekeyingUE" [wX,wY]) rfl rfl (by decide)
  · exact w_sat_here 59 (wFact "HandoverExecutionDone" [wP "1",wX,wY]) rfl rfl (by decide)
  · exact w_sat_here 69 (wFact "NoIdentityRequests" [wX,wY]) rfl rfl (by decide)
  · exact w_sat_here 72 (wFact "MobilityRegistrationUpdateDone" [wX,wY]) rfl rfl (by decide)
  · exact w_sat_here 82 (wFact "HandoverExecutionDone" [wP "2",wX,wY]) rfl rfl (by decide)
  all_goals try (rintro ⟨_,_,_,h⟩; exact w_absent rfl h)
  · intro a k h
    exact w_at_tag (a := "Init") (c := .pub "K_AMF") (ts := [.var ⟨"a",.msg⟩]) (n := 15) rfl rfl h
  · intro a k h
    exact w_at_two (k := 6) (l := 8) rfl h
  · intro a b c d k h
    exact w_at_single (n := 28) rfl h
  · intro a b k h
    exact w_at_single (n := 28) rfl h
  · intro a b k h
    exact w_at_single (n := 36) rfl h
  · intro a b k h
    exact w_at_single (n := 47) rfl h
  · intro a b k h
    exact w_at_tag (a := "HandoverExecutionDone") (c := .pub "1") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (n := 59) rfl rfl h
  · intro a b k h
    exact w_at_single (n := 69) rfl h
  · intro a b k h
    exact w_at_single (n := 72) rfl h
  · intro a b k h
    exact w_at_tag (a := "HandoverExecutionDone") (c := .pub "2") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (n := 82) rfl rfl h
  · intro a b i j h
    exact (w_at_single (n := 1) rfl h.1).trans (w_at_single (n := 1) rfl h.2).symm
  · intro a b i j h
    exact (w_at_single (n := 4) rfl h.1).trans (w_at_single (n := 4) rfl h.2).symm
  · intro a b i j h
    exact (w_at_single (n := 11) rfl h.1).trans (w_at_single (n := 11) rfl h.2).symm
  · intro a b c d i j h
    exact (w_at_single (n := 15) rfl h.1).trans (w_at_single (n := 15) rfl h.2).symm

namespace executability_old_kamf_id_req_verified_aux
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem wi_witness : thy.ExistsTrace lemma_executability_old_kamf_id_req := by
  refine ⟨_, Trace.ofLists wiTrace, Theory.traces_of_run wi_run, wi_restrictions, ?_⟩
  intro θ
  unfold lemma_executability_old_kamf_id_req
  refine ⟨wDom wX, wDom wY, wDom wS, wDom wT, wTime 15, wTime 6, wTime 8, wTime 28, wTime 28, wTime 36, wTime 47, wTime 59, wTime 66, wTime 73, wTime 73, wTime 79, wTime 82, wTime 85, wTime 95, ?_⟩
  repeat' (rw [Formula.sat.eq_7]; constructor)
  all_goals try simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_11]
  · exact wx_sat_here 15 (wFact "Init" [wP "K_AMF", wX]) rfl rfl (by decide)
  · exact wx_sat_here 6 (wFact "RadioAccessNetwork" [wS]) rfl rfl (by decide)
  · exact wx_sat_here 8 (wFact "RadioAccessNetwork" [wT]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "SessionHandover" [wPair wS wT,wX,wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "NoRekeyingCN" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 36 (wFact "HandoverPreparationDone" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 47 (wFact "NoRekeyingUE" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 59 (wFact "HandoverExecutionDone" [wP "1",wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 66 (wFact "IdentityRequestSUCI" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 73 (wFact "IdentityResponseSUCI" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 73 (wFact "IdentityRequestPEI" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 79 (wFact "IdentityResponsePEI" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 82 (wFact "IdentityRequestsDone" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 85 (wFact "MobilityRegistrationUpdateDone" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 95 (wFact "HandoverExecutionDone" [wP "2",wX,wY]) rfl rfl (by decide)
  all_goals try (rintro ⟨_,_,_,h⟩; exact wx_absent rfl h)
  · intro a k h
    exact wx_at_tag (a := "Init") (c := .pub "K_AMF") (ts := [.var ⟨"a",.msg⟩]) (n := 15) rfl rfl h
  · intro a k h
    exact wx_at_two (k := 6) (l := 8) rfl h
  · intro a b c d k h
    exact wx_at_single (n := 28) rfl h
  · intro a b k h
    exact wx_at_single (n := 28) rfl h
  · intro a b k h
    exact wx_at_single (n := 36) rfl h
  · intro a b k h
    exact wx_at_single (n := 47) rfl h
  · intro a b k h
    exact wx_at_tag (a := "HandoverExecutionDone") (c := .pub "1") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (n := 59) rfl rfl h
  · intro a b k h
    exact wx_at_single (n := 66) rfl h
  · intro a b k h
    exact wx_at_single (n := 73) rfl h
  · intro a b k h
    exact wx_at_single (n := 73) rfl h
  · intro a b k h
    exact wx_at_single (n := 79) rfl h
  · intro a b k h
    exact wx_at_single (n := 82) rfl h
  · intro a b k h
    exact wx_at_single (n := 85) rfl h
  · intro a b k h
    exact wx_at_tag (a := "HandoverExecutionDone") (c := .pub "2") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (n := 95) rfl rfl h
  · intro a b i j h
    exact (wx_at_single (n := 1) rfl h.1).trans (wx_at_single (n := 1) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 4) rfl h.1).trans (wx_at_single (n := 4) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 11) rfl h.1).trans (wx_at_single (n := 11) rfl h.2).symm
  · intro a b c d i j h
    exact (wx_at_single (n := 15) rfl h.1).trans (wx_at_single (n := 15) rfl h.2).symm
end executability_old_kamf_id_req_verified_aux

open executability_old_kamf_id_req_verified_aux in
theorem executability_old_kamf_id_req_verified : thy.ExistsTrace lemma_executability_old_kamf_id_req := by
    exact wi_witness

namespace executability_new_kamf_no_id_req_verified_aux
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
end executability_new_kamf_no_id_req_verified_aux

open executability_new_kamf_no_id_req_verified_aux in
theorem executability_new_kamf_no_id_req_verified : thy.ExistsTrace lemma_executability_new_kamf_no_id_req := by
  refine ⟨_, Trace.ofLists wnTrace, Theory.traces_of_run wn_run, wn_restrictions, ?_⟩
  intro θ
  unfold lemma_executability_new_kamf_no_id_req
  have hx : wnX.wellSorted thy.sig := by simp [wnX, thy, Term.wellSorted, wBin, wKdf, wX, wF, wP]
  have hy : wnY.wellSorted thy.sig := by simp [wnY, wnX, wnBase, thy, Term.wellSorted, wBin, wKdf, wX, wT, wF, wP]
  refine ⟨wDom wX, wDom wnX (hw := hx), wDom wnY (hw := hy), wDom wS, wDom wT, wTime 15, wTime 6, wTime 8, wTime 28, wTime 28, wTime 36, wTime 47, wTime 59, wTime 69, wTime 72, wTime 82, ?_⟩
  repeat' (rw [Formula.sat.eq_7]; constructor)
  all_goals try simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_11]
  · exact wx_sat_here 15 (wFact "Init" [wP "K_AMF", wX]) rfl rfl (by decide)
  · exact wx_sat_here 6 (wFact "RadioAccessNetwork" [wS]) rfl rfl (by decide)
  · exact wx_sat_here 8 (wFact "RadioAccessNetwork" [wT]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "SessionHandover" [wPair wS wT,wX,wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "RekeyingCN" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 36 (wFact "HandoverPreparationDone" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 47 (wFact "RekeyingUE" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 59 (wFact "HandoverExecutionDone" [wP "1",wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 69 (wFact "NoIdentityRequests" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 72 (wFact "MobilityRegistrationUpdateDone" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 82 (wFact "HandoverExecutionDone" [wP "2",wnX,wnY]) rfl rfl (by decide)
  all_goals try (rintro ⟨_,_,_,h⟩; exact wx_absent rfl h)
  · exact wn_x_distinct
  · intro a k h
    exact wx_at_tag (a := "Init") (c := .pub "K_AMF") (ts := [.var ⟨"a",.msg⟩]) (n := 15) rfl rfl h
  · intro a k h
    exact wx_at_two (k := 6) (l := 8) rfl h
  · intro a b c d k h
    exact wx_at_single (n := 28) rfl h
  · intro a b k h
    exact wx_at_single (n := 28) rfl h
  · intro a b k h
    exact wx_at_single (n := 36) rfl h
  · intro a b k h
    exact wx_at_single (n := 47) rfl h
  · intro a b k h
    exact wx_at_tag (a := "HandoverExecutionDone") (c := .pub "1") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (n := 59) rfl rfl h
  · intro a b k h
    exact wx_at_single (n := 69) rfl h
  · intro a b k h
    exact wx_at_single (n := 72) rfl h
  · intro a b k h
    exact wx_at_tag (a := "HandoverExecutionDone") (c := .pub "2") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (n := 82) rfl rfl h
  · intro a b i j h
    exact (wx_at_single (n := 1) rfl h.1).trans (wx_at_single (n := 1) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 4) rfl h.1).trans (wx_at_single (n := 4) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 11) rfl h.1).trans (wx_at_single (n := 11) rfl h.2).symm
  · intro a b c d i j h
    exact (wx_at_single (n := 15) rfl h.1).trans (wx_at_single (n := 15) rfl h.2).symm

namespace executability_new_kamf_id_req_verified_aux
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
end executability_new_kamf_id_req_verified_aux

open executability_new_kamf_id_req_verified_aux in
theorem executability_new_kamf_id_req_verified : thy.ExistsTrace lemma_executability_new_kamf_id_req := by
  refine ⟨_, Trace.ofLists wniTrace, Theory.traces_of_run wni_run, wni_restrictions, ?_⟩
  intro θ
  unfold lemma_executability_new_kamf_id_req
  have hx : wnX.wellSorted thy.sig := by simp [wnX, thy, Term.wellSorted, wBin, wKdf, wX, wF, wP]
  have hy : wnY.wellSorted thy.sig := by simp [wnY, wnX, wnBase, thy, Term.wellSorted, wBin, wKdf, wX, wT, wF, wP]
  refine ⟨wDom wX, wDom wnX (hw := hx), wDom wnY (hw := hy), wDom wS, wDom wT, wTime 15, wTime 6, wTime 8, wTime 28, wTime 28, wTime 36, wTime 47, wTime 59, wTime 66, wTime 73, wTime 73, wTime 79, wTime 82, wTime 85, wTime 95, ?_⟩
  repeat' (rw [Formula.sat.eq_7]; constructor)
  all_goals try simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_11]
  · exact wx_sat_here 15 (wFact "Init" [wP "K_AMF", wX]) rfl rfl (by decide)
  · exact wx_sat_here 6 (wFact "RadioAccessNetwork" [wS]) rfl rfl (by decide)
  · exact wx_sat_here 8 (wFact "RadioAccessNetwork" [wT]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "SessionHandover" [wPair wS wT,wX,wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "RekeyingCN" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 36 (wFact "HandoverPreparationDone" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 47 (wFact "RekeyingUE" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 59 (wFact "HandoverExecutionDone" [wP "1",wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 66 (wFact "IdentityRequestSUCI" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 73 (wFact "IdentityResponseSUCI" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 73 (wFact "IdentityRequestPEI" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 79 (wFact "IdentityResponsePEI" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 82 (wFact "IdentityRequestsDone" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 85 (wFact "MobilityRegistrationUpdateDone" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 95 (wFact "HandoverExecutionDone" [wP "2",wnX,wnY]) rfl rfl (by decide)
  all_goals try (rintro ⟨_,_,_,h⟩; exact wx_absent rfl h)
  · exact wn_x_distinct
  · intro a k h
    exact wx_at_tag (a := "Init") (c := .pub "K_AMF") (ts := [.var ⟨"a",.msg⟩]) (n := 15) rfl rfl h
  · intro a k h
    exact wx_at_two (k := 6) (l := 8) rfl h
  · intro a b c d k h
    exact wx_at_single (n := 28) rfl h
  · intro a b k h
    exact wx_at_single (n := 28) rfl h
  · intro a b k h
    exact wx_at_single (n := 36) rfl h
  · intro a b k h
    exact wx_at_single (n := 47) rfl h
  · intro a b k h
    exact wx_at_tag (a := "HandoverExecutionDone") (c := .pub "1") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (n := 59) rfl rfl h
  · intro a b k h
    exact wx_at_single (n := 66) rfl h
  · intro a b k h
    exact wx_at_single (n := 73) rfl h
  · intro a b k h
    exact wx_at_single (n := 73) rfl h
  · intro a b k h
    exact wx_at_single (n := 79) rfl h
  · intro a b k h
    exact wx_at_single (n := 82) rfl h
  · intro a b k h
    exact wx_at_single (n := 85) rfl h
  · intro a b k h
    exact wx_at_tag (a := "HandoverExecutionDone") (c := .pub "2") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (n := 95) rfl rfl h
  · intro a b i j h
    exact (wx_at_single (n := 1) rfl h.1).trans (wx_at_single (n := 1) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 4) rfl h.1).trans (wx_at_single (n := 4) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 11) rfl h.1).trans (wx_at_single (n := 11) rfl h.2).symm
  · intro a b c d i j h
    exact (wx_at_single (n := 15) rfl h.1).trans (wx_at_single (n := 15) rfl h.2).symm

namespace executability_old_kamf_old_kamf_no_id_req_verified_aux
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem wo_satisfies : lemma_executability_old_kamf_old_kamf_no_id_req.holds thy.equations thy.sig (Trace.ofLists woTrace) := by
  intro θ
  unfold lemma_executability_old_kamf_old_kamf_no_id_req
  have hx : woX.wellSorted thy.sig := by simp [woX, thy, Term.wellSorted, wBin, wKdf, wF, wP]
  have hy : woY.wellSorted thy.sig := by simp [woY, woX, woG, thy, Term.wellSorted, wBin, wKdf, wS, wF, wP]
  refine ⟨wDom wX, wDom woX (hw := hx), wDom wY, wDom woY (hw := hy), wDom wS, wDom wT, wTime 15, wTime 6, wTime 8, wTime 28, wTime 84, wTime 90, wTime 28, wTime 36, wTime 47, wTime 59, wTime 69, wTime 72, wTime 82, wTime 90, wTime 98, wTime 109, wTime 121, wTime 131, wTime 134, wTime 144, ?_⟩
  repeat' (rw [Formula.sat.eq_7]; constructor)
  all_goals try simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_10, Formula.sat.eq_11]
  · exact wx_sat_here 15 (wFact "Init" [wP "K_AMF", wX]) rfl rfl (by decide)
  · exact wx_sat_here 6 (wFact "RadioAccessNetwork" [wS]) rfl rfl (by decide)
  · exact wx_sat_here 8 (wFact "RadioAccessNetwork" [wT]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "SessionHandover" [wPair wS wT,wX,wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 84 (wFact "HandoverInit" [wPair wS wT,wX,woX]) rfl rfl (by decide)
  · exact wx_sat_here 90 (wFact "SessionHandover" [wPair wT wS,woX,woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "NoRekeyingCN" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 36 (wFact "HandoverPreparationDone" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 47 (wFact "NoRekeyingUE" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 59 (wFact "HandoverExecutionDone" [wP "1",wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 69 (wFact "NoIdentityRequests" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 72 (wFact "MobilityRegistrationUpdateDone" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 82 (wFact "HandoverExecutionDone" [wP "2",wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 90 (wFact "NoRekeyingCN" [woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 98 (wFact "HandoverPreparationDone" [woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 109 (wFact "NoRekeyingUE" [woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 121 (wFact "HandoverExecutionDone" [wP "1",woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 131 (wFact "NoIdentityRequests" [woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 134 (wFact "MobilityRegistrationUpdateDone" [woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 144 (wFact "HandoverExecutionDone" [wP "2",woX,woY]) rfl rfl (by decide)
  all_goals try (rintro ⟨_,_,_,h⟩; exact wx_absent rfl h)
  all_goals try exact wo_y_distinct
  · exact wo_time_lt (n := 28) (m := 84) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 84) (m := 90) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 28) (m := 90) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 36) (m := 98) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 47) (m := 109) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 59) (m := 121) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 69) (m := 131) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 72) (m := 134) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 82) (m := 144) rfl rfl (by decide +kernel)
  · intro a k h
    exact wx_at_tag (a := "Init") (c := .pub "K_AMF") (ts := [.var ⟨"a",.msg⟩]) (n := 15) rfl rfl h
  · intro a k h
    exact wx_at_two (k := 6) (l := 8) rfl h
  · intro a b c k h
    exact wx_at_single (n := 84) rfl h
  · intro a b c d k h
    exact wx_at_two (k := 28) (l := 90) rfl h
  · intro a b k h
    exact wx_at_two (k := 28) (l := 90) rfl h
  · intro a b k h
    exact wx_at_two (k := 36) (l := 98) rfl h
  · intro a b k h
    exact wx_at_two (k := 47) (l := 109) rfl h
  · intro a b k h
    exact wo_at_tag_two (a := "HandoverExecutionDone") (c := .pub "1") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (k := 59) (l := 121) rfl rfl h
  · intro a b k h
    exact wx_at_two (k := 69) (l := 131) rfl h
  · intro a b k h
    exact wx_at_two (k := 72) (l := 134) rfl h
  · intro a b k h
    exact wo_at_tag_two (a := "HandoverExecutionDone") (c := .pub "2") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (k := 82) (l := 144) rfl rfl h
  · intro a b i j h
    exact (wx_at_single (n := 1) rfl h.1).trans (wx_at_single (n := 1) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 4) rfl h.1).trans (wx_at_single (n := 4) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 11) rfl h.1).trans (wx_at_single (n := 11) rfl h.2).symm
  · intro a b c d i j h
    exact (wx_at_single (n := 15) rfl h.1).trans (wx_at_single (n := 15) rfl h.2).symm
end executability_old_kamf_old_kamf_no_id_req_verified_aux

open executability_old_kamf_old_kamf_no_id_req_verified_aux in
theorem executability_old_kamf_old_kamf_no_id_req_verified : thy.ExistsTrace lemma_executability_old_kamf_old_kamf_no_id_req := by
  exact ⟨_, Trace.ofLists woTrace, Theory.traces_of_run wo_run, wo_restrictions, wo_satisfies⟩

namespace executability_old_kamf_new_kamf_no_id_req_verified_aux
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem won_satisfies : lemma_executability_old_kamf_new_kamf_no_id_req.holds thy.equations thy.sig (Trace.ofLists wonTrace) := by
  intro θ
  unfold lemma_executability_old_kamf_new_kamf_no_id_req
  have hx : woX.wellSorted thy.sig := by simp [woX, thy, Term.wellSorted, wBin, wKdf, wF, wP]
  have hx' : wonX.wellSorted thy.sig := by simp [wonX, woX, thy, Term.wellSorted, wBin, wKdf, wF, wP]
  have hy : wonY.wellSorted thy.sig := by simp [wonY, wonX, woX, thy, Term.wellSorted, wBin, wKdf, wS, wF, wP]
  refine ⟨wDom wX, wDom woX (hw := hx), wDom wonX (hw := hx'), wDom wY, wDom wonY (hw := hy), wDom wS, wDom wT, wTime 15, wTime 6, wTime 8, wTime 28, wTime 84, wTime 90, wTime 28, wTime 36, wTime 47, wTime 59, wTime 69, wTime 72, wTime 82, wTime 90, wTime 98, wTime 109, wTime 121, wTime 131, wTime 134, wTime 144, ?_⟩
  repeat' (rw [Formula.sat.eq_7]; constructor)
  all_goals try simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_10, Formula.sat.eq_11]
  · exact wx_sat_here 15 (wFact "Init" [wP "K_AMF", wX]) rfl rfl (by decide)
  · exact wx_sat_here 6 (wFact "RadioAccessNetwork" [wS]) rfl rfl (by decide)
  · exact wx_sat_here 8 (wFact "RadioAccessNetwork" [wT]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "SessionHandover" [wPair wS wT,wX,wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 84 (wFact "HandoverInit" [wPair wS wT,wX,woX]) rfl rfl (by decide)
  · exact wx_sat_here 90 (wFact "SessionHandover" [wPair wT wS,woX,wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "NoRekeyingCN" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 36 (wFact "HandoverPreparationDone" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 47 (wFact "NoRekeyingUE" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 59 (wFact "HandoverExecutionDone" [wP "1",wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 69 (wFact "NoIdentityRequests" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 72 (wFact "MobilityRegistrationUpdateDone" [wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 82 (wFact "HandoverExecutionDone" [wP "2",wX,wY]) rfl rfl (by decide)
  · exact wx_sat_here 90 (wFact "RekeyingCN" [wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 98 (wFact "HandoverPreparationDone" [wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 109 (wFact "RekeyingUE" [wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 121 (wFact "HandoverExecutionDone" [wP "1",wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 131 (wFact "NoIdentityRequests" [wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 134 (wFact "MobilityRegistrationUpdateDone" [wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 144 (wFact "HandoverExecutionDone" [wP "2",wonX,wonY]) rfl rfl (by decide)
  all_goals try (rintro ⟨_,_,_,h⟩; exact wx_absent rfl h)
  all_goals try exact won_y_distinct
  · exact wo_time_lt (n := 28) (m := 84) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 84) (m := 90) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 28) (m := 90) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 36) (m := 98) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 47) (m := 109) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 59) (m := 121) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 69) (m := 131) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 72) (m := 134) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 82) (m := 144) rfl rfl (by decide +kernel)
  · intro a k h
    exact wx_at_tag (a := "Init") (c := .pub "K_AMF") (ts := [.var ⟨"a",.msg⟩]) (n := 15) rfl rfl h
  · intro a k h
    exact wx_at_two (k := 6) (l := 8) rfl h
  · intro a b c k h
    exact wx_at_single (n := 84) rfl h
  · intro a b c d k h
    exact wx_at_two (k := 28) (l := 90) rfl h
  · intro a b k h
    exact wx_at_single (n := 28) rfl h
  · intro a b k h
    exact wx_at_single (n := 90) rfl h
  · intro a b k h
    exact wx_at_two (k := 36) (l := 98) rfl h
  · intro a b k h
    exact wx_at_single (n := 47) rfl h
  · intro a b k h
    exact wx_at_single (n := 109) rfl h
  · intro a b k h
    exact wo_at_tag_two (a := "HandoverExecutionDone") (c := .pub "1") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (k := 59) (l := 121) rfl rfl h
  · intro a b k h
    exact wx_at_two (k := 69) (l := 131) rfl h
  · intro a b k h
    exact wx_at_two (k := 72) (l := 134) rfl h
  · intro a b k h
    exact wo_at_tag_two (a := "HandoverExecutionDone") (c := .pub "2") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (k := 82) (l := 144) rfl rfl h
  · intro a b i j h
    exact (wx_at_single (n := 1) rfl h.1).trans (wx_at_single (n := 1) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 4) rfl h.1).trans (wx_at_single (n := 4) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 11) rfl h.1).trans (wx_at_single (n := 11) rfl h.2).symm
  · intro a b c d i j h
    exact (wx_at_single (n := 15) rfl h.1).trans (wx_at_single (n := 15) rfl h.2).symm
end executability_old_kamf_new_kamf_no_id_req_verified_aux

open executability_old_kamf_new_kamf_no_id_req_verified_aux in
theorem executability_old_kamf_new_kamf_no_id_req_verified : thy.ExistsTrace lemma_executability_old_kamf_new_kamf_no_id_req := by
    exact ⟨_, Trace.ofLists wonTrace, Theory.traces_of_run won_run, won_restrictions, won_satisfies⟩

namespace executability_new_kamf_new_kamf_no_id_req_verified_aux
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem wnn_satisfies : lemma_executability_new_kamf_new_kamf_no_id_req.holds thy.equations thy.sig (Trace.ofLists wnnTrace) := by
  intro θ
  unfold lemma_executability_new_kamf_new_kamf_no_id_req
  have hx2 : wnX.wellSorted thy.sig := by simp [wnX, wX, thy, Term.wellSorted, wBin, wKdf, wF, wP]
  have hy1 : wnY.wellSorted thy.sig := by simp [wnY, wnBase, wnX, wX, thy, Term.wellSorted, wBin, wKdf, wT, wF, wP]
  have hx3 : woX.wellSorted thy.sig := by simp [woX, thy, Term.wellSorted, wBin, wKdf, wF, wP]
  have hx4 : wonX.wellSorted thy.sig := by simp [wonX, woX, thy, Term.wellSorted, wBin, wKdf, wF, wP]
  have hy2 : wonY.wellSorted thy.sig := by simp [wonY, wonX, woX, thy, Term.wellSorted, wBin, wKdf, wS, wF, wP]
  refine ⟨wDom wX, wDom wnX (hw := hx2), wDom woX (hw := hx3), wDom wonX (hw := hx4), wDom wnY (hw := hy1), wDom wonY (hw := hy2), wDom wS, wDom wT, wTime 15, wTime 6, wTime 8, wTime 28, wTime 84, wTime 90, wTime 28, wTime 36, wTime 47, wTime 59, wTime 69, wTime 72, wTime 82, wTime 90, wTime 98, wTime 109, wTime 121, wTime 131, wTime 134, wTime 144, ?_⟩
  repeat' (rw [Formula.sat.eq_7]; constructor)
  all_goals try simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_10, Formula.sat.eq_11]
  · exact wx_sat_here 15 (wFact "Init" [wP "K_AMF", wX]) rfl rfl (by decide)
  · exact wx_sat_here 6 (wFact "RadioAccessNetwork" [wS]) rfl rfl (by decide)
  · exact wx_sat_here 8 (wFact "RadioAccessNetwork" [wT]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "SessionHandover" [wPair wS wT,wX,wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 84 (wFact "HandoverInit" [wPair wS wT,wnX,woX]) rfl rfl (by decide)
  · exact wx_sat_here 90 (wFact "SessionHandover" [wPair wT wS,woX,wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "RekeyingCN" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 36 (wFact "HandoverPreparationDone" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 47 (wFact "RekeyingUE" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 59 (wFact "HandoverExecutionDone" [wP "1",wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 69 (wFact "NoIdentityRequests" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 72 (wFact "MobilityRegistrationUpdateDone" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 82 (wFact "HandoverExecutionDone" [wP "2",wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 90 (wFact "RekeyingCN" [wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 98 (wFact "HandoverPreparationDone" [wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 109 (wFact "RekeyingUE" [wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 121 (wFact "HandoverExecutionDone" [wP "1",wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 131 (wFact "NoIdentityRequests" [wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 134 (wFact "MobilityRegistrationUpdateDone" [wonX,wonY]) rfl rfl (by decide)
  · exact wx_sat_here 144 (wFact "HandoverExecutionDone" [wP "2",wonX,wonY]) rfl rfl (by decide)
  all_goals try (rintro ⟨_,_,_,h⟩; exact wx_absent rfl h)
  all_goals try exact wnn_y_distinct
  · exact wo_time_lt (n := 28) (m := 84) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 84) (m := 90) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 28) (m := 90) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 36) (m := 98) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 47) (m := 109) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 59) (m := 121) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 69) (m := 131) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 72) (m := 134) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 82) (m := 144) rfl rfl (by decide +kernel)
  · intro a k h
    exact wx_at_tag (a := "Init") (c := .pub "K_AMF") (ts := [.var ⟨"a",.msg⟩]) (n := 15) rfl rfl h
  · intro a k h
    exact wx_at_two (k := 6) (l := 8) rfl h
  · intro a b c k h
    exact wx_at_single (n := 84) rfl h
  · intro a b c d k h
    exact wx_at_two (k := 28) (l := 90) rfl h
  · intro a b k h
    exact wx_at_two (k := 28) (l := 90) rfl h
  · intro a b k h
    exact wx_at_two (k := 36) (l := 98) rfl h
  · intro a b k h
    exact wx_at_two (k := 47) (l := 109) rfl h
  · intro a b k h
    exact wo_at_tag_two (a := "HandoverExecutionDone") (c := .pub "1") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (k := 59) (l := 121) rfl rfl h
  · intro a b k h
    exact wx_at_two (k := 69) (l := 131) rfl h
  · intro a b k h
    exact wx_at_two (k := 72) (l := 134) rfl h
  · intro a b k h
    exact wo_at_tag_two (a := "HandoverExecutionDone") (c := .pub "2") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (k := 82) (l := 144) rfl rfl h
  · intro a b i j h
    exact (wx_at_single (n := 1) rfl h.1).trans (wx_at_single (n := 1) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 4) rfl h.1).trans (wx_at_single (n := 4) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 11) rfl h.1).trans (wx_at_single (n := 11) rfl h.2).symm
  · intro a b c d i j h
    exact (wx_at_single (n := 15) rfl h.1).trans (wx_at_single (n := 15) rfl h.2).symm
end executability_new_kamf_new_kamf_no_id_req_verified_aux

open executability_new_kamf_new_kamf_no_id_req_verified_aux in
theorem executability_new_kamf_new_kamf_no_id_req_verified : thy.ExistsTrace lemma_executability_new_kamf_new_kamf_no_id_req := by
  exact ⟨_, Trace.ofLists wnnTrace, Theory.traces_of_run wnn_run, wnn_restrictions, wnn_satisfies⟩

namespace executability_new_kamf_old_kamf_no_id_req_verified_aux
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem wno_satisfies : lemma_executability_new_kamf_old_kamf_no_id_req.holds thy.equations thy.sig (Trace.ofLists wnoTrace) := by
  intro θ
  unfold lemma_executability_new_kamf_old_kamf_no_id_req
  have hx2 : wnX.wellSorted thy.sig := by simp [wnX, wX, thy, Term.wellSorted, wBin, wKdf, wF, wP]
  have hy1 : wnY.wellSorted thy.sig := by simp [wnY, wnBase, wnX, wX, thy, Term.wellSorted, wBin, wKdf, wT, wF, wP]
  have hx3 : woX.wellSorted thy.sig := by simp [woX, thy, Term.wellSorted, wBin, wKdf, wF, wP]
  have hy2 : woY.wellSorted thy.sig := by simp [woY, woG, woX, thy, Term.wellSorted, wBin, wKdf, wS, wF, wP]
  refine ⟨wDom wX, wDom wnX (hw := hx2), wDom woX (hw := hx3), wDom wnY (hw := hy1), wDom woY (hw := hy2), wDom wS, wDom wT, wTime 15, wTime 6, wTime 8, wTime 28, wTime 84, wTime 90, wTime 28, wTime 36, wTime 47, wTime 59, wTime 69, wTime 72, wTime 82, wTime 90, wTime 98, wTime 109, wTime 121, wTime 131, wTime 134, wTime 144, ?_⟩
  repeat' (rw [Formula.sat.eq_7]; constructor)
  all_goals try simp only [Formula.sat.eq_4, Formula.sat.eq_5, Formula.sat.eq_6, Formula.sat.eq_7, Formula.sat.eq_8, Formula.sat.eq_9, Formula.sat.eq_10, Formula.sat.eq_11]
  · exact wx_sat_here 15 (wFact "Init" [wP "K_AMF", wX]) rfl rfl (by decide)
  · exact wx_sat_here 6 (wFact "RadioAccessNetwork" [wS]) rfl rfl (by decide)
  · exact wx_sat_here 8 (wFact "RadioAccessNetwork" [wT]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "SessionHandover" [wPair wS wT,wX,wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 84 (wFact "HandoverInit" [wPair wS wT,wnX,woX]) rfl rfl (by decide)
  · exact wx_sat_here 90 (wFact "SessionHandover" [wPair wT wS,woX,woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 28 (wFact "RekeyingCN" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 36 (wFact "HandoverPreparationDone" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 47 (wFact "RekeyingUE" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 59 (wFact "HandoverExecutionDone" [wP "1",wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 69 (wFact "NoIdentityRequests" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 72 (wFact "MobilityRegistrationUpdateDone" [wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 82 (wFact "HandoverExecutionDone" [wP "2",wnX,wnY]) rfl rfl (by decide)
  · exact wx_sat_here 90 (wFact "NoRekeyingCN" [woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 98 (wFact "HandoverPreparationDone" [woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 109 (wFact "NoRekeyingUE" [woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 121 (wFact "HandoverExecutionDone" [wP "1",woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 131 (wFact "NoIdentityRequests" [woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 134 (wFact "MobilityRegistrationUpdateDone" [woX,woY]) rfl rfl (by decide)
  · exact wx_sat_here 144 (wFact "HandoverExecutionDone" [wP "2",woX,woY]) rfl rfl (by decide)
  all_goals try (rintro ⟨_,_,_,h⟩; exact wx_absent rfl h)
  all_goals try exact wno_y_distinct
  · exact wo_time_lt (n := 28) (m := 84) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 84) (m := 90) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 28) (m := 90) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 36) (m := 98) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 47) (m := 109) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 59) (m := 121) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 69) (m := 131) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 72) (m := 134) rfl rfl (by decide +kernel)
  · exact wo_time_lt (n := 82) (m := 144) rfl rfl (by decide +kernel)
  · intro a k h
    exact wx_at_tag (a := "Init") (c := .pub "K_AMF") (ts := [.var ⟨"a",.msg⟩]) (n := 15) rfl rfl h
  · intro a k h
    exact wx_at_two (k := 6) (l := 8) rfl h
  · intro a b c k h
    exact wx_at_single (n := 84) rfl h
  · intro a b c d k h
    exact wx_at_two (k := 28) (l := 90) rfl h
  · intro a b k h
    exact wx_at_single (n := 90) rfl h
  · intro a b k h
    exact wx_at_single (n := 28) rfl h
  · intro a b k h
    exact wx_at_two (k := 36) (l := 98) rfl h
  · intro a b k h
    exact wx_at_single (n := 47) rfl h
  · intro a b k h
    exact wx_at_single (n := 109) rfl h
  · intro a b k h
    exact wo_at_tag_two (a := "HandoverExecutionDone") (c := .pub "1") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (k := 59) (l := 121) rfl rfl h
  · intro a b k h
    exact wx_at_two (k := 69) (l := 131) rfl h
  · intro a b k h
    exact wx_at_two (k := 72) (l := 134) rfl h
  · intro a b k h
    exact wo_at_tag_two (a := "HandoverExecutionDone") (c := .pub "2") (ts := [.var ⟨"a",.msg⟩,.var ⟨"b",.msg⟩]) (k := 82) (l := 144) rfl rfl h
  · intro a b i j h
    exact (wx_at_single (n := 1) rfl h.1).trans (wx_at_single (n := 1) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 4) rfl h.1).trans (wx_at_single (n := 4) rfl h.2).symm
  · intro a b i j h
    exact (wx_at_single (n := 11) rfl h.1).trans (wx_at_single (n := 11) rfl h.2).symm
  · intro a b c d i j h
    exact (wx_at_single (n := 15) rfl h.1).trans (wx_at_single (n := 15) rfl h.2).symm
end executability_new_kamf_old_kamf_no_id_req_verified_aux

open executability_new_kamf_old_kamf_no_id_req_verified_aux in
theorem executability_new_kamf_old_kamf_no_id_req_verified : thy.ExistsTrace lemma_executability_new_kamf_old_kamf_no_id_req := by
  exact ⟨_, Trace.ofLists wnoTrace, Theory.traces_of_run wno_run, wno_restrictions, wno_satisfies⟩

namespace injectiveagreement_ue_cn_k_amf_verified_aux
set_option maxHeartbeats 3500000 in
theorem ho_finish_view : hoProtocolView := by
  unfold hoProtocolView
  intro b k ρ r hr hs hu hvals hfr hboot hcn hflag hrev hp
  have hpub : ∀ s, hoSafe b k (.atom (.pub s)) := ho_safe_pub b k hs
  have hfresh : ∀ v, hoFV ρ v ≠ b.seed → hoSafe b k (hoFV ρ v) := by
    intro v h; obtain ⟨n,hn⟩ := hvals v; rw [hn] at h ⊢; exact h
  obtain ⟨hdeep,hdeeper⟩ := ho_key_shape_helpers b k hu hs
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst r
  all_goals try (have hb : hoBootPair b ρ := hboot (by first | exact Or.inl rfl | exact Or.inr rfl); obtain ⟨hown1,hown2,hown3⟩ := ho_owner_keys b k ρ hs hu hvals hb; simp only [hoBase,hoGnb,hoP] at hown2 hown3)
  all_goals try (have hc : hoInputKeys b ρ := hcn (by first | exact Or.inl rfl | exact Or.inr rfl); obtain ⟨hkeys1,hkeys2,hkeys3⟩ := ho_forward_keys_safe b k ρ hs hu hc; have hkeys4 := ho_key_sep b k _ (hoFV ρ "TRAN_ID") hs hu hkeys3; simp only [hoNew,hoP] at hkeys1 hkeys2; simp only [hoSafe.eq_3] at hkeys2 hkeys3 hkeys4)
  all_goals try (have hfg : hoFlagGuard b k ρ := hflag rfl)
  all_goals try (have hrev1 : hoFV ρ "SUPI" ≠ b.supi := ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_SEAF") (hoFVar "K_SEAF")) hrev (by decide))
  all_goals try (have hrev2 : hoFV ρ "SUPI" ≠ b.supi := ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_AMF") (hoMVar "K_AMF")) hrev (by decide))
  all_goals try (have hrev3 : hoFV ρ "SUPI" ≠ b.supi := ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_gNB") (hoMVar "K_gNB")) hrev (by decide))
  all_goals simp only [hoVP,hoVC,rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,Multiset.mem_coe,List.forall_mem_cons,List.not_mem_nil,forall_const,false_implies,implies_true,and_true] at hp ⊢
  all_goals simp (config := {decide := true}) only [hoVF,hoView,agEval,hoSelect,Model.eval_var,Model.eval_const,Model.eval_app,List.map_cons,List.map_nil,List.filterMap_cons,List.filterMap_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,hoModel,hoOp,hoSafe.eq_2,hoSafe.eq_4,hoSafe.eq_5,hoSafe.eq_6,hoSafe.eq_7,hoPlainFlag,List.forall_mem_cons,List.not_mem_nil,forall_const,false_implies,implies_true,and_true,true_and,Option.some.injEq,reduceCtorEq,not_false_eq_true,hpub,hdeep,hdeeper] at hp ⊢
  all_goals clear hvals hpub hdeep hdeeper hboot hcn hflag hrev
  all_goals try solve | tauto
  all_goals repeat' apply And.intro
  all_goals first | assumption | trivial | (apply hfresh; apply hfr <;> decide) | (exact fun h₁ h₂ => hfg h₁ (Option.some.inj h₂)) | (exact Or.inl hkeys4) | (solve | tauto)
end injectiveagreement_ue_cn_k_amf_verified_aux

open injectiveagreement_ue_cn_k_amf_verified_aux in
theorem injectiveagreement_ue_cn_k_amf_verified : thy.AllTraces lemma_injectiveagreement_ue_cn_k_amf := by
  exact ho_origin_reduce (ho_command_suffices (ho_command_from_view ho_finish_view))

namespace injectiveagreement_cn_ue_k_amf_verified_aux
set_option maxHeartbeats 12000000 in
theorem hc_finish : hcProtocol := by
  intro b k ρ r hr hs hu hvals hfr hboot hcn hcomp hrev hp
  have hpub : ∀ s, hcSafe b k (.atom (.pub s)) := ho_safe_pub b false hs
  have hfresh : ∀ v, hoFV ρ v ≠ b.seed → hcSafe b k (hoFV ρ v) := by
    intro v h; obtain ⟨n,hn⟩ := hvals v; rw [hn] at h ⊢; exact h
  have hUnion : ∀ a d, hcSafe b k (hoUnion a d) := fun _ _ => trivial
  have hDeep : ∀ x y z, hcSafe b k (.kdf x (.kdf y z)) := (ho_key_shape_helpers b false hu hs).1
  have hDeeper : ∀ x y z w, hcSafe b k (.kdf (.kdf (.kdf x y) z) w) := (ho_key_shape_helpers b false hu hs).2
  have erase1 := fun p n ts => (hc_view_erased b k ρ p n ts).1
  have erase2 := fun p n ts => (hc_view_erased b k ρ p n ts).2
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst r
  all_goals try (have hb : hoBootPair b ρ := hboot (by first | exact Or.inl rfl | exact Or.inr rfl); obtain ⟨hown1,hown2,hown3⟩ := ho_owner_keys b false ρ hs hu hvals hb; have hown1' : hcSafe b k (hoFV ρ "K_SEAF") ∨ hoFV ρ "SUPI" = b.supi := by obtain ⟨_,hn⟩ := hvals "K_SEAF"; rw [hn] at hown1 ⊢; exact hown1)
  all_goals try (have hc : hoInputKeys b ρ := hcn (by first | exact Or.inl rfl | exact Or.inr rfl); obtain ⟨hkeys1,hkeys2,hkeys3⟩ := ho_forward_keys_safe b false ρ hs hu hc; have hkeys4 := ho_key_sep b false _ (hoFV ρ "TRAN_ID") hs hu hkeys3)
  all_goals try (have hreg := hcomp (by first | exact Or.inl rfl | exact Or.inr rfl))
  all_goals try (have hrev1 : hoFV ρ "SUPI" ≠ b.supi := ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_SEAF") (hoFVar "K_SEAF")) hrev (by decide))
  all_goals try (have hrev2 : hoFV ρ "SUPI" ≠ b.supi := ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_AMF") (hoMVar "K_AMF")) hrev (by decide))
  all_goals try (have hrev3 : hoFV ρ "SUPI" ≠ b.supi := ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_gNB") (hoMVar "K_gNB")) hrev (by decide))
  all_goals simp only [hcVP,hcVC,rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,Multiset.mem_coe,List.forall_mem_cons,List.not_mem_nil,forall_const,false_implies,implies_true,erase1,erase2,and_true,true_and] at hp ⊢
  all_goals try solve | exact hp | trivial
  all_goals try simp only [hcView,agEval,List.map_cons,List.map_nil] at hp ⊢
  all_goals try dsimp only [hoModel,Model.eval,Model.evalList,hoOp] at hp ⊢
  all_goals try simp (config := {decide := true}) only [hoSelect,List.filterMap_cons,List.filterMap_nil,List.getElem?_cons,List.getElem?_nil,List.forall_mem_cons,List.forall_mem_singleton,List.not_mem_nil,forall_const,false_implies,implies_true,and_true,true_and,hcSafe.eq_2,hcSafe.eq_4,hcSafe.eq_5,hcSafe.eq_6,hcSafe.eq_7,hcReg,hoP,reduceCtorEq,not_false_eq_true,hpub,hDeep,hDeeper,hUnion,ite_true,ite_false] at hp ⊢
  all_goals try simp only [hcSafe.eq_3,hoSafe.eq_3,hoNew,hoBase,hoGnb,hoP,hoMV,hoFV] at *
  all_goals clear hvals hpub hDeep hDeeper hUnion hboot hcn hcomp hrev erase1 erase2
  all_goals try solve | tauto
  all_goals repeat' apply And.intro
  all_goals first | assumption | trivial | (apply hfresh; apply hfr <;> decide) | (exact Or.inl hkeys4) | (solve | tauto) | (intro he; have hh := Const.pub.inj (HoV.atom.inj he); contradiction)
end injectiveagreement_cn_ue_k_amf_verified_aux

open injectiveagreement_cn_ue_k_amf_verified_aux in
theorem injectiveagreement_cn_ue_k_amf_verified : thy.AllTraces lemma_injectiveagreement_cn_ue_k_amf := by
    exact hc_formula (hc_reduce_origin (hc_origin hc_finish)) (hc_reduce_inj (hc_inj hc_budget))

namespace injectiveagreement_ue_tran_k_gnb_star_verified_aux
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 2000 in
theorem ht_protocol_complete : htProtocol := by
  intro b k t ρ r hr hs hu hvals hfr hboot hcn hflag hrev hp
  have hpub : ∀ s, htSafe b k t (.atom (.pub s)) := ho_safe_pub b k hs
  have hfresh : ∀ v, hoFV ρ v ≠ b.seed → htSafe b k t (hoFV ρ v) := by
    intro v h; obtain ⟨n,hn⟩ := hvals v; rw [hn] at h ⊢; exact h
  obtain ⟨hd,hdd⟩ := ho_key_shape_helpers b k hu hs
  have hdeep : ∀ x y z, htSafe b k t (.kdf x (.kdf y z)) := hd
  have hdeeper : ∀ x y z w, htSafe b k t (.kdf (.kdf (.kdf x y) z) w) := hdd
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst r
  all_goals try (have hb : hoBootPair b ρ := hboot (by first | exact Or.inl rfl | exact Or.inr rfl); obtain ⟨hown1,hown2,hown3⟩ := ho_owner_keys b k ρ hs hu hvals hb; have ho1 : htSafe b k t (hoFV ρ "K_SEAF") ∨ hoFV ρ "SUPI" = b.supi := hown1.imp (fun h => by obtain ⟨n,hn⟩ := hvals "K_SEAF"; rw [hn] at h ⊢; exact h) id; have ho2 : htSafe b k t (hoBase (hoFV ρ "K_SEAF") (hoFV ρ "SUPI")) ∨ hoFV ρ "SUPI" = b.supi := hown2; have ho3 : htSafe b k t (hoGnb (hoBase (hoFV ρ "K_SEAF") (hoFV ρ "SUPI"))) ∨ hoFV ρ "SUPI" = b.supi := hown3; simp only [hoBase,hoGnb,hoP] at ho2 ho3)
  all_goals try (have hc : hoInputKeys b ρ := hcn (by first | exact Or.inl rfl | exact Or.inr rfl); obtain ⟨hkeys1,hkeys2,hkeys3⟩ := ho_forward_keys_safe b k ρ hs hu hc; have hnew : htSafe b k t (hoNew (hoMV ρ "K_AMF")) ∨ hoFV ρ "SUPI" = b.supi := hkeys1; have hbase : htSafe b k t (.kdf (hoNew (hoMV ρ "K_AMF")) (hoP "MAX_NAS_COUNT")) := hkeys2; have hnh : htSafe b k t (.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH")) := hkeys3; have hstar : htSafe b k t (.kdf (.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH")) (hoFV ρ "TRAN_ID")) := ho_key_sep b k _ _ hs hu hkeys3; simp only [hoNew,hoP] at hnew hbase)
  all_goals try (have hfg : htGuard b k t ρ := hflag rfl)
  all_goals try (have hrev1 : hoFV ρ "SUPI" ≠ b.supi := ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_SEAF") (hoFVar "K_SEAF")) hrev (by decide))
  all_goals try (have hrev2 : hoFV ρ "SUPI" ≠ b.supi := ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_AMF") (hoMVar "K_AMF")) hrev (by decide))
  all_goals try (have hrev3 : hoFV ρ "SUPI" ≠ b.supi := ho_reveal_guard b ρ _ (hoFVar "SUPI") (wPair (wP "K_gNB") (hoMVar "K_gNB")) hrev (by decide))
  all_goals simp only [htVP,htVC,rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,Multiset.mem_coe,List.forall_mem_cons,List.not_mem_nil,forall_const,false_implies,implies_true,and_true] at hp ⊢
  all_goals simp (config := {decide := true}) only [htView,agEval,hoSelect,Model.eval_var,Model.eval_const,Model.eval_app,List.map_cons,List.map_nil,List.filterMap_cons,List.filterMap_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,hoModel,hoOp,htSafe.eq_2,htSafe.eq_4,htSafe.eq_5,htSafe.eq_6,htSafe.eq_7,hoPlainFlag,htCmdTarget,List.forall_mem_cons,List.not_mem_nil,forall_const,false_implies,implies_true,and_true,true_and,Option.some.injEq,reduceCtorEq,not_false_eq_true,hpub,hdeep,hdeeper] at hp ⊢
  all_goals clear hvals hpub hdeep hdeeper hd hdd hboot hcn hflag hrev
  all_goals try simp only [hnh,hbase] at *
  all_goals try solve | tauto
  all_goals repeat' first | assumption | apply And.intro
  all_goals first | assumption | trivial | (apply hfresh; apply hfr <;> decide) | (exact fun h₁ h₂ h₃ => hfg h₁ h₂ (Option.some.inj h₃)) | (exact Or.inl hstar) | (solve | tauto)
end injectiveagreement_ue_tran_k_gnb_star_verified_aux

open injectiveagreement_ue_tran_k_gnb_star_verified_aux in
theorem injectiveagreement_ue_tran_k_gnb_star_verified : thy.AllTraces lemma_injectiveagreement_ue_tran_k_gnb_star := by
  exact ht_formula (ht_origin ht_protocol_complete) ht_injective

namespace injectiveagreement_tran_ue_k_gnb_star_verified_aux
theorem hj_protocol2_final : hjProtocol2 := by
  intro b bar ρ r hr hs hv hg hb hi hc hrv ho hp
  have hfr : ∀ v, frFact (hoFVar v) ∈ r.prems → v ≠ "K_SEAF" → hjSafe b bar (hoFV ρ v) := by
    intro v hm hn; have hh := hg v hm hn; obtain ⟨n,e⟩ := hv v; rw [e] at hh ⊢; exact hh
  have hroot : ∀ v, hjRoot (ρ ⟨v,.fresh⟩) = ρ ⟨v,.fresh⟩ := by intro v; obtain ⟨n,hn⟩ := hv v; change ρ ⟨v,.fresh⟩ = _ at hn; rw [hn]; rfl
  have hboot := fun h => hj_init_key b bar ρ hv (hb h)
  have hrev := hj_reveal_sup b ρ r hrv
  have hpub := hj_safe_pub b bar hs
  have hpub' : ∀ s, HoV.atom (.pub s) ≠ b.seed := hpub
  have hpPlain : ∀ a d, HoV.pair a d ≠ HoV.atom (.pub "handover_confirm") := fun _ _ h => HoV.noConfusion h
  have hsu (a d : HoV) : hjSafe b bar (hoOp ⟨"union",2⟩ [a,d]) := True.intro
  have hreduce : ∀ a m, a ≠ b.core → hjSecure b bar a m → hjSafe b bar m := by
    rintro a m hn (h | ⟨_,_,_,_,_,_,he,_⟩)
    · exact h
    · exact (hn he).elim
  have htag : ∀ a n x, n ≠ "ho_req" → (hjSecure b bar a (.pair (.atom (.pub n)) x) ↔ hjSafe b bar (.pair (.atom (.pub n)) x)) := hj_sec_tag b bar
  have hatom : ∀ a n, hjSecure b bar a (.atom (.pub n)) := fun _ n => .inl (hpub n)
  clear hb hg hrv
  simp only [hjVC,hjVP] at hp ⊢
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r
  all_goals try (have hb0 := hboot (Or.inl rfl))
  all_goals try (have hb0 := hboot (Or.inr rfl))
  all_goals try (have hi0 := hi (Or.inl rfl))
  all_goals try (have hi0 := hi (Or.inr rfl))
  all_goals try (have hc0 := hc rfl)
  all_goals try (have ho0 := ho rfl)
  all_goals try (have hr0 := hrev (Or.inl rfl))
  all_goals try (have hr0 := hrev (Or.inr (Or.inl rfl)))
  all_goals try (have hr0 := hrev (Or.inr (Or.inr (Or.inl rfl))))
  all_goals try (have hr0 := hrev (Or.inr (Or.inr (Or.inr rfl))))
  all_goals clear hboot hi hc ho hrev
  all_goals simp only [rule_send_secure,rule_receive_secure,rule_secureChannel_compromised_in,rule_secureChannel_compromised_out,rule_init_CN,rule_init_HN,rule_init_RAN,rule_create_UE,rule_init_UE,rule_connect_networks_N2,rule_reveal_sk_HN,rule_reveal_supi,rule_reveal_ltk_k_seaf,rule_reveal_session_key_k_amf,rule_reveal_session_key_k_gnb,rule_reveal_intermediate_key_nh,rule_sran_snd_ho_req,rule_cn_fwd_ho_req_hkd_old_kamf,rule_cn_fwd_ho_req_hkd_new_kamf,rule_tran_rcv_ho_req_snd_ack,rule_cn_rcv_ho_req_ack,rule_cn_snd_ho_cmd,rule_sran_fwd_ho_cmd_snd_uplink_ran_status_transfer,rule_ue_rcv_ho_cmd_old_kamf,rule_ue_rcv_ho_cmd_new_kamf,rule_cn_rcv_upnlink_ran_status_transfer_snd_downlink_ran_status_transfer,rule_ue_snd_ho_confirm,rule_tran_rcv_ran_status_transfer_and_ho_confirm_snd_ho_notify,rule_cn_rcv_ho_notify,rule_ue_snd_registration_req,rule_tran_fwd_registration_req,rule_cn_rcv_registration_req_snd_registration_accept,rule_cn_snd_identity_req_suci,rule_ue_rcv_identity_req_suci_snd_rsp,rule_cn_rcv_identity_rsp_suci_snd_identity_req_pei,rule_ue_rcv_identity_req_pei_snd_rsp,rule_cn_rcv_identity_rsp_pei_snd_registration_accept,rule_ue_rcv_registration_accept_snd_registration_complete_1,rule_ue_rcv_registration_accept_snd_registration_complete_2,rule_cn_rcv_registration_complete_snd_rrc_iai,rule_tran_rcv_rrc_iai,rule_cn_snd_ue_context_release_cmd,rule_sran_rcv_ue_context_release_cmd_snd_complete,rule_cn_rcv_ue_context_release_complete,rule_init_next_handover,Multiset.mem_coe,List.forall_mem_cons,List.forall_mem_singleton,List.not_mem_nil,false_implies,implies_true,and_true] at hp ⊢
  all_goals simp only [agEval,List.map_cons,List.map_nil,hjView,hoSelect] at hp ⊢
  all_goals change Var → HoV at ρ
  all_goals dsimp only [hoModel,Model.eval,Model.evalList,hoOp,List.filterMap_cons,List.filterMap_nil,List.getElem?_cons_succ,List.getElem?_cons_zero,List.getElem?_nil] at hp ⊢
  all_goals try simp (config := {decide := true}) [List.forall_mem_cons,hjSafe,hjRoot,hpub',hsu,hatom,hjPlain,hpPlain,htag,hroot] at hp ⊢
  all_goals try simp only [hjForwardGuard,hoFV,hoMV] at *
  all_goals try (have hf_cn := hfr "CN_ID" (by decide) (by decide))
  all_goals try (have hf_hn := hfr "HN_ID" (by decide) (by decide))
  all_goals try (have hf_sk := hfr "sk_HN" (by decide) (by decide))
  all_goals try (have hf_ran := hfr "RAN_ID" (by decide) (by decide))
  all_goals try (have hf_supi := hfr "SUPI" (by decide) (by decide))
  all_goals try (have hf_pei := hfr "PEI" (by decide) (by decide))
  all_goals try (have hf_g := hfr "GUTI_5G" (by decide) (by decide))
  all_goals try (have hf_p := hfr "PDU_SESSION_ID" (by decide) (by decide))
  all_goals try (have hf_pt := hfr "PDU_SESSION_ID_TRAN" (by decide) (by decide))
  all_goals try (have hf_ci := hfr "cid_N2" (by decide) (by decide))
  all_goals try (have hf_r := hfr "R" (by decide) (by decide))
  all_goals clear hfr hroot
  all_goals try solve | exact ⟨hp.1,hreduce _ _ ho0 hp.2.2.2⟩
  all_goals try solve | (clear hpub hpub' hreduce htag hatom hpPlain hsu hs hv; tauto)
  all_goals try solve | (repeat' apply And.intro <;> first | (apply Or.inl; simp only [hjSafe]; tauto) | (clear hpub hpub' hreduce htag hatom hpPlain hsu hs hv; tauto))
  · exact ⟨⟨hp.1.1,hp.1.2.2,hp.1.2.1⟩,hp.2.1,hp.2.2.1,hp.2.2.2,.inl ⟨hpub "ho_req",hp.1.2.2,⟨hpub "SRAN",hp.1.1⟩,hp.1.2.1⟩⟩
  all_goals try (have hnr : hjRoot (hoMV ρ "K_AMF") ≠ b.seed ∨ hoFV ρ "CN_ID" = b.core := hi0.elim Or.inl (fun h => .inr h.2))
  all_goals try (have hsr : hjRoot (hoMV ρ "K_AMF") ≠ b.seed ∨ hoFV ρ "SUPI" = b.supi := hi0.elim Or.inl (fun h => .inr h.1))
  all_goals try simp only [hoMV,hoFV] at hnr hsr
  · have hreq := hj_safe_req_make b bar (hoFV ρ "CN_ID") (.kdf (hoMV ρ "K_AMF") (hoMV ρ "NH")) (hoUnion (hoMV ρ "NCC") (hoP "1")) (hoP "0") (.pair (hoP "SRAN") (hoFV ρ "SRAN_ID")) (hoFV ρ "PDU_SESSION_ID_SRAN") hnr (hsu _ _) (hpub "0") ⟨hpub "SRAN",hp.1.2.1⟩ hp.1.2.2.2.1 hs
    simp only [htPktReq,hoFV,hoMV,hoP,hoUnion] at hreq
    clear hpub hpub' hreduce htag hatom hpPlain hsu hs hv
    tauto
  · have hreq := hj_safe_req_make b bar (hoFV ρ "CN_ID") (.kdf (hoNew (hoMV ρ "K_AMF")) (hoP "MAX_NAS_COUNT")) (hoP "0") (hoP "1") (.pair (hoP "SRAN") (hoFV ρ "SRAN_ID")) (hoFV ρ "PDU_SESSION_ID_SRAN") hnr (hpub "0") (hpub "1") ⟨hpub "SRAN",hp.1.2.1⟩ hp.1.2.2.2.1 hs
    simp only [htPktReq,hoFV,hoMV,hoP,hoNew] at hreq
    clear hpub hpub' hreduce htag hatom hpPlain hsu hs hv
    tauto
  all_goals try (have hh : hjSecure b bar (hoFV ρ "CN_ID") (hjReqTm ρ) := hp.2.2.1.2.2.2; have hpart := hj_safe_req_parts b bar (hoFV ρ "CN_ID") _ _ _ _ _ hh; change hjSafe b bar (hoMV ρ "NCC") ∧ hjSafe b bar (hoMV ρ "K_AMF_change_flag") ∧ hjSafe b bar (hoMV ρ "S2TTC") ∧ hjSafe b bar (hoFV ρ "PDU_SESSION_ID") at hpart)
  all_goals try simp only [hoMV,hoFV] at hpart
  all_goals try simp (config := {decide := true}) [hoP] at hp ⊢
  all_goals clear hpub hpub' hreduce htag hatom hpPlain hsu hs hv
  all_goals tauto
end injectiveagreement_tran_ue_k_gnb_star_verified_aux

open injectiveagreement_tran_ue_k_gnb_star_verified_aux in
theorem injectiveagreement_tran_ue_k_gnb_star_verified : thy.AllTraces lemma_injectiveagreement_tran_ue_k_gnb_star := by
    have hsec : hjSecureRun := hj_sec_run hj_protocol2_final
    exact hj_formula (hj_concrete (hj_abstract_reduce hsec (hj_budget_run hj_budget_rule hsec)))

theorem secret_supi_verified : thy.AllTraces lemma_secret_supi := by
    exact su_formula su_concrete

theorem secret_k_seaf_verified : thy.AllTraces lemma_secret_k_seaf := by
    apply se_formula
    intro st tr ns hr p i hsec
    obtain ⟨cs,es,_,he,ht⟩ := ho_record_run suModel su_sound suEnv hr
    obtain ⟨e,hi,ha⟩ := su_abstract_at ht i _ hsec
    let x := suModel.eval suEnv p.1
    have ha' : hoAFact "Secret" [.pair (hoP "K_SEAF") x] ∈ suActs e := ha
    obtain ⟨c,hb,hh⟩ := se_secret_boot he e (List.mem_of_getElem? hi) x ha'
    classical
    by_cases hno : seNo es c x
    · left
      rintro ⟨j,hj⟩
      obtain ⟨e',hj',hk⟩ := su_abstract_at ht j _ hj
      have hk' : (⟨⟨"K",true,1⟩,[x]⟩ : AgFact HoV) ∈ suActs e' := hk
      rcases su_events_rule he e' (List.mem_of_getElem? hj') with ⟨n,rfl⟩ | ⟨s,ps,cs,r,ρ,hp,hm,rfl,hr',hpr⟩
      · exact Multiset.notMem_zero _ hk'
      · obtain ⟨_,hv,rfl⟩ := su_known_rule r hr' ρ x hk'
        have hs := se_run_safe hp he hm c x hb hno _ (hpr (kFact (MD.x 0)) (by decide))
        change ∀ y : HoV, y ∈ [ρ ⟨"x.0",.msg⟩] → suSafe (fun y => y = x) y at hs
        have hs' := hs x (hv ▸ List.mem_cons_self)
        obtain ⟨n,hn⟩ := se_boot_fresh he c x hb
        change suSafe (fun y => y = x) x at hs'
        rw [hn] at hs'
        exact hs' rfl
    · right
      unfold seNo at hno
      push Not at hno
      obtain ⟨e',he',ha'⟩ := hno
      obtain ⟨j,hj⟩ := List.getElem?_of_mem he'
      obtain ⟨X,hX,hj'⟩ := su_rev_concrete hr ht "K_SEAF" p c j e' hj ha'
      refine ⟨X,j,hj',?_⟩
      apply su_read_good hr ht hi (su_dom_facts "Honest" [X])
      change hoAFact "Honest" [suModel.eval suEnv X.1] ∈ suActs e
      rwa [hX]

theorem secret_k_amf_verified : thy.AllTraces lemma_secret_k_amf := by
  apply am_formula
  classical
  intro st tr ns hr p q r s i j hi hj
  obtain ⟨cs,es,_,he,ht⟩ := ho_record_run suModel su_sound suEnv hr
  obtain ⟨e,hei,hsec⟩ := su_abstract_at ht i _ hi
  obtain ⟨d,hed,hder⟩ := su_abstract_at ht j _ hj
  obtain ⟨b,k,hb,hp,hq,hr',hs,hc,hu,ho⟩ := am_match_secret he e (List.mem_of_getElem? hei) d (List.mem_of_getElem? hed) _ _ _ _ hsec hder
  by_cases hrev : ∃ a ∈ es, amRAmf b.core (suModel.eval suEnv r.1) ∈ suActs a
  · exact .inl (.inr (am_reveal_back hr ht e i hei r "K_AMF" b.core hc hrev))
  by_cases hrevq : ∃ a ∈ es, amRAmf b.core (suModel.eval suEnv q.1) ∈ suActs a
  · exact .inl (.inl (.inr (am_reveal_back hr ht e i hei q "K_AMF" b.core hc hrevq)))
  have hna : amNoAmf es b k := by
    refine ⟨?_,?_⟩
    · intro a ha h
      exact hrev ⟨a,ha,hr'.symm ▸ h⟩
    · intro hk a ha h
      cases hk
      exact hrevq ⟨a,ha,hq.symm ▸ h⟩
  have noKnowledge : amNoLeak es b → ¬ ∃ n, agAt tr n (kFact q.1) := by
    rintro hl ⟨n,hn⟩
    obtain ⟨a,ha,hk⟩ := su_abstract_at ht n _ hn
    have hk' : (⟨⟨"K",true,1⟩,[suModel.eval suEnv q.1]⟩ : AgFact HoV) ∈ suActs a := hk
    rw [hq] at hk'
    exact am_no_known he b k hb ho ⟨hna,hl⟩ a (List.mem_of_getElem? ha) hk'
  by_cases hseed : ∃ a ∈ es, amRS b.core b.seed ∈ suActs a
  · have hp' : ∃ a ∈ es, amRS b.core (suModel.eval suEnv p.1) ∈ suActs a := hp.symm ▸ hseed
    have hseedBack := am_reveal_back hr ht e i hei p "K_SEAF" b.core hc hp'
    by_cases hsupi : suRevs es "SUPI" b.supi
    · obtain ⟨a,ha,hself⟩ := su_rev_self he b.supi hsupi
      exact .inr ⟨hseedBack,.inl (am_reveal_back hr ht e i hei s "SUPI" b.supi hu ⟨a,ha,hs.symm ▸ hself⟩)⟩
    · by_cases hsend : ∃ x, suSends es b.supi x ∧ suRevs es "SK_HN" x
      · obtain ⟨x,hx,hsk⟩ := hsend
        obtain ⟨t,j',hj',ht'⟩ := su_read_suci hr ht s x (hs.symm ▸ hx)
        obtain ⟨a,ha,y,hy⟩ := hsk
        obtain ⟨l,hl⟩ := List.getElem?_of_mem ha
        obtain ⟨X,_,hl'⟩ := su_rev_concrete hr ht "SK_HN" t y l a hl (ht'.symm ▸ hy)
        exact .inr ⟨hseedBack,.inr ⟨t,j',hj',X,l,hl'⟩⟩
      · exact .inl (.inl (.inl (noKnowledge (.inr ⟨hsupi,fun x hx hsk => hsend ⟨x,hx,hsk⟩⟩))))
  · exact .inl (.inl (.inl (noKnowledge (.inl (fun a ha h => hseed ⟨a,ha,h⟩)))))

theorem secret_k_gnb_verified : thy.AllTraces lemma_secret_k_gnb := by
    apply gg_formula
    classical
    intro st tr ns hr p q r s i j hi hj
    obtain ⟨cs,es,_,he,ht⟩ := ho_record_run suModel su_sound suEnv hr
    obtain ⟨e,hei,hsec⟩ := su_abstract_at ht i _ hi
    obtain ⟨d,hed,hder⟩ := su_abstract_at ht j _ hj
    obtain ⟨b,hb,hp,hq,hrr,hs,hc,hu,ho,ham⟩ := gg_match_secret he e (List.mem_of_getElem? hei) d (List.mem_of_getElem? hed) (suModel.eval suEnv p.1) (suModel.eval suEnv q.1) (suModel.eval suEnv r.1) (suModel.eval suEnv s.1) hsec hder
    by_cases hgnb : ∃ a ∈ es, ggRev b.supi (suModel.eval suEnv r.1) ∈ suActs a
    · exact .inl (.inl (.inr (am_reveal_back hr ht e i hei r "K_gNB" b.supi hu hgnb)))
    by_cases hrevq : ∃ a ∈ es, amRAmf b.core (suModel.eval suEnv q.1) ∈ suActs a
    · refine .inl (.inr ⟨p,q,s,j,?_,.inl (am_reveal_back hr ht e i hei q "K_AMF" b.core hc hrevq)⟩)
      refine su_read_good hr ht hed (f := ggDeriveF "K_AMF" p.1 q.1 q.1 s.1) ?_ ?_
      · obtain ⟨tag,htag⟩ := su_pair_dom (wDom (wP "K_AMF")) q
        change tag.1 = wPair (wP "K_AMF") q.1 at htag
        simpa only [ggDeriveF, List.map_cons, List.map_nil, htag] using su_dom_facts "KeyDerived" [tag,p,q,s]
      · exact ham
    have hna : amNoAmf es b false := by
      refine ⟨?_,by intro h; cases h⟩
      intro a ha h
      exact hrevq ⟨a,ha,hq.symm ▸ h⟩
    have hng : ggNo es b := by
      intro a ha h
      exact hgnb ⟨a,ha,hrr.symm ▸ h⟩
    have noKnowledge : amNoLeak es b → ¬ ∃ n, agAt tr n (kFact r.1) := by
      rintro hl ⟨n,hn⟩
      obtain ⟨a,ha,hk⟩ := su_abstract_at ht n _ hn
      have hk' : (⟨⟨"K",true,1⟩,[suModel.eval suEnv r.1]⟩ : AgFact HoV) ∈ suActs a := hk
      rcases su_events_rule he a (List.mem_of_getElem? ha) with ⟨m,rfl⟩ | ⟨st',ps,cs',rule,ρ,hpr,hm,rfl,hr',hprm⟩
      · exact Multiset.notMem_zero _ hk'
      obtain ⟨_,heq,rfl⟩ := su_known_rule rule hr' ρ (suModel.eval suEnv r.1) hk'
      have hv := gg_run_safe hpr he hm b hb ho ⟨hna,hl⟩ hng _ (hprm (kFact (MD.x 0)) (by decide))
      have hd : ggSafe b (ρ ⟨"x.0",.msg⟩) := hv _ List.mem_cons_self
      rw [heq,hrr] at hd
      exact hd rfl
    by_cases hseed : ∃ a ∈ es, amRS b.core b.seed ∈ suActs a
    · have hp' : ∃ a ∈ es, amRS b.core (suModel.eval suEnv p.1) ∈ suActs a := hp.symm ▸ hseed
      have hseedBack := am_reveal_back hr ht e i hei p "K_SEAF" b.core hc hp'
      by_cases hsupi : suRevs es "SUPI" b.supi
      · obtain ⟨a,ha,hself⟩ := su_rev_self he b.supi hsupi
        exact .inr ⟨hseedBack,.inl (am_reveal_back hr ht e i hei s "SUPI" b.supi hu ⟨a,ha,hs.symm ▸ hself⟩)⟩
      · by_cases hsend : ∃ x, suSends es b.supi x ∧ suRevs es "SK_HN" x
        · obtain ⟨x,hx,hsk⟩ := hsend
          obtain ⟨t,j',hj',ht'⟩ := su_read_suci hr ht s x (hs.symm ▸ hx)
          obtain ⟨a,ha,y,hy⟩ := hsk
          obtain ⟨l,hl⟩ := List.getElem?_of_mem ha
          obtain ⟨X,_,hl'⟩ := su_rev_concrete hr ht "SK_HN" t y l a hl (ht'.symm ▸ hy)
          exact .inr ⟨hseedBack,.inr ⟨t,j',hj',X,l,hl'⟩⟩
        · exact .inl (.inl (.inl (noKnowledge (.inr ⟨hsupi,fun x hx hsk => hsend ⟨x,hx,hsk⟩⟩))))
    · exact .inl (.inl (.inl (noKnowledge (.inl (fun a ha h => hseed ⟨a,ha,h⟩)))))

theorem secret_k_gnb_star_verified : thy.AllTraces lemma_secret_k_gnb_star := by
  intro n tr htr had θ
  obtain ⟨st,trl,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).mp htr
  have hlen := congrArg List.length ht
  simp at hlen
  subst n
  have htv : tr = Trace.ofLists trl := Vector.toList_inj.mp (ht.trans (Trace.ofLists_toList _).symm)
  subst tr
  simp only [lemma_secret_k_gnb_star,Formula.sat]
  intro p q r u t i j hh
  obtain ⟨⟨hi,hj⟩,hb⟩ := hh
  obtain ⟨ni,hti,hi⟩ := (Formula.sat_act ..).mp (show wxSat trl (suTagF "Secret" "K_gNB_star" [] (hoMVar "r")) "i" _ from hi)
  obtain ⟨nj,htj,hj⟩ := (Formula.sat_act ..).mp (show wxSat trl (ggDeriveF "K_gNB_star" (hoMVar "p") (hoMVar "q") (hoMVar "r") (hoMVar "s")) "j" _ from hj)
  obtain ⟨nb,htb,hb⟩ := (Formula.sat_act ..).mp (show wxSat trl (gsBindF (hoMVar "r") (hoMVar "t")) "j" _ from hb)
  have heq : nj = nb := by
    have h := tp_inj.mp (htj.symm.trans htb)
    have h' : (nj : Rat) = nb := by grind
    exact_mod_cast h'
  subst nb
  rcases gs_concrete hr p q r u t ni nj hi hj hb with ((((h | ⟨x,k,hk,hh⟩) | ⟨a,b,c,k,hk,hrev⟩) | ⟨⟨x,k,hk,hh⟩,⟨y,l,hl,hy⟩ | ⟨d,l,hl,y,m,hm⟩⟩) | ⟨x,k,hk,hh⟩) | ⟨x,k,hk,hh⟩
  · left; left; left; left; left
    rintro ⟨k,hk⟩
    obtain ⟨m,_,hm⟩ := (Formula.sat_act ..).mp (show wxSat trl (kFact (hoMVar "r")) "k" _ from hk)
    exact h ⟨m,hm⟩
  · left; left; left; left; right
    refine ⟨x,wTime k,?_,?_⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_gNB" [hoMVar "X"] (hoMVar "r")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
  · left; left; left; right
    refine ⟨a,b,c,wTime k,?_,?_⟩
    · exact (Formula.sat_act _ _ trl (ggDeriveF "K_AMF" (hoMVar "a") (hoMVar "b") (hoMVar "q") (hoMVar "c")) "k" _).mpr ⟨k,rfl,hk⟩
    · rcases hrev with ⟨x,l,hl,hh⟩ | ⟨x,l,hl,hh⟩
      · refine .inl ⟨x,wTime l,?_,?_⟩
        · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_AMF" [hoMVar "X"] (hoMVar "q")) "k" _).mpr ⟨l,rfl,hl⟩
        · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
      · refine .inr ⟨x,wTime l,?_,?_⟩
        · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_AMF" [hoMVar "X"] (hoMVar "b")) "k" _).mpr ⟨l,rfl,hl⟩
        · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
  · left; left; right
    refine ⟨⟨x,wTime k,?_,?_⟩,.inl ⟨y,wTime l,?_,?_⟩⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_SEAF" [hoMVar "X"] (hoMVar "p")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "SUPI" [hoMVar "X"] (hoMVar "s")) "j" _).mpr ⟨l,rfl,hl⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hy⟩
  · left; left; right
    refine ⟨⟨x,wTime k,?_,?_⟩,.inr ⟨d,wTime l,?_,y,wTime m,?_⟩⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "K_SEAF" [hoMVar "X"] (hoMVar "p")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
    · exact (Formula.sat_act _ _ trl (wFact "SendSUCI" [hoMVar "s",hoMVar "d"]) "j" _).mpr ⟨l,rfl,hl⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "SK_HN" [hoMVar "X"] (hoMVar "d")) "k" _).mpr ⟨m,rfl,hm⟩
  · left; right
    refine ⟨x,wTime k,?_,?_⟩
    · exact (Formula.sat_act _ _ trl (suTagF "Rev" "NH" [hoMVar "X"] (hoMVar "t")) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩
  · right
    refine ⟨x,wTime k,?_,?_⟩
    · exact (Formula.sat_act _ _ trl (wFact "Rev" [hoMVar "X",wP "secureChannel"]) "k" _).mpr ⟨k,rfl,hk⟩
    · exact (Formula.sat_act _ _ trl (wFact "Honest" [hoMVar "X"]) "i" _).mpr ⟨ni,hti,hh⟩

end LM_Handover5G_N2

#print axioms LM_Handover5G_N2.MSR_verified
#print axioms LM_Handover5G_N2.executability_old_kamf_no_id_req_verified
#print axioms LM_Handover5G_N2.executability_old_kamf_id_req_verified
#print axioms LM_Handover5G_N2.executability_new_kamf_no_id_req_verified
#print axioms LM_Handover5G_N2.executability_new_kamf_id_req_verified
#print axioms LM_Handover5G_N2.executability_old_kamf_old_kamf_no_id_req_verified
#print axioms LM_Handover5G_N2.executability_old_kamf_new_kamf_no_id_req_verified
#print axioms LM_Handover5G_N2.executability_new_kamf_new_kamf_no_id_req_verified
#print axioms LM_Handover5G_N2.executability_new_kamf_old_kamf_no_id_req_verified
#print axioms LM_Handover5G_N2.injectiveagreement_ue_cn_k_amf_verified
#print axioms LM_Handover5G_N2.injectiveagreement_cn_ue_k_amf_verified
#print axioms LM_Handover5G_N2.injectiveagreement_ue_tran_k_gnb_star_verified
#print axioms LM_Handover5G_N2.injectiveagreement_tran_ue_k_gnb_star_verified
#print axioms LM_Handover5G_N2.secret_supi_verified
#print axioms LM_Handover5G_N2.secret_k_seaf_verified
#print axioms LM_Handover5G_N2.secret_k_amf_verified
#print axioms LM_Handover5G_N2.secret_k_gnb_verified
#print axioms LM_Handover5G_N2.secret_k_gnb_star_verified
