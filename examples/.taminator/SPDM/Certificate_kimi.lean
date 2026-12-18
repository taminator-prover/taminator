import TamarinLib
open TamarinLib

namespace LM_SPDM

/-- Tamarin rule:
  rule CreateRootCert[color= F9C74F]:
      [ Fr(~ltk)]
    --[ CreateRootCert(~ltk), RootOnce() ]->
      [ !RootCert(~ltk),
        !TrustAnchor(pk(~ltk)),
        Out(pk(~ltk)) ]
-/

def rule_CreateRootCert : Rule where
  name := "CreateRootCert"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"ltk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"CreateRootCert", false, 1⟩, [.var ⟨"ltk", .fresh⟩]⟩,
     ⟨⟨"RootOnce", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"RootCert", true, 1⟩, [.var ⟨"ltk", .fresh⟩]⟩,
     ⟨⟨"TrustAnchor", true, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule createDevice:
      let
         V = <v1, v2>
         A = <a1, a2>
         C = capabilities
      in
      [ Fr(~oid),
        In(capabilities),
        Fr(~measure),
        In(<v1, v2>),
        In(<a1, a2>)]
    --[ IsValidVersion(v1),
        IsValidVersion(v2),
        IsValidAlgo(a1),
        IsValidAlgo(a2)]->
      [ !Device(~oid, V, C, A),
        !Measurement(~oid, ~measure),
        Out(~oid) ]
-/

def rule_createDevice : Rule where
  name := "createDevice"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"capabilities", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"measure", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"v1", .msg⟩, .var ⟨"v2", .msg⟩]]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"a1", .msg⟩, .var ⟨"a2", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"IsValidVersion", false, 1⟩, [.var ⟨"v1", .msg⟩]⟩,
     ⟨⟨"IsValidVersion", false, 1⟩, [.var ⟨"v2", .msg⟩]⟩,
     ⟨⟨"IsValidAlgo", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩,
     ⟨⟨"IsValidAlgo", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Device", true, 4⟩, [.var ⟨"oid", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"v1", .msg⟩, .var ⟨"v2", .msg⟩], .var ⟨"capabilities", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"a1", .msg⟩, .var ⟨"a2", .msg⟩]]⟩,
     ⟨⟨"Measurement", true, 2⟩, [.var ⟨"oid", .fresh⟩, .var ⟨"measure", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.var ⟨"oid", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule sharePSK:
      [ !Device(~oid1,V1,'PSK' + C1,A1), !Device(~oid2,V2,'PSK' + C2,A2), Fr(~key) ]
    --[ OneSharePSK(~oid1,~oid2), OneSharePSK(~oid2,~oid1) ]->
      [ !PSK(~oid1,~oid2,~key) ]
-/

def rule_sharePSK : Rule where
  name := "sharePSK"
  prems := ([⟨⟨"Device", true, 4⟩, [.var ⟨"oid1", .fresh⟩, .var ⟨"V1", .msg⟩, .app ⟨"union", 2⟩ [.const (.pub "PSK"), .var ⟨"C1", .msg⟩], .var ⟨"A1", .msg⟩]⟩,
     ⟨⟨"Device", true, 4⟩, [.var ⟨"oid2", .fresh⟩, .var ⟨"V2", .msg⟩, .app ⟨"union", 2⟩ [.const (.pub "PSK"), .var ⟨"C2", .msg⟩], .var ⟨"A2", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"key", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"OneSharePSK", false, 2⟩, [.var ⟨"oid1", .fresh⟩, .var ⟨"oid2", .fresh⟩]⟩,
     ⟨⟨"OneSharePSK", false, 2⟩, [.var ⟨"oid2", .fresh⟩, .var ⟨"oid1", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"PSK", true, 3⟩, [.var ⟨"oid1", .fresh⟩, .var ⟨"oid2", .fresh⟩, .var ⟨"key", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule sharePK:
      [ Fr(~ltk1), Fr(~ltk2), !Device(~oid1,V1,C1,A1), !Device(~oid2,V2,C2,A2) ]
    --[ OneSharePK(~oid1,~oid2), OneSharePK(~oid2,~oid1), SecretLtk(~ltk1), SecretLtk(~ltk2) ]->
      [ !SharedPK(~oid1,~oid2,pk(~ltk1),pk(~ltk2)),
        !LTK(~oid1,~ltk1), !LTK(~oid2,~ltk2),
        Out(pk(~ltk1)), Out(pk(~ltk2))  ]
-/

def rule_sharePK : Rule where
  name := "sharePK"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"ltk1", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"ltk2", .fresh⟩]⟩,
     ⟨⟨"Device", true, 4⟩, [.var ⟨"oid1", .fresh⟩, .var ⟨"V1", .msg⟩, .var ⟨"C1", .msg⟩, .var ⟨"A1", .msg⟩]⟩,
     ⟨⟨"Device", true, 4⟩, [.var ⟨"oid2", .fresh⟩, .var ⟨"V2", .msg⟩, .var ⟨"C2", .msg⟩, .var ⟨"A2", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"OneSharePK", false, 2⟩, [.var ⟨"oid1", .fresh⟩, .var ⟨"oid2", .fresh⟩]⟩,
     ⟨⟨"OneSharePK", false, 2⟩, [.var ⟨"oid2", .fresh⟩, .var ⟨"oid1", .fresh⟩]⟩,
     ⟨⟨"SecretLtk", false, 1⟩, [.var ⟨"ltk1", .fresh⟩]⟩,
     ⟨⟨"SecretLtk", false, 1⟩, [.var ⟨"ltk2", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"SharedPK", true, 4⟩, [.var ⟨"oid1", .fresh⟩, .var ⟨"oid2", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk1", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltk2", .fresh⟩]]⟩,
     ⟨⟨"LTK", true, 2⟩, [.var ⟨"oid1", .fresh⟩, .var ⟨"ltk1", .fresh⟩]⟩,
     ⟨⟨"LTK", true, 2⟩, [.var ⟨"oid2", .fresh⟩, .var ⟨"ltk2", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ltk1", .fresh⟩]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ltk2", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule A_getCertHonest:
    let
      cert = sign(<~oid, pk(~ltk)>,~rootkey)
    in
      [ !Device(~oid,V,C,A), !RootCert(~rootkey), Fr(~ltk) ]
    --[ OneCert(~oid), Honest(~oid,~ltk,pk(~ltk)), GenDeviceCert(~oid,pk(~ltk)) ]->
      [ !LTK(~oid,~ltk),!PK(~oid,pk(~ltk)), !Cert(~oid, pk(~ltk), cert), Out(<pk(~ltk),cert>) ]
-/

def rule_A_getCertHonest : Rule where
  name := "A_getCertHonest"
  prems := ([⟨⟨"Device", true, 4⟩, [.var ⟨"oid", .fresh⟩, .var ⟨"V", .msg⟩, .var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]⟩,
     ⟨⟨"RootCert", true, 1⟩, [.var ⟨"rootkey", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"ltk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"OneCert", false, 1⟩, [.var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 3⟩, [.var ⟨"oid", .fresh⟩, .var ⟨"ltk", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩,
     ⟨⟨"GenDeviceCert", false, 2⟩, [.var ⟨"oid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩] : List Fact)
  concs := ([⟨⟨"LTK", true, 2⟩, [.var ⟨"oid", .fresh⟩, .var ⟨"ltk", .fresh⟩]⟩,
     ⟨⟨"PK", true, 2⟩, [.var ⟨"oid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩], .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"oid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]], .var ⟨"rootkey", .fresh⟩]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩], .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"oid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]], .var ⟨"rootkey", .fresh⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule getCertAttacker:
    let
      cert = sign(<oid, pk(~ltk)>,~rootkey)
    in
      [ In(oid), !RootCert(~rootkey), Fr(~ltk) ]
    --[ Attacker(oid,~ltk,pk(~ltk)) , GenDeviceCert(oid,pk(~ltk))]->
      [ !PK(oid,pk(~ltk)), Out(<~ltk,oid,cert>) ]
-/

def rule_getCertAttacker : Rule where
  name := "getCertAttacker"
  prems := ([⟨⟨"In", false, 1⟩, [.var ⟨"oid", .msg⟩]⟩,
     ⟨⟨"RootCert", true, 1⟩, [.var ⟨"rootkey", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"ltk", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Attacker", false, 3⟩, [.var ⟨"oid", .msg⟩, .var ⟨"ltk", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩,
     ⟨⟨"GenDeviceCert", false, 2⟩, [.var ⟨"oid", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩] : List Fact)
  concs := ([⟨⟨"PK", true, 2⟩, [.var ⟨"oid", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"ltk", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"oid", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"oid", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]], .var ⟨"rootkey", .fresh⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Version_FirstRequest[color=2ec4b6]:
      let
        message = <'Get_Version', '1'>
        VCATranscript = <'Get_Version',message>
                      + <'Version','NULL'>
                      + <'Get_Capabilities','NULL'>
                      + <'Capabilities','NULL'>
                      + <'Negotiate_Algorithms','NULL'>
                      + <'Algorithms','NULL'>
        optionsTranscript = <'Get_Digest','NULL'>
                      + <'Digest','NULL'>
                      + <'Get_Certificate','NULL'>
                      + <'Certificate','NULL'>
                      + <'Get_Challenge','NULL'>
                      + <'Challenge','NULL'>
                      + <'Get_Measurement','NULL'>
      in
      [ !Device(~oid, V, C, A), !Device(~oidR, VR, CR, AR), Fr(~tid) ]
    --[ Channel(~oid,~oidR),
        StartThreadI(~tid,~oid,~oidR),
        CurrentThreadI(~tid, ~oid, ~oidR),
        VCATranscriptI(VCATranscript)
       ]->
      [ StateInit(~tid, ~oid, ~oidR, '1', 'NULL', <V,C,A>, VCATranscript, optionsTranscript, 'NULL', 'NULL', 'START_GETVERSION'),
        Out(message)
      ]
-/

def rule_I_Version_FirstRequest : Rule where
  name := "I_Version_FirstRequest"
  prems := ([⟨⟨"Device", true, 4⟩, [.var ⟨"oid", .fresh⟩, .var ⟨"V", .msg⟩, .var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]⟩,
     ⟨⟨"Device", true, 4⟩, [.var ⟨"oidR", .fresh⟩, .var ⟨"VR", .msg⟩, .var ⟨"CR", .msg⟩, .var ⟨"AR", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"tid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Channel", false, 2⟩, [.var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"StartThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"VCATranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Version"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Version"), .const (.pub "1")]], .app ⟨"pair", 2⟩ [.const (.pub "Version"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .const (.pub "NULL")]]]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .const (.pub "1"), .const (.pub "NULL"), .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Version"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Version"), .const (.pub "1")]], .app ⟨"pair", 2⟩ [.const (.pub "Version"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .const (.pub "NULL")]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")]], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_GETVERSION")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Version"), .const (.pub "1")]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_Version_FirstResponse[color=2ec4b6]:
      let
        message_inp = <'Get_Version', '1'>
        message_out = <'Version', V>
        VCATranscript = <'Get_Version',message_inp>
                      + <'Version',message_out>
                      + <'Get_Capabilities','NULL'>
                      + <'Capabilities','NULL'>
                      + <'Negotiate_Algorithms','NULL'>
                      + <'Algorithms','NULL'>
        optionsTranscript = <'Get_Digest','NULL'>
                      + <'Digest','NULL'>
                      + <'Get_Certificate','NULL'>
                      + <'Certificate','NULL'>
                      + <'Get_Challenge','NULL'>
                      + <'Challenge','NULL'>
                      + <'Get_Measurement','NULL'>
      in
      [ !Device(~oid, V, C, A), !Device(~oidI, VI, CI, AI),
        Fr(~tid),
        In(message_inp) ]
    --[ StartThreadR(~tid, ~oidI, ~oid),
        CurrentThreadR(~tid,~oidI, ~oid),
        VCATranscriptR(VCATranscript)
    ]->
      [ StateResp(~tid, ~oidI, ~oid, '1', 'NULL', <V,C,A>, VCATranscript, optionsTranscript, 'NULL', 'NULL', 'RESP_GETVERSION'),
        Out(message_out) ]
-/

def rule_R_Version_FirstResponse : Rule where
  name := "R_Version_FirstResponse"
  prems := ([⟨⟨"Device", true, 4⟩, [.var ⟨"oid", .fresh⟩, .var ⟨"V", .msg⟩, .var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]⟩,
     ⟨⟨"Device", true, 4⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"VI", .msg⟩, .var ⟨"CI", .msg⟩, .var ⟨"AI", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"tid", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Version"), .const (.pub "1")]]⟩] : List Fact)
  acts := ([⟨⟨"StartThreadR", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"VCATranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Version"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Version"), .const (.pub "1")]], .app ⟨"pair", 2⟩ [.const (.pub "Version"), .app ⟨"pair", 2⟩ [.const (.pub "Version"), .var ⟨"V", .msg⟩]]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .const (.pub "NULL")]]]⟩] : List Fact)
  concs := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .const (.pub "1"), .const (.pub "NULL"), .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Version"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Version"), .const (.pub "1")]], .app ⟨"pair", 2⟩ [.const (.pub "Version"), .app ⟨"pair", 2⟩ [.const (.pub "Version"), .var ⟨"V", .msg⟩]]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .const (.pub "NULL")]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")]], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "RESP_GETVERSION")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Version"), .var ⟨"V", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Capabilities_Request[color=F9844A]:
      let
        message_inp = <'Version', VR>
        message_out = <'Get_Capabilities', vx, C>
        VER = <'Version', message_inp>
        GETCAP = <'Get_Capabilities', message_out>
      in
      [ StateInit(~tid, ~oid, ~oidR, '1', 'NULL', <V,C,A>, <'Version',trash1> + <'Get_Capabilities',trash2> + VCATranscript, optionsTranscript, 'NULL', 'NULL', 'START_GETVERSION'),
        In(message_inp), In(vx) ]
    --[ IsIn(vx,V), IsIn(vx,VR),
        Version(~tid, vx),
        CurrentThreadI(~tid, ~oid, ~oidR),
        VCATranscriptI(<'Version',trash1> + <'Get_Capabilities',trash2> + VCATranscript)]->
      [ StateInit(~tid, ~oid, ~oidR, vx, 'NULL', <V,C,A>, VER + GETCAP + VCATranscript, optionsTranscript, 'NULL', 'NULL', 'START_GETCAP'),
        Out(message_out) ]
-/

def rule_I_Capabilities_Request : Rule where
  name := "I_Capabilities_Request"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .const (.pub "1"), .const (.pub "NULL"), .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Version"), .var ⟨"trash1", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .var ⟨"trash2", .msg⟩]], .var ⟨"VCATranscript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_GETVERSION")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Version"), .var ⟨"VR", .msg⟩]]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"vx", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"IsIn", false, 2⟩, [.var ⟨"vx", .msg⟩, .var ⟨"V", .msg⟩]⟩,
     ⟨⟨"IsIn", false, 2⟩, [.var ⟨"vx", .msg⟩, .var ⟨"VR", .msg⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"VCATranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Version"), .var ⟨"trash1", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .var ⟨"trash2", .msg⟩]], .var ⟨"VCATranscript", .msg⟩]]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .const (.pub "NULL"), .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Version"), .app ⟨"pair", 2⟩ [.const (.pub "Version"), .var ⟨"VR", .msg⟩]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"C", .msg⟩]]]], .var ⟨"VCATranscript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_GETCAP")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"C", .msg⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_Capabilities_Response[color=F9844A]:
      let
        message_inp = <'Get_Capabilities', vx, CI>
        message_out = <'Capabilities', vx, C>
        GETCAP = <'Get_Capabilities', message_inp>
        CAP = <'Capabilities', message_out>
      in
      [ StateResp(~tid, ~oidI, ~oid, '1', 'NULL', <V,C,A>, <'Get_Capabilities','NULL'> + <'Capabilities','NULL'> + VCATranscript, optionsTranscript, 'NULL', 'NULL', 'RESP_GETVERSION'),
        In(message_inp) ]
    --[ Version(~tid, vx),
        CurrentThreadR(~tid, ~oidI, ~oid),
        VCATranscriptR(<'Get_Capabilities','NULL'> + <'Capabilities','NULL'> + VCATranscript)
    ]->
      [ StateResp(~tid, ~oidI, ~oid, vx, 'NULL', <V,C,A>, GETCAP + CAP + VCATranscript, optionsTranscript, 'NULL', 'NULL', 'RESP_GETCAPABILITIES'),
        Out(message_out) ]
-/

def rule_R_Capabilities_Response : Rule where
  name := "R_Capabilities_Response"
  prems := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .const (.pub "1"), .const (.pub "NULL"), .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .const (.pub "NULL")]], .var ⟨"VCATranscript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "RESP_GETVERSION")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"CI", .msg⟩]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"VCATranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .const (.pub "NULL")]], .var ⟨"VCATranscript", .msg⟩]]⟩] : List Fact)
  concs := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .const (.pub "NULL"), .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Capabilities"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"CI", .msg⟩]]], .app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"C", .msg⟩]]]], .var ⟨"VCATranscript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "RESP_GETCAPABILITIES")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"C", .msg⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Algorithms_Request[color=F9844A]:
      let
        message_inp = <'Capabilities', vx, CR>
        message_out = <'Negotiate_Algorithms', vx, A>
        CAP = <'Capabilities', message_inp>
        NEGALG = <'Negotiate_Algorithms', message_out>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, 'NULL', <V,C,A>, <'Capabilities','NULL'> + <'Negotiate_Algorithms','NULL'> + VCATranscript, optionsTranscript, 'NULL', 'NULL', 'START_GETCAP'),
        In(message_inp) ]
    --[ Version(~tid, vx),
        CurrentThreadI(~tid, ~oid, ~oidR),
        VCATranscriptI(<'Capabilities','NULL'> + <'Negotiate_Algorithms','NULL'> + VCATranscript)]->
      [ StateInit(~tid, ~oid, ~oidR, vx, 'NULL', <V,C,A>, CAP + NEGALG + VCATranscript, optionsTranscript, 'NULL', 'NULL', 'START_GETALGORITHMS'),
        Out(message_out) ]
-/

def rule_I_Algorithms_Request : Rule where
  name := "I_Algorithms_Request"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .const (.pub "NULL"), .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .const (.pub "NULL")]], .var ⟨"VCATranscript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_GETCAP")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"CR", .msg⟩]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"VCATranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .const (.pub "NULL")]], .var ⟨"VCATranscript", .msg⟩]]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .const (.pub "NULL"), .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .app ⟨"pair", 2⟩ [.const (.pub "Capabilities"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"CR", .msg⟩]]], .app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"A", .msg⟩]]]], .var ⟨"VCATranscript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_GETALGORITHMS")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"A", .msg⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_Algorithms_Response[color=F9844A]:
      let
        message_inp = <'Negotiate_Algorithms', vx, AI>
        message_out = <'Algorithms', vx, ax>
        NEGALG = <'Negotiate_Algorithms', message_inp>
        ALG = <'Algorithms', message_out>
      in
      [ StateResp(~tid, ~oidI, ~oid, vx, 'NULL', <V,C,A>, <'Negotiate_Algorithms','NULL'> + <'Algorithms','NULL'> + VCATranscript, optionsTranscript, 'NULL', 'NULL', 'RESP_GETCAPABILITIES'),
        In(message_inp), In(ax) ]
    --[ IsIn(ax,AI), IsIn(ax,A),
        Version(~tid, vx),
        CurrentThreadR(~tid,~oidI,~oid),
        RespStartProt(~tid,~oidI,~oid),
        RespStartProtoid(~tid,~oidI),
        VCATranscriptR(<'Negotiate_Algorithms','NULL'> + <'Algorithms','NULL'> + VCATranscript),
        RStoredCert(~tid, ~oidI, ~oid, 'NULL', 'NULL')
    ]->
      [ StateResp(~tid, ~oidI, ~oid, vx, ax, <V,C,A>, NEGALG + ALG + VCATranscript, optionsTranscript, 'NULL', 'NULL','IDLE'),
        Out(message_out) ]
-/

def rule_R_Algorithms_Response : Rule where
  name := "R_Algorithms_Response"
  prems := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .const (.pub "NULL"), .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .const (.pub "NULL")]], .var ⟨"VCATranscript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "RESP_GETCAPABILITIES")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"AI", .msg⟩]]]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"ax", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"IsIn", false, 2⟩, [.var ⟨"ax", .msg⟩, .var ⟨"AI", .msg⟩]⟩,
     ⟨⟨"IsIn", false, 2⟩, [.var ⟨"ax", .msg⟩, .var ⟨"A", .msg⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"RespStartProt", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"RespStartProtoid", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩]⟩,
     ⟨⟨"VCATranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .const (.pub "NULL")]], .var ⟨"VCATranscript", .msg⟩]]⟩,
     ⟨⟨"RStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .const (.pub "NULL"), .const (.pub "NULL")]⟩] : List Fact)
  concs := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .app ⟨"pair", 2⟩ [.const (.pub "Negotiate_Algorithms"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"AI", .msg⟩]]], .app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩]]]], .var ⟨"VCATranscript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "IDLE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Algorithms_ProcessResponse[color=F9844A]:
      let
        message_inp = <'Algorithms', vx, ax>
        ALG = <'Algorithms', message_inp>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, 'NULL', <V,C,A>, <'Algorithms','NULL'> + VCATranscript, optionsTranscript, 'NULL', 'NULL', 'START_GETALGORITHMS'),
        In(message_inp) ]
    --[ Version(~tid, vx),
        CurrentThreadI(~tid, ~oid, ~oidR),
        VCATranscriptI(<'Algorithms','NULL'> + VCATranscript),
        ReqStartProt(~tid, ~oid, ~oidR),
        IStoredCert( ~tid, ~oid, ~oidR, 'NULL', 'NULL') ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, ALG + VCATranscript, optionsTranscript, 'NULL', 'NULL', 'IDLE')
       ]
-/

def rule_I_Algorithms_ProcessResponse : Rule where
  name := "I_Algorithms_ProcessResponse"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .const (.pub "NULL"), .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .const (.pub "NULL")], .var ⟨"VCATranscript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_GETALGORITHMS")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"VCATranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .const (.pub "NULL")], .var ⟨"VCATranscript", .msg⟩]]⟩,
     ⟨⟨"ReqStartProt", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .const (.pub "NULL"), .const (.pub "NULL")]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .app ⟨"pair", 2⟩ [.const (.pub "Algorithms"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩]]], .var ⟨"VCATranscript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "IDLE")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Digest_Request[color=577590]:
      let
      message_out = <'Get_Digest', vx>
      messageTranscript = <'Get_Digest', message_out>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, <'Get_Digest',getdig> + optionsTranscript, somepkR, digest, 'IDLE')
      ]
    --[
        Version(~tid, vx),
        CurrentThreadI(~tid, ~oid, ~oidR),
        RequestDigest(~tid, ~oid, ~oidR),
        OptionTranscriptI(<'Get_Digest',getdig> + optionsTranscript),
        IStoredCert( ~tid, ~oid, ~oidR, somepkR, digest)
        ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, somepkR, digest, 'START_DIGEST'),
        Out(message_out)
       ]
-/

def rule_I_Digest_Request : Rule where
  name := "I_Digest_Request"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .var ⟨"getdig", .msg⟩], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "IDLE")]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"RequestDigest", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .var ⟨"getdig", .msg⟩], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .var ⟨"vx", .msg⟩]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "START_DIGEST")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .var ⟨"vx", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_Digest_Response[color=577590]:
      let
        digest = h(cert)
        message_inp = <'Get_Digest', vx>
        message_out= <'Digest', vx, digest>
        messageTranscript = <'Get_Digest', message_inp> + <'Digest', message_out>
      in
      [ StateResp(~tid, ~oidI, ~oid, vx, ax, <V,C,A>, VCATranscript, <'Get_Digest',getdig> + <'Digest',dig> + optionsTranscript, somepkI, digestI,'IDLE'),
        !Cert(~oid, pk(~ltk), cert),
        In(message_inp) ]
    --[
        Version(~tid, vx),
        CurrentThreadR(~tid, ~oidI, ~oid),
        OptionTranscriptR(<'Get_Digest',getdig> + <'Digest',dig> + optionsTranscript),
        SendDigest(~tid, ~oidI, ~oid, digest),
        RStoredCert(~tid, ~oidI, ~oid, somepkI, digestI) ]->
      [ StateResp(~tid, ~oidI, ~oid, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, somepkI, digestI,'IDLE'),
        Out(message_out) ]
-/

def rule_R_Digest_Response : Rule where
  name := "R_Digest_Response"
  prems := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .var ⟨"getdig", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .var ⟨"dig", .msg⟩]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩], .var ⟨"cert", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .var ⟨"vx", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .var ⟨"getdig", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .var ⟨"dig", .msg⟩]], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"SendDigest", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .app ⟨"h", 1⟩ [.var ⟨"cert", .msg⟩]]⟩,
     ⟨⟨"RStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .var ⟨"vx", .msg⟩]], .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"h", 1⟩ [.var ⟨"cert", .msg⟩]]]]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Digest"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"h", 1⟩ [.var ⟨"cert", .msg⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Digest_ReceiveUnknownDigest[color=577590]:
      let
        digest = h(somecert)
        message_inp= <'Digest', vx, digest>
        messageTranscript = <'Digest', message_inp>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, <'Digest',dig> + optionsTranscript, somepkR, anyDigest, 'START_DIGEST'),
        In(message_inp)
      ]
    --[
        Neq(digest,anyDigest),
        Version(~tid, vx),
        CurrentThreadI(~tid, ~oid, ~oidR),
        OptionTranscriptI(<'Digest',dig> + optionsTranscript),
        ReceiveDigest(~tid, ~oid, ~oidR, digest),
        IStoredCert( ~tid, ~oid, ~oidR, somepkR, anyDigest)
        ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, 'NULL', digest, 'NEED_TO_START_CERTIFICATE')
      ]
-/

def rule_I_Digest_ReceiveUnknownDigest : Rule where
  name := "I_Digest_ReceiveUnknownDigest"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Digest"), .var ⟨"dig", .msg⟩], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"anyDigest", .msg⟩, .const (.pub "START_DIGEST")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Digest"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"h", 1⟩ [.var ⟨"somecert", .msg⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"Neq", false, 2⟩, [.app ⟨"h", 1⟩ [.var ⟨"somecert", .msg⟩], .var ⟨"anyDigest", .msg⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Digest"), .var ⟨"dig", .msg⟩], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"ReceiveDigest", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"h", 1⟩ [.var ⟨"somecert", .msg⟩]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"anyDigest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Digest"), .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"h", 1⟩ [.var ⟨"somecert", .msg⟩]]]], .var ⟨"optionsTranscript", .msg⟩], .const (.pub "NULL"), .app ⟨"h", 1⟩ [.var ⟨"somecert", .msg⟩], .const (.pub "NEED_TO_START_CERTIFICATE")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Digest_ReceiveKnownDigest[color=577590]:
      let
        digest = h(somecert)
        message_inp= <'Digest', vx, digest>
        messageTranscript = <'Digest', message_inp>
      in
      [  StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, <'Digest','NULL'> + optionsTranscript, somepkR, digest_stored, 'START_DIGEST'),
      In(message_inp)
      ]
    --[
         NotLoopOptions(),
         Eq(digest_stored, digest),
         Version(~tid, vx),
         OptionTranscriptI(<'Digest','NULL'> + optionsTranscript),
         ReceiveDigest(~tid, ~oid, ~oidR, digest),
         ReceiveDigest2(~tid, ~oid, ~oidR, somepkR, digest),
         CurrentThreadI(~tid, ~oid, ~oidR),
         Neq(digest_stored, 'NULL'),
         IStoredCert( ~tid, ~oid, ~oidR, somepkR, digest_stored)
         ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, somepkR, digest_stored, 'IDLE')
       ]
-/

def rule_I_Digest_ReceiveKnownDigest : Rule where
  name := "I_Digest_ReceiveKnownDigest"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Digest"), .const (.pub "NULL")], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest_stored", .msg⟩, .const (.pub "START_DIGEST")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Digest"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"h", 1⟩ [.var ⟨"somecert", .msg⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"NotLoopOptions", false, 0⟩, []⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"digest_stored", .msg⟩, .app ⟨"h", 1⟩ [.var ⟨"somecert", .msg⟩]]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Digest"), .const (.pub "NULL")], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"ReceiveDigest", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"h", 1⟩ [.var ⟨"somecert", .msg⟩]]⟩,
     ⟨⟨"ReceiveDigest2", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .app ⟨"h", 1⟩ [.var ⟨"somecert", .msg⟩]]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"digest_stored", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest_stored", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Digest"), .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"h", 1⟩ [.var ⟨"somecert", .msg⟩]]]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest_stored", .msg⟩, .const (.pub "IDLE")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Certificate_Request[color=4D908E]:
      let
      message_out = <'Get_Certificate', vx>
      messageTranscript = <'Get_Certificate', message_out>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript,  <'Get_Certificate',getcert> + optionsTranscript, somepkR, digest, 'NEED_TO_START_CERTIFICATE')
      ]
    --[ NoOldCert(),
        Version(~tid, vx),
        CurrentThreadI(~tid, ~oid, ~oidR),
        RequestCertificate(~tid, ~oid, ~oidR),
        OptionTranscriptI(<'Get_Certificate',getcert> + optionsTranscript),
        IStoredCert( ~tid, ~oid, ~oidR, somepkR, digest)
        ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, somepkR, digest, 'WAIT_FOR_CERTIFICATE'),
        Out(message_out)
       ]
-/

def rule_I_Certificate_Request : Rule where
  name := "I_Certificate_Request"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"getcert", .msg⟩], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "NEED_TO_START_CERTIFICATE")]⟩] : List Fact)
  acts := ([⟨⟨"NoOldCert", false, 0⟩, []⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"RequestCertificate", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"getcert", .msg⟩], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"vx", .msg⟩]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "WAIT_FOR_CERTIFICATE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"vx", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Certificate_Request_new[color=4D908E]:
      let
      message_out = <'Get_Certificate', vx>
      messageTranscript = <'Get_Certificate', message_out>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript,  <'Get_Certificate',getcert> + optionsTranscript, somepkR, digest, 'IDLE')
      ]
    --[
        NoNewCert(),
        Version(~tid, vx),
        CurrentThreadI(~tid, ~oid, ~oidR),
        RequestCertificate(~tid, ~oid, ~oidR),
        OptionTranscriptI(<'Get_Certificate',getcert> + optionsTranscript),
        IStoredCert( ~tid, ~oid, ~oidR, somepkR, digest)
        ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, somepkR, digest, 'WAIT_FOR_CERTIFICATE'),
        Out(message_out)
       ]
-/

def rule_I_Certificate_Request_new : Rule where
  name := "I_Certificate_Request_new"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"getcert", .msg⟩], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "IDLE")]⟩] : List Fact)
  acts := ([⟨⟨"NoNewCert", false, 0⟩, []⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"RequestCertificate", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"getcert", .msg⟩], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"vx", .msg⟩]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "WAIT_FOR_CERTIFICATE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"vx", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_Certificate_Response[color=4D908E]:
      let
        message_inp = <'Get_Certificate', vx>
        message_out= <'Certificate', vx, cert>
        messageTranscript = <'Get_Certificate', message_inp> + <'Certificate', message_out>
      in
      [ StateResp(~tid, ~oidI, ~oid, vx, ax, <V,C,A>, VCATranscript, <'Get_Certificate',getcert> + <'Certificate',tcert> + optionsTranscript, somepkI, digestI,'IDLE'),
        In(message_inp),
        !Cert(~oid, pk(~ltk), cert) ]
    --[
        Version(~tid, vx),
        CurrentThreadR(~tid, ~oidI, ~oid),
        OptionTranscriptR(<'Get_Certificate',getcert> + <'Certificate',tcert> + optionsTranscript),
        SendCertificate(~tid, ~oidI, ~oid, cert),
        RStoredCert(~tid, ~oidI, ~oid, somepkI, digestI)
    ]->
      [ StateResp(~tid, ~oidI, ~oid, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, somepkI, digestI,'IDLE'),
        Out(message_out) ]
-/

def rule_R_Certificate_Response : Rule where
  name := "R_Certificate_Response"
  prems := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"getcert", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .var ⟨"tcert", .msg⟩]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"vx", .msg⟩]]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩], .var ⟨"cert", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"getcert", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .var ⟨"tcert", .msg⟩]], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"SendCertificate", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"cert", .msg⟩]⟩,
     ⟨⟨"RStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .var ⟨"vx", .msg⟩]], .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"cert", .msg⟩]]]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"cert", .msg⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Certificate_ProcessAndVerify[color=4D908E]:
      let
      certR = sign(<~oidR, pk(~ltk)>,~rootkey)
      message_inp = <'Certificate', vx, certR>
      messageTranscript = <'Certificate', message_inp>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, <'Certificate',tcert> + optionsTranscript, somepkR, digest, 'WAIT_FOR_CERTIFICATE'),
        !RootCert(~rootkey),
        In(message_inp)
      ]
    --[ FinishCertificate(~tid, ~oid, ~oidR, pk(~ltk), certR),
        Version(~tid, vx),
        ReceivePK(pk(~ltk),~ltk),
        CertificateKey(~oidR, pk(~ltk),~rootkey),
        CurrentThreadI(~tid, ~oid, ~oidR),
        OptionTranscriptI(<'Certificate',tcert> + optionsTranscript),
        ReceiveCertificate(~tid, ~oid, ~oidR, certR),
        ReceiveCertificate2(~tid, ~oid, ~oidR, pk(~ltk)),
        IStoredCert( ~tid, ~oid, ~oidR, pk(~ltk), digest),
        Eq(h(certR),digest),
        NoOldCert()
        ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, pk(~ltk), digest, 'IDLE')
       ]
-/

def rule_I_Certificate_ProcessAndVerify : Rule where
  name := "I_Certificate_ProcessAndVerify"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .var ⟨"tcert", .msg⟩], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "WAIT_FOR_CERTIFICATE")]⟩,
     ⟨⟨"RootCert", true, 1⟩, [.var ⟨"rootkey", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]], .var ⟨"rootkey", .fresh⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"FinishCertificate", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩], .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]], .var ⟨"rootkey", .fresh⟩]]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"ReceivePK", false, 2⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩], .var ⟨"ltk", .fresh⟩]⟩,
     ⟨⟨"CertificateKey", false, 3⟩, [.var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩], .var ⟨"rootkey", .fresh⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .var ⟨"tcert", .msg⟩], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"ReceiveCertificate", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]], .var ⟨"rootkey", .fresh⟩]]⟩,
     ⟨⟨"ReceiveCertificate2", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩], .var ⟨"digest", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"h", 1⟩ [.app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]], .var ⟨"rootkey", .fresh⟩]], .var ⟨"digest", .msg⟩]⟩,
     ⟨⟨"NoOldCert", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]], .var ⟨"rootkey", .fresh⟩]]]], .var ⟨"optionsTranscript", .msg⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩], .var ⟨"digest", .msg⟩, .const (.pub "IDLE")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Challenge_Request[color=43AA8B]:
      let
      message = <'Get_Challenge', vx, ~nonce>
      messageTranscript = <'Get_Challenge', message>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, <'Get_Challenge',getchal> + optionsTranscript, somepkR, digest, 'IDLE')
        ,Fr(~nonce)
      ]
    --[ NotLoopOptions(),
        Neq(somepkR, 'NULL'),
        CurrentThreadI(~tid, ~oid, ~oidR),
        OptionTranscriptI(<'Get_Challenge',getchal> + optionsTranscript),
        RequestChallenge(~tid, ~oid, ~oidR),
        Version(~tid, vx),
        IStoredCert( ~tid, ~oid, ~oidR, somepkR, digest)
        ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, somepkR, digest, 'START_CHALLENGE'),
        Out(message)
       ]
-/

def rule_I_Challenge_Request : Rule where
  name := "I_Challenge_Request"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .var ⟨"getchal", .msg⟩], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"nonce", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"NotLoopOptions", false, 0⟩, []⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"somepkR", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .var ⟨"getchal", .msg⟩], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"RequestChallenge", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .fresh⟩]]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "START_CHALLENGE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .fresh⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_Challenge_Response[color=43AA8B]:
      let
        message_inp = <'Get_Challenge', vx, nonce>
        message_without_signature=<'Challenge', vx, 'NULL'>
        messageTranscript = <'Get_Challenge', message_inp> + <'Challenge', message_without_signature>
        M1_transcript=<vx, 'Responder_Signing', VCATranscript, messageTranscript+optionsTranscript>
        message_out= <'Challenge', vx, sign(h(M1_transcript),~ltkR)>
        new_optionsTranscript = <'Get_Digest','NULL'>
                              + <'Digest','NULL'>
                              + <'Get_Certificate','NULL'>
                              + <'Certificate','NULL'>
                              + <'Get_Challenge','NULL'>
                              + <'Challenge','NULL'>
                              + <'Get_Measurement', 'NULL'>
      in
      [StateResp(~tid, ~oidI, ~oid, vx, ax, <V,C,A>, VCATranscript,<'Get_Challenge',getchal> + <'Challenge', chal> + optionsTranscript, somepkI, digestI,'IDLE'),
       !Cert(~oid, pk(~ltkR), cert),
       In(message_inp) ]
    --[ NotLoopOptions(),
        Version(~tid, vx),
        CurrentThreadR(~tid, ~oidI, ~oid),
        OptionTranscriptR(<'Get_Challenge',getchal> + <'Challenge', chal> + optionsTranscript),
        SendChallenge(~tid, ~oidI, ~oid, sign(h(M1_transcript),~ltkR)),
        RunningChallenge(~tid, ~oid, ~ltkR),
        RStoredCert(~tid, ~oidI, ~oid, somepkI, digestI) ]->
      [ StateResp(~tid, ~oidI, ~oid, vx, ax, <V,C,A>, VCATranscript, new_optionsTranscript, somepkI, digestI,'IDLE'),
        Out(message_out) ]
-/

def rule_R_Challenge_Response : Rule where
  name := "R_Challenge_Response"
  prems := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .var ⟨"getchal", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .var ⟨"chal", .msg⟩]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"cert", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .msg⟩]]]⟩] : List Fact)
  acts := ([⟨⟨"NotLoopOptions", false, 0⟩, []⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .var ⟨"getchal", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .var ⟨"chal", .msg⟩]], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"SendChallenge", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Responder_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .msg⟩]]], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"optionsTranscript", .msg⟩]]]]], .var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"RunningChallenge", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"ltkR", .fresh⟩]⟩,
     ⟨⟨"RStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")]], .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Responder_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .msg⟩]]], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"optionsTranscript", .msg⟩]]]]], .var ⟨"ltkR", .fresh⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Challenge_ProcessAndVerify[color=43AA8B]:
      let
        message_inp = <'Challenge', vx, sign(h(M1_transcript),ltkR)>
        signature = sign(h(M1_transcript),ltkR)
        message_without_signature=<'Challenge', vx, 'NULL'>
        messageTranscript =  <'Challenge', message_without_signature>
        M2_transcript=<vx, 'Responder_Signing', VCATranscript, messageTranscript+optionsTranscript>
        new_optionsTranscript = <'Get_Digest','NULL'>
                              + <'Digest','NULL'>
                              + <'Get_Certificate','NULL'>
                              + <'Certificate','NULL'>
                              + <'Get_Challenge','NULL'>
                              + <'Challenge','NULL'>
                              + <'Get_Measurement', 'NULL'>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, <'Challenge', chal> + optionsTranscript, somepkR, digest, 'START_CHALLENGE'),
        In(message_inp), In(vx)
      ]
    --[  NotLoopOptions(),
         Eq(verify(signature,h(M1_transcript),somepkR),true),
         Eq(M1_transcript,M2_transcript),
         Version(~tid, vx),
         CurrentThreadI(~tid, ~oid, ~oidR),
         ReceiveChallenge(~tid, ~oid, signature),
         SuccessChallenge(~tid, ~oid, ~oidR, somepkR),
         OptionTranscriptI(<'Challenge', chal> + optionsTranscript),
         Neq(somepkR,'NULL'),
         IStoredCert( ~tid, ~oid, ~oidR, somepkR, digest)
         ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, new_optionsTranscript, somepkR, digest, 'IDLE')
       ]
-/

def rule_I_Challenge_ProcessAndVerify : Rule where
  name := "I_Challenge_ProcessAndVerify"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .var ⟨"chal", .msg⟩], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "START_CHALLENGE")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"M1_transcript", .msg⟩], .var ⟨"ltkR", .msg⟩]]]]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"vx", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"NotLoopOptions", false, 0⟩, []⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"M1_transcript", .msg⟩], .var ⟨"ltkR", .msg⟩], .app ⟨"h", 1⟩ [.var ⟨"M1_transcript", .msg⟩], .var ⟨"somepkR", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"M1_transcript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Responder_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .const (.pub "NULL")]]], .var ⟨"optionsTranscript", .msg⟩]]]]]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"ReceiveChallenge", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"M1_transcript", .msg⟩], .var ⟨"ltkR", .msg⟩]]⟩,
     ⟨⟨"SuccessChallenge", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .var ⟨"chal", .msg⟩], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"somepkR", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")]], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "IDLE")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Measurement_Request[color=43AA8B]:
      let
      message_out = <'Get_Measurement', vx, ~nonce>
      messageTranscript = <'Get_Measurement', message_out>
      in
      [  StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, <'Get_Measurement', 'NULL'> + optionsTranscript, somepkR, digest, 'IDLE')
        , Fr(~nonce)
      ]
    --[ NotLoopOptions(),
        Version(~tid, vx),
        Neq(somepkR, 'NULL'),
        CurrentThreadI(~tid, ~oid, ~oidR),
        OptionTranscriptI(<'Get_Measurement', 'NULL'> + optionsTranscript),
        RequestMeasurement(~tid, ~oid, ~oidR),
        MeasurePk(~tid, ~oid, ~oidR, somepkR),
        IStoredCert( ~tid, ~oid, ~oidR, somepkR, digest)
        ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, somepkR, digest, 'START_MEASUREMENT'),
        Out(message_out)
       ]
-/

def rule_I_Measurement_Request : Rule where
  name := "I_Measurement_Request"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"nonce", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"NotLoopOptions", false, 0⟩, []⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"somepkR", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"RequestMeasurement", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"MeasurePk", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .fresh⟩]]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "START_MEASUREMENT")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .fresh⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_Measurement_Response[color=43AA8B]:
      let
        message_inp = <'Get_Measurement', vx, nonce>
        message_without_signature=<'Measurement', vx, ~measure, ~respNonce, 'NULL'>
        messageTranscript = <'Get_Measurement', message_inp> + <'Measurement', message_without_signature>
        L1_transcript=<vx, 'Measurement_Signing', VCATranscript, messageTranscript>
        signature=sign(h(L1_transcript),~ltkR)
        message_out= <'Measurement', vx, ~measure, ~respNonce, sign(h(L1_transcript),~ltkR)>
        new_optionsTranscript = <'Get_Digest','NULL'>
                              + <'Digest','NULL'>
                              + <'Get_Certificate','NULL'>
                              + <'Certificate','NULL'>
                              + <'Get_Challenge','NULL'>
                              + <'Challenge','NULL'>
                              + <'Get_Measurement', 'NULL'>
      in
      [ StateResp(~tid, ~oidI, ~oid, vx, ax, <V,C,A>, VCATranscript, optionsTranscript, somepkI, digestI,'IDLE'),
        Fr(~respNonce),
        !LTK(~oid, ~ltkR),
        !Measurement(~oid, ~measure),
        In(message_inp) ]
    --[ NotLoopOptions(),
        Version(~tid, vx),
        CurrentThreadR(~tid, ~oidI, ~oid),
        OptionTranscriptR(optionsTranscript),
        SendMeasurement(~tid, ~oidI, ~oid, ~ltkR, signature),
        RStoredCert(~tid, ~oidI, ~oid, somepkI, digestI) ]->
      [  StateResp(~tid, ~oidI, ~oid, vx, ax, <V,C,A>, VCATranscript, new_optionsTranscript, somepkI, digestI,'IDLE'),
        Out(message_out) ]
-/

def rule_R_Measurement_Response : Rule where
  name := "R_Measurement_Response"
  prems := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .var ⟨"optionsTranscript", .msg⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"respNonce", .fresh⟩]⟩,
     ⟨⟨"LTK", true, 2⟩, [.var ⟨"oid", .fresh⟩, .var ⟨"ltkR", .fresh⟩]⟩,
     ⟨⟨"Measurement", true, 2⟩, [.var ⟨"oid", .fresh⟩, .var ⟨"measure", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .msg⟩]]]⟩] : List Fact)
  acts := ([⟨⟨"NotLoopOptions", false, 0⟩, []⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptR", false, 1⟩, [.var ⟨"optionsTranscript", .msg⟩]⟩,
     ⟨⟨"SendMeasurement", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"ltkR", .fresh⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Measurement_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .msg⟩]]], .app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"measure", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .const (.pub "NULL")]]]]]]]]]], .var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"RStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")]], .var ⟨"somepkI", .msg⟩, .var ⟨"digestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"measure", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Measurement_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .msg⟩]]], .app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"measure", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .const (.pub "NULL")]]]]]]]]]], .var ⟨"ltkR", .fresh⟩]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Measurement_ProcessAndVerify[color=43AA8B]:
      let
        message_inp = <'Measurement', vx, measure_R, respNonce, sign(h(L1_transcript),~ltkR)>
        signature = sign(h(L1_transcript),~ltkR)
        message_without_signature=<'Measurement', vx, measure_R, respNonce, 'NULL'>
        messageTranscript = <'Get_Measurement', measTrancript> + <'Measurement', message_without_signature>
        L2_transcript=<vx, 'Measurement_Signing', VCATranscript, messageTranscript>
        new_optionsTranscript = <'Get_Digest','NULL'>
                              + <'Digest','NULL'>
                              + <'Get_Certificate','NULL'>
                              + <'Certificate','NULL'>
                              + <'Get_Challenge','NULL'>
                              + <'Challenge','NULL'>
                              + <'Get_Measurement','NULL'>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript,<'Get_Measurement', measTrancript> + optionsTranscript, somepkR, digest, 'START_MEASUREMENT'),
        In(message_inp)
      ]
    --[  NotLoopOptions(),
         Version(~tid, vx),
         OptionTranscriptI(<'Get_Measurement', measTrancript>+optionsTranscript),
         MeasurePk(~tid, ~oid, ~oidR, somepkR),
         ReceiveMeasurement(~tid, ~oid, ~oidR, somepkR, signature),
         CurrentThreadI(~tid, ~oid, ~oidR),
         Neq(somepkR,'NULL'),
         Eq(verify(signature,h(L1_transcript),somepkR),true),
         Eq(L1_transcript,L2_transcript),
         IStoredCert( ~tid, ~oid, ~oidR, somepkR, digest)
         ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, new_optionsTranscript, somepkR, digest, 'IDLE')
       ]
-/

def rule_I_Measurement_ProcessAndVerify : Rule where
  name := "I_Measurement_ProcessAndVerify"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .var ⟨"measTrancript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "START_MEASUREMENT")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"measure_R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"L1_transcript", .msg⟩], .var ⟨"ltkR", .fresh⟩]]]]]]⟩] : List Fact)
  acts := ([⟨⟨"NotLoopOptions", false, 0⟩, []⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .var ⟨"measTrancript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"MeasurePk", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩]⟩,
     ⟨⟨"ReceiveMeasurement", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"L1_transcript", .msg⟩], .var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"somepkR", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"L1_transcript", .msg⟩], .var ⟨"ltkR", .fresh⟩], .app ⟨"h", 1⟩ [.var ⟨"L1_transcript", .msg⟩], .var ⟨"somepkR", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"L1_transcript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Measurement_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .var ⟨"measTrancript", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"measure_R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .const (.pub "NULL")]]]]]]]]]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")]], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "IDLE")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_MeasurementSharedPK_Request[color=43AA8B]:
      let
      message_out = <'Get_Measurement', vx, ~nonce>
      messageTranscript = <'Get_Measurement', message_out>
      in
      [  StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, <'Get_Measurement', 'NULL'> + optionsTranscript, somepkR, digest, 'IDLE')
        , Fr(~nonce)
      ]
    --[ NotLoopOptions(),
        Version(~tid, vx),
        Eq(somepkR, 'NULL'),
        RequestMeasurementPK(~tid, ~oid, ~oidR),
        CurrentThreadI(~tid, ~oid, ~oidR),
        OptionTranscriptI(<'Get_Measurement', 'NULL'> + optionsTranscript),
        IStoredCert( ~tid, ~oid, ~oidR, somepkR, digest)
        ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, messageTranscript + optionsTranscript, somepkR, digest, 'START_MEASUREMENT_PK'),
        Out(message_out)
       ]
-/

def rule_I_MeasurementSharedPK_Request : Rule where
  name := "I_MeasurementSharedPK_Request"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"nonce", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"NotLoopOptions", false, 0⟩, []⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"somepkR", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"RequestMeasurementPK", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .fresh⟩]]], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "START_MEASUREMENT_PK")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .var ⟨"nonce", .fresh⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_MeasurementSharedPK_ProcessAndVerify[color=43AA8B]:
      let
        message_inp = <'Measurement', vx, measure_R, respNonce, sign(h(L1_transcript),~ltkR)>
        signature = sign(h(L1_transcript),~ltkR)
        message_without_signature=<'Measurement', vx, measure_R, respNonce, 'NULL'>
        messageTranscript = <'Get_Measurement', measTrancript>  + <'Measurement', message_without_signature>
        L2_transcript=<vx, 'Measurement_Signing', VCATranscript, messageTranscript>
        new_optionsTranscript = <'Get_Digest','NULL'>
                              + <'Digest','NULL'>
                              + <'Get_Certificate','NULL'>
                              + <'Certificate','NULL'>
                              + <'Get_Challenge','NULL'>
                              + <'Challenge','NULL'>
                              + <'Get_Measurement','NULL'>
      in
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, <'Get_Measurement', measTrancript> + optionsTranscript, somepkR, digest, 'START_MEASUREMENT_PK'),
        !SharedPK(~oid,~oidR,pkI,pkR),
        In(message_inp)
      ]
    --[  NotLoopOptions(),
         Version(~tid, vx),
         OptionTranscript(<'Get_Measurement', measTrancript>+optionsTranscript),
         ReceiveMeasurement(~tid, ~oid, ~oidR, pkR, signature),
         ReceiveMeasurementShared(~tid, ~oid, ~oidR, pkR, signature),
         CurrentThreadI(~tid, ~oid, ~oidR),
         Eq(verify(signature,h(L1_transcript),pkR),true),
         Eq(L1_transcript,L2_transcript),
         IStoredCert( ~tid, ~oid, ~oidR, somepkR, digest)
         ]->
      [ StateInit(~tid, ~oid, ~oidR, vx, ax, <V,C,A>, VCATranscript, new_optionsTranscript, somepkR, digest, 'IDLE')
       ]
-/

def rule_I_MeasurementSharedPK_ProcessAndVerify : Rule where
  name := "I_MeasurementSharedPK_ProcessAndVerify"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .var ⟨"measTrancript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "START_MEASUREMENT_PK")]⟩,
     ⟨⟨"SharedPK", true, 4⟩, [.var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkI", .msg⟩, .var ⟨"pkR", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"measure_R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"L1_transcript", .msg⟩], .var ⟨"ltkR", .fresh⟩]]]]]]⟩] : List Fact)
  acts := ([⟨⟨"NotLoopOptions", false, 0⟩, []⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"vx", .msg⟩]⟩,
     ⟨⟨"OptionTranscript", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .var ⟨"measTrancript", .msg⟩], .var ⟨"optionsTranscript", .msg⟩]]⟩,
     ⟨⟨"ReceiveMeasurement", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"L1_transcript", .msg⟩], .var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"ReceiveMeasurementShared", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"L1_transcript", .msg⟩], .var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"L1_transcript", .msg⟩], .var ⟨"ltkR", .fresh⟩], .app ⟨"h", 1⟩ [.var ⟨"L1_transcript", .msg⟩], .var ⟨"pkR", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"L1_transcript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Measurement_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .var ⟨"measTrancript", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.const (.pub "Measurement"), .app ⟨"pair", 2⟩ [.var ⟨"vx", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"measure_R", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .const (.pub "NULL")]]]]]]]]]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oid", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"vx", .msg⟩, .var ⟨"ax", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"V", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"C", .msg⟩, .var ⟨"A", .msg⟩]], .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Digest"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Digest"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Certificate"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Challenge"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_Measurement"), .const (.pub "NULL")]], .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .const (.pub "IDLE")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Spawn_new_Session:
    let
        messageTranscript = <'Get_Key_Exchange','NULL'>
                        + <'Key_Exchange_Resp','NULL'>
                        + <'Finish','NULL'>
                        + <'Finish_Rsp', 'NULL'>
                        + <'Get_PSK_Exchange','NULL'>
                        + <'PSK_Exchange_Resp','NULL'>
                        + <'PSK_Finish','NULL'>
                        + <'PSK_Finish_Rsp', 'NULL'>
    in
      [ StateInit(~tidI, ~oidI, ~oidR, version, axI, <VI,CI,AI>, VCATranscriptI, optionsTranscriptI, somePKR, digestR,'IDLE')
      , Fr(~sid)
       ]
    --[ Version(~tidI, version),
        CurrentThreadI(~tidI, ~oidI, ~oidR),
        IStartKEX(~sid,~tidI,~oidI,~oidR),
        IStartKEX2(~sid,~tidI,~oidI,~oidR,somePKR,digestR),
        KETranscriptI(messageTranscript),
        OptionTranscriptI(optionsTranscriptI),
        IStoredCert(~tidI, ~oidI, ~oidR, somePKR, digestR)
      ]->
      [ StateInit(~tidI, ~oidI, ~oidR, version, axI, <VI,CI,AI>, VCATranscriptI, optionsTranscriptI, somePKR, digestR,'IDLE')
      , KeyExchangeInit(~sid, ~tidI, ~oidI, ~oidR, somePKR, digestR, version, VCATranscriptI, messageTranscript,'NULL', 'NULL', 'NULL','NULL', 'NULL', 'NULL', 'NULL', 'START_KE','NULL')
      ]
-/

def rule_I_Spawn_new_Session : Rule where
  name := "I_Spawn_new_Session"
  prems := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tidI", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"version", .msg⟩, .var ⟨"axI", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VI", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CI", .msg⟩, .var ⟨"AI", .msg⟩]], .var ⟨"VCATranscriptI", .msg⟩, .var ⟨"optionsTranscriptI", .msg⟩, .var ⟨"somePKR", .msg⟩, .var ⟨"digestR", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"sid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidI", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tidI", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"IStartKEX", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidI", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"IStartKEX2", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidI", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somePKR", .msg⟩, .var ⟨"digestR", .msg⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")]]]⟩,
     ⟨⟨"OptionTranscriptI", false, 1⟩, [.var ⟨"optionsTranscriptI", .msg⟩]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tidI", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somePKR", .msg⟩, .var ⟨"digestR", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateInit", false, 11⟩, [.var ⟨"tidI", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"version", .msg⟩, .var ⟨"axI", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VI", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CI", .msg⟩, .var ⟨"AI", .msg⟩]], .var ⟨"VCATranscriptI", .msg⟩, .var ⟨"optionsTranscriptI", .msg⟩, .var ⟨"somePKR", .msg⟩, .var ⟨"digestR", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidI", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somePKR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")]], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_KE"), .const (.pub "NULL")]⟩] : List Fact)

/-- Tamarin rule:
  rule R_Spawn_new_Session:
    let
        messageTranscript = <'Get_Key_Exchange','NULL'>
                        + <'Key_Exchange_Resp','NULL'>
                        + <'Finish','NULL'>
                        + <'Finish_Rsp', 'NULL'>
                        + <'Get_PSK_Exchange','NULL'>
                        + <'PSK_Exchange_Resp','NULL'>
                        + <'PSK_Finish','NULL'>
                        + <'PSK_Finish_Rsp', 'NULL'>
    in
      [ StateResp(~tidR, ~oidI, ~oidR, version, axR, <VR,CR,AR>, VCATranscriptR, optionsTranscriptR, pubKI, digestI, 'IDLE')
      , Fr(~sid) ]
    --[ Version(~tidR, version),
        CurrentThreadR(~tidR, ~oidI, ~oidR),
        RStartKEX(~sid, ~tidR, ~oidI,~oidR),
        RStartSession(~tidR, ~oidI,~oidR),
        KETranscriptR(messageTranscript),
        RStoredCert(~tidR, ~oidI, ~oidR, pubKI, digestI)
      ]->
      [ StateResp(~tidR, ~oidI, ~oidR, version, axR, <VR,CR,AR>, VCATranscriptR, optionsTranscriptR, pubKI, digestI, 'IDLE')
      , KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, pubKI, digestI, version, VCATranscriptR, messageTranscript, 'NULL', 'NULL', 'NULL', 'NULL', 'NULL', 'START_KE','NULL') ]
-/

def rule_R_Spawn_new_Session : Rule where
  name := "R_Spawn_new_Session"
  prems := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"version", .msg⟩, .var ⟨"axR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CR", .msg⟩, .var ⟨"AR", .msg⟩]], .var ⟨"VCATranscriptR", .msg⟩, .var ⟨"optionsTranscriptR", .msg⟩, .var ⟨"pubKI", .msg⟩, .var ⟨"digestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"sid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"RStartKEX", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"RStartSession", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")]]]⟩,
     ⟨⟨"RStoredCert", false, 5⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pubKI", .msg⟩, .var ⟨"digestI", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"StateResp", false, 11⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"version", .msg⟩, .var ⟨"axR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CR", .msg⟩, .var ⟨"AR", .msg⟩]], .var ⟨"VCATranscriptR", .msg⟩, .var ⟨"optionsTranscriptR", .msg⟩, .var ⟨"pubKI", .msg⟩, .var ⟨"digestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pubKI", .msg⟩, .var ⟨"digestI", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscriptR", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")]], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_KE"), .const (.pub "NULL")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_KE_Request[color=43AA8B]:
      let
        publicKey = 'g'^~newPrivKey
        message=<'Get_Key_Exchange', version, ~initSessionId, ~nonce, publicKey>
        new_messageTranscript = <'Get_Key_Exchange',message> + messageTranscript
      in
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, pkR, digestR, version, VCATrancriptI, <'Get_Key_Exchange', gke> + messageTranscript, 'NULL','NULL', 'NULL','NULL', 'NULL', 'NULL', 'NULL', 'START_KE',use_psk)
      , Fr(~nonce)
      , Fr(~newPrivKey)
      , Fr(~initSessionId)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         StartKeyExchange(~sid, ~tid, ~oidI, ~oidR, ~initSessionId),
         ReqKeyExchangeCert(~sid, ~tid, ~oidI, ~oidR),
         KETranscriptI( <'Get_Key_Exchange', gke> + messageTranscript),
         IStoredCert( ~tid, ~oidI, ~oidR, pkR, digestR)]->
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, pkR, digestR, version, VCATrancriptI, new_messageTranscript, ~newPrivKey, ~initSessionId,'NULL','NULL', 'NULL', 'NULL', 'NULL', 'WAIT_KEY_RESP','FALSE')
      , Out(message)
       ]
-/

def rule_I_KE_Request : Rule where
  name := "I_KE_Request"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .var ⟨"gke", .msg⟩], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"nonce", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"newPrivKey", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"initSessionId", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"StartKeyExchange", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"initSessionId", .fresh⟩]⟩,
     ⟨⟨"ReqKeyExchangeCert", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .var ⟨"gke", .msg⟩], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .var ⟨"digestR", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .fresh⟩, .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"newPrivKey", .fresh⟩]]]]]], .var ⟨"messageTranscript", .msg⟩], .var ⟨"newPrivKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "WAIT_KEY_RESP"), .const (.pub "FALSE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .fresh⟩, .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"newPrivKey", .fresh⟩]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_KE_Response[color=43AA8B]:
      let
          bindSid= sid(initSessionId,~respSessionId)
          message_inp=<'Get_Key_Exchange', version, initSessionId, nonce, publicKey>
          dh_out=publicKey^~respPrivKey
          respPublicKey= 'g'^~respPrivKey
          message_without_signature= <'Key_Exchange_Resp', version, ~respSessionId, 'No_Mutual_auth', ~respNonce, respPublicKey, 'NULL', 'NULL'>
          messageTranscript_forSign = <'Get_Key_Exchange', message_inp>
                                    + <'Key_Exchange_Resp', message_without_signature>
                                    + messageTranscript
          K1_Transcript=<version, 'Key_Exchange_Resp_Signing', VCATrancript,  h(certR), messageTranscript_forSign>
          signature=sign(h(K1_Transcript),~ltkR)
          message_with_sign= <'Key_Exchange_Resp', version, ~respSessionId, 'No_Mutual_auth', ~respNonce, respPublicKey, signature, 'NULL'>
          messageTranscript_forHMAC = <'Get_Key_Exchange', message_inp>
                                    + <'Key_Exchange_Resp', message_with_sign>
                                    + messageTranscript
          K1_Transcript_HMAC=<VCATrancript, h(certR), messageTranscript_forHMAC>
          TH1= h(K1_Transcript_HMAC)
          handshake_secret=hmac(dh_out, 'salt_o')
          resp_handshake_secret=hkdf('cert', handshake_secret, TH1, 'resp_hs_data')
          init_handshake_secret=hkdf('cert', handshake_secret, TH1, 'init_hs_data')
          resp_finished_key= hkdf('cert', resp_handshake_secret, version, 'finished')
          init_finished_key= hkdf('cert', init_handshake_secret, version, 'finished')
          respVerifyData= hmac(h(K1_Transcript_HMAC), resp_finished_key)
          message_out= <'Key_Exchange_Resp', version, ~respSessionId, 'No_Mutual_auth', ~respNonce, respPublicKey, sign(h(K1_Transcript),~ltkR), hmac(h(K1_Transcript_HMAC), resp_finished_key)>
          new_messageTranscript=  <'Get_Key_Exchange', message_inp>
                            + <'Key_Exchange_Resp', message_out>
                            + messageTranscript
      in
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, somedigestI, version, VCATrancript,<'Get_Key_Exchange', gke> + <'Key_Exchange_Resp', ker> + messageTranscript, 'NULL', 'NULL', 'NULL', 'NULL', 'NULL', 'START_KE','NULL')
      , !Cert(~oidR, pk(~ltkR), certR),
        Fr(~respNonce),
        Fr(~respSessionId),
        Fr(~respPrivKey),
        In(message_inp) ]
    --[ Version(~tidR, version),
        CurrentThreadR(~tidR, ~oidI, ~oidR),
        SendKEResponse(~sid, ~tidR, ~oidI, ~oidR, ~respSessionId),
        RunningBeforeFinish(~sid, ~tidR, ~oidI, ~oidR, pk(~ltkR)),
        SessionId(~tidR,~sid, sid(initSessionId,~respSessionId)),
        DHOutputResp(~sid, ~tidR, ~oidI, ~oidR, ~ltkR, dh_out),
        KETranscriptR(<'Get_Key_Exchange', gke> + <'Key_Exchange_Resp', ker> + messageTranscript),
        RespKeyExchangeCert(~sid, ~tidR, ~oidI, ~oidR, handshake_secret),
        RStoredCert( ~tidR, ~oidI, ~oidR, somepkI, somedigestI)
    ]->
      [  KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, somedigestI, version, VCATrancript, new_messageTranscript, init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'AFTER_KE','FALSE')
       , Out(message_out) ]
-/

def rule_R_KE_Response : Rule where
  name := "R_KE_Response"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_KE"), .const (.pub "NULL")]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"certR", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"respNonce", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"respSessionId", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"respPrivKey", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SendKEResponse", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"respSessionId", .fresh⟩]⟩,
     ⟨⟨"RunningBeforeFinish", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"respSessionId", .fresh⟩]]⟩,
     ⟨⟨"DHOutputResp", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"ltkR", .fresh⟩, .app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩]]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"RespKeyExchangeCert", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")]]⟩,
     ⟨⟨"RStoredCert", false, 5⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]]]]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .const (.pub "init_hs_data")], .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .const (.pub "init_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"respSessionId", .fresh⟩], .const (.pub "AFTER_KE"), .const (.pub "FALSE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_KE_ProcessAndVerify[color=43AA8B]:
      let
        message_in =<'Key_Exchange_Resp', version, respSessionId, 'No_Mutual_auth', respNonce, respPublicKey, sign(h(K1_Transcript_Sign),~ltkR), hmac(h(K1_Transcript_HMAC), in_finished_key)>
        signature = sign(h(K1_Transcript_Sign),~ltkR)
        dh_out=respPublicKey^~privKey
        initPublicKey= 'g'^~privKey
        message_without_signature=<'Key_Exchange_Resp', version, respSessionId, 'No_Mutual_auth', respNonce, respPublicKey, 'NULL', 'NULL'>
        messageTranscript_Sign= messageTranscript + <'Key_Exchange_Resp', message_without_signature>
        K2_Transcript_Sign=<version, 'Key_Exchange_Resp_Signing', VCATrancriptI, digestR, messageTranscript_Sign>
        message_with_sign= <'Key_Exchange_Resp', version, respSessionId, 'No_Mutual_auth', respNonce, respPublicKey, sign(h(K1_Transcript_Sign),~ltkR), 'NULL'>
        messageTranscript_forHMAC = messageTranscript+ <'Key_Exchange_Resp', message_with_sign>
        K2_Transcript_HMAC=<VCATrancriptI, digestR, messageTranscript_forHMAC>
        TH1= h(K2_Transcript_HMAC)
        handshake_secret=hmac(dh_out, 'salt_o')
        resp_handshake_secret=hkdf('cert', handshake_secret, TH1, 'resp_hs_data')
        init_handshake_secret=hkdf('cert', handshake_secret, TH1, 'init_hs_data')
        resp_finished_key= hkdf('cert', resp_handshake_secret, version, 'finished')
        init_finished_key= hkdf('cert', init_handshake_secret, version, 'finished')
        bindSid= sid(~initSessionId,respSessionId)
        new_messageTranscript= messageTranscript+ <'Key_Exchange_Resp', message_in>
      in
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digestR, version, VCATrancriptI,  <'Key_Exchange_Resp',rsp>+ messageTranscript, ~privKey, ~initSessionId,'NULL', 'NULL', 'NULL', 'NULL', 'NULL', 'WAIT_KEY_RESP',use_psk)
      , In(message_in)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         ReceiveKeyExchange(~sid,~tid, ~oidI, ~oidR),
         KETranscriptI( <'Key_Exchange_Resp',rsp>+messageTranscript),
         DHOutputInit(~sid, ~tid, ~oidI, ~oidR, somepkR, dh_out),
         CommitBeforeFinish(~sid, ~tid, ~oidI, ~oidR, somepkR),
         Eq(verify(signature,h(K1_Transcript_Sign),somepkR),true),
         Eq(K1_Transcript_Sign,K2_Transcript_Sign),
         Eq(in_finished_key, resp_finished_key),
         Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
         ReqAcceptKeyExchangeCert(~sid, ~tid, ~oidI, ~oidR, handshake_secret),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digestR)
         ]->
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digestR, version, VCATrancriptI,  new_messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'AFTER_KE',use_psk)
         ]
-/

def rule_I_KE_ProcessAndVerify : Rule where
  name := "I_KE_ProcessAndVerify"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .var ⟨"rsp", .msg⟩], .var ⟨"messageTranscript", .msg⟩], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "WAIT_KEY_RESP"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]]]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .var ⟨"respSessionId", .msg⟩]]⟩,
     ⟨⟨"ReceiveKeyExchange", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .var ⟨"rsp", .msg⟩], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"DHOutputInit", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩]]⟩,
     ⟨⟨"CommitBeforeFinish", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"somepkR", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"K1_Transcript_Sign", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digestR", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]]]]]]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"in_finished_key", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digestR", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"K1_Transcript_HMAC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digestR", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]]]]]⟩,
     ⟨⟨"ReqAcceptKeyExchangeCert", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]]]]]], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digestR", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]]]]], .const (.pub "init_hs_data")], .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digestR", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]]]]], .const (.pub "init_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digestR", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .var ⟨"respSessionId", .msg⟩], .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule I_DeliverEncap_SendDigest[color=43AA8B]:
      let
        digest_init = h(certI)
        message_out= <'Deliver_Encap_Digest', version, digest_init>
      in
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digestR, version, VCATranscript, messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'AFTER_KE',use_psk)
      , !Cert(~oidI, pk(~ltkI), certI)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         SendEncapsulatedDigest(~sid, ~tid, ~oidI, ~oidR),
         KETranscriptI(messageTranscript),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digestR),
         NoOldCert()
         ]->
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digestR, version, VCATranscript, messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'SENT_DIGEST',use_psk)
      , Out(message_out)
       ]
-/

def rule_I_DeliverEncap_SendDigest : Rule where
  name := "I_DeliverEncap_SendDigest"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"certI", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"SendEncapsulatedDigest", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.var ⟨"messageTranscript", .msg⟩]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩]⟩,
     ⟨⟨"NoOldCert", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "SENT_DIGEST"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Deliver_Encap_Digest"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_EncapsResponseAck_RecvDigestGetCertificate[color=43AA8B]:
      let
        message_in= <'Deliver_Encap_Digest', version, digest_init>
        message_out= <'Encap_Ack_GetCertificate', version>
      in
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, somedigestI, version, VCATrancript, messageTranscript, init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'AFTER_KE',use_psk)
      , In(message_in) ]
    --[ Version(~tidR, version),
        CurrentThreadR(~tidR, ~oidI, ~oidR),
        SessionId(~tidR, ~sid, bindSid),
        ReceivedEncapsulatedDigest(~sid, ~tidR, ~oidI, ~oidR),
        KETranscriptR(messageTranscript),
        RStoredCert( ~tidR, ~oidI, ~oidR, somepkI, somedigestI),
        NoOldCert()
        ]->
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, 'NULL', digest_init, version, VCATrancript, messageTranscript, init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'ACK_DIGEST',use_psk)
      , Out(message_out)
       ]
-/

def rule_R_EncapsResponseAck_RecvDigestGetCertificate : Rule where
  name := "R_EncapsResponseAck_RecvDigestGetCertificate"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Deliver_Encap_Digest"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .var ⟨"digest_init", .msg⟩]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"ReceivedEncapsulatedDigest", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.var ⟨"messageTranscript", .msg⟩]⟩,
     ⟨⟨"RStoredCert", false, 5⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩]⟩,
     ⟨⟨"NoOldCert", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .const (.pub "NULL"), .var ⟨"digest_init", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "ACK_DIGEST"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Encap_Ack_GetCertificate"), .var ⟨"version", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_DeliverEncap_SendCertificate[color=43AA8B]:
      let
        message_in= <'Encap_Ack_GetCertificate', version>
        message_out= <'Deliver_Encap_Certificate', version, certI>
      in
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digestR, version, VCATranscript, messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'SENT_DIGEST',use_psk)
      , In(message_in)
      , !Cert(~oidI, pk(~ltkI), certI) ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         SendEncapsulatedCertificate(~sid, ~tid, ~oidI, ~oidR),
         KETranscriptI(messageTranscript),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digestR),
         NoOldCert()
         ]->
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digestR, version, VCATranscript, messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'READY_MUTAUTH',use_psk)
      , Out(message_out)
       ]
-/

def rule_I_DeliverEncap_SendCertificate : Rule where
  name := "I_DeliverEncap_SendCertificate"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "SENT_DIGEST"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Encap_Ack_GetCertificate"), .var ⟨"version", .msg⟩]]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"certI", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"SendEncapsulatedCertificate", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.var ⟨"messageTranscript", .msg⟩]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩]⟩,
     ⟨⟨"NoOldCert", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "READY_MUTAUTH"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Deliver_Encap_Certificate"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .var ⟨"certI", .msg⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_EncapsResponseAck_RecvCertificate[color=43AA8B]:
      let
        certI = sign(<~oidI, pk(~ltkI)>,~rootKey)
        message_in= <'Deliver_Encap_Digest', version, certI>
        message_out= <'Encap_Ack', version>
      in
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, digest_init, version, VCATrancript, messageTranscript,
                        init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'ACK_DIGEST',use_psk)
      , !RootCert(~rootKey)
      , StateResp(~tidR, ~oidI, ~oidR, version, somealg, <VR,CR,AR>, someVCATranscriptR, someoptionsTranscriptR, somepubKI, somedigestI, 'IDLE')
      , In(message_in) ]
    --[  Version(~tidR, version),
         CurrentThreadR(~tidR, ~oidI, ~oidR),
         SessionId(~tidR, ~sid, bindSid),
         ReceiveInitCertificate(~sid, ~tidR, ~oidI, ~oidR),
         KETranscriptR(messageTranscript),
         RStoredCert( ~tidR, ~oidI, ~oidR, somepubKI, somedigestI),
         Eq(h(certI),digest_init)
         ]->
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, pk(~ltkI), digest_init, version, VCATrancript, messageTranscript,
                        init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'READY_MUTAUTH',use_psk)
       , StateResp(~tidR, ~oidI, ~oidR, version, somealg, <VR,CR,AR>, someVCATranscriptR, someoptionsTranscriptR, pk(~ltkI), digest_init, 'IDLE')
       , Out(message_out)
       ]
-/

def rule_R_EncapsResponseAck_RecvCertificate : Rule where
  name := "R_EncapsResponseAck_RecvCertificate"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digest_init", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "ACK_DIGEST"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"RootCert", true, 1⟩, [.var ⟨"rootKey", .fresh⟩]⟩,
     ⟨⟨"StateResp", false, 11⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"version", .msg⟩, .var ⟨"somealg", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CR", .msg⟩, .var ⟨"AR", .msg⟩]], .var ⟨"someVCATranscriptR", .msg⟩, .var ⟨"someoptionsTranscriptR", .msg⟩, .var ⟨"somepubKI", .msg⟩, .var ⟨"somedigestI", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Deliver_Encap_Digest"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"oidI", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]], .var ⟨"rootKey", .fresh⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"ReceiveInitCertificate", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.var ⟨"messageTranscript", .msg⟩]⟩,
     ⟨⟨"RStoredCert", false, 5⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepubKI", .msg⟩, .var ⟨"somedigestI", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"h", 1⟩ [.app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"oidI", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]], .var ⟨"rootKey", .fresh⟩]], .var ⟨"digest_init", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"digest_init", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "READY_MUTAUTH"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"StateResp", false, 11⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"version", .msg⟩, .var ⟨"somealg", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CR", .msg⟩, .var ⟨"AR", .msg⟩]], .var ⟨"someVCATranscriptR", .msg⟩, .var ⟨"someoptionsTranscriptR", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"digest_init", .msg⟩, .const (.pub "IDLE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Encap_Ack"), .var ⟨"version", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_AuthWithOldCert_BeforeFinish[color=43AA88]:
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATranscript, messageTranscript,
                        ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'AFTER_KE',use_psk) ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         KETranscriptI(messageTranscript),
         IBeforeAuthOldCert(~sid, ~tid, ~oidI, ~oidR),
         Neq(somepkR, 'NULL'),
         Neq(digest, 'NULL'),
         IStoredCert(~tid, ~oidI, ~oidR, somepkR, digest)
         ]->
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATranscript, messageTranscript,
                      ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'READY_MUTAUTH',use_psk)
       ]
-/

def rule_I_AuthWithOldCert_BeforeFinish : Rule where
  name := "I_AuthWithOldCert_BeforeFinish"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.var ⟨"messageTranscript", .msg⟩]⟩,
     ⟨⟨"IBeforeAuthOldCert", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"somepkR", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"digest", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "READY_MUTAUTH"), .var ⟨"use_psk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule R_AuthWithOldCert_BeforeFinish[color=43AA88]:
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, digest_init, version, VCATrancript, messageTranscript,
                        init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'AFTER_KE',use_psk)
       ]
    --[  Version(~tidR, version),
         CurrentThreadR(~tidR, ~oidI, ~oidR),
         SessionId(~tidR, ~sid, bindSid),
         KETranscriptR(messageTranscript),
         RBeforeAuthOldCert(~sid, ~tidR, ~oidI, ~oidR),
         Neq(somepkI, 'NULL'),
         Neq(digest_init, 'NULL'),
         RStoredCert( ~tidR, ~oidI, ~oidR, somepkI, digest_init)
         ]->
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, digest_init, version, VCATrancript, messageTranscript,
                      init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'READY_MUTAUTH',use_psk)
       ]
-/

def rule_R_AuthWithOldCert_BeforeFinish : Rule where
  name := "R_AuthWithOldCert_BeforeFinish"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digest_init", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.var ⟨"messageTranscript", .msg⟩]⟩,
     ⟨⟨"RBeforeAuthOldCert", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"somepkI", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"digest_init", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"RStoredCert", false, 5⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digest_init", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digest_init", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .var ⟨"messageTranscript", .msg⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "READY_MUTAUTH"), .var ⟨"use_psk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Finish_Request[color=43AA8B]:
      let
        message_header_fields=< 'Finish', version, 'NULL'>
        messageTranscript_HMAC = messageTranscript + <'Finish', message_header_fields>
        K2_Transcript_HMAC=<VCATranscript, digest, messageTranscript_HMAC>
        initVerifyData= hmac(h(K2_Transcript_HMAC), init_finished_key)
        message_out=<'Finish', version, initVerifyData>
        new_messageTranscript=messageTranscript + <'Finish', message_out>
      in
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATranscript, <'Finish',f>+messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'AFTER_KE',use_psk)
        ]
    --[ Version(~tid, version),
        CurrentThreadI(~tid, ~oidI, ~oidR),
        SessionId(~tid, ~sid, bindSid),
        StartFinishKE(~sid, ~tid, ~oidI, ~oidR),
        KETranscriptI(<'Finish',f>+messageTranscript),
        IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digest),
        Eq(use_psk, 'FALSE')
         ]->
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATranscript, new_messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'PROCESS_FINISH_REQUEST',use_psk)
       ,  Out(message_out)
       ]
-/

def rule_I_Finish_Request : Rule where
  name := "I_Finish_Request"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish"), .var ⟨"f", .msg⟩], .var ⟨"messageTranscript", .msg⟩], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"StartFinishKE", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish"), .var ⟨"f", .msg⟩], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"use_psk", .msg⟩, .const (.pub "FALSE")]⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "PROCESS_FINISH_REQUEST"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_Finish_Response[color=43AA8B]:
      let
          message_inp=<'Finish', version, hmac(h(K2_Transcript_HMAC), in_finished_key)>
          message_header_fields=<'Finish', version, 'NULL'>
          messageTranscript_HMAC = messageTranscript + <'Finish', message_header_fields> + <'Finish_Rsp', 'NULL'>
          K1_Transcript_HMAC=<VCATrancript, h(certR), messageTranscript_HMAC>
          message_out_header_fields=<'Finish_Rsp', version, 'NULL'>
          messageTranscript_RespHMAC = messageTranscript + <'Finish', message_inp> + message_out_header_fields
          K_Transcript_HMAC=<VCATrancript, h(certR), messageTranscript_RespHMAC>
          respVerifyData= hmac(h(K_Transcript_HMAC), resp_finished_key)
          message_out= <'Finish_Rsp', version, respVerifyData>
          TH2= messageTranscript + <'Finish', message_inp> + <'Finish_Rsp', message_out>
          master_secret=hmac(hkdf('cert', handshake_secret, version, 'derived'), '0_filled')
          resp_master_secret=hkdf('cert', master_secret, TH2, 'resp_app_data')
          init_master_secret=hkdf('cert', master_secret, TH2, 'init_app_data')
          encrypt_key=hkdf('appdata', resp_master_secret, version, 'key')
          decrypt_key=hkdf('appdata', init_master_secret, version, 'key')
      in
      [  KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, somedigestI, version, VCATrancript, <'Finish','NULL'>+ <'Finish_Rsp', 'NULL'>+messageTranscript, init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'AFTER_KE',use_psk)
       , !Cert(~oidR, pk(~ltkR), certR)
       , In(message_inp)
       , Fr(~kuid)
       ]
    --[ Version(~tidR, version),
        CurrentThreadR(~tidR, ~oidI, ~oidR),
        RespFinish(~sid, ~tidR, ~oidI, ~oidR),
        SessionId(~tidR, ~sid, bindSid),
        KETranscriptR(<'Finish','NULL'>+ <'Finish_Rsp', 'NULL'>+messageTranscript),
        SesssionMajorSecretResp(~sid, ~tidR, ~oidI, ~oidR, ~ltkR, handshake_secret),
        Running(~sid, ~tidR, pk(~ltkR), handshake_secret, TH2, 'Resp'),
        KeyUpdate(~tidR, ~sid, ~kuid),
        Eq(init_finished_key, in_finished_key),
        Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
        Eq(use_psk, 'FALSE')
    ]->
      [ !AppDataKey(~kuid, ~tidR, ~sid, ~oidI, ~oidR, bindSid, version, resp_master_secret, init_master_secret, encrypt_key, decrypt_key, 'Resp')
      , Out(message_out) ]
-/

def rule_R_Finish_Response : Rule where
  name := "R_Finish_Response"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩], .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"certR", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"RespFinish", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"SesssionMajorSecretResp", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"ltkR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"Running", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "Resp")]⟩,
     ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"init_finished_key", .msg⟩, .var ⟨"in_finished_key", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]]]], .var ⟨"K2_Transcript_HMAC", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"use_psk", .msg⟩, .const (.pub "FALSE")]⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Resp")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_Finish_ProcessAndVerify[color=43AA8B]:
      let
        message_in =<'Finish_Rsp', version, hmac(h(K1_Transcript_HMAC), in_finished_key)>
        message_in_header_fields=<'Finish_Rsp', version, 'NULL'>
        transcript_temp= messageTranscript + message_in_header_fields
        K2_Transcript_HMAC=<VCATranscript, digest, transcript_temp>
        TH2= messageTranscript + <'Finish_Rsp', message_in>
        master_secret=hmac(hkdf('cert', handshake_secret, version, 'derived'), '0_filled')
        resp_master_secret=hkdf('cert', master_secret, TH2, 'resp_app_data')
        init_master_secret=hkdf('cert', master_secret, TH2, 'init_app_data')
        decrypt_key=hkdf('appdata', resp_master_secret, version, 'key')
        encrypt_key=hkdf('appdata', init_master_secret, version, 'key')
      in
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATranscript, <'Finish_Rsp', 'NULL'>+ messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'PROCESS_FINISH_REQUEST',use_psk)
      , !Cert(~oidI, pk(~ltkI), certI)
      , In(message_in)
      , Fr(~kuid)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         ReceiveFinish(~sid, ~tid, ~oidI, ~oidR),
         KETranscriptI(<'Finish_Rsp', 'NULL'>+messageTranscript),
         SesssionMajorSecretInit(~sid, ~tid, ~oidI, ~oidR, somepkR, handshake_secret),
         Commit(~sid, ~tid, pk(~ltkI), somepkR, handshake_secret, TH2, 'Init'),
         KeyUpdate(~tid, ~sid, ~kuid),
         Eq(in_finished_key, resp_finished_key),
         Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digest)
         ]->
      [
       !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, init_master_secret, resp_master_secret, encrypt_key, decrypt_key, 'Init')
       ]
-/

def rule_I_Finish_ProcessAndVerify : Rule where
  name := "I_Finish_ProcessAndVerify"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .var ⟨"messageTranscript", .msg⟩], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "PROCESS_FINISH_REQUEST"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"certI", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"ReceiveFinish", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"SesssionMajorSecretInit", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"Commit", false, 7⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "Init")]⟩,
     ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"in_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"K1_Transcript_HMAC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Init")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_FinishMutualAuth_Request[color=43AA8B]:
      let
        message_in= <'Encap_Ack', version>
        finish_header_fields=<'Finish', version, 'NULL'>
        init_messageTranscript= <'Finish_Rsp', 'NULL'>+<'Finish',finish_header_fields>+ messageTranscript
        K2_Transcript_sign=<VCATranscript, digest, init_messageTranscript, h(certI)>
        init_signature= sign(h(K2_Transcript_sign), ~ltkI)
        K2_Transcript_HMAC=<VCATranscript, digest, init_messageTranscript, h(certI), init_signature>
        initVerifyData= hmac(h(K2_Transcript_HMAC), init_finished_key)
        message_out=<'Finish', version, init_signature, initVerifyData>
        new_messageTranscript=messageTranscript + <'Finish', message_out>+ <'Finish_Rsp', 'NULL'>
      in
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATranscript,<'Finish_Rsp', 'NULL'>+<'Finish','NULL'>+ messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'READY_MUTAUTH',use_psk)
      , !Cert(~oidI, pk(~ltkI), certI)
      , In(message_in)]
    --[ Version(~tid, version),
        CurrentThreadI(~tid, ~oidI, ~oidR),
        SessionId(~tid, ~sid, bindSid),
        ReceivedACK(~sid, ~tid, ~oidI, ~oidR),
        StartFinishKEMutualAuth(~sid, ~tid, ~oidI, ~oidR),
        KETranscriptI(<'Finish_Rsp', 'NULL'>+<'Finish','NULL'>+messageTranscript),
        RunningMutAuth(~sid, ~tid, pk(~ltkI), somepkR, handshake_secret, new_messageTranscript,'Init'),
        RunningMutAuthAll(~sid, ~tid, handshake_secret, new_messageTranscript,'Init'),
        ReqRequestPSKFinishPK(~sid, ~tid, ~oidI, ~oidR, handshake_secret),
        IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digest),
        Eq(use_psk, 'FALSE')
         ]->
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATranscript,new_messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'PROCESS_FINISH_REQUEST_AUTH',use_psk)
      , Out(message_out)
       ]
-/

def rule_I_FinishMutualAuth_Request : Rule where
  name := "I_FinishMutualAuth_Request"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "READY_MUTAUTH"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"certI", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Encap_Ack"), .var ⟨"version", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"ReceivedACK", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"StartFinishKEMutualAuth", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"RunningMutAuth", false, 7⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩]]]]], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩], .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩]]]]], .var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .const (.pub "Init")]⟩,
     ⟨⟨"RunningMutAuthAll", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩]]]]], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩], .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩]]]]], .var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .const (.pub "Init")]⟩,
     ⟨⟨"ReqRequestPSKFinishPK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"use_psk", .msg⟩, .const (.pub "FALSE")]⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩]]]]], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩], .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩]]]]], .var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "PROCESS_FINISH_REQUEST_AUTH"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩]]]]], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩], .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digest", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩]]]]], .var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_FinishMutualAuth_Response[color=43AA8B]:
      let
          message_inp=<'Finish', version,  sign(h(K2_Transcript_sign),~ltkI), hmac(h(K2_Transcript_HMAC), in_finished_key)>
          init_signature=  sign(h(K2_Transcript_sign),~ltkI)
          finish_header_fields=<'Finish', version, 'NULL'>
          init_messageTranscript= <'Finish_Rsp', 'NULL'>+ <'Finish',finish_header_fields>+messageTranscript
          K1_Transcript_sign=<VCATrancript, h(certR), init_messageTranscript, digest_init>
          K1_Transcript_HMAC=<VCATrancript, h(certR), init_messageTranscript, digest_init, init_signature>
          messageTranscript_RespHMAC=messageTranscript + <'Finish', message_inp> + <'Finish_Rsp', <'Finish_Rsp', version, 'NULL'>>
          K_Transcript_HMAC=<VCATrancript, h(certR), messageTranscript_RespHMAC, digest_init>
          respVerifyData= hmac(h(K_Transcript_HMAC), resp_finished_key)
          message_out= <'Finish_Rsp', version, respVerifyData>
          TH2= messageTranscript + <'Finish', message_inp> + <'Finish_Rsp', message_out>
          master_secret=hmac(hkdf('cert', handshake_secret, version, 'derived'), '0_filled')
          resp_master_secret=hkdf('cert', master_secret, TH2, 'resp_app_data')
          init_master_secret=hkdf('cert', master_secret, TH2, 'init_app_data')
          encrypt_key=hkdf('appdata', resp_master_secret, version, 'key')
          decrypt_key=hkdf('appdata', init_master_secret, version, 'key')
          commit_transcript=messageTranscript + <'Finish', message_inp> + <'Finish_Rsp', 'NULL'>
      in
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, digest_init, version, VCATrancript,<'Finish_Rsp', 'NULL'>+ <'Finish','NULL'>+messageTranscript, init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'READY_MUTAUTH',use_psk)
      , !Cert(~oidR, pk(~ltkR), certR)
      , In(message_inp)
      , Fr(~kuid) ]
    --[ Version(~tidR, version),
        CurrentThreadR(~tidR, ~oidI, ~oidR),
        SessionId(~tidR, ~sid, bindSid),
        StartAppData(~sid, bindSid),
        RespFinishMutualAuth1(~sid, ~tidR, ~oidI, ~oidR),
        KETranscriptR(<'Finish_Rsp', 'NULL'>+ <'Finish','NULL'>+messageTranscript),
        SesssionMajorSecretResp(~sid, ~tidR, ~oidI, ~oidR, ~ltkR, handshake_secret),
        SesssionMajorSecretRespAuth(~sid, ~tidR, ~oidI, ~oidR, somepkI, handshake_secret),
        RunningMutAuth(~sid, ~tidR, pk(~ltkR), somepkI, handshake_secret, TH2, 'Resp'),
        CommitMutAuth(~sid, ~tidR, pk(~ltkR), somepkI, handshake_secret, commit_transcript, 'Resp'),
        RunningMutAuthAll(~sid, ~tidR, handshake_secret, TH2, 'Resp'),
        CommitMutAuthAll(~sid, ~tidR, handshake_secret, commit_transcript, 'Resp'),
        KeyUpdate(~tidR, ~sid, ~kuid),
        Eq(verify(init_signature,h(K2_Transcript_sign),somepkI),true),
        Eq(init_finished_key, in_finished_key),
        Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
        Eq(K1_Transcript_sign,K2_Transcript_sign),
        RespAcceptPSKFinishPK(~sid, ~tidR, ~oidI, ~oidR, handshake_secret),
        Eq(use_psk, 'FALSE')
    ]->
      [
       !AppDataKey(~kuid, ~tidR, ~sid, ~oidI, ~oidR, bindSid, version, resp_master_secret, init_master_secret, encrypt_key, decrypt_key, 'Resp')
      , Out(message_out) ]
-/

def rule_R_FinishMutualAuth_Response : Rule where
  name := "R_FinishMutualAuth_Response"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digest_init", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩], .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "READY_MUTAUTH"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"certR", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"StartAppData", false, 2⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"RespFinishMutualAuth1", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"SesssionMajorSecretResp", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"ltkR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"SesssionMajorSecretRespAuth", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"RunningMutAuth", false, 7⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"somepkI", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"digest_init", .msg⟩]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "Resp")]⟩,
     ⟨⟨"CommitMutAuth", false, 7⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"somepkI", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .const (.pub "Resp")]⟩,
     ⟨⟨"RunningMutAuthAll", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"digest_init", .msg⟩]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "Resp")]⟩,
     ⟨⟨"CommitMutAuthAll", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .const (.pub "Resp")]⟩,
     ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"somepkI", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"init_finished_key", .msg⟩, .var ⟨"in_finished_key", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"digest_init", .msg⟩, .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩]]]]], .var ⟨"K2_Transcript_HMAC", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .var ⟨"digest_init", .msg⟩]]], .var ⟨"K2_Transcript_sign", .msg⟩]⟩,
     ⟨⟨"RespAcceptPSKFinishPK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"use_psk", .msg⟩, .const (.pub "FALSE")]⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"digest_init", .msg⟩]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"digest_init", .msg⟩]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"digest_init", .msg⟩]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"digest_init", .msg⟩]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Resp")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"certR", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"digest_init", .msg⟩]]]], .var ⟨"resp_finished_key", .msg⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_FinishMutualAuth_ProcessAndVerify[color=43AA8B]:
      let
        message_in =<'Finish_Rsp', version, hmac(h(K1_Transcript_HMAC), in_finished_key)>
        messageTranscript_RespHMAC=messageTranscript + <'Finish_Rsp', <'Finish_Rsp', version, 'NULL'>>
        K2_Transcript_HMAC=<VCATranscript, digestR, messageTranscript_RespHMAC, h(certI)>
        TH2= messageTranscript + <'Finish_Rsp', message_in>
        master_secret=hmac(hkdf('cert', handshake_secret, version, 'derived'), '0_filled')
        resp_master_secret=hkdf('cert', master_secret, TH2, 'resp_app_data')
        init_master_secret=hkdf('cert', master_secret, TH2, 'init_app_data')
        decrypt_key=hkdf('appdata', resp_master_secret, version, 'key')
        encrypt_key=hkdf('appdata', init_master_secret, version, 'key')
      in
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digestR, version, VCATranscript,<'Finish_Rsp', 'NULL'>+messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'PROCESS_FINISH_REQUEST_AUTH',use_psk)
      , !Cert(~oidI, pk(~ltkI), certI)
      , In(message_in)
      , Fr(~kuid)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         InitFinishMutualAuth(~sid, ~tid, ~oidI, ~oidR),
         SesssionMajorSecretInit(~sid, ~tid, ~oidI, ~oidR, somepkR, handshake_secret),
         CommitMutAuth(~sid, ~tid, pk(~ltkI), somepkR, handshake_secret, TH2, 'Init'),
         CommitMutAuthAll(~sid, ~tid, handshake_secret, TH2, 'Init'),
         KeyUpdate(~tid, ~sid, ~kuid),
         Eq(in_finished_key, resp_finished_key),
         Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digestR)
         ]->
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, init_master_secret, resp_master_secret, encrypt_key, decrypt_key, 'Init')
       ]
-/

def rule_I_FinishMutualAuth_ProcessAndVerify : Rule where
  name := "I_FinishMutualAuth_ProcessAndVerify"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .var ⟨"messageTranscript", .msg⟩], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "PROCESS_FINISH_REQUEST_AUTH"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Cert", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"certI", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"InitFinishMutualAuth", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SesssionMajorSecretInit", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"CommitMutAuth", false, 7⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"somepkR", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "Init")]⟩,
     ⟨⟨"CommitMutAuthAll", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "Init")]⟩,
     ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"in_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"K1_Transcript_HMAC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"digestR", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.var ⟨"certI", .msg⟩]]]]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Init")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_PSK_Request[color=43AA8B]:
      let
        message=<'Get_PSK_Exchange', version, ~initSessionId, ~initNonce>
        new_messageTranscript = <'Get_PSK_Exchange',message> + messageTranscript
      in
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, pkR, digestR, version, VCATrancriptI, <'Get_PSK_Exchange', gke> + messageTranscript,'NULL', 'NULL', 'NULL','NULL', 'NULL', 'NULL', 'NULL', 'START_KE',use_psk)
      , Fr(~initNonce)
      , Fr(~initSessionId)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         StartKeyExchange(~sid, ~tid, ~oidI, ~oidR, ~initSessionId),
         KETranscriptI( <'Get_PSK_Exchange', gke> + messageTranscript),
         IStoredCert( ~tid, ~oidI, ~oidR, pkR, digestR),
         PSKMode()
        ]->
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, pkR, digestR, version, VCATrancriptI, new_messageTranscript, 'NULL', ~initSessionId,'NULL', 'NULL', 'NULL', 'NULL', 'NULL', 'WAIT_KEY_RESP','TRUE')
      , Out(message)
       ]
-/

def rule_I_PSK_Request : Rule where
  name := "I_PSK_Request"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"initNonce", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"initSessionId", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"StartKeyExchange", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"initSessionId", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .var ⟨"digestR", .msg⟩]⟩,
     ⟨⟨"PSKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .var ⟨"initNonce", .fresh⟩]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .var ⟨"initSessionId", .fresh⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "WAIT_KEY_RESP"), .const (.pub "TRUE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .var ⟨"initNonce", .fresh⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_PSK_Response_WithoutNonce[color=43AA8B]:
      let
          bindSid= sid(initSessionId,~respSessionId)
          message_inp=<'Get_PSK_Exchange', version, initSessionId, initNonce>
          message_toHMAC= <'PSK_Exchange_Resp', version, ~respSessionId, 'NULL', 'NULL'>
          messageTranscript_forHMAC = <'Get_PSK_Exchange', message_inp>
                                    + <'PSK_Exchange_Resp', message_toHMAC>
                                    + messageTranscript
          K1_Transcript_HMAC=<VCATrancript, messageTranscript_forHMAC>
          TH1= h(K1_Transcript_HMAC)
          handshake_secret=hmac(~key, 'salt_o')
          resp_handshake_secret=hkdf('pre_psk',handshake_secret, TH1, 'resp_hs_data')
          resp_finished_key= hkdf('pre_psk',resp_handshake_secret, version, 'finished')
          respVerifyData= hmac(h(K1_Transcript_HMAC), resp_finished_key)
          message_out= <'PSK_Exchange_Resp', version, ~respSessionId, 'NULL', respVerifyData>
          TH2 = <'Get_PSK_Exchange', message_inp> + <'PSK_Exchange_Resp', message_out> + messageTranscript
          master_secret=hmac(hkdf('pre_psk',handshake_secret, version, 'derived'), '0_filled')
          resp_master_secret=hkdf('pre_psk',master_secret, TH2, 'resp_app_data')
          init_master_secret=hkdf('pre_psk',master_secret, TH2, 'init_app_data')
          decrypt_key=hkdf('appdata',resp_master_secret, version, 'key')
          encrypt_key=hkdf('appdata',init_master_secret, version, 'key')
          cipher_out=senc(message_out, resp_master_secret)
          new_messageTranscript=  <'Get_PSK_Exchange', message_inp>
                            + <'PSK_Exchange_Resp', message_out>
                            + messageTranscript
      in
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, somedigestI, version, VCATrancript,<'Get_PSK_Exchange', gke> + <'PSK_Exchange_Resp', ker> + messageTranscript, 'NULL', 'NULL', 'NULL', 'NULL', 'NULL', 'START_KE',use_psk)
      , !PSK(~oidI,~oidR,~key)
      , Fr(~kuid)
      , Fr(~respSessionId)
      , In(message_inp) ]
    --[ Version(~tidR, version),
        CurrentThreadR(~tidR, ~oidI, ~oidR),
        SendKEResponse2(~sid, ~tidR, ~oidI, ~oidR, ~respSessionId),
        SessionId(~tidR,~sid, sid(initSessionId,~respSessionId)),
        KETranscriptR(<'Get_PSK_Exchange', gke> + <'PSK_Exchange_Resp', ker> + messageTranscript),
        PSKMode()
    ]->
      [ !AppDataKey(~kuid, ~tidR, ~sid, ~oidI, ~oidR, bindSid, version, resp_master_secret, init_master_secret, encrypt_key, decrypt_key, 'Resp')
       , Out(cipher_out) ]
-/

def rule_R_PSK_Response_WithoutNonce : Rule where
  name := "R_PSK_Response_WithoutNonce"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"PSK", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"key", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"respSessionId", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SendKEResponse2", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"respSessionId", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"respSessionId", .fresh⟩]]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"PSKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"respSessionId", .fresh⟩], .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "init_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "resp_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Resp")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "resp_app_data")]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_PSK_ProcessAndVerify[color=43AA8B]:
      let
        message_in =<'PSK_Exchange_Resp', version, respSessionId, 'NULL', hmac(h(K1_Transcript_HMAC), in_finished_key)>
        cipher_in=senc(message_in, resp_master_secret)
        message_toHMAC= <'PSK_Exchange_Resp', version, respSessionId, 'NULL', 'NULL'>
        messageTranscript_forHMAC = messageTranscript+ <'PSK_Exchange_Resp', message_toHMAC>+ <'PSK_Finish','NULL'>
        K2_Transcript_HMAC=<VCATrancriptI, messageTranscript_forHMAC>
        TH1= h(K2_Transcript_HMAC)
        handshake_secret=hmac(~key, 'salt_o')
        resp_handshake_secret=hkdf('pre_psk',handshake_secret, TH1, 'resp_hs_data')
        init_handshake_secret=hkdf('pre_psk',handshake_secret, TH1, 'init_hs_data')
        resp_finished_key= hkdf('pre_psk',resp_handshake_secret, version, 'finished')
        init_finished_key= hkdf('pre_psk',init_handshake_secret, version, 'finished')
        bindSid= sid(~initSessionId,respSessionId)
        TH2 = <'PSK_Finish','NULL'>+  <'PSK_Exchange_Resp', message_in> + messageTranscript
        master_secret=hmac(hkdf('pre_psk',handshake_secret, version, 'derived'), '0_filled')
        resp_master_secret=hkdf('pre_psk',master_secret, TH2, 'resp_app_data')
        init_master_secret=hkdf('pre_psk',master_secret, TH2, 'init_app_data')
        decrypt_key=hkdf('appdata',resp_master_secret, version, 'key')
        encrypt_key=hkdf('appdata',init_master_secret, version, 'key')
      in
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATrancriptI,  <'PSK_Exchange_Resp',rsp>+ <'PSK_Finish','NULL'>+ messageTranscript, 'NULL', ~initSessionId,'NULL', 'NULL', 'NULL', 'NULL', 'NULL', 'WAIT_KEY_RESP',use_psk)
       , !PSK(~oidI,~oidR,~key)
       , Fr(~kuid)
       , In(cipher_in)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         ReceiveKeyExchange2(~sid,~tid, ~oidI, ~oidR),
         KETranscriptI( <'PSK_Exchange_Resp',rsp>+ <'PSK_Finish','NULL'>+messageTranscript),
         Eq(in_finished_key, resp_finished_key),
         Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digest),
         PSKMode()
         ]->
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, init_master_secret, resp_master_secret, encrypt_key, decrypt_key, 'Init')
         ]
-/

def rule_I_PSK_ProcessAndVerify : Rule where
  name := "I_PSK_ProcessAndVerify"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"rsp", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .var ⟨"initSessionId", .fresh⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "WAIT_KEY_RESP"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"PSK", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"key", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .var ⟨"resp_master_secret", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .var ⟨"respSessionId", .msg⟩]]⟩,
     ⟨⟨"ReceiveKeyExchange2", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"rsp", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"in_finished_key", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"K1_Transcript_HMAC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]]]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩,
     ⟨⟨"PSKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .var ⟨"respSessionId", .msg⟩], .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "init_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "resp_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Init")]⟩] : List Fact)

/-- Tamarin rule:
  rule R_PSK_Response_withNonce[color=43AA8B]:
      let
          bindSid= sid(initSessionId,~respSessionId)
          message_inp=<'Get_PSK_Exchange', version, initSessionId, initNonce>
          message_toHMAC= <'PSK_Exchange_Resp', version, ~respSessionId, ~respNonce, 'NULL'>
          messageTranscript_forHMAC = <'Get_PSK_Exchange', message_inp>
                                    + <'PSK_Exchange_Resp', message_toHMAC>
                                    + messageTranscript
          K1_Transcript_HMAC=<VCATrancript, messageTranscript_forHMAC>
          TH1= h(K1_Transcript_HMAC)
          handshake_secret=hmac(~key, 'salt_o')
          resp_handshake_secret=hkdf('pre_psk',handshake_secret, TH1, 'resp_hs_data')
          init_handshake_secret=hkdf('pre_psk',handshake_secret, TH1, 'init_hs_data')
          resp_finished_key= hkdf('pre_psk',resp_handshake_secret, version, 'finished')
          init_finished_key= hkdf('pre_psk',init_handshake_secret, version, 'finished')
          respVerifyData= hmac(h(K1_Transcript_HMAC), resp_finished_key)
          message_out= <'PSK_Exchange_Resp', version, ~respSessionId, ~respNonce, respVerifyData>
          cipher_out= senc(message_out, resp_handshake_secret)
          new_messageTranscript=  <'Get_PSK_Exchange', message_inp>
                            + <'PSK_Exchange_Resp', message_out>
                            + messageTranscript
      in
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, somedigestI, version, VCATrancript,<'Get_PSK_Exchange', gke> + <'PSK_Exchange_Resp', ker> + messageTranscript, 'NULL', 'NULL', 'NULL', 'NULL', 'NULL', 'START_KE',use_psk)
      , !PSK(~oidI,~oidR,~key),
        Fr(~respNonce),
        Fr(~respSessionId),
        In(message_inp) ]
    --[ Version(~tidR, version),
        CurrentThreadR(~tidR, ~oidI, ~oidR),
        SendKEResponse(~sid, ~tidR, ~oidI, ~oidR, ~respSessionId),
        SessionId(~tidR,~sid, sid(initSessionId,~respSessionId)),
        KETranscriptR(<'Get_PSK_Exchange', gke> + <'PSK_Exchange_Resp', ker> + messageTranscript),
        PSKMode()
    ]->
      [  KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, somedigestI, version, VCATrancript, new_messageTranscript, init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'AFTER_KE','TRUE')
       , Out(cipher_out) ]
-/

def rule_R_PSK_Response_withNonce : Rule where
  name := "R_PSK_Response_withNonce"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"PSK", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"key", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"respNonce", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"respSessionId", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SendKEResponse", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"respSessionId", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"respSessionId", .fresh⟩]]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"PSKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "init_hs_data")], .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "init_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"respSessionId", .fresh⟩], .const (.pub "AFTER_KE"), .const (.pub "TRUE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"initNonce", .msg⟩]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .const (.pub "NULL")]]]]]], .var ⟨"messageTranscript", .msg⟩]]], .const (.pub "resp_hs_data")]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_PSK_ProcessAndVerify_withNonce[color=43AA8B]:
      let
        message_in =<'PSK_Exchange_Resp', version, respSessionId, respNonce, hmac(h(K1_Transcript_HMAC), in_finished_key)>
        cipher_in= senc(message_in, resp_handshake_secret)
        message_toHMAC= <'PSK_Exchange_Resp', version, respSessionId, respNonce, 'NULL'>
        messageTranscript_forHMAC = messageTranscript+ <'PSK_Exchange_Resp', message_toHMAC>+ <'PSK_Finish','NULL'>
        K2_Transcript_HMAC=<VCATrancriptI, messageTranscript_forHMAC>
        TH1= h(K2_Transcript_HMAC)
        handshake_secret=hmac(~key, 'salt_o')
        resp_handshake_secret=hkdf('pre_psk',handshake_secret, TH1, 'resp_hs_data')
        init_handshake_secret=hkdf('pre_psk',handshake_secret, TH1, 'init_hs_data')
        resp_finished_key= hkdf('pre_psk',resp_handshake_secret, version, 'finished')
        init_finished_key= hkdf('pre_psk',init_handshake_secret, version, 'finished')
        bindSid= sid(~initSessionId,respSessionId)
        new_messageTranscript= messageTranscript+ <'PSK_Exchange_Resp', message_in>+ <'PSK_Finish','NULL'>
      in
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATrancriptI,  <'PSK_Exchange_Resp',rsp>+ <'PSK_Finish','NULL'>+ messageTranscript, 'NULL', ~initSessionId,'NULL','NULL', 'NULL', 'NULL', 'NULL', 'WAIT_KEY_RESP',use_psk)
       , !PSK(~oidI,~oidR,~key)
      , In(cipher_in)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         ReceiveKeyExchange(~sid,~tid, ~oidI, ~oidR),
         KETranscriptI( <'PSK_Exchange_Resp',rsp>+ <'PSK_Finish','NULL'>+messageTranscript),
         Eq(in_finished_key, resp_finished_key),
         Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
         Neq(respNonce,  'NULL'),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digest),
         PSKMode()
         ]->
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATrancriptI,  new_messageTranscript, 'NULL', ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'AFTER_KE',use_psk)
         ]
-/

def rule_I_PSK_ProcessAndVerify_withNonce : Rule where
  name := "I_PSK_ProcessAndVerify_withNonce"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"rsp", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .var ⟨"initSessionId", .fresh⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "WAIT_KEY_RESP"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"PSK", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"key", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .var ⟨"resp_handshake_secret", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .var ⟨"respSessionId", .msg⟩]]⟩,
     ⟨⟨"ReceiveKeyExchange", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"rsp", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"in_finished_key", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .const (.pub "NULL")]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"K1_Transcript_HMAC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .const (.pub "NULL")]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]]]]⟩,
     ⟨⟨"Neq", false, 2⟩, [.var ⟨"respNonce", .msg⟩, .const (.pub "NULL")]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩,
     ⟨⟨"PSKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]], .const (.pub "NULL"), .var ⟨"initSessionId", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .const (.pub "NULL")]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]]]], .const (.pub "init_hs_data")], .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .const (.pub "NULL")]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]]]], .const (.pub "init_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.var ⟨"key", .fresh⟩, .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .const (.pub "NULL")]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .var ⟨"respSessionId", .msg⟩], .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule I_PSK_Finish[color=43AA8B]:
      let
        messageTranscript = <'Get_PSK_Exchange', gke> + <'PSK_Exchange_Resp', ker> + messageTranscript_empty
        init_messageTranscript= messageTranscript+ <'PSK_Finish',<'PSK_Finish', version, 'NULL'>>
        Init_Transcript_HMAC=<VCATrancriptI, init_messageTranscript>
        initVerifyData= hmac(h(Init_Transcript_HMAC), init_finished_key)
        message_out=<'PSK_Finish', version, initVerifyData>
        cipher_out=senc(<'PSK_Finish', version, initVerifyData>, init_handshake_secret)
        new_messageTranscript= messageTranscript+ <'PSK_Finish',message_out>
      in
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATrancriptI,  <'Get_PSK_Exchange', gke> + <'PSK_Exchange_Resp', ker>+ <'PSK_Finish',f>+ messageTranscript_empty, someprivKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'AFTER_KE',use_psk)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         StartFinishKEMutualAuth(~sid, ~tid, ~oidI, ~oidR),
         KETranscriptI( <'PSK_Finish','NULL'>+messageTranscript),
         RunningMutAuthPSK(~sid, ~tid, handshake_secret, new_messageTranscript, 'Init'),
         RunningMutAuthAll(~sid, ~tid, handshake_secret, new_messageTranscript, 'Init'),
         ReqRequestPSKFinish(~sid, ~tid, ~oidI, ~oidR, handshake_secret),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digest),
         Eq(use_psk, 'TRUE'),
         PSKMode()
         ]->
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATrancriptI,  new_messageTranscript, someprivKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'FINISH_PSK',use_psk)
        , Out(cipher_out)
         ]
-/

def rule_I_PSK_Finish : Rule where
  name := "I_PSK_Finish"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .var ⟨"f", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .var ⟨"someprivKey", .msg⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"StartFinishKEMutualAuth", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩]]]⟩,
     ⟨⟨"RunningMutAuthPSK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]], .const (.pub "Init")]⟩,
     ⟨⟨"RunningMutAuthAll", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]], .const (.pub "Init")]⟩,
     ⟨⟨"ReqRequestPSKFinish", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"use_psk", .msg⟩, .const (.pub "TRUE")]⟩,
     ⟨⟨"PSKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]], .var ⟨"someprivKey", .msg⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "FINISH_PSK"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]]]], .var ⟨"init_finished_key", .msg⟩]]], .var ⟨"init_handshake_secret", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_FinishPSK_Response[color=43AA8B]:
      let
          messageTranscript = <'Get_PSK_Exchange', gke> + <'PSK_Exchange_Resp', ker> + messageTranscript_empty
          message_inp=<'PSK_Finish', version, hmac(h(K2_Transcript_HMAC), in_finished_key)>
          cipher_inp=senc(<'PSK_Finish', version, hmac(h(K2_Transcript_HMAC), in_finished_key)>, init_handshake_secret)
          finish_header_fields=<'PSK_Finish', version, 'NULL'>
          init_messageTranscript=  <'PSK_Finish',finish_header_fields>+<'PSK_Finish_Rsp', 'NULL'>+messageTranscript
          K1_Transcript_HMAC=<VCATrancript, init_messageTranscript>
          message_out=<'Finish_Resp', version>
          TH2= messageTranscript + <'PSK_Finish', message_inp> + <'PSK_Finish_Rsp', message_out>
          master_secret=hmac(hkdf('pre_psk',handshake_secret, version, 'derived'), '0_filled')
          resp_master_secret=hkdf('pre_psk',master_secret, TH2, 'resp_app_data')
          init_master_secret=hkdf('pre_psk',master_secret, TH2, 'init_app_data')
          encrypt_key=hkdf('appdata',resp_master_secret, version, 'key')
          decrypt_key=hkdf('appdata',init_master_secret, version, 'key')
          cipher_out=senc(<'Finish_Resp', version>, resp_master_secret)
          commit_transcript=messageTranscript + <'PSK_Finish', message_inp> + <'PSK_Finish_Rsp', 'NULL'>
      in
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, digest_init, version, VCATrancript,  <'Get_PSK_Exchange', gke> + <'PSK_Exchange_Resp', ker>+<'PSK_Finish','NULL'>+<'PSK_Finish_Rsp', 'NULL'>+messageTranscript_empty, init_handshake_secret, handshake_secret, resp_finished_key, init_finished_key, bindSid, 'AFTER_KE',use_psk)
      , !PSK(~oidI,~oidR,~key)
      , In(cipher_inp)
      , Fr(~kuid) ]
    --[ Version(~tidR, version),
        CurrentThreadR(~tidR, ~oidI, ~oidR),
        SessionId(~tidR, ~sid, bindSid),
        StartAppData(~sid, bindSid),
        RespFinishMutualAuth1(~sid, ~tidR, ~oidI, ~oidR),
        KETranscriptR(<'PSK_Finish','NULL'>+<'PSK_Finish_Rsp', 'NULL'>+messageTranscript),
        RunningMutAuthPSK(~sid, ~tidR, handshake_secret, TH2, 'Resp'),
        CommitMutAuthPSK(~sid, ~tidR, handshake_secret, commit_transcript, 'Resp'),
        RunningMutAuthAll(~sid, ~tidR, handshake_secret, TH2, 'Resp'),
        CommitMutAuthAll(~sid, ~tidR, handshake_secret, commit_transcript, 'Resp'),
        SesssionMajorSecretRespPSK(~sid, ~tidR, ~oidI, ~oidR, handshake_secret),
        Eq(init_finished_key, in_finished_key),
        Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
        Eq(use_psk, 'TRUE'),
        RespAcceptPSKFinish(~sid, ~tidR, ~oidI, ~oidR, handshake_secret),
        PSKMode()
    ]->
      [  !AppDataKey(~kuid, ~tidR, ~sid, ~oidI, ~oidR, bindSid, version, resp_master_secret, init_master_secret, encrypt_key, decrypt_key, 'Resp')
      , Out(cipher_out) ]
-/

def rule_R_FinishPSK_Response : Rule where
  name := "R_FinishPSK_Response"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"digest_init", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")]], .var ⟨"messageTranscript_empty", .msg⟩], .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"PSK", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"key", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]], .var ⟨"init_handshake_secret", .msg⟩]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"StartAppData", false, 2⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"RespFinishMutualAuth1", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩]]]⟩,
     ⟨⟨"RunningMutAuthPSK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Resp"), .var ⟨"version", .msg⟩]]], .const (.pub "Resp")]⟩,
     ⟨⟨"CommitMutAuthPSK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")]], .const (.pub "Resp")]⟩,
     ⟨⟨"RunningMutAuthAll", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Resp"), .var ⟨"version", .msg⟩]]], .const (.pub "Resp")]⟩,
     ⟨⟨"CommitMutAuthAll", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")]], .const (.pub "Resp")]⟩,
     ⟨⟨"SesssionMajorSecretRespPSK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"init_finished_key", .msg⟩, .var ⟨"in_finished_key", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩]]], .var ⟨"K2_Transcript_HMAC", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"use_psk", .msg⟩, .const (.pub "TRUE")]⟩,
     ⟨⟨"RespAcceptPSKFinish", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"PSKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Resp"), .var ⟨"version", .msg⟩]]], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Resp"), .var ⟨"version", .msg⟩]]], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Resp"), .var ⟨"version", .msg⟩]]], .const (.pub "resp_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Resp"), .var ⟨"version", .msg⟩]]], .const (.pub "init_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Resp")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Resp"), .var ⟨"version", .msg⟩], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_PSK_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript_empty", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Resp"), .var ⟨"version", .msg⟩]]], .const (.pub "resp_app_data")]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_FinishMutualAuth_ProcessAndVerifyPSK[color=43AA8B]:
      let
        message_in=<'PSK_Finish_Rsp', version>
        TH2= messageTranscript + <'PSK_Finish_Rsp', message_in>
        master_secret=hmac(hkdf('pre_psk',handshake_secret, version, 'derived'), '0_filled')
        resp_master_secret=hkdf('pre_psk',master_secret, TH2, 'resp_app_data')
        init_master_secret=hkdf('pre_psk',master_secret, TH2, 'init_app_data')
        decrypt_key=hkdf('appdata',resp_master_secret, version, 'key')
        encrypt_key=hkdf('appdata',init_master_secret, version, 'key')
        cipher_in=senc(<'PSK_Finish_Rsp', version>, resp_master_secret)
      in
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digestR, version, VCATranscript,<'PSK_Finish_Rsp', 'NULL'>+messageTranscript, someprivkey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'FINISH_PSK',use_psk)
      , !PSK(~oidI,~oidR,~key)
      , Fr(~kuid)
      , In(cipher_in)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         InitFinishMutualAuth(~sid, ~tid, ~oidI, ~oidR),
         KETranscriptI(<'PSK_Finish_Rsp', 'NULL'>+messageTranscript),
         SesssionMajorSecretInitPSK(~sid, ~tid, ~oidI, ~oidR, handshake_secret),
         CommitMutAuthPSK(~sid, ~tid, handshake_secret, TH2, 'Init'),
         CommitMutAuthAll(~sid, ~tid, handshake_secret, TH2, 'Init'),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digestR),
         PSKMode()
         ]->
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, init_master_secret, resp_master_secret, encrypt_key, decrypt_key, 'Init')
       ]
-/

def rule_I_FinishMutualAuth_ProcessAndVerifyPSK : Rule where
  name := "I_FinishMutualAuth_ProcessAndVerifyPSK"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")], .var ⟨"messageTranscript", .msg⟩], .var ⟨"someprivkey", .msg⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "FINISH_PSK"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"PSK", true, 3⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"key", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .var ⟨"version", .msg⟩], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .var ⟨"version", .msg⟩]]], .const (.pub "resp_app_data")]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"InitFinishMutualAuth", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .const (.pub "NULL")], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"SesssionMajorSecretInitPSK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"CommitMutAuthPSK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .var ⟨"version", .msg⟩]]], .const (.pub "Init")]⟩,
     ⟨⟨"CommitMutAuthAll", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .var ⟨"version", .msg⟩]]], .const (.pub "Init")]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digestR", .msg⟩]⟩,
     ⟨⟨"PSKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .var ⟨"version", .msg⟩]]], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .var ⟨"version", .msg⟩]]], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .var ⟨"version", .msg⟩]]], .const (.pub "init_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_psk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "PSK_Finish_Rsp"), .var ⟨"version", .msg⟩]]], .const (.pub "resp_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Init")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_KE_RequestPK[color=43AA8B]:
      let
        publicKey = 'g'^~newPrivKey
        message=<'Get_Key_Exchange', version, ~initSessionId, ~nonce, publicKey>
        new_messageTranscript = <'Get_Key_Exchange',message> + messageTranscript
      in
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, pkR, digestR, version, VCATrancriptI, <'Get_Key_Exchange', gke> + messageTranscript, 'NULL','NULL', 'NULL','NULL', 'NULL', 'NULL', 'NULL','START_KE',use_psk)
      , Fr(~nonce)
      , Fr(~newPrivKey)
      , Fr(~initSessionId)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         StartKeyExchangePK(~sid, ~tid, ~oidI, ~oidR, ~initSessionId),
         KETranscriptI( <'Get_Key_Exchange', gke> + messageTranscript),
         IStoredCert( ~tid, ~oidI, ~oidR, pkR, digestR),
         PKMode()]->
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, pkR, digestR, version, VCATrancriptI, new_messageTranscript, ~newPrivKey, ~initSessionId,'NULL', 'NULL', 'NULL', 'NULL','NULL', 'WAIT_KEY_RESP','FALSE')
      , Out(message)
       ]
-/

def rule_I_KE_RequestPK : Rule where
  name := "I_KE_RequestPK"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .var ⟨"gke", .msg⟩], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"nonce", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"newPrivKey", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"initSessionId", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"StartKeyExchangePK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"initSessionId", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .var ⟨"gke", .msg⟩], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .var ⟨"digestR", .msg⟩]⟩,
     ⟨⟨"PKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"pkR", .msg⟩, .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .fresh⟩, .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"newPrivKey", .fresh⟩]]]]]], .var ⟨"messageTranscript", .msg⟩], .var ⟨"newPrivKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "WAIT_KEY_RESP"), .const (.pub "FALSE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .fresh⟩, .app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"newPrivKey", .fresh⟩]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_KE_ResponsePK[color=ffc100]:
      let
          bindSid= sid(initSessionId,~respSessionId)
          message_inp=<'Get_Key_Exchange', version, initSessionId, nonce, publicKey>
          dh_out=publicKey^~respPrivKey
          respPublicKey= 'g'^~respPrivKey
          message_without_signature= <'Key_Exchange_Resp', version, ~respSessionId, 'No_Mutual_auth', ~respNonce, respPublicKey, 'NULL', 'NULL'>
          messageTranscript_forSign = <'Get_Key_Exchange', message_inp>
                                    + <'Key_Exchange_Resp', message_without_signature>
                                    + messageTranscript
          K1_Transcript=<version, 'Key_Exchange_Resp_Signing', VCATrancript,  h(pk(~ltkR)), messageTranscript_forSign>
          signature=sign(h(K1_Transcript),~ltkR)
          message_with_sign= <'Key_Exchange_Resp', version, ~respSessionId, 'No_Mutual_auth', ~respNonce, respPublicKey, signature, 'NULL'>
          messageTranscript_forHMAC = <'Get_Key_Exchange', message_inp>
                                    + <'Key_Exchange_Resp', message_with_sign>
                                    + messageTranscript
          K1_Transcript_HMAC=<VCATrancript, h(pk(~ltkR)), messageTranscript_forHMAC>
          TH1= h(K1_Transcript_HMAC)
          handshake_secret=hmac(dh_out, 'salt_o')
          resp_handshake_secret=hkdf('pre_pk', handshake_secret, TH1, 'resp_hs_data')
          init_handshake_secret=hkdf('pre_pk',handshake_secret, TH1, 'init_hs_data')
          resp_finished_key= hkdf('pre_pk',resp_handshake_secret, version, 'finished')
          init_finished_key= hkdf('pre_pk',init_handshake_secret, version, 'finished')
          respVerifyData= hmac(h(K1_Transcript_HMAC), resp_finished_key)
          message_out= <'Key_Exchange_Resp', version, ~respSessionId, 'No_Mutual_auth', ~respNonce, respPublicKey, sign(h(K1_Transcript),~ltkR), hmac(h(K1_Transcript_HMAC), resp_finished_key)>
          new_messageTranscript=  <'Get_Key_Exchange', message_inp>
                            + <'Key_Exchange_Resp', message_out>
                            + messageTranscript
      in
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, somedigestI, version, VCATrancript,<'Get_Key_Exchange', gke> + <'Key_Exchange_Resp', ker> + messageTranscript, 'NULL', 'NULL', 'NULL', 'NULL', 'NULL', 'START_KE',use_psk)
      , !SharedPK(~oidI,~oidR,pk(~ltkI),pk(~ltkR)),
        Fr(~respNonce),
        Fr(~respSessionId),
        Fr(~respPrivKey),
        In(message_inp) ]
    --[ Version(~tidR, version),
        CurrentThreadR(~tidR, ~oidI, ~oidR),
        SendKEResponsePK(~sid, ~tidR, ~oidI, ~oidR, ~respSessionId),
        RunningBeforeFinishPK(~sid, ~tidR, ~oidI, ~oidR, pk(~ltkR)),
        SessionId(~tidR,~sid, sid(initSessionId,~respSessionId)),
        DHOutputResp(~sid, ~tidR, ~oidI, ~oidR, ~ltkR, dh_out),
        KETranscriptR(<'Get_Key_Exchange', gke> + <'Key_Exchange_Resp', ker> + messageTranscript),
        RespKeyExchangeCertPK(~sid, ~tidR, ~oidI, ~oidR, handshake_secret),
        PKMode()
    ]->
      [  KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, somedigestI, version, VCATrancript, new_messageTranscript, 'NULL', handshake_secret, resp_finished_key, init_finished_key, bindSid, 'AFTER_KE','FALSE')
       , Out(message_out)
       ]
-/

def rule_R_KE_ResponsePK : Rule where
  name := "R_KE_ResponsePK"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "START_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"SharedPK", true, 4⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"respNonce", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"respSessionId", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"respPrivKey", .fresh⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SendKEResponsePK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"respSessionId", .fresh⟩]⟩,
     ⟨⟨"RunningBeforeFinishPK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"respSessionId", .fresh⟩]]⟩,
     ⟨⟨"DHOutputResp", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"ltkR", .fresh⟩, .app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩]]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .var ⟨"gke", .msg⟩], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .var ⟨"ker", .msg⟩]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"RespKeyExchangeCertPK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")]]⟩,
     ⟨⟨"PKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"somedigestI", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]]]]]]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .const (.pub "init_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .msg⟩, .var ⟨"respSessionId", .fresh⟩], .const (.pub "AFTER_KE"), .const (.pub "FALSE")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"publicKey", .msg⟩, .var ⟨"respPrivKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.const (.pub "Get_Key_Exchange"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"initSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"nonce", .msg⟩, .var ⟨"publicKey", .msg⟩]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.const (.pub "g"), .var ⟨"respPrivKey", .fresh⟩], .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]]]], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]], .var ⟨"messageTranscript", .msg⟩]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]]]]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_KE_ProcessAndVerifyPK[color=43AA8B]:
      let
        message_in =<'Key_Exchange_Resp', version, respSessionId, 'No_Mutual_auth', respNonce, respPublicKey, sign(h(K1_Transcript_Sign),~ltkR), hmac(h(K1_Transcript_HMAC), in_finished_key)>
        signature = sign(h(K1_Transcript_Sign),~ltkR)
        dh_out=respPublicKey^~privKey
        initPublicKey= 'g'^~privKey
        message_without_signature=<'Key_Exchange_Resp', version, respSessionId, 'No_Mutual_auth', respNonce, respPublicKey, 'NULL', 'NULL'>
        messageTranscript_Sign= messageTranscript + <'Key_Exchange_Resp', message_without_signature>
        K2_Transcript_Sign=<version, 'Key_Exchange_Resp_Signing', VCATrancriptI, h(somepkR), messageTranscript_Sign>
        message_with_sign= <'Key_Exchange_Resp', version, respSessionId, 'No_Mutual_auth', respNonce, respPublicKey, sign(h(K1_Transcript_Sign),~ltkR), 'NULL'>
        messageTranscript_forHMAC = messageTranscript+ <'Key_Exchange_Resp', message_with_sign>
        K2_Transcript_HMAC=<VCATrancriptI, h(somepkR), messageTranscript_forHMAC>
        TH1= h(K2_Transcript_HMAC)
        handshake_secret=hmac(dh_out, 'salt_o')
        resp_handshake_secret=hkdf('pre_pk',handshake_secret, TH1, 'resp_hs_data')
        init_handshake_secret=hkdf('pre_pk',handshake_secret, TH1, 'init_hs_data')
        resp_finished_key= hkdf('pre_pk',resp_handshake_secret, version, 'finished')
        init_finished_key= hkdf('pre_pk',init_handshake_secret, version, 'finished')
        bindSid= sid(~initSessionId,respSessionId)
        new_messageTranscript= messageTranscript+ <'Key_Exchange_Resp', message_in>
      in
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATrancriptI,  <'Key_Exchange_Resp',rsp>+ messageTranscript, ~privKey, ~initSessionId,'NULL','NULL', 'NULL', 'NULL', 'NULL', 'WAIT_KEY_RESP',use_psk)
      , In(message_in)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         ReceiveKeyExchangePK(~sid,~tid, ~oidI, ~oidR),
         KETranscriptI( <'Key_Exchange_Resp',rsp>+messageTranscript),
         DHOutputInit(~sid, ~tid, ~oidI, ~oidR, somepkR, dh_out),
         CommitBeforeFinishPK(~sid, ~tid, ~oidI, ~oidR, somepkR),
         Eq(verify(signature,h(K1_Transcript_Sign),somepkR),true),
         Eq(K1_Transcript_Sign,K2_Transcript_Sign),
         Eq(in_finished_key, resp_finished_key),
         Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
         ReqAcceptKeyExchangeCertPK(~sid, ~tid, ~oidI, ~oidR, handshake_secret),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digest),
         PKMode()
         ]->
      [  KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATrancriptI,  new_messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'AFTER_KE',use_psk)
         ]
-/

def rule_I_KE_ProcessAndVerifyPK : Rule where
  name := "I_KE_ProcessAndVerifyPK"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .var ⟨"rsp", .msg⟩], .var ⟨"messageTranscript", .msg⟩], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "NULL"), .const (.pub "WAIT_KEY_RESP"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]]]]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .var ⟨"respSessionId", .msg⟩]]⟩,
     ⟨⟨"ReceiveKeyExchangePK", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .var ⟨"rsp", .msg⟩], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"DHOutputInit", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩]]⟩,
     ⟨⟨"CommitBeforeFinishPK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"somepkR", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"K1_Transcript_Sign", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp_Signing"), .app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"somepkR", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "NULL"), .const (.pub "NULL")]]]]]]]]]]]]]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"in_finished_key", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"somepkR", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"K1_Transcript_HMAC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"somepkR", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]]]]]⟩,
     ⟨⟨"ReqAcceptKeyExchangeCertPK", false, 5⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩]⟩,
     ⟨⟨"PKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancriptI", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]]]]]], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"somepkR", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]]]]], .const (.pub "init_hs_data")], .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"somepkR", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]]]]], .const (.pub "init_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .var ⟨"privKey", .fresh⟩], .const (.pub "salt_o")], .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancriptI", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"somepkR", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.const (.pub "Key_Exchange_Resp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respSessionId", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "No_Mutual_auth"), .app ⟨"pair", 2⟩ [.var ⟨"respNonce", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"respPublicKey", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_Sign", .msg⟩], .var ⟨"ltkR", .fresh⟩], .const (.pub "NULL")]]]]]]]]]]]], .const (.pub "resp_hs_data")], .var ⟨"version", .msg⟩, .const (.pub "finished")], .app ⟨"sid", 2⟩ [.var ⟨"initSessionId", .fresh⟩, .var ⟨"respSessionId", .msg⟩], .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule I_FinishMutualAuth_RequestPK[color=43AA8B]:
      let
        somepkR = pk(~ltkR)
        message_in= <'Encap_Ack', version>
        finish_header_fields=<'Finish', version, 'NULL'>
        init_messageTranscript= <'Finish_Rsp', 'NULL'>+<'Finish',finish_header_fields>+ messageTranscript
        K2_Transcript_sign=<VCATranscript, h(pk(~ltkR)), init_messageTranscript, h(pk(~ltkI))>
        init_signature= sign(h(K2_Transcript_sign), ~ltkI)
        K2_Transcript_HMAC=<VCATranscript, h(pk(~ltkR)), init_messageTranscript, h(pk(~ltkI)), init_signature>
        initVerifyData= hmac(h(K2_Transcript_HMAC), init_finished_key)
        message_out=<'Finish', version, init_signature, initVerifyData>
        new_messageTranscript=messageTranscript + <'Finish', message_out>+ <'Finish_Rsp', 'NULL'>
      in
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATranscript,<'Finish_Rsp', 'NULL'>+<'Finish','NULL'>+ messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'AFTER_KE',use_psk)
      , !SharedPK(~oidI,~oidR,pk(~ltkI),pk(~ltkR))
      , In(message_in)]
    --[ Version(~tid, version),
        CurrentThreadI(~tid, ~oidI, ~oidR),
        SessionId(~tid, ~sid, bindSid),
        ReceivedACKPK(~sid, ~tid, ~oidI, ~oidR),
        StartFinishKEMutualAuthPK(~sid, ~tid, ~oidI, ~oidR),
        KETranscriptI(<'Finish_Rsp', 'NULL'>+<'Finish','NULL'>+messageTranscript),
        RunningMutAuthPK(~sid, ~tid, pk(~ltkI), somepkR, handshake_secret, new_messageTranscript,'Init'),
        IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digest),
        PKMode()
         ]->
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digest, version, VCATranscript,new_messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'PROCESS_FINISH_REQUEST_AUTH',use_psk)
      , Out(message_out)
       ]
-/

def rule_I_FinishMutualAuth_RequestPK : Rule where
  name := "I_FinishMutualAuth_RequestPK"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "AFTER_KE"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"SharedPK", true, 4⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Encap_Ack"), .var ⟨"version", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"ReceivedACKPK", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"StartFinishKEMutualAuthPK", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptI", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"RunningMutAuthPK", false, 7⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]], .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .const (.pub "Init")]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"digest", .msg⟩]⟩,
     ⟨⟨"PKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"digest", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]], .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "PROCESS_FINISH_REQUEST_AUTH"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"ltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]], .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"init_finished_key", .msg⟩]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_FinishMutualAuth_ResponsePK[color=ffc100]:
      let
          somepkI=pk(~ltkI)
          message_inp=<'Finish', version,  sign(h(K2_Transcript_sign),~someltkI), hmac(h(K2_Transcript_HMAC), in_finished_key)>
          init_signature=  sign(h(K2_Transcript_sign),~someltkI)
          finish_header_fields=<'Finish', version, 'NULL'>
          init_messageTranscript= <'Finish_Rsp', 'NULL'>+ <'Finish',finish_header_fields>+messageTranscript
          K1_Transcript_sign=<VCATrancript, h(pk(~ltkR)), init_messageTranscript, h(pk(~ltkI))>
          K1_Transcript_HMAC=<VCATrancript, h(pk(~ltkR)), init_messageTranscript, h(pk(~ltkI)), init_signature>
          messageTranscript_RespHMAC=messageTranscript + <'Finish', message_inp> + <'Finish_Rsp', <'Finish_Rsp', version, 'NULL'>>
          K_Transcript_HMAC=<VCATrancript, h(pk(~ltkR)), messageTranscript_RespHMAC, h(pk(~ltkI))>
          respVerifyData= hmac(h(K_Transcript_HMAC), resp_finished_key)
          message_out= <'Finish_Rsp', version, respVerifyData>
          TH2= messageTranscript + <'Finish', message_inp> + <'Finish_Rsp', message_out>
          master_secret=hmac(hkdf('pre_pk',handshake_secret, version, 'derived'), '0_filled')
          resp_master_secret=hkdf('pre_pk',master_secret, TH2, 'resp_app_data')
          init_master_secret=hkdf('pre_pk',master_secret, TH2, 'init_app_data')
          encrypt_key=hkdf('appdata',resp_master_secret, version, 'key')
          decrypt_key=hkdf('appdata',init_master_secret, version, 'key')
          commit_transcript=messageTranscript + <'Finish', message_inp> + <'Finish_Rsp', 'NULL'>
      in
      [ KeyExchangeResp(~sid, ~tidR, ~oidI, ~oidR, somepkI, digest_init, version, VCATrancript,<'Finish_Rsp', 'NULL'>+ <'Finish','NULL'>+messageTranscript, 'NULL', handshake_secret, resp_finished_key, init_finished_key, bindSid, 'READY_MUTAUTH',use_psk)
      , !SharedPK(~oidI,~oidR,pk(~ltkI),pk(~ltkR))
      , In(message_inp)
      , Fr(~kuid) ]
    --[ Version(~tidR, version),
        CurrentThreadR(~tidR, ~oidI, ~oidR),
        SessionId(~tidR, ~sid, bindSid),
        StartAppData(~sid, bindSid),
        RespFinishMutualAuth1PK(~sid, ~tidR, ~oidI, ~oidR),
        KETranscriptR(<'Finish_Rsp', 'NULL'>+ <'Finish','NULL'>+messageTranscript),
        SesssionMajorSecretRespPK(~sid, ~tidR, ~oidI, ~oidR, ~ltkR, handshake_secret),
        RunningMutAuthPK(~sid, ~tidR, pk(~ltkR), somepkI, handshake_secret, TH2, 'Resp'),
        CommitMutAuthPK(~sid, ~tidR, pk(~ltkR), somepkI, handshake_secret, commit_transcript, 'Resp'),
        KeyUpdatePK(~tidR, ~sid, ~kuid),
        KeysPK(~tidR, ~sid, ~kuid, bindSid, resp_master_secret, init_master_secret, 'Resp'),
        FirstMasterSecretPK(~tidR, ~sid, bindSid, ~oidI, ~oidR, resp_master_secret),
        Eq(verify(init_signature,h(K2_Transcript_sign),somepkI),true),
        Eq(init_finished_key, in_finished_key),
        Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
        Eq(K1_Transcript_sign,K2_Transcript_sign),
        EEq(use_psk, 'FALSE'),
        PKMode()
    ]->
      [
       !AppDataKey(~kuid, ~tidR, ~sid, ~oidI, ~oidR, bindSid, version, resp_master_secret, init_master_secret, encrypt_key, decrypt_key, 'Resp')
      , Out(message_out) ]
-/

def rule_R_FinishMutualAuth_ResponsePK : Rule where
  name := "R_FinishMutualAuth_ResponsePK"
  prems := ([⟨⟨"KeyExchangeResp", false, 16⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"digest_init", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATrancript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩], .const (.pub "NULL"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "READY_MUTAUTH"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"SharedPK", true, 4⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadR", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"StartAppData", false, 2⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"RespFinishMutualAuth1PK", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"KETranscriptR", false, 1⟩, [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .const (.pub "NULL")]], .var ⟨"messageTranscript", .msg⟩]]⟩,
     ⟨⟨"SesssionMajorSecretRespPK", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"ltkR", .fresh⟩, .var ⟨"handshake_secret", .msg⟩]⟩,
     ⟨⟨"RunningMutAuthPK", false, 7⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "Resp")]⟩,
     ⟨⟨"CommitMutAuthPK", false, 7⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")]], .const (.pub "Resp")]⟩,
     ⟨⟨"KeyUpdatePK", false, 3⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"KeysPK", false, 7⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩, .var ⟨"bindSid", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .const (.pub "Resp")]⟩,
     ⟨⟨"FirstMasterSecretPK", false, 6⟩, [.var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"init_finished_key", .msg⟩, .var ⟨"in_finished_key", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]], .app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩]]]]], .var ⟨"K2_Transcript_HMAC", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .var ⟨"messageTranscript", .msg⟩], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]], .var ⟨"K2_Transcript_sign", .msg⟩]⟩,
     ⟨⟨"EEq", false, 2⟩, [.var ⟨"use_psk", .msg⟩, .const (.pub "FALSE")]⟩,
     ⟨⟨"PKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tidR", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Resp")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"VCATrancript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.const (.pub "Finish"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"sign", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_sign", .msg⟩], .var ⟨"someltkI", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K2_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]], .var ⟨"resp_finished_key", .msg⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_FinishMutualAuth_ProcessAndVerifyPK[color=43AA8B]:
      let
        somepkR=pk(~ltkR)
        message_in =<'Finish_Rsp', version, hmac(h(K1_Transcript_HMAC), in_finished_key)>
        messageTranscript_RespHMAC=messageTranscript + <'Finish_Rsp', <'Finish_Rsp', version, 'NULL'>>
        K2_Transcript_HMAC=<VCATranscript, h(pk(~ltkR)), messageTranscript_RespHMAC, h(pk(~ltkI))>
        TH2= messageTranscript + <'Finish_Rsp', message_in>
        master_secret=hmac(hkdf('pre_pk',handshake_secret, version, 'derived'), '0_filled')
        resp_master_secret=hkdf('pre_pk',master_secret, TH2, 'resp_app_data')
        init_master_secret=hkdf('pre_pk',master_secret, TH2, 'init_app_data')
        decrypt_key=hkdf('appdata',resp_master_secret, version, 'key')
        encrypt_key=hkdf('appdata',init_master_secret, version, 'key')
      in
      [ KeyExchangeInit(~sid, ~tid, ~oidI, ~oidR, somepkR, digestR, version, VCATranscript,<'Finish_Rsp', 'NULL'>+messageTranscript, ~privKey, ~initSessionId, init_handshake_secret, handshake_secret, init_finished_key, resp_finished_key, bindSid, 'PROCESS_FINISH_REQUEST_AUTH',use_psk)
      , !SharedPK(~oidI,~oidR,pk(~ltkI),pk(~ltkR))
      , In(message_in)
      , Fr(~kuid)
      ]
    --[  Version(~tid, version),
         CurrentThreadI(~tid, ~oidI, ~oidR),
         SessionId(~tid, ~sid, bindSid),
         InitFinishMutualAuthPK(~sid, ~tid, ~oidI, ~oidR),
         SesssionMajorSecretInitPK(~sid, ~tid, ~oidI, ~oidR, somepkR, master_secret),
         CommitMutAuthPK(~sid, ~tid, pk(~ltkI), somepkR, handshake_secret, TH2, 'Init'),
         KeyUpdatePK(~tid, ~sid, ~kuid),
         KeysPK(~tid, ~sid, ~kuid, bindSid, init_master_secret, resp_master_secret, 'Init'),
         FirstMasterSecretPK(~tid, ~sid, bindSid, ~oidI, ~oidR, init_master_secret),
         Eq(in_finished_key, resp_finished_key),
         Eq(K1_Transcript_HMAC,K2_Transcript_HMAC),
         IStoredCert( ~tid, ~oidI, ~oidR, somepkR, digestR),
         PKMode()
         ]->
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, init_master_secret, resp_master_secret, encrypt_key, decrypt_key, 'Init')
       ]
-/

def rule_I_FinishMutualAuth_ProcessAndVerifyPK : Rule where
  name := "I_FinishMutualAuth_ProcessAndVerifyPK"
  prems := ([⟨⟨"KeyExchangeInit", false, 18⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"digestR", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"VCATranscript", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .const (.pub "NULL")], .var ⟨"messageTranscript", .msg⟩], .var ⟨"privKey", .fresh⟩, .var ⟨"initSessionId", .fresh⟩, .var ⟨"init_handshake_secret", .msg⟩, .var ⟨"handshake_secret", .msg⟩, .var ⟨"init_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩, .var ⟨"bindSid", .msg⟩, .const (.pub "PROCESS_FINISH_REQUEST_AUTH"), .var ⟨"use_psk", .msg⟩]⟩,
     ⟨⟨"SharedPK", true, 4⟩, [.var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"InitFinishMutualAuthPK", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"SesssionMajorSecretInitPK", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")]]⟩,
     ⟨⟨"CommitMutAuthPK", false, 7⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩], .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"handshake_secret", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "Init")]⟩,
     ⟨⟨"KeyUpdatePK", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"KeysPK", false, 7⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩, .var ⟨"bindSid", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .const (.pub "Init")]⟩,
     ⟨⟨"FirstMasterSecretPK", false, 6⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")]]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"in_finished_key", .msg⟩, .var ⟨"resp_finished_key", .msg⟩]⟩,
     ⟨⟨"Eq", false, 2⟩, [.var ⟨"K1_Transcript_HMAC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"VCATranscript", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩]], .app ⟨"pair", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "NULL")]]]], .app ⟨"h", 1⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ltkI", .fresh⟩]]]]]]⟩,
     ⟨⟨"IStoredCert", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkR", .fresh⟩], .var ⟨"digestR", .msg⟩]⟩,
     ⟨⟨"PKMode", false, 0⟩, []⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "init_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .app ⟨"hmac", 2⟩ [.app ⟨"hkdf", 4⟩ [.const (.pub "pre_pk"), .var ⟨"handshake_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "derived")], .const (.pub "0_filled")], .app ⟨"union", 2⟩ [.var ⟨"messageTranscript", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.const (.pub "Finish_Rsp"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .app ⟨"hmac", 2⟩ [.app ⟨"h", 1⟩ [.var ⟨"K1_Transcript_HMAC", .msg⟩], .var ⟨"in_finished_key", .msg⟩]]]]], .const (.pub "resp_app_data")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Init")]⟩] : List Fact)

/-- Tamarin rule:
  rule Send_Message[color=e9cbff]:
      let
        cipher= sencAppData(~payload, encrypt_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, encrypt_key, decrypt_key, role)
       , Fr(~payload)]
    --[
         SessionId(~tid, ~sid, bindSid),
         CurrentSesion(~tid, ~sid),
         SendMessage(~sid, ~tid, ~oidI, ~oidR, bindSid, cipher),
         CurrentKey(~tid, ~sid, ~kuid),
         Version(~tid, version)
         ]->
      [ Out(cipher) ]
-/

def rule_Send_Message : Rule where
  name := "Send_Message"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"encrypt_key", .msg⟩, .var ⟨"decrypt_key", .msg⟩, .var ⟨"role", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"payload", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"SendMessage", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .app ⟨"sencAppData", 2⟩ [.var ⟨"payload", .fresh⟩, .var ⟨"encrypt_key", .msg⟩]]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"sencAppData", 2⟩ [.var ⟨"payload", .fresh⟩, .var ⟨"encrypt_key", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Receive_Message[color=e9cbff]:
      let
        cipher= sencAppData(~payload, decrypt_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, encrypt_key, decrypt_key, role)
      , In(cipher)
      ]
    --[
         SessionId(~tid, ~sid, bindSid),
         CurrentSesion(~tid, ~sid),
         ReceiveMessage(~sid, ~tid, ~oidI, ~oidR, bindSid, cipher),
         CurrentKey(~tid, ~sid, ~kuid),
         Version(~tid, version)
         ]->
      [ ]
-/

def rule_Receive_Message : Rule where
  name := "Receive_Message"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"encrypt_key", .msg⟩, .var ⟨"decrypt_key", .msg⟩, .var ⟨"role", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"sencAppData", 2⟩ [.var ⟨"payload", .fresh⟩, .var ⟨"decrypt_key", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"ReceiveMessage", false, 6⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .app ⟨"sencAppData", 2⟩ [.var ⟨"payload", .fresh⟩, .var ⟨"decrypt_key", .msg⟩]]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule I_KeyUpdateVerify_RequestInitKey[color=e9cbff]:
      let
        new_own_master=hkdf('appdata',own_master_secret, version, 'binstr')
        new_enc_key= hkdf('appdata',new_own_master, version, 'key')
        outcipher=senc(<'Key_Update', version, 'VerifyNewKey'>, new_enc_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, enc_key, dec_key, 'Init')
      , Fr(~newkuid)
      ]
    --[
         SessionId(~tid, ~sid, bindSid)
        , CurrentSesion(~tid, ~sid)
        , Version(~tid, version)
        , CurrentKey(~tid, ~sid, ~kuid)
        , KeyUpdate(~tid, ~sid, ~newkuid)
        , InitKeyUpdate(~tid, ~sid, ~kuid, new_own_master)
        , OnlyOnce(~tid, ~sid, ~kuid)
         ]->
      [ !AppDataKey(~newkuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, new_own_master, partner_master_secret, new_enc_key, dec_key, 'Init')
      , Out(outcipher)
      ]
-/

def rule_I_KeyUpdateVerify_RequestInitKey : Rule where
  name := "I_KeyUpdateVerify_RequestInitKey"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"enc_key", .msg⟩, .var ⟨"dec_key", .msg⟩, .const (.pub "Init")]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"newkuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"newkuid", .fresh⟩]⟩,
     ⟨⟨"InitKeyUpdate", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")]]⟩,
     ⟨⟨"OnlyOnce", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"newkuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"partner_master_secret", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")], .var ⟨"dec_key", .msg⟩, .const (.pub "Init")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Key_Update"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "VerifyNewKey")]], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_KeyUpdateVerify_ResponseInitKey[color=e9cbff]:
      let
        new_partner_master=hkdf('appdata',partner_master_secret, version, 'binstr')
        new_dec_key=hkdf('appdata',new_partner_master, version, 'key')
        incipher= senc(<'Key_Update', version, 'VerifyNewKey'>, new_dec_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, enc_key, dec_key, 'Resp')
      , In(incipher)
      , Fr(~newkuid)
      ]
    --[
         SessionId(~tid, ~sid, bindSid)
        , CurrentSesion(~tid, ~sid)
        , Version(~tid, version)
        , CurrentKey(~tid, ~sid, ~kuid)
        , KeyUpdate(~tid, ~sid, ~newkuid)
        , RespKeyUpdate(~tid, ~sid, ~kuid, new_partner_master)
        , RKEyUpdateVerif(~sid, ~tid, ~kuid)
         ]->
      [ !AppDataKey(~newkuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, new_partner_master, enc_key, new_dec_key, 'Resp')
      ]
-/

def rule_R_KeyUpdateVerify_ResponseInitKey : Rule where
  name := "R_KeyUpdateVerify_ResponseInitKey"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"enc_key", .msg⟩, .var ⟨"dec_key", .msg⟩, .const (.pub "Resp")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Key_Update"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "VerifyNewKey")]], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"newkuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"newkuid", .fresh⟩]⟩,
     ⟨⟨"RespKeyUpdate", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")]]⟩,
     ⟨⟨"RKEyUpdateVerif", false, 3⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"newkuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"enc_key", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Resp")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_KeyUpdateVerify_RequestAllKey[color=e9cbff]:
      let
        new_own_master=hkdf('cert', own_master_secret, version, 'binstr')
        new_partner_master=hkdf('cert', partner_master_secret, version, 'binstr')
        new_enc_key= hkdf('cert', new_own_master, version, 'key')
        new_dec_key= hkdf('cert', new_partner_master, version, 'key')
        outcipher=senc(<'Key_Update', version, 'VerifyAllKey'>, new_enc_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, enc_key, dec_key, 'Init')
      , Fr(~newkuid)
      ]
    --[
         SessionId(~tid, ~sid, bindSid)
        , CurrentSesion(~tid, ~sid)
        , Version(~tid, version)
        , CurrentKey(~tid, ~sid, ~kuid)
        , KeyUpdate(~tid, ~sid, ~newkuid)
        , InitAllKeyUpdate(~tid, ~sid, ~kuid, new_own_master, new_partner_master)
        , OnlyOnce(~tid, ~sid, ~kuid)
         ]->
      [ !AppDataKey(~newkuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, new_own_master, new_partner_master, new_enc_key, new_dec_key, 'Init')
      , Out(outcipher)
      ]
-/

def rule_I_KeyUpdateVerify_RequestAllKey : Rule where
  name := "I_KeyUpdateVerify_RequestAllKey"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"enc_key", .msg⟩, .var ⟨"dec_key", .msg⟩, .const (.pub "Init")]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"newkuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"newkuid", .fresh⟩]⟩,
     ⟨⟨"InitAllKeyUpdate", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")]]⟩,
     ⟨⟨"OnlyOnce", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"newkuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Init")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Key_Update"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "VerifyAllKey")]], .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .app ⟨"hkdf", 4⟩ [.const (.pub "cert"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")]]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_KeyUpdateVerify_ResponseAllKey[color=e9cbff]:
      let
        new_own_master=hkdf('appdata', own_master_secret, version, 'binstr')
        new_partner_master=hkdf('appdata', partner_master_secret, version, 'binstr')
        new_enc_key= hkdf('appdata', new_own_master, version, 'key')
        new_dec_key= hkdf('appdata', new_partner_master, version, 'key')
        incipher= senc(<'Key_Update', version, 'VerifyAllKey'>, new_dec_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, enc_key, dec_key, 'Resp')
      , In(incipher)
      , Fr(~newkuid)
      ]
    --[
         SessionId(~tid, ~sid, bindSid)
        , CurrentSesion(~tid, ~sid)
        , Version(~tid, version)
        , CurrentKey(~tid, ~sid, ~kuid)
        , KeyUpdate(~tid, ~sid, ~newkuid)
        , RespAllKeyUpdate(~tid, ~sid, ~kuid, new_own_master, new_partner_master)
        , RKEyUpdateVerif(~sid, ~tid, ~kuid)
         ]->
      [ !AppDataKey(~newkuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, new_own_master, new_partner_master, new_enc_key, new_dec_key, 'Resp')
      ]
-/

def rule_R_KeyUpdateVerify_ResponseAllKey : Rule where
  name := "R_KeyUpdateVerify_ResponseAllKey"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"enc_key", .msg⟩, .var ⟨"dec_key", .msg⟩, .const (.pub "Resp")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Key_Update"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "VerifyAllKey")]], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"newkuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"newkuid", .fresh⟩]⟩,
     ⟨⟨"RespAllKeyUpdate", false, 5⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")]]⟩,
     ⟨⟨"RKEyUpdateVerif", false, 3⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"newkuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Resp")]⟩] : List Fact)

/-- Tamarin rule:
  rule R_KeyUpdateEncap_ResponseRespKey[color=e9cbff]:
      let
        new_own_master=hkdf('appdata', own_master_secret, version, 'binstr')
        new_enc_key= hkdf('appdata', new_own_master, version, 'key')
        outcipher= senc(<'Encap_Key_Update', version, 'VerifyNewKey'>, new_enc_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, enc_key, dec_key, 'Resp')
      , In(incipher)
      , Fr(~newkuid)
      ]
    --[
         SessionId(~tid, ~sid, bindSid)
        , CurrentSesion(~tid, ~sid)
        , Version(~tid, version)
        , CurrentKey(~tid, ~sid, ~kuid)
        , KeyUpdate(~tid, ~sid, ~newkuid)
        , RespOwnKeyUpdate(~tid, ~sid, ~kuid, new_own_master)
        , RKEyUpdateVerif(~sid, ~tid, ~kuid)
         ]->
      [ !AppDataKey(~newkuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, new_own_master, partner_master_secret, new_enc_key, dec_key, 'Resp')
      , Out(outcipher)
       ]
-/

def rule_R_KeyUpdateEncap_ResponseRespKey : Rule where
  name := "R_KeyUpdateEncap_ResponseRespKey"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"enc_key", .msg⟩, .var ⟨"dec_key", .msg⟩, .const (.pub "Resp")]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"incipher", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"newkuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"newkuid", .fresh⟩]⟩,
     ⟨⟨"RespOwnKeyUpdate", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")]]⟩,
     ⟨⟨"RKEyUpdateVerif", false, 3⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"newkuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"partner_master_secret", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")], .var ⟨"dec_key", .msg⟩, .const (.pub "Resp")]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Encap_Key_Update"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "VerifyNewKey")]], .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"own_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")]]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_KeyUpdateEncapAck_RequestRespKey[color=e9cbff]:
      let
        new_partner_master=hkdf('appdata', partner_master_secret, version, 'binstr')
        new_dec_key= hkdf('appdata', new_partner_master, version, 'key')
        incipher= senc(<'Encap_Key_Update', version, 'VerifyNewKey'>, new_enc_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, enc_key, dec_key, 'Init')
      , In(incipher)
      , Fr(~newkuid)
      ]
    --[
         SessionId(~tid, ~sid, bindSid)
        , CurrentSesion(~tid, ~sid)
        , Version(~tid, version)
        , CurrentKey(~tid, ~sid, ~kuid)
        , KeyUpdate(~tid, ~sid, ~newkuid)
        , InitPartnerKeyUpdate(~tid, ~sid, ~kuid, new_partner_master)
        , OnlyOnce(~tid, ~sid, ~kuid)
         ]->
      [ !AppDataKey(~newkuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, new_partner_master, enc_key, new_dec_key, 'Init')
      ]
-/

def rule_I_KeyUpdateEncapAck_RequestRespKey : Rule where
  name := "I_KeyUpdateEncapAck_RequestRespKey"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"enc_key", .msg⟩, .var ⟨"dec_key", .msg⟩, .const (.pub "Init")]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "Encap_Key_Update"), .app ⟨"pair", 2⟩ [.var ⟨"version", .msg⟩, .const (.pub "VerifyNewKey")]], .var ⟨"new_enc_key", .msg⟩]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"newkuid", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"newkuid", .fresh⟩]⟩,
     ⟨⟨"InitPartnerKeyUpdate", false, 4⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")]]⟩,
     ⟨⟨"OnlyOnce", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"newkuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"enc_key", .msg⟩, .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .app ⟨"hkdf", 4⟩ [.const (.pub "appdata"), .var ⟨"partner_master_secret", .msg⟩, .var ⟨"version", .msg⟩, .const (.pub "binstr")], .var ⟨"version", .msg⟩, .const (.pub "key")], .const (.pub "Init")]⟩] : List Fact)

/-- Tamarin rule:
  rule I_SessionEnd_Request[color=e9cbff]:
      let
        cipher= senc('END_SESSION', encrypt_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, encrypt_key, decrypt_key, 'Init')
      , Fr(~payload)
       ]
    --[
         SessionId(~tid, ~sid, bindSid),
         CurrentSesion(~tid, ~sid),
         StartEndSession(~sid, ~tid, ~oidI, ~oidR),
         CurrentKey(~tid, ~sid, ~kuid),
         Version(~tid, version)
         ]->
      [ Out(cipher) ]
-/

def rule_I_SessionEnd_Request : Rule where
  name := "I_SessionEnd_Request"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"encrypt_key", .msg⟩, .var ⟨"decrypt_key", .msg⟩, .const (.pub "Init")]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"payload", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"StartEndSession", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "END_SESSION"), .var ⟨"encrypt_key", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule R_SessionEndAck_Response[color=e9cbff]:
      let
        incipher= senc('END_SESSION', decrypt_key)
        outcipher= senc('END_SESSION_ACK', encrypt_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, encrypt_key, decrypt_key, 'Resp')
      , In(cipher)
      ]
    --[
         SessionId(~tid, ~sid, bindSid),
         CurrentSesion(~tid, ~sid),
         RespEndSession(~sid, ~tid, ~oidI, ~oidR),
         CurrentKey(~tid, ~sid, ~kuid),
         Version(~tid, version)
         ]->
      [ Out(outcipher)]
-/

def rule_R_SessionEndAck_Response : Rule where
  name := "R_SessionEndAck_Response"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"encrypt_key", .msg⟩, .var ⟨"decrypt_key", .msg⟩, .const (.pub "Resp")]⟩,
     ⟨⟨"In", false, 1⟩, [.var ⟨"cipher", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"RespEndSession", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"senc", 2⟩ [.const (.pub "END_SESSION_ACK"), .var ⟨"encrypt_key", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule I_SessionEndAck_Process[color=e9cbff]:
      let
        cipher= senc('END_SESSION_ACK', decrypt_key)
      in
      [ !AppDataKey(~kuid, ~tid, ~sid, ~oidI, ~oidR, bindSid, version, own_master_secret, partner_master_secret, encrypt_key, decrypt_key, 'Init')
      , Fr(~payload)
       ]
    --[
         SessionId(~tid, ~sid, bindSid),
         CurrentSesion(~tid, ~sid),
         InitEndSession(~sid, ~tid, ~oidI, ~oidR),
         CurrentKey(~tid, ~sid, ~kuid),
         Version(~tid, version)
         ]->
      [  ]
-/

def rule_I_SessionEndAck_Process : Rule where
  name := "I_SessionEndAck_Process"
  prems := ([⟨⟨"AppDataKey", true, 12⟩, [.var ⟨"kuid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩, .var ⟨"bindSid", .msg⟩, .var ⟨"version", .msg⟩, .var ⟨"own_master_secret", .msg⟩, .var ⟨"partner_master_secret", .msg⟩, .var ⟨"encrypt_key", .msg⟩, .var ⟨"decrypt_key", .msg⟩, .const (.pub "Init")]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"payload", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"SessionId", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"bindSid", .msg⟩]⟩,
     ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩]⟩,
     ⟨⟨"InitEndSession", false, 4⟩, [.var ⟨"sid", .fresh⟩, .var ⟨"tid", .fresh⟩, .var ⟨"oidI", .fresh⟩, .var ⟨"oidR", .fresh⟩]⟩,
     ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"sid", .fresh⟩, .var ⟨"kuid", .fresh⟩]⟩,
     ⟨⟨"Version", false, 2⟩, [.var ⟨"tid", .fresh⟩, .var ⟨"version", .msg⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- restriction OneSharedPSK: "All idI idR #i #j. OneSharePSK(idI, idR)@#i & OneSharePSK(idI, idR)@#j ==> #i=#j" -/
def restriction_OneSharedPSK : Formula :=
  .all ⟨"idI", .msg⟩ (
    .all ⟨"idR", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .all ⟨"j", .temp⟩ (
          .imp
            (.and
              (.act ⟨⟨"OneSharePSK", false, 2⟩, [.var ⟨"idI", .msg⟩, .var ⟨"idR", .msg⟩]⟩ "i")
              (.act ⟨⟨"OneSharePSK", false, 2⟩, [.var ⟨"idI", .msg⟩, .var ⟨"idR", .msg⟩]⟩ "j"))
            (.tpeq "i" "j")))))

/-- restriction OneSharedPK: "All idI idR #i #j. OneSharePK(idI, idR)@#i & OneSharePK(idI, idR)@#j ==> #i=#j" -/
def restriction_OneSharedPK : Formula :=
  .all ⟨"idI", .msg⟩ (
    .all ⟨"idR", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .all ⟨"j", .temp⟩ (
          .imp
            (.and
              (.act ⟨⟨"OneSharePK", false, 2⟩, [.var ⟨"idI", .msg⟩, .var ⟨"idR", .msg⟩]⟩ "i")
              (.act ⟨⟨"OneSharePK", false, 2⟩, [.var ⟨"idI", .msg⟩, .var ⟨"idR", .msg⟩]⟩ "j"))
            (.tpeq "i" "j")))))

/-- restriction OneCertificate: "All id #i #j. OneCert(id)@#i & OneCert(id)@#j ==> #i=#j" -/
def restriction_OneCertificate : Formula :=
  .all ⟨"id", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .imp
          (.and
            (.act ⟨⟨"OneCert", false, 1⟩, [.var ⟨"id", .msg⟩]⟩ "i")
            (.act ⟨⟨"OneCert", false, 1⟩, [.var ⟨"id", .msg⟩]⟩ "j"))
          (.tpeq "i" "j"))))

/-- restriction SingleRootCert: "All #i #j. RootOnce()@i & RootOnce()@j ==> #i = #j" -/
def restriction_SingleRootCert : Formula :=
  .all ⟨"i", .temp⟩ (
    .all ⟨"j", .temp⟩ (
      .imp
        (.and
          (.act ⟨⟨"RootOnce", false, 0⟩, []⟩ "i")
          (.act ⟨⟨"RootOnce", false, 0⟩, []⟩ "j"))
        (.tpeq "i" "j")))

/-- restriction resetGetVersionInit: "All tid1 tid2 oidI oidR #i #j. StartThreadI(tid1,oidI,oidR)@i & StartThreadI(tid2,oidI,oidR)@j & i<j 
           ==> (All #k. CurrentThreadI(tid1, oidI, oidR)@k & j<k==> F)" -/
def restriction_resetGetVersionInit : Formula :=
  .all ⟨"tid1", .msg⟩ (
    .all ⟨"tid2", .msg⟩ (
      .all ⟨"oidI", .msg⟩ (
        .all ⟨"oidR", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .all ⟨"j", .temp⟩ (
              .imp
                (.and
                  (.and
                    (.act ⟨⟨"StartThreadI", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "i")
                    (.act ⟨⟨"StartThreadI", false, 3⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "j"))
                  (.tplt "i" "j"))
                (.all ⟨"k", .temp⟩ (
                  .not (.and
                      (.act ⟨⟨"CurrentThreadI", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "k")
                      (.tplt "j" "k"))))))))))

/-- restriction updateKey: "All tid sid kuid1 kuid2 #i #j.  KeyUpdate(tid, sid, kuid1)@i & KeyUpdate(tid, sid, kuid2)@j & i<j 
           ==> (All #k.  CurrentKey(tid, sid, kuid1)@k & j<k==> F)" -/
def restriction_updateKey : Formula :=
  .all ⟨"tid", .msg⟩ (
    .all ⟨"sid", .msg⟩ (
      .all ⟨"kuid1", .msg⟩ (
        .all ⟨"kuid2", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .all ⟨"j", .temp⟩ (
              .imp
                (.and
                  (.and
                    (.act ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tid", .msg⟩, .var ⟨"sid", .msg⟩, .var ⟨"kuid1", .msg⟩]⟩ "i")
                    (.act ⟨⟨"KeyUpdate", false, 3⟩, [.var ⟨"tid", .msg⟩, .var ⟨"sid", .msg⟩, .var ⟨"kuid2", .msg⟩]⟩ "j"))
                  (.tplt "i" "j"))
                (.all ⟨"k", .temp⟩ (
                  .not (.and
                      (.act ⟨⟨"CurrentKey", false, 3⟩, [.var ⟨"tid", .msg⟩, .var ⟨"sid", .msg⟩, .var ⟨"kuid1", .msg⟩]⟩ "k")
                      (.tplt "j" "k"))))))))))

/-- restriction singleKeyUpdate: "All tid sid kuid #i #j. OnlyOnce(tid, sid, kuid)@i & OnlyOnce(tid, sid, kuid)@j ==> #i = #j" -/
def restriction_singleKeyUpdate : Formula :=
  .all ⟨"tid", .msg⟩ (
    .all ⟨"sid", .msg⟩ (
      .all ⟨"kuid", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .all ⟨"j", .temp⟩ (
            .imp
              (.and
                (.act ⟨⟨"OnlyOnce", false, 3⟩, [.var ⟨"tid", .msg⟩, .var ⟨"sid", .msg⟩, .var ⟨"kuid", .msg⟩]⟩ "i")
                (.act ⟨⟨"OnlyOnce", false, 3⟩, [.var ⟨"tid", .msg⟩, .var ⟨"sid", .msg⟩, .var ⟨"kuid", .msg⟩]⟩ "j"))
              (.tpeq "i" "j"))))))

/-- restriction rep_endSession: "All tid sid oidI oidR #i. RespEndSession(sid, tid, oidI, oidR)@i 
           ==> not(Ex #j.  CurrentSesion(tid, sid)@j & i<j)" -/
def restriction_rep_endSession : Formula :=
  .all ⟨"tid", .msg⟩ (
    .all ⟨"sid", .msg⟩ (
      .all ⟨"oidI", .msg⟩ (
        .all ⟨"oidR", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.act ⟨⟨"RespEndSession", false, 4⟩, [.var ⟨"sid", .msg⟩, .var ⟨"tid", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "i")
              (.not (.ex ⟨"j", .temp⟩ (
                  .and
                    (.act ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .msg⟩, .var ⟨"sid", .msg⟩]⟩ "j")
                    (.tplt "i" "j")))))))))

/-- restriction init_endSession: "All tid sid oidI oidR #i. InitEndSession(sid, tid, oidI, oidR)@i 
           ==> not(Ex #j.  CurrentSesion(tid, sid)@j & i<j)" -/
def restriction_init_endSession : Formula :=
  .all ⟨"tid", .msg⟩ (
    .all ⟨"sid", .msg⟩ (
      .all ⟨"oidI", .msg⟩ (
        .all ⟨"oidR", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.act ⟨⟨"InitEndSession", false, 4⟩, [.var ⟨"sid", .msg⟩, .var ⟨"tid", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "i")
              (.not (.ex ⟨"j", .temp⟩ (
                  .and
                    (.act ⟨⟨"CurrentSesion", false, 2⟩, [.var ⟨"tid", .msg⟩, .var ⟨"sid", .msg⟩]⟩ "j")
                    (.tplt "i" "j")))))))))

/-- restriction equality: "All x y #i. Eq(x, y) @ i ==> x = y" -/
def restriction_equality : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"y", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Eq", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i")
          (.eq (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩)))))

/-- restriction inequality: "All x y #i. Neq(x, y) @ i ==> not(x = y)" -/
def restriction_inequality : Formula :=
  .all ⟨"x", .msg⟩ (
    .all ⟨"y", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Neq", false, 2⟩, [.var ⟨"x", .msg⟩, .var ⟨"y", .msg⟩]⟩ "i")
          (.not (.eq (.var ⟨"x", .msg⟩) (.var ⟨"y", .msg⟩))))))

/-- lemma secret_major_init_side: all-traces
  "(All sid tid oidI oidR somepkR secret someid ltk #i #j.
      SesssionMajorSecretInit(sid, tid, oidI, oidR, somepkR, secret)@#i
      & Honest(someid, ltk, somepkR)@j
      ==> not(Ex #t. K(secret)@t)
    )" -/
def lemma_secret_major_init_side : Formula :=
  .all ⟨"sid", .msg⟩ (
    .all ⟨"tid", .msg⟩ (
      .all ⟨"oidI", .msg⟩ (
        .all ⟨"oidR", .msg⟩ (
          .all ⟨"somepkR", .msg⟩ (
            .all ⟨"secret", .msg⟩ (
              .all ⟨"someid", .msg⟩ (
                .all ⟨"ltk", .msg⟩ (
                  .all ⟨"i", .temp⟩ (
                    .all ⟨"j", .temp⟩ (
                      .imp
                        (.and
                          (.act ⟨⟨"SesssionMajorSecretInit", false, 6⟩, [.var ⟨"sid", .msg⟩, .var ⟨"tid", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"secret", .msg⟩]⟩ "i")
                          (.act ⟨⟨"Honest", false, 3⟩, [.var ⟨"someid", .msg⟩, .var ⟨"ltk", .msg⟩, .var ⟨"somepkR", .msg⟩]⟩ "j"))
                        (.not (.ex ⟨"t", .temp⟩ (
                            .act ⟨⟨"K", true, 1⟩, [.var ⟨"secret", .msg⟩]⟩ "t")))))))))))))

/-- lemma secret_major_resp_side: all-traces
  "(All sid tidR oidI oidR somepkI secret someid ltk #i #j.
      SesssionMajorSecretRespAuth(sid, tidR, oidI, oidR, somepkI, secret)@#i
      & Honest(someid, ltk, somepkI)@j
      ==> not(Ex #t. K(secret)@t)
    )" -/
def lemma_secret_major_resp_side : Formula :=
  .all ⟨"sid", .msg⟩ (
    .all ⟨"tidR", .msg⟩ (
      .all ⟨"oidI", .msg⟩ (
        .all ⟨"oidR", .msg⟩ (
          .all ⟨"somepkI", .msg⟩ (
            .all ⟨"secret", .msg⟩ (
              .all ⟨"someid", .msg⟩ (
                .all ⟨"ltk", .msg⟩ (
                  .all ⟨"i", .temp⟩ (
                    .all ⟨"j", .temp⟩ (
                      .imp
                        (.and
                          (.act ⟨⟨"SesssionMajorSecretRespAuth", false, 6⟩, [.var ⟨"sid", .msg⟩, .var ⟨"tidR", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"secret", .msg⟩]⟩ "i")
                          (.act ⟨⟨"Honest", false, 3⟩, [.var ⟨"someid", .msg⟩, .var ⟨"ltk", .msg⟩, .var ⟨"somepkI", .msg⟩]⟩ "j"))
                        (.not (.ex ⟨"t", .temp⟩ (
                            .act ⟨⟨"K", true, 1⟩, [.var ⟨"secret", .msg⟩]⟩ "t")))))))))))))

/-- lemma secret_major_init_sidePSK: all-traces
  "(All sid tid oidI oidR secret #i.
      SesssionMajorSecretInitPSK(sid, tid, oidI, oidR, secret)@#i
      ==> not(Ex #t. K(secret)@t)
    )" -/
def lemma_secret_major_init_sidePSK : Formula :=
  .all ⟨"sid", .msg⟩ (
    .all ⟨"tid", .msg⟩ (
      .all ⟨"oidI", .msg⟩ (
        .all ⟨"oidR", .msg⟩ (
          .all ⟨"secret", .msg⟩ (
            .all ⟨"i", .temp⟩ (
              .imp
                (.act ⟨⟨"SesssionMajorSecretInitPSK", false, 5⟩, [.var ⟨"sid", .msg⟩, .var ⟨"tid", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"secret", .msg⟩]⟩ "i")
                (.not (.ex ⟨"t", .temp⟩ (
                    .act ⟨⟨"K", true, 1⟩, [.var ⟨"secret", .msg⟩]⟩ "t")))))))))

/-- lemma secret_major_resp_sidePSK: all-traces
  "(All sid tid oidI oidR secret #i.
      SesssionMajorSecretRespPSK(sid, tid, oidI, oidR, secret)@#i
      ==> not(Ex #t. K(secret)@t)
    )" -/
def lemma_secret_major_resp_sidePSK : Formula :=
  .all ⟨"sid", .msg⟩ (
    .all ⟨"tid", .msg⟩ (
      .all ⟨"oidI", .msg⟩ (
        .all ⟨"oidR", .msg⟩ (
          .all ⟨"secret", .msg⟩ (
            .all ⟨"i", .temp⟩ (
              .imp
                (.act ⟨⟨"SesssionMajorSecretRespPSK", false, 5⟩, [.var ⟨"sid", .msg⟩, .var ⟨"tid", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"secret", .msg⟩]⟩ "i")
                (.not (.ex ⟨"t", .temp⟩ (
                    .act ⟨⟨"K", true, 1⟩, [.var ⟨"secret", .msg⟩]⟩ "t")))))))))

/-- lemma secret_major_init_sidePK: all-traces
  "(All sid tid oidI oidR somepkR secret #i.
      SesssionMajorSecretInitPK(sid, tid, oidI, oidR, somepkR, secret)@#i
      ==> not(Ex #t. K(secret)@t)
    )" -/
def lemma_secret_major_init_sidePK : Formula :=
  .all ⟨"sid", .msg⟩ (
    .all ⟨"tid", .msg⟩ (
      .all ⟨"oidI", .msg⟩ (
        .all ⟨"oidR", .msg⟩ (
          .all ⟨"somepkR", .msg⟩ (
            .all ⟨"secret", .msg⟩ (
              .all ⟨"i", .temp⟩ (
                .imp
                  (.act ⟨⟨"SesssionMajorSecretInitPK", false, 6⟩, [.var ⟨"sid", .msg⟩, .var ⟨"tid", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"somepkR", .msg⟩, .var ⟨"secret", .msg⟩]⟩ "i")
                  (.not (.ex ⟨"t", .temp⟩ (
                      .act ⟨⟨"K", true, 1⟩, [.var ⟨"secret", .msg⟩]⟩ "t"))))))))))

/-- lemma secret_major_resp_sidePK: all-traces
  "(All sid tid oidI oidR somepkI secret #i.
      SesssionMajorSecretRespPK(sid, tid, oidI, oidR, somepkI, secret)@#i
      ==> not(Ex #t. K(secret)@t)
    )" -/
def lemma_secret_major_resp_sidePK : Formula :=
  .all ⟨"sid", .msg⟩ (
    .all ⟨"tid", .msg⟩ (
      .all ⟨"oidI", .msg⟩ (
        .all ⟨"oidR", .msg⟩ (
          .all ⟨"somepkI", .msg⟩ (
            .all ⟨"secret", .msg⟩ (
              .all ⟨"i", .temp⟩ (
                .imp
                  (.act ⟨⟨"SesssionMajorSecretRespPK", false, 6⟩, [.var ⟨"sid", .msg⟩, .var ⟨"tid", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"somepkI", .msg⟩, .var ⟨"secret", .msg⟩]⟩ "i")
                  (.not (.ex ⟨"t", .temp⟩ (
                      .act ⟨⟨"K", true, 1⟩, [.var ⟨"secret", .msg⟩]⟩ "t"))))))))))

/-- lemma ResponderAuth: all-traces
  "All tidI oidI oidR pkR ltkR #i #n.
              SuccessChallenge(tidI, oidI, oidR, pkR)@i
              & Honest(oidR,ltkR, pkR)@n
              ==>
              (Ex tidR #j. RunningChallenge(tidR,oidR,ltkR)@j)" -/
def lemma_ResponderAuth : Formula :=
  .all ⟨"tidI", .msg⟩ (
    .all ⟨"oidI", .msg⟩ (
      .all ⟨"oidR", .msg⟩ (
        .all ⟨"pkR", .msg⟩ (
          .all ⟨"ltkR", .msg⟩ (
            .all ⟨"i", .temp⟩ (
              .all ⟨"n", .temp⟩ (
                .imp
                  (.and
                    (.act ⟨⟨"SuccessChallenge", false, 4⟩, [.var ⟨"tidI", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"pkR", .msg⟩]⟩ "i")
                    (.act ⟨⟨"Honest", false, 3⟩, [.var ⟨"oidR", .msg⟩, .var ⟨"ltkR", .msg⟩, .var ⟨"pkR", .msg⟩]⟩ "n"))
                  (.ex ⟨"tidR", .msg⟩ (
                    .ex ⟨"j", .temp⟩ (
                      .act ⟨⟨"RunningChallenge", false, 3⟩, [.var ⟨"tidR", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"ltkR", .msg⟩]⟩ "j"))))))))))

/-- lemma MeasurementAuthSharedPK: all-traces
  "All tidI oidI oidR pkR sig #i.
              ReceiveMeasurementShared(tidI,oidI,oidR,pkR,sig)@i
              ==>
              (Ex tidR ltkR oidAny #j. SendMeasurement(tidR,oidAny, oidR,ltkR,sig)@j & pk(ltkR)=pkR)" -/
def lemma_MeasurementAuthSharedPK : Formula :=
  .all ⟨"tidI", .msg⟩ (
    .all ⟨"oidI", .msg⟩ (
      .all ⟨"oidR", .msg⟩ (
        .all ⟨"pkR", .msg⟩ (
          .all ⟨"sig", .msg⟩ (
            .all ⟨"i", .temp⟩ (
              .imp
                (.act ⟨⟨"ReceiveMeasurementShared", false, 5⟩, [.var ⟨"tidI", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"pkR", .msg⟩, .var ⟨"sig", .msg⟩]⟩ "i")
                (.ex ⟨"tidR", .msg⟩ (
                  .ex ⟨"ltkR", .msg⟩ (
                    .ex ⟨"oidAny", .msg⟩ (
                      .ex ⟨"j", .temp⟩ (
                        .and
                          (.act ⟨⟨"SendMeasurement", false, 5⟩, [.var ⟨"tidR", .msg⟩, .var ⟨"oidAny", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"ltkR", .msg⟩, .var ⟨"sig", .msg⟩]⟩ "j")
                          (.eq (.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .msg⟩]) (.var ⟨"pkR", .msg⟩)))))))))))))

/-- lemma MeasurementAuthCert: all-traces
  "All tidI oidI oidR ltkR pkR sig #i #n.
              ReceiveMeasurement(tidI,oidI,oidR,pkR,sig)@i
              & Honest(oidR,ltkR,pkR)@n
              ==>
              (Ex tidR oidAny #j. SendMeasurement(tidR,oidAny, oidR,ltkR,sig)@j )" -/
def lemma_MeasurementAuthCert : Formula :=
  .all ⟨"tidI", .msg⟩ (
    .all ⟨"oidI", .msg⟩ (
      .all ⟨"oidR", .msg⟩ (
        .all ⟨"ltkR", .msg⟩ (
          .all ⟨"pkR", .msg⟩ (
            .all ⟨"sig", .msg⟩ (
              .all ⟨"i", .temp⟩ (
                .all ⟨"n", .temp⟩ (
                  .imp
                    (.and
                      (.act ⟨⟨"ReceiveMeasurement", false, 5⟩, [.var ⟨"tidI", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"pkR", .msg⟩, .var ⟨"sig", .msg⟩]⟩ "i")
                      (.act ⟨⟨"Honest", false, 3⟩, [.var ⟨"oidR", .msg⟩, .var ⟨"ltkR", .msg⟩, .var ⟨"pkR", .msg⟩]⟩ "n"))
                    (.ex ⟨"tidR", .msg⟩ (
                      .ex ⟨"oidAny", .msg⟩ (
                        .ex ⟨"j", .temp⟩ (
                          .act ⟨⟨"SendMeasurement", false, 5⟩, [.var ⟨"tidR", .msg⟩, .var ⟨"oidAny", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"ltkR", .msg⟩, .var ⟨"sig", .msg⟩]⟩ "j"))))))))))))

/-- lemma MeasurementAuth: all-traces
  "All tidI oidI oidR pkR sig #i.
              ReceiveMeasurement(tidI,oidI,oidR,pkR,sig)@i
              ==>
              (Ex tidR ltkR oidAny #j. SendMeasurement(tidR,oidAny, oidR,ltkR,sig)@j & pk(ltkR)=pkR)
              |
              (Ex oidRAny ltkR #j. j<i & Attacker(oidRAny,ltkR,pkR)@j)" -/
def lemma_MeasurementAuth : Formula :=
  .all ⟨"tidI", .msg⟩ (
    .all ⟨"oidI", .msg⟩ (
      .all ⟨"oidR", .msg⟩ (
        .all ⟨"pkR", .msg⟩ (
          .all ⟨"sig", .msg⟩ (
            .all ⟨"i", .temp⟩ (
              .imp
                (.act ⟨⟨"ReceiveMeasurement", false, 5⟩, [.var ⟨"tidI", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"pkR", .msg⟩, .var ⟨"sig", .msg⟩]⟩ "i")
                (.or
                  (.ex ⟨"tidR", .msg⟩ (
                    .ex ⟨"ltkR", .msg⟩ (
                      .ex ⟨"oidAny", .msg⟩ (
                        .ex ⟨"j", .temp⟩ (
                          .and
                            (.act ⟨⟨"SendMeasurement", false, 5⟩, [.var ⟨"tidR", .msg⟩, .var ⟨"oidAny", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"ltkR", .msg⟩, .var ⟨"sig", .msg⟩]⟩ "j")
                            (.eq (.app ⟨"pk", 1⟩ [.var ⟨"ltkR", .msg⟩]) (.var ⟨"pkR", .msg⟩)))))))
                  (.ex ⟨"oidRAny", .msg⟩ (
                    .ex ⟨"ltkR", .msg⟩ (
                      .ex ⟨"j", .temp⟩ (
                        .and
                          (.tplt "j" "i")
                          (.act ⟨⟨"Attacker", false, 3⟩, [.var ⟨"oidRAny", .msg⟩, .var ⟨"ltkR", .msg⟩, .var ⟨"pkR", .msg⟩]⟩ "j"))))))))))))

/-- lemma MeasurementSanityCheck: exists-trace
  "Ex tid oid oidR pkR sig ltk digest cert #i0 #i1 #i2 #i3 #i4.
    Attacker(oidR, ltk, pkR)@i0
    & ReqStartProt(tid, oid, oidR)@#i1
    & ReceiveDigest(tid, oid,oidR, digest)@#i2
    & ReceiveCertificate(tid, oid, oidR, cert)@#i3
    & ReceiveMeasurement(tid,oid,oidR,pkR,sig)@i4
    & i0<i1 & i1<i2 & i2<i3 & i3<i4
    & not(Ex tidAny ltk #j. SendMeasurement(tidAny, oid, oidR, ltk, sig)@#j)
    & not(Ex tidAny nonce #j. SendChallenge(tidAny, oid, oidR, nonce)@#j)
    & not(Ex tidAny digest1 #j. SendDigest(tidAny, oid, oidR, digest1)@#j)
    & not(Ex tidAny digest1 #j. SendCertificate(tidAny, oid, oidR, digest1)@#j)
    & not(Ex tidAny sidAny #j. IStartKEX(sidAny, tidAny, oid, oidR)@#j)
    & not(Ex tidAny sidAny #j. SendEncapsulatedCertificate(sidAny, tidAny, oid, oidR)@#j)
    & not(Ex tidAny sidAny #j. SendEncapsulatedDigest(sidAny, tidAny, oid, oidR)@#j)
    & (All tid1 tid2 oid1 oid2 oidR1 oidR2 d1 d2 #x #y. ReceiveDigest(tid1,oid1,oidR1,d1)@#x & ReceiveDigest(tid2,oid2,oidR2,d2)@#y ==> #x=#y)
    & (All tid1 tid2 oid1 oid2 oidR1 oidR2 c1 c2 #x #y. ReceiveCertificate(tid1,oid1,oidR1,c1)@#x & ReceiveCertificate(tid2,oid2,oidR2,c2)@#y ==> #x=#y)" -/
def lemma_MeasurementSanityCheck : Formula :=
  .ex ⟨"tid", .msg⟩ (
    .ex ⟨"oid", .msg⟩ (
      .ex ⟨"oidR", .msg⟩ (
        .ex ⟨"pkR", .msg⟩ (
          .ex ⟨"sig", .msg⟩ (
            .ex ⟨"ltk", .msg⟩ (
              .ex ⟨"digest", .msg⟩ (
                .ex ⟨"cert", .msg⟩ (
                  .ex ⟨"i0", .temp⟩ (
                    .ex ⟨"i1", .temp⟩ (
                      .ex ⟨"i2", .temp⟩ (
                        .ex ⟨"i3", .temp⟩ (
                          .ex ⟨"i4", .temp⟩ (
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
                                                              (.act ⟨⟨"Attacker", false, 3⟩, [.var ⟨"oidR", .msg⟩, .var ⟨"ltk", .msg⟩, .var ⟨"pkR", .msg⟩]⟩ "i0")
                                                              (.act ⟨⟨"ReqStartProt", false, 3⟩, [.var ⟨"tid", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "i1"))
                                                            (.act ⟨⟨"ReceiveDigest", false, 4⟩, [.var ⟨"tid", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"digest", .msg⟩]⟩ "i2"))
                                                          (.act ⟨⟨"ReceiveCertificate", false, 4⟩, [.var ⟨"tid", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"cert", .msg⟩]⟩ "i3"))
                                                        (.act ⟨⟨"ReceiveMeasurement", false, 5⟩, [.var ⟨"tid", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"pkR", .msg⟩, .var ⟨"sig", .msg⟩]⟩ "i4"))
                                                      (.tplt "i0" "i1"))
                                                    (.tplt "i1" "i2"))
                                                  (.tplt "i2" "i3"))
                                                (.tplt "i3" "i4"))
                                              (.not (.ex ⟨"tidAny", .msg⟩ (
                                                  .ex ⟨"ltk", .msg⟩ (
                                                    .ex ⟨"j", .temp⟩ (
                                                      .act ⟨⟨"SendMeasurement", false, 5⟩, [.var ⟨"tidAny", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"ltk", .msg⟩, .var ⟨"sig", .msg⟩]⟩ "j"))))))
                                            (.not (.ex ⟨"tidAny", .msg⟩ (
                                                .ex ⟨"nonce", .msg⟩ (
                                                  .ex ⟨"j", .temp⟩ (
                                                    .act ⟨⟨"SendChallenge", false, 4⟩, [.var ⟨"tidAny", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"nonce", .msg⟩]⟩ "j"))))))
                                          (.not (.ex ⟨"tidAny", .msg⟩ (
                                              .ex ⟨"digest1", .msg⟩ (
                                                .ex ⟨"j", .temp⟩ (
                                                  .act ⟨⟨"SendDigest", false, 4⟩, [.var ⟨"tidAny", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"digest1", .msg⟩]⟩ "j"))))))
                                        (.not (.ex ⟨"tidAny", .msg⟩ (
                                            .ex ⟨"digest1", .msg⟩ (
                                              .ex ⟨"j", .temp⟩ (
                                                .act ⟨⟨"SendCertificate", false, 4⟩, [.var ⟨"tidAny", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"digest1", .msg⟩]⟩ "j"))))))
                                      (.not (.ex ⟨"tidAny", .msg⟩ (
                                          .ex ⟨"sidAny", .msg⟩ (
                                            .ex ⟨"j", .temp⟩ (
                                              .act ⟨⟨"IStartKEX", false, 4⟩, [.var ⟨"sidAny", .msg⟩, .var ⟨"tidAny", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "j"))))))
                                    (.not (.ex ⟨"tidAny", .msg⟩ (
                                        .ex ⟨"sidAny", .msg⟩ (
                                          .ex ⟨"j", .temp⟩ (
                                            .act ⟨⟨"SendEncapsulatedCertificate", false, 4⟩, [.var ⟨"sidAny", .msg⟩, .var ⟨"tidAny", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "j"))))))
                                  (.not (.ex ⟨"tidAny", .msg⟩ (
                                      .ex ⟨"sidAny", .msg⟩ (
                                        .ex ⟨"j", .temp⟩ (
                                          .act ⟨⟨"SendEncapsulatedDigest", false, 4⟩, [.var ⟨"sidAny", .msg⟩, .var ⟨"tidAny", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "j"))))))
                                (.all ⟨"tid1", .msg⟩ (
                                  .all ⟨"tid2", .msg⟩ (
                                    .all ⟨"oid1", .msg⟩ (
                                      .all ⟨"oid2", .msg⟩ (
                                        .all ⟨"oidR1", .msg⟩ (
                                          .all ⟨"oidR2", .msg⟩ (
                                            .all ⟨"d1", .msg⟩ (
                                              .all ⟨"d2", .msg⟩ (
                                                .all ⟨"x", .temp⟩ (
                                                  .all ⟨"y", .temp⟩ (
                                                    .imp
                                                      (.and
                                                        (.act ⟨⟨"ReceiveDigest", false, 4⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"d1", .msg⟩]⟩ "x")
                                                        (.act ⟨⟨"ReceiveDigest", false, 4⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"d2", .msg⟩]⟩ "y"))
                                                      (.tpeq "x" "y")))))))))))))
                              (.all ⟨"tid1", .msg⟩ (
                                .all ⟨"tid2", .msg⟩ (
                                  .all ⟨"oid1", .msg⟩ (
                                    .all ⟨"oid2", .msg⟩ (
                                      .all ⟨"oidR1", .msg⟩ (
                                        .all ⟨"oidR2", .msg⟩ (
                                          .all ⟨"c1", .msg⟩ (
                                            .all ⟨"c2", .msg⟩ (
                                              .all ⟨"x", .temp⟩ (
                                                .all ⟨"y", .temp⟩ (
                                                  .imp
                                                    (.and
                                                      (.act ⟨⟨"ReceiveCertificate", false, 4⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"c1", .msg⟩]⟩ "x")
                                                      (.act ⟨⟨"ReceiveCertificate", false, 4⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"c2", .msg⟩]⟩ "y"))
                                                    (.tpeq "x" "y")))))))))))))))))))))))))

/-- lemma resp_authentication_before_finish: all-traces
  "(All sidI tidI oidI oidR ltkR somepkR #i #j.
      CommitBeforeFinish(sidI, tidI, oidI, oidR, somepkR) @j
      & Honest(oidR, ltkR, somepkR)@i
      ==> (Ex someoidI sidR tidR #t. RunningBeforeFinish(sidR, tidR, someoidI, oidR, somepkR)@t & t<j)
      )" -/
def lemma_resp_authentication_before_finish : Formula :=
  .all ⟨"sidI", .msg⟩ (
    .all ⟨"tidI", .msg⟩ (
      .all ⟨"oidI", .msg⟩ (
        .all ⟨"oidR", .msg⟩ (
          .all ⟨"ltkR", .msg⟩ (
            .all ⟨"somepkR", .msg⟩ (
              .all ⟨"i", .temp⟩ (
                .all ⟨"j", .temp⟩ (
                  .imp
                    (.and
                      (.act ⟨⟨"CommitBeforeFinish", false, 5⟩, [.var ⟨"sidI", .msg⟩, .var ⟨"tidI", .msg⟩, .var ⟨"oidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"somepkR", .msg⟩]⟩ "j")
                      (.act ⟨⟨"Honest", false, 3⟩, [.var ⟨"oidR", .msg⟩, .var ⟨"ltkR", .msg⟩, .var ⟨"somepkR", .msg⟩]⟩ "i"))
                    (.ex ⟨"someoidI", .msg⟩ (
                      .ex ⟨"sidR", .msg⟩ (
                        .ex ⟨"tidR", .msg⟩ (
                          .ex ⟨"t", .temp⟩ (
                            .and
                              (.act ⟨⟨"RunningBeforeFinish", false, 5⟩, [.var ⟨"sidR", .msg⟩, .var ⟨"tidR", .msg⟩, .var ⟨"someoidI", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"somepkR", .msg⟩]⟩ "t")
                              (.tplt "t" "j"))))))))))))))

/-- lemma resp_authentication_at_finish: all-traces
  "(All sid1 tid1 pkI somepk secret someid ltk transcript role #i #j.
      Commit(sid1, tid1, pkI, somepk, secret, transcript, role) @j
      & Honest(someid, ltk, somepk)@i
      ==> (Ex sid2 tid2 role2 #t. Running(sid2, tid2, somepk, secret, transcript,role2)@t & t<j)
    )" -/
def lemma_resp_authentication_at_finish : Formula :=
  .all ⟨"sid1", .msg⟩ (
    .all ⟨"tid1", .msg⟩ (
      .all ⟨"pkI", .msg⟩ (
        .all ⟨"somepk", .msg⟩ (
          .all ⟨"secret", .msg⟩ (
            .all ⟨"someid", .msg⟩ (
              .all ⟨"ltk", .msg⟩ (
                .all ⟨"transcript", .msg⟩ (
                  .all ⟨"role", .msg⟩ (
                    .all ⟨"i", .temp⟩ (
                      .all ⟨"j", .temp⟩ (
                        .imp
                          (.and
                            (.act ⟨⟨"Commit", false, 7⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"pkI", .msg⟩, .var ⟨"somepk", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role", .msg⟩]⟩ "j")
                            (.act ⟨⟨"Honest", false, 3⟩, [.var ⟨"someid", .msg⟩, .var ⟨"ltk", .msg⟩, .var ⟨"somepk", .msg⟩]⟩ "i"))
                          (.ex ⟨"sid2", .msg⟩ (
                            .ex ⟨"tid2", .msg⟩ (
                              .ex ⟨"role2", .msg⟩ (
                                .ex ⟨"t", .temp⟩ (
                                  .and
                                    (.act ⟨⟨"Running", false, 6⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"somepk", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role2", .msg⟩]⟩ "t")
                                    (.tplt "t" "j")))))))))))))))))

/-- lemma mutual_authentication_weak: all-traces
  "(All sid1 tid1 pk1 somepk secret someid ltk transcript role #i #j.
      CommitMutAuth(sid1, tid1, pk1, somepk, secret, transcript, role) @j
      & Honest(someid, ltk, somepk)@i
      ==> (Ex sid2 tid2 partnerpk role2 #t. t<j &
          RunningMutAuth(sid2, tid2, somepk, partnerpk, secret, transcript,role2)@t)
    )" -/
def lemma_mutual_authentication_weak : Formula :=
  .all ⟨"sid1", .msg⟩ (
    .all ⟨"tid1", .msg⟩ (
      .all ⟨"pk1", .msg⟩ (
        .all ⟨"somepk", .msg⟩ (
          .all ⟨"secret", .msg⟩ (
            .all ⟨"someid", .msg⟩ (
              .all ⟨"ltk", .msg⟩ (
                .all ⟨"transcript", .msg⟩ (
                  .all ⟨"role", .msg⟩ (
                    .all ⟨"i", .temp⟩ (
                      .all ⟨"j", .temp⟩ (
                        .imp
                          (.and
                            (.act ⟨⟨"CommitMutAuth", false, 7⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"pk1", .msg⟩, .var ⟨"somepk", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role", .msg⟩]⟩ "j")
                            (.act ⟨⟨"Honest", false, 3⟩, [.var ⟨"someid", .msg⟩, .var ⟨"ltk", .msg⟩, .var ⟨"somepk", .msg⟩]⟩ "i"))
                          (.ex ⟨"sid2", .msg⟩ (
                            .ex ⟨"tid2", .msg⟩ (
                              .ex ⟨"partnerpk", .msg⟩ (
                                .ex ⟨"role2", .msg⟩ (
                                  .ex ⟨"t", .temp⟩ (
                                    .and
                                      (.tplt "t" "j")
                                      (.act ⟨⟨"RunningMutAuth", false, 7⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"somepk", .msg⟩, .var ⟨"partnerpk", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role2", .msg⟩]⟩ "t"))))))))))))))))))

/-- lemma mutual_authentication: all-traces
  "(All sid1 tid1 pk1 somepk secret someid ltk transcript role #i #j.
      CommitMutAuth(sid1, tid1, pk1, somepk, secret, transcript, role) @j
      & Honest(someid, ltk, somepk)@i
      ==> (Ex sid2 tid2 role2 #t. t<j & not(role=role2) &
          RunningMutAuth(sid2, tid2, somepk, pk1, secret, transcript,role2)@t )
    )" -/
def lemma_mutual_authentication : Formula :=
  .all ⟨"sid1", .msg⟩ (
    .all ⟨"tid1", .msg⟩ (
      .all ⟨"pk1", .msg⟩ (
        .all ⟨"somepk", .msg⟩ (
          .all ⟨"secret", .msg⟩ (
            .all ⟨"someid", .msg⟩ (
              .all ⟨"ltk", .msg⟩ (
                .all ⟨"transcript", .msg⟩ (
                  .all ⟨"role", .msg⟩ (
                    .all ⟨"i", .temp⟩ (
                      .all ⟨"j", .temp⟩ (
                        .imp
                          (.and
                            (.act ⟨⟨"CommitMutAuth", false, 7⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"pk1", .msg⟩, .var ⟨"somepk", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role", .msg⟩]⟩ "j")
                            (.act ⟨⟨"Honest", false, 3⟩, [.var ⟨"someid", .msg⟩, .var ⟨"ltk", .msg⟩, .var ⟨"somepk", .msg⟩]⟩ "i"))
                          (.ex ⟨"sid2", .msg⟩ (
                            .ex ⟨"tid2", .msg⟩ (
                              .ex ⟨"role2", .msg⟩ (
                                .ex ⟨"t", .temp⟩ (
                                  .and
                                    (.and
                                      (.tplt "t" "j")
                                      (.not (.eq (.var ⟨"role", .msg⟩) (.var ⟨"role2", .msg⟩))))
                                    (.act ⟨⟨"RunningMutAuth", false, 7⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"somepk", .msg⟩, .var ⟨"pk1", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role2", .msg⟩]⟩ "t")))))))))))))))))

/-- lemma mutual_authentication_weakPSK: all-traces
  "(All sid1 tid1 secret transcript role #j.
      CommitMutAuthPSK(sid1, tid1, secret, transcript, role) @j
      ==> (Ex sid2 tid2 role2 #t. t<j &
          RunningMutAuthPSK(sid2, tid2, secret, transcript, role2)@t)
    )" -/
def lemma_mutual_authentication_weakPSK : Formula :=
  .all ⟨"sid1", .msg⟩ (
    .all ⟨"tid1", .msg⟩ (
      .all ⟨"secret", .msg⟩ (
        .all ⟨"transcript", .msg⟩ (
          .all ⟨"role", .msg⟩ (
            .all ⟨"j", .temp⟩ (
              .imp
                (.act ⟨⟨"CommitMutAuthPSK", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role", .msg⟩]⟩ "j")
                (.ex ⟨"sid2", .msg⟩ (
                  .ex ⟨"tid2", .msg⟩ (
                    .ex ⟨"role2", .msg⟩ (
                      .ex ⟨"t", .temp⟩ (
                        .and
                          (.tplt "t" "j")
                          (.act ⟨⟨"RunningMutAuthPSK", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role2", .msg⟩]⟩ "t"))))))))))))

/-- lemma mutual_authenticationPSK: all-traces
  "(All sid1 tid1 secret transcript role #j.
      CommitMutAuthPSK(sid1, tid1, secret, transcript, role) @j
      ==> (Ex sid2 tid2 role2 #t. t<j & not(role=role2) &
          RunningMutAuthPSK(sid2, tid2, secret, transcript, role2)@t)
    )" -/
def lemma_mutual_authenticationPSK : Formula :=
  .all ⟨"sid1", .msg⟩ (
    .all ⟨"tid1", .msg⟩ (
      .all ⟨"secret", .msg⟩ (
        .all ⟨"transcript", .msg⟩ (
          .all ⟨"role", .msg⟩ (
            .all ⟨"j", .temp⟩ (
              .imp
                (.act ⟨⟨"CommitMutAuthPSK", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role", .msg⟩]⟩ "j")
                (.ex ⟨"sid2", .msg⟩ (
                  .ex ⟨"tid2", .msg⟩ (
                    .ex ⟨"role2", .msg⟩ (
                      .ex ⟨"t", .temp⟩ (
                        .and
                          (.and
                            (.tplt "t" "j")
                            (.not (.eq (.var ⟨"role", .msg⟩) (.var ⟨"role2", .msg⟩))))
                          (.act ⟨⟨"RunningMutAuthPSK", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role2", .msg⟩]⟩ "t"))))))))))))

/-- lemma mutual_authentication_PK: all-traces
  "(All sid1 tid1 pk1 pk2 secret transcript role#j.
      CommitMutAuthPK(sid1, tid1, pk1, pk2, secret, transcript, role) @j
      ==> (Ex sid2 tid2 role2 #t. t<j & not(role=role2)  &
          RunningMutAuthPK(sid2, tid2, pk2, pk1, secret, transcript,role2)@t)
    )" -/
def lemma_mutual_authentication_PK : Formula :=
  .all ⟨"sid1", .msg⟩ (
    .all ⟨"tid1", .msg⟩ (
      .all ⟨"pk1", .msg⟩ (
        .all ⟨"pk2", .msg⟩ (
          .all ⟨"secret", .msg⟩ (
            .all ⟨"transcript", .msg⟩ (
              .all ⟨"role", .msg⟩ (
                .all ⟨"j", .temp⟩ (
                  .imp
                    (.act ⟨⟨"CommitMutAuthPK", false, 7⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"pk1", .msg⟩, .var ⟨"pk2", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role", .msg⟩]⟩ "j")
                    (.ex ⟨"sid2", .msg⟩ (
                      .ex ⟨"tid2", .msg⟩ (
                        .ex ⟨"role2", .msg⟩ (
                          .ex ⟨"t", .temp⟩ (
                            .and
                              (.and
                                (.tplt "t" "j")
                                (.not (.eq (.var ⟨"role", .msg⟩) (.var ⟨"role2", .msg⟩))))
                              (.act ⟨⟨"RunningMutAuthPK", false, 7⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"pk2", .msg⟩, .var ⟨"pk1", .msg⟩, .var ⟨"secret", .msg⟩, .var ⟨"transcript", .msg⟩, .var ⟨"role2", .msg⟩]⟩ "t"))))))))))))))

/-- lemma Attack_Responder_Requester_Mode_Switch: exists-trace
  "Ex sid1 sid2 tid1 tid2 oid oidR secrt #i #i1 #i2 #i3 #j1 #j2 .
    ReqStartProt(tid1,oid,oidR)@#i
    & ReqKeyExchangeCert(sid1,tid1, oid, oidR)@#i1
    & RespKeyExchangeCert(sid2,tid2, oid, oidR,secrt)@j1
    & ReqAcceptKeyExchangeCert(sid1,tid1, oid, oidR,secrt)@i2
    & ReqRequestPSKFinish(sid1,tid1, oid, oidR,secrt)@i3
    & RespAcceptPSKFinish(sid2,tid2, oid, oidR,secrt)@j2
    & not(Ex someoid ltk pk1 #t. Attacker(someoid,ltk, pk1)@t)
    & not(Ex #k. NotLoopOptions()@k)
    & not(Ex #k. NoNewCert()@k)
    & (All tid1 tid2 oidI1 oidI2 oidR1 oidR2 #x #y. RespStartProt(tid1,oidI1,oidR1)@#x & RespStartProt(tid2,oidI2,oidR2)@#y ==> #x=#y)
    & (All tid1 tid2 oid1 oid2 oidR1 oidR2 #x #y. ReqStartProt(tid1,oid1,oidR1)@#x & ReqStartProt(tid2,oid2,oidR2)@#y ==> #x=#y)
    & (All sid1 sid2 oid1 oid2 tid1 tid2 oidR1 oidR2 #x #y. RStartKEX(sid1,tid1,oid1,oidR1)@#x & RStartKEX(sid2,tid2,oid2,oidR2)@#y ==> #x=#y)
    & (All sid1 sid2 oid1 oid2 tid1 tid2 oidR1 oidR2 #x #y. IStartKEX(sid1,tid1,oid1,oidR1)@#x & IStartKEX(sid2,tid2,oid2,oidR2)@#y ==> #x=#y)
    & (All sid1 sid2 tid1 tid2 oid1 oid2 oidR1 oidR2 #x #y. ReqKeyExchangeCert(sid1,tid1,oid1,oidR1)@#x & ReqKeyExchangeCert(sid2,tid2,oid2,oidR2)@#y ==> #x=#y)
    & (All sid1 sid2 tid1 tid2 oid1 oid2 oidR1 oidR2 s1 s2#x #y. RespKeyExchangeCert(sid1,tid1,oid1,oidR1,s1)@#x & RespKeyExchangeCert(sid2,tid2,oid2,oidR2,s2)@#y ==> #x=#y)
    & (All sid1 sid2 tid1 tid2 oid1 oid2 oidR1 oidR2 s1 s2 #x #y. ReqAcceptKeyExchangeCert(sid1,tid1,oid1,oidR1,s1)@#x & ReqAcceptKeyExchangeCert(sid2,tid2,oid2,oidR2,s2)@#y ==> #x=#y)
    & (All sid1 sid2 tid1 tid2 oid1 oid2 oidR1 oidR2 s1 s2 #x #y. ReqRequestPSKFinish(sid1,tid1,oid1,oidR1,s1)@#x & ReqRequestPSKFinish(sid2,tid2,oid2,oidR2,s2)@#y ==> #x=#y)
    & (All sid1 sid2 tid1 tid2 oid1 oid2 oidR1 oidR2 s1 s2 #x #y. RespAcceptPSKFinish(sid1,tid1,oid1,oidR1,s1)@#x & RespAcceptPSKFinish(sid2,tid2,oid2,oidR2,s2)@#y ==> #x=#y)
    & (All tid1 tid2 oidI1 oidI2 oidR1 oidR2 #x #y. RequestCertificate(tid1,oidI1,oidR1)@#x & RequestCertificate(tid2,oidI2,oidR2)@#y ==> #x=#y)
    & (All tid1 tid2 oidI1 oidI2 oidR1 oidR2 c1 c2 #x #y. SendCertificate(tid1,oidI1,oidR1,c1)@#x & SendCertificate(tid2,oidI2,oidR2,c2)@#y ==> #x=#y)
    & (All tid1 tid2 oidI1 oidI2 oidR1 oidR2 #x #y. RequestDigest(tid1,oidI1,oidR1)@#x & RequestDigest(tid2,oidI2,oidR2)@#y ==> #x=#y)
    & (All tid1 tid2 oidI1 oidI2 oidR1 oidR2 c1 c2 #x #y. SendDigest(tid1,oidI1,oidR1,c1)@#x & SendDigest(tid2,oidI2,oidR2,c2)@#y ==> #x=#y)
    & (All tid1 tid2 oidI1 oidI2 oidR1 oidR2 c1 c2 #x #y. ReceiveDigest(tid1,oidI1,oidR1,c1)@#x & ReceiveDigest(tid2,oidI2,oidR2,c2)@#y ==> #x=#y)" -/
def lemma_Attack_Responder_Requester_Mode_Switch : Formula :=
  .ex ⟨"sid1", .msg⟩ (
    .ex ⟨"sid2", .msg⟩ (
      .ex ⟨"tid1", .msg⟩ (
        .ex ⟨"tid2", .msg⟩ (
          .ex ⟨"oid", .msg⟩ (
            .ex ⟨"oidR", .msg⟩ (
              .ex ⟨"secrt", .msg⟩ (
                .ex ⟨"i", .temp⟩ (
                  .ex ⟨"i1", .temp⟩ (
                    .ex ⟨"i2", .temp⟩ (
                      .ex ⟨"i3", .temp⟩ (
                        .ex ⟨"j1", .temp⟩ (
                          .ex ⟨"j2", .temp⟩ (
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
                                                                        (.act ⟨⟨"ReqStartProt", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "i")
                                                                        (.act ⟨⟨"ReqKeyExchangeCert", false, 4⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "i1"))
                                                                      (.act ⟨⟨"RespKeyExchangeCert", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"secrt", .msg⟩]⟩ "j1"))
                                                                    (.act ⟨⟨"ReqAcceptKeyExchangeCert", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"secrt", .msg⟩]⟩ "i2"))
                                                                  (.act ⟨⟨"ReqRequestPSKFinish", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"secrt", .msg⟩]⟩ "i3"))
                                                                (.act ⟨⟨"RespAcceptPSKFinish", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"secrt", .msg⟩]⟩ "j2"))
                                                              (.not (.ex ⟨"someoid", .msg⟩ (
                                                                  .ex ⟨"ltk", .msg⟩ (
                                                                    .ex ⟨"pk1", .msg⟩ (
                                                                      .ex ⟨"t", .temp⟩ (
                                                                        .act ⟨⟨"Attacker", false, 3⟩, [.var ⟨"someoid", .msg⟩, .var ⟨"ltk", .msg⟩, .var ⟨"pk1", .msg⟩]⟩ "t")))))))
                                                            (.not (.ex ⟨"k", .temp⟩ (
                                                                .act ⟨⟨"NotLoopOptions", false, 0⟩, []⟩ "k"))))
                                                          (.not (.ex ⟨"k", .temp⟩ (
                                                              .act ⟨⟨"NoNewCert", false, 0⟩, []⟩ "k"))))
                                                        (.all ⟨"tid1", .msg⟩ (
                                                          .all ⟨"tid2", .msg⟩ (
                                                            .all ⟨"oidI1", .msg⟩ (
                                                              .all ⟨"oidI2", .msg⟩ (
                                                                .all ⟨"oidR1", .msg⟩ (
                                                                  .all ⟨"oidR2", .msg⟩ (
                                                                    .all ⟨"x", .temp⟩ (
                                                                      .all ⟨"y", .temp⟩ (
                                                                        .imp
                                                                          (.and
                                                                            (.act ⟨⟨"RespStartProt", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                                            (.act ⟨⟨"RespStartProt", false, 3⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                                          (.tpeq "x" "y")))))))))))
                                                      (.all ⟨"tid1", .msg⟩ (
                                                        .all ⟨"tid2", .msg⟩ (
                                                          .all ⟨"oid1", .msg⟩ (
                                                            .all ⟨"oid2", .msg⟩ (
                                                              .all ⟨"oidR1", .msg⟩ (
                                                                .all ⟨"oidR2", .msg⟩ (
                                                                  .all ⟨"x", .temp⟩ (
                                                                    .all ⟨"y", .temp⟩ (
                                                                      .imp
                                                                        (.and
                                                                          (.act ⟨⟨"ReqStartProt", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                                          (.act ⟨⟨"ReqStartProt", false, 3⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                                        (.tpeq "x" "y")))))))))))
                                                    (.all ⟨"sid1", .msg⟩ (
                                                      .all ⟨"sid2", .msg⟩ (
                                                        .all ⟨"oid1", .msg⟩ (
                                                          .all ⟨"oid2", .msg⟩ (
                                                            .all ⟨"tid1", .msg⟩ (
                                                              .all ⟨"tid2", .msg⟩ (
                                                                .all ⟨"oidR1", .msg⟩ (
                                                                  .all ⟨"oidR2", .msg⟩ (
                                                                    .all ⟨"x", .temp⟩ (
                                                                      .all ⟨"y", .temp⟩ (
                                                                        .imp
                                                                          (.and
                                                                            (.act ⟨⟨"RStartKEX", false, 4⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                                            (.act ⟨⟨"RStartKEX", false, 4⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                                          (.tpeq "x" "y")))))))))))))
                                                  (.all ⟨"sid1", .msg⟩ (
                                                    .all ⟨"sid2", .msg⟩ (
                                                      .all ⟨"oid1", .msg⟩ (
                                                        .all ⟨"oid2", .msg⟩ (
                                                          .all ⟨"tid1", .msg⟩ (
                                                            .all ⟨"tid2", .msg⟩ (
                                                              .all ⟨"oidR1", .msg⟩ (
                                                                .all ⟨"oidR2", .msg⟩ (
                                                                  .all ⟨"x", .temp⟩ (
                                                                    .all ⟨"y", .temp⟩ (
                                                                      .imp
                                                                        (.and
                                                                          (.act ⟨⟨"IStartKEX", false, 4⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                                          (.act ⟨⟨"IStartKEX", false, 4⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                                        (.tpeq "x" "y")))))))))))))
                                                (.all ⟨"sid1", .msg⟩ (
                                                  .all ⟨"sid2", .msg⟩ (
                                                    .all ⟨"tid1", .msg⟩ (
                                                      .all ⟨"tid2", .msg⟩ (
                                                        .all ⟨"oid1", .msg⟩ (
                                                          .all ⟨"oid2", .msg⟩ (
                                                            .all ⟨"oidR1", .msg⟩ (
                                                              .all ⟨"oidR2", .msg⟩ (
                                                                .all ⟨"x", .temp⟩ (
                                                                  .all ⟨"y", .temp⟩ (
                                                                    .imp
                                                                      (.and
                                                                        (.act ⟨⟨"ReqKeyExchangeCert", false, 4⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                                        (.act ⟨⟨"ReqKeyExchangeCert", false, 4⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                                      (.tpeq "x" "y")))))))))))))
                                              (.all ⟨"sid1", .msg⟩ (
                                                .all ⟨"sid2", .msg⟩ (
                                                  .all ⟨"tid1", .msg⟩ (
                                                    .all ⟨"tid2", .msg⟩ (
                                                      .all ⟨"oid1", .msg⟩ (
                                                        .all ⟨"oid2", .msg⟩ (
                                                          .all ⟨"oidR1", .msg⟩ (
                                                            .all ⟨"oidR2", .msg⟩ (
                                                              .all ⟨"s1", .msg⟩ (
                                                                .all ⟨"s2", .msg⟩ (
                                                                  .all ⟨"x", .temp⟩ (
                                                                    .all ⟨"y", .temp⟩ (
                                                                      .imp
                                                                        (.and
                                                                          (.act ⟨⟨"RespKeyExchangeCert", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"s1", .msg⟩]⟩ "x")
                                                                          (.act ⟨⟨"RespKeyExchangeCert", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"s2", .msg⟩]⟩ "y"))
                                                                        (.tpeq "x" "y")))))))))))))))
                                            (.all ⟨"sid1", .msg⟩ (
                                              .all ⟨"sid2", .msg⟩ (
                                                .all ⟨"tid1", .msg⟩ (
                                                  .all ⟨"tid2", .msg⟩ (
                                                    .all ⟨"oid1", .msg⟩ (
                                                      .all ⟨"oid2", .msg⟩ (
                                                        .all ⟨"oidR1", .msg⟩ (
                                                          .all ⟨"oidR2", .msg⟩ (
                                                            .all ⟨"s1", .msg⟩ (
                                                              .all ⟨"s2", .msg⟩ (
                                                                .all ⟨"x", .temp⟩ (
                                                                  .all ⟨"y", .temp⟩ (
                                                                    .imp
                                                                      (.and
                                                                        (.act ⟨⟨"ReqAcceptKeyExchangeCert", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"s1", .msg⟩]⟩ "x")
                                                                        (.act ⟨⟨"ReqAcceptKeyExchangeCert", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"s2", .msg⟩]⟩ "y"))
                                                                      (.tpeq "x" "y")))))))))))))))
                                          (.all ⟨"sid1", .msg⟩ (
                                            .all ⟨"sid2", .msg⟩ (
                                              .all ⟨"tid1", .msg⟩ (
                                                .all ⟨"tid2", .msg⟩ (
                                                  .all ⟨"oid1", .msg⟩ (
                                                    .all ⟨"oid2", .msg⟩ (
                                                      .all ⟨"oidR1", .msg⟩ (
                                                        .all ⟨"oidR2", .msg⟩ (
                                                          .all ⟨"s1", .msg⟩ (
                                                            .all ⟨"s2", .msg⟩ (
                                                              .all ⟨"x", .temp⟩ (
                                                                .all ⟨"y", .temp⟩ (
                                                                  .imp
                                                                    (.and
                                                                      (.act ⟨⟨"ReqRequestPSKFinish", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"s1", .msg⟩]⟩ "x")
                                                                      (.act ⟨⟨"ReqRequestPSKFinish", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"s2", .msg⟩]⟩ "y"))
                                                                    (.tpeq "x" "y")))))))))))))))
                                        (.all ⟨"sid1", .msg⟩ (
                                          .all ⟨"sid2", .msg⟩ (
                                            .all ⟨"tid1", .msg⟩ (
                                              .all ⟨"tid2", .msg⟩ (
                                                .all ⟨"oid1", .msg⟩ (
                                                  .all ⟨"oid2", .msg⟩ (
                                                    .all ⟨"oidR1", .msg⟩ (
                                                      .all ⟨"oidR2", .msg⟩ (
                                                        .all ⟨"s1", .msg⟩ (
                                                          .all ⟨"s2", .msg⟩ (
                                                            .all ⟨"x", .temp⟩ (
                                                              .all ⟨"y", .temp⟩ (
                                                                .imp
                                                                  (.and
                                                                    (.act ⟨⟨"RespAcceptPSKFinish", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"s1", .msg⟩]⟩ "x")
                                                                    (.act ⟨⟨"RespAcceptPSKFinish", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"s2", .msg⟩]⟩ "y"))
                                                                  (.tpeq "x" "y")))))))))))))))
                                      (.all ⟨"tid1", .msg⟩ (
                                        .all ⟨"tid2", .msg⟩ (
                                          .all ⟨"oidI1", .msg⟩ (
                                            .all ⟨"oidI2", .msg⟩ (
                                              .all ⟨"oidR1", .msg⟩ (
                                                .all ⟨"oidR2", .msg⟩ (
                                                  .all ⟨"x", .temp⟩ (
                                                    .all ⟨"y", .temp⟩ (
                                                      .imp
                                                        (.and
                                                          (.act ⟨⟨"RequestCertificate", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                          (.act ⟨⟨"RequestCertificate", false, 3⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                        (.tpeq "x" "y")))))))))))
                                    (.all ⟨"tid1", .msg⟩ (
                                      .all ⟨"tid2", .msg⟩ (
                                        .all ⟨"oidI1", .msg⟩ (
                                          .all ⟨"oidI2", .msg⟩ (
                                            .all ⟨"oidR1", .msg⟩ (
                                              .all ⟨"oidR2", .msg⟩ (
                                                .all ⟨"c1", .msg⟩ (
                                                  .all ⟨"c2", .msg⟩ (
                                                    .all ⟨"x", .temp⟩ (
                                                      .all ⟨"y", .temp⟩ (
                                                        .imp
                                                          (.and
                                                            (.act ⟨⟨"SendCertificate", false, 4⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"c1", .msg⟩]⟩ "x")
                                                            (.act ⟨⟨"SendCertificate", false, 4⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"c2", .msg⟩]⟩ "y"))
                                                          (.tpeq "x" "y")))))))))))))
                                  (.all ⟨"tid1", .msg⟩ (
                                    .all ⟨"tid2", .msg⟩ (
                                      .all ⟨"oidI1", .msg⟩ (
                                        .all ⟨"oidI2", .msg⟩ (
                                          .all ⟨"oidR1", .msg⟩ (
                                            .all ⟨"oidR2", .msg⟩ (
                                              .all ⟨"x", .temp⟩ (
                                                .all ⟨"y", .temp⟩ (
                                                  .imp
                                                    (.and
                                                      (.act ⟨⟨"RequestDigest", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                      (.act ⟨⟨"RequestDigest", false, 3⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                    (.tpeq "x" "y")))))))))))
                                (.all ⟨"tid1", .msg⟩ (
                                  .all ⟨"tid2", .msg⟩ (
                                    .all ⟨"oidI1", .msg⟩ (
                                      .all ⟨"oidI2", .msg⟩ (
                                        .all ⟨"oidR1", .msg⟩ (
                                          .all ⟨"oidR2", .msg⟩ (
                                            .all ⟨"c1", .msg⟩ (
                                              .all ⟨"c2", .msg⟩ (
                                                .all ⟨"x", .temp⟩ (
                                                  .all ⟨"y", .temp⟩ (
                                                    .imp
                                                      (.and
                                                        (.act ⟨⟨"SendDigest", false, 4⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"c1", .msg⟩]⟩ "x")
                                                        (.act ⟨⟨"SendDigest", false, 4⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"c2", .msg⟩]⟩ "y"))
                                                      (.tpeq "x" "y")))))))))))))
                              (.all ⟨"tid1", .msg⟩ (
                                .all ⟨"tid2", .msg⟩ (
                                  .all ⟨"oidI1", .msg⟩ (
                                    .all ⟨"oidI2", .msg⟩ (
                                      .all ⟨"oidR1", .msg⟩ (
                                        .all ⟨"oidR2", .msg⟩ (
                                          .all ⟨"c1", .msg⟩ (
                                            .all ⟨"c2", .msg⟩ (
                                              .all ⟨"x", .temp⟩ (
                                                .all ⟨"y", .temp⟩ (
                                                  .imp
                                                    (.and
                                                      (.act ⟨⟨"ReceiveDigest", false, 4⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"c1", .msg⟩]⟩ "x")
                                                      (.act ⟨⟨"ReceiveDigest", false, 4⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"c2", .msg⟩]⟩ "y"))
                                                    (.tpeq "x" "y")))))))))))))))))))))))))

/-- lemma Attack_Session_Mode_Switch: exists-trace
  "Ex sid2 tid2 oid oidR secrt #j1 #j2.
      RespKeyExchangeCert(sid2,tid2, oid, oidR,secrt)@j1
    & RespAcceptPSKFinish(sid2,tid2, oid, oidR,secrt)@j2
    & not(Ex someoid ltk pk1 #t. Attacker(someoid,ltk, pk1)@t)
    & not(Ex #k. NotLoopOptions()@k)
    & not(Ex #k. NoOldCert()@k)
    & not(Ex tid1 #k. ReqStartProt(tid1,oid,oidR)@#k)
    & not(Ex sid1 tid1 oid1 oidR1 #t. ReqKeyExchangeCert(sid1,tid1,oid1,oidR1)@t)
    & not(Ex sid1 tid1 oid1 oidR1 s1#t. ReqAcceptKeyExchangeCert(sid1,tid1,oid1,oidR1,s1)@t)
    & (All tid1 tid2 oidI1 oidI2 oidR1 oidR2 #x #y. RespStartProt(tid1,oidI1,oidR1)@#x & RespStartProt(tid2,oidI2,oidR2)@#y ==> #x=#y)
    & (All tid1 tid2 oid1 oid2 oidR1 oidR2 #x #y. ReqStartProt(tid1,oid1,oidR1)@#x & ReqStartProt(tid2,oid2,oidR2)@#y ==> #x=#y)
    & (All sid1 sid2 oid1 oid2 tid1 tid2 oidR1 oidR2 #x #y. IStartKEX(sid1,tid1,oid1,oidR1)@#x & IStartKEX(sid2,tid2,oid2,oidR2)@#y ==> #x=#y)
    & (All sid1 sid2 oid1 oid2 tid1 tid2 oidR1 oidR2 #x #y. RStartKEX(sid1,tid1,oid1,oidR1)@#x & RStartKEX(sid2,tid2,oid2,oidR2)@#y ==> #x=#y)
    & (All sid1 sid2 tid1 tid2 oid1 oid2 oidR1 oidR2 #x #y. ReqKeyExchangeCert(sid1,tid1,oid1,oidR1)@#x & ReqKeyExchangeCert(sid2,tid2,oid2,oidR2)@#y ==> #x=#y)
    & (All sid1 sid2 tid1 tid2 oid1 oid2 oidR1 oidR2 s1 s2#x #y. RespKeyExchangeCert(sid1,tid1,oid1,oidR1,s1)@#x & RespKeyExchangeCert(sid2,tid2,oid2,oidR2,s2)@#y ==> #x=#y)
    & (All sid1 sid2 tid1 tid2 oid1 oid2 oidR1 oidR2 s1 s2 #x #y. ReqAcceptKeyExchangeCert(sid1,tid1,oid1,oidR1,s1)@#x & ReqAcceptKeyExchangeCert(sid2,tid2,oid2,oidR2,s2)@#y ==> #x=#y)
    & (All sid1 sid2 tid1 tid2 oid1 oid2 oidR1 oidR2 s1 s2 #x #y. ReqRequestPSKFinish(sid1,tid1,oid1,oidR1,s1)@#x & ReqRequestPSKFinish(sid2,tid2,oid2,oidR2,s2)@#y ==> #x=#y)
    & (All sid1 sid2 tid1 tid2 oid1 oid2 oidR1 oidR2 s1 s2 #x #y. RespAcceptPSKFinish(sid1,tid1,oid1,oidR1,s1)@#x & RespAcceptPSKFinish(sid2,tid2,oid2,oidR2,s2)@#y ==> #x=#y)
    & (All tid1 tid2 oidI1 oidI2 oidR1 oidR2 #x #y. RequestCertificate(tid1,oidI1,oidR1)@#x & RequestCertificate(tid2,oidI2,oidR2)@#y ==> #x=#y)
    & (All tid1 tid2 oidI1 oidI2 oidR1 oidR2 c1 c2 #x #y. SendCertificate(tid1,oidI1,oidR1,c1)@#x & SendCertificate(tid2,oidI2,oidR2,c2)@#y ==> #x=#y)
    & (All tid1 tid2 oidI1 oidI2 oidR1 oidR2 c1 c2 #x #y. SendDigest(tid1,oidI1,oidR1,c1)@#x & SendDigest(tid2,oidI2,oidR2,c2)@#y ==> #x=#y)" -/
def lemma_Attack_Session_Mode_Switch : Formula :=
  .ex ⟨"sid2", .msg⟩ (
    .ex ⟨"tid2", .msg⟩ (
      .ex ⟨"oid", .msg⟩ (
        .ex ⟨"oidR", .msg⟩ (
          .ex ⟨"secrt", .msg⟩ (
            .ex ⟨"j1", .temp⟩ (
              .ex ⟨"j2", .temp⟩ (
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
                                                      (.act ⟨⟨"RespKeyExchangeCert", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"secrt", .msg⟩]⟩ "j1")
                                                      (.act ⟨⟨"RespAcceptPSKFinish", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩, .var ⟨"secrt", .msg⟩]⟩ "j2"))
                                                    (.not (.ex ⟨"someoid", .msg⟩ (
                                                        .ex ⟨"ltk", .msg⟩ (
                                                          .ex ⟨"pk1", .msg⟩ (
                                                            .ex ⟨"t", .temp⟩ (
                                                              .act ⟨⟨"Attacker", false, 3⟩, [.var ⟨"someoid", .msg⟩, .var ⟨"ltk", .msg⟩, .var ⟨"pk1", .msg⟩]⟩ "t")))))))
                                                  (.not (.ex ⟨"k", .temp⟩ (
                                                      .act ⟨⟨"NotLoopOptions", false, 0⟩, []⟩ "k"))))
                                                (.not (.ex ⟨"k", .temp⟩ (
                                                    .act ⟨⟨"NoOldCert", false, 0⟩, []⟩ "k"))))
                                              (.not (.ex ⟨"tid1", .msg⟩ (
                                                  .ex ⟨"k", .temp⟩ (
                                                    .act ⟨⟨"ReqStartProt", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oid", .msg⟩, .var ⟨"oidR", .msg⟩]⟩ "k")))))
                                            (.not (.ex ⟨"sid1", .msg⟩ (
                                                .ex ⟨"tid1", .msg⟩ (
                                                  .ex ⟨"oid1", .msg⟩ (
                                                    .ex ⟨"oidR1", .msg⟩ (
                                                      .ex ⟨"t", .temp⟩ (
                                                        .act ⟨⟨"ReqKeyExchangeCert", false, 4⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "t"))))))))
                                          (.not (.ex ⟨"sid1", .msg⟩ (
                                              .ex ⟨"tid1", .msg⟩ (
                                                .ex ⟨"oid1", .msg⟩ (
                                                  .ex ⟨"oidR1", .msg⟩ (
                                                    .ex ⟨"s1", .msg⟩ (
                                                      .ex ⟨"t", .temp⟩ (
                                                        .act ⟨⟨"ReqAcceptKeyExchangeCert", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"s1", .msg⟩]⟩ "t")))))))))
                                        (.all ⟨"tid1", .msg⟩ (
                                          .all ⟨"tid2", .msg⟩ (
                                            .all ⟨"oidI1", .msg⟩ (
                                              .all ⟨"oidI2", .msg⟩ (
                                                .all ⟨"oidR1", .msg⟩ (
                                                  .all ⟨"oidR2", .msg⟩ (
                                                    .all ⟨"x", .temp⟩ (
                                                      .all ⟨"y", .temp⟩ (
                                                        .imp
                                                          (.and
                                                            (.act ⟨⟨"RespStartProt", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                            (.act ⟨⟨"RespStartProt", false, 3⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                          (.tpeq "x" "y")))))))))))
                                      (.all ⟨"tid1", .msg⟩ (
                                        .all ⟨"tid2", .msg⟩ (
                                          .all ⟨"oid1", .msg⟩ (
                                            .all ⟨"oid2", .msg⟩ (
                                              .all ⟨"oidR1", .msg⟩ (
                                                .all ⟨"oidR2", .msg⟩ (
                                                  .all ⟨"x", .temp⟩ (
                                                    .all ⟨"y", .temp⟩ (
                                                      .imp
                                                        (.and
                                                          (.act ⟨⟨"ReqStartProt", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                          (.act ⟨⟨"ReqStartProt", false, 3⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                        (.tpeq "x" "y")))))))))))
                                    (.all ⟨"sid1", .msg⟩ (
                                      .all ⟨"sid2", .msg⟩ (
                                        .all ⟨"oid1", .msg⟩ (
                                          .all ⟨"oid2", .msg⟩ (
                                            .all ⟨"tid1", .msg⟩ (
                                              .all ⟨"tid2", .msg⟩ (
                                                .all ⟨"oidR1", .msg⟩ (
                                                  .all ⟨"oidR2", .msg⟩ (
                                                    .all ⟨"x", .temp⟩ (
                                                      .all ⟨"y", .temp⟩ (
                                                        .imp
                                                          (.and
                                                            (.act ⟨⟨"IStartKEX", false, 4⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                            (.act ⟨⟨"IStartKEX", false, 4⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                          (.tpeq "x" "y")))))))))))))
                                  (.all ⟨"sid1", .msg⟩ (
                                    .all ⟨"sid2", .msg⟩ (
                                      .all ⟨"oid1", .msg⟩ (
                                        .all ⟨"oid2", .msg⟩ (
                                          .all ⟨"tid1", .msg⟩ (
                                            .all ⟨"tid2", .msg⟩ (
                                              .all ⟨"oidR1", .msg⟩ (
                                                .all ⟨"oidR2", .msg⟩ (
                                                  .all ⟨"x", .temp⟩ (
                                                    .all ⟨"y", .temp⟩ (
                                                      .imp
                                                        (.and
                                                          (.act ⟨⟨"RStartKEX", false, 4⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                          (.act ⟨⟨"RStartKEX", false, 4⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                        (.tpeq "x" "y")))))))))))))
                                (.all ⟨"sid1", .msg⟩ (
                                  .all ⟨"sid2", .msg⟩ (
                                    .all ⟨"tid1", .msg⟩ (
                                      .all ⟨"tid2", .msg⟩ (
                                        .all ⟨"oid1", .msg⟩ (
                                          .all ⟨"oid2", .msg⟩ (
                                            .all ⟨"oidR1", .msg⟩ (
                                              .all ⟨"oidR2", .msg⟩ (
                                                .all ⟨"x", .temp⟩ (
                                                  .all ⟨"y", .temp⟩ (
                                                    .imp
                                                      (.and
                                                        (.act ⟨⟨"ReqKeyExchangeCert", false, 4⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                                        (.act ⟨⟨"ReqKeyExchangeCert", false, 4⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                                      (.tpeq "x" "y")))))))))))))
                              (.all ⟨"sid1", .msg⟩ (
                                .all ⟨"sid2", .msg⟩ (
                                  .all ⟨"tid1", .msg⟩ (
                                    .all ⟨"tid2", .msg⟩ (
                                      .all ⟨"oid1", .msg⟩ (
                                        .all ⟨"oid2", .msg⟩ (
                                          .all ⟨"oidR1", .msg⟩ (
                                            .all ⟨"oidR2", .msg⟩ (
                                              .all ⟨"s1", .msg⟩ (
                                                .all ⟨"s2", .msg⟩ (
                                                  .all ⟨"x", .temp⟩ (
                                                    .all ⟨"y", .temp⟩ (
                                                      .imp
                                                        (.and
                                                          (.act ⟨⟨"RespKeyExchangeCert", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"s1", .msg⟩]⟩ "x")
                                                          (.act ⟨⟨"RespKeyExchangeCert", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"s2", .msg⟩]⟩ "y"))
                                                        (.tpeq "x" "y")))))))))))))))
                            (.all ⟨"sid1", .msg⟩ (
                              .all ⟨"sid2", .msg⟩ (
                                .all ⟨"tid1", .msg⟩ (
                                  .all ⟨"tid2", .msg⟩ (
                                    .all ⟨"oid1", .msg⟩ (
                                      .all ⟨"oid2", .msg⟩ (
                                        .all ⟨"oidR1", .msg⟩ (
                                          .all ⟨"oidR2", .msg⟩ (
                                            .all ⟨"s1", .msg⟩ (
                                              .all ⟨"s2", .msg⟩ (
                                                .all ⟨"x", .temp⟩ (
                                                  .all ⟨"y", .temp⟩ (
                                                    .imp
                                                      (.and
                                                        (.act ⟨⟨"ReqAcceptKeyExchangeCert", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"s1", .msg⟩]⟩ "x")
                                                        (.act ⟨⟨"ReqAcceptKeyExchangeCert", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"s2", .msg⟩]⟩ "y"))
                                                      (.tpeq "x" "y")))))))))))))))
                          (.all ⟨"sid1", .msg⟩ (
                            .all ⟨"sid2", .msg⟩ (
                              .all ⟨"tid1", .msg⟩ (
                                .all ⟨"tid2", .msg⟩ (
                                  .all ⟨"oid1", .msg⟩ (
                                    .all ⟨"oid2", .msg⟩ (
                                      .all ⟨"oidR1", .msg⟩ (
                                        .all ⟨"oidR2", .msg⟩ (
                                          .all ⟨"s1", .msg⟩ (
                                            .all ⟨"s2", .msg⟩ (
                                              .all ⟨"x", .temp⟩ (
                                                .all ⟨"y", .temp⟩ (
                                                  .imp
                                                    (.and
                                                      (.act ⟨⟨"ReqRequestPSKFinish", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"s1", .msg⟩]⟩ "x")
                                                      (.act ⟨⟨"ReqRequestPSKFinish", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"s2", .msg⟩]⟩ "y"))
                                                    (.tpeq "x" "y")))))))))))))))
                        (.all ⟨"sid1", .msg⟩ (
                          .all ⟨"sid2", .msg⟩ (
                            .all ⟨"tid1", .msg⟩ (
                              .all ⟨"tid2", .msg⟩ (
                                .all ⟨"oid1", .msg⟩ (
                                  .all ⟨"oid2", .msg⟩ (
                                    .all ⟨"oidR1", .msg⟩ (
                                      .all ⟨"oidR2", .msg⟩ (
                                        .all ⟨"s1", .msg⟩ (
                                          .all ⟨"s2", .msg⟩ (
                                            .all ⟨"x", .temp⟩ (
                                              .all ⟨"y", .temp⟩ (
                                                .imp
                                                  (.and
                                                    (.act ⟨⟨"RespAcceptPSKFinish", false, 5⟩, [.var ⟨"sid1", .msg⟩, .var ⟨"tid1", .msg⟩, .var ⟨"oid1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"s1", .msg⟩]⟩ "x")
                                                    (.act ⟨⟨"RespAcceptPSKFinish", false, 5⟩, [.var ⟨"sid2", .msg⟩, .var ⟨"tid2", .msg⟩, .var ⟨"oid2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"s2", .msg⟩]⟩ "y"))
                                                  (.tpeq "x" "y")))))))))))))))
                      (.all ⟨"tid1", .msg⟩ (
                        .all ⟨"tid2", .msg⟩ (
                          .all ⟨"oidI1", .msg⟩ (
                            .all ⟨"oidI2", .msg⟩ (
                              .all ⟨"oidR1", .msg⟩ (
                                .all ⟨"oidR2", .msg⟩ (
                                  .all ⟨"x", .temp⟩ (
                                    .all ⟨"y", .temp⟩ (
                                      .imp
                                        (.and
                                          (.act ⟨⟨"RequestCertificate", false, 3⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI1", .msg⟩, .var ⟨"oidR1", .msg⟩]⟩ "x")
                                          (.act ⟨⟨"RequestCertificate", false, 3⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI2", .msg⟩, .var ⟨"oidR2", .msg⟩]⟩ "y"))
                                        (.tpeq "x" "y")))))))))))
                    (.all ⟨"tid1", .msg⟩ (
                      .all ⟨"tid2", .msg⟩ (
                        .all ⟨"oidI1", .msg⟩ (
                          .all ⟨"oidI2", .msg⟩ (
                            .all ⟨"oidR1", .msg⟩ (
                              .all ⟨"oidR2", .msg⟩ (
                                .all ⟨"c1", .msg⟩ (
                                  .all ⟨"c2", .msg⟩ (
                                    .all ⟨"x", .temp⟩ (
                                      .all ⟨"y", .temp⟩ (
                                        .imp
                                          (.and
                                            (.act ⟨⟨"SendCertificate", false, 4⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"c1", .msg⟩]⟩ "x")
                                            (.act ⟨⟨"SendCertificate", false, 4⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"c2", .msg⟩]⟩ "y"))
                                          (.tpeq "x" "y")))))))))))))
                  (.all ⟨"tid1", .msg⟩ (
                    .all ⟨"tid2", .msg⟩ (
                      .all ⟨"oidI1", .msg⟩ (
                        .all ⟨"oidI2", .msg⟩ (
                          .all ⟨"oidR1", .msg⟩ (
                            .all ⟨"oidR2", .msg⟩ (
                              .all ⟨"c1", .msg⟩ (
                                .all ⟨"c2", .msg⟩ (
                                  .all ⟨"x", .temp⟩ (
                                    .all ⟨"y", .temp⟩ (
                                      .imp
                                        (.and
                                          (.act ⟨⟨"SendDigest", false, 4⟩, [.var ⟨"tid1", .msg⟩, .var ⟨"oidI1", .msg⟩, .var ⟨"oidR1", .msg⟩, .var ⟨"c1", .msg⟩]⟩ "x")
                                          (.act ⟨⟨"SendDigest", false, 4⟩, [.var ⟨"tid2", .msg⟩, .var ⟨"oidI2", .msg⟩, .var ⟨"oidR2", .msg⟩, .var ⟨"c2", .msg⟩]⟩ "y"))
                                        (.tpeq "x" "y")))))))))))))))))))

/-- theory SPDM -/
def thy : Theory where
  name := "SPDM"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"sign", 2⟩, ⟨"verify", 3⟩, ⟨"pk", 1⟩, ⟨"true", 0⟩, ⟨"union", 2⟩, ⟨"h", 1⟩, ⟨"exp", 2⟩, ⟨"mult", 2⟩, ⟨"inv", 1⟩, ⟨"one", 0⟩, ⟨"DH_neutral", 0⟩, ⟨"senc", 2⟩, ⟨"sdec", 2⟩, ⟨"sid", 2⟩, ⟨"hkdf", 4⟩, ⟨"hmac", 2⟩, ⟨"sencAppData", 2⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .app ⟨"true", 0⟩ []⟩,
    ⟨.app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.1", .msg⟩]⟩,
    ⟨.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.1", .msg⟩]⟩,
    ⟨.app ⟨"mult", 2⟩ [.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"one", 0⟩ []], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"inv", 1⟩ [.var ⟨"x.1", .msg⟩]], .app ⟨"one", 0⟩ []⟩,
    ⟨.app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"one", 0⟩ []], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"exp", 2⟩ [.app ⟨"DH_neutral", 0⟩ [], .var ⟨"x.1", .msg⟩], .app ⟨"DH_neutral", 0⟩ []⟩,
    ⟨.app ⟨"sdec", 2⟩ [.app ⟨"senc", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩}
  rules := {rule_CreateRootCert, rule_createDevice, rule_sharePSK, rule_sharePK, rule_A_getCertHonest, rule_getCertAttacker, rule_I_Version_FirstRequest, rule_R_Version_FirstResponse, rule_I_Capabilities_Request, rule_R_Capabilities_Response, rule_I_Algorithms_Request, rule_R_Algorithms_Response, rule_I_Algorithms_ProcessResponse, rule_I_Digest_Request, rule_R_Digest_Response, rule_I_Digest_ReceiveUnknownDigest, rule_I_Digest_ReceiveKnownDigest, rule_I_Certificate_Request, rule_I_Certificate_Request_new, rule_R_Certificate_Response, rule_I_Certificate_ProcessAndVerify, rule_I_Challenge_Request, rule_R_Challenge_Response, rule_I_Challenge_ProcessAndVerify, rule_I_Measurement_Request, rule_R_Measurement_Response, rule_I_Measurement_ProcessAndVerify, rule_I_MeasurementSharedPK_Request, rule_I_MeasurementSharedPK_ProcessAndVerify, rule_I_Spawn_new_Session, rule_R_Spawn_new_Session, rule_I_KE_Request, rule_R_KE_Response, rule_I_KE_ProcessAndVerify, rule_I_DeliverEncap_SendDigest, rule_R_EncapsResponseAck_RecvDigestGetCertificate, rule_I_DeliverEncap_SendCertificate, rule_R_EncapsResponseAck_RecvCertificate, rule_I_AuthWithOldCert_BeforeFinish, rule_R_AuthWithOldCert_BeforeFinish, rule_I_Finish_Request, rule_R_Finish_Response, rule_I_Finish_ProcessAndVerify, rule_I_FinishMutualAuth_Request, rule_R_FinishMutualAuth_Response, rule_I_FinishMutualAuth_ProcessAndVerify, rule_I_PSK_Request, rule_R_PSK_Response_WithoutNonce, rule_I_PSK_ProcessAndVerify, rule_R_PSK_Response_withNonce, rule_I_PSK_ProcessAndVerify_withNonce, rule_I_PSK_Finish, rule_R_FinishPSK_Response, rule_I_FinishMutualAuth_ProcessAndVerifyPSK, rule_I_KE_RequestPK, rule_R_KE_ResponsePK, rule_I_KE_ProcessAndVerifyPK, rule_I_FinishMutualAuth_RequestPK, rule_R_FinishMutualAuth_ResponsePK, rule_I_FinishMutualAuth_ProcessAndVerifyPK, rule_Send_Message, rule_Receive_Message, rule_I_KeyUpdateVerify_RequestInitKey, rule_R_KeyUpdateVerify_ResponseInitKey, rule_I_KeyUpdateVerify_RequestAllKey, rule_R_KeyUpdateVerify_ResponseAllKey, rule_R_KeyUpdateEncap_ResponseRespKey, rule_I_KeyUpdateEncapAck_RequestRespKey, rule_I_SessionEnd_Request, rule_R_SessionEndAck_Response, rule_I_SessionEndAck_Process}
  restrictions := {restriction_OneSharedPSK, restriction_OneSharedPK, restriction_OneCertificate, restriction_SingleRootCert, restriction_resetGetVersionInit, restriction_updateKey, restriction_singleKeyUpdate, restriction_rep_endSession, restriction_init_endSession, restriction_equality, restriction_inequality}
  lemmata := {.forallTrace "secret_major_init_side" lemma_secret_major_init_side, .forallTrace "secret_major_resp_side" lemma_secret_major_resp_side, .forallTrace "secret_major_init_sidePSK" lemma_secret_major_init_sidePSK, .forallTrace "secret_major_resp_sidePSK" lemma_secret_major_resp_sidePSK, .forallTrace "secret_major_init_sidePK" lemma_secret_major_init_sidePK, .forallTrace "secret_major_resp_sidePK" lemma_secret_major_resp_sidePK, .forallTrace "ResponderAuth" lemma_ResponderAuth, .forallTrace "MeasurementAuthSharedPK" lemma_MeasurementAuthSharedPK, .forallTrace "MeasurementAuthCert" lemma_MeasurementAuthCert, .forallTrace "MeasurementAuth" lemma_MeasurementAuth, .existsTrace "MeasurementSanityCheck" lemma_MeasurementSanityCheck, .forallTrace "resp_authentication_before_finish" lemma_resp_authentication_before_finish, .forallTrace "resp_authentication_at_finish" lemma_resp_authentication_at_finish, .forallTrace "mutual_authentication_weak" lemma_mutual_authentication_weak, .forallTrace "mutual_authentication" lemma_mutual_authentication, .forallTrace "mutual_authentication_weakPSK" lemma_mutual_authentication_weakPSK, .forallTrace "mutual_authenticationPSK" lemma_mutual_authenticationPSK, .forallTrace "mutual_authentication_PK" lemma_mutual_authentication_PK, .existsTrace "Attack_Responder_Requester_Mode_Switch" lemma_Attack_Responder_Requester_Mode_Switch, .existsTrace "Attack_Session_Mode_Switch" lemma_Attack_Session_Mode_Switch}

/-! ## Lemma library -/

def U (a b : Term) : Term := .app ⟨"union", 2⟩ [a, b]

def ul : List Term → Term
  | [] => .const (.pub "NULL")
  | [a] => a
  | a :: as => U a (ul as)

def flatU : Term → List Term
  | .app ⟨"union", 2⟩ [a, b] => flatU a ++ flatU b
  | t => [t]

theorem U_assoc : ∀ {a b c : Term}, a.wellSorted thy.sig → b.wellSorted thy.sig → c.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → c.sort ≼ .msg → EqE thy.equations thy.sig (U (U a b) c) (U a (U b c)) := by
  intro a b c ha hb hc hsa hsb hsc
  have h := EqE.ax (E := thy.equations) (sig := thy.sig)
    ⟨U (U (.var ⟨"x.1", .msg⟩) (.var ⟨"x.2", .msg⟩)) (.var ⟨"x.3", .msg⟩), U (.var ⟨"x.1", .msg⟩) (U (.var ⟨"x.2", .msg⟩) (.var ⟨"x.3", .msg⟩))⟩
    (Subst.ofList [(⟨"x.1", .msg⟩, a), (⟨"x.2", .msg⟩, b), (⟨"x.3", .msg⟩, c)])
    (by simp [thy, U]) (by simp [Equation.wellSorted, U, Term.wellSorted, thy])
    (Subst.wellSorted_ofList _ (by simp [ha, hb, hc, hsa, hsb, hsc]))
  simpa [U] using h

theorem U_comm : ∀ {a b : Term}, a.wellSorted thy.sig → b.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → EqE thy.equations thy.sig (U a b) (U b a) := by
  intro a b ha hb hsa hsb
  have h := EqE.ax (E := thy.equations) (sig := thy.sig)
    ⟨U (.var ⟨"x.1", .msg⟩) (.var ⟨"x.2", .msg⟩), U (.var ⟨"x.2", .msg⟩) (.var ⟨"x.1", .msg⟩)⟩
    (Subst.ofList [(⟨"x.1", .msg⟩, a), (⟨"x.2", .msg⟩, b)])
    (by simp [thy, U]) (by simp [Equation.wellSorted, U, Term.wellSorted, thy])
    (Subst.wellSorted_ofList _ (by simp [ha, hb, hsa, hsb]))
  simpa [U] using h

theorem U_ws : ∀ {a b : Term}, a.wellSorted thy.sig → b.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → (U a b).wellSorted thy.sig := by
  intro a b ha hb hsa hsb
  unfold U
  rw [Term.wellSorted_app]
  refine ⟨by simp [thy], rfl, ?_⟩
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact ⟨hsa, ha⟩
  · exact ⟨hsb, hb⟩

theorem U_cong : ∀ {a a' b b' : Term}, EqE thy.equations thy.sig a a' → EqE thy.equations thy.sig b b' → a.wellSorted thy.sig → a'.wellSorted thy.sig → b.wellSorted thy.sig → b'.wellSorted thy.sig → a.sort ≼ .msg → a'.sort ≼ .msg → b.sort ≼ .msg → b'.sort ≼ .msg → EqE thy.equations thy.sig (U a b) (U a' b') := by
  intro a a' b b' ha hb hwa hwa' hwb hwb' hsa hsa' hsb hsb'
  exact EqE.app ⟨"union", 2⟩ (.cons ha (.cons hb .nil)) (U_ws hwa hwb hsa hsb) (U_ws hwa' hwb' hsa' hsb')

def Good (t : Term) : Prop := t.wellSorted thy.sig ∧ t.sort ≼ .msg

theorem ul_good : ∀ l : List Term, l ≠ [] → (∀ a ∈ l, Good a) → Good (ul l) := by
  intro l
  induction l with
  | nil => intro hn; contradiction
  | cons a l ih =>
    intro hn h
    have ha : Good a := h a (by simp)
    have hl : ∀ b ∈ l, Good b := fun b hb => h b (by simp [hb])
    cases l with
    | nil => exact ha
    | cons b l =>
      have hg : Good (ul (b :: l)) := ih (by simp) hl
      exact ⟨U_ws ha.1 hg.1 ha.2 hg.2, rfl⟩

theorem ul_ws : ∀ l : List Term, (∀ a ∈ l, Good a) → (ul l).wellSorted thy.sig := by
  intro l h
  cases l with
  | nil => simp [ul]
  | cons a l => exact (ul_good (a :: l) (by simp) h).1

theorem ul_perm : ∀ {l l' : List Term}, l.Perm l' → (∀ a ∈ l, Good a) → EqE thy.equations thy.sig (ul l) (ul l') := by
  intro l l' hp
  induction hp with
  | nil => intro h; exact EqE.refl _
  | cons a hp ih =>
    intro h
    rename_i l l'
    have ha : Good a := h a (by simp)
    have hl : ∀ b ∈ l, Good b := fun b hb => h b (by simp [hb])
    cases l with
    | nil =>
      have he : [] = l' := hp.nil_eq
      subst l'
      exact EqE.refl _
    | cons b l =>
      cases l' with
      | nil => have hn := hp.length_eq; simp at hn
      | cons c l' =>
        have hg : Good (ul (b :: l)) := ul_good (b :: l) (by simp) hl
        have hg' : Good (ul (c :: l')) := by
          apply ul_good (c :: l') (by simp)
          intro d hd
          exact hl d ((hp.mem_iff).2 hd)
        exact U_cong (EqE.refl a) (ih hl) ha.1 ha.1 hg.1 hg'.1 ha.2 ha.2 hg.2 hg'.2
  | swap x y l =>
    intro h
    have hx : Good x := h x (by simp)
    have hy : Good y := h y (by simp)
    cases l with
    | nil => exact U_comm hy.1 hx.1 hy.2 hx.2
    | cons z l =>
      have hl : ∀ b ∈ z :: l, Good b := fun b hb => h b (by simp [hb])
      have hg : Good (ul (z :: l)) := ul_good (z :: l) (by simp) hl
      have hxy : Good (U x y) := ⟨U_ws hx.1 hy.1 hx.2 hy.2, rfl⟩
      have hyx : Good (U y x) := ⟨U_ws hy.1 hx.1 hy.2 hx.2, rfl⟩
      exact EqE.trans (EqE.symm (U_assoc hy.1 hx.1 hg.1 hy.2 hx.2 hg.2))
        (EqE.trans (U_cong (U_comm hy.1 hx.1 hy.2 hx.2) (EqE.refl _) hyx.1 hxy.1 hg.1 hg.1 hyx.2 hxy.2 hg.2 hg.2)
          (U_assoc hx.1 hy.1 hg.1 hx.2 hy.2 hg.2))
  | trans hp hp' ih ih' =>
    intro h
    apply EqE.trans (ih h)
    apply ih'
    intro a ha
    exact h a ((hp.mem_iff).2 ha)

theorem ul_append : ∀ (a : Term) (l : List Term) (b : Term) (m : List Term), (∀ x ∈ a :: l, Good x) → (∀ x ∈ b :: m, Good x) → EqE thy.equations thy.sig (ul ((a :: l) ++ (b :: m))) (U (ul (a :: l)) (ul (b :: m))) := by
  intro a l
  induction l generalizing a with
  | nil => intro b m h1 h2; exact EqE.refl _
  | cons c l ih =>
    intro b m h1 h2
    have ha : Good a := h1 a (by simp)
    have hl : ∀ x ∈ c :: l, Good x := fun x hx => h1 x (by simp [hx])
    have hg : Good (ul (c :: l)) := ul_good (c :: l) (by simp) hl
    have hgb : Good (ul (b :: m)) := ul_good (b :: m) (by simp) h2
    have hga : Good (ul ((c :: l) ++ (b :: m))) := by
      apply ul_good _ (by simp)
      intro x hx
      rcases (List.mem_append.1 hx) with hx | hx
      · exact hl x hx
      · exact h2 x hx
    exact EqE.trans (U_cong (EqE.refl a) (ih c b m hl h2) ha.1 ha.1
        hga.1 (U_ws hg.1 hgb.1 hg.2 hgb.2) ha.2 ha.2 hga.2 rfl)
      (EqE.symm (U_assoc ha.1 hg.1 hgb.1 ha.2 hg.2 hgb.2))

theorem flatU_good_ne : ∀ t : Term, Good t → (∀ a ∈ flatU t, Good a) ∧ flatU t ≠ [] := by
  intro t
  refine Term.rec (motive_1 := fun t => Good t → (∀ a ∈ flatU t, Good a) ∧ flatU t ≠ [])
    (motive_2 := fun args => ∀ t ∈ args, Good t → (∀ a ∈ flatU t, Good a) ∧ flatU t ≠ [])
    ?_ ?_ ?_ ?_ ?_ t
  · intro c h
    constructor
    · intro a ha
      simp [flatU] at ha
      subst a
      exact h
    · simp [flatU]
  · intro v h
    constructor
    · intro a ha
      simp [flatU] at ha
      subst a
      exact h
    · simp [flatU]
  · intro f args ih h
    cases args with
    | nil =>
      constructor
      · intro a ha
        simp [flatU] at ha
        subst a
        exact h
      · simp [flatU]
    | cons a args =>
      cases args with
      | nil =>
        constructor
        · intro x hx
          simp [flatU] at hx
          subst x
          exact h
        · simp [flatU]
      | cons b args =>
        cases args with
        | cons c args =>
          constructor
          · intro x hx
            simp [flatU] at hx
            subst x
            exact h
          · simp [flatU]
        | nil =>
          by_cases hf : f = ⟨"union", 2⟩
          · subst f
            have hw := (Term.wellSorted_app _ _ _).1 h.1
            have ha : Good a := ⟨(hw.2.2 a (by simp)).2, (hw.2.2 a (by simp)).1⟩
            have hb : Good b := ⟨(hw.2.2 b (by simp)).2, (hw.2.2 b (by simp)).1⟩
            have iha := ih a (by simp) ha
            have ihb := ih b (by simp) hb
            constructor
            · intro x hx
              simp only [flatU] at hx
              rcases List.mem_append.1 hx with hx | hx
              · exact iha.1 x hx
              · exact ihb.1 x hx
            · simp only [flatU]
              intro hn
              have hz := List.append_eq_nil_iff.1 hn
              exact iha.2 hz.1
          · constructor
            · intro x hx
              simp [flatU, hf] at hx
              subst x
              exact h
            · simp [flatU, hf]
  · intro t ht
    exact False.elim (by simp at ht)
  · intro head tail ihhead ihtail t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

theorem ul_append_ne : ∀ {l₁ l₂ : List Term}, l₁ ≠ [] → l₂ ≠ [] → (∀ x ∈ l₁, Good x) → (∀ x ∈ l₂, Good x) → EqE thy.equations thy.sig (ul (l₁ ++ l₂)) (U (ul l₁) (ul l₂)) := by
  intro l₁ l₂ hn₁ hn₂ h₁ h₂
  cases l₁ with
  | nil => exact (hn₁ rfl).elim
  | cons a l =>
    cases l₂ with
    | nil => exact (hn₂ rfl).elim
    | cons b m => exact ul_append a l b m h₁ h₂

theorem flatU_normal : ∀ t : Term, Good t → EqE thy.equations thy.sig t (ul (flatU t)) := by
  intro t
  refine Term.rec (motive_1 := fun t => Good t → EqE thy.equations thy.sig t (ul (flatU t)))
    (motive_2 := fun args => ∀ t ∈ args, Good t → EqE thy.equations thy.sig t (ul (flatU t)))
    ?_ ?_ ?_ ?_ ?_ t
  · intro c h; exact EqE.refl _
  · intro v h; exact EqE.refl _
  · intro f args ih h
    cases args with
    | nil => simp only [flatU]; exact EqE.refl _
    | cons a args =>
      cases args with
      | nil => simp only [flatU]; exact EqE.refl _
      | cons b args =>
        cases args with
        | cons c args => simp only [flatU]; exact EqE.refl _
        | nil =>
          by_cases hf : f = ⟨"union", 2⟩
          · subst f
            have hw := (Term.wellSorted_app _ _ _).1 h.1
            have ha : Good a := ⟨(hw.2.2 a (by simp)).2, (hw.2.2 a (by simp)).1⟩
            have hb : Good b := ⟨(hw.2.2 b (by simp)).2, (hw.2.2 b (by simp)).1⟩
            have iha := ih a (by simp) ha
            have ihb := ih b (by simp) hb
            have hfa := flatU_good_ne a ha
            have hfb := flatU_good_ne b hb
            have hga : Good (ul (flatU a)) := ul_good _ hfa.2 hfa.1
            have hgb : Good (ul (flatU b)) := ul_good _ hfb.2 hfb.1
            simp only [flatU]
            exact EqE.trans
              (U_cong iha ihb ha.1 hga.1 hb.1 hgb.1 ha.2 hga.2 hb.2 hgb.2)
              (EqE.symm (ul_append_ne hfa.2 hfb.2 hfa.1 hfb.1))
          · have hflat : flatU (.app f [a, b]) = [.app f [a, b]] := by
              unfold flatU
              split
              · rename_i f' a' b' he
                injection he with h₁ h₂
                exact (hf h₁).elim
              · rfl
            rw [hflat]
            exact EqE.refl _
  · intro t ht; simp at ht
  · intro head tail ihhead ihtail t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ihhead
    · exact ihtail t ht

theorem ac_eqE : ∀ {t u : Term}, Good t → Good u → (flatU t).Perm (flatU u) → EqE thy.equations thy.sig t u := by
  intro t u ht hu hp
  exact EqE.trans (flatU_normal t ht)
    (EqE.trans (ul_perm hp (flatU_good_ne t ht).1) (EqE.symm (flatU_normal u hu)))

noncomputable def derState (t : Term) : List Fact :=
  Term.rec (motive_1 := fun _ => List Fact) (motive_2 := fun _ => List Fact)
    (fun c => match c with | .pub n => [kFact (.const (.pub n))] | _ => [])
    (fun _ => [])
    (fun f ts ih => ih ++ [kFact (.app f ts)])
    []
    (fun _ _ ih ihs => ih ++ ihs) t
noncomputable def derTrace (t : Term) : List (List Fact) :=
  Term.rec (motive_1 := fun _ => List (List Fact)) (motive_2 := fun _ => List (List Fact))
    (fun c => match c with | .pub _ => [[]] | _ => [])
    (fun _ => [])
    (fun _ _ ih => ih ++ [[]])
    []
    (fun _ _ ih ihs => ih ++ ihs) t
def inFact (t : Term) : Fact := ⟨⟨"In", false, 1⟩, [t]⟩
noncomputable def inState (t : Term) : List Fact := derState t ++ [inFact t]
noncomputable def inTrace (t : Term) : List (List Fact) := derTrace t ++ [[kFact t]]
def FreshOK (S : List Fact) (t : Term) : Prop :=
  ∀ u ∈ t.subTerms, u.isFreshName → kFact u ∈ S
def FreshOKList (S : List Fact) (ts : List Term) : Prop :=
  ∀ t ∈ ts, ∀ u ∈ t.subTerms, u.isFreshName → kFact u ∈ S

def mdSubst (ts : List Term) : Subst := fun v =>
  if v = ⟨"x.0", .msg⟩ then ts.getD 0 v.sort.default else
  if v = ⟨"x.1", .msg⟩ then ts.getD 1 v.sort.default else
  if v = ⟨"x.2", .msg⟩ then ts.getD 2 v.sort.default else
  if v = ⟨"x.3", .msg⟩ then ts.getD 3 v.sort.default else
  if v = ⟨"x.4", .msg⟩ then ts.getD 4 v.sort.default else v.sort.default

theorem getD_forall : ∀ {P : Term → Prop} (ts : List Term) (i : Nat) (d : Term), P d → (∀ t ∈ ts, P t) → P (ts.getD i d) := by
  intro P ts
  induction ts with
  | nil =>
    intro i d hd h
    simpa using hd
  | cons a ts ih =>
    intro i d hd h
    cases i with
    | zero => simpa using h a (by simp)
    | succ i =>
      apply ih i d hd
      intro t ht
      exact h t (by simp [ht])

theorem mdSubst_spec : ∀ (ts : List Term), (∀ t ∈ ts, t.isGround = true ∧ t.wellSorted thy.sig ∧ t.sort ≼ .msg) → ∀ v : Var, (mdSubst ts v).isGround = true ∧ (mdSubst ts v).wellSorted thy.sig ∧ (mdSubst ts v).sort ≼ v.sort := by
  intro ts h v
  unfold mdSubst
  repeat' split
  all_goals
    first
    | (subst v
       apply getD_forall (P := fun t => t.isGround = true ∧ t.wellSorted thy.sig ∧ t.sort ≼ .msg)
       · exact ⟨TSort.default_ground _, TSort.default_wellSorted thy.sig _, TSort.default_sort _⟩
       · intro t ht
         exact h t ht)
    | exact ⟨TSort.default_ground _, TSort.default_wellSorted thy.sig _, TSort.default_sort _⟩

theorem sig_arity_le_four : ∀ f : FunctionSymbol, f ∈ thy.sig.symbols → f.arity ≤ 4 := by
  intro f hf
  simp [thy] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem md_fn_subst : ∀ (f : FunctionSymbol) (ts : List Term), f ∈ thy.sig.symbols → f.arity = ts.length → (MD.fn f).subst (mdSubst ts) = ⟨"MD_" ++ f.name, ↑(ts.map kFact), 0, {kFact (.app f ts)}⟩ := by
  intro f ts hf hlen
  have har := sig_arity_le_four f hf
  have e0 : toString "x." ++ Nat.repr 0 = "x.0" := rfl
  have e1 : toString "x." ++ Nat.repr 1 = "x.1" := rfl
  have e2 : toString "x." ++ Nat.repr 2 = "x.2" := rfl
  have e3 : toString "x." ++ Nat.repr 3 = "x.3" := rfl
  have e4 : toString "x." ++ Nat.repr 4 = "x.4" := rfl
  cases ts with
  | nil =>
    simp [MD.fn, MD.args, mdSubst, MD.x, Rule.subst, Fact.subst, kFact, hlen, List.range, List.range.loop, Term.subst, Term.substList, e0, e1, e2, e3, e4]
  | cons a ts =>
    cases ts with
    | nil =>
      simp [MD.fn, MD.args, mdSubst, MD.x, Rule.subst, Fact.subst, kFact, hlen, List.range, List.range.loop, Term.subst, Term.substList, e0, e1, e2, e3, e4]
    | cons b ts =>
      cases ts with
      | nil =>
        simp [MD.fn, MD.args, mdSubst, MD.x, Rule.subst, Fact.subst, kFact, hlen, List.range, List.range.loop, Term.subst, Term.substList, e0, e1, e2, e3, e4]
      | cons c ts =>
        cases ts with
        | nil =>
          simp [MD.fn, MD.args, mdSubst, MD.x, Rule.subst, Fact.subst, kFact, hlen, List.range, List.range.loop, Term.subst, Term.substList, e0, e1, e2, e3, e4]
        | cons d ts =>
          cases ts with
          | nil =>
            simp [MD.fn, MD.args, mdSubst, MD.x, Rule.subst, Fact.subst, kFact, hlen, List.range, List.range.loop, Term.subst, Term.substList, e0, e1, e2, e3, e4]
          | cons e ts =>
            simp at hlen
            omega

noncomputable def derStateList (ts : List Term) : List Fact :=
  List.rec [] (fun t _ ih => derState t ++ ih) ts
noncomputable def derTraceList (ts : List Term) : List (List Fact) :=
  List.rec [] (fun t _ ih => derTrace t ++ ih) ts

theorem mem_argSubTerms : ∀ {ts : List Term} {t u : Term}, t ∈ ts → u ∈ t.subTerms → u ∈ Term.argSubTerms ts := by
  intro ts t u ht hu
  induction ts with
  | nil => simp at ht
  | cons a ts ih =>
    simp only [List.mem_cons] at ht
    simp only [Term.argSubTerms, Set.mem_union]
    rcases ht with rfl | ht
    · exact Or.inl hu
    · exact Or.inr (ih ht)

theorem derStateList_cons : ∀ (a : Term) (ts : List Term), derStateList (a :: ts) = derState a ++ derStateList ts := by
  intro a ts
  rfl

theorem derTraceList_cons : ∀ (a : Term) (ts : List Term), derTraceList (a :: ts) = derTrace a ++ derTraceList ts := by
  intro a ts
  rfl

theorem derState_app : ∀ (f : FunctionSymbol) (ts : List Term), derState (.app f ts) = derStateList ts ++ [kFact (.app f ts)] := by
  intro f ts
  simp only [derState]
  apply congrArg (fun x => x ++ [kFact (.app f ts)])
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [derStateList, derState, ih]

theorem derTrace_app : ∀ (f : FunctionSymbol) (ts : List Term), derTrace (.app f ts) = derTraceList ts ++ [[]] := by
  intro f ts
  simp only [derTrace]
  apply congrArg (fun x => x ++ [[]])
  induction ts with
  | nil => rfl
  | cons a ts ih => simp [derTraceList, derTrace, ih]

theorem coe_state_snoc : ∀ (S : List Fact) (f : Fact), (↑S + {f} : Multiset Fact) = ↑(S ++ [f]) := by
  intro S f
  rw [← Multiset.coe_singleton, ← Multiset.coe_add]

theorem derive_run : ∀ t : Term, t.isGround = true → t.wellSorted thy.sig → t.sort ≼ .msg → ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term), Run thy.equations thy.sig thy.protocol S tr ns → FreshOK S t → Run thy.equations thy.sig thy.protocol (S ++ derState t) (tr ++ derTrace t) ns ∧ kFact t ∈ S ++ derState t := by
  intro t
  refine Term.rec (motive_1 := fun t => t.isGround = true → t.wellSorted thy.sig → t.sort ≼ .msg → ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term), Run thy.equations thy.sig thy.protocol S tr ns → FreshOK S t → Run thy.equations thy.sig thy.protocol (S ++ derState t) (tr ++ derTrace t) ns ∧ kFact t ∈ S ++ derState t) (motive_2 := fun ts => (∀ t ∈ ts, t.isGround = true ∧ t.wellSorted thy.sig ∧ t.sort ≼ .msg) → ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term), Run thy.equations thy.sig thy.protocol S tr ns → FreshOKList S ts → Run thy.equations thy.sig thy.protocol (S ++ derStateList ts) (tr ++ derTraceList ts) ns ∧ ∀ t ∈ ts, kFact t ∈ S ++ derStateList ts) ?_ ?_ ?_ ?_ ?_ t
  · intro c
    cases c with
    | pub n =>
      intro _ _ _ S tr ns hrun _
      have hσ : (Subst.ofList [(⟨"x.0", .pub⟩, .const (.pub n))]).valuation thy.sig :=
        Subst.valuation_ofList _ (by simp [thy, Term.wellSorted])
      have e0 : toString "x." ++ Nat.repr 0 = "x.0" := rfl
      have hstep : Run thy.equations thy.sig thy.protocol (S ++ [kFact (.const (.pub n))]) (tr ++ [[]]) ns := Run.step_exact MD.pub (Subst.ofList [(⟨"x.0", .pub⟩, .const (.pub n))]) S hrun (Theory.md_mem_allRules (MD.pub_mem _)) hσ (by simp [MD.pub, lfacts]) (by simp [MD.pub]) (by rfl) (by simp [MD.pub, Fact.subst, kFact, MD.x, e0]; exact coe_state_snoc _ _)
      refine ⟨?_, ?_⟩
      · simpa [derState, derTrace] using hstep
      · simp [derState]
    | fresh n =>
      intro _ _ _ S tr ns hrun hfresh
      have hk := hfresh (.const (.fresh n)) (by simp [Term.subTerms]) rfl
      simpa [derState, derTrace] using And.intro hrun hk
    | time q =>
      intro _ _ hs
      simp [Term.sort, Const.sort, TSort.subsort] at hs
  · intro v hg
    simp at hg
  · intro f args ih hg hw hs S tr ns hrun hfresh
    have hw' := (Term.wellSorted_app f args thy.sig).1 hw
    have hargs : ∀ t ∈ args, t.isGround = true ∧ t.wellSorted thy.sig ∧ t.sort ≼ .msg := by
      intro t ht
      simp only [Term.ground_app, List.all_eq_true] at hg
      exact ⟨hg t ht, (hw'.2.2 t ht).2, (hw'.2.2 t ht).1⟩
    have hfl : FreshOKList S args := by
      intro t ht u hu huf
      apply hfresh u _ huf
      simp only [Term.subTerms, Set.mem_union, Set.mem_singleton_iff]
      exact Or.inr (mem_argSubTerms ht hu)
    obtain ⟨hrunArgs, hkArgs⟩ := ih hargs S tr ns hrun hfl
    have hspec := mdSubst_spec args (fun t ht => hargs t ht)
    have hσ : (mdSubst args).valuation thy.sig :=
      ⟨fun v => (hspec v).1, fun v => ⟨(hspec v).2.1, (hspec v).2.2⟩⟩
    have hinst := md_fn_subst f args hw'.1 hw'.2.1
    have hprem : (MD.fn f).prems.map (Fact.subst (mdSubst args)) = ↑(args.map kFact) := by
      have := congrArg Rule.prems hinst
      simpa using this
    have hconc : (MD.fn f).concs.map (Fact.subst (mdSubst args)) = {kFact (.app f args)} := by
      have := congrArg Rule.concs hinst
      simpa using this
    have hstep : Run thy.equations thy.sig thy.protocol ((S ++ derStateList args) ++ [kFact (.app f args)]) ((tr ++ derTraceList args) ++ [[]]) ns := Run.step_exact (MD.fn f) (mdSubst args) (S ++ derStateList args) hrunArgs (Theory.md_mem_allRules (MD.fn_mem hw'.1)) hσ ?_ ?_ (by rfl) ?_ (by simp [MD.fn, kFact])
    · refine ⟨?_, ?_⟩
      · simpa only [derState_app, derTrace_app, List.append_assoc] using hstep
      · simp [derState_app]
    · have hlin : lfacts (MD.fn f).prems = 0 := by simp [MD.fn, lfacts, kFact]
      rw [hlin]
      simp
    · intro p hp hpp
      have hp' : p.subst (mdSubst args) ∈ (MD.fn f).prems.map (Fact.subst (mdSubst args)) := Multiset.mem_map.2 ⟨p, hp, rfl⟩
      rw [hprem] at hp'
      simp only [Multiset.mem_coe, List.mem_map] at hp'
      obtain ⟨u, hu, heq⟩ := hp'
      rw [← heq]
      exact hkArgs u hu
    · rw [hconc]
      exact coe_state_snoc _ _
  · intro hargs S tr ns hrun _
    simp only [derStateList, derTraceList, List.append_nil]
    exact ⟨hrun, by simp⟩
  · intro a ts iha ihts hargs S tr ns hrun hfresh
    have ha := hargs a (by simp)
    have hfa : FreshOK S a := by
      intro u hu huf
      exact hfresh a (by simp) u hu huf
    obtain ⟨rha, hka⟩ := iha ha.1 ha.2.1 ha.2.2 S tr ns hrun hfa
    have hft : FreshOKList (S ++ derState a) ts := by
      intro t ht u hu huf
      apply List.mem_append_left
      exact hfresh t (by simp [ht]) u hu huf
    obtain ⟨rht, hkt⟩ := ihts (fun t ht => hargs t (by simp [ht])) (S ++ derState a) (tr ++ derTrace a) ns rha hft
    refine ⟨?_, ?_⟩
    · simpa only [derStateList_cons, derTraceList_cons, List.append_assoc] using rht
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · have hm := List.mem_append_left (derStateList ts) hka
        simpa only [derStateList_cons, List.append_assoc] using hm
      · simpa only [derStateList_cons, List.append_assoc] using hkt t ht

theorem derive_in : ∀ t : Term, t.isGround = true → t.wellSorted thy.sig → t.sort ≼ .msg → ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term), Run thy.equations thy.sig thy.protocol S tr ns → FreshOK S t → Run thy.equations thy.sig thy.protocol (S ++ inState t) (tr ++ inTrace t) ns := by
  intro t hg hw hs S tr ns hrun hfresh
  obtain ⟨hr, hk⟩ := derive_run t hg hw hs S tr ns hrun hfresh
  have hspec := mdSubst_spec [t] (by intro u hu; simp at hu; subst u; exact ⟨hg, hw, hs⟩)
  have hσ : (mdSubst [t]).valuation thy.sig := ⟨fun v => (hspec v).1, fun v => ⟨(hspec v).2.1, (hspec v).2.2⟩⟩
  have e0 : toString "x." ++ Nat.repr 0 = "x.0" := rfl
  have hstep : Run thy.equations thy.sig thy.protocol ((S ++ derState t) ++ [inFact t]) ((tr ++ derTrace t) ++ [[kFact t]]) ns := Run.step_exact MD.inn (mdSubst [t]) (S ++ derState t) hr (Theory.md_mem_allRules (MD.inn_mem _)) hσ ?_ ?_ ?_ ?_ (by simp [MD.inn, inFact])
  · simpa only [inState, inTrace, List.append_assoc] using hstep
  · have hlin : lfacts MD.inn.prems = 0 := by simp [MD.inn, lfacts, kFact]
    rw [hlin]
    simp
  · intro p hp hpp
    simp only [MD.inn, Multiset.mem_singleton] at hp
    subst p
    simpa [Fact.subst, kFact, MD.x, mdSubst, e0] using hk
  · simp [MD.inn, Fact.subst, kFact, MD.x, mdSubst, e0]
  · simp [MD.inn, Fact.subst, inFact, MD.x, mdSubst, e0]
    rw [← List.append_assoc]
    exact coe_state_snoc _ _

def actsOfList (l : List Fact) (σ : Subst) : List Fact := l.map (Fact.subst σ)
def concsOfList (l : List Fact) (σ : Subst) : List Fact := l.map (Fact.subst σ)
def P (a b : Term) : Term := .app ⟨"pair", 2⟩ [a, b]
def H (a : Term) : Term := .app ⟨"h", 1⟩ [a]
def Sg (a b : Term) : Term := .app ⟨"sign", 2⟩ [a, b]
def PK (a : Term) : Term := .app ⟨"pk", 1⟩ [a]
def pubT (s : String) : Term := .const (.pub s)
def frT (s : String) : Term := .const (.fresh s)
def oneT : Term := pubT "1"
def nullT : Term := pubT "NULL"
def capT : Term := pubT "C"
def vT : Term := P oneT oneT
def aT : Term := P oneT oneT
def oidT : Term := frT "o"
def measureT : Term := frT "m"
def rootT : Term := frT "rk"
def ltkT : Term := frT "l"
def tidT : Term := frT "tid"
def nonceT : Term := frT "n"
def pkRT : Term := PK ltkT
def certT : Term := Sg (P oidT pkRT) rootT
def digestT : Term := H certT
def SI (tid oid oidR vx ax vca opts pk dig phase : Term) : Fact :=
  ⟨⟨"StateInit", false, 11⟩, [tid, oid, oidR, vx, ax, P vT (P capT aT), vca, opts, pk, dig, phase]⟩
def outF (t : Term) : Fact := ⟨⟨"Out", false, 1⟩, [t]⟩
def devF (oid v c a : Term) : Fact := ⟨⟨"Device", true, 4⟩, [oid, v, c, a]⟩
def rootF (k : Term) : Fact := ⟨⟨"RootCert", true, 1⟩, [k]⟩
def measF (oid m : Term) : Fact := ⟨⟨"Measurement", true, 2⟩, [oid, m]⟩

def gV0 : Term := P (pubT "Get_Version") (P (pubT "Get_Version") oneT)
def v0 : Term := P (pubT "Version") nullT
def gC0 : Term := P (pubT "Get_Capabilities") nullT
def c0 : Term := P (pubT "Capabilities") nullT
def n0 : Term := P (pubT "Negotiate_Algorithms") nullT
def a0 : Term := P (pubT "Algorithms") nullT
def T0 : Term := U (U (U (U (U gV0 v0) gC0) c0) n0) a0
def R0 : Term := U gV0 (U c0 (U n0 a0))
def v1 : Term := P (pubT "Version") (P (pubT "Version") oneT)
def gC1 : Term := P (pubT "Get_Capabilities") (P (pubT "Get_Capabilities") (P oneT capT))
def T1 : Term := U (U v1 gC1) R0
def R1 : Term := U v1 (U gC1 (U gV0 a0))
def c1 : Term := P (pubT "Capabilities") (P (pubT "Capabilities") (P oneT capT))
def n1 : Term := P (pubT "Negotiate_Algorithms") (P (pubT "Negotiate_Algorithms") (P oneT aT))
def T2 : Term := U (U (c1) (n1)) R1
def R2 : Term := U c1 (U n1 (U v1 (U gC1 gV0)))
def a1 : Term := P (pubT "Algorithms") (P (pubT "Algorithms") (P oneT oneT))
def T3 : Term := U a1 R2
def gd0 : Term := P (pubT "Get_Digest") nullT
def dg0 : Term := P (pubT "Digest") nullT
def gc0 : Term := P (pubT "Get_Certificate") nullT
def ct0 : Term := P (pubT "Certificate") nullT
def gh0 : Term := P (pubT "Get_Challenge") nullT
def ch0 : Term := P (pubT "Challenge") nullT
def gm0 : Term := P (pubT "Get_Measurement") nullT
def O0 : Term := U (U (U (U (U (U gd0 dg0) gc0) ct0) gh0) ch0) gm0
def Q0 : Term := U dg0 (U gc0 (U ct0 (U gh0 (U ch0 gm0))))
def gd1 : Term := P (pubT "Get_Digest") (P (pubT "Get_Digest") oneT)
def O1 : Term := U gd1 Q0
def Q1 : Term := U gd1 (U gc0 (U ct0 (U gh0 (U ch0 gm0))))
def dg1 : Term := P (pubT "Digest") (P (pubT "Digest") (P oneT digestT))
def O2 : Term := U dg1 Q1
def Q2 : Term := U dg1 (U gd1 (U ct0 (U gh0 (U ch0 gm0))))
def gc1 : Term := P (pubT "Get_Certificate") (P (pubT "Get_Certificate") oneT)
def O3 : Term := U gc1 Q2
def Q3 : Term := U gc1 (U dg1 (U gd1 (U gh0 (U ch0 gm0))))
def ct1 : Term := P (pubT "Certificate") (P (pubT "Certificate") (P oneT certT))
def O4 : Term := U ct1 Q3
def Q4 : Term := U ct1 (U gc1 (U dg1 (U gd1 (U gh0 ch0))))
def measTr : Term := P (pubT "Get_Measurement") (P oneT nonceT)
def gm1 : Term := P (pubT "Get_Measurement") measTr
def O5 : Term := U gm1 Q4
def L1 : Term := P oneT (P (pubT "Measurement_Signing") (P T3 (U gm1 (P (pubT "Measurement") (P (pubT "Measurement") (P oneT (P oneT (P oneT nullT))))))))
def sigT : Term := Sg (H L1) ltkT
def versionIn : Term := P (pubT "Version") oneT
def capIn : Term := P (pubT "Capabilities") (P oneT capT)
def algIn : Term := P (pubT "Algorithms") (P oneT oneT)
def digestIn : Term := P (pubT "Digest") (P oneT digestT)
def certIn : Term := P (pubT "Certificate") (P oneT certT)
def measurementIn : Term := P (pubT "Measurement") (P oneT (P oneT (P oneT sigT)))
def state0 : Fact := SI tidT oidT oidT oneT nullT T0 O0 nullT nullT (pubT "START_GETVERSION")
def state1 : Fact := SI tidT oidT oidT oneT nullT T1 O0 nullT nullT (pubT "START_GETCAP")
def state2 : Fact := SI tidT oidT oidT oneT nullT T2 O0 nullT nullT (pubT "START_GETALGORITHMS")
def state3 : Fact := SI tidT oidT oidT oneT oneT T3 O0 nullT nullT (pubT "IDLE")
def state4 : Fact := SI tidT oidT oidT oneT oneT T3 O1 nullT nullT (pubT "START_DIGEST")
def state5 : Fact := SI tidT oidT oidT oneT oneT T3 O2 nullT digestT (pubT "NEED_TO_START_CERTIFICATE")
def state6 : Fact := SI tidT oidT oidT oneT oneT T3 O3 nullT digestT (pubT "WAIT_FOR_CERTIFICATE")
def state7 : Fact := SI tidT oidT oidT oneT oneT T3 O4 pkRT digestT (pubT "IDLE")
def state8 : Fact := SI tidT oidT oidT oneT oneT T3 O5 pkRT digestT (pubT "START_MEASUREMENT")
def state9 : Fact := SI tidT oidT oidT oneT oneT T3 O0 pkRT digestT (pubT "IDLE")

theorem ac_T0 : EqE thy.equations thy.sig T0 (U (U v0 gC0) R0) := by
  apply ac_eqE
  · simp [Good, T0, R0, U, P, gV0, v0, gC0, c0, n0, a0, oneT, nullT, capT, pubT, Term.wellSorted, thy]
  · simp [Good, U, P, R0, v0, gC0, gV0, c0, n0, a0, oneT, nullT, pubT, Term.wellSorted, thy]
  · decide

theorem ac_T1 : EqE thy.equations thy.sig T1 (U (U c0 n0) R1) := by
  apply ac_eqE
  · simp [Good, T1, R1, R0, U, P, v1, gC1, gV0, c0, n0, a0, oneT, nullT, capT, pubT, Term.wellSorted, thy]
  · simp [Good, U, P, R1, c0, n0, v1, gC1, gV0, a0, oneT, nullT, capT, pubT, Term.wellSorted, thy]
  · decide

theorem ac_T2 : EqE thy.equations thy.sig T2 (U a0 R2) := by
  apply ac_eqE
  · simp [Good, T2, R2, R1, U, P, c1, n1, v1, gC1, gV0, a0, aT, oneT, nullT, capT, pubT, Term.wellSorted, thy]
  · simp [Good, U, P, R2, a0, c1, n1, v1, gC1, gV0, aT, oneT, nullT, capT, pubT, Term.wellSorted, thy]
  · decide

theorem ac_O0 : EqE thy.equations thy.sig O0 (U gd0 Q0) := by
  apply ac_eqE
  · simp [Good, O0, Q0, U, P, gd0, dg0, gc0, ct0, gh0, ch0, gm0, nullT, pubT, Term.wellSorted, thy]
  · simp [Good, U, P, Q0, gd0, dg0, gc0, ct0, gh0, ch0, gm0, nullT, pubT, Term.wellSorted, thy]
  · decide

theorem ac_O1 : EqE thy.equations thy.sig O1 (U dg0 Q1) := by
  apply ac_eqE
  · simp [Good, O1, Q1, Q0, U, P, gd1, dg0, gc0, ct0, gh0, ch0, gm0, oneT, nullT, pubT, Term.wellSorted, thy]
  · simp [Good, U, P, Q1, dg0, gd1, gc0, ct0, gh0, ch0, gm0, oneT, nullT, pubT, Term.wellSorted, thy]
  · decide

theorem ac_O3 : EqE thy.equations thy.sig O3 (U ct0 Q3) := by
  apply ac_eqE
  · simp [Good, O3, Q3, Q2, U, P, gc1, dg1, gd1, ct0, gh0, ch0, gm0, digestT, certT, Sg, H, PK, oidT, pkRT, ltkT, rootT, frT, oneT, nullT, pubT, Term.wellSorted, thy]
  · simp [Good, U, P, Q3, ct0, gc1, dg1, gd1, gh0, ch0, gm0, digestT, certT, Sg, H, PK, oidT, pkRT, ltkT, rootT, frT, oneT, nullT, pubT, Term.wellSorted, thy]
  · decide

theorem ac_O2 : EqE thy.equations thy.sig O2 (U gc0 Q2) := by
  apply ac_eqE
  · simp [Good, O2, Q2, Q1, U, P, dg1, gd1, gc0, ct0, gh0, ch0, gm0, digestT, certT, Sg, H, PK, oidT, pkRT, ltkT, rootT, frT, oneT, nullT, pubT, Term.wellSorted, thy]
  · simp [Good, U, P, Q2, gc0, dg1, gd1, ct0, gh0, ch0, gm0, digestT, certT, Sg, H, PK, oidT, pkRT, ltkT, rootT, frT, oneT, nullT, pubT, Term.wellSorted, thy]
  · decide

theorem ac_O4 : EqE thy.equations thy.sig O4 (U gm0 Q4) := by
  apply ac_eqE
  · simp [Good, O4, Q4, Q3, U, P, ct1, gc1, dg1, gd1, gh0, ch0, gm0, certT, digestT, Sg, H, PK, oidT, pkRT, ltkT, rootT, frT, oneT, nullT, pubT, Term.wellSorted, thy]
  · simp [Good, U, P, Q4, gm0, ct1, gc1, dg1, gd1, gh0, ch0, certT, digestT, Sg, H, PK, oidT, pkRT, ltkT, rootT, frT, oneT, nullT, pubT, Term.wellSorted, thy]
  · decide

def withPrems (r : Rule) (σ : Subst) (ps : List Fact) : Rule :=
  { r.subst σ with prems := (ps : Multiset Fact) }

theorem SI_eqE : ∀ (tid oid oidR vx ax vca opts pk dig phase vca' opts' : Term), EqE thy.equations thy.sig vca vca' → EqE thy.equations thy.sig opts opts' → Fact.EqE thy.equations thy.sig (SI tid oid oidR vx ax vca opts pk dig phase) (SI tid oid oidR vx ax vca' opts' pk dig phase) := by
  intro tid oid oidR vx ax vca opts pk dig phase vca' opts' hv ho
  refine ⟨rfl, ?_⟩
  simp only [SI, Forall2.cons_iff, Forall2.nil_iff]
  exact ⟨EqE.refl _, EqE.refl _, EqE.refl _, EqE.refl _, EqE.refl _, EqE.refl _, hv, ho, EqE.refl _, EqE.refl _, EqE.refl _, trivial⟩

theorem coe_state_append : ∀ (S T : List Fact), (↑S + ↑T : Multiset Fact) = ↑(S ++ T) := by
  intro S T
  rw [← Multiset.coe_add]

def sDev : Subst := Subst.ofList [
  (⟨"oid", .fresh⟩, oidT), (⟨"capabilities", .msg⟩, capT),
  (⟨"measure", .fresh⟩, measureT), (⟨"v1", .msg⟩, oneT),
  (⟨"v2", .msg⟩, oneT), (⟨"a1", .msg⟩, oneT), (⟨"a2", .msg⟩, oneT)]
def sRoot : Subst := Subst.ofList [(⟨"ltk", .fresh⟩, rootT)]
def sAtt : Subst := Subst.ofList [
  (⟨"oid", .msg⟩, oidT), (⟨"rootkey", .fresh⟩, rootT), (⟨"ltk", .fresh⟩, ltkT)]
def sVer : Subst := Subst.ofList [
  (⟨"oid", .fresh⟩, oidT), (⟨"V", .msg⟩, vT), (⟨"C", .msg⟩, capT),
  (⟨"A", .msg⟩, aT), (⟨"oidR", .fresh⟩, oidT), (⟨"VR", .msg⟩, vT),
  (⟨"CR", .msg⟩, capT), (⟨"AR", .msg⟩, aT), (⟨"tid", .fresh⟩, tidT)]

def sCap : Subst := Subst.ofList [
  (⟨"tid", .fresh⟩, tidT), (⟨"oid", .fresh⟩, oidT), (⟨"oidR", .fresh⟩, oidT),
  (⟨"V", .msg⟩, vT), (⟨"C", .msg⟩, capT), (⟨"A", .msg⟩, aT),
  (⟨"trash1", .msg⟩, nullT), (⟨"trash2", .msg⟩, nullT),
  (⟨"VCATranscript", .msg⟩, R0), (⟨"optionsTranscript", .msg⟩, O0),
  (⟨"VR", .msg⟩, oneT), (⟨"vx", .msg⟩, oneT)]
def sAlg : Subst := Subst.ofList [
  (⟨"tid", .fresh⟩, tidT), (⟨"oid", .fresh⟩, oidT), (⟨"oidR", .fresh⟩, oidT),
  (⟨"vx", .msg⟩, oneT), (⟨"V", .msg⟩, vT), (⟨"C", .msg⟩, capT),
  (⟨"A", .msg⟩, aT), (⟨"VCATranscript", .msg⟩, R1),
  (⟨"optionsTranscript", .msg⟩, O0), (⟨"CR", .msg⟩, capT)]
def sAlgp : Subst := Subst.ofList [
  (⟨"tid", .fresh⟩, tidT), (⟨"oid", .fresh⟩, oidT), (⟨"oidR", .fresh⟩, oidT),
  (⟨"vx", .msg⟩, oneT), (⟨"V", .msg⟩, vT), (⟨"C", .msg⟩, capT),
  (⟨"A", .msg⟩, aT), (⟨"VCATranscript", .msg⟩, R2),
  (⟨"optionsTranscript", .msg⟩, O0), (⟨"ax", .msg⟩, oneT)]
def sDig : Subst := Subst.ofList [
  (⟨"tid", .fresh⟩, tidT), (⟨"oid", .fresh⟩, oidT), (⟨"oidR", .fresh⟩, oidT),
  (⟨"vx", .msg⟩, oneT), (⟨"ax", .msg⟩, oneT), (⟨"V", .msg⟩, vT),
  (⟨"C", .msg⟩, capT), (⟨"A", .msg⟩, aT), (⟨"VCATranscript", .msg⟩, T3),
  (⟨"getdig", .msg⟩, nullT), (⟨"optionsTranscript", .msg⟩, Q0),
  (⟨"somepkR", .msg⟩, nullT), (⟨"digest", .msg⟩, nullT)]

def sDigu : Subst := Subst.ofList [
  (⟨"tid", .fresh⟩, tidT), (⟨"oid", .fresh⟩, oidT), (⟨"oidR", .fresh⟩, oidT),
  (⟨"vx", .msg⟩, oneT), (⟨"ax", .msg⟩, oneT), (⟨"V", .msg⟩, vT),
  (⟨"C", .msg⟩, capT), (⟨"A", .msg⟩, aT), (⟨"VCATranscript", .msg⟩, T3),
  (⟨"dig", .msg⟩, nullT), (⟨"optionsTranscript", .msg⟩, Q1),
  (⟨"somepkR", .msg⟩, nullT), (⟨"anyDigest", .msg⟩, nullT),
  (⟨"somecert", .msg⟩, certT)]
def sCert : Subst := Subst.ofList [
  (⟨"tid", .fresh⟩, tidT), (⟨"oid", .fresh⟩, oidT), (⟨"oidR", .fresh⟩, oidT),
  (⟨"vx", .msg⟩, oneT), (⟨"ax", .msg⟩, oneT), (⟨"V", .msg⟩, vT),
  (⟨"C", .msg⟩, capT), (⟨"A", .msg⟩, aT), (⟨"VCATranscript", .msg⟩, T3),
  (⟨"getcert", .msg⟩, nullT), (⟨"optionsTranscript", .msg⟩, Q2),
  (⟨"somepkR", .msg⟩, nullT), (⟨"digest", .msg⟩, digestT)]
def sCertp : Subst := Subst.ofList [
  (⟨"tid", .fresh⟩, tidT), (⟨"oid", .fresh⟩, oidT), (⟨"oidR", .fresh⟩, oidT),
  (⟨"vx", .msg⟩, oneT), (⟨"ax", .msg⟩, oneT), (⟨"V", .msg⟩, vT),
  (⟨"C", .msg⟩, capT), (⟨"A", .msg⟩, aT), (⟨"VCATranscript", .msg⟩, T3),
  (⟨"tcert", .msg⟩, nullT), (⟨"optionsTranscript", .msg⟩, Q3),
  (⟨"somepkR", .msg⟩, nullT), (⟨"digest", .msg⟩, digestT),
  (⟨"rootkey", .fresh⟩, rootT), (⟨"ltk", .fresh⟩, ltkT)]

def sMeas : Subst := Subst.ofList [
  (⟨"tid", .fresh⟩, tidT), (⟨"oid", .fresh⟩, oidT), (⟨"oidR", .fresh⟩, oidT),
  (⟨"vx", .msg⟩, oneT), (⟨"ax", .msg⟩, oneT), (⟨"V", .msg⟩, vT),
  (⟨"C", .msg⟩, capT), (⟨"A", .msg⟩, aT), (⟨"VCATranscript", .msg⟩, T3),
  (⟨"optionsTranscript", .msg⟩, Q4), (⟨"somepkR", .msg⟩, pkRT),
  (⟨"digest", .msg⟩, digestT), (⟨"nonce", .fresh⟩, nonceT)]
def sMeasp : Subst := Subst.ofList [
  (⟨"tid", .fresh⟩, tidT), (⟨"oid", .fresh⟩, oidT), (⟨"oidR", .fresh⟩, oidT),
  (⟨"vx", .msg⟩, oneT), (⟨"ax", .msg⟩, oneT), (⟨"V", .msg⟩, vT),
  (⟨"C", .msg⟩, capT), (⟨"A", .msg⟩, aT), (⟨"VCATranscript", .msg⟩, T3),
  (⟨"measTrancript", .msg⟩, measTr), (⟨"optionsTranscript", .msg⟩, Q4),
  (⟨"somepkR", .msg⟩, pkRT), (⟨"digest", .msg⟩, digestT),
  (⟨"measure_R", .msg⟩, oneT), (⟨"respNonce", .msg⟩, oneT),
  (⟨"ltkR", .fresh⟩, ltkT)]

theorem inn_k : ∀ (t : Term), t.isGround = true → t.wellSorted thy.sig → t.sort ≼ .msg → ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term), Run thy.equations thy.sig thy.protocol S tr ns → kFact t ∈ S → Run thy.equations thy.sig thy.protocol (S ++ [inFact t]) (tr ++ [[kFact t]]) ns := by
  intro t hg hw hs S tr ns hrun hk
  have e0 : toString "x." ++ Nat.repr 0 = "x.0" := rfl
  have hspec := mdSubst_spec [t] (by simp; exact ⟨hg, hw, hs⟩)
  have hσ : (mdSubst [t]).valuation thy.sig := ⟨fun v => (hspec v).1, fun v => ⟨(hspec v).2.1, (hspec v).2.2⟩⟩
  have hstep : Run thy.equations thy.sig thy.protocol (S ++ [inFact t]) (tr ++ [[kFact t]]) ns :=
    Run.step_exact MD.inn (mdSubst [t]) S hrun (Theory.md_mem_allRules (MD.inn_mem _)) hσ
      (by
        have hlin : lfacts MD.inn.prems = 0 := by simp [MD.inn, lfacts, kFact]
        rw [hlin]
        simp)
      (by
        intro p hp hpp
        simp [MD.inn, kFact] at hp
        subst p
        simpa [Fact.subst, kFact, mdSubst, MD.x, e0] using hk)
      (by simp [MD.inn, Fact.subst, kFact, mdSubst, MD.x, e0])
      (by
        simp [MD.inn, Fact.subst, inFact, mdSubst, MD.x, e0]
        exact coe_state_snoc _ _)
      (by simp [MD.inn, inFact])
  exact hstep

theorem fn_k : ∀ (f : FunctionSymbol) (args : List Term), f ∈ thy.sig.symbols → f.arity = args.length → (∀ t ∈ args, t.isGround = true ∧ t.wellSorted thy.sig ∧ t.sort ≼ .msg) → ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term), Run thy.equations thy.sig thy.protocol S tr ns → (∀ t ∈ args, kFact t ∈ S) → Run thy.equations thy.sig thy.protocol (S ++ [kFact (.app f args)]) (tr ++ [[]]) ns := by
  intro f args hf hlen hargs S tr ns hrun hk
  have hspec := mdSubst_spec args hargs
  have hσ : (mdSubst args).valuation thy.sig := ⟨fun v => (hspec v).1, fun v => ⟨(hspec v).2.1, (hspec v).2.2⟩⟩
  have hinst := md_fn_subst f args hf hlen
  have hprem : (MD.fn f).prems.map (Fact.subst (mdSubst args)) = ↑(args.map kFact) := by
    have := congrArg Rule.prems hinst
    simpa using this
  have hconc : (MD.fn f).concs.map (Fact.subst (mdSubst args)) = {kFact (.app f args)} := by
    have := congrArg Rule.concs hinst
    simpa using this
  have hstep : Run thy.equations thy.sig thy.protocol (S ++ [kFact (.app f args)]) (tr ++ [[]]) ns :=
    Run.step_exact (MD.fn f) (mdSubst args) S hrun (Theory.md_mem_allRules (MD.fn_mem hf)) hσ
      (by
        have hlin : lfacts (MD.fn f).prems = 0 := by simp [MD.fn, lfacts, kFact]
        rw [hlin]
        simp)
      (by
        intro p hp hpp
        have hp' : p.subst (mdSubst args) ∈ (MD.fn f).prems.map (Fact.subst (mdSubst args)) := Multiset.mem_map.2 ⟨p, hp, rfl⟩
        rw [hprem] at hp'
        simp only [Multiset.mem_coe, List.mem_map] at hp'
        obtain ⟨t, ht, heq⟩ := hp'
        rw [← heq]
        exact hk t ht)
      rfl (by rw [hconc]; exact coe_state_snoc _ _) (by simp [MD.fn, kFact])
  exact hstep

theorem out_k_last : ∀ (rest : List Fact) (t : Term), t.isGround = true → t.wellSorted thy.sig → t.sort ≼ .msg → ∀ (tr : List (List Fact)) (ns : List Term), Run thy.equations thy.sig thy.protocol (rest ++ [outF t]) tr ns → Run thy.equations thy.sig thy.protocol (rest ++ [kFact t]) (tr ++ [[]]) ns := by
  intro rest t hg hw hs tr ns hrun
  have e0 : toString "x." ++ Nat.repr 0 = "x.0" := rfl
  have hspec := mdSubst_spec [t] (by simp; exact ⟨hg, hw, hs⟩)
  have hσ : (mdSubst [t]).valuation thy.sig := ⟨fun v => (hspec v).1, fun v => ⟨(hspec v).2.1, (hspec v).2.2⟩⟩
  have hstep : Run thy.equations thy.sig thy.protocol (rest ++ [kFact t]) (tr ++ [[]]) ns :=
    Run.step_exact MD.out (mdSubst [t]) rest hrun (Theory.md_mem_allRules (MD.out_mem _)) hσ
      (by
        simp [MD.out, lfacts, Fact.subst, outF, mdSubst, MD.x, e0]
        rw [← coe_state_snoc]
        exact Multiset.add_comm _ _)
      (by simp [MD.out])
      rfl
      (by
        simp [MD.out, Fact.subst, kFact, mdSubst, MD.x, e0]
        exact coe_state_snoc _ _)
      (by simp [MD.out, kFact])
  exact hstep

theorem fst_eqE : ∀ {a b : Term}, Good a → Good b → EqE thy.equations thy.sig (.app ⟨"fst", 1⟩ [P a b]) a := by
  intro a b ha hb
  have h := EqE.ax (E := thy.equations) (sig := thy.sig)
    ⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩
    (Subst.ofList [(⟨"x.1", .msg⟩, a), (⟨"x.2", .msg⟩, b)])
    (by simp [thy])
    (by simp [Equation.wellSorted, thy, Term.wellSorted, Term.sort])
    (Subst.wellSorted_ofList _ (by simp [Term.wellSorted, ha.1, hb.1, ha.2, hb.2]))
  simpa [P] using h

theorem snd_eqE : ∀ {a b : Term}, Good a → Good b → EqE thy.equations thy.sig (.app ⟨"snd", 1⟩ [P a b]) b := by
  intro a b ha hb
  have h := EqE.ax (E := thy.equations) (sig := thy.sig)
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩
    (Subst.ofList [(⟨"x.1", .msg⟩, a), (⟨"x.2", .msg⟩, b)])
    (by simp [thy])
    (by simp [Equation.wellSorted, thy, Term.wellSorted, Term.sort])
    (Subst.wellSorted_ofList _ (by simp [Term.wellSorted, ha.1, hb.1, ha.2, hb.2]))
  simpa [P] using h

theorem project_k : ∀ (f : FunctionSymbol) (a b z : Term), f ∈ thy.sig.symbols → f.arity = 1 → a.isGround = true → b.isGround = true → z.isGround = true → Good a → Good b → Good z → EqE thy.equations thy.sig (.app f [P a b]) z → ∀ (S : List Fact) (tr : List (List Fact)) (ns : List Term), Run thy.equations thy.sig thy.protocol S tr ns → kFact (P a b) ∈ S → Run thy.equations thy.sig thy.protocol (S ++ [kFact z]) (tr ++ [[]]) ns := by
  intro f a b z hf hlen hga hgb hgz ha hb hz heq S tr ns hrun hk
  have e0 : toString "x." ++ Nat.repr 0 = "x.0" := rfl
  have hP : (P a b).isGround = true := by simp [P, hga, hgb]
  have hPw : (P a b).wellSorted thy.sig := by
    rw [P, Term.wellSorted_app]
    refine ⟨by simp [thy], rfl, ?_⟩
    intro x hx
    simp at hx
    rcases hx with rfl | rfl
    · exact ⟨ha.2, ha.1⟩
    · exact ⟨hb.2, hb.1⟩
  have hPs : (P a b).sort ≼ .msg := by simp [P]
  have hspec := mdSubst_spec [P a b] (by simp; exact ⟨hP, hPw, hPs⟩)
  have hσ : (mdSubst [P a b]).valuation thy.sig := ⟨fun v => (hspec v).1, fun v => ⟨(hspec v).2.1, (hspec v).2.2⟩⟩
  let ρ : Rule := { (MD.fn f).subst (mdSubst [P a b]) with concs := {kFact z} }
  have hinst := md_fn_subst f [P a b] hf hlen
  have hprem : (MD.fn f).prems.map (Fact.subst (mdSubst [P a b])) = ↑([P a b].map kFact) := by
    have := congrArg Rule.prems hinst
    simpa using this
  have hbase : ((MD.fn f).subst (mdSubst [P a b])).isGround := Rule.ground_subst hσ.1 _
  have hρ : ρ.isGround := by
    unfold Rule.isGround FactMultiset.isGround
    intro q hq t ht
    simp only [ρ, Multiset.mem_add] at hq
    rcases hq with hq | hq
    · apply hbase q _ t ht
      simp only [Rule.subst, Multiset.mem_add]
      exact Or.inl hq
    · simp only [Multiset.mem_singleton] at hq
      subst q
      simp only [kFact, List.mem_cons, List.mem_nil_iff, or_false] at ht
      subst t
      exact hgz
  have hstep : Run thy.equations thy.sig thy.protocol (S ++ [kFact z]) (tr ++ [[]]) ns :=
    Run.step_modE (MD.fn f) (mdSubst [P a b]) ρ S hrun (Theory.md_mem_allRules (MD.fn_mem hf)) hσ
      (by
        refine ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, ?_⟩
        have hc := congrArg Rule.concs hinst
        simp only [Rule.subst_concs] at hc
        simp only [ρ]
        rw [Rule.subst_concs, hc]
        exact FactMultiset.EqE.of_forall2 (.cons ⟨rfl, .cons (EqE.symm heq) .nil⟩ .nil))
      (by
        have hlin : lfacts ρ.prems = 0 := by simp [ρ, MD.fn, lfacts, kFact]
        rw [hlin]
        simp)
      (by
        intro p hp hpp
        have hp' : p ∈ (MD.fn f).prems.map (Fact.subst (mdSubst [P a b])) := by simpa [ρ] using hp
        rw [hprem] at hp'
        simp only [Multiset.mem_coe, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hp'
        obtain ⟨t, ht, heq'⟩ := hp'
        subst t
        rw [← heq']
        exact hk)
      rfl
      (by simp only [ρ]; exact coe_state_snoc _ _)
      (by simp [ρ, kFact]) hρ
  exact hstep

def vZero : Nat → Int := fun _ => 0
def vOne : Nat → Int := fun _ => 1
def vTwo : Nat → Int := fun _ => 2
def vAdd (a b : Nat → Int) : Nat → Int := fun n => a n + b n
def vNeg (a : Nat → Int) : Nat → Int := fun n => -a n
def vPair (a b : Nat → Int) : Nat → Int := fun n => if n % 2 = 0 then a (n / 2) else b (n / 2)
def vFst (a : Nat → Int) : Nat → Int := fun n => a (2 * n)
def vSnd (a : Nat → Int) : Nat → Int := fun n => a (2 * n + 1)
def vGet (xs : List (Nat → Int)) (i : Nat) : Nat → Int := xs.getD i vZero
def vFn (f : FunctionSymbol) (xs : List (Nat → Int)) : Nat → Int :=
  if f = ⟨"pair", 2⟩ then vPair (vGet xs 0) (vGet xs 1)
  else if f = ⟨"fst", 1⟩ then vFst (vGet xs 0)
  else if f = ⟨"snd", 1⟩ then vSnd (vGet xs 0)
  else if f = ⟨"h", 1⟩ then vOne
  else if f = ⟨"pk", 1⟩ then vTwo
  else if f = ⟨"union", 2⟩ then vAdd (vGet xs 0) (vGet xs 1)
  else if f = ⟨"mult", 2⟩ then vAdd (vGet xs 0) (vGet xs 1)
  else if f = ⟨"inv", 1⟩ then vNeg (vGet xs 0)
  else if f = ⟨"exp", 2⟩ then vGet xs 0
  else if f = ⟨"senc", 2⟩ then vGet xs 0
  else if f = ⟨"sdec", 2⟩ then vGet xs 0
  else vZero
def vModel : Model where
  V := Nat → Int
  const := fun _ => vZero
  fn := vFn

theorem vGet_cons_zero : ∀ (a : Nat → Int) (as : List (Nat → Int)), vGet (a :: as) 0 = a := by
  intro a as
  rfl

theorem vGet_nil : ∀ i : Nat, vGet ([] : List (Nat → Int)) i = vZero := by
  intro i
  cases i <;> rfl

theorem vGet_cons_succ : ∀ (a : Nat → Int) (as : List (Nat → Int)) (i : Nat), vGet (a :: as) (i + 1) = vGet as i := by
  intro a as i
  rfl

theorem vModel_satisfies : vModel.Satisfies thy.equations := by
  intro e he ρ
  change (Var → (Nat → Int)) at ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · funext n
    simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, vPair, vFst]
  · funext n
    simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, vPair, vSnd]
    have hn : (2 * n + 1) / 2 = n := by omega
    rw [hn]
  · simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil]
  · funext n
    simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, vAdd]
    omega
  · funext n
    simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, vAdd]
    omega
  · funext n
    simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, vAdd]
    omega
  · funext n
    simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, vAdd]
    omega
  · funext n
    simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, vAdd, vZero]
  · funext n
    simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, vAdd, vNeg, vZero]
    omega
  · simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil]
  · simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, vZero]
  · simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, vZero]
  · simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil]

theorem digest_ne_null : ¬ EqE thy.equations thy.sig digestT nullT := by
  apply Model.not_eqE vModel_satisfies (fun _ => vZero)
  intro h
  have h0 := congrFun h 0
  simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, digestT, H, nullT, pubT, vOne, vZero] at h0

theorem pkR_ne_null : ¬ EqE thy.equations thy.sig pkRT nullT := by
  apply Model.not_eqE vModel_satisfies (fun _ => vZero)
  intro h
  have h0 := congrFun h 0
  simp [Model.eval, Model.evalList, vModel, vFn, vGet_cons_zero, vGet_cons_succ, vGet_nil, pkRT, PK, nullT, pubT, vTwo, vZero] at h0

def trustF (k : Term) : Fact := ⟨⟨"TrustAnchor", true, 1⟩, [PK k]⟩
def pkF (o p : Term) : Fact := ⟨⟨"PK", true, 2⟩, [o, p]⟩
def rootConcs : List Fact := [rootF rootT, trustF rootT, outF (PK rootT)]
noncomputable def devRest : List Fact := rootConcs ++ derState capT ++ derState vT ++ derState aT
def devConcs : List Fact := [devF oidT vT capT aT, measF oidT measureT, outF oidT]
def attackerOut : Term := P ltkT (P oidT certT)
def attConcs : List Fact := [pkF oidT pkRT, outF attackerOut]
noncomputable def baseState : List Fact :=
  devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT] ++
    [pkF oidT pkRT] ++ [kFact attackerOut, kFact ltkT, kFact (P oidT certT), kFact certT]
def rootActs : List Fact := actsOfList [⟨⟨"CreateRootCert", false, 1⟩, [.var ⟨"ltk", .fresh⟩]⟩, ⟨⟨"RootOnce", false, 0⟩, []⟩] sRoot
def devActs : List Fact := actsOfList [⟨⟨"IsValidVersion", false, 1⟩, [.var ⟨"v1", .msg⟩]⟩, ⟨⟨"IsValidVersion", false, 1⟩, [.var ⟨"v2", .msg⟩]⟩, ⟨⟨"IsValidAlgo", false, 1⟩, [.var ⟨"a1", .msg⟩]⟩, ⟨⟨"IsValidAlgo", false, 1⟩, [.var ⟨"a2", .msg⟩]⟩] sDev
def attActs : List Fact := actsOfList [⟨⟨"Attacker", false, 3⟩, [.var ⟨"oid", .msg⟩, .var ⟨"ltk", .fresh⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩, ⟨⟨"GenDeviceCert", false, 2⟩, [.var ⟨"oid", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltk", .fresh⟩]]⟩] sAtt
noncomputable def baseTrace : List (List Fact) :=
  [[]] ++ [rootActs] ++ [[]] ++ [[]] ++
    (derTrace capT ++ [[kFact capT]]) ++ (derTrace vT ++ [[kFact vT]]) ++
    (derTrace aT ++ [[kFact aT]]) ++ [devActs] ++ [[]] ++ [[kFact oidT]] ++ [[]] ++
    [attActs] ++ [[]] ++ [[]] ++ [[]] ++ [[]]
def baseNs : List Term := [ltkT, measureT, oidT, rootT]

theorem coe_list_cons : ∀ {α : Type} (a : α) (l : List α), ((a :: l : List α) : Multiset α) = {a} + (l : Multiset α) := by
  intro α a l
  rfl

theorem ms_add_left_comm : ∀ (a b c : Multiset Fact), a + (b + c) = b + (a + c) := by
  intro a b c
  calc
    a + (b + c) = (a + b) + c := (Multiset.add_assoc _ _ _).symm
    _ = (b + a) + c := by rw [Multiset.add_comm a b]
    _ = b + (a + c) := Multiset.add_assoc _ _ _

theorem good_fr : ∀ s : String, Good (frT s) := by
  intro s
  simp [Good, frT]

theorem good_pub : ∀ s : String, Good (pubT s) := by
  intro s
  simp [Good, pubT]

theorem good_app : ∀ (f : FunctionSymbol) (args : List Term), f ∈ thy.sig.symbols → f.arity = args.length → (∀ a ∈ args, Good a) → Good (.app f args) := by
  intro f args hf hl ha
  refine ⟨?_, rfl⟩
  rw [Term.wellSorted_app]
  exact ⟨hf, hl, fun a h => ⟨(ha a h).2, (ha a h).1⟩⟩

theorem good_PK : ∀ {a : Term}, Good a → Good (PK a) := by
  intro a ha
  apply good_app ⟨"pk", 1⟩ [a] (by simp [thy]) rfl
  intro t ht
  simp at ht
  rcases ht with rfl
  exact ha

theorem good_Sg : ∀ {a b : Term}, Good a → Good b → Good (Sg a b) := by
  intro a b ha hb
  apply good_app ⟨"sign", 2⟩ [a, b] (by simp [thy]) rfl
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  exact ha
  exact hb

theorem good_H : ∀ {a : Term}, Good a → Good (H a) := by
  intro a ha
  apply good_app ⟨"h", 1⟩ [a] (by simp [thy]) rfl
  intro t ht
  simp at ht
  rcases ht with rfl
  exact ha

theorem good_P : ∀ {a b : Term}, Good a → Good b → Good (P a b) := by
  intro a b ha hb
  apply good_app ⟨"pair", 2⟩ [a, b] (by simp [thy]) rfl
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  exact ha
  exact hb

theorem good_oid : Good oidT := by
  exact good_fr "o"

theorem good_ltk : Good ltkT := by
  exact good_fr "l"

theorem good_U : ∀ {a b : Term}, Good a → Good b → Good (U a b) := by
  intro a b ha hb
  exact ⟨U_ws ha.1 hb.1 ha.2 hb.2, rfl⟩

theorem good_root : Good rootT := by
  exact good_fr "rk"

theorem good_cert : Good certT := by
  exact good_Sg (good_P (good_fr "o") (good_PK (good_fr "l"))) (good_fr "rk")

theorem good_pkR : Good pkRT := by
  exact good_PK (good_fr "l")

theorem good_attackerOut : Good attackerOut := by
  exact good_P (good_fr "l") (good_P (good_fr "o") (good_Sg (good_P (good_fr "o") (good_PK (good_fr "l"))) (good_fr "rk")))

theorem good_pair_cert : Good (P oidT certT) := by
  exact good_P (good_fr "o") (good_Sg (good_P (good_fr "o") (good_PK (good_fr "l"))) (good_fr "rk"))

theorem good_digest : Good digestT := by
  exact good_H (good_Sg (good_P (good_fr "o") (good_PK (good_fr "l"))) (good_fr "rk"))

noncomputable def devState : List Fact := devRest ++ devConcs
noncomputable def devTrace : List (List Fact) := ((((([[]] ++ [rootActs]) ++ [[]]) ++ [[]]) ++ inTrace capT) ++ inTrace vT) ++ inTrace aT ++ [devActs]
def devNs : List Term := [measureT, oidT, rootT]

theorem run_dev : Run thy.equations thy.sig thy.protocol devState devTrace devNs := by
  have hroot : sRoot.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [rootT, frT]
  have hdev : sDev.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [oidT, measureT, capT, oneT, frT, pubT]
  have r0 : Run thy.equations thy.sig thy.protocol [] [] [] := Run.nil
  have r1 : Run thy.equations thy.sig thy.protocol [frFact rootT] [[]] [rootT] := by
    simpa [rootT, frT] using Run.freshValue "rk" r0 (by simp)
  have r2 : Run thy.equations thy.sig thy.protocol rootConcs ([[]] ++ [rootActs]) [rootT] := by
    apply Run.step_exact rule_CreateRootCert sRoot [] r1 (Theory.mem_allRules_of_mem (by simp [thy])) hroot
    · decide
    · simp [rule_CreateRootCert]
    · simp [rule_CreateRootCert, rootActs, actsOfList, sRoot, Fact.subst, Term.subst]
    · simp [rule_CreateRootCert, rootConcs, sRoot, Fact.subst, Term.subst, rootF, trustF, outF, rootT, frT, PK]
  have r3 : Run thy.equations thy.sig thy.protocol (rootConcs ++ [frFact oidT]) (([[]] ++ [rootActs]) ++ [[]]) (oidT :: [rootT]) := by
    simpa [oidT, frT] using Run.freshValue "o" r2 (by simp [rootT, oidT, frT])
  have r4 : Run thy.equations thy.sig thy.protocol (rootConcs ++ [frFact oidT] ++ [frFact measureT]) ((([[]] ++ [rootActs]) ++ [[]]) ++ [[]]) (measureT :: oidT :: [rootT]) := by
    simpa [measureT, frT, List.append_assoc] using Run.freshValue "m" r3 (by simp [rootT, oidT, measureT, frT])
  have r5 : Run thy.equations thy.sig thy.protocol ((rootConcs ++ [frFact oidT] ++ [frFact measureT]) ++ inState capT) (((([[]] ++ [rootActs]) ++ [[]]) ++ [[]]) ++ inTrace capT) (measureT :: oidT :: [rootT]) := by
    apply derive_in capT (by rfl) (by simp [capT, pubT]) (by rfl) _ _ _ r4
    simp [FreshOK, capT, pubT, Term.subTerms, Term.isFreshName]
  have r6 : Run thy.equations thy.sig thy.protocol (((rootConcs ++ [frFact oidT] ++ [frFact measureT]) ++ inState capT) ++ inState vT) ((((([[]] ++ [rootActs]) ++ [[]]) ++ [[]]) ++ inTrace capT) ++ inTrace vT) (measureT :: oidT :: [rootT]) := by
    apply derive_in vT (by rfl) (good_P (good_pub "1") (good_pub "1")).1 (by rfl) _ _ _ r5
    simp [FreshOK, vT, P, oneT, pubT, Term.subTerms, Term.argSubTerms, Term.isFreshName]
  have r7 : Run thy.equations thy.sig thy.protocol ((((rootConcs ++ [frFact oidT] ++ [frFact measureT]) ++ inState capT) ++ inState vT) ++ inState aT) (((((([[]] ++ [rootActs]) ++ [[]]) ++ [[]]) ++ inTrace capT) ++ inTrace vT) ++ inTrace aT) (measureT :: oidT :: [rootT]) := by
    apply derive_in aT (by rfl) (good_P (good_pub "1") (good_pub "1")).1 (by rfl) _ _ _ r6
    simp [FreshOK, aT, P, oneT, pubT, Term.subTerms, Term.argSubTerms, Term.isFreshName]
  have r8 : Run thy.equations thy.sig thy.protocol (devRest ++ devConcs) ((((((([[]] ++ [rootActs]) ++ [[]]) ++ [[]]) ++ inTrace capT) ++ inTrace vT) ++ inTrace aT) ++ [devActs]) (measureT :: oidT :: [rootT]) := by
    apply Run.step_exact rule_createDevice sDev devRest r7 (Theory.mem_allRules_of_mem (by simp [thy])) hdev
    · simp [rule_createDevice, Rule.subst, sDev, Fact.subst, Term.subst, lfacts, devRest, inState, frFact, inFact, oidT, measureT, capT, vT, aT, frT, pubT, P, oneT, Multiset.coe_add]
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, coe_list_cons, Multiset.coe_nil, Multiset.add_zero, Multiset.zero_add]
      simp only [Multiset.add_comm, Multiset.add_assoc, ms_add_left_comm]
    · simp [rule_createDevice]
    · simp [rule_createDevice, devActs, actsOfList, sDev, Fact.subst, Term.subst]
    · simp [rule_createDevice, devConcs, sDev, Fact.subst, Term.subst, devF, measF, outF, oidT, measureT, capT, vT, aT, frT, pubT, P, oneT, Multiset.coe_add]
  simpa [devState, devTrace, devNs, List.append_assoc] using r8

theorem run_base : Run thy.equations thy.sig thy.protocol baseState baseTrace baseNs := by
  have hatt : sAtt.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [oidT, rootT, ltkT, frT]
  have r9 : Run thy.equations thy.sig thy.protocol (devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT]) (devTrace ++ [[]]) devNs := by
    apply out_k_last (devRest ++ [devF oidT vT capT aT, measF oidT measureT]) oidT (by rfl) (good_fr "o").1 (by rfl) _ _ run_dev
  have r10 : Run thy.equations thy.sig thy.protocol ((devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT]) ++ [inFact oidT]) ((devTrace ++ [[]]) ++ [[kFact oidT]]) devNs := by
    apply inn_k oidT (by rfl) (good_fr "o").1 (by rfl) _ _ _ r9
    simp
  have r11 : Run thy.equations thy.sig thy.protocol (((devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT]) ++ [inFact oidT]) ++ [frFact ltkT]) (((devTrace ++ [[]]) ++ [[kFact oidT]]) ++ [[]]) (ltkT :: devNs) := by
    simpa [ltkT, frT, List.append_assoc] using Run.freshValue "l" r10 (by simp [devNs, rootT, oidT, measureT, ltkT, frT])
  have r12 : Run thy.equations thy.sig thy.protocol ((devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT]) ++ attConcs) ((((devTrace ++ [[]]) ++ [[kFact oidT]]) ++ [[]]) ++ [attActs]) (ltkT :: devNs) := by
    apply Run.step_exact rule_getCertAttacker sAtt (devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT]) r11 (Theory.mem_allRules_of_mem (by simp [thy])) hatt
    · simp [rule_getCertAttacker, Rule.subst, sAtt, Fact.subst, Term.subst, lfacts, inFact, frFact, rootF, oidT, rootT, ltkT, frT, Multiset.coe_add]
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, coe_list_cons, Multiset.coe_nil, Multiset.add_zero, Multiset.zero_add]
      simp only [Multiset.add_comm, Multiset.add_assoc, ms_add_left_comm]
    · intro p hp hpers
      simp [rule_getCertAttacker] at hp
      rcases hp with rfl | rfl | rfl
      · simp at hpers
      · simp [Fact.subst, sAtt, Term.subst, devRest, rootConcs, rootF, rootT, frT]
      · simp at hpers
    · simp [rule_getCertAttacker, attActs, actsOfList, sAtt, Fact.subst, Term.subst]
    · simp [rule_getCertAttacker, attConcs, sAtt, Fact.subst, Term.subst, pkF, outF, attackerOut, certT, oidT, rootT, ltkT, pkRT, frT, P, Sg, PK, Multiset.coe_add]
  have r13 : Run thy.equations thy.sig thy.protocol ((devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT] ++ [pkF oidT pkRT]) ++ [kFact attackerOut]) (((((devTrace ++ [[]]) ++ [[kFact oidT]]) ++ [[]]) ++ [attActs]) ++ [[]]) (ltkT :: devNs) := by
    apply out_k_last (devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT] ++ [pkF oidT pkRT]) attackerOut (by rfl) good_attackerOut.1 (by rfl) _ _ r12
  have r14 : Run thy.equations thy.sig thy.protocol (((devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT] ++ [pkF oidT pkRT]) ++ [kFact attackerOut]) ++ [kFact ltkT]) ((((((devTrace ++ [[]]) ++ [[kFact oidT]]) ++ [[]]) ++ [attActs]) ++ [[]]) ++ [[]]) (ltkT :: devNs) := by
    apply project_k ⟨"fst", 1⟩ ltkT (P oidT certT) ltkT (by simp [thy]) rfl (by rfl) (by rfl) (by rfl) good_ltk good_pair_cert good_ltk (by simpa [attackerOut] using fst_eqE good_ltk good_pair_cert) _ _ _ r13
    simp [attackerOut]
  have r15 : Run thy.equations thy.sig thy.protocol ((((devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT] ++ [pkF oidT pkRT]) ++ [kFact attackerOut]) ++ [kFact ltkT]) ++ [kFact (P oidT certT)]) (((((((devTrace ++ [[]]) ++ [[kFact oidT]]) ++ [[]]) ++ [attActs]) ++ [[]]) ++ [[]]) ++ [[]]) (ltkT :: devNs) := by
    apply project_k ⟨"snd", 1⟩ ltkT (P oidT certT) (P oidT certT) (by simp [thy]) rfl (by rfl) (by rfl) (by rfl) good_ltk good_pair_cert good_pair_cert (by simpa [attackerOut] using snd_eqE good_ltk good_pair_cert) _ _ _ r14
    simp [attackerOut]
  have r16 : Run thy.equations thy.sig thy.protocol (((((devRest ++ [devF oidT vT capT aT, measF oidT measureT] ++ [kFact oidT] ++ [pkF oidT pkRT]) ++ [kFact attackerOut]) ++ [kFact ltkT]) ++ [kFact (P oidT certT)]) ++ [kFact certT]) ((((((((devTrace ++ [[]]) ++ [[kFact oidT]]) ++ [[]]) ++ [attActs]) ++ [[]]) ++ [[]]) ++ [[]]) ++ [[]]) (ltkT :: devNs) := by
    apply project_k ⟨"snd", 1⟩ oidT certT certT (by simp [thy]) rfl (by rfl) (by rfl) (by rfl) good_oid good_cert good_cert (snd_eqE good_oid good_cert) _ _ _ r15
    simp
  simpa [baseState, baseTrace, baseNs, devNs, devTrace, inTrace, List.append_assoc] using r16

def AF (name : String) (args : List Term) : Fact := ⟨⟨name, false, args.length⟩, args⟩
def verOut : Term := P (pubT "Get_Version") oneT
def capOut : Term := P (pubT "Get_Capabilities") (P oneT capT)
def algOut : Term := P (pubT "Negotiate_Algorithms") (P oneT aT)
def digOut : Term := P (pubT "Get_Digest") oneT
def certOut : Term := P (pubT "Get_Certificate") oneT
def verActs : List Fact := [AF "Channel" [oidT, oidT], AF "StartThreadI" [tidT, oidT, oidT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "VCATranscriptI" [T0]]
noncomputable def verState : List Fact := baseState ++ [state0, outF verOut]
noncomputable def verTrace : List (List Fact) := baseTrace ++ [[]] ++ [verActs]
def verNs : List Term := tidT :: baseNs

theorem run_ver : Run thy.equations thy.sig thy.protocol verState verTrace verNs := by
  have hval : sVer.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [sVer, oidT, tidT, vT, capT, aT, oneT, frT, pubT, P, Term.wellSorted, thy]
  have rf : Run thy.equations thy.sig thy.protocol (baseState ++ [frFact tidT]) (baseTrace ++ [[]]) (tidT :: baseNs) := by
    simpa [tidT, frT] using Run.freshValue "tid" run_base (by simp [baseNs, tidT, ltkT, measureT, oidT, rootT, frT])
  have rv : Run thy.equations thy.sig thy.protocol (baseState ++ [state0, outF verOut]) ((baseTrace ++ [[]]) ++ [verActs]) (tidT :: baseNs) := by
    apply Run.step_exact rule_I_Version_FirstRequest sVer baseState rf (Theory.mem_allRules_of_mem (by simp [thy])) hval
    · simp [rule_I_Version_FirstRequest, Rule.subst, sVer, Fact.subst, Term.subst, lfacts, frFact, tidT, frT, Multiset.coe_add]
    · intro p hp hpers
      simp [rule_I_Version_FirstRequest] at hp
      rcases hp with rfl | rfl | rfl
      · simp [Fact.subst, sVer, Term.subst, baseState, devF, oidT, vT, capT, aT, frT, P, oneT, pubT]
      · simp [Fact.subst, sVer, Term.subst, baseState, devF, oidT, vT, capT, aT, frT, P, oneT, pubT]
      · simp at hpers
    · simp [rule_I_Version_FirstRequest, verActs, AF, sVer, Fact.subst, Term.subst, T0, U, gV0, v0, gC0, c0, n0, a0, P, pubT, oneT, nullT]
    · simp [rule_I_Version_FirstRequest, sVer, Fact.subst, Term.subst, state0, SI, outF, verOut, tidT, oidT, vT, capT, aT, oneT, nullT, T0, O0, frT, pubT, P, U, gV0, v0, gC0, c0, n0, a0, gd0, dg0, gc0, ct0, gh0, ch0, gm0, Multiset.coe_add]
  simpa [verState, verTrace, verNs, List.append_assoc] using rv

def capActs : List Fact := [AF "IsIn" [oneT, vT], AF "IsIn" [oneT, oneT], AF "Version" [tidT, oneT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "VCATranscriptI" [T1]]
noncomputable def capRest : List Fact := baseState ++ [outF verOut] ++ derState versionIn ++ derState oneT
noncomputable def capState : List Fact := capRest ++ [state1, outF capOut]
noncomputable def capTrace : List (List Fact) := verTrace ++ inTrace versionIn ++ inTrace oneT ++ [capActs]

def capActsC : List Fact := [AF "IsIn" [oneT, vT], AF "IsIn" [oneT, oneT], AF "Version" [tidT, oneT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "VCATranscriptI" [U (U v0 gC0) R0]]
noncomputable def capTraceC : List (List Fact) := verTrace ++ inTrace versionIn ++ inTrace oneT ++ [capActsC]

theorem run_cap : Run thy.equations thy.sig thy.protocol capState capTraceC verNs := by
  have hval : sCap.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [sCap, tidT, oidT, vT, capT, aT, oneT, nullT, R0, O0, T0, U, P, gV0, v0, gC0, c0, n0, a0, gd0, dg0, gc0, ct0, gh0, ch0, gm0, frT, pubT, Term.wellSorted, thy]
  have r1 : Run thy.equations thy.sig thy.protocol (verState ++ inState versionIn) (verTrace ++ inTrace versionIn) verNs := by
    apply derive_in versionIn (by rfl) (good_P (good_pub "Version") (good_pub "1")).1 (by rfl) _ _ _ run_ver
    simp [FreshOK, versionIn, P, pubT, oneT, Term.subTerms, Term.argSubTerms, Term.isFreshName]
  have r2 : Run thy.equations thy.sig thy.protocol ((verState ++ inState versionIn) ++ inState oneT) ((verTrace ++ inTrace versionIn) ++ inTrace oneT) verNs := by
    apply derive_in oneT (by rfl) (good_pub "1").1 (by rfl) _ _ _ r1
    simp [FreshOK, oneT, pubT, Term.subTerms, Term.isFreshName]
  have rc : Run thy.equations thy.sig thy.protocol (capRest ++ [state1, outF capOut]) (((verTrace ++ inTrace versionIn) ++ inTrace oneT) ++ [capActsC]) verNs := by
    apply Run.step_modE rule_I_Capabilities_Request sCap (withPrems rule_I_Capabilities_Request sCap [state0, inFact versionIn, inFact oneT]) capRest r2 (Theory.mem_allRules_of_mem (by simp [thy])) hval
    · refine ⟨rfl, ?_, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _⟩
      apply FactMultiset.EqE.of_forall2
      refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
      · have h := SI_eqE tidT oidT oidT oneT nullT T0 O0 nullT nullT (pubT "START_GETVERSION") (U (U v0 gC0) R0) O0 ac_T0 (EqE.refl O0)
        simpa [state0, SI, rule_I_Capabilities_Request, sCap, Fact.subst, Term.subst, P, U, v0, gC0, R0, n0, a0, pubT, oneT, nullT, capT, vT, aT] using h
      · exact Fact.EqE.of_eq (by simp [sCap, Fact.subst, Term.subst, inFact, versionIn, P, pubT, oneT])
      · exact Fact.EqE.of_eq (by simp [sCap, Fact.subst, Term.subst, inFact, oneT, pubT])
    · have hlin : lfacts (withPrems rule_I_Capabilities_Request sCap [state0, inFact versionIn, inFact oneT]).prems = (↑[state0, inFact versionIn, inFact oneT] : Multiset Fact) := by decide
      rw [hlin]
      simp [capRest, verState, inState, Multiset.coe_add]
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, coe_list_cons, Multiset.coe_nil, Multiset.add_zero, Multiset.zero_add]
      simp only [Multiset.add_comm, Multiset.add_assoc, ms_add_left_comm]
    · simp [withPrems, state0, SI, inFact]
    · simp [withPrems, rule_I_Capabilities_Request, capActsC, AF, sCap, Fact.subst, Term.subst, R0, v0, gC0, U, P, oneT, capT, nullT, pubT, vT, aT, oidT, tidT, frT]
    · simp [withPrems, rule_I_Capabilities_Request, sCap, Fact.subst, Term.subst, capRest, state1, SI, outF, capOut, T1, R0, O0, v1, gC1, U, P, oneT, capT, nullT, pubT, vT, aT, oidT, tidT, frT, T0, gV0, v0, gC0, c0, n0, a0, gd0, dg0, gc0, ct0, gh0, ch0, gm0, Multiset.coe_add]
  simpa [capState, capTraceC, List.append_assoc] using rc

def algActs : List Fact := [AF "Version" [tidT, oneT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "VCATranscriptI" [U (U c0 n0) R1]]
noncomputable def algRest : List Fact := capRest ++ [outF capOut] ++ derState capIn
noncomputable def algState : List Fact := algRest ++ [state2, outF algOut]
noncomputable def algTrace : List (List Fact) := capTraceC ++ inTrace capIn ++ [algActs]

theorem run_alg : Run thy.equations thy.sig thy.protocol algState algTrace verNs := by
  have hval : sAlg.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [sAlg, tidT, oidT, vT, capT, aT, oneT, nullT, R1, O0, T0, U, P, gV0, v0, gC0, c0, n0, a0, v1, gC1, gd0, dg0, gc0, ct0, gh0, ch0, gm0, frT, pubT, Term.wellSorted, thy]
  have r1 : Run thy.equations thy.sig thy.protocol (capState ++ inState capIn) (capTraceC ++ inTrace capIn) verNs := by
    apply derive_in capIn (by rfl) (good_P (good_pub "Capabilities") (good_P (good_pub "1") (good_pub "C"))).1 (by rfl) _ _ _ run_cap
    simp [FreshOK, capIn, P, pubT, oneT, capT, Term.subTerms, Term.argSubTerms, Term.isFreshName]
  have ra : Run thy.equations thy.sig thy.protocol (algRest ++ [state2, outF algOut]) ((capTraceC ++ inTrace capIn) ++ [algActs]) verNs := by
    apply Run.step_modE rule_I_Algorithms_Request sAlg (withPrems rule_I_Algorithms_Request sAlg [state1, inFact capIn]) algRest r1 (Theory.mem_allRules_of_mem (by simp [thy])) hval
    · refine ⟨rfl, ?_, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _⟩
      apply FactMultiset.EqE.of_forall2
      refine .cons ?_ (.cons ?_ .nil)
      · have h := SI_eqE tidT oidT oidT oneT nullT T1 O0 nullT nullT (pubT "START_GETCAP") (U (U c0 n0) R1) O0 ac_T1 (EqE.refl O0)
        simpa [state1, SI, rule_I_Algorithms_Request, sAlg, Fact.subst, Term.subst, P, U, c0, n0, R1, gC1, gV0, a0, v1, pubT, oneT, nullT, capT, vT, aT] using h
      · exact Fact.EqE.of_eq (by simp [sAlg, Fact.subst, Term.subst, inFact, capIn, P, pubT, oneT, capT])
    · have hlin : lfacts (withPrems rule_I_Algorithms_Request sAlg [state1, inFact capIn]).prems = (↑[state1, inFact capIn] : Multiset Fact) := by decide
      rw [hlin]
      simp [algRest, capState, inState, Multiset.coe_add]
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, coe_list_cons, Multiset.coe_nil, Multiset.add_zero, Multiset.zero_add]
      simp only [Multiset.add_comm, Multiset.add_assoc, ms_add_left_comm]
    · simp [withPrems, state1, SI, inFact]
    · simp [withPrems, rule_I_Algorithms_Request, algActs, AF, sAlg, Fact.subst, Term.subst, R1, c0, n0, U, P, oneT, capT, nullT, pubT, vT, aT, oidT, tidT, frT]
    · simp [withPrems, rule_I_Algorithms_Request, sAlg, Fact.subst, Term.subst, algRest, state2, SI, outF, algOut, T2, R1, O0, c1, n1, U, P, oneT, capT, nullT, pubT, vT, aT, oidT, tidT, frT, T0, gV0, v0, gC0, c0, n0, a0, gd0, dg0, gc0, ct0, gh0, ch0, gm0, Multiset.coe_add]
  simpa [algState, algTrace, List.append_assoc] using ra

def algpActs : List Fact := [AF "Version" [tidT, oneT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "VCATranscriptI" [U a0 R2], AF "ReqStartProt" [tidT, oidT, oidT], AF "IStoredCert" [tidT, oidT, oidT, nullT, nullT]]
noncomputable def algpRest : List Fact := algRest ++ [outF algOut] ++ derState algIn
noncomputable def algpState : List Fact := algpRest ++ [state3]
noncomputable def algpTrace : List (List Fact) := algTrace ++ inTrace algIn ++ [algpActs]

theorem run_algp : Run thy.equations thy.sig thy.protocol algpState algpTrace verNs := by
  have hval : sAlgp.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [sAlgp, tidT, oidT, vT, capT, aT, oneT, nullT, R2, O0, T0, U, P, gV0, v0, gC0, c0, n0, a0, v1, gC1, c1, n1, gd0, dg0, gc0, ct0, gh0, ch0, gm0, frT, pubT, Term.wellSorted, thy]
  have r1 : Run thy.equations thy.sig thy.protocol (algState ++ inState algIn) (algTrace ++ inTrace algIn) verNs := by
    apply derive_in algIn (by rfl) (good_P (good_pub "Algorithms") (good_P (good_pub "1") (good_pub "1"))).1 (by rfl) _ _ _ run_alg
    simp [FreshOK, algIn, P, pubT, oneT, Term.subTerms, Term.argSubTerms, Term.isFreshName]
  have ra : Run thy.equations thy.sig thy.protocol (algpRest ++ [state3]) ((algTrace ++ inTrace algIn) ++ [algpActs]) verNs := by
    apply Run.step_modE rule_I_Algorithms_ProcessResponse sAlgp (withPrems rule_I_Algorithms_ProcessResponse sAlgp [state2, inFact algIn]) algpRest r1 (Theory.mem_allRules_of_mem (by simp [thy])) hval
    · refine ⟨rfl, ?_, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _⟩
      apply FactMultiset.EqE.of_forall2
      refine .cons ?_ (.cons ?_ .nil)
      · have h := SI_eqE tidT oidT oidT oneT nullT T2 O0 nullT nullT (pubT "START_GETALGORITHMS") (U a0 R2) O0 ac_T2 (EqE.refl O0)
        simpa [state2, SI, rule_I_Algorithms_ProcessResponse, sAlgp, Fact.subst, Term.subst, P, U, a0, R2, c1, n1, v1, gC1, gV0, pubT, oneT, nullT, capT, vT, aT] using h
      · exact Fact.EqE.of_eq (by simp [sAlgp, Fact.subst, Term.subst, inFact, algIn, P, pubT, oneT])
    · have hlin : lfacts (withPrems rule_I_Algorithms_ProcessResponse sAlgp [state2, inFact algIn]).prems = (↑[state2, inFact algIn] : Multiset Fact) := by decide
      rw [hlin]
      simp [algpRest, algState, inState, Multiset.coe_add]
      rw [← Multiset.coe_eq_coe]
      simp only [← Multiset.coe_add, coe_list_cons, Multiset.coe_nil, Multiset.add_zero, Multiset.zero_add]
      simp only [Multiset.add_comm, Multiset.add_assoc, ms_add_left_comm]
    · simp [withPrems, state2, SI, inFact]
    · simp [withPrems, rule_I_Algorithms_ProcessResponse, algpActs, AF, sAlgp, Fact.subst, Term.subst, R2, a0, U, P, oneT, capT, nullT, pubT, vT, aT, oidT, tidT, frT]
    · simpa [withPrems, rule_I_Algorithms_ProcessResponse, sAlgp, Fact.subst, Term.subst, state3, SI, T3, R2, O0, a1, U, P, oneT, capT, nullT, pubT, vT, aT, oidT, tidT, frT, T0, gV0, v0, gC0, c0, n0, a0, gd0, dg0, gc0, ct0, gh0, ch0, gm0] using (coe_state_append algpRest [state3])
  simpa [algpState, algpTrace, List.append_assoc] using ra

def digActs : List Fact := [AF "Version" [tidT, oneT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "RequestDigest" [tidT, oidT, oidT], AF "OptionTranscriptI" [U gd0 Q0], AF "IStoredCert" [tidT, oidT, oidT, nullT, nullT]]
noncomputable def digState : List Fact := algpRest ++ [state4, outF digOut]
noncomputable def digTrace : List (List Fact) := algpTrace ++ [digActs]

theorem run_dig : Run thy.equations thy.sig thy.protocol digState digTrace verNs := by
  have hval : sDig.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [sDig, tidT, oidT, vT, capT, aT, oneT, nullT, T3, Q0, R2, O0, U, P, gV0, v0, gC0, c0, n0, a0, v1, gC1, c1, n1, a1, gd0, dg0, gc0, ct0, gh0, ch0, gm0, frT, pubT, Term.wellSorted, thy]
  have rd : Run thy.equations thy.sig thy.protocol (algpRest ++ [state4, outF digOut]) (algpTrace ++ [digActs]) verNs := by
    apply Run.step_modE rule_I_Digest_Request sDig (withPrems rule_I_Digest_Request sDig [state3]) algpRest run_algp (Theory.mem_allRules_of_mem (by simp [thy])) hval
    · refine ⟨rfl, ?_, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _⟩
      apply FactMultiset.EqE.of_forall2
      refine .cons ?_ .nil
      have h := SI_eqE tidT oidT oidT oneT oneT T3 O0 nullT nullT (pubT "IDLE") T3 (U gd0 Q0) (EqE.refl T3) ac_O0
      simpa [state3, SI, rule_I_Digest_Request, sDig, Fact.subst, Term.subst, P, U, gd0, Q0, gc0, ct0, gh0, ch0, gm0, dg0, pubT, oneT, nullT, capT, vT, aT] using h
    · have hlin : lfacts (withPrems rule_I_Digest_Request sDig [state3]).prems = (↑[state3] : Multiset Fact) := by decide
      rw [hlin]
      simp [algpState, Multiset.coe_add]
    · simp [withPrems, state3, SI]
    · simp [withPrems, rule_I_Digest_Request, digActs, AF, sDig, Fact.subst, Term.subst, Q0, gd0, U, P, oneT, nullT, pubT, oidT, tidT, frT]
    · simpa [withPrems, rule_I_Digest_Request, sDig, Fact.subst, Term.subst, state4, SI, outF, digOut, T3, Q0, O1, gd1, U, P, oneT, capT, nullT, pubT, vT, aT, oidT, tidT, frT, R2, c1, n1, v1, gC1, gV0, gc0, ct0, gh0, ch0, gm0] using (coe_state_append algpRest [state4, outF digOut])
  simpa [digState, digTrace, List.append_assoc] using rd

theorem pub_k : ∀ (s : String) (S : List Fact) (tr : List (List Fact)) (ns : List Term), Run thy.equations thy.sig thy.protocol S tr ns → Run thy.equations thy.sig thy.protocol (S ++ [kFact (pubT s)]) (tr ++ [[]]) ns := by
  intro s S tr ns h
  let σ : Subst := fun v => if v = ⟨"x.0", .pub⟩ then pubT s else v.sort.default
  have hσ : σ.valuation thy.sig := by
    refine ⟨fun v => ?_, fun v => ?_⟩ <;> unfold σ <;> split
    · rfl
    · exact TSort.default_ground _
    · subst_vars; exact ⟨by simp [pubT], rfl⟩
    · exact ⟨TSort.default_wellSorted _ _, TSort.default_sort _⟩
  have hx : toString "x." ++ Nat.repr 0 = "x.0" := by decide
  apply Run.step_exact MD.pub σ S h (Theory.md_mem_allRules (MD.pub_mem _)) hσ
  · simp [MD.pub, lfacts]
  · simp [MD.pub]
  · simp [MD.pub]
  · simpa [MD.pub, MD.x, σ, Fact.subst, Term.subst, kFact, pubT, hx] using (coe_state_append S [kFact (pubT s)])

theorem good_certIn : Good certIn := by
  exact good_P (good_pub "Certificate") (good_P (good_pub "1") good_cert)

theorem good_digestIn : Good digestIn := by
  exact good_P (good_pub "Digest") (good_P (good_pub "1") good_digest)

def diguActs : List Fact := [AF "Neq" [digestT, nullT], AF "Version" [tidT, oneT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "OptionTranscriptI" [U dg0 Q1], AF "ReceiveDigest" [tidT, oidT, oidT, digestT], AF "IStoredCert" [tidT, oidT, oidT, nullT, nullT]]
noncomputable def diguRest : List Fact := algpRest ++ [outF digOut] ++ [kFact (pubT "Digest"), kFact digestT, kFact (P oneT digestT), kFact digestIn, kFact (pubT "Certificate"), kFact (P oneT certT), kFact certIn, inFact certIn]
noncomputable def diguState : List Fact := diguRest ++ [state5]
noncomputable def diguTrace : List (List Fact) := digTrace ++ [[], [], [], [], [kFact digestIn], [], [], [], [kFact certIn]] ++ [diguActs]

noncomputable def diguPreState : List Fact := digState ++ [kFact (pubT "Digest"), kFact digestT, kFact (P oneT digestT), kFact digestIn, inFact digestIn, kFact (pubT "Certificate"), kFact (P oneT certT), kFact certIn, inFact certIn]
noncomputable def diguPreTrace : List (List Fact) := digTrace ++ [[], [], [], [], [kFact digestIn], [], [], [], [kFact certIn]]

theorem two_args_good : ∀ {a b : Term}, Good a → Good b → a.isGround = true → b.isGround = true → ∀ t ∈ [a, b], t.isGround = true ∧ t.wellSorted thy.sig ∧ t.sort ≼ .msg := by
  intro a b ha hb hga hgb t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact ⟨hga, ha.1, ha.2⟩
  · exact ⟨hgb, hb.1, hb.2⟩

theorem one_arg_good : ∀ {a : Term}, Good a → a.isGround = true → ∀ t ∈ [a], t.isGround = true ∧ t.wellSorted thy.sig ∧ t.sort ≼ .msg := by
  intro a ha hg t ht
  simp at ht
  subst t
  exact ⟨hg, ha.1, ha.2⟩

theorem run_digu_pre : Run thy.equations thy.sig thy.protocol diguPreState diguPreTrace verNs := by
  have r1 := pub_k "Digest" _ _ _ run_dig
  have r2 := fn_k ⟨"h", 1⟩ [certT] (by simp [thy]) rfl (one_arg_good good_cert rfl) _ _ _ r1 (by intro t ht; simp at ht; subst t; simp [digState, algpRest, algRest, capRest, verState, baseState])
  have r3 := fn_k ⟨"pair", 2⟩ [oneT, digestT] (by simp [thy]) rfl (two_args_good (good_pub "1") good_digest rfl rfl) _ _ _ r2 (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · simp [digState, algpRest, algRest, capRest, derState, oneT, pubT]
    · simp [digestT, H])
  have r4 := fn_k ⟨"pair", 2⟩ [pubT "Digest", P oneT digestT] (by simp [thy]) rfl (two_args_good (good_pub "Digest") (good_P (good_pub "1") good_digest) rfl rfl) _ _ _ r3 (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · simp
    · simp [P])
  have r5 := inn_k digestIn rfl good_digestIn.1 rfl _ _ _ r4 (by simp [digestIn, P])
  have r6 := pub_k "Certificate" _ _ _ r5
  have r7 := fn_k ⟨"pair", 2⟩ [oneT, certT] (by simp [thy]) rfl (two_args_good (good_pub "1") good_cert rfl rfl) _ _ _ r6 (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · simp [digState, algpRest, algRest, capRest, derState, oneT, pubT]
    · simp [digState, algpRest, algRest, capRest, verState, baseState, digestT, H, digestIn, P])
  have r8 := fn_k ⟨"pair", 2⟩ [pubT "Certificate", P oneT certT] (by simp [thy]) rfl (two_args_good (good_pub "Certificate") (good_P (good_pub "1") good_cert) rfl rfl) _ _ _ r7 (by
    intro t ht
    simp at ht
    rcases ht with rfl | rfl
    · simp
    · simp [P])
  have r9 := inn_k certIn rfl good_certIn.1 rfl _ _ _ r8 (by simp [certIn, P])
  simpa [diguPreState, diguPreTrace, H, P, digestT, digestIn, certT, certIn, List.append_assoc] using r9

theorem run_digu : Run thy.equations thy.sig thy.protocol diguState diguTrace verNs := by
  have hval : sDigu.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [sDigu, tidT, oidT, oneT, vT, capT, aT, T3, Q1, nullT, certT, frT, pubT, P, U, H, Sg, PK, pkRT, rootT, ltkT, a1, R2, c1, n1, R1, v1, gC1, gV0, a0, R0, gC0, n0, v0, gc0, ct0, gh0, ch0, gm0, gd1, dg0, Term.wellSorted, thy]
  apply Run.step_modE rule_I_Digest_ReceiveUnknownDigest sDigu (withPrems rule_I_Digest_ReceiveUnknownDigest sDigu [state4, inFact digestIn]) diguRest run_digu_pre (Theory.mem_allRules_of_mem (by simp [thy])) hval
  · refine ⟨rfl, ?_, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _⟩
    apply FactMultiset.EqE.of_forall2
    refine .cons ?_ (.cons ?_ .nil)
    · have h := SI_eqE tidT oidT oidT oneT oneT T3 O1 nullT nullT (pubT "START_DIGEST") T3 (U dg0 Q1) (EqE.refl T3) ac_O1
      simpa [state4, SI, rule_I_Digest_ReceiveUnknownDigest, sDigu, Fact.subst, Term.subst, P, U, dg0, Q1, gc0, ct0, gh0, ch0, gm0, pubT, oneT, nullT, capT, vT, aT] using h
    · exact Fact.EqE.of_eq (by simp [rule_I_Digest_ReceiveUnknownDigest, sDigu, Fact.subst, Term.subst, inFact, digestIn, P, pubT, oneT, digestT, H])
  · have hlin : lfacts (withPrems rule_I_Digest_ReceiveUnknownDigest sDigu [state4, inFact digestIn]).prems = (↑[state4, inFact digestIn] : Multiset Fact) := by decide
    rw [hlin]
    simp [diguRest, diguPreState, digState, inFact, Multiset.coe_add]
    rw [← Multiset.coe_eq_coe]
    simp only [List.append_assoc, ← Multiset.coe_add, coe_list_cons, Multiset.coe_nil, Multiset.add_zero, Multiset.zero_add]
    simp only [Multiset.add_comm, Multiset.add_assoc, ms_add_left_comm]
  · simp [withPrems, state4, SI, inFact]
  · simp [withPrems, rule_I_Digest_ReceiveUnknownDigest, sDigu, Fact.subst, Term.subst, diguActs, AF, U, P, dg0, Q1, gc0, ct0, gh0, ch0, gm0, pubT, oneT, nullT, digestT, H]
  · simpa [withPrems, rule_I_Digest_ReceiveUnknownDigest, sDigu, Fact.subst, Term.subst, diguState, state5, SI, T3, O2, Q2, dg1, gd1, gc0, ct0, gh0, ch0, gm0, U, P, nullT, oneT, capT, vT, aT, digestT, H, pubT] using (coe_state_append diguRest [state5])

def certActs : List Fact := [AF "NoOldCert" [], AF "Version" [tidT, oneT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "RequestCertificate" [tidT, oidT, oidT], AF "OptionTranscriptI" [U gc0 Q2], AF "IStoredCert" [tidT, oidT, oidT, nullT, digestT]]
noncomputable def certState : List Fact := diguRest ++ [state6, outF certOut]
noncomputable def certTrace : List (List Fact) := diguTrace ++ [certActs]

theorem run_cert : Run thy.equations thy.sig thy.protocol certState certTrace verNs := by
  have hval : sCert.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [sCert, tidT, oidT, oneT, vT, capT, aT, T3, Q2, nullT, digestT, certT, frT, pubT, P, U, H, Sg, PK, pkRT, rootT, ltkT, a1, R2, c1, n1, R1, v1, gC1, gV0, a0, R0, gC0, n0, v0, gc0, ct0, gh0, ch0, gm0, gd1, dg1, Term.wellSorted, thy]
  apply Run.step_modE rule_I_Certificate_Request sCert (withPrems rule_I_Certificate_Request sCert [state5]) diguRest run_digu (Theory.mem_allRules_of_mem (by simp [thy])) hval
  · refine ⟨rfl, ?_, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _⟩
    apply FactMultiset.EqE.of_forall2
    refine .cons ?_ .nil
    have h := SI_eqE tidT oidT oidT oneT oneT T3 O2 nullT digestT (pubT "NEED_TO_START_CERTIFICATE") T3 (U gc0 Q2) (EqE.refl T3) ac_O2
    simpa [state5, SI, rule_I_Certificate_Request, sCert, Fact.subst, Term.subst, P, U, gc0, Q2, dg1, gd1, ct0, gh0, ch0, gm0, pubT, oneT, nullT, capT, vT, aT, digestT, H] using h
  · have hlin : lfacts (withPrems rule_I_Certificate_Request sCert [state5]).prems = (↑[state5] : Multiset Fact) := by decide
    rw [hlin]
    simp [diguRest, diguState, Multiset.coe_add]
    rw [← Multiset.coe_eq_coe]
    simp only [List.append_assoc, ← Multiset.coe_add, coe_list_cons, Multiset.coe_nil, Multiset.add_zero, Multiset.zero_add]
    simp only [Multiset.add_comm, Multiset.add_assoc, ms_add_left_comm]
  · simp [withPrems, state5, SI]
  · simp [withPrems, rule_I_Certificate_Request, sCert, Fact.subst, Term.subst, certActs, AF, U, P, gc0, Q2, dg1, gd1, ct0, gh0, ch0, gm0, pubT, oneT, nullT, digestT, H]
  · simpa [withPrems, rule_I_Certificate_Request, sCert, Fact.subst, Term.subst, certState, state6, SI, T3, O3, Q3, gc1, dg1, gd1, gh0, ch0, gm0, U, P, nullT, oneT, capT, vT, aT, digestT, H, certOut, outF, pubT] using (coe_state_append diguRest [state6, outF certOut])

def certpActs : List Fact := [AF "FinishCertificate" [tidT, oidT, oidT, pkRT, certT], AF "Version" [tidT, oneT], AF "ReceivePK" [pkRT, ltkT], AF "CertificateKey" [oidT, pkRT, rootT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "OptionTranscriptI" [U ct0 Q3], AF "ReceiveCertificate" [tidT, oidT, oidT, certT], AF "ReceiveCertificate2" [tidT, oidT, oidT, pkRT], AF "IStoredCert" [tidT, oidT, oidT, pkRT, digestT], AF "Eq" [H certT, digestT], AF "NoOldCert" []]
noncomputable def certpRest : List Fact := algpRest ++ [outF digOut] ++ [kFact (pubT "Digest"), kFact digestT, kFact (P oneT digestT), kFact digestIn] ++ [kFact (pubT "Certificate"), kFact (P oneT certT), kFact certIn] ++ [outF certOut]
noncomputable def certpState : List Fact := certpRest ++ [state7]
noncomputable def certpTrace : List (List Fact) := certTrace ++ [certpActs]

theorem run_certp : Run thy.equations thy.sig thy.protocol certpState certpTrace verNs := by
  have hval : sCertp.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [sCertp, tidT, oidT, oneT, vT, capT, aT, T3, Q3, nullT, digestT, rootT, ltkT, certT, frT, pubT, P, U, H, Sg, PK, pkRT, a1, R2, c1, n1, R1, v1, gC1, gV0, a0, R0, gC0, n0, v0, gc0, ct0, gh0, ch0, gm0, gd1, dg1, gc1, Term.wellSorted, thy]
  apply Run.step_modE rule_I_Certificate_ProcessAndVerify sCertp (withPrems rule_I_Certificate_ProcessAndVerify sCertp [state6, rootF rootT, inFact certIn]) certpRest run_cert (Theory.mem_allRules_of_mem (by simp [thy])) hval
  · refine ⟨rfl, ?_, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _⟩
    apply FactMultiset.EqE.of_forall2
    refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
    · have h := SI_eqE tidT oidT oidT oneT oneT T3 O3 nullT digestT (pubT "WAIT_FOR_CERTIFICATE") T3 (U ct0 Q3) (EqE.refl T3) ac_O3
      simpa [state6, SI, rule_I_Certificate_ProcessAndVerify, sCertp, Fact.subst, Term.subst, P, U, ct0, Q3, gc1, dg1, gd1, gh0, ch0, pubT, oneT, nullT, capT, vT, aT, digestT, H] using h
    · exact Fact.EqE.of_eq (by simp [rule_I_Certificate_ProcessAndVerify, sCertp, Fact.subst, Term.subst, rootF, rootT])
    · exact Fact.EqE.of_eq (by simp [rule_I_Certificate_ProcessAndVerify, sCertp, Fact.subst, Term.subst, inFact, certIn, P, pubT, oneT, certT, Sg, pkRT, PK, oidT, rootT, ltkT])
  · have hlin : lfacts (withPrems rule_I_Certificate_ProcessAndVerify sCertp [state6, rootF rootT, inFact certIn]).prems = (↑[state6, inFact certIn] : Multiset Fact) := by decide
    rw [hlin]
    simp [certpRest, certState, diguRest, inFact, Multiset.coe_add]
    rw [← Multiset.coe_eq_coe]
    simp only [List.append_assoc, ← Multiset.coe_add, coe_list_cons, Multiset.coe_nil, Multiset.add_zero, Multiset.zero_add]
    simp only [Multiset.add_comm, Multiset.add_assoc, ms_add_left_comm]
  · intro p hp hpp
    simp [withPrems] at hp
    rcases hp with rfl | rfl | rfl
    · simp [state6, SI] at hpp
    · simp [certState, diguRest, algpRest, algRest, capRest, verState, baseState, devRest, rootConcs, rootF]
    · simp [inFact] at hpp
  · simp [withPrems, rule_I_Certificate_ProcessAndVerify, sCertp, Fact.subst, Term.subst, certpActs, AF, U, P, ct0, Q3, gc1, dg1, gd1, gh0, ch0, pubT, oneT, nullT, digestT, H, certT, Sg, pkRT, PK, oidT, rootT, ltkT]
  · simpa [withPrems, rule_I_Certificate_ProcessAndVerify, sCertp, Fact.subst, Term.subst, certpState, state7, SI, T3, O4, Q4, ct1, gc1, dg1, gd1, gh0, ch0, U, P, nullT, oneT, capT, vT, aT, digestT, H, certT, Sg, pkRT, PK, oidT, rootT, ltkT, pubT] using (coe_state_append certpRest [state7])

def measActs : List Fact := [AF "NotLoopOptions" [], AF "Version" [tidT, oneT], AF "Neq" [pkRT, nullT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "OptionTranscriptI" [U gm0 Q4], AF "RequestMeasurement" [tidT, oidT, oidT], AF "MeasurePk" [tidT, oidT, oidT, pkRT], AF "IStoredCert" [tidT, oidT, oidT, pkRT, digestT]]
noncomputable def measState : List Fact := certpRest ++ [state8, outF measTr]
noncomputable def measTrace : List (List Fact) := certpTrace ++ [[]] ++ [measActs]
def measNs : List Term := nonceT :: verNs

theorem run_meas : Run thy.equations thy.sig thy.protocol measState measTrace measNs := by
  have hval : sMeas.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [sMeas, tidT, oidT, oneT, nullT, vT, capT, aT, T3, Q4, pkRT, digestT, nonceT, frT, pubT, P, U, H, Sg, PK, certT, rootT, ltkT, a1, R2, c1, n1, R1, v1, gC1, gV0, a0, R0, gC0, n0, v0, gc0, ct0, gh0, ch0, gm0, gd1, dg1, gc1, ct1, Term.wellSorted, thy]
  have rf := Run.freshValue "n" run_certp (by simp [verNs, baseNs, nonceT, tidT, ltkT, measureT, oidT, rootT, frT])
  apply Run.step_modE rule_I_Measurement_Request sMeas (withPrems rule_I_Measurement_Request sMeas [state7, frFact nonceT]) certpRest rf (Theory.mem_allRules_of_mem (by simp [thy])) hval
  · refine ⟨rfl, ?_, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _⟩
    apply FactMultiset.EqE.of_forall2
    refine .cons ?_ (.cons ?_ .nil)
    · have h := SI_eqE tidT oidT oidT oneT oneT T3 O4 pkRT digestT (pubT "IDLE") T3 (U gm0 Q4) (EqE.refl T3) ac_O4
      simpa [state7, SI, rule_I_Measurement_Request, sMeas, Fact.subst, Term.subst, P, U, gm0, Q4, ct1, gc1, dg1, gd1, gh0, ch0, pubT, oneT, nullT, capT, vT, aT, digestT, H, certT, Sg, pkRT, PK] using h
    · exact Fact.EqE.of_eq (by simp [rule_I_Measurement_Request, sMeas, Fact.subst, Term.subst, frFact, nonceT])
  · have hlin : lfacts (withPrems rule_I_Measurement_Request sMeas [state7, frFact nonceT]).prems = (↑[state7, frFact nonceT] : Multiset Fact) := by decide
    rw [hlin]
    simp [measState, certpState, frFact, nonceT, frT, Multiset.coe_add]
    rw [← Multiset.coe_eq_coe]
    simp only [List.append_assoc, ← Multiset.coe_add, coe_list_cons, Multiset.coe_nil, Multiset.add_zero, Multiset.zero_add]
    simp only [Multiset.add_comm, Multiset.add_assoc, ms_add_left_comm]
  · simp [withPrems, state7, SI, frFact]
  · simp [withPrems, rule_I_Measurement_Request, sMeas, Fact.subst, Term.subst, measActs, AF, U, P, gm0, Q4, ct1, gc1, dg1, gd1, gh0, ch0, pubT, oneT, nullT, digestT, H, certT, Sg, pkRT, PK, oidT, rootT, ltkT]
  · have hc : (withPrems rule_I_Measurement_Request sMeas [state7, frFact nonceT]).concs = (↑[state8, outF measTr] : Multiset Fact) := by
      simp [withPrems, rule_I_Measurement_Request, sMeas, Fact.subst, Term.subst, state8, SI, T3, O5, Q4, gm1, measTr, ct1, gc1, dg1, gd1, gh0, ch0, U, P, nullT, oneT, capT, vT, aT, digestT, H, certT, Sg, pkRT, PK, oidT, rootT, ltkT, nonceT, pubT, outF]
    rw [hc]
    exact coe_state_append certpRest [state8, outF measTr]

def trueT : Term := .app ⟨"true", 0⟩ []
def measpActs : List Fact := [AF "NotLoopOptions" [], AF "Version" [tidT, oneT], AF "OptionTranscriptI" [O5], AF "MeasurePk" [tidT, oidT, oidT, pkRT], AF "ReceiveMeasurement" [tidT, oidT, oidT, pkRT, sigT], AF "CurrentThreadI" [tidT, oidT, oidT], AF "Neq" [pkRT, nullT], AF "Eq" [.app ⟨"verify", 3⟩ [sigT, H L1, pkRT], trueT], AF "Eq" [L1, L1], AF "IStoredCert" [tidT, oidT, oidT, pkRT, digestT]]
noncomputable def measpRest : List Fact := certpRest ++ [kFact measTr, kFact (P oneT nonceT), kFact nonceT] ++ derState measurementIn
noncomputable def measpState : List Fact := measpRest ++ [state9]
noncomputable def measpPreTrace : List (List Fact) := measTrace ++ [[], [], []] ++ inTrace measurementIn
noncomputable def measpTrace : List (List Fact) := measpPreTrace ++ [measpActs]

theorem good_measurementIn : Good measurementIn := by
  simp [Good, measurementIn, sigT, L1, T3, R2, a1, c1, n1, R1, v1, gC1, gV0, a0, gC0, n0, v0, gm1, measTr, P, U, H, Sg, PK, pkRT, certT, digestT, oneT, nullT, capT, vT, aT, oidT, rootT, ltkT, nonceT, frT, pubT, Term.wellSorted, thy]

theorem argSubTerms_cases : ∀ {ts : List Term} {u : Term}, u ∈ Term.argSubTerms ts → ∃ t ∈ ts, u ∈ t.subTerms := by
  intro ts
  induction ts with
  | nil => intro u h; simp [Term.argSubTerms] at h
  | cons a as ih =>
    intro u h
    simp only [Term.argSubTerms, Set.mem_union] at h
    rcases h with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨t, ht, hu⟩ := ih h
      exact ⟨t, by simp [ht], hu⟩

theorem freshOK_app : ∀ (S : List Fact) (f : FunctionSymbol) (args : List Term), (∀ t ∈ args, FreshOK S t) → FreshOK S (.app f args) := by
  intro S f args h u hu hf
  simp only [Term.subTerms, Set.mem_union, Set.mem_singleton_iff] at hu
  rcases hu with rfl | hu
  · simp [Term.isFreshName] at hf
  · obtain ⟨t, ht, hut⟩ := argSubTerms_cases hu
    exact h t ht u hut hf

theorem freshOK_fr : ∀ (S : List Fact) (s : String), kFact (frT s) ∈ S → FreshOK S (frT s) := by
  intro S s h u hu hf
  simp [frT, Term.subTerms, Term.isFreshName] at hu hf
  subst u
  exact h

theorem freshOK_P : ∀ (S : List Fact) {a b : Term}, FreshOK S a → FreshOK S b → FreshOK S (P a b) := by
  intro S a b ha hb
  apply freshOK_app
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact ha
  · exact hb

theorem freshOK_H : ∀ (S : List Fact) {a : Term}, FreshOK S a → FreshOK S (H a) := by
  intro S a ha
  apply freshOK_app
  intro t ht
  simp at ht
  subst t
  exact ha

theorem freshOK_U : ∀ (S : List Fact) {a b : Term}, FreshOK S a → FreshOK S b → FreshOK S (U a b) := by
  intro S a b ha hb
  apply freshOK_app
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact ha
  · exact hb

theorem freshOK_Sg : ∀ (S : List Fact) {a b : Term}, FreshOK S a → FreshOK S b → FreshOK S (Sg a b) := by
  intro S a b ha hb
  apply freshOK_app
  intro t ht
  simp at ht
  rcases ht with rfl | rfl
  · exact ha
  · exact hb

theorem freshOK_pub : ∀ (S : List Fact) (s : String), FreshOK S (pubT s) := by
  intro S s u hu hf
  simp [pubT, Term.subTerms] at hu
  subst u
  simp [Term.isFreshName] at hf

theorem freshOK_measurementIn : ∀ (S : List Fact), kFact ltkT ∈ S → kFact nonceT ∈ S → FreshOK S measurementIn := by
  intro S hl hn
  have fp : ∀ s : String, FreshOK S (pubT s) := freshOK_pub S
  have fl : FreshOK S ltkT := freshOK_fr S "l" hl
  have fn : FreshOK S nonceT := freshOK_fr S "n" hn
  have f1 : FreshOK S oneT := fp "1"
  have fnull : FreshOK S nullT := fp "NULL"
  have fcap : FreshOK S capT := fp "C"
  have fa : FreshOK S aT := freshOK_P S f1 f1
  have fa1 : FreshOK S a1 := freshOK_P S (fp "Algorithms") (freshOK_P S (fp "Algorithms") (freshOK_P S f1 f1))
  have fc1 : FreshOK S c1 := freshOK_P S (fp "Capabilities") (freshOK_P S (fp "Capabilities") (freshOK_P S f1 fcap))
  have fn1 : FreshOK S n1 := freshOK_P S (fp "Negotiate_Algorithms") (freshOK_P S (fp "Negotiate_Algorithms") (freshOK_P S f1 fa))
  have fv1 : FreshOK S v1 := freshOK_P S (fp "Version") (freshOK_P S (fp "Version") f1)
  have fgC1 : FreshOK S gC1 := freshOK_P S (fp "Get_Capabilities") (freshOK_P S (fp "Get_Capabilities") (freshOK_P S f1 fcap))
  have fgV0 : FreshOK S gV0 := freshOK_P S (fp "Get_Version") (freshOK_P S (fp "Get_Version") f1)
  have fT3 : FreshOK S T3 := freshOK_U S fa1 (freshOK_U S fc1 (freshOK_U S fn1 (freshOK_U S fv1 (freshOK_U S fgC1 fgV0))))
  have fmtr : FreshOK S measTr := freshOK_P S (fp "Get_Measurement") (freshOK_P S f1 fn)
  have fgm1 : FreshOK S gm1 := freshOK_P S (fp "Get_Measurement") fmtr
  have ftail : FreshOK S (P oneT (P oneT (P oneT nullT))) := freshOK_P S f1 (freshOK_P S f1 (freshOK_P S f1 fnull))
  have fmeas : FreshOK S (P (pubT "Measurement") (P (pubT "Measurement") (P oneT (P oneT (P oneT nullT))))) := freshOK_P S (fp "Measurement") (freshOK_P S (fp "Measurement") ftail)
  have fu : FreshOK S (U gm1 (P (pubT "Measurement") (P (pubT "Measurement") (P oneT (P oneT (P oneT nullT)))))) := freshOK_U S fgm1 fmeas
  have fL1 : FreshOK S L1 := freshOK_P S f1 (freshOK_P S (fp "Measurement_Signing") (freshOK_P S fT3 fu))
  have fsig : FreshOK S sigT := freshOK_Sg S (freshOK_H S fL1) fl
  exact freshOK_P S (fp "Measurement") (freshOK_P S f1 (freshOK_P S f1 (freshOK_P S f1 fsig)))

def sMeaspC : Subst := Subst.ofList [
  (⟨"tid", .fresh⟩, tidT), (⟨"oid", .fresh⟩, oidT), (⟨"oidR", .fresh⟩, oidT),
  (⟨"vx", .msg⟩, oneT), (⟨"ax", .msg⟩, oneT), (⟨"V", .msg⟩, vT),
  (⟨"C", .msg⟩, capT), (⟨"A", .msg⟩, aT), (⟨"VCATranscript", .msg⟩, T3),
  (⟨"measTrancript", .msg⟩, measTr), (⟨"optionsTranscript", .msg⟩, Q4),
  (⟨"somepkR", .msg⟩, pkRT), (⟨"digest", .msg⟩, digestT),
  (⟨"measure_R", .msg⟩, oneT), (⟨"respNonce", .msg⟩, oneT),
  (⟨"ltkR", .fresh⟩, ltkT), (⟨"L1_transcript", .msg⟩, L1)]

theorem run_measp : Run thy.equations thy.sig thy.protocol measpState measpTrace measNs := by
  have gmtr : Good measTr := good_P (good_pub "Get_Measurement") (good_P (good_pub "1") (good_fr "n"))
  have ro := out_k_last (certpRest ++ [state8]) measTr (by rfl) gmtr.1 rfl measTrace measNs run_meas
  have rp1 := project_k ⟨"snd", 1⟩ (pubT "Get_Measurement") (P oneT nonceT) (P oneT nonceT) (by simp [thy]) rfl (by rfl) (by rfl) (by rfl) (good_pub "Get_Measurement") (good_P (good_pub "1") (good_fr "n")) (good_P (good_pub "1") (good_fr "n")) (snd_eqE (good_pub "Get_Measurement") (good_P (good_pub "1") (good_fr "n"))) _ _ _ ro (by simp [measTr])
  have rp2 := project_k ⟨"snd", 1⟩ oneT nonceT nonceT (by simp [thy]) rfl (by rfl) (by rfl) (by rfl) (good_pub "1") (good_fr "n") (good_fr "n") (snd_eqE (good_pub "1") (good_fr "n")) _ _ _ rp1 (by simp)
  have hl : kFact ltkT ∈ (certpRest ++ [state8] ++ [kFact measTr] ++ [kFact (P oneT nonceT)] ++ [kFact nonceT]) := by
    simp [certpRest, algpRest, algRest, capRest, verState, baseState]
  have hn : kFact nonceT ∈ (certpRest ++ [state8] ++ [kFact measTr] ++ [kFact (P oneT nonceT)] ++ [kFact nonceT]) := by simp
  have rd := derive_in measurementIn (by rfl) good_measurementIn.1 rfl _ _ _ rp2 (freshOK_measurementIn _ hl hn)
  have hval : sMeaspC.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [sMeaspC, tidT, oidT, oneT, nullT, vT, capT, aT, T3, Q4, pkRT, digestT, ltkT, measTr, nonceT, L1, frT, pubT, P, U, H, Sg, PK, certT, rootT, a1, R2, c1, n1, R1, v1, gC1, gV0, a0, R0, gC0, n0, v0, gc0, ct0, gh0, ch0, gm0, gd1, dg1, gc1, ct1, gm1, Term.wellSorted, thy]
  apply Run.step_modE rule_I_Measurement_ProcessAndVerify sMeaspC (withPrems rule_I_Measurement_ProcessAndVerify sMeaspC [state8, inFact measurementIn]) measpRest rd (Theory.mem_allRules_of_mem (by simp [thy])) hval
  · refine ⟨rfl, ?_, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _⟩
    apply FactMultiset.EqE.of_forall2
    refine .cons ?_ (.cons ?_ .nil)
    · exact Fact.EqE.of_eq (by simp [state8, SI, rule_I_Measurement_ProcessAndVerify, sMeaspC, Fact.subst, Term.subst, P, U, O5, gm1, Q4, measTr, ct1, gc1, dg1, gd1, gh0, ch0, pubT, oneT, nullT, capT, vT, aT, digestT, H, certT, Sg, pkRT, PK, nonceT])
    · exact Fact.EqE.of_eq (by simp [rule_I_Measurement_ProcessAndVerify, sMeaspC, Fact.subst, Term.subst, inFact, measurementIn, P, pubT, oneT, sigT, Sg, H, L1, ltkT])
  · have hlin : lfacts (withPrems rule_I_Measurement_ProcessAndVerify sMeaspC [state8, inFact measurementIn]).prems = (↑[state8, inFact measurementIn] : Multiset Fact) := by decide
    rw [hlin]
    simp [measpRest, measState, inState, inFact, Multiset.coe_add]
    rw [← Multiset.coe_eq_coe]
    simp only [List.append_assoc, ← Multiset.coe_add, coe_list_cons, Multiset.coe_nil, Multiset.add_zero, Multiset.zero_add]
    simp only [Multiset.add_comm, Multiset.add_assoc, ms_add_left_comm]
  · simp [withPrems, state8, SI, inFact]
  · simp [withPrems, rule_I_Measurement_ProcessAndVerify, sMeaspC, Fact.subst, Term.subst, measpActs, AF, O5, U, P, gm1, Q4, measTr, ct1, gc1, dg1, gd1, gh0, ch0, pubT, oneT, nullT, digestT, H, certT, Sg, pkRT, PK, oidT, rootT, ltkT, sigT, L1, trueT]
  · have hc : (withPrems rule_I_Measurement_ProcessAndVerify sMeaspC [state8, inFact measurementIn]).concs = (↑[state9] : Multiset Fact) := by
      simp [withPrems, rule_I_Measurement_ProcessAndVerify, sMeaspC, Fact.subst, Term.subst, state9, SI, T3, O0, Q0, gd0, dg0, gc0, ct0, gh0, ch0, gm0, U, P, nullT, oneT, capT, vT, aT, digestT, H, certT, Sg, pkRT, PK, oidT, rootT, ltkT, pubT]
    rw [hc]
    exact coe_state_append measpRest [state9]

theorem idx_root : ∀ n : Fin measpTrace.length, measpTrace[n.1]? = some rootActs → n.1 = 1 := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem idx_att : ∀ n : Fin measpTrace.length, measpTrace[n.1]? = some attActs → n.1 = 18 := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem idx_ver : ∀ n : Fin measpTrace.length, measpTrace[n.1]? = some verActs → n.1 = 24 := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem idx_algp : ∀ n : Fin measpTrace.length, measpTrace[n.1]? = some algpActs → n.1 = 45 := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem idx_digu : ∀ n : Fin measpTrace.length, measpTrace[n.1]? = some diguActs → n.1 = 56 := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem idx_certp : ∀ n : Fin measpTrace.length, measpTrace[n.1]? = some certpActs → n.1 = 58 := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem idx_meas : ∀ n : Fin measpTrace.length, measpTrace[n.1]? = some measActs → n.1 = 60 := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem idx_measp : ∀ n : Fin measpTrace.length, measpTrace[n.1]? = some measpActs → n.1 = 143 := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem at_att : measpTrace[18]? = some attActs := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem at_algp : measpTrace[45]? = some algpActs := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem at_digu : measpTrace[56]? = some diguActs := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem at_certp : measpTrace[58]? = some certpActs := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

theorem at_measp : measpTrace[143]? = some measpActs := by
  set_option maxHeartbeats 1000000 in
  set_option maxRecDepth 10000 in
  decide

def msgD (t : Term) (hg : t.isGround = true) (h : Good t) : Dom thy.sig .msg :=
  ⟨t, ⟨h.2, hg⟩, h.1⟩
def timeD (q : Rat) : Dom thy.sig .temp :=
  ⟨tp q, ⟨q, rfl⟩, by simp [tp]⟩

theorem good_sig : Good sigT := by
  simp [Good, sigT, L1, T3, R2, R1, R0, a1, c1, n1, v1, gC1, a0, n0, c0, v0, gV0, gC0,
      gm1, measTr, digestT, certT, pkRT, oidT, ltkT, nonceT, oneT, nullT, capT, vT, aT,
      P, H, Sg, PK, U, pubT, frT, Term.wellSorted, Term.sort, thy]

def dTid : Dom thy.sig .msg := msgD tidT (by rfl) (good_fr _)
def dOid : Dom thy.sig .msg := msgD oidT (by rfl) good_oid
def dPkR : Dom thy.sig .msg := msgD pkRT (by rfl) good_pkR
def dSig : Dom thy.sig .msg := msgD sigT (by rfl) good_sig
def dLtk : Dom thy.sig .msg := msgD ltkT (by rfl) good_ltk
def dDigest : Dom thy.sig .msg := msgD digestT (by rfl) good_digest
def dCert : Dom thy.sig .msg := msgD certT (by rfl) good_cert

def ActionOcc (tr : List (List Fact)) (name : String) (n : Nat) : Prop :=
  ∃ acts : List Fact, ∃ g : Fact, tr[n]? = some acts ∧ g ∈ acts ∧ g.symbol.name = name

theorem good_L1 : Good L1 := by
  simp [Good, L1, T3, R2, R1, R0, a1, c1, n1, v1, gC1, a0, n0, c0, v0, gV0, gC0,
    gm1, measTr, digestT, certT, pkRT, oidT, ltkT, nonceT, oneT, nullT, capT, vT, aT,
    P, H, Sg, PK, U, pubT, frT, Term.wellSorted, Term.sort, thy]

namespace MeasurementSanityCheck_verified_aux
theorem occ_get_aux : ∀ {tr : List (List Fact)} {name : String} {n : Nat}, ActionOcc tr name n →
  ∃ (nf : Fin tr.length) (i : Fin (tr[nf.1].length)), nf.1 = n ∧ (tr[nf.1][i.1]).symbol.name = name := by
  intro tr name n h
  unfold ActionOcc at h
  rcases h with ⟨acts, g, ha, hg, hs⟩
  obtain ⟨hk, hacts⟩ := List.getElem?_eq_some_iff.1 ha
  subst acts
  obtain ⟨i, hi, hgi⟩ := List.mem_iff_getElem.1 hg
  exact ⟨⟨n, hk⟩, ⟨i, hi⟩, rfl, by rw [hgi]; exact hs⟩

theorem occ_index_aux (name : String) (k : Nat)
    (H : ∀ (nf : Fin measpTrace.length) (i : Fin (measpTrace[nf.1].length)),
      (measpTrace[nf.1][i.1]).symbol.name = name → nf.1 = k) :
    ∀ n, ActionOcc measpTrace name n → n = k := by
  intro n h
  obtain ⟨nf, i, rfl, hs⟩ := occ_get_aux h
  exact H nf i hs

theorem occ_absent_aux (name : String)
    (H : ∀ (nf : Fin measpTrace.length) (i : Fin (measpTrace[nf.1].length)),
      (measpTrace[nf.1][i.1]).symbol.name ≠ name) :
    ∀ n, ¬ ActionOcc measpTrace name n := by
  intro n h
  obtain ⟨nf, i, -, hs⟩ := occ_get_aux h
  exact H nf i hs

theorem sat_occ_aux {f : Fact} {i : String} {θ : Valuation thy.sig}
    (h : (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists measpTrace) θ) :
    ∃ n : Nat, θ.1 ⟨i, .temp⟩ = tp (n + 1) ∧ ActionOcc measpTrace f.symbol.name n := by
  rw [Formula.sat_act] at h
  obtain ⟨n, hθ, acts, ha, g, hg, hE⟩ := h
  exact ⟨n, hθ, acts, g, ha, hg, by rw [← hE.1]; rfl⟩

def vsSubst : Subst := Subst.ofList [(⟨"x.1", .msg⟩, H L1), (⟨"x.2", .msg⟩, ltkT)]

theorem verify_sig_aux : EqE thy.equations thy.sig (.app ⟨"verify", 3⟩ [sigT, H L1, pkRT]) trueT := by
  have h := EqE.ax (E := thy.equations) (sig := thy.sig)
    ⟨.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .app ⟨"true", 0⟩ []⟩
    vsSubst (by simp [thy])
    (by simp [Equation.wellSorted, thy, Term.wellSorted, Term.sort])
    (Subst.wellSorted_ofList _ (by
      intro p hp
      simp [vsSubst] at hp
      rcases hp with rfl | rfl
      · exact ⟨good_H good_L1 |>.1, by rfl⟩
      · exact ⟨good_ltk.1, by rfl⟩))
  simpa [vsSubst, sigT, Sg, pkRT, PK, trueT] using h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem admissible_measp : thy.Admissible (Trace.ofLists measpTrace) := by
  intro φ hφ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro θ
  · simp only [restriction_OneSharedPSK]
    intro idI idR i j h
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h.1
    exact (occ_absent_aux "OneSharePSK" (by decide) n ho).elim
  · simp only [restriction_OneSharedPK]
    intro idI idR i j h
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h.1
    exact (occ_absent_aux "OneSharePK" (by decide) n ho).elim
  · simp only [restriction_OneCertificate]
    intro id i j h
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h.1
    exact (occ_absent_aux "OneCert" (by decide) n ho).elim
  · simp only [restriction_SingleRootCert]
    intro i j h
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h.1
    obtain ⟨m, hm, mo⟩ := sat_occ_aux h.2
    have hn1 : n = 1 := occ_index_aux "RootOnce" 1 (by decide) n ho
    have hm1 : m = 1 := occ_index_aux "RootOnce" 1 (by decide) m mo
    subst n
    subst m
    simp only [Formula.sat]
    rw [Valuation.time_of_eq hn, Valuation.time_of_eq hm]
  · simp only [restriction_resetGetVersionInit]
    intro tid1 tid2 oidI oidR i j h k hk
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h.1.1
    obtain ⟨m, hm, mo⟩ := sat_occ_aux h.1.2
    have hn1 : n = 24 := occ_index_aux "StartThreadI" 24 (by decide) n ho
    have hm1 : m = 24 := occ_index_aux "StartThreadI" 24 (by decide) m mo
    subst n
    subst m
    have hlt := h.2
    simp only [Formula.sat] at hlt
    rw [Valuation.time_of_eq hn, Valuation.time_of_eq hm] at hlt
    exact Rat.lt_irrefl hlt
  · simp only [restriction_updateKey]
    intro tid sid kuid1 kuid2 i j h
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h.1.1
    exact (occ_absent_aux "KeyUpdate" (by decide) n ho).elim
  · simp only [restriction_singleKeyUpdate]
    intro tid sid kuid i j h
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h.1
    exact (occ_absent_aux "OnlyOnce" (by decide) n ho).elim
  · simp only [restriction_rep_endSession]
    intro tid sid oidI oidR i h
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h
    exact (occ_absent_aux "RespEndSession" (by decide) n ho).elim
  · simp only [restriction_init_endSession]
    intro tid sid oidI oidR i h
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h
    exact (occ_absent_aux "InitEndSession" (by decide) n ho).elim
  · simp only [restriction_equality]
    intro x y i h
    rw [Formula.sat_act] at h
    obtain ⟨n, hθ, acts, ha, g, hg, hE⟩ := h
    have hs : g.symbol.name = "Eq" := by rw [← hE.1]; rfl
    have ho : ActionOcc measpTrace "Eq" n := ⟨acts, g, ha, hg, hs⟩
    obtain ⟨nf, i, hn, hs'⟩ := occ_get_aux ho
    subst n
    have hn : nf.1 = 58 ∨ nf.1 = 143 := by
      have H : ∀ (nf : Fin measpTrace.length) (i : Fin (measpTrace[nf.1].length)),
          (measpTrace[nf.1][i.1]).symbol.name = "Eq" → nf.1 = 58 ∨ nf.1 = 143 := by decide
      exact H nf i hs'
    rcases hn with hn | hn
    · have h58 : nf.1 = 58 := hn
      rw [h58, at_certp] at ha
      injection ha with hacts
      subst acts
      simp [certpActs, AF] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [AF] at hs
      simp [AF, Fact.EqE, Fact.subst] at hE
      exact hE.1.trans hE.2.symm
    · have h143 : nf.1 = 143 := hn
      rw [h143, at_measp] at ha
      injection ha with hacts
      subst acts
      simp [measpActs, AF] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [AF] at hs
      · simp [AF, Fact.EqE, Fact.subst] at hE
        exact hE.1.trans (verify_sig_aux.trans hE.2.symm)
      · simp [AF, Fact.EqE, Fact.subst] at hE
        exact hE.1.trans hE.2.symm
  · simp only [restriction_inequality]
    intro x y i h hxy
    rw [Formula.sat_act] at h
    obtain ⟨n, hθ, acts, ha, g, hg, hE⟩ := h
    have hs : g.symbol.name = "Neq" := by rw [← hE.1]; rfl
    have ho : ActionOcc measpTrace "Neq" n := ⟨acts, g, ha, hg, hs⟩
    obtain ⟨nf, i, hn, hs'⟩ := occ_get_aux ho
    subst n
    have hn : nf.1 = 56 ∨ nf.1 = 60 ∨ nf.1 = 143 := by
      have H : ∀ (nf : Fin measpTrace.length) (i : Fin (measpTrace[nf.1].length)),
          (measpTrace[nf.1][i.1]).symbol.name = "Neq" → nf.1 = 56 ∨ nf.1 = 60 ∨ nf.1 = 143 := by decide
      exact H nf i hs'
    rcases hn with hn | hn | hn
    · have h56 : nf.1 = 56 := hn
      rw [h56, at_digu] at ha
      injection ha with hacts
      subst acts
      simp [diguActs, AF] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [AF] at hs
      simp [AF, Fact.EqE, Fact.subst] at hE
      exact digest_ne_null (hE.1.symm.trans (hxy.trans hE.2))
    · have h60 : nf.1 = 60 := hn
      have atMeas : measpTrace[60]? = some measActs := by decide
      rw [h60, atMeas] at ha
      injection ha with hacts
      subst acts
      simp [measActs, AF] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [AF] at hs
      simp [AF, Fact.EqE, Fact.subst] at hE
      exact pkR_ne_null (hE.1.symm.trans (hxy.trans hE.2))
    · have h143 : nf.1 = 143 := hn
      rw [h143, at_measp] at ha
      injection ha with hacts
      subst acts
      simp [measpActs, AF] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [AF] at hs
      simp [AF, Fact.EqE, Fact.subst] at hE
      exact pkR_ne_null (hE.1.symm.trans (hxy.trans hE.2))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem formula_measp : lemma_MeasurementSanityCheck.holds thy.equations thy.sig (Trace.ofLists measpTrace) := by
  intro θ
  simp only [lemma_MeasurementSanityCheck]
  refine ⟨⟨tidT, ⟨by decide, by decide⟩, (good_fr _).1⟩,
    ⟨oidT, ⟨by decide, by decide⟩, good_oid.1⟩, ⟨oidT, ⟨by decide, by decide⟩, good_oid.1⟩,
    ⟨pkRT, ⟨by decide, by decide⟩, good_pkR.1⟩, ⟨sigT, ⟨by decide, by decide⟩, good_sig.1⟩,
    ⟨ltkT, ⟨by decide, by decide⟩, good_ltk.1⟩, ⟨digestT, ⟨by decide, by decide⟩, good_digest.1⟩,
    ⟨certT, ⟨by decide, by decide⟩, good_cert.1⟩,
    ⟨tp 19, ⟨19, rfl⟩, by simp [tp]⟩, ⟨tp 46, ⟨46, rfl⟩, by simp [tp]⟩,
    ⟨tp 57, ⟨57, rfl⟩, by simp [tp]⟩, ⟨tp 59, ⟨59, rfl⟩, by simp [tp]⟩,
    ⟨tp 144, ⟨144, rfl⟩, by simp [tp]⟩, ?_⟩
  iterate 17 apply And.intro
  · rw [Formula.sat_act]
    refine ⟨18, by simp [Valuation.upd, Valuation.updSubst, tp] <;> grind, attActs, at_att, ?_⟩
    refine ⟨AF "Attacker" [oidT, ltkT, pkRT], by decide, ?_⟩
    apply Fact.EqE.of_eq
    simp [Valuation.upd, Valuation.updSubst, AF, Fact.subst]
  · rw [Formula.sat_act]
    refine ⟨45, by simp [Valuation.upd, Valuation.updSubst, tp] <;> grind, algpActs, at_algp, ?_⟩
    refine ⟨AF "ReqStartProt" [tidT, oidT, oidT], by decide, ?_⟩
    apply Fact.EqE.of_eq
    simp [Valuation.upd, Valuation.updSubst, AF, Fact.subst]
  · rw [Formula.sat_act]
    refine ⟨56, by simp [Valuation.upd, Valuation.updSubst, tp] <;> grind, diguActs, at_digu, ?_⟩
    refine ⟨AF "ReceiveDigest" [tidT, oidT, oidT, digestT], by decide, ?_⟩
    apply Fact.EqE.of_eq
    simp [Valuation.upd, Valuation.updSubst, AF, Fact.subst]
  · rw [Formula.sat_act]
    refine ⟨58, by simp [Valuation.upd, Valuation.updSubst, tp] <;> grind, certpActs, at_certp, ?_⟩
    refine ⟨AF "ReceiveCertificate" [tidT, oidT, oidT, certT], by decide, ?_⟩
    apply Fact.EqE.of_eq
    simp [Valuation.upd, Valuation.updSubst, AF, Fact.subst]
  · rw [Formula.sat_act]
    refine ⟨143, by simp [Valuation.upd, Valuation.updSubst, tp] <;> grind, measpActs, at_measp, ?_⟩
    refine ⟨AF "ReceiveMeasurement" [tidT, oidT, oidT, pkRT, sigT], by decide, ?_⟩
    apply Fact.EqE.of_eq
    simp [Valuation.upd, Valuation.updSubst, AF, Fact.subst]
  · simp [Formula.sat, Valuation.time, Valuation.upd, Valuation.updSubst, tp, Term.time] <;> grind
  · simp [Formula.sat, Valuation.time, Valuation.upd, Valuation.updSubst, tp, Term.time] <;> grind
  · simp [Formula.sat, Valuation.time, Valuation.upd, Valuation.updSubst, tp, Term.time] <;> grind
  · simp [Formula.sat, Valuation.time, Valuation.upd, Valuation.updSubst, tp, Term.time] <;> grind
  · rintro ⟨tidAny, ltk, j, h⟩
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h
    exact occ_absent_aux "SendMeasurement" (by decide) n ho
  · rintro ⟨tidAny, nonce, j, h⟩
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h
    exact occ_absent_aux "SendChallenge" (by decide) n ho
  · rintro ⟨tidAny, digest1, j, h⟩
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h
    exact occ_absent_aux "SendDigest" (by decide) n ho
  · rintro ⟨tidAny, digest1, j, h⟩
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h
    exact occ_absent_aux "SendCertificate" (by decide) n ho
  · rintro ⟨tidAny, sidAny, j, h⟩
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h
    exact occ_absent_aux "IStartKEX" (by decide) n ho
  · rintro ⟨tidAny, sidAny, j, h⟩
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h
    exact occ_absent_aux "SendEncapsulatedCertificate" (by decide) n ho
  · rintro ⟨tidAny, sidAny, j, h⟩
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h
    exact occ_absent_aux "SendEncapsulatedDigest" (by decide) n ho
  · intro tid1 tid2 oid1 oid2 oidR1 oidR2 d1 d2 x y h
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h.1
    obtain ⟨m, hm, mo⟩ := sat_occ_aux h.2
    have hn1 : n = 56 := occ_index_aux "ReceiveDigest" 56 (by decide) n ho
    have hm1 : m = 56 := occ_index_aux "ReceiveDigest" 56 (by decide) m mo
    subst n
    subst m
    simp only [Formula.sat]
    rw [Valuation.time_of_eq hn, Valuation.time_of_eq hm]
  · intro tid1 tid2 oid1 oid2 oidR1 oidR2 c1 c2 x y h
    obtain ⟨n, hn, ho⟩ := sat_occ_aux h.1
    obtain ⟨m, hm, mo⟩ := sat_occ_aux h.2
    have hn1 : n = 58 := occ_index_aux "ReceiveCertificate" 58 (by decide) n ho
    have hm1 : m = 58 := occ_index_aux "ReceiveCertificate" 58 (by decide) m mo
    subst n
    subst m
    simp only [Formula.sat]
    rw [Valuation.time_of_eq hn, Valuation.time_of_eq hm]
end MeasurementSanityCheck_verified_aux

open MeasurementSanityCheck_verified_aux in
theorem MeasurementSanityCheck_verified : thy.ExistsTrace lemma_MeasurementSanityCheck := by
  exact ⟨measpTrace.length, Trace.ofLists measpTrace, Theory.traces_of_run run_measp,
    admissible_measp, formula_measp⟩

end LM_SPDM

#print axioms LM_SPDM.MeasurementSanityCheck_verified
