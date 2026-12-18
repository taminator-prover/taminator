import TamarinLib
open TamarinLib

namespace LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low

/-- Tamarin rule:
  rule Terminal_Issuer_Network:
      [ Send(S, R, channelID, msg) ]-->[ Recv(S, R, channelID, msg) ]
-/

def rule_Terminal_Issuer_Network : Rule where
  name := "Terminal_Issuer_Network"
  prems := ([⟨⟨"Send", false, 4⟩, [.var ⟨"S", .msg⟩, .var ⟨"R", .msg⟩, .var ⟨"channelID", .msg⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Recv", false, 4⟩, [.var ⟨"S", .msg⟩, .var ⟨"R", .msg⟩, .var ⟨"channelID", .msg⟩, .var ⟨"msg", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Generate_Amount_Low:
      [ ]--[ Once(<$amount, 'Amount'>) ]->[ !Value($amount, 'Low') ]
-/

def rule_Generate_Amount_Low : Rule where
  name := "Generate_Amount_Low"
  prems := ([] : List Fact)
  acts := ([⟨⟨"Once", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .const (.pub "Amount")]]⟩] : List Fact)
  concs := ([⟨⟨"Value", true, 2⟩, [.var ⟨"amount", .pub⟩, .const (.pub "Low")]⟩] : List Fact)

/-- Tamarin rule:
  rule Generate_Amount_High:
      [ ]--[ Once(<$amount, 'Amount'>) ]->[ !Value($amount, 'High') ]
-/

def rule_Generate_Amount_High : Rule where
  name := "Generate_Amount_High"
  prems := ([] : List Fact)
  acts := ([⟨⟨"Once", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .const (.pub "Amount")]]⟩] : List Fact)
  concs := ([⟨⟨"Value", true, 2⟩, [.var ⟨"amount", .pub⟩, .const (.pub "High")]⟩] : List Fact)

/-- Tamarin rule:
  rule Generate_ATC:
      [ Fr(~ATC) ]-->[ !ATC(~ATC), Out(~ATC) ]
-/

def rule_Generate_ATC : Rule where
  name := "Generate_ATC"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"ATC", .fresh⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"ATC", true, 1⟩, [.var ⟨"ATC", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.var ⟨"ATC", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Create_CA:
      let pubkCA = pk(~privkCA)
          cont = <'01', $CA, pubkCA, $CA>
          cert = <cont, sign{cont}~privkCA>
      in
      [ Fr(~privkCA) ]
    --[ Wellformedness(),
        Once($CA),
        Role($CA, 'CA') ]->
      [ !LtkCA($CA, ~privkCA),
        !CertCA($CA, cert),
        Out(pubkCA)
      ]
-/

def rule_Create_CA : Rule where
  name := "Create_CA"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"privkCA", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Wellformedness", false, 0⟩, []⟩,
     ⟨⟨"Once", false, 1⟩, [.var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"Role", false, 2⟩, [.var ⟨"CA", .pub⟩, .const (.pub "CA")]⟩] : List Fact)
  concs := ([⟨⟨"LtkCA", true, 2⟩, [.var ⟨"CA", .pub⟩, .var ⟨"privkCA", .fresh⟩]⟩,
     ⟨⟨"CertCA", true, 2⟩, [.var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "01"), .app ⟨"pair", 2⟩ [.var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"privkCA", .fresh⟩], .var ⟨"CA", .pub⟩]]], .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "01"), .app ⟨"pair", 2⟩ [.var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"privkCA", .fresh⟩], .var ⟨"CA", .pub⟩]]], .var ⟨"privkCA", .fresh⟩]]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"privkCA", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Create_Issuer:
      let pubkIssuer = pk(~privkIssuer)
          cont = <'02', $Issuer, pubkIssuer, $CA>
          cert = <cont, sign{cont}~privkCA>
      in
      [ Fr(~privkIssuer),
        !LtkCA($CA, ~privkCA) ]
    --[ Once($Issuer),
        Role($Issuer, 'Issuer') ]->
      [ !LtkIssuer($Issuer, ~privkIssuer),
        !CertIssuer($Issuer, cert),
        !IssuingCA($Issuer, $CA),
        Out(pubkIssuer)
      ]
-/

def rule_Create_Issuer : Rule where
  name := "Create_Issuer"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"privkIssuer", .fresh⟩]⟩,
     ⟨⟨"LtkCA", true, 2⟩, [.var ⟨"CA", .pub⟩, .var ⟨"privkCA", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Once", false, 1⟩, [.var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Role", false, 2⟩, [.var ⟨"Issuer", .pub⟩, .const (.pub "Issuer")]⟩] : List Fact)
  concs := ([⟨⟨"LtkIssuer", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"privkIssuer", .fresh⟩]⟩,
     ⟨⟨"CertIssuer", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "02"), .app ⟨"pair", 2⟩ [.var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"privkIssuer", .fresh⟩], .var ⟨"CA", .pub⟩]]], .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "02"), .app ⟨"pair", 2⟩ [.var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"privkIssuer", .fresh⟩], .var ⟨"CA", .pub⟩]]], .var ⟨"privkCA", .fresh⟩]]]⟩,
     ⟨⟨"IssuingCA", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"privkIssuer", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Compromise_CA:
      [ !LtkCA($CA, ~privkCA) ]
    --[ Compromise($CA) ]->
      [ Out(~privkCA)]
-/

def rule_Compromise_CA : Rule where
  name := "Compromise_CA"
  prems := ([⟨⟨"LtkCA", true, 2⟩, [.var ⟨"CA", .pub⟩, .var ⟨"privkCA", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Compromise", false, 1⟩, [.var ⟨"CA", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"privkCA", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Compromise_Issuer:
      [ !LtkIssuer($Issuer, ~privkIssuer) ]
    --[ Compromise($Issuer) ]->
      [ Out(<$Issuer, ~privkIssuer>) ]
-/

def rule_Compromise_Issuer : Rule where
  name := "Compromise_Issuer"
  prems := ([⟨⟨"LtkIssuer", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"privkIssuer", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Compromise", false, 1⟩, [.var ⟨"Issuer", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"Issuer", .pub⟩, .var ⟨"privkIssuer", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Compromise_Issuer_Card_ShK:
      [ !IssuingIssuer(~PAN, $Issuer),
        !Shk(~PAN, ~MK) ]
    --[ Compromise($Issuer), Compromise(~PAN) ]->
      [ Out(~MK) ]
-/

def rule_Compromise_Issuer_Card_ShK : Rule where
  name := "Compromise_Issuer_Card_ShK"
  prems := ([⟨⟨"IssuingIssuer", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Shk", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"MK", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Compromise", false, 1⟩, [.var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Compromise", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"MK", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Compromise_Card_ECC:
      [ !ECCPrivKeyCard(~PAN, ~dC) ]
    --[ Compromise(~PAN) ]->
      [ Out(<~PAN, ~dC>) ]
-/

def rule_Compromise_Card_ECC : Rule where
  name := "Compromise_Card_ECC"
  prems := ([⟨⟨"ECCPrivKeyCard", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"dC", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Compromise", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .var ⟨"dC", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Compromise_Terminal_ECC:
      [ Terminal_May_Compromise($Terminal, ~dT) ]
    --[ Compromise($Terminal) ]->
      [ Out(~dT) ]
-/

def rule_Compromise_Terminal_ECC : Rule where
  name := "Compromise_Terminal_ECC"
  prems := ([⟨⟨"Terminal_May_Compromise", false, 2⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"dT", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Compromise", false, 1⟩, [.var ⟨"Terminal", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"dT", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Set_PIN:
      [ Fr(~PIN),
        Set_PIN(~PAN, CVM, $CA, $Issuer) ]
    --[ NEq(CVM, 'NoCVM'),
        SecretPIN(~PIN),
        Honest($CA), Honest($Issuer), Honest(~PAN) ]->
      [ !PIN(~PAN, ~PIN),
        !Entered_PIN(~PAN, ~PIN),
        !Entered_PIN(~PAN, 'WrongPIN')
      ]
-/

def rule_Set_PIN : Rule where
  name := "Set_PIN"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"PIN", .fresh⟩]⟩,
     ⟨⟨"Set_PIN", false, 4⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"CVM", .msg⟩, .var ⟨"CA", .pub⟩, .var ⟨"Issuer", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"NEq", false, 2⟩, [.var ⟨"CVM", .msg⟩, .const (.pub "NoCVM")]⟩,
     ⟨⟨"SecretPIN", false, 1⟩, [.var ⟨"PIN", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"PIN", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"PIN", .fresh⟩]⟩,
     ⟨⟨"Entered_PIN", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"PIN", .fresh⟩]⟩,
     ⟨⟨"Entered_PIN", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .const (.pub "WrongPIN")]⟩] : List Fact)

/-- Tamarin rule:
  rule Create_Card_C8:
      let AIP = <Data1, Data2>
      in
      [ Fr(~PAN),
        Fr(~expDate),
        Fr(~MK),
        !LtkIssuer($Issuer, ~privkIssuer),
        !CertIssuer($Issuer, certIssuer),
        !IssuingCA($Issuer, $CA),
        In(AIP)
      ]
    --[ Role(~PAN, 'Card'),
        SecretPAN(~PAN),
        SecretMK(~MK),
        Honest($CA), Honest($Issuer), Honest(~PAN) ]->
      [ !AIP(~PAN, AIP),
        !AID(~PAN, 'C8'),
        !Shk(~PAN, ~MK),
        !IssuingIssuer(~PAN, $Issuer),
        Set_Records_C8(~PAN, ~expDate, $CA, certIssuer),
        Set_PIN(~PAN, 'OnlinePIN', $CA, $Issuer) ]
-/

def rule_Create_Card_C8 : Rule where
  name := "Create_Card_C8"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"expDate", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"MK", .fresh⟩]⟩,
     ⟨⟨"LtkIssuer", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"privkIssuer", .fresh⟩]⟩,
     ⟨⟨"CertIssuer", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"certIssuer", .msg⟩]⟩,
     ⟨⟨"IssuingCA", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"Data1", .msg⟩, .var ⟨"Data2", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Role", false, 2⟩, [.var ⟨"PAN", .fresh⟩, .const (.pub "Card")]⟩,
     ⟨⟨"SecretPAN", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩,
     ⟨⟨"SecretMK", false, 1⟩, [.var ⟨"MK", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"AIP", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"Data1", .msg⟩, .var ⟨"Data2", .msg⟩]]⟩,
     ⟨⟨"AID", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .const (.pub "C8")]⟩,
     ⟨⟨"Shk", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"MK", .fresh⟩]⟩,
     ⟨⟨"IssuingIssuer", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Set_Records_C8", false, 4⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"expDate", .fresh⟩, .var ⟨"CA", .pub⟩, .var ⟨"certIssuer", .msg⟩]⟩,
     ⟨⟨"Set_PIN", false, 4⟩, [.var ⟨"PAN", .fresh⟩, .const (.pub "OnlinePIN"), .var ⟨"CA", .pub⟩, .var ⟨"Issuer", .pub⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Set_Records_C8:
      let SDA_Hash = h(<~PAN, ~expDate, AIP>)
          QC = g ^ ~dC
          signedECCPKCard = <<'14', SDA_Hash, QC>, sign{<'14', SDA_Hash, QC>}~privkIssuer>
          protectedRecords = <~PAN, ~expDate, signedECCPKCard>
      in
      [ Set_Records_C8(~PAN, ~expDate, $CA, certIssuer),
        !AIP(~PAN, AIP),
        !AID(~PAN, 'C8'),
        !IssuingIssuer(~PAN, $Issuer),
        !LtkIssuer($Issuer, ~privkIssuer),
        Fr(~dC) ]
    --[
        SecretECCPrivkCard(~dC),
        Honest($CA), Honest($Issuer), Honest(~PAN) ]->
      [ Out(QC),
        !ECCPrivKeyCard(~PAN, ~dC),
        !Protected_Records(~PAN, protectedRecords),
        !Unprotected_Records(~PAN, <$CA, certIssuer>),
        !SDA_Hash(~PAN, SDA_Hash) ]
-/

def rule_Set_Records_C8 : Rule where
  name := "Set_Records_C8"
  prems := ([⟨⟨"Set_Records_C8", false, 4⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"expDate", .fresh⟩, .var ⟨"CA", .pub⟩, .var ⟨"certIssuer", .msg⟩]⟩,
     ⟨⟨"AIP", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"AIP", .msg⟩]⟩,
     ⟨⟨"AID", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .const (.pub "C8")]⟩,
     ⟨⟨"IssuingIssuer", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"LtkIssuer", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"privkIssuer", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"dC", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"SecretECCPrivkCard", false, 1⟩, [.var ⟨"dC", .fresh⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"exp", 2⟩ [.app ⟨"g", 0⟩ [], .var ⟨"dC", .fresh⟩]]⟩,
     ⟨⟨"ECCPrivKeyCard", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"dC", .fresh⟩]⟩,
     ⟨⟨"Protected_Records", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "14"), .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .fresh⟩, .var ⟨"AIP", .msg⟩]]], .app ⟨"exp", 2⟩ [.app ⟨"g", 0⟩ [], .var ⟨"dC", .fresh⟩]]], .app ⟨"sign", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "14"), .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .fresh⟩, .var ⟨"AIP", .msg⟩]]], .app ⟨"exp", 2⟩ [.app ⟨"g", 0⟩ [], .var ⟨"dC", .fresh⟩]]], .var ⟨"privkIssuer", .fresh⟩]]]]]⟩,
     ⟨⟨"Unprotected_Records", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"CA", .pub⟩, .var ⟨"certIssuer", .msg⟩]]⟩,
     ⟨⟨"SDA_Hash", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .fresh⟩, .var ⟨"AIP", .msg⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Sends_GPO_C8:
      let QT = g ^ ~dT
      in
      [ Fr(~dT) ]
    --[ OneTerminal(),
        Role($Terminal, 'Terminal') ]->
      [ Out(<'GET_PROCESSING_OPTIONS', QT>),
        Terminal_Sent_GPO_C8($Terminal, ~dT),
        Terminal_May_Compromise($Terminal, ~dT) ]
-/

def rule_Terminal_Sends_GPO_C8 : Rule where
  name := "Terminal_Sends_GPO_C8"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"dT", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"OneTerminal", false, 0⟩, []⟩,
     ⟨⟨"Role", false, 2⟩, [.var ⟨"Terminal", .pub⟩, .const (.pub "Terminal")]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "GET_PROCESSING_OPTIONS"), .app ⟨"exp", 2⟩ [.app ⟨"g", 0⟩ [], .var ⟨"dT", .fresh⟩]]]⟩,
     ⟨⟨"Terminal_Sent_GPO_C8", false, 2⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"dT", .fresh⟩]⟩,
     ⟨⟨"Terminal_May_Compromise", false, 2⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"dT", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Card_Responds_To_GPO_C8:
      let z = (QT ^ ~r) ^ dC
          SKc = KDF_SKc(z)
          SKi = KDF_SKi(z)
          blindedQC = (g ^ ~r) ^ dC
      in
      [ In(<'GET_PROCESSING_OPTIONS', QT>),
        !AIP(~PAN, AIP),
        !AID(~PAN, 'C8'),
        !ATC(ATC),
        Fr(~r),
        !ECCPrivKeyCard(~PAN, dC) ]
    --[ OneCard(),
        Once(<~PAN, ATC, 'Card'>) ]->
      [ Out(< AIP, 'AFL', blindedQC, senc{'CMC', ~r}SKc >),
        Card_Responded_To_GPO_C8(~PAN, ATC, SKc, SKi) ]
-/

def rule_Card_Responds_To_GPO_C8 : Rule where
  name := "Card_Responds_To_GPO_C8"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "GET_PROCESSING_OPTIONS"), .var ⟨"QT", .msg⟩]]⟩,
     ⟨⟨"AIP", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"AIP", .msg⟩]⟩,
     ⟨⟨"AID", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .const (.pub "C8")]⟩,
     ⟨⟨"ATC", true, 1⟩, [.var ⟨"ATC", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"r", .fresh⟩]⟩,
     ⟨⟨"ECCPrivKeyCard", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"dC", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"OneCard", false, 0⟩, []⟩,
     ⟨⟨"Once", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "Card")]]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "AFL"), .app ⟨"pair", 2⟩ [.app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.app ⟨"g", 0⟩ [], .var ⟨"r", .fresh⟩], .var ⟨"dC", .msg⟩], .app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "CMC"), .var ⟨"r", .fresh⟩], .app ⟨"KDF_SKc", 1⟩ [.app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"QT", .msg⟩, .var ⟨"r", .fresh⟩], .var ⟨"dC", .msg⟩]]]]]]]⟩,
     ⟨⟨"Card_Responded_To_GPO_C8", false, 4⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"ATC", .msg⟩, .app ⟨"KDF_SKc", 1⟩ [.app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"QT", .msg⟩, .var ⟨"r", .fresh⟩], .var ⟨"dC", .msg⟩]], .app ⟨"KDF_SKi", 1⟩ [.app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"QT", .msg⟩, .var ⟨"r", .fresh⟩], .var ⟨"dC", .msg⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Receives_GPO_Respondse_C8:
      let z = blindedQC ^ dT
          SKc = KDF_SKc(z)
          SKi = KDF_SKi(z)
      in
      [ In(< AIP, 'AFL', blindedQC, senc{'CMC', r}SKc >),
        Terminal_Sent_GPO_C8($Terminal, dT) ]
    --[ ]->
      [ Terminal_Received_GPO_Resonondse_C8($Terminal, AIP, blindedQC, dT, r, SKc, SKi) ]
-/

def rule_Terminal_Receives_GPO_Respondse_C8 : Rule where
  name := "Terminal_Receives_GPO_Respondse_C8"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "AFL"), .app ⟨"pair", 2⟩ [.var ⟨"blindedQC", .msg⟩, .app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "CMC"), .var ⟨"r", .msg⟩], .app ⟨"KDF_SKc", 1⟩ [.app ⟨"exp", 2⟩ [.var ⟨"blindedQC", .msg⟩, .var ⟨"dT", .msg⟩]]]]]]]⟩,
     ⟨⟨"Terminal_Sent_GPO_C8", false, 2⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"dT", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Terminal_Received_GPO_Resonondse_C8", false, 7⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"AIP", .msg⟩, .var ⟨"blindedQC", .msg⟩, .var ⟨"dT", .msg⟩, .var ⟨"r", .msg⟩, .app ⟨"KDF_SKc", 1⟩ [.app ⟨"exp", 2⟩ [.var ⟨"blindedQC", .msg⟩, .var ⟨"dT", .msg⟩]], .app ⟨"KDF_SKi", 1⟩ [.app ⟨"exp", 2⟩ [.var ⟨"blindedQC", .msg⟩, .var ⟨"dT", .msg⟩]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Sends_RRP_C8:
      let TRRE = ~UN
      in
      [ Terminal_Received_GPO_Resonondse_C8($Terminal, AIP, blindedQC, dT, r, SKc, SKi),
        Fr(~UN) ]
    --[ FastPhaseStarts(TRRE) ]->
      [ Out(<'EXCHANGE_RELAY_RESISTANCE_DATA', TRRE>),
        Terminal_Sent_ERRD_C8($Terminal, AIP, blindedQC, dT, r, SKc, SKi, ~UN) ]
-/

def rule_Terminal_Sends_RRP_C8 : Rule where
  name := "Terminal_Sends_RRP_C8"
  prems := ([⟨⟨"Terminal_Received_GPO_Resonondse_C8", false, 7⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"AIP", .msg⟩, .var ⟨"blindedQC", .msg⟩, .var ⟨"dT", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"UN", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"FastPhaseStarts", false, 1⟩, [.var ⟨"UN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "EXCHANGE_RELAY_RESISTANCE_DATA"), .var ⟨"UN", .fresh⟩]]⟩,
     ⟨⟨"Terminal_Sent_ERRD_C8", false, 8⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"AIP", .msg⟩, .var ⟨"blindedQC", .msg⟩, .var ⟨"dT", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"UN", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Card_Responds_To_RRP_C8:
      [ Card_Responded_To_GPO_C8(~PAN, ATC, SKc, SKi),
        In(<'EXCHANGE_RELAY_RESISTANCE_DATA', TRRE>),
        Fr(~DRRE) ]
    --[ FastPhaseAction(~PAN) ]->
      [ Card_Responded_To_ERRD_C8(~PAN, ATC, SKc, SKi, TRRE, ~DRRE),
        Out(<~DRRE, 'Timing_Data'>) ]
-/

def rule_Card_Responds_To_RRP_C8 : Rule where
  name := "Card_Responds_To_RRP_C8"
  prems := ([⟨⟨"Card_Responded_To_GPO_C8", false, 4⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"ATC", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "EXCHANGE_RELAY_RESISTANCE_DATA"), .var ⟨"TRRE", .msg⟩]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"DRRE", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"FastPhaseAction", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Card_Responded_To_ERRD_C8", false, 6⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"ATC", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"TRRE", .msg⟩, .var ⟨"DRRE", .fresh⟩]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"DRRE", .fresh⟩, .const (.pub "Timing_Data")]]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Sends_ReadRecord_C8:
      let TRRE = UN
      in
      [ Terminal_Sent_ERRD_C8($Terminal, AIP, blindedQC, dT, r, SKc, SKi, UN),
        In(<DRRE, 'Timing_Data'>) ]
    --[ FastPhaseEnds(DRRE) ]->
      [ Out(<'READ_RECORD', 'AFL'>),
        Terminal_Sent_ReadRecord_C8($Terminal, AIP, blindedQC, dT, r, SKc, SKi, UN, DRRE) ]
-/

def rule_Terminal_Sends_ReadRecord_C8 : Rule where
  name := "Terminal_Sends_ReadRecord_C8"
  prems := ([⟨⟨"Terminal_Sent_ERRD_C8", false, 8⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"AIP", .msg⟩, .var ⟨"blindedQC", .msg⟩, .var ⟨"dT", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"UN", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .const (.pub "Timing_Data")]]⟩] : List Fact)
  acts := ([⟨⟨"FastPhaseEnds", false, 1⟩, [.var ⟨"DRRE", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "READ_RECORD"), .const (.pub "AFL")]]⟩,
     ⟨⟨"Terminal_Sent_ReadRecord_C8", false, 9⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"AIP", .msg⟩, .var ⟨"blindedQC", .msg⟩, .var ⟨"dT", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"UN", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Card_Responds_To_ReadRecord_C8:
      [ Card_Responded_To_ERRD_C8(~PAN, ATC, SKc, SKi, TRRE, DRRE),
        !AIP(~PAN, AIP),
        !Protected_Records(~PAN, protectedRecords),
        !Unprotected_Records(~PAN, unprotectedRecords),
        In(<'READ_RECORD', 'AFL'>) ]
    -->
      [ Out(< senc{protectedRecords}SKc, unprotectedRecords >),
        Card_Ready_For_Cryptogram_C8(~PAN, ATC, SKc, SKi, TRRE, DRRE) ]
-/

def rule_Card_Responds_To_ReadRecord_C8 : Rule where
  name := "Card_Responds_To_ReadRecord_C8"
  prems := ([⟨⟨"Card_Responded_To_ERRD_C8", false, 6⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"ATC", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"TRRE", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"AIP", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"AIP", .msg⟩]⟩,
     ⟨⟨"Protected_Records", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"protectedRecords", .msg⟩]⟩,
     ⟨⟨"Unprotected_Records", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"unprotectedRecords", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "READ_RECORD"), .const (.pub "AFL")]]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"senc", 2⟩ [.var ⟨"protectedRecords", .msg⟩, .var ⟨"SKc", .msg⟩], .var ⟨"unprotectedRecords", .msg⟩]]⟩,
     ⟨⟨"Card_Ready_For_Cryptogram_C8", false, 6⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"ATC", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"TRRE", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Receives_Records_LocalAuth_C8:
      let AIP = <'LocalAuth', AIP_Data2>
          SDA_Hash =  h(<~PAN, expDate, AIP>)
          protectedRecords = <~PAN, expDate, <<'14', SDA_Hash, QC>, sign4>>
          unprotectedRecords = <$CA, <'02', $Issuer, pubkIssuer, $CA>, sign2>
      in
      [ Terminal_Sent_ReadRecord_C8($Terminal, AIP, QC ^ r, dT, r, SKc, SKi, UN, DRRE),
        In(< senc{protectedRecords}SKc, unprotectedRecords >),
        !IssuingCA($Issuer, $CA),
        !CertCA($CA, <<'01', $CA, pubkCA, $CA>, sign1>) ]
    --[
        Eq( verify(sign1, <'01', $CA, pubkCA, $CA>, pubkCA), true),
        Eq( verify(sign2, <'02', $Issuer, pubkIssuer, $CA>, pubkCA), true),
        Eq( verify(sign4, <'14', SDA_Hash, QC>, pubkIssuer), true)
      ]->
      [ Terminal_Ready_For_Cryptogram_C8($Terminal, ~PAN, $Issuer, $CA,
          AIP, pubkIssuer, UN, SKc, SKi, expDate, DRRE) ]
-/

def rule_Terminal_Receives_Records_LocalAuth_C8 : Rule where
  name := "Terminal_Receives_Records_LocalAuth_C8"
  prems := ([⟨⟨"Terminal_Sent_ReadRecord_C8", false, 9⟩, [.var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .var ⟨"AIP_Data2", .msg⟩], .app ⟨"exp", 2⟩ [.var ⟨"QC", .msg⟩, .var ⟨"r", .msg⟩], .var ⟨"dT", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"UN", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "14"), .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .var ⟨"AIP_Data2", .msg⟩]]]], .var ⟨"QC", .msg⟩]], .var ⟨"sign4", .msg⟩]]], .var ⟨"SKc", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "02"), .app ⟨"pair", 2⟩ [.var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"pubkIssuer", .msg⟩, .var ⟨"CA", .pub⟩]]], .var ⟨"sign2", .msg⟩]]]]⟩,
     ⟨⟨"IssuingCA", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"CertCA", true, 2⟩, [.var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "01"), .app ⟨"pair", 2⟩ [.var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"pubkCA", .msg⟩, .var ⟨"CA", .pub⟩]]], .var ⟨"sign1", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.var ⟨"sign1", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "01"), .app ⟨"pair", 2⟩ [.var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"pubkCA", .msg⟩, .var ⟨"CA", .pub⟩]]], .var ⟨"pubkCA", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.var ⟨"sign2", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "02"), .app ⟨"pair", 2⟩ [.var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"pubkIssuer", .msg⟩, .var ⟨"CA", .pub⟩]]], .var ⟨"pubkCA", .msg⟩], .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Eq", false, 2⟩, [.app ⟨"verify", 3⟩ [.var ⟨"sign4", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "14"), .app ⟨"pair", 2⟩ [.app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .var ⟨"AIP_Data2", .msg⟩]]]], .var ⟨"QC", .msg⟩]], .var ⟨"pubkIssuer", .msg⟩], .app ⟨"true", 0⟩ []]⟩] : List Fact)
  concs := ([⟨⟨"Terminal_Ready_For_Cryptogram_C8", false, 11⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .var ⟨"AIP_Data2", .msg⟩], .var ⟨"pubkIssuer", .msg⟩, .var ⟨"UN", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"expDate", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Receives_Records_NoLocalAuth_C8:
      let AIP = <'NoLocalAuth', AIP_Data2>
          protectedRecords = <~PAN, expDate, <<'14', SDA_Hash, QC>, sign4>>
          unprotectedRecords = <$CA, <'02', $Issuer, pubkIssuer, $CA>, sign2>
      in
      [ Terminal_Sent_ReadRecord_C8($Terminal, AIP, blindedQC, dT, r, SKc, SKi, UN, DRRE),
        In(< senc{protectedRecords}SKc, unprotectedRecords >),
        !IssuingCA($Issuer, $CA),
        !CertCA($CA, <<'01', $CA, pubkCA, $CA>, sign1>) ]
    -->
      [ Terminal_Ready_For_Cryptogram_C8($Terminal, ~PAN, $Issuer, $CA,
          AIP, pubkIssuer, UN, SKc, SKi, expDate, DRRE) ]
-/

def rule_Terminal_Receives_Records_NoLocalAuth_C8 : Rule where
  name := "Terminal_Receives_Records_NoLocalAuth_C8"
  prems := ([⟨⟨"Terminal_Sent_ReadRecord_C8", false, 9⟩, [.var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .var ⟨"AIP_Data2", .msg⟩], .var ⟨"blindedQC", .msg⟩, .var ⟨"dT", .msg⟩, .var ⟨"r", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"UN", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"senc", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "14"), .app ⟨"pair", 2⟩ [.var ⟨"SDA_Hash", .msg⟩, .var ⟨"QC", .msg⟩]], .var ⟨"sign4", .msg⟩]]], .var ⟨"SKc", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "02"), .app ⟨"pair", 2⟩ [.var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"pubkIssuer", .msg⟩, .var ⟨"CA", .pub⟩]]], .var ⟨"sign2", .msg⟩]]]]⟩,
     ⟨⟨"IssuingCA", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"CertCA", true, 2⟩, [.var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "01"), .app ⟨"pair", 2⟩ [.var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"pubkCA", .msg⟩, .var ⟨"CA", .pub⟩]]], .var ⟨"sign1", .msg⟩]]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Terminal_Ready_For_Cryptogram_C8", false, 11⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .var ⟨"AIP_Data2", .msg⟩], .var ⟨"pubkIssuer", .msg⟩, .var ⟨"UN", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"expDate", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Sends_GenerateAC_C8:
      let CVMR = CVM
          TRMD = CVM
          country = 'Switzerland'
          TVR = 'TVR'
          currency = 'CHF'
          date = 'YYMMDD'
          type = 'Purchase'
          CDOL1 = <$amount, country, TVR, currency, date, type, UN, CVMR, TRMD>
          X = CDOL1
      in
      [ Terminal_Ready_For_Cryptogram_C8($Terminal, ~PAN, $Issuer, $CA,
          AIP, pubkIssuer, UN, SKc, SKi, expDate, DRRE),
        !Value($amount, value),
        In(< acType, CVM >) ]
    --[ ValidCVM(CVM) ]->
      [ Out(< 'GENERATE_AC', acType, CDOL1 >),
        Terminal_Sent_GenerateAC_C8($Terminal, ~PAN, $Issuer, $CA,
          X, AIP, pubkIssuer, acType, CVM, SKc, SKi, expDate, DRRE) ]
-/

def rule_Terminal_Sends_GenerateAC_C8 : Rule where
  name := "Terminal_Sends_GenerateAC_C8"
  prems := ([⟨⟨"Terminal_Ready_For_Cryptogram_C8", false, 11⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .var ⟨"AIP", .msg⟩, .var ⟨"pubkIssuer", .msg⟩, .var ⟨"UN", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"expDate", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"Value", true, 2⟩, [.var ⟨"amount", .pub⟩, .var ⟨"value", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"acType", .msg⟩, .var ⟨"CVM", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"ValidCVM", false, 1⟩, [.var ⟨"CVM", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "GENERATE_AC"), .app ⟨"pair", 2⟩ [.var ⟨"acType", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .var ⟨"CVM", .msg⟩]]]]]]]]]]]⟩,
     ⟨⟨"Terminal_Sent_GenerateAC_C8", false, 13⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .var ⟨"CVM", .msg⟩]]]]]]]], .var ⟨"AIP", .msg⟩, .var ⟨"pubkIssuer", .msg⟩, .var ⟨"acType", .msg⟩, .var ⟨"CVM", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"expDate", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Card_Responds_To_GenerateAC_CopyIAD_C8:
      let AIP = <AIP_Data1, 'CopyIAD'>
          CDOL1 = <amount, country, TVR, currecy, date, type, TRRE, CVMR, TRMD>
          CVM = TRMD
          X = CDOL1
          SDA_Hash = h(<~PAN, expDate, AIP>)
          IAD = 'IAD'
          IAD_MAC = MAC(SKi, <'0000', X, TRRE, DRRE, CID, ATC, CVM, IAD, SDA_Hash>)
          AC = MAC(f(~MK, ATC), <X, AIP, ATC, IAD_MAC>)
          EDA_MAC = MAC(SKi, <'0000', AC, IAD_MAC>)
          IAD_terminal = <IAD, IAD_MAC>
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, 'C8'>
          protectedRecords = <~PAN, expDate, Cert>
      in
      [ Card_Ready_For_Cryptogram_C8(~PAN, ATC, SKc, SKi, TRRE, DRRE),
        !AIP(~PAN, AIP),
        !Shk(~PAN, ~MK),
        !IssuingIssuer(~PAN, $Issuer),
        !Protected_Records(~PAN, protectedRecords),
        !SDA_Hash(~PAN, SDA_Hash),
        In(< 'GENERATE_AC', CID, CDOL1 >)
      ]
    --[ SupportedCVM(~PAN, CVM),
        Running(~PAN, 'Terminal', <'Card', 'Terminal', transaction>),
        Running(~PAN, $Issuer, <'Card', 'Issuer', transaction>) ]->
      [ Out(< CID, ATC, CVM, AC, IAD, EDA_MAC >) ]
-/

def rule_Card_Responds_To_GenerateAC_CopyIAD_C8 : Rule where
  name := "Card_Responds_To_GenerateAC_CopyIAD_C8"
  prems := ([⟨⟨"Card_Ready_For_Cryptogram_C8", false, 6⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"ATC", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"TRRE", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"AIP", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]⟩,
     ⟨⟨"Shk", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"MK", .fresh⟩]⟩,
     ⟨⟨"IssuingIssuer", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Protected_Records", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .var ⟨"Cert", .msg⟩]]]⟩,
     ⟨⟨"SDA_Hash", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "GENERATE_AC"), .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]]]]]⟩] : List Fact)
  acts := ([⟨⟨"SupportedCVM", false, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"TRMD", .msg⟩]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"PAN", .fresh⟩, .const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]]]]]]]]]]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]]]]]]]]]], .const (.pub "C8")]]]]]]]]]]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]]]]]]]]]]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]]]]]]]]]], .const (.pub "C8")]]]]]]]]]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]]]]]]]]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]]]]]]]]]]]]], .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]]]]]]]]]]]]]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Card_Responds_To_GenerateAC_NoCopyIAD_C8:
      let AIP = <AIP_Data1, 'NoCopyIAD'>
          CDOL1 = <amount, country, TVR, currecy, date, type, TRRE, CVMR, TRMD>
          CVM = TRMD
          X = CDOL1
          SDA_Hash = h(<~PAN, expDate, AIP>)
          IAD = 'IAD'
          IAD_MAC = MAC(SKi, <'0000', X, TRRE, DRRE, CID, ATC, CVM, IAD, SDA_Hash>)
          AC = MAC(f(~MK, ATC), <X, AIP, ATC, '0000'>)
          EDA_MAC = MAC(SKi, <'0000', AC, IAD_MAC>)
          IAD_terminal = IAD
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, 'C8'>
          protectedRecords = <~PAN, expDate, Cert>
      in
      [ Card_Ready_For_Cryptogram_C8(~PAN, ATC, SKc, SKi, TRRE, DRRE),
        !AIP(~PAN, AIP),
        !Shk(~PAN, ~MK),
        !IssuingIssuer(~PAN, $Issuer),
        !Protected_Records(~PAN, protectedRecords),
        !SDA_Hash(~PAN, SDA_Hash),
        In(< 'GENERATE_AC', CID, CDOL1 >)
      ]
    --[ SupportedCVM(~PAN, CVM),
        Running(~PAN, 'Terminal', <'Card', 'Terminal', transaction>),
        Running(~PAN, $Issuer, <'Card', 'Issuer', transaction>) ]->
      [ Out(< CID, ATC, CVM, AC, IAD, EDA_MAC >) ]
-/

def rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8 : Rule where
  name := "Card_Responds_To_GenerateAC_NoCopyIAD_C8"
  prems := ([⟨⟨"Card_Ready_For_Cryptogram_C8", false, 6⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"ATC", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"TRRE", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"AIP", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")]]⟩,
     ⟨⟨"Shk", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"MK", .fresh⟩]⟩,
     ⟨⟨"IssuingIssuer", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Protected_Records", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .var ⟨"Cert", .msg⟩]]]⟩,
     ⟨⟨"SDA_Hash", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")]]]]]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.const (.pub "GENERATE_AC"), .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]]]]]⟩] : List Fact)
  acts := ([⟨⟨"SupportedCVM", false, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"TRMD", .msg⟩]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"PAN", .fresh⟩, .const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "0000")]]]], .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .const (.pub "C8")]]]]]]]]]]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "0000")]]]], .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .const (.pub "C8")]]]]]]]]]]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "0000")]]]], .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "0000")]]]], .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currecy", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"TRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TRMD", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "IAD"), .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")]]]]]]]]]]]]]]]]]]]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Receives_AC_CopyIAD_C8:
      let AIP = <AIP_Data1, 'CopyIAD'>
          CDOL1 = <$amount, 'Switzerland', 'TVR', 'CHF', 'YYMMDD', 'Purchase', UN, CVMR, TRMD>
          X = CDOL1
          SDA_Hash = h(<~PAN, expDate, AIP>)
          IAD_MAC = MAC(SKi, <'0000', X, UN, DRRE, CID, ATC, CVM, IAD, SDA_Hash>)
          IAD_terminal = <IAD, IAD_MAC>
          EDA_MAC = MAC(SKi, <'0000', AC, IAD_MAC>)
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, 'C8'>
      in
      [ Terminal_Sent_GenerateAC_C8($Terminal, ~PAN, $Issuer, $CA,
          X, AIP, pubkIssuer, acType, CVM2, SKc, SKi, expDate, DRRE),
        In(< CID, ATC, CVM, AC, IAD, EDA_MAC >),
        Fr(~channelID),
        !Value($amount, value) ]
    --[ CompatibleCVM(CVM, CVM2),
        Running($Terminal, $Issuer, <'Terminal', 'Issuer', transaction>) ]->
      [ Terminal_Ready_For_CVM_C8($Terminal, $Issuer, $CA,
          X, AIP, pubkIssuer, CVM, CID, transaction, ~channelID, value, DRRE) ]
-/

def rule_Terminal_Receives_AC_CopyIAD_C8 : Rule where
  name := "Terminal_Receives_AC_CopyIAD_C8"
  prems := ([⟨⟨"Terminal_Sent_GenerateAC_C8", false, 13⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .var ⟨"pubkIssuer", .msg⟩, .var ⟨"acType", .msg⟩, .var ⟨"CVM2", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"expDate", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]]]]]]]]]]]]]]]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"channelID", .fresh⟩]⟩,
     ⟨⟨"Value", true, 2⟩, [.var ⟨"amount", .pub⟩, .var ⟨"value", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"CompatibleCVM", false, 2⟩, [.var ⟨"CVM", .msg⟩, .var ⟨"CVM2", .msg⟩]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]]]]]]]]]], .const (.pub "C8")]]]]]]]]]]⟩] : List Fact)
  concs := ([⟨⟨"Terminal_Ready_For_CVM_C8", false, 12⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .var ⟨"pubkIssuer", .msg⟩, .var ⟨"CVM", .msg⟩, .var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")]]]]]]]]]]]]]], .const (.pub "C8")]]]]]]], .var ⟨"channelID", .fresh⟩, .var ⟨"value", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Receives_AC_NoCopyIAD_C8:
      let AIP = <AIP_Data1, 'NoCopyIAD'>
          CDOL1 = <$amount, 'Switzerland', 'TVR', 'CHF', 'YYMMDD', 'Purchase', UN, CVMR, TRMD>
          X = CDOL1
          SDA_Hash = h(<~PAN, expDate, AIP>)
          IAD_MAC = MAC(SKi, <'0000', X, UN, DRRE, CID, ATC, CVM, IAD, SDA_Hash>)
          IAD_terminal = IAD
          EDA_MAC = MAC(SKi, <'0000', AC, IAD_MAC>)
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, 'C8'>
      in
      [ Terminal_Sent_GenerateAC_C8($Terminal, ~PAN, $Issuer, $CA,
          X, AIP, pubkIssuer, acType, CVM2, SKc, SKi, expDate, DRRE),
        In(< CID, ATC, CVM, AC, IAD, EDA_MAC >),
        Fr(~channelID),
        !Value($amount, value) ]
    --[ CompatibleCVM(CVM, CVM2),
        Running($Terminal, $Issuer, <'Terminal', 'Issuer', transaction>) ]->
      [ Terminal_Ready_For_CVM_C8($Terminal, $Issuer, $CA,
          X, AIP, pubkIssuer, CVM, CID, transaction, ~channelID, value, DRRE) ]
-/

def rule_Terminal_Receives_AC_NoCopyIAD_C8 : Rule where
  name := "Terminal_Receives_AC_NoCopyIAD_C8"
  prems := ([⟨⟨"Terminal_Sent_GenerateAC_C8", false, 13⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")], .var ⟨"pubkIssuer", .msg⟩, .var ⟨"acType", .msg⟩, .var ⟨"CVM2", .msg⟩, .var ⟨"SKc", .msg⟩, .var ⟨"SKi", .msg⟩, .var ⟨"expDate", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"MAC", 2⟩ [.var ⟨"SKi", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "0000"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"DRRE", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .app ⟨"h", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"expDate", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")]]]]]]]]]]]]]]]]]]]]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"channelID", .fresh⟩]⟩,
     ⟨⟨"Value", true, 2⟩, [.var ⟨"amount", .pub⟩, .var ⟨"value", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"CompatibleCVM", false, 2⟩, [.var ⟨"CVM", .msg⟩, .var ⟨"CVM2", .msg⟩]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .const (.pub "C8")]]]]]]]]]]⟩] : List Fact)
  concs := ([⟨⟨"Terminal_Ready_For_CVM_C8", false, 12⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")], .var ⟨"pubkIssuer", .msg⟩, .var ⟨"CVM", .msg⟩, .var ⟨"CID", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .const (.pub "C8")]]]]]]], .var ⟨"channelID", .fresh⟩, .var ⟨"value", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Processes_CVM_NoCVM_C8:
      [ Terminal_Ready_For_CVM_C8($Terminal, $Issuer, $CA,
          X, AIP, pubkIssuer, 'NoCVM', CID, transaction, ~channelID, 'Low', DRRE) ]
    -->
      [ Terminal_Processed_CVM_C8($Terminal, $Issuer, $CA,
          X, AIP, pubkIssuer, 'NoCVM', CID, transaction, ~channelID, 'Low', 'Null', DRRE) ]
-/

def rule_Terminal_Processes_CVM_NoCVM_C8 : Rule where
  name := "Terminal_Processes_CVM_NoCVM_C8"
  prems := ([⟨⟨"Terminal_Ready_For_CVM_C8", false, 12⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .var ⟨"X", .msg⟩, .var ⟨"AIP", .msg⟩, .var ⟨"pubkIssuer", .msg⟩, .const (.pub "NoCVM"), .var ⟨"CID", .msg⟩, .var ⟨"transaction", .msg⟩, .var ⟨"channelID", .fresh⟩, .const (.pub "Low"), .var ⟨"DRRE", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Terminal_Processed_CVM_C8", false, 13⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .var ⟨"X", .msg⟩, .var ⟨"AIP", .msg⟩, .var ⟨"pubkIssuer", .msg⟩, .const (.pub "NoCVM"), .var ⟨"CID", .msg⟩, .var ⟨"transaction", .msg⟩, .var ⟨"channelID", .fresh⟩, .const (.pub "Low"), .const (.pub "Null"), .var ⟨"DRRE", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Processes_CVM_OnlinePIN_C8:
      let CID = 'ARQC'
          CVM = 'OnlinePIN'
          encPIN = aenc{PIN}pubkIssuer
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, 'C8'>
      in
      [ Terminal_Ready_For_CVM_C8($Terminal, $Issuer, $CA,
          X, AIP, pubkIssuer, CVM, CID, transaction, ~channelID, value, DRRE),
        !Entered_PIN(~PAN, PIN)]
    -->
      [ Terminal_Processed_CVM_C8($Terminal, $Issuer, $CA,
          X, AIP, pubkIssuer, CVM, CID, transaction, ~channelID, value, encPIN, DRRE) ]
-/

def rule_Terminal_Processes_CVM_OnlinePIN_C8 : Rule where
  name := "Terminal_Processes_CVM_OnlinePIN_C8"
  prems := ([⟨⟨"Terminal_Ready_For_CVM_C8", false, 12⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .var ⟨"X", .msg⟩, .var ⟨"AIP", .msg⟩, .var ⟨"pubkIssuer", .msg⟩, .const (.pub "OnlinePIN"), .const (.pub "ARQC"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "OnlinePIN"), .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]], .var ⟨"channelID", .fresh⟩, .var ⟨"value", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"Entered_PIN", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"PIN", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Terminal_Processed_CVM_C8", false, 13⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .var ⟨"X", .msg⟩, .var ⟨"AIP", .msg⟩, .var ⟨"pubkIssuer", .msg⟩, .const (.pub "OnlinePIN"), .const (.pub "ARQC"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "OnlinePIN"), .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]], .var ⟨"channelID", .fresh⟩, .var ⟨"value", .msg⟩, .app ⟨"aenc", 2⟩ [.var ⟨"PIN", .msg⟩, .var ⟨"pubkIssuer", .msg⟩], .var ⟨"DRRE", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Processes_CVM_ODCVM_C8:
      [ Terminal_Ready_For_CVM_C8($Terminal, $Issuer, $CA,
          X, AIP, pubkIssuer, 'ODCVM', CID, transaction, ~channelID, value, DRRE) ]
    -->
      [ Terminal_Processed_CVM_C8($Terminal, $Issuer, $CA,
          X, AIP, pubkIssuer, 'ODCVM', CID, transaction, ~channelID, value, 'Null', DRRE) ]
-/

def rule_Terminal_Processes_CVM_ODCVM_C8 : Rule where
  name := "Terminal_Processes_CVM_ODCVM_C8"
  prems := ([⟨⟨"Terminal_Ready_For_CVM_C8", false, 12⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .var ⟨"X", .msg⟩, .var ⟨"AIP", .msg⟩, .var ⟨"pubkIssuer", .msg⟩, .const (.pub "ODCVM"), .var ⟨"CID", .msg⟩, .var ⟨"transaction", .msg⟩, .var ⟨"channelID", .fresh⟩, .var ⟨"value", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Terminal_Processed_CVM_C8", false, 13⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .var ⟨"X", .msg⟩, .var ⟨"AIP", .msg⟩, .var ⟨"pubkIssuer", .msg⟩, .const (.pub "ODCVM"), .var ⟨"CID", .msg⟩, .var ⟨"transaction", .msg⟩, .var ⟨"channelID", .fresh⟩, .var ⟨"value", .msg⟩, .const (.pub "Null"), .var ⟨"DRRE", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Sends_Transaction_to_Issuer_C8:
    [ Terminal_Processed_CVM_C8($Terminal, $Issuer, $CA,
        X, AIP, pubkIssuer, CVM, CID, transaction, ~channelID, value, encPIN, DRRE) ]
  -->
    [ Terminal_Sent_Transaction_to_Issuer_C8($Terminal, $Issuer, $CA,
        X, AIP, pubkIssuer, CVM, CID, transaction, ~channelID, value, DRRE),
      Send($Terminal, $Issuer, <~channelID, '1'>, <transaction, encPIN>) ]
-/

def rule_Terminal_Sends_Transaction_to_Issuer_C8 : Rule where
  name := "Terminal_Sends_Transaction_to_Issuer_C8"
  prems := ([⟨⟨"Terminal_Processed_CVM_C8", false, 13⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .var ⟨"X", .msg⟩, .var ⟨"AIP", .msg⟩, .var ⟨"pubkIssuer", .msg⟩, .var ⟨"CVM", .msg⟩, .var ⟨"CID", .msg⟩, .var ⟨"transaction", .msg⟩, .var ⟨"channelID", .fresh⟩, .var ⟨"value", .msg⟩, .var ⟨"encPIN", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Terminal_Sent_Transaction_to_Issuer_C8", false, 12⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .var ⟨"X", .msg⟩, .var ⟨"AIP", .msg⟩, .var ⟨"pubkIssuer", .msg⟩, .var ⟨"CVM", .msg⟩, .var ⟨"CID", .msg⟩, .var ⟨"transaction", .msg⟩, .var ⟨"channelID", .fresh⟩, .var ⟨"value", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"Send", false, 4⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"channelID", .fresh⟩, .const (.pub "1")], .app ⟨"pair", 2⟩ [.var ⟨"transaction", .msg⟩, .var ⟨"encPIN", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Terminal_Commits_ARQC_C8:
      let CVM = 'NoCVM'
          value = 'Low'
          AIP_Data1 = 'LocalAuth'
          AIP_Data2 = 'NoCopyIAD'
          AIP = <AIP_Data1, AIP_Data2>
          X = <$amount, 'Switzerland', 'TVR', 'CHF', 'YYMMDD', 'Purchase', UN, CVMR, TRMD>
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, 'C8'>
      in
      [ Terminal_Sent_Transaction_to_Issuer_C8($Terminal, $Issuer, $CA,
          X, AIP, pubkIssuer, CVM, 'ARQC', transaction, ~channelID, value, DRRE),
        Recv($Issuer, $Terminal, <~channelID, '2'>, <'ARC', ARPC>) ]
    --[ TerminalAccepts(transaction),
        CheckRelayResistance(~PAN, UN, DRRE),
        Commit('Terminal', ~PAN, <'Card', 'Terminal', transaction>),
        Commit($Terminal, $Issuer, <'Issuer', 'Terminal', transaction>),
        Honest($CA), Honest($Issuer), Honest($Terminal), Honest(~PAN) ]->
      [ ]
-/

def rule_Terminal_Commits_ARQC_C8 : Rule where
  name := "Terminal_Commits_ARQC_C8"
  prems := ([⟨⟨"Terminal_Sent_Transaction_to_Issuer_C8", false, 12⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .var ⟨"pubkIssuer", .msg⟩, .const (.pub "NoCVM"), .const (.pub "ARQC"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]], .var ⟨"channelID", .fresh⟩, .const (.pub "Low"), .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"Recv", false, 4⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"channelID", .fresh⟩, .const (.pub "2")], .app ⟨"pair", 2⟩ [.const (.pub "ARC"), .var ⟨"ARPC", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"TerminalAccepts", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]]]⟩,
     ⟨⟨"CheckRelayResistance", false, 3⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"UN", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"Commit", false, 3⟩, [.const (.pub "Terminal"), .var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]]]]]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Terminal", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule Terminal_Commits_TC_C8:
    let CVM = 'NoCVM'
        value = 'Low'
        AIP_Data1 = 'LocalAuth'
        AIP_Data2 = 'NoCopyIAD'
        AIP = <AIP_Data1, AIP_Data2>
        X = <$amount, 'Switzerland', 'TVR', 'CHF', 'YYMMDD', 'Purchase', UN, CVMR, TRMD>
        transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, 'C8'>
    in
    [ Terminal_Sent_Transaction_to_Issuer_C8($Terminal, $Issuer, $CA,
        X, AIP, pubkIssuer, CVM, 'TC', transaction, ~channelID, value, DRRE) ]
  --[ TerminalAccepts(transaction),
      CheckRelayResistance(~PAN, UN, DRRE),
      OfflineAuth(),
      Commit('Terminal', ~PAN, <'Card', 'Terminal', transaction>),
      Honest($CA), Honest($Issuer), Honest($Terminal), Honest(~PAN) ]->
    [ ]
-/

def rule_Terminal_Commits_TC_C8 : Rule where
  name := "Terminal_Commits_TC_C8"
  prems := ([⟨⟨"Terminal_Sent_Transaction_to_Issuer_C8", false, 12⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .var ⟨"pubkIssuer", .msg⟩, .const (.pub "NoCVM"), .const (.pub "TC"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]], .var ⟨"channelID", .fresh⟩, .const (.pub "Low"), .var ⟨"DRRE", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"TerminalAccepts", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]]]⟩,
     ⟨⟨"CheckRelayResistance", false, 3⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"UN", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"OfflineAuth", false, 0⟩, []⟩,
     ⟨⟨"Commit", false, 3⟩, [.const (.pub "Terminal"), .var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Terminal", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule Issuer_Receives_CopyIAD_AC:
      let IAD_terminal = <IAD, IAD_MAC>
          AIP = <AIP_Data1, 'CopyIAD'>
          AC = MAC(f(~MK, ATC), <X, AIP, ATC, IAD_MAC>)
          ARPC = MAC_arpc(f(~MK, ATC), AC XOR p8('ARC'))
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, AID>
      in
      [ Recv($Terminal, $Issuer, <channelID, '1'>,
          <transaction, encPIN>),
        !Shk(~PAN, ~MK),
        !IssuingIssuer(~PAN, $Issuer) ]
    --[ Once(<~PAN, ATC, 'Issuer'>) ]->
      [ Issuer_Checked_AC($Issuer, $Terminal, transaction, encPIN, channelID, ARPC) ]
-/

def rule_Issuer_Receives_CopyIAD_AC : Rule where
  name := "Issuer_Receives_CopyIAD_AC"
  prems := ([⟨⟨"Recv", false, 4⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"channelID", .msg⟩, .const (.pub "1")], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .var ⟨"IAD_MAC", .msg⟩]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .var ⟨"IAD_MAC", .msg⟩], .var ⟨"AID", .msg⟩]]]]]]], .var ⟨"encPIN", .msg⟩]]⟩,
     ⟨⟨"Shk", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"MK", .fresh⟩]⟩,
     ⟨⟨"IssuingIssuer", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"Once", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "Issuer")]]]⟩] : List Fact)
  concs := ([⟨⟨"Issuer_Checked_AC", false, 6⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .var ⟨"IAD_MAC", .msg⟩]]]], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .var ⟨"IAD_MAC", .msg⟩], .var ⟨"AID", .msg⟩]]]]]]], .var ⟨"encPIN", .msg⟩, .var ⟨"channelID", .msg⟩, .app ⟨"MAC_arpc", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"xor", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"AIP_Data1", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .var ⟨"IAD_MAC", .msg⟩]]]], .app ⟨"p8", 1⟩ [.const (.pub "ARC")]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Issuer_Receives_NoCopyIAD_AC:
      let AC = MAC(f(~MK, ATC), <X, AIP, ATC, '0000'>)
          ARPC = MAC_arpc(f(~MK, ATC), AC XOR p8('ARC'))
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD, AID>
      in
      [ Recv($Terminal, $Issuer, <channelID, '1'>,
          <transaction, encPIN>),
        !Shk(~PAN, ~MK),
        !IssuingIssuer(~PAN, $Issuer) ]
    --[ Once(<~PAN, ATC, 'Issuer'>),
        NEq(snd(AIP), 'CopyIAD') ]->
      [ Issuer_Checked_AC($Issuer, $Terminal, transaction, encPIN, channelID, ARPC) ]
-/

def rule_Issuer_Receives_NoCopyIAD_AC : Rule where
  name := "Issuer_Receives_NoCopyIAD_AC"
  prems := ([⟨⟨"Recv", false, 4⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"channelID", .msg⟩, .const (.pub "1")], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "0000")]]]], .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]], .var ⟨"encPIN", .msg⟩]]⟩,
     ⟨⟨"Shk", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"MK", .fresh⟩]⟩,
     ⟨⟨"IssuingIssuer", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"Issuer", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"Once", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "Issuer")]]]⟩,
     ⟨⟨"NEq", false, 2⟩, [.app ⟨"snd", 1⟩ [.var ⟨"AIP", .msg⟩], .const (.pub "CopyIAD")]⟩] : List Fact)
  concs := ([⟨⟨"Issuer_Checked_AC", false, 6⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "0000")]]]], .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]], .var ⟨"encPIN", .msg⟩, .var ⟨"channelID", .msg⟩, .app ⟨"MAC_arpc", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"xor", 2⟩ [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "0000")]]]], .app ⟨"p8", 1⟩ [.const (.pub "ARC")]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Issuer_Receives_AC_CopyIAD_Failed:
      let IAD_terminal = <IAD, IAD_MAC>
          AIP = <futherData, 'CopyIAD'>
          correctAC = MAC(f(~MK, ATC), <X, AIP, ATC, IAD_MAC>)
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, AID>
      in
      [ Recv($Terminal, $Issuer, <channelID, '1'>,
          <transaction, encPIN>),
        !Shk(~PAN, ~MK) ]
    --[ NEq(correctAC, AC),
        IssuerDeclines(transaction) ]->
      [ ]
-/

def rule_Issuer_Receives_AC_CopyIAD_Failed : Rule where
  name := "Issuer_Receives_AC_CopyIAD_Failed"
  prems := ([⟨⟨"Recv", false, 4⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"channelID", .msg⟩, .const (.pub "1")], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"futherData", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .var ⟨"IAD_MAC", .msg⟩], .var ⟨"AID", .msg⟩]]]]]]], .var ⟨"encPIN", .msg⟩]]⟩,
     ⟨⟨"Shk", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"MK", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"NEq", false, 2⟩, [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"futherData", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .var ⟨"IAD_MAC", .msg⟩]]]], .var ⟨"AC", .msg⟩]⟩,
     ⟨⟨"IssuerDeclines", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"futherData", .msg⟩, .const (.pub "CopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .var ⟨"IAD_MAC", .msg⟩], .var ⟨"AID", .msg⟩]]]]]]]]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule Issuer_Receives_AC_NoCopyIAD_Failed:
      let correctAC = MAC(f(~MK, ATC), <X, AIP, ATC, '0000'>)
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD, AID>
      in
      [ Recv($Terminal, $Issuer, <channelID, '1'>,
          <transaction, encPIN>),
        !Shk(~PAN, ~MK) ]
    --[ NEq(correctAC, AC),
        IssuerDeclines(transaction),
        NEq(snd(AIP), 'CopyIAD') ]->
      [ ]
-/

def rule_Issuer_Receives_AC_NoCopyIAD_Failed : Rule where
  name := "Issuer_Receives_AC_NoCopyIAD_Failed"
  prems := ([⟨⟨"Recv", false, 4⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"channelID", .msg⟩, .const (.pub "1")], .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]], .var ⟨"encPIN", .msg⟩]]⟩,
     ⟨⟨"Shk", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"MK", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"NEq", false, 2⟩, [.app ⟨"MAC", 2⟩ [.app ⟨"f", 2⟩ [.var ⟨"MK", .fresh⟩, .var ⟨"ATC", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .const (.pub "0000")]]]], .var ⟨"AC", .msg⟩]⟩,
     ⟨⟨"IssuerDeclines", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]]]⟩,
     ⟨⟨"NEq", false, 2⟩, [.app ⟨"snd", 1⟩ [.var ⟨"AIP", .msg⟩], .const (.pub "CopyIAD")]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule Issuer_Processes_CVM_NotOnlinePIN:
      let transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, AID>
      in
      [ Issuer_Checked_AC($Issuer, $Terminal, transaction, 'Null', channelID, ARPC) ]
    --[ NEq(CVM, 'OnlinePIN'),
        Running($Issuer, $Terminal, <'Issuer', 'Terminal', transaction>) ]->
      [ Issuer_Commits($Issuer, $Terminal, transaction, channelID, ARPC) ]
-/

def rule_Issuer_Processes_CVM_NotOnlinePIN : Rule where
  name := "Issuer_Processes_CVM_NotOnlinePIN"
  prems := ([⟨⟨"Issuer_Checked_AC", false, 6⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]], .const (.pub "Null"), .var ⟨"channelID", .msg⟩, .var ⟨"ARPC", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"NEq", false, 2⟩, [.var ⟨"CVM", .msg⟩, .const (.pub "OnlinePIN")]⟩,
     ⟨⟨"Running", false, 3⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]]]]]⟩] : List Fact)
  concs := ([⟨⟨"Issuer_Commits", false, 5⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]], .var ⟨"channelID", .msg⟩, .var ⟨"ARPC", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Issuer_Processes_CVM_OnlinePIN:
      let encPIN = aenc{PIN}pk(~privkIssuer)
          transaction = <~PAN, AIP, 'OnlinePIN', X, ATC, AC, IAD_terminal, AID>
      in
      [ Issuer_Checked_AC($Issuer, $Terminal, transaction, encPIN, channelID, ARPC),
        !LtkIssuer($Issuer, ~privkIssuer),
        !PIN(~PAN, PIN) ]
    --[ Running($Issuer, $Terminal, <'Issuer', 'Terminal', transaction>) ]->
      [ Issuer_Commits($Issuer, $Terminal, transaction, channelID, ARPC) ]
-/

def rule_Issuer_Processes_CVM_OnlinePIN : Rule where
  name := "Issuer_Processes_CVM_OnlinePIN"
  prems := ([⟨⟨"Issuer_Checked_AC", false, 6⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "OnlinePIN"), .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]], .app ⟨"aenc", 2⟩ [.var ⟨"PIN", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"privkIssuer", .fresh⟩]], .var ⟨"channelID", .msg⟩, .var ⟨"ARPC", .msg⟩]⟩,
     ⟨⟨"LtkIssuer", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"privkIssuer", .fresh⟩]⟩,
     ⟨⟨"PIN", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"PIN", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Running", false, 3⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "OnlinePIN"), .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]]]]]⟩] : List Fact)
  concs := ([⟨⟨"Issuer_Commits", false, 5⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"AIP", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "OnlinePIN"), .app ⟨"pair", 2⟩ [.var ⟨"X", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]], .var ⟨"channelID", .msg⟩, .var ⟨"ARPC", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Issuer_Commits:
      let CDOL1 = <amount, country, TVR, currency, date, type, UN, CVMR, TRMD>
          X = CDOL1
          AID2 = 'C8'
          AIP_Data1 = 'LocalAuth'
          AIP_Data2 = 'NoCopyIAD'
          AIP = <AIP_Data1, AIP_Data2>
          value = 'Low'
          transaction = <~PAN, AIP, CVM, X, ATC, AC, IAD_terminal, AID>
      in
      [ Issuer_Commits($Issuer, $Terminal, transaction, channelID, ARPC),
        !Value(amount, value),
        !AID(~PAN, AID2),
        !IssuingCA($Issuer, $CA) ]
    --[ Commit($Issuer, ~PAN, <'Card', 'Issuer', transaction>),
        Commit($Issuer, $Terminal, <'Terminal', 'Issuer', transaction>),
        Honest($CA), Honest($Issuer), Honest($Terminal), Honest(~PAN) ]->
      [ Send($Issuer, $Terminal, <channelID, '2'>, <'ARC', ARPC>) ]
-/

def rule_Issuer_Commits : Rule where
  name := "Issuer_Commits"
  prems := ([⟨⟨"Issuer_Commits", false, 5⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currency", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]], .var ⟨"channelID", .msg⟩, .var ⟨"ARPC", .msg⟩]⟩,
     ⟨⟨"Value", true, 2⟩, [.var ⟨"amount", .msg⟩, .const (.pub "Low")]⟩,
     ⟨⟨"AID", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .const (.pub "C8")]⟩,
     ⟨⟨"IssuingCA", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"Commit", false, 3⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currency", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]]]]]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "LocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currency", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Terminal", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Send", false, 4⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"channelID", .msg⟩, .const (.pub "2")], .app ⟨"pair", 2⟩ [.const (.pub "ARC"), .var ⟨"ARPC", .msg⟩]]⟩] : List Fact)

/-- restriction equal: "All a b #i. Eq(a, b)@i ==> a = b" -/
def restriction_equal : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"b", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Eq", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "i")
          (.eq (.var ⟨"a", .msg⟩) (.var ⟨"b", .msg⟩)))))

/-- restriction not_equal: "All a #i. NEq(a, a)@i ==> F" -/
def restriction_not_equal : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .not (.act ⟨⟨"NEq", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"a", .msg⟩]⟩ "i")))

/-- restriction once: "All a #i #j. Once(a)@i & Once(a)@j ==> #i = #j" -/
def restriction_once : Formula :=
  .all ⟨"a", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .imp
          (.and
            (.act ⟨⟨"Once", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "i")
            (.act ⟨⟨"Once", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "j"))
          (.tpeq "i" "j"))))

/-- restriction unique_role: "All A r1 r2 #i #j. Role(A, r1)@i & Role(A, r2)@j ==> r1 = r2" -/
def restriction_unique_role : Formula :=
  .all ⟨"A", .msg⟩ (
    .all ⟨"r1", .msg⟩ (
      .all ⟨"r2", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .all ⟨"j", .temp⟩ (
            .imp
              (.and
                (.act ⟨⟨"Role", false, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"r1", .msg⟩]⟩ "i")
                (.act ⟨⟨"Role", false, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"r2", .msg⟩]⟩ "j"))
              (.eq (.var ⟨"r1", .msg⟩) (.var ⟨"r2", .msg⟩)))))))

/-- restriction valid_CVM: "All CVM #i.
    ValidCVM(CVM)@i ==> CVM = 'NoCVM' | CVM = 'OnlinePIN' | CVM = 'ODCVM'" -/
def restriction_valid_CVM : Formula :=
  .all ⟨"CVM", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .imp
        (.act ⟨⟨"ValidCVM", false, 1⟩, [.var ⟨"CVM", .msg⟩]⟩ "i")
        (.or
          (.or
            (.eq (.var ⟨"CVM", .msg⟩) (.const (.pub "NoCVM")))
            (.eq (.var ⟨"CVM", .msg⟩) (.const (.pub "OnlinePIN"))))
          (.eq (.var ⟨"CVM", .msg⟩) (.const (.pub "ODCVM"))))))

/-- restriction supported_CVM: "All PAN #i #j.
    SupportedCVM(PAN, 'OnlinePIN')@i & SupportedCVM(PAN, 'ODCVM')@j ==> F" -/
def restriction_supported_CVM : Formula :=
  .all ⟨"PAN", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .all ⟨"j", .temp⟩ (
        .not (.and
            (.act ⟨⟨"SupportedCVM", false, 2⟩, [.var ⟨"PAN", .msg⟩, .const (.pub "OnlinePIN")]⟩ "i")
            (.act ⟨⟨"SupportedCVM", false, 2⟩, [.var ⟨"PAN", .msg⟩, .const (.pub "ODCVM")]⟩ "j")))))

/-- restriction compatible_CVM: "All CVM1 CVM2 #i.
    CompatibleCVM(CVM1, CVM2)@i ==> CVM1 = 'NoCVM' | CVM1 = CVM2" -/
def restriction_compatible_CVM : Formula :=
  .all ⟨"CVM1", .msg⟩ (
    .all ⟨"CVM2", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"CompatibleCVM", false, 2⟩, [.var ⟨"CVM1", .msg⟩, .var ⟨"CVM2", .msg⟩]⟩ "i")
          (.or
            (.eq (.var ⟨"CVM1", .msg⟩) (.const (.pub "NoCVM")))
            (.eq (.var ⟨"CVM1", .msg⟩) (.var ⟨"CVM2", .msg⟩))))))

/-- lemma executable: exists-trace
  "Ex Issuer PAN t #i #j #k #l.
      i < j &
      Running(PAN, 'Terminal', <'Card', 'Terminal', t>)@i &
      Commit('Terminal', PAN, <'Card', 'Terminal', t>)@j &
      k < l &
      Running(PAN, Issuer, <'Card', 'Issuer', t>)@k &
      Commit(Issuer, PAN, <'Card', 'Issuer', t>)@l &
      (All #a #b. OneCard()@a & OneCard()@b ==> #a = #b) &
      (All #a #b. OneTerminal()@a & OneTerminal()@b ==> #a = #b) &
      (All A B r #a #b. Role(A, r)@a & Role(B, r)@b ==> A = B) &
      not (Ex A #a. Compromise(A)@a)" -/
def lemma_executable : Formula :=
  .ex ⟨"Issuer", .msg⟩ (
    .ex ⟨"PAN", .msg⟩ (
      .ex ⟨"t", .msg⟩ (
        .ex ⟨"i", .temp⟩ (
          .ex ⟨"j", .temp⟩ (
            .ex ⟨"k", .temp⟩ (
              .ex ⟨"l", .temp⟩ (
                .and
                  (.and
                    (.and
                      (.and
                        (.and
                          (.and
                            (.and
                              (.and
                                (.and
                                  (.tplt "i" "j")
                                  (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"PAN", .msg⟩, .const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .var ⟨"t", .msg⟩]]]⟩ "i"))
                                (.act ⟨⟨"Commit", false, 3⟩, [.const (.pub "Terminal"), .var ⟨"PAN", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .var ⟨"t", .msg⟩]]]⟩ "j"))
                              (.tplt "k" "l"))
                            (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"PAN", .msg⟩, .var ⟨"Issuer", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .var ⟨"t", .msg⟩]]]⟩ "k"))
                          (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"Issuer", .msg⟩, .var ⟨"PAN", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .var ⟨"t", .msg⟩]]]⟩ "l"))
                        (.all ⟨"a", .temp⟩ (
                          .all ⟨"b", .temp⟩ (
                            .imp
                              (.and
                                (.act ⟨⟨"OneCard", false, 0⟩, []⟩ "a")
                                (.act ⟨⟨"OneCard", false, 0⟩, []⟩ "b"))
                              (.tpeq "a" "b")))))
                      (.all ⟨"a", .temp⟩ (
                        .all ⟨"b", .temp⟩ (
                          .imp
                            (.and
                              (.act ⟨⟨"OneTerminal", false, 0⟩, []⟩ "a")
                              (.act ⟨⟨"OneTerminal", false, 0⟩, []⟩ "b"))
                            (.tpeq "a" "b")))))
                    (.all ⟨"A", .msg⟩ (
                      .all ⟨"B", .msg⟩ (
                        .all ⟨"r", .msg⟩ (
                          .all ⟨"a", .temp⟩ (
                            .all ⟨"b", .temp⟩ (
                              .imp
                                (.and
                                  (.act ⟨⟨"Role", false, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"r", .msg⟩]⟩ "a")
                                  (.act ⟨⟨"Role", false, 2⟩, [.var ⟨"B", .msg⟩, .var ⟨"r", .msg⟩]⟩ "b"))
                                (.eq (.var ⟨"A", .msg⟩) (.var ⟨"B", .msg⟩)))))))))
                  (.not (.ex ⟨"A", .msg⟩ (
                      .ex ⟨"a", .temp⟩ (
                        .act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "a")))))))))))

/-- lemma offlineAuth_executable: exists-trace
  "Ex PAN t #i #j.
      i < j &
      Running(PAN, 'Terminal', <'Card', 'Terminal', t>)@i &
      Commit('Terminal', PAN, <'Card', 'Terminal', t>)@j &
      OfflineAuth()@j &
      (All #a #b. OneCard()@a & OneCard()@b ==> #a = #b) &
      (All #a #b. OneTerminal()@a & OneTerminal()@b ==> #a = #b) &
      (All A B r #a #b. Role(A, r)@a & Role(B, r)@b ==> A = B) &
      not (Ex A #a. Compromise(A)@a)" -/
def lemma_offlineAuth_executable : Formula :=
  .ex ⟨"PAN", .msg⟩ (
    .ex ⟨"t", .msg⟩ (
      .ex ⟨"i", .temp⟩ (
        .ex ⟨"j", .temp⟩ (
          .and
            (.and
              (.and
                (.and
                  (.and
                    (.and
                      (.and
                        (.tplt "i" "j")
                        (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"PAN", .msg⟩, .const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .var ⟨"t", .msg⟩]]]⟩ "i"))
                      (.act ⟨⟨"Commit", false, 3⟩, [.const (.pub "Terminal"), .var ⟨"PAN", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .var ⟨"t", .msg⟩]]]⟩ "j"))
                    (.act ⟨⟨"OfflineAuth", false, 0⟩, []⟩ "j"))
                  (.all ⟨"a", .temp⟩ (
                    .all ⟨"b", .temp⟩ (
                      .imp
                        (.and
                          (.act ⟨⟨"OneCard", false, 0⟩, []⟩ "a")
                          (.act ⟨⟨"OneCard", false, 0⟩, []⟩ "b"))
                        (.tpeq "a" "b")))))
                (.all ⟨"a", .temp⟩ (
                  .all ⟨"b", .temp⟩ (
                    .imp
                      (.and
                        (.act ⟨⟨"OneTerminal", false, 0⟩, []⟩ "a")
                        (.act ⟨⟨"OneTerminal", false, 0⟩, []⟩ "b"))
                      (.tpeq "a" "b")))))
              (.all ⟨"A", .msg⟩ (
                .all ⟨"B", .msg⟩ (
                  .all ⟨"r", .msg⟩ (
                    .all ⟨"a", .temp⟩ (
                      .all ⟨"b", .temp⟩ (
                        .imp
                          (.and
                            (.act ⟨⟨"Role", false, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"r", .msg⟩]⟩ "a")
                            (.act ⟨⟨"Role", false, 2⟩, [.var ⟨"B", .msg⟩, .var ⟨"r", .msg⟩]⟩ "b"))
                          (.eq (.var ⟨"A", .msg⟩) (.var ⟨"B", .msg⟩)))))))))
            (.not (.ex ⟨"A", .msg⟩ (
                .ex ⟨"a", .temp⟩ (
                  .act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "a"))))))))

/-- lemma wellformedness_test: exists-trace
  "Ex #i. Wellformedness()@i" -/
def lemma_wellformedness_test : Formula :=
  .ex ⟨"i", .temp⟩ (
    .act ⟨⟨"Wellformedness", false, 0⟩, []⟩ "i")

/-- lemma issuer_accepts_minimal: all-traces
  "All t #i.
      (All #a #b. OneCard()@a & OneCard()@b ==> #a = #b) &
      TerminalAccepts(t)@i
     ==>
      not (Ex #j. IssuerDeclines(t)@j) |
      Ex A #k. Honest(A)@i & Compromise(A)@k" -/
def lemma_issuer_accepts_minimal : Formula :=
  .all ⟨"t", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .imp
        (.and
          (.all ⟨"a", .temp⟩ (
            .all ⟨"b", .temp⟩ (
              .imp
                (.and
                  (.act ⟨⟨"OneCard", false, 0⟩, []⟩ "a")
                  (.act ⟨⟨"OneCard", false, 0⟩, []⟩ "b"))
                (.tpeq "a" "b"))))
          (.act ⟨⟨"TerminalAccepts", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i"))
        (.or
          (.not (.ex ⟨"j", .temp⟩ (
              .act ⟨⟨"IssuerDeclines", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "j")))
          (.ex ⟨"A", .msg⟩ (
            .ex ⟨"k", .temp⟩ (
              .and
                (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "i")
                (.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "k")))))))

/-- lemma issuer_accepts: all-traces
  "All t #i.
      TerminalAccepts(t)@i
     ==>
      not (Ex #j. IssuerDeclines(t)@j) |
      Ex A #k. Honest(A)@i & Compromise(A)@k" -/
def lemma_issuer_accepts : Formula :=
  .all ⟨"t", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .imp
        (.act ⟨⟨"TerminalAccepts", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i")
        (.or
          (.not (.ex ⟨"j", .temp⟩ (
              .act ⟨⟨"IssuerDeclines", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "j")))
          (.ex ⟨"A", .msg⟩ (
            .ex ⟨"k", .temp⟩ (
              .and
                (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "i")
                (.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "k")))))))

/-- lemma auth_to_terminal_minimal: all-traces
  "All T P r t #i.
      (All #a #b. OneCard()@a & OneCard()@b ==> #a = #b) &
      Commit(T, P, <r, 'Terminal', t>)@i
     ==>
      (Ex #j. Running(P, T, <r, 'Terminal', t>)@j) |
      Ex A #k. Honest(A)@i & Compromise(A)@k" -/
def lemma_auth_to_terminal_minimal : Formula :=
  .all ⟨"T", .msg⟩ (
    .all ⟨"P", .msg⟩ (
      .all ⟨"r", .msg⟩ (
        .all ⟨"t", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.and
                (.all ⟨"a", .temp⟩ (
                  .all ⟨"b", .temp⟩ (
                    .imp
                      (.and
                        (.act ⟨⟨"OneCard", false, 0⟩, []⟩ "a")
                        (.act ⟨⟨"OneCard", false, 0⟩, []⟩ "b"))
                      (.tpeq "a" "b"))))
                (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"T", .msg⟩, .var ⟨"P", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .var ⟨"t", .msg⟩]]]⟩ "i"))
              (.or
                (.ex ⟨"j", .temp⟩ (
                  .act ⟨⟨"Running", false, 3⟩, [.var ⟨"P", .msg⟩, .var ⟨"T", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .var ⟨"t", .msg⟩]]]⟩ "j"))
                (.ex ⟨"A", .msg⟩ (
                  .ex ⟨"k", .temp⟩ (
                    .and
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "i")
                      (.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "k"))))))))))

/-- lemma auth_to_terminal: all-traces
  "All T P r t #i.
      Commit(T, P, <r, 'Terminal', t>)@i
     ==>
      ((Ex #j. Running(P, T, <r, 'Terminal', t>)@j & j < i) &
        not (Ex T2 P2 #i2. Commit(T2, P2, <r, 'Terminal', t>)@i2 & not(#i2 = #i))
      ) |
      Ex A #k. Honest(A)@i & Compromise(A)@k" -/
def lemma_auth_to_terminal : Formula :=
  .all ⟨"T", .msg⟩ (
    .all ⟨"P", .msg⟩ (
      .all ⟨"r", .msg⟩ (
        .all ⟨"t", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"T", .msg⟩, .var ⟨"P", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .var ⟨"t", .msg⟩]]]⟩ "i")
              (.or
                (.and
                  (.ex ⟨"j", .temp⟩ (
                    .and
                      (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"P", .msg⟩, .var ⟨"T", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .var ⟨"t", .msg⟩]]]⟩ "j")
                      (.tplt "j" "i")))
                  (.not (.ex ⟨"T2", .msg⟩ (
                      .ex ⟨"P2", .msg⟩ (
                        .ex ⟨"i2", .temp⟩ (
                          .and
                            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"T2", .msg⟩, .var ⟨"P2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .var ⟨"t", .msg⟩]]]⟩ "i2")
                            (.not (.tpeq "i2" "i"))))))))
                (.ex ⟨"A", .msg⟩ (
                  .ex ⟨"k", .temp⟩ (
                    .and
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "i")
                      (.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "k"))))))))))

/-- lemma auth_to_issuer_minimal: all-traces
  "All B P r t #i.
      (All #a #b. OneCard()@a & OneCard()@b ==> #a = #b) &
      Commit(B, P, <r, 'Issuer', t>)@i
     ==>
      (Ex #j. Running(P, B, <r, 'Issuer', t>)@j) |
      Ex A #k. Honest(A)@i & Compromise(A)@k" -/
def lemma_auth_to_issuer_minimal : Formula :=
  .all ⟨"B", .msg⟩ (
    .all ⟨"P", .msg⟩ (
      .all ⟨"r", .msg⟩ (
        .all ⟨"t", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.and
                (.all ⟨"a", .temp⟩ (
                  .all ⟨"b", .temp⟩ (
                    .imp
                      (.and
                        (.act ⟨⟨"OneCard", false, 0⟩, []⟩ "a")
                        (.act ⟨⟨"OneCard", false, 0⟩, []⟩ "b"))
                      (.tpeq "a" "b"))))
                (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"B", .msg⟩, .var ⟨"P", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .var ⟨"t", .msg⟩]]]⟩ "i"))
              (.or
                (.ex ⟨"j", .temp⟩ (
                  .act ⟨⟨"Running", false, 3⟩, [.var ⟨"P", .msg⟩, .var ⟨"B", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .var ⟨"t", .msg⟩]]]⟩ "j"))
                (.ex ⟨"A", .msg⟩ (
                  .ex ⟨"k", .temp⟩ (
                    .and
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "i")
                      (.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "k"))))))))))

/-- lemma auth_to_issuer: all-traces
  "All B P r t #i.
      Commit(B, P, <r, 'Issuer', t>)@i
     ==>
      ((Ex #j. Running(P, B, <r, 'Issuer', t>)@j & j < i) &
        not (Ex B2 P2 #i2. Commit(B2, P2, <r, 'Issuer', t>)@i2 & not(#i2 = #i))
      ) |
      Ex A #k. Honest(A)@i & Compromise(A)@k" -/
def lemma_auth_to_issuer : Formula :=
  .all ⟨"B", .msg⟩ (
    .all ⟨"P", .msg⟩ (
      .all ⟨"r", .msg⟩ (
        .all ⟨"t", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"B", .msg⟩, .var ⟨"P", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .var ⟨"t", .msg⟩]]]⟩ "i")
              (.or
                (.and
                  (.ex ⟨"j", .temp⟩ (
                    .and
                      (.act ⟨⟨"Running", false, 3⟩, [.var ⟨"P", .msg⟩, .var ⟨"B", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .var ⟨"t", .msg⟩]]]⟩ "j")
                      (.tplt "j" "i")))
                  (.not (.ex ⟨"B2", .msg⟩ (
                      .ex ⟨"P2", .msg⟩ (
                        .ex ⟨"i2", .temp⟩ (
                          .and
                            (.act ⟨⟨"Commit", false, 3⟩, [.var ⟨"B2", .msg⟩, .var ⟨"P2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"r", .msg⟩, .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .var ⟨"t", .msg⟩]]]⟩ "i2")
                            (.not (.tpeq "i2" "i"))))))))
                (.ex ⟨"A", .msg⟩ (
                  .ex ⟨"k", .temp⟩ (
                    .and
                      (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "i")
                      (.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "k"))))))))))

/-- lemma secrecy_MK: all-traces
  "All MK #i.
      SecretMK(MK)@i
     ==>
      not (Ex #j. K(MK)@j) | Ex A #k. Honest(A)@i & Compromise(A)@k" -/
def lemma_secrecy_MK : Formula :=
  .all ⟨"MK", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .imp
        (.act ⟨⟨"SecretMK", false, 1⟩, [.var ⟨"MK", .msg⟩]⟩ "i")
        (.or
          (.not (.ex ⟨"j", .temp⟩ (
              .act ⟨⟨"K", true, 1⟩, [.var ⟨"MK", .msg⟩]⟩ "j")))
          (.ex ⟨"A", .msg⟩ (
            .ex ⟨"k", .temp⟩ (
              .and
                (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "i")
                (.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "k")))))))

/-- lemma secrecy_privkCard: all-traces
  "All privkCard #i.
      SecretECCPrivkCard(privkCard)@i
     ==>
      not (Ex #j. K(privkCard)@j) | Ex A #k. Honest(A)@i & Compromise(A)@k" -/
def lemma_secrecy_privkCard : Formula :=
  .all ⟨"privkCard", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .imp
        (.act ⟨⟨"SecretECCPrivkCard", false, 1⟩, [.var ⟨"privkCard", .msg⟩]⟩ "i")
        (.or
          (.not (.ex ⟨"j", .temp⟩ (
              .act ⟨⟨"K", true, 1⟩, [.var ⟨"privkCard", .msg⟩]⟩ "j")))
          (.ex ⟨"A", .msg⟩ (
            .ex ⟨"k", .temp⟩ (
              .and
                (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "i")
                (.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "k")))))))

/-- lemma secrecy_PAN: all-traces
  "All PAN #i.
      SecretPAN(PAN)@i
     ==>
      not (Ex #j. K(PAN)@j) | Ex A #k. Honest(A)@i & Compromise(A)@k" -/
def lemma_secrecy_PAN : Formula :=
  .all ⟨"PAN", .msg⟩ (
    .all ⟨"i", .temp⟩ (
      .imp
        (.act ⟨⟨"SecretPAN", false, 1⟩, [.var ⟨"PAN", .msg⟩]⟩ "i")
        (.or
          (.not (.ex ⟨"j", .temp⟩ (
              .act ⟨⟨"K", true, 1⟩, [.var ⟨"PAN", .msg⟩]⟩ "j")))
          (.ex ⟨"A", .msg⟩ (
            .ex ⟨"k", .temp⟩ (
              .and
                (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "i")
                (.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "k")))))))

/-- lemma relay_resistance: all-traces
  "All PAN TRRE DRRE #i.
      CheckRelayResistance(PAN, TRRE, DRRE)@i
     ==>
      (Ex #s #a #e.
        FastPhaseStarts(TRRE)@s &
        FastPhaseAction(PAN)@a &
        FastPhaseEnds(DRRE)@e &
        s<a & a<e) |
      Ex A #k. Honest(A)@i & Compromise(A)@k" -/
def lemma_relay_resistance : Formula :=
  .all ⟨"PAN", .msg⟩ (
    .all ⟨"TRRE", .msg⟩ (
      .all ⟨"DRRE", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"CheckRelayResistance", false, 3⟩, [.var ⟨"PAN", .msg⟩, .var ⟨"TRRE", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩ "i")
            (.or
              (.ex ⟨"s", .temp⟩ (
                .ex ⟨"a", .temp⟩ (
                  .ex ⟨"e", .temp⟩ (
                    .and
                      (.and
                        (.and
                          (.and
                            (.act ⟨⟨"FastPhaseStarts", false, 1⟩, [.var ⟨"TRRE", .msg⟩]⟩ "s")
                            (.act ⟨⟨"FastPhaseAction", false, 1⟩, [.var ⟨"PAN", .msg⟩]⟩ "a"))
                          (.act ⟨⟨"FastPhaseEnds", false, 1⟩, [.var ⟨"DRRE", .msg⟩]⟩ "e"))
                        (.tplt "s" "a"))
                      (.tplt "a" "e")))))
              (.ex ⟨"A", .msg⟩ (
                .ex ⟨"k", .temp⟩ (
                  .and
                    (.act ⟨⟨"Honest", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "i")
                    (.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨"A", .msg⟩]⟩ "k")))))))))

/-- theory C8_LocalAuth_NoCopyIAD_NoCVM_Low -/
def thy : Theory where
  name := "C8_LocalAuth_NoCopyIAD_NoCVM_Low"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"sign", 2⟩, ⟨"verify", 3⟩, ⟨"pk", 1⟩, ⟨"true", 0⟩, ⟨"h", 1⟩, ⟨"aenc", 2⟩, ⟨"adec", 2⟩, ⟨"xor", 2⟩, ⟨"zero", 0⟩, ⟨"senc", 2⟩, ⟨"sdec", 2⟩, ⟨"exp", 2⟩, ⟨"mult", 2⟩, ⟨"inv", 1⟩, ⟨"one", 0⟩, ⟨"DH_neutral", 0⟩, ⟨"f", 2⟩, ⟨"MAC", 2⟩, ⟨"MAC_arpc", 2⟩, ⟨"p8", 1⟩, ⟨"g", 0⟩, ⟨"KDF_SKc", 1⟩, ⟨"KDF_SKi", 1⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .app ⟨"true", 0⟩ []⟩,
    ⟨.app ⟨"adec", 2⟩ [.app ⟨"aenc", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"xor", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .app ⟨"xor", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.1", .msg⟩]⟩,
    ⟨.app ⟨"xor", 2⟩ [.app ⟨"xor", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"xor", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"xor", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"xor", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"zero", 0⟩ []], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"xor", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.1", .msg⟩], .app ⟨"zero", 0⟩ []⟩,
    ⟨.app ⟨"sdec", 2⟩ [.app ⟨"senc", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.1", .msg⟩]⟩,
    ⟨.app ⟨"mult", 2⟩ [.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"one", 0⟩ []], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"mult", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"inv", 1⟩ [.var ⟨"x.1", .msg⟩]], .app ⟨"one", 0⟩ []⟩,
    ⟨.app ⟨"exp", 2⟩ [.app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"mult", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩,
    ⟨.app ⟨"exp", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"one", 0⟩ []], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"exp", 2⟩ [.app ⟨"DH_neutral", 0⟩ [], .var ⟨"x.1", .msg⟩], .app ⟨"DH_neutral", 0⟩ []⟩}
  rules := {rule_Terminal_Issuer_Network, rule_Generate_Amount_Low, rule_Generate_Amount_High, rule_Generate_ATC, rule_Create_CA, rule_Create_Issuer, rule_Compromise_CA, rule_Compromise_Issuer, rule_Compromise_Issuer_Card_ShK, rule_Compromise_Card_ECC, rule_Compromise_Terminal_ECC, rule_Set_PIN, rule_Create_Card_C8, rule_Set_Records_C8, rule_Terminal_Sends_GPO_C8, rule_Card_Responds_To_GPO_C8, rule_Terminal_Receives_GPO_Respondse_C8, rule_Terminal_Sends_RRP_C8, rule_Card_Responds_To_RRP_C8, rule_Terminal_Sends_ReadRecord_C8, rule_Card_Responds_To_ReadRecord_C8, rule_Terminal_Receives_Records_LocalAuth_C8, rule_Terminal_Receives_Records_NoLocalAuth_C8, rule_Terminal_Sends_GenerateAC_C8, rule_Card_Responds_To_GenerateAC_CopyIAD_C8, rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8, rule_Terminal_Receives_AC_CopyIAD_C8, rule_Terminal_Receives_AC_NoCopyIAD_C8, rule_Terminal_Processes_CVM_NoCVM_C8, rule_Terminal_Processes_CVM_OnlinePIN_C8, rule_Terminal_Processes_CVM_ODCVM_C8, rule_Terminal_Sends_Transaction_to_Issuer_C8, rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8, rule_Issuer_Receives_CopyIAD_AC, rule_Issuer_Receives_NoCopyIAD_AC, rule_Issuer_Receives_AC_CopyIAD_Failed, rule_Issuer_Receives_AC_NoCopyIAD_Failed, rule_Issuer_Processes_CVM_NotOnlinePIN, rule_Issuer_Processes_CVM_OnlinePIN, rule_Issuer_Commits}
  restrictions := {restriction_equal, restriction_not_equal, restriction_once, restriction_unique_role, restriction_valid_CVM, restriction_supported_CVM, restriction_compatible_CVM}
  lemmata := {.existsTrace "executable" lemma_executable, .existsTrace "offlineAuth_executable" lemma_offlineAuth_executable, .existsTrace "wellformedness_test" lemma_wellformedness_test, .forallTrace "issuer_accepts_minimal" lemma_issuer_accepts_minimal, .forallTrace "issuer_accepts" lemma_issuer_accepts, .forallTrace "auth_to_terminal_minimal" lemma_auth_to_terminal_minimal, .forallTrace "auth_to_terminal" lemma_auth_to_terminal, .forallTrace "auth_to_issuer_minimal" lemma_auth_to_issuer_minimal, .forallTrace "auth_to_issuer" lemma_auth_to_issuer, .forallTrace "secrecy_MK" lemma_secrecy_MK, .forallTrace "secrecy_privkCard" lemma_secrecy_privkCard, .forallTrace "secrecy_PAN" lemma_secrecy_PAN, .forallTrace "relay_resistance" lemma_relay_resistance}

/-! ## Lemma library -/

def msRename (a b : String) : Term → Term
  | .const (.fresh c) => .const (.fresh (if c = a then b else c))
  | .const (.pub c) => .const (.pub c)
  | .const (.time q) => .const (.time q)
  | .var v => .var v
  | .app f xs => .app f (xs.map (msRename a b))

def msSupport : Term → List Term
  | .const (.fresh a) => [.const (.fresh a)]
  | .const (.pub _) | .const (.time _) | .var _ => []
  | .app _ xs => xs.flatMap msSupport

def msFMap (a b : String) (f : Fact) : Fact := ⟨f.symbol, f.args.map (msRename a b)⟩

def msNoLit (r : Rule) : Prop := ∀ f ∈ r.prems + r.acts + r.concs, f.args.flatMap msSupport = []

def msVars : Term → List Var
  | .var v => [v]
  | .const _ => []
  | .app _ xs => xs.flatMap msVars

def msPair (x y : Term) : Term := .app ⟨"pair", 2⟩ [x,y]
def msSenc (x y : Term) : Term := .app ⟨"senc", 2⟩ [x,y]

def msExpose (keys : Var → Bool) : Term → List Var
  | .var v => [v]
  | .app f [x,y] =>
      if f = ⟨"pair", 2⟩ then msExpose keys x ++ msExpose keys y
      else if f = ⟨"senc", 2⟩ && (msVars y).all keys then msExpose keys x else []
  | _ => []

def msSeen (r : Rule) (keys : Var → Bool) (v : Var) : Prop :=
  ∃ f ∈ r.prems, ∃ x ∈ f.args, v ∈ msExpose keys x

def msCovered (r : Rule) : Prop :=
  ∃ k : Var → Bool, (∀ v, k v → msSeen r (fun _ => false) v) ∧
    ∀ f ∈ r.concs, ∀ v ∈ f.args.flatMap msVars, msSeen r k v

def msFlag (r : Rule) (k : Var → Bool) (v : Var) : Bool :=
  !(decide (∀ g ∈ r.prems, ∀ x ∈ g.args, v ∉ msExpose k x))

def msCheck (r : Rule) : Prop := ∀ f ∈ r.concs, ∀ v ∈ f.args.flatMap msVars,
  msFlag r (msFlag r (fun _ => false)) v = true

def msSorted (r : Rule) : Prop := ∀ f ∈ r.prems + r.concs,
  ∀ x ∈ f.args, x.wellSorted thy.sig

theorem msSort_subst : ∀ (t : Term) (σ : Subst) (sig : TermSignature), σ.wellSorted sig → t.sort ≼ .msg → (t.subst σ).sort ≼ .msg := by
  intro t σ sig hσ ht
  cases t with
  | const c => exact ht
  | app f xs => rfl
  | var v =>
    have hv := (hσ v).2
    change (σ v).sort ≼ TSort.msg
    change v.sort ≼ TSort.msg at ht
    cases hv' : (σ v).sort <;> cases hs : v.sort <;> simp_all [TSort.subsort]

theorem msSupport_iff : ∀ (t : Term) (a : String), Term.const (.fresh a) ∈ msSupport t ↔ Term.const (.fresh a) ∈ t.subTerms := by
  refine Term.rec (motive_2 := fun xs => ∀ a, Term.const (.fresh a) ∈ xs.flatMap msSupport ↔ Term.const (.fresh a) ∈ Term.argSubTerms xs) ?_ ?_ ?_ ?_ ?_
  · intro c a; cases c <;> simp [msSupport, Term.subTerms]
  · simp [msSupport, Term.subTerms]
  · intro f xs ih a; simpa [msSupport, Term.subTerms] using ih a
  · simp [Term.argSubTerms]
  · intro x xs ih ihs a; simp [Term.argSubTerms, ih, ihs]

theorem msFlag_iff : ∀ r k v, msFlag r k v = true ↔ msSeen r k v := by
  classical
  intro r k v
  simp [msFlag, msSeen, Bool.not_eq_true', decide_eq_false_iff_not, not_forall, and_assoc]

def msFast (r : Rule) (k : Var → Bool) (v : Var) : Bool :=
  decide (0 < Multiset.countP (fun g : Fact => g.args.any (fun x => decide (v ∈ msExpose k x)) = true) r.prems)

def msFastCheck (r : Rule) : Bool :=
  Multiset.countP (fun f : Fact => ((f.args.flatMap msVars).all (msFast r (msFast r (fun _ => false)))) = false) r.concs == 0

def msLitCheck (r : Rule) : Bool :=
  Multiset.countP (fun f : Fact => f.args.flatMap msSupport ≠ []) (r.prems + r.acts + r.concs) == 0

def msFrCheck (r : Rule) : Bool :=
  Multiset.countP (fun f : Fact => f.symbol.name = "Fr") r.concs == 0

theorem msRename_sort : ∀ (a b : String) (t : Term), (msRename a b t).sort = t.sort := by
  intro a b t; cases t with
  | const c => cases c <;> simp [msRename]
  | var v => simp [msRename]
  | app f xs => simp [msRename]

theorem msRename_ws : ∀ (a b : String) (sig : TermSignature) (t : Term), t.wellSorted sig → (msRename a b t).wellSorted sig := by
  intro a b sig t
  induction t using Term.rec (motive_2 := fun xs => ∀ x ∈ xs, x.wellSorted sig → (msRename a b x).wellSorted sig) with
  | const c => cases c <;> simp [msRename]
  | var v => simp [msRename]
  | app f xs ih =>
    simp only [msRename, Term.wellSorted_app, List.length_map, List.mem_map]
    rintro ⟨hf, hl, hw⟩
    refine ⟨hf, hl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨by simpa only [msRename_sort] using (hw x hx).1, ih x hx (hw x hx).2⟩
  | nil => contradiction
  | cons x xs ih ihs y hy hws =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ih hws
    · exact ihs y hy hws

theorem msSorted_subst : ∀ (t : Term) (σ : Subst) (sig : TermSignature), σ.wellSorted sig → t.wellSorted sig → (t.subst σ).wellSorted sig := by
  intro t σ sig hσ
  induction t using Term.rec (motive_2 := fun xs => ∀ x ∈ xs, x.wellSorted sig → (x.subst σ).wellSorted sig) with
  | const c => simp
  | var v => intro _; exact (hσ v).1
  | app f xs ih =>
    simp only [Term.subst_app', Term.wellSorted_app, List.length_map, List.mem_map]
    rintro ⟨hf, hl, hw⟩
    refine ⟨hf, hl, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨msSort_subst x σ sig hσ (hw x hx).1, ih x hx (hw x hx).2⟩
  | nil => contradiction
  | cons x xs ih ihs y hy hws =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ih hws
    · exact ihs y hy hws

theorem msFast_iff : ∀ r k v, msFast r k v = true ↔ msSeen r k v := by
  intro r k v
  simp [msFast, msSeen, Multiset.countP_pos, List.any_eq_true]

theorem msRename_comm : ∀ (a b : String) (σ : Subst) (t : Term), msRename a b (t.subst σ) = (msRename a b t).subst (fun v => msRename a b (σ v)) := by
  intro a b σ t
  induction t using Term.rec (motive_2 := fun xs => xs.map (fun x => msRename a b (x.subst σ)) = xs.map (fun x => (msRename a b x).subst (fun v => msRename a b (σ v)))) with
  | const c => cases c <;> simp [msRename]
  | var v => simp [msRename]
  | app f xs ih => simpa only [Term.subst_app', msRename, List.map_map, Function.comp_def] using congrArg (Term.app f) ih
  | nil => rfl
  | cons x xs ih ihs => simp only [List.map_cons, ih, ihs]

theorem msRename_omit : ∀ (a b : String), b ≠ a → ∀ t, Term.const (.fresh a) ∉ msSupport (msRename a b t) := by
  intro a b hab t
  induction t using Term.rec (motive_2 := fun xs => ∀ x ∈ xs, Term.const (.fresh a) ∉ msSupport (msRename a b x)) with
  | const c =>
    cases c with
    | fresh c =>
      by_cases h : c = a
      · simp [msRename, msSupport, h, Ne.symm hab]
      · simp [msRename, msSupport, h, Ne.symm h]
    | pub c => simp [msRename, msSupport]
    | time q => simp [msRename, msSupport]
  | var v => simp [msRename, msSupport]
  | app f xs ih =>
    simp only [msRename, msSupport, List.mem_flatMap, List.mem_map]
    rintro ⟨_, ⟨x, hx, rfl⟩, hc⟩
    exact ih x hx hc
  | nil => contradiction
  | cons x xs ih ihs y hy =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ih
    · exact ihs y hy

theorem msRename_fixed : ∀ (a b : String) (t : Term), Term.const (.fresh a) ∉ msSupport t → msRename a b t = t := by
  intro a b t
  induction t using Term.rec (motive_2 := fun xs => Term.const (.fresh a) ∉ xs.flatMap msSupport → xs.map (msRename a b) = xs) with
  | const c =>
    cases c with
    | fresh c => intro h; have h' : c ≠ a := by intro e; subst c; simp [msSupport] at h
                 simp [msRename, h']
    | pub c => simp [msRename]
    | time q => simp [msRename]
  | var v => simp [msRename]
  | app f xs ih => intro h; rw [msRename, ih (by simpa only [msSupport] using h)]
  | nil => rfl
  | cons x xs ih ihs h =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    simp only [List.map_cons, ih h.1, ihs h.2]

def msSigList : List FunctionSymbol := [⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"sign", 2⟩, ⟨"verify", 3⟩, ⟨"pk", 1⟩, ⟨"true", 0⟩, ⟨"h", 1⟩, ⟨"aenc", 2⟩, ⟨"adec", 2⟩, ⟨"xor", 2⟩, ⟨"zero", 0⟩, ⟨"senc", 2⟩, ⟨"sdec", 2⟩, ⟨"exp", 2⟩, ⟨"mult", 2⟩, ⟨"inv", 1⟩, ⟨"one", 0⟩, ⟨"DH_neutral", 0⟩, ⟨"f", 2⟩, ⟨"MAC", 2⟩, ⟨"MAC_arpc", 2⟩, ⟨"p8", 1⟩, ⟨"g", 0⟩, ⟨"KDF_SKc", 1⟩, ⟨"KDF_SKi", 1⟩]

def msWs : Term → Bool
  | .const _ | .var _ => true
  | .app f xs => decide (f ∈ msSigList) && (f.arity == xs.length) &&
      (xs.map Term.sort).all (· ≼ .msg) && (xs.map msWs).all id

def msWsCheck (r : Rule) : Bool :=
  Multiset.countP (fun f : Fact => f.args.all msWs = false) (r.prems + r.concs) == 0

theorem msWs_iff : ∀ t, msWs t = true ↔ t.wellSorted thy.sig := by
  intro t
  induction t using Term.rec (motive_2 := fun xs => ∀ x ∈ xs, msWs x = true ↔ x.wellSorted thy.sig) with
  | const c => simp [msWs]
  | var v => simp [msWs]
  | app f xs ih =>
    have hm : f ∈ msSigList ↔ f ∈ thy.sig.symbols := by simp [msSigList, thy]
    simp only [msWs, Term.wellSorted_app, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_map]
    constructor
    · rintro ⟨⟨⟨hf, hl⟩, hs⟩, hw⟩
      exact ⟨hm.mp hf, hl, fun x hx => ⟨hs _ ⟨x,hx,rfl⟩, (ih x hx).mp (hw _ ⟨x,hx,rfl⟩)⟩⟩
    · rintro ⟨hf, hl, hw⟩
      refine ⟨⟨⟨hm.mpr hf, hl⟩, ?_⟩, ?_⟩
      · rintro _ ⟨x,hx,rfl⟩; exact (hw x hx).1
      · rintro _ ⟨x,hx,rfl⟩; exact (ih x hx).mpr (hw x hx).2
  | nil => contradiction
  | cons x xs ih ihs y hy =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ih
    · exact ihs y hy

theorem msSubst_cong : ∀ (σ τ : Subst) (t : Term), (∀ v ∈ msVars t, EqE thy.equations thy.sig (σ v) (τ v)) → (t.subst σ).wellSorted thy.sig → (t.subst τ).wellSorted thy.sig → EqE thy.equations thy.sig (t.subst σ) (t.subst τ) := by
  intro σ τ t
  induction t using Term.rec (motive_2 := fun xs => (∀ v ∈ xs.flatMap msVars, EqE thy.equations thy.sig (σ v) (τ v)) → (∀ x ∈ xs, (x.subst σ).wellSorted thy.sig) → (∀ x ∈ xs, (x.subst τ).wellSorted thy.sig) → List.Forall₂ (EqE thy.equations thy.sig) (xs.map (Term.subst σ)) (xs.map (Term.subst τ))) with
  | const c => intros; exact .refl _
  | var v => intro h _ _; exact h v (by simp [msVars])
  | app f xs ih =>
    simp only [msVars, Term.subst_app']
    intro h hσ hτ
    exact .cong f (ih h (fun x hx => ((Term.wellSorted_app _ _ _).mp hσ).2.2 _ (List.mem_map_of_mem hx) |>.2) (fun x hx => ((Term.wellSorted_app _ _ _).mp hτ).2.2 _ (List.mem_map_of_mem hx) |>.2)) hσ hτ
  | nil => exact .nil
  | cons x xs ih ihs h hσ hτ =>
    exact .cons (ih (fun v hv => h v (List.mem_flatMap.mpr ⟨x, by simp, hv⟩)) (hσ x (by simp)) (hτ x (by simp))) (ihs (fun v hv => h v (by simp [hv])) (fun y hy => hσ y (by simp [hy])) (fun y hy => hτ y (by simp [hy])))

theorem msCovered_of_check : ∀ r, msFastCheck r = true → msCovered r := by
  intro r h
  refine ⟨msFast r (fun _ => false), fun v => (msFast_iff _ _ v).mp, ?_⟩
  intro f hf v hv
  have h' := (Multiset.countP_eq_zero.mp (beq_iff_eq.mp h)) f hf
  have h'' : (f.args.flatMap msVars).all (msFast r (msFast r (fun _ => false))) = true := Bool.eq_true_of_not_eq_false h'
  exact (msFast_iff _ _ _).mp (List.all_eq_true.mp h'' v hv)

theorem msSorted_of_check : ∀ r, msWsCheck r = true → msSorted r := by
  intro r h f hf x hx
  exact (msWs_iff x).mp (List.all_eq_true.mp (Bool.eq_true_of_not_eq_false ((Multiset.countP_eq_zero.mp (beq_iff_eq.mp h)) f hf)) x hx)

theorem msRename_subst_ws : ∀ (a b : String) (sig : TermSignature) (σ : Subst), σ.wellSorted sig → Subst.wellSorted sig (fun v => msRename a b (σ v)) := by
  intro a b sig σ h v
  exact ⟨msRename_ws a b sig _ (h v).1, by simpa only [msRename_sort] using (h v).2⟩

theorem msFMap_fixed : ∀ a b f, (∀ x ∈ f.args, Term.const (.fresh a) ∉ x.subTerms) → msFMap a b f = f := by
  intro a b f h
  cases f with
  | mk s xs =>
    unfold msFMap
    congr 1
    change xs.map (msRename a b) = xs
    conv_rhs => rw [← List.map_id xs]
    apply List.map_congr_left
    intro x hx
    exact msRename_fixed a b x (fun h' => h x hx ((msSupport_iff _ _).mp h'))

theorem msRename_eqn : ∀ a b e, e ∈ thy.equations → msRename a b e.lhs = e.lhs ∧ msRename a b e.rhs = e.rhs := by
  intro a b e he
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  repeat' rcases he with he | he
  all_goals (try subst e) <;> simp [msRename]

def msListSeen (p : List Fact) (k : Var → Bool) (v : Var) : Bool :=
  p.any (fun f => f.args.any (fun x => decide (v ∈ msExpose k x)))

def msListCert (p a c : List Fact) : Bool :=
  (p ++ a ++ c).all (fun f => (f.args.flatMap msSupport).isEmpty) &&
  c.all (fun f => f.symbol.name != "Fr") &&
  (p ++ c).all (fun f => f.args.all msWs) &&
  c.all (fun f => (f.args.flatMap msVars).all (msListSeen p (msListSeen p (fun _ => false))))

def msCert (r : Rule) : Prop := msNoLit r ∧ (∀ f ∈ r.concs, f.symbol.name ≠ "Fr") ∧ msSorted r ∧ msCovered r

theorem msEqRename : ∀ a b {t u : Term}, EqE thy.equations thy.sig t u → EqE thy.equations thy.sig (msRename a b t) (msRename a b u) := by
  intro a b t u h
  induction h using EqE.rec (motive_2 := fun xs ys _ => List.Forall₂ (EqE thy.equations thy.sig) (xs.map (msRename a b)) (ys.map (msRename a b))) with
  | refl t => exact .refl _
  | symm h ih => exact .symm ih
  | trans h1 h2 ih1 ih2 => exact .trans ih1 ih2
  | cong f h h1 h2 ih =>
    simpa only [msRename] using EqE.cong f ih (by simpa only [msRename] using msRename_ws a b thy.sig _ h1) (by simpa only [msRename] using msRename_ws a b thy.sig _ h2)
  | subst h hs ih =>
    rw [msRename_comm, msRename_comm]
    exact .subst ih (msRename_subst_ws a b _ _ hs)
  | eq e he hw => obtain ⟨h1,h2⟩ := msRename_eqn a b e he; rw [h1,h2]; exact .eq e he hw
  | nil => exact .nil
  | cons _ _ ih ihs => exact .cons ih ihs

theorem msListCert_sound : ∀ (n : String) (p a c : List Fact), msListCert p a c = true → msCert ⟨n, ↑p, ↑a, ↑c⟩ := by
  intro n p a c h
  simp only [msListCert, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl,hfr⟩,hs⟩,hc⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    apply List.isEmpty_iff.mp
    apply List.all_eq_true.mp hl f
    exact Multiset.mem_coe.mp (by simpa only [← Multiset.coe_add] using hf)
  · intro f hf
    simpa using List.all_eq_true.mp hfr f (Multiset.mem_coe.mp hf)
  · intro f hf x hx
    apply (msWs_iff x).mp
    exact List.all_eq_true.mp (List.all_eq_true.mp hs f (Multiset.mem_coe.mp (by simpa only [← Multiset.coe_add] using hf))) x hx
  · have seen : ∀ k v, msListSeen p k v = true ↔ msSeen ⟨n, ↑p, ↑a, ↑c⟩ k v := by
      intro k v; simp [msListSeen, msSeen, List.any_eq_true]
    refine ⟨msListSeen p (fun _ => false), fun v => (seen _ v).mp, ?_⟩
    intro f hf v hv
    exact (seen _ _).mp (List.all_eq_true.mp (List.all_eq_true.mp hc f (Multiset.mem_coe.mp hf)) v hv)

theorem msFactRename_eq : ∀ a b {f g : Fact}, Fact.EqE thy.equations thy.sig f g → Fact.EqE thy.equations thy.sig (msFMap a b f) (msFMap a b g) := by
  intro a b f g h
  refine ⟨h.1, ?_⟩
  apply List.forall₂_map_left_iff.mpr
  apply List.forall₂_map_right_iff.mpr
  exact h.2.imp (fun _ _ => msEqRename a b)

theorem msFMap_subst : ∀ a b (σ : Subst) (f : Fact), f.args.flatMap msSupport = [] → msFMap a b (f.subst σ) = f.subst (fun v => msRename a b (σ v)) := by
  intro a b σ f h
  cases f with
  | mk s xs =>
    unfold msFMap Fact.subst
    congr 1
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro x hx
    have hx' : Term.const (.fresh a) ∉ msSupport x := by
      intro hh
      have hz := List.mem_flatMap.mpr ⟨x, hx, hh⟩
      change xs.flatMap msSupport = [] at h
      rw [h] at hz
      contradiction
    rw [msRename_comm, msRename_fixed a b x hx']

theorem msSenc_inject : ∀ {x y u v : Term}, (msSenc x y).wellSorted thy.sig → (msSenc u v).wellSorted thy.sig → EqE thy.equations thy.sig (msSenc x y) (msSenc u v) → EqE thy.equations thy.sig y v → EqE thy.equations thy.sig x u := by
  intro x y u v hx hu h hk
  have comp : ∀ a b, (msSenc a b).wellSorted thy.sig → EqE thy.equations thy.sig (.app ⟨"sdec",2⟩ [msSenc a b,b]) a := by
    intro a b hw
    let e : Equation := ⟨.app ⟨"sdec",2⟩ [msSenc (.var ⟨"x.1", .msg⟩) (.var ⟨"x.2", .msg⟩), .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩⟩
    have ha := ((Term.wellSorted_app _ _ _).mp hw).2.2 a (by simp)
    have hb := ((Term.wellSorted_app _ _ _).mp hw).2.2 b (by simp)
    have hsub := Subst.wellSorted_ofList (sig := thy.sig) [(⟨"x.1", .msg⟩, a), (⟨"x.2", .msg⟩, b)] (by simp [ha.1, ha.2, hb.1, hb.2])
    have he : e ∈ thy.equations := by simp [e, msSenc, thy]
    have hes : e.wellSorted thy.sig := by simp [e, msSenc, thy, Equation.wellSorted, Term.wellSorted]
    have hn : (⟨"x.2", .msg⟩ : Var) ≠ ⟨"x.1", .msg⟩ := by decide
    simpa [e, msSenc, Subst.ofList_cons, hn] using EqE.ax e _ he hes hsub
  have ws : ∀ a b, (msSenc a b).wellSorted thy.sig → (Term.app ⟨"sdec",2⟩ [msSenc a b,b]).wellSorted thy.sig := by
    intro a b hw
    have hb := ((Term.wellSorted_app _ _ _).mp hw).2.2 b (by simp)
    have hf : (⟨"sdec",2⟩ : FunctionSymbol) ∈ thy.sig.symbols := by simp [thy]
    apply (Term.wellSorted_app _ _ _).mpr
    exact ⟨hf, rfl, fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨rfl, hw⟩
      · exact hb⟩
  exact (comp x y hx).symm.trans ((EqE.app ⟨"sdec",2⟩ (.cons h (.cons hk .nil)) (ws x y hx) (ws u v hu)).trans (comp u v hu))

theorem msPair_inject : ∀ {x y u v : Term}, (msPair x y).wellSorted thy.sig → (msPair u v).wellSorted thy.sig → EqE thy.equations thy.sig (msPair x y) (msPair u v) → EqE thy.equations thy.sig x u ∧ EqE thy.equations thy.sig y v := by
  intro x y u v hx hu h
  have pr : ∀ (s : String), (s = "fst" ∨ s = "snd") → ∀ a b, (msPair a b).wellSorted thy.sig → EqE thy.equations thy.sig (.app ⟨s,1⟩ [msPair a b]) (if s = "fst" then a else b) := by
    intro s hs a b hw
    let e : Equation := ⟨.app ⟨s,1⟩ [msPair (.var ⟨"x.1", .msg⟩) (.var ⟨"x.2", .msg⟩)], if s = "fst" then .var ⟨"x.1", .msg⟩ else .var ⟨"x.2", .msg⟩⟩
    have ha := ((Term.wellSorted_app _ _ _).mp hw).2.2 a (by simp)
    have hb := ((Term.wellSorted_app _ _ _).mp hw).2.2 b (by simp)
    have hsub := Subst.wellSorted_ofList (sig := thy.sig) [(⟨"x.1", .msg⟩, a), (⟨"x.2", .msg⟩, b)] (by simp [ha.1, ha.2, hb.1, hb.2])
    have he : e ∈ thy.equations := by rcases hs with rfl | rfl <;> simp [e, msPair, thy]
    have hes : e.wellSorted thy.sig := by rcases hs with rfl | rfl <;> simp [e, msPair, thy, Equation.wellSorted, Term.wellSorted]
    have hn : (⟨"x.2", .msg⟩ : Var) ≠ ⟨"x.1", .msg⟩ := by decide
    rcases hs with rfl | rfl <;> simpa [e, msPair, Subst.ofList_cons, hn] using EqE.ax e _ he hes hsub
  have both : ∀ s : String, s = "fst" ∨ s = "snd" → EqE thy.equations thy.sig (if s = "fst" then x else y) (if s = "fst" then u else v) := by
    intro s hs
    have hf : (⟨s,1⟩ : FunctionSymbol) ∈ thy.sig.symbols := by rcases hs with rfl | rfl <;> simp [thy]
    have hws : ∀ a b, (msPair a b).wellSorted thy.sig → (Term.app ⟨s,1⟩ [msPair a b]).wellSorted thy.sig := by
      intro a b hw
      apply (Term.wellSorted_app _ _ _).mpr
      exact ⟨hf, rfl, by intro t ht; simp only [List.mem_singleton] at ht; subst t; exact ⟨rfl, hw⟩⟩
    exact (pr s hs x y hx).symm.trans ((EqE.app ⟨s,1⟩ (.cons h .nil) (hws x y hx) (hws u v hu)).trans (pr s hs u v hu))
  exact ⟨by simpa using both "fst" (Or.inl rfl), by simpa using both "snd" (Or.inr rfl)⟩

theorem msFactAlign : ∀ (σ τ : Subst) (f : Fact), Fact.EqE thy.equations thy.sig (f.subst σ) (f.subst τ) ↔ ∀ x ∈ f.args, EqE thy.equations thy.sig (x.subst σ) (x.subst τ) := by
  intro σ τ f
  simp only [Fact.EqE, Fact.subst_symbol, Fact.subst_args, true_and, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]

theorem msFactRename_omit : ∀ a b (f : Fact), b ≠ a → Term.const (.fresh a) ∉ (msFMap a b f).subTerms := by
  intro a b f h
  have go : ∀ xs : List Term, Term.const (.fresh a) ∉ Term.argSubTerms (xs.map (msRename a b)) := by
    intro xs; induction xs with
    | nil => simp [Term.argSubTerms]
    | cons x xs ih =>
      simp only [List.map_cons, Term.argSubTerms, Set.mem_union, not_or]
      exact ⟨fun hx => msRename_omit a b h x ((msSupport_iff _ _).mpr hx), ih⟩
  exact go f.args

theorem msArg_mem : ∀ (x : Term) (xs : List Term), x ∈ xs → x.subTerms ⊆ Term.argSubTerms xs := by
  intro x xs
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro h t ht
    rcases List.mem_cons.mp h with rfl | hy
    · exact Set.mem_union_left _ ht
    · exact Set.mem_union_right _ (ih hy ht)

theorem msExpose_sound : ∀ (σ τ : Subst) (k : Var → Bool), (∀ v, k v → EqE thy.equations thy.sig (σ v) (τ v)) → ∀ t, (t.subst σ).wellSorted thy.sig → (t.subst τ).wellSorted thy.sig → EqE thy.equations thy.sig (t.subst σ) (t.subst τ) → ∀ v ∈ msExpose k t, EqE thy.equations thy.sig (σ v) (τ v) := by
  intro σ τ k hk t
  induction t using Term.rec (motive_2 := fun xs => ∀ t ∈ xs, (t.subst σ).wellSorted thy.sig → (t.subst τ).wellSorted thy.sig → EqE thy.equations thy.sig (t.subst σ) (t.subst τ) → ∀ v ∈ msExpose k t, EqE thy.equations thy.sig (σ v) (τ v)) with
  | const c => simp [msExpose]
  | var v => simpa [msExpose]
  | app f xs ih =>
    intro hσ hτ he v hv
    rcases xs with _ | ⟨x, xs⟩
    · simp [msExpose] at hv
    rcases xs with _ | ⟨y, xs⟩
    · simp [msExpose] at hv
    rcases xs with _ | ⟨z, zs⟩
    swap
    · simp [msExpose] at hv
    have wxσ := ((Term.wellSorted_app _ _ _).mp hσ).2.2 (x.subst σ) (by simp)
    have wyσ := ((Term.wellSorted_app _ _ _).mp hσ).2.2 (y.subst σ) (by simp)
    have wxτ := ((Term.wellSorted_app _ _ _).mp hτ).2.2 (x.subst τ) (by simp)
    have wyτ := ((Term.wellSorted_app _ _ _).mp hτ).2.2 (y.subst τ) (by simp)
    by_cases hp : f = ⟨"pair", 2⟩
    · subst f
      have hxy := msPair_inject hσ hτ he
      simp [msExpose] at hv
      rcases hv with hv | hv
      · exact ih x (by simp) wxσ.2 wxτ.2 hxy.1 v hv
      · exact ih y (by simp) wyσ.2 wyτ.2 hxy.2 v hv
    · by_cases hs : f = ⟨"senc", 2⟩ ∧ (msVars y).all k = true
      · obtain ⟨rfl,hky⟩ := hs
        have hy := msSubst_cong σ τ y (fun w hw => hk w (List.all_eq_true.mp hky w hw)) wyσ.2 wyτ.2
        have hx := msSenc_inject hσ hτ he hy
        exact ih x (by simp) wxσ.2 wxτ.2 hx v (by simpa [msExpose, hp, hky] using hv)
      · simp only [msExpose, if_neg hp, Bool.and_eq_true, decide_eq_true_eq, if_neg hs, List.not_mem_nil] at hv
  | nil => contradiction
  | cons x xs ih ihs y hy wσ wτ he v hv =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ih wσ wτ he v hv
    · exact ihs y hy wσ wτ he v hv

theorem msArg_support : ∀ (xs : List Term) (a : String), Term.const (.fresh a) ∈ Term.argSubTerms xs ↔ Term.const (.fresh a) ∈ xs.flatMap msSupport := by
  intro xs a
  induction xs with
  | nil => simp [Term.argSubTerms]
  | cons x xs ih => simp [Term.argSubTerms, ih, msSupport_iff]

theorem msRename_concs : ∀ (a b : String) (M : FactMultiset), M.EqE thy.equations thy.sig (M.map (msFMap a b)) → b ≠ a → ¬(∀ N, M.EqE thy.equations thy.sig N → ∃ f ∈ N, Term.const (.fresh a) ∈ f.subTerms ∧ (Term.const (.fresh a)).isFreshName) := by
  intro a b M h hb hAll
  obtain ⟨f, hf, hx, _⟩ := hAll _ h
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hf
  exact msFactRename_omit a b g hb hx

theorem msCert_agree : ∀ (r : Rule) (σ τ : Subst), msSorted r → msCovered r → σ.wellSorted thy.sig → τ.wellSorted thy.sig → (∀ f ∈ r.prems, Fact.EqE thy.equations thy.sig (f.subst σ) (f.subst τ)) → (r.subst σ).concs.EqE thy.equations thy.sig (r.subst τ).concs := by
  intro r σ τ hs hc hσ hτ hp
  obtain ⟨k, hk, hc⟩ := hc
  have get : ∀ (l : Var → Bool), (∀ w, l w → EqE thy.equations thy.sig (σ w) (τ w)) → ∀ v, msSeen r l v → EqE thy.equations thy.sig (σ v) (τ v) := by
    rintro l hl v ⟨f,hf,x,hx,hv⟩
    have hw := hs f (Multiset.mem_add.mpr (Or.inl hf)) x hx
    exact msExpose_sound σ τ l hl x (msSorted_subst x σ _ hσ hw) (msSorted_subst x τ _ hτ hw) ((msFactAlign σ τ f).mp (hp f hf) x hx) v hv
  have keys : ∀ w, k w → EqE thy.equations thy.sig (σ w) (τ w) := fun w hw => get (fun _ => false) (by simp) w (hk w hw)
  change Multiset.Rel _ (r.concs.map (Fact.subst σ)) (r.concs.map (Fact.subst τ))
  apply Multiset.rel_map.mpr
  apply Multiset.rel_refl_of_refl_on
  intro f hf
  apply (msFactAlign σ τ f).mpr
  intro x hx
  have hw := hs f (Multiset.mem_add.mpr (Or.inr hf)) x hx
  exact msSubst_cong σ τ x (fun w hw' => get k keys w (hc f hf w (List.mem_flatMap.mpr ⟨x,hx,hw'⟩))) (msSorted_subst x σ _ hσ hw) (msSorted_subst x τ _ hτ hw)

noncomputable def msFold {α : Type} (c : Const → α) (v : Var → α) (f : FunctionSymbol → List Term → List α → α) : Term → α :=
  Term.rec (motive_1 := fun _ => α) (motive_2 := fun _ => List α) c v f [] (fun _ _ x xs => x :: xs)

noncomputable def msCSupport : Term → List Term := msFold (fun c => match c with | .fresh a => [.const (.fresh a)] | _ => []) (fun _ => []) (fun _ _ vs => vs.flatten)
noncomputable def msCVars : Term → List Var := msFold (fun _ => []) (fun v => [v]) (fun _ _ vs => vs.flatten)
noncomputable def msCWs : Term → Bool := msFold (fun _ => true) (fun _ => true) (fun f xs vs => decide (f ∈ msSigList) && (f.arity == xs.length) && (xs.map Term.sort).all (· ≼ .msg) && vs.all id)
noncomputable def msCExpose (k : Var → Bool) : Term → List Var := msFold (fun _ => []) (fun v => [v]) (fun f xs vs =>
  match xs, vs with
  | [_, y], [vx, vy] => if f = ⟨"pair",2⟩ then vx ++ vy else if f = ⟨"senc",2⟩ && (msCVars y).all k then vx else []
  | _, _ => [])
noncomputable def msCSeen (p : List Fact) (k : Var → Bool) (v : Var) : Bool :=
  p.any (fun f => f.args.any (fun x => decide (v ∈ msCExpose k x)))
noncomputable def msCCert (p a c : List Fact) : Bool :=
  (p ++ a ++ c).all (fun f => (f.args.flatMap msCSupport).isEmpty) &&
  c.all (fun f => f.symbol.name != "Fr") &&
  (p ++ c).all (fun f => f.args.all msCWs) &&
  c.all (fun f => (f.args.flatMap msCVars).all (msCSeen p (msCSeen p (fun _ => false))))

theorem msFresh_shape : ∀ t : Term, t.isFreshName → ∃ a : String, t = .const (.fresh a) := by
  intro t h
  cases t with
  | const c => cases c <;> simp_all [Term.isFreshName, Const.sort]
  | app _ _ => contradiction
  | var _ => contradiction

theorem msMSR2_from_cert : (∀ r ∈ thy.protocol, msCert r) → MSR2 thy.protocol := by
  intro hc r hr x hx
  exact (hc r hr).2.1 _ hx rfl

theorem msMSR1_from_cert : (∀ r ∈ thy.protocol, msCert r) → MSR1 thy.protocol := by
  intro hc r hr f hf t ht
  cases h : t.isFreshName with
  | false => rfl
  | true =>
    obtain ⟨a,rfl⟩ := msFresh_shape t h
    have hm := (msArg_support f.args a).mp ht
    rw [(hc r hr).1 f hf] at hm
    contradiction

theorem msPrem_agree : ∀ (r ρ' : Rule) (σ : Subst) a b, msNoLit r → (r.subst σ).EqE thy.equations thy.sig ρ' → (∀ f ∈ ρ'.prems, Term.const (.fresh a) ∉ f.subTerms) → ∀ f ∈ r.prems, Fact.EqE thy.equations thy.sig (f.subst σ) (f.subst (fun v => msRename a b (σ v))) := by
  intro r ρ' σ a b hl hEq hn f hf
  obtain ⟨g, hg, he⟩ := hEq.2.1.mem (Multiset.mem_map.mpr ⟨f,hf,rfl⟩)
  have h' := msFactRename_eq a b he
  rw [msFMap_subst a b σ f (hl f (Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hf))))), msFMap_fixed a b g (fun x hx h => hn g hg (msArg_mem x g.args hx h))] at h'
  exact he.trans h'.symm

theorem msFold_app : ∀ {α : Type} (c : Const → α) (v : Var → α) (f : FunctionSymbol → List Term → List α → α) s xs, msFold c v f (.app s xs) = f s xs (xs.map (msFold c v f)) := by
  intro α c v f s xs
  suffices h : Term.rec_1 (motive_1 := fun _ => α) (motive_2 := fun _ => List α) c v f [] (fun _ _ x xs => x :: xs) xs = xs.map (msFold c v f) by
    change f s xs _ = f s xs _
    rw [← h]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change msFold c v f x :: _ = msFold c v f x :: _
    rw [ih]

theorem msRename_multi : ∀ a b (M N : FactMultiset), M.EqE thy.equations thy.sig N → FactMultiset.EqE thy.equations thy.sig (M.map (msFMap a b)) (N.map (msFMap a b)) := by
  intro a b M N h
  apply Multiset.rel_map.mpr
  exact Multiset.Rel.mono h (fun f _ g _ hfg => msFactRename_eq a b hfg)

theorem msMapFlatten : ∀ {α β : Type} (f : α → List β) (xs : List α), (xs.map f).flatten = xs.flatMap f := by
  intro α β f xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem msCSupport_eq : ∀ t, msCSupport t = msSupport t := by
  intro t
  induction t using Term.rec (motive_2 := fun xs => xs.map msCSupport = xs.map msSupport) with
  | const c => cases c <;> simp [msCSupport, msFold, msSupport]
  | var v => simp [msCSupport, msFold, msSupport]
  | app f xs ih =>
    unfold msCSupport
    rw [msFold_app]
    change (xs.map msCSupport).flatten = _
    rw [ih, msSupport, msMapFlatten]
  | nil => rfl
  | cons x xs ih ihs => simp only [List.map_cons, ih, ihs]

theorem msCWs_eq : ∀ t, msCWs t = msWs t := by
  intro t
  induction t using Term.rec (motive_2 := fun xs => xs.map msCWs = xs.map msWs) with
  | const c => simp [msCWs, msFold, msWs]
  | var v => simp [msCWs, msFold, msWs]
  | app f xs ih =>
    unfold msCWs
    rw [msFold_app]
    change (decide (f ∈ msSigList) && (f.arity == xs.length) && (xs.map Term.sort).all (· ≼ .msg) && (xs.map msCWs).all id) = _
    rw [ih, msWs]
  | nil => rfl
  | cons x xs ih ihs => simp only [List.map_cons, ih, ihs]

theorem msCVars_eq : ∀ t, msCVars t = msVars t := by
  intro t
  induction t using Term.rec (motive_2 := fun xs => xs.map msCVars = xs.map msVars) with
  | const c => simp [msCVars, msFold, msVars]
  | var v => simp [msCVars, msFold, msVars]
  | app f xs ih =>
    unfold msCVars
    rw [msFold_app]
    change (xs.map msCVars).flatten = _
    rw [ih, msVars, msMapFlatten]
  | nil => rfl
  | cons x xs ih ihs => simp only [List.map_cons, ih, ihs]

theorem msMSR3_from_cert : (∀ r ∈ thy.protocol, msCert r) → MSR3 thy.equations thy.sig thy.protocol := by
  classical
  intro hc ρ hρ ρ' he t ht
  obtain ⟨r, hr, σ, hσ, rfl⟩ := hρ
  obtain ⟨f, hf, hx, hFresh⟩ := ht ρ'.concs (FactMultiset.EqE.refl _ _ _)
  obtain ⟨a,rfl⟩ := msFresh_shape t hFresh
  by_contra hnot
  have hclear : ∀ g ∈ ρ'.prems, Term.const (.fresh a) ∉ g.subTerms := by
    intro g hg hga; exact hnot ⟨g, hg, hga, rfl⟩
  let b := a ++ "x"
  have hb : b ≠ a := by
    intro h
    have hl := congrArg String.length h
    simp [b, String.length_append] at hl
  let τ : Subst := fun v => msRename a b (σ v)
  obtain ⟨hl, _, hs, hcov⟩ := hc r hr
  have hpre := msPrem_agree r ρ' σ a b hl he hclear
  have heq := msCert_agree r σ τ hs hcov hσ.2 (msRename_subst_ws a b _ _ hσ.2) hpre
  have hmap : ((r.subst σ).concs.map (msFMap a b)) = (r.subst τ).concs := by
    simp only [Rule.subst_concs, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro g hg
    exact msFMap_subst a b σ g (hl g (Multiset.mem_add.mpr (Or.inr hg)))
  have hlast := msRename_multi a b _ _ he.2.2.2
  rw [hmap] at hlast
  exact msRename_concs a b ρ'.concs (he.2.2.2.symm.trans (heq.trans hlast)) hb ht

theorem msPub_fixed : ∀ (σ : Subst) a b v, σ.valuation thy.sig → v.sort = .pub → EqE thy.equations thy.sig (σ v) (msRename a b (σ v)) := by
  intro σ a b v hs hv
  have hsort := (hs.2 v).2
  have hg := hs.1 v
  rw [hv] at hsort
  cases ht : σ v with
  | var w => simp [ht] at hg
  | app f xs => simp [ht, TSort.subsort] at hsort
  | const c =>
    cases c with
    | fresh n => simp [ht, TSort.subsort] at hsort
    | time q => simp [ht, TSort.subsort] at hsort
    | pub n => rw [msRename]; exact .refl _

def msCoveredPub (r : Rule) : Prop :=
  ∃ k : Var → Bool, (∀ v, k v → msSeen r (fun _ => false) v) ∧
    ∀ f ∈ r.concs, ∀ v ∈ f.args.flatMap msVars, v.sort = .pub ∨ msSeen r k v

def msPubCert (r : Rule) : Prop := msNoLit r ∧ (∀ f ∈ r.concs, f.symbol.name ≠ "Fr") ∧ msSorted r ∧ msCoveredPub r

noncomputable def msCCertPub (p a c : List Fact) : Bool :=
  (p ++ a ++ c).all (fun f => (f.args.flatMap msCSupport).isEmpty) &&
  c.all (fun f => f.symbol.name != "Fr") &&
  (p ++ c).all (fun f => f.args.all msCWs) &&
  c.all (fun f => (f.args.flatMap msCVars).all (fun v => v.sort == .pub || msCSeen p (msCSeen p (fun _ => false)) v))

theorem msCExpose_eq : ∀ k t, msCExpose k t = msExpose k t := by
  intro k t
  induction t using Term.rec (motive_2 := fun xs => xs.map (msCExpose k) = xs.map (msExpose k)) with
  | const c => simp [msCExpose, msFold, msExpose]
  | var v => simp [msCExpose, msFold, msExpose]
  | app f xs ih =>
    unfold msCExpose
    rw [msFold_app]
    change (match xs, xs.map (msCExpose k) with
      | [_, y], [vx, vy] => if f = (⟨"pair",2⟩ : FunctionSymbol) then vx ++ vy else if (decide (f = (⟨"senc",2⟩ : FunctionSymbol))) && (msCVars y).all k then vx else []
      | _, _ => []) = _
    rw [ih]
    rcases xs with _ | ⟨x, xs⟩
    · simp [msExpose]
    rcases xs with _ | ⟨y, xs⟩
    · simp [msExpose]
    rcases xs with _ | ⟨z, zs⟩ <;> simp [msExpose, msCVars_eq]
  | nil => rfl
  | cons x xs ih ihs => simp only [List.map_cons, ih, ihs]

theorem msCCertPub_sound : ∀ (n : String) (p a c : List Fact), msCCertPub p a c = true → msPubCert ⟨n, ↑p, ↑a, ↑c⟩ := by
  intro n p a c h
  simp only [msCCertPub, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hl,hfr⟩,hs⟩,hc⟩ := h
  have seen : ∀ k v, msCSeen p k v = true ↔ msSeen ⟨n, ↑p, ↑a, ↑c⟩ k v := by
    intro k v; simp [msCSeen, msSeen, List.any_eq_true, msCExpose_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    have he := List.isEmpty_iff.mp (List.all_eq_true.mp hl f (Multiset.mem_coe.mp (by simpa only [← Multiset.coe_add] using hf)))
    simpa only [funext msCSupport_eq] using he
  · intro f hf
    simpa using List.all_eq_true.mp hfr f (Multiset.mem_coe.mp hf)
  · intro f hf x hx
    apply (msWs_iff x).mp
    rw [← msCWs_eq]
    exact List.all_eq_true.mp (List.all_eq_true.mp hs f (Multiset.mem_coe.mp (by simpa only [← Multiset.coe_add] using hf))) x hx
  · refine ⟨msCSeen p (fun _ => false), fun v => (seen _ v).mp, ?_⟩
    intro f hf v hv
    have hv' : v ∈ f.args.flatMap msCVars := by simpa only [funext msCVars_eq] using hv
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hc f (Multiset.mem_coe.mp hf)) v hv'
    simpa only [Bool.or_eq_true, beq_iff_eq, seen] using hh

theorem msPubCert_agree : ∀ (r : Rule) (σ τ : Subst), msSorted r → msCoveredPub r → σ.wellSorted thy.sig → τ.wellSorted thy.sig → (∀ v, v.sort = .pub → EqE thy.equations thy.sig (σ v) (τ v)) → (∀ f ∈ r.prems, Fact.EqE thy.equations thy.sig (f.subst σ) (f.subst τ)) → (r.subst σ).concs.EqE thy.equations thy.sig (r.subst τ).concs := by
  intro r σ τ hs hc hσ hτ hpub hp
  obtain ⟨k, hk, hc⟩ := hc
  have get : ∀ (l : Var → Bool), (∀ w, l w → EqE thy.equations thy.sig (σ w) (τ w)) → ∀ v, msSeen r l v → EqE thy.equations thy.sig (σ v) (τ v) := by
    rintro l hl v ⟨f,hf,x,hx,hv⟩
    have hw := hs f (Multiset.mem_add.mpr (Or.inl hf)) x hx
    exact msExpose_sound σ τ l hl x (msSorted_subst x σ _ hσ hw) (msSorted_subst x τ _ hτ hw) ((msFactAlign σ τ f).mp (hp f hf) x hx) v hv
  have keys : ∀ w, k w → EqE thy.equations thy.sig (σ w) (τ w) := fun w hw => get (fun _ => false) (by simp) w (hk w hw)
  change Multiset.Rel _ (r.concs.map (Fact.subst σ)) (r.concs.map (Fact.subst τ))
  apply Multiset.rel_map.mpr
  apply Multiset.rel_refl_of_refl_on
  intro f hf
  apply (msFactAlign σ τ f).mpr
  intro x hx
  have hw := hs f (Multiset.mem_add.mpr (Or.inr hf)) x hx
  apply msSubst_cong σ τ x _ (msSorted_subst x σ _ hσ hw) (msSorted_subst x τ _ hτ hw)
  intro v hv
  exact (hc f hf v (List.mem_flatMap.mpr ⟨x,hx,hv⟩)).elim (hpub v) (get k keys v)

theorem msMSR3_pub : (∀ r ∈ thy.protocol, msPubCert r) → MSR3 thy.equations thy.sig thy.protocol := by
  classical
  intro hc ρ hρ ρ' he t ht
  obtain ⟨r, hr, σ, hσ, rfl⟩ := hρ
  obtain ⟨f, hf, hx, hFresh⟩ := ht ρ'.concs (FactMultiset.EqE.refl _ _ _)
  obtain ⟨a,rfl⟩ := msFresh_shape t hFresh
  by_contra hnot
  have hclear : ∀ g ∈ ρ'.prems, Term.const (.fresh a) ∉ g.subTerms := by
    intro g hg hga; exact hnot ⟨g, hg, hga, rfl⟩
  let b := a ++ "x"
  have hb : b ≠ a := by
    intro h
    have hl := congrArg String.length h
    simp [b, String.length_append] at hl
  let τ : Subst := fun v => msRename a b (σ v)
  obtain ⟨hl, _, hs, hcov⟩ := hc r hr
  have hpre := msPrem_agree r ρ' σ a b hl he hclear
  have heq := msPubCert_agree r σ τ hs hcov hσ.2 (msRename_subst_ws a b _ _ hσ.2) (fun v => msPub_fixed σ a b v hσ) hpre
  have hmap : ((r.subst σ).concs.map (msFMap a b)) = (r.subst τ).concs := by
    simp only [Rule.subst_concs, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro g hg
    exact msFMap_subst a b σ g (hl g (Multiset.mem_add.mpr (Or.inr hg)))
  have hlast := msRename_multi a b _ _ he.2.2.2
  rw [hmap] at hlast
  exact msRename_concs a b ρ'.concs (he.2.2.2.symm.trans (heq.trans hlast)) hb ht

theorem msCert_md_base : msPubCert MD.out ∧ msPubCert MD.inn ∧ msPubCert MD.fresh ∧ msPubCert MD.pub := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply msCCertPub_sound <;> decide +kernel

theorem msCert_md_fn : ∀ f ∈ thy.sig.symbols, msPubCert (MD.fn f) := by
  intro f hf
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  repeat' rcases hf with hf | hf
  all_goals (apply msCCertPub_sound; decide +kernel)

theorem msCert_rule : ∀ r ∈ thy.rules, msPubCert r := by
  intro r hr
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  repeat' rcases hr with hr | hr
  all_goals (apply msCCertPub_sound; decide +kernel)

def exP (s : String) : Term := .const (.pub s)
def exF (s : String) : Term := .const (.fresh s)
def exA (f : String) (xs : List Term) : Term := .app ⟨f,xs.length⟩ xs
def exB (a b : Term) : Term := msPair a b
def exV (s : String) (t : Term) : Var × Term := (⟨s,.msg⟩,t)
def exU (s : String) (t : String) : Var × Term := (⟨s,.pub⟩,exP t)
def exN (s : String) (t : String) : Var × Term := (⟨s,.fresh⟩,exF t)
def exIn (t : Term) : Fact := ⟨⟨"In",false,1⟩,[t]⟩
inductive ExCmd where
  | fresh (n : String)
  | exact (r : Rule) (l : List (Var × Term))
  | pass (a b : Term)
def exRow : ExCmd → Rule
  | .fresh n => ⟨"Fresh", 0,0,{frFact (exF n)}⟩
  | .exact r l => r.subst (Subst.ofList l)
  | .pass a b => ⟨"MD_In", {kFact a}, {kFact a}, {exIn b}⟩
def exNext (S : FactMultiset) (c : ExCmd) : FactMultiset := S - lfacts (exRow c).prems + (exRow c).concs
def exLegal (c : ExCmd) : Prop :=
  match c with
  | .fresh _ => True
  | .exact r l => r ∈ thy.protocol ∧ (Subst.ofList l).valuation thy.sig ∧ ∀ f ∈ r.concs, f.symbol.name ≠ "Fr"
  | .pass a b => (Subst.ofList [(⟨"x.0",.msg⟩,a)]).valuation thy.sig ∧ b.isGround ∧ EqE thy.equations thy.sig b a
def exFreshes : List ExCmd → List Term
  | [] => []
  | .fresh n :: cs => exF n :: exFreshes cs
  | _ :: cs => exFreshes cs
def exReady (S : FactMultiset) (c : ExCmd) : Prop := lfacts (exRow c).prems ≤ S ∧ set (pfacts (exRow c).prems) ⊆ set S
def exCheck (S : FactMultiset) : List ExCmd → Prop
  | [] => True
  | c :: cs => exReady S c ∧ exCheck (exNext S c) cs
def exState (S : FactMultiset) (cs : List ExCmd) : FactMultiset := cs.foldl exNext S
def exPub (s : String) : ExCmd := .exact MD.pub [exU "x.0" s]
def exBuild (f : String) (xs : List Term) : ExCmd := .exact (MD.fn ⟨f,xs.length⟩) (xs.zipIdx |>.map (fun (x,i) => exV s!"x.{i}" x))
def exRead (t : Term) : ExCmd := .exact MD.out [exV "x.0" t]
def exSend (t : Term) : ExCmd := .pass t t
def exRelay (t : Term) : List ExCmd := [exRead t,exSend t]
def exTrace (tr : List FactMultiset) : Trace tr.length := ⟨(tr.map set).toArray, by simp⟩
def exErase (c : ExCmd) : FactMultiset := (exRow c).acts

instance exDecReady (S : FactMultiset) (c : ExCmd) : Decidable (exReady S c) := by
  unfold exReady
  change Decidable (_ ∧ ∀ f ∈ pfacts (exRow c).prems, f ∈ S)
  infer_instance
instance exDecCheck (S : FactMultiset) (cs : List ExCmd) : Decidable (exCheck S cs) :=
  match cs with
  | [] => isTrue trivial
  | c :: cs => @instDecidableAnd (exReady S c) (exCheck (exNext S c) cs) (exDecReady S c) (exDecCheck (exNext S c) cs)
noncomputable def exValCheck (l : List (Var × Term)) : Bool :=
  l.all (fun (v,t) => t.isGround && msCWs t && (t.sort ≼ v.sort))
def exRunMS (S : FactMultiset) (tr : List FactMultiset) (ns : List Term) : Prop :=
  ∃ (s : List Fact) (ts : List (List Fact)), (s : FactMultiset) = S ∧ ts.map (fun a => (a : FactMultiset)) = tr ∧ Run thy.equations thy.sig thy.protocol s ts ns
def exAt (n : Nat) (args : List Term) : Nat × List Term := (n,args)
def exProfile (tr : List FactMultiset) (name : String) (allowed : List (Nat × List Term)) : Prop :=
  ∀ a ∈ tr.zipIdx, ∀ f ∈ a.1, f.symbol.name = name → (a.2, f.args) ∈ allowed
instance exDecProfile (tr : List FactMultiset) (name : String) (allowed : List (Nat × List Term)) : Decidable (exProfile tr name allowed) := by
  unfold exProfile
  infer_instance

theorem exValSound : ∀ l, exValCheck l = true → (Subst.ofList l).valuation thy.sig := by
  intro l h
  apply Subst.valuation_ofList
  intro p hp
  have hc := List.all_eq_true.mp h p hp
  obtain ⟨v,t⟩ := p
  simp only [Bool.and_eq_true, exValCheck] at hc
  exact ⟨hc.1.1, (msWs_iff t).mp (by simpa only [msCWs_eq] using hc.1.2), hc.2⟩

theorem exTraceList : ∀ tr, (exTrace tr).toList = tr.map TamarinLib.set := by
  intro tr
  simp [exTrace]

theorem exPassData : ∀ a b, exLegal (.pass a b) → (exRow (.pass a b)).isGround ∧ (exRow (.pass a b)).EqE thy.equations thy.sig (MD.inn.subst (Subst.ofList [(⟨"x.0",.msg⟩,a)])) := by
  intro a b h
  obtain ⟨hv,hb,he⟩ := h
  have ha := hv.1 ⟨"x.0",.msg⟩
  simp at ha
  refine ⟨?_,rfl,?_,?_,?_⟩
  · simpa [exRow, Rule.isGround, FactMultiset.isGround, Fact.isGround, kFact, exIn, ha, hb]
  · change FactMultiset.EqE _ _ ({kFact a} : Multiset Fact) {kFact a}
    exact FactMultiset.EqE.refl _ _ _
  · change FactMultiset.EqE _ _ ({kFact a} : Multiset Fact) {kFact a}
    exact FactMultiset.EqE.refl _ _ _
  · exact FactMultiset.EqE.of_forall2 (A := [exIn b]) (B := [exIn a]) (.cons ⟨rfl,.cons he .nil⟩ .nil)

theorem exSat : ∀ (tr : List FactMultiset) f i θ, (Formula.act f i).sat thy.equations thy.sig (exTrace tr) θ ↔ ∃ n : Nat, θ.1 ⟨i,.temp⟩ = tp (n+1) ∧ ∃ acts, tr[n]? = some acts ∧ ∃ g ∈ acts, Fact.EqE thy.equations thy.sig (f.subst θ.1) g := by
  intro tr f i θ
  have ht : ∀ k (hk : k < tr.length), (exTrace tr)[k] = TamarinLib.set tr[k] := by
    intro k hk
    simp [exTrace]
  unfold Formula.sat Fact.memE Trace.at
  constructor
  · rintro ⟨-,g,⟨k,hk,hq,hg⟩,he⟩
    rw [ht] at hg
    exact ⟨k, by rw [Valuation.temp_eq,hq],tr[k],List.getElem?_eq_getElem hk,g,hg,he⟩
  · rintro ⟨k,hq,acts,ha,g,hg,he⟩
    obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp ha
    have hh := Valuation.time_of_eq hq
    exact ⟨⟨k+1,⟨by omega,hk⟩, by rw [hh]; push_cast; rfl⟩, g, ⟨k,hk,hh,by rw [ht]; exact hg⟩,he⟩

def exRunM (S : FactMultiset) (tr : List FactMultiset) (ns : List Term) : Prop :=
  ∃ (s : List Fact) (ts : List (List Fact)), (s : FactMultiset) = S ∧ ts.map (fun a : List Fact => (a : FactMultiset)) = tr ∧ Run thy.equations thy.sig thy.protocol s ts ns

theorem exRunTrace : ∀ {S tr ns}, exRunM S tr ns → thy.Traces (exTrace tr) := by
  intro S tr ns h
  obtain ⟨s,ts,hs,ht,hr⟩ := h
  apply (Theory.traces_iff_run _ _).mpr
  refine ⟨s,ts,ns,hr,?_⟩
  rw [exTraceList, ← ht, List.map_map]
  rfl

theorem exPush : ∀ {S tr ns c r} {σ : Subst}, exRunM S tr ns → exReady S c → r ∈ thy.protocol → σ.valuation thy.sig → (exRow c).EqE thy.equations thy.sig (r.subst σ) → (∀ f ∈ (exRow c).concs, f.symbol.name ≠ "Fr") → (exRow c).isGround → exRunM (exNext S c) (tr ++ [exErase c]) ns := by
  intro S tr ns c r σ h hready hr hv he hn hg
  obtain ⟨s,ts,hs,ht,run⟩ := h
  obtain ⟨rest, hrest⟩ : ∃ rest : List Fact, (rest : Multiset Fact) = S - lfacts (exRow c).prems := Quot.exists_rep _
  obtain ⟨s', hs'⟩ : ∃ s' : List Fact, (s' : Multiset Fact) = exNext S c := Quot.exists_rep _
  obtain ⟨acts, ha⟩ : ∃ acts : List Fact, (acts : Multiset Fact) = exErase c := Quot.exists_rep _
  refine ⟨s',ts ++ [acts],hs',by simp [ht,ha],?_⟩
  apply Run.step_modE r σ (exRow c) rest run hr hv he _ _ ha.symm _ hn hg
  · rw [hs,hrest,Multiset.add_comm,Multiset.sub_add_cancel hready.1]
  · intro f hf hp
    apply Multiset.mem_coe.mp
    rw [hs]
    exact hready.2 (Multiset.mem_filter.mpr ⟨hf,hp⟩)
  · rw [hs',hrest]; rfl

theorem exProfileAt : ∀ {tr name data n as f}, exProfile tr name data → tr[n]? = some as → f ∈ as → f.symbol.name = name → (n,f.args) ∈ data := by
  intro tr name data n as f h ht hf hn
  obtain ⟨hn',rfl⟩ := List.getElem?_eq_some_iff.mp ht
  apply h (tr[n],n) _ f hf hn
  apply List.mem_iff_getElem.mpr
  refine ⟨n,by simpa,?_⟩
  simp [List.getElem_zipIdx]

theorem exPushFresh : ∀ {S tr ns} (n : String), exRunM S tr ns → exF n ∉ ns → exRunM (exNext S (.fresh n)) (tr ++ [exErase (.fresh n)]) (exF n :: ns) := by
  intro S tr ns n h hn
  obtain ⟨s,ts,hs,ht,run⟩ := h
  refine ⟨s ++ [frFact (exF n)],ts ++ [[]],?_,?_,Run.freshValue n run hn⟩
  · rw [← Multiset.coe_add, Multiset.coe_singleton, hs]
    simp [exNext,exRow,lfacts]
  · simp [exErase,exRow,ht]

def exExp (a b : Term) := exA "exp" [a,b]
def exMul (a b : Term) := exA "mult" [a,b]
def exG := exA "g" []
def exTrue := exA "true" []
def exPk (k : Term) := exA "pk" [k]
def exSign (m k : Term) := exA "sign" [m,k]
def exHash (m : Term) := exA "h" [m]
def exMac (k m : Term) := exA "MAC" [k,m]
def exVerify (m k : Term) (s : Term) := exA "verify" [s,m,k]
def exCA := exP "AliceCA"
def exIssuer := exP "AliceIssuer"
def exTerminal := exP "AliceTerminal"
def exPAN := exF "pan"
def exAIP := exB (exP "LocalAuth") (exP "NoCopyIAD")
def exCertBody1 := exB (exP "01") (exB exCA (exB (exPk (exF "caKey")) exCA))
def exSig1 := exSign exCertBody1 (exF "caKey")
def exCertBody2 := exB (exP "02") (exB exIssuer (exB (exPk (exF "issKey")) exCA))
def exSig2 := exSign exCertBody2 (exF "caKey")
def exQC := exExp exG (exF "dc")
def exQT := exExp exG (exF "dt")
def exSDA := exHash (exB exPAN (exB (exF "expiry") exAIP))
def exCertBody4 := exB (exP "14") (exB exSDA exQC)
def exSig4 := exSign exCertBody4 (exF "issKey")
def exGPReq := exB (exP "GET_PROCESSING_OPTIONS") exQT
def exBlindC := exExp (exExp exG (exF "r")) (exF "dc")
def exBlindT := exExp exQC (exF "r")
def exDHC := exExp (exExp exQT (exF "r")) (exF "dc")
def exDHT := exExp exBlindT (exF "dt")
def exKC (t : Term) := exA "KDF_SKc" [t]
def exKI (t : Term) := exA "KDF_SKi" [t]
def exGPOResp (bl dh : Term) := exB exAIP (exB (exP "AFL") (exB bl (msSenc (exB (exP "CMC") (exF "r")) (exKC dh))))
def exRRPReq := exB (exP "EXCHANGE_RELAY_RESISTANCE_DATA") (exF "un")
def exRRPResp := exB (exF "drre") (exP "Timing_Data")
def exRecReq := exB (exP "READ_RECORD") (exP "AFL")
def exRecords (dh : Term) := exB (msSenc (exB exPAN (exB (exF "expiry") (exB exCertBody4 exSig4))) (exKC dh)) (exB exCA (exB exCertBody2 exSig2))
def exMode := exB (exP "TC") (exP "NoCVM")
def exX := exB (exP "price") (exB (exP "Switzerland") (exB (exP "TVR") (exB (exP "CHF") (exB (exP "YYMMDD") (exB (exP "Purchase") (exB (exF "un") (exB (exP "NoCVM") (exP "NoCVM"))))))))
def exACReq := exB (exP "GENERATE_AC") (exB (exP "TC") exX)
def exAC := exMac (exA "f" [exF "mk",exF "atc"]) (exB exX (exB exAIP (exB (exF "atc") (exP "0000"))))
def exACResp (dh : Term) :=
  let ki := exKI dh
  let detail := exB (exF "un") (exB (exF "drre") (exB (exP "TC") (exB (exF "atc") (exB (exP "NoCVM") (exB (exP "IAD") exSDA)))))
  let mac := exMac ki (exB (exP "0000") (exB exX detail))
  exB (exP "TC") (exB (exF "atc") (exB (exP "NoCVM") (exB exAC (exB (exP "IAD") (exMac ki (exB (exP "0000") (exB exAC mac)))))))
def exTxn := exB exPAN (exB exAIP (exB (exP "NoCVM") (exB exX (exB (exF "atc") (exB exAC (exB (exP "IAD") (exP "C8")))))))
def exARPC := exA "MAC_arpc" [exA "f" [exF "mk",exF "atc"],exA "xor" [exAC,exA "p8" [exP "ARC"]]]
def exMsg1 := exB exTxn (exP "Null")
def exChan1 := exB (exF "ch") (exP "1")
def exBase := [exU "CA" "AliceCA",exU "Issuer" "AliceIssuer",exU "Terminal" "AliceTerminal",exN "PAN" "pan",exN "privkCA" "caKey",exN "privkIssuer" "issKey",exU "amount" "price",exN "expDate" "expiry",exN "MK" "mk"]
def exMid (dh : Term) := [exV "AIP" exAIP,exV "AIP_Data1" (exP "LocalAuth"),exV "AIP_Data2" (exP "NoCopyIAD"),exV "SKc" (exKC dh),exV "SKi" (exKI dh),exV "ATC" (exF "atc"),exV "TRRE" (exF "un"),exV "UN" (exF "un"),exV "DRRE" (exF "drre")]
def exT := [exV "pubkIssuer" (exPk (exF "issKey")),exV "pubkCA" (exPk (exF "caKey")),exV "dT" (exF "dt"),exV "r" (exF "r"),exV "blindedQC" exBlindT,exV "expDate" (exF "expiry")]
def exEnd := [exV "X" exX,exV "CID" (exP "TC"),exV "CVM" (exP "NoCVM"),exV "CVM2" (exP "NoCVM"),exV "CVMR" (exP "NoCVM"),exV "TRMD" (exP "NoCVM"),exV "AC" exAC,exV "IAD" (exP "IAD"),exV "IAD_terminal" (exP "IAD"),exN "channelID" "ch",exV "channelID" (exF "ch"),exV "ARPC" exARPC,exV "AID" (exP "C8"),exV "value" (exP "Low"),exV "transaction" exTxn,exV "amount" (exP "price")]
def exR (r : Rule) (l : List (Var × Term)) := ExCmd.exact r (l ++ exBase)

def exPlan1 : List ExCmd := [
  .fresh "caKey", exR rule_Create_CA [],
  .fresh "issKey", exR rule_Create_Issuer [],
  exPub "LocalAuth", exPub "NoCopyIAD", exBuild "pair" [exP "LocalAuth",exP "NoCopyIAD"], exSend exAIP,
  .fresh "pan", .fresh "expiry", .fresh "mk",
  exR rule_Create_Card_C8 [exV "Data1" (exP "LocalAuth"),exV "Data2" (exP "NoCopyIAD"),exV "certIssuer" (exB exCertBody2 exSig2)],
  .fresh "dc", exR rule_Set_Records_C8 [exN "dC" "dc",exV "AIP" exAIP,exV "certIssuer" (exB exCertBody2 exSig2)],
  .fresh "dt", exR rule_Terminal_Sends_GPO_C8 [exN "dT" "dt"],exRead exGPReq, exSend exGPReq,
  .fresh "atc", exR rule_Generate_ATC [exN "ATC" "atc"], .fresh "r",
  exR rule_Card_Responds_To_GPO_C8 [exV "QT" exQT,exV "AIP" exAIP,exV "ATC" (exF "atc"),exN "r" "r",exV "dC" (exF "dc")],
  exRead (exGPOResp exBlindC exDHC), .pass (exGPOResp exBlindC exDHC) (exGPOResp exBlindT exDHT),
  exR rule_Terminal_Receives_GPO_Respondse_C8 (exT ++ exMid exDHT),
  .fresh "un", exR rule_Terminal_Sends_RRP_C8 (exN "UN" "un" :: (exT ++ exMid exDHT)),
  exRead exRRPReq, exSend exRRPReq,
  .fresh "drre", exR rule_Card_Responds_To_RRP_C8 (exN "DRRE" "drre" :: exMid exDHC),
  exRead exRRPResp, exSend exRRPResp,
  exR rule_Terminal_Sends_ReadRecord_C8 (exT ++ exMid exDHT),exRead exRecReq, exSend exRecReq,
  exR rule_Card_Responds_To_ReadRecord_C8 ([exV "protectedRecords" (exB exPAN (exB (exF "expiry") (exB exCertBody4 exSig4))),exV "unprotectedRecords" (exB exCA (exB exCertBody2 exSig2))] ++ exMid exDHC),
  exRead (exRecords exDHC), .pass (exRecords exDHC) (exRecords exDHT),
  exR rule_Terminal_Receives_Records_LocalAuth_C8 ([exV "QC" exQC,exV "sign1" exSig1,exV "sign2" exSig2,exV "sign4" exSig4] ++ exT ++ exMid exDHT)]
def exPurchase := [exV "country" (exP "Switzerland"),exV "TVR" (exP "TVR"),exV "currecy" (exP "CHF"),exV "currency" (exP "CHF"),exV "date" (exP "YYMMDD"),exV "type" (exP "Purchase")]
def exPlan2 : List ExCmd := [
  exR rule_Generate_Amount_Low [],
  exPub "TC",exPub "NoCVM",exBuild "pair" [exP "TC",exP "NoCVM"],exSend exMode,
  exR rule_Terminal_Sends_GenerateAC_C8 ([exV "acType" (exP "TC"),exV "CVM" (exP "NoCVM"),exV "value" (exP "Low")] ++ exT ++ exMid exDHT),
  exRead exACReq,exSend exACReq,
  exR rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8 ([exV "Cert" (exB exCertBody4 exSig4)] ++ exPurchase ++ exEnd ++ exMid exDHC ++ exT),
  exRead (exACResp exDHC),.pass (exACResp exDHC) (exACResp exDHT), .fresh "ch",
  exR rule_Terminal_Receives_AC_NoCopyIAD_C8 (exV "acType" (exP "TC") :: (exEnd ++ exMid exDHT ++ exT)),
  exR rule_Terminal_Processes_CVM_NoCVM_C8 (exEnd ++ exMid exDHT ++ exT),
  exR rule_Terminal_Sends_Transaction_to_Issuer_C8 (exV "encPIN" (exP "Null") :: (exEnd ++ exMid exDHT ++ exT)),
  exR rule_Terminal_Issuer_Network [exV "S" exTerminal,exV "R" exIssuer,exV "channelID" exChan1,exV "msg" exMsg1],
  exR rule_Issuer_Receives_NoCopyIAD_AC (exV "encPIN" (exP "Null") :: (exEnd ++ exMid exDHT)),
  exR rule_Issuer_Processes_CVM_NotOnlinePIN (exEnd ++ exMid exDHT),
  exR rule_Issuer_Commits (exPurchase ++ exEnd ++ exMid exDHT),
  exR rule_Terminal_Commits_TC_C8 (exEnd ++ exMid exDHT ++ exT)]
def exPlan := exPlan1 ++ exPlan2
def exTr := exPlan.map exErase

theorem exReady1 : exCheck 0 exPlan1 := by
  decide +kernel

theorem exReady2 : exCheck (exState 0 exPlan1) exPlan2 := by
  decide +kernel

theorem exCheckAppend : ∀ cs ds S, exCheck S cs → exCheck (exState S cs) ds → exCheck S (cs ++ ds) := by
  intro cs
  induction cs with
  | nil => intro ds S _ h; exact h
  | cons c cs ih => intro ds S h h'; exact ⟨h.1, ih ds (exNext S c) h.2 h'⟩

theorem exCong : ∀ (f : FunctionSymbol) {xs ys}, msCWs (.app f xs) = true → msCWs (.app f ys) = true → List.Forall₂ (EqE thy.equations thy.sig) xs ys → EqE thy.equations thy.sig (.app f xs) (.app f ys) := by
  intro f xs ys hx hy h
  apply EqE.app f h
  · apply (msWs_iff _).mp; rwa [msCWs_eq] at hx
  · apply (msWs_iff _).mp; rwa [msCWs_eq] at hy

theorem exPlay : ∀ (cs : List ExCmd) {S tr ns}, exRunM S tr ns → exCheck S cs → (∀ c ∈ cs, exLegal c) → (exFreshes cs ++ ns).Nodup → exRunM (exState S cs) (tr ++ cs.map exErase) ((exFreshes cs).reverse ++ ns) := by
  intro cs
  induction cs with
  | nil => intro S tr ns h _ _ _; simpa [exState,exFreshes] using h
  | cons c cs ih =>
    intro S tr ns h hc hl hn
    have next : ∀ {ns'}, exRunM (exNext S c) (tr ++ [exErase c]) ns' → (exFreshes cs ++ ns').Nodup → exRunM (exState (exNext S c) cs) ((tr ++ [exErase c]) ++ cs.map exErase) ((exFreshes cs).reverse ++ ns') := by
      intro ns' hh hd
      exact ih hh hc.2 (fun c' hm => hl c' (List.mem_cons_of_mem _ hm)) hd
    have hlc := hl c List.mem_cons_self
    cases c with
    | fresh n =>
      change (exF n :: (exFreshes cs ++ ns)).Nodup at hn
      obtain ⟨hn1,hn2⟩ := List.nodup_cons.mp hn
      have hnn : exF n ∉ ns := fun hm => hn1 (List.mem_append_right _ hm)
      have hn' : (exFreshes cs ++ exF n :: ns).Nodup := List.perm_middle.symm.nodup hn
      simpa [exState,exFreshes,List.append_assoc] using next (exPushFresh n h hnn) hn'
    | exact r l =>
      obtain ⟨hr,hv,hf⟩ := hlc
      have hh := exPush h hc.1 hr hv (Rule.EqE.refl _ _ _) (by
        intro f hf'; simp only [exRow,Rule.subst_concs,Multiset.mem_map] at hf'; obtain ⟨g,hg,rfl⟩ := hf'; exact hf g hg) (Rule.ground_subst hv.1 r)
      simpa [exState,exFreshes,List.append_assoc] using next hh hn
    | pass a b =>
      obtain ⟨hg,he⟩ := exPassData a b hlc
      have hf : ∀ f ∈ (exRow (.pass a b)).concs, f.symbol.name ≠ "Fr" := by
        intro f hf; simp [exRow] at hf; subst f; change "In" ≠ "Fr"; decide
      have hh := exPush h hc.1 (Theory.md_mem_allRules (MD.inn_mem _)) hlc.1 he hf hg
      simpa [exState,exFreshes,List.append_assoc] using next hh hn

theorem exSwap : ∀ x y z : Term, x.sort ≼ .msg → y.sort ≼ .msg → z.sort ≼ .msg → x.wellSorted thy.sig → y.wellSorted thy.sig → z.wellSorted thy.sig → EqE thy.equations thy.sig (exExp (exExp x y) z) (exExp (exExp x z) y) := by
  intro x y z sx sy sz wx wy wz
  let xv : Term := .var ⟨"x.1",.msg⟩
  let yv : Term := .var ⟨"x.2",.msg⟩
  let zv : Term := .var ⟨"x.3",.msg⟩
  let assoc : Equation := ⟨exExp (exExp xv yv) zv,exExp xv (exMul yv zv)⟩
  let comm : Equation := ⟨exMul xv yv,exMul yv xv⟩
  have ha : ∀ (y z : Term), y.sort ≼ .msg → z.sort ≼ .msg → y.wellSorted thy.sig → z.wellSorted thy.sig → EqE thy.equations thy.sig (exExp (exExp x y) z) (exExp x (exMul y z)) := by
    intro a b sa sb wa wb
    have hs := Subst.wellSorted_ofList (sig := thy.sig) [exV "x.1" x,exV "x.2" a,exV "x.3" b] (by simp [exV,sx,sa,sb,wx,wa,wb])
    exact EqE.ax assoc _ (by simp [assoc,xv,yv,zv,exExp,exA,exMul,thy]) (by simp [assoc,xv,yv,zv,exExp,exA,exMul,thy,Equation.wellSorted,Term.wellSorted]) hs
  have hc : EqE thy.equations thy.sig (exMul y z) (exMul z y) := by
    have hs := Subst.wellSorted_ofList (sig := thy.sig) [exV "x.1" y,exV "x.2" z] (by simp [exV,sy,sz,wy,wz])
    exact EqE.ax comm _ (by simp [comm,xv,yv,exA,exMul,thy]) (by simp [comm,xv,yv,exA,exMul,thy,Equation.wellSorted,Term.wellSorted]) hs
  refine (ha y z sy sz wy wz).trans ((EqE.app ⟨"exp",2⟩ (.cons (.refl x) (.cons hc .nil)) ?_ ?_).trans (ha z y sz sy wz wy).symm) <;>
    simp [exMul,exA,Term.wellSorted,thy,sx,sy,sz,wx,wy,wz] <;>
    first | exact ⟨wx,wy,wz⟩ | exact ⟨wx,wz,wy⟩

theorem exPassLegal : ∀ a b, exValCheck [exV "x.0" a] = true → b.isGround = true → EqE thy.equations thy.sig b a → exLegal (.pass a b) := by
  intro a b hv hb he
  exact ⟨exValSound _ hv,hb,he⟩

theorem exRuleLegal : ∀ r l, r ∈ thy.protocol → exValCheck l = true → exLegal (.exact r l) := by
  intro r l hr hv
  refine ⟨hr,exValSound l hv,?_⟩
  rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · exact (msCert_rule _ hp).2.1
  · exact msCert_md_base.1.2.1
  · exact msCert_md_base.2.1.2.1
  · exact msCert_md_base.2.2.1.2.1
  · exact msCert_md_base.2.2.2.2.1
  · exact (msCert_md_fn _ hf).2.1

theorem exEquiv : EqE thy.equations thy.sig exBlindC exBlindT ∧ EqE thy.equations thy.sig exDHC exDHT := by
  constructor
  · apply exSwap <;> first | decide | exact (msWs_iff _).mp (by rw [← msCWs_eq]; decide +kernel)
  · have s1 : EqE thy.equations thy.sig exDHC (exExp (exExp exQT (exF "dc")) (exF "r")) := by
      apply exSwap <;> first | decide | exact (msWs_iff _).mp (by rw [← msCWs_eq]; decide +kernel)
    have sMid : EqE thy.equations thy.sig (exExp exQT (exF "dc")) (exExp exQC (exF "dt")) := by
      apply exSwap <;> first | decide | exact (msWs_iff _).mp (by rw [← msCWs_eq]; decide +kernel)
    have s2 : EqE thy.equations thy.sig (exExp (exExp exQT (exF "dc")) (exF "r")) (exExp (exExp exQC (exF "dt")) (exF "r")) := by
      apply exCong ⟨"exp",2⟩ (by decide +kernel) (by decide +kernel)
      exact .cons sMid (.cons (.refl _) .nil)
    have s3 : EqE thy.equations thy.sig (exExp (exExp exQC (exF "dt")) (exF "r")) exDHT := by
      apply exSwap <;> first | decide | exact (msWs_iff _).mp (by rw [← msCWs_eq]; decide +kernel)
    exact s1.trans (s2.trans s3)

def exAlphabet : List Const := [.pub "AliceCA", .pub "AliceIssuer", .pub "AliceTerminal", .pub "CA", .pub "Issuer", .pub "Terminal", .pub "Card", .fresh "pan", .pub "price", .pub "Amount", .pub "NoCopyIAD", .pub "CopyIAD", .pub "NoCVM", .pub "OnlinePIN", .pub "ODCVM", .fresh "atc"]
def exEvalModel : Model where
  V := Nat → Bool
  const := fun c n => n == exAlphabet.idxOf c
  fn := fun f xs => match f.name, xs with
    | "pair", [x,y] => fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)
    | "fst", [x] => fun n => x (2*n)
    | "snd", [x] => fun n => x (2*n+1)
    | "senc", [x,_] | "aenc", [x,_] | "sdec", [x,_] | "adec", [x,_] | "exp", [x,_] => x
    | "xor", [x,y] | "mult", [x,y] => fun n => x n ^^ y n
    | "inv", [x] => x
    | _, _ => fun _ => false
def exCode (t : Term) : List Bool := (List.range 80).map (exEvalModel.eval (fun _ _ => false) t)
def exOnceData := [exAt 1 [exCA], exAt 3 [exIssuer],exAt 21 [exB exPAN (exB (exF "atc") (exP "Card"))], exAt 40 [exB (exP "price") (exP "Amount")],exAt 56 [exB exPAN (exB (exF "atc") (exP "Issuer"))]]
def exRoleData := [exAt 1 [exCA,exP "CA"],exAt 3 [exIssuer,exP "Issuer"],exAt 11 [exPAN,exP "Card"],exAt 15 [exTerminal,exP "Terminal"]]
def exEqData := [exAt 39 [exVerify exCertBody1 (exPk (exF "caKey")) exSig1,exTrue], exAt 39 [exVerify exCertBody2 (exPk (exF "caKey")) exSig2,exTrue],exAt 39 [exVerify exCertBody4 (exPk (exF "issKey")) exSig4,exTrue]]
def exNeqData := [exAt 56 [exA "snd" [exAIP],exP "CopyIAD"],exAt 57 [exP "NoCVM",exP "OnlinePIN"]]

theorem exProfiles : exProfile exTr "Once" exOnceData ∧ exProfile exTr "Role" exRoleData ∧ exProfile exTr "Eq" exEqData ∧ exProfile exTr "NEq" exNeqData ∧ exProfile exTr "ValidCVM" [exAt 45 [exP "NoCVM"]] ∧ exProfile exTr "CompatibleCVM" [exAt 52 [exP "NoCVM",exP "NoCVM"]] ∧ exProfile exTr "SupportedCVM" [exAt 48 [exPAN,exP "NoCVM"]] ∧ exProfile exTr "Compromise" [] ∧ exProfile exTr "OneCard" [exAt 21 []] ∧ exProfile exTr "OneTerminal" [exAt 15 []] := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem exMessagesEq : EqE thy.equations thy.sig (exGPOResp exBlindT exDHT) (exGPOResp exBlindC exDHC) ∧ EqE thy.equations thy.sig (exRecords exDHT) (exRecords exDHC) ∧ EqE thy.equations thy.sig (exACResp exDHT) (exACResp exDHC) := by
  have h1 := exEquiv.1.symm
  have h2 := exEquiv.2.symm
  refine ⟨?_,?_,?_⟩ <;> (repeat' first | exact h1 | exact h2 | apply EqE.refl | (apply exCong _; rotate_left 2) | apply List.Forall₂.cons | apply List.Forall₂.nil | decide +kernel)

theorem exVerification : ∀ m k, exValCheck [exV "x.1" m,exV "x.2" k] = true → EqE thy.equations thy.sig (exVerify m (exPk k) (exSign m k)) exTrue := by
  intro m k hw
  let m' : Term := .var ⟨"x.1",.msg⟩
  let k' : Term := .var ⟨"x.2",.msg⟩
  let e : Equation := ⟨exVerify m' (exPk k') (exSign m' k'),exTrue⟩
  exact EqE.ax e _ (by simp [e,m',k',exVerify,exPk,exSign,exA,exTrue,thy]) (by simp [e,m',k',exVerify,exPk,exSign,exA,exTrue,thy,Equation.wellSorted,Term.wellSorted]) (exValSound _ hw).2

theorem exProfileAtom : ∀ {tr name data f i θ}, exProfile tr name data → f.symbol.name = name → (Formula.act f i).sat thy.equations thy.sig (exTrace tr) θ → ∃ n ts, (n,ts) ∈ data ∧ θ.1 ⟨i,.temp⟩ = tp (n+1) ∧ List.Forall₂ (EqE thy.equations thy.sig) (f.args.map (Term.subst θ.1)) ts := by
  intro tr name data f i θ hp hn ha
  obtain ⟨n,ht,acts,ha,g,hg,he⟩ := (exSat tr f i θ).mp ha
  have hname : g.symbol.name = name := (congrArg FactSymbol.name he.1).symm.trans hn
  exact ⟨n,g.args,exProfileAt hp ha hg hname,ht,he.2⟩

theorem exEqRows : ∀ (a : Nat × List Term), a ∈ exEqData → ∃ x y, a.2 = [x,y] ∧ EqE thy.equations thy.sig x y := by
  intro a ha
  simp only [exEqData,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl <;> exact ⟨_,_,rfl,exVerification _ _ (by decide +kernel)⟩

theorem exAtom2 : ∀ {tr name data} {k : Bool} {a b i θ}, exProfile tr name data → (Formula.act ⟨⟨name,k,2⟩,[a,b]⟩ i).sat thy.equations thy.sig (exTrace tr) θ → ∃ n x y, (n,[x,y]) ∈ data ∧ θ.time i = (n:Rat)+1 ∧ EqE thy.equations thy.sig (a.subst θ.1) x ∧ EqE thy.equations thy.sig (b.subst θ.1) y := by
  intro tr name data k a b i θ hp h
  obtain ⟨n,ts,hr,ht,he⟩ := exProfileAtom hp rfl h
  change List.Forall₂ (EqE _ _) [a.subst θ.1,b.subst θ.1] ts at he
  cases he with
  | cons h1 htail =>
    cases htail with
    | cons h2 hnil =>
      cases hnil
      exact ⟨n,_,_,hr,Valuation.time_of_eq ht,h1,h2⟩

theorem exAtom1 : ∀ {tr name data} {k : Bool} {a i θ}, exProfile tr name data → (Formula.act ⟨⟨name,k,1⟩,[a]⟩ i).sat thy.equations thy.sig (exTrace tr) θ → ∃ n x, (n,[x]) ∈ data ∧ θ.time i = (n:Rat)+1 ∧ EqE thy.equations thy.sig (a.subst θ.1) x := by
  intro tr name data k a i θ hp h
  obtain ⟨n,ts,hr,ht,he⟩ := exProfileAtom hp rfl h
  change List.Forall₂ (EqE _ _) [a.subst θ.1] ts at he
  cases he with
  | cons h1 ht' =>
    cases ht'
    exact ⟨n,_,hr,Valuation.time_of_eq ht,h1⟩

theorem exAtom0 : ∀ {tr name data} {k : Bool} {i θ}, exProfile tr name data → (Formula.act ⟨⟨name,k,0⟩,[]⟩ i).sat thy.equations thy.sig (exTrace tr) θ → ∃ n, (n,[]) ∈ data ∧ θ.time i = (n:Rat)+1 := by
  intro tr name data k i θ hp h
  obtain ⟨n,ts,hr,ht,he⟩ := exProfileAtom hp rfl h
  change List.Forall₂ (EqE _ _) [] ts at he
  cases he
  exact ⟨n,hr,Valuation.time_of_eq ht⟩

theorem exModelSound : exEvalModel.Satisfies thy.equations := by
  intro e he ρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  repeat' rcases he with he | he
  all_goals (try subst e); funext n
  all_goals first
    | rfl
    | exact Bool.xor_comm _ _
    | exact Bool.xor_assoc _ _ _
    | exact Bool.xor_false _
    | exact Bool.xor_self _
    | (change (if (2*n) % 2 = 0 then ρ ⟨"x.1",.msg⟩ ((2*n)/2) else ρ ⟨"x.2",.msg⟩ ((2*n)/2)) = _; rw [if_pos (by omega), show (2*n)/2 = n by omega]; rfl)
    | (change (if (2*n+1) % 2 = 0 then ρ ⟨"x.1",.msg⟩ ((2*n+1)/2) else ρ ⟨"x.2",.msg⟩ ((2*n+1)/2)) = _; rw [if_neg (by omega), show (2*n+1)/2 = n by omega]; rfl)

theorem exDataChecks : (∀ a ∈ exOnceData, ∀ b ∈ exOnceData, a.2.map exCode = b.2.map exCode → a.1 = b.1) ∧ (∀ a ∈ exRoleData, ∀ b ∈ exRoleData, exCode (a.2[0]?.getD exTrue) = exCode (b.2[0]?.getD exTrue) → a.2 = b.2) ∧ (∀ a ∈ exRoleData, ∀ b ∈ exRoleData, exCode (a.2[1]?.getD exTrue) = exCode (b.2[1]?.getD exTrue) → a.2 = b.2) ∧ (∀ a ∈ exNeqData, exCode (a.2[0]?.getD exTrue) ≠ exCode (a.2[1]?.getD exTrue)) ∧ exCode (exP "OnlinePIN") ≠ exCode (exP "NoCVM") := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem exLegals1 : ∀ c ∈ exPlan1, exLegal c := by
  intro c hc
  simp only [exPlan1,List.mem_cons,List.not_mem_nil,or_false] at hc
  repeat' rcases hc with hc | hc
  all_goals try subst c
  all_goals first
    | exact True.intro
    | (apply exPassLegal <;> first | exact exMessagesEq.1 | exact exMessagesEq.2.1 | apply EqE.refl | decide +kernel)
    | (apply exRuleLegal _ _ _ (by decide +kernel); first
      | exact Theory.md_mem_allRules (MD.pub_mem _)
      | exact Theory.md_mem_allRules (MD.out_mem _)
      | exact Theory.md_mem_allRules (MD.fn_mem (by simp [thy]))
      | (apply Theory.mem_allRules_of_mem; simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff]; repeat' first | exact Or.inl True.intro | exact Or.inl rfl | exact True.intro | apply Or.inr | rfl))

theorem exLegals2 : ∀ c ∈ exPlan2, exLegal c := by
  intro c hc
  simp only [exPlan2,List.mem_cons,List.not_mem_nil,or_false] at hc
  repeat' rcases hc with hc | hc
  all_goals try subst c
  all_goals first
    | exact True.intro
    | (apply exPassLegal <;> first | exact exMessagesEq.2.2 | apply EqE.refl | decide +kernel)
    | (apply exRuleLegal _ _ _ (by decide +kernel); first
      | exact Theory.md_mem_allRules (MD.pub_mem _)
      | exact Theory.md_mem_allRules (MD.out_mem _)
      | exact Theory.md_mem_allRules (MD.fn_mem (by simp [thy]))
      | (apply Theory.mem_allRules_of_mem; simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff]; repeat' first | exact Or.inl True.intro | exact Or.inl rfl | exact True.intro | apply Or.inr | rfl))

def exTime (q : Rat) : Dom thy.sig .temp := ⟨tp q,⟨q,rfl⟩,by simp [tp]⟩
def exTail := exB exAIP (exB (exP "NoCVM") (exB exX (exB (exF "atc") (exB exAC (exB (exP "IAD") (exP "C8"))))))
noncomputable def exMessage (t : Term) (hs : t.sort ≼ .msg) (hg : t.isGround) (hw : msCWs t = true) : Dom thy.sig .msg :=
  ⟨t,⟨hs,hg⟩,(msWs_iff _).mp ((msCWs_eq t) ▸ hw)⟩

theorem exCodeCong : ∀ {x y}, EqE thy.equations thy.sig x y → exCode x = exCode y := by
  intro x y h
  exact congrArg (fun v : Nat → Bool => (List.range 80).map v) (Model.eval_sound exModelSound (fun _ _ => false) h)

theorem exActualTrace : thy.Traces (exTrace exTr) := by
  have hnil : exRunM 0 [] [] := ⟨[],[],rfl,rfl,Run.nil⟩
  have hc : exCheck 0 exPlan := exCheckAppend _ _ _ exReady1 exReady2
  have hl : ∀ c ∈ exPlan, exLegal c := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact exLegals1 c h
    · exact exLegals2 c h
  have hn : (exFreshes exPlan ++ []).Nodup := by decide +kernel
  exact exRunTrace (exPlay exPlan hnil hc hl hn)

theorem exSingletonAction : ∀ {name n i j θ}, exProfile exTr name [exAt n []] → (Formula.act ⟨⟨name,false,0⟩,[]⟩ i).sat thy.equations thy.sig (exTrace exTr) θ → (Formula.act ⟨⟨name,false,0⟩,[]⟩ j).sat thy.equations thy.sig (exTrace exTr) θ → θ.time i = θ.time j := by
  intro name n i j θ hp h h'
  obtain ⟨k,hk,ht⟩ := exAtom0 hp h
  obtain ⟨k',hk',ht'⟩ := exAtom0 hp h'
  simp [exAt] at hk hk'
  subst k k'
  exact ht.trans ht'.symm

theorem exRoleImp : ∀ (a b c d : Term) i j θ, (Formula.act ⟨⟨"Role",false,2⟩,[a,b]⟩ i).sat thy.equations thy.sig (exTrace exTr) θ → (Formula.act ⟨⟨"Role",false,2⟩,[c,d]⟩ j).sat thy.equations thy.sig (exTrace exTr) θ → (a = c → EqE thy.equations thy.sig (b.subst θ.1) (d.subst θ.1)) ∧ (b = d → EqE thy.equations thy.sig (a.subst θ.1) (c.subst θ.1)) := by
  intro a b c d i j θ h h'
  obtain ⟨n,x,y,hn,_,hx,hy⟩ := exAtom2 exProfiles.2.1 h
  obtain ⟨m,x',y',hm,_,hx',hy'⟩ := exAtom2 exProfiles.2.1 h'
  constructor
  · rintro rfl
    have hr := exDataChecks.2.1 (n,[x,y]) hn (m,[x',y']) hm (exCodeCong (hx.symm.trans hx'))
    obtain ⟨rfl,rfl⟩ : x = x' ∧ y = y' := by simpa using hr
    exact hy.trans hy'.symm
  · rintro rfl
    have hr := exDataChecks.2.2.1 (n,[x,y]) hn (m,[x',y']) hm (exCodeCong (hy.symm.trans hy'))
    obtain ⟨rfl,rfl⟩ : x = x' ∧ y = y' := by simpa using hr
    exact hx.trans hx'.symm

theorem exAdmissible : thy.Admissible (exTrace exTr) := by
  obtain ⟨po,pr,pe,pn,pv,pc,ps,px,poc,pot⟩ := exProfiles
  intro ρ hρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hρ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro θ a b i h
    obtain ⟨n,x,y,hm,_,hx,hy⟩ := exAtom2 pe h
    obtain ⟨u,v,hu,he⟩ := exEqRows (n,[x,y]) hm
    obtain ⟨rfl,rfl⟩ : x = u ∧ y = v := by simpa using hu
    exact hx.trans (he.trans hy.symm)
  · intro θ a i h
    obtain ⟨n,x,y,hm,_,hx,hy⟩ := exAtom2 pn h
    exact exDataChecks.2.2.2.1 (n,[x,y]) hm (exCodeCong (hx.symm.trans hy))
  · intro θ a i j h
    obtain ⟨n,x,hn,ht,hx⟩ := exAtom1 po h.1
    obtain ⟨m,y,hm,ht',hy⟩ := exAtom1 po h.2
    have he : n = m := exDataChecks.1 (n,[x]) hn (m,[y]) hm (by simp [exCodeCong (hx.symm.trans hy)])
    subst m
    exact ht.trans ht'.symm
  · intro θ a r1 r2 i j h
    exact (exRoleImp _ _ _ _ _ _ _ h.1 h.2).1 rfl
  · intro θ c i h
    obtain ⟨n,x,hn,_,hx⟩ := exAtom1 pv h
    simp [exAt] at hn
    obtain ⟨_,rfl⟩ := hn
    exact Or.inl (Or.inl hx)
  · intro θ p i j h
    obtain ⟨n,x,y,hn,_,hx,hy⟩ := exAtom2 ps h.1
    simp [exAt] at hn
    obtain ⟨_,_,rfl⟩ := hn
    exact exDataChecks.2.2.2.2 (exCodeCong hy)
  · intro θ c d i h
    obtain ⟨n,x,y,hn,_,hx,hy⟩ := exAtom2 pc h
    simp [exAt] at hn
    obtain ⟨_,rfl,_⟩ := hn
    exact Or.inl hx

theorem exOccurs : ∀ {n : Nat} {acts : FactMultiset} {f i θ}, exTr[n]? = some acts → f.subst θ.1 ∈ acts → θ.1 ⟨i,.temp⟩ = tp (n+1) → (Formula.act f i).sat thy.equations thy.sig (exTrace exTr) θ := by
  intro n acts f i θ ha hf ht
  apply (exSat _ _ _ _).mpr
  exact ⟨n,ht,acts,ha,_,hf,Fact.EqE.refl _ _ _⟩

def iaActionRules (nm : String) : List Rule :=
  if nm = "TerminalAccepts" then [rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8]
  else if nm = "IssuerDeclines" then [rule_Issuer_Receives_AC_CopyIAD_Failed, rule_Issuer_Receives_AC_NoCopyIAD_Failed]
  else if nm = "OneCard" then [rule_Card_Responds_To_GPO_C8] else []

def iaActionRuleOK (r : Rule) : Prop := ∀ f ∈ r.acts, (f.symbol.name = "TerminalAccepts" → r = rule_Terminal_Commits_ARQC_C8 ∨ r = rule_Terminal_Commits_TC_C8) ∧ (f.symbol.name = "IssuerDeclines" → r = rule_Issuer_Receives_AC_CopyIAD_Failed ∨ r = rule_Issuer_Receives_AC_NoCopyIAD_Failed) ∧ (f.symbol.name = "OneCard" → r = rule_Card_Responds_To_GPO_C8)

deriving instance DecidableEq for Rule

instance iaDecActionRuleOK (r : Rule) : Decidable (iaActionRuleOK r) := by
  unfold iaActionRuleOK; infer_instance

theorem iaProtRuleOrigin : ∀ r ∈ thy.rules, iaActionRuleOK r := by
    intro r hr
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals decide +kernel

theorem iaActionRuleOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, iaActionRuleOK r := by
    intro r hr
    rcases (Set.mem_union _ _ _).1 hr with hp | hf
    · rcases Theory.mem_allRules.mp hp with hp | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩
      · exact iaProtRuleOrigin r hp
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · simp [iaActionRuleOK, MD.fn]
    · rw [Set.mem_singleton_iff] at hf
      subst r
      decide +kernel

theorem iaRunActionOrigin : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ a ∈ tr, ∀ f ∈ a, ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ) := by
    intro S tr ns run
    induction run with
    | nil => simp
    | step acts prev step hacts _ ih | fresh acts _ prev step hacts _ _ ih =>
      intro a ha f hf
      rw [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact ih a ha f hf
      · obtain ⟨r, ⟨r0, hr0, σ, hσ, rfl⟩, _, hEq, _⟩ := step
        have hm := Multiset.mem_coe.mpr hf
        rw [← hacts] at hm
        obtain ⟨p, hp, hfEq⟩ := hEq.2.2.1.mem hm
        rw [Rule.subst_acts, Multiset.mem_map] at hp
        obtain ⟨g, hg, rfl⟩ := hp
        exact ⟨r0, hr0, σ, hσ, g, hg, hfEq⟩

def iaAt {n : Nat} (tr : Trace n) (q : Rat) (f : Fact) : Prop := q ∈ tr.idx.image Nat.cast ∧ f.memE thy.equations thy.sig (tr.at q)

def iaEquals (n : String) (t u : Term) : Fact := ⟨⟨n,false,2⟩,[t,u]⟩
def iaUnary (n : String) (t : Term) : Fact := ⟨⟨n,false,1⟩,[t]⟩

theorem iaTraceActionOrigin : ∀ {n : Nat} {tr : Trace n} {q : Rat} {f : Fact}, thy.Traces tr → iaAt tr q f → ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ) := by
    intro n tr q f htr h
    obtain ⟨S, trl, ns, hr, hs⟩ := (Theory.traces_iff_run thy tr).mp htr
    obtain ⟨_, f', ⟨i, hi, hq, hmem⟩, he⟩ := h
    have hLen : trl.length = n := by simpa using (congrArg List.length hs).symm
    have hi' : i < trl.length := by omega
    have halign : tr.toList[i]? = (trl.map actSet)[i]? := congrArg (fun ys => ys[i]?) hs
    rw [List.getElem?_eq_getElem (by simpa using hi), Vector.getElem_toList, List.getElem?_eq_getElem (by simpa using hi'), List.getElem_map] at halign
    have hmem' : f' ∈ trl[i] := by rw [Option.some.inj halign] at hmem; exact Multiset.mem_coe.mp hmem
    obtain ⟨r, hr', σ, hσ, g, hg, he'⟩ := iaRunActionOrigin hr _ (List.getElem_mem hi') f' hmem'
    exact ⟨r, hr', σ, hσ, g, hg, he.trans he'⟩

def iaTxn (pan aip cvm x atc ac iad aid : Term) : Term := exB pan (exB aip (exB cvm (exB x (exB atc (exB ac (exB iad aid))))))
def iaVar (s : String) (k : TSort := .msg) : Term := .var ⟨s,k⟩
def iaTerm (σ : Subst) : Term := iaTxn (σ ⟨"PAN", .fresh⟩) exAIP (exP "NoCVM") (exB (σ ⟨"amount", .pub⟩) (exB (exP "Switzerland") (exB (exP "TVR") (exB (exP "CHF") (exB (exP "YYMMDD") (exB (exP "Purchase") (exB (σ ⟨"UN", .msg⟩) (exB (σ ⟨"CVMR", .msg⟩) (σ ⟨"TRMD", .msg⟩))))))))) (σ ⟨"ATC", .msg⟩) (σ ⟨"AC", .msg⟩) (σ ⟨"IAD_terminal", .msg⟩) (exP "C8")
def iaCopyTerm (σ : Subst) : Term := iaTxn (σ ⟨"PAN", .fresh⟩) (exB (σ ⟨"futherData", .msg⟩) (exP "CopyIAD")) (σ ⟨"CVM", .msg⟩) (σ ⟨"X", .msg⟩) (σ ⟨"ATC", .msg⟩) (σ ⟨"AC", .msg⟩) (exB (σ ⟨"IAD", .msg⟩) (σ ⟨"IAD_MAC", .msg⟩)) (σ ⟨"AID", .msg⟩)
def iaNoCopyTerm (σ : Subst) : Term := iaTxn (σ ⟨"PAN", .fresh⟩) (σ ⟨"AIP", .msg⟩) (σ ⟨"CVM", .msg⟩) (σ ⟨"X", .msg⟩) (σ ⟨"ATC", .msg⟩) (σ ⟨"AC", .msg⟩) (σ ⟨"IAD", .msg⟩) (σ ⟨"AID", .msg⟩)
def iaMac (σ : Subst) : Term := exMac (exA "f" [σ ⟨"MK", .fresh⟩, σ ⟨"ATC", .msg⟩]) (exB (σ ⟨"X", .msg⟩) (exB (σ ⟨"AIP", .msg⟩) (exB (σ ⟨"ATC", .msg⟩) (exP "0000"))))

theorem iaModelPairArgs : ∀ {x y u v : Term}, exEvalModel.eval (fun _ _ => false) (exB x y) = exEvalModel.eval (fun _ _ => false) (exB u v) → exEvalModel.eval (fun _ _ => false) x = exEvalModel.eval (fun _ _ => false) u ∧ exEvalModel.eval (fun _ _ => false) y = exEvalModel.eval (fun _ _ => false) v := by
    intro x y u v h
    constructor <;> funext n
    · have hh := congrFun h (n*2)
      have h1 : (n*2) % 2 = 0 := by omega
      have h2 : (n*2) / 2 = n := by omega
      simpa [exB, msPair, exEvalModel, h1, h2] using hh
    · have hh := congrFun h (n*2+1)
      have h1 : (n*2+1) % 2 = 1 := by omega
      have h2 : (n*2+1) / 2 = n := by omega
      simpa [exB, msPair, exEvalModel, h1, h2] using hh

theorem iaShapesSeparate : ∀ σ τ : Subst, ¬ EqE thy.equations thy.sig (iaTerm σ) (iaCopyTerm τ) := by
    intro σ τ h
    have hm := Model.eval_sound exModelSound (fun _ _ => false) h
    change exEvalModel.eval _ (exB _ (exB exAIP _)) = exEvalModel.eval _ (exB _ (exB (exB _ (exP "CopyIAD")) _)) at hm
    have h1 := (iaModelPairArgs hm).2
    have h2 := (iaModelPairArgs h1).1
    change exEvalModel.eval _ (exB (exP "LocalAuth") (exP "NoCopyIAD")) = exEvalModel.eval _ (exB _ (exP "CopyIAD")) at h2
    have hh := (iaModelPairArgs h2).2
    have hh' := congrFun hh 11
    change false = true at hh'
    contradiction

theorem iaAtCong : ∀ {n : Nat} {tr : Trace n} {q : Rat} {f g : Fact}, Fact.EqE thy.equations thy.sig f g → iaAt tr q g → iaAt tr q f := by
    intro n tr q f g e h
    obtain ⟨hidx,p,hp,hgp⟩ := h
    exact ⟨hidx,p,hp,e.trans hgp⟩

theorem iaAcceptTerm : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ σ : Subst, σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm σ) := by
    intro n tr q t htr h
    obtain ⟨r, hr, σ, hσ, g, hg, he⟩ := iaTraceActionOrigin htr h
    have hname : g.symbol.name = "TerminalAccepts" := (congrArg FactSymbol.name he.1).symm
    rcases (iaActionRuleOrigin r hr g hg).1 hname with rfl | rfl
    all_goals
      refine ⟨σ, hσ, ?_⟩
      simp only [rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
      repeat' rcases hg with hg | hg
    all_goals try simp at hname
    all_goals exact (Forall2.cons_iff _).mp he.2 |>.1

theorem iaRunActionRow : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ a ∈ tr, ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ FactMultiset.EqE thy.equations thy.sig (↑a) (r.subst σ).acts := by
    intro S tr ns run
    induction run with
    | nil => simp
    | step acts prev step hacts _ ih | fresh acts _ prev step hacts _ _ ih =>
      intro a ha
      rw [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact ih a ha
      · obtain ⟨r, ⟨r0, hr0, σ, hσ, rfl⟩, _, hEq, _⟩ := step
        exact ⟨r0, hr0, σ, hσ, hacts ▸ hEq.2.2.1⟩

theorem iaTraceActionRow : ∀ {n : Nat} {tr : Trace n} {q : Rat} {f : Fact}, thy.Traces tr → iaAt tr q f → ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ)) ∧ ∀ g ∈ r.acts, iaAt tr q (g.subst σ) := by
    intro n tr q f htr h
    obtain ⟨S, trl, ns, hr, hs⟩ := (Theory.traces_iff_run thy tr).mp htr
    obtain ⟨hidx, f', ⟨i, hi, hq, hmem⟩, he⟩ := h
    have hLen : trl.length = n := by simpa using (congrArg List.length hs).symm
    have hi' : i < trl.length := by omega
    have halign : tr.toList[i]? = (trl.map actSet)[i]? := congrArg (fun ys => ys[i]?) hs
    rw [List.getElem?_eq_getElem (by simpa using hi), Vector.getElem_toList, List.getElem?_eq_getElem (by simpa using hi'), List.getElem_map] at halign
    have halign' := Option.some.inj halign
    have hmem' : f' ∈ (trl[i] : Multiset Fact) := by rw [halign'] at hmem; exact hmem
    obtain ⟨r, hr', σ, hσ, he'⟩ := iaRunActionRow hr _ (List.getElem_mem hi')
    refine ⟨r, hr', σ, hσ, ?_, ?_⟩
    · obtain ⟨p, hp, hep⟩ := he'.mem hmem'
      rw [Rule.subst_acts, Multiset.mem_map] at hp
      obtain ⟨g, hg, rfl⟩ := hp
      exact ⟨g, hg, he.trans hep⟩
    · intro g hg
      have hg' : g.subst σ ∈ (r.subst σ).acts := Multiset.mem_map_of_mem _ hg
      obtain ⟨p, hp, hpEq⟩ := he'.symm.mem hg'
      refine ⟨hidx, p, ⟨i, hi, hq, ?_⟩, hpEq⟩
      rw [halign']; exact hp

theorem iaDeclineTerm : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "IssuerDeclines" t) → (∃ σ : Subst, σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaCopyTerm σ)) ∨ (∃ σ : Subst, σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyTerm σ) ∧ iaAt tr q (iaEquals "NEq" (iaMac σ) (σ ⟨"AC", .msg⟩))) := by
    intro n tr q t htr h
    obtain ⟨r, hr, σ, hσ, ⟨g, hg, he⟩, hrow⟩ := iaTraceActionRow htr h
    have hname : g.symbol.name = "IssuerDeclines" := (congrArg FactSymbol.name he.1).symm
    rcases (iaActionRuleOrigin r hr g hg).2.1 hname with rfl | rfl
    · left
      refine ⟨σ, hσ, ?_⟩
      simp only [rule_Issuer_Receives_AC_CopyIAD_Failed, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp at hname
      · exact (Forall2.cons_iff _).mp he.2 |>.1
    · right
      refine ⟨σ, hσ, ?_, ?_⟩
      · simp only [rule_Issuer_Receives_AC_NoCopyIAD_Failed, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · simp at hname
        · exact (Forall2.cons_iff _).mp he.2 |>.1
        · simp at hname
      · exact hrow _ (Multiset.mem_coe.mpr List.mem_cons_self)

theorem iaNeqSound : ∀ {n : Nat} {tr : Trace n} {q : Rat} {a b : Term}, thy.Admissible tr → (a.sort ≼ .msg) → a.isGround → a.wellSorted thy.sig → iaAt tr q (iaEquals "NEq" a b) → ¬ EqE thy.equations thy.sig a b := by
    intro n tr q a b had hs hg hw hat he
    have hh := had restriction_not_equal (by simp [thy])
    let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
    let u : Dom thy.sig .msg := ⟨a, ⟨hs,hg⟩, hw⟩
    let θ' := (θ.upd ⟨"a",.msg⟩ u).upd ⟨"i",.temp⟩ (exTime q)
    have hh' := hh θ u (exTime q)
    apply hh'
    have ht : θ'.time "i" = q := θ'.time_of_eq (by rfl)
    change iaAt tr (θ'.time "i") (iaEquals "NEq" (θ'.1 ⟨"a",.msg⟩) (θ'.1 ⟨"a",.msg⟩))
    rw [ht]
    change iaAt tr q (iaEquals "NEq" a a)
    exact iaAtCong (g := iaEquals "NEq" a b) ⟨rfl, .cons (.refl _) (.cons he .nil)⟩ hat

theorem iaMacSorted : ∀ σ : Subst, σ.valuation thy.sig → (iaMac σ).isGround ∧ (iaMac σ).wellSorted thy.sig := by
    intro σ hσ
    let t := iaMac Term.var
    change (t.subst σ).isGround ∧ (t.subst σ).wellSorted thy.sig
    exact ⟨Term.ground_subst hσ.1 t, msSorted_subst t σ thy.sig hσ.2 (by simp [t, iaMac, exMac, exA, exB, msPair, exP, Term.wellSorted, thy])⟩

theorem iaMatchedDecline : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → ∃ (σ τ : Subst), σ.valuation thy.sig ∧ τ.valuation thy.sig ∧ EqE thy.equations thy.sig (iaTerm σ) (iaNoCopyTerm τ) ∧ ¬ EqE thy.equations thy.sig (iaMac τ) (τ ⟨"AC", .msg⟩) := by
    intro n tr i j t htr ha hacc hdec
    obtain ⟨σ,hσ,hst⟩ := iaAcceptTerm htr hacc
    rcases iaDeclineTerm htr hdec with ⟨τ,hτ,het⟩ | ⟨τ,hτ,het,heNeq⟩
    · exact (iaShapesSeparate σ τ (hst.symm.trans het)).elim
    · have hw := iaMacSorted τ hτ
      exact ⟨σ, τ, hσ, hτ, hst.symm.trans het, iaNeqSound ha rfl hw.1 hw.2 heNeq⟩

theorem iaAcceptHonest : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ σ : Subst, σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm σ) ∧ (∀ v ∈ ([⟨"CA", .pub⟩, ⟨"Issuer", .pub⟩, ⟨"Terminal", .pub⟩, ⟨"PAN", .fresh⟩] : List Var), iaAt tr q (iaUnary "Honest" (σ v))) := by
    intro n tr q t htr h
    obtain ⟨r, hr, σ, hσ, ⟨g, hg, he⟩, hrow⟩ := iaTraceActionRow htr h
    have hname : g.symbol.name = "TerminalAccepts" := (congrArg FactSymbol.name he.1).symm
    rcases (iaActionRuleOrigin r hr g hg).1 hname with rfl | rfl
    all_goals
      refine ⟨σ, hσ, ?_, ?_⟩
      · simp only [rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
        repeat' rcases hg with hg | hg
        all_goals try simp at hname
        all_goals exact (Forall2.cons_iff _).mp he.2 |>.1
      · intro v hv
        apply hrow (iaUnary "Honest" (Term.var v))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> decide +kernel

def iaOneCardFact : Fact := ⟨⟨"OneCard", false, 0⟩, []⟩
def iaOneCard {n : Nat} (tr : Trace n) : Prop := ∀ p q : Rat, iaAt tr p iaOneCardFact → iaAt tr q iaOneCardFact → p = q

def iaAgreement : Prop :=
  ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term}, thy.Traces tr → thy.Admissible tr → iaOneCard tr →
  iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) →
  ∃ (A : Dom thy.sig .msg) (q : Rat), iaAt tr i (iaUnary "Honest" A.1) ∧ iaAt tr q (iaUnary "Compromise" A.1)

theorem iaAgreementSufficient : iaAgreement → thy.AllTraces lemma_issuer_accepts_minimal := by
    classical
    intro hAgr n tr htr had θ t i h
    let η := (θ.upd ⟨"t",.msg⟩ t).upd ⟨"i",.temp⟩ i
    have hUnique : iaOneCard tr := by
      intro p q hp hq
      let η' := (η.upd ⟨"a",.temp⟩ (exTime p)).upd ⟨"b",.temp⟩ (exTime q)
      have hp' : η'.time "a" = p := η'.time_of_eq rfl
      have hq' : η'.time "b" = q := η'.time_of_eq rfl
      have hh := h.1 (exTime p) (exTime q)
      change (iaAt tr (η'.time "a") iaOneCardFact ∧ iaAt tr (η'.time "b") iaOneCardFact) → η'.time "a" = η'.time "b" at hh
      rw [hp',hq'] at hh
      exact hh ⟨hp,hq⟩
    have hAccept : iaAt tr (η.time "i") (iaUnary "TerminalAccepts" t.1) := h.2
    change (¬ ∃ u : Dom thy.sig .temp, iaAt tr ((η.upd ⟨"j",.temp⟩ u).time "j") (iaUnary "IssuerDeclines" t.1)) ∨
      ∃ a : Dom thy.sig .msg, ∃ k : Dom thy.sig .temp,
        let η' := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ k
        iaAt tr (η'.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr (η'.time "k") (iaUnary "Compromise" a.1)
    by_cases hn : ∃ u : Dom thy.sig .temp, iaAt tr ((η.upd ⟨"j",.temp⟩ u).time "j") (iaUnary "IssuerDeclines" t.1)
    · obtain ⟨u, hu⟩ := hn
      obtain ⟨a,q, hh,hc⟩ := hAgr htr had hUnique hAccept hu
      right
      refine ⟨a,exTime q, ?_⟩
      let η' := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ (exTime q)
      have ht : η'.time "i" = η.time "i" := η'.time_of_eq (η.temp_eq "i")
      have hk : η'.time "k" = q := η'.time_of_eq rfl
      change iaAt tr (η'.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr (η'.time "k") (iaUnary "Compromise" a.1)
      rw [ht,hk]
      exact ⟨hh,hc⟩
    · exact .inl hn

def iaIDs : List Var := [⟨"CA", .pub⟩, ⟨"Issuer", .pub⟩, ⟨"Terminal", .pub⟩, ⟨"PAN", .fresh⟩]

def iaMACAuthenticity : Prop :=
  ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term} {σ τ : Subst},
    thy.Traces tr → thy.Admissible tr → iaOneCard tr →
    σ.valuation thy.sig → τ.valuation thy.sig →
    iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) →
    EqE thy.equations thy.sig t (iaTerm σ) → EqE thy.equations thy.sig t (iaNoCopyTerm τ) →
    (∀ v ∈ iaIDs, iaAt tr i (iaUnary "Honest" (σ v))) →
    (∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (σ v))) →
    iaAt tr j (iaEquals "NEq" (iaMac τ) (τ ⟨"AC", .msg⟩)) →
    EqE thy.equations thy.sig (iaMac τ) (τ ⟨"AC", .msg⟩)

theorem iaFromMACAuthenticity : iaMACAuthenticity → thy.AllTraces lemma_issuer_accepts_minimal := by
    classical
    intro hm
    apply iaAgreementSufficient
    intro n tr i j t htr had hone ha hd
    obtain ⟨σ, hs, heσ, hi⟩ := iaAcceptHonest htr ha
    by_cases hc : ∃ v ∈ iaIDs, ∃ q : Rat, iaAt tr q (iaUnary "Compromise" (σ v))
    · obtain ⟨v, hv, q, hcv⟩ := hc
      have hvmsg : v.sort ≼ .msg := by
        simp only [iaIDs, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> decide
      let u : Dom thy.sig .msg := ⟨σ v, ⟨msSort_subst (Term.var v) σ thy.sig hs.2 hvmsg, hs.1 v⟩, (hs.2 v).1⟩
      exact ⟨u, q, hi v hv, hcv⟩
    · exfalso
      have hc' : ∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (σ v)) := by
        intro v hv q h
        exact hc ⟨v, hv, q, h⟩
      rcases iaDeclineTerm htr hd with ⟨τ, ht, heτ⟩ | ⟨τ, ht, heτ, hneq⟩
      · exact iaShapesSeparate σ τ (heσ.symm.trans heτ)
      · have hw := iaMacSorted τ ht
        exact iaNeqSound had rfl hw.1 hw.2 hneq (hm htr had hone hs ht ha hd heσ heτ hi hc' hneq)

theorem iaRunRowPremises : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ (k : Nat) a, tr[k]? = some a → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term), pre = tr.take k ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ FactMultiset.EqE thy.equations thy.sig (↑a) (r.subst σ).acts ∧ ∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro S tr ns h
    induction h with
    | nil => simp
    | @step S tr ns ρ U acts hrun hst hacts hnf ih | @fresh S tr ns ρ U acts z hrun hst hacts hfx hns ih =>
      intro k a hk
      by_cases hk' : k < tr.length
      · rw [List.getElem?_append_left hk'] at hk
        obtain ⟨P, pre, ns', hpre, hP, hr⟩ := ih k a hk
        refine ⟨P, pre, ns', ?_, hP, hr⟩
        rw [hpre, List.take_append_of_le_length (Nat.le_of_lt hk')]
      · have hl := (List.getElem?_eq_some_iff.1 hk).choose
        simp only [List.length_append, List.length_singleton] at hl
        have hkk : k = tr.length := by omega
        subst k
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hk
        have hEqA : acts = a := Option.some.inj hk
        subst a
        have hused : ∀ p ∈ ρ.prems, p ∈ S := fun _ hp => hst.mem_prem hp
        obtain ⟨r, ⟨r₀, hr₀, σ, hσ, rfl⟩, _, hEq, _⟩ := hst
        refine ⟨S, tr, ns, by simp, hrun, r₀, hr₀, σ, hσ, hacts ▸ hEq.2.2.1, ?_⟩
        intro p hp
        have hm : p.subst σ ∈ (r₀.subst σ).prems := Multiset.mem_map_of_mem _ hp
        obtain ⟨u, hu, he⟩ := hEq.2.1.symm.mem hm
        exact ⟨u, hused u hu, he⟩

theorem iaTraceActPremises : ∀ {n : Nat} {tr : Trace n} {q : Rat} {f : Fact}, thy.Traces tr → iaAt tr q f → ∃ (i : Nat) (P : List Fact) (pre : List (List Fact)) (ns : List Term), q = (i : Rat) + 1 ∧ tr.toList.take i = pre.map actSet ∧ Run thy.equations thy.sig thy.protocol P pre ns ∧ ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ)) ∧ (∀ g ∈ r.acts, iaAt tr q (g.subst σ)) ∧ (∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u) := by
    intro n tr q f htr h
    obtain ⟨S, trl, ns, hr, hs⟩ := (Theory.traces_iff_run thy tr).mp htr
    obtain ⟨hidx, f', ⟨i, hi, hq, hmem⟩, he⟩ := h
    have hLen : trl.length = n := by simpa using (congrArg List.length hs).symm
    have hi' : i < trl.length := by omega
    have halign : tr.toList[i]? = (trl.map actSet)[i]? := congrArg (fun ys => ys[i]?) hs
    rw [List.getElem?_eq_getElem (by simpa using hi), Vector.getElem_toList, List.getElem?_eq_getElem (by simpa using hi'), List.getElem_map] at halign
    have halign' := Option.some.inj halign
    have hmem' : f' ∈ (trl[i] : Multiset Fact) := by rw [halign'] at hmem; exact hmem
    obtain ⟨P, pre, ns', hpre, hrun, r, hr', σ, hσ, he', hpm⟩ := iaRunRowPremises hr i trl[i] (List.getElem?_eq_getElem hi')
    refine ⟨i, P, pre, ns', hq, ?_, hrun, r, hr', σ, hσ, ?_, ?_, hpm⟩
    · rw [hs, hpre, List.map_take]
    · obtain ⟨p, hp, hep⟩ := he'.mem hmem'
      rw [Rule.subst_acts, Multiset.mem_map] at hp
      obtain ⟨g, hg, rfl⟩ := hp
      exact ⟨g, hg, he.trans hep⟩
    · intro g hg
      have hg' : g.subst σ ∈ (r.subst σ).acts := Multiset.mem_map_of_mem _ hg
      obtain ⟨p, hp, hpEq⟩ := he'.symm.mem hg'
      refine ⟨hidx, p, ⟨i, hi, hq, ?_⟩, hpEq⟩
      rw [halign']; exact hp

def iaConstModel (c : Const → Nat → Bool) : Model := { exEvalModel with const := c }

theorem iaConstSound : ∀ c : Const → Nat → Bool, (iaConstModel c).Satisfies thy.equations := by
    intro c e he ρ
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    repeat' rcases he with he | he
    all_goals (try subst e); funext n
    all_goals first
      | rfl
      | exact Bool.xor_comm _ _
      | exact Bool.xor_assoc _ _ _
      | exact Bool.xor_false _
      | exact Bool.xor_self _
      | (change (if (2*n) % 2 = 0 then ρ ⟨"x.1",.msg⟩ ((2*n)/2) else ρ ⟨"x.2",.msg⟩ ((2*n)/2)) = _; rw [if_pos (by omega), show (2*n)/2 = n by omega]; rfl)
      | (change (if (2*n+1) % 2 = 0 then ρ ⟨"x.1",.msg⟩ ((2*n+1)/2) else ρ ⟨"x.2",.msg⟩ ((2*n+1)/2)) = _; rw [if_neg (by omega), show (2*n+1)/2 = n by omega]; rfl)

theorem iaConstInject : ∀ {a b : Const}, EqE thy.equations thy.sig (Term.const a) (Term.const b) → a = b := by
    intro a b h
    let c : Const → Nat → Bool := fun d _ => decide (d = a)
    have h' := congrFun (Model.eval_sound (iaConstSound c) (fun _ _ => false) h) 0
    change decide (a = a) = decide (b = a) at h'
    simpa [eq_comm] using h'.symm

def iaPack : Nat → Nat → Nat
  | 0, n => 2*n + 1
  | a+1, n => 2 * iaPack a n

abbrev iaBits := Bool × Bool × Bool × Bool
abbrev iaVal := iaBits × Nat

def iaZeroBits : iaBits := (false,false,false,false)
def iaZeroVal : iaVal := (iaZeroBits,0)
def iaXor (v w : iaVal) : iaVal := ((v.1.1 ^^ w.1.1, v.1.2.1 ^^ w.1.2.1, v.1.2.2.1 ^^ w.1.2.2.1, v.1.2.2.2 ^^ w.1.2.2.2), v.2 ^^^ w.2)
def iaPerm (b c : Bool) (p : iaBits) : iaBits :=
  match b,c,p with
  | false,false,p => p
  | true,false,(x,y,z,w) => (y,x,w,z)
  | false,true,(x,y,z,w) => (z,w,x,y)
  | true,true,(x,y,z,w) => (w,z,y,x)
def iaAction (x y : iaVal) : iaVal := (iaPerm (y.2.testBit 0) (y.2.testBit 1) x.1, x.2)

def iaBitsCode (v : iaBits) : Nat := v.1.toNat + 2*v.2.1.toNat + 4*v.2.2.1.toNat + 8*v.2.2.2.toNat
def iaEncode (v : iaVal) : Nat := iaPack (iaBitsCode v.1) v.2
def iaAtom (tag payload : Nat) : iaVal := (iaZeroBits, 2^(2 + iaPack tag payload))
def iaOwn (tag : Nat) (x : iaVal) : iaVal := iaAtom tag (iaEncode x)
def iaTwo (tag : Nat) (x y : iaVal) : iaVal := iaAtom tag (iaPack (iaEncode x) (iaEncode y))

noncomputable def iaUnpack (tag : Nat) (v : iaVal) : Option (iaVal × iaVal) := by
  classical
  exact if h : ∃ p : iaVal × iaVal, iaTwo tag p.1 p.2 = v then some (Classical.choose h) else none

noncomputable def iaFn (f : FunctionSymbol) (xs : List iaVal) : iaVal := by
  classical
  exact match f.name, xs with
  | "g", [] => ((true,false,false,false),0)
  | "pair", [x,y] => iaTwo 0 x y
  | "fst", [x] => ((iaUnpack 0 x).map Prod.fst).getD iaZeroVal
  | "snd", [x] => ((iaUnpack 0 x).map Prod.snd).getD iaZeroVal
  | "senc", [x,y] => iaTwo 1 x y
  | "sdec", [x,y] => match iaUnpack 1 x with | some (p,k) => if k = y then p else iaZeroVal | none => iaZeroVal
  | "aenc", [x,y] => iaTwo 2 x y
  | "adec", [x,y] => match iaUnpack 2 x with | some (p,k) => if k = iaOwn 3 y then p else iaZeroVal | none => iaZeroVal
  | "pk", [x] => iaOwn 3 x
  | "sign", [x,y] => iaTwo 4 x y
  | "verify", [s,x,p] => match iaUnpack 4 s with | some (m,k) => if m = x ∧ iaOwn 3 k = p then iaAtom 5 0 else iaZeroVal | none => iaZeroVal
  | "true", [] => iaAtom 5 0
  | "MAC", [x,y] => iaTwo 6 x y
  | "KDF_SKi", [x] => iaOwn 7 x
  | "h", [x] => iaOwn 8 x
  | "KDF_SKc", [x] => iaOwn 9 x
  | "f", [x,y] => iaTwo 10 x y
  | "xor", [x,y] | "mult", [x,y] => iaXor x y
  | "inv", [x] => x
  | "exp", [x,y] => iaAction x y
  | _,_ => iaZeroVal

noncomputable def iaDhModel (c : Const → iaVal) : Model := ⟨iaVal,c,iaFn⟩

theorem iaDHAssoc : ∀ x y z, iaAction (iaAction x y) z = iaAction x (iaXor y z) := by
    rintro ⟨⟨a,b,c,d⟩,x⟩ ⟨e,y⟩ ⟨f,z⟩
    simp only [iaAction, iaXor, Nat.testBit_xor]
    cases y.testBit 0 <;> cases y.testBit 1 <;> cases z.testBit 0 <;> cases z.testBit 1 <;> rfl

theorem iaPackInject : ∀ {a x b y : Nat}, iaPack a x = iaPack b y → a = b ∧ x = y := by
    intro a x b y h
    induction a generalizing b with
    | zero =>
        cases b with
        | zero => simp [iaPack] at h ⊢; omega
        | succ b => simp only [iaPack] at h; omega
    | succ a ih =>
        cases b with
        | zero => simp only [iaPack] at h; omega
        | succ b =>
            have h' : iaPack a x = iaPack b y := by simp only [iaPack] at h; omega
            obtain ⟨hab,hxy⟩ := ih h'
            exact ⟨congrArg Nat.succ hab,hxy⟩

theorem iaXorLaws : (∀ x y, iaXor x y = iaXor y x) ∧ (∀ x y z, iaXor (iaXor x y) z = iaXor x (iaXor y z)) ∧ (∀ x, iaXor x iaZeroVal = x) ∧ (∀ x, iaXor x x = iaZeroVal) := by
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨⟨a,b,c,d⟩,x⟩ ⟨⟨e,f,g,h⟩,y⟩
      simp only [iaXor, Prod.mk.injEq]; exact ⟨⟨Bool.xor_comm _ _, Bool.xor_comm _ _, Bool.xor_comm _ _, Bool.xor_comm _ _⟩, Nat.xor_comm _ _⟩
    · rintro ⟨⟨a,b,c,d⟩,x⟩ ⟨⟨e,f,g,h⟩,y⟩ ⟨⟨i,j,k,l⟩,z⟩
      simp only [iaXor, Prod.mk.injEq, Bool.xor_assoc, Nat.xor_assoc, and_self]
    · rintro ⟨⟨a,b,c,d⟩,x⟩; simp [iaXor, iaZeroVal, iaZeroBits]
    · rintro ⟨⟨a,b,c,d⟩,x⟩; simp [iaXor, iaZeroVal, iaZeroBits]

theorem iaAtomInject : ∀ {t p u q : Nat}, iaAtom t p = iaAtom u q → t = u ∧ p = q := by
    intro t p u q h
    have hh : 2 ^ (2 + iaPack t p) = 2 ^ (2 + iaPack u q) := congrArg Prod.snd h
    have hh' := Nat.pow_right_injective (a := 2) (by decide) hh
    exact iaPackInject (Nat.add_left_cancel hh')

theorem iaBitsCodeInject : Function.Injective iaBitsCode := by
    rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ heq
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> first | rfl | contradiction

theorem iaActionUnits : (∀ x, iaAction x iaZeroVal = x) ∧ (∀ y, iaAction iaZeroVal y = iaZeroVal) := by
    constructor
    · rintro ⟨⟨p,q,r,s⟩,x⟩; rfl
    · intro y
      simp only [iaAction, iaZeroVal]
      cases y.2.testBit 0 <;> cases y.2.testBit 1 <;> rfl

theorem iaEncodeInject : Function.Injective iaEncode := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have e : iaPack (iaBitsCode x) a = iaPack (iaBitsCode y) b := h
    exact Prod.ext (iaBitsCodeInject (iaPackInject e).1) (iaPackInject e).2

theorem iaTwoInject : ∀ {t u : Nat} {x y z w : iaVal}, iaTwo t x y = iaTwo u z w → t = u ∧ x = z ∧ y = w := by
    intro t u x y z w h
    obtain ⟨ht,hp⟩ := iaAtomInject h
    obtain ⟨hx,hy⟩ := iaPackInject hp
    exact ⟨ht,iaEncodeInject hx,iaEncodeInject hy⟩

theorem iaUnpackTwo : ∀ t x y, iaUnpack t (iaTwo t x y) = some (x,y) := by
    intro t x y
    unfold iaUnpack
    have h : ∃ p : iaVal × iaVal, iaTwo t p.1 p.2 = iaTwo t x y := ⟨(x,y),rfl⟩
    rw [dif_pos h]
    have hxy := iaTwoInject (Classical.choose_spec h)
    exact congrArg some (Prod.ext hxy.2.1 hxy.2.2)

theorem iaDhSound : ∀ c : Const → iaVal, (iaDhModel c).Satisfies thy.equations := by
    intro c e he ρ
    change Var → iaVal at ρ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    repeat' rcases he with he | he
    all_goals try subst e
    all_goals simp only [Model.eval_app, List.map_cons, Model.eval_var, List.map_nil, iaDhModel, iaFn]
    all_goals first
      | exact iaXorLaws.1 _ _
      | exact iaXorLaws.2.1 _ _ _
      | exact iaXorLaws.2.2.1 _
      | exact iaXorLaws.2.2.2 _
      | exact iaDHAssoc _ _ _
      | exact iaActionUnits.1 _
      | exact iaActionUnits.2 _
      | simp [iaUnpackTwo, iaFn]

theorem iaOwnInject : ∀ {t u : Nat} {x y : iaVal}, iaOwn t x = iaOwn u y → t = u ∧ x = y := by
    intro t u x y he
    obtain ⟨h1,h2⟩ := iaAtomInject he
    exact ⟨h1,iaEncodeInject h2⟩

theorem iaUnpackSome : ∀ {t : Nat} {v x y : iaVal}, iaUnpack t v = some (x,y) → v = iaTwo t x y := by
    intro t v x y h
    unfold iaUnpack at h
    split at h
    · rename_i h'
      have he := Option.some.inj h
      simpa [he] using (Classical.choose_spec h').symm
    · contradiction

theorem iaActionStable : ∀ x y, y.2.testBit 0 = false → y.2.testBit 1 = false → iaAction x y = x := by
    intro x y hy0 hy1
    simp [iaAction, hy0, hy1, iaPerm]

theorem iaVerifyRecognized : ∀ s m p : iaVal, iaFn ⟨"verify",3⟩ [s,m,p] = iaAtom 5 0 → ∃ k : iaVal, s = iaTwo 4 m k ∧ p = iaOwn 3 k := by
    classical
    intro s m p h
    have hne : iaZeroVal ≠ iaAtom 5 0 := by
      intro e
      have eb := congrArg Prod.snd e
      exact (Nat.ne_of_gt (Nat.pow_pos (by omega : 0 < 2))) eb.symm
    change (match iaUnpack 4 s with | some (x,k) => if x = m ∧ iaOwn 3 k = p then iaAtom 5 0 else iaZeroVal | none => iaZeroVal) = iaAtom 5 0 at h
    cases hu : iaUnpack 4 s with
    | none => exact (hne (by simpa [hu] using h)).elim
    | some pr =>
      obtain ⟨x,k⟩ := pr
      by_cases he : x = m ∧ iaOwn 3 k = p
      · exact ⟨k, he.1 ▸ iaUnpackSome hu, he.2.symm⟩
      · exact (hne (by simpa [hu,he] using h)).elim

theorem iaTwoExponentTag : ∀ (a b r : iaVal), a.2.testBit 0 = true → a.2.testBit 1 = false → b.2.testBit 0 = false → b.2.testBit 1 = true → r.2.testBit 0 = false → r.2.testBit 1 = false → iaAction (iaAction (iaAction (iaFn ⟨"g",0⟩ []) a) r) b = ((false,false,false,true),0) := by
    intro a b r ha0 ha1 hb0 hb1 hr0 hr1
    rw [iaActionStable _ r hr0 hr1]
    change iaAction (iaAction ((true,false,false,false),0) a) b = _
    simp [iaAction, ha0, ha1, hb0, hb1, iaPerm]

theorem iaTagXorClosed : ∀ (x y : iaVal), x.1.2.2.2 = false → y.1.2.2.2 = false → x.2.testBit 0 = false → y.2.testBit 0 = false → x.2.testBit 1 = false → y.2.testBit 1 = false → (iaXor x y).1.2.2.2 = false ∧ (iaXor x y).2.testBit 0 = false ∧ (iaXor x y).2.testBit 1 = false := by
    intro x y hx hy hx0 hy0 hx1 hy1
    simp only [iaXor, Nat.testBit_xor, hx, hy, hx0, hy0, hx1, hy1]
    decide

theorem iaTwoExponentSeparates : ∀ (c : Const → iaVal) (a b r z : Term), let ev := (iaDhModel c).eval (fun _ => iaZeroVal); (ev a).2.testBit 0 = true → (ev a).2.testBit 1 = false → (ev b).2.testBit 0 = false → (ev b).2.testBit 1 = true → (ev r).2.testBit 0 = false → (ev r).2.testBit 1 = false → (ev z).1.2.2.2 = false → ¬ EqE thy.equations thy.sig (exExp (exExp (exExp exG a) r) b) z := by
    intro c a b r z ev ha0 ha1 hb0 hb1 hr0 hr1 hz he
    have hem := Model.eval_sound (iaDhSound c) (fun _ => iaZeroVal) he
    change iaAction (iaAction (iaAction (iaFn ⟨"g",0⟩ []) (ev a)) (ev r)) (ev b) = ev z at hem
    rw [iaTwoExponentTag _ _ _ ha0 ha1 hb0 hb1 hr0 hr1] at hem
    have hfalse : true = (ev z).1.2.2.2 := congrArg (fun (x : iaVal) => x.1.2.2.2) hem
    rw [hz] at hfalse
    contradiction

theorem iaEqSound : ∀ {n : Nat} {tr : Trace n} {q : Rat} {a b : Term}, thy.Admissible tr → (a.sort ≼ .msg) → a.isGround → a.wellSorted thy.sig → (b.sort ≼ .msg) → b.isGround → b.wellSorted thy.sig → iaAt tr q (iaEquals "Eq" a b) → EqE thy.equations thy.sig a b := by
    intro n tr q a b had hsa hga hwa hsb hgb hwb hat
    have hh := had restriction_equal (by simp [thy])
    let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
    let ua : Dom thy.sig .msg := ⟨a, ⟨hsa,hga⟩, hwa⟩
    let ub : Dom thy.sig .msg := ⟨b, ⟨hsb,hgb⟩, hwb⟩
    let θ' := ((θ.upd ⟨"a",.msg⟩ ua).upd ⟨"b",.msg⟩ ub).upd ⟨"i",.temp⟩ (exTime q)
    have hh' := hh θ ua ub (exTime q)
    change iaAt tr (θ'.time "i") (iaEquals "Eq" a b) → EqE thy.equations thy.sig a b at hh'
    have ht : θ'.time "i" = q := θ'.time_of_eq rfl
    rw [ht] at hh'
    exact hh' hat

theorem iaTraceVerifyRecognized : ∀ {n : Nat} {tr : Trace n} {q : Rat} {m p s : Term} (c : Const → iaVal), thy.Admissible tr → (exVerify m p s).isGround → (exVerify m p s).wellSorted thy.sig → iaAt tr q (iaEquals "Eq" (exVerify m p s) exTrue) → let ev := (iaDhModel c).eval (fun _ => iaZeroVal); ∃ k : iaVal, ev s = iaTwo 4 (ev m) k ∧ ev p = iaOwn 3 k := by
    intro n tr q m p s c ha hg hw hat
    have he := iaEqSound ha rfl hg hw rfl (by decide) (by simp [exTrue, exA, thy, Term.wellSorted]) hat
    have hv := Model.eval_sound (iaDhSound c) (fun _ => iaZeroVal) he
    exact iaVerifyRecognized _ _ _ hv

theorem iaStateOrigin : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ ∃ g ∈ r.concs, Fact.EqE thy.equations thy.sig f (g.subst σ) := by
    intro S tr ns h
    induction h with
    | nil => simp
    | step acts hp hst hacts hnf ih | fresh acts _ hp hst hacts _ _ ih =>
      intro f hf
      rcases hst.mem_succ hf with hf | hf
      · exact ih f hf
      · obtain ⟨r, ⟨r₀, hr₀, σ, hσ, rfl⟩, _, he, _⟩ := hst
        obtain ⟨u, hu, hfu⟩ := he.2.2.2.mem hf
        rw [Rule.subst_concs, Multiset.mem_map] at hu
        obtain ⟨g, hg, rfl⟩ := hu
        exact ⟨r₀, hr₀, σ, hσ, g, hg, hfu⟩

theorem iaShkProtocolRule : ∀ r ∈ thy.rules, ∀ g ∈ r.concs, g.symbol.name = "Shk" → r = rule_Create_Card_C8 := by
    intro r hr
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals decide +kernel

theorem iaShkFromCard : ∀ {S tr ns a b}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ f ∈ S, Fact.EqE thy.equations thy.sig ⟨⟨"Shk",true,2⟩,[a,b]⟩ f) → ∃ σ : Subst, σ.valuation thy.sig ∧ EqE thy.equations thy.sig a (σ ⟨"PAN",.fresh⟩) ∧ EqE thy.equations thy.sig b (σ ⟨"MK",.fresh⟩) := by
    intro S tr ns a b hrun h
    obtain ⟨f,hf,hfe⟩ := h
    obtain ⟨r,hr,σ,hσ,g,hg,hge⟩ := iaStateOrigin hrun f hf
    have hEq := hfe.trans hge
    have hn : g.symbol.name = "Shk" := (congrArg FactSymbol.name hEq.1).symm
    have hr' : r = rule_Create_Card_C8 := by
      rcases (Set.mem_union _ _ _).1 hr with hp | hfresh
      · rcases Theory.mem_allRules.mp hp with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
        · exact iaShkProtocolRule r hp g hg hn
        all_goals simp [MD.out, MD.inn, MD.fresh, MD.pub, MD.fn, kFact] at hg
        all_goals subst g; simp at hn
      · rw [Set.mem_singleton_iff] at hfresh
        subst r
        simp [freshRule] at hg
        subst g
        simp [frFact] at hn
    subst r
    simp only [rule_Create_Card_C8, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
    repeat' rcases hg with hg | hg
    all_goals try simp at hn
    exact ⟨σ,hσ,(Forall2.cons_iff _).mp hEq.2 |>.1,(Forall2.cons_iff _).mp ((Forall2.cons_iff _).mp hEq.2 |>.2) |>.1⟩

theorem iaDeclineProvisioned : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "IssuerDeclines" t) → (∃ σ : Subst, σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaCopyTerm σ)) ∨ (∃ σ τ : Subst, σ.valuation thy.sig ∧ τ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyTerm σ) ∧ iaAt tr q (iaEquals "NEq" (iaMac σ) (σ ⟨"AC", .msg⟩)) ∧ EqE thy.equations thy.sig (σ ⟨"PAN", .fresh⟩) (τ ⟨"PAN", .fresh⟩) ∧ EqE thy.equations thy.sig (σ ⟨"MK", .fresh⟩) (τ ⟨"MK", .fresh⟩)) := by
    intro n tr q t htr h
    obtain ⟨i,P,pre,ns,_,_,hrun,r,hr,σ,hσ,⟨g,hg,he⟩,hrow,hprem⟩ := iaTraceActPremises htr h
    have hn : g.symbol.name = "IssuerDeclines" := (congrArg FactSymbol.name he.1).symm
    rcases (iaActionRuleOrigin r hr g hg).2.1 hn with rfl | rfl
    · left
      refine ⟨σ,hσ,?_⟩
      simp only [rule_Issuer_Receives_AC_CopyIAD_Failed, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · simp at hn
      · exact (Forall2.cons_iff _).mp he.2 |>.1
    · let f : Fact := ⟨⟨"Shk",true,2⟩,[Term.var ⟨"PAN",.fresh⟩,Term.var ⟨"MK",.fresh⟩]⟩
      have hm : f ∈ rule_Issuer_Receives_AC_NoCopyIAD_Failed.prems := by decide +kernel
      obtain ⟨τ,hτ,hpan,hmk⟩ := iaShkFromCard hrun (hprem f hm)
      right
      refine ⟨σ,τ,hσ,hτ,?_,?_,hpan,hmk⟩
      · simp only [rule_Issuer_Receives_AC_NoCopyIAD_Failed, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · simp at hn
        · exact (Forall2.cons_iff _).mp he.2 |>.1
        · simp at hn
      · exact hrow _ (Multiset.mem_coe.mpr List.mem_cons_self)

theorem iaMatchingNoCopy : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → ∃ σ τ π : Subst, σ.valuation thy.sig ∧ τ.valuation thy.sig ∧ π.valuation thy.sig ∧ EqE thy.equations thy.sig (iaTerm σ) (iaNoCopyTerm τ) ∧ EqE thy.equations thy.sig (τ ⟨"PAN",.fresh⟩) (π ⟨"PAN",.fresh⟩) ∧ EqE thy.equations thy.sig (τ ⟨"MK",.fresh⟩) (π ⟨"MK",.fresh⟩) ∧ ¬ EqE thy.equations thy.sig (iaMac τ) (τ ⟨"AC",.msg⟩) := by
    intro n tr i j t htr had ha hd
    obtain ⟨σ,hσ,hst⟩ := iaAcceptTerm htr ha
    rcases iaDeclineProvisioned htr hd with ⟨τ,hτ,het⟩ | ⟨τ,π,hτ,hπ,het,heNeq,hpan,hmk⟩
    · exact (iaShapesSeparate σ τ (hst.symm.trans het)).elim
    · have hw := iaMacSorted τ hτ
      exact ⟨σ,τ,π,hσ,hτ,hπ,hst.symm.trans het,hpan,hmk,iaNeqSound had rfl hw.1 hw.2 heNeq⟩

theorem iaTagProtectedKeyDistinct : ∀ x y : iaVal, x.1.2.2.2 = true → y.1.2.2.2 = false → iaOwn 7 x ≠ iaOwn 7 y := by
    intro x y hx hy he
    have hxy := (iaOwnInject he).2
    rw [hxy, hy] at hx
    contradiction

theorem iaTagProtectedKeyEqE : ∀ (c : Const → iaVal) (x y : Term), let ev := (iaDhModel c).eval (fun _ => iaZeroVal); (ev x).1.2.2.2 = true → (ev y).1.2.2.2 = false → ¬ EqE thy.equations thy.sig (exKI x) (exKI y) := by
    intro c x y ev hx hy he
    have hh := Model.eval_sound (iaDhSound c) (fun _ => iaZeroVal) he
    exact iaTagProtectedKeyDistinct (ev x) (ev y) hx hy hh

theorem iaPairConstPAN : ∀ {x y u v : Term}, (exB x y).wellSorted thy.sig → (exB u v).wellSorted thy.sig → EqE thy.equations thy.sig (exB x y) (exB u v) → x.isFreshName → u.isFreshName → x = u := by
    intro x y u v hx hy he hxf huf
    obtain ⟨a,rfl⟩ := msFresh_shape x hxf
    obtain ⟨b,rfl⟩ := msFresh_shape u huf
    exact congrArg Term.const (iaConstInject (msPair_inject hx hy he).1)

theorem iaFreshValShape : ∀ (σ : Subst) (v : Var), σ.valuation thy.sig → v.sort = .fresh → ∃ a, σ v = Term.const (.fresh a) := by
    intro σ v hσ hv
    have hg := hσ.1 v
    have hs := (hσ.2 v).2
    rw [hv] at hs
    cases ht : σ v with
    | const c => cases c <;> simp_all [Term.sort, Const.sort, TSort.subsort]
    | var v => simp_all
    | app f xs => simp_all [Term.sort, TSort.subsort]

theorem iaFreshValInject : ∀ {σ τ : Subst} {v w : Var}, σ.valuation thy.sig → τ.valuation thy.sig → v.sort = .fresh → w.sort = .fresh → EqE thy.equations thy.sig (σ v) (τ w) → σ v = τ w := by
    intro σ τ v w hs ht hv hw he
    obtain ⟨a,ha⟩ := iaFreshValShape σ v hs hv
    obtain ⟨b,hb⟩ := iaFreshValShape τ w ht hw
    rw [ha,hb] at he ⊢
    exact congrArg Term.const (iaConstInject he)

theorem iaDeclineProvisionedExact : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → ∃ σ τ π : Subst, σ.valuation thy.sig ∧ τ.valuation thy.sig ∧ π.valuation thy.sig ∧ EqE thy.equations thy.sig (iaTerm σ) (iaNoCopyTerm τ) ∧ τ ⟨"PAN",.fresh⟩ = π ⟨"PAN",.fresh⟩ ∧ τ ⟨"MK",.fresh⟩ = π ⟨"MK",.fresh⟩ ∧ ¬ EqE thy.equations thy.sig (iaMac τ) (τ ⟨"AC",.msg⟩) := by
    intro n tr i j t htr had hi hj
    obtain ⟨σ,τ,π,hs,ht,hp,he,ha,hb,hn⟩ := iaMatchingNoCopy htr had hi hj
    exact ⟨σ,τ,π,hs,ht,hp,he,iaFreshValInject ht hp rfl rfl ha,iaFreshValInject ht hp rfl rfl hb,hn⟩

theorem iaNoDeclineFromAuth : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term}, iaMACAuthenticity → thy.Traces tr → thy.Admissible tr → iaOneCard tr → iaAt tr i (iaUnary "TerminalAccepts" t) → (∀ (a : Dom thy.sig .msg) (q : Rat), iaAt tr i (iaUnary "Honest" a.1) → ¬ iaAt tr q (iaUnary "Compromise" a.1)) → ¬ iaAt tr j (iaUnary "IssuerDeclines" t) := by
    intro n tr i j t hm htr had hone hacc hnc hdec
    obtain ⟨σ, hs, heσ, hi⟩ := iaAcceptHonest htr hacc
    have hsafe : ∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (σ v)) := by
      intro v hv q
      have hvmsg : v.sort ≼ .msg := by
        simp only [iaIDs, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl <;> decide
      let a : Dom thy.sig .msg := ⟨σ v, ⟨msSort_subst (Term.var v) σ thy.sig hs.2 hvmsg, hs.1 v⟩, (hs.2 v).1⟩
      exact hnc a q (hi v hv)
    rcases iaDeclineTerm htr hdec with ⟨τ, ht, heτ⟩ | ⟨τ, ht, heτ, hneq⟩
    · exact iaShapesSeparate σ τ (heσ.symm.trans heτ)
    · have hw := iaMacSorted τ ht
      exact iaNeqSound had rfl hw.1 hw.2 hneq (hm htr had hone hs ht hacc hdec heσ heτ hi hsafe hneq)

theorem iaSameProvisionedPAN : ∀ {x y a b c X A C I D : Term}, (iaTxn x a b c X A I D).wellSorted thy.sig → (iaTxn y a b c X A C D).wellSorted thy.sig → EqE thy.equations thy.sig (iaTxn x a b c X A I D) (iaTxn y a b c X A C D) → x.isFreshName → y.isFreshName → x = y := by
    intro x y a b c X A C I D hw1 hw2 he h1 h2
    exact iaPairConstPAN hw1 hw2 he h1 h2

theorem iaPairedFreshPAN : ∀ {x y a b c X A C I D p q l m n r : Term}, (iaTxn x a b c X A I D).wellSorted thy.sig → (iaTxn y p q l m n r C).wellSorted thy.sig → EqE thy.equations thy.sig (iaTxn x a b c X A I D) (iaTxn y p q l m n r C) → x.isFreshName → y.isFreshName → x = y := by
    intro x y a b c X A C I D p q l m n r hw1 hw2 he h1 h2
    exact iaPairConstPAN hw1 hw2 he h1 h2

theorem iaTxnSorted : ∀ (σ : Subst), σ.valuation thy.sig → (iaTerm σ).wellSorted thy.sig ∧ (iaNoCopyTerm σ).wellSorted thy.sig := by
    intro σ hσ
    change ((iaTerm Term.var).subst σ).wellSorted thy.sig ∧ ((iaNoCopyTerm Term.var).subst σ).wellSorted thy.sig
    constructor <;> apply msSorted_subst _ σ thy.sig hσ.2
    all_goals simp [iaTerm, iaNoCopyTerm, iaTxn, exAIP, exB, msPair, exP, Term.wellSorted, thy]

theorem iaMatchIdentifiesPAN : ∀ σ τ : Subst, σ.valuation thy.sig → τ.valuation thy.sig → EqE thy.equations thy.sig (iaTerm σ) (iaNoCopyTerm τ) → σ ⟨"PAN", .fresh⟩ = τ ⟨"PAN", .fresh⟩ := by
    intro σ τ hs ht he
    have hp := msPair_inject (iaTxnSorted σ hs).1 (iaTxnSorted τ ht).2 he
    exact iaFreshValInject hs ht rfl rfl hp.1

theorem iaMatchedProvisionedPAN : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → ∃ σ τ π : Subst, σ.valuation thy.sig ∧ τ.valuation thy.sig ∧ π.valuation thy.sig ∧ EqE thy.equations thy.sig (iaTerm σ) (iaNoCopyTerm τ) ∧ σ ⟨"PAN",.fresh⟩ = π ⟨"PAN",.fresh⟩ ∧ τ ⟨"MK",.fresh⟩ = π ⟨"MK",.fresh⟩ ∧ ¬ EqE thy.equations thy.sig (iaMac τ) (τ ⟨"AC",.msg⟩) := by
    intro n tr i j t hrun had ha hd
    obtain ⟨σ,τ,π,hs,ht,hp,hEq,hpEq,hMk,hNeq⟩ := iaDeclineProvisionedExact hrun had ha hd
    exact ⟨σ,τ,π,hs,ht,hp,hEq,(iaMatchIdentifiesPAN σ τ hs ht hEq).trans hpEq,hMk,hNeq⟩

theorem iaMACAuthIffNoMismatch : iaMACAuthenticity ↔ (∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term} {σ τ : Subst}, thy.Traces tr → thy.Admissible tr → iaOneCard tr → σ.valuation thy.sig → τ.valuation thy.sig → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → EqE thy.equations thy.sig t (iaTerm σ) → EqE thy.equations thy.sig t (iaNoCopyTerm τ) → (∀ v ∈ iaIDs, iaAt tr i (iaUnary "Honest" (σ v))) → (∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (σ v))) → ¬ iaAt tr j (iaEquals "NEq" (iaMac τ) (τ ⟨"AC",.msg⟩))) := by
    constructor
    · intro hm n tr i j t σ τ hr had ho hs ht ha hd h1 h2 hi hc hn
      have hw := iaMacSorted τ ht
      exact iaNeqSound had rfl hw.1 hw.2 hn (hm hr had ho hs ht ha hd h1 h2 hi hc hn)
    · intro hm n tr i j t σ τ hr had ho hs ht ha hd h1 h2 hi hc hn
      exact (hm hr had ho hs ht ha hd h1 h2 hi hc hn).elim

theorem iaShkFromCardFreshExact : ∀ {S tr ns} {σ : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → σ.valuation thy.sig → (∃ f ∈ S, Fact.EqE thy.equations thy.sig ⟨⟨"Shk",true,2⟩,[σ ⟨"PAN",.fresh⟩,σ ⟨"MK",.fresh⟩]⟩ f) → ∃ τ : Subst, τ.valuation thy.sig ∧ σ ⟨"PAN",.fresh⟩ = τ ⟨"PAN",.fresh⟩ ∧ σ ⟨"MK",.fresh⟩ = τ ⟨"MK",.fresh⟩ := by
    intro S tr ns σ hrun hs h
    obtain ⟨τ,ht,hp,hk⟩ := iaShkFromCard hrun h
    exact ⟨τ,ht,iaFreshValInject hs ht rfl rfl hp,iaFreshValInject hs ht rfl rfl hk⟩

theorem iaAcceptCannotMatchCopy : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∀ τ : Subst, ¬ EqE thy.equations thy.sig t (iaCopyTerm τ) := by
    intro n tr q t hr ha τ he
    obtain ⟨σ, _, hσ⟩ := iaAcceptTerm hr ha
    exact iaShapesSeparate σ τ (hσ.symm.trans he)

theorem iaNoCompromiseMatchedPAN : ∀ {n : Nat} {tr : Trace n} {q i : Rat} {σ τ : Subst}, σ.valuation thy.sig → τ.valuation thy.sig → EqE thy.equations thy.sig (iaTerm σ) (iaNoCopyTerm τ) → (∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (σ v))) → ¬ iaAt tr q (iaUnary "Compromise" (τ ⟨"PAN",.fresh⟩)) := by
    intro n tr q i σ τ hs ht he hn
    rw [← iaMatchIdentifiesPAN σ τ hs ht he]
    exact hn ⟨"PAN",.fresh⟩ (by decide) q

theorem iaMatchedPANAtAllTimes : ∀ {n : Nat} {tr : Trace n} {σ τ : Subst}, σ.valuation thy.sig → τ.valuation thy.sig → EqE thy.equations thy.sig (iaTerm σ) (iaNoCopyTerm τ) → (∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (σ v))) → ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (τ ⟨"PAN",.fresh⟩)) := by
    intro n tr σ τ hs ht h hnc q
    exact iaNoCompromiseMatchedPAN (i := q) hs ht h hnc

theorem iaDeclineRulesExact : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term}, thy.Traces tr → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → ∃ σ : Subst, σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyTerm σ) ∧ iaAt tr j (iaEquals "NEq" (iaMac σ) (σ ⟨"AC",.msg⟩)) := by
    intro n tr i j t htr ha hd
    rcases iaDeclineTerm htr hd with ⟨σ,_,hσ⟩ | hn
    · exact (iaAcceptCannotMatchCopy htr ha σ hσ).elim
    · exact hn

theorem iaMatchedPANProvisionedNoComp : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term} {σ : Subst}, thy.Traces tr → thy.Admissible tr → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → σ.valuation thy.sig → EqE thy.equations thy.sig t (iaTerm σ) → (∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (σ v))) → ∃ τ π : Subst, τ.valuation thy.sig ∧ π.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyTerm τ) ∧ τ ⟨"MK",.fresh⟩ = π ⟨"MK",.fresh⟩ ∧ τ ⟨"PAN",.fresh⟩ = π ⟨"PAN",.fresh⟩ ∧ (∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (π ⟨"PAN",.fresh⟩))) ∧ ¬ EqE thy.equations thy.sig (iaMac τ) (τ ⟨"AC",.msg⟩) := by
    intro n tr i j t σ hr had ha hd hs hσ hn
    rcases iaDeclineProvisioned hr hd with ⟨s,_,he⟩ | ⟨τ,π,ht,hp,he,heNeq,hpan,hmk⟩
    · exact (iaShapesSeparate σ s (hσ.symm.trans he)).elim
    · have h := iaFreshValInject ht hp rfl rfl hpan
      have hw := iaMacSorted τ ht
      refine ⟨τ,π,ht,hp,he,iaFreshValInject ht hp rfl rfl hmk,h,?_,iaNeqSound had rfl hw.1 hw.2 heNeq⟩
      rw [← h]
      exact iaMatchedPANAtAllTimes hs ht (hσ.symm.trans he) hn

theorem iaMatchedDeclineNeedsWrongCryptogram : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → ∃ τ : Subst, τ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyTerm τ) ∧ ¬ EqE thy.equations thy.sig (iaMac τ) (τ ⟨"AC", .msg⟩) := by
    intro n tr i j t hr had ha hd
    obtain ⟨τ, ht, hu, hn⟩ := iaDeclineRulesExact hr ha hd
    have hw := iaMacSorted τ ht
    exact ⟨τ, ht, hu, iaNeqSound had rfl hw.1 hw.2 hn⟩

theorem iaTraceModelEquality : ∀ {n : Nat} {tr : Trace n} {q : Rat} {a b : Term} (c : Const → iaVal), thy.Admissible tr → (a.sort ≼ .msg) → a.isGround → a.wellSorted thy.sig → (b.sort ≼ .msg) → b.isGround → b.wellSorted thy.sig → iaAt tr q (iaEquals "Eq" a b) → (iaDhModel c).eval (fun _ => iaZeroVal) a = (iaDhModel c).eval (fun _ => iaZeroVal) b := by
    intro n tr q a b c had hsa hga hwa hsb hgb hwb hab
    exact Model.eval_sound (iaDhSound c) _ (iaEqSound had hsa hga hwa hsb hgb hwb hab)

theorem iaOneCardAtMostOne : ∀ {n : Nat} {tr : Trace n} {i j : Rat}, iaOneCard tr → iaAt tr i iaOneCardFact → iaAt tr j iaOneCardFact → i = j := by
    intro n tr i j hu hi hj
    exact hu i j hi hj

theorem iaCompromiseWitnessForID : ∀ {n : Nat} {tr : Trace n} {i q : Rat} {s : Subst} {v : Var}, s.valuation thy.sig → v ∈ iaIDs → iaAt tr i (iaUnary "Honest" (s v)) → iaAt tr q (iaUnary "Compromise" (s v)) → ∃ a : Dom thy.sig .msg, iaAt tr i (iaUnary "Honest" a.1) ∧ iaAt tr q (iaUnary "Compromise" a.1) := by
    intro n tr i q s v hs hv hi hc
    have hvmsg : v.sort ≼ .msg := by
      simp only [iaIDs, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> decide
    exact ⟨⟨s v, ⟨msSort_subst (Term.var v) s thy.sig hs.2 hvmsg,hs.1 v⟩,(hs.2 v).1⟩,hi,hc⟩

theorem iaAgreementWithKnownCompromise : ∀ {n : Nat} {tr : Trace n} {i : Rat} {t : Term}, thy.Traces tr → iaAt tr i (iaUnary "TerminalAccepts" t) → (∀ (σ : Subst), σ.valuation thy.sig → EqE thy.equations thy.sig t (iaTerm σ) → ∃ v ∈ iaIDs, ∃ q : Rat, iaAt tr q (iaUnary "Compromise" (σ v))) → ∃ (a : Dom thy.sig .msg) (q : Rat), iaAt tr i (iaUnary "Honest" a.1) ∧ iaAt tr q (iaUnary "Compromise" a.1) := by
    intro n tr i t hr hi hc
    obtain ⟨s,hs,he,hHon⟩ := iaAcceptHonest hr hi
    obtain ⟨v,hv,q,hq⟩ := hc s hs he
    obtain ⟨a,ha,hac⟩ := iaCompromiseWitnessForID hs hv (hHon v hv) hq
    exact ⟨a,q,ha,hac⟩

theorem iaMatchingDeclineHasProvisionedMismatch : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → ∃ τ π : Subst, τ.valuation thy.sig ∧ π.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyTerm τ) ∧ τ ⟨"MK",.fresh⟩ = π ⟨"MK",.fresh⟩ ∧ τ ⟨"PAN",.fresh⟩ = π ⟨"PAN",.fresh⟩ ∧ ¬ EqE thy.equations thy.sig (iaMac τ) (τ ⟨"AC",.msg⟩) := by
    intro n tr i j t hr hd ha hj
    rcases iaDeclineProvisioned hr hj with ⟨s,_,h⟩ | ⟨τ,π,ht,hp,he,hn,hpan,hmk⟩
    · exact (iaAcceptCannotMatchCopy hr ha s h).elim
    · have hw := iaMacSorted τ ht
      exact ⟨τ,π,ht,hp,he,iaFreshValInject ht hp rfl rfl hmk,iaFreshValInject ht hp rfl rfl hpan,iaNeqSound hd rfl hw.1 hw.2 hn⟩

theorem iaCardActionFromGPO : ∀ {n : Nat} {tr : Trace n} {q : Rat}, thy.Traces tr → iaAt tr q iaOneCardFact → ∃ σ : Subst, σ.valuation thy.sig ∧ ∀ a ∈ rule_Card_Responds_To_GPO_C8.acts, iaAt tr q (a.subst σ) := by
    intro n tr q hr ha
    obtain ⟨r,hr0,σ,hσ,⟨a,ha,he⟩,hrow⟩ := iaTraceActionRow hr ha
    have hn : a.symbol.name = "OneCard" := (congrArg FactSymbol.name he.1).symm
    have heR := (iaActionRuleOrigin r hr0 a ha).2.2 hn
    subst r
    exact ⟨σ,hσ,hrow⟩

theorem iaUniqueGPOActionTime : ∀ {n : Nat} {tr : Trace n} {q p : Rat}, thy.Traces tr → iaOneCard tr → iaAt tr q iaOneCardFact → iaAt tr p iaOneCardFact → q = p ∧ ∃ σ : Subst, σ.valuation thy.sig ∧ ∀ a ∈ rule_Card_Responds_To_GPO_C8.acts, iaAt tr p (a.subst σ) := by
    intro n tr q p hr hu hq hp
    exact ⟨hu q p hq hp, iaCardActionFromGPO hr hp⟩

theorem iaMACEqualPrecludesDeclineComparison : ∀ {n : Nat} {tr : Trace n} {j : Rat} {τ : Subst}, thy.Admissible tr → τ.valuation thy.sig → EqE thy.equations thy.sig (iaMac τ) (τ ⟨"AC",.msg⟩) → ¬ iaAt tr j (iaEquals "NEq" (iaMac τ) (τ ⟨"AC",.msg⟩)) := by
    intro n tr j τ ha ht he hn
    have hw := iaMacSorted τ ht
    exact iaNeqSound ha rfl hw.1 hw.2 hn he

theorem iaMatchingDeclineNoCopyAndNoPANComp : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term} {s : Subst}, thy.Traces tr → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → s.valuation thy.sig → EqE thy.equations thy.sig t (iaTerm s) → (∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (s v))) → ∃ d : Subst, d.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyTerm d) ∧ (∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (d ⟨"PAN",.fresh⟩))) ∧ iaAt tr j (iaEquals "NEq" (iaMac d) (d ⟨"AC",.msg⟩)) := by
    intro n tr i j t s hr hi hj hs ht hc
    obtain ⟨d,hd,he,hn⟩ := iaDeclineRulesExact hr hi hj
    exact ⟨d,hd,he,iaMatchedPANAtAllTimes hs hd (ht.symm.trans he) hc,hn⟩

theorem iaNoFrConclusion : ∀ r ∈ thy.protocol, ∀ f ∈ r.concs, f.symbol.name ≠ "Fr" := by
    intro r hr
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩
    · exact (msCert_rule r h).2.1
    · exact msCert_md_base.1.2.1
    · exact msCert_md_base.2.1.2.1
    · exact msCert_md_base.2.2.1.2.1
    · exact msCert_md_base.2.2.2.2.1
    · exact (msCert_md_fn f hf).2.1

theorem iaLStepFreshCases : ∀ {S U r}, LStep thy.equations thy.sig thy.protocol S r U → (∀ f ∈ r.concs, f.symbol.name ≠ "Fr") ∨ ∃ n : String, r.prems = 0 ∧ r.acts = 0 ∧ r.concs = {frFact (exF n)} ∧ (U : Multiset Fact) = ↑S + {frFact (exF n)} := by
    intro S U r h
    obtain ⟨_,⟨r₀,hr,σ,hσ,rfl⟩,_,he,hfr,hstate,_,_⟩ := h
    rcases (Set.mem_union _ _ _).1 hr with hp | hf
    · left
      intro f hf hfn
      obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem hf
      rw [Rule.subst_concs, Multiset.mem_map] at hg
      obtain ⟨p,hp',rfl⟩ := hg
      exact iaNoFrConclusion r₀ hp p hp' ((congrArg FactSymbol.name hfg.1).symm.trans hfn)
    · right
      rw [Set.mem_singleton_iff] at hf
      subst r₀
      have hrr := hfr ⟨freshRule,rfl,σ,hσ,rfl⟩
      subst r
      obtain ⟨n,hn⟩ := iaFreshValShape σ ⟨"x",.fresh⟩ hσ rfl
      refine ⟨n,rfl,rfl,?_,?_⟩
      · simp [freshRule, frFact, exF, Fact.subst, hn]
      · simpa [freshRule, lfacts, frFact, exF, Fact.subst, hn] using hstate

theorem iaFrUnique : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ x, Multiset.count (frFact x) (S : Multiset Fact) ≤ 1 ∧ (frFact x ∈ S → x ∈ ns) := by
    intro S tr ns run
    induction run with
    | nil => simp
    | @step S tr ns ρ U acts hrun hst hacts hnf ih =>
      intro x
      rcases iaLStepFreshCases hst with hno | ⟨n,_,_,_,he⟩
      · have hn : Multiset.count (frFact x) ρ.concs = 0 := Multiset.count_eq_zero.mpr (fun h => hno _ h rfl)
        have hp := hst
        obtain ⟨_,_,_,_,_,hu,_,_⟩ := hp
        rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hu
        have hi := ih x
        constructor
        · rw [hu, Multiset.count_add, Multiset.count_sub, hn, Nat.add_zero]
          omega
        · intro hx
          rcases hst.mem_succ hx with hx | hx
          · exact hi.2 hx
          · exact (hno _ hx rfl).elim
      · exfalso
        apply hnf (exF n)
        rw [newFresh_iff, he, Multiset.add_comm, Multiset.add_sub_cancel_right]
    | @fresh S tr ns ρ U acts y hrun hst hacts hfx hns ih =>
      rcases iaLStepFreshCases hst with hno | ⟨n,_,_,_,he⟩
      · exact (hst.not_newFresh hno y hfx).elim
      · rw [newFresh_iff, he, Multiset.add_comm, Multiset.add_sub_cancel_right] at hfx
        have hfn := Multiset.singleton_inj.mp hfx
        have hy : exF n = y := by simpa [frFact] using hfn
        rw [hy] at he
        intro x
        by_cases hx : x = y
        · subst x
          have hi := (ih y).2
          have hz : Multiset.count (frFact y) (S : Multiset Fact) = 0 := Multiset.count_eq_zero.mpr (fun h => hns (hi (Multiset.mem_coe.mp h)))
          exact ⟨by simp [he,Multiset.count_add,hz], by simp⟩
        · have hfn : frFact y ≠ frFact x := fun hf => hx (by simpa [frFact] using hf.symm)
          refine ⟨?_,?_⟩
          · simpa [he,Multiset.count_add,hfn,Ne.symm hfn] using (ih x).1
          · intro hm
            have hm' := Multiset.mem_coe.mpr hm
            rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm'
            exact List.mem_cons_of_mem _ ((ih x).2 (Multiset.mem_coe.mp (hm'.resolve_right (Ne.symm hfn))))

def iaBinaryE (S : List Fact) (n : String) (a b : Term) : Prop := ∃ f ∈ S, Fact.EqE thy.equations thy.sig ⟨⟨n,true,2⟩,[a,b]⟩ f

def iaFrSpent (S : List Fact) (a : Term) : Prop := frFact a ∉ S

theorem iaNonFreshSpent : ∀ {S U ρ x}, LStep thy.equations thy.sig thy.protocol S ρ U → (∀ f ∈ ρ.concs, f.symbol.name ≠ "Fr") → Multiset.count (frFact x) (S : Multiset Fact) ≤ 1 → (frFact x ∉ S ∨ frFact x ∈ ρ.prems) → frFact x ∉ U := by
    intro S U ρ x h hno hcount hw hu
    have hc : Multiset.count (frFact x) ρ.concs = 0 := Multiset.count_eq_zero.mpr (fun hf => hno _ hf rfl)
    have hs : Multiset.count (frFact x) (S : Multiset Fact) ≤ Multiset.count (frFact x) (lfacts ρ.prems) := by
      rcases hw with hw | hw
      · rw [Multiset.count_eq_zero.mpr (fun hm => hw (Multiset.mem_coe.mp hm))]; omega
      · have hm : frFact x ∈ lfacts ρ.prems := Multiset.mem_filter.mpr ⟨hw,rfl⟩
        have hp := Multiset.count_pos.mpr hm
        omega
    obtain ⟨_,_,_,_,_,he,_,_⟩ := h
    rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at he
    have hpos := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hu)
    rw [he,Multiset.count_add,Multiset.count_sub,hc,Nat.add_zero] at hpos
    omega

theorem iaRunFreshShape : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, f.symbol.name = "Fr" → ∃ n : String, f = frFact (exF n) := by
    intro S tr ns hrun
    induction hrun with
    | nil => simp
    | step acts hrun hs ha hn ih | fresh acts _ hrun hs ha _ _ ih =>
      intro f hf hname
      rcases hs.mem_succ hf with hf | hf
      · exact ih f hf hname
      · rcases iaLStepFreshCases hs with hno | ⟨n,_,_,hc,_⟩
        · exact (hno f hf hname).elim
        · rw [hc,Multiset.mem_singleton] at hf
          exact ⟨n,hf⟩

theorem iaFrPremExact : ∀ {S U ρ} {r : Rule} {σ x}, LStep thy.equations thy.sig thy.protocol S ρ U → ρ.EqE thy.equations thy.sig (r.subst σ) → frFact x ∈ (r.subst σ).prems → x.isFreshName → (∀ f ∈ S, f.symbol.name = "Fr" → ∃ n : String, f = frFact (exF n)) → frFact x ∈ ρ.prems := by
    intro S U ρ r σ x hs he hm hx hshape
    obtain ⟨f,hf,heq⟩ := he.2.1.symm.mem hm
    have hnm : f.symbol.name = "Fr" := (congrArg FactSymbol.name heq.1).symm
    obtain ⟨n,rfl⟩ := hshape f (hs.mem_prem hf) hnm
    obtain ⟨k,rfl⟩ := msFresh_shape x hx
    have e := (Forall2.cons_iff _).mp heq.2 |>.1
    have he' := iaConstInject e
    have hn : k = n := Const.fresh.inj he'
    subst k
    exact hf

def iaAtList (tr : List (List Fact)) (i : Nat) (f : Fact) : Prop := ∃ a, tr[i]? = some a ∧ ∃ g ∈ a, Fact.EqE thy.equations thy.sig f g

theorem iaShkProducer : ∀ {r : Rule}, r ∈ thy.protocol ∪ {freshRule} → ∀ f ∈ r.concs, f.symbol.name = "Shk" → r = rule_Create_Card_C8 ∧ f = ⟨⟨"Shk",true,2⟩,[iaVar "PAN" .fresh, iaVar "MK" .fresh]⟩ := by
    intro r hr f hf hn
    have h : r = rule_Create_Card_C8 := by
      rcases (Set.mem_union _ _ _).1 hr with hp | hfresh
      · rcases Theory.mem_allRules.mp hp with hp | rfl | rfl | rfl | rfl | ⟨sym,hsym,rfl⟩
        · exact iaShkProtocolRule r hp f hf hn
        all_goals simp [MD.out, MD.inn, MD.fresh, MD.pub, MD.fn, kFact] at hf
        all_goals subst f; simp at hn
      · rw [Set.mem_singleton_iff] at hfresh
        subst r
        simp [freshRule] at hf
        subst f
        simp [frFact] at hn
    subst r
    refine ⟨rfl,?_⟩
    simp only [rule_Create_Card_C8, Multiset.mem_coe, List.mem_cons,List.not_mem_nil,or_false] at hf
    repeat' rcases hf with hf | hf
    all_goals first | rfl | (simp at hn)

theorem iaShkNew : ∀ {S U ρ x y}, LStep thy.equations thy.sig thy.protocol S ρ U → (∀ f ∈ S, f.symbol.name = "Fr" → ∃ n : String, f = frFact (exF n)) → x.isFreshName → y.isFreshName → (∃ f ∈ ρ.concs, Fact.EqE thy.equations thy.sig ⟨⟨"Shk",true,2⟩,[x,y]⟩ f) → ∃ σ : Subst, ρ.EqE thy.equations thy.sig (rule_Create_Card_C8.subst σ) ∧ σ.valuation thy.sig ∧ x = σ ⟨"PAN",.fresh⟩ ∧ y = σ ⟨"MK",.fresh⟩ ∧ frFact x ∈ ρ.prems ∧ frFact y ∈ ρ.prems := by
    intro S U ρ x y hs hform hx hy h
    obtain ⟨f,hf,hfE⟩ := h
    have hh := hs
    obtain ⟨_, ⟨r,hr,σ,hσ,rfl⟩,_,he,_⟩ := hh
    obtain ⟨f',hf',hff⟩ := he.2.2.2.mem hf
    rw [Rule.subst_concs,Multiset.mem_map] at hf'
    obtain ⟨g,hg,rfl⟩ := hf'
    have hAll := hfE.trans hff
    have hn : g.symbol.name = "Shk" := (congrArg FactSymbol.name hAll.1).symm
    obtain ⟨rfl,rfl⟩ := iaShkProducer hr g hg hn
    obtain ⟨x',hxe⟩ := msFresh_shape x hx
    obtain ⟨y',hye⟩ := msFresh_shape y hy
    obtain ⟨p,hp⟩ := iaFreshValShape σ ⟨"PAN",.fresh⟩ hσ rfl
    obtain ⟨k,hk⟩ := iaFreshValShape σ ⟨"MK",.fresh⟩ hσ rfl
    have hex : EqE thy.equations thy.sig x (σ ⟨"PAN",.fresh⟩) := (Forall2.cons_iff _).mp hAll.2 |>.1
    have hey : EqE thy.equations thy.sig y (σ ⟨"MK",.fresh⟩) := (Forall2.cons_iff _).mp ((Forall2.cons_iff _).mp hAll.2 |>.2) |>.1
    rw [hxe,hp] at hex
    rw [hye,hk] at hey
    have hEx : x = σ ⟨"PAN",.fresh⟩ := hxe.trans ((congrArg Term.const (iaConstInject hex)).trans hp.symm)
    have hEy : y = σ ⟨"MK",.fresh⟩ := hye.trans ((congrArg Term.const (iaConstInject hey)).trans hk.symm)
    refine ⟨σ,he,hσ,hEx,hEy,iaFrPremExact hs he ?_ hx hform,iaFrPremExact hs he ?_ hy hform⟩
    · rw [hEx]
      exact Multiset.mem_map_of_mem (Fact.subst σ) (by decide +kernel : frFact (iaVar "PAN" .fresh) ∈ rule_Create_Card_C8.prems)
    · rw [hEy]
      exact Multiset.mem_map_of_mem (Fact.subst σ) (by decide +kernel : frFact (iaVar "MK" .fresh) ∈ rule_Create_Card_C8.prems)

theorem iaShkUnique : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ x y, x.isFreshName → y.isFreshName → iaBinaryE S "Shk" x y → (x ∈ ns ∧ frFact x ∉ S) ∧ (y ∈ ns ∧ frFact y ∉ S) ∧ ∀ z, z.isFreshName → iaBinaryE S "Shk" x z → y = z := by
    intro S tr ns hrun
    induction hrun with
    | nil => simp [iaBinaryE]
    | @step S tr ns ρ U acts hrun hst hacts hnf ih =>
      have hno : ∀ f ∈ ρ.concs, f.symbol.name ≠ "Fr" := by
        rcases iaLStepFreshCases hst with h | ⟨n,_,_,_,he⟩
        · exact h
        · exfalso; apply hnf (exF n)
          rw [newFresh_iff,he,Multiset.add_comm,Multiset.add_sub_cancel_right]
      have hsplit : ∀ x y, x.isFreshName → y.isFreshName → iaBinaryE U "Shk" x y → iaBinaryE S "Shk" x y ∨ ∃ σ : Subst, x = σ ⟨"PAN",.fresh⟩ ∧ y = σ ⟨"MK",.fresh⟩ ∧ frFact x ∈ ρ.prems ∧ frFact y ∈ ρ.prems ∧ ∃ f ∈ ρ.concs, Fact.EqE thy.equations thy.sig ⟨⟨"Shk",true,2⟩,[x,y]⟩ f := by
        intro x y hx hy harr
        obtain ⟨f,hf,hfe⟩ := harr
        rcases hst.mem_succ hf with hf | hf
        · exact .inl ⟨f,hf,hfe⟩
        · obtain ⟨σ,_,_,hpx,hpy,hfx,hfy⟩ := iaShkNew hst (iaRunFreshShape hrun) hx hy ⟨f,hf,hfe⟩
          exact .inr ⟨σ,hpx,hpy,hfx,hfy,f,hf,hfe⟩
      intro x y hx hy hxy
      rcases hsplit x y hx hy hxy with ho | ⟨σ,hpx,hpy,hfx,hfy,f,hf,hfe⟩
      · obtain ⟨⟨hxn,hxs⟩,⟨hyn,hys⟩,hu⟩ := ih x y hx hy ho
        refine ⟨⟨hxn,iaNonFreshSpent hst hno (iaFrUnique hrun x).1 (.inl hxs)⟩,⟨hyn,iaNonFreshSpent hst hno (iaFrUnique hrun y).1 (.inl hys)⟩,?_⟩
        intro z hz hxz
        rcases hsplit x z hx hz hxz with hzo | ⟨_,_,_,hxpre,_,_⟩
        · exact hu z hz hzo
        · exact (hxs (hst.mem_prem hxpre)).elim
      · refine ⟨⟨(iaFrUnique hrun x).2 (hst.mem_prem hfx),iaNonFreshSpent hst hno (iaFrUnique hrun x).1 (.inr hfx)⟩,⟨(iaFrUnique hrun y).2 (hst.mem_prem hfy),iaNonFreshSpent hst hno (iaFrUnique hrun y).1 (.inr hfy)⟩,?_⟩
        intro z hz hxz
        rcases hsplit x z hx hz hxz with hzo | ⟨τ,_,hpz,_,_,g,hg,hge⟩
        · exact ((ih x z hx hz hzo).1.2 (hst.mem_prem hfx)).elim
        · have hh := hst
          obtain ⟨_,⟨r,hr,δ,hδ,rfl⟩,_,he,_⟩ := hh
          have one : ∀ w, (∃ f ∈ ρ.concs, Fact.EqE thy.equations thy.sig ⟨⟨"Shk",true,2⟩,[x,w]⟩ f) → EqE thy.equations thy.sig w (δ ⟨"MK",.fresh⟩) := by
            intro w h
            obtain ⟨u,hu,huE⟩ := h
            obtain ⟨p,hp,hpE⟩ := he.2.2.2.mem hu
            rw [Rule.subst_concs,Multiset.mem_map] at hp
            obtain ⟨q,hq,rfl⟩ := hp
            have he' := huE.trans hpE
            have hname : q.symbol.name = "Shk" := (congrArg FactSymbol.name he'.1).symm
            obtain ⟨rfl,rfl⟩ := iaShkProducer hr q hq hname
            exact (Forall2.cons_iff _).mp ((Forall2.cons_iff _).mp he'.2).2 |>.1
          obtain ⟨yn,rfl⟩ := msFresh_shape y hy
          obtain ⟨zn,rfl⟩ := msFresh_shape z hz
          exact congrArg Term.const (iaConstInject ((one _ ⟨f,hf,hfe⟩).trans (one _ ⟨g,hg,hge⟩).symm))
    | @fresh S tr ns ρ U acts a hrun hst hacts hfx hns ih =>
      rcases iaLStepFreshCases hst with hno | ⟨n,_,_,hc,he⟩
      · exact (hst.not_newFresh hno a hfx).elim
      · have haa : exF n = a := by
          rw [newFresh_iff,he,Multiset.add_comm,Multiset.add_sub_cancel_right] at hfx
          simpa [frFact] using Multiset.singleton_inj.mp hfx
        have hold : ∀ x y, iaBinaryE U "Shk" x y → iaBinaryE S "Shk" x y := by
          rintro x y ⟨f,hf,hfe⟩
          rcases hst.mem_succ hf with hf | hf
          · exact ⟨f,hf,hfe⟩
          · rw [hc,Multiset.mem_singleton] at hf
            subst f
            have hname := congrArg FactSymbol.name hfe.1
            simp [frFact] at hname
        intro x y hx hy hxy
        obtain ⟨⟨hxn,hxs⟩,⟨hyn,hys⟩,hu⟩ := ih x y hx hy (hold x y hxy)
        have hkeep : ∀ z, z ∈ ns → frFact z ∉ S → frFact z ∉ U := by
          intro z hzn hzs hzu
          have hm := Multiset.mem_coe.mpr hzu
          rw [he,Multiset.mem_add,Multiset.mem_singleton] at hm
          rcases hm with hm | hm
          · exact hzs (Multiset.mem_coe.mp hm)
          · have hz : z = exF n := by simpa [frFact] using hm
            exact hns ((hz.trans haa) ▸ hzn)
        exact ⟨⟨List.mem_cons_of_mem _ hxn,hkeep x hxn hxs⟩,⟨List.mem_cons_of_mem _ hyn,hkeep y hyn hys⟩,fun z hz hz' => hu z hz (hold x z hz')⟩

theorem iaPairWSArgs : ∀ {x y : Term}, (exB x y).wellSorted thy.sig → x.wellSorted thy.sig ∧ y.wellSorted thy.sig := by
    intro x y h
    have hm := ((Term.wellSorted_app _ _ _).1 h).2.2
    exact ⟨(hm x (by simp)).2, (hm y (by simp)).2⟩

theorem iaTxnCongParts : ∀ {p a c x z m i d p' a' c' x' z' m' i' d' : Term}, (iaTxn p a c x z m i d).wellSorted thy.sig → (iaTxn p' a' c' x' z' m' i' d').wellSorted thy.sig → EqE thy.equations thy.sig (iaTxn p a c x z m i d) (iaTxn p' a' c' x' z' m' i' d') → EqE thy.equations thy.sig p p' ∧ EqE thy.equations thy.sig a a' ∧ EqE thy.equations thy.sig c c' ∧ EqE thy.equations thy.sig x x' ∧ EqE thy.equations thy.sig z z' ∧ EqE thy.equations thy.sig m m' ∧ EqE thy.equations thy.sig i i' ∧ EqE thy.equations thy.sig d d' := by
    intro p a c x z m i d p' a' c' x' z' m' i' d' hp hp' he
    unfold iaTxn at hp hp' he
    obtain ⟨e1,he⟩ := msPair_inject hp hp' he
    have hp := (iaPairWSArgs hp).2
    have hp' := (iaPairWSArgs hp').2
    obtain ⟨e2,he⟩ := msPair_inject hp hp' he
    have hp := (iaPairWSArgs hp).2
    have hp' := (iaPairWSArgs hp').2
    obtain ⟨e3,he⟩ := msPair_inject hp hp' he
    have hp := (iaPairWSArgs hp).2
    have hp' := (iaPairWSArgs hp').2
    obtain ⟨e4,he⟩ := msPair_inject hp hp' he
    have hp := (iaPairWSArgs hp).2
    have hp' := (iaPairWSArgs hp').2
    obtain ⟨e5,he⟩ := msPair_inject hp hp' he
    have hp := (iaPairWSArgs hp).2
    have hp' := (iaPairWSArgs hp').2
    obtain ⟨e6,he⟩ := msPair_inject hp hp' he
    have hp := (iaPairWSArgs hp).2
    have hp' := (iaPairWSArgs hp').2
    obtain ⟨e7,e8⟩ := msPair_inject hp hp' he
    exact ⟨e1,e2,e3,e4,e5,e6,e7,e8⟩

theorem iaStateSource : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ f ∈ S, ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (acts : List Fact) (post : List (List Fact)), tr = pre ++ acts :: post ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ (∃ g ∈ r.concs, Fact.EqE thy.equations thy.sig f (g.subst σ)) ∧ FactMultiset.EqE thy.equations thy.sig (↑acts) (r.subst σ).acts ∧ ∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro S tr ns hrun
    induction hrun with
    | nil => simp
    | @step S tr ns ρ U acts hrun hst hacts hnf ih | @fresh S tr ns ρ U acts z hrun hst hacts hfx hns ih =>
      intro f hf
      rcases hst.mem_succ hf with hold | hnew
      · obtain ⟨P,pre,ns',a,post,htr,hP,hr⟩ := ih f hold
        exact ⟨P,pre,ns',a,post ++ [acts],by simp [htr,List.append_assoc],hP,hr⟩
      · have hm : ∀ p ∈ ρ.prems, p ∈ S := fun p hp => hst.mem_prem hp
        obtain ⟨r, ⟨r₀,hr,σ,hσ,rfl⟩,_,he,_⟩ := hst
        refine ⟨S,tr,ns,acts,[],rfl,hrun,r₀,hr,σ,hσ,?_,hacts ▸ he.2.2.1,?_⟩
        · obtain ⟨u,hu,huE⟩ := he.2.2.2.mem hnew
          rw [Rule.subst_concs,Multiset.mem_map] at hu
          obtain ⟨g,hg,rfl⟩ := hu
          exact ⟨g,hg,huE⟩
        · intro p hp
          obtain ⟨u,hu,huE⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
          exact ⟨u,hm u hu,huE⟩

def iaCardPhaseRule (s : String) : Rule :=
  if s = "Card_Responded_To_GPO_C8" then rule_Card_Responds_To_GPO_C8
  else if s = "Card_Responded_To_ERRD_C8" then rule_Card_Responds_To_RRP_C8
  else rule_Card_Responds_To_ReadRecord_C8

def iaCardPhases : List String := ["Card_Responded_To_GPO_C8", "Card_Responded_To_ERRD_C8", "Card_Ready_For_Cryptogram_C8"]

def iaCardPhaseCheck (r : Rule) : Prop := ∀ f ∈ r.concs, ∀ s ∈ iaCardPhases, f.symbol.name = s → r = iaCardPhaseRule s
instance iaDecCardPhaseCheck (r : Rule) : Decidable (iaCardPhaseCheck r) := by unfold iaCardPhaseCheck; infer_instance

theorem iaCardPhaseProt : ∀ r ∈ thy.rules, iaCardPhaseCheck r := by
    intro r hr
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals decide +kernel

theorem iaCardPhaseProducer : ∀ r ∈ thy.protocol ∪ {freshRule}, iaCardPhaseCheck r := by
    intro r hr
    rcases (Set.mem_union _ _ _).1 hr with h | h
    · rcases Theory.mem_allRules.mp h with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
      · exact iaCardPhaseProt _ h
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · intro g hg s hsm hs
        simp [MD.fn,kFact] at hg
        subst g
        simp only [iaCardPhases,List.mem_cons,List.not_mem_nil,or_false] at hsm
        rcases hsm with rfl | rfl | rfl <;> simp [kFact] at hs
    · rw [Set.mem_singleton_iff] at h
      subst r
      decide +kernel

theorem iaCardPhaseOrigin : ∀ {S tr ns} {s : String} {f : Fact}, Run thy.equations thy.sig thy.protocol S tr ns → s ∈ iaCardPhases → f.symbol.name = s → f ∈ S → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (acts : List Fact) (post : List (List Fact)) (σ : Subst), tr = pre ++ acts :: post ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ σ.valuation thy.sig ∧ (∃ g ∈ (iaCardPhaseRule s).concs, Fact.EqE thy.equations thy.sig f (g.subst σ)) ∧ FactMultiset.EqE thy.equations thy.sig (↑acts) ((iaCardPhaseRule s).subst σ).acts ∧ ∀ p ∈ (iaCardPhaseRule s).prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro S tr ns s f hr hs hnm hf
    obtain ⟨P,pre,ns',acts,post,htr,hP,r,hr',σ,hσ,⟨g,hg,he⟩,ha,hpre⟩ := iaStateSource hr f hf
    have hName : g.symbol.name = s := (congrArg FactSymbol.name he.1).symm.trans hnm
    have heq := iaCardPhaseProducer r hr' g hg s hs hName
    subst r
    exact ⟨P,pre,ns',acts,post,σ,htr,hP,hσ,⟨g,hg,he⟩,ha,hpre⟩

def iaPhaseFact (s : String) (p a k l : Term) (tail : List Term) : Fact := ⟨⟨s,false,4 + tail.length⟩,[p,a,k,l] ++ tail⟩
def iaCardDH (σ : Subst) : Term := exExp (exExp (σ ⟨"QT",.msg⟩) (σ ⟨"r",.fresh⟩)) (σ ⟨"dC",.msg⟩)
def iaCardSessionOrigin (tr : List (List Fact)) (p a k l : Term) : Prop := ∃ (i : Nat) (σ : Subst), σ.valuation thy.sig ∧ iaAtList tr i iaOneCardFact ∧ EqE thy.equations thy.sig p (σ ⟨"PAN",.fresh⟩) ∧ EqE thy.equations thy.sig a (σ ⟨"ATC",.msg⟩) ∧ EqE thy.equations thy.sig k (exKC (iaCardDH σ)) ∧ EqE thy.equations thy.sig l (exKI (iaCardDH σ))

theorem iaCardSessionOriginLift : ∀ {tr tr' : List (List Fact)} {p a k l p' a' k' l' : Term}, iaCardSessionOrigin tr p a k l → (∃ tail, tr' = tr ++ tail) → EqE thy.equations thy.sig p' p → EqE thy.equations thy.sig a' a → EqE thy.equations thy.sig k' k → EqE thy.equations thy.sig l' l → iaCardSessionOrigin tr' p' a' k' l' := by
    intro tr tr' p a k l p' a' k' l' ho ht ep ea ek el
    obtain ⟨tail,rfl⟩ := ht
    obtain ⟨i,σ,hσ,⟨acts,ha,ha'⟩,h1,h2,h3,h4⟩ := ho
    have hi := (List.getElem?_eq_some_iff.mp ha).choose
    exact ⟨i,σ,hσ,⟨acts,by rw [List.getElem?_append_left hi,ha],ha'⟩,ep.trans h1,ea.trans h2,ek.trans h3,el.trans h4⟩

theorem iaPhaseFirst4 : ∀ {s : String} {p a k l p' a' k' l' : Term} {tail tail' : List Term}, Fact.EqE thy.equations thy.sig (iaPhaseFact s p a k l tail) (iaPhaseFact s p' a' k' l' tail') → EqE thy.equations thy.sig p p' ∧ EqE thy.equations thy.sig a a' ∧ EqE thy.equations thy.sig k k' ∧ EqE thy.equations thy.sig l l' := by
    intro s p a k l p' a' k' l' tail tail' h
    have h' := h.2
    simp only [iaPhaseFact,List.cons_append,List.nil_append,Forall2.cons_iff] at h'
    exact ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1⟩

theorem iaCardSessionFirst : ∀ {S tr ns p a k l}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ f ∈ S, Fact.EqE thy.equations thy.sig (iaPhaseFact "Card_Responded_To_GPO_C8" p a k l []) f) → iaCardSessionOrigin tr p a k l := by
    intro S tr ns p a k l hr hin
    obtain ⟨f,hf,hfe⟩ := hin
    have hnm : f.symbol.name = "Card_Responded_To_GPO_C8" := (congrArg FactSymbol.name hfe.1).symm
    obtain ⟨P,pre,ns',acts,post,σ,htr,hP,hσ,⟨g,hg,he⟩,ha,hpre⟩ := iaCardPhaseOrigin hr (by decide : "Card_Responded_To_GPO_C8" ∈ iaCardPhases) hnm hf
    change g ∈ rule_Card_Responds_To_GPO_C8.concs at hg
    change FactMultiset.EqE thy.equations thy.sig (↑acts) (rule_Card_Responds_To_GPO_C8.subst σ).acts at ha
    have htot := hfe.trans he
    have hname : g.symbol.name = "Card_Responded_To_GPO_C8" := (congrArg FactSymbol.name htot.1).symm
    simp only [rule_Card_Responds_To_GPO_C8, Multiset.mem_coe, List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · simp at hname
    · have hOne : iaOneCardFact ∈ (rule_Card_Responds_To_GPO_C8.subst σ).acts := Multiset.mem_map_of_mem (Fact.subst σ) (by decide +kernel : iaOneCardFact ∈ rule_Card_Responds_To_GPO_C8.acts)
      obtain ⟨g,hm,hEq⟩ := ha.symm.mem hOne
      change Fact.EqE thy.equations thy.sig (iaPhaseFact "Card_Responded_To_GPO_C8" p a k l []) (iaPhaseFact "Card_Responded_To_GPO_C8" (σ ⟨"PAN",.fresh⟩) (σ ⟨"ATC",.msg⟩) (exKC (iaCardDH σ)) (exKI (iaCardDH σ)) []) at htot
      obtain ⟨e1,e2,e3,e4⟩ := iaPhaseFirst4 htot
      refine ⟨pre.length,σ,hσ,⟨acts,?_,g,Multiset.mem_coe.mp hm,hEq⟩,e1,e2,e3,e4⟩
      rw [htr,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
      rfl

theorem iaCardSessionSecond : ∀ {S tr ns p a k l u v}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ f ∈ S, Fact.EqE thy.equations thy.sig (iaPhaseFact "Card_Responded_To_ERRD_C8" p a k l [u,v]) f) → iaCardSessionOrigin tr p a k l := by
    intro S tr ns p a k l u v hr hin
    obtain ⟨f,hf,hfe⟩ := hin
    have hnm : f.symbol.name = "Card_Responded_To_ERRD_C8" := (congrArg FactSymbol.name hfe.1).symm
    obtain ⟨P,pre,ns',acts,post,σ,htr,hP,hσ,⟨g,hg,he⟩,ha,hpre⟩ := iaCardPhaseOrigin hr (by decide : "Card_Responded_To_ERRD_C8" ∈ iaCardPhases) hnm hf
    change g ∈ rule_Card_Responds_To_RRP_C8.concs at hg
    have htot := hfe.trans he
    have hname : g.symbol.name = "Card_Responded_To_ERRD_C8" := (congrArg FactSymbol.name htot.1).symm
    simp only [rule_Card_Responds_To_RRP_C8, Multiset.mem_coe, List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · change Fact.EqE thy.equations thy.sig (iaPhaseFact "Card_Responded_To_ERRD_C8" p a k l [u,v]) (iaPhaseFact "Card_Responded_To_ERRD_C8" (σ ⟨"PAN",.fresh⟩) (σ ⟨"ATC",.msg⟩) (σ ⟨"SKc",.msg⟩) (σ ⟨"SKi",.msg⟩) [σ ⟨"TRRE",.msg⟩,σ ⟨"DRRE",.fresh⟩]) at htot
      obtain ⟨e1,e2,e3,e4⟩ := iaPhaseFirst4 htot
      let ant := iaPhaseFact "Card_Responded_To_GPO_C8" (iaVar "PAN" .fresh) (iaVar "ATC") (iaVar "SKc") (iaVar "SKi") []
      have hh := hpre ant (by decide +kernel : ant ∈ rule_Card_Responds_To_RRP_C8.prems)
      exact iaCardSessionOriginLift (iaCardSessionFirst hP hh) ⟨acts::post,htr⟩ e1 e2 e3 e4
    · simp at hname

theorem iaCardSessionReady : ∀ {S tr ns p a k l u v}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ f ∈ S, Fact.EqE thy.equations thy.sig (iaPhaseFact "Card_Ready_For_Cryptogram_C8" p a k l [u,v]) f) → iaCardSessionOrigin tr p a k l := by
    intro S tr ns p a k l u v hr hin
    obtain ⟨f,hf,hfe⟩ := hin
    have hnm : f.symbol.name = "Card_Ready_For_Cryptogram_C8" := (congrArg FactSymbol.name hfe.1).symm
    obtain ⟨P,pre,ns',acts,post,σ,htr,hP,hσ,⟨g,hg,he⟩,ha,hpre⟩ := iaCardPhaseOrigin hr (by decide : "Card_Ready_For_Cryptogram_C8" ∈ iaCardPhases) hnm hf
    change g ∈ rule_Card_Responds_To_ReadRecord_C8.concs at hg
    have htot := hfe.trans he
    have hname : g.symbol.name = "Card_Ready_For_Cryptogram_C8" := (congrArg FactSymbol.name htot.1).symm
    simp only [rule_Card_Responds_To_ReadRecord_C8, Multiset.mem_coe, List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · simp at hname
    · change Fact.EqE thy.equations thy.sig (iaPhaseFact "Card_Ready_For_Cryptogram_C8" p a k l [u,v]) (iaPhaseFact "Card_Ready_For_Cryptogram_C8" (σ ⟨"PAN",.fresh⟩) (σ ⟨"ATC",.msg⟩) (σ ⟨"SKc",.msg⟩) (σ ⟨"SKi",.msg⟩) [σ ⟨"TRRE",.msg⟩,σ ⟨"DRRE",.msg⟩]) at htot
      obtain ⟨e1,e2,e3,e4⟩ := iaPhaseFirst4 htot
      let ant := iaPhaseFact "Card_Responded_To_ERRD_C8" (iaVar "PAN" .fresh) (iaVar "ATC") (iaVar "SKc") (iaVar "SKi") [iaVar "TRRE",iaVar "DRRE"]
      have hh := hpre ant (by decide +kernel : ant ∈ rule_Card_Responds_To_ReadRecord_C8.prems)
      exact iaCardSessionOriginLift (iaCardSessionSecond (u := σ ⟨"TRRE",.msg⟩) (v := σ ⟨"DRRE",.msg⟩) hP hh) ⟨acts::post,htr⟩ e1 e2 e3 e4

theorem iaAtListToTrace : ∀ {n : Nat} {tr : Trace n} {trl : List (List Fact)} {i : Nat} {f : Fact}, tr.toList = trl.map actSet → iaAtList trl i f → iaAt tr ((i : Rat) + 1) f := by
    intro n tr trl i f htr h
    obtain ⟨a,ha,g,hg,he⟩ := h
    obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp ha
    have hlen : trl.length = n := by simpa using (congrArg List.length htr).symm
    have hi' : i < n := by omega
    have halign : tr.toList[i]? = (trl.map actSet)[i]? := congrArg (fun ys => ys[i]?) htr
    rw [List.getElem?_eq_getElem (by simpa using hi'), Vector.getElem_toList, List.getElem?_eq_getElem (by simpa using hi), List.getElem_map] at halign
    refine ⟨⟨i+1,⟨by omega, by omega⟩,by push_cast; rfl⟩,g,⟨i,hi',rfl,?_⟩,he⟩
    rw [Option.some.inj halign]
    exact Multiset.mem_coe.mpr hg

theorem iaUniqueCardSessionIndex : ∀ {n : Nat} {tr : Trace n} {trl : List (List Fact)} {i j : Nat}, tr.toList = trl.map actSet → iaOneCard tr → iaAtList trl i iaOneCardFact → iaAtList trl j iaOneCardFact → i = j := by
    intro n tr trl i j htr hone h1 h2
    have he := hone _ _ (iaAtListToTrace htr h1) (iaAtListToTrace htr h2)
    have he' : (i : Rat) = j := by grind
    exact_mod_cast he'

theorem iaExpectedMacCong : ∀ (s d : Subst), s.valuation thy.sig → d.valuation thy.sig → EqE thy.equations thy.sig (s ⟨"MK",.fresh⟩) (d ⟨"MK",.fresh⟩) → EqE thy.equations thy.sig (s ⟨"ATC",.msg⟩) (d ⟨"ATC",.msg⟩) → EqE thy.equations thy.sig (s ⟨"X",.msg⟩) (d ⟨"X",.msg⟩) → EqE thy.equations thy.sig (s ⟨"AIP",.msg⟩) (d ⟨"AIP",.msg⟩) → EqE thy.equations thy.sig (iaMac s) (iaMac d) := by
    intro s d hs hd hmk ha hx hi
    have ws := (iaMacSorted s hs).2
    have wd := (iaMacSorted d hd).2
    have hw : ∀ (f : FunctionSymbol) (a b : Term), (Term.app f [a,b]).wellSorted thy.sig → a.wellSorted thy.sig ∧ b.wellSorted thy.sig := by
      intro f a b h
      exact ⟨(((Term.wellSorted_app _ _ _).1 h).2.2 _ (by simp)).2,(((Term.wellSorted_app _ _ _).1 h).2.2 _ (by simp)).2⟩
    have hhead := (hw _ _ _ ws).1
    have hhead' := (hw _ _ _ wd).1
    have htail := (hw _ _ _ ws).2
    have htail' := (hw _ _ _ wd).2
    apply EqE.app _ _ ws wd
    refine .cons (EqE.app _ (.cons hmk (.cons ha .nil)) hhead hhead') (.cons ?_ .nil)
    have ht2 := (iaPairWSArgs htail).2
    have ht2' := (iaPairWSArgs htail').2
    have ht3 := (iaPairWSArgs ht2).2
    have ht3' := (iaPairWSArgs ht2').2
    exact EqE.app _ (.cons hx (.cons (EqE.app _ (.cons hi (.cons (EqE.app _ (.cons ha (.cons (.refl _) .nil)) ht3 ht3') .nil)) ht2 ht2') .nil)) htail htail'

theorem iaCardCryptogramPrecludesDecline : ∀ {n : Nat} {tr : Trace n} {j : Rat} {s d : Subst}, thy.Admissible tr → s.valuation thy.sig → d.valuation thy.sig → EqE thy.equations thy.sig (s ⟨"MK",.fresh⟩) (d ⟨"MK",.fresh⟩) → EqE thy.equations thy.sig (s ⟨"ATC",.msg⟩) (d ⟨"ATC",.msg⟩) → EqE thy.equations thy.sig (s ⟨"X",.msg⟩) (d ⟨"X",.msg⟩) → EqE thy.equations thy.sig (s ⟨"AIP",.msg⟩) (d ⟨"AIP",.msg⟩) → EqE thy.equations thy.sig (iaMac s) (d ⟨"AC",.msg⟩) → ¬ iaAt tr j (iaEquals "NEq" (iaMac d) (d ⟨"AC",.msg⟩)) := by
    intro n tr j s d had hs hd hm ha hx hi hk
    have he := iaExpectedMacCong s d hs hd hm ha hx hi
    exact iaMACEqualPrecludesDeclineComparison had hd (he.symm.trans hk)

def iaTerminalX (σ : Subst) : Term := exB (σ ⟨"amount", .pub⟩) (exB (exP "Switzerland") (exB (exP "TVR") (exB (exP "CHF") (exB (exP "YYMMDD") (exB (exP "Purchase") (exB (σ ⟨"UN", .msg⟩) (exB (σ ⟨"CVMR", .msg⟩) (σ ⟨"TRMD", .msg⟩))))))))

theorem iaMatchTransactionFields : ∀ s d : Subst, s.valuation thy.sig → d.valuation thy.sig → EqE thy.equations thy.sig (iaTerm s) (iaNoCopyTerm d) → EqE thy.equations thy.sig exAIP (d ⟨"AIP",.msg⟩) ∧ EqE thy.equations thy.sig (iaTerminalX s) (d ⟨"X",.msg⟩) ∧ EqE thy.equations thy.sig (s ⟨"ATC",.msg⟩) (d ⟨"ATC",.msg⟩) ∧ EqE thy.equations thy.sig (s ⟨"AC",.msg⟩) (d ⟨"AC",.msg⟩) := by
    intro s d hs hd h
    obtain ⟨_,ha,_,hx,hatc,hac,_,_⟩ := iaTxnCongParts (iaTxnSorted s hs).1 (iaTxnSorted d hd).2 h
    exact ⟨ha,hx,hatc,hac⟩

theorem iaTerminalExpectedMACExcludesMatch : ∀ {n : Nat} {tr : Trace n} {j : Rat} {s d c : Subst}, thy.Admissible tr → s.valuation thy.sig → d.valuation thy.sig → c.valuation thy.sig → EqE thy.equations thy.sig (iaTerm s) (iaNoCopyTerm d) → EqE thy.equations thy.sig (c ⟨"MK",.fresh⟩) (d ⟨"MK",.fresh⟩) → EqE thy.equations thy.sig (c ⟨"ATC",.msg⟩) (s ⟨"ATC",.msg⟩) → EqE thy.equations thy.sig (c ⟨"X",.msg⟩) (iaTerminalX s) → EqE thy.equations thy.sig (c ⟨"AIP",.msg⟩) exAIP → EqE thy.equations thy.sig (iaMac c) (s ⟨"AC",.msg⟩) → ¬ iaAt tr j (iaEquals "NEq" (iaMac d) (d ⟨"AC",.msg⟩)) := by
    intro n tr j s d c had hs hd hc htx hmk hatc hx ha hp
    obtain ⟨ha',hx',hatc',hp'⟩ := iaMatchTransactionFields s d hs hd htx
    exact iaCardCryptogramPrecludesDecline had hc hd hmk (hatc.trans hatc') (hx.trans hx') (ha.trans ha') (hp.trans hp')

theorem iaCardSessionReadyOnTrace : ∀ {n : Nat} {tr : Trace n} {S trl ns p a k l u v}, tr.toList = trl.map actSet → Run thy.equations thy.sig thy.protocol S trl ns → (∃ f ∈ S, Fact.EqE thy.equations thy.sig (iaPhaseFact "Card_Ready_For_Cryptogram_C8" p a k l [u,v]) f) → ∃ (q : Rat) (σ : Subst), σ.valuation thy.sig ∧ iaAt tr q iaOneCardFact ∧ EqE thy.equations thy.sig p (σ ⟨"PAN",.fresh⟩) ∧ EqE thy.equations thy.sig a (σ ⟨"ATC",.msg⟩) ∧ EqE thy.equations thy.sig k (exKC (iaCardDH σ)) ∧ EqE thy.equations thy.sig l (exKI (iaCardDH σ)) := by
    intro n tr S trl ns p a k l u v htr hr h
    obtain ⟨i,σ,hσ,hOne,hp,ha,hk,hl⟩ := iaCardSessionReady (u := u) (v := v) hr h
    exact ⟨(i : Rat) + 1,σ,hσ,iaAtListToTrace htr hOne,hp,ha,hk,hl⟩

theorem iaShkValuationsAgree : ∀ {S tr ns} {s d : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → s.valuation thy.sig → d.valuation thy.sig → EqE thy.equations thy.sig (s ⟨"PAN",.fresh⟩) (d ⟨"PAN",.fresh⟩) → iaBinaryE S "Shk" (s ⟨"PAN",.fresh⟩) (s ⟨"MK",.fresh⟩) → iaBinaryE S "Shk" (d ⟨"PAN",.fresh⟩) (d ⟨"MK",.fresh⟩) → s ⟨"MK",.fresh⟩ = d ⟨"MK",.fresh⟩ := by
    intro S tr ns s d hrun hs hd he hp hq
    have he' := iaFreshValInject hs hd rfl rfl he
    rw [← he'] at hq
    have hf : ∀ (σ : Subst) (v : Var), σ.valuation thy.sig → v.sort = .fresh → (σ v).isFreshName := by
      intro σ v hσ hv
      obtain ⟨n,hn⟩ := iaFreshValShape σ v hσ hv
      rw [hn]
      rfl
    exact (iaShkUnique hrun _ _ (hf s _ hs rfl) (hf s _ hs rfl) hp).2.2 _ (hf d _ hd rfl) hq

theorem iaPersistentStep : ∀ {S U ρ} {f : Fact}, LStep thy.equations thy.sig thy.protocol S ρ U → f.symbol.persistent = true → f ∈ S → f ∈ U := by
    intro S U ρ f hstep hp hf
    obtain ⟨_,_,_,_,_,he,_,_⟩ := hstep
    rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at he
    have hz : Multiset.count f (lfacts ρ.prems) = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro hm
      exact Bool.noConfusion (by simpa [hp] using (Multiset.mem_filter.mp hm).2 : false = true)
    apply Multiset.mem_coe.mp
    rw [← Multiset.count_pos, he, Multiset.count_add, Multiset.count_sub, hz, Nat.sub_zero]
    have hn := Multiset.count_pos.mpr (Multiset.mem_coe.mpr hf)
    omega

theorem iaPersistentAtPrefix : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ (i : Nat) a, tr[i]? = some a → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term), pre = tr.take i ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ (∀ f ∈ P, f.symbol.persistent = true → f ∈ S) ∧ ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ σ : Subst, σ.valuation thy.sig ∧ FactMultiset.EqE thy.equations thy.sig (↑a) (r.subst σ).acts ∧ ∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro S tr ns h
    induction h with
    | nil => simp
    | @step S tr ns ρ U acts hrun hst hacts hnf ih | @fresh S tr ns ρ U acts z hrun hst hacts hfx hns ih =>
      intro k a hk
      by_cases hk' : k < tr.length
      · rw [List.getElem?_append_left hk'] at hk
        obtain ⟨P, pre, ns', hpre, hP, hp, hr⟩ := ih k a hk
        refine ⟨P, pre, ns', ?_, hP, fun f hf hpers => iaPersistentStep hst hpers (hp f hf hpers), hr⟩
        rw [hpre, List.take_append_of_le_length (Nat.le_of_lt hk')]
      · have hl := (List.getElem?_eq_some_iff.1 hk).choose
        simp only [List.length_append, List.length_singleton] at hl
        have hkk : k = tr.length := by omega
        subst k
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hk
        have hEqA : acts = a := Option.some.inj hk
        subst a
        have hused : ∀ p ∈ ρ.prems, p ∈ S := fun _ hp => hst.mem_prem hp
        have hpersist : ∀ f ∈ S, f.symbol.persistent = true → f ∈ U := fun _ hf hp => iaPersistentStep hst hp hf
        obtain ⟨r, ⟨r₀, hr₀, σ, hσ, rfl⟩, _, hEq, _⟩ := hst
        refine ⟨S, tr, ns, by simp, hrun, hpersist, r₀, hr₀, σ, hσ, hacts ▸ hEq.2.2.1, ?_⟩
        intro p hp
        have hm : p.subst σ ∈ (r₀.subst σ).prems := Multiset.mem_map_of_mem _ hp
        obtain ⟨u, hu, he⟩ := hEq.2.1.symm.mem hm
        exact ⟨u, hused u hu, he⟩

theorem iaShkAgreeAcrossPrefixes : ∀ {S tr ns} {i j : Nat} {a b : List Fact} {s d : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → tr[i]? = some a → tr[j]? = some b → s.valuation thy.sig → d.valuation thy.sig → EqE thy.equations thy.sig (s ⟨"PAN",.fresh⟩) (d ⟨"PAN",.fresh⟩) → (∀ P : List Fact, (∀ f ∈ P, f.symbol.persistent = true → f ∈ S) → iaBinaryE P "Shk" (s ⟨"PAN",.fresh⟩) (s ⟨"MK",.fresh⟩) → iaBinaryE S "Shk" (s ⟨"PAN",.fresh⟩) (s ⟨"MK",.fresh⟩)) := by
    intro S tr ns i j a b s d hrun hi hj hs hd he P hp hShk
    obtain ⟨f,hf,hEq⟩ := hShk
    have hpers : f.symbol.persistent = true := (congrArg FactSymbol.persistent hEq.1).symm
    exact ⟨f,hp f hf hpers,hEq⟩

theorem iaShkUniquenessAcrossStates : ∀ {S tr ns P Q} {s d : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → s.valuation thy.sig → d.valuation thy.sig → EqE thy.equations thy.sig (s ⟨"PAN",.fresh⟩) (d ⟨"PAN",.fresh⟩) → (∀ f ∈ P, f.symbol.persistent = true → f ∈ S) → (∀ f ∈ Q, f.symbol.persistent = true → f ∈ S) → iaBinaryE P "Shk" (s ⟨"PAN",.fresh⟩) (s ⟨"MK",.fresh⟩) → iaBinaryE Q "Shk" (d ⟨"PAN",.fresh⟩) (d ⟨"MK",.fresh⟩) → s ⟨"MK",.fresh⟩ = d ⟨"MK",.fresh⟩ := by
    intro S tr ns P Q s d hr hs hd he hp hq hps hqs
    apply iaShkValuationsAgree hr hs hd he
    · obtain ⟨f,hf,hfe⟩ := hps
      exact ⟨f,hp f hf ((congrArg FactSymbol.persistent hfe.1).symm),hfe⟩
    · obtain ⟨f,hf,hfe⟩ := hqs
      exact ⟨f,hq f hf ((congrArg FactSymbol.persistent hfe.1).symm),hfe⟩

theorem iaCryptogramSourceSuffices : (∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term} {s d : Subst}, thy.Traces tr → thy.Admissible tr → iaOneCard tr → s.valuation thy.sig → d.valuation thy.sig → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → EqE thy.equations thy.sig t (iaTerm s) → EqE thy.equations thy.sig t (iaNoCopyTerm d) → (∀ v ∈ iaIDs, iaAt tr i (iaUnary "Honest" (s v))) → (∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (s v))) → ∃ c : Subst, c.valuation thy.sig ∧ EqE thy.equations thy.sig (c ⟨"MK",.fresh⟩) (d ⟨"MK",.fresh⟩) ∧ EqE thy.equations thy.sig (c ⟨"ATC",.msg⟩) (s ⟨"ATC",.msg⟩) ∧ EqE thy.equations thy.sig (c ⟨"X",.msg⟩) (iaTerminalX s) ∧ EqE thy.equations thy.sig (c ⟨"AIP",.msg⟩) exAIP ∧ EqE thy.equations thy.sig (iaMac c) (s ⟨"AC",.msg⟩)) → thy.AllTraces lemma_issuer_accepts_minimal := by
    intro source
    apply iaFromMACAuthenticity
    rw [iaMACAuthIffNoMismatch]
    intro n tr i j t s d hrun had hone hs hd ha hj ht hdt hh hsafe
    obtain ⟨c,hc,hm,hz,hx,hp,hac⟩ := source hrun had hone hs hd ha hj ht hdt hh hsafe
    exact iaTerminalExpectedMACExcludesMatch had hs hd hc (ht.symm.trans hdt) hm hz hx hp hac

theorem iaDeclineCarriesPersistentKey : ∀ {S tr ns} {i : Nat} {a : List Fact} {t : Term}, Run thy.equations thy.sig thy.protocol S tr ns → tr[i]? = some a → (∃ f ∈ a, Fact.EqE thy.equations thy.sig (iaUnary "IssuerDeclines" t) f) → (∃ σ : Subst, σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaCopyTerm σ)) ∨ (∃ σ : Subst, σ.valuation thy.sig ∧ iaBinaryE S "Shk" (σ ⟨"PAN",.fresh⟩) (σ ⟨"MK",.fresh⟩) ∧ EqE thy.equations thy.sig t (iaNoCopyTerm σ)) := by
    intro S tr ns i a t hrun hi hat
    obtain ⟨f,hf,hfe⟩ := hat
    obtain ⟨P,pre,ns',_,_,hpers,r,hr,σ,hσ,hA,hP⟩ := iaPersistentAtPrefix hrun i a hi
    obtain ⟨g,hg,hfg⟩ := hA.mem (Multiset.mem_coe.mpr hf)
    rw [Rule.subst_acts,Multiset.mem_map] at hg
    obtain ⟨p,hp,rfl⟩ := hg
    have he := hfe.trans hfg
    have hn : p.symbol.name = "IssuerDeclines" := (congrArg FactSymbol.name he.1).symm
    rcases (iaActionRuleOrigin r hr p hp).2.1 hn with rfl | rfl
    · left
      refine ⟨σ,hσ,?_⟩
      simp only [rule_Issuer_Receives_AC_CopyIAD_Failed,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · simp at hn
      · exact (Forall2.cons_iff _).mp he.2 |>.1
    · let key : Fact := ⟨⟨"Shk",true,2⟩,[iaVar "PAN" .fresh,iaVar "MK" .fresh]⟩
      have hm : key ∈ rule_Issuer_Receives_AC_NoCopyIAD_Failed.prems := by decide +kernel
      obtain ⟨q,hq,hEq⟩ := hP key hm
      have hq' : q.symbol.persistent = true := (congrArg FactSymbol.persistent hEq.1).symm
      right
      refine ⟨σ,hσ,⟨q,hpers q hq hq',hEq⟩,?_⟩
      simp only [rule_Issuer_Receives_AC_NoCopyIAD_Failed,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp at hn
      · exact (Forall2.cons_iff _).mp he.2 |>.1
      · simp at hn

def iaAcceptSource {n : Nat} (tr : Trace n) (q : Rat) (σ : Subst) : Prop :=
  ∃ r : Rule, (r = rule_Terminal_Commits_ARQC_C8 ∨ r = rule_Terminal_Commits_TC_C8) ∧ ∀ a ∈ r.acts, iaAt tr q (a.subst σ)

theorem iaAcceptSourceWitness : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ σ : Subst, σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm σ) ∧ iaAcceptSource tr q σ := by
    intro n tr q t htr h
    obtain ⟨r, hr, σ, hσ, ⟨g, hg, he⟩, hrow⟩ := iaTraceActionRow htr h
    have hname : g.symbol.name = "TerminalAccepts" := (congrArg FactSymbol.name he.1).symm
    have casesR := (iaActionRuleOrigin r hr g hg).1 hname
    refine ⟨σ,hσ,?_,r,casesR,hrow⟩
    rcases casesR with rfl | rfl
    all_goals
      simp only [rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
      repeat' rcases hg with hg | hg
    all_goals try simp at hname
    all_goals exact (Forall2.cons_iff _).mp he.2 |>.1

theorem iaAcceptSourceHonest : ∀ {n : Nat} {tr : Trace n} {i : Rat} {s : Subst}, iaAcceptSource tr i s → ∀ v ∈ iaIDs, iaAt tr i (iaUnary "Honest" (s v)) := by
    intro n tr i s h v hv
    obtain ⟨r,hr,hrow⟩ := h
    apply hrow (iaUnary "Honest" (Term.var v))
    simp only [iaIDs,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hr with rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;> decide +kernel

theorem iaSourceAuthenticitySufficient : (∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term} {s d : Subst}, thy.Traces tr → thy.Admissible tr → iaOneCard tr → s.valuation thy.sig → d.valuation thy.sig → iaAcceptSource tr i s → EqE thy.equations thy.sig t (iaTerm s) → EqE thy.equations thy.sig t (iaNoCopyTerm d) → (∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (s v))) → iaAt tr j (iaEquals "NEq" (iaMac d) (d ⟨"AC",.msg⟩)) → EqE thy.equations thy.sig (iaMac d) (d ⟨"AC",.msg⟩)) → thy.AllTraces lemma_issuer_accepts_minimal := by
    classical
    intro hsource
    apply iaAgreementSufficient
    intro n tr i j t htr had hone ha hd
    obtain ⟨s,hs,he,hr⟩ := iaAcceptSourceWitness htr ha
    by_cases hc : ∃ v ∈ iaIDs, ∃ q : Rat, iaAt tr q (iaUnary "Compromise" (s v))
    · obtain ⟨v,hv,q,hvQ⟩ := hc
      obtain ⟨a,hHon,hComp⟩ := iaCompromiseWitnessForID hs hv (iaAcceptSourceHonest hr v hv) hvQ
      exact ⟨a,q,hHon,hComp⟩
    · exfalso
      obtain ⟨d,hd,hed,hneq⟩ := iaDeclineRulesExact htr ha hd
      have hc' : ∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (s v)) := fun v hv q h => hc ⟨v,hv,q,h⟩
      exact iaMACEqualPrecludesDeclineComparison had hd (hsource htr had hone hs hd hr he hed hc' hneq) hneq

theorem iaAcceptCausalSource : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (k : Nat) (P : List Fact) (pre : List (List Fact)) (ns : List Term) (r : Rule) (σ : Subst), q = (k : Rat) + 1 ∧ tr.toList.take k = pre.map actSet ∧ Run thy.equations thy.sig thy.protocol P pre ns ∧ (r = rule_Terminal_Commits_ARQC_C8 ∨ r = rule_Terminal_Commits_TC_C8) ∧ σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm σ) ∧ (∀ g ∈ r.acts, iaAt tr q (g.subst σ)) ∧ (∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u) := by
    intro n tr q t htr h
    obtain ⟨k,P,pre,ns,hq,hpre,hP,r,hr,σ,hσ,⟨g,hg,he⟩,hrow,hprem⟩ := iaTraceActPremises htr h
    have hname : g.symbol.name = "TerminalAccepts" := (congrArg FactSymbol.name he.1).symm
    have casesR := (iaActionRuleOrigin r hr g hg).1 hname
    refine ⟨k,P,pre,ns,r,σ,hq,hpre,hP,casesR,hσ,?_,hrow,hprem⟩
    rcases casesR with rfl | rfl
    all_goals
      simp only [rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hg
      repeat' rcases hg with hg | hg
    all_goals try simp at hname
    all_goals exact (Forall2.cons_iff _).mp he.2 |>.1

def iaSentIssuerPrem (s : Subst) (cid : Term) : Fact := ⟨⟨"Terminal_Sent_Transaction_to_Issuer_C8",false,12⟩,[s ⟨"Terminal",.pub⟩,s ⟨"Issuer",.pub⟩,s ⟨"CA",.pub⟩,iaTerminalX s,exAIP,s ⟨"pubkIssuer",.msg⟩,exP "NoCVM",cid,iaTerm s,s ⟨"channelID",.fresh⟩,exP "Low",s ⟨"DRRE",.msg⟩]⟩

theorem iaAcceptSentPremise : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (k : Nat) (P : List Fact) (pre : List (List Fact)) (ns : List Term) (σ : Subst) (cid : Term), q = (k : Rat) + 1 ∧ tr.toList.take k = pre.map actSet ∧ Run thy.equations thy.sig thy.protocol P pre ns ∧ σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm σ) ∧ iaAcceptSource tr q σ ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaSentIssuerPrem σ cid) u := by
    intro n tr q t hr ha
    obtain ⟨k,P,pre,ns,r,σ,hq,hpre,hP,hR,hσ,ht,hacts,hprem⟩ := iaAcceptCausalSource hr ha
    have hs : iaAcceptSource tr q σ := ⟨r,hR,hacts⟩
    rcases hR with rfl | rfl
    · let f := iaSentIssuerPrem Term.var (exP "ARQC")
      exact ⟨k,P,pre,ns,σ,exP "ARQC",hq,hpre,hP,hσ,ht,hs,hprem f (by decide +kernel)⟩
    · let f := iaSentIssuerPrem Term.var (exP "TC")
      exact ⟨k,P,pre,ns,σ,exP "TC",hq,hpre,hP,hσ,ht,hs,hprem f (by decide +kernel)⟩

theorem iaCausalCryptogramSufficient : (∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term} {s d : Subst} {k : Nat} {P : List Fact} {pre : List (List Fact)} {ns : List Term} {cid : Term}, thy.Traces tr → thy.Admissible tr → iaOneCard tr → s.valuation thy.sig → d.valuation thy.sig → i = (k : Rat) + 1 → tr.toList.take k = pre.map actSet → Run thy.equations thy.sig thy.protocol P pre ns → iaAcceptSource tr i s → (∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaSentIssuerPrem s cid) u) → EqE thy.equations thy.sig t (iaTerm s) → EqE thy.equations thy.sig t (iaNoCopyTerm d) → (∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (s v))) → iaAt tr j (iaEquals "NEq" (iaMac d) (d ⟨"AC",.msg⟩)) → EqE thy.equations thy.sig (iaMac d) (d ⟨"AC",.msg⟩)) → thy.AllTraces lemma_issuer_accepts_minimal := by
    classical
    intro hsource
    apply iaAgreementSufficient
    intro n tr i j t htr had hone ha hd
    obtain ⟨k,P,pre,ns,s,cid,hk,hpre,hP,hs,he,hr,hp⟩ := iaAcceptSentPremise htr ha
    by_cases hc : ∃ v ∈ iaIDs, ∃ q : Rat, iaAt tr q (iaUnary "Compromise" (s v))
    · obtain ⟨v,hv,q,hvQ⟩ := hc
      obtain ⟨a,hHon,hComp⟩ := iaCompromiseWitnessForID hs hv (iaAcceptSourceHonest hr v hv) hvQ
      exact ⟨a,q,hHon,hComp⟩
    · exfalso
      obtain ⟨d,hd,hed,hneq⟩ := iaDeclineRulesExact htr ha hd
      have hc' : ∀ v ∈ iaIDs, ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" (s v)) := fun v hv q h => hc ⟨v,hv,q,h⟩
      exact iaMACEqualPrecludesDeclineComparison had hd (hsource htr had hone hs hd hk hpre hP hr hp he hed hc' hneq) hneq

def iaSentRuleCheck (r : Rule) : Prop := ∀ g ∈ r.concs, g.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8" → r = rule_Terminal_Sends_Transaction_to_Issuer_C8
instance iaDecSentRuleCheck (r : Rule) : Decidable (iaSentRuleCheck r) := by unfold iaSentRuleCheck; infer_instance

theorem iaSentRuleProt : ∀ r ∈ thy.rules, iaSentRuleCheck r := by
    intro r hr
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals decide +kernel

theorem iaSentRuleOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, iaSentRuleCheck r := by
    intro r hr
    rcases (Set.mem_union _ _ _).1 hr with h | h
    · rcases Theory.mem_allRules.mp h with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
      · exact iaSentRuleProt _ h
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · intro g hg hn
        simp [MD.fn,kFact] at hg
        subst g
        simp [kFact] at hn
    · rw [Set.mem_singleton_iff] at h
      subst r
      decide +kernel

theorem iaSentIssuerActualOrigin : ∀ {S tr ns} {s : Subst} {cid : Term}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ f ∈ S, Fact.EqE thy.equations thy.sig (iaSentIssuerPrem s cid) f) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (acts : List Fact) (post : List (List Fact)) (σ : Subst), tr = pre ++ acts :: post ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ σ.valuation thy.sig ∧ (∃ g ∈ rule_Terminal_Sends_Transaction_to_Issuer_C8.concs, Fact.EqE thy.equations thy.sig (iaSentIssuerPrem s cid) (g.subst σ)) ∧ ∀ p ∈ rule_Terminal_Sends_Transaction_to_Issuer_C8.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro S tr ns s cid hr h
    obtain ⟨f,hf,hfe⟩ := h
    obtain ⟨P,pre,ns',acts,post,htr,hP,r,hr',σ,hσ,⟨g,hg,he⟩,ha,hpre⟩ := iaStateSource hr f hf
    have he' := hfe.trans he
    have hn : g.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8" := (congrArg FactSymbol.name he'.1).symm
    have heq := iaSentRuleOrigin r hr' g hg hn
    subst r
    exact ⟨P,pre,ns',acts,post,σ,htr,hP,hσ,⟨g,hg,he'⟩,hpre⟩

theorem iaSentIssuerTxnPreserved : ∀ {s σ : Subst} {cid : Term} {g : Fact}, g ∈ rule_Terminal_Sends_Transaction_to_Issuer_C8.concs → Fact.EqE thy.equations thy.sig (iaSentIssuerPrem s cid) (g.subst σ) → EqE thy.equations thy.sig (iaTerm s) (σ ⟨"transaction",.msg⟩) := by
    intro s σ cid g hg he
    have hname : g.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8" := (congrArg FactSymbol.name he.1).symm
    simp only [rule_Terminal_Sends_Transaction_to_Issuer_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · have h := he.2
      simp only [iaSentIssuerPrem,Fact.subst_args,List.map_cons,List.map_nil,Term.subst_var',Forall2.cons_iff,Forall2.nil_iff] at h
      exact h.2.2.2.2.2.2.2.2.1
    · simp at hname

theorem iaSentIssuerProcessedPredecessor : ∀ {S tr ns} {s : Subst} {cid : Term}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ f ∈ S, Fact.EqE thy.equations thy.sig (iaSentIssuerPrem s cid) f) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (act : List Fact) (post : List (List Fact)) (σ : Subst), tr = pre ++ act :: post ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ σ.valuation thy.sig ∧ EqE thy.equations thy.sig (iaTerm s) (σ ⟨"transaction",.msg⟩) ∧ ∃ f ∈ P, ∃ p ∈ rule_Terminal_Sends_Transaction_to_Issuer_C8.prems, Fact.EqE thy.equations thy.sig (p.subst σ) f := by
    intro S tr ns s cid hr hm
    obtain ⟨P,pre,ns',act,post,σ,ht,hp,hs,⟨g,hg,he⟩,hpre⟩ := iaSentIssuerActualOrigin hr hm
    refine ⟨P,pre,ns',act,post,σ,ht,hp,hs,iaSentIssuerTxnPreserved hg he,?_⟩
    have hnon : ∃ p, p ∈ rule_Terminal_Sends_Transaction_to_Issuer_C8.prems := by
      refine ⟨_, Multiset.mem_coe.mpr List.mem_cons_self⟩
    obtain ⟨p,hp'⟩ := hnon
    obtain ⟨f,hf,hEq⟩ := hpre p hp'
    exact ⟨f,hf,p,hp',hEq⟩

theorem iaTxnProcessedName : ∀ {p f : Fact} {σ : Subst}, p ∈ rule_Terminal_Sends_Transaction_to_Issuer_C8.prems → Fact.EqE thy.equations thy.sig (p.subst σ) f → f.symbol.name = "Terminal_Processed_CVM_C8" := by
    intro p f σ hp he
    simp only [rule_Terminal_Sends_Transaction_to_Issuer_C8, Multiset.mem_coe, List.mem_singleton] at hp
    subst p
    exact (congrArg FactSymbol.name he.1).symm

theorem iaAcceptProcessedOrigin : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre : List (List Fact)) (ns : List Term) (f : Fact), Run thy.equations thy.sig thy.protocol P pre ns ∧ f ∈ P ∧ f.symbol.name = "Terminal_Processed_CVM_C8" ∧ ∃ (k : Nat) (σ : Subst) (p : Fact), q = (k : Rat) + 1 ∧ pre.length < k ∧ σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (σ ⟨"transaction",.msg⟩) ∧ p ∈ rule_Terminal_Sends_Transaction_to_Issuer_C8.prems ∧ Fact.EqE thy.equations thy.sig (p.subst σ) f := by
    intro n tr q t hr ha
    obtain ⟨k,P,pre,ns,s,cid,hk,hpre,hP,hs,he,hsrc,hsent⟩ := iaAcceptSentPremise hr ha
    obtain ⟨P',pre',ns',acts,post,σ,ht,hP',hσ,htx,f,hf,p,hp,hEq⟩ := iaSentIssuerProcessedPredecessor hP hsent
    have hlen := congrArg List.length hpre
    simp only [List.length_take,List.length_map,Vector.length_toList] at hlen
    have hsplit := congrArg List.length ht
    simp only [List.length_append,List.length_cons] at hsplit
    refine ⟨P',pre',ns',f,hP',hf,iaTxnProcessedName hp hEq,k,σ,p,hk,?_,hσ,he.trans htx,hp,hEq⟩
    omega

theorem iaPrefixActionOnTrace : ∀ {n : Nat} {tr : Trace n} {k i : Nat} {pre : List (List Fact)} {f : Fact}, tr.toList.take k = pre.map actSet → iaAtList pre i f → i < k ∧ iaAt tr ((i : Rat) + 1) f := by
    intro n tr k i pre f hp h
    obtain ⟨acts,hi,g,hg,he⟩ := h
    obtain ⟨hi',rfl⟩ := List.getElem?_eq_some_iff.mp hi
    have hLen := congrArg List.length hp
    simp only [List.length_take, Vector.length_toList, List.length_map] at hLen
    have hin : i < n := by omega
    have hik : i < k := by omega
    have hrow : tr.toList[i]? = some (actSet pre[i]) := by
      have hrow := congrArg (fun ys => ys[i]?) hp
      rw [List.getElem?_take, if_pos hik, List.getElem?_map, List.getElem?_eq_getElem hi'] at hrow
      exact hrow
    rw [List.getElem?_eq_getElem (by simpa using hin),Vector.getElem_toList] at hrow
    refine ⟨hik,⟨i+1,⟨by omega, by omega⟩,by push_cast; rfl⟩,g,⟨i,hin,rfl,?_⟩,he⟩
    rw [Option.some.inj hrow]
    exact Multiset.mem_coe.mpr hg

def iaProcessedRuleCheck (r : Rule) : Prop := ∀ g ∈ r.concs, g.symbol.name = "Terminal_Processed_CVM_C8" → r ∈ [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8]
instance iaDecProcessedRuleCheck (r : Rule) : Decidable (iaProcessedRuleCheck r) := by unfold iaProcessedRuleCheck; infer_instance

theorem iaProcessedRuleProt : ∀ r ∈ thy.rules, iaProcessedRuleCheck r := by
    intro r hr
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals decide +kernel

theorem iaProcessedRuleOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, iaProcessedRuleCheck r := by
    intro r hr
    rcases (Set.mem_union _ _ _).1 hr with h | h
    · rcases Theory.mem_allRules.mp h with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
      · exact iaProcessedRuleProt _ h
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · intro g hg hn
        simp [MD.fn,kFact] at hg
        subst g
        simp [kFact] at hn
    · rw [Set.mem_singleton_iff] at h
      subst r
      decide +kernel

theorem iaProcessedActualOrigin : ∀ {S tr ns} {f : Fact}, Run thy.equations thy.sig thy.protocol S tr ns → f ∈ S → f.symbol.name = "Terminal_Processed_CVM_C8" → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (acts : List Fact) (post : List (List Fact)) (r : Rule) (σ : Subst), tr = pre ++ acts :: post ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ r ∈ [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8] ∧ σ.valuation thy.sig ∧ (∃ g ∈ r.concs, Fact.EqE thy.equations thy.sig f (g.subst σ)) ∧ ∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro S tr ns f hr hf hn
    obtain ⟨P,pre,ns',acts,post,htr,hP,r,hr',σ,hσ,⟨g,hg,he⟩,ha,hpre⟩ := iaStateSource hr f hf
    have hn' := (congrArg FactSymbol.name he.1).symm.trans hn
    exact ⟨P,pre,ns',acts,post,r,σ,htr,hP,iaProcessedRuleOrigin r hr' g hg hn',hσ,⟨g,hg,he⟩,hpre⟩

theorem iaFactArgEq : ∀ {f g : Fact} {i : Nat} {a b : Term}, Fact.EqE thy.equations thy.sig f g → f.args[i]? = some a → g.args[i]? = some b → EqE thy.equations thy.sig a b := by
    intro f g i a b he ha hb
    obtain ⟨ha',rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hb',rfl⟩ := List.getElem?_eq_some_iff.mp hb
    exact he.2.get ha' hb'

theorem iaProcessedPredecessorPreservesTransaction : ∀ {r : Rule} {g : Fact} {σ : Subst}, r ∈ [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8] → g ∈ r.concs → ∃ p ∈ r.prems, p.symbol.name = "Terminal_Ready_For_CVM_C8" ∧ (p.subst σ).args[8]? = (g.subst σ).args[8]? := by
    intro r g σ hr hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals
      simp only [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      exact ⟨_,Multiset.mem_coe.mpr List.mem_cons_self,rfl,rfl⟩

theorem iaProcessedToReadyTransaction : ∀ {S tr ns} {f : Fact} {t : Term}, Run thy.equations thy.sig thy.protocol S tr ns → f ∈ S → f.symbol.name = "Terminal_Processed_CVM_C8" → f.args[8]? = some t → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (u : Fact) (t' : Term), pre.length < tr.length ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ u ∈ P ∧ u.symbol.name = "Terminal_Ready_For_CVM_C8" ∧ u.args[8]? = some t' ∧ EqE thy.equations thy.sig t t' := by
    intro S tr ns f t hr hf hn ht
    obtain ⟨P,pre,ns',acts,post,r,σ,he,hp,hR,hσ,⟨g,hg,hfg⟩,hpre⟩ := iaProcessedActualOrigin hr hf hn
    obtain ⟨p,hpm,hpn,hp8⟩ := iaProcessedPredecessorPreservesTransaction (σ := σ) hR hg
    obtain ⟨u,hu,hpu⟩ := hpre p hpm
    have hfst := (List.getElem?_eq_some_iff.mp ht).choose
    have hl : f.args.length = (g.subst σ).args.length := hfg.2.length_eq
    have hl' : (p.subst σ).args.length = u.args.length := hpu.2.length_eq
    have hg' : 8 < (g.subst σ).args.length := by omega
    let v := (g.subst σ).args[8]'hg'
    have hv : (g.subst σ).args[8]? = some v := List.getElem?_eq_getElem hg'
    have hpp : (p.subst σ).args[8]? = some v := hp8.trans hv
    have hp' := (List.getElem?_eq_some_iff.mp hpp).choose
    have hu' : 8 < u.args.length := by omega
    refine ⟨P,pre,ns',u,u.args[8],?_,hp,hu,(congrArg FactSymbol.name hpu.1).symm.trans hpn,List.getElem?_eq_getElem hu',?_⟩
    · rw [he]; simp
    · exact (iaFactArgEq hfg ht hv).trans (iaFactArgEq hpu hpp (List.getElem?_eq_getElem hu'))

theorem iaAcceptReadyTransaction : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre : List (List Fact)) (ns : List Term) (u : Fact) (t' : Term) (k : Nat), q = (k : Rat) + 1 ∧ pre.length < k ∧ Run thy.equations thy.sig thy.protocol P pre ns ∧ u ∈ P ∧ u.symbol.name = "Terminal_Ready_For_CVM_C8" ∧ u.args[8]? = some t' ∧ EqE thy.equations thy.sig t t' := by
    intro n tr q t htr h
    obtain ⟨S,trl,ns,f,hS,hf,hn,k,σ,p,hq,hk,hσ,ht,hp,hEq⟩ := iaAcceptProcessedOrigin htr h
    simp only [rule_Terminal_Sends_Transaction_to_Issuer_C8,Multiset.mem_coe,List.mem_singleton] at hp
    subst p
    have hlen : f.args.length = 13 := hEq.2.length_eq.symm
    have hf' : 8 < f.args.length := by omega
    have ht' := iaFactArgEq hEq (i := 8) (a := σ ⟨"transaction",.msg⟩) rfl (List.getElem?_eq_getElem hf')
    obtain ⟨P,pre,ns',u,t',hlt,hP,hu,hu',hu8,he⟩ := iaProcessedToReadyTransaction hS hf hn (List.getElem?_eq_getElem hf')
    exact ⟨P,pre,ns',u,t',k,hq,Nat.lt_trans hlt hk,hP,hu,hu',hu8,ht.trans (ht'.trans he)⟩

def iaReadyRuleCheck (r : Rule) : Prop := ∀ g ∈ r.concs, g.symbol.name = "Terminal_Ready_For_CVM_C8" → r ∈ [rule_Terminal_Receives_AC_CopyIAD_C8, rule_Terminal_Receives_AC_NoCopyIAD_C8]
instance iaDecReadyRuleCheck (r : Rule) : Decidable (iaReadyRuleCheck r) := by unfold iaReadyRuleCheck; infer_instance

theorem iaReadyRuleProt : ∀ r ∈ thy.rules, iaReadyRuleCheck r := by
    intro r hr
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals decide +kernel

theorem iaReadyRuleOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, iaReadyRuleCheck r := by
    intro r hr
    rcases (Set.mem_union _ _ _).1 hr with h | h
    · rcases Theory.mem_allRules.mp h with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
      · exact iaReadyRuleProt _ h
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · intro g hg hn
        simp [MD.fn,kFact] at hg
        subst g
        simp [kFact] at hn
    · rw [Set.mem_singleton_iff] at h
      subst r
      decide +kernel

theorem iaReadyActualOrigin : ∀ {S tr ns} {f : Fact}, Run thy.equations thy.sig thy.protocol S tr ns → f ∈ S → f.symbol.name = "Terminal_Ready_For_CVM_C8" → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (acts : List Fact) (post : List (List Fact)) (r : Rule) (σ : Subst), tr = pre ++ acts :: post ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ r ∈ [rule_Terminal_Receives_AC_CopyIAD_C8,rule_Terminal_Receives_AC_NoCopyIAD_C8] ∧ σ.valuation thy.sig ∧ (∃ g ∈ r.concs, Fact.EqE thy.equations thy.sig f (g.subst σ)) ∧ ∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro S tr ns f hr hf hn
    obtain ⟨P,pre,ns',acts,post,htr,hP,r,hr',σ,hσ,⟨g,hg,he⟩,ha,hpre⟩ := iaStateSource hr f hf
    have hn' := (congrArg FactSymbol.name he.1).symm.trans hn
    exact ⟨P,pre,ns',acts,post,r,σ,htr,hP,iaReadyRuleOrigin r hr' g hg hn',hσ,⟨g,hg,he⟩,hpre⟩

theorem iaAcceptNoCopyPredecessor : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre : List (List Fact)) (ns : List Term) (σ : Subst) (g : Fact) (tx : Term), Run thy.equations thy.sig thy.protocol P pre ns ∧ σ.valuation thy.sig ∧ g ∈ rule_Terminal_Receives_AC_NoCopyIAD_C8.concs ∧ (g.subst σ).args[8]? = some tx ∧ EqE thy.equations thy.sig t tx ∧ ∀ p ∈ rule_Terminal_Receives_AC_NoCopyIAD_C8.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro n tr q t htr ha
    obtain ⟨s,hs,hsEq⟩ := iaAcceptTerm htr ha
    obtain ⟨S,trl,ns,f,t',k,_,_,hr,hf,hn,h8,ht⟩ := iaAcceptReadyTransaction htr ha
    obtain ⟨P,pre,ns',acts,post,r,σ,htrl,hP,hR,hσ,⟨g,hg,hfg⟩,hp⟩ := iaReadyActualOrigin hr hf hn
    have hlen := hfg.2.length_eq
    have h8' := (List.getElem?_eq_some_iff.mp h8).choose
    have h8g : 8 < (g.subst σ).args.length := by omega
    let u := (g.subst σ).args[8]'h8g
    have hu : (g.subst σ).args[8]? = some u := List.getElem?_eq_getElem h8g
    have het := ht.trans (iaFactArgEq hfg h8 hu)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
    rcases hR with rfl | rfl
    · exfalso
      simp only [rule_Terminal_Receives_AC_CopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      have hm := Model.eval_sound exModelSound (fun _ _ => false) (hsEq.symm.trans het)
      change exEvalModel.eval _ (exB _ (exB exAIP _)) = exEvalModel.eval _ (exB _ (exB (exB _ (exP "CopyIAD")) _)) at hm
      have hh := (iaModelPairArgs (iaModelPairArgs (iaModelPairArgs hm).2).1).2
      have hh' := congrFun hh 11
      change false = true at hh'
      contradiction
    · exact ⟨P,pre,ns',σ,g,u,hP,hσ,hg,hu,het,hp⟩

theorem iaAcceptNoCopyInputPremise : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre : List (List Fact)) (ns : List Term) (σ : Subst) (g p u : Fact) (tx : Term), Run thy.equations thy.sig thy.protocol P pre ns ∧ σ.valuation thy.sig ∧ g ∈ rule_Terminal_Receives_AC_NoCopyIAD_C8.concs ∧ (g.subst σ).args[8]? = some tx ∧ EqE thy.equations thy.sig t tx ∧ p ∈ rule_Terminal_Receives_AC_NoCopyIAD_C8.prems ∧ p.symbol.name = "In" ∧ u ∈ P ∧ Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro n tr q t hr ha
    obtain ⟨P,pre,ns,σ,g,tx,hP,hσ,hg,htx,he,hprem⟩ := iaAcceptNoCopyPredecessor hr ha
    have h : ∃ p ∈ rule_Terminal_Receives_AC_NoCopyIAD_C8.prems, p.symbol.name = "In" := by
      refine ⟨_,Multiset.mem_coe.mpr (List.mem_cons_of_mem _ List.mem_cons_self),rfl⟩
    obtain ⟨p,hp,hn⟩ := h
    obtain ⟨u,hu,heq⟩ := hprem p hp
    exact ⟨P,pre,ns,σ,g,p,u,tx,hP,hσ,hg,htx,he,hp,hn,hu,heq⟩

def iaNoCopyReadyTxn (s : Subst) : Term := iaTxn (s ⟨"PAN",.fresh⟩) (exB (s ⟨"AIP_Data1",.msg⟩) (exP "NoCopyIAD")) (s ⟨"CVM",.msg⟩) (iaTerminalX s) (s ⟨"ATC",.msg⟩) (s ⟨"AC",.msg⟩) (s ⟨"IAD",.msg⟩) (exP "C8")

def iaMacDetail (s : Subst) (cv : Var) : Term :=
  let aip := exB (s ⟨"AIP_Data1",.msg⟩) (exP "NoCopyIAD")
  let h := exHash (exB (s ⟨"PAN",.fresh⟩) (exB (s ⟨"expDate",.msg⟩) aip))
  let tail := exB (s cv) (exB (s ⟨"IAD",.msg⟩) h)
  exB (s ⟨"UN",.msg⟩) (exB (s ⟨"DRRE",.msg⟩) (exB (s ⟨"CID",.msg⟩) (exB (s ⟨"ATC",.msg⟩) tail)))

def iaNoCopyACInput (s : Subst) : Term :=
  let k := s ⟨"SKi",.msg⟩
  let ac := s ⟨"AC",.msg⟩
  let inner := exMac k (exB (exP "0000") (exB (iaTerminalX s) (iaMacDetail s ⟨"CVM",.msg⟩)))
  let outer := exMac k (exB (exP "0000") (exB ac inner))
  exB (s ⟨"CID",.msg⟩) (exB (s ⟨"ATC",.msg⟩) (exB (s ⟨"CVM",.msg⟩) (exB ac (exB (s ⟨"IAD",.msg⟩) outer))))

def iaInE (S : List Fact) (t : Term) : Prop := ∃ f ∈ S, Fact.EqE thy.equations thy.sig (exIn t) f

def iaACResponseInst (s : Subst) : Fact := ⟨⟨"Terminal_Sent_GenerateAC_C8",false,13⟩,[s ⟨"Terminal",.pub⟩,s ⟨"PAN",.fresh⟩,s ⟨"Issuer",.pub⟩,s ⟨"CA",.pub⟩,iaTerminalX s,exB (s ⟨"AIP_Data1",.msg⟩) (exP "NoCopyIAD"),s ⟨"pubkIssuer",.msg⟩,s ⟨"acType",.msg⟩,s ⟨"CVM2",.msg⟩,s ⟨"SKc",.msg⟩,s ⟨"SKi",.msg⟩,s ⟨"expDate",.msg⟩,s ⟨"DRRE",.msg⟩]⟩

theorem iaAcceptACInputs : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre : List (List Fact)) (ns : List Term) (σ : Subst), Run thy.equations thy.sig thy.protocol P pre ns ∧ σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyReadyTxn σ) ∧ iaInE P (iaNoCopyACInput σ) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaACResponseInst σ) u := by
    intro n tr q t hr ha
    obtain ⟨P,pre,ns,σ,g,tx,hP,hσ,hg,htx,he,hprem⟩ := iaAcceptNoCopyPredecessor hr ha
    simp only [rule_Terminal_Receives_AC_NoCopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
    subst g
    have e : some (iaNoCopyReadyTxn σ) = some tx := htx
    have et := Option.some.inj e
    subst tx
    refine ⟨P,pre,ns,σ,hP,hσ,he,?_,?_⟩
    · have hm : exIn (iaNoCopyACInput Term.var) ∈ rule_Terminal_Receives_AC_NoCopyIAD_C8.prems := by decide +kernel
      exact hprem _ hm
    · have hm : iaACResponseInst Term.var ∈ rule_Terminal_Receives_AC_NoCopyIAD_C8.prems := by decide +kernel
      exact hprem _ hm

def iaInRuleCheck (r : Rule) : Prop := ∀ g ∈ r.concs, g.symbol.name = "In" → r = MD.inn
instance iaDecInRuleCheck (r : Rule) : Decidable (iaInRuleCheck r) := by unfold iaInRuleCheck; infer_instance

def iaKnowE (S : List Fact) (t : Term) : Prop := ∃ f ∈ S, Fact.EqE thy.equations thy.sig (kFact t) f

theorem iaInRuleProt : ∀ r ∈ thy.rules, iaInRuleCheck r := by
    intro r hr
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals decide +kernel

theorem iaInRuleOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, iaInRuleCheck r := by
    intro r hr
    rcases (Set.mem_union _ _ _).1 hr with h | h
    · rcases Theory.mem_allRules.mp h with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
      · exact iaInRuleProt _ h
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · intro g hg hn
        simp [MD.fn,kFact] at hg
        subst g
        simp [kFact] at hn
    · rw [Set.mem_singleton_iff] at h
      subst r
      decide +kernel

theorem iaInKnowledgeSource : ∀ {S tr ns t}, Run thy.equations thy.sig thy.protocol S tr ns → iaInE S t → iaKnowE S t := by
    intro S tr ns t hr
    induction hr with
    | nil => simp [iaInE]
    | step acts hrun hst hacts hnf ih | fresh acts _ hrun hst hacts _ _ ih =>
      rintro ⟨f,hf,hfe⟩
      rcases hst.mem_succ hf with hf | hf
      · obtain ⟨g,hg,hge⟩ := ih ⟨f,hf,hfe⟩
        exact ⟨g,iaPersistentStep hst (congrArg FactSymbol.persistent hge.1).symm hg,hge⟩
      · have hm := hst
        obtain ⟨_,⟨r,hr,σ,hσ,rfl⟩,_,he,_⟩ := hm
        obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem hf
        rw [Rule.subst_concs,Multiset.mem_map] at hg
        obtain ⟨p,hp,rfl⟩ := hg
        have hu := hfe.trans hfg
        have hn : p.symbol.name = "In" := (congrArg FactSymbol.name hu.1).symm
        have hr' := iaInRuleOrigin r hr p hp hn
        subst r
        simp only [MD.inn,Multiset.mem_singleton] at hp
        subst p
        have ht : EqE thy.equations thy.sig t (σ ⟨"x.0",.msg⟩) := (Forall2.cons_iff _).mp hu.2 |>.1
        have hk : kFact (σ ⟨"x.0",.msg⟩) ∈ (MD.inn.subst σ).prems := Multiset.mem_singleton_self _
        obtain ⟨u,hu,huE⟩ := he.2.1.symm.mem hk
        have hp : u.symbol.persistent = true := (congrArg FactSymbol.persistent huE.1).symm
        exact ⟨u,iaPersistentStep hst hp (hst.mem_prem hu),(show Fact.EqE thy.equations thy.sig (kFact t) (kFact (σ ⟨"x.0",.msg⟩)) from ⟨rfl,.cons ht .nil⟩).trans huE⟩

def iaTermStages : List String := ["Terminal_Sent_GenerateAC_C8", "Terminal_Ready_For_Cryptogram_C8", "Terminal_Sent_ReadRecord_C8", "Terminal_Sent_ERRD_C8", "Terminal_Received_GPO_Resonondse_C8", "Terminal_Sent_GPO_C8"]

def iaTermProducer (s : String) : List Rule :=
  if s = "Terminal_Sent_GenerateAC_C8" then [rule_Terminal_Sends_GenerateAC_C8]
  else if s = "Terminal_Ready_For_Cryptogram_C8" then [rule_Terminal_Receives_Records_LocalAuth_C8,rule_Terminal_Receives_Records_NoLocalAuth_C8]
  else if s = "Terminal_Sent_ReadRecord_C8" then [rule_Terminal_Sends_ReadRecord_C8]
  else if s = "Terminal_Sent_ERRD_C8" then [rule_Terminal_Sends_RRP_C8]
  else if s = "Terminal_Received_GPO_Resonondse_C8" then [rule_Terminal_Receives_GPO_Respondse_C8]
  else [rule_Terminal_Sends_GPO_C8]

def iaTermStageCert (r : Rule) : Prop := ∀ f ∈ r.concs, ∀ s ∈ iaTermStages, f.symbol.name = s → r ∈ iaTermProducer s
instance iaDecTermStageCert (r : Rule) : Decidable (iaTermStageCert r) := by unfold iaTermStageCert; infer_instance

def iaMsgV (σ : Subst) (v : String) := σ ⟨v,.msg⟩
def iaPubV (σ : Subst) (v : String) := σ ⟨v,.pub⟩
def iaFreshV (σ : Subst) (v : String) := σ ⟨v,.fresh⟩
def iaTermStageFact (s : String) (args : List Term) : Fact := ⟨⟨s,false,args.length⟩,args⟩

theorem iaTermStageProt : ∀ r ∈ thy.rules, iaTermStageCert r := by
    intro r hr
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals decide +kernel

theorem iaTermStageCertAll : ∀ r ∈ thy.protocol ∪ {freshRule}, iaTermStageCert r := by
    intro r hr
    rcases (Set.mem_union _ _ _).1 hr with h | h
    · rcases Theory.mem_allRules.mp h with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
      · exact iaTermStageProt _ h
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · intro g hg s hsm hn
        simp [MD.fn,kFact] at hg
        subst g
        simp only [iaTermStages,List.mem_cons,List.not_mem_nil,or_false] at hsm
        rcases hsm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kFact] at hn
    · rw [Set.mem_singleton_iff] at h
      subst r
      decide +kernel

theorem iaTermStageOrigin : ∀ {S tr ns} {name : String} {args : List Term}, Run thy.equations thy.sig thy.protocol S tr ns → name ∈ iaTermStages → (∃ f ∈ S, Fact.EqE thy.equations thy.sig (iaTermStageFact name args) f) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (acts : List Fact) (post : List (List Fact)) (r : Rule) (σ : Subst), tr = pre ++ acts :: post ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ r ∈ iaTermProducer name ∧ σ.valuation thy.sig ∧ (∃ g ∈ r.concs, Fact.EqE thy.equations thy.sig (iaTermStageFact name args) (g.subst σ)) ∧ FactMultiset.EqE thy.equations thy.sig (↑acts) (r.subst σ).acts ∧ ∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro S tr ns name args hr hn hf
    obtain ⟨f,hf,hfE⟩ := hf
    obtain ⟨P,pre,ns',acts,post,htr,hP,r,hr',σ,hσ,⟨g,hg,he⟩,ha,hpre⟩ := iaStateSource hr f hf
    have h := hfE.trans he
    have hg' : g.symbol.name = name := (congrArg FactSymbol.name h.1).symm
    exact ⟨P,pre,ns',acts,post,r,σ,htr,hP,iaTermStageCertAll r hr' g hg name hn hg',hσ,⟨g,hg,h⟩,ha,hpre⟩

def iaReadyCrypt (s : Subst) : Fact := iaTermStageFact "Terminal_Ready_For_Cryptogram_C8" [iaPubV s "Terminal",iaFreshV s "PAN",iaPubV s "Issuer",iaPubV s "CA",iaMsgV s "AIP",iaMsgV s "pubkIssuer",iaMsgV s "UN",iaMsgV s "SKc",iaMsgV s "SKi",iaMsgV s "expDate",iaMsgV s "DRRE"]
def iaXSameCVM (s : Subst) : Term := iaTerminalX (fun v => if v = ⟨"CVMR",.msg⟩ ∨ v = ⟨"TRMD",.msg⟩ then iaMsgV s "CVM" else s v)
def iaSentACFact (s : Subst) : Fact := iaTermStageFact "Terminal_Sent_GenerateAC_C8" [iaPubV s "Terminal",iaFreshV s "PAN",iaPubV s "Issuer",iaPubV s "CA",iaXSameCVM s,iaMsgV s "AIP",iaMsgV s "pubkIssuer",iaMsgV s "acType",iaMsgV s "CVM",iaMsgV s "SKc",iaMsgV s "SKi",iaMsgV s "expDate",iaMsgV s "DRRE"]
def iaAIP (s : Subst) : Term := exB (iaMsgV s "AIP_Data1") (exP "NoCopyIAD")
def iaRecAIP (s : Subst) (mode : String) : Term := exB (exP mode) (iaMsgV s "AIP_Data2")
def iaReadyRecordFact (s : Subst) (mode : String) : Fact := iaTermStageFact "Terminal_Ready_For_Cryptogram_C8" [iaPubV s "Terminal",iaFreshV s "PAN",iaPubV s "Issuer",iaPubV s "CA",iaRecAIP s mode,iaMsgV s "pubkIssuer",iaMsgV s "UN",iaMsgV s "SKc",iaMsgV s "SKi",iaMsgV s "expDate",iaMsgV s "DRRE"]
def iaTerminalCertBody (s : Subst) : Term := exB (exP "14") (exB (exHash (exB (iaFreshV s "PAN") (exB (iaMsgV s "expDate") (iaRecAIP s "LocalAuth")))) (iaMsgV s "QC"))
def iaReadRecordTerm (s : Subst) : Fact := iaTermStageFact "Terminal_Sent_ReadRecord_C8" [iaPubV s "Terminal",iaRecAIP s "LocalAuth",exExp (iaMsgV s "QC") (iaMsgV s "r"),iaMsgV s "dT",iaMsgV s "r",iaMsgV s "SKc",iaMsgV s "SKi",iaMsgV s "UN",iaMsgV s "DRRE"]

theorem iaACTerminalRecordPredecessor : ∀ {S tr ns} {s : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaACResponseInst s) u) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (σ : Subst), (∃ tail, tr = pre ++ tail) ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ σ.valuation thy.sig ∧ Fact.EqE thy.equations thy.sig (iaACResponseInst s) (iaSentACFact σ) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaReadyCrypt σ) u := by
    intro S tr ns s hrun hs
    obtain ⟨P,pre,ns',act,post,r,σ,htr,hP,hr,hσ,⟨g,hg,he⟩,ha,hprem⟩ := iaTermStageOrigin (name := "Terminal_Sent_GenerateAC_C8") (args := (iaACResponseInst s).args) hrun (by decide) hs
    change r ∈ [rule_Terminal_Sends_GenerateAC_C8] at hr
    simp only [List.mem_singleton] at hr
    subst r
    have hname := (congrArg FactSymbol.name he.1).symm
    simp only [rule_Terminal_Sends_GenerateAC_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · simp [iaACResponseInst, iaTermStageFact] at hname
    · exact ⟨P,pre,ns',σ,⟨act::post,htr⟩,hP,hσ,he,hprem (iaReadyCrypt Term.var) (by decide +kernel)⟩

theorem iaPairDifferentHead : ∀ {a b : Const} {x y : Term}, a ≠ b → ¬ EqE thy.equations thy.sig (exB (.const a) x) (exB (.const b) y) := by
    intro a b x y hab he
    let c : Const → Nat → Bool := fun d _ => decide (d = a)
    have ht := Model.eval_sound (iaConstSound c) (fun _ _ => false) he
    have h0 := congrFun ht 0
    change decide (a = a) = decide (b = a) at h0
    have hba : b ≠ a := Ne.symm hab
    simp [hba] at h0

theorem iaRecordLocalPredecessor : ∀ {S tr ns} {s : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → EqE thy.equations thy.sig (iaMsgV s "AIP") exAIP → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaReadyCrypt s) u) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (acts : List Fact) (post : List (List Fact)) (σ : Subst), tr = pre ++ acts :: post ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ σ.valuation thy.sig ∧ Fact.EqE thy.equations thy.sig (iaReadyCrypt s) (iaReadyRecordFact σ "LocalAuth") ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaReadRecordTerm σ) u) ∧ FactMultiset.EqE thy.equations thy.sig (↑acts) (rule_Terminal_Receives_Records_LocalAuth_C8.subst σ).acts ∧ ∀ p ∈ rule_Terminal_Receives_Records_LocalAuth_C8.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u := by
    intro S tr ns s hr hAIP hin
    obtain ⟨P,pre,ns',acts,post,r,σ,htr,hP,hR,hσ,⟨g,hg,he⟩,hact,hprem⟩ := iaTermStageOrigin (name := "Terminal_Ready_For_Cryptogram_C8") (args := (iaReadyCrypt s).args) hr (by decide) hin
    change r ∈ [rule_Terminal_Receives_Records_LocalAuth_C8,rule_Terminal_Receives_Records_NoLocalAuth_C8] at hR
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
    rcases hR with rfl | rfl
    · simp only [rule_Terminal_Receives_Records_LocalAuth_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      exact ⟨P,pre,ns',acts,post,σ,htr,hP,hσ,he,hprem (iaReadRecordTerm Term.var) (by decide +kernel),hact,hprem⟩
    · simp only [rule_Terminal_Receives_Records_NoLocalAuth_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      have hh : EqE thy.equations thy.sig (iaMsgV s "AIP") (iaRecAIP σ "NoLocalAuth") := iaFactArgEq he (i := 4) rfl rfl
      exact (iaPairDifferentHead (by decide : Const.pub "LocalAuth" ≠ .pub "NoLocalAuth") (hAIP.symm.trans hh)).elim

theorem iaPrefixRefine : ∀ {n k : Nat} {tr : Trace n} {pre pre' : List (List Fact)}, tr.toList.take k = pre.map actSet → (∃ tail, pre = pre' ++ tail) → tr.toList.take pre'.length = pre'.map actSet := by
    intro n k tr pre pre' hpre h
    obtain ⟨tail,rfl⟩ := h
    have e := congrArg (List.take pre'.length) hpre
    rw [List.take_take,← List.map_take] at e
    have hlen := congrArg List.length hpre
    simp only [List.length_take,List.length_map,List.length_append] at hlen
    have hle : pre'.length ≤ k := by omega
    simpa [Nat.min_eq_left hle] using e

theorem iaProcessedTxnCausal : ∀ {S tr ns} {f : Fact} {t : Term}, Run thy.equations thy.sig thy.protocol S tr ns → f ∈ S → f.symbol.name = "Terminal_Processed_CVM_C8" → f.args[8]? = some t → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (u : Fact) (t' : Term), (∃ tail, tr = pre ++ tail) ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ u ∈ P ∧ u.symbol.name = "Terminal_Ready_For_CVM_C8" ∧ u.args[8]? = some t' ∧ EqE thy.equations thy.sig t t' := by
    intro S tr ns f t hr hf hn ht
    obtain ⟨P,pre,ns',acts,post,r,σ,he,hp,hR,hσ,⟨g,hg,hfg⟩,hpre⟩ := iaProcessedActualOrigin hr hf hn
    obtain ⟨p,hpm,hpn,hp8⟩ := iaProcessedPredecessorPreservesTransaction (σ := σ) hR hg
    obtain ⟨u,hu,hpu⟩ := hpre p hpm
    have hfst := (List.getElem?_eq_some_iff.mp ht).choose
    have hl : f.args.length = (g.subst σ).args.length := hfg.2.length_eq
    have hl' : (p.subst σ).args.length = u.args.length := hpu.2.length_eq
    have hg' : 8 < (g.subst σ).args.length := by omega
    let v := (g.subst σ).args[8]'hg'
    have hv : (g.subst σ).args[8]? = some v := List.getElem?_eq_getElem hg'
    have hpp : (p.subst σ).args[8]? = some v := hp8.trans hv
    have hp' := (List.getElem?_eq_some_iff.mp hpp).choose
    have hu' : 8 < u.args.length := by omega
    refine ⟨P,pre,ns',u,u.args[8],⟨acts::post,he⟩,hp,hu,(congrArg FactSymbol.name hpu.1).symm.trans hpn,List.getElem?_eq_getElem hu',?_⟩
    exact (iaFactArgEq hfg ht hv).trans (iaFactArgEq hpu hpp (List.getElem?_eq_getElem hu'))

theorem iaAcceptReadyCausal : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre : List (List Fact)) (ns : List Term) (u : Fact) (t' : Term) (s : Subst), tr.toList.take pre.length = pre.map actSet ∧ Run thy.equations thy.sig thy.protocol P pre ns ∧ u ∈ P ∧ u.symbol.name = "Terminal_Ready_For_CVM_C8" ∧ u.args[8]? = some t' ∧ EqE thy.equations thy.sig t t' ∧ s.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm s) ∧ iaAcceptSource tr q s := by
    intro n tr q t hr ha
    obtain ⟨k,S,trS,ns,s,cid,hq,htake,hS,hs,het,hsrc,hsent⟩ := iaAcceptSentPremise hr ha
    obtain ⟨R,trR,ns',acts,post,σ,htr,hR,hσ,hTx,f,hf,p,hp,hEq⟩ := iaSentIssuerProcessedPredecessor hS hsent
    have hn := iaTxnProcessedName hp hEq
    simp only [rule_Terminal_Sends_Transaction_to_Issuer_C8,Multiset.mem_coe,List.mem_singleton] at hp
    subst p
    have hlen : f.args.length = 13 := hEq.2.length_eq.symm
    have hf' : 8 < f.args.length := by omega
    have ht' := iaFactArgEq hEq (i := 8) (a := σ ⟨"transaction",.msg⟩) rfl (List.getElem?_eq_getElem hf')
    obtain ⟨P,pre,ns'',u,t',hp,hP,hu,hu',hu8,he⟩ := iaProcessedTxnCausal hR hf hn (List.getElem?_eq_getElem hf')
    have htR := iaPrefixRefine htake ⟨acts::post,htr⟩
    exact ⟨P,pre,ns'',u,t',s,iaPrefixRefine htR hp,hP,hu,hu',hu8,het.trans (hTx.trans (ht'.trans he)),hs,het,hsrc⟩

theorem iaAcceptACInputsCausal : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre : List (List Fact)) (ns : List Term) (s σ : Subst), tr.toList.take pre.length = pre.map actSet ∧ Run thy.equations thy.sig thy.protocol P pre ns ∧ s.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm s) ∧ iaAcceptSource tr q s ∧ σ.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyReadyTxn σ) ∧ iaKnowE P (iaNoCopyACInput σ) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaACResponseInst σ) u := by
    intro n tr q t htr ha
    obtain ⟨S,trl,ns,f,t',s,htake,hr,hf,hn,h8,ht,hs,hsEq,hsrc⟩ := iaAcceptReadyCausal htr ha
    obtain ⟨P,pre,ns',acts,post,r,σ,htrl,hP,hR,hσ,⟨g,hg,hfg⟩,hp⟩ := iaReadyActualOrigin hr hf hn
    have hlen := hfg.2.length_eq
    have h8' := (List.getElem?_eq_some_iff.mp h8).choose
    have h8g : 8 < (g.subst σ).args.length := by omega
    let u := (g.subst σ).args[8]'h8g
    have hu : (g.subst σ).args[8]? = some u := List.getElem?_eq_getElem h8g
    have het := ht.trans (iaFactArgEq hfg h8 hu)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
    rcases hR with rfl | rfl
    · exfalso
      simp only [rule_Terminal_Receives_AC_CopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      have hm := Model.eval_sound exModelSound (fun _ _ => false) (hsEq.symm.trans het)
      change exEvalModel.eval _ (exB _ (exB exAIP _)) = exEvalModel.eval _ (exB _ (exB (exB _ (exP "CopyIAD")) _)) at hm
      have hh := (iaModelPairArgs (iaModelPairArgs (iaModelPairArgs hm).2).1).2
      have hh' := congrFun hh 11
      change false = true at hh'
      contradiction
    · simp only [rule_Terminal_Receives_AC_NoCopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      have heU : iaNoCopyReadyTxn σ = u := Option.some.inj hu
      refine ⟨P,pre,ns',s,σ,iaPrefixRefine htake ⟨acts::post,htrl⟩,hP,hs,hsEq,hsrc,hσ,heU ▸ het,?_,?_⟩
      · apply iaInKnowledgeSource hP
        exact hp (exIn (iaNoCopyACInput Term.var)) (by decide +kernel)
      · exact hp (iaACResponseInst Term.var) (by decide +kernel)

theorem iaNoCopyReadySorted : ∀ (s : Subst), s.valuation thy.sig → (iaNoCopyReadyTxn s).wellSorted thy.sig := by
    intro s hs
    change ((iaNoCopyReadyTxn Term.var).subst s).wellSorted thy.sig
    apply msSorted_subst _ s thy.sig hs.2
    simp [iaNoCopyReadyTxn,iaTxn,iaTerminalX,exB,msPair,exP,Term.wellSorted,thy]

theorem iaTerminalNoCopyReadyFields : ∀ {s σ : Subst}, s.valuation thy.sig → σ.valuation thy.sig → EqE thy.equations thy.sig (iaTerm s) (iaNoCopyReadyTxn σ) → s ⟨"PAN",.fresh⟩ = σ ⟨"PAN",.fresh⟩ ∧ EqE thy.equations thy.sig exAIP (iaAIP σ) ∧ EqE thy.equations thy.sig (iaTerminalX s) (iaTerminalX σ) ∧ EqE thy.equations thy.sig (s ⟨"ATC",.msg⟩) (σ ⟨"ATC",.msg⟩) ∧ EqE thy.equations thy.sig (s ⟨"AC",.msg⟩) (σ ⟨"AC",.msg⟩) := by
    intro s σ hs hσ he
    obtain ⟨hp,ha,_,hx,hat,hac,_,_⟩ := iaTxnCongParts (iaTxnSorted s hs).1 (iaNoCopyReadySorted σ hσ) he
    exact ⟨iaFreshValInject hs hσ rfl rfl hp,ha,hx,hat,hac⟩

def iaTagSafe (v : iaVal) : Prop := v.1.2.2.2 = false ∧ v.2.testBit 0 = false ∧ v.2.testBit 1 = false

inductive iaAllowedAtom (seed : Nat → Prop) : Nat → Prop where
  | seed {i} : seed i → iaAllowedAtom seed i
  | unary (tag : Nat) (x : iaVal) : iaTagSafe x → (∀ j, x.2.testBit j = true → iaAllowedAtom seed j) → iaAllowedAtom seed (2 + iaPack tag (iaEncode x))
  | binary (tag : Nat) (x y : iaVal) : iaTagSafe x → (∀ j, x.2.testBit j = true → iaAllowedAtom seed j) → iaTagSafe y → (∀ j, y.2.testBit j = true → iaAllowedAtom seed j) → iaAllowedAtom seed (2 + iaPack tag (iaPack (iaEncode x) (iaEncode y)))

def iaValAllowed (seed : Nat → Prop) (v : iaVal) : Prop := iaTagSafe v ∧ ∀ i, v.2.testBit i = true → iaAllowedAtom seed i

def iaUnaryTags : List Nat := [3,7,8,9]
def iaBinaryTags : List Nat := [0,1,2,4,6,10]

inductive iaKnownAtom (seed : Nat → Prop) : Nat → Prop where
  | seed {i} : seed i → iaKnownAtom seed i
  | unary (tag : Nat) (x : iaVal) : tag ∈ iaUnaryTags → iaTagSafe x → (∀ j, x.2.testBit j = true → iaKnownAtom seed j) → iaKnownAtom seed (2 + iaPack tag (iaEncode x))
  | binary (tag : Nat) (x y : iaVal) : tag ∈ iaBinaryTags → iaTagSafe x → (∀ j, x.2.testBit j = true → iaKnownAtom seed j) → iaTagSafe y → (∀ j, y.2.testBit j = true → iaKnownAtom seed j) → iaKnownAtom seed (2 + iaPack tag (iaPack (iaEncode x) (iaEncode y)))

def iaKnownVal (seed : Nat → Prop) (v : iaVal) : Prop := iaTagSafe v ∧ ∀ i, v.2.testBit i = true → iaKnownAtom seed i

theorem iaKnownValZero : ∀ seed, iaKnownVal seed iaZeroVal := by
    intro seed
    refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
    intro i h
    change Nat.testBit 0 i = true at h
    simp at h

theorem iaKnownValXor : ∀ {seed x y}, iaKnownVal seed x → iaKnownVal seed y → iaKnownVal seed (iaXor x y) := by
    intro seed x y hx hy
    obtain ⟨⟨h1,h2,h3⟩,hx⟩ := hx
    obtain ⟨⟨h4,h5,h6⟩,hy⟩ := hy
    refine ⟨iaTagXorClosed x y h1 h4 h2 h5 h3 h6,?_⟩
    intro i hi
    change (x.2 ^^^ y.2).testBit i = true at hi
    rw [Nat.testBit_xor] at hi
    cases hxi : x.2.testBit i
    · exact hy i (by simpa [hxi] using hi)
    · exact hx i hxi

theorem iaKnownAtomVal : ∀ {seed tag payload}, iaKnownAtom seed (2 + iaPack tag payload) ↔ iaKnownVal seed (iaAtom tag payload) := by
    intro seed tag payload
    have hs : iaTagSafe (iaAtom tag payload) := by
      change false = false ∧ (2^(2 + iaPack tag payload)).testBit 0 = false ∧ (2^(2 + iaPack tag payload)).testBit 1 = false
      rw [Nat.testBit_two_pow,Nat.testBit_two_pow,decide_eq_false_iff_not,decide_eq_false_iff_not]
      refine ⟨rfl,?_,?_⟩ <;> omega
    constructor
    · intro ha
      refine ⟨hs,?_⟩
      intro i hi
      change (2^(2 + iaPack tag payload)).testBit i = true at hi
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at hi
      exact hi ▸ ha
    · intro ha
      apply ha.2
      exact Nat.testBit_two_pow.trans (by simp)

theorem iaKnownBinaryInv : ∀ {seed tag x y}, tag ∉ iaUnaryTags → iaKnownVal seed (iaTwo tag x y) → seed (2 + iaPack tag (iaPack (iaEncode x) (iaEncode y))) ∨ iaKnownVal seed x ∧ iaKnownVal seed y := by
    intro seed tag x y htag hv
    have h : iaKnownAtom seed (2 + iaPack tag (iaPack (iaEncode x) (iaEncode y))) := iaKnownAtomVal.mpr hv
    generalize he : 2 + iaPack tag (iaPack (iaEncode x) (iaEncode y)) = i at h
    cases h with
    | seed sh => left; exact he ▸ sh
    | unary tg z ht hz hk =>
      have hq := (iaPackInject (Nat.add_left_cancel he)).1
      exact (htag (hq.symm ▸ ht)).elim
    | binary tg z w ht hz hk hw hl =>
      obtain ⟨_,hn⟩ := iaPackInject (Nat.add_left_cancel he)
      obtain ⟨hx,hy⟩ := iaPackInject hn
      have hx' := iaEncodeInject hx
      have hy' := iaEncodeInject hy
      subst z
      subst w
      exact .inr ⟨⟨hz,hk⟩,⟨hw,hl⟩⟩

theorem iaKnownConstructors : ∀ {seed tag x y}, (tag ∈ iaUnaryTags → iaKnownVal seed x → iaKnownVal seed (iaOwn tag x)) ∧ (tag ∈ iaBinaryTags → iaKnownVal seed x → iaKnownVal seed y → iaKnownVal seed (iaTwo tag x y)) := by
    intro seed tag x y
    constructor
    · intro ht hx
      exact iaKnownAtomVal.mp (.unary tag x ht hx.1 hx.2)
    · intro ht hx hy
      exact iaKnownAtomVal.mp (.binary tag x y ht hx.1 hx.2 hy.1 hy.2)

theorem iaKnownValExp : ∀ {seed x y}, iaKnownVal seed x → iaKnownVal seed y → iaKnownVal seed (iaAction x y) := by
    intro seed x y hx hy
    rw [iaActionStable x y hy.1.2.1 hy.1.2.2]
    exact hx

theorem iaKnownUnaryInv : ∀ {seed tag x}, tag ∉ iaBinaryTags → iaKnownVal seed (iaOwn tag x) → seed (2 + iaPack tag (iaEncode x)) ∨ iaKnownVal seed x := by
    intro seed tag x htag hv
    have h : iaKnownAtom seed (2 + iaPack tag (iaEncode x)) := iaKnownAtomVal.mpr hv
    generalize he : 2 + iaPack tag (iaEncode x) = i at h
    cases h with
    | seed sh => left; exact he ▸ sh
    | unary tg z ht hz hk =>
      have hx := iaEncodeInject (iaPackInject (Nat.add_left_cancel he)).2
      subst z
      exact .inr ⟨hz,hk⟩
    | binary tg z w ht hz hk hw hl =>
      have hq := (iaPackInject (Nat.add_left_cancel he)).1
      exact (htag (hq.symm ▸ ht)).elim

def iaSeed2 (seed : Nat → Prop) (tag : Nat) (x y : iaVal) : Prop := seed (2 + iaPack tag (iaPack (iaEncode x) (iaEncode y)))
def iaSeed1 (seed : Nat → Prop) (tag : Nat) (x : iaVal) : Prop := seed (2 + iaPack tag (iaEncode x))
def iaSeedValid (seed : Nat → Prop) : Prop :=
  seed (2 + iaPack 5 0) ∧
  (∀ x y, iaSeed2 seed 0 x y → iaKnownVal seed x ∧ iaKnownVal seed y) ∧
  (∀ x y, iaSeed2 seed 1 x y → iaKnownVal seed y → iaKnownVal seed x) ∧
  (∀ x y, iaSeed2 seed 2 x (iaOwn 3 y) → iaKnownVal seed y → iaKnownVal seed x)

theorem iaKnownDestClosed : ∀ seed, iaSeedValid seed → (∀ x, iaKnownVal seed x → iaKnownVal seed (iaFn ⟨"fst",1⟩ [x]) ∧ iaKnownVal seed (iaFn ⟨"snd",1⟩ [x])) ∧ (∀ x y, iaKnownVal seed x → iaKnownVal seed y → iaKnownVal seed (iaFn ⟨"sdec",2⟩ [x,y]) ∧ iaKnownVal seed (iaFn ⟨"adec",2⟩ [x,y])) := by
    classical
    intro seed hv
    constructor
    · intro x hx
      cases hu : iaUnpack 0 x with
      | none => simpa [iaFn,hu] using And.intro (iaKnownValZero seed) (iaKnownValZero seed)
      | some p =>
        obtain ⟨a,b⟩ := p
        have he := iaUnpackSome hu
        have hh : iaKnownVal seed (iaTwo 0 a b) := he ▸ hx
        have hk := (iaKnownBinaryInv (by decide : 0 ∉ iaUnaryTags) hh).elim (hv.2.1 a b) id
        simpa [iaFn,hu] using hk
    · intro x y hx hy
      constructor
      · cases hu : iaUnpack 1 x with
        | none => simpa [iaFn,hu] using iaKnownValZero seed
        | some p =>
          obtain ⟨a,b⟩ := p
          by_cases hb : b = y
          · subst b
            have h := (iaUnpackSome hu) ▸ hx
            have hpos := (iaKnownBinaryInv (by decide : 1 ∉ iaUnaryTags) h).elim (fun h => hv.2.2.1 a y h hy) And.left
            simpa [iaFn,hu] using hpos
          · simpa [iaFn,hu,hb] using iaKnownValZero seed
      · cases hu : iaUnpack 2 x with
        | none => simpa [iaFn,hu] using iaKnownValZero seed
        | some p =>
          obtain ⟨a,b⟩ := p
          by_cases hb : b = iaOwn 3 y
          · subst b
            have h := (iaUnpackSome hu) ▸ hx
            have hpos := (iaKnownBinaryInv (by decide : 2 ∉ iaUnaryTags) h).elim (fun h => hv.2.2.2 a y h hy) And.left
            simpa [iaFn,hu] using hpos
          · simpa [iaFn,hu,hb] using iaKnownValZero seed

theorem iaKnownVerify : ∀ seed, iaSeedValid seed → ∀ s m p, iaKnownVal seed (iaFn ⟨"verify",3⟩ [s,m,p]) := by
    classical
    intro seed hv s m p
    have htrue : iaKnownVal seed (iaAtom 5 0) := iaKnownAtomVal.mp (.seed hv.1)
    have hzero := iaKnownValZero seed
    change iaKnownVal seed (match iaUnpack 4 s with | some (x,k) => if x = m ∧ iaOwn 3 k = p then iaAtom 5 0 else iaZeroVal | none => iaZeroVal)
    cases he : iaUnpack 4 s with
    | none => exact hzero
    | some a =>
      rcases a with ⟨x,k⟩
      by_cases he' : x = m ∧ iaOwn 3 k = p
      · simpa [he'] using htrue
      · simpa [he'] using hzero

theorem iaListThree : ∀ {α : Type} (xs : List α), xs.length = 3 → ∃ a b c, xs = [a,b,c] := by
    intro α xs h
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,xs⟩⟩⟩⟩
    all_goals simp only [List.length_nil,List.length_cons] at h
    all_goals first | omega | exact ⟨a,b,c,rfl⟩

theorem iaListTwo : ∀ {α : Type} (xs : List α), xs.length = 2 → ∃ a b, xs = [a,b] := by
    intro α xs h
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,xs⟩⟩⟩
    all_goals simp only [List.length_nil,List.length_cons] at h
    all_goals first | omega | exact ⟨a,b,rfl⟩

def iaArgRel : Option Term → Option Term → Prop
  | some a, some b => EqE thy.equations thy.sig a b
  | none, none => True
  | _, _ => False

def iaTransport (is : List Nat) (f g : Fact) : Prop := ∀ i ∈ is, iaArgRel f.args[i]? g.args[i]?

def iaAcceptIdentityTransport (f g : Fact) : Prop := iaTransport [0,1,2,8] f g

def iaRecordIdentityTransport (f g : Fact) : Prop := iaTransport [0,1,2,3] f g

theorem iaTransportTrans : ∀ {is : List Nat} {f g h : Fact}, iaTransport is f g → iaTransport is g h → iaTransport is f h := by
    intro is f g h e1 e2 i hi
    have h1 := e1 i hi
    have h2 := e2 i hi
    rcases hf : f.args[i]? with _ | a <;> rcases hg : g.args[i]? with _ | b <;> rcases hh : h.args[i]? with _ | c <;> simp only [hf,hg,hh,iaArgRel] at h1 h2 ⊢
    all_goals first | contradiction | trivial | exact h1.trans h2

theorem iaFactTransport : ∀ {f g : Fact}, Fact.EqE thy.equations thy.sig f g → ∀ is : List Nat, iaTransport is f g := by
    intro f g e is i hi
    cases hf : f.args[i]? with
    | none =>
      have hlen : f.args.length ≤ i := List.getElem?_eq_none_iff.mp hf
      have hg : g.args[i]? = none := List.getElem?_eq_none_iff.mpr (by rw [←e.2.length_eq]; exact hlen)
      simp [hg,iaArgRel]
    | some a =>
      have hlt := (List.getElem?_eq_some_iff.mp hf).choose
      have hg : i < g.args.length := by rw [← e.2.length_eq]; exact hlt
      rw [List.getElem?_eq_getElem hg]
      exact iaFactArgEq e hf (List.getElem?_eq_getElem hg)

theorem iaTransportField : ∀ {is : List Nat} {f g : Fact} {i : Nat} {t : Term}, iaTransport is f g → i ∈ is → f.args[i]? = some t → ∃ u : Term, g.args[i]? = some u ∧ EqE thy.equations thy.sig t u := by
    intro is f g i t he hi ht
    have h := he i hi
    rw [ht] at h
    cases hu : g.args[i]? with
    | none => rw [hu] at h; exact h.elim
    | some u => rw [hu] at h; exact ⟨u,rfl,h⟩

theorem iaProcessedPreservesIDs : ∀ {r : Rule} {g : Fact} {σ : Subst}, r ∈ [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8] → g ∈ r.concs → ∃ p ∈ r.prems, p.symbol.name = "Terminal_Ready_For_CVM_C8" ∧ iaAcceptIdentityTransport (g.subst σ) (p.subst σ) := by
    intro r g σ hr hg
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    all_goals
      simp only [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      refine ⟨_,Multiset.mem_coe.mpr List.mem_cons_self,rfl,?_⟩
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> exact EqE.refl _

theorem iaAcceptReadyAligned : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre : List (List Fact)) (ns : List Term) (u : Fact) (s : Subst) (cid : Term), tr.toList.take pre.length = pre.map actSet ∧ Run thy.equations thy.sig thy.protocol P pre ns ∧ u ∈ P ∧ u.symbol.name = "Terminal_Ready_For_CVM_C8" ∧ iaAcceptIdentityTransport (iaSentIssuerPrem s cid) u ∧ s.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm s) ∧ iaAcceptSource tr q s := by
    intro n tr q t hr ha
    obtain ⟨k,S,trS,ns,s,cid,hq,htake,hS,hs,het,hsrc,f,hf,hfE⟩ := iaAcceptSentPremise hr ha
    obtain ⟨R,trR,ns',acts,post,σ,htr,hR,hσ,⟨g,hg,he⟩,hp⟩ := iaSentIssuerActualOrigin hS ⟨f,hf,hfE⟩
    have hnm : g.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8" := (congrArg FactSymbol.name he.1).symm
    simp only [rule_Terminal_Sends_Transaction_to_Issuer_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · have hAt : ∃ p ∈ rule_Terminal_Sends_Transaction_to_Issuer_C8.prems, (p.subst σ).symbol.name = "Terminal_Processed_CVM_C8" ∧ iaAcceptIdentityTransport (iaSentIssuerPrem s cid) (p.subst σ) := by
        refine ⟨_,Multiset.mem_coe.mpr List.mem_cons_self,rfl,?_⟩
        intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> exact iaFactTransport he [0,1,2,8] _ (by decide)
      obtain ⟨p,hpm,hpn,hident⟩ := hAt
      obtain ⟨u,hu,huE⟩ := hp p hpm
      have huName := (congrArg FactSymbol.name huE.1).symm.trans hpn
      obtain ⟨P,pre,ns'',a',post',r,τ,htr',hP,hr',hτ,⟨v,hv,hvE⟩,hpp⟩ := iaProcessedActualOrigin hR hu huName
      obtain ⟨w,hw,hwname,hwT⟩ := iaProcessedPreservesIDs (σ := τ) hr' hv
      obtain ⟨u',hu',huw⟩ := hpp w hw
      have hAl := iaTransportTrans (iaTransportTrans hident (iaFactTransport (huE.trans hvE) _)) (iaTransportTrans hwT (iaFactTransport huw _))
      have htake' := iaPrefixRefine (iaPrefixRefine htake ⟨acts::post,htr⟩) ⟨a'::post',htr'⟩
      exact ⟨P,pre,ns'',u',s,cid,htake',hP,hu',(congrArg FactSymbol.name huw.1).symm.trans hwname,hAl,hs,het,hsrc⟩
    · simp at hnm

def iaReadyNoCopyFact (σ : Subst) : Fact := iaTermStageFact "Terminal_Ready_For_CVM_C8" [iaPubV σ "Terminal",iaPubV σ "Issuer",iaPubV σ "CA",iaTerminalX σ,iaAIP σ,iaMsgV σ "pubkIssuer",iaMsgV σ "CVM",iaMsgV σ "CID",iaNoCopyReadyTxn σ,iaFreshV σ "channelID",iaMsgV σ "value",iaMsgV σ "DRRE"]
def iaNoCompTerm {n : Nat} (tr : Trace n) (t : Term) : Prop := ∀ q : Rat, ¬ iaAt tr q (iaUnary "Compromise" t)

theorem iaAcceptACInputsAligned : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre : List (List Fact)) (ns : List Term) (s σ : Subst) (cid : Term), tr.toList.take pre.length = pre.map actSet ∧ Run thy.equations thy.sig thy.protocol P pre ns ∧ s.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm s) ∧ iaAcceptSource tr q s ∧ σ.valuation thy.sig ∧ iaAcceptIdentityTransport (iaSentIssuerPrem s cid) (iaReadyNoCopyFact σ) ∧ iaKnowE P (iaNoCopyACInput σ) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaACResponseInst σ) u := by
    intro n tr q t htr ha
    obtain ⟨S,trl,ns,f,s,cid,htake,hr,hf,hn,hAl,hs,hsEq,hsrc⟩ := iaAcceptReadyAligned htr ha
    obtain ⟨P,pre,ns',acts,post,r,σ,htrl,hP,hR,hσ,⟨g,hg,hfg⟩,hp⟩ := iaReadyActualOrigin hr hf hn
    have hAl' := iaTransportTrans hAl (iaFactTransport hfg [0,1,2,8])
    obtain ⟨tx,htx,heq⟩ := iaTransportField (i := 8) hAl' (by decide) (show (iaSentIssuerPrem s cid).args[8]? = some (iaTerm s) from rfl)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
    rcases hR with rfl | rfl
    · exfalso
      simp only [rule_Terminal_Receives_AC_CopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      obtain ⟨rfl⟩ := htx
      have hm := Model.eval_sound exModelSound (fun _ _ => false) heq
      change exEvalModel.eval _ (exB _ (exB exAIP _)) = exEvalModel.eval _ (exB _ (exB (exB _ (exP "CopyIAD")) _)) at hm
      have hh := (iaModelPairArgs (iaModelPairArgs (iaModelPairArgs hm).2).1).2
      have hh' := congrFun hh 11
      change false = true at hh'
      contradiction
    · simp only [rule_Terminal_Receives_AC_NoCopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      refine ⟨P,pre,ns',s,σ,cid,iaPrefixRefine htake ⟨acts::post,htrl⟩,hP,hs,hsEq,hsrc,hσ,hAl',?_,?_⟩
      · apply iaInKnowledgeSource hP
        exact hp (exIn (iaNoCopyACInput Term.var)) (by decide +kernel)
      · exact hp (iaACResponseInst Term.var) (by decide +kernel)

theorem iaPubValShape : ∀ (σ : Subst) (v : Var), σ.valuation thy.sig → v.sort = .pub → ∃ a, σ v = Term.const (.pub a) := by
    intro σ v hσ hv
    have hg := hσ.1 v
    have hs := (hσ.2 v).2
    rw [hv] at hs
    cases ht : σ v with
    | const c => cases c <;> simp_all [Term.sort,Const.sort,TSort.subsort]
    | var v => simp_all
    | app f xs => simp_all [Term.sort,TSort.subsort]

theorem iaPubValInject : ∀ {s d : Subst} {v w : Var}, s.valuation thy.sig → d.valuation thy.sig → v.sort = .pub → w.sort = .pub → EqE thy.equations thy.sig (s v) (d w) → s v = d w := by
    intro s d v w hs hd hv hw he
    obtain ⟨a,ha⟩ := iaPubValShape s v hs hv
    obtain ⟨b,hb⟩ := iaPubValShape d w hd hw
    rw [ha,hb] at he ⊢
    exact congrArg Term.const (iaConstInject he)

theorem iaAcceptTransportFields : ∀ {s σ : Subst} {cid : Term}, s.valuation thy.sig → σ.valuation thy.sig → iaAcceptIdentityTransport (iaSentIssuerPrem s cid) (iaReadyNoCopyFact σ) → iaPubV s "Terminal" = iaPubV σ "Terminal" ∧ iaPubV s "Issuer" = iaPubV σ "Issuer" ∧ iaPubV s "CA" = iaPubV σ "CA" ∧ EqE thy.equations thy.sig (iaTerm s) (iaNoCopyReadyTxn σ) := by
    intro s σ cid hs hσ he
    have ht : EqE thy.equations thy.sig (iaPubV s "Terminal") (iaPubV σ "Terminal") := he 0 (by decide)
    have hi : EqE thy.equations thy.sig (iaPubV s "Issuer") (iaPubV σ "Issuer") := he 1 (by decide)
    have hc : EqE thy.equations thy.sig (iaPubV s "CA") (iaPubV σ "CA") := he 2 (by decide)
    exact ⟨iaPubValInject hs hσ rfl rfl ht,iaPubValInject hs hσ rfl rfl hi,iaPubValInject hs hσ rfl rfl hc,he 8 (by decide)⟩

theorem iaTermRecordFields : ∀ {s a r : Subst}, s.valuation thy.sig → a.valuation thy.sig → r.valuation thy.sig → Fact.EqE thy.equations thy.sig (iaACResponseInst s) (iaSentACFact a) → Fact.EqE thy.equations thy.sig (iaReadyCrypt a) (iaReadyRecordFact r "LocalAuth") → iaPubV s "Terminal" = iaPubV r "Terminal" ∧ iaPubV s "Issuer" = iaPubV r "Issuer" ∧ iaPubV s "CA" = iaPubV r "CA" ∧ iaFreshV s "PAN" = iaFreshV r "PAN" ∧ EqE thy.equations thy.sig (iaMsgV s "SKi") (iaMsgV r "SKi") ∧ EqE thy.equations thy.sig (iaAIP s) (iaRecAIP r "LocalAuth") := by
    intro s a r hs ha hr e1 e2
    have ht : EqE thy.equations thy.sig (iaPubV s "Terminal") (iaPubV r "Terminal") := (iaFactArgEq e1 (i := 0) rfl rfl).trans (iaFactArgEq e2 (i := 0) rfl rfl)
    have hi : EqE thy.equations thy.sig (iaPubV s "Issuer") (iaPubV r "Issuer") := (iaFactArgEq e1 (i := 2) rfl rfl).trans (iaFactArgEq e2 (i := 2) rfl rfl)
    have hc : EqE thy.equations thy.sig (iaPubV s "CA") (iaPubV r "CA") := (iaFactArgEq e1 (i := 3) rfl rfl).trans (iaFactArgEq e2 (i := 3) rfl rfl)
    have hp : EqE thy.equations thy.sig (iaFreshV s "PAN") (iaFreshV r "PAN") := (iaFactArgEq e1 (i := 1) rfl rfl).trans (iaFactArgEq e2 (i := 1) rfl rfl)
    have hk : EqE thy.equations thy.sig (iaMsgV s "SKi") (iaMsgV r "SKi") := (iaFactArgEq e1 (i := 10) rfl rfl).trans (iaFactArgEq e2 (i := 8) rfl rfl)
    have hA : EqE thy.equations thy.sig (iaAIP s) (iaRecAIP r "LocalAuth") := (iaFactArgEq e1 (i := 5) rfl rfl).trans (iaFactArgEq e2 (i := 4) rfl rfl)
    exact ⟨iaPubValInject hs hr rfl rfl ht,iaPubValInject hs hr rfl rfl hi,iaPubValInject hs hr rfl rfl hc,iaFreshValInject hs hr rfl rfl hp,hk,hA⟩

theorem iaActRowToListAt : ∀ {pre post : List (List Fact)} {acts : List Fact} {r : Rule} {s : Subst} {f : Fact}, FactMultiset.EqE thy.equations thy.sig (↑acts) (r.subst s).acts → f ∈ r.acts → iaAtList (pre ++ acts :: post) pre.length (f.subst s) := by
    intro pre post acts r s f he hf
    have hf' : f.subst s ∈ (r.subst s).acts := Multiset.mem_map_of_mem (Fact.subst s) hf
    obtain ⟨g,hg,heg⟩ := he.symm.mem hf'
    exact ⟨acts,by rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl,g,Multiset.mem_coe.mp hg,heg⟩

theorem iaACRecordsTrust : ∀ {n : Nat} {tr : Trace n} {S pre ns} {s : Subst}, tr.toList.take pre.length = pre.map actSet → Run thy.equations thy.sig thy.protocol S pre ns → thy.Admissible tr → s.valuation thy.sig → EqE thy.equations thy.sig exAIP (iaAIP s) → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaACResponseInst s) u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (r : Subst), tr.toList.take pre'.length = pre'.map actSet ∧ Run thy.equations thy.sig thy.protocol P pre' ns' ∧ r.valuation thy.sig ∧ iaPubV s "Terminal" = iaPubV r "Terminal" ∧ iaPubV s "Issuer" = iaPubV r "Issuer" ∧ iaPubV s "CA" = iaPubV r "CA" ∧ iaFreshV s "PAN" = iaFreshV r "PAN" ∧ EqE thy.equations thy.sig (iaMsgV s "SKi") (iaMsgV r "SKi") ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaReadRecordTerm r) u) ∧ EqE thy.equations thy.sig (exVerify (iaTerminalCertBody r) (iaMsgV r "pubkIssuer") (iaMsgV r "sign4")) exTrue := by
    intro n tr S pre ns s htake hr had hs ha hc
    obtain ⟨P,pre',ns',a,htail,hP,ha',he,hrec⟩ := iaACTerminalRecordPredecessor hr hc
    have haip : EqE thy.equations thy.sig (iaMsgV a "AIP") exAIP := (iaFactArgEq he (i := 5) rfl rfl).symm.trans ha.symm
    obtain ⟨Q,pre'',ns'',acts,post,r,htr,hQ,hR,he',hrr,hacts,hprem⟩ := iaRecordLocalPredecessor hP haip hrec
    have htake' := iaPrefixRefine htake htail
    have htake'' := iaPrefixRefine htake' ⟨acts::post,htr⟩
    obtain ⟨ht,hi,hca,hp,hki,_⟩ := iaTermRecordFields hs ha' hR he he'
    refine ⟨Q,pre'',ns'',r,htake'',hQ,hR,ht,hi,hca,hp,hki,hrr,?_⟩
    let cert := fun r => exVerify (iaTerminalCertBody r) (iaMsgV r "pubkIssuer") (iaMsgV r "sign4")
    let check := iaEquals "Eq" (cert Term.var) exTrue
    have hm : check ∈ rule_Terminal_Receives_Records_LocalAuth_C8.acts := by decide +kernel
    have hcheck := iaActRowToListAt (pre := pre'') (post := post) hacts hm
    rw [← htr] at hcheck
    obtain ⟨_,hOn⟩ := iaPrefixActionOnTrace htake' hcheck
    have hG : (cert r).isGround := Term.ground_subst hR.1 (cert Term.var)
    have hW : (cert r).wellSorted thy.sig := msSorted_subst (cert Term.var) r thy.sig hR.2 (by simp [cert, exVerify, exA, iaTerminalCertBody, exB, msPair, exHash, iaRecAIP, exP, iaMsgV, iaFreshV, Term.wellSorted, thy])
    exact iaEqSound had rfl hG hW rfl rfl (by simp [exTrue,exA,Term.wellSorted,thy]) hOn

def iaTerminalErrd (s : Subst) : Fact := iaTermStageFact "Terminal_Sent_ERRD_C8" [iaPubV s "Terminal",iaMsgV s "AIP",iaMsgV s "blindedQC",iaMsgV s "dT",iaMsgV s "r",iaMsgV s "SKc",iaMsgV s "SKi",iaMsgV s "UN"]
def iaTerminalGpoGot (s : Subst) : Fact := iaTermStageFact "Terminal_Received_GPO_Resonondse_C8" [iaPubV s "Terminal",iaMsgV s "AIP",iaMsgV s "blindedQC",iaMsgV s "dT",iaMsgV s "r",iaMsgV s "SKc",iaMsgV s "SKi"]
def iaTerminalGpoSent (s : Subst) (sort : TSort) : Fact := iaTermStageFact "Terminal_Sent_GPO_C8" [iaPubV s "Terminal",s ⟨"dT",sort⟩]
def iaRecPrefixTransport (f g : Fact) : Prop := iaTransport [0,1,2,3,4,5,6] f g

def iaTerminalDH (s : Subst) : Term := exExp (iaMsgV s "blindedQC") (iaMsgV s "dT")
def iaTerminalGpoKeys (s : Subst) : Fact := iaTermStageFact "Terminal_Received_GPO_Resonondse_C8" [iaPubV s "Terminal",iaMsgV s "AIP",iaMsgV s "blindedQC",iaMsgV s "dT",iaMsgV s "r",exKC (iaTerminalDH s),exKI (iaTerminalDH s)]
def iaTerminalGpoInput (s : Subst) : Term := exB (iaMsgV s "AIP") (exB (exP "AFL") (exB (iaMsgV s "blindedQC") (msSenc (exB (exP "CMC") (iaMsgV s "r")) (exKC (iaTerminalDH s)))))

theorem iaReadRecordToErrd : ∀ {S tr ns} {s : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaReadRecordTerm s) u) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (r : Subst), (∃ tail, tr = pre ++ tail) ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ r.valuation thy.sig ∧ iaRecPrefixTransport (iaReadRecordTerm s) (iaTerminalErrd r) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaTerminalErrd r) u := by
    intro S tr ns s hrun hs
    obtain ⟨P,pre,ns',act,post,r,σ,htr,hP,hr,hσ,⟨g,hg,he⟩,ha,hprem⟩ := iaTermStageOrigin (name := "Terminal_Sent_ReadRecord_C8") (args := (iaReadRecordTerm s).args) hrun (by decide) hs
    change r ∈ [rule_Terminal_Sends_ReadRecord_C8] at hr
    simp only [List.mem_singleton] at hr
    subst r
    have hname := (congrArg FactSymbol.name he.1).symm
    simp only [rule_Terminal_Sends_ReadRecord_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · simp [iaReadRecordTerm,iaTermStageFact] at hname
    · refine ⟨P,pre,ns',σ,⟨act::post,htr⟩,hP,hσ,?_,hprem (iaTerminalErrd Term.var) (by decide +kernel)⟩
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact iaFactTransport he [0,1,2,3,4,5,6] _ (by decide)

theorem iaErrdToGpoReceived : ∀ {S tr ns} {s : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaTerminalErrd s) u) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (r : Subst), (∃ tail, tr = pre ++ tail) ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ r.valuation thy.sig ∧ iaRecPrefixTransport (iaTerminalErrd s) (iaTerminalGpoGot r) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaTerminalGpoGot r) u := by
    intro S tr ns s hrun hs
    obtain ⟨P,pre,ns',act,post,r,σ,htr,hP,hr,hσ,⟨g,hg,he⟩,ha,hprem⟩ := iaTermStageOrigin (name := "Terminal_Sent_ERRD_C8") (args := (iaTerminalErrd s).args) hrun (by decide) hs
    change r ∈ [rule_Terminal_Sends_RRP_C8] at hr
    simp only [List.mem_singleton] at hr
    subst r
    have hname := (congrArg FactSymbol.name he.1).symm
    simp only [rule_Terminal_Sends_RRP_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · simp [iaTerminalErrd,iaTermStageFact] at hname
    · refine ⟨P,pre,ns',σ,⟨act::post,htr⟩,hP,hσ,?_,hprem (iaTerminalGpoGot Term.var) (by decide +kernel)⟩
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact iaFactTransport he [0,1,2,3,4,5,6] _ (by decide)

theorem iaGpoReceivedSource : ∀ {S tr ns} {s : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaTerminalGpoGot s) u) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (r : Subst), (∃ tail, tr = pre ++ tail) ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ r.valuation thy.sig ∧ Fact.EqE thy.equations thy.sig (iaTerminalGpoGot s) (iaTerminalGpoKeys r) ∧ iaKnowE P (iaTerminalGpoInput r) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaTerminalGpoSent r .msg) u := by
    intro S tr ns s hrun hs
    obtain ⟨P,pre,ns',act,post,r,σ,htr,hP,hr,hσ,⟨g,hg,he⟩,ha,hprem⟩ := iaTermStageOrigin (name := "Terminal_Received_GPO_Resonondse_C8") (args := (iaTerminalGpoGot s).args) hrun (by decide) hs
    change r ∈ [rule_Terminal_Receives_GPO_Respondse_C8] at hr
    simp only [List.mem_singleton] at hr
    subst r
    simp only [rule_Terminal_Receives_GPO_Respondse_C8,Multiset.mem_coe,List.mem_singleton] at hg
    subst g
    refine ⟨P,pre,ns',σ,⟨act::post,htr⟩,hP,hσ,he,?_,hprem (iaTerminalGpoSent Term.var .msg) (by decide +kernel)⟩
    apply iaInKnowledgeSource hP
    exact hprem (exIn (iaTerminalGpoInput Term.var)) (by decide +kernel)

theorem iaReadRecordDHOrigin : ∀ {S tr ns} {r : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaReadRecordTerm r) u) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (a : Subst), (∃ tail, tr = pre ++ tail) ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ a.valuation thy.sig ∧ iaRecPrefixTransport (iaReadRecordTerm r) (iaTerminalGpoKeys a) ∧ iaKnowE P (iaTerminalGpoInput a) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaTerminalGpoSent a .msg) u := by
    intro S tr ns r hr hs
    obtain ⟨P,pre,ns',a,⟨tail,hpre⟩,hP,ha,he,h⟩ := iaReadRecordToErrd hr hs
    obtain ⟨P',pre',ns'',b,⟨tail',hpre'⟩,hP',hb,he',h'⟩ := iaErrdToGpoReceived hP h
    obtain ⟨P'',pre'',ns''',c,⟨tail'',hpre''⟩,hP'',hc,he'',hC,hS⟩ := iaGpoReceivedSource hP' h'
    refine ⟨P'',pre'',ns''',c,⟨tail'' ++ tail' ++ tail,?_⟩,hP'',hc,?_,hC,hS⟩
    · rw [hpre,hpre',hpre'']; simp [List.append_assoc]
    · exact iaTransportTrans he (iaTransportTrans he' (iaFactTransport he'' [0,1,2,3,4,5,6]))

def iaSigZero : List String := ["true","zero","one","DH_neutral","g"]
def iaSigOne : List String := ["fst","snd","pk","h","inv","p8","KDF_SKc","KDF_SKi"]
def iaSigTwo : List String := ["pair","sign","aenc","adec","xor","senc","sdec","exp","mult","f","MAC","MAC_arpc"]
def iaSigThree : List String := ["verify"]
def iaSigArity (f : FunctionSymbol) : Prop := (f.arity = 0 ∧ f.name ∈ iaSigZero) ∨ (f.arity = 1 ∧ f.name ∈ iaSigOne) ∨ (f.arity = 2 ∧ f.name ∈ iaSigTwo) ∨ (f.arity = 3 ∧ f.name ∈ iaSigThree)
instance iaSigArityDec (f : FunctionSymbol) : Decidable (iaSigArity f) := by unfold iaSigArity; infer_instance

theorem iaKnownFnOne : ∀ {seed : Nat → Prop} {name : String} {x : iaVal}, iaSeedValid seed → name ∈ iaSigOne → iaKnownVal seed x → iaKnownVal seed (iaFn ⟨name,1⟩ [x]) := by
    intro seed name x hv hn hx
    have hu : ∀ t, t ∈ iaUnaryTags → iaKnownVal seed (iaOwn t x) := fun _ ht => (iaKnownConstructors (y := iaZeroVal)).1 ht hx
    simp only [iaSigOne,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (iaKnownDestClosed seed hv).1 x hx |>.1
    · exact (iaKnownDestClosed seed hv).1 x hx |>.2
    · exact hu 3 (by decide)
    · exact hu 8 (by decide)
    · exact hx
    · exact iaKnownValZero seed
    · exact hu 9 (by decide)
    · exact hu 7 (by decide)

theorem iaKnownFnZero : ∀ {seed : Nat → Prop} {name : String}, iaSeedValid seed → name ∈ iaSigZero → iaKnownVal seed (iaFn ⟨name,0⟩ []) := by
    intro seed name hv hn
    have hTr : iaKnownVal seed (iaAtom 5 0) := iaKnownAtomVal.mp (.seed hv.1)
    have hG : iaKnownVal seed ((true,false,false,false),0) := by
      refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
      intro i hi
      change Nat.testBit 0 i = true at hi
      simp at hi
    simp only [iaSigZero,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hTr | exact hG | exact iaKnownValZero seed

theorem iaSigArityOK : ∀ f ∈ thy.sig.symbols, iaSigArity f := by
    intro f hf
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    repeat' rcases hf with hf | hf
    all_goals decide +kernel

theorem iaKnownFnTwo : ∀ {seed : Nat → Prop} {name : String} {x y : iaVal}, iaSeedValid seed → name ∈ iaSigTwo → iaKnownVal seed x → iaKnownVal seed y → iaKnownVal seed (iaFn ⟨name,2⟩ [x,y]) := by
    intro seed name x y hv hn hx hy
    have hb : ∀ t, t ∈ iaBinaryTags → iaKnownVal seed (iaTwo t x y) := fun _ ht => iaKnownConstructors.2 ht hx hy
    simp only [iaSigTwo,List.mem_cons,List.not_mem_nil,or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb 0 (by decide)
    · exact hb 4 (by decide)
    · exact hb 2 (by decide)
    · exact (iaKnownDestClosed seed hv).2 x y hx hy |>.2
    · exact iaKnownValXor hx hy
    · exact hb 1 (by decide)
    · exact (iaKnownDestClosed seed hv).2 x y hx hy |>.1
    · exact iaKnownValExp hx hy
    · exact iaKnownValXor hx hy
    · exact hb 10 (by decide)
    · exact hb 6 (by decide)
    · exact iaKnownValZero seed

theorem iaKnownFn : ∀ seed, iaSeedValid seed → ∀ (f : FunctionSymbol) (xs : List iaVal), f ∈ thy.sig.symbols → xs.length = f.arity → (∀ x ∈ xs, iaKnownVal seed x) → iaKnownVal seed (iaFn f xs) := by
    intro seed hv f xs hf hn hx
    rcases f with ⟨nm,k⟩
    obtain h | h | h | h := iaSigArityOK _ hf
    · obtain ⟨rfl,he⟩ := h
      have hnil : xs = [] := List.length_eq_zero_iff.mp hn
      subst xs
      exact iaKnownFnZero hv he
    · obtain ⟨rfl,he⟩ := h
      obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hn
      exact iaKnownFnOne hv he (hx x (by simp))
    · obtain ⟨rfl,he⟩ := h
      obtain ⟨x,y,rfl⟩ := iaListTwo _ hn
      exact iaKnownFnTwo hv he (hx x (by simp)) (hx y (by simp))
    · obtain ⟨rfl,he⟩ := h
      have he' : nm = "verify" := by simpa [iaSigThree] using he
      subst nm
      obtain ⟨s,m,p,rfl⟩ := iaListThree _ hn
      exact iaKnownVerify seed hv s m p

theorem iaKnownPairFields : ∀ {seed x y}, iaSeedValid seed → iaKnownVal seed (iaTwo 0 x y) → iaKnownVal seed x ∧ iaKnownVal seed y := by
    intro seed x y hseed h
    exact (iaKnownBinaryInv (by decide : 0 ∉ iaUnaryTags) h).elim (hseed.2.1 x y) id

theorem iaKnownACWitness : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (s a r : Subst) (P Q : List Fact) (pre pre' : List (List Fact)) (ns ns' : List Term), tr.toList.take pre.length = pre.map actSet ∧ tr.toList.take pre'.length = pre'.map actSet ∧ Run thy.equations thy.sig thy.protocol P pre ns ∧ Run thy.equations thy.sig thy.protocol Q pre' ns' ∧ s.valuation thy.sig ∧ a.valuation thy.sig ∧ r.valuation thy.sig ∧ iaAcceptSource tr q s ∧ EqE thy.equations thy.sig t (iaTerm s) ∧ EqE thy.equations thy.sig t (iaNoCopyReadyTxn a) ∧ iaPubV s "Terminal" = iaPubV r "Terminal" ∧ iaPubV s "Issuer" = iaPubV r "Issuer" ∧ iaPubV s "CA" = iaPubV r "CA" ∧ iaFreshV s "PAN" = iaFreshV r "PAN" ∧ EqE thy.equations thy.sig (iaMsgV a "SKi") (iaMsgV r "SKi") ∧ iaKnowE P (iaNoCopyACInput a) ∧ (∃ u ∈ Q, Fact.EqE thy.equations thy.sig (iaReadRecordTerm r) u) ∧ EqE thy.equations thy.sig (exVerify (iaTerminalCertBody r) (iaMsgV r "pubkIssuer") (iaMsgV r "sign4")) exTrue := by
    intro n tr q t htr had ha
    obtain ⟨P,pre,ns,s,a,cid,htake,hP,hs,het,hsrc,haa,htrans,hK,hPrem⟩ := iaAcceptACInputsAligned htr ha
    obtain ⟨hT,hI,hC,hTxn⟩ := iaAcceptTransportFields hs haa htrans
    obtain ⟨hPAN,hAIP,_,_,_⟩ := iaTerminalNoCopyReadyFields hs haa hTxn
    obtain ⟨Q,pre',ns',r,htake',hQ,hr,hT',hI',hC',hPAN',hk,hRead,hVer⟩ := iaACRecordsTrust htake hP had haa hAIP hPrem
    exact ⟨s,a,r,P,Q,pre,pre',ns,ns',htake,htake',hP,hQ,hs,haa,hr,hsrc,het,het.trans hTxn,hT.trans hT',hI.trans hI',hC.trans hC',hPAN.trans hPAN',hk,hK,hRead,hVer⟩

theorem iaKnownTerminalACRequiresSeed : ∀ (c : Const → iaVal) (seed : Nat → Prop) (s : Subst), iaSeedValid seed → let ev := (iaDhModel c).eval (fun _ => iaZeroVal); let key := ev (iaMsgV s "SKi"); let ac := ev (iaMsgV s "AC"); let z := ev (exP "0000"); let inner := iaTwo 6 key (iaTwo 0 z (iaTwo 0 (ev (iaTerminalX s)) (ev (iaMacDetail s ⟨"CVM",.msg⟩)))); ¬ iaKnownVal seed key → iaKnownVal seed (ev (iaNoCopyACInput s)) → iaSeed2 seed 6 key (iaTwo 0 z (iaTwo 0 ac inner)) := by
    intro c seed s hs ev key ac z inner hk hpacket
    let outer := iaTwo 6 key (iaTwo 0 z (iaTwo 0 ac inner))
    let part5 := iaTwo 0 (ev (iaMsgV s "IAD")) outer
    let part4 := iaTwo 0 ac part5
    let part3 := iaTwo 0 (ev (iaMsgV s "CVM")) part4
    let part2 := iaTwo 0 (ev (iaMsgV s "ATC")) part3
    change iaKnownVal seed (iaTwo 0 (ev (iaMsgV s "CID")) part2) at hpacket
    have h1 : iaKnownVal seed part2 := (iaKnownPairFields hs hpacket).2
    have h2 : iaKnownVal seed part3 := (iaKnownPairFields hs h1).2
    have h3 : iaKnownVal seed part4 := (iaKnownPairFields hs h2).2
    have h4 : iaKnownVal seed part5 := (iaKnownPairFields hs h3).2
    have h5 : iaKnownVal seed outer := (iaKnownPairFields hs h4).2
    exact (iaKnownBinaryInv (by decide : 6 ∉ iaUnaryTags) h5).resolve_right (fun hh => hk hh.1)

noncomputable def iaEv (c : Const → iaVal) : Term → iaVal := (iaDhModel c).eval (fun _ => iaZeroVal)
def iaNetNames : List String := ["In","Out","K"]
def iaFactSafe (c : Const → iaVal) (seed : Nat → Prop) (f : Fact) : Prop := f.symbol.name ∈ iaNetNames → ∀ t ∈ f.args, iaKnownVal seed (iaEv c t)
def iaStateSafe (c : Const → iaVal) (seed : Nat → Prop) (S : List Fact) : Prop := ∀ f ∈ S, iaFactSafe c seed f

def iaNonFreshInputs (c : Const → iaVal) (seed : Nat → Prop) (r : Rule) (σ : Subst) : Prop := ∀ f ∈ r.prems, iaFactSafe c seed (f.subst σ)
def iaSafeOutputs (c : Const → iaVal) (seed : Nat → Prop) (r : Rule) (σ : Subst) : Prop := ∀ f ∈ r.concs, iaFactSafe c seed (f.subst σ)

theorem iaFactSafeEquiv : ∀ {c seed f g}, Fact.EqE thy.equations thy.sig f g → iaFactSafe c seed g → iaFactSafe c seed f := by
    intro c seed f g he hg hnm t ht
    have hgnm : g.symbol.name ∈ iaNetNames := (congrArg FactSymbol.name he.1) ▸ hnm
    have hp : ∀ (ts us : List Term), List.Forall₂ (EqE thy.equations thy.sig) ts us → (∀ u ∈ us, iaKnownVal seed (iaEv c u)) → ∀ v ∈ ts, iaKnownVal seed (iaEv c v) := by
      intro ts us h
      induction h with
      | nil => simp
      | @cons a b l₁ l₂ hab hrel ih =>
        intro h v hm
        rcases List.mem_cons.mp hm with hv | hmem
        · rw [hv]
          have he' : iaEv c a = iaEv c b := Model.eval_sound (iaDhSound c) (fun _ => iaZeroVal) hab
          rw [he']
          exact h b (by simp)
        · exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw)) v hmem
    exact hp _ _ he.2 (hg hgnm) t ht

theorem iaFactSafeUnary : ∀ {c seed t name p}, name ∈ iaNetNames → (iaFactSafe c seed ⟨⟨name,p,1⟩,[t]⟩ ↔ iaKnownVal seed (iaEv c t)) := by
    intro c seed t name p hn
    constructor
    · intro h
      exact h hn t (by simp)
    · intro h _ u hu
      change u ∈ [t] at hu
      rw [List.mem_singleton.mp hu]
      exact h

theorem iaNetworkStep : ∀ {S U ρ r σ c seed}, LStep thy.equations thy.sig thy.protocol S ρ U → ρ.EqE thy.equations thy.sig (Rule.subst σ r) → iaStateSafe c seed S → (iaNonFreshInputs c seed r σ → iaSafeOutputs c seed r σ) → iaStateSafe c seed U := by
    intro S U ρ r σ c seed hst he hs hclosed f hf
    rcases hst.mem_succ hf with hf | hf
    · exact hs f hf
    · obtain ⟨g,hg,hfe⟩ := he.2.2.2.mem hf
      rw [Rule.subst_concs,Multiset.mem_map] at hg
      obtain ⟨g,hg,rfl⟩ := hg
      apply iaFactSafeEquiv hfe (hclosed ?_ g hg)
      intro p hp
      obtain ⟨v,hv,hve⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
      exact iaFactSafeEquiv hve (hs v (hst.mem_prem hv))

theorem iaEvApp : ∀ c f ts, iaEv c (.app f ts) = iaFn f (ts.map (iaEv c)) := by
    intro c f ts
    exact Model.eval_app (iaDhModel c) (fun _ => iaZeroVal) f ts

theorem iaMDfnSafe : ∀ {c seed f σ}, iaSeedValid seed → f ∈ thy.sig.symbols → iaNonFreshInputs c seed (MD.fn f) σ → iaSafeOutputs c seed (MD.fn f) σ := by
    intro c seed f σ hseed hf hin g hg
    let xs := MD.args f.arity
    change g ∈ {kFact (.app f xs)} at hg
    rw [Multiset.mem_singleton] at hg
    subst g
    have hout : iaFactSafe c seed (kFact (.app f (xs.map (Term.subst σ)))) ↔ _ := iaFactSafeUnary (name := "K") (p := true) (by decide)
    have he : (kFact (.app f xs)).subst σ = kFact (.app f (xs.map (Term.subst σ))) := by simp [kFact,Fact.subst]
    rw [he]
    apply hout.mpr
    rw [iaEvApp]
    apply iaKnownFn seed hseed f _ hf
    · simp [xs, MD.args]
    · intro v hv
      simp only [List.mem_map] at hv
      obtain ⟨t,⟨u,hu,rfl⟩,rfl⟩ := hv
      have hmem : kFact u ∈ (MD.fn f).prems := Multiset.mem_coe.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)
      have hpr : iaFactSafe c seed (kFact (u.subst σ)) := hin _ hmem
      exact (iaFactSafeUnary (name := "K") (p := true) (by decide)).mp hpr

def iaNetFact (name : String) (p : Bool) (t : Term) : Fact := ⟨⟨name,p,1⟩,[t]⟩

theorem iaKnowESafe : ∀ {S c seed t}, iaStateSafe c seed S → iaKnowE S t → iaKnownVal seed (iaEv c t) := by
    intro S c seed t hS hK
    obtain ⟨f,hf,hfe⟩ := hK
    have hSafe := iaFactSafeEquiv hfe (hS f hf)
    exact (iaFactSafeUnary (name := "K") (p := true) (by decide)).mp hSafe

theorem iaMDNetSafe : ∀ {c seed σ}, (iaNonFreshInputs c seed MD.out σ → iaSafeOutputs c seed MD.out σ) ∧ (iaNonFreshInputs c seed MD.inn σ → iaSafeOutputs c seed MD.inn σ) := by
    intro c seed σ
    have hOut := iaFactSafeUnary (c := c) (seed := seed) (t := σ ⟨"x.0",.msg⟩) (name := "Out") (p := false) (by decide)
    have hIn := iaFactSafeUnary (c := c) (seed := seed) (t := σ ⟨"x.0",.msg⟩) (name := "In") (p := false) (by decide)
    have hK := iaFactSafeUnary (c := c) (seed := seed) (t := σ ⟨"x.0",.msg⟩) (name := "K") (p := true) (by decide)
    constructor
    · intro hi g hg
      simp only [MD.out,Multiset.mem_singleton] at hg
      subst g
      apply hK.mpr
      apply hOut.mp
      exact hi _ (Multiset.mem_singleton_self _)
    · intro hi g hg
      simp only [MD.inn,Multiset.mem_singleton] at hg
      subst g
      apply hIn.mpr
      apply hK.mp
      exact hi _ (Multiset.mem_singleton_self _)

theorem iaMDPubSafe : ∀ {c seed σ}, (∀ n : String, iaKnownVal seed (c (.pub n))) → σ.valuation thy.sig → iaSafeOutputs c seed MD.pub σ := by
    intro c seed σ hs hv f hf
    simp only [MD.pub,Multiset.mem_singleton] at hf
    subst f
    obtain ⟨n,hn⟩ := iaPubValShape σ ⟨"x.0",.pub⟩ hv rfl
    change iaFactSafe c seed (kFact (σ ⟨"x.0",.pub⟩))
    rw [hn]
    exact (iaFactSafeUnary (name := "K") (p := true) (by decide)).mpr (hs n)

theorem iaMDFreshSafe : ∀ {c seed σ}, iaKnownVal seed (iaEv c (σ ⟨"x.0",.fresh⟩)) → iaSafeOutputs c seed MD.fresh σ := by
    intro c seed σ hs f hf
    simp only [MD.fresh,Multiset.mem_singleton] at hf
    subst f
    exact (iaFactSafeUnary (name := "K") (p := true) (by decide)).mpr hs

theorem iaSpentFreshStep : ∀ {S U ρ} {x : Term}, LStep thy.equations thy.sig thy.protocol S ρ U → (∀ z, NewFresh ↑S ↑U z → z ≠ x) → frFact x ∉ S → frFact x ∉ U := by
    intro S U ρ x hst hnew hSpent hf
    rcases hst.mem_succ hf with hf | hf
    · exact hSpent hf
    · rcases iaLStepFreshCases hst with hno | ⟨n,_,_,hc,he⟩
      · exact hno _ hf rfl
      · have h : NewFresh ↑S ↑U (exF n) := by rw [newFresh_iff,he,Multiset.add_comm,Multiset.add_sub_cancel_right]
        rw [hc,Multiset.mem_singleton] at hf
        apply hnew _ h
        simpa [frFact] using hf.symm

theorem iaTerminalGpoSentFresh : ∀ {S tr ns} {s : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaTerminalGpoSent s .msg) u) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (acts : List Fact) (post : List (List Fact)) (r : Subst), tr = pre ++ acts :: post ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ r.valuation thy.sig ∧ Fact.EqE thy.equations thy.sig (iaTerminalGpoSent s .msg) (iaTerminalGpoSent r .fresh) ∧ (frFact (iaFreshV r "dT") ∈ P) := by
    intro S tr ns s hrun hs
    obtain ⟨P,pre,ns',act,post,r,σ,htr,hP,hr,hσ,⟨g,hg,he⟩,ha,hprem⟩ := iaTermStageOrigin (name := "Terminal_Sent_GPO_C8") (args := (iaTerminalGpoSent s .msg).args) hrun (by decide) hs
    change r ∈ [rule_Terminal_Sends_GPO_C8] at hr
    simp only [List.mem_singleton] at hr
    subst r
    have hname := (congrArg FactSymbol.name he.1).symm
    have hFr : frFact (iaFreshV σ "dT") ∈ P := by
      obtain ⟨f,hf,he'⟩ := hprem (frFact (iaFreshV Term.var "dT")) (by decide +kernel)
      have hn : f.symbol.name = "Fr" := (congrArg FactSymbol.name he'.1).symm
      obtain ⟨n,rfl⟩ := iaRunFreshShape hP f hf hn
      obtain ⟨v,hv⟩ := iaFreshValShape σ ⟨"dT",.fresh⟩ hσ rfl
      have he'' : EqE thy.equations thy.sig (iaFreshV σ "dT") (exF n) := (Forall2.cons_iff _).mp he'.2 |>.1
      change iaFreshV σ "dT" = exF v at hv
      rw [hv] at he'' ⊢
      have hvn : exF v = exF n := congrArg Term.const (iaConstInject he'')
      rwa [hvn]
    simp only [rule_Terminal_Sends_GPO_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl
    · simp [iaTerminalGpoSent,iaTermStageFact] at hname
    · exact ⟨P,pre,ns',act,post,σ,htr,hP,hσ,he,hFr⟩
    · simp [iaTerminalGpoSent,iaTermStageFact] at hname

def iaProtocolNetworkClosed (c : Const → iaVal) (seed : Nat → Prop) : Prop := ∀ r ∈ thy.rules, ∀ σ : Subst, σ.valuation thy.sig → iaNonFreshInputs c seed r σ → iaSafeOutputs c seed r σ
def iaNoFreshDisclosure (c : Const → iaVal) (seed : Nat → Prop) : Prop := ∀ {S tr ns ρ U} {σ : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ρ U → ρ.EqE thy.equations thy.sig (MD.fresh.subst σ) → σ.valuation thy.sig → iaKnownVal seed (iaEv c (σ ⟨"x.0",.fresh⟩))

theorem iaRunNetworkClosed : ∀ {S tr ns c seed}, Run thy.equations thy.sig thy.protocol S tr ns → iaSeedValid seed → (∀ n, iaKnownVal seed (c (.pub n))) → iaProtocolNetworkClosed c seed → iaNoFreshDisclosure c seed → iaStateSafe c seed S := by
    intro S tr ns c seed hr hseed hpub hclosed hfresh
    induction hr with
    | nil => simp [iaStateSafe]
    | step acts prev step hacts hnf ih | fresh acts _ prev step hacts _ _ ih =>
      have h := step
      obtain ⟨_,⟨r,hr,σ,hσ,rfl⟩,_,he,_⟩ := h
      apply iaNetworkStep step he ih
      rcases (Set.mem_union _ _ _).1 hr with hr | hfr
      · rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
        · exact hclosed _ h σ hσ
        · exact iaMDNetSafe.1
        · exact iaMDNetSafe.2
        · intro _
          exact iaMDFreshSafe (hfresh prev step he hσ)
        · intro _
          exact iaMDPubSafe hpub hσ
        · exact iaMDfnSafe hseed hf
      · rw [Set.mem_singleton_iff] at hfr
        subst r
        intro _ f hf hname
        simp only [freshRule,Multiset.mem_singleton] at hf
        subst f
        simp [frFact,iaNetNames] at hname

theorem iaTerminalDHData : ∀ {S tr ns} {r : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → r.valuation thy.sig → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaReadRecordTerm r) u) → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (a b : Subst), (∃ tail, tr = pre ++ tail) ∧ Run thy.equations thy.sig thy.protocol P pre ns' ∧ a.valuation thy.sig ∧ b.valuation thy.sig ∧ iaPubV r "Terminal" = iaPubV b "Terminal" ∧ EqE thy.equations thy.sig (iaMsgV r "SKi") (exKI (iaTerminalDH a)) ∧ EqE thy.equations thy.sig (exExp (iaMsgV r "QC") (iaMsgV r "r")) (iaMsgV a "blindedQC") ∧ EqE thy.equations thy.sig (iaMsgV a "dT") (iaFreshV b "dT") ∧ EqE thy.equations thy.sig (iaMsgV r "r") (iaMsgV a "r") ∧ iaKnowE P (iaTerminalGpoInput a) := by
    intro S tr ns r hrun hr h
    obtain ⟨P,pre,ns',a,ht,hP,ha,hT,hK,hS⟩ := iaReadRecordDHOrigin hrun h
    obtain ⟨Q,pre',ns'',acts,post,b,htr,hQ,hb,he,hFr⟩ := iaTerminalGpoSentFresh hP hS
    have ht1 : EqE thy.equations thy.sig (iaPubV r "Terminal") (iaPubV a "Terminal") := hT 0 (by decide)
    have ht2 : EqE thy.equations thy.sig (iaPubV a "Terminal") (iaPubV b "Terminal") := iaFactArgEq he (i := 0) rfl rfl
    exact ⟨P,pre,ns',a,b,ht,hP,ha,hb,iaPubValInject hr hb rfl rfl (ht1.trans ht2),hT 6 (by decide),hT 2 (by decide),iaFactArgEq he (i := 1) rfl rfl,hT 4 (by decide),hK⟩

theorem iaProtectedKIUnavailable : ∀ {seed : Nat → Prop} {x : iaVal}, x.1.2.2.2 = true → ¬ iaSeed1 seed 7 x → ¬ iaKnownVal seed (iaOwn 7 x) := by
    intro seed x htag hseed h
    rcases iaKnownUnaryInv (by decide : 7 ∉ iaBinaryTags) h with hs | hs
    · exact hseed hs
    · have hs' := hs.1.1
      rw [htag] at hs'
      contradiction

theorem iaTerminalKeyTagged : ∀ (c : Const → iaVal) {q r dC dT blind supplied ski : Term}, EqE thy.equations thy.sig q (exExp exG dC) → EqE thy.equations thy.sig (exExp q r) blind → EqE thy.equations thy.sig supplied dT → EqE thy.equations thy.sig ski (exKI (exExp blind supplied)) → (iaEv c dC).2.testBit 0 = true → (iaEv c dC).2.testBit 1 = false → (iaEv c dT).2.testBit 0 = false → (iaEv c dT).2.testBit 1 = true → (iaEv c r).2.testBit 0 = false → (iaEv c r).2.testBit 1 = false → iaEv c ski = iaOwn 7 ((false,false,false,true),0) := by
    intro c q r dc dt blind supplied ski hq hb hd hk hc0 hc1 ht0 ht1 hr0 hr1
    have evalEq : ∀ {a b : Term}, EqE thy.equations thy.sig a b → iaEv c a = iaEv c b := Model.eval_sound (iaDhSound c) _
    have er : iaEv c q = iaAction (iaFn ⟨"g",0⟩ []) (iaEv c dc) := evalEq hq
    have eb : iaAction (iaEv c q) (iaEv c r) = iaEv c blind := evalEq hb
    have et : iaEv c supplied = iaEv c dt := evalEq hd
    have ek : iaEv c ski = iaOwn 7 (iaAction (iaEv c blind) (iaEv c supplied)) := evalEq hk
    rw [ek,← eb,er,et,iaTwoExponentTag _ _ _ hc0 hc1 ht0 ht1 hr0 hr1]

theorem iaGpoBlindingTagFree : ∀ (c : Const → iaVal) (seed : Nat → Prop) (s : Subst), iaSeedValid seed → (∀ x y, iaSeed2 seed 1 x y → iaKnownVal seed x) → iaKnownVal seed (iaEv c (iaTerminalGpoInput s)) → iaTagSafe (iaEv c (iaMsgV s "r")) := by
    intro c seed s hs hseed hp
    let ec := iaEv c (exP "CMC")
    let er := iaEv c (iaMsgV s "r")
    let payload := iaTwo 0 ec er
    let key := iaEv c (exKC (iaTerminalDH s))
    let sealed := iaTwo 1 payload key
    let a := iaTwo 0 (iaEv c (iaMsgV s "blindedQC")) sealed
    let b := iaTwo 0 (iaEv c (exP "AFL")) a
    change iaKnownVal seed (iaTwo 0 (iaEv c (iaMsgV s "AIP")) b) at hp
    have h1 : iaKnownVal seed b := (iaKnownPairFields hs hp).2
    have h2 : iaKnownVal seed a := (iaKnownPairFields hs h1).2
    have h3 : iaKnownVal seed sealed := (iaKnownPairFields hs h2).2
    have hh := (iaKnownBinaryInv (by decide : 1 ∉ iaUnaryTags) h3).elim (hseed payload key) And.left
    exact (iaKnownPairFields hs hh).2.1

theorem iaProtectedACFromRun : ∀ {P pre ns} (c : Const → iaVal) (seed : Nat → Prop) (s : Subst), Run thy.equations thy.sig thy.protocol P pre ns → iaSeedValid seed → (∀ n, iaKnownVal seed (c (.pub n))) → iaProtocolNetworkClosed c seed → iaNoFreshDisclosure c seed → iaKnowE P (iaNoCopyACInput s) → iaEv c (iaMsgV s "SKi") = iaOwn 7 ((false,false,false,true),0) → ¬ iaSeed1 seed 7 ((false,false,false,true),0) → let key := iaEv c (iaMsgV s "SKi"); let ac := iaEv c (iaMsgV s "AC"); let z := iaEv c (exP "0000"); let inner := iaTwo 6 key (iaTwo 0 z (iaTwo 0 (iaEv c (iaTerminalX s)) (iaEv c (iaMacDetail s ⟨"CVM",.msg⟩)))); iaSeed2 seed 6 key (iaTwo 0 z (iaTwo 0 ac inner)) := by
    intro P pre ns c seed s hP hseed hpub hprot hfresh hIn hKey hNoSeed
    have hState := iaRunNetworkClosed hP hseed hpub hprot hfresh
    have hKnow := iaKnowESafe hState hIn
    have hNoKey : ¬ iaKnownVal seed (iaEv c (iaMsgV s "SKi")) := by
      rw [hKey]
      exact iaProtectedKIUnavailable rfl hNoSeed
    exact iaKnownTerminalACRequiresSeed c seed s hseed hNoKey hKnow

theorem iaAcceptedSessionData : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (s a r g b : Subst) (P Q : List Fact) (pre pre' : List (List Fact)) (ns ns' : List Term), tr.toList.take pre.length = pre.map actSet ∧ tr.toList.take pre'.length = pre'.map actSet ∧ Run thy.equations thy.sig thy.protocol P pre ns ∧ Run thy.equations thy.sig thy.protocol Q pre' ns' ∧ s.valuation thy.sig ∧ a.valuation thy.sig ∧ r.valuation thy.sig ∧ g.valuation thy.sig ∧ b.valuation thy.sig ∧ iaAcceptSource tr q s ∧ EqE thy.equations thy.sig t (iaTerm s) ∧ EqE thy.equations thy.sig t (iaNoCopyReadyTxn a) ∧ iaPubV s "Terminal" = iaPubV b "Terminal" ∧ iaPubV s "Issuer" = iaPubV r "Issuer" ∧ iaPubV s "CA" = iaPubV r "CA" ∧ iaFreshV s "PAN" = iaFreshV r "PAN" ∧ EqE thy.equations thy.sig (iaMsgV a "SKi") (exKI (iaTerminalDH g)) ∧ EqE thy.equations thy.sig (exExp (iaMsgV r "QC") (iaMsgV r "r")) (iaMsgV g "blindedQC") ∧ EqE thy.equations thy.sig (iaMsgV g "dT") (iaFreshV b "dT") ∧ EqE thy.equations thy.sig (iaMsgV r "r") (iaMsgV g "r") ∧ iaKnowE P (iaNoCopyACInput a) ∧ iaKnowE Q (iaTerminalGpoInput g) ∧ EqE thy.equations thy.sig (exVerify (iaTerminalCertBody r) (iaMsgV r "pubkIssuer") (iaMsgV r "sign4")) exTrue := by
    intro n tr q t htr had hi
    obtain ⟨s,a,r,P,Q,pre,pre',ns,ns',hP,hQ,hRunP,hRunQ,hs,ha,hr,hsrc,ht,haT,hTer,hI,hC,hPan,hSki,hK,hRecord,hVerify⟩ := iaKnownACWitness htr had hi
    obtain ⟨U,preU,nsU,g,b,hChain,hRunU,hg,hb,hTer',hKi',hBlind,hD,hR,hG⟩ := iaTerminalDHData hRunQ hr hRecord
    exact ⟨s,a,r,g,b,P,U,pre,preU,ns,nsU,hP,iaPrefixRefine hQ hChain,hRunP,hRunU,hs,ha,hr,hg,hb,hsrc,ht,haT,hTer.trans hTer',hI,hC,hPan,hSki.trans hKi',hBlind,hD,hR,hK,hG,hVerify⟩

theorem iaDeclineKeyAndComparison : ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term}, thy.Traces tr → iaAt tr q (iaUnary "IssuerDeclines" t) → ∃ (S : List Fact) (trl : List (List Fact)) (ns : List Term), tr.toList = trl.map actSet ∧ Run thy.equations thy.sig thy.protocol S trl ns ∧ ((∃ s : Subst, s.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaCopyTerm s)) ∨ ∃ d : Subst, d.valuation thy.sig ∧ iaBinaryE S "Shk" (iaFreshV d "PAN") (iaFreshV d "MK") ∧ EqE thy.equations thy.sig t (iaNoCopyTerm d) ∧ iaAt tr q (iaEquals "NEq" (iaMac d) (iaMsgV d "AC"))) := by
    intro n tr q t htr h
    obtain ⟨S,trl,ns,hr,hs⟩ := (Theory.traces_iff_run thy tr).mp htr
    obtain ⟨hidx, f', ⟨i, hi, hq, hmem⟩, he⟩ := h
    have hLen : trl.length = n := by simpa using (congrArg List.length hs).symm
    have hi' : i < trl.length := by omega
    have halign : tr.toList[i]? = (trl.map actSet)[i]? := congrArg (fun ys => ys[i]?) hs
    rw [List.getElem?_eq_getElem (by simpa using hi), Vector.getElem_toList, List.getElem?_eq_getElem (by simpa using hi'), List.getElem_map] at halign
    have hmem' : f' ∈ (trl[i] : Multiset Fact) := by rw [Option.some.inj halign] at hmem; exact hmem
    obtain ⟨P,pre,ns',_,_,hpers,r,hr',σ,hσ,hEq,hP⟩ := iaPersistentAtPrefix hr i trl[i] (List.getElem?_eq_getElem hi')
    obtain ⟨g,hg,hfg⟩ := hEq.mem hmem'
    rw [Rule.subst_acts,Multiset.mem_map] at hg
    obtain ⟨p,hp,rfl⟩ := hg
    have he' := he.trans hfg
    have hn : p.symbol.name = "IssuerDeclines" := (congrArg FactSymbol.name he'.1).symm
    refine ⟨S,trl,ns,hs,hr,?_⟩
    rcases (iaActionRuleOrigin r hr' p hp).2.1 hn with rfl | rfl
    · left
      refine ⟨σ,hσ,?_⟩
      simp only [rule_Issuer_Receives_AC_CopyIAD_Failed,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · simp at hn
      · exact (Forall2.cons_iff _).mp he'.2 |>.1
    · let key : Fact := ⟨⟨"Shk",true,2⟩,[iaVar "PAN" .fresh,iaVar "MK" .fresh]⟩
      have hm : key ∈ rule_Issuer_Receives_AC_NoCopyIAD_Failed.prems := by decide +kernel
      obtain ⟨u,hu,huE⟩ := hP key hm
      have hup := (congrArg FactSymbol.persistent huE.1).symm
      right
      refine ⟨σ,hσ,⟨u,hpers u hu hup,huE⟩,?_,?_⟩
      · simp only [rule_Issuer_Receives_AC_NoCopyIAD_Failed,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl
        · simp at hn
        · exact (Forall2.cons_iff _).mp he'.2 |>.1
        · simp at hn
      · let f := iaEquals "NEq" (iaMac Term.var) (iaMsgV Term.var "AC")
        have hf : f.subst σ ∈ (rule_Issuer_Receives_AC_NoCopyIAD_Failed.subst σ).acts := Multiset.mem_map_of_mem _ (by decide +kernel : f ∈ rule_Issuer_Receives_AC_NoCopyIAD_Failed.acts)
        obtain ⟨v,hv,hve⟩ := hEq.symm.mem hf
        refine ⟨hidx,v,⟨i,hi,hq,?_⟩,hve⟩
        rw [Option.some.inj halign]
        exact hv

theorem iaAcceptDeclineCardSourceSuffices : (∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term} {S trl ns} {d : Subst}, thy.Traces tr → thy.Admissible tr → iaOneCard tr → iaAt tr i (iaUnary "TerminalAccepts" t) → (∀ (a : Dom thy.sig .msg) q, iaAt tr i (iaUnary "Honest" a.1) → ¬ iaAt tr q (iaUnary "Compromise" a.1)) → tr.toList = trl.map actSet → Run thy.equations thy.sig thy.protocol S trl ns → d.valuation thy.sig → iaBinaryE S "Shk" (iaFreshV d "PAN") (iaFreshV d "MK") → EqE thy.equations thy.sig t (iaNoCopyTerm d) → iaAt tr j (iaEquals "NEq" (iaMac d) (iaMsgV d "AC")) → EqE thy.equations thy.sig (iaMac d) (iaMsgV d "AC")) → thy.AllTraces lemma_issuer_accepts_minimal := by
    classical
    intro source
    apply iaAgreementSufficient
    intro n tr i j t htr had hone hi hj
    by_cases h : ∃ (a : Dom thy.sig .msg) (q : Rat), iaAt tr i (iaUnary "Honest" a.1) ∧ iaAt tr q (iaUnary "Compromise" a.1)
    · exact h
    · exfalso
      obtain ⟨S,trl,ns,he,hr,hcases⟩ := iaDeclineKeyAndComparison htr hj
      rcases hcases with ⟨s,_,hs⟩ | ⟨d,hd,hK,hD,hN⟩
      · exact iaAcceptCannotMatchCopy htr hi s hs
      · have hNo : ∀ (a : Dom thy.sig .msg) q, iaAt tr i (iaUnary "Honest" a.1) → ¬ iaAt tr q (iaUnary "Compromise" a.1) := fun a q ha hc => h ⟨a,q,ha,hc⟩
        exact iaMACEqualPrecludesDeclineComparison had hd (source htr had hone hi hNo he hr hd hK hD hN) hN

def iaQSetoid : Setoid (Dom thy.sig .msg) where
  r a b := EqE thy.equations thy.sig a.1 b.1
  iseqv := ⟨fun a => .refl a.1,fun h => h.symm,fun h h' => h.trans h'⟩

abbrev iaQ := Quotient iaQSetoid
def iaQBase : iaQ := Quotient.mk _ ⟨exP "",⟨rfl,rfl⟩,by simp [exP]⟩
noncomputable def iaQTerm (t : Term) : iaQ := by
  classical
  exact if h : t ∈ TSort.dom .msg ∧ t.wellSorted thy.sig then Quotient.mk _ ⟨t,h⟩ else iaQBase
noncomputable def iaQFn (f : FunctionSymbol) (xs : List iaQ) : iaQ := iaQTerm (.app f (xs.map (fun x => x.out.1)))
noncomputable def iaQModel : Model := ⟨iaQ,fun c => iaQTerm (.const c),iaQFn⟩

theorem iaQTermExact : ∀ {a b : Dom thy.sig .msg}, iaQTerm a.1 = iaQTerm b.1 ↔ EqE thy.equations thy.sig a.1 b.1 := by
    intro a b
    unfold iaQTerm
    rw [dif_pos a.2,dif_pos b.2]
    exact Quotient.eq

theorem iaQTermMk : ∀ x : Dom thy.sig .msg, iaQTerm x.1 = Quotient.mk iaQSetoid x := by
    intro x
    unfold iaQTerm
    exact dif_pos x.2

theorem iaQFnExact : ∀ f (xs : List (Dom thy.sig .msg)), f ∈ thy.sig.symbols → f.arity = xs.length → iaQFn f (xs.map (fun x => iaQTerm x.1)) = iaQTerm (.app f (xs.map Subtype.val)) := by
    intro f xs hf ha
    let ys : List (Dom thy.sig .msg) := xs.map (fun x => (iaQTerm x.1).out)
    have hys : ys.length = xs.length := by simp [ys]
    have hw : ∀ zs : List (Dom thy.sig .msg), f.arity = zs.length → ∃ z : Dom thy.sig .msg, z.1 = .app f (zs.map Subtype.val) := by
      intro zs hz
      refine ⟨⟨.app f (zs.map Subtype.val),⟨rfl,?_⟩,?_⟩,rfl⟩
      · simp only [Term.ground_app,List.all_eq_true,List.mem_map]
        rintro t ⟨a,ha,rfl⟩
        exact a.2.1.2
      · refine (Term.wellSorted_app _ _ _).2 ⟨hf,by simpa using hz,?_⟩
        intro a ha
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
        exact ⟨b.2.1.1,b.2.2⟩
    have hgen : ∀ as' : List (Dom thy.sig .msg), List.Forall₂ (EqE thy.equations thy.sig) ((as'.map (fun x => (iaQTerm x.1).out)).map Subtype.val) (as'.map Subtype.val) := by
      intro as'
      induction as' with
      | nil => exact .nil
      | cons a xs ih =>
        apply List.Forall₂.cons
        · apply (iaQTermExact (a := (iaQTerm a.1).out) (b := a)).mp
          exact (iaQTermMk (iaQTerm a.1).out).trans (Quotient.out_eq _)
        · exact ih
    obtain ⟨x,hx⟩ := hw xs ha
    obtain ⟨y,hy⟩ := hw ys (ha.trans hys.symm)
    have hxy : EqE thy.equations thy.sig y.1 x.1 := by
      have hwx := x.2.2
      have hwy := y.2.2
      rw [hx] at hwx ⊢
      rw [hy] at hwy ⊢
      exact EqE.app f (hgen xs) hwy hwx
    have he := iaQTermExact.mpr hxy
    rw [hx,hy] at he
    unfold iaQFn
    simpa [ys,List.map_map,Function.comp_def] using he

theorem iaQOutTerm : ∀ q : iaQ, iaQTerm q.out.1 = q := by
    intro q
    exact (iaQTermMk q.out).trans (Quotient.out_eq q)

theorem iaQFnRaw : ∀ (f : FunctionSymbol) (xs : List Term), f ∈ thy.sig.symbols → f.arity = xs.length → (∀ t ∈ xs, t ∈ TSort.dom .msg ∧ t.wellSorted thy.sig) → iaQFn f (xs.map iaQTerm) = iaQTerm (.app f xs) := by
    intro f xs hf hn hw
    let d : {t // t ∈ xs} → Dom thy.sig .msg := fun a => ⟨a.1,hw a.1 a.2⟩
    let ys := xs.attach.map d
    have hlen : ys.length = xs.length := by simp [ys]
    have hmap : ys.map Subtype.val = xs := by
      simp [ys,List.map_map,Function.comp_def,d]
    have hm : ys.map (fun x => iaQTerm x.1) = xs.map iaQTerm := by
      rw [← hmap]; simp only [List.map_map,Function.comp_def]
    have h := iaQFnExact f ys hf (hn.trans hlen.symm)
    rwa [hm,hmap] at h

theorem iaQEvalApp : ∀ (ρ : Var → iaQ) f ts, iaQModel.eval ρ (.app f ts) = iaQFn f (ts.map (iaQModel.eval ρ)) := by
    intro ρ f ts
    exact Model.eval_app iaQModel ρ f ts

theorem iaQEvalSubst : ∀ (σ : Subst), σ.valuation thy.sig → ∀ t : Term, t.sort ≼ .msg → t.wellSorted thy.sig → iaQModel.eval (fun v => iaQTerm (σ v)) t = iaQTerm (t.subst σ) := by
    intro σ hσ
    refine Term.rec (motive_1 := fun t => t.sort ≼ .msg → t.wellSorted thy.sig → iaQModel.eval (fun v => iaQTerm (σ v)) t = iaQTerm (t.subst σ)) (motive_2 := fun ts => (∀ a ∈ ts, a.sort ≼ .msg ∧ a.wellSorted thy.sig) → ts.map (iaQModel.eval (fun v => iaQTerm (σ v))) = (ts.map (Term.subst σ)).map iaQTerm) ?_ ?_ ?_ ?_ ?_
    · intro c _ _; rfl
    · intro v _ _; rfl
    · intro f ts ih hs hw
      obtain ⟨hf,hn,hargs⟩ := (Term.wellSorted_app _ _ _).mp hw
      have hApp : iaQFn f ((ts.map (Term.subst σ)).map iaQTerm) = iaQTerm (.app f (ts.map (Term.subst σ))) := by
        apply iaQFnRaw f _ hf (by simpa using hn)
        intro t ht
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ht
        exact ⟨⟨msSort_subst x σ thy.sig hσ.2 (hargs x hx).1,Term.ground_subst hσ.1 x⟩,msSorted_subst x σ thy.sig hσ.2 (hargs x hx).2⟩
      have he := (iaQEvalApp (fun v => iaQTerm (σ v)) f ts).trans ((congrArg (iaQFn f) (ih hargs)).trans hApp)
      exact he.trans (congrArg iaQTerm (Term.subst_app' σ f ts).symm)
    · intro _; rfl
    · intro t ts ht hts hs
      exact congrArg₂ List.cons (ht (hs t (by simp)).1 (hs t (by simp)).2) (hts (fun a ha => hs a (by simp [ha])))

theorem iaEquationSorted : ∀ e ∈ thy.equations, e.wellSorted thy.sig := by
    intro e he
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    repeat' rcases he with he | he
    all_goals try subst e
    all_goals refine ⟨(msWs_iff _).mp ?_,(msWs_iff _).mp ?_,rfl⟩ <;> rw [← msCWs_eq] <;> decide +kernel

theorem iaEquationMsg : ∀ e ∈ thy.equations, e.lhs.sort ≼ .msg := by
    intro e he
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    repeat' rcases he with he | he
    all_goals (try subst e) <;> rfl

theorem iaQEvalOnlyMsg : ∀ (ρ τ : Var → iaQ), (∀ v, v.sort = .msg → ρ v = τ v) → ∀ t : Term, (∀ v ∈ msCVars t, v.sort = .msg) → iaQModel.eval ρ t = iaQModel.eval τ t := by
    intro ρ τ h
    refine Term.rec (motive_1 := fun t => (∀ v ∈ msCVars t, v.sort = .msg) → iaQModel.eval ρ t = iaQModel.eval τ t) (motive_2 := fun ts => (∀ t ∈ ts, ∀ v ∈ msCVars t, v.sort = .msg) → ts.map (iaQModel.eval ρ) = ts.map (iaQModel.eval τ)) ?_ ?_ ?_ ?_ ?_
    · intros; rfl
    · intro v hv
      exact h v (hv v (by rw [msCVars_eq]; simp [msVars]))
    · intro f ts ih hs
      have hh : ∀ t ∈ ts, ∀ v ∈ msCVars t, v.sort = .msg := by
        intro t ht v hv
        apply hs v
        rw [msCVars_eq,msVars]
        exact List.mem_flatMap.mpr ⟨t,ht,(msCVars_eq t) ▸ hv⟩
      exact (iaQEvalApp ρ f ts).trans ((congrArg (iaQFn f) (ih hh)).trans (iaQEvalApp τ f ts).symm)
    · intro; rfl
    · intro t ts ht hts hv
      exact congrArg₂ List.cons (ht (hv t (by simp))) (hts (fun t ht => hv t (by simp [ht])))

theorem iaEquationOnlyMsg : ∀ e ∈ thy.equations, (∀ v ∈ msCVars e.lhs, v.sort = .msg) ∧ (∀ v ∈ msCVars e.rhs, v.sort = .msg) := by
    intro e he
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    repeat' rcases he with he | he
    all_goals try subst e
    all_goals decide +kernel

theorem iaQModelSound : iaQModel.Satisfies thy.equations := by
    intro e he ρ
    change Var → iaQ at ρ
    let σ : Subst := fun v => if v.sort = .msg then (ρ v).out.1 else v.sort.default
    have hσ : σ.valuation thy.sig := by
      constructor
      · intro v
        unfold σ
        split
        · exact (ρ v).out.2.1.2
        · exact TSort.default_ground _
      · intro v
        unfold σ
        split
        · rename_i h
          rw [h]
          exact ⟨(ρ v).out.2.2,(ρ v).out.2.1.1⟩
        · exact ⟨TSort.default_wellSorted _ _,TSort.default_sort _⟩
    have hv : ∀ v : Var, v.sort = .msg → ρ v = iaQTerm (σ v) := by
      intro v h
      exact ((congrArg iaQTerm (if_pos h)).trans (iaQOutTerm _)).symm
    have hw := iaEquationSorted e he
    have hs := iaEquationMsg e he
    have hsr : e.rhs.sort ≼ .msg := hw.2.2 ▸ hs
    have hdl : e.lhs.subst σ ∈ TSort.dom .msg ∧ (e.lhs.subst σ).wellSorted thy.sig := ⟨⟨msSort_subst _ _ _ hσ.2 hs,Term.ground_subst hσ.1 _⟩,msSorted_subst _ _ _ hσ.2 hw.1⟩
    have hdr : e.rhs.subst σ ∈ TSort.dom .msg ∧ (e.rhs.subst σ).wellSorted thy.sig := ⟨⟨msSort_subst _ _ _ hσ.2 hsr,Term.ground_subst hσ.1 _⟩,msSorted_subst _ _ _ hσ.2 hw.2.1⟩
    have heq : iaQTerm (e.lhs.subst σ) = iaQTerm (e.rhs.subst σ) := (iaQTermExact (a := ⟨_,hdl⟩) (b := ⟨_,hdr⟩)).mpr (EqE.ax e σ he hw hσ.2)
    obtain ⟨h1,h2⟩ := iaEquationOnlyMsg e he
    have hl := (iaQEvalOnlyMsg ρ _ hv e.lhs h1).trans (iaQEvalSubst σ hσ e.lhs hs hw.1)
    have hr := (iaQEvalOnlyMsg ρ _ hv e.rhs h2).trans (iaQEvalSubst σ hσ e.rhs hsr hw.2.1)
    exact hl.trans (heq.trans hr.symm)

def iaOnlyOut (r : Rule) : Prop := ∀ f ∈ r.concs, f.symbol.name ∈ iaNetNames → f.symbol.name = "Out"
instance iaOnlyOutDec (r : Rule) : Decidable (iaOnlyOut r) := by unfold iaOnlyOut; infer_instance

def iaActualOutClosed (c : Const → iaVal) (seed : Nat → Prop) : Prop := ∀ {S tr ns U ρ r} {σ : Subst}, Run thy.equations thy.sig thy.protocol S tr ns → LStep thy.equations thy.sig thy.protocol S ρ U → r ∈ thy.rules → ρ.EqE thy.equations thy.sig (Rule.subst σ r) → σ.valuation thy.sig → iaStateSafe c seed S → ∀ f ∈ r.concs, f.symbol.name = "Out" → ∀ t ∈ (f.subst σ).args, iaKnownVal seed (iaEv c t)

theorem iaProtocolOnlyOut : ∀ r ∈ thy.rules, iaOnlyOut r := by
    intro r hr
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    repeat' rcases hr with hr | hr
    all_goals decide +kernel

theorem iaRunActualOutClosed : ∀ {S tr ns c seed}, Run thy.equations thy.sig thy.protocol S tr ns → iaSeedValid seed → (∀ n, iaKnownVal seed (c (.pub n))) → iaActualOutClosed c seed → iaNoFreshDisclosure c seed → iaStateSafe c seed S := by
    intro S tr ns c seed hr hseed hpub hclosed hfresh
    induction hr with
    | nil => simp [iaStateSafe]
    | step acts prev step hacts hnf ih | fresh acts _ prev step hacts _ _ ih =>
      have h := step
      obtain ⟨_,⟨r,hr,σ,hσ,rfl⟩,_,he,_⟩ := h
      apply iaNetworkStep step he ih
      rcases (Set.mem_union _ _ _).1 hr with hr | hfr
      · rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
        · intro _ f hf hn
          exact hclosed prev step h he hσ ih f hf (iaProtocolOnlyOut r h f hf hn)
        · exact iaMDNetSafe.1
        · exact iaMDNetSafe.2
        · intro _
          exact iaMDFreshSafe (hfresh prev step he hσ)
        · intro _
          exact iaMDPubSafe hpub hσ
        · exact iaMDfnSafe hseed hf
      · rw [Set.mem_singleton_iff] at hfr
        subst r
        intro _ f hf hname
        simp only [freshRule,Multiset.mem_singleton] at hf
        subst f
        simp [frFact,iaNetNames] at hname

inductive iaRecordedRun : List Fact → List (List Fact) → List Term → List Rule → Prop where
  | nil : iaRecordedRun [] [] [] []
  | step {S U : List Fact} {tr : List (List Fact)} {ns : List Term} {rs : List Rule} {ρ : Rule} (a : List Fact) : iaRecordedRun S tr ns rs → LStep thy.equations thy.sig thy.protocol S ρ U → ρ.acts = ↑a → (∀ x, ¬ NewFresh ↑S ↑U x) → iaRecordedRun U (tr ++ [a]) ns (rs ++ [ρ])
  | fresh {S U : List Fact} {tr : List (List Fact)} {ns : List Term} {rs : List Rule} {ρ : Rule} (a : List Fact) (x : Term) : iaRecordedRun S tr ns rs → LStep thy.equations thy.sig thy.protocol S ρ U → ρ.acts = ↑a → NewFresh ↑S ↑U x → x ∉ ns → iaRecordedRun U (tr ++ [a]) (x::ns) (rs ++ [ρ])

def iaSpentRule (x : Term) (r : Rule) : Prop := frFact x ∈ r.prems

theorem iaRecordedErase : ∀ {S tr ns rs}, iaRecordedRun S tr ns rs → Run thy.equations thy.sig thy.protocol S tr ns := by
    intro S tr ns rs hr
    induction hr with
    | nil => exact .nil
    | step a hr hs ha hn ih => exact .step a ih hs ha hn
    | fresh a x hr hs ha hf hn ih => exact .fresh a x ih hs ha hf hn

theorem iaRecordRun : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∃ rs, iaRecordedRun S tr ns rs := by
    intro S tr ns hr
    induction hr with
    | nil => exact ⟨[],.nil⟩
    | step a hr hs ha hn ih =>
      obtain ⟨rs,hR⟩ := ih
      exact ⟨rs ++ [_],.step a hR hs ha hn⟩
    | fresh a x hr hs ha hf hn ih =>
      obtain ⟨rs,hR⟩ := ih
      exact ⟨rs ++ [_],.fresh a x hR hs ha hf hn⟩

theorem iaRecordedSpent : ∀ {S tr ns rs}, iaRecordedRun S tr ns rs → ∀ x, (∃ r ∈ rs, iaSpentRule x r) → x ∈ ns ∧ frFact x ∉ S := by
    intro S tr ns rs hr
    induction hr with
    | nil => simp
    | @step S U tr ns rs ρ acts hrun hst hacts hnf ih =>
      intro x h
      have hno : ∀ f ∈ ρ.concs, f.symbol.name ≠ "Fr" := by
        rcases iaLStepFreshCases hst with h | ⟨n,_,_,_,he⟩
        · exact h
        · exfalso
          apply hnf (exF n)
          rw [newFresh_iff,he,Multiset.add_comm,Multiset.add_sub_cancel_right]
      obtain ⟨r,hr,hm⟩ := h
      rw [List.mem_append,List.mem_singleton] at hr
      rcases hr with ha | rfl
      · obtain ⟨h1,h2⟩ := ih x ⟨r,ha,hm⟩
        exact ⟨h1,iaSpentFreshStep hst (fun z hz => (hnf z hz).elim) h2⟩
      · have hCount := iaFrUnique (iaRecordedErase hrun) x
        exact ⟨hCount.2 (hst.mem_prem hm),iaNonFreshSpent hst hno hCount.1 (.inr hm)⟩
    | @fresh S U tr ns rs ρ acts y hrun hst hacts hfx hns ih =>
      intro x h
      have hCase := iaLStepFreshCases hst
      rcases hCase with hno | ⟨n,hp,_,hc,he⟩
      · exact (hst.not_newFresh hno y hfx).elim
      · have hay : exF n = y := by
          rw [newFresh_iff,he,Multiset.add_comm,Multiset.add_sub_cancel_right] at hfx
          simpa [frFact] using Multiset.singleton_inj.mp hfx
        obtain ⟨r,hr,hm⟩ := h
        rw [List.mem_append,List.mem_singleton] at hr
        rcases hr with ha | hr
        · obtain ⟨h1,h2⟩ := ih x ⟨r,ha,hm⟩
          refine ⟨List.mem_cons_of_mem _ h1,iaSpentFreshStep hst ?_ h2⟩
          intro z hz hzx
          subst z
          rw [newFresh_iff,he,Multiset.add_comm,Multiset.add_sub_cancel_right] at hz
          have hx : exF n = x := by simpa [frFact] using Multiset.singleton_inj.mp hz
          exact hns ((hx.symm.trans hay) ▸ h1)
        · unfold iaSpentRule at hm
          rw [hr,hp] at hm
          simp at hm

theorem iaRecordedSpendUnique : ∀ {S tr ns rs}, iaRecordedRun S tr ns rs → ∀ x, (rs.filter (fun r => decide (frFact x ∈ r.prems))).length ≤ 1 := by
    intro S tr ns rs hr
    induction hr with
    | nil => simp
    | @step S U tr ns rs ρ acts hrun hst hacts hnf ih | @fresh S U tr ns rs ρ acts _ hrun hst hacts _ _ ih =>
      intro x
      rw [List.filter_append,List.length_append]
      by_cases h : frFact x ∈ ρ.prems
      · have hz : rs.filter (fun r => decide (frFact x ∈ r.prems)) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro r hm
          obtain ⟨hr,hw⟩ := List.mem_filter.mp hm
          have hSpent : frFact x ∈ r.prems := of_decide_eq_true hw
          have he := iaRecordedSpent hrun x ⟨r,hr,hSpent⟩
          exact he.2 (hst.mem_prem h)
        simp [h,hz]
      · simpa [h] using ih x

theorem iaQEvalGround : ∀ t, t.isGround → t.sort ≼ .msg → t.wellSorted thy.sig → iaQModel.eval (fun _ => iaQBase) t = iaQTerm t := by
    have hs : ∀ (σ : Subst), ∀ t : Term, t.isGround → t.subst σ = t := by
      intro σ
      refine Term.rec (motive_1 := fun t => t.isGround → t.subst σ = t) (motive_2 := fun ts => ts.all Term.isGround → ts.map (Term.subst σ) = ts) ?_ ?_ ?_ ?_ ?_
      · intros; rfl
      · intro v hv; simp at hv
      · intro f ts ih hg
        rw [Term.subst_app']; exact congrArg (Term.app f) (ih (by simpa using hg))
      · intros; rfl
      · intro t ts ih ihs hg
        simp only [List.all_cons,Bool.and_eq_true] at hg
        exact congrArg₂ List.cons (ih hg.1) (ihs hg.2)
    have hV : ∀ (ρ τ : Var → iaQ) (t : Term), t.isGround → iaQModel.eval ρ t = iaQModel.eval τ t := by
      intro ρ τ
      refine Term.rec (motive_1 := fun t => t.isGround → iaQModel.eval ρ t = iaQModel.eval τ t) (motive_2 := fun ts => ts.all Term.isGround → ts.map (iaQModel.eval ρ) = ts.map (iaQModel.eval τ)) ?_ ?_ ?_ ?_ ?_
      · intros; rfl
      · intro v hv; simp at hv
      · intro f ts ih hg
        rw [iaQEvalApp,iaQEvalApp]; exact congrArg (iaQFn f) (ih (by simpa using hg))
      · intros; rfl
      · intro t ts ih ihs hg
        simp only [List.all_cons,Bool.and_eq_true] at hg
        exact congrArg₂ List.cons (ih hg.1) (ihs hg.2)
    intro t hgt ht hw
    let σ : Subst := Subst.ofList []
    have hσ : σ.valuation thy.sig := Subst.valuation_ofList [] (by simp)
    exact (hV _ _ t hgt).trans ((iaQEvalSubst _ hσ _ ht hw).trans (congrArg iaQTerm (hs σ t hgt)))

def iaCardCryptogramOriginCondition : Prop :=
  ∀ {n : Nat} {tr : Trace n} {i : Rat} {t : Term} {S trl ns}, thy.Traces tr → thy.Admissible tr → iaOneCard tr →
    iaAt tr i (iaUnary "TerminalAccepts" t) →
    (∀ (u : Dom thy.sig .msg) q, iaAt tr i (iaUnary "Honest" u.1) → ¬ iaAt tr q (iaUnary "Compromise" u.1)) →
    tr.toList = trl.map actSet → Run thy.equations thy.sig thy.protocol S trl ns →
    ∃ (a c : Subst), a.valuation thy.sig ∧ c.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyReadyTxn a) ∧
    iaBinaryE S "Shk" (iaFreshV a "PAN") (iaFreshV c "MK") ∧
    EqE thy.equations thy.sig (iaMac c) (iaMsgV a "AC") ∧
    EqE thy.equations thy.sig (iaMsgV c "ATC") (iaMsgV a "ATC") ∧
    EqE thy.equations thy.sig (iaMsgV c "X") (iaTerminalX a) ∧
    EqE thy.equations thy.sig (iaMsgV c "AIP") (iaAIP a)

theorem iaOriginDischargesLemma : iaCardCryptogramOriginCondition → thy.AllTraces lemma_issuer_accepts_minimal := by
    intro hAuth
    apply iaAcceptDeclineCardSourceSuffices
    intro n tr i j t S trl ns d htr had hu hi hn ht hrun hd hShk he hneq
    obtain ⟨a,c,ha,hc,htxn,hKey,hAC,hATC,hX,hAIP⟩ := hAuth htr had hu hi hn ht hrun
    obtain ⟨hp,ha',_,hx,htc,hac,_,_⟩ := iaTxnCongParts (iaNoCopyReadySorted a ha) (iaTxnSorted d hd).2 (htxn.symm.trans he)
    let w : Var := ⟨"PAN", TSort.fresh⟩
    let c' : Subst := fun v => if v = w then a v else c v
    have hc' : c'.valuation thy.sig := by
      constructor
      · intro v; unfold c'; split <;> first | exact ha.1 v | exact hc.1 v
      · intro v; unfold c'; split <;> first | exact ha.2 v | exact hc.2 v
    have hKey' : iaBinaryE S "Shk" (c' ⟨"PAN",.fresh⟩) (c' ⟨"MK",.fresh⟩) := hKey
    have hmk := iaShkValuationsAgree hrun hc' hd (show EqE thy.equations thy.sig (c' ⟨"PAN",.fresh⟩) (d ⟨"PAN",.fresh⟩) from hp) hKey' hShk
    have hMac := iaExpectedMacCong c d hc hd (EqE.of_eq hmk) (hATC.trans htc) (hX.trans hx) (hAIP.trans ha')
    exact hMac.symm.trans (hAC.trans hac)

def iaNList : List Nat → Nat
  | [] => 0
  | n::ns => iaPack n (iaNList ns)
def iaNString (s : String) : Nat := iaNList (s.toList.map Char.toNat)
def iaNInt : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1
def iaNConst : Const → Nat
  | .fresh x => iaPack 0 (iaNString x)
  | .pub x => iaPack 1 (iaNString x)
  | .time q => iaPack 2 (iaPack (iaNInt q.num) q.den)
def iaNSort : TSort → Nat
  | .fresh => 0
  | .pub => 1
  | .msg => 2
  | .temp => 3
noncomputable def iaNTerm : Term → Nat := msFold (fun c => iaPack 0 (iaNConst c)) (fun v => iaPack 1 (iaPack (iaNString v.name) (iaNSort v.sort))) (fun f _ vs => iaPack 2 (iaPack (iaNString f.name) (iaPack f.arity (iaNList vs))))
noncomputable def iaNQuot (q : iaQ) : Nat := iaNTerm q.out.1

theorem iaNListInject : Function.Injective iaNList := by
    have hpos : ∀ i n, 0 < iaPack i n := by
      intro i n
      induction i with
      | zero => simp [iaPack]
      | succ i ih => simp [iaPack]; omega
    intro xs ys hh
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => exact (Nat.ne_of_gt (hpos y (iaNList ys)) hh.symm).elim
    | cons x xs ih =>
      cases ys with
      | nil => exact (Nat.ne_of_gt (hpos x (iaNList xs)) hh).elim
      | cons y ys =>
        obtain ⟨hxy,he⟩ := iaPackInject hh
        rw [hxy,ih he]

theorem iaNSortInject : Function.Injective iaNSort := by
    intro a b h
    cases a <;> cases b <;> first | rfl | contradiction

theorem iaNStringInject : Function.Injective iaNString := by
    intro a b h
    exact String.toList_injective ((List.map_injective_iff.mpr (fun _ _ h => Char.toNat_inj.mp h)) (iaNListInject h))

theorem iaNIntInject : Function.Injective iaNInt := by
    intro a b h
    cases a with
    | ofNat a =>
      cases b with
      | ofNat b => exact congrArg Int.ofNat (by simp only [iaNInt] at h; omega : a = b)
      | negSucc b => simp only [iaNInt] at h; omega
    | negSucc a =>
      cases b with
      | ofNat b => simp only [iaNInt] at h; omega
      | negSucc b => exact congrArg Int.negSucc (by simp only [iaNInt] at h; omega : a = b)

theorem iaNConstInject : Function.Injective iaNConst := by
    intro a b h
    cases a <;> cases b
    all_goals have hp := iaPackInject h
    all_goals first
      | (exfalso; omega)
      | exact congrArg Const.fresh (iaNStringInject hp.2)
      | exact congrArg Const.pub (iaNStringInject hp.2)
      | exact congrArg Const.time (Rat.ext (iaNIntInject (iaPackInject hp.2).1) (iaPackInject hp.2).2)

theorem iaNTermApp : ∀ f xs, iaNTerm (.app f xs) = iaPack 2 (iaPack (iaNString f.name) (iaPack f.arity (iaNList (xs.map iaNTerm)))) := by
    intro f xs
    unfold iaNTerm
    rw [msFold_app]

theorem iaNTermInject : Function.Injective iaNTerm := by
    refine Term.rec (motive_1 := fun x => ∀ y, iaNTerm x = iaNTerm y → x = y) (motive_2 := fun xs => ∀ ys, xs.map iaNTerm = ys.map iaNTerm → xs = ys) ?_ ?_ ?_ ?_ ?_
    · intro a y h
      cases y with
      | const b => exact congrArg Term.const (iaNConstInject (iaPackInject h).2)
      | var b => exact (by have hh : 0 = 1 := (iaPackInject h).1; omega : False).elim
      | app f ys =>
        rw [iaNTermApp] at h
        exact (by have hh : 0 = 2 := (iaPackInject h).1; omega : False).elim
    · intro a y h
      cases y with
      | const b => exact (by have hh : 1 = 0 := (iaPackInject h).1; omega : False).elim
      | var b =>
        have hh := iaPackInject (iaPackInject h).2
        have hn : a.name = b.name := iaNStringInject hh.1
        have hs : a.sort = b.sort := iaNSortInject hh.2
        cases a; cases b; simp_all
      | app f ys =>
        rw [iaNTermApp] at h
        exact (by have hh : 1 = 2 := (iaPackInject h).1; omega : False).elim
    · intro f xs ih y h
      rw [iaNTermApp] at h
      cases y with
      | const b => exact (by have hh : 2 = 0 := (iaPackInject h).1; omega : False).elim
      | var b => exact (by have hh : 2 = 1 := (iaPackInject h).1; omega : False).elim
      | app g ys =>
        rw [iaNTermApp] at h
        obtain ⟨hn,hrest⟩ := iaPackInject (iaPackInject h).2
        obtain ⟨ha,hl⟩ := iaPackInject hrest
        have hname : f.name = g.name := iaNStringInject hn
        have hfg : f = g := by cases f; cases g; simp_all
        rw [hfg,ih _ (iaNListInject hl)]
    · intro ys h
      cases ys <;> simp_all
    · intro t ts hi his ys h
      cases ys with
      | nil => simp at h
      | cons u us =>
        have h' := List.cons.inj h
        rw [hi _ h'.1,his _ h'.2]

theorem iaNQuotInject : Function.Injective iaNQuot := by
    intro q p hp
    have h := iaNTermInject hp
    have e : q.out = p.out := Subtype.ext h
    exact (Quotient.out_eq q).symm.trans ((congrArg (Quotient.mk iaQSetoid) e).trans (Quotient.out_eq p))

abbrev iaAug := iaVal × iaQ
noncomputable def iaAugCode (v : iaAug) : Nat := iaPack (iaEncode v.1) (iaNQuot v.2)
noncomputable def iaAugOne (tag : Nat) (a : iaAug) : iaVal := iaAtom tag (iaAugCode a)
noncomputable def iaAugTwo (tag : Nat) (a b : iaAug) : iaVal := iaAtom tag (iaPack (iaAugCode a) (iaAugCode b))
noncomputable def iaAugUnpack (tag : Nat) (v : iaVal) : Option (iaAug × iaAug) := by
  classical
  exact if h : ∃ p : iaAug × iaAug, iaAugTwo tag p.1 p.2 = v then some (Classical.choose h) else none

noncomputable def iaAugShadow (f : FunctionSymbol) (xs : List iaAug) : iaVal := by
  classical
  exact match f.name,xs with
  | "g", [] => ((true,false,false,false),0)
  | "pair", [x,y] => iaAugTwo 0 x y
  | "fst", [x] => ((iaAugUnpack 0 x.1).map (fun p => p.1.1)).getD iaZeroVal
  | "snd", [x] => ((iaAugUnpack 0 x.1).map (fun p => p.2.1)).getD iaZeroVal
  | "senc", [x,y] => iaAugTwo 1 x y
  | "sdec", [x,y] => match iaAugUnpack 1 x.1 with | some (m,k) => if k = y then m.1 else iaZeroVal | none => iaZeroVal
  | "aenc", [x,y] => iaAugTwo 2 x y
  | "adec", [x,y] => match iaAugUnpack 2 x.1 with | some (m,k) => if k.1 = iaAugOne 3 y ∧ k.2 = iaQFn ⟨"pk",1⟩ [y.2] then m.1 else iaZeroVal | none => iaZeroVal
  | "pk", [x] => iaAugOne 3 x
  | "sign", [x,y] => iaAugTwo 4 x y
  | "verify", [s,x,p] => match iaAugUnpack 4 s.1 with | some (m,k) => if m = x ∧ iaAugOne 3 k = p.1 ∧ iaQFn ⟨"pk",1⟩ [k.2] = p.2 then iaAtom 5 0 else iaZeroVal | none => iaZeroVal
  | "true", [] => iaAtom 5 0
  | "MAC", [x,y] => iaAugTwo 6 x y
  | "KDF_SKi", [x] => iaAugOne 7 x
  | "h", [x] => iaAugOne 8 x
  | "KDF_SKc", [x] => iaAugOne 9 x
  | "f", [x,y] => iaAugTwo 10 x y
  | "MAC_arpc", [x,y] => iaAugTwo 11 x y
  | "p8", [x] => iaAugOne 12 x
  | "xor", [x,y] | "mult", [x,y] => iaXor x.1 y.1
  | "inv", [x] => x.1
  | "exp", [x,y] => iaAction x.1 y.1
  | _,_ => iaZeroVal

noncomputable def iaAugModel (c : Const → iaVal) : Model := ⟨iaAug,fun n => (c n,iaQTerm (.const n)),fun f xs => (iaAugShadow f xs,iaQFn f (xs.map Prod.snd))⟩
noncomputable def iaAugEv (c : Const → iaVal) : Term → iaAug := (iaAugModel c).eval (fun _ => (iaZeroVal,iaQBase))

theorem iaAugCodeInject : Function.Injective iaAugCode := by
    intro a b h
    obtain ⟨h1,h2⟩ := iaPackInject h
    exact Prod.ext (iaEncodeInject h1) (iaNQuotInject h2)

theorem iaAugTwoInject : ∀ {t u x y a b}, iaAugTwo t x y = iaAugTwo u a b → t = u ∧ x = a ∧ y = b := by
    intro t u x y a b h
    obtain ⟨ht,hp⟩ := iaAtomInject h
    obtain ⟨hx,hy⟩ := iaPackInject hp
    exact ⟨ht,iaAugCodeInject hx,iaAugCodeInject hy⟩

theorem iaAugOneInject : ∀ {t u x y}, iaAugOne t x = iaAugOne u y → t = u ∧ x = y := by
    intro t u x y h
    obtain ⟨h1,h2⟩ := iaAtomInject h
    exact ⟨h1,iaAugCodeInject h2⟩

theorem iaNoCompOnHonestID : ∀ {n : Nat} {tr : Trace n} {i : Rat} {s : Subst}, s.valuation thy.sig → iaAcceptSource tr i s → (∀ (u : Dom thy.sig .msg) q, iaAt tr i (iaUnary "Honest" u.1) → ¬ iaAt tr q (iaUnary "Compromise" u.1)) → ∀ v ∈ iaIDs, iaNoCompTerm tr (s v) := by
    intro n tr i s hs hsrc hN v hv q hc
    obtain ⟨a,ha,hac⟩ := iaCompromiseWitnessForID hs hv (iaAcceptSourceHonest hsrc v hv) hc
    exact hN a q ha hac

theorem iaAugUnpackTwo : ∀ t x y, iaAugUnpack t (iaAugTwo t x y) = some (x,y) := by
    intro t x y
    unfold iaAugUnpack
    have h : ∃ p : iaAug × iaAug, iaAugTwo t p.1 p.2 = iaAugTwo t x y := ⟨(x,y),rfl⟩
    rw [dif_pos h]
    have hxy := iaAugTwoInject (Classical.choose_spec h)
    exact congrArg some (Prod.ext hxy.2.1 hxy.2.2)

theorem iaAugEvalApp : ∀ (c : Const → iaVal) (ρ : Var → iaAug) f ts, (iaAugModel c).eval ρ (.app f ts) = (iaAugShadow f (ts.map ((iaAugModel c).eval ρ)), iaQFn f ((ts.map ((iaAugModel c).eval ρ)).map Prod.snd)) := by
    intro c ρ f ts
    exact Model.eval_app (iaAugModel c) ρ f ts

theorem iaAugProject : ∀ (c : Const → iaVal) (ρ : Var → iaAug) t, ((iaAugModel c).eval ρ t).2 = iaQModel.eval (fun v => (ρ v).2) t := by
    intro c ρ
    refine Term.rec (motive_1 := fun t => ((iaAugModel c).eval ρ t).2 = iaQModel.eval (fun v => (ρ v).2) t) (motive_2 := fun ts => (ts.map ((iaAugModel c).eval ρ)).map Prod.snd = ts.map (iaQModel.eval (fun v => (ρ v).2))) ?_ ?_ ?_ ?_ ?_
    · intro; rfl
    · intro; rfl
    · intro f ts ih
      have he := congrArg Prod.snd (iaAugEvalApp c ρ f ts)
      exact he.trans ((congrArg (iaQFn f) ih).trans (iaQEvalApp _ f ts).symm)
    · rfl
    · intro t ts ht hs
      exact congrArg₂ List.cons ht hs

theorem iaAugEvalVar : ∀ c (ρ : Var → iaAug) v, (iaAugModel c).eval ρ (.var v) = ρ v := by
    intros; rfl

theorem iaAugEvalHead : ∀ (c : Const → iaVal) (ρ : Var → iaAug) f ts, ((iaAugModel c).eval ρ (.app f ts)).1 = iaAugShadow f (ts.map (fun t : Term => (iaAugModel c).eval ρ t)) := by
    intro c ρ f ts
    exact congrArg Prod.fst (iaAugEvalApp c ρ f ts)

theorem iaAugSound : ∀ c : Const → iaVal, (iaAugModel c).Satisfies thy.equations := by
    intro c e he ρ
    change Var → iaAug at ρ
    apply Prod.ext
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
      repeat' rcases he with he | he
      all_goals try subst e
      all_goals dsimp only [Model.eval, Model.evalList, iaAugModel, iaAugShadow, List.map, Prod.fst, Prod.snd]
      all_goals first
        | rfl
        | exact iaXorLaws.1 _ _
        | exact iaXorLaws.2.1 _ _ _
        | exact iaXorLaws.2.2.1 _
        | exact iaXorLaws.2.2.2 _
        | exact iaDHAssoc _ _ _
        | exact iaActionUnits.1 _
        | exact iaActionUnits.2 _
        | simp [iaAugUnpackTwo]
    · exact (iaAugProject c ρ e.lhs).trans ((iaQModelSound e he _).trans (iaAugProject c ρ e.rhs).symm)

theorem iaAugUnpackSome : ∀ {t : Nat} {v : iaVal} {x y : iaAug}, iaAugUnpack t v = some (x,y) → v = iaAugTwo t x y := by
    intro t v x y h
    unfold iaAugUnpack at h
    split at h
    · rename_i h'
      have he := Option.some.inj h
      simpa [he] using (Classical.choose_spec h').symm
    · contradiction

theorem iaAugFaithful : ∀ (c : Const → iaVal) (a b : Dom thy.sig .msg), iaAugEv c a.1 = iaAugEv c b.1 ↔ EqE thy.equations thy.sig a.1 b.1 := by
    intro c a b
    constructor
    · intro he
      have ha := (iaAugProject c (fun _ => (iaZeroVal,iaQBase)) a.1).trans (iaQEvalGround a.1 a.2.1.2 a.2.1.1 a.2.2)
      have hb := (iaAugProject c (fun _ => (iaZeroVal,iaQBase)) b.1).trans (iaQEvalGround b.1 b.2.1.2 b.2.1.1 b.2.2)
      exact (iaQTermExact (a := a) (b := b)).mp (ha.symm.trans ((congrArg Prod.snd he).trans hb))
    · exact Model.eval_sound (iaAugSound c) _

theorem iaAugUnaryInjectTerm : ∀ (c : Const → iaVal) {f : String} {tag : Nat}, (∀ x : iaAug, iaAugShadow ⟨f,1⟩ [x] = iaAugOne tag x) → ∀ {x y : Dom thy.sig .msg}, EqE thy.equations thy.sig (exA f [x.1]) (exA f [y.1]) → EqE thy.equations thy.sig x.1 y.1 := by
    intro c f tag hf x y he
    have hh := Model.eval_sound (iaAugSound c) (fun _ => (iaZeroVal,iaQBase)) he
    have hh' : iaAugShadow ⟨f,1⟩ [iaAugEv c x.1] = iaAugShadow ⟨f,1⟩ [iaAugEv c y.1] := congrArg Prod.fst hh
    rw [hf,hf] at hh'
    exact (iaAugFaithful c x y).mp (iaAugOneInject hh').2

theorem iaAugBinaryInjectTerm : ∀ (c : Const → iaVal) {f : String} {tag : Nat}, (∀ x y : iaAug, iaAugShadow ⟨f,2⟩ [x,y] = iaAugTwo tag x y) → ∀ {x y u v : Dom thy.sig .msg}, EqE thy.equations thy.sig (exA f [x.1,y.1]) (exA f [u.1,v.1]) → EqE thy.equations thy.sig x.1 u.1 ∧ EqE thy.equations thy.sig y.1 v.1 := by
    intro c f tag hf x y u v he
    have hh := Model.eval_sound (iaAugSound c) (fun _ => (iaZeroVal,iaQBase)) he
    have hh' : iaAugShadow ⟨f,2⟩ [iaAugEv c x.1,iaAugEv c y.1] = iaAugShadow ⟨f,2⟩ [iaAugEv c u.1,iaAugEv c v.1] := congrArg Prod.fst hh
    rw [hf,hf] at hh'
    obtain ⟨_,h1,h2⟩ := iaAugTwoInject hh'
    exact ⟨(iaAugFaithful c x u).mp h1,(iaAugFaithful c y v).mp h2⟩

def iaCardX (s : Subst) : Term := exB (iaMsgV s "amount") (exB (iaMsgV s "country") (exB (iaMsgV s "TVR") (exB (iaMsgV s "currecy") (exB (iaMsgV s "date") (exB (iaMsgV s "type") (exB (iaMsgV s "TRRE") (exB (iaMsgV s "CVMR") (iaMsgV s "TRMD"))))))))
def iaCardAIP (s : Subst) (mode : String) : Term := exB (iaMsgV s "AIP_Data1") (exP mode)
def iaCardAC (s : Subst) (mode : String) (iad : Term) : Term := exMac (exA "f" [iaFreshV s "MK",iaMsgV s "ATC"]) (exB (iaCardX s) (exB (iaCardAIP s mode) (exB (iaMsgV s "ATC") iad)))
def iaCardDetail (s : Subst) (m : String) : Term :=
  let sh := exHash (exB (iaFreshV s "PAN") (exB (iaMsgV s "expDate") (iaCardAIP s m)))
  let tail := exB (iaMsgV s "TRMD") (exB (exP "IAD") sh)
  exB (iaMsgV s "TRRE") (exB (iaMsgV s "DRRE") (exB (iaMsgV s "CID") (exB (iaMsgV s "ATC") tail)))
def iaCardInner (s : Subst) (m : String) : Term := exMac (iaMsgV s "SKi") (exB (exP "0000") (exB (iaCardX s) (iaCardDetail s m)))
def iaCardIAD (s : Subst) (m : String) : Term := if m = "CopyIAD" then iaCardInner s m else exP "0000"
def iaCardOuter (s : Subst) (m : String) : Term := exMac (iaMsgV s "SKi") (exB (exP "0000") (exB (iaCardAC s m (iaCardIAD s m)) (iaCardInner s m)))
def iaTerminalInner (s : Subst) := exMac (iaMsgV s "SKi") (exB (exP "0000") (exB (iaTerminalX s) (iaMacDetail s ⟨"CVM",.msg⟩)))
def iaTerminalOuter (s : Subst) := exMac (iaMsgV s "SKi") (exB (exP "0000") (exB (iaMsgV s "AC") (iaTerminalInner s)))

theorem iaCardOutShape : ∀ (r : Rule) (s : Subst) (f : Fact), r ∈ [rule_Card_Responds_To_GenerateAC_CopyIAD_C8,rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] → f ∈ r.concs → ∃ m ∈ ["CopyIAD","NoCopyIAD"], f.subst s = iaNetFact "Out" false (exB (iaMsgV s "CID") (exB (iaMsgV s "ATC") (exB (iaMsgV s "TRMD") (exB (iaCardAC s m (iaCardIAD s m)) (exB (exP "IAD") (iaCardOuter s m)))))) := by
    intro r s f hr hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨"CopyIAD",by simp,?_⟩
      simp only [rule_Card_Responds_To_GenerateAC_CopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hf
      subst f; rfl
    · refine ⟨"NoCopyIAD",by simp,?_⟩
      simp only [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hf
      subst f; rfl

def iaGoodMsg (t : Term) : Prop := t ∈ TSort.dom .msg ∧ t.wellSorted thy.sig
def iaTypedEq (a b : Term) : Prop := iaGoodMsg a ∧ iaGoodMsg b ∧ EqE thy.equations thy.sig a b

theorem iaGoodAppArgs : ∀ {f : FunctionSymbol} {ts : List Term}, iaGoodMsg (.app f ts) → ∀ t ∈ ts, iaGoodMsg t := by
    intro f ts h t ht
    have hws := ((Term.wellSorted_app _ _ _).mp h.2).2.2 t ht
    refine ⟨⟨hws.1,?_⟩,hws.2⟩
    have hg := h.1.2
    rw [Term.ground_app] at hg
    exact (List.all_eq_true.mp hg) t ht

theorem iaPeelMac : ∀ {a b x y : Term}, iaTypedEq (exMac a b) (exMac x y) → iaTypedEq a x ∧ iaTypedEq b y := by
    intro a b x y h
    have ha := iaGoodAppArgs h.1 a (by simp : a ∈ [a,b])
    have hb := iaGoodAppArgs h.1 b (by simp : b ∈ [a,b])
    have hx := iaGoodAppArgs h.2.1 x (by simp : x ∈ [x,y])
    have hy := iaGoodAppArgs h.2.1 y (by simp : y ∈ [x,y])
    obtain ⟨h1,h2⟩ := iaAugBinaryInjectTerm (fun _ => iaZeroVal) (f := "MAC") (tag := 6) (fun _ _ => rfl) (x := ⟨a,ha⟩) (y := ⟨b,hb⟩) (u := ⟨x,hx⟩) (v := ⟨y,hy⟩) h.2.2
    exact ⟨⟨ha,hx,h1⟩,⟨hb,hy,h2⟩⟩

theorem iaPeelHash : ∀ {a b : Term}, iaTypedEq (exHash a) (exHash b) → iaTypedEq a b := by
    intro a b h
    have ha := iaGoodAppArgs h.1 a (by simp : a ∈ [a])
    have hb := iaGoodAppArgs h.2.1 b (by simp : b ∈ [b])
    exact ⟨ha,hb,iaAugUnaryInjectTerm (fun _ => iaZeroVal) (f := "h") (tag := 8) (fun _ => rfl) (x := ⟨a,ha⟩) (y := ⟨b,hb⟩) h.2.2⟩

theorem iaPeelPair : ∀ {a b x y : Term}, iaTypedEq (exB a b) (exB x y) → iaTypedEq a x ∧ iaTypedEq b y := by
    intro a b x y h
    have ha := iaGoodAppArgs h.1 a (by simp : a ∈ [a,b])
    have hb := iaGoodAppArgs h.1 b (by simp : b ∈ [a,b])
    have hx := iaGoodAppArgs h.2.1 x (by simp : x ∈ [x,y])
    have hy := iaGoodAppArgs h.2.1 y (by simp : y ∈ [x,y])
    obtain ⟨h1,h2⟩ := msPair_inject h.1.2 h.2.1.2 h.2.2
    exact ⟨⟨ha,hx,h1⟩,⟨hb,hy,h2⟩⟩

theorem iaOuterTransfer : ∀ {s a : Subst} {m : String}, iaTypedEq (iaCardOuter s m) (iaTerminalOuter a) → EqE thy.equations thy.sig (iaCardAC s m (iaCardIAD s m)) (iaMsgV a "AC") ∧ EqE thy.equations thy.sig (iaCardX s) (iaTerminalX a) ∧ EqE thy.equations thy.sig (iaMsgV s "ATC") (iaMsgV a "ATC") ∧ EqE thy.equations thy.sig (iaFreshV s "PAN") (iaFreshV a "PAN") ∧ EqE thy.equations thy.sig (iaCardAIP s m) (iaAIP a) := by
    intro s a m h
    have h0 := (iaPeelMac h).2
    have h1 := (iaPeelPair h0).2
    obtain ⟨hAC,hInner⟩ := iaPeelPair h1
    have hI1 := (iaPeelMac hInner).2
    have hI2 := (iaPeelPair hI1).2
    obtain ⟨hX,hD⟩ := iaPeelPair hI2
    have hD1 := (iaPeelPair hD).2
    have hD2 := (iaPeelPair hD1).2
    have hD3 := (iaPeelPair hD2).2
    obtain ⟨hATC,hD4⟩ := iaPeelPair hD3
    have hD5 := (iaPeelPair hD4).2
    have hH := (iaPeelPair hD5).2
    obtain ⟨hPAN,hF⟩ := iaPeelPair (iaPeelHash hH)
    have hA := (iaPeelPair hF).2
    exact ⟨hAC.2.2,hX.2.2,hATC.2.2,hPAN.2.2,hA.2.2⟩

def iaAJUnary : List Nat := [3,7,8,9,12]
def iaAJBinary : List Nat := [0,1,2,4,6,10,11]
inductive iaAJAtom (seed : Nat → Prop) : Nat → Prop where
  | seed {i} : seed i → iaAJAtom seed i
  | unary (tag : Nat) (x : iaAug) : tag ∈ iaAJUnary → iaTagSafe x.1 → (∀ j, x.1.2.testBit j = true → iaAJAtom seed j) → iaAJAtom seed (2 + iaPack tag (iaAugCode x))
  | binary (tag : Nat) (x y : iaAug) : tag ∈ iaAJBinary → iaTagSafe x.1 → (∀ j, x.1.2.testBit j = true → iaAJAtom seed j) → iaTagSafe y.1 → (∀ j, y.1.2.testBit j = true → iaAJAtom seed j) → iaAJAtom seed (2 + iaPack tag (iaPack (iaAugCode x) (iaAugCode y)))
def iaAJKnown (seed : Nat → Prop) (v : iaVal) : Prop := iaTagSafe v ∧ ∀ i, v.2.testBit i = true → iaAJAtom seed i
abbrev iaAJGood (seed : Nat → Prop) (x : iaAug) : Prop := iaAJKnown seed x.1
noncomputable def iaAJOpaque1 (seed : Nat → Prop) (tag : Nat) (x : iaAug) : Prop := seed (2 + iaPack tag (iaAugCode x))
noncomputable def iaAJOpaque2 (seed : Nat → Prop) (tag : Nat) (x y : iaAug) : Prop := seed (2 + iaPack tag (iaPack (iaAugCode x) (iaAugCode y)))
def iaAJValid (seed : Nat → Prop) : Prop :=
  seed (2 + iaPack 5 0) ∧
  (∀ x y, iaAJOpaque2 seed 0 x y → iaAJGood seed x ∧ iaAJGood seed y) ∧
  (∀ x y, iaAJOpaque2 seed 1 x y → iaAJGood seed y → iaAJGood seed x) ∧
  (∀ x y, iaAJOpaque2 seed 2 x y → ∀ k : iaAug, y.1 = iaAugOne 3 k → y.2 = iaQFn ⟨"pk",1⟩ [k.2] → iaAJGood seed k → iaAJGood seed x)

theorem iaAJBit : ∀ {seed tag payload}, iaAJKnown seed (iaAtom tag payload) ↔ iaAJAtom seed (2 + iaPack tag payload) := by
  intro seed tag payload
  constructor
  · intro h; apply h.2; simp [iaAtom,Nat.testBit_two_pow]
  · intro h
    refine ⟨?_,?_⟩
    · simp [iaAtom,iaTagSafe,iaZeroBits,Nat.testBit_two_pow]; omega
    · intro i hi
      simp only [iaAtom,Nat.testBit_two_pow,decide_eq_true_eq] at hi
      rwa [← hi]

theorem iaAJBasic : ∀ seed, iaAJKnown seed iaZeroVal ∧ iaAJKnown seed ((true,false,false,false),0) ∧ (∀ {x y}, iaAJKnown seed x → iaAJKnown seed y → iaAJKnown seed (iaXor x y)) ∧ (∀ {x y}, iaAJKnown seed x → iaAJKnown seed y → iaAJKnown seed (iaAction x y)) := by
  intro seed
  refine ⟨by simp [iaAJKnown,iaTagSafe,iaZeroVal,iaZeroBits], by simp [iaAJKnown,iaTagSafe], ?_, ?_⟩
  · intro x y hx hy
    refine ⟨iaTagXorClosed x y hx.1.1 hy.1.1 hx.1.2.1 hy.1.2.1 hx.1.2.2 hy.1.2.2,?_⟩
    intro i hi
    change (x.2 ^^^ y.2).testBit i = true at hi
    rw [Nat.testBit_xor] at hi
    cases h : x.2.testBit i
    · exact hy.2 i (by simpa [h] using hi)
    · exact hx.2 i h
  · intro x y hx hy
    rwa [iaActionStable x y hy.1.2.1 hy.1.2.2]

theorem iaAJMake : ∀ {seed tag x y}, (tag ∈ iaAJUnary → iaAJGood seed x → iaAJKnown seed (iaAugOne tag x)) ∧ (tag ∈ iaAJBinary → iaAJGood seed x → iaAJGood seed y → iaAJKnown seed (iaAugTwo tag x y)) := by
  intro seed t x y
  exact ⟨fun ht hx => iaAJBit.mpr (.unary t x ht hx.1 hx.2),fun ht hx hy => iaAJBit.mpr (.binary t x y ht hx.1 hx.2 hy.1 hy.2)⟩

theorem iaAJUnmake : ∀ {seed tag x y}, tag ∉ iaAJUnary → iaAJKnown seed (iaAugTwo tag x y) → iaAJOpaque2 seed tag x y ∨ iaAJGood seed x ∧ iaAJGood seed y := by
  intro seed tag x y ht h
  have hh : iaAJAtom seed (2 + iaPack tag (iaPack (iaAugCode x) (iaAugCode y))) := iaAJBit.mp h
  generalize hq : 2 + iaPack tag (iaPack (iaAugCode x) (iaAugCode y)) = j at hh
  cases hh with
  | seed hh => exact .inl (show seed (2 + iaPack tag (iaPack (iaAugCode x) (iaAugCode y))) from hq.symm ▸ hh)
  | unary t a hm _ _ =>
    have he : iaPack tag (iaPack (iaAugCode x) (iaAugCode y)) = iaPack t (iaAugCode a) := by omega
    exact (ht ((iaPackInject he).1.symm ▸ hm)).elim
  | binary t a b _ ha ha' hb hb' =>
    have ee : iaPack tag (iaPack (iaAugCode x) (iaAugCode y)) = iaPack t (iaPack (iaAugCode a) (iaAugCode b)) := by omega
    obtain ⟨_,ep⟩ := iaPackInject ee
    obtain ⟨h1,h2⟩ := iaPackInject ep
    have hx := iaAugCodeInject h1
    have hy := iaAugCodeInject h2
    cases hx; cases hy
    exact .inr ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩

theorem iaAJVerify : ∀ seed, iaAJValid seed → ∀ a b c, iaAJKnown seed (iaAugShadow ⟨"verify",3⟩ [a,b,c]) := by
  classical
  intro seed h a b c
  change iaAJKnown seed (match iaAugUnpack 4 a.1 with | some (m,k) => if m = b ∧ iaAugOne 3 k = c.1 ∧ iaQFn ⟨"pk",1⟩ [k.2] = c.2 then iaAtom 5 0 else iaZeroVal | none => iaZeroVal)
  cases iaAugUnpack 4 a.1 with
  | none => exact (iaAJBasic seed).1
  | some p =>
    obtain ⟨m,k⟩ := p
    dsimp only
    split
    · exact iaAJBit.mpr (.seed h.1)
    · exact (iaAJBasic seed).1

theorem iaAJDest : ∀ seed, iaAJValid seed → (∀ x, iaAJGood seed x → iaAJKnown seed (iaAugShadow ⟨"fst",1⟩ [x]) ∧ iaAJKnown seed (iaAugShadow ⟨"snd",1⟩ [x])) ∧ (∀ x y, iaAJGood seed x → iaAJGood seed y → iaAJKnown seed (iaAugShadow ⟨"sdec",2⟩ [x,y]) ∧ iaAJKnown seed (iaAugShadow ⟨"adec",2⟩ [x,y])) := by
  classical
  intro seed hv
  have z := (iaAJBasic seed).1
  constructor
  · intro x hx
    change iaAJKnown seed x.1 at hx
    change iaAJKnown seed (((iaAugUnpack 0 x.1).map (fun p => p.1.1)).getD iaZeroVal) ∧ iaAJKnown seed (((iaAugUnpack 0 x.1).map (fun p => p.2.1)).getD iaZeroVal)
    cases h : iaAugUnpack 0 x.1 with
    | none => exact ⟨z,z⟩
    | some p =>
      obtain ⟨u,v⟩ := p
      have he := iaAugUnpackSome h
      rw [he] at hx
      rcases iaAJUnmake (by decide : 0 ∉ iaAJUnary) hx with hs | hs
      · exact hv.2.1 _ _ hs
      · exact hs
  · intro x y hx hy
    change iaAJKnown seed x.1 at hx
    change iaAJKnown seed (match iaAugUnpack 1 x.1 with | some (m,k) => if k = y then m.1 else iaZeroVal | none => iaZeroVal) ∧ iaAJKnown seed (match iaAugUnpack 2 x.1 with | some (m,k) => if k.1 = iaAugOne 3 y ∧ k.2 = iaQFn ⟨"pk",1⟩ [y.2] then m.1 else iaZeroVal | none => iaZeroVal)
    constructor
    · cases h : iaAugUnpack 1 x.1 with
      | none => exact z
      | some p =>
        obtain ⟨m,k⟩ := p
        dsimp only
        split
        · rename_i he
          subst k
          have hs := iaAugUnpackSome h
          rw [hs] at hx
          exact (iaAJUnmake (by decide : 1 ∉ iaAJUnary) hx).elim (fun hh => hv.2.2.1 _ _ hh hy) And.left
        · exact z
    · cases h : iaAugUnpack 2 x.1 with
      | none => exact z
      | some p =>
        obtain ⟨m,k⟩ := p
        dsimp only
        split
        · rename_i he
          have hs := iaAugUnpackSome h
          rw [hs] at hx
          exact (iaAJUnmake (by decide : 2 ∉ iaAJUnary) hx).elim (fun hh => hv.2.2.2 _ _ hh y he.1 he.2 hy) And.left
        · exact z

theorem iaRecordedSource : ∀ {S tr ns rs}, iaRecordedRun S tr ns rs → ∀ f ∈ S, ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (acts : List Fact) (post : List (List Fact)) (ls ts : List Rule) (ρ r : Rule) (σ : Subst), tr = pre ++ acts :: post ∧ rs = ls ++ ρ :: ts ∧ iaRecordedRun P pre ns' ls ∧ r ∈ thy.protocol ∪ {freshRule} ∧ σ.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst σ) ∧ (∃ g ∈ r.concs, Fact.EqE thy.equations thy.sig f (g.subst σ)) ∧ FactMultiset.EqE thy.equations thy.sig (↑acts) (r.subst σ).acts ∧ (∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst σ) u) ∧ (∀ x, frFact x ∈ (r.subst σ).prems → x.isFreshName → frFact x ∈ ρ.prems) ∧ (∀ u ∈ P, u.symbol.persistent = true → u ∈ S) := by
  intro S tr ns rs hrun
  induction hrun with
  | nil => simp
  | @step S U tr ns rs ρ acts hrun hst hacts hnf ih | @fresh S U tr ns rs ρ acts _ hrun hst hacts _ _ ih =>
    intro f hf
    rcases hst.mem_succ hf with hold | hnew
    · obtain ⟨P,pre,ns',a,post,ls,ts,rr,r,s,htr,hrs,hP,hR,hS,hEq,hg,ha,hp,hfr,hpersist⟩ := ih f hold
      exact ⟨P,pre,ns',a,post ++ [acts],ls,ts ++ [ρ],rr,r,s,by simp [htr,List.append_assoc],by simp [hrs,List.append_assoc],hP,hR,hS,hEq,hg,ha,hp,hfr,fun u hu hps => iaPersistentStep hst hps (hpersist u hu hps)⟩
    · have h := hst
      obtain ⟨_, ⟨r,hr,σ,hσ,rfl⟩,_,he,_⟩ := h
      refine ⟨S,tr,ns,acts,[],rs,[],ρ,r,σ,rfl,rfl,hrun,hr,hσ,he,?_,hacts ▸ he.2.2.1,?_,?_,fun u hu hp => iaPersistentStep hst hp hu⟩
      · obtain ⟨u,hu,huE⟩ := he.2.2.2.mem hnew
        rw [Rule.subst_concs,Multiset.mem_map] at hu
        obtain ⟨g,hg,rfl⟩ := hu
        exact ⟨g,hg,huE⟩
      · intro p hp
        obtain ⟨u,hu,huE⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
        exact ⟨u,hst.mem_prem hu,huE⟩
      · intro x hx hf
        exact iaFrPremExact hst he hx hf (iaRunFreshShape (iaRecordedErase hrun))

theorem iaAJFn : ∀ seed, iaAJValid seed → ∀ f (xs : List iaAug), f ∈ thy.sig.symbols → xs.length = f.arity → (∀ x ∈ xs, iaAJGood seed x) → iaAJKnown seed (iaAugShadow f xs) := by
  intro seed hv f xs hf hn hx
  rcases f with ⟨nm,k⟩
  obtain h | h | h | h := iaSigArityOK _ hf
  · obtain ⟨rfl,he⟩ := h
    have hz : xs = [] := List.length_eq_zero_iff.mp hn
    subst xs
    simp only [iaSigZero,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact iaAJBit.mpr (.seed hv.1)
    · exact (iaAJBasic seed).1
    · exact (iaAJBasic seed).1
    · exact (iaAJBasic seed).1
    · exact (iaAJBasic seed).2.1
  · obtain ⟨rfl,he⟩ := h
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hn
    have hx := hx x (by simp)
    have hu : ∀ t, t ∈ iaAJUnary → iaAJKnown seed (iaAugOne t x) := fun _ ht => (iaAJMake (y := x)).1 ht hx
    simp only [iaSigOne,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ((iaAJDest seed hv).1 x hx).1
    · exact ((iaAJDest seed hv).1 x hx).2
    · exact hu 3 (by decide)
    · exact hu 8 (by decide)
    · exact hx
    · exact hu 12 (by decide)
    · exact hu 9 (by decide)
    · exact hu 7 (by decide)
  · obtain ⟨rfl,he⟩ := h
    obtain ⟨x,y,rfl⟩ := iaListTwo _ hn
    have hy := hx y (by simp)
    have hx := hx x (by simp)
    have hb : ∀ t, t ∈ iaAJBinary → iaAJKnown seed (iaAugTwo t x y) := fun _ ht => iaAJMake.2 ht hx hy
    simp only [iaSigTwo,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb 0 (by decide)
    · exact hb 4 (by decide)
    · exact hb 2 (by decide)
    · exact ((iaAJDest seed hv).2 x y hx hy).2
    · exact (iaAJBasic seed).2.2.1 hx hy
    · exact hb 1 (by decide)
    · exact ((iaAJDest seed hv).2 x y hx hy).1
    · exact (iaAJBasic seed).2.2.2 hx hy
    · exact (iaAJBasic seed).2.2.1 hx hy
    · exact hb 10 (by decide)
    · exact hb 6 (by decide)
    · exact hb 11 (by decide)
  · obtain ⟨rfl,he⟩ := h
    have he' : nm = "verify" := by simpa [iaSigThree] using he
    subst nm
    obtain ⟨s,m,p,rfl⟩ := iaListThree _ hn
    exact iaAJVerify seed hv s m p

def iaAJIndices (nm : String) : List Nat :=
  if nm ∈ iaNetNames then [0] else
  if nm ∈ ["AIP","CertIssuer","Protected_Records","Unprotected_Records","Card_Responded_To_GPO_C8","Card_Responded_To_ERRD_C8","Card_Ready_For_Cryptogram_C8"] then [1] else
  if nm = "ATC" then [0] else
  if nm = "Terminal_Sent_ERRD_C8" ∨ nm = "Terminal_Sent_ReadRecord_C8" then [7] else
  if nm = "Terminal_Ready_For_Cryptogram_C8" then [6] else []
def iaAJFact (c : Const → iaVal) (seed : Nat → Prop) (f : Fact) : Prop :=
  ∀ i ∈ iaAJIndices f.symbol.name, ∀ t, f.args[i]? = some t → iaAJGood seed (iaAugEv c t)
def iaAJState (c : Const → iaVal) (seed : Nat → Prop) (S : List Fact) : Prop :=
  ∀ f ∈ S, iaAJFact c seed f
def iaAJInputs (c : Const → iaVal) (seed : Nat → Prop) (r : Rule) (σ : Subst) : Prop :=
  ∀ f ∈ r.prems, iaAJFact c seed (f.subst σ)
def iaAJOutputs (c : Const → iaVal) (seed : Nat → Prop) (r : Rule) (σ : Subst) : Prop :=
  ∀ f ∈ r.concs, iaAJFact c seed (f.subst σ)

theorem iaAJFactEquiv : ∀ {c seed f g}, Fact.EqE thy.equations thy.sig f g → iaAJFact c seed g → iaAJFact c seed f := by
  intro c seed f g h hg i hi t ht
  have hh := iaFactTransport h [i]
  obtain ⟨u,hu,he⟩ := iaTransportField hh (by simp) ht
  have hname := congrArg FactSymbol.name h.1
  have hh' := hg i (hname ▸ hi) u hu
  have eq := Model.eval_sound (iaAugSound c) (fun _ => (iaZeroVal,iaQBase)) he
  change iaAugEv c t = iaAugEv c u at eq
  rwa [eq]

def iaAJRow (rs : List Rule) (r : Rule) (s : Subst) : Prop := ∃ ρ ∈ rs, ρ.EqE thy.equations thy.sig (r.subst s)
def iaAJCredFact (kind : Nat) (id k : Term) : Fact :=
  match kind with
  | 0 => ⟨⟨"LtkCA",true,2⟩,[id,k]⟩
  | 1 => ⟨⟨"LtkIssuer",true,2⟩,[id,k]⟩
  | 2 => ⟨⟨"ECCPrivKeyCard",true,2⟩,[id,k]⟩
  | _ => ⟨⟨"Terminal_May_Compromise",false,2⟩,[id,k]⟩
def iaAJCredRule (k : Nat) : Rule :=
  match k with | 0 => rule_Create_CA | 1 => rule_Create_Issuer | 2 => rule_Set_Records_C8 | _ => rule_Terminal_Sends_GPO_C8
def iaAJCredKey (k : Nat) : Var := ⟨(match k with | 0 => "privkCA" | 1 => "privkIssuer" | 2 => "dC" | _ => "dT"), .fresh⟩
def iaAJCredID (k : Nat) : Var := match k with | 0 => ⟨"CA",.pub⟩ | 1 => ⟨"Issuer",.pub⟩ | 2 => ⟨"PAN",.fresh⟩ | _ => ⟨"Terminal",.pub⟩
def iaAJCredUse (rs : List Rule) (k : Nat) (id x : Term) : Prop :=
  ∃ ρ ∈ rs, ρ.name = (iaAJCredRule k).name ∧ frFact x ∈ ρ.prems ∧ ∃ f ∈ ρ.concs, Fact.EqE thy.equations thy.sig (iaAJCredFact k id x) f
def iaAJLow (rs : List Rule) (s : Subst) (x : Term) : Prop := ∃ k < 3, iaAJCredUse rs k (s (iaAJCredID k)) x
def iaAJHigh (rs : List Rule) (s : Subst) (x : Term) : Prop := iaAJCredUse rs 3 (s (iaAJCredID 3)) x
noncomputable def iaAJConst (rs : List Rule) (s : Subst) (c : Const) : iaVal := by
  classical
  exact match c with | .fresh n => (iaZeroBits, if iaAJHigh rs s (exF n) then 2 else if iaAJLow rs s (exF n) then 1 else 0) | _ => iaZeroVal
def iaAJNoComp {n : Nat} (tr : Trace n) (s : Subst) : Prop := ∀ v ∈ iaIDs, iaNoCompTerm tr (s v)
def iaAJPrefix {n : Nat} (tr : Trace n) (rs : List Rule) (S : List Fact) (pre : List (List Fact)) (ns : List Term) (ls : List Rule) : Prop :=
  tr.toList.take pre.length = pre.map actSet ∧ ls <+: rs ∧ iaRecordedRun S pre ns ls
def iaAJPlainPair (x y : Term) : Term := exB x y
def iaAJCertCA (s : Subst) := exB (exP "01") (exB (iaPubV s "CA") (exB (exPk (iaFreshV s "privkCA")) (iaPubV s "CA")))
def iaAJCertIss (s : Subst) := exB (exP "02") (exB (iaPubV s "Issuer") (exB (exPk (iaFreshV s "privkIssuer")) (iaPubV s "CA")))
def iaAJHaveCA (s : Subst) := exB (exP "01") (exB (iaPubV s "CA") (exB (iaMsgV s "pubkCA") (iaPubV s "CA")))
def iaAJHaveIss (s : Subst) := exB (exP "02") (exB (iaPubV s "Issuer") (exB (iaMsgV s "pubkIssuer") (iaPubV s "CA")))
def iaAJRecSDA (s : Subst) := exHash (exB (iaFreshV s "PAN") (exB (iaFreshV s "expDate") (iaMsgV s "AIP")))
def iaAJCertCard (s : Subst) := exB (exP "14") (exB (iaAJRecSDA s) (exExp exG (iaFreshV s "dC")))
def iaAJProtected (s : Subst) := exB (iaFreshV s "PAN") (exB (iaFreshV s "expDate") (exB (iaAJCertCard s) (exSign (iaAJCertCard s) (iaFreshV s "privkIssuer"))))
def iaAJRecInput (s : Subst) := exB (msSenc (exB (iaFreshV s "PAN") (exB (iaMsgV s "expDate") (exB (iaTerminalCertBody s) (iaMsgV s "sign4")))) (iaMsgV s "SKc")) (exB (iaPubV s "CA") (exB (iaAJHaveIss s) (iaMsgV s "sign2")))
def iaAJCertCAPrem (s : Subst) : Fact := ⟨⟨"CertCA",true,2⟩,[iaPubV s "CA",exB (iaAJHaveCA s) (iaMsgV s "sign1")]⟩

theorem iaAJSpentSame : ∀ {S pre ns rs ρ τ x}, iaRecordedRun S pre ns rs → ρ ∈ rs → τ ∈ rs → frFact x ∈ ρ.prems → frFact x ∈ τ.prems → ρ = τ := by
  intro S pre ns rs ρ τ x hr hρ hτ hp hq
  have h := iaRecordedSpendUnique hr x
  have ha : ρ ∈ rs.filter (fun r => decide (frFact x ∈ r.prems)) := List.mem_filter.mpr ⟨hρ, by simp [hp]⟩
  have hb : τ ∈ rs.filter (fun r => decide (frFact x ∈ r.prems)) := List.mem_filter.mpr ⟨hτ, by simp [hq]⟩
  have hl : (rs.filter (fun r => decide (frFact x ∈ r.prems))).length = 1 := by
    have hh := List.length_pos_of_mem ha
    omega
  obtain ⟨a,haa⟩ := List.length_eq_one_iff.mp hl
  rw [haa] at ha hb
  exact (List.eq_of_mem_singleton ha).trans (List.eq_of_mem_singleton hb).symm

theorem iaRecordedIndex : ∀ {S tr ns rs}, iaRecordedRun S tr ns rs → ∀ (i : Nat) (a : List Fact), tr[i]? = some a → ∃ (P : List Fact) (pre : List (List Fact)) (ns' : List Term) (ls : List Rule) (ρ r : Rule) (s : Subst) (post : List Rule), pre = tr.take i ∧ rs = ls ++ ρ :: post ∧ iaRecordedRun P pre ns' ls ∧ r ∈ thy.protocol ∪ {freshRule} ∧ s.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst s) ∧ FactMultiset.EqE thy.equations thy.sig (↑a) (r.subst s).acts ∧ (∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst s) u) := by
  intro S tr ns rs h
  induction h with
  | nil => simp
  | @step S U tr ns rs ρ acts hrun hst hacts hnf ih | @fresh S U tr ns rs ρ acts z hrun hst hacts hfx hns ih =>
    intro k a hk
    by_cases hk' : k < tr.length
    · rw [List.getElem?_append_left hk'] at hk
      obtain ⟨P,pre,ns',ls,rr,r,s,post,hp,hr,hP,hrest⟩ := ih k a hk
      refine ⟨P,pre,ns',ls,rr,r,s,post ++ [ρ],?_,by simp [hr,List.append_assoc],hP,hrest⟩
      rw [hp,List.take_append_of_le_length (Nat.le_of_lt hk')]
    · have hl := (List.getElem?_eq_some_iff.1 hk).choose
      simp only [List.length_append,List.length_singleton] at hl
      have hkk : k = tr.length := by omega
      subst k
      rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hk
      have hEqA : acts = a := Option.some.inj hk
      subst a
      have hused : ∀ p ∈ ρ.prems, p ∈ S := fun _ hp => hst.mem_prem hp
      obtain ⟨_,⟨r,hr,σ,hσ,rfl⟩,_,hEq,_⟩ := hst
      refine ⟨S,tr,ns,rs,ρ,r,σ,[],by simp,rfl,hrun,hr,hσ,hEq,hacts ▸ hEq.2.2.1,?_⟩
      intro p hp
      obtain ⟨u,hu,he⟩ := hEq.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hp)
      exact ⟨u,hused u hu,he⟩

inductive iaAJBaseSeed (c : Const → iaVal) (rs : List Rule) : Nat → Prop where
  | truth : iaAJBaseSeed c rs (2 + iaPack 5 0)
  | pk (x : iaAug) : iaAJBaseSeed c rs (2 + iaPack 3 (iaAugCode x))
  | hash (x : iaAug) : iaAJBaseSeed c rs (2 + iaPack 8 (iaAugCode x))
  | issuer (s : Subst) : s.valuation thy.sig → iaAJRow rs rule_Create_Issuer s → iaAJBaseSeed c rs (2 + iaPack 4 (iaPack (iaAugCode (iaAugEv c (iaAJCertIss s))) (iaAugCode (iaAugEv c (iaFreshV s "privkCA")))))
  | card (s : Subst) : s.valuation thy.sig → iaAJRow rs rule_Set_Records_C8 s → iaAJBaseSeed c rs (2 + iaPack 4 (iaPack (iaAugCode (iaAugEv c (iaAJCertCard s))) (iaAugCode (iaAugEv c (iaFreshV s "privkIssuer")))))
  | cryptogram (s : Subst) (m : String) (r : Rule) : (m = "CopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_CopyIAD_C8 ∨ m = "NoCopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8) → s.valuation thy.sig → iaAJRow rs r s →
      iaAJBaseSeed c rs (2 + iaPack 6 (iaPack (iaAugCode (iaAugEv c (exA "f" [iaFreshV s "MK",iaMsgV s "ATC"]))) (iaAugCode (iaAugEv c (exB (iaCardX s) (exB (iaCardAIP s m) (exB (iaMsgV s "ATC") (iaCardIAD s m))))))))
  | cardmac (s : Subst) (m : String) (r : Rule) : (m = "CopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_CopyIAD_C8 ∨ m = "NoCopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8) → s.valuation thy.sig → iaAJRow rs r s →
      iaAJBaseSeed c rs (2 + iaPack 6 (iaPack (iaAugCode (iaAugEv c (iaMsgV s "SKi"))) (iaAugCode (iaAugEv c (exB (exP "0000") (exB (iaCardAC s m (iaCardIAD s m)) (iaCardInner s m)))))))
inductive iaAJWorldSeed (c : Const → iaVal) (rs : List Rule) : Nat → Prop where
  | base {i} : iaAJBaseSeed c rs i → iaAJWorldSeed c rs i
  | symmetric (x y : iaAug) : iaAJGood (iaAJBaseSeed c rs) x → iaAJWorldSeed c rs (2 + iaPack 1 (iaPack (iaAugCode x) (iaAugCode y)))
abbrev iaAJWorldKnown (c : Const → iaVal) (rs : List Rule) (t : Term) : Prop := iaAJGood (iaAJWorldSeed c rs) (iaAugEv c t)

theorem iaAJMono : ∀ {a b : Nat → Prop}, (∀ i, a i → b i) → ∀ v, iaAJKnown a v → iaAJKnown b v := by
  intro a b hab v hv
  have h : ∀ j, iaAJAtom a j → iaAJAtom b j := by
    intro j hj
    induction hj with
    | seed he => exact .seed (hab _ he)
    | unary t x ht hx _ ih => exact .unary t x ht hx ih
    | binary t x y ht h1 _ h2 _ ih1 ih2 => exact .binary t x y ht h1 ih1 h2 ih2
  exact ⟨hv.1,fun i hi => h _ (hv.2 i hi)⟩

theorem iaAJTraceList : ∀ {n : Nat} {tr : Trace n} {trl : List (List Fact)} {q : Rat} {f : Fact}, tr.toList = trl.map actSet → iaAt tr q f → ∃ i : Nat, q = (i : Rat) + 1 ∧ iaAtList trl i f := by
  intro n tr trl q f ht ha
  obtain ⟨_,g,⟨i,hi,hq,hg⟩,he⟩ := ha
  have hlen : trl.length = n := by simpa using (congrArg List.length ht).symm
  have hi' : i < trl.length := hlen.symm ▸ hi
  have hrow := congrArg (fun ys : List (Set Fact) => ys[i]?) ht
  rw [List.getElem?_eq_getElem (by simpa using hi), Vector.getElem_toList, List.getElem?_map, List.getElem?_eq_getElem hi'] at hrow
  rw [Option.some.inj hrow] at hg
  exact ⟨i,hq,trl[i],List.getElem?_eq_getElem hi',g,Multiset.mem_coe.mp hg,he⟩

theorem iaAJSeedClasses : ∀ {c rs tag x y}, iaAJOpaque2 (iaAJWorldSeed c rs) tag x y → (tag = 1 ∧ iaAJGood (iaAJBaseSeed c rs) x) ∨ (tag = 4 ∧ ((∃ s : Subst, s.valuation thy.sig ∧ iaAJRow rs rule_Create_Issuer s ∧ x = iaAugEv c (iaAJCertIss s) ∧ y = iaAugEv c (iaFreshV s "privkCA")) ∨ (∃ s : Subst, s.valuation thy.sig ∧ iaAJRow rs rule_Set_Records_C8 s ∧ x = iaAugEv c (iaAJCertCard s) ∧ y = iaAugEv c (iaFreshV s "privkIssuer")))) ∨ (tag = 6 ∧ ∃ (s : Subst) (m : String) (r : Rule), (m = "CopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_CopyIAD_C8 ∨ m = "NoCopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8) ∧ s.valuation thy.sig ∧ iaAJRow rs r s ∧ ((x = iaAugEv c (exA "f" [iaFreshV s "MK",iaMsgV s "ATC"]) ∧ y = iaAugEv c (exB (iaCardX s) (exB (iaCardAIP s m) (exB (iaMsgV s "ATC") (iaCardIAD s m))))) ∨ (x = iaAugEv c (iaMsgV s "SKi") ∧ y = iaAugEv c (exB (exP "0000") (exB (iaCardAC s m (iaCardIAD s m)) (iaCardInner s m)))))) ∨ tag = 3 ∨ tag = 8 ∨ tag = 5 := by
  intro c rs tag x y h
  change iaAJWorldSeed c rs (2 + iaPack tag (iaPack (iaAugCode x) (iaAugCode y))) at h
  generalize hi : 2 + iaPack tag (iaPack (iaAugCode x) (iaAugCode y)) = i at h
  have same : ∀ (u : Nat) (a b : iaAug), 2 + iaPack tag (iaPack (iaAugCode x) (iaAugCode y)) = 2 + iaPack u (iaPack (iaAugCode a) (iaAugCode b)) → tag = u ∧ x = a ∧ y = b := by
    intro u a b he
    have he' : iaPack tag (iaPack (iaAugCode x) (iaAugCode y)) = iaPack u (iaPack (iaAugCode a) (iaAugCode b)) := by omega
    obtain ⟨ht,hp⟩ := iaPackInject he'
    obtain ⟨ha,hb⟩ := iaPackInject hp
    exact ⟨ht,iaAugCodeInject ha,iaAugCodeInject hb⟩
  cases h with
  | symmetric a b ha =>
    obtain ⟨rfl,rfl,rfl⟩ := same 1 a b hi
    exact .inl ⟨rfl,ha⟩
  | base hh =>
    cases hh with
    | truth =>
      have he : iaPack tag (iaPack (iaAugCode x) (iaAugCode y)) = iaPack 5 0 := by omega
      exact .inr (.inr (.inr (.inr (.inr (iaPackInject he).1))))
    | pk a =>
      have he : iaPack tag (iaPack (iaAugCode x) (iaAugCode y)) = iaPack 3 (iaAugCode a) := by omega
      exact .inr (.inr (.inr (.inl (iaPackInject he).1)))
    | hash a =>
      have he : iaPack tag (iaPack (iaAugCode x) (iaAugCode y)) = iaPack 8 (iaAugCode a) := by omega
      exact .inr (.inr (.inr (.inr (.inl (iaPackInject he).1))))
    | issuer s hs hr =>
      obtain ⟨ht,hx,hy⟩ := same 4 _ _ hi
      exact .inr (.inl ⟨ht,.inl ⟨s,hs,hr,hx,hy⟩⟩)
    | card s hs hr =>
      obtain ⟨ht,hx,hy⟩ := same 4 _ _ hi
      exact .inr (.inl ⟨ht,.inr ⟨s,hs,hr,hx,hy⟩⟩)
    | cryptogram s m r he hs hr =>
      obtain ⟨ht,hx,hy⟩ := same 6 _ _ hi
      exact .inr (.inr (.inl ⟨ht,s,m,r,he,hs,hr,.inl ⟨hx,hy⟩⟩))
    | cardmac s m r he hs hr =>
      obtain ⟨ht,hx,hy⟩ := same 6 _ _ hi
      exact .inr (.inr (.inl ⟨ht,s,m,r,he,hs,hr,.inr ⟨hx,hy⟩⟩))

theorem iaAJTermEq : ∀ c {t u}, EqE thy.equations thy.sig t u → iaAugEv c t = iaAugEv c u := by
  intro c t u h
  exact Model.eval_sound (iaAugSound c) (fun _ => (iaZeroVal,iaQBase)) h

theorem iaAJWorldSeedTag : ∀ {c rs t p}, iaAJWorldSeed c rs (2 + iaPack t p) → t ∈ ([1,3,4,5,6,8] : List Nat) := by
  intro c rs t p h
  generalize he : 2 + iaPack t p = i at h
  have ht : ∀ j q, 2 + iaPack t p = 2 + iaPack j q → t = j := by
    intro j q h
    exact (iaPackInject (show iaPack t p = iaPack j q by omega)).1
  cases h with
  | symmetric x y hx => simpa [ht _ _ he]
  | base h => cases h <;> simpa [ht _ _ he]

theorem iaAJWorldValid : ∀ c rs, iaAJValid (iaAJWorldSeed c rs) := by
  intro c rs
  refine ⟨.base .truth,?_,?_,?_⟩
  · intro x y h
    have h' := iaAJSeedClasses h
    simp at h'
  · intro x y h _
    have h' := iaAJSeedClasses h
    simp at h'
    exact iaAJMono (fun _ => iaAJWorldSeed.base) x.1 h'
  · intro x y h
    have h' := iaAJSeedClasses h
    simp at h'

theorem iaAJPairKnown : ∀ {seed c x y}, iaAJValid seed → (iaAJGood seed (iaAugEv c (exB x y)) ↔ iaAJGood seed (iaAugEv c x) ∧ iaAJGood seed (iaAugEv c y)) := by
  intro seed c x y hv
  change iaAJKnown seed (iaAugTwo 0 (iaAugEv c x) (iaAugEv c y)) ↔ _
  constructor
  · intro h
    rcases iaAJUnmake (by decide : 0 ∉ iaAJUnary) h with h | h
    · exact hv.2.1 _ _ h
    · exact h
  · rintro ⟨hx,hy⟩
    exact iaAJMake.2 (by decide) hx hy

theorem iaAJRecordedRowPrem : ∀ {S tr ns rs} {ρ r : Rule} {s : Subst} {p : Fact}, iaRecordedRun S tr ns rs → ρ ∈ rs → ρ.EqE thy.equations thy.sig (r.subst s) → p ∈ r.prems → (p.subst s).symbol.persistent = true → ∃ f ∈ S, Fact.EqE thy.equations thy.sig (p.subst s) f := by
  intro S tr ns rs ρ r s p hr
  induction hr with
  | nil => simp
  | @step S U tr ns rs rr acts hr hst hacts hnf ih | @fresh S U tr ns rs rr acts _ hr hst hacts _ _ ih =>
    intro hm he hp hpers
    rw [List.mem_append,List.mem_singleton] at hm
    obtain ⟨f,hf,hfe⟩ : ∃ f ∈ S, Fact.EqE thy.equations thy.sig (p.subst s) f := by
      rcases hm with hm | rfl
      · exact ih hm he hp hpers
      · obtain ⟨f,hf,hfe⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst s) hp)
        exact ⟨f,hst.mem_prem hf,hfe⟩
    exact ⟨f,iaPersistentStep hst (by rw [← hfe.1]; exact hpers) hf,hfe⟩

theorem iaAJNoKDF : ∀ {c rs d}, (iaAugEv c d).1.1.2.2.2 = true → ¬ iaAJWorldKnown c rs (exKI d) := by
  intro c rs d htag h
  change iaAJKnown (iaAJWorldSeed c rs) (iaAugOne 7 (iaAugEv c d)) at h
  have hb := iaAJBit.mp h
  generalize he : 2 + iaPack 7 (iaAugCode (iaAugEv c d)) = i at hb
  cases hb with
  | seed hh =>
    have hseed : iaAJWorldSeed c rs (2 + iaPack 7 (iaAugCode (iaAugEv c d))) := he.symm ▸ hh
    have htag := iaAJWorldSeedTag hseed
    simp at htag
  | unary t x _ hx _ =>
    have hE : iaPack 7 (iaAugCode (iaAugEv c d)) = iaPack t (iaAugCode x) := by omega
    have hx' := iaAugCodeInject (iaPackInject hE).2
    subst x
    exact Bool.noConfusion (hx.1.symm.trans htag)
  | binary t x y ht _ _ _ _ =>
    have hE : iaPack 7 (iaAugCode (iaAugEv c d)) = iaPack t (iaPack (iaAugCode x) (iaAugCode y)) := by omega
    have ht' := (iaPackInject hE).1
    subst t
    simp [iaAJBinary] at ht

theorem iaAJDifferentCtor : ∀ {t u : Nat} {x y z : iaAug}, iaAugTwo t x y = iaAugOne u z → t = u := by
  intro t u x y z h
  exact (iaAtomInject h).1

theorem iaAJStateTransfer : ∀ {c seed S U ρ r σ}, LStep thy.equations thy.sig thy.protocol S ρ U → ρ.EqE thy.equations thy.sig (Rule.subst σ r) → iaAJState c seed S → (iaAJInputs c seed r σ → iaAJOutputs c seed r σ) → iaAJState c seed U := by
  intro c seed S U ρ r σ hst he hs hforward f hf
  rcases hst.mem_succ hf with h | h
  · exact hs f h
  · obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem h
    rw [Rule.subst_concs,Multiset.mem_map] at hg
    obtain ⟨p,hp,rfl⟩ := hg
    apply iaAJFactEquiv hfg
    apply hforward _ p hp
    intro g hg
    obtain ⟨a,ha,hga⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst σ) hg)
    exact iaAJFactEquiv hga (hs a (hst.mem_prem ha))

theorem iaAJGoodSubst : ∀ (t : Term) {s : Subst}, s.valuation thy.sig → t.sort ≼ .msg → t.wellSorted thy.sig → iaGoodMsg (t.subst s) := by
  intro t s hs hsort hw
  exact ⟨⟨msSort_subst t s _ hs.2 hsort,Term.ground_subst hs.1 t⟩,msSorted_subst t s _ hs.2 hw⟩

theorem iaAJKnowState : ∀ {c seed S t}, iaAJState c seed S → iaKnowE S t → iaAJGood seed (iaAugEv c t) := by
  intro c seed S t hs h
  obtain ⟨f,hf,he⟩ := h
  exact iaAJFactEquiv he (hs f hf) 0 (show 0 ∈ iaAJIndices "K" from by decide) t rfl

theorem iaAJMacSource : ∀ {c rs s d}, EqE thy.equations thy.sig (iaMsgV s "SKi") (exKI d) → (iaAugEv c d).1.1.2.2.2 = true → iaAJWorldKnown c rs (iaNoCopyACInput s) → ∃ (a : Subst) (m : String) (r : Rule), (m = "CopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_CopyIAD_C8 ∨ m = "NoCopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8) ∧ a.valuation thy.sig ∧ iaAJRow rs r a ∧ iaAugEv c (iaCardOuter a m) = iaAugEv c (iaTerminalOuter s) := by
  intro c rs s d hkd htag h
  have hE := iaAJTermEq c hkd
  have hkey : ¬ iaAJWorldKnown c rs (iaMsgV s "SKi") := by
    change ¬ iaAJGood (iaAJWorldSeed c rs) (iaAugEv c (iaMsgV s "SKi"))
    rw [hE]
    exact iaAJNoKDF htag
  have hv := iaAJWorldValid c rs
  have hk : iaAJWorldKnown c rs (iaTerminalOuter s) := by
    unfold iaNoCopyACInput at h
    exact ((iaAJPairKnown hv).mp ((iaAJPairKnown hv).mp ((iaAJPairKnown hv).mp ((iaAJPairKnown hv).mp ((iaAJPairKnown hv).mp h).2).2).2).2).2
  let x := iaAugEv c (iaMsgV s "SKi")
  let y := iaAugEv c (exB (exP "0000") (exB (iaMsgV s "AC") (iaTerminalInner s)))
  change iaAJKnown (iaAJWorldSeed c rs) (iaAugTwo 6 x y) at hk
  rcases iaAJUnmake (by decide : 6 ∉ iaAJUnary) hk with hseed | hf
  · have hc := iaAJSeedClasses hseed
    simp only [Nat.reduceEqDiff, false_and, false_or, or_false, true_and] at hc
    obtain ⟨a,m,r,hm,ha,hr,he⟩ := hc
    rcases he with he | ⟨h1,h2⟩
    · have hh := congrArg Prod.fst (he.1.symm.trans hE)
      have hh' : 10 = 7 := iaAJDifferentCtor hh
      omega
    · refine ⟨a,m,r,hm,ha,hr,?_⟩
      apply Prod.ext
      · change iaAugTwo 6 (iaAugEv c (iaMsgV a "SKi")) (iaAugEv c (exB (exP "0000") (exB (iaCardAC a m (iaCardIAD a m)) (iaCardInner a m)))) = iaAugTwo 6 x y
        rw [h1,h2]
      · change iaQFn _ [_,_] = iaQFn _ [_,_]
        exact congrArg₂ (fun a b : iaAug => iaQFn ⟨"MAC",2⟩ [a.2,b.2]) h1.symm h2.symm
  · exact (hkey hf.1).elim

theorem iaAJMacPersistentKey : ∀ {S tr ns rs r s m}, iaRecordedRun S tr ns rs → (m = "CopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_CopyIAD_C8 ∨ m = "NoCopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8) → iaAJRow rs r s → iaBinaryE S "Shk" (iaFreshV s "PAN") (iaFreshV s "MK") := by
  intro S tr ns rs r s m hrun hmode hrow
  obtain ⟨ρ,hρ,he⟩ := hrow
  let f : Fact := ⟨⟨"Shk",true,2⟩,[iaVar "PAN" .fresh, iaVar "MK" .fresh]⟩
  have hf : f ∈ r.prems := by
    rcases hmode with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide +kernel
  exact iaAJRecordedRowPrem hrun hρ he hf rfl

theorem iaAJNoCopyMode : ∀ {a b : Term}, ¬ EqE thy.equations thy.sig (exB a (exP "CopyIAD")) (exB b (exP "NoCopyIAD")) := by
  intro a b h
  have he := (iaModelPairArgs (Model.eval_sound exModelSound (fun _ _ => false) h)).2
  have hh := congrFun he 11
  change true = false at hh
  contradiction

theorem iaAJOuterWS : (∀ s : Subst, s.valuation thy.sig → iaGoodMsg (iaTerminalOuter s)) ∧ (∀ (s : Subst) (m : String), s.valuation thy.sig → m ∈ ["CopyIAD","NoCopyIAD"] → iaGoodMsg (iaCardOuter s m)) := by
  constructor
  · intro s hs
    change iaGoodMsg ((iaTerminalOuter Term.var).subst s)
    apply iaAJGoodSubst _ hs rfl
    simp [iaTerminalOuter,iaTerminalInner,iaMacDetail,iaTerminalX,iaPubV,iaMsgV,iaFreshV,exMac,exA,exHash,exB,msPair,exP,Term.wellSorted,thy]
  · intro s m hs hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl
    · change iaGoodMsg ((iaCardOuter Term.var "CopyIAD").subst s)
      apply iaAJGoodSubst _ hs rfl
      simp [iaCardOuter,iaCardAC,iaCardIAD,iaCardInner,iaCardDetail,iaCardX,iaCardAIP,iaFreshV,iaMsgV,exMac,exA,exHash,exB,msPair,exP,Term.wellSorted,thy]
    · change iaGoodMsg ((iaCardOuter Term.var "NoCopyIAD").subst s)
      apply iaAJGoodSubst _ hs rfl
      simp [iaCardOuter,iaCardAC,iaCardIAD,iaCardInner,iaCardDetail,iaCardX,iaCardAIP,iaFreshV,iaMsgV,exMac,exA,exHash,exB,msPair,exP,Term.wellSorted,thy]

theorem iaAJGpoSafeR : ∀ {c rs s}, iaAJWorldKnown c rs (iaTerminalGpoInput s) → iaAJWorldKnown c rs (iaMsgV s "r") := by
  intro c rs s h
  have hv := iaAJWorldValid c rs
  have hs := ((iaAJPairKnown hv).mp ((iaAJPairKnown hv).mp ((iaAJPairKnown hv).mp h).2).2).2
  change iaAJKnown _ (iaAugTwo 1 (iaAugEv c (exB (exP "CMC") (iaMsgV s "r"))) (iaAugEv c (exKC (iaTerminalDH s)))) at hs
  have hk : iaAJWorldKnown c rs (exB (exP "CMC") (iaMsgV s "r")) := by
    rcases iaAJUnmake (by decide : 1 ∉ iaAJUnary) hs with hx | hx
    · have hh := iaAJSeedClasses hx
      simp at hh
      exact iaAJMono (fun _ => iaAJWorldSeed.base) _ hh
    · exact hx.1
  exact ((iaAJPairKnown hv).mp hk).2

theorem iaAJTagCompute : ∀ (c : Const → iaVal) {q r dC dT blind supplied : Term}, EqE thy.equations thy.sig q (exExp exG dC) → EqE thy.equations thy.sig (exExp q r) blind → EqE thy.equations thy.sig supplied dT → (iaAugEv c dC).1.2.testBit 0 = true → (iaAugEv c dC).1.2.testBit 1 = false → (iaAugEv c dT).1.2.testBit 0 = false → (iaAugEv c dT).1.2.testBit 1 = true → iaTagSafe (iaAugEv c r).1 → (iaAugEv c (exExp blind supplied)).1.1.2.2.2 = true := by
  intro c q r dC dT blind supplied hq hb hd hc0 hc1 ht0 ht1 hr
  have e1 := iaAJTermEq c hq
  have e2 := iaAJTermEq c hb
  have e3 := iaAJTermEq c hd
  have he : (iaAugEv c (exExp blind supplied)).1 = ((false,false,false,true),0) := by
    change iaAction (iaAugEv c blind).1 (iaAugEv c supplied).1 = _
    rw [← e2,e3]
    change iaAction (iaAction (iaAugEv c q).1 (iaAugEv c r).1) (iaAugEv c dT).1 = _
    rw [e1]
    exact iaTwoExponentTag (iaAugEv c dC).1 (iaAugEv c dT).1 (iaAugEv c r).1 hc0 hc1 ht0 ht1 hr.2.1 hr.2.2
  rw [he]

theorem iaAJCryptogramFromTagged : ∀ {S pre ns rs c s d}, iaRecordedRun S pre ns rs → s.valuation thy.sig → EqE thy.equations thy.sig (iaAIP s) exAIP → EqE thy.equations thy.sig (iaMsgV s "SKi") (exKI d) → (iaAugEv c d).1.1.2.2.2 = true → iaAJWorldKnown c rs (iaNoCopyACInput s) → ∃ a : Subst, a.valuation thy.sig ∧ iaBinaryE S "Shk" (iaFreshV s "PAN") (iaFreshV a "MK") ∧ EqE thy.equations thy.sig (iaMac a) (iaMsgV s "AC") ∧ EqE thy.equations thy.sig (iaMsgV a "ATC") (iaMsgV s "ATC") ∧ EqE thy.equations thy.sig (iaMsgV a "X") (iaTerminalX s) ∧ EqE thy.equations thy.sig (iaMsgV a "AIP") (iaAIP s) := by
  intro S pre ns rs c s d hrun hs hAIP hkey htag hknown
  obtain ⟨a,m,r,hm,ha,hrow,he⟩ := iaAJMacSource hkey htag hknown
  have hm' : m ∈ ["CopyIAD","NoCopyIAD"] := by rcases hm with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  have hws1 := iaAJOuterWS.2 a m ha hm'
  have hws2 := iaAJOuterWS.1 s hs
  have heq : iaTypedEq (iaCardOuter a m) (iaTerminalOuter s) := ⟨hws1,hws2,(iaAugFaithful c ⟨_,hws1⟩ ⟨_,hws2⟩).mp he⟩
  obtain ⟨hac,hx,hatc,hpan,haip⟩ := iaOuterTransfer heq
  have hmode : m = "NoCopyIAD" := by
    rcases hm with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact (iaAJNoCopyMode (haip.trans hAIP)).elim
    · rfl
  subst m
  let vX : Var := ⟨"X",.msg⟩
  let vA : Var := ⟨"AIP",.msg⟩
  let b : Subst := fun v => if v = vX then iaCardX a else if v = vA then iaCardAIP a "NoCopyIAD" else a v
  have hX : iaGoodMsg (iaCardX a) := by
    change iaGoodMsg ((iaCardX Term.var).subst a)
    apply iaAJGoodSubst _ ha rfl
    simp [iaCardX,iaMsgV,exB,msPair,thy,Term.wellSorted]
  have hA : iaGoodMsg (iaCardAIP a "NoCopyIAD") := by
    change iaGoodMsg ((iaCardAIP Term.var "NoCopyIAD").subst a)
    apply iaAJGoodSubst _ ha rfl
    simp [iaCardAIP,iaMsgV,exP,exB,msPair,thy,Term.wellSorted]
  have hb : b.valuation thy.sig := by
    refine ⟨fun v => ?_,fun v => ?_⟩ <;> dsimp [b] <;> split
    · exact hX.1.2
    · split
      · exact hA.1.2
      · exact ha.1 v
    · rename_i he
      subst v
      exact ⟨hX.2,hX.1.1⟩
    · split
      · rename_i he
        subst v
        exact ⟨hA.2,hA.1.1⟩
      · exact ha.2 v
  have hpan' : iaFreshV a "PAN" = iaFreshV s "PAN" := iaFreshValInject ha hs rfl rfl hpan
  have hShk := iaAJMacPersistentKey hrun hm hrow
  rw [hpan'] at hShk
  exact ⟨b,hb,hShk,hac,hatc,hx,haip⟩

def iaAJCredNames : List String := ["LtkCA","LtkIssuer","ECCPrivKeyCard","Terminal_May_Compromise"]
def iaAJCredCheck (r : Rule) : Prop := ∀ f ∈ r.concs, ∀ k ∈ ([0,1,2,3] : List Nat), f.symbol.name = iaAJCredNames[k]?.getD "" → r = iaAJCredRule k ∧ f = iaAJCredFact k (.var (iaAJCredID k)) (.var (iaAJCredKey k))
instance iaAJDecCredCheck (r : Rule) : Decidable (iaAJCredCheck r) := by unfold iaAJCredCheck; infer_instance
def iaAJPubTrust (c : Const → iaVal) (seed : Nat → Prop) : Prop := ∀ n, iaAJKnown seed (c (.pub n))
def iaAJStepLicense {n : Nat} (tr : Trace n) (rs : List Rule) (c : Const → iaVal) (seed : Nat → Prop) : Prop :=
  ∀ {S U pre ns ls} {ρ r : Rule} {s : Subst}, iaAJPrefix tr rs S pre ns ls → (ls ++ [ρ]) <+: rs →
  tr.toList[pre.length]? = some (TamarinLib.set ρ.acts) →
  LStep thy.equations thy.sig thy.protocol S ρ U → r ∈ thy.protocol ∪ {freshRule} → ρ.EqE thy.equations thy.sig (r.subst s) → s.valuation thy.sig → iaAJInputs c seed r s → iaAJOutputs c seed r s

theorem iaAJActionLookup : ∀ {n : Nat} {tr : Trace n} {rs S pre ns f q}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → iaAt tr q f → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls : List Rule) (r : Rule) (s : Subst), iaAJPrefix tr rs P pre' ns' ls ∧ r ∈ thy.protocol ∪ {freshRule} ∧ s.valuation thy.sig ∧ (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst s)) ∧ (∀ g ∈ r.acts, iaAt tr q (g.subst s)) ∧ (∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst s) u) := by
  intro n tr rs S pre ns f q htr hr h
  obtain ⟨i,hq,a,ha,g,hg,hge⟩ := iaAJTraceList htr h
  obtain ⟨P,pre',ns',ls,ρ,r,s,post,hp,hls,hP,hR,hs,hρ,hacts,hprem⟩ := iaRecordedIndex hr i a ha
  have hil := (List.getElem?_eq_some_iff.mp ha).choose
  have hpl : pre'.length = i := by simp [hp,List.length_take,Nat.min_eq_left (Nat.le_of_lt hil)]
  have hpre : iaAJPrefix tr rs P pre' ns' ls := by
    refine ⟨?_,⟨ρ::post,hls.symm⟩,hP⟩
    rw [hpl,hp,htr,List.map_take]
  refine ⟨P,pre',ns',ls,r,s,hpre,hR,hs,?_,?_,hprem⟩
  · obtain ⟨u,hu,he⟩ := hacts.mem (Multiset.mem_coe.mpr hg)
    rw [Rule.subst_acts,Multiset.mem_map] at hu
    obtain ⟨v,hv,rfl⟩ := hu
    exact ⟨v,hv,hge.trans he⟩
  · intro u hu
    obtain ⟨v,hv,he⟩ := hacts.symm.mem (Multiset.mem_map_of_mem (Fact.subst s) hu)
    rw [hq]
    exact iaAtListToTrace htr ⟨a,ha,v,Multiset.mem_coe.mp hv,he⟩

theorem iaAJLookup : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (acts : List Fact) (post : List (List Fact)) (ρ r : Rule) (s : Subst), iaAJPrefix tr rs P pre' ns' ls' ∧ pre = pre' ++ acts :: post ∧ ρ ∈ rs ∧ r ∈ thy.protocol ∪ {freshRule} ∧ s.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst s) ∧ (∃ g ∈ r.concs, Fact.EqE thy.equations thy.sig f (g.subst s)) ∧ FactMultiset.EqE thy.equations thy.sig (↑acts) (r.subst s).acts ∧ (∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst s) u) ∧ (∀ x, frFact x ∈ (r.subst s).prems → x.isFreshName → frFact x ∈ ρ.prems) := by
  intro n tr rs S pre ns ls f hp h
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨P,pre',ns',acts,post,ls',ts,ρ,r,s,ht,hls,hP,hr,hs,hρ,⟨g,hg,hgE⟩,hacts,hpm,hfr,_⟩ := iaRecordedSource hp.2.2 u hu
  have hls' : ls' <+: ls := ⟨ρ::ts,hls.symm⟩
  have hm : ρ ∈ rs := hp.2.1.sublist.subset (by rw [hls]; simp)
  exact ⟨P,pre',ns',ls',acts,post,ρ,r,s,⟨iaPrefixRefine hp.1 ⟨acts::post,ht⟩,hls'.trans hp.2.1,hP⟩,ht,hm,hr,hs,hρ,⟨g,hg,he.trans hgE⟩,hacts,hpm,hfr⟩

theorem iaAJCredProducer : ∀ r ∈ thy.protocol ∪ {freshRule}, iaAJCredCheck r := by
  intro r hr
  rcases Set.mem_union _ _ _ |>.mp hr with hr | hr
  · rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro g hg k hk hn
      simp [MD.fn] at hg
      subst g
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> simp [kFact,iaAJCredNames] at hn
  · rw [Set.mem_singleton_iff] at hr
    subst r
    decide +kernel

theorem iaAJFrShape : ∀ (s : Subst) v, s.valuation thy.sig → v.sort = .fresh → (s v).isFreshName := by
  intro s v hs hv
  obtain ⟨a,h⟩ := iaFreshValShape s v hs hv
  rw [h]
  rfl

theorem iaAJWorldAt : ∀ {n : Nat} {tr : Trace n} {i : Nat} {ρ r : Rule} {s : Subst} {p : Fact}, tr.toList[i]? = some (TamarinLib.set ρ.acts) → ρ.EqE thy.equations thy.sig (r.subst s) → p ∈ r.acts → iaAt tr ((i : Rat) + 1) (p.subst s) := by
  intro n tr i ρ r s p ht he hp
  obtain ⟨hi,hget⟩ := List.getElem?_eq_some_iff.mp ht
  have hi' : i < n := by simpa using hi
  rw [Vector.getElem_toList] at hget
  obtain ⟨f,hf,hfe⟩ := he.2.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst s) hp)
  refine ⟨⟨i+1,⟨by omega,by omega⟩,by push_cast; rfl⟩,f,⟨i,hi',rfl,?_⟩,hfe⟩
  rw [hget]
  exact hf

theorem iaAJCredTemplate : ∀ k ∈ ([0,1,2,3] : List Nat), iaAJCredFact k (.var (iaAJCredID k)) (.var (iaAJCredKey k)) ∈ (iaAJCredRule k).concs ∧ frFact (.var (iaAJCredKey k)) ∈ (iaAJCredRule k).prems ∧ (iaAJCredFact k (.var (iaAJCredID k)) (.var (iaAJCredKey k))).symbol.name = iaAJCredNames[k]?.getD "" := by
  intro k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> decide +kernel

theorem iaAJRunLicensed : ∀ {n : Nat} {tr : Trace n} {rs P pre ns ls c seed}, iaAJStepLicense tr rs c seed → iaAJPrefix tr rs P pre ns ls → iaAJState c seed P := by
  intro n tr rs P pre ns ls c seed hcl hp
  obtain ⟨ht,hL,hr⟩ := hp
  induction hr with
  | nil => simp [iaAJState]
  | @step S U pre ns ls ρ acts hr hst hacts hnf ih | @fresh S U pre ns ls ρ acts _ hr hst hacts _ _ ih =>
    have hp : tr.toList.take pre.length = pre.map actSet := iaPrefixRefine ht ⟨[acts],rfl⟩
    have hpre : ls <+: rs := (List.prefix_append ls [ρ]).trans hL
    have hs := ih hp hpre
    have hat : tr.toList[pre.length]? = some (TamarinLib.set ρ.acts) := by
      have hh := congrArg (fun (l : List (Set Fact)) => l[pre.length]?) ht
      rw [List.getElem?_take,if_pos (by simp),List.getElem?_map,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hh
      simpa [actSet,hacts] using hh
    have h := hst
    obtain ⟨_,⟨r,hR,s,hs',rfl⟩,_,he,_⟩ := h
    exact iaAJStateTransfer hst he hs (hcl ⟨hp,hpre,hr⟩ hL hat hst hR he hs')

theorem iaAJSpentUnmarked : ∀ {S pre ns rs s ρ x}, iaRecordedRun S pre ns rs → ρ ∈ rs → frFact x ∈ ρ.prems → (∀ k < 4, ρ.name ≠ (iaAJCredRule k).name) → ¬ iaAJLow rs s x ∧ ¬ iaAJHigh rs s x := by
  intro S pre ns rs s ρ x hrun hρ hx hn
  constructor
  · rintro ⟨k,hk,p,hp,he,hf,_⟩
    have h := iaAJSpentSame hrun hρ hp hx hf
    exact hn k (by omega) (h ▸ he)
  · rintro ⟨p,hp,he,hf,_⟩
    have h := iaAJSpentSame hrun hρ hp hx hf
    exact hn 3 (by decide) (h ▸ he)

theorem iaAJUseLookup : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls k id x}, iaAJPrefix tr rs S pre ns ls → k ∈ ([0,1,2,3] : List Nat) → (∃ f ∈ S, Fact.EqE thy.equations thy.sig (iaAJCredFact k id x) f) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (s : Subst), iaAJPrefix tr rs P pre' ns' ls' ∧ s.valuation thy.sig ∧ EqE thy.equations thy.sig id (s (iaAJCredID k)) ∧ EqE thy.equations thy.sig x (s (iaAJCredKey k)) ∧ iaAJCredUse rs k (s (iaAJCredID k)) (s (iaAJCredKey k)) ∧ (∀ p ∈ (iaAJCredRule k).prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst s) u) := by
  intro n tr rs S pre ns ls k id x hP hk h
  obtain ⟨P,pre',ns',ls',acts,post,ρ,r,s,hP',_,hρ,hr,hs,he,⟨g,hg,hgE⟩,hA,hprem,hfr⟩ := iaAJLookup hP h
  have hnam : g.symbol.name = iaAJCredNames[k]?.getD "" := by
    have he' := congrArg FactSymbol.name hgE.1
    have hh := (iaAJCredTemplate k hk).2.2
    simp only [Fact.subst_symbol] at he'
    rw [← he',← hh]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨rfl,rfl⟩ := iaAJCredProducer r hr g hg k hk hnam
  have hp : frFact (s (iaAJCredKey k)) ∈ ((iaAJCredRule k).subst s).prems := Multiset.mem_map_of_mem (Fact.subst s) (iaAJCredTemplate k hk).2.1
  have hsort : (iaAJCredKey k).sort = .fresh := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨f,hf,hfE⟩ := he.2.2.2.symm.mem (Multiset.mem_map_of_mem (Fact.subst s) hg)
  have hshape : (iaAJCredFact k (.var (iaAJCredID k)) (.var (iaAJCredKey k))).subst s = iaAJCredFact k (s (iaAJCredID k)) (s (iaAJCredKey k)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  rw [hshape] at hgE hfE
  have h1 : ∀ a b, (iaAJCredFact k a b).args[0]? = some a ∧ (iaAJCredFact k a b).args[1]? = some b := by
    intro a b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  exact ⟨P,pre',ns',ls',s,hP',hs,iaFactArgEq hgE (h1 _ _).1 (h1 _ _).1,iaFactArgEq hgE (h1 _ _).2 (h1 _ _).2,⟨ρ,hρ,he.1,hfr _ hp (iaAJFrShape s _ hs hsort),f,hf,hfE⟩,hprem⟩

theorem iaAJRowDefined : ∀ {S pre ns rs}, iaRecordedRun S pre ns rs → ∀ ρ ∈ rs, ∃ r ∈ thy.protocol ∪ {freshRule}, ∃ s : Subst, s.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst s) := by
  intro S pre ns rs hr
  induction hr with
  | nil => simp
  | @step S U pre ns rs ρ acts hr hst hacts hnf ih | @fresh S U pre ns rs ρ acts _ hr hst hacts _ _ ih =>
    intro r h
    rw [List.mem_append,List.mem_singleton] at h
    rcases h with h | rfl
    · exact ih _ h
    · obtain ⟨_,⟨r,hr,s,hs,rfl⟩,_,he,_⟩ := hst
      exact ⟨r,hr,s,hs,he⟩

theorem iaAJAcceptSent : ∀ {n : Nat} {tr : Trace n} {S pre ns rs q t}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls : List Rule) (s : Subst) (cid : Term), iaAJPrefix tr rs P pre' ns' ls ∧ s.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm s) ∧ iaAcceptSource tr q s ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaSentIssuerPrem s cid) u := by
  intro n tr S pre ns rs q t htr hr ha
  obtain ⟨P,pre',ns',ls,r,s,hP,hR,hs,⟨g,hg,he⟩,hrow,hprem⟩ := iaAJActionLookup htr hr ha
  have hn : g.symbol.name = "TerminalAccepts" := (congrArg FactSymbol.name he.1).symm
  have hc := (iaActionRuleOrigin r hR g hg).1 hn
  have hsrc : iaAcceptSource tr q s := ⟨r,hc,hrow⟩
  rcases hc with rfl | rfl
  · let f := iaSentIssuerPrem Term.var (exP "ARQC")
    refine ⟨P,pre',ns',ls,s,exP "ARQC",hP,hs,?_,hsrc,hprem f (by decide +kernel)⟩
    simp only [rule_Terminal_Commits_ARQC_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    repeat' rcases hg with hg | hg
    all_goals first | exact (Forall2.cons_iff _).mp he.2 |>.1 | simp at hn
  · let f := iaSentIssuerPrem Term.var (exP "TC")
    refine ⟨P,pre',ns',ls,s,exP "TC",hP,hs,?_,hsrc,hprem f (by decide +kernel)⟩
    simp only [rule_Terminal_Commits_TC_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    repeat' rcases hg with hg | hg
    all_goals first | exact (Forall2.cons_iff _).mp he.2 |>.1 | simp at hn

theorem iaAJZeroFresh : ∀ {rs s x}, x.isFreshName → ¬ iaAJLow rs s x → ¬ iaAJHigh rs s x → (iaAugEv (iaAJConst rs s) x).1 = iaZeroVal := by
  classical
  intro rs s x hx hl hh
  obtain ⟨n,rfl⟩ := msFresh_shape x hx
  change ¬ iaAJLow rs s (exF n) at hl
  change ¬ iaAJHigh rs s (exF n) at hh
  change (iaZeroBits, if iaAJHigh rs s (exF n) then 2 else if iaAJLow rs s (exF n) then 1 else 0) = iaZeroVal
  rw [if_neg hh,if_neg hl]
  rfl

theorem iaAJCredRowIdentity : ∀ {S pre ns rs ρ k i j x y f g}, iaRecordedRun S pre ns rs → ρ ∈ rs → k ∈ ([0,1,2,3] : List Nat) → f ∈ ρ.concs → g ∈ ρ.concs → Fact.EqE thy.equations thy.sig (iaAJCredFact k i x) f → Fact.EqE thy.equations thy.sig (iaAJCredFact k j y) g → EqE thy.equations thy.sig i j := by
  intro S pre ns rs ρ k i j x y f g hr hρ hk hf hg hEf hEg
  obtain ⟨r,hR,s,hs,he⟩ := iaAJRowDefined hr ρ hρ
  obtain ⟨a,ha,haE⟩ := he.2.2.2.mem hf
  obtain ⟨b,hb,hbE⟩ := he.2.2.2.mem hg
  rw [Rule.subst_concs,Multiset.mem_map] at ha hb
  obtain ⟨a,ha,rfl⟩ := ha
  obtain ⟨b,hb,rfl⟩ := hb
  have hEa := hEf.trans haE
  have hEb := hEg.trans hbE
  have hn : ∀ i x, (iaAJCredFact k i x).symbol.name = iaAJCredNames[k]?.getD "" := by
    intro i x
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  have haN := (congrArg FactSymbol.name hEa.1).symm.trans (hn i x)
  have hbN := (congrArg FactSymbol.name hEb.1).symm.trans (hn j y)
  have hab := (iaAJCredProducer r hR a ha k hk haN).2.trans (iaAJCredProducer r hR b hb k hk hbN).2.symm
  subst b
  have h := hEa.trans hEb.symm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> exact iaFactArgEq h (i := 0) rfl rfl

theorem iaAJAcceptReady : ∀ {n : Nat} {tr : Trace n} {S pre ns rs q t}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls : List Rule) (u : Fact) (s : Subst) (cid : Term), iaAJPrefix tr rs P pre' ns' ls ∧ u ∈ P ∧ u.symbol.name = "Terminal_Ready_For_CVM_C8" ∧ iaAcceptIdentityTransport (iaSentIssuerPrem s cid) u ∧ s.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm s) ∧ iaAcceptSource tr q s := by
  intro n tr S pre ns rs q t htr hr ha
  obtain ⟨P,pre',ns',ls,s,cid,hP,hs,ht,hsrc,hf⟩ := iaAJAcceptSent htr hr ha
  obtain ⟨R,trR,nsR,lsR,acts,post,ρ,r,σ,hR,_,_,hr',hσ,_,⟨g,hg,he⟩,_,hp,_⟩ := iaAJLookup hP hf
  have hnm : g.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8" := (congrArg FactSymbol.name he.1).symm
  have hr := iaSentRuleOrigin r hr' g hg hnm
  subst r
  simp only [rule_Terminal_Sends_Transaction_to_Issuer_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · have hAt : ∃ p ∈ rule_Terminal_Sends_Transaction_to_Issuer_C8.prems, (p.subst σ).symbol.name = "Terminal_Processed_CVM_C8" ∧ iaAcceptIdentityTransport (iaSentIssuerPrem s cid) (p.subst σ) := by
      refine ⟨_,Multiset.mem_coe.mpr List.mem_cons_self,rfl,?_⟩
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> exact iaFactTransport he [0,1,2,8] _ (by decide)
    obtain ⟨p,hpm,hpn,hident⟩ := hAt
    obtain ⟨Q,trQ,nsQ,lsQ,a',post',ρ',r,τ,hQ,_,_,hr',hτ,_,⟨v,hv,hvE⟩,_,hpp,_⟩ := iaAJLookup hR (hp p hpm)
    have hvName : v.symbol.name = "Terminal_Processed_CVM_C8" := (congrArg FactSymbol.name hvE.1).symm.trans hpn
    obtain ⟨w,hw,hwname,hwT⟩ := iaProcessedPreservesIDs (σ := τ) (iaProcessedRuleOrigin r hr' v hv hvName) hv
    obtain ⟨u',hu',huw⟩ := hpp w hw
    have hAl := iaTransportTrans (iaTransportTrans hident (iaFactTransport hvE _)) (iaTransportTrans hwT (iaFactTransport huw _))
    exact ⟨Q,trQ,nsQ,lsQ,u',s,cid,hQ,hu',(congrArg FactSymbol.name huw.1).symm.trans hwname,hAl,hs,ht,hsrc⟩
  · simp at hnm

theorem iaAJTermStageLookup : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f}, iaAJPrefix tr rs S pre ns ls → f.symbol.name ∈ iaTermStages → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (acts : List Fact) (post : List (List Fact)) (ρ r : Rule) (s : Subst), iaAJPrefix tr rs P pre' ns' ls' ∧ pre = pre' ++ acts :: post ∧ ρ ∈ rs ∧ r ∈ iaTermProducer f.symbol.name ∧ s.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst s) ∧ (∃ g ∈ r.concs, Fact.EqE thy.equations thy.sig f (g.subst s)) ∧ FactMultiset.EqE thy.equations thy.sig (↑acts) (r.subst s).acts ∧ (∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst s) u) ∧ (∀ x, frFact x ∈ (r.subst s).prems → x.isFreshName → frFact x ∈ ρ.prems) := by
  intro n tr rs S pre ns ls f hP hn h
  obtain ⟨P,pre',ns',ls',acts,post,ρ,r,s,hP',hpre,hρ,hr,hs,he,⟨g,hg,hgE⟩,hA,hprem,hfr⟩ := iaAJLookup hP h
  have hn' : g.symbol.name = f.symbol.name := (congrArg FactSymbol.name hgE.1).symm
  exact ⟨P,pre',ns',ls',acts,post,ρ,r,s,hP',hpre,hρ,iaTermStageCertAll r hr g hg _ hn hn',hs,he,⟨g,hg,hgE⟩,hA,hprem,hfr⟩

theorem iaAJAcceptAC : ∀ {n : Nat} {tr : Trace n} {S pre ns rs q t}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → iaAt tr q (iaUnary "TerminalAccepts" t) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls : List Rule) (s σ : Subst) (cid : Term), iaAJPrefix tr rs P pre' ns' ls ∧ s.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaTerm s) ∧ iaAcceptSource tr q s ∧ σ.valuation thy.sig ∧ iaAcceptIdentityTransport (iaSentIssuerPrem s cid) (iaReadyNoCopyFact σ) ∧ iaKnowE P (iaNoCopyACInput σ) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaACResponseInst σ) u := by
  intro n tr S pre ns rs q t htr hr ha
  obtain ⟨Q,preQ,nsQ,lsQ,f,s,cid,hQ,hf,hn,hAl,hs,hsEq,hsrc⟩ := iaAJAcceptReady htr hr ha
  obtain ⟨P,pre',ns',ls,acts,post,ρ,r,σ,hP,_,_,hR,hσ,_,⟨g,hg,hfg⟩,_,hp,_⟩ := iaAJLookup hQ ⟨f,hf,Fact.EqE.refl _ _ f⟩
  have hn' := (congrArg FactSymbol.name hfg.1).symm.trans hn
  have hR := iaReadyRuleOrigin r hR g hg hn'
  have hAl' := iaTransportTrans hAl (iaFactTransport hfg [0,1,2,8])
  obtain ⟨tx,htx,heq⟩ := iaTransportField (i := 8) hAl' (by decide) (show (iaSentIssuerPrem s cid).args[8]? = some (iaTerm s) from rfl)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl | rfl
  · exfalso
    simp only [rule_Terminal_Receives_AC_CopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
    subst g
    obtain ⟨rfl⟩ := htx
    have hm := Model.eval_sound exModelSound (fun _ _ => false) heq
    change exEvalModel.eval _ (exB _ (exB exAIP _)) = exEvalModel.eval _ (exB _ (exB (exB _ (exP "CopyIAD")) _)) at hm
    have hh := (iaModelPairArgs (iaModelPairArgs (iaModelPairArgs hm).2).1).2
    have hh' := congrFun hh 11
    change false = true at hh'
    contradiction
  · simp only [rule_Terminal_Receives_AC_NoCopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
    subst g
    refine ⟨P,pre',ns',ls,s,σ,cid,hP,hs,hsEq,hsrc,hσ,hAl',?_,?_⟩
    · apply iaInKnowledgeSource (iaRecordedErase hP.2.2)
      exact hp (exIn (iaNoCopyACInput Term.var)) (by decide +kernel)
    · exact hp (iaACResponseInst Term.var) (by decide +kernel)

theorem iaAJArgSafe : ∀ {c seed r s f i t}, iaAJInputs c seed r s → f ∈ Rule.prems r → i ∈ iaAJIndices ((Fact.subst s f).symbol.name) → (Fact.subst s f).args[i]? = some t → iaAJGood seed (iaAugEv c t) := by
  intro c seed r s f i t hi hf hk ht
  exact hi f hf i hk t ht

theorem iaAJCredKinds : ∀ i j : Nat, i < 4 → j < 4 → (iaAJCredRule i).name = (iaAJCredRule j).name → i = j := by
  intro i j hi hj h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;> first | rfl | contradiction

theorem iaAJMDAdministrative : ∀ c seed s, (iaAJInputs c seed MD.out s → iaAJOutputs c seed MD.out s) ∧ (iaAJInputs c seed MD.inn s → iaAJOutputs c seed MD.inn s) ∧ (iaAJPubTrust c seed → s.valuation thy.sig → iaAJOutputs c seed MD.pub s) ∧ (iaAJGood seed (iaAugEv c (s ⟨"x.0",.fresh⟩)) → iaAJOutputs c seed MD.fresh s) ∧ iaAJOutputs c seed freshRule s := by
  intro c seed s
  constructor
  · intro hin f hf i hi t ht
    simp only [MD.out,Multiset.mem_singleton] at hf
    subst f
    have h0 : i = 0 := by simpa [iaAJIndices,iaNetNames,kFact, Fact.subst] using hi
    subst i
    cases ht
    exact hin _ (Multiset.mem_singleton_self _) 0 (show 0 ∈ iaAJIndices "Out" from by decide) _ rfl
  constructor
  · intro hin f hf i hi t ht
    simp only [MD.inn,Multiset.mem_singleton] at hf
    subst f
    have h0 : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
    subst i
    cases ht
    exact hin _ (Multiset.mem_singleton_self _) 0 (show 0 ∈ iaAJIndices "K" from by decide) _ rfl
  constructor
  · intro hp hs f hf i hi t ht
    simp only [MD.pub,Multiset.mem_singleton] at hf
    subst f
    have h0 : i = 0 := by simpa [iaAJIndices,iaNetNames,kFact,Fact.subst] using hi
    subst i
    cases ht
    obtain ⟨a,ha⟩ := iaPubValShape s ⟨"x.0",.pub⟩ hs rfl
    change iaAJGood seed (iaAugEv c (s ⟨"x.0",.pub⟩))
    rw [ha]
    exact hp a
  constructor
  · intro hk f hf i hi t ht
    simp only [MD.fresh,Multiset.mem_singleton] at hf
    subst f
    have h0 : i = 0 := by simpa [iaAJIndices,iaNetNames,kFact,Fact.subst] using hi
    subst i
    cases ht
    exact hk
  · intro f hf i hi
    simp only [freshRule,Multiset.mem_singleton] at hf
    subst f
    change i ∈ [] at hi
    simp at hi

theorem iaAJNoMarkCredential : ∀ {S pre ns rs s k i x}, iaRecordedRun S pre ns rs → k < 4 → iaAJCredUse rs k i x → (¬ EqE thy.equations thy.sig i (s (iaAJCredID k))) → ¬ iaAJLow rs s x ∧ ¬ iaAJHigh rs s x := by
  intro S pre ns rs s k i x hr hk ⟨ρ,hρ,hn,hf,u,hu,he⟩ hnc
  have check : ∀ j < 4, iaAJCredUse rs j (s (iaAJCredID j)) x → False := by
    intro j hj ⟨τ,hτ,ht,hg,v,hv,hev⟩
    have h := iaAJSpentSame hr hρ hτ hf hg
    subst τ
    have hjk := iaAJCredKinds k j hk hj (hn.symm.trans ht)
    subst j
    apply hnc
    have hm : k ∈ ([0,1,2,3] : List Nat) := by simp; omega
    exact iaAJCredRowIdentity hr hρ hm hu hv he hev
  exact ⟨fun ⟨j,hj,h⟩ => check j (by omega) h,check 3 (by decide)⟩

theorem iaAJCredTags : ∀ {S pre ns rs s k i x}, iaRecordedRun S pre ns rs → k < 3 → x.isFreshName → iaAJCredUse rs k i x → (iaAugEv (iaAJConst rs s) x).1.2.testBit 1 = false ∧ (i = s (iaAJCredID k) → (iaAugEv (iaAJConst rs s) x).1.2 = 1) := by
  classical
  intro S pre ns rs s k i x hr hk hx hu
  have hh : ¬ iaAJHigh rs s x := by
    obtain ⟨ρ,hρ,he,hfr,_⟩ := hu
    rintro ⟨τ,hτ,he',hfr',_⟩
    have eq := iaAJSpentSame hr hρ hτ hfr hfr'
    subst τ
    have hc := iaAJCredKinds k 3 (by omega) (by decide) (he.symm.trans he')
    omega
  obtain ⟨n,rfl⟩ := msFresh_shape x hx
  change ¬ iaAJHigh rs s (exF n) at hh
  change (if iaAJHigh rs s (exF n) then 2 else if iaAJLow rs s (exF n) then 1 else 0).testBit 1 = false ∧ _
  rw [if_neg hh]
  constructor
  · split <;> decide
  · intro h
    subst i
    change (if iaAJHigh rs s (exF n) then 2 else if iaAJLow rs s (exF n) then 1 else 0) = 1
    rw [if_neg hh,if_pos (show iaAJLow rs s (exF n) from ⟨k,hk,hu⟩)]

theorem iaAJHighTag : ∀ {rs s x}, x.isFreshName → iaAJHigh rs s x → (iaAugEv (iaAJConst rs s) x).1.2 = 2 := by
  classical
  intro rs s x hx h
  obtain ⟨n,rfl⟩ := msFresh_shape x hx
  change iaAJHigh rs s (exF n) at h
  change (if iaAJHigh rs s (exF n) then 2 else if iaAJLow rs s (exF n) then 1 else 0) = 2
  rw [if_pos h]

theorem iaAJBasicEval : ∀ c f ts, (iaAugEv c (.app f ts)).1 = iaAugShadow f (ts.map (iaAugEv c)) := by
  intro c f ts
  exact iaAugEvalHead c _ f ts

theorem iaAJSencOpen : ∀ {c rs x y}, iaAJWorldKnown c rs (msSenc x y) → iaAJWorldKnown c rs x := by
  intro c rs x y h
  change iaAJKnown _ (iaAugTwo 1 (iaAugEv c x) (iaAugEv c y)) at h
  rcases iaAJUnmake (by decide : 1 ∉ iaAJUnary) h with hx | hx
  · have hh := iaAJSeedClasses hx
    simp at hh
    exact iaAJMono (fun _ => iaAJWorldSeed.base) _ hh
  · exact hx.1

theorem iaAJRowFr : ∀ {S pre ns rs ρ r s x}, iaRecordedRun S pre ns rs → ρ ∈ rs → ρ.EqE thy.equations thy.sig (Rule.subst s r) → frFact x ∈ (Rule.subst s r).prems → x.isFreshName → frFact x ∈ ρ.prems := by
  intro S pre ns rs ρ r s x hr
  induction hr with
  | nil => simp
  | @step S U pre ns rs rr acts hr hst hacts hnf ih | @fresh S U pre ns rs rr acts _ hr hst hacts _ _ ih =>
    intro hm he hf hx
    rw [List.mem_append,List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact ih hm he hf hx
    · exact iaFrPremExact hst he hf hx (iaRunFreshShape (iaRecordedErase hr))

def iaAJTaggedWitness : Prop :=
  ∀ {n : Nat} {tr : Trace n} {q : Rat} {t : Term} {S pre ns rs}, thy.Admissible tr → iaAt tr q (iaUnary "TerminalAccepts" t) →
  (∀ (u : Dom thy.sig .msg) j, iaAt tr q (iaUnary "Honest" u.1) → ¬ iaAt tr j (iaUnary "Compromise" u.1)) →
  tr.toList = pre.map actSet → iaRecordedRun S pre ns rs →
  ∃ (a : Subst) (d : Term) (c : Const → iaVal), a.valuation thy.sig ∧ EqE thy.equations thy.sig t (iaNoCopyReadyTxn a) ∧
      EqE thy.equations thy.sig (iaAIP a) exAIP ∧ EqE thy.equations thy.sig (iaMsgV a "SKi") (exKI d) ∧
      (iaAugEv c d).1.1.2.2.2 = true ∧ iaAJWorldKnown c rs (iaNoCopyACInput a)

theorem iaAJTaggedSuffices : iaAJTaggedWitness → thy.AllTraces lemma_issuer_accepts_minimal := by
  intro h
  apply iaOriginDischargesLemma
  intro n tr i t S trl ns ht had hcard hi hn he hr
  obtain ⟨rs,hrec⟩ := iaRecordRun hr
  obtain ⟨a,d,c,ha,hEq,hAIP,hkey,htag,hk⟩ := h had hi hn he hrec
  obtain ⟨s,hs,hShk,hMac,hATC,hX,hA⟩ := iaAJCryptogramFromTagged hrec ha hAIP hkey htag hk
  exact ⟨a,s,ha,hs,hEq,hShk,hMac,hATC,hX,hA⟩

theorem iaAJUseFromRow : ∀ {S pre ns rs k s}, iaRecordedRun S pre ns rs → k ∈ ([0,1,2,3] : List Nat) → s.valuation thy.sig → iaAJRow rs (iaAJCredRule k) s → iaAJCredUse rs k (s (iaAJCredID k)) (s (iaAJCredKey k)) := by
  intro S pre ns rs k s hr hk hs ⟨ρ,hρ,he⟩
  obtain ⟨hc,hf,_⟩ := iaAJCredTemplate k hk
  have hf' : frFact (s (iaAJCredKey k)) ∈ ((iaAJCredRule k).subst s).prems := Multiset.mem_map_of_mem (Fact.subst s) hf
  have hsort : (iaAJCredKey k).sort = .fresh := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  have hg : (iaAJCredFact k (.var (iaAJCredID k)) (.var (iaAJCredKey k))).subst s = iaAJCredFact k (s (iaAJCredID k)) (s (iaAJCredKey k)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨g,hm,he'⟩ := he.2.2.2.symm.mem (Multiset.mem_map_of_mem (Fact.subst s) hc)
  rw [hg] at he'
  exact ⟨ρ,hρ,he.1,iaAJRowFr hr hρ he hf' (iaAJFrShape s _ hs hsort),g,hm,he'⟩

theorem iaAJVerifyFromSeed : ∀ {c rs m x k}, ¬ iaAJWorldKnown c rs k → iaAJWorldKnown c rs x → EqE thy.equations thy.sig (exVerify m (exPk k) x) exTrue → iaAJOpaque2 (iaAJWorldSeed c rs) 4 (iaAugEv c m) (iaAugEv c k) := by
  classical
  intro c rs m x k hk hx he
  have hh := congrArg Prod.fst (iaAJTermEq c he)
  change (match iaAugUnpack 4 (iaAugEv c x).1 with | some (u,v) => if u = iaAugEv c m ∧ iaAugOne 3 v = iaAugOne 3 (iaAugEv c k) ∧ iaQFn ⟨"pk",1⟩ [v.2] = iaQFn ⟨"pk",1⟩ [(iaAugEv c k).2] then iaAtom 5 0 else iaZeroVal | none => iaZeroVal) = iaAtom 5 0 at hh
  have hn : iaZeroVal ≠ iaAtom 5 0 := by
    intro hh
    have h' : 0 = 2 ^ (2 + iaPack 5 0) := congrArg Prod.snd hh
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))) h'.symm
  rcases hw : iaAugUnpack 4 (iaAugEv c x).1 with _ | ⟨u,v⟩
  · rw [hw] at hh
    exact (hn hh).elim
  · rw [hw] at hh
    dsimp only at hh
    split at hh
    · rename_i h
      have hv := (iaAugOneInject h.2.1).2
      rw [h.1,hv] at hw
      change iaAJKnown _ (iaAugEv c x).1 at hx
      rw [iaAugUnpackSome hw] at hx
      exact (iaAJUnmake (by decide : 4 ∉ iaAJUnary) hx).elim id (fun hh => (hk hh.2).elim)
    · exact (hn hh).elim

theorem iaAJGoodProject : ∀ {c t u}, iaGoodMsg t → iaGoodMsg u → iaAugEv c t = iaAugEv c u → EqE thy.equations thy.sig t u := by
  intro c t u ht hu he
  exact (iaAugFaithful c ⟨t,ht⟩ ⟨u,hu⟩).mp he

theorem iaAJMDfnFinal : ∀ c seed f s, iaAJValid seed → f ∈ thy.sig.symbols → iaAJInputs c seed (MD.fn f) s → iaAJOutputs c seed (MD.fn f) s := by
  intro c seed f s hv hf hin g hg i hi t ht
  let xs := MD.args f.arity
  change g ∈ {kFact (.app f xs)} at hg
  rw [Multiset.mem_singleton] at hg
  subst g
  have h0 : i = 0 := by simpa [iaAJIndices,iaNetNames,kFact,Fact.subst] using hi
  subst i
  have he : t = Term.subst s (.app f xs) := Option.some.inj ht |>.symm
  subst t
  simp only [Term.subst_app']
  change iaAJKnown seed (iaAugEv c (.app f _)).1
  rw [iaAJBasicEval]
  apply iaAJFn seed hv f _ hf
  · repeat rw [List.length_map]
    change (List.map _ (List.range _)).length = _
    rw [List.length_map,List.length_range]
  · intro v hv'
    simp only [List.mem_map] at hv'
    obtain ⟨t,⟨u,hu,rfl⟩,rfl⟩ := hv'
    exact hin (kFact u) (Multiset.mem_coe.mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)) 0 (show 0 ∈ iaAJIndices "K" from by decide) _ rfl

def iaAJStaticRules : List Rule := [rule_Terminal_Issuer_Network, rule_Generate_Amount_Low, rule_Generate_Amount_High, rule_Create_CA, rule_Compromise_CA, rule_Compromise_Issuer, rule_Compromise_Issuer_Card_ShK, rule_Compromise_Card_ECC, rule_Compromise_Terminal_ECC, rule_Set_PIN, rule_Terminal_Sends_GPO_C8, rule_Terminal_Receives_GPO_Respondse_C8, rule_Card_Responds_To_ReadRecord_C8, rule_Terminal_Receives_Records_LocalAuth_C8, rule_Terminal_Receives_Records_NoLocalAuth_C8, rule_Terminal_Receives_AC_CopyIAD_C8, rule_Terminal_Receives_AC_NoCopyIAD_C8, rule_Terminal_Processes_CVM_NoCVM_C8, rule_Terminal_Processes_CVM_OnlinePIN_C8, rule_Terminal_Processes_CVM_ODCVM_C8, rule_Terminal_Sends_Transaction_to_Issuer_C8, rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8, rule_Issuer_Receives_CopyIAD_AC, rule_Issuer_Receives_NoCopyIAD_AC, rule_Issuer_Receives_AC_CopyIAD_Failed, rule_Issuer_Receives_AC_NoCopyIAD_Failed, rule_Issuer_Processes_CVM_NotOnlinePIN, rule_Issuer_Processes_CVM_OnlinePIN, rule_Issuer_Commits]
def iaAJNoSelected (r : Rule) : Prop := ∀ f ∈ r.concs, iaAJIndices f.symbol.name = []
instance (r : Rule) : Decidable (iaAJNoSelected r) := by unfold iaAJNoSelected; infer_instance
def iaAJOnlyEmptyRules : List Rule := iaAJStaticRules.filter (fun r => decide (iaAJNoSelected r))
def iaAJCertOut (s : Subst) := exB (iaAJCertIss s) (exSign (iaAJCertIss s) (iaFreshV s "privkCA"))
def iaAJSetRecordsPrem (s : Subst) : Fact := ⟨⟨"Set_Records_C8",false,4⟩,[iaFreshV s "PAN",iaFreshV s "expDate",iaPubV s "CA",iaMsgV s "certIssuer"]⟩
def iaAJProducerFor (nm : String) : Rule := if nm = "CertCA" then rule_Create_CA else if nm = "CertIssuer" then rule_Create_Issuer else rule_Create_Card_C8
def iaAJCertProducerCheck (r : Rule) : Prop := ∀ f ∈ r.concs, f.symbol.name ∈ ["CertCA","CertIssuer","Set_Records_C8"] → r = iaAJProducerFor f.symbol.name
instance (r : Rule) : Decidable (iaAJCertProducerCheck r) := by unfold iaAJCertProducerCheck; infer_instance
def iaAJCertCAOut (s : Subst) : Fact := ⟨⟨"CertCA",true,2⟩,[iaPubV s "CA", exB (iaAJCertCA s) (exSign (iaAJCertCA s) (iaFreshV s "privkCA"))]⟩
def iaAJCertIssOut (s : Subst) : Fact := ⟨⟨"CertIssuer",true,2⟩,[iaPubV s "Issuer", iaAJCertOut s]⟩
def iaAJCertIssPrem (s : Subst) : Fact := ⟨⟨"CertIssuer",true,2⟩,[iaPubV s "Issuer", iaMsgV s "certIssuer"]⟩

theorem iaAJCertProducer : ∀ r ∈ thy.protocol ∪ {freshRule}, iaAJCertProducerCheck r := by
  intro r hr
  rcases Set.mem_union _ _ _ |>.mp hr with hr | hr
  · rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro g hg hn
      simp [MD.fn] at hg
      subst g
      simp [kFact] at hn
  · rw [Set.mem_singleton_iff] at hr
    subst r
    decide +kernel

theorem iaAJUnmarkedZero : ∀ {S pre ns rs} {a s : Subst} {ρ r : Rule} {v : Var}, iaRecordedRun S pre ns rs → ρ ∈ rs → ρ.EqE thy.equations thy.sig (r.subst s) → frFact (.var v) ∈ r.prems → s.valuation thy.sig → v.sort = .fresh → (∀ k < 4, r.name ≠ (iaAJCredRule k).name) → (iaAugEv (iaAJConst rs a) (s v)).1 = iaZeroVal := by
  intro S pre ns rs a s ρ r v hr hρ he hf hs hv hn
  have hFr := iaAJFrShape s v hs hv
  have hp : frFact (s v) ∈ (r.subst s).prems := Multiset.mem_map_of_mem (Fact.subst s) hf
  obtain ⟨hl,hh⟩ := iaAJSpentUnmarked (s := a) hr hρ (iaAJRowFr hr hρ he hp hFr) (fun i hi => he.1.symm ▸ hn i hi)
  exact iaAJZeroFresh hFr hl hh

theorem iaAJCertLookup : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f}, iaAJPrefix tr rs S pre ns ls → f.symbol.name ∈ ["CertCA","CertIssuer","Set_Records_C8"] → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (ρ : Rule) (s : Subst), iaAJPrefix tr rs P pre' ns' ls' ∧ ρ ∈ rs ∧ s.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig ((iaAJProducerFor f.symbol.name).subst s) ∧ (∃ g ∈ (iaAJProducerFor f.symbol.name).concs, Fact.EqE thy.equations thy.sig f (g.subst s)) ∧ (∀ p ∈ (iaAJProducerFor f.symbol.name).prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst s) u) ∧ (∀ x, frFact x ∈ ((iaAJProducerFor f.symbol.name).subst s).prems → x.isFreshName → frFact x ∈ ρ.prems) := by
  intro n tr rs S pre ns ls f hP hn h
  obtain ⟨P,pre',ns',ls',acts,post,ρ,r,s,hP',hpre,hρ,hr,hs,he,⟨g,hg,hgE⟩,hA,hprem,hfr⟩ := iaAJLookup hP h
  have hn' : g.symbol.name = f.symbol.name := (congrArg FactSymbol.name hgE.1).symm
  have h := iaAJCertProducer r hr g hg (hn'.symm ▸ hn)
  rw [hn'] at h
  subst r
  exact ⟨P,pre',ns',ls',ρ,s,hP',hρ,hs,he,⟨g,hg,hgE⟩,hprem,hfr⟩

theorem iaAJKnownConstruction : ∀ c rs, (∀ x y, iaAJGood (iaAJBaseSeed c rs) (iaAugEv c x) → iaAJGood (iaAJBaseSeed c rs) (iaAugEv c y) → iaAJGood (iaAJBaseSeed c rs) (iaAugEv c (exB x y))) ∧ (∀ t, iaAJGood (iaAJBaseSeed c rs) (iaAugEv c (exPk t)) ∧ iaAJGood (iaAJBaseSeed c rs) (iaAugEv c (exHash t))) ∧ (∀ x y, iaAJGood (iaAJBaseSeed c rs) (iaAugEv c x) → iaAJWorldKnown c rs (msSenc x y)) := by
  intro c rs
  refine ⟨fun _ _ hx hy => iaAJMake.2 (show 0 ∈ iaAJBinary from by decide) hx hy,?_,?_⟩
  · intro t
    constructor
    · exact iaAJBit.mpr (.seed (.pk (iaAugEv c t)))
    · exact iaAJBit.mpr (.seed (.hash (iaAugEv c t)))
  · intro x y hx
    exact iaAJBit.mpr (.seed (.symmetric (iaAugEv c x) (iaAugEv c y) hx))

theorem iaAJToWorld : ∀ {c rs t}, iaAJGood (iaAJBaseSeed c rs) (iaAugEv c t) → iaAJWorldKnown c rs t := by
  intro c rs t h
  exact iaAJMono (fun _ => iaAJWorldSeed.base) _ h

theorem iaAJpubZero : ∀ (rs : List Rule) (a : Subst) (x : Term), (∃ s : String, x = exP s) → (iaAugEv (iaAJConst rs a) x).1 = iaZeroVal := by
  rintro rs a x ⟨s,rfl⟩
  rfl

theorem iaAJEvalEqTransfer : ∀ {c seed t u}, EqE thy.equations thy.sig t u → iaAJGood seed (iaAugEv c t) → iaAJGood seed (iaAugEv c u) := by
  intro c seed t u he h
  rwa [← iaAJTermEq c he]

theorem iaAJCertSourceCA : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls s}, iaAJPrefix tr rs S pre ns ls → s.valuation thy.sig → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaAJCertCAPrem s) u) → ∃ a : Subst, a.valuation thy.sig ∧ iaPubV s "CA" = iaPubV a "CA" ∧ iaAJCredUse rs 0 (iaPubV a "CA") (iaFreshV a "privkCA") ∧ EqE thy.equations thy.sig (iaMsgV s "pubkCA") (exPk (iaFreshV a "privkCA")) := by
  intro n tr rs S pre ns ls s hS hs h
  have hm : "CertCA" ∈ ["CertCA","CertIssuer","Set_Records_C8"] := by decide
  obtain ⟨Q,pQ,nQ,lQ,ρ,a,hQ,hρ,ha,he,⟨f,hf,hfe⟩,_,hfr⟩ := iaAJCertLookup (f := iaAJCertCAPrem s) hS hm h
  change ρ.EqE thy.equations thy.sig (rule_Create_CA.subst a) at he
  change f ∈ rule_Create_CA.concs at hf
  have cred : iaAJCredUse rs 0 (iaPubV a "CA") (iaFreshV a "privkCA") := by
    have hm : iaAJCredFact 0 (.var (iaAJCredID 0)) (.var (iaAJCredKey 0)) ∈ rule_Create_CA.concs := (iaAJCredTemplate 0 (by decide)).1
    obtain ⟨v,hv,hvE⟩ := he.2.2.2.symm.mem (Multiset.mem_map_of_mem (Fact.subst a) hm)
    exact ⟨ρ,hρ,he.1,hfr _ (Multiset.mem_map_of_mem (Fact.subst a) (iaAJCredTemplate 0 (by decide)).2.1) (iaAJFrShape a _ ha rfl),v,hv,hvE⟩
  simp only [rule_Create_CA,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl
  · have hn := congrArg FactSymbol.name hfe.1
    simp [iaAJCertCAPrem] at hn
  · have hc : EqE thy.equations thy.sig (iaPubV s "CA") (iaPubV a "CA") := iaFactArgEq hfe (i := 0) rfl rfl
    have hpair := iaFactArgEq hfe (i := 1) (show (iaAJCertCAPrem s).args[1]? = some (exB (iaAJHaveCA s) (iaMsgV s "sign1")) from rfl) (show (_ : Fact).args[1]? = some (exB (iaAJCertCA a) (exSign (iaAJCertCA a) (iaFreshV a "privkCA"))) from rfl)
    have hW1 : (exB (iaAJHaveCA s) (iaMsgV s "sign1")).wellSorted thy.sig := msSorted_subst (exB (iaAJHaveCA Term.var) (iaMsgV Term.var "sign1")) s thy.sig hs.2 (by simp [iaAJHaveCA,exB,msPair,exP,iaPubV,iaMsgV,Term.wellSorted,thy])
    have hW2 : (exB (iaAJCertCA a) (exSign (iaAJCertCA a) (iaFreshV a "privkCA"))).wellSorted thy.sig := msSorted_subst (exB (iaAJCertCA Term.var) (exSign (iaAJCertCA Term.var) (iaFreshV Term.var "privkCA"))) a thy.sig ha.2 (by simp [iaAJCertCA,exB,msPair,exP,iaPubV,iaFreshV,exSign,exPk,exA,Term.wellSorted,thy])
    have hEq := (msPair_inject hW1 hW2 hpair).1
    have h1 := (msPair_inject (iaPairWSArgs hW1).1 (iaPairWSArgs hW2).1 hEq).2
    have hw1 := (iaPairWSArgs (iaPairWSArgs hW1).1).2
    have hw2 := (iaPairWSArgs (iaPairWSArgs hW2).1).2
    have h2 := (msPair_inject hw1 hw2 h1).2
    have h3 := (msPair_inject (iaPairWSArgs hw1).2 (iaPairWSArgs hw2).2 h2).1
    exact ⟨a,ha,iaPubValInject hs ha rfl rfl hc,cred,h3⟩
  · have hn := congrArg FactSymbol.name hfe.1
    simp [iaAJCertCAPrem] at hn

theorem iaAJZeroKnown : ∀ {c t seed}, (iaAugEv c t).1 = iaZeroVal → iaAJGood seed (iaAugEv c t) := by
  intro c t seed he
  change iaAJKnown seed (iaAugEv c t).1
  rw [he]
  exact (iaAJBasic _).1

theorem iaAJRuleNamesFresh : ∀ r ∈ ([MD.fresh,rule_Generate_ATC,rule_Create_Card_C8,rule_Card_Responds_To_GPO_C8,rule_Card_Responds_To_RRP_C8,rule_Terminal_Sends_RRP_C8] : List Rule), ∀ k < 4, r.name ≠ (iaAJCredRule k).name := by
  intro r hr k hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hk' with rfl|rfl|rfl|rfl <;> decide

theorem iaAJSignSeedCases : ∀ {c rs x y}, iaAJOpaque2 (iaAJWorldSeed c rs) 4 x y → (∃ s : Subst, s.valuation thy.sig ∧ iaAJRow rs rule_Create_Issuer s ∧ x = iaAugEv c (iaAJCertIss s) ∧ y = iaAugEv c (iaFreshV s "privkCA")) ∨ (∃ s : Subst, s.valuation thy.sig ∧ iaAJRow rs rule_Set_Records_C8 s ∧ x = iaAugEv c (iaAJCertCard s) ∧ y = iaAugEv c (iaFreshV s "privkIssuer")) := by
  intro c rs x y h
  have h' := iaAJSeedClasses h
  simpa using h'

theorem iaAJExpPublic : ∀ {c rs t}, (iaAugEv c t).1.2.testBit 1 = false → iaAJWorldKnown c rs (exExp exG t) := by
  intro c rs t h
  change iaAJKnown _ (iaAction ((true,false,false,false),0) (iaAugEv c t).1)
  unfold iaAction
  rw [h]
  cases (iaAugEv c t).1.2.testBit 0 <;> simp [iaPerm,iaAJKnown,iaTagSafe]

theorem iaAJCmpProtected : ∀ {n : Nat} {tr : Trace n} {S pre ns rs P pp nn ls a k id x} {ρ r : Rule} {s : Subst}, iaRecordedRun S pre ns rs → iaAJPrefix tr rs P pp nn ls → iaAJNoComp tr a → k ∈ ([0,1,2,3] : List Nat) → (iaAJCredID k) ∈ iaIDs → tr.toList[pp.length]? = some (TamarinLib.set ρ.acts) → ρ.EqE thy.equations thy.sig (r.subst s) → (∃ p ∈ r.acts, p.subst s = iaUnary "Compromise" id) → (∃ f ∈ P, Fact.EqE thy.equations thy.sig (iaAJCredFact k id x) f) → iaAJWorldKnown (iaAJConst rs a) rs x := by
  intro n tr S pre ns rs P pp nn ls a k id x ρ r s hr hp hn hk hID hat he ⟨p,hm,heq⟩ hf
  obtain ⟨Q,pQ,nQ,lQ,s',hQ,hs',hid,hx',hu,_⟩ := iaAJUseLookup hp hk hf
  have hn' : ¬ EqE thy.equations thy.sig (s' (iaAJCredID k)) (a (iaAJCredID k)) := by
    intro hc
    have h := iaAJWorldAt hat he hm
    rw [heq] at h
    have hE : Fact.EqE thy.equations thy.sig (iaUnary "Compromise" (a (iaAJCredID k))) (iaUnary "Compromise" id) := ⟨rfl,.cons (hid.trans hc).symm .nil⟩
    exact hn _ hID ((pp.length : Rat)+1) (iaAtCong hE h)
  have hk' : k < 4 := by simp at hk; omega
  obtain ⟨h1,h2⟩ := iaAJNoMarkCredential (s:=a) hr hk' hu hn'
  have hv : (iaAJCredKey k).sort = .fresh := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rfl
  exact iaAJEvalEqTransfer hx'.symm (iaAJZeroKnown (iaAJZeroFresh (iaAJFrShape s' _ hs' hv) h1 h2))

theorem iaAJDHPublic : ∀ {c rs t}, ((iaAugEv c t).1.2.testBit 0 = false ∨ (iaAugEv c t).1.2.testBit 1 = false) → iaAJWorldKnown c rs (exExp exG t) := by
  intro c rs t h
  change iaAJKnown _ (iaAction ((true,false,false,false),0) (iaAugEv c t).1)
  unfold iaAction
  rcases h with h | h <;> rw [h]
  · cases (iaAugEv c t).1.2.testBit 1 <;> simp [iaPerm,iaAJKnown,iaTagSafe]
  · cases (iaAugEv c t).1.2.testBit 0 <;> simp [iaPerm,iaAJKnown,iaTagSafe]

theorem iaAJCertConform : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls s}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaAJCertIssPrem s) u) → ∃ a : Subst, a.valuation thy.sig ∧ iaAJRow rs rule_Create_Issuer a ∧ EqE thy.equations thy.sig (iaMsgV s "certIssuer") (iaAJCertOut a) := by
  intro n tr rs S pre ns ls s hp h
  have hm : "CertIssuer" ∈ ["CertCA","CertIssuer","Set_Records_C8"] := by decide
  obtain ⟨P,pP,nP,lP,ρ,a,hP,hρ,ha,he,⟨f,hf,hE⟩,_,_⟩ := iaAJCertLookup (f := iaAJCertIssPrem s) hp hm h
  change f ∈ rule_Create_Issuer.concs at hf
  simp only [rule_Create_Issuer,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · have hn := congrArg FactSymbol.name hE.1
    simp [iaAJCertIssPrem] at hn
  · exact ⟨a,ha,⟨ρ,hρ,he⟩,iaFactArgEq hE (i := 1) rfl rfl⟩
  · have hn := congrArg FactSymbol.name hE.1
    simp [iaAJCertIssPrem] at hn
  · have hn := congrArg FactSymbol.name hE.1
    simp [iaAJCertIssPrem] at hn

theorem iaAJGenKeyUnknown : ∀ {c rs x}, ((iaAugEv c x).1.2.testBit 0 = true ∨ (iaAugEv c x).1.2.testBit 1 = true) → ¬ iaAJWorldKnown c rs x := by
  intro c rs x h hk
  rcases h with h | h
  · exact Bool.noConfusion (h.symm.trans hk.1.2.1)
  · exact Bool.noConfusion (h.symm.trans hk.1.2.2)

theorem iaAJRecSigsKnown : ∀ {c rs s}, iaAJWorldKnown c rs (iaAJRecInput s) → iaAJWorldKnown c rs (iaMsgV s "sign2") ∧ iaAJWorldKnown c rs (iaMsgV s "sign4") := by
  intro c rs s h
  have hv := iaAJWorldValid c rs
  obtain ⟨h₁,h₂⟩ := (iaAJPairKnown hv).mp h
  have hc := iaAJSencOpen h₁
  exact ⟨((iaAJPairKnown hv).mp ((iaAJPairKnown hv).mp h₂).2).2,((iaAJPairKnown hv).mp ((iaAJPairKnown hv).mp ((iaAJPairKnown hv).mp hc).2).2).2⟩

theorem iaAJSignIssKnown : ∀ {c rs s}, (∀ p, iaAJGood (iaAJBaseSeed c rs) (iaAugEv c (exP p))) → s.valuation thy.sig → iaAJRow rs rule_Create_Issuer s → iaAJGood (iaAJBaseSeed c rs) (iaAugEv c (iaAJCertOut s)) := by
  intro c rs s hpub hs hr
  obtain ⟨pair,pk,enc⟩ := iaAJKnownConstruction c rs
  apply pair
  · unfold iaAJCertIss
    apply pair _ _ (hpub _)
    apply pair
    · obtain ⟨v,hv⟩ := iaPubValShape s ⟨"Issuer",.pub⟩ hs rfl
      change iaPubV s "Issuer" = exP v at hv
      rw [hv]
      exact hpub _
    · apply pair _ _ (pk _).1
      obtain ⟨x,hx⟩ := iaPubValShape s ⟨"CA",.pub⟩ hs rfl
      change iaPubV s "CA" = exP x at hx
      rw [hx]
      exact hpub _
  · exact iaAJBit.mpr (.seed (.issuer s hs hr))

theorem iaAJCertBodiesTyped : ∀ s : Subst, s.valuation thy.sig → iaGoodMsg (iaAJHaveIss s) ∧ iaGoodMsg (iaAJCertIss s) ∧ iaGoodMsg (iaTerminalCertBody s) ∧ iaGoodMsg (iaAJCertCard s) := by
  intro s hs
  refine ⟨?_,?_,?_,?_⟩
  · change iaGoodMsg ((iaAJHaveIss Term.var).subst s)
    exact iaAJGoodSubst _ hs rfl (by simp [iaAJHaveIss,exB,msPair,exP,iaPubV,iaMsgV,Term.wellSorted,thy])
  · change iaGoodMsg ((iaAJCertIss Term.var).subst s)
    exact iaAJGoodSubst _ hs rfl (by simp [iaAJCertIss,exB,msPair,exP,iaPubV,iaFreshV,exPk,exA,Term.wellSorted,thy])
  · change iaGoodMsg ((iaTerminalCertBody Term.var).subst s)
    exact iaAJGoodSubst _ hs rfl (by simp [iaTerminalCertBody,exB,msPair,exHash,iaRecAIP,exP,iaMsgV,iaFreshV,Term.wellSorted,thy,exA])
  · change iaGoodMsg ((iaAJCertCard Term.var).subst s)
    exact iaAJGoodSubst _ hs rfl (by simp [iaAJCertCard,iaAJRecSDA,exB,msPair,exHash,exExp,exG,exP,iaMsgV,iaFreshV,Term.wellSorted,thy,exA])

theorem iaAJVerifyTransfer : ∀ {a b a' b' s}, EqE thy.equations thy.sig a a' → EqE thy.equations thy.sig b b' → iaGoodMsg (exVerify a b s) → iaGoodMsg (exVerify a' b' s) → EqE thy.equations thy.sig (exVerify a b s) (exVerify a' b' s) := by
  intro a b a' b' s ha hb h1 h2
  exact EqE.app _ (.cons (.refl _) (.cons ha (.cons hb .nil))) h1.2 h2.2

theorem iaAJVerifyPkKnownSource : ∀ {c rs m s k}, iaGoodMsg m → iaGoodMsg s → iaGoodMsg (exPk k) → ¬ iaAJWorldKnown c rs k → iaAJWorldKnown c rs s → EqE thy.equations thy.sig (exVerify m (exPk k) s) exTrue → (∃ a : Subst, a.valuation thy.sig ∧ iaAJRow rs rule_Create_Issuer a ∧ EqE thy.equations thy.sig m (iaAJCertIss a) ∧ iaAugEv c k = iaAugEv c (iaFreshV a "privkCA")) ∨ (∃ a : Subst, a.valuation thy.sig ∧ iaAJRow rs rule_Set_Records_C8 a ∧ EqE thy.equations thy.sig m (iaAJCertCard a) ∧ iaAugEv c k = iaAugEv c (iaFreshV a "privkIssuer")) := by
  intro c rs m s k hm hs hpk hk hknow hEq
  rcases iaAJSignSeedCases (iaAJVerifyFromSeed hk hknow hEq) with ⟨a,ha,hrow,he,hk⟩ | ⟨a,ha,hrow,he,hk⟩
  · exact .inl ⟨a,ha,hrow,iaAJGoodProject hm (iaAJCertBodiesTyped a ha).2.1 he,hk⟩
  · exact .inr ⟨a,ha,hrow,iaAJGoodProject hm (iaAJCertBodiesTyped a ha).2.2.2 he,hk⟩

theorem iaAJResidueFacts : ∀ (rs : List Rule) (a s : Subst), s.valuation thy.sig → (∀ p, iaAJWorldKnown (iaAJConst rs a) rs (exP p)) ∧ (∀ v, v.sort = .pub → iaAJWorldKnown (iaAJConst rs a) rs (s v)) := by
  intro rs a s hs
  refine ⟨fun p => iaAJZeroKnown rfl,?_⟩
  intro v hv
  obtain ⟨p,hp⟩ := iaPubValShape s v hs hv
  rw [hp]
  exact iaAJZeroKnown rfl

theorem iaAJCardBodyFields : ∀ {r s : Subst}, r.valuation thy.sig → s.valuation thy.sig → EqE thy.equations thy.sig (iaTerminalCertBody r) (iaAJCertCard s) → iaFreshV r "PAN" = iaFreshV s "PAN" ∧ EqE thy.equations thy.sig (iaMsgV r "QC") (exExp exG (iaFreshV s "dC")) := by
  intro r s hr hs he
  obtain ⟨_,hh⟩ := iaPeelPair (show iaTypedEq (iaTerminalCertBody r) (iaAJCertCard s) from ⟨(iaAJCertBodiesTyped r hr).2.2.1,(iaAJCertBodiesTyped s hs).2.2.2,he⟩)
  obtain ⟨hp,hqc⟩ := iaPeelPair hh
  exact ⟨iaFreshValInject hr hs rfl rfl (iaPeelPair (iaPeelHash hp)).1.2.2,hqc.2.2⟩

theorem iaAJIssBodyFields : ∀ {r s : Subst}, r.valuation thy.sig → s.valuation thy.sig → EqE thy.equations thy.sig (iaAJHaveIss r) (iaAJCertIss s) → iaPubV r "Issuer" = iaPubV s "Issuer" ∧ EqE thy.equations thy.sig (iaMsgV r "pubkIssuer") (exPk (iaFreshV s "privkIssuer")) := by
  intro r s hr hs he
  obtain ⟨_,hh⟩ := iaPeelPair (show iaTypedEq (iaAJHaveIss r) (iaAJCertIss s) from ⟨(iaAJCertBodiesTyped r hr).1,(iaAJCertBodiesTyped s hs).2.1,he⟩)
  obtain ⟨hi,hp⟩ := iaPeelPair hh
  exact ⟨iaPubValInject hr hs rfl rfl hi.2.2,(iaPeelPair hp).1.2.2⟩

theorem iaAJVerifyCongKey : ∀ {m k k' s}, iaGoodMsg m → iaGoodMsg s → iaGoodMsg k → iaGoodMsg k' → EqE thy.equations thy.sig k k' → EqE thy.equations thy.sig (exVerify m k s) exTrue → EqE thy.equations thy.sig (exVerify m k' s) exTrue := by
  intro m k k' s hm hs hk hk' hE h
  have hw : ∀ x : Term, iaGoodMsg x → (exVerify m x s).wellSorted thy.sig := by
    intro x hx
    apply (Term.wellSorted_app _ _ _).mpr
    refine ⟨by simp [thy],rfl,?_⟩
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨hs.1.1,hs.2⟩
    · exact ⟨hm.1.1,hm.2⟩
    · exact ⟨hx.1.1,hx.2⟩
  exact (EqE.app ⟨"verify",3⟩ (.cons (.refl _) (.cons (.refl _) (.cons hE.symm .nil))) (hw _ hk') (hw _ hk)).trans h

theorem iaAJTermVarGood : ∀ (s : Subst) (v : Var), s.valuation thy.sig → v.sort ≼ .msg → iaGoodMsg (s v) := by
  intro s v hs hv
  exact iaAJGoodSubst (.var v) hs hv (by simp)

theorem iaAJPkGood : ∀ (s : Subst) (v : Var), s.valuation thy.sig → v.sort ≼ .msg → iaGoodMsg (exPk (s v)) := by
  intro s v hs hv
  change iaGoodMsg ((exPk (.var v)).subst s)
  apply iaAJGoodSubst _ hs rfl
  simp [exPk,exA,Term.wellSorted,thy,hv]

def iaAJWorkRules : List Rule := [rule_Generate_ATC,rule_Create_CA,rule_Create_Issuer,rule_Compromise_CA,rule_Compromise_Issuer,rule_Compromise_Issuer_Card_ShK,rule_Compromise_Card_ECC,rule_Compromise_Terminal_ECC,rule_Create_Card_C8,rule_Set_Records_C8,rule_Terminal_Sends_GPO_C8,rule_Card_Responds_To_GPO_C8,rule_Terminal_Sends_RRP_C8,rule_Card_Responds_To_RRP_C8,rule_Terminal_Sends_ReadRecord_C8,rule_Card_Responds_To_ReadRecord_C8,rule_Terminal_Receives_Records_LocalAuth_C8,rule_Terminal_Receives_Records_NoLocalAuth_C8,rule_Terminal_Sends_GenerateAC_C8,rule_Card_Responds_To_GenerateAC_CopyIAD_C8,rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8]
def iaAJWorkCheck (r : Rule) : Prop := iaAJNoSelected r ∨ r ∈ iaAJWorkRules
instance (r : Rule) : Decidable (iaAJWorkCheck r) := by unfold iaAJWorkCheck; infer_instance
def iaAJProtectedFact (pan data : Term) : Fact := ⟨⟨"Protected_Records",true,2⟩,[pan,data]⟩
def iaAJProtectedProducerCheck (r : Rule) : Prop := ∀ f ∈ r.concs, f.symbol.name = "Protected_Records" → r = rule_Set_Records_C8 ∧ f = iaAJProtectedFact (iaFreshV Term.var "PAN") (iaAJProtected Term.var)
instance (r : Rule) : Decidable (iaAJProtectedProducerCheck r) := by unfold iaAJProtectedProducerCheck; infer_instance

theorem iaAJAnyStepFreshZero : ∀ {n : Nat} {tr : Trace n} {S pre ns rs P U pp nn ls a} {ρ r : Rule} {s : Subst} {v : Var}, iaRecordedRun S pre ns rs → iaAJPrefix tr rs P pp nn ls → (ls ++ [ρ]) <+: rs → LStep thy.equations thy.sig thy.protocol P ρ U → ρ.EqE thy.equations thy.sig (r.subst s) → s.valuation thy.sig → v.sort = .fresh → frFact (.var v) ∈ r.prems → r ∈ [MD.fresh,rule_Generate_ATC,rule_Create_Card_C8,rule_Card_Responds_To_GPO_C8,rule_Card_Responds_To_RRP_C8,rule_Terminal_Sends_RRP_C8] → (iaAugEv (iaAJConst rs a) (s v)).1 = iaZeroVal := by
  intro n tr S pre ns rs P U pp nn ls a ρ r s v hr hp hls hst he hs hv hfr hR
  have hx := iaAJFrShape s v hs hv
  have h := iaFrPremExact hst he (Multiset.mem_map_of_mem (Fact.subst s) hfr) hx (iaRunFreshShape (iaRecordedErase hp.2.2))
  have hm : ρ ∈ rs := hls.sublist.subset (by simp)
  obtain ⟨hl,hh⟩ := iaAJSpentUnmarked (s:=a) hr hm h (fun k hk => he.1.symm ▸ iaAJRuleNamesFresh r hR k hk)
  exact iaAJZeroFresh hx hl hh

theorem iaAJProtectedOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, iaAJProtectedProducerCheck r := by
  intro r hr
  rcases Set.mem_union _ _ _ |>.mp hr with hr | hr
  · rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      repeat' rcases h with h | h
      all_goals decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro g hg hn
      simp [MD.fn] at hg
      subst g
      simp [kFact] at hn
  · rw [Set.mem_singleton_iff] at hr
    subst r
    decide +kernel

theorem iaAJNoSelectedSafe : ∀ {r s c seed}, iaAJNoSelected r → iaAJOutputs c seed r s := by
  intro r s c seed hr f hf i hi
  simp only [Fact.subst_symbol,hr f hf,List.not_mem_nil] at hi

theorem iaAJProtectedBase : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls F PP NN a s}, iaRecordedRun F PP NN rs → iaAJPrefix tr rs S pre ns ls → s.valuation thy.sig → iaAJRow rs rule_Set_Records_C8 s → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaAJSetRecordsPrem s) u) → iaAJGood (iaAJBaseSeed (iaAJConst rs a) rs) (iaAugEv (iaAJConst rs a) (iaAJProtected s)) ∧ iaAJWorldKnown (iaAJConst rs a) rs (exB (iaPubV s "CA") (iaMsgV s "certIssuer")) := by
  intro n tr rs S pre ns ls F PP NN a s hfull hS hs hrow hp
  have hm : "Set_Records_C8" ∈ ["CertCA","CertIssuer","Set_Records_C8"] := by decide
  obtain ⟨P,pP,nP,lP,ρ,b,hP,hρ,hb,he,⟨f,hf,hE⟩,hpre,_⟩ := iaAJCertLookup (f := iaAJSetRecordsPrem s) hS hm hp
  change ρ.EqE thy.equations thy.sig (rule_Create_Card_C8.subst b) at he
  change f ∈ rule_Create_Card_C8.concs at hf
  change ∀ p ∈ rule_Create_Card_C8.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst b) u at hpre
  simp only [rule_Create_Card_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (have hn := congrArg FactSymbol.name hE.1; simp [iaAJSetRecordsPrem] at hn; done)
  let c := iaAJConst rs a
  have hpn : iaGoodMsg (iaFreshV s "PAN") := iaAJTermVarGood _ _ hs rfl
  have hn : rule_Create_Card_C8 ∈ [MD.fresh,rule_Generate_ATC,rule_Create_Card_C8,rule_Card_Responds_To_GPO_C8,rule_Card_Responds_To_RRP_C8,rule_Terminal_Sends_RRP_C8] := by simp
  have hz (nm : String) (hh : frFact (iaFreshV Term.var nm) ∈ rule_Create_Card_C8.prems) := iaAJUnmarkedZero (a := a) hfull hρ he hh hb rfl (iaAJRuleNamesFresh _ hn)
  have hpz : (iaAugEv c (iaFreshV s "PAN")).1 = iaZeroVal := (congrArg Prod.fst (iaAJTermEq c (iaFactArgEq hE (i:=0) rfl rfl))).trans (hz "PAN" (by decide +kernel))
  have hexz : (iaAugEv c (iaFreshV s "expDate")).1 = iaZeroVal := (congrArg Prod.fst (iaAJTermEq c (iaFactArgEq hE (i:=1) rfl rfl))).trans (hz "expDate" (by decide +kernel))
  have hdh := iaAJUseFromRow hfull (k := 2) (by decide) hs hrow
  have hdh' := (iaAJCredTags (s := a) hfull (k:=2) (by decide) (iaAJFrShape s ⟨"dC",.fresh⟩ hs rfl) hdh).1
  have hdB : iaAJGood (iaAJBaseSeed c rs) (iaAugEv c (exExp exG (iaFreshV s "dC"))) := by
    change iaAJKnown _ (iaAction ((true,false,false,false),0) (iaAugEv c (iaFreshV s "dC")).1)
    unfold iaAction
    rw [show (iaAugEv c (iaFreshV s "dC")).1.2.testBit 1 = false from hdh']
    cases (iaAugEv c (iaFreshV s "dC")).1.2.testBit 0 <;> simp [iaPerm,iaAJKnown,iaTagSafe]
  obtain ⟨pB,pkB,_⟩ := iaAJKnownConstruction c rs
  refine ⟨?_,?_⟩
  · unfold iaAJProtected iaAJCertCard
    apply pB _ _ (iaAJZeroKnown hpz)
    apply pB _ _ (iaAJZeroKnown hexz)
    apply pB
    · exact pB _ _ (iaAJZeroKnown rfl) (pB _ _ (pkB _).2 hdB)
    · exact iaAJBit.mpr (.seed (.card s hs hrow))
  · obtain ⟨i,hi,hrowi,hcert⟩ := iaAJCertConform hP (hpre (iaAJCertIssPrem Term.var) (by decide +kernel))
    have hcert' : EqE thy.equations thy.sig (iaMsgV s "certIssuer") (iaAJCertOut i) := (iaFactArgEq hE (i:=3) rfl rfl).trans hcert
    apply (iaAJPairKnown (iaAJWorldValid c rs)).mpr
    refine ⟨(iaAJResidueFacts rs a s hs).2 ⟨"CA",.pub⟩ rfl,?_⟩
    exact iaAJEvalEqTransfer hcert'.symm (iaAJToWorld (iaAJSignIssKnown (fun _ => iaAJZeroKnown rfl) hi hrowi))

theorem iaAJWorkProt : ∀ r ∈ thy.rules, iaAJWorkCheck r := by
  intro r hr
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  repeat' rcases hr with hr | hr
  all_goals (try subst r); decide +kernel

theorem iaAJPremiseOfStep : ∀ {S U ρ r s} {f : Fact}, LStep thy.equations thy.sig thy.protocol S ρ U → ρ.EqE thy.equations thy.sig (Rule.subst s r) → f ∈ Rule.prems r → ∃ u ∈ S, Fact.EqE thy.equations thy.sig (f.subst s) u := by
  intro S U ρ r s f hst he hf
  obtain ⟨u,hu,hE⟩ := he.2.1.symm.mem (Multiset.mem_map_of_mem (Fact.subst s) hf)
  exact ⟨u,hst.mem_prem hu,hE⟩

theorem iaAJProtectedDecode : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls F PP NN a pan data}, iaRecordedRun F PP NN rs → iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaAJProtectedFact pan data) u) → iaAJGood (iaAJBaseSeed (iaAJConst rs a) rs) (iaAugEv (iaAJConst rs a) data) := by
  intro n tr rs S pre ns ls F PP NN a pan data hfull hS hp
  obtain ⟨P,pP,nP,lP,act,post,ρ,r,s,hP,_,hρ,hR,hs,he,⟨f,hf,hfE⟩,_,hpre,_⟩ := iaAJLookup hS hp
  have hn : f.symbol.name = "Protected_Records" := (congrArg FactSymbol.name hfE.1).symm
  obtain ⟨rfl,rfl⟩ := iaAJProtectedOrigin r hR f hf hn
  have hh := iaAJProtectedBase (a := a) hfull hP hs ⟨ρ,hρ,he⟩ (hpre (iaAJSetRecordsPrem Term.var) (by decide +kernel))
  exact iaAJEvalEqTransfer (iaFactArgEq hfE (i:=1) rfl rfl).symm hh.1

theorem iaAJRecordKeyTags : ∀ {S pre ns rs a k id x}, iaRecordedRun S pre ns rs → k ∈ ([0,1,2,3] : List Nat) → x.isFreshName → iaAJCredUse rs k id x → (iaAugEv (iaAJConst rs a) x).1.2.testBit 0 = false ∨ (iaAugEv (iaAJConst rs a) x).1.2.testBit 1 = false := by
  classical
  intro S pre ns rs a k id x hr hk hx h
  obtain ⟨m,rfl⟩ := msFresh_shape x hx
  change (if iaAJHigh rs a (exF m) then 2 else if iaAJLow rs a (exF m) then 1 else 0).testBit 0 = false ∨ (if iaAJHigh rs a (exF m) then 2 else if iaAJLow rs a (exF m) then 1 else 0).testBit 1 = false
  split
  · exact .inl rfl
  · split
    · exact .inr rfl
    · exact .inl rfl

theorem iaAJCardFromCerts : ∀ {n : Nat} {tr : Trace n} {F PP NN rs S pre ns ls} {a r : Subst}, iaRecordedRun F PP NN rs → iaAJPrefix tr rs S pre ns ls → r.valuation thy.sig → iaPubV a "CA" = iaPubV r "CA" → iaPubV a "Issuer" = iaPubV r "Issuer" → iaFreshV a "PAN" = iaFreshV r "PAN" → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaAJCertCAPrem r) u) → iaAJWorldKnown (iaAJConst rs a) rs (iaAJRecInput r) → EqE thy.equations thy.sig (exVerify (iaAJHaveIss r) (iaMsgV r "pubkCA") (iaMsgV r "sign2")) exTrue → EqE thy.equations thy.sig (exVerify (iaTerminalCertBody r) (iaMsgV r "pubkIssuer") (iaMsgV r "sign4")) exTrue → ∃ s : Subst, s.valuation thy.sig ∧ EqE thy.equations thy.sig (iaMsgV r "QC") (exExp exG (iaFreshV s "dC")) ∧ (iaAugEv (iaAJConst rs a) (iaFreshV s "dC")).1.2 = 1 := by
  intro n tr F PP NN rs S pre ns ls a r hfull hP hr hCA hIS hPAN hp hk h2 h4
  let c := iaAJConst rs a
  obtain ⟨s,hs,hcas,hcred,hkey⟩ := iaAJCertSourceCA hP hr hp
  have hcas' : iaPubV s "CA" = a (iaAJCredID 0) := hcas.symm.trans hCA.symm
  have hz : (iaAugEv c (iaFreshV s "privkCA")).1.2 = 1 := (iaAJCredTags (s := a) (k := 0) hfull (by decide) (iaAJFrShape s ⟨"privkCA",.fresh⟩ hs rfl) hcred).2 hcas'
  have hsec : ¬ iaAJWorldKnown c rs (iaFreshV s "privkCA") := iaAJGenKeyUnknown (.inl (by rw [hz]; rfl))
  obtain ⟨hks2,hks4⟩ := iaAJRecSigsKnown hk
  have hm2 := (iaAJCertBodiesTyped r hr).1
  have hs2 : iaGoodMsg (iaMsgV r "sign2") := iaAJTermVarGood _ _ hr rfl
  have hp2 : iaGoodMsg (exPk (iaFreshV s "privkCA")) := iaAJPkGood _ _ hs rfl
  have he2 := iaAJVerifyCongKey hm2 hs2 (iaAJTermVarGood r ⟨"pubkCA",.msg⟩ hr rfl) hp2 hkey h2
  rcases iaAJVerifyPkKnownSource hm2 hs2 hp2 hsec hks2 he2 with ⟨i,hi,hrow,hiBody,_⟩ | ⟨i,hi,hrow,hiBody,_⟩
  · obtain ⟨hII,hpub⟩ := iaAJIssBodyFields hr hi hiBody
    have hu := iaAJUseFromRow (k:=1) hfull (by decide) hi hrow
    have hz : (iaAugEv c (iaFreshV i "privkIssuer")).1.2 = 1 := (iaAJCredTags (s := a) (k := 1) hfull (by decide) (iaAJFrShape i ⟨"privkIssuer",.fresh⟩ hi rfl) hu).2 (hII.symm.trans hIS.symm)
    have hsec : ¬ iaAJWorldKnown c rs (iaFreshV i "privkIssuer") := iaAJGenKeyUnknown (.inl (by rw [hz]; rfl))
    have hm4 := (iaAJCertBodiesTyped r hr).2.2.1
    have hs4 : iaGoodMsg (iaMsgV r "sign4") := iaAJTermVarGood _ _ hr rfl
    have hp4 : iaGoodMsg (exPk (iaFreshV i "privkIssuer")) := iaAJPkGood _ _ hi rfl
    have he4 := iaAJVerifyCongKey hm4 hs4 (iaAJTermVarGood r ⟨"pubkIssuer",.msg⟩ hr rfl) hp4 hpub h4
    rcases iaAJVerifyPkKnownSource hm4 hs4 hp4 hsec hks4 he4 with ⟨s,hs,hrow,he,_⟩ | ⟨s,hs,hrow,he,_⟩
    · exact (iaPairDifferentHead (by decide : Const.pub "14" ≠ .pub "02") he).elim
    · obtain ⟨hpan,hqc⟩ := iaAJCardBodyFields hr hs he
      have hu := iaAJUseFromRow (k:=2) hfull (by decide) hs hrow
      exact ⟨s,hs,hqc,(iaAJCredTags (s := a) (k := 2) hfull (by decide) (iaAJFrShape s ⟨"dC",.fresh⟩ hs rfl) hu).2 (hpan.symm.trans hPAN.symm)⟩
  · exact (iaPairDifferentHead (by decide : Const.pub "02" ≠ .pub "14") hiBody).elim

theorem iaAJRecordData : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls s}, iaAJPrefix tr rs S pre ns ls → thy.Admissible tr → s.valuation thy.sig → EqE thy.equations thy.sig (iaAIP s) exAIP → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaACResponseInst s) u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (r : Subst), iaAJPrefix tr rs P pre' ns' ls' ∧ r.valuation thy.sig ∧ iaPubV s "Terminal" = iaPubV r "Terminal" ∧ iaPubV s "Issuer" = iaPubV r "Issuer" ∧ iaPubV s "CA" = iaPubV r "CA" ∧ iaFreshV s "PAN" = iaFreshV r "PAN" ∧ EqE thy.equations thy.sig (iaMsgV s "SKi") (iaMsgV r "SKi") ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaReadRecordTerm r) u) ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaAJCertCAPrem r) u) ∧ iaKnowE P (iaAJRecInput r) ∧ EqE thy.equations thy.sig (exVerify (iaAJHaveIss r) (iaMsgV r "pubkCA") (iaMsgV r "sign2")) exTrue ∧ EqE thy.equations thy.sig (exVerify (iaTerminalCertBody r) (iaMsgV r "pubkIssuer") (iaMsgV r "sign4")) exTrue := by
  intro n tr rs S pre ns ls s hS had hs hAIP hin
  have hn0 : "Terminal_Sent_GenerateAC_C8" ∈ iaTermStages := by decide
  obtain ⟨Q,preQ,nsQ,lsQ,acts,post,ρ,R,a,hQ,_,_,hR,ha,_,⟨g,hg,he⟩,_,hp,_⟩ := iaAJTermStageLookup hS (f := iaACResponseInst s) hn0 hin
  change R ∈ [rule_Terminal_Sends_GenerateAC_C8] at hR
  simp only [List.mem_singleton] at hR
  subst R
  have hn := (congrArg FactSymbol.name he.1).symm
  simp only [rule_Terminal_Sends_GenerateAC_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · simp [iaACResponseInst,iaTermStageFact] at hn
  · have hEa : EqE thy.equations thy.sig (iaMsgV a "AIP") exAIP := (iaFactArgEq he (i := 5) rfl rfl).symm.trans hAIP
    have hn1 : "Terminal_Ready_For_Cryptogram_C8" ∈ iaTermStages := by decide
    obtain ⟨P,preP,nsP,lsP,acts',post',ρ',R,r,hP,hpre,_,hR,hr,_,⟨g,hg,hEq⟩,hacts,hpm,_⟩ := iaAJTermStageLookup hQ (f := iaReadyCrypt a) hn1 (hp (iaReadyCrypt Term.var) (by decide +kernel))
    change R ∈ [rule_Terminal_Receives_Records_LocalAuth_C8,rule_Terminal_Receives_Records_NoLocalAuth_C8] at hR
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
    rcases hR with rfl | rfl
    · simp only [rule_Terminal_Receives_Records_LocalAuth_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      obtain ⟨ht,hi,hca,hp,hki,_⟩ := iaTermRecordFields hs ha hr he hEq
      refine ⟨P,preP,nsP,lsP,r,hP,hr,ht,hi,hca,hp,hki,hpm (iaReadRecordTerm Term.var) (by decide +kernel),hpm (iaAJCertCAPrem Term.var) (by decide +kernel),?_,?_,?_⟩
      · exact iaInKnowledgeSource (iaRecordedErase hP.2.2) (hpm (exIn (iaAJRecInput Term.var)) (by decide +kernel))
      · let cert := fun r => exVerify (iaAJHaveIss r) (iaMsgV r "pubkCA") (iaMsgV r "sign2")
        have hm : iaEquals "Eq" (cert Term.var) exTrue ∈ rule_Terminal_Receives_Records_LocalAuth_C8.acts := by decide +kernel
        have hcheck := iaActRowToListAt (pre := preP) (post := post') hacts hm
        rw [← hpre] at hcheck
        obtain ⟨_,hOn⟩ := iaPrefixActionOnTrace hQ.1 hcheck
        have hG : (cert r).isGround := Term.ground_subst hr.1 (cert Term.var)
        have hW : (cert r).wellSorted thy.sig := msSorted_subst (cert Term.var) r thy.sig hr.2 (by simp [cert,exVerify,exA,iaAJHaveIss,exB,msPair,exP,iaMsgV,iaPubV,Term.wellSorted,thy])
        exact iaEqSound had rfl hG hW rfl rfl (by simp [exTrue,exA,Term.wellSorted,thy]) hOn
      · let cert := fun r => exVerify (iaTerminalCertBody r) (iaMsgV r "pubkIssuer") (iaMsgV r "sign4")
        have hm : iaEquals "Eq" (cert Term.var) exTrue ∈ rule_Terminal_Receives_Records_LocalAuth_C8.acts := by decide +kernel
        have hcheck := iaActRowToListAt (pre := preP) (post := post') hacts hm
        rw [← hpre] at hcheck
        obtain ⟨_,hOn⟩ := iaPrefixActionOnTrace hQ.1 hcheck
        have hG : (cert r).isGround := Term.ground_subst hr.1 (cert Term.var)
        have hW : (cert r).wellSorted thy.sig := msSorted_subst (cert Term.var) r thy.sig hr.2 (by simp [cert,exVerify,exA,iaTerminalCertBody,exB,msPair,exHash,iaRecAIP,exP,iaMsgV,iaFreshV,Term.wellSorted,thy])
        exact iaEqSound had rfl hG hW rfl rfl (by simp [exTrue,exA,Term.wellSorted,thy]) hOn
    · simp only [rule_Terminal_Receives_Records_NoLocalAuth_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      have hh : EqE thy.equations thy.sig (iaMsgV a "AIP") (iaRecAIP r "NoLocalAuth") := iaFactArgEq hEq (i := 4) rfl rfl
      exact (iaPairDifferentHead (by decide : Const.pub "LocalAuth" ≠ .pub "NoLocalAuth") (hEa.symm.trans hh)).elim

theorem iaAJTerminalGpoTaggedSource : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls r}, iaAJPrefix tr rs S pre ns ls → r.valuation thy.sig → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaReadRecordTerm r) u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (g d : Subst), iaAJPrefix tr rs P pre' ns' ls' ∧ g.valuation thy.sig ∧ d.valuation thy.sig ∧ iaPubV r "Terminal" = iaPubV d "Terminal" ∧ iaAJHigh rs d (iaFreshV d "dT") ∧ EqE thy.equations thy.sig (iaMsgV r "SKi") (exKI (iaTerminalDH g)) ∧ EqE thy.equations thy.sig (exExp (iaMsgV r "QC") (iaMsgV r "r")) (iaMsgV g "blindedQC") ∧ EqE thy.equations thy.sig (iaMsgV g "dT") (iaFreshV d "dT") ∧ EqE thy.equations thy.sig (iaMsgV r "r") (iaMsgV g "r") ∧ iaKnowE P (iaTerminalGpoInput g) := by
  intro n tr rs S pre ns ls r hS hr hterm
  have hN1 : "Terminal_Sent_ReadRecord_C8" ∈ iaTermStages := by decide
  obtain ⟨Q,pQ,nQ,lQ,_,_,_,R,a,hQ,_,_,hR,ha,_,⟨f,hf,he⟩,_,hp,_⟩ := iaAJTermStageLookup (f := iaReadRecordTerm r) hS hN1 hterm
  change R ∈ [rule_Terminal_Sends_ReadRecord_C8] at hR
  simp only [List.mem_singleton] at hR
  subst R
  simp only [rule_Terminal_Sends_ReadRecord_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · have hn := congrArg FactSymbol.name he.1
    simp [iaReadRecordTerm,iaTermStageFact] at hn
  · have hN2 : "Terminal_Sent_ERRD_C8" ∈ iaTermStages := by decide
    obtain ⟨U,pU,nU,lU,_,_,_,R,b,hU,_,_,hR,hb,_,⟨f,hf,hee⟩,_,hp,_⟩ := iaAJTermStageLookup (f := iaTerminalErrd a) hQ hN2 (hp (iaTerminalErrd Term.var) (by decide +kernel))
    change R ∈ [rule_Terminal_Sends_RRP_C8] at hR
    simp only [List.mem_singleton] at hR
    subst R
    simp only [rule_Terminal_Sends_RRP_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have hn := congrArg FactSymbol.name hee.1
      simp [iaTerminalErrd,iaTermStageFact] at hn
    · have hN3 : "Terminal_Received_GPO_Resonondse_C8" ∈ iaTermStages := by decide
      obtain ⟨P,pP,nP,lP,_,_,_,R,g,hP,_,_,hR,hg,_,⟨f,hf,heee⟩,_,hp,_⟩ := iaAJTermStageLookup (f := iaTerminalGpoGot b) hU hN3 (hp (iaTerminalGpoGot Term.var) (by decide +kernel))
      change R ∈ [rule_Terminal_Receives_GPO_Respondse_C8] at hR
      simp only [List.mem_singleton] at hR
      subst R
      simp only [rule_Terminal_Receives_GPO_Respondse_C8,Multiset.mem_coe,List.mem_singleton] at hf
      subst f
      have hN4 : "Terminal_Sent_GPO_C8" ∈ iaTermStages := by decide
      obtain ⟨D,pD,nD,lD,_,_,ρ,R,d,hD,_,hρ,hR,hd,heρ,⟨f,hf,heD⟩,_,_,hfr⟩ := iaAJTermStageLookup (f := iaTerminalGpoSent g .msg) hP hN4 (hp (iaTerminalGpoSent Term.var .msg) (by decide +kernel))
      change R ∈ [rule_Terminal_Sends_GPO_C8] at hR
      simp only [List.mem_singleton] at hR
      subst R
      have hcred : iaAJHigh rs d (iaFreshV d "dT") := by
        have hm : iaAJCredFact 3 (.var (iaAJCredID 3)) (.var (iaAJCredKey 3)) ∈ rule_Terminal_Sends_GPO_C8.concs := (iaAJCredTemplate 3 (by decide)).1
        obtain ⟨v,hv,hvE⟩ := heρ.2.2.2.symm.mem (Multiset.mem_map_of_mem (Fact.subst d) hm)
        exact ⟨ρ,hρ,heρ.1,hfr _ (Multiset.mem_map_of_mem (Fact.subst d) (iaAJCredTemplate 3 (by decide)).2.1) (iaAJFrShape d _ hd rfl),v,hv,hvE⟩
      simp only [rule_Terminal_Sends_GPO_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl | rfl | rfl
      · have hn := congrArg FactSymbol.name heD.1
        simp [iaTerminalGpoSent,iaTermStageFact] at hn
      · have et : EqE thy.equations thy.sig (iaPubV r "Terminal") (iaPubV d "Terminal") := (iaFactArgEq he (i := 0) rfl rfl).trans ((iaFactArgEq hee (i := 0) rfl rfl).trans ((iaFactArgEq heee (i := 0) rfl rfl).trans (iaFactArgEq heD (i := 0) rfl rfl)))
        refine ⟨P,pP,nP,lP,g,d,hP,hg,hd,iaPubValInject hr hd rfl rfl et,hcred,?_,?_,iaFactArgEq heD (i := 1) rfl rfl,?_,?_⟩
        · exact (iaFactArgEq he (i := 6) rfl rfl).trans ((iaFactArgEq hee (i := 6) rfl rfl).trans (iaFactArgEq heee (i := 6) rfl rfl))
        · exact (iaFactArgEq he (i := 2) rfl rfl).trans ((iaFactArgEq hee (i := 2) rfl rfl).trans (iaFactArgEq heee (i := 2) rfl rfl))
        · exact (iaFactArgEq he (i := 4) rfl rfl).trans ((iaFactArgEq hee (i := 4) rfl rfl).trans (iaFactArgEq heee (i := 4) rfl rfl))
        · exact iaInKnowledgeSource (iaRecordedErase hP.2.2) (hp (exIn (iaTerminalGpoInput Term.var)) (by decide +kernel))
      · have hn := congrArg FactSymbol.name heD.1
        simp [iaTerminalGpoSent,iaTermStageFact] at hn

theorem iaAJPairMakeWorld : ∀ {c rs x y}, iaAJWorldKnown c rs x → iaAJWorldKnown c rs y → iaAJWorldKnown c rs (exB x y) := by
  intro c rs x y hx hy
  exact (iaAJPairKnown (iaAJWorldValid c rs)).mpr ⟨hx,hy⟩

theorem iaAJPubWorld : ∀ {rs} {a s : Subst} {v : Var}, s.valuation thy.sig → v.sort = .pub → iaAJWorldKnown (iaAJConst rs a) rs (s v) := by
  intro rs a s v hs hv
  exact (iaAJResidueFacts rs a s hs).2 v hv

theorem iaAJLicensedReduction : ∀ {n : Nat} {tr : Trace n} {F pre ns rs a}, iaRecordedRun F pre ns rs → (∀ {S U pp nn ls} {ρ r : Rule} {s : Subst}, iaAJPrefix tr rs S pp nn ls → (ls ++ [ρ]) <+: rs → tr.toList[pp.length]? = some (TamarinLib.set ρ.acts) → LStep thy.equations thy.sig thy.protocol S ρ U → r ∈ iaAJWorkRules → ρ.EqE thy.equations thy.sig (r.subst s) → s.valuation thy.sig → iaAJInputs (iaAJConst rs a) (iaAJWorldSeed (iaAJConst rs a) rs) r s → iaAJOutputs (iaAJConst rs a) (iaAJWorldSeed (iaAJConst rs a) rs) r s) → iaAJStepLicense tr rs (iaAJConst rs a) (iaAJWorldSeed (iaAJConst rs a) rs) := by
  intro n tr F pre ns rs a hr hw S U pp nn ls ρ r s hp hl hat hst hR hE hs hin
  let c := iaAJConst rs a
  let z := iaAJWorldSeed c rs
  obtain hR | hR := Set.mem_union _ _ _ |>.mp hR
  · rcases Theory.mem_allRules.mp hR with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · exact (iaAJWorkProt r h).elim iaAJNoSelectedSafe (fun h => hw hp hl hat hst h hE hs hin)
    · exact (iaAJMDAdministrative c z s).1 hin
    · exact (iaAJMDAdministrative c z s).2.1 hin
    · apply (iaAJMDAdministrative c z s).2.2.2.1
      exact iaAJZeroKnown (iaAJAnyStepFreshZero (a:=a) hr hp hl hst hE hs rfl (show frFact (iaFreshV Term.var "x.0") ∈ MD.fresh.prems from by decide) (by decide))
    · apply (iaAJMDAdministrative c z s).2.2.1 _ hs
      intro p
      exact (iaAJBasic z).1
    · exact iaAJMDfnFinal c z f s (iaAJWorldValid c rs) hf hin
  · rw [Set.mem_singleton_iff] at hR
    subst r
    exact (iaAJMDAdministrative c z s).2.2.2.2

theorem iaAJBitOneOnly : ∀ {c rs t u}, (iaAugEv c t).1.2.testBit 1 = false → (iaAugEv c u).1.2.testBit 1 = false → iaAJWorldKnown c rs (exExp (exExp exG t) u) := by
  intro c rs t u ht hu
  change iaAJKnown _ (iaAction (iaAction ((true,false,false,false),0) (iaAugEv c t).1) (iaAugEv c u).1)
  simp only [iaAction,ht,hu]
  cases (iaAugEv c t).1.2.testBit 0 <;> cases (iaAugEv c u).1.2.testBit 0 <;> simp [iaPerm,iaAJKnown,iaTagSafe]

def iaAJStepOut (c : Const → iaVal) (rs : List Rule) (r : Rule) (s : Subst) := iaAJOutputs c (iaAJWorldSeed c rs) r s
def iaAJStepIn (c : Const → iaVal) (rs : List Rule) (r : Rule) (s : Subst) := iaAJInputs c (iaAJWorldSeed c rs) r s
def iaAJWorkLicense {n : Nat} (tr : Trace n) (rs : List Rule) (a : Subst) (r : Rule) : Prop :=
  ∀ {S U pp nn ls} {ρ : Rule} {s : Subst}, iaAJPrefix tr rs S pp nn ls → (ls ++ [ρ]) <+: rs → tr.toList[pp.length]? = some (TamarinLib.set ρ.acts) → LStep thy.equations thy.sig thy.protocol S ρ U → ρ.EqE thy.equations thy.sig (r.subst s) → s.valuation thy.sig → iaAJStepIn (iaAJConst rs a) rs r s → iaAJStepOut (iaAJConst rs a) rs r s
def iaAJGPOOut (s : Subst) := exB (iaMsgV s "AIP") (exB (exP "AFL") (exB (exExp (exExp exG (iaFreshV s "r")) (iaMsgV s "dC")) (msSenc (exB (exP "CMC") (iaFreshV s "r")) (exKC (iaCardDH s)))))
def iaAJCardGenIn (s : Subst) : Fact := exIn (exB (exP "GENERATE_AC") (exB (iaMsgV s "CID") (iaCardX s)))

theorem iaAJCompOutput : ∀ c rs s, (iaAJWorldKnown c rs (iaFreshV s "privkCA") → iaAJStepOut c rs rule_Compromise_CA s) ∧ (iaAJWorldKnown c rs (exB (iaPubV s "Issuer") (iaFreshV s "privkIssuer")) → iaAJStepOut c rs rule_Compromise_Issuer s) ∧ (iaAJWorldKnown c rs (iaFreshV s "MK") → iaAJStepOut c rs rule_Compromise_Issuer_Card_ShK s) ∧ (iaAJWorldKnown c rs (exB (iaFreshV s "PAN") (iaFreshV s "dC")) → iaAJStepOut c rs rule_Compromise_Card_ECC s) ∧ (iaAJWorldKnown c rs (iaFreshV s "dT") → iaAJStepOut c rs rule_Compromise_Terminal_ECC s) := by
  intro c rs s
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro hk f hf i hi t ht
  all_goals
    simp only [rule_Compromise_CA,rule_Compromise_Issuer,rule_Compromise_Issuer_Card_ShK,rule_Compromise_Card_ECC,rule_Compromise_Terminal_ECC,Multiset.mem_coe,List.mem_singleton] at hf
    subst f
    have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
    subst i; cases ht; exact hk

theorem iaAJKeyOutputSteps : ∀ c rs s, iaAJWorldKnown c rs (exPk (iaFreshV s "privkCA")) → iaAJWorldKnown c rs (exPk (iaFreshV s "privkIssuer")) → iaAJWorldKnown c rs (iaAJCertOut s) → iaAJStepOut c rs rule_Create_CA s ∧ iaAJStepOut c rs rule_Create_Issuer s := by
  intro c rs s hCA hI hcert
  constructor
  · intro f hf i hi t ht
    simp only [rule_Create_CA,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · cases (show i ∈ ([] : List Nat) from hi)
    · cases (show i ∈ ([] : List Nat) from hi)
    · have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact hCA
  · intro f hf i hi t ht
    simp only [rule_Create_Issuer,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · cases (show i ∈ ([] : List Nat) from hi)
    · have h : i = 1 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact hcert
    · cases (show i ∈ ([] : List Nat) from hi)
    · have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact hI

theorem iaAJAdministrativeOutput : ∀ c rs s, (iaAJWorldKnown c rs (exB (iaMsgV s "Data1") (iaMsgV s "Data2")) → iaAJStepOut c rs rule_Create_Card_C8 s) ∧ (iaAJWorldKnown c rs (exExp exG (iaFreshV s "dC")) → iaAJWorldKnown c rs (iaAJProtected s) → iaAJWorldKnown c rs (exB (iaPubV s "CA") (iaMsgV s "certIssuer")) → iaAJStepOut c rs rule_Set_Records_C8 s) ∧ (iaAJWorldKnown c rs (exB (exP "GET_PROCESSING_OPTIONS") (exExp exG (iaFreshV s "dT"))) → iaAJStepOut c rs rule_Terminal_Sends_GPO_C8 s) := by
  intro c rs s
  refine ⟨?_,?_,?_⟩
  · intro hk f hf i hi t ht
    simp only [rule_Create_Card_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (cases (show i ∈ ([] : List Nat) from hi))
    have h : i = 1 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
    subst i; cases ht; exact hk
  · intro hd hp hu f hf i hi t ht
    simp only [rule_Set_Records_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals try (cases (show i ∈ ([] : List Nat) from hi))
    · have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact hd
    · have h : i = 1 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact hp
    · have h : i = 1 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact hu
  · intro hd f hf i hi t ht
    simp only [rule_Terminal_Sends_GPO_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals try (cases (show i ∈ ([] : List Nat) from hi))
    have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
    subst i; cases ht; exact hd

theorem iaAJGPOConstruct : ∀ {rs a s}, (iaAugEv (iaAJConst rs a) (iaFreshV s "r")).1 = iaZeroVal → (iaAugEv (iaAJConst rs a) (iaMsgV s "dC")).1.2.testBit 1 = false → iaAJWorldKnown (iaAJConst rs a) rs (iaMsgV s "AIP") → iaAJWorldKnown (iaAJConst rs a) rs (iaAJGPOOut s) := by
  intro rs a s hr hd ha
  let c := iaAJConst rs a
  have hc : iaAJGood (iaAJBaseSeed c rs) (iaAugEv c (exB (exP "CMC") (iaFreshV s "r"))) := (iaAJKnownConstruction c rs).1 _ _ (iaAJZeroKnown rfl) (iaAJZeroKnown hr)
  have hr1 : (iaAugEv c (iaFreshV s "r")).1.2.testBit 1 = false := congrArg (fun v : iaVal => v.2.testBit 1) hr
  exact iaAJPairMakeWorld ha (iaAJPairMakeWorld (iaAJZeroKnown rfl) (iaAJPairMakeWorld (iaAJBitOneOnly hr1 hd) ((iaAJKnownConstruction c rs).2.2 _ _ hc)))

theorem iaAJATCRRPSimple : ∀ c rs s, (iaAJWorldKnown c rs (iaFreshV s "ATC") → iaAJStepOut c rs rule_Generate_ATC s) ∧ (iaAJWorldKnown c rs (iaFreshV s "DRRE") → iaAJWorldKnown c rs (iaMsgV s "ATC") → (∀ p, iaAJWorldKnown c rs (exP p)) → iaAJStepOut c rs rule_Card_Responds_To_RRP_C8 s) ∧ (iaAJWorldKnown c rs (iaFreshV s "UN") → (∀ p, iaAJWorldKnown c rs (exP p)) → iaAJStepOut c rs rule_Terminal_Sends_RRP_C8 s) := by
  intro c rs s
  refine ⟨?_,?_,?_⟩
  · intro ha f hf i hi t ht
    simp only [rule_Generate_ATC,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl <;> have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
    all_goals subst i; cases ht; exact ha
  · intro hd ha hpub f hf i hi t ht
    simp only [rule_Card_Responds_To_RRP_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have h : i = 1 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact ha
    · have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht
      exact iaAJPairMakeWorld hd (hpub _)
  · intro hu hpub f hf i hi t ht
    simp only [rule_Terminal_Sends_RRP_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht
      exact iaAJPairMakeWorld (hpub _) hu
    · have h : i = 7 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact hu

theorem iaAJGpoAndRecordOutput : ∀ c rs s, (iaAJWorldKnown c rs (iaMsgV s "ATC") → iaAJWorldKnown c rs (iaAJGPOOut s) → iaAJStepOut c rs rule_Card_Responds_To_GPO_C8 s) ∧ (iaAJWorldKnown c rs (iaMsgV s "ATC") → iaAJWorldKnown c rs (exB (msSenc (iaMsgV s "protectedRecords") (iaMsgV s "SKc")) (iaMsgV s "unprotectedRecords")) → iaAJStepOut c rs rule_Card_Responds_To_ReadRecord_C8 s) ∧ (iaAJWorldKnown c rs (iaMsgV s "UN") → iaAJWorldKnown c rs (exB (exP "READ_RECORD") (exP "AFL")) → iaAJStepOut c rs rule_Terminal_Sends_ReadRecord_C8 s) ∧ (iaAJWorldKnown c rs (iaMsgV s "UN") → iaAJStepOut c rs rule_Terminal_Receives_Records_LocalAuth_C8 s ∧ iaAJStepOut c rs rule_Terminal_Receives_Records_NoLocalAuth_C8 s) := by
  intro c rs s
  refine ⟨?_,?_,?_,?_⟩
  · intro ha ho f hf i hi t ht
    simp only [rule_Card_Responds_To_GPO_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact ho
    · have h : i = 1 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact ha
  · intro ha ho f hf i hi t ht
    simp only [rule_Card_Responds_To_ReadRecord_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact ho
    · have h : i = 1 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact ha
  · intro ha ho f hf i hi t ht
    simp only [rule_Terminal_Sends_ReadRecord_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl
    · have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact ho
    · have h : i = 7 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact ha
  · intro hu
    constructor <;> intro f hf i hi t ht
    all_goals
      simp only [rule_Terminal_Receives_Records_LocalAuth_C8,rule_Terminal_Receives_Records_NoLocalAuth_C8,Multiset.mem_coe,List.mem_singleton] at hf
      subst f
      have h : i = 6 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht; exact hu

theorem iaAJMacOutClosed : ∀ c rs r s m, (m = "CopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_CopyIAD_C8 ∨ m = "NoCopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8) → s.valuation thy.sig → iaAJRow rs r s → iaAJWorldKnown c rs (exP "IAD") → iaAJWorldKnown c rs (iaMsgV s "CID") → iaAJWorldKnown c rs (iaMsgV s "ATC") → iaAJWorldKnown c rs (iaMsgV s "TRMD") → iaAJStepOut c rs r s := by
  intro c rs r s m hm hs hr hi hcid hatc htrmd f hf i hidx t ht
  have hml : r ∈ [rule_Card_Responds_To_GenerateAC_CopyIAD_C8,rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] := by rcases hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  have hshape : f.subst s = iaNetFact "Out" false (exB (iaMsgV s "CID") (exB (iaMsgV s "ATC") (exB (iaMsgV s "TRMD") (exB (iaCardAC s m (iaCardIAD s m)) (exB (exP "IAD") (iaCardOuter s m)))))) := by
    rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp only [rule_Card_Responds_To_GenerateAC_CopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hf
      subst f; rfl
    · simp only [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hf
      subst f; rfl
  rw [hshape] at hidx ht
  have h0 : i = 0 := by simpa [iaAJIndices,iaNetNames,iaNetFact] using hidx
  subst i; cases ht
  have hac : iaAJWorldKnown c rs (iaCardAC s m (iaCardIAD s m)) := iaAJBit.mpr (.seed (.base (.cryptogram s m r hm hs hr)))
  have hout : iaAJWorldKnown c rs (iaCardOuter s m) := iaAJBit.mpr (.seed (.base (.cardmac s m r hm hs hr)))
  exact iaAJPairMakeWorld hcid (iaAJPairMakeWorld hatc (iaAJPairMakeWorld htrmd (iaAJPairMakeWorld hac (iaAJPairMakeWorld hi hout))))

theorem iaAJMacInFields : ∀ c rs s r m, (m = "CopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_CopyIAD_C8 ∨ m = "NoCopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8) → iaAJStepIn c rs r s → iaAJWorldKnown c rs (iaMsgV s "CID") ∧ iaAJWorldKnown c rs (iaMsgV s "ATC") ∧ iaAJWorldKnown c rs (iaMsgV s "TRMD") := by
  intro c rs s r m hm hin
  have hp : iaAJCardGenIn Term.var ∈ r.prems := by rcases hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide +kernel
  let f := fun m : String => iaPhaseFact "Card_Ready_For_Cryptogram_C8" (iaFreshV Term.var "PAN") (iaMsgV Term.var "ATC") (iaMsgV Term.var "SKc") (iaMsgV Term.var "SKi") [iaMsgV Term.var "TRRE",iaMsgV Term.var "DRRE"]
  have hp' : f m ∈ r.prems := by rcases hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide +kernel
  have hIn := iaAJArgSafe hin hp (show 0 ∈ iaAJIndices "In" from by decide) (show (Fact.subst s (iaAJCardGenIn Term.var)).args[0]? = some (exB (exP "GENERATE_AC") (exB (iaMsgV s "CID") (iaCardX s))) from rfl)
  have ha := iaAJArgSafe hin hp' (show 1 ∈ iaAJIndices "Card_Ready_For_Cryptogram_C8" from by decide) (show (Fact.subst s (f m)).args[1]? = some (iaMsgV s "ATC") from rfl)
  let hPair := fun {x y : Term} => (iaAJPairKnown (c:=c) (x:=x) (y:=y) (iaAJWorldValid c rs)).mp
  obtain ⟨hcid,hX⟩ := hPair (hPair hIn).2
  exact ⟨hcid,ha,(hPair (hPair (hPair (hPair (hPair (hPair (hPair (hPair hX).2).2).2).2).2).2).2).2⟩

theorem iaAJEvalBit : ∀ (c : Const → iaVal) {x y}, EqE thy.equations thy.sig x y → (iaAugEv c x).1.2 = (iaAugEv c y).1.2 := by
  intro c x y h
  exact congrArg (fun v : iaAug => v.1.2) (iaAJTermEq c h)

theorem iaAJNonCompSetup : ∀ {n : Nat} {tr : Trace n} {F pre ns rs a}, iaRecordedRun F pre ns rs → iaAJWorkLicense tr rs a rule_Create_CA ∧ iaAJWorkLicense tr rs a rule_Create_Issuer ∧ iaAJWorkLicense tr rs a rule_Set_Records_C8 ∧ iaAJWorkLicense tr rs a rule_Terminal_Sends_GPO_C8 ∧ iaAJWorkLicense tr rs a rule_Create_Card_C8 := by
  intro n tr F pre ns rs a hr
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro S U pp nn ls ρ s hp hl hat hst he hs hin
  · intro f hf i hi t ht
    simp only [rule_Create_CA,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · cases (show i ∈ ([] : List Nat) from hi)
    · cases (show i ∈ ([] : List Nat) from hi)
    · have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
      subst i; cases ht
      exact iaAJToWorld ((iaAJKnownConstruction _ rs).2.1 _).1
  · have hrow : iaAJRow rs rule_Create_Issuer s := ⟨ρ,hl.sublist.subset (by simp),he⟩
    let c := iaAJConst rs a
    have hc : iaAJWorldKnown c rs (iaAJCertOut s) := iaAJToWorld (iaAJSignIssKnown (fun _ => iaAJZeroKnown rfl) hs hrow)
    have hk : iaAJWorldKnown c rs (exPk (iaFreshV s "privkIssuer")) := iaAJToWorld ((iaAJKnownConstruction c rs).2.1 _).1
    exact (iaAJKeyOutputSteps c rs s (iaAJToWorld ((iaAJKnownConstruction c rs).2.1 _).1) hk hc).2
  · have hrow : iaAJRow rs rule_Set_Records_C8 s := ⟨ρ,hl.sublist.subset (by simp),he⟩
    have hC := iaAJUseFromRow (k:=2) hr (by decide) hs hrow
    have hd := (iaAJCredTags (s:=a) (k:=2) hr (by decide) (iaAJFrShape s ⟨"dC",.fresh⟩ hs rfl) hC).1
    have hprem := iaAJPremiseOfStep hst he (f:=iaAJSetRecordsPrem Term.var) (by decide +kernel)
    obtain ⟨hprot,hun⟩ := iaAJProtectedBase (a:=a) hr hp hs hrow hprem
    exact (iaAJAdministrativeOutput _ rs s).2.1 (iaAJExpPublic hd) (iaAJToWorld hprot) hun
  · have hrow : iaAJRow rs rule_Terminal_Sends_GPO_C8 s := ⟨ρ,hl.sublist.subset (by simp),he⟩
    have hC := iaAJUseFromRow (k:=3) hr (by decide) hs hrow
    have hd := iaAJRecordKeyTags (a:=a) hr (by decide : 3 ∈ ([0,1,2,3] : List Nat)) (iaAJFrShape s ⟨"dT",.fresh⟩ hs rfl) hC
    exact (iaAJAdministrativeOutput _ rs s).2.2 (iaAJPairMakeWorld (iaAJZeroKnown rfl) (iaAJDHPublic hd))
  · let f := exIn (exB (iaMsgV Term.var "Data1") (iaMsgV Term.var "Data2"))
    have h := iaAJArgSafe hin (show f ∈ rule_Create_Card_C8.prems from by decide +kernel) (show 0 ∈ iaAJIndices "In" from by decide) (show (f.subst s).args[0]? = some (exB (iaMsgV s "Data1") (iaMsgV s "Data2")) from rfl)
    exact (iaAJAdministrativeOutput _ rs s).1 h

theorem iaAJTerminalACClosed : ∀ (rs : List Rule) (a s : Subst), s.valuation thy.sig → iaAJStepIn (iaAJConst rs a) rs rule_Terminal_Sends_GenerateAC_C8 s → iaAJStepOut (iaAJConst rs a) rs rule_Terminal_Sends_GenerateAC_C8 s := by
  intro rs a s hs hin
  let c := iaAJConst rs a
  let ip := exIn (exB (iaMsgV Term.var "acType") (iaMsgV Term.var "CVM"))
  have hI := iaAJArgSafe hin (show ip ∈ rule_Terminal_Sends_GenerateAC_C8.prems from by decide +kernel) (show 0 ∈ iaAJIndices "In" from by decide) (show (ip.subst s).args[0]? = some (exB (iaMsgV s "acType") (iaMsgV s "CVM")) from rfl)
  obtain ⟨hac,hcv⟩ := (iaAJPairKnown (iaAJWorldValid c rs)).mp hI
  have hUN := iaAJArgSafe hin (show iaReadyCrypt Term.var ∈ rule_Terminal_Sends_GenerateAC_C8.prems from by decide +kernel) (show 6 ∈ iaAJIndices "Terminal_Ready_For_Cryptogram_C8" from by decide) (show ((iaReadyCrypt Term.var).subst s).args[6]? = some (iaMsgV s "UN") from rfl)
  have hpub : ∀ p, iaAJWorldKnown c rs (exP p) := fun _ => iaAJZeroKnown rfl
  have hAmount : iaAJWorldKnown c rs (iaPubV s "amount") := iaAJPubWorld hs rfl
  have hX : iaAJWorldKnown c rs (iaXSameCVM s) := by
    change iaAJWorldKnown c rs (exB (iaPubV s "amount") (exB (exP "Switzerland") (exB (exP "TVR") (exB (exP "CHF") (exB (exP "YYMMDD") (exB (exP "Purchase") (exB (iaMsgV s "UN") (exB (iaMsgV s "CVM") (iaMsgV s "CVM")))))))))
    exact iaAJPairMakeWorld hAmount (iaAJPairMakeWorld (hpub "Switzerland") (iaAJPairMakeWorld (hpub "TVR") (iaAJPairMakeWorld (hpub "CHF") (iaAJPairMakeWorld (hpub "YYMMDD") (iaAJPairMakeWorld (hpub "Purchase") (iaAJPairMakeWorld hUN (iaAJPairMakeWorld hcv hcv)))))))
  intro f hf i hi t ht
  simp only [rule_Terminal_Sends_GenerateAC_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl
  · have h : i = 0 := by simpa [iaAJIndices,iaNetNames,Fact.subst] using hi
    subst i; cases ht
    exact iaAJPairMakeWorld (hpub "GENERATE_AC") (iaAJPairMakeWorld hac hX)
  · cases (show i ∈ ([] : List Nat) from hi)

theorem iaAJGpoLicensed : ∀ {n : Nat} {tr : Trace n} {F pre ns rs a}, iaRecordedRun F pre ns rs → iaAJWorkLicense tr rs a rule_Card_Responds_To_GPO_C8 := by
  intro n tr F pre ns rs a hfull S U pp nn ls ρ s hp hl hat hst he hs hin
  let c := iaAJConst rs a
  have hrz := iaAJAnyStepFreshZero (a:=a) hfull hp hl hst he hs rfl (show frFact (iaFreshV Term.var "r") ∈ rule_Card_Responds_To_GPO_C8.prems from by decide +kernel) (by decide)
  let f := iaAJCredFact 2 (iaFreshV Term.var "PAN") (iaMsgV Term.var "dC")
  obtain ⟨P,pP,nP,lP,b,hP,hb,hpan,hdc,huse,_⟩ := iaAJUseLookup (k:=2) hp (by decide) (iaAJPremiseOfStep hst he (f:=f) (by decide +kernel))
  have hz : (iaAugEv c (iaMsgV s "dC")).1.2.testBit 1 = false := by
    have h := (iaAJCredTags (s:=a) (k:=2) hfull (by decide) (iaAJFrShape b ⟨"dC",.fresh⟩ hb rfl) huse).1
    exact (congrArg (fun n : Nat => n.testBit 1) (iaAJEvalBit c hdc)).trans h
  let fA : Fact := ⟨⟨"AIP",true,2⟩,[iaFreshV Term.var "PAN",iaMsgV Term.var "AIP"]⟩
  let fT : Fact := ⟨⟨"ATC",true,1⟩,[iaMsgV Term.var "ATC"]⟩
  have hA := iaAJArgSafe hin (show fA ∈ rule_Card_Responds_To_GPO_C8.prems from by decide +kernel) (show 1 ∈ iaAJIndices "AIP" from by decide) (show (fA.subst s).args[1]? = some (iaMsgV s "AIP") from rfl)
  have hT := iaAJArgSafe hin (show fT ∈ rule_Card_Responds_To_GPO_C8.prems from by decide +kernel) (show 0 ∈ iaAJIndices "ATC" from by decide) (show (fT.subst s).args[0]? = some (iaMsgV s "ATC") from rfl)
  exact (iaAJGpoAndRecordOutput c rs s).1 hT (iaAJGPOConstruct hrz hz hA)

theorem iaAJRrpLicensed : ∀ {n : Nat} {tr : Trace n} {F pre ns rs a}, iaRecordedRun F pre ns rs → iaAJWorkLicense tr rs a rule_Generate_ATC ∧ iaAJWorkLicense tr rs a rule_Terminal_Sends_RRP_C8 ∧ iaAJWorkLicense tr rs a rule_Card_Responds_To_RRP_C8 := by
  intro n tr F pre ns rs a hr
  refine ⟨?_,?_,?_⟩ <;> intro S U pp nn ls ρ s hp hl hat hst he hs hin
  · apply (iaAJATCRRPSimple _ rs s).1
    exact iaAJZeroKnown (iaAJAnyStepFreshZero hr hp hl hst he hs rfl (show frFact (iaFreshV Term.var "ATC") ∈ rule_Generate_ATC.prems from by decide) (by decide))
  · apply (iaAJATCRRPSimple _ rs s).2.2
    · exact iaAJZeroKnown (iaAJAnyStepFreshZero hr hp hl hst he hs rfl (show frFact (iaFreshV Term.var "UN") ∈ rule_Terminal_Sends_RRP_C8.prems from by decide) (by decide))
    · intro p; exact iaAJZeroKnown rfl
  · apply (iaAJATCRRPSimple _ rs s).2.1
    · exact iaAJZeroKnown (iaAJAnyStepFreshZero hr hp hl hst he hs rfl (show frFact (iaFreshV Term.var "DRRE") ∈ rule_Card_Responds_To_RRP_C8.prems from by decide) (by decide))
    · let f := iaPhaseFact "Card_Responded_To_GPO_C8" (iaFreshV Term.var "PAN") (iaMsgV Term.var "ATC") (iaMsgV Term.var "SKc") (iaMsgV Term.var "SKi") []
      exact iaAJArgSafe hin (show f ∈ rule_Card_Responds_To_RRP_C8.prems from by decide +kernel) (show 1 ∈ iaAJIndices "Card_Responded_To_GPO_C8" from by decide) (show (f.subst s).args[1]? = some (iaMsgV s "ATC") from rfl)
    · intro p; exact iaAJZeroKnown rfl

theorem iaAJCompLicensed : ∀ {n : Nat} {tr : Trace n} {F pre ns rs a}, iaRecordedRun F pre ns rs → iaAJNoComp tr a → iaAJWorkLicense tr rs a rule_Compromise_CA ∧ iaAJWorkLicense tr rs a rule_Compromise_Issuer ∧ iaAJWorkLicense tr rs a rule_Compromise_Issuer_Card_ShK ∧ iaAJWorkLicense tr rs a rule_Compromise_Card_ECC ∧ iaAJWorkLicense tr rs a rule_Compromise_Terminal_ECC := by
  intro n tr F pre ns rs a hr hno
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro S U pp nn ls ρ s hp hl hat hst he hs hin
  · apply (iaAJCompOutput _ _ s).1
    apply iaAJCmpProtected (k:=0) (id:=iaPubV s "CA") hr hp hno (by decide) (by decide) hat he
    · exact ⟨iaUnary "Compromise" (iaPubV Term.var "CA"),by decide,rfl⟩
    · exact iaAJPremiseOfStep hst he (f:=iaAJCredFact 0 (iaPubV Term.var "CA") (iaFreshV Term.var "privkCA")) (by decide)
  · apply (iaAJCompOutput _ _ s).2.1
    apply iaAJPairMakeWorld (iaAJPubWorld hs rfl)
    apply iaAJCmpProtected (k:=1) (id:=iaPubV s "Issuer") hr hp hno (by decide) (by decide) hat he
    · exact ⟨iaUnary "Compromise" (iaPubV Term.var "Issuer"),by decide,rfl⟩
    · exact iaAJPremiseOfStep hst he (f:=iaAJCredFact 1 (iaPubV Term.var "Issuer") (iaFreshV Term.var "privkIssuer")) (by decide)
  · apply (iaAJCompOutput _ _ s).2.2.1
    let f := (⟨⟨"Shk",true,2⟩,[iaFreshV Term.var "PAN",iaFreshV Term.var "MK"]⟩ : Fact)
    obtain ⟨u,hum,hu⟩ := iaAJPremiseOfStep hst he (f:=f) (by decide)
    obtain ⟨Q,pQ,nQ,lQ,_,_,ρ',r,s',hQ,_,hρ',hR,hs',he',⟨g,hg,hgE⟩,_,_,_⟩ := iaAJLookup hp ⟨u,hum,hu⟩
    have hn : g.symbol.name = "Shk" := (congrArg FactSymbol.name hgE.1).symm
    obtain ⟨rfl,rfl⟩ := iaShkProducer hR g hg hn
    have hx : EqE thy.equations thy.sig (iaFreshV s "MK") (iaFreshV s' "MK") := iaFactArgEq hgE (i:=1) rfl rfl
    exact iaAJEvalEqTransfer hx.symm (iaAJZeroKnown (iaAJUnmarkedZero hr hρ' he' (show frFact (iaFreshV Term.var "MK") ∈ rule_Create_Card_C8.prems from by decide +kernel) hs' rfl (iaAJRuleNamesFresh _ (by simp))))
  · apply (iaAJCompOutput _ _ s).2.2.2.1
    apply iaAJPairMakeWorld
    · let f := iaAJCredFact 2 (iaFreshV Term.var "PAN") (iaFreshV Term.var "dC")
      have hprem := iaAJPremiseOfStep hst he (f:=f) (by decide)
      obtain ⟨Q,pQ,nQ,lQ,s',hQ,hs',hpan,_,_,hpr⟩ := iaAJUseLookup (k:=2) hp (by decide) hprem
      have hn : "Set_Records_C8" ∈ ["CertCA","CertIssuer","Set_Records_C8"] := by decide
      obtain ⟨P,pP,nP,lP,ρ',b,hP,hρ',hb,he',⟨g,hg,hE⟩,_,_⟩ := iaAJCertLookup hQ (f := iaAJSetRecordsPrem s') hn (hpr (iaAJSetRecordsPrem Term.var) (by decide +kernel))
      change g ∈ rule_Create_Card_C8.concs at hg
      change ρ'.EqE thy.equations thy.sig (rule_Create_Card_C8.subst b) at he'
      simp only [rule_Create_Card_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (have hn := congrArg FactSymbol.name hE.1; simp [iaAJSetRecordsPrem] at hn; done)
      have hx : EqE thy.equations thy.sig (iaFreshV s' "PAN") (iaFreshV b "PAN") := iaFactArgEq hE (i:=0) rfl rfl
      exact iaAJEvalEqTransfer (hpan.trans hx).symm (iaAJZeroKnown (iaAJUnmarkedZero hr hρ' he' (show frFact (iaFreshV Term.var "PAN") ∈ rule_Create_Card_C8.prems from by decide +kernel) hb rfl (iaAJRuleNamesFresh _ (by simp))))
    · apply iaAJCmpProtected (k:=2) (id:=iaFreshV s "PAN") hr hp hno (by decide) (by decide) hat he
      · exact ⟨iaUnary "Compromise" (iaFreshV Term.var "PAN"),by decide,rfl⟩
      · exact iaAJPremiseOfStep hst he (f:=iaAJCredFact 2 (iaFreshV Term.var "PAN") (iaFreshV Term.var "dC")) (by decide)
  · apply (iaAJCompOutput _ _ s).2.2.2.2
    apply iaAJCmpProtected (k:=3) (id:=iaPubV s "Terminal") hr hp hno (by decide) (by decide) hat he
    · exact ⟨iaUnary "Compromise" (iaPubV Term.var "Terminal"),by decide,rfl⟩
    · exact iaAJPremiseOfStep hst he (f:=iaAJCredFact 3 (iaPubV Term.var "Terminal") (iaFreshV Term.var "dT")) (by decide)

def iaAJCardBeforeRecord (s : Subst) : Fact := iaPhaseFact "Card_Responded_To_ERRD_C8" (iaFreshV s "PAN") (iaMsgV s "ATC") (iaMsgV s "SKc") (iaMsgV s "SKi") [iaMsgV s "TRRE",iaMsgV s "DRRE"]
def iaAJUnprotectedFact (s : Subst) : Fact := ⟨⟨"Unprotected_Records",true,2⟩,[iaFreshV s "PAN",iaMsgV s "unprotectedRecords"]⟩
def iaAJLocalReadPrem (s : Subst) (mode : String) : Fact := if mode = "LocalAuth" then iaReadRecordTerm s else iaTermStageFact "Terminal_Sent_ReadRecord_C8" [iaPubV s "Terminal",iaRecAIP s "NoLocalAuth",iaMsgV s "blindedQC",iaMsgV s "dT",iaMsgV s "r",iaMsgV s "SKc",iaMsgV s "SKi",iaMsgV s "UN",iaMsgV s "DRRE"]

theorem iaAJGPOReceiveEmpty : iaAJNoSelected rule_Terminal_Receives_GPO_Respondse_C8 := by
  decide +kernel

theorem iaAJMacLicensed : ∀ {n : Nat} {tr : Trace n} {rs a}, iaAJWorkLicense tr rs a rule_Terminal_Sends_GenerateAC_C8 ∧ iaAJWorkLicense tr rs a rule_Card_Responds_To_GenerateAC_CopyIAD_C8 ∧ iaAJWorkLicense tr rs a rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8 := by
  intro n tr rs a
  constructor
  · intro S U pp nn ls ρ s hp hl hat hst he hs hin
    exact iaAJTerminalACClosed rs a s hs hin
  · have h : ∀ (r : Rule) (m : String), (m = "CopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_CopyIAD_C8 ∨ m = "NoCopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8) → iaAJWorkLicense tr rs a r := by
      intro r m hm S U pp nn ls ρ s hp hl hat hst he hs hin
      obtain ⟨hcid,ha,ht⟩ := iaAJMacInFields (iaAJConst rs a) rs s r m hm hin
      exact iaAJMacOutClosed _ rs r s m hm hs ⟨ρ,hl.sublist.subset (by simp),he⟩ (iaAJZeroKnown rfl) hcid ha ht
    exact ⟨h _ _ (.inl ⟨rfl,rfl⟩),h _ _ (.inr ⟨rfl,rfl⟩)⟩

theorem iaAJRecordLicensed : ∀ {n : Nat} {tr : Trace n} {F pre ns rs a}, iaRecordedRun F pre ns rs → iaAJWorkLicense tr rs a rule_Card_Responds_To_ReadRecord_C8 ∧ iaAJWorkLicense tr rs a rule_Terminal_Sends_ReadRecord_C8 ∧ iaAJWorkLicense tr rs a rule_Terminal_Receives_Records_LocalAuth_C8 ∧ iaAJWorkLicense tr rs a rule_Terminal_Receives_Records_NoLocalAuth_C8 := by
  intro n tr F pre ns rs a hr
  refine ⟨?_,?_,?_,?_⟩ <;> intro S U pp nn ls ρ s hp hl hat hst he hs hin
  · let c := iaAJConst rs a
    apply (iaAJGpoAndRecordOutput c rs s).2.1
    · exact iaAJArgSafe hin (show iaAJCardBeforeRecord Term.var ∈ rule_Card_Responds_To_ReadRecord_C8.prems from by decide +kernel) (show 1 ∈ iaAJIndices "Card_Responded_To_ERRD_C8" from by decide) (show ((iaAJCardBeforeRecord Term.var).subst s).args[1]? = some (iaMsgV s "ATC") from rfl)
    · apply iaAJPairMakeWorld
      · have h := iaAJPremiseOfStep hst he (f:=iaAJProtectedFact (iaFreshV Term.var "PAN") (iaMsgV Term.var "protectedRecords")) (by decide +kernel)
        exact (iaAJKnownConstruction c rs).2.2 _ _ (iaAJProtectedDecode hr hp h)
      · exact iaAJArgSafe hin (show iaAJUnprotectedFact Term.var ∈ rule_Card_Responds_To_ReadRecord_C8.prems from by decide +kernel) (show 1 ∈ iaAJIndices "Unprotected_Records" from by decide) (show ((iaAJUnprotectedFact Term.var).subst s).args[1]? = some (iaMsgV s "unprotectedRecords") from rfl)
  · apply (iaAJGpoAndRecordOutput _ rs s).2.2.1
    · exact iaAJArgSafe hin (show iaTerminalErrd Term.var ∈ rule_Terminal_Sends_ReadRecord_C8.prems from by decide +kernel) (show 7 ∈ iaAJIndices "Terminal_Sent_ERRD_C8" from by decide) (show ((iaTerminalErrd Term.var).subst s).args[7]? = some (iaMsgV s "UN") from rfl)
    · exact iaAJPairMakeWorld (iaAJZeroKnown rfl) (iaAJZeroKnown rfl)
  · apply ((iaAJGpoAndRecordOutput _ rs s).2.2.2 _).1
    exact iaAJArgSafe hin (show iaAJLocalReadPrem Term.var "LocalAuth" ∈ rule_Terminal_Receives_Records_LocalAuth_C8.prems from by decide +kernel) (show 7 ∈ iaAJIndices "Terminal_Sent_ReadRecord_C8" from by decide) (show ((iaAJLocalReadPrem Term.var "LocalAuth").subst s).args[7]? = some (iaMsgV s "UN") from rfl)
  · apply ((iaAJGpoAndRecordOutput _ rs s).2.2.2 _).2
    exact iaAJArgSafe hin (show iaAJLocalReadPrem Term.var "NoLocalAuth" ∈ rule_Terminal_Receives_Records_NoLocalAuth_C8.prems from by decide +kernel) (show 7 ∈ iaAJIndices "Terminal_Sent_ReadRecord_C8" from by decide) (show ((iaAJLocalReadPrem Term.var "NoLocalAuth").subst s).args[7]? = some (iaMsgV s "UN") from rfl)

theorem iaAJWorldLicense : ∀ {n : Nat} {tr : Trace n} {F pre ns rs a}, iaRecordedRun F pre ns rs → iaAJNoComp tr a → iaAJStepLicense tr rs (iaAJConst rs a) (iaAJWorldSeed (iaAJConst rs a) rs) := by
  intro n tr F pre ns rs a hr hno
  obtain ⟨hc0,hc1,hc2,hc3,hc4⟩ := iaAJCompLicensed hr hno
  obtain ⟨hs0,hs1,hs2,hs3,hs4⟩ := iaAJNonCompSetup (tr:=tr) (a:=a) hr
  obtain ⟨ht0,ht1,ht2⟩ := iaAJRrpLicensed (tr:=tr) (a:=a) hr
  obtain ⟨hl0,hl1,hl2,hl3⟩ := iaAJRecordLicensed (tr:=tr) (a:=a) hr
  obtain ⟨hm0,hm1,hm2⟩ := iaAJMacLicensed (tr:=tr) (rs:=rs) (a:=a)
  have hg : iaAJWorkLicense tr rs a rule_Card_Responds_To_GPO_C8 := iaAJGpoLicensed hr
  apply iaAJLicensedReduction hr
  intro S U pp nn ls ρ r s hp hl hat hst hR he hs hin
  simp only [iaAJWorkRules,List.mem_cons,List.not_mem_nil,or_false] at hR
  rcases hR with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ht0 hp hl hat hst he hs hin
  · exact hs0 hp hl hat hst he hs hin
  · exact hs1 hp hl hat hst he hs hin
  · exact hc0 hp hl hat hst he hs hin
  · exact hc1 hp hl hat hst he hs hin
  · exact hc2 hp hl hat hst he hs hin
  · exact hc3 hp hl hat hst he hs hin
  · exact hc4 hp hl hat hst he hs hin
  · exact hs4 hp hl hat hst he hs hin
  · exact hs2 hp hl hat hst he hs hin
  · exact hs3 hp hl hat hst he hs hin
  · exact hg hp hl hat hst he hs hin
  · exact ht1 hp hl hat hst he hs hin
  · exact ht2 hp hl hat hst he hs hin
  · exact hl1 hp hl hat hst he hs hin
  · exact hl0 hp hl hat hst he hs hin
  · exact hl2 hp hl hat hst he hs hin
  · exact hl3 hp hl hat hst he hs hin
  · exact hm0 hp hl hat hst he hs hin
  · exact hm1 hp hl hat hst he hs hin
  · exact hm2 hp hl hat hst he hs hin

theorem iaAJAllSessionsTagged : iaAJTaggedWitness := by
    unfold iaAJTaggedWitness
    intro n tr q t S pre ns rs had hacc hnc htr hrun
    obtain ⟨P,pP,nP,lP,s,a,cid,hP,hs,ht,hsrc,ha,hal,hk,hr⟩ := iaAJAcceptAC htr hrun hacc
    obtain ⟨htm,hi,hca,he⟩ := iaAcceptTransportFields hs ha hal
    obtain ⟨hpan,hAIP,_,_,_⟩ := iaTerminalNoCopyReadyFields hs ha he
    have hno : iaAJNoComp tr s := iaNoCompOnHonestID hs hsrc hnc
    have hworld : iaAJStepLicense tr rs (iaAJConst rs s) (iaAJWorldSeed (iaAJConst rs s) rs) := iaAJWorldLicense hrun hno
    obtain ⟨Q,pQ,nQ,lQ,r,hQ,hrv,hTm,hIss,hCA,hPan,hKey,hRead,hCert,hRec,hSig2,hSig4⟩ := iaAJRecordData hP had ha hAIP.symm hr
    let c := iaAJConst rs s
    have hrec : iaAJWorldKnown c rs (iaAJRecInput r) := iaAJKnowState (iaAJRunLicensed hworld hQ) hRec
    obtain ⟨b,hb,hqc,hbtag⟩ := iaAJCardFromCerts hrun hQ hrv (hca.trans hCA) (hi.trans hIss) (hpan.trans hPan) hCert hrec hSig2 hSig4
    obtain ⟨R,pR,nR,lR,g,d,hR,hg,hd,hT,hHigh,hK,hBlind,hD,hRr,hGpo⟩ := iaAJTerminalGpoTaggedSource hQ hrv hRead
    have hdtag : (iaAugEv c (iaFreshV d "dT")).1.2 = 2 := by
      have ht' : iaPubV s "Terminal" = iaPubV d "Terminal" := htm.trans (hTm.trans hT)
      have hH : iaAJHigh rs s (iaFreshV d "dT") := by
        change iaAJCredUse rs 3 (iaPubV d "Terminal") (iaFreshV d "dT") at hHigh
        change iaAJCredUse rs 3 (iaPubV s "Terminal") (iaFreshV d "dT")
        rwa [ht']
      exact iaAJHighTag (iaAJFrShape d ⟨"dT",.fresh⟩ hd rfl) hH
    have hrSafe : iaAJWorldKnown c rs (iaMsgV g "r") := iaAJGpoSafeR (iaAJKnowState (iaAJRunLicensed hworld hR) hGpo)
    have hrSafe' : iaTagSafe (iaAugEv c (iaMsgV r "r")).1 := (iaAJEvalEqTransfer hRr.symm hrSafe).1
    have hbtag' : (iaAugEv c (iaFreshV b "dC")).1.2 = 1 := hbtag
    have htag : (iaAugEv c (iaTerminalDH g)).1.1.2.2.2 = true :=
      iaAJTagCompute c hqc hBlind hD (by rw [hbtag']; rfl) (by rw [hbtag']; rfl) (by rw [hdtag]; rfl) (by rw [hdtag]; rfl) hrSafe'
    exact ⟨a,iaTerminalDH g,c,ha,ht.trans he,hAIP.symm,hKey.trans hK,htag,iaAJKnowState (iaAJRunLicensed hworld hP) hk⟩

theorem iaAllSessionsAgreement : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr i (iaUnary "TerminalAccepts" t) → iaAt tr j (iaUnary "IssuerDeclines" t) → ∃ (A : Dom thy.sig .msg) (q : Rat), iaAt tr i (iaUnary "Honest" A.1) ∧ iaAt tr q (iaUnary "Compromise" A.1) := by
    classical
    intro n tr i j t htr had hi hj
    by_contra h
    have hn : ∀ (a : Dom thy.sig .msg) q, iaAt tr i (iaUnary "Honest" a.1) → ¬ iaAt tr q (iaUnary "Compromise" a.1) := fun a q ha hc => h ⟨a,q,ha,hc⟩
    obtain ⟨S,trl,ns,he,hr,hcases⟩ := iaDeclineKeyAndComparison htr hj
    rcases hcases with ⟨s,_,hs⟩ | ⟨d,hd,hShk,hD,hN⟩
    · exact iaAcceptCannotMatchCopy htr hi s hs
    · obtain ⟨rs,hrec⟩ := iaRecordRun hr
      obtain ⟨a,key,m,ha,htxn,hAIP',hkey,htag,hk⟩ := iaAJAllSessionsTagged had hi hn he hrec
      obtain ⟨c,hc,hKey,hAC,hATC,hX,hAIP⟩ := iaAJCryptogramFromTagged hrec ha hAIP' hkey htag hk
      obtain ⟨hp,ha',_,hx,htc,hac,_,_⟩ := iaTxnCongParts (iaNoCopyReadySorted a ha) (iaTxnSorted d hd).2 (htxn.symm.trans hD)
      let w : Var := ⟨"PAN", TSort.fresh⟩
      let c' : Subst := fun v => if v = w then a v else c v
      have hc' : c'.valuation thy.sig := by
        constructor
        · intro v; unfold c'; split <;> first | exact ha.1 v | exact hc.1 v
        · intro v; unfold c'; split <;> first | exact ha.2 v | exact hc.2 v
      have hKey' : iaBinaryE S "Shk" (c' ⟨"PAN",.fresh⟩) (c' ⟨"MK",.fresh⟩) := hKey
      have hmk := iaShkValuationsAgree hr hc' hd (show EqE thy.equations thy.sig (c' ⟨"PAN",.fresh⟩) (d ⟨"PAN",.fresh⟩) from hp) hKey' hShk
      have hMac := iaExpectedMacCong c d hc hd (EqE.of_eq hmk) (hATC.trans htc) (hX.trans hx) (hAIP.trans ha')
      exact iaMACEqualPrecludesDeclineComparison had hd (hMac.symm.trans (hAC.trans hac)) hN

def atTriple (n : String) (a b c : Term) : Fact := ⟨⟨n,false,3⟩,[a,b,c]⟩
def atTag (r : Term) (s : String) (t : Term) : Term := exB r (exB (exP s) t)
def atCardTxn (s : Subst) : Term := iaTxn (iaFreshV s "PAN") (iaCardAIP s "NoCopyIAD") (iaMsgV s "TRMD") (iaCardX s) (iaMsgV s "ATC") (iaCardAC s "NoCopyIAD" (exP "0000")) (exP "IAD") (exP "C8")
def atCardRunning (s : Subst) : Fact := atTriple "Running" (iaFreshV s "PAN") (exP "Terminal") (atTag (exP "Card") "Terminal" (atCardTxn s))
def atTerminalCommit (s : Subst) : Fact := atTriple "Commit" (exP "Terminal") (iaFreshV s "PAN") (atTag (exP "Card") "Terminal" (iaTerm s))
def atBankCommit (s : Subst) : Fact := atTriple "Commit" (iaPubV s "Terminal") (iaPubV s "Issuer") (atTag (exP "Issuer") "Terminal" (iaTerm s))
def atIssuerTxn (s : Subst) (cvm x : Term) : Term := iaTxn (iaFreshV s "PAN") (iaMsgV s "AIP") cvm x (iaMsgV s "ATC") (iaMsgV s "AC") (iaMsgV s "IAD_terminal") (iaMsgV s "AID")
def atIssuerCommitTxn (s : Subst) : Term := iaTxn (iaFreshV s "PAN") exAIP (iaMsgV s "CVM") (iaCardX (fun v => if v = ⟨"currecy",.msg⟩ then iaMsgV s "currency" else if v = ⟨"TRRE",.msg⟩ then iaMsgV s "UN" else s v)) (iaMsgV s "ATC") (iaMsgV s "AC") (iaMsgV s "IAD_terminal") (iaMsgV s "AID")

theorem atPairGood : ∀ {a b : Term}, iaGoodMsg a → iaGoodMsg b → iaGoodMsg (exB a b) := by
  intro a b ha hb
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · simp [exB, msPair,ha.1.2,hb.1.2]
  · have h : (⟨"pair",2⟩ : FunctionSymbol) ∈ thy.sig.symbols := by simp [thy]
    simp [exB, msPair, Term.wellSorted, h,ha.1.1,hb.1.1,ha.2,hb.2]

theorem atPairTyped : ∀ {a b c d : Term}, iaTypedEq a c → iaTypedEq b d → iaTypedEq (exB a b) (exB c d) := by
  intro a b c d h k
  have ha := atPairGood h.1 k.1
  have hb := atPairGood h.2.1 k.2.1
  exact ⟨ha,hb,EqE.app ⟨"pair",2⟩ (.cons h.2.2 (.cons k.2.2 .nil)) ha.2 hb.2⟩

def atIssuerCommitsCard (s : Subst) : Fact := atTriple "Commit" (iaPubV s "Issuer") (iaFreshV s "PAN") (atTag (exP "Card") "Issuer" (atIssuerCommitTxn s))
def atIssuerCommitsTerminal (s : Subst) : Fact := atTriple "Commit" (iaPubV s "Issuer") (iaPubV s "Terminal") (atTag (exP "Terminal") "Issuer" (atIssuerCommitTxn s))
def atCommitRuleCheck (r : Rule) : Prop := ∀ g ∈ r.acts, g.symbol.name = "Commit" →
  ((r = rule_Terminal_Commits_TC_C8 ∨ r = rule_Terminal_Commits_ARQC_C8) ∧ g = atTerminalCommit Term.var) ∨
  (r = rule_Terminal_Commits_ARQC_C8 ∧ g = atBankCommit Term.var) ∨
  (r = rule_Issuer_Commits ∧ (g = atIssuerCommitsCard Term.var ∨ g = atIssuerCommitsTerminal Term.var))
instance (r : Rule) : Decidable (atCommitRuleCheck r) := by unfold atCommitRuleCheck; infer_instance

theorem atPublicGood : ∀ s : String, iaGoodMsg (exP s) := by
  intro s; exact ⟨⟨rfl,rfl⟩,by simp [exP]⟩

theorem atRecordedAction : ∀ {S pre ns rs}, iaRecordedRun S pre ns rs → ∀ {r ρ : Rule} {s : Subst} {f : Fact}, ρ ∈ rs → ρ.EqE thy.equations thy.sig (r.subst s) → f ∈ r.acts → ∃ i, iaAtList pre i (f.subst s) := by
  intro S pre ns rs hr
  induction hr with
  | nil => simp
  | @step S U pre ns rs ρ a hr hs ha hnf ih | @fresh S U pre ns rs ρ a x hr hs ha _ _ ih =>
    intro r τ s f hm he hf
    rw [List.mem_append,List.mem_singleton] at hm
    rcases hm with hm | rfl
    · obtain ⟨i,b,hb,g,hg,hfg⟩ := ih hm he hf
      exact ⟨i,b,(List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1).trans hb,g,hg,hfg⟩
    · have he' := he.2.2.1
      rw [ha] at he'
      exact ⟨pre.length,iaActRowToListAt (post := []) he' hf⟩

theorem atOuterTxnTransfer : ∀ {s a : Subst} {m : String}, (m = "CopyIAD" ∨ m = "NoCopyIAD") → iaTypedEq (iaCardOuter s m) (iaTerminalOuter a) → EqE thy.equations thy.sig (iaAIP a) exAIP → m = "NoCopyIAD" ∧ iaTypedEq (atCardTxn s) (iaNoCopyReadyTxn a) := by
  intro s a m ma h hmode
  obtain ⟨_,_,_,_,hA⟩ := iaOuterTransfer h
  have hm : m = "NoCopyIAD" := by
    rcases ma with rfl | rfl
    · exact (iaAJNoCopyMode (hA.trans hmode)).elim
    · rfl
  subst m
  refine ⟨rfl,?_⟩
  have h0 := (iaPeelMac h).2
  have h1 := (iaPeelPair h0).2
  obtain ⟨hAC,hInner⟩ := iaPeelPair h1
  have hI1 := (iaPeelMac hInner).2
  have hI2 := (iaPeelPair hI1).2
  obtain ⟨hX,hD⟩ := iaPeelPair hI2
  have hD1 := (iaPeelPair hD).2
  have hD2 := (iaPeelPair hD1).2
  have hD3 := (iaPeelPair hD2).2
  obtain ⟨hATC,hD4⟩ := iaPeelPair hD3
  obtain ⟨hCVM,hD5⟩ := iaPeelPair hD4
  obtain ⟨hIAD,hH⟩ := iaPeelPair hD5
  obtain ⟨hPAN,hF⟩ := iaPeelPair (iaPeelHash hH)
  have hAIP := (iaPeelPair hF).2
  have hC8 : iaTypedEq (exP "C8") (exP "C8") := ⟨atPublicGood _,atPublicGood _,.refl _⟩
  exact atPairTyped hPAN (atPairTyped hAIP (atPairTyped hCVM (atPairTyped hX (atPairTyped hATC (atPairTyped hAC (atPairTyped hIAD hC8))))))

theorem atCommitRuleProt : ∀ r ∈ thy.rules, atCommitRuleCheck r := by
  intro r hr
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  repeat' rcases hr with hr | hr
  all_goals decide +kernel

theorem atCommitRuleOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, atCommitRuleCheck r := by
  intro r hr
  rcases (Set.mem_union _ _ _).1 hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · exact atCommitRuleProt r hp
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · simp [atCommitRuleCheck,MD.fn]
  · rw [Set.mem_singleton_iff] at hf
    subst r
    decide +kernel

theorem atCardRunningFromAccept : ∀ {n : Nat} {tr : Trace n} {q : Rat} {s : Subst}, thy.Traces tr → thy.Admissible tr → iaAt tr q (iaUnary "TerminalAccepts" (iaTerm s)) → (∀ (u : Dom thy.sig .msg) j, iaAt tr q (iaUnary "Honest" u.1) → ¬ iaAt tr j (iaUnary "Compromise" u.1)) → s.valuation thy.sig → ∃ j, iaAt tr j (atTriple "Running" (iaFreshV s "PAN") (exP "Terminal") (atTag (exP "Card") "Terminal" (iaTerm s))) := by
  intro n tr q s htr had hacc hnc hs
  obtain ⟨S,pre,ns,hr,halign⟩ := (Theory.traces_iff_run _ _).mp htr
  obtain ⟨rs,hrec⟩ := iaRecordRun hr
  obtain ⟨a,d,c,ha,ht,hAIP,hkey,htag,hknown⟩ := iaAJAllSessionsTagged had hacc hnc halign hrec
  obtain ⟨b,m,r,hm,hb,⟨ρ,hρ,hrow⟩,he⟩ := iaAJMacSource hkey htag hknown
  have hm' : m = "CopyIAD" ∨ m = "NoCopyIAD" := hm.imp And.left And.left
  have hm'' : m ∈ ["CopyIAD","NoCopyIAD"] := by rcases hm' with rfl | rfl <;> simp
  have hw1 := iaAJOuterWS.2 b m hb hm''
  have hw2 := iaAJOuterWS.1 a ha
  obtain ⟨rfl,htxn⟩ := atOuterTxnTransfer hm' ⟨hw1,hw2,(iaAugFaithful c ⟨_,hw1⟩ ⟨_,hw2⟩).mp he⟩ hAIP
  have hr' : r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8 := by simpa using hm
  subst r
  obtain ⟨j,hact⟩ := atRecordedAction hrec hρ hrow (f := atCardRunning Term.var) (by decide +kernel)
  have hact' : iaAt tr ((j : Rat)+1) (atCardRunning b) := iaAtListToTrace halign hact
  have he' := ht.trans htxn.2.2.symm
  have hgood1 : iaGoodMsg (iaTerm s) := ⟨⟨rfl,Term.ground_subst hs.1 (iaTerm Term.var)⟩,(iaTxnSorted s hs).1⟩
  have hpan := (iaPeelPair (show iaTypedEq (iaTerm s) (atCardTxn b) from ⟨hgood1,htxn.1,he'⟩)).1
  have hCard : iaTypedEq (exP "Card") (exP "Card") := ⟨atPublicGood _,atPublicGood _,.refl _⟩
  have hTerminal : iaTypedEq (exP "Terminal") (exP "Terminal") := ⟨atPublicGood _,atPublicGood _,.refl _⟩
  have htag' := atPairTyped hCard (atPairTyped hTerminal ⟨hgood1,htxn.1,he'⟩)
  exact ⟨_,iaAtCong (g := atCardRunning b) ⟨rfl,.cons hpan.2.2 (.cons (.refl _) (.cons htag'.2.2 .nil))⟩ hact'⟩

def atArgPair (b : Bool) : Term → Option Term
  | .app f [x,y] => if f = ⟨"pair",2⟩ then some (if b then y else x) else none
  | _ => none
def atPath : List Bool → Term → Option Term
  | [], t => some t
  | b::bs,t => (atArgPair b t).bind (atPath bs)
def atSelect (f : Fact) (i : Nat) (bs : List Bool := []) : Option Term := f.args[i]?.bind (atPath bs)
def atWSFact (f : Fact) : Prop := ∀ t ∈ f.args, t.wellSorted thy.sig
def atEnvelope (nm : String) (a b ch tag msg : Term) : Fact := iaTermStageFact nm [a,b,exB ch tag,msg]
def atReq (s : Subst) : Fact := atEnvelope "Send" (iaPubV s "Terminal") (iaPubV s "Issuer") (iaFreshV s "channelID") (exP "1") (exB (iaMsgV s "transaction") (iaMsgV s "encPIN"))
def atResp (s : Subst) : Fact := atEnvelope "Send" (iaPubV s "Issuer") (iaPubV s "Terminal") (iaMsgV s "channelID") (exP "2") (exB (exP "ARC") (iaMsgV s "ARPC"))
def atARQCRecv (s : Subst) : Fact := atEnvelope "Recv" (iaPubV s "Issuer") (iaPubV s "Terminal") (iaFreshV s "channelID") (exP "2") (exB (exP "ARC") (iaMsgV s "ARPC"))
def atNetRename (s : String) (f : Fact) : Fact := ⟨{f.symbol with name := s},f.args⟩
def atBankProd (nm : String) : List Rule :=
  if nm = "Recv" then [rule_Terminal_Issuer_Network]
  else if nm = "Send" then [rule_Terminal_Sends_Transaction_to_Issuer_C8,rule_Issuer_Commits]
  else if nm = "Issuer_Commits" then [rule_Issuer_Processes_CVM_NotOnlinePIN,rule_Issuer_Processes_CVM_OnlinePIN]
  else if nm = "Issuer_Checked_AC" then [rule_Issuer_Receives_CopyIAD_AC,rule_Issuer_Receives_NoCopyIAD_AC]
  else if nm = "Terminal_Sent_Transaction_to_Issuer_C8" then [rule_Terminal_Sends_Transaction_to_Issuer_C8]
  else if nm = "Terminal_Processed_CVM_C8" then [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8]
  else if nm = "Terminal_Ready_For_CVM_C8" then [rule_Terminal_Receives_AC_CopyIAD_C8,rule_Terminal_Receives_AC_NoCopyIAD_C8] else []
def atBankNames : List String := ["Recv","Send","Issuer_Commits","Issuer_Checked_AC","Terminal_Sent_Transaction_to_Issuer_C8","Terminal_Processed_CVM_C8","Terminal_Ready_For_CVM_C8"]
def atBankCert (r : Rule) : Prop := ∀ g ∈ r.concs, ∀ nm ∈ atBankNames, g.symbol.name = nm → r ∈ atBankProd nm
instance (r : Rule) : Decidable (atBankCert r) := by unfold atBankCert; infer_instance

theorem atBankProt : ∀ r ∈ thy.rules, atBankCert r := by
  intro r hr
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  repeat' rcases hr with hr | hr
  all_goals decide +kernel

def atIssuerRun (s : Subst) (cvm : Term) : Fact := atTriple "Running" (iaPubV s "Issuer") (iaPubV s "Terminal") (atTag (exP "Issuer") "Terminal" (atIssuerTxn s cvm (iaMsgV s "X")))
def atBankReturnData (s : Subst) (cvm : Term) : Fact := iaTermStageFact "Issuer_Commits" [iaPubV s "Issuer",iaPubV s "Terminal",atIssuerTxn s cvm (iaMsgV s "X"),iaMsgV s "channelID",iaMsgV s "ARPC"]
def atBankCheckedData (s : Subst) (cvm enc : Term) : Fact := iaTermStageFact "Issuer_Checked_AC" [iaPubV s "Issuer",iaPubV s "Terminal",atIssuerTxn s cvm (iaMsgV s "X"),enc,iaMsgV s "channelID",iaMsgV s "ARPC"]

theorem atBankOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, atBankCert r := by
  intro r hr
  rcases (Set.mem_union _ _ _).1 hr with hp | hf
  · rcases Theory.mem_allRules.mp hp with hp | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · exact atBankProt r hp
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro g hg nm hn he
      simp [MD.fn] at hg
      subst g
      simp [atBankNames] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kFact] at he
  · rw [Set.mem_singleton_iff] at hf
    subst r
    decide +kernel

theorem atPathEq : ∀ bs {t u a b : Term}, t.wellSorted thy.sig → u.wellSorted thy.sig → EqE thy.equations thy.sig t u → atPath bs t = some a → atPath bs u = some b → EqE thy.equations thy.sig a b := by
  intro bs
  induction bs with
  | nil =>
    intro t u a b ht hu he ha hb
    simp [atPath] at ha hb
    subst a; subst b; exact he
  | cons k bs ih =>
    intro t u a b ht hu he ha hb
    have pairShape : ∀ {v : Term}, atPath (k::bs) v ≠ none → ∃ x y, v = exB x y := by
      intro v h
      cases v with
      | const c => exact (h rfl).elim
      | var v => exact (h rfl).elim
      | app f xs =>
        rcases xs with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
        · exact (h rfl).elim
        · exact (h rfl).elim
        · by_cases e : f = ⟨"pair",2⟩
          · subst f; exact ⟨x,y,rfl⟩
          · exact (h (by simp [atPath,atArgPair,e])).elim
        · exact (h rfl).elim
    obtain ⟨x,y,rfl⟩ := pairShape (by rw [ha]; simp)
    obtain ⟨z,w,rfl⟩ := pairShape (by rw [hb]; simp)
    obtain ⟨h1,h2⟩ := msPair_inject ht hu he
    obtain ⟨ht1,ht2⟩ := iaPairWSArgs ht
    obtain ⟨hu1,hu2⟩ := iaPairWSArgs hu
    cases k
    · exact ih ht1 hu1 h1 ha hb
    · exact ih ht2 hu2 h2 ha hb

theorem atRuleWS : ∀ {r : Rule} {s : Subst} {f : Fact}, r ∈ thy.rules → s.valuation thy.sig → f ∈ r.prems + r.concs → atWSFact (f.subst s) := by
  intro r s f hr hs hf t ht
  simp only [Fact.subst_args,List.mem_map] at ht
  obtain ⟨u,hu,rfl⟩ := ht
  exact msSorted_subst u s _ hs.2 ((msCert_rule r hr).2.2.1 f hf u hu)

theorem atSelectEq : ∀ {f g : Fact} {i bs a b}, atWSFact f → atWSFact g → Fact.EqE thy.equations thy.sig f g → atSelect f i bs = some a → atSelect g i bs = some b → EqE thy.equations thy.sig a b := by
  intro f g i bs a b hf hg he ha hb
  unfold atSelect at ha hb
  cases h : f.args[i]? with
  | none => simp [h] at ha
  | some x =>
    cases k : g.args[i]? with
    | none => simp [k] at hb
    | some y =>
      exact atPathEq bs (hf x (List.mem_of_getElem? h)) (hg y (List.mem_of_getElem? k)) (iaFactArgEq he h k) (by simpa [h] using ha) (by simpa [k] using hb)

theorem atLookup : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f}, iaAJPrefix tr rs S pre ns ls → f.symbol.name ∈ atBankNames → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (ρ r : Rule) (s : Subst) (g : Fact), iaAJPrefix tr rs P pre' ns' ls' ∧ ρ ∈ rs ∧ r ∈ atBankProd f.symbol.name ∧ s.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst s) ∧ g ∈ r.concs ∧ Fact.EqE thy.equations thy.sig f (g.subst s) ∧ (∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst s) u) ∧ (∀ x, frFact x ∈ (r.subst s).prems → x.isFreshName → frFact x ∈ ρ.prems) := by
  intro n tr rs S pre ns ls f hp hn hf
  obtain ⟨P,pre',ns',ls',acts,post,ρ,r,s,hp',_,hρ,hr,hs,he,⟨g,hg,hfg⟩,_,hm,hfr⟩ := iaAJLookup hp hf
  exact ⟨P,pre',ns',ls',ρ,r,s,g,hp',hρ,atBankOrigin r hr g hg _ hn (congrArg FactSymbol.name hfg.1).symm,hs,he,hg,hfg,hm,hfr⟩

def atTicket (ch txn : Term) : Fact := iaTermStageFact "Ticket" [ch,txn]
def atTicketView (f : Fact) (channel data : Nat × List Bool) : Fact := atTicket ((atSelect f channel.1 channel.2).getD (exP "")) ((atSelect f data.1 data.2).getD (exP ""))
def atStageTicket (f : Fact) : Fact := atTicketView f (9,[]) (8,[])
def atReqTicket (f : Fact) : Fact := atTicketView f (2,[false]) (3,[false])
def atTermSent (s : Subst) : Fact := iaTermStageFact "Terminal_Sent_Transaction_to_Issuer_C8" [iaPubV s "Terminal",iaPubV s "Issuer",iaPubV s "CA",iaMsgV s "X",iaMsgV s "AIP",iaMsgV s "pubkIssuer",iaMsgV s "CVM",iaMsgV s "CID",iaMsgV s "transaction",iaFreshV s "channelID",iaMsgV s "value",iaMsgV s "DRRE"]
def atTermProcessed (s : Subst) : Fact := iaTermStageFact "Terminal_Processed_CVM_C8" [iaPubV s "Terminal",iaPubV s "Issuer",iaPubV s "CA",iaMsgV s "X",iaMsgV s "AIP",iaMsgV s "pubkIssuer",iaMsgV s "CVM",iaMsgV s "CID",iaMsgV s "transaction",iaFreshV s "channelID",iaMsgV s "value",iaMsgV s "encPIN",iaMsgV s "DRRE"]
def atReadyWitness (rs : List Rule) (ch txn : Term) : Prop := ∃ (ρ r : Rule) (s : Subst) (g : Fact), ρ ∈ rs ∧ r ∈ [rule_Terminal_Receives_AC_CopyIAD_C8,rule_Terminal_Receives_AC_NoCopyIAD_C8] ∧ s.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (r.subst s) ∧ g ∈ r.concs ∧ frFact (iaFreshV s "channelID") ∈ ρ.prems ∧ Fact.EqE thy.equations thy.sig (atTicket ch txn) (atStageTicket (g.subst s))

theorem atStageTicketCong : ∀ {f g}, Fact.EqE thy.equations thy.sig f g → Fact.EqE thy.equations thy.sig (atStageTicket f) (atStageTicket g) := by
  intro f g he
  have aux (i : Nat) : EqE thy.equations thy.sig (f.args[i]?.getD (exP "")) (g.args[i]?.getD (exP "")) := by
    have hlen := Forall2.length_eq he.2
    by_cases h : i < f.args.length
    · have h' : i < g.args.length := by omega
      simp only [List.getElem?_eq_getElem h,List.getElem?_eq_getElem h',Option.getD_some]
      exact he.2.get h h'
    · have h' : ¬ i < g.args.length := by omega
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      exact .refl _
  refine ⟨rfl,?_⟩
  change List.Forall₂ (EqE thy.equations thy.sig) [((f.args[9]?).bind some).getD _,((f.args[8]?).bind some).getD _] [((g.args[9]?).bind some).getD _,((g.args[8]?).bind some).getD _]
  exact by simpa using List.Forall₂.cons (aux 9) (.cons (aux 8) .nil)

theorem atReadyOrigin : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f ch txn}, iaAJPrefix tr rs S pre ns ls → f.symbol.name = "Terminal_Ready_For_CVM_C8" → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → Fact.EqE thy.equations thy.sig (atTicket ch txn) (atStageTicket f) → atReadyWitness rs ch txn := by
  intro n tr rs S pre ns ls f ch txn hp hn hf ht
  obtain ⟨P,pre',ns',ls',ρ,r,s,g,hp',hρ,hr,hs,he,hg,hfg,hm,hfr⟩ := atLookup hp (by simp [hn,atBankNames]) hf
  have hr' : r ∈ [rule_Terminal_Receives_AC_CopyIAD_C8, rule_Terminal_Receives_AC_NoCopyIAD_C8] := by simpa [hn,atBankProd] using hr
  refine ⟨ρ,r,s,g,hρ,hr',hs,he,hg,?_,ht.trans (atStageTicketCong hfg)⟩
  apply hfr _ _ (iaAJFrShape s ⟨"channelID",.fresh⟩ hs rfl)
  apply Multiset.mem_map_of_mem (Fact.subst s) (a := frFact (.var ⟨"channelID",.fresh⟩))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr'
  rcases hr' with rfl | rfl <;> decide +kernel

theorem atActionTagTransport : ∀ {n : Nat} {tr : Trace n} {q : Rat} {T P r t T' P' r' t' : Term}, Fact.EqE thy.equations thy.sig (atTriple "Commit" T P (atTag r "Terminal" t)) (atTriple "Commit" T' P' (atTag r' "Terminal" t')) → iaAt tr q (atTriple "Running" P' T' (atTag r' "Terminal" t')) → iaAt tr q (atTriple "Running" P T (atTag r "Terminal" t)) := by
  intro n tr q T P r t T' P' r' t' he hr
  simp only [Fact.EqE,atTriple,Forall2.cons_iff,Forall2.nil_iff] at he
  exact iaAtCong (g := atTriple "Running" P' T' (atTag r' "Terminal" t')) ⟨rfl,.cons he.2.2.1 (.cons he.2.1 (.cons he.2.2.2.1 .nil))⟩ hr

theorem atRecvLookup : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f}, iaAJPrefix tr rs S pre ns ls → f.symbol.name = "Recv" → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule), iaAJPrefix tr rs P pre' ns' ls' ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (atNetRename "Send" f) u := by
  intro n tr rs S pre ns ls f hp hn hf
  obtain ⟨P,pre',ns',ls',ρ,r,s,g,hp',_,hr,_,_,hg,hfg,hm,_⟩ := atLookup hp (by simp [hn,atBankNames]) hf
  rw [hn] at hr
  simp [atBankProd] at hr
  subst r
  simp [rule_Terminal_Issuer_Network] at hg
  subst g
  let p := iaTermStageFact "Send" [iaMsgV Term.var "S",iaMsgV Term.var "R",iaMsgV Term.var "channelID",iaMsgV Term.var "msg"]
  obtain ⟨u,hu,he⟩ := hm p (by decide +kernel)
  refine ⟨P,pre',ns',ls',hp',u,hu,?_⟩
  apply Fact.EqE.trans (g := p.subst s) _ he
  exact ⟨congrArg (fun a : FactSymbol => {a with name := "Send"}) hfg.1,hfg.2⟩

theorem atProcessedLink : ∀ {r : Rule} {g : Fact} (s : Subst), r ∈ [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8] → g ∈ r.concs → ∃ p ∈ r.prems, (p.subst s).symbol.name = "Terminal_Ready_For_CVM_C8" ∧ atStageTicket (g.subst s) = atStageTicket (p.subst s) := by
  intro r g s hr hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8] at hg <;> subst g <;> exact ⟨_,Multiset.mem_coe.mpr List.mem_cons_self,rfl,rfl⟩

theorem atProcessedOrigin : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f ch txn}, iaAJPrefix tr rs S pre ns ls → f.symbol.name = "Terminal_Processed_CVM_C8" → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → Fact.EqE thy.equations thy.sig (atTicket ch txn) (atStageTicket f) → atReadyWitness rs ch txn := by
  intro n tr rs S pre ns ls f ch txn hp hn hf ht
  obtain ⟨P,pre',ns',ls',ρ,r,s,g,hp',hρ,hr,hs,he,hg,hfg,hm,hfr⟩ := atLookup hp (by simp [hn,atBankNames]) hf
  have hr' : r ∈ [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8] := by simpa [hn,atBankProd] using hr
  obtain ⟨p,hpM,hpN,hpeq⟩ := atProcessedLink s hr' hg
  apply atReadyOrigin hp' hpN (hm p hpM)
  exact ht.trans (hpeq ▸ atStageTicketCong hfg)

theorem atReadyUnique : ∀ {S pre ns rs ch a b}, iaRecordedRun S pre ns rs → ch.isFreshName → atReadyWitness rs ch a → atReadyWitness rs ch b → EqE thy.equations thy.sig a b := by
  intro S pre ns rs ch a b hr hch ha hb
  obtain ⟨ρ,r,s,g,hρ,hrM,hs,he,hg,hfr,hv⟩ := ha
  obtain ⟨τ,r',s',g',hτ,hr'M,hs',he',hg',hfr',hv'⟩ := hb
  have mark : ∀ (r : Rule) (s : Subst) (g : Fact), r ∈ [rule_Terminal_Receives_AC_CopyIAD_C8,rule_Terminal_Receives_AC_NoCopyIAD_C8] → g ∈ r.concs → (atStageTicket (g.subst s)).args[0]? = some (iaFreshV s "channelID") := by
    intro a b c h1 h2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    rcases h1 with rfl | rfl <;> simp [rule_Terminal_Receives_AC_CopyIAD_C8,rule_Terminal_Receives_AC_NoCopyIAD_C8] at h2 <;> subst c <;> rfl
  have freshEq : ∀ {a b : Term}, a.isFreshName → b.isFreshName → EqE thy.equations thy.sig a b → a = b := by
    intro x y hx hy he
    obtain ⟨_,rfl⟩ := msFresh_shape x hx
    obtain ⟨_,rfl⟩ := msFresh_shape y hy
    exact congrArg Term.const (iaConstInject he)
  have eqx := freshEq hch (iaAJFrShape s ⟨"channelID",.fresh⟩ hs rfl) (iaFactArgEq hv rfl (mark r s g hrM hg))
  have eqy := freshEq hch (iaAJFrShape s' ⟨"channelID",.fresh⟩ hs' rfl) (iaFactArgEq hv' rfl (mark r' s' g' hr'M hg'))
  have hfr1 : frFact ch ∈ ρ.prems := by rw [eqx]; exact hfr
  have hfr2 : frFact ch ∈ τ.prems := by rw [eqy]; exact hfr'
  have hsame := iaAJSpentSame hr hρ hτ hfr1 hfr2
  subst τ
  have hname := he.1.symm.trans he'.1
  have hrEq : r = r' := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hrM hr'M
    rcases hrM with rfl | rfl <;> rcases hr'M with rfl | rfl <;> first | rfl | (simp [rule_Terminal_Receives_AC_CopyIAD_C8,rule_Terminal_Receives_AC_NoCopyIAD_C8] at hname)
  subst r'
  have hconcs := he.2.2.2.symm.trans he'.2.2.2
  obtain ⟨f,hf,hfg⟩ := hconcs.mem (Multiset.mem_map_of_mem (Fact.subst s) hg)
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hf
  have huniq : w = g' := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hrM
    rcases hrM with rfl | rfl <;> simp [rule_Terminal_Receives_AC_CopyIAD_C8,rule_Terminal_Receives_AC_NoCopyIAD_C8] at hw hg' <;> exact hw.trans hg'.symm
  subst w
  exact iaFactArgEq (hv.trans ((atStageTicketCong hfg).trans hv'.symm)) (i := 1) rfl rfl

theorem atSendLink : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f}, iaAJPrefix tr rs S pre ns ls → f.symbol.name = "Send" → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (s : Subst), iaAJPrefix tr rs P pre' ns' ls' ∧ s.valuation thy.sig ∧ ((Fact.EqE thy.equations thy.sig f (atReq s) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (atTermProcessed s) u) ∨ (Fact.EqE thy.equations thy.sig f (atResp s) ∧ ∀ p ∈ rule_Issuer_Commits.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst s) u)) := by
  intro n tr rs S pre ns ls f hp hn hf
  obtain ⟨P,pre',ns',ls',ρ,r,s,g,hp',hρ,hr,hs,he,hg,hfg,hm,hfr⟩ := atLookup hp (by simp [hn,atBankNames]) hf
  have hr' : r = rule_Terminal_Sends_Transaction_to_Issuer_C8 ∨ r = rule_Issuer_Commits := by simpa [hn,atBankProd] using hr
  refine ⟨P,pre',ns',ls',s,hp',hs,?_⟩
  rcases hr' with rfl | rfl
  · simp only [rule_Terminal_Sends_Transaction_to_Issuer_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · have h := hn.symm.trans (congrArg FactSymbol.name hfg.1)
      change "Send" = "Terminal_Sent_Transaction_to_Issuer_C8" at h
      contradiction
    · exact .inl ⟨hfg,hm (atTermProcessed Term.var) (by decide +kernel)⟩
  · simp [rule_Issuer_Commits] at hg
    subst g
    exact .inr ⟨hfg,hm⟩

def atIssuerCommitPrem (s : Subst) : Fact := iaTermStageFact "Issuer_Commits" [iaPubV s "Issuer",iaPubV s "Terminal",atIssuerCommitTxn s,iaMsgV s "channelID",iaMsgV s "ARPC"]
def atReplyWitness {n : Nat} (tr : Trace n) (rs : List Rule) (ch txn : Term) (f : Fact) : Prop :=
  ∃ P pre ns ls a, iaAJPrefix tr rs P pre ns ls ∧ a.valuation thy.sig ∧
  (∃ u ∈ P, Fact.EqE thy.equations thy.sig (atIssuerCommitPrem a) u) ∧ Fact.EqE thy.equations thy.sig f (atResp a)
def atIssuerMode (m : Bool) (s : Subst) : Term := if m then exP "OnlinePIN" else iaMsgV s "CVM"
def atIssuerEnc (m : Bool) (s : Subst) : Term := if m then exA "aenc" [iaMsgV s "PIN",exPk (iaFreshV s "privkIssuer")] else exP "Null"
def atIssuerProc (m : Bool) : Rule := if m then rule_Issuer_Processes_CVM_OnlinePIN else rule_Issuer_Processes_CVM_NotOnlinePIN

def atCheckTicket (f : Fact) : Fact := atTicketView f (4,[]) (2,[])
def atReqShape (f : Fact) (ch txn : Term) : Prop := atSelect f 2 [true] = some (exP "1") ∧ atSelect f 2 [false] = some ch ∧ atSelect f 3 [false] = some txn

theorem atSentReady : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls s cid}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaSentIssuerPrem s cid) u) → atReadyWitness rs (iaFreshV s "channelID") (iaTerm s) := by
  intro n tr rs S pre ns ls s cid hp hf
  obtain ⟨P,pre',ns',ls',ρ,r,a,g,hp',hρ,hr,ha,he,hg,hfg,hm,hfr⟩ := atLookup hp (by change "Terminal_Sent_Transaction_to_Issuer_C8" ∈ atBankNames; decide) hf
  have hr' : r = rule_Terminal_Sends_Transaction_to_Issuer_C8 := by simpa [iaSentIssuerPrem, atBankProd] using hr
  subst r
  simp only [rule_Terminal_Sends_Transaction_to_Issuer_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · apply atProcessedOrigin hp' rfl (hm (atTermProcessed Term.var) (by decide +kernel))
    exact atStageTicketCong hfg
  · have h := congrArg FactSymbol.name hfg.1
    change "Terminal_Sent_Transaction_to_Issuer_C8" = "Send" at h
    contradiction

theorem atIssuerProcessLink : ∀ {n : Nat} {tr : Trace n} {F whole nn rs S pre ns ls a}, tr.toList = whole.map actSet → iaRecordedRun F whole nn rs → iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (atIssuerCommitPrem a) u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (b : Subst) (m : Bool) (j : Rat), iaAJPrefix tr rs P pre' ns' ls' ∧ b.valuation thy.sig ∧ EqE thy.equations thy.sig (iaPubV a "Issuer") (iaPubV b "Issuer") ∧ EqE thy.equations thy.sig (iaPubV a "Terminal") (iaPubV b "Terminal") ∧ EqE thy.equations thy.sig (iaMsgV a "channelID") (iaMsgV b "channelID") ∧ iaAt tr j (atIssuerRun b (atIssuerMode m b)) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (atBankCheckedData b (atIssuerMode m b) (atIssuerEnc m b)) u := by
  intro n tr F whole nn rs S pre ns ls a htr hrun hp hf
  obtain ⟨P,pre',ns',ls',ρ,r,b,hg,hp',hρ,hr,hb,he,hm,hfg,hprem,hfr⟩ := atLookup hp (by change "Issuer_Commits" ∈ atBankNames; decide) hf
  have hmode : ∃ m : Bool, r = atIssuerProc m := by
    change r ∈ [rule_Issuer_Processes_CVM_NotOnlinePIN,rule_Issuer_Processes_CVM_OnlinePIN] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    exact hr.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨m,rfl⟩ := hmode
  have hg' : hg.subst b = atBankReturnData b (atIssuerMode m b) := by
    cases m <;> simp [atIssuerProc,rule_Issuer_Processes_CVM_NotOnlinePIN,rule_Issuer_Processes_CVM_OnlinePIN] at hm <;> subst hg <;> rfl
  rw [hg'] at hfg
  have hprem' : (∃ u ∈ P, Fact.EqE thy.equations thy.sig (atBankCheckedData b (atIssuerMode m b) (atIssuerEnc m b)) u) := by
    cases m
    · exact hprem (atBankCheckedData Term.var (atIssuerMode false Term.var) (atIssuerEnc false Term.var)) (by decide +kernel)
    · exact hprem (atBankCheckedData Term.var (atIssuerMode true Term.var) (atIssuerEnc true Term.var)) (by decide +kernel)
  have haMem : atIssuerRun Term.var (atIssuerMode m Term.var) ∈ (atIssuerProc m).acts := by cases m <;> decide +kernel
  obtain ⟨j,hact⟩ := atRecordedAction hrun hρ he haMem
  refine ⟨P,pre',ns',ls',b,m,(j:Rat)+1,hp',hb,iaFactArgEq hfg (i := 0) rfl rfl,iaFactArgEq hfg (i := 1) rfl rfl,iaFactArgEq hfg (i := 3) rfl rfl,?_,hprem'⟩
  cases m <;> exact iaAtListToTrace htr hact

theorem atDifferentCommitTag : ∀ {r t r' t' : Term}, ¬ EqE thy.equations thy.sig (atTag r "Terminal" t) (atTag r' "Issuer" t') := by
  intro r t r' t' h
  let c : Const → Nat → Bool := fun d _ => decide (d = .pub "Terminal")
  have hh := congrFun (Model.eval_sound (iaConstSound c) (fun _ _ => false) h) 1
  change true = false at hh
  contradiction

theorem atBankEnvelopeWS : ∀ s : Subst, s.valuation thy.sig → atWSFact (atReq s) ∧ atWSFact (atResp s) ∧ atWSFact (atARQCRecv s) := by
  intro s hs
  refine ⟨?_,?_,?_⟩
  · exact atRuleWS (r := rule_Terminal_Sends_Transaction_to_Issuer_C8) (f := atReq Term.var) (by simp [thy]) hs (Multiset.mem_add.mpr (.inr (by decide +kernel)))
  · exact atRuleWS (r := rule_Issuer_Commits) (f := atResp Term.var) (by simp [thy]) hs (Multiset.mem_add.mpr (.inr (by decide +kernel)))
  · exact atRuleWS (r := rule_Terminal_Commits_ARQC_C8) (f := atARQCRecv Term.var) (by simp [thy]) hs (Multiset.mem_add.mpr (.inl (by decide +kernel)))

theorem atIssuerTxnGood : ∀ (m : Bool) (s : Subst), s.valuation thy.sig → iaGoodMsg (atIssuerTxn s (atIssuerMode m s) (iaMsgV s "X")) := by
  intro m s hs
  cases m
  · change iaGoodMsg ((atIssuerTxn Term.var (iaMsgV Term.var "CVM") (iaMsgV Term.var "X")).subst s)
    apply iaAJGoodSubst _ hs rfl
    simp [atIssuerTxn,iaTxn,iaMsgV,iaFreshV,exB,msPair,Term.wellSorted,thy]
  · change iaGoodMsg ((atIssuerTxn Term.var (exP "OnlinePIN") (iaMsgV Term.var "X")).subst s)
    apply iaAJGoodSubst _ hs rfl
    simp [atIssuerTxn,iaTxn,iaMsgV,iaFreshV,exB,msPair,Term.wellSorted,thy,exP]

theorem atRequestReady : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f ch txn c t}, iaAJPrefix tr rs S pre ns ls → f.symbol.name = "Recv" → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → atWSFact f → atReqShape f c t → Fact.EqE thy.equations thy.sig (atTicket ch txn) (atTicket c t) → atReadyWitness rs ch txn := by
  intro n tr rs S pre ns ls f ch txn c t hp hn hf hw ⟨htag,hch,ht⟩ hticket
  obtain ⟨P,p,nn,l,hP,hS⟩ := atRecvLookup hp hn hf
  obtain ⟨Q,q,nq,lq,a,hQ,ha,h⟩ := atSendLink hP rfl hS
  have hws := atBankEnvelopeWS a ha
  rcases h with ⟨he,hready⟩ | ⟨he,_⟩
  · have hc := atSelectEq (f := atNetRename "Send" f) (i := 2) (bs := [false]) hw hws.1 he hch (show atSelect (atReq a) 2 [false] = some (iaFreshV a "channelID") from rfl)
    have hd := atSelectEq (f := atNetRename "Send" f) (i := 3) (bs := [false]) hw hws.1 he ht (show atSelect (atReq a) 3 [false] = some (iaMsgV a "transaction") from rfl)
    apply atProcessedOrigin hQ rfl hready
    exact Fact.EqE.trans (g := atTicket c t) hticket ⟨rfl,.cons hc (.cons hd .nil)⟩
  · have hbad := atSelectEq (f := atNetRename "Send" f) (i := 2) (bs := [true]) hw hws.2.1 he htag (show atSelect (atResp a) 2 [true] = some (exP "2") from rfl)
    have heq := iaConstInject hbad
    contradiction

theorem atReplyLink : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls s}, iaAJPrefix tr rs S pre ns ls → s.valuation thy.sig → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (atARQCRecv s) u) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (a : Subst), iaAJPrefix tr rs P pre' ns' ls' ∧ EqE thy.equations thy.sig (iaPubV s "Issuer") (iaPubV a "Issuer") ∧ EqE thy.equations thy.sig (iaPubV s "Terminal") (iaPubV a "Terminal") ∧ EqE thy.equations thy.sig (iaFreshV s "channelID") (iaMsgV a "channelID") ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (atIssuerCommitPrem a) u := by
  intro n tr rs S pre ns ls s hp hs hf
  obtain ⟨P,p,nn,l,hP,hS⟩ := atRecvLookup hp rfl hf
  obtain ⟨Q,q,nq,lq,a,hQ,ha,h⟩ := atSendLink hP rfl hS
  have hws := atBankEnvelopeWS a ha
  have hws' := (atBankEnvelopeWS s hs).2.2
  rcases h with ⟨he,_⟩ | ⟨he,hprem⟩
  · have hbad := atSelectEq (f := atNetRename "Send" (atARQCRecv s)) (i := 2) (bs := [true]) hws' hws.1 he (show atSelect (atARQCRecv s) 2 [true] = some (exP "2") from rfl) (show atSelect (atReq a) 2 [true] = some (exP "1") from rfl)
    have heq := iaConstInject hbad
    contradiction
  · have hch := atSelectEq (f := atNetRename "Send" (atARQCRecv s)) (i := 2) (bs := [false]) hws' hws.2.1 he (show atSelect (atARQCRecv s) 2 [false] = some (iaFreshV s "channelID") from rfl) (show atSelect (atResp a) 2 [false] = some (iaMsgV a "channelID") from rfl)
    refine ⟨Q,q,nq,lq,a,hQ,iaFactArgEq he (i := 0) rfl rfl,iaFactArgEq he (i := 1) rfl rfl,hch,?_⟩
    exact hprem (atIssuerCommitPrem Term.var) (by decide +kernel)

theorem atIssuerCheckedLink : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f ch txn}, iaAJPrefix tr rs S pre ns ls → f.symbol.name = "Issuer_Checked_AC" → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → Fact.EqE thy.equations thy.sig (atTicket ch txn) (atCheckTicket f) → ∃ (P : List Fact) (pre' : List (List Fact)) (ns' : List Term) (ls' : List Rule) (g : Fact) (c t : Term), iaAJPrefix tr rs P pre' ns' ls' ∧ g.symbol.name = "Recv" ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig g u) ∧ atWSFact g ∧ atReqShape g c t ∧ Fact.EqE thy.equations thy.sig (atTicket ch txn) (atTicket c t) := by
  intro n tr rs S pre ns ls f ch txn hp hn hf ht
  obtain ⟨P,pre',ns',ls',ρ,r,s,g,hp',hρ,hr,hs,he,hg,hfg,hm,hfr⟩ := atLookup hp (by simp [hn,atBankNames]) hf
  have hrc : r = rule_Issuer_Receives_CopyIAD_AC ∨ r = rule_Issuer_Receives_NoCopyIAD_AC := by simpa [hn, atBankProd] using hr
  have aux : ∀ i : Nat, EqE thy.equations thy.sig (f.args[i]?.getD (exP "")) ((g.subst s).args[i]?.getD (exP "")) := by
    intro i
    have hl := Forall2.length_eq hfg.2
    by_cases h : i < f.args.length
    · have h' : i < (g.subst s).args.length := by omega
      simp only [List.getElem?_eq_getElem h,List.getElem?_eq_getElem h',Option.getD_some]
      exact hfg.2.get h h'
    · have h' : ¬ i < (g.subst s).args.length := by omega
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      exact .refl _
  have hticket : Fact.EqE thy.equations thy.sig (atTicket ch txn) (atCheckTicket (g.subst s)) := by
    apply ht.trans
    refine ⟨rfl,?_⟩
    change List.Forall₂ (EqE thy.equations thy.sig) [((f.args[4]?).bind some).getD _,((f.args[2]?).bind some).getD _] [(((g.subst s).args[4]?).bind some).getD _,(((g.subst s).args[2]?).bind some).getD _]
    simpa using List.Forall₂.cons (aux 4) (.cons (aux 2) .nil)
  rcases hrc with rfl | rfl <;> simp [rule_Issuer_Receives_CopyIAD_AC,rule_Issuer_Receives_NoCopyIAD_AC] at hg <;> subst g
  all_goals
    obtain ⟨u,hu,hpu⟩ := hm _ (Multiset.mem_coe.mpr List.mem_cons_self)
    refine ⟨P,pre',ns',ls',_,_,_,hp',rfl,⟨u,hu,hpu⟩,?_,⟨rfl,rfl,rfl⟩,hticket⟩
    first
    | exact atRuleWS (r := rule_Issuer_Receives_CopyIAD_AC) (by simp [thy]) hs (Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr List.mem_cons_self)))
    | exact atRuleWS (r := rule_Issuer_Receives_NoCopyIAD_AC) (by simp [thy]) hs (Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr List.mem_cons_self)))

theorem atBankRunningFromCommit : ∀ {n : Nat} {tr : Trace n} {F whole nn rs S pre ns ls} {s : Subst}, tr.toList = whole.map actSet → iaRecordedRun F whole nn rs → iaAJPrefix tr rs S pre ns ls → s.valuation thy.sig → (∀ p ∈ rule_Terminal_Commits_ARQC_C8.prems, ∃ u ∈ S, Fact.EqE thy.equations thy.sig (p.subst s) u) → ∃ j, iaAt tr j (atTriple "Running" (iaPubV s "Issuer") (iaPubV s "Terminal") (atTag (exP "Issuer") "Terminal" (iaTerm s))) := by
  intro n tr F whole nn rs S pre ns ls s htr hr hp hs hpre
  have hrdy := atSentReady hp (s := s) (cid := exP "ARQC") (hpre (iaSentIssuerPrem Term.var (exP "ARQC")) (by decide +kernel))
  obtain ⟨P,p,np,lp,a,hP,hI,hT,hch,ha⟩ := atReplyLink hp hs (hpre (atARQCRecv Term.var) (by decide +kernel))
  obtain ⟨Q,q,nq,lq,b,m,j,hQ,hb,hI',hT',hch',hact,hchecked⟩ := atIssuerProcessLink htr hr hP ha
  let v := atIssuerTxn b (atIssuerMode m b) (iaMsgV b "X")
  have hchk : Fact.EqE thy.equations thy.sig (atTicket (iaFreshV s "channelID") v) (atCheckTicket (atBankCheckedData b (atIssuerMode m b) (atIssuerEnc m b))) := ⟨rfl,.cons (hch.trans hch') (.cons (.refl v) .nil)⟩
  obtain ⟨R,r,nr,lr,f,c,t,hR,hn,hf,hw,hsf,htick⟩ := atIssuerCheckedLink hQ rfl hchecked hchk
  have hrd' := atRequestReady hR hn hf hw hsf htick
  have he := atReadyUnique hr (iaAJFrShape s ⟨"channelID",.fresh⟩ hs rfl) hrdy hrd'
  have hGood : iaGoodMsg (iaTerm s) := ⟨⟨rfl,Term.ground_subst hs.1 (iaTerm Term.var)⟩,(iaTxnSorted s hs).1⟩
  have hTag : iaTypedEq (atTag (exP "Issuer") "Terminal" (iaTerm s)) (atTag (exP "Issuer") "Terminal" v) :=
    atPairTyped ⟨atPublicGood _,atPublicGood _,.refl _⟩ (atPairTyped ⟨atPublicGood _,atPublicGood _,.refl _⟩ ⟨hGood,atIssuerTxnGood m b hb,he⟩)
  exact ⟨j,iaAtCong (g := atIssuerRun b (atIssuerMode m b)) ⟨rfl,.cons (hI.trans hI') (.cons (hT.trans hT') (.cons hTag.2.2 .nil))⟩ hact⟩

theorem atAgreement : ∀ {n : Nat} {tr : Trace n} {q : Rat} {T P r t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr q (atTriple "Commit" T P (atTag r "Terminal" t)) → (∀ (u : Dom thy.sig .msg) j, iaAt tr q (iaUnary "Honest" u.1) → ¬ iaAt tr j (iaUnary "Compromise" u.1)) → ∃ j, iaAt tr j (atTriple "Running" P T (atTag r "Terminal" t)) := by
  intro n tr q T P role t htr had hc hnc
  obtain ⟨S,pre,ns,hr,halign⟩ := (Theory.traces_iff_run _ _).mp htr
  obtain ⟨rs,hrec⟩ := iaRecordRun hr
  obtain ⟨F,fp,fn,ls,r,s,hpr,hrM,hs,⟨g,hg,hge⟩,hacts,hpre⟩ := iaAJActionLookup halign hrec hc
  have hname : g.symbol.name = "Commit" := (congrArg FactSymbol.name hge.1).symm
  rcases atCommitRuleOrigin r hrM g hg hname with ⟨hcase,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hg'⟩
  · have hmem : iaUnary "TerminalAccepts" (iaTerm Term.var) ∈ r.acts := by rcases hcase with rfl | rfl <;> decide +kernel
    have hacc : iaAt tr q (iaUnary "TerminalAccepts" (iaTerm s)) := hacts _ hmem
    obtain ⟨j,hj⟩ := atCardRunningFromAccept htr had hacc hnc hs
    exact ⟨j, atActionTagTransport hge hj⟩
  · obtain ⟨j,hj⟩ := atBankRunningFromCommit halign hrec hpr hs hpre
    exact ⟨j, atActionTagTransport hge hj⟩
  · rcases hg' with rfl | rfl
    · have htag := iaFactArgEq hge (i := 2) rfl (show ((atIssuerCommitsCard Term.var).subst s).args[2]? = some (atTag (exP "Card") "Issuer" (atIssuerCommitTxn s)) from rfl)
      exact False.elim (atDifferentCommitTag htag)
    · have htag := iaFactArgEq hge (i := 2) rfl (show ((atIssuerCommitsTerminal Term.var).subst s).args[2]? = some (atTag (exP "Terminal") "Issuer" (atIssuerCommitTxn s)) from rfl)
      exact False.elim (atDifferentCommitTag htag)

def auXPath : List Bool := [true,true,true,true,true,true,false]
def auTxnPath : List Bool := [true,true,true,false] ++ auXPath
def auTagPath : List Bool := [true,true] ++ auTxnPath

def auLocation (n : String) : Option (Nat × List Bool) :=
  if n = "Fr" then some (0,[]) else
  if n = "Terminal_Sent_ERRD_C8" ∨ n = "Terminal_Sent_ReadRecord_C8" then some (7,[]) else
  if n = "Terminal_Ready_For_Cryptogram_C8" then some (6,[]) else
  if n = "Terminal_Sent_GenerateAC_C8" ∨ n = "Terminal_Sent_Transaction_to_Issuer_C8" then some (if n = "Terminal_Sent_GenerateAC_C8" then 4 else 3,auXPath) else
  if n = "Terminal_Ready_For_CVM_C8" ∨ n = "Terminal_Processed_CVM_C8" then some (3,auXPath) else
  if n = "TerminalAccepts" then some (0,auTxnPath) else none

def auSelect (f : Fact) : Option Term := (auLocation f.symbol.name).bind (fun (i,p) => atSelect f i p)
def auCert (r : Rule) : Prop :=
  Multiset.filterMap auSelect (r.concs + r.acts) ≤ Multiset.filterMap auSelect (lfacts r.prems)
instance (r : Rule) : Decidable (auCert r) := by unfold auCert; infer_instance

def auClash (r : Rule) : Prop := ∀ g ∈ r.acts, g.symbol.name = "Commit" → ∀ a ∈ r.acts, a.symbol.name ≠ "Running"
instance (r : Rule) : Decidable (auClash r) := by unfold auClash; infer_instance

def auIdx : List Bool → Nat → Nat
  | [], n => n
  | b::bs,n => 2 * auIdx bs n + b.toNat

def auModel : Model := iaConstModel (fun c n => n == iaNConst c)
def auEval (t : Term) : Nat → Bool := auModel.eval (fun _ _ => false) t
def auProject (t : Term) (p : List Bool) : Nat → Bool := fun n => auEval t (auIdx p n)
def auValue (f : Fact) : Option (Nat → Bool) := (auLocation f.symbol.name).bind (fun (i,p) => f.args[i]?.map (fun t => auProject t p))
def auToken (v : Nat → Bool) (f : Fact) : Prop := auValue f = some v
noncomputable instance (v : Nat → Bool) (f : Fact) : Decidable (auToken v f) := Classical.propDecidable _

noncomputable def auBudget (v : Nat → Bool) (ns : List Term) : Nat := by
  classical
  exact if ∃ x ∈ ns, auEval x = v then 1 else 0
noncomputable def auCount (v : Nat → Bool) (s : Multiset Fact) : Nat := Multiset.countP (auToken v) s
noncomputable def auHistory (v : Nat → Bool) (tr : List (List Fact)) : Nat := (tr.map (fun a => auCount v (a : Multiset Fact))).sum

theorem auProtCert : ∀ r ∈ thy.rules, auCert r ∧ auClash r := by
  intro r hr
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  repeat' rcases hr with rfl | hr
  all_goals first | decide +kernel | (subst r; decide +kernel)

theorem auGetRunPrefix : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ k, k ≤ tr.length → ∃ P ns', Run thy.equations thy.sig thy.protocol P (tr.take k) ns' := by
  intro S tr ns hr k hk
  by_cases he : k = tr.length
  · exact ⟨S,ns,by simpa [he] using hr⟩
  · have hlt : k < tr.length := by omega
    obtain ⟨P,pre,ns',rfl,hP,_⟩ := iaPersistentAtPrefix hr k tr[k] (List.getElem?_eq_getElem hlt)
    exact ⟨P,ns',hP⟩

theorem auConstInj : ∀ {a b : Const}, auEval (.const a) = auEval (.const b) → a = b := by
  intro a b h
  apply iaNConstInject
  have hh := congrFun h (iaNConst a)
  change (iaNConst a == iaNConst a) = (iaNConst a == iaNConst b) at hh
  rw [beq_self_eq_true] at hh
  exact beq_iff_eq.mp hh.symm

theorem auAtTake : ∀ {l : List (List Fact)} {q f}, ∀ k, iaAt (Trace.ofLists (l.take k)) q f → iaAt (Trace.ofLists l) q f ∧ q ≤ (k : Rat) := by
  intro l q f k h
  obtain ⟨i,rfl,a,ha,g,hg,he⟩ := iaAJTraceList (Trace.ofLists_toList _) h
  rw [List.getElem?_take] at ha
  split at ha
  next hi =>
    refine ⟨iaAtListToTrace (Trace.ofLists_toList _) ⟨a,ha,g,hg,he⟩,?_⟩
    have hh : i+1 ≤ k := by omega
    exact_mod_cast hh
  next => contradiction

def auResidual : List Bool → Term → Term × List Bool
  | [], t => (t,[])
  | b::bs,t => match atArgPair b t with
    | some u => auResidual bs u
    | none => (t,b::bs)
def auSpec (f : Fact) : Option (Term × List Bool) :=
  (auLocation f.symbol.name).bind (fun (i,p) => f.args[i]?.map (auResidual p))
def auFlow (r : Rule) : Prop := Multiset.filterMap auSpec (r.concs + r.acts) ≤ Multiset.filterMap auSpec (lfacts r.prems)
instance (r : Rule) : Decidable (auFlow r) := by unfold auFlow; infer_instance
noncomputable def auSpecCount (v : Nat → Bool) (s : Multiset (Term × List Bool)) (σ : Subst) : Nat := by
  classical
  exact Multiset.countP (fun tp => auProject (tp.1.subst σ) tp.2 = v) s

theorem auValueEq : ∀ {f g}, Fact.EqE thy.equations thy.sig f g → auValue f = auValue g := by
  intro f g h
  unfold auValue
  rw [h.1]
  cases hh : auLocation g.symbol.name with
  | none => rfl
  | some ip =>
    obtain ⟨i,p⟩ := ip
    change (f.args[i]?).map (fun t => auProject t p) = (g.args[i]?).map (fun t => auProject t p)
    have hlen := Forall2.length_eq h.2
    cases he : f.args[i]? with
    | none =>
      have h : g.args[i]? = none := List.getElem?_eq_none (by rw [← hlen]; exact List.getElem?_eq_none_iff.mp he)
      rw [h]
    | some t =>
      have hi := (List.getElem?_eq_some_iff.mp he).1
      have hg : i < g.args.length := by omega
      rw [List.getElem?_eq_getElem hg]
      have heq := iaFactArgEq h he (List.getElem?_eq_getElem hg)
      have hval : auEval t = auEval g.args[i] := Model.eval_sound (iaConstSound _) _ heq
      exact congrArg (fun w => some (fun n => w (auIdx p n))) hval

theorem auProjectPair : ∀ (a b : Term) (x : Bool) p, auProject (exB a b) (x::p) = auProject (if x then b else a) p := by
  intro a b x p
  funext n
  have hd : (2 * auIdx p n + 1) / 2 = auIdx p n := by omega
  have hd' : (2 * auIdx p n) / 2 = auIdx p n := by omega
  cases x <;> simp [auProject,auIdx, auEval, auModel, iaConstModel,exEvalModel,exB,msPair, Nat.add_mod, Nat.mul_mod,hd,hd']

theorem auAdmissiblePrefix : ∀ (l : List (List Fact)) k, thy.Admissible (Trace.ofLists l) → thy.Admissible (Trace.ofLists (l.take k)) := by
  intro l k had ϕ hϕ θ
  have hh := had ϕ hϕ θ
  have lift (η : Valuation thy.sig) (f : Fact) (i : String) : (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists (l.take k)) η → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists l) η := fun h => (auAtTake k h).1
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hϕ
  repeat' rcases hϕ with rfl | hϕ
  all_goals try subst ϕ
  · intro a b i h; exact hh a b i (lift _ _ _ h)
  · intro a i h; exact hh a i (lift _ _ _ h)
  · intro a i j h; exact hh a i j ⟨lift _ _ _ h.1,lift _ _ _ h.2⟩
  · intro a b c i j h; exact hh a b c i j ⟨lift _ _ _ h.1,lift _ _ _ h.2⟩
  · intro a i h; exact hh a i (lift _ _ _ h)
  · intro a i j h; exact hh a i j ⟨lift _ _ _ h.1,lift _ _ _ h.2⟩
  · intro a b i h; exact hh a b i (lift _ _ _ h)

theorem auCountEq : ∀ (v : Nat → Bool) {s t : Multiset Fact}, FactMultiset.EqE thy.equations thy.sig s t → auCount v s = auCount v t := by
  intro v s
  induction s using Multiset.induction_on with
  | empty => intro t h; have he := Multiset.rel_zero_left.mp h; subst t; rfl
  | cons a s ih =>
    intro t h
    obtain ⟨b,u,hab,hu,rfl⟩ := Multiset.rel_cons_left.mp h
    unfold auCount
    rw [Multiset.countP_cons,Multiset.countP_cons]
    have he := ih hu
    unfold auCount at he
    have ht : auToken v a ↔ auToken v b := by unfold auToken; rw [auValueEq hab]
    simp only [he,ht]

theorem auTakeContains : ∀ {l : List (List Fact)} {i f}, iaAtList l i f → iaAt (Trace.ofLists (l.take (i+1))) ((i : Rat)+1) f := by
  intro l i f h
  obtain ⟨a,ha,g,hg,he⟩ := h
  apply iaAtListToTrace (Trace.ofLists_toList _)
  exact ⟨a,by simpa [List.getElem?_take] using ha,g,hg,he⟩

noncomputable def auCredit (v : Nat → Bool) (ns : List Term) : Nat := by
  classical
  exact if ∃ n : String, exF n ∈ ns ∧ auEval (exF n) = v then 1 else 0

theorem auResidualSound : ∀ p t (σ : Subst), auProject (t.subst σ) p = auProject ((auResidual p t).1.subst σ) (auResidual p t).2 := by
  intro p
  induction p with
  | nil => intro t σ; rfl
  | cons b p ih =>
    intro t σ
    simp only [auResidual]
    split
    next u hu =>
      have ht : ∃ a c, t = exB a c ∧ u = (if b then c else a) := by
        cases t with
        | const c => cases hu
        | var v => cases hu
        | app f xs =>
          rcases xs with _ | ⟨a,_ | ⟨c,_ | ⟨z,zs⟩⟩⟩ <;> try cases hu
          cases b <;> simp [atArgPair] at hu
          all_goals obtain ⟨rfl,rfl⟩ := hu; exact ⟨a,c,rfl,rfl⟩
      obtain ⟨a,c,rfl,rfl⟩ := ht
      change auProject (exB (a.subst σ) (c.subst σ)) (b::p) = _
      rw [auProjectPair]
      cases b <;> exact ih _ _
    next => rfl

theorem auCreditCons : ∀ (v : Nat → Bool) (ns : List Term) (n : String), exF n ∉ ns → auCredit v (exF n :: ns) = auCredit v ns + auCount v {frFact (exF n)} := by
  classical
  intro v ns n hn
  have hc : auCount v {frFact (exF n)} = if auEval (exF n) = v then 1 else 0 := by
    unfold auCount
    change Multiset.countP _ (frFact (exF n) ::ₘ 0) = _
    rw [Multiset.countP_cons,Multiset.countP_zero,Nat.zero_add]
    have hh : auToken v (frFact (exF n)) ↔ auEval (exF n) = v := by change some (auEval (exF n)) = some v ↔ _; simp
    split <;> simp_all
  rw [hc]
  unfold auCredit
  by_cases he : auEval (exF n) = v
  · have hn' : ¬ ∃ m : String, exF m ∈ ns ∧ auEval (exF m) = v := by
      rintro ⟨m,hm,hme⟩
      have h : Const.fresh m = Const.fresh n := auConstInj (hme.trans he.symm)
      exact hn (by simpa [Const.fresh.inj h] using hm)
    rw [if_pos ⟨n,by simp, he⟩,if_neg hn',if_pos he]
  · have hi : (∃ m : String, exF m ∈ exF n :: ns ∧ auEval (exF m) = v) ↔ (∃ m : String, exF m ∈ ns ∧ auEval (exF m) = v) := by
      constructor
      · rintro ⟨m,hm,he'⟩
        rcases List.mem_cons.mp hm with hh | hh
        · exact False.elim (he (hh ▸ he'))
        · exact ⟨m,hh,he'⟩
      · rintro ⟨m,hm,he'⟩
        exact ⟨m,List.mem_cons_of_mem _ hm,he'⟩
    rw [if_neg he,Nat.add_zero,if_congr hi rfl rfl]

theorem auValueSubst : ∀ f (σ : Subst), auValue (f.subst σ) = (auSpec f).map (fun tp => auProject (tp.1.subst σ) tp.2) := by
  intro f σ
  unfold auValue auSpec
  rw [Fact.subst_symbol]
  cases h : auLocation f.symbol.name with
  | none => rfl
  | some ip =>
    obtain ⟨i,p⟩ := ip
    change ((f.subst σ).args[i]?).map (fun t => auProject t p) = _
    rw [Fact.subst_args,List.getElem?_map]
    change _ = ((f.args[i]?).map (auResidual p)).map _
    cases h : f.args[i]? with
    | none => rfl
    | some t => exact congrArg some (auResidualSound p t σ)

theorem auFlowAll : ∀ r ∈ thy.protocol, auFlow r ∧ auClash r := by
  intro r hr
  rcases Theory.mem_allRules.mp hr with h | h | h | h | h | ⟨f,hf,h⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    repeat' rcases h with rfl | h
    all_goals first | decide +kernel | (subst r; decide +kernel)
  · subst r; decide +kernel
  · subst r; decide +kernel
  · subst r; decide +kernel
  · subst r; decide +kernel
  · subst r
    constructor
    · unfold auFlow
      rw [show (MD.fn f).concs + (MD.fn f).acts = ({kFact (.app f (MD.args f.arity))} : Multiset Fact) from by simp [MD.fn]]
      change Multiset.filterMap auSpec (kFact (.app f (MD.args f.arity)) ::ₘ 0) ≤ _
      rw [Multiset.filterMap_cons]
      simp [auSpec,auLocation,kFact]
      exact Multiset.zero_le _
    · simp [auClash,MD.fn]

theorem auNoSameRow : ∀ {S l ns rs i f g}, iaRecordedRun S l ns rs → iaAtList l i f → iaAtList l i g → f.symbol.name = "Commit" → g.symbol.name = "Running" → False := by
  intro S l ns rs i f g hr hf hg hfn hgn
  obtain ⟨a,ha,b,hb,hbe⟩ := hf
  obtain ⟨a',ha',c,hc,hce⟩ := hg
  rw [ha] at ha'
  cases ha'
  obtain ⟨P,pre,ns',ls,ρ,r,s,post,_,_,_,hR,_,_,hacts,_⟩ := iaRecordedIndex hr i a ha
  obtain ⟨u,hu,he⟩ := hacts.mem (Multiset.mem_coe.mpr hb)
  obtain ⟨v,hv,he'⟩ := hacts.mem (Multiset.mem_coe.mpr hc)
  change u ∈ r.acts.map (Fact.subst s) at hu
  change v ∈ r.acts.map (Fact.subst s) at hv
  obtain ⟨U,hU,rfl⟩ := Multiset.mem_map.mp hu
  obtain ⟨V,hV,rfl⟩ := Multiset.mem_map.mp hv
  have hu' : U.symbol.name = "Commit" := (congrArg FactSymbol.name (hbe.trans he).1).symm.trans hfn
  have hv' : V.symbol.name = "Running" := (congrArg FactSymbol.name (hce.trans he').1).symm.trans hgn
  rcases hR with hR | hR
  · exact (auFlowAll r hR).2 U hU hu' V hV hv'
  · have hh : r = freshRule := hR
    subst r
    simpa [freshRule] using hU

theorem auCountSpec : ∀ (v : Nat → Bool) (s : Multiset Fact) (σ : Subst), auCount v (s.map (Fact.subst σ)) = auSpecCount v (s.filterMap auSpec) σ := by
  classical
  intro v s σ
  induction s using Multiset.induction_on with
  | empty => simp [auCount,auSpecCount]
  | cons f s ih =>
    rw [Multiset.map_cons, Multiset.filterMap_cons]
    unfold auCount at ih ⊢
    rw [Multiset.countP_cons,ih]
    have h : auToken v (f.subst σ) ↔ (auSpec f).map (fun tp => auProject (tp.1.subst σ) tp.2) = some v := by unfold auToken; rw [auValueSubst]
    cases he : auSpec f with
    | none => simp [h,he,auSpecCount]
    | some a =>
      simp only [Option.map_some,Option.getD_some,Option.some.injEq,he] at h ⊢
      rw [show ({a} : Multiset (Term × List Bool)) + s.filterMap auSpec = a ::ₘ s.filterMap auSpec from Multiset.singleton_add _ _]
      unfold auSpecCount
      rw [Multiset.countP_cons]
      simp only [h]

theorem auLfactsEq : ∀ {a b : Multiset Fact}, FactMultiset.EqE thy.equations thy.sig a b → FactMultiset.EqE thy.equations thy.sig (lfacts a) (lfacts b) := by
  intro a
  induction a using Multiset.induction_on with
  | empty => intro t h; have he := Multiset.rel_zero_left.mp h; subst t; exact FactMultiset.EqE.refl _ _ _
  | cons f s ih =>
    intro t h
    obtain ⟨g,u,hfg,hu,rfl⟩ := Multiset.rel_cons_left.mp h
    have he : f.symbol.persistent = g.symbol.persistent := congrArg FactSymbol.persistent hfg.1
    unfold lfacts
    rw [Multiset.filter_cons,Multiset.filter_cons,he]
    split
    · exact Multiset.rel_cons_left.mpr ⟨g, lfacts u,hfg,ih hu,rfl⟩
    · rw [Multiset.zero_add,Multiset.zero_add]; exact ih hu

theorem auHistoryOne : ∀ (v : Nat → Bool) (l : List (List Fact)) (a : List Fact), a ∈ l → auCount v ↑a ≤ auHistory v l := by
  intro v l
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro a ha
    change auCount v ↑a ≤ auCount v ↑x + auHistory v xs
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have he := ih a h
      omega

theorem auCountAdd : ∀ (v : Nat → Bool) (a b : Multiset Fact), auCount v (a+b) = auCount v a + auCount v b := by
  intro v a b
  exact Multiset.countP_add _ _ _

theorem auHistoryPositive : ∀ (v : Nat → Bool) (l : List (List Fact)) (i j : Nat) a b, l[i]? = some a → l[j]? = some b → 0 < auCount v ↑a → 0 < auCount v ↑b → i ≠ j → 2 ≤ auHistory v l := by
  intro v l
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro i j a b hi hj hA hB hn
    cases i <;> cases j <;> simp at hi hj hn
    · subst a
      have hb := auHistoryOne v xs b (List.mem_of_getElem? hj)
      change 2 ≤ auCount v ↑x + auHistory v xs
      omega
    · subst b
      have ha := auHistoryOne v xs a (List.mem_of_getElem? hi)
      change 2 ≤ auCount v ↑x + auHistory v xs
      omega
    · have h := ih _ _ _ _ hi hj hA hB hn
      change 2 ≤ auCount v ↑x + auHistory v xs
      omega

theorem auCommitRow : ∀ {S l ns rs i T P r t}, iaRecordedRun S l ns rs → iaAtList l i (atTriple "Commit" T P (atTag r "Terminal" t)) → ∃ a, l[i]? = some a ∧ 0 < auCount (auProject t auTxnPath) (a : Multiset Fact) := by
  intro S l ns rs i T P role t hr h
  obtain ⟨a,ha,b,hb,he⟩ := h
  obtain ⟨Q,pre,ns',ls,ρ,r,s,post,_,_,_,hR,_,_,hacts,_⟩ := iaRecordedIndex hr i a ha
  obtain ⟨u,hu,hue⟩ := hacts.mem (Multiset.mem_coe.mpr hb)
  change u ∈ r.acts.map (Fact.subst s) at hu
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hu
  have hge := he.trans hue
  have hn : g.symbol.name = "Commit" := (congrArg FactSymbol.name hge.1).symm
  have conclusion (hmem : iaUnary "TerminalAccepts" (iaTerm Term.var) ∈ r.acts) (htag : EqE thy.equations thy.sig (atTag role "Terminal" t) (atTag (exP "Card") "Terminal" (iaTerm s)) ∨ EqE thy.equations thy.sig (atTag role "Terminal" t) (atTag (exP "Issuer") "Terminal" (iaTerm s))) : 0 < auCount (auProject t auTxnPath) (a : Multiset Fact) := by
    obtain ⟨w,hw,hwe⟩ := hacts.symm.mem (Multiset.mem_map_of_mem (Fact.subst s) hmem)
    apply Multiset.countP_pos.mpr
    refine ⟨w,hw,?_⟩
    unfold auToken
    rw [← auValueEq hwe]
    change some (auProject (iaTerm s) auTxnPath) = some (auProject t auTxnPath)
    congr 1
    have hh (z : Term) (hz : EqE thy.equations thy.sig (atTag role "Terminal" t) (atTag z "Terminal" (iaTerm s))) : auProject (iaTerm s) auTxnPath = auProject t auTxnPath := by
      have hEval : auEval (atTag role "Terminal" t) = auEval (atTag z "Terminal" (iaTerm s)) := Model.eval_sound (iaConstSound _) _ hz
      have hProj : auProject (atTag role "Terminal" t) auTagPath = auProject (atTag z "Terminal" (iaTerm s)) auTagPath := congrArg (fun e => fun n => e (auIdx auTagPath n)) hEval
      simpa only [auTagPath,List.cons_append,List.nil_append,atTag,auProjectPair,if_true] using hProj.symm
    exact htag.elim (hh _) (hh _)
  refine ⟨a,ha,?_⟩
  rcases atCommitRuleOrigin r hR g hg hn with ⟨hcase,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hg'⟩
  · apply conclusion (by rcases hcase with rfl | rfl <;> decide +kernel)
    exact Or.inl (iaFactArgEq hge (i := 2) rfl rfl)
  · exact conclusion (by decide +kernel) (Or.inr (iaFactArgEq hge (i := 2) rfl rfl))
  · rcases hg' with rfl | rfl
    · exact False.elim (atDifferentCommitTag (iaFactArgEq hge (i := 2) rfl (show ((atIssuerCommitsCard Term.var).subst s).args[2]? = some (atTag (exP "Card") "Issuer" (atIssuerCommitTxn s)) from rfl)))
    · exact False.elim (atDifferentCommitTag (iaFactArgEq hge (i := 2) rfl (show ((atIssuerCommitsTerminal Term.var).subst s).args[2]? = some (atTag (exP "Terminal") "Issuer" (atIssuerCommitTxn s)) from rfl)))

theorem auFreshRuleData : ∀ {S U ρ σ}, LStep thy.equations thy.sig thy.protocol S ρ U → (freshRule.subst σ) ∈ gri thy.sig {freshRule} → ρ = freshRule.subst σ → ∃ x, NewFresh (S : Multiset Fact) (U : Multiset Fact) x := by
  intro S U ρ σ hst h hf
  subst ρ
  obtain ⟨r,hr,_,_,_,hu,_,_⟩ := hst
  refine ⟨σ ⟨"x",.fresh⟩,?_⟩
  rw [newFresh_iff]
  have he : (U : Multiset Fact) = ↑S + {frFact (σ ⟨"x",.fresh⟩)} := by
    simpa [freshRule,lfacts,frFact,Fact.subst] using hu
  rw [he,Multiset.add_comm,Multiset.add_sub_cancel_right]

theorem auSubstFlow : ∀ (v : Nat → Bool) {r : Rule}, auFlow r → ∀ σ : Subst, auCount v (r.subst σ).concs + auCount v (r.subst σ).acts ≤ auCount v (lfacts (r.subst σ).prems) := by
  classical
  intro v r hr σ
  rw [← auCountAdd]
  change auCount v (r.concs.map (Fact.subst σ) + r.acts.map (Fact.subst σ)) ≤ auCount v (lfacts (r.prems.map (Fact.subst σ)))
  rw [← Multiset.map_add,lfacts_map_subst,auCountSpec,auCountSpec]
  unfold auSpecCount
  rw [Multiset.countP_eq_card_filter,Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.filter_le_filter _ hr)

theorem auEarlierLists : ∀ {S l ns rs i T P r t}, iaRecordedRun S l ns rs → thy.Admissible (Trace.ofLists l) → iaAtList l i (atTriple "Commit" T P (atTag r "Terminal" t)) → (∀ (u : Dom thy.sig .msg) j, iaAt (Trace.ofLists l) ((i : Rat)+1) (iaUnary "Honest" u.1) → ¬ iaAt (Trace.ofLists l) j (iaUnary "Compromise" u.1)) → ∃ j, iaAt (Trace.ofLists l) j (atTriple "Running" P T (atTag r "Terminal" t)) ∧ j < (i : Rat)+1 := by
  intro S l ns rs i T P r t hrec had hc hn
  have hi : i+1 ≤ l.length := by
    obtain ⟨a,ha,_⟩ := hc
    have := (List.getElem?_eq_some_iff.mp ha).1
    omega
  obtain ⟨Q,nq,hQ⟩ := auGetRunPrefix (iaRecordedErase hrec) (i+1) hi
  obtain ⟨j,hj⟩ := atAgreement (Theory.traces_of_run hQ) (auAdmissiblePrefix l (i+1) had) (auTakeContains hc) (fun u j hu hj => hn u j (auAtTake _ hu).1 (auAtTake _ hj).1)
  obtain ⟨hj',hle⟩ := auAtTake (i+1) hj
  have hle' : j ≤ (i : Rat)+1 := by simpa using hle
  refine ⟨j,hj',Rat.lt_of_le_of_ne hle' ?_⟩
  intro he
  rw [he] at hj'
  obtain ⟨k,hk,hg⟩ := iaAJTraceList (Trace.ofLists_toList _) hj'
  have hk' : (i : Rat) = (k : Rat) := Rat.add_right_cancel 1 hk
  have hk'' : i = k := Rat.natCast_inj.mp hk'
  subst k
  exact auNoSameRow hrec hc hg rfl rfl

theorem auUniqueLists : ∀ {S l ns rs i j T P U Q r t}, iaRecordedRun S l ns rs → (∀ v, auHistory v l ≤ 1) → iaAtList l i (atTriple "Commit" T P (atTag r "Terminal" t)) → iaAtList l j (atTriple "Commit" U Q (atTag r "Terminal" t)) → i = j := by
  intro S l ns rs i j T P U Q r t hr hbound hi hj
  by_contra hne
  obtain ⟨a,ha,hA⟩ := auCommitRow hr hi
  obtain ⟨b,hb,hB⟩ := auCommitRow hr hj
  have h := auHistoryPositive _ _ _ _ _ _ ha hb hA hB hne
  have hb := hbound (auProject t auTxnPath)
  omega

theorem auHistorySnoc : ∀ (v : Nat → Bool) (l : List (List Fact)) (a : List Fact), auHistory v (l ++ [a]) = auHistory v l + auCount v (a : Multiset Fact) := by
  intro v l a
  simp [auHistory,List.sum_append]

theorem auOrderedAgreement : ∀ {n : Nat} {tr : Trace n} {q : Rat} {T P r t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr q (atTriple "Commit" T P (atTag r "Terminal" t)) → (∀ (u : Dom thy.sig .msg) j, iaAt tr q (iaUnary "Honest" u.1) → ¬ iaAt tr j (iaUnary "Compromise" u.1)) → ∃ j, iaAt tr j (atTriple "Running" P T (atTag r "Terminal" t)) ∧ j < q := by
  intro n tr q T P r t ht had hc hn
  obtain ⟨S,l,ns,hr,ha⟩ := (Theory.traces_iff_run _ _).mp ht
  have hlen := congrArg List.length ha
  simp only [Vector.length_toList,List.length_map] at hlen
  subst n
  have hEq : tr = Trace.ofLists l := Vector.toList_inj.mp (ha.trans (Trace.ofLists_toList _).symm)
  subst tr
  obtain ⟨i,rfl,hi⟩ := iaAJTraceList ha hc
  obtain ⟨rs,hrs⟩ := iaRecordRun hr
  exact auEarlierLists hrs had hi hn

theorem auStepBudget : ∀ {S U ρ}, LStep thy.equations thy.sig thy.protocol S ρ U → (∀ x, ¬ NewFresh ↑S ↑U x) → ∀ v, auCount v (U : Multiset Fact) + auCount v ρ.acts ≤ auCount v (S : Multiset Fact) := by
  intro S U ρ hst hnf v
  have hj := hst
  obtain ⟨_, ⟨r,hr,σ,hσ,rfl⟩,_,he,hfr,hu,hle,_⟩ := hj
  have hR : r ∈ thy.protocol := by
    rcases hr with hp | hf
    · exact hp
    · have hh : r = freshRule := hf
      subst r
      have hg : freshRule.subst σ ∈ gri thy.sig {freshRule} := ⟨freshRule,rfl,σ,hσ,rfl⟩
      obtain ⟨x,hx⟩ := auFreshRuleData hst hg (hfr hg)
      exact (hnf x hx).elim
  have hb := auSubstFlow v (auFlowAll r hR).1 σ
  rw [← auCountEq v he.2.2.2, ← auCountEq v he.2.2.1, ← auCountEq v (auLfactsEq he.2.1)] at hb
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hu
  rw [hu,auCountAdd]
  have hsub : auCount v ((↑S : Multiset Fact) - lfacts ρ.prems) = auCount v (S : Multiset Fact) - auCount v (lfacts ρ.prems) := Multiset.countP_sub hle _
  have hc : auCount v (lfacts ρ.prems) ≤ auCount v (S : Multiset Fact) := by
    simp only [auCount,Multiset.countP_eq_card_filter]
    exact Multiset.card_le_card (Multiset.filter_le_filter _ hle)
  omega

theorem auHistoryInvariant : ∀ {S l ns}, Run thy.equations thy.sig thy.protocol S l ns → ∀ v, auCount v (S : Multiset Fact) + auHistory v l ≤ auCredit v ns := by
  intro S l ns hr
  induction hr with
  | nil => intro v; simp [auCount,auHistory]
  | @step S l ns ρ U a hr hst ha hnf ih =>
    intro v
    have hh := auStepBudget hst hnf v
    rw [ha] at hh
    rw [auHistorySnoc]
    have hi := ih v
    omega
  | @fresh S l ns ρ U a x hr hst ha hx hns ih =>
    intro v
    rcases iaLStepFreshCases hst with hh | ⟨name,_,hact,_,he⟩
    · exact (hst.not_newFresh hh x hx).elim
    · rw [newFresh_iff,he,Multiset.add_comm,Multiset.add_sub_cancel_right] at hx
      have hxe : exF name = x := by simpa [frFact] using Multiset.singleton_inj.mp hx
      subst x
      rw [auHistorySnoc,← ha,hact,he,auCountAdd,auCreditCons _ _ _ hns]
      have hi := ih v
      have hz : auCount v 0 = 0 := Multiset.countP_zero _
      omega

theorem auCommitUnique : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {T P U Q r t : Term}, thy.Traces tr → iaAt tr i (atTriple "Commit" T P (atTag r "Terminal" t)) → iaAt tr j (atTriple "Commit" U Q (atTag r "Terminal" t)) → i = j := by
  intro n tr i j T P U Q r t ht hi hj
  obtain ⟨S,l,ns,hr,ha⟩ := (Theory.traces_iff_run _ _).mp ht
  obtain ⟨rs,hrec⟩ := iaRecordRun hr
  obtain ⟨a,rfl,hA⟩ := iaAJTraceList ha hi
  obtain ⟨b,rfl,hB⟩ := iaAJTraceList ha hj
  have hb (v : Nat → Bool) : auHistory v l ≤ 1 := by
    have h := auHistoryInvariant hr v
    have hh : auCredit v ns ≤ 1 := by unfold auCredit; split <;> omega
    omega
  rw [auUniqueLists hrec hb hA hB]

def aiTerminalRun (s : Subst) : Fact := atTriple "Running" (iaPubV s "Terminal") (iaPubV s "Issuer") (atTag (exP "Terminal") "Issuer" (iaNoCopyReadyTxn s))
def aiCardRun (s : Subst) : Fact := atTriple "Running" (iaFreshV s "PAN") (iaPubV s "Issuer") (atTag (exP "Card") "Issuer" (atCardTxn s))
def aiMatch (s a : Subst) : Prop := iaPubV s "Issuer" = iaPubV a "Issuer" ∧ iaPubV s "Terminal" = iaPubV a "Terminal" ∧ iaPubV s "CA" = iaPubV a "CA" ∧ EqE thy.equations thy.sig (atIssuerCommitTxn s) (iaNoCopyReadyTxn a)
def aiReadyData {n : Nat} (tr : Trace n) (rs : List Rule) (s : Subst) : Prop :=
  ∃ (P : List Fact) (pre : List (List Fact)) (ns : List Term) (ls : List Rule) (ρ : Rule) (a : Subst),
    iaAJPrefix tr rs P pre ns ls ∧ ρ ∈ rs ∧ a.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (rule_Terminal_Receives_AC_NoCopyIAD_C8.subst a) ∧ aiMatch s a ∧
    iaKnowE P (iaNoCopyACInput a) ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaACResponseInst a) u)

theorem aiActionTransport : ∀ {n : Nat} {tr : Trace n} {q : Rat} {B P t B' P' t' : Term}, Fact.EqE thy.equations thy.sig (atTriple "Commit" B P t) (atTriple "Commit" B' P' t') → iaAt tr q (atTriple "Running" P' B' t') → iaAt tr q (atTriple "Running" P B t) := by
  intro n tr q B P t B' P' t' he h
  exact iaAtCong (g := atTriple "Running" P' B' t') ⟨rfl,.cons (iaFactArgEq he (i := 1) rfl rfl) (.cons (iaFactArgEq he (i := 0) rfl rfl) (.cons (iaFactArgEq he (i := 2) rfl rfl) .nil))⟩ h

theorem aiProcessOrigin : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls s}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (atIssuerCommitPrem s) u) → ∃ (P : List Fact) (p : List (List Fact)) (np : List Term) (lp : List Rule) (b : Subst) (m : Bool), iaAJPrefix tr rs P p np lp ∧ b.valuation thy.sig ∧ EqE thy.equations thy.sig (iaPubV s "Issuer") (iaPubV b "Issuer") ∧ EqE thy.equations thy.sig (iaPubV s "Terminal") (iaPubV b "Terminal") ∧ EqE thy.equations thy.sig (atIssuerCommitTxn s) (atIssuerTxn b (atIssuerMode m b) (iaMsgV b "X")) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (atBankCheckedData b (atIssuerMode m b) (atIssuerEnc m b)) u := by
  intro n tr rs S pre ns ls s hp hf
  obtain ⟨P,p,np,lp,ρ,r,b,g,hP,hρ,hr,hb,he,hg,hfg,hprem,hfr⟩ := atLookup hp (by change "Issuer_Commits" ∈ atBankNames; decide) hf
  change r ∈ [rule_Issuer_Processes_CVM_NotOnlinePIN,rule_Issuer_Processes_CVM_OnlinePIN] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  have hmode : ∃ m, r = atIssuerProc m := hr.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨m,rfl⟩ := hmode
  have hg' : g.subst b = atBankReturnData b (atIssuerMode m b) := by
    cases m <;> simp [atIssuerProc,rule_Issuer_Processes_CVM_NotOnlinePIN,rule_Issuer_Processes_CVM_OnlinePIN] at hg <;> subst g <;> rfl
  rw [hg'] at hfg
  refine ⟨P,p,np,lp,b,m,hP,hb,iaFactArgEq hfg (i := 0) rfl rfl,iaFactArgEq hfg (i := 1) rfl rfl,iaFactArgEq hfg (i := 2) rfl rfl,?_⟩
  cases m
  · exact hprem (atBankCheckedData Term.var (atIssuerMode false Term.var) (atIssuerEnc false Term.var)) (by decide +kernel)
  · exact hprem (atBankCheckedData Term.var (atIssuerMode true Term.var) (atIssuerEnc true Term.var)) (by decide +kernel)

theorem aiIssuerGood : ∀ s : Subst, s.valuation thy.sig → iaGoodMsg (atIssuerCommitTxn s) := by
  intro s hs
  change iaGoodMsg ((atIssuerCommitTxn Term.var).subst s)
  apply iaAJGoodSubst _ hs rfl
  simp [atIssuerCommitTxn,iaTxn,iaCardX,iaPubV,iaFreshV,iaMsgV,exAIP,exB,msPair,exP,thy,Term.wellSorted]

theorem aiRequestOrigin : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f T I ch txn}, iaAJPrefix tr rs S pre ns ls → f.symbol.name = "Recv" → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → atWSFact f → atReqShape f ch txn → f.args[0]? = some T → f.args[1]? = some I → ∃ (P : List Fact) (p : List (List Fact)) (np : List Term) (lp : List Rule) (s : Subst), iaAJPrefix tr rs P p np lp ∧ s.valuation thy.sig ∧ EqE thy.equations thy.sig T (iaPubV s "Terminal") ∧ EqE thy.equations thy.sig I (iaPubV s "Issuer") ∧ EqE thy.equations thy.sig txn (iaMsgV s "transaction") ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig (atTermProcessed s) u) := by
  intro n tr rs S pre ns ls f T I ch txn hp hn hf hw ⟨htag,hch,ht⟩ hT hI
  obtain ⟨P,p,np,lp,hP,hS⟩ := atRecvLookup hp hn hf
  obtain ⟨Q,q,nq,lq,a,hQ,ha,h⟩ := atSendLink hP rfl hS
  have hws := atBankEnvelopeWS a ha
  rcases h with ⟨he,hready⟩ | ⟨he,_⟩
  · exact ⟨Q,q,nq,lq,a,hQ,ha,iaFactArgEq he (i := 0) hT rfl,iaFactArgEq he (i := 1) hI rfl,atSelectEq (f := atNetRename "Send" f) (i := 3) (bs := [false]) hw hws.1 he ht rfl,hready⟩
  · have hbad := atSelectEq (f := atNetRename "Send" f) (i := 2) (bs := [true]) hw hws.2.1 he htag (show atSelect (atResp a) 2 [true] = some (exP "2") from rfl)
    have heq := iaConstInject hbad
    contradiction

theorem aiCheckedOrigin : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls} {b : Subst} {m : Bool}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (atBankCheckedData b (atIssuerMode m b) (atIssuerEnc m b)) u) → ∃ (P : List Fact) (p : List (List Fact)) (np : List Term) (lp : List Rule) (f : Fact) (T I ch txn : Term), iaAJPrefix tr rs P p np lp ∧ f.symbol.name = "Recv" ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig f u) ∧ atWSFact f ∧ atReqShape f ch txn ∧ f.args[0]? = some T ∧ f.args[1]? = some I ∧ EqE thy.equations thy.sig (iaPubV b "Terminal") T ∧ EqE thy.equations thy.sig (iaPubV b "Issuer") I ∧ EqE thy.equations thy.sig (atIssuerTxn b (atIssuerMode m b) (iaMsgV b "X")) txn := by
  intro n tr rs S pre ns ls b m hp hf
  obtain ⟨P,p,np,lp,ρ,r,s,g,hP,hρ,hr,hs,he,hg,hfg,hm,hfr⟩ := atLookup hp (by change "Issuer_Checked_AC" ∈ atBankNames; decide) hf
  have hrc : r = rule_Issuer_Receives_CopyIAD_AC ∨ r = rule_Issuer_Receives_NoCopyIAD_AC := by simpa [atBankCheckedData,iaTermStageFact,atBankProd] using hr
  rcases hrc with rfl | rfl <;> simp [rule_Issuer_Receives_CopyIAD_AC,rule_Issuer_Receives_NoCopyIAD_AC] at hg <;> subst g
  all_goals
    obtain ⟨u,hu,hpu⟩ := hm _ (Multiset.mem_coe.mpr List.mem_cons_self)
    refine ⟨P,p,np,lp,_,iaPubV s "Terminal",iaPubV s "Issuer",iaMsgV s "channelID",_,hP,rfl,⟨u,hu,hpu⟩,?_,⟨rfl,rfl,rfl⟩,rfl,rfl,iaFactArgEq hfg (i := 1) rfl rfl,iaFactArgEq hfg (i := 0) rfl rfl,iaFactArgEq hfg (i := 2) rfl rfl⟩
    first
    | exact atRuleWS (r := rule_Issuer_Receives_CopyIAD_AC) (by simp [thy]) hs (Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr List.mem_cons_self)))
    | exact atRuleWS (r := rule_Issuer_Receives_NoCopyIAD_AC) (by simp [thy]) hs (Multiset.mem_add.mpr (.inl (Multiset.mem_coe.mpr List.mem_cons_self)))

theorem aiProcessedOrigin : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls} {s : Subst}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (atTermProcessed s) u) → ∃ (P : List Fact) (p : List (List Fact)) (np : List Term) (lp : List Rule) (f : Fact), iaAJPrefix tr rs P p np lp ∧ f.symbol.name = "Terminal_Ready_For_CVM_C8" ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig f u) ∧ iaAcceptIdentityTransport (atTermProcessed s) f := by
  intro n tr rs S pre ns ls s hp hf
  obtain ⟨P,p,np,lp,ρ,r,a,g,hP,hρ,hr,ha,he,hg,hfg,hm,hfr⟩ := atLookup hp (by change "Terminal_Processed_CVM_C8" ∈ atBankNames; decide) hf
  change r ∈ [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8] at hr
  obtain ⟨f,hf,hn,ht⟩ := iaProcessedPreservesIDs (σ := a) hr hg
  exact ⟨P,p,np,lp,f.subst a,hP,hn,hm f hf,iaTransportTrans (iaFactTransport hfg _) ht⟩

theorem aiOnceTime : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {u : Term}, thy.Admissible tr → iaGoodMsg u → iaAt tr i (iaUnary "Once" u) → iaAt tr j (iaUnary "Once" u) → i = j := by
  intro n tr i j u had hu hi hj
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  have h := had restriction_once (by simp [thy]) θ
  have h' := h ⟨u, hu⟩ (exTime i) (exTime j)
  let η := (((θ.upd ⟨"a",.msg⟩ ⟨u,hu⟩).upd ⟨"i",.temp⟩ (exTime i)).upd ⟨"j",.temp⟩ (exTime j))
  have hi' : η.time "i" = i := Valuation.time_of_eq rfl
  have hj' : η.time "j" = j := Valuation.time_of_eq rfl
  change (iaAt tr (η.time "i") (iaUnary "Once" u) ∧ iaAt tr (η.time "j") (iaUnary "Once" u)) → η.time "i" = η.time "j" at h'
  rw [hi',hj'] at h'
  exact h' ⟨hi,hj⟩

theorem aiRecordedLength : ∀ {S pre ns rs}, iaRecordedRun S pre ns rs → pre.length = rs.length := by
  intro S pre ns rs h
  induction h <;> simp_all

theorem aiReadyOrigin : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f s d}, iaAJPrefix tr rs S pre ns ls → f.symbol.name = "Terminal_Ready_For_CVM_C8" → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → iaAcceptIdentityTransport (atTermProcessed s) f → EqE thy.equations thy.sig (atIssuerCommitTxn d) (iaMsgV s "transaction") → ∃ (P : List Fact) (p : List (List Fact)) (np : List Term) (lp : List Rule) (ρ : Rule) (a : Subst), iaAJPrefix tr rs P p np lp ∧ ρ ∈ rs ∧ a.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (rule_Terminal_Receives_AC_NoCopyIAD_C8.subst a) ∧ iaAcceptIdentityTransport (atTermProcessed s) (iaReadyNoCopyFact a) ∧ iaKnowE P (iaNoCopyACInput a) ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaACResponseInst a) u) := by
  intro n tr rs S pre ns ls f s d hp hn hf ht hd
  obtain ⟨P,p,np,lp,ρ,r,a,g,hP,hρ,hr,ha,he,hg,hfg,hm,hfr⟩ := atLookup hp (by simp [hn,atBankNames]) hf
  have hr' : r = rule_Terminal_Receives_AC_CopyIAD_C8 ∨ r = rule_Terminal_Receives_AC_NoCopyIAD_C8 := by simpa [hn,atBankProd] using hr
  have ht' := iaTransportTrans ht (iaFactTransport hfg _)
  rcases hr' with rfl | rfl
  · simp only [rule_Terminal_Receives_AC_CopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
    subst g
    obtain ⟨tx,htx,heq⟩ := iaTransportField (i := 8) ht' (by decide) (show (atTermProcessed s).args[8]? = some (iaMsgV s "transaction") from rfl)
    cases htx
    have hm := Model.eval_sound exModelSound (fun _ _ => false) (hd.trans heq)
    change exEvalModel.eval _ (exB _ (exB exAIP _)) = exEvalModel.eval _ (exB _ (exB (exB _ (exP "CopyIAD")) _)) at hm
    have hh := (iaModelPairArgs (iaModelPairArgs (iaModelPairArgs hm).2).1).2
    have hh' := congrFun hh 11
    change false = true at hh'
    contradiction
  · simp only [rule_Terminal_Receives_AC_NoCopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
    subst g
    refine ⟨P,p,np,lp,ρ,a,hP,hρ,ha,he,ht',?_,hm (iaACResponseInst Term.var) (by decide +kernel)⟩
    exact iaInKnowledgeSource (iaRecordedErase hP.2.2) (hm (exIn (iaNoCopyACInput Term.var)) (by decide +kernel))

theorem aiIssuerReadyLink : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls s}, iaAJPrefix tr rs S pre ns ls → s.valuation thy.sig → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (atIssuerCommitPrem s) u) → ∃ (P : List Fact) (p : List (List Fact)) (np : List Term) (lp : List Rule) (ρ : Rule) (a : Subst), iaAJPrefix tr rs P p np lp ∧ ρ ∈ rs ∧ a.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (rule_Terminal_Receives_AC_NoCopyIAD_C8.subst a) ∧ iaPubV s "Issuer" = iaPubV a "Issuer" ∧ iaPubV s "Terminal" = iaPubV a "Terminal" ∧ EqE thy.equations thy.sig (atIssuerCommitTxn s) (iaNoCopyReadyTxn a) ∧ iaKnowE P (iaNoCopyACInput a) ∧ (∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaACResponseInst a) u) := by
  intro n tr rs S pre ns ls s hp hs hf
  obtain ⟨P,p,np,lp,b,m,hP,hb,hI,hT,hTxn,hf⟩ := aiProcessOrigin hp hf
  obtain ⟨Q,q,nq,lq,f,T,I,ch,txn,hQ,hn,hf,hw,hshape,hT0,hI0,hT1,hI1,he⟩ := aiCheckedOrigin hP hf
  obtain ⟨R,r,nr,lr,d,hR,hd,hT2,hI2,he',hfp⟩ := aiRequestOrigin hQ hn hf hw hshape hT0 hI0
  obtain ⟨U,u,nu,lu,g,hU,hn,hg,htrans⟩ := aiProcessedOrigin hR hfp
  have htxn := hTxn.trans (he.trans he')
  obtain ⟨V,v,nv,lv,ρ,a,hV,hρ,ha,hrow,htrans,hk,hac⟩ := aiReadyOrigin hU hn hg htrans htxn
  have hT3 : EqE thy.equations thy.sig (iaPubV d "Terminal") (iaPubV a "Terminal") := htrans 0 (by decide)
  have hI3 : EqE thy.equations thy.sig (iaPubV d "Issuer") (iaPubV a "Issuer") := htrans 1 (by decide)
  have he'' : EqE thy.equations thy.sig (iaMsgV d "transaction") (iaNoCopyReadyTxn a) := htrans 8 (by decide)
  exact ⟨V,v,nv,lv,ρ,a,hV,hρ,ha,hrow,iaPubValInject hs ha rfl rfl (hI.trans (hI1.trans (hI2.trans hI3))),iaPubValInject hs ha rfl rfl (hT.trans (hT1.trans (hT2.trans hT3))),htxn.trans he'',hk,hac⟩

theorem aiCAProtocol : ∀ r ∈ thy.rules, ∀ f ∈ r.concs, f.symbol.name = "IssuingCA" → r = rule_Create_Issuer ∧ f = ⟨⟨"IssuingCA",true,2⟩,[iaVar "Issuer" .pub,iaVar "CA" .pub]⟩ := by
  intro r hr
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  repeat' rcases hr with hr | hr
  all_goals decide +kernel

theorem aiReadyTxnGood : ∀ a : Subst, a.valuation thy.sig → iaGoodMsg (iaNoCopyReadyTxn a) := by
  intro a ha
  exact ⟨⟨rfl,Term.ground_subst ha.1 (iaNoCopyReadyTxn Term.var)⟩,iaNoCopyReadySorted a ha⟩

theorem aiCAProducer : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ f ∈ r.concs, f.symbol.name = "IssuingCA" → r = rule_Create_Issuer ∧ f = ⟨⟨"IssuingCA",true,2⟩,[iaVar "Issuer" .pub,iaVar "CA" .pub]⟩ := by
  intro r hr
  rcases hr with h | h
  · rcases Theory.mem_allRules.mp h with h | rfl | rfl | rfl | rfl | ⟨sym,hsym,rfl⟩
    · exact aiCAProtocol r h
    all_goals
      intro f hf hn
      simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hf
      subst f
      first | contradiction | simp [kFact] at hn
  · rw [Set.mem_singleton_iff] at h
    subst r
    decide +kernel

theorem aiTerminalBranch : ∀ {n : Nat} {tr : Trace n} {S pre ns rs ρ} {a s : Subst}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → ρ ∈ rs → ρ.EqE thy.equations thy.sig (rule_Terminal_Receives_AC_NoCopyIAD_C8.subst a) → s.valuation thy.sig → a.valuation thy.sig → iaPubV s "Terminal" = iaPubV a "Terminal" → iaPubV s "Issuer" = iaPubV a "Issuer" → EqE thy.equations thy.sig (atIssuerCommitTxn s) (iaNoCopyReadyTxn a) → ∃ j, iaAt tr j (atTriple "Running" (iaPubV s "Terminal") (iaPubV s "Issuer") (atTag (exP "Terminal") "Issuer" (atIssuerCommitTxn s))) := by
  intro n tr S pre ns rs ρ a s htr hrun hρ he hs ha hT hI ht
  obtain ⟨j,hj⟩ := atRecordedAction hrun hρ he (f := aiTerminalRun Term.var) (by decide +kernel)
  have hj' : iaAt tr ((j : Rat)+1) (aiTerminalRun a) := iaAtListToTrace htr hj
  have htag := atPairTyped ⟨atPublicGood "Terminal",atPublicGood "Terminal",EqE.refl _⟩ (atPairTyped ⟨atPublicGood "Issuer",atPublicGood "Issuer",EqE.refl _⟩ ⟨aiIssuerGood s hs,aiReadyTxnGood a ha,ht⟩)
  exact ⟨_,iaAtCong (g := aiTerminalRun a) ⟨rfl,.cons (.of_eq hT) (.cons (.of_eq hI) (.cons htag.2.2 .nil))⟩ hj'⟩

theorem aiRecordCA : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls a}, iaAJPrefix tr rs S pre ns ls → a.valuation thy.sig → EqE thy.equations thy.sig (iaAIP a) exAIP → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaACResponseInst a) u) → ∃ (P : List Fact) (p : List (List Fact)) (np : List Term) (lp : List Rule), iaAJPrefix tr rs P p np lp ∧ iaBinaryE P "IssuingCA" (iaPubV a "Issuer") (iaPubV a "CA") := by
  intro n tr rs S pre ns ls s hS hs hAIP hin
  have hn0 : "Terminal_Sent_GenerateAC_C8" ∈ iaTermStages := by decide
  obtain ⟨Q,preQ,nsQ,lsQ,acts,post,ρ,R,a,hQ,_,_,hR,ha,_,⟨g,hg,he⟩,_,hp,_⟩ := iaAJTermStageLookup hS (f := iaACResponseInst s) hn0 hin
  change R ∈ [rule_Terminal_Sends_GenerateAC_C8] at hR
  simp only [List.mem_singleton] at hR
  subst R
  have hn := (congrArg FactSymbol.name he.1).symm
  simp only [rule_Terminal_Sends_GenerateAC_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · simp [iaACResponseInst,iaTermStageFact] at hn
  · have hEa : EqE thy.equations thy.sig (iaMsgV a "AIP") exAIP := (iaFactArgEq he (i := 5) rfl rfl).symm.trans hAIP
    have hn1 : "Terminal_Ready_For_Cryptogram_C8" ∈ iaTermStages := by decide
    obtain ⟨P,preP,nsP,lsP,acts',post',ρ',R,r,hP,hpre,_,hR,hr,_,⟨g,hg,hEq⟩,hacts,hpm,_⟩ := iaAJTermStageLookup hQ (f := iaReadyCrypt a) hn1 (hp (iaReadyCrypt Term.var) (by decide +kernel))
    change R ∈ [rule_Terminal_Receives_Records_LocalAuth_C8,rule_Terminal_Receives_Records_NoLocalAuth_C8] at hR
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
    rcases hR with rfl | rfl
    · simp only [rule_Terminal_Receives_Records_LocalAuth_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      obtain ⟨ht,hi,hca,hp,hki,_⟩ := iaTermRecordFields hs ha hr he hEq
      refine ⟨P,preP,nsP,lsP, hP,?_⟩
      rw [hi,hca]
      exact hpm ⟨⟨"IssuingCA",true,2⟩,[iaVar "Issuer" .pub,iaVar "CA" .pub]⟩ (by decide +kernel)
    · simp only [rule_Terminal_Receives_Records_NoLocalAuth_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      have hh : EqE thy.equations thy.sig (iaMsgV a "AIP") (iaRecAIP r "NoLocalAuth") := iaFactArgEq hEq (i := 4) rfl rfl
      exact (iaPairDifferentHead (by decide : Const.pub "LocalAuth" ≠ .pub "NoLocalAuth") (hEa.symm.trans hh)).elim

theorem aiReadyAIP : ∀ {s a : Subst}, s.valuation thy.sig → a.valuation thy.sig → EqE thy.equations thy.sig (atIssuerCommitTxn s) (iaNoCopyReadyTxn a) → iaFreshV s "PAN" = iaFreshV a "PAN" ∧ EqE thy.equations thy.sig (iaAIP a) exAIP := by
  intro s a hs ha h
  obtain ⟨hpan,ht⟩ := iaPeelPair (show iaTypedEq (atIssuerCommitTxn s) (iaNoCopyReadyTxn a) from ⟨aiIssuerGood s hs,aiReadyTxnGood a ha,h⟩)
  exact ⟨iaFreshValInject hs ha rfl rfl hpan.2.2,(iaPeelPair ht).1.2.2.symm⟩

theorem aiIssuerNoComp : ∀ {n : Nat} {tr : Trace n} {q : Rat} {s : Subst}, s.valuation thy.sig → (∀ f ∈ rule_Issuer_Commits.acts, iaAt tr q (f.subst s)) → (∀ (u : Dom thy.sig .msg) j, iaAt tr q (iaUnary "Honest" u.1) → ¬ iaAt tr j (iaUnary "Compromise" u.1)) → iaAJNoComp tr s := by
  intro n tr q s hs hact hnc v hv
  have hm : iaUnary "Honest" (Term.var v) ∈ rule_Issuer_Commits.acts := by
    simp only [iaIDs,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide +kernel
  have hgood := iaAJTermVarGood s v hs (by
    simp only [iaIDs,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> rfl)
  intro j hj
  exact hnc ⟨s v,hgood⟩ j (hact _ hm) hj

theorem aiCASource : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls I C}, iaAJPrefix tr rs S pre ns ls → iaBinaryE S "IssuingCA" I C → ∃ (i : Nat) (ρ : Rule) (s : Subst), rs[i]? = some ρ ∧ s.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (rule_Create_Issuer.subst s) ∧ EqE thy.equations thy.sig C (iaPubV s "CA") ∧ iaAt tr ((i : Rat)+1) (iaUnary "Once" I) := by
  intro n tr rs S pre ns ls I C hp h
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨P,p,np,acts,post,l,tail,ρ,r,s,hp',hl,hrec,hr,hs,hrow,⟨g,hg,hfg⟩,hacts,hm,hfr,_⟩ := iaRecordedSource hp.2.2 f hf
  have h := he.trans hfg
  have hn : g.symbol.name = "IssuingCA" := (congrArg FactSymbol.name h.1).symm
  obtain ⟨rfl,rfl⟩ := aiCAProducer r hr g hg hn
  have hI : EqE thy.equations thy.sig I (iaPubV s "Issuer") := iaFactArgEq h (i := 0) rfl rfl
  have hC : EqE thy.equations thy.sig C (iaPubV s "CA") := iaFactArgEq h (i := 1) rfl rfl
  have hget : rs[p.length]? = some ρ := by
    obtain ⟨rest,hr'⟩ := hp.2.1
    rw [← hr',hl,List.append_assoc,aiRecordedLength hrec,List.getElem?_append_right (by rfl),Nat.sub_self]
    rfl
  have honce : iaUnary "Once" (iaVar "Issuer" .pub) ∈ rule_Create_Issuer.acts := by decide +kernel
  have hact := iaActRowToListAt (pre := p) (post := post) hacts honce
  rw [← hp'] at hact
  have hout : iaAt tr ((p.length : Rat)+1) (iaUnary "Once" (iaPubV s "Issuer")) := (iaPrefixActionOnTrace hp.1 hact).2
  exact ⟨p.length,ρ,s,hget,hs,hrow,hC,iaAtCong (g := iaUnary "Once" (iaPubV s "Issuer")) ⟨rfl,.cons hI .nil⟩ hout⟩

theorem aiTaggedFromReady : ∀ {n : Nat} {tr : Trace n} {F whole nn rs S pre ns ls} {a : Subst}, thy.Admissible tr → iaRecordedRun F whole nn rs → iaAJPrefix tr rs S pre ns ls → a.valuation thy.sig → iaAJNoComp tr a → EqE thy.equations thy.sig (iaAIP a) exAIP → iaKnowE S (iaNoCopyACInput a) → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaACResponseInst a) u) → ∃ d : Term, EqE thy.equations thy.sig (iaMsgV a "SKi") (exKI d) ∧ (iaAugEv (iaAJConst rs a) d).1.1.2.2.2 = true ∧ iaAJWorldKnown (iaAJConst rs a) rs (iaNoCopyACInput a) := by
  intro n tr F whole nn rs S pre ns ls a had hrun hP ha hno hAIP hk hr
  have hworld : iaAJStepLicense tr rs (iaAJConst rs a) (iaAJWorldSeed (iaAJConst rs a) rs) := iaAJWorldLicense hrun hno
  obtain ⟨Q,pQ,nQ,lQ,r,hQ,hrv,hTm,hIss,hCA,hPan,hKey,hRead,hCert,hRec,hSig2,hSig4⟩ := iaAJRecordData hP had ha hAIP hr
  let c := iaAJConst rs a
  have hrec : iaAJWorldKnown c rs (iaAJRecInput r) := iaAJKnowState (iaAJRunLicensed hworld hQ) hRec
  obtain ⟨b,hb,hqc,hbtag⟩ := iaAJCardFromCerts hrun hQ hrv hCA hIss hPan hCert hrec hSig2 hSig4
  obtain ⟨R,pR,nR,lR,g,d,hR,hg,hd,hT,hHigh,hK,hBlind,hD,hRr,hGpo⟩ := iaAJTerminalGpoTaggedSource hQ hrv hRead
  have hdtag : (iaAugEv c (iaFreshV d "dT")).1.2 = 2 := by
    have ht' : iaPubV a "Terminal" = iaPubV d "Terminal" := hTm.trans hT
    have hH : iaAJHigh rs a (iaFreshV d "dT") := by
      change iaAJCredUse rs 3 (iaPubV d "Terminal") (iaFreshV d "dT") at hHigh
      change iaAJCredUse rs 3 (iaPubV a "Terminal") (iaFreshV d "dT")
      rwa [ht']
    exact iaAJHighTag (iaAJFrShape d ⟨"dT",.fresh⟩ hd rfl) hH
  have hrSafe : iaAJWorldKnown c rs (iaMsgV g "r") := iaAJGpoSafeR (iaAJKnowState (iaAJRunLicensed hworld hR) hGpo)
  have hrSafe' : iaTagSafe (iaAugEv c (iaMsgV r "r")).1 := (iaAJEvalEqTransfer hRr.symm hrSafe).1
  have hbtag' : (iaAugEv c (iaFreshV b "dC")).1.2 = 1 := hbtag
  have htag : (iaAugEv c (iaTerminalDH g)).1.1.2.2.2 = true :=
    iaAJTagCompute c hqc hBlind hD (by rw [hbtag']; rfl) (by rw [hbtag']; rfl) (by rw [hdtag]; rfl) (by rw [hdtag]; rfl) hrSafe'
  exact ⟨iaTerminalDH g,hKey.trans hK,htag,iaAJKnowState (iaAJRunLicensed hworld hP) hk⟩

theorem aiNoCompTransport : ∀ {n : Nat} {tr : Trace n} {s a : Subst}, iaAJNoComp tr s → iaPubV s "Issuer" = iaPubV a "Issuer" → iaPubV s "Terminal" = iaPubV a "Terminal" → iaPubV s "CA" = iaPubV a "CA" → iaFreshV s "PAN" = iaFreshV a "PAN" → iaAJNoComp tr a := by
  intro n tr s a h hI hT hCA hPAN v hv
  have he : s v = a v := by
    simp only [iaIDs,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hCA
    · exact hI
    · exact hT
    · exact hPAN
  rw [← he]
  exact h v hv

theorem aiIssProtocol : ∀ r ∈ thy.rules, ∀ f ∈ r.concs, f.symbol.name = "IssuingIssuer" → r = rule_Create_Card_C8 ∧ f = ⟨⟨"IssuingIssuer",true,2⟩,[iaVar "PAN" .fresh,iaVar "Issuer" .pub]⟩ := by
  intro r hr
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  repeat' rcases hr with hr | hr
  all_goals decide +kernel

theorem aiIssProducer : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ f ∈ r.concs, f.symbol.name = "IssuingIssuer" → r = rule_Create_Card_C8 ∧ f = ⟨⟨"IssuingIssuer",true,2⟩,[iaVar "PAN" .fresh,iaVar "Issuer" .pub]⟩ := by
  intro r hr
  rcases hr with h | h
  · rcases Theory.mem_allRules.mp h with h | rfl | rfl | rfl | rfl | ⟨sym,hsym,rfl⟩
    · exact aiIssProtocol r h
    all_goals
      intro f hf hn
      simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hf
      subst f
      first | contradiction | simp [kFact] at hn
  · rw [Set.mem_singleton_iff] at h
    subst r
    decide +kernel

theorem aiCAUnique : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls P p np lp I C D}, thy.Admissible tr → iaGoodMsg I → iaAJPrefix tr rs S pre ns ls → iaAJPrefix tr rs P p np lp → iaBinaryE S "IssuingCA" I C → iaBinaryE P "IssuingCA" I D → EqE thy.equations thy.sig C D := by
  intro n tr rs S pre ns ls P p np lp I C D had hg hS hP hC hD
  obtain ⟨i,ρ,s,hi,hs,hρ,hCs,hI⟩ := aiCASource hS hC
  obtain ⟨j,τ,d,hj,hd,hτ,hDd,hJ⟩ := aiCASource hP hD
  have hij : i = j := Rat.natCast_inj.mp (Rat.add_right_cancel 1 (aiOnceTime had hg hI hJ))
  subst j
  have hrt := Option.some.inj (hi.symm.trans hj)
  subst τ
  have hrow := hρ.symm.trans hτ
  let f : Fact := ⟨⟨"IssuingCA",true,2⟩,[iaVar "Issuer" .pub,iaVar "CA" .pub]⟩
  have hf : f ∈ rule_Create_Issuer.concs := by decide +kernel
  obtain ⟨g,hg,hfg⟩ := hrow.2.2.2.mem (Multiset.mem_map_of_mem (Fact.subst s) hf)
  rw [Rule.subst_concs,Multiset.mem_map] at hg
  obtain ⟨g,hg,rfl⟩ := hg
  have hn : g.symbol.name = "IssuingCA" := (congrArg FactSymbol.name hfg.1).symm
  have hgg := (aiCAProtocol rule_Create_Issuer (by simp [thy]) g hg hn).2
  subst g
  exact hCs.trans ((iaFactArgEq hfg (i := 1) rfl rfl).trans hDd.symm)

theorem aiFreshPairEq : ∀ {a b x y : Term}, a.isFreshName → b.isFreshName → EqE thy.equations thy.sig (exB a x) (exB b y) → a = b := by
  intro a b x y ha hb he
  have hh : auEval (exB a x) = auEval (exB b y) := Model.eval_sound (iaConstSound _) (fun _ _ => false) he
  have ht : auProject (exB a x) [false] = auProject (exB b y) [false] := by unfold auProject; rw [hh]
  rw [auProjectPair,auProjectPair] at ht
  obtain ⟨i,rfl⟩ := msFresh_shape a ha
  obtain ⟨j,rfl⟩ := msFresh_shape b hb
  exact congrArg Term.const (auConstInj ht)

theorem aiCheckedIssuer : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls F whole nn} {s b : Subst} {m : Bool}, iaRecordedRun F whole nn rs → iaAJPrefix tr rs S pre ns ls → s.valuation thy.sig → b.valuation thy.sig → EqE thy.equations thy.sig (iaPubV s "Issuer") (iaPubV b "Issuer") → EqE thy.equations thy.sig (atIssuerCommitTxn s) (atIssuerTxn b (atIssuerMode m b) (iaMsgV b "X")) → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (atBankCheckedData b (atIssuerMode m b) (atIssuerEnc m b)) u) → iaBinaryE F "IssuingIssuer" (iaFreshV s "PAN") (iaPubV s "Issuer") := by
  intro n tr rs S pre ns ls F whole nn s b m hrun hp hs hb hI ht hf
  obtain ⟨P,p,np,lp,ρ,r,d,g,hP,hρ,hr,hd,he,hg,hfg,hm,hfr⟩ := atLookup hp (by change "Issuer_Checked_AC" ∈ atBankNames; decide) hf
  have hrc : r = rule_Issuer_Receives_CopyIAD_AC ∨ r = rule_Issuer_Receives_NoCopyIAD_AC := by simpa [atBankCheckedData,iaTermStageFact,atBankProd] using hr
  let f : Fact := ⟨⟨"IssuingIssuer",true,2⟩,[iaVar "PAN" .fresh,iaVar "Issuer" .pub]⟩
  have hmem : f ∈ r.prems := by rcases hrc with rfl | rfl <;> decide +kernel
  obtain ⟨u,hu,heu⟩ := iaAJRecordedRowPrem hrun hρ he hmem rfl
  have hP1 : iaFreshV s "PAN" = iaFreshV d "PAN" := by
    rcases hrc with rfl | rfl <;> simp [rule_Issuer_Receives_CopyIAD_AC,rule_Issuer_Receives_NoCopyIAD_AC] at hg <;> subst g
    all_goals
      have ht' := ht.trans (iaFactArgEq hfg (i := 2) rfl rfl)
      apply aiFreshPairEq (iaAJFrShape s ⟨"PAN",.fresh⟩ hs rfl) (iaAJFrShape d ⟨"PAN",.fresh⟩ hd rfl)
      exact ht'
  have hI1 : EqE thy.equations thy.sig (iaPubV b "Issuer") (iaPubV d "Issuer") := by
    rcases hrc with rfl | rfl <;> simp [rule_Issuer_Receives_CopyIAD_AC,rule_Issuer_Receives_NoCopyIAD_AC] at hg <;> subst g <;> exact iaFactArgEq hfg (i := 0) rfl rfl
  have hi : iaPubV s "Issuer" = iaPubV d "Issuer" := iaPubValInject hs hd rfl rfl (hI.trans hI1)
  rw [hP1,hi]
  exact ⟨u,hu,heu⟩

theorem aiCardWitness : ∀ {S pre ns rs} {a : Subst}, iaRecordedRun S pre ns rs → a.valuation thy.sig → EqE thy.equations thy.sig (iaAIP a) exAIP → (∃ d : Term, EqE thy.equations thy.sig (iaMsgV a "SKi") (exKI d) ∧ (iaAugEv (iaAJConst rs a) d).1.1.2.2.2 = true ∧ iaAJWorldKnown (iaAJConst rs a) rs (iaNoCopyACInput a)) → ∃ (ρ : Rule) (b : Subst), ρ ∈ rs ∧ b.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8.subst b) ∧ iaTypedEq (atCardTxn b) (iaNoCopyReadyTxn a) ∧ iaBinaryE S "IssuingIssuer" (iaFreshV b "PAN") (iaPubV b "Issuer") := by
  intro S pre ns rs a hrec ha hAIP ⟨d,hkey,htag,hknown⟩
  obtain ⟨b,m,r,hm,hb,⟨ρ,hρ,hrow⟩,he⟩ := iaAJMacSource hkey htag hknown
  have hm' : m = "CopyIAD" ∨ m = "NoCopyIAD" := hm.imp And.left And.left
  have hm'' : m ∈ ["CopyIAD","NoCopyIAD"] := by rcases hm' with rfl | rfl <;> simp
  have hw1 := iaAJOuterWS.2 b m hb hm''
  have hw2 := iaAJOuterWS.1 a ha
  obtain ⟨rfl,htxn⟩ := atOuterTxnTransfer hm' ⟨hw1,hw2,(iaAugFaithful (iaAJConst rs a) ⟨_,hw1⟩ ⟨_,hw2⟩).mp he⟩ hAIP
  have hr' : r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8 := by simpa using hm
  subst r
  have hmem : (⟨⟨"IssuingIssuer",true,2⟩,[iaVar "PAN" .fresh,iaVar "Issuer" .pub]⟩ : Fact) ∈ rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8.prems := by decide +kernel
  exact ⟨ρ,b,hρ,hb,hrow,htxn,iaAJRecordedRowPrem hrec hρ hrow hmem rfl⟩

theorem aiIssSource : ∀ {S pre ns rs x I}, iaRecordedRun S pre ns rs → x.isFreshName → iaBinaryE S "IssuingIssuer" x I → ∃ (ρ : Rule) (s : Subst), ρ ∈ rs ∧ ρ.EqE thy.equations thy.sig (rule_Create_Card_C8.subst s) ∧ frFact x ∈ ρ.prems ∧ EqE thy.equations thy.sig I (iaPubV s "Issuer") := by
  intro S pre ns rs x I hr hx h
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨P,p,np,acts,post,l,tail,ρ,r,s,hp',hl,hrec,hR,hs,hrow,⟨g,hg,hfg⟩,hacts,hm,hfr,_⟩ := iaRecordedSource hr f hf
  have h := he.trans hfg
  have hn : g.symbol.name = "IssuingIssuer" := (congrArg FactSymbol.name h.1).symm
  obtain ⟨rfl,rfl⟩ := aiIssProducer r hR g hg hn
  have hI : EqE thy.equations thy.sig I (iaPubV s "Issuer") := iaFactArgEq h (i := 1) rfl rfl
  have hX : EqE thy.equations thy.sig x (iaFreshV s "PAN") := iaFactArgEq h (i := 0) rfl rfl
  have heq : x = iaFreshV s "PAN" := by
    obtain ⟨a,ha⟩ := msFresh_shape x hx
    obtain ⟨b,hb⟩ := iaFreshValShape s ⟨"PAN",.fresh⟩ hs rfl
    change iaFreshV s "PAN" = exF b at hb
    rw [ha,hb] at hX ⊢
    exact congrArg Term.const (iaConstInject hX)
  have hfr' : frFact (iaFreshV s "PAN") ∈ (rule_Create_Card_C8.subst s).prems :=
    Multiset.mem_map_of_mem (Fact.subst s) (a := frFact (iaVar "PAN" .fresh)) (s := rule_Create_Card_C8.prems) (by decide +kernel)
  refine ⟨ρ,s,?_,hrow,hfr x (heq.symm ▸ hfr') hx,hI⟩
  rw [hl]
  simp

theorem aiIssUnique : ∀ {S pre ns rs x I J}, iaRecordedRun S pre ns rs → x.isFreshName → iaBinaryE S "IssuingIssuer" x I → iaBinaryE S "IssuingIssuer" x J → EqE thy.equations thy.sig I J := by
  intro S pre ns rs x I J hr hx hI hJ
  obtain ⟨ρ,s,hρ,hrow,hfr,hi⟩ := aiIssSource hr hx hI
  obtain ⟨τ,d,hτ,hrow',hfr',hj⟩ := aiIssSource hr hx hJ
  have he := iaAJSpentSame hr hρ hτ hfr hfr'
  subst τ
  have hrow := hrow.symm.trans hrow'
  let f : Fact := ⟨⟨"IssuingIssuer",true,2⟩,[iaVar "PAN" .fresh,iaVar "Issuer" .pub]⟩
  have hf : f ∈ rule_Create_Card_C8.concs := by decide +kernel
  obtain ⟨g,hg,hfg⟩ := hrow.2.2.2.mem (Multiset.mem_map_of_mem (Fact.subst s) hf)
  rw [Rule.subst_concs,Multiset.mem_map] at hg
  obtain ⟨g,hg,rfl⟩ := hg
  have hn : g.symbol.name = "IssuingIssuer" := (congrArg FactSymbol.name hfg.1).symm
  have hgg := (aiIssProtocol rule_Create_Card_C8 (by simp [thy]) g hg hn).2
  subst g
  exact hi.trans ((iaFactArgEq hfg (i := 1) rfl rfl).trans hj.symm)

theorem aiCardBranch : ∀ {n : Nat} {tr : Trace n} {F whole nn rs S pre ns ls P p np lp} {s a : Subst}, thy.Admissible tr → tr.toList = whole.map actSet → iaRecordedRun F whole nn rs → iaAJPrefix tr rs S pre ns ls → iaAJPrefix tr rs P p np lp → s.valuation thy.sig → a.valuation thy.sig → iaAJNoComp tr s → iaPubV s "Issuer" = iaPubV a "Issuer" → iaPubV s "Terminal" = iaPubV a "Terminal" → EqE thy.equations thy.sig (atIssuerCommitTxn s) (iaNoCopyReadyTxn a) → iaBinaryE S "IssuingCA" (iaPubV s "Issuer") (iaPubV s "CA") → iaBinaryE F "IssuingIssuer" (iaFreshV s "PAN") (iaPubV s "Issuer") → iaKnowE P (iaNoCopyACInput a) → (∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaACResponseInst a) u) → ∃ j, iaAt tr j (atTriple "Running" (iaFreshV s "PAN") (iaPubV s "Issuer") (atTag (exP "Card") "Issuer" (atIssuerCommitTxn s))) := by
  intro n tr F whole nn rs S pre ns ls P p np lp s a had htr hrec hS hP hs ha hnc hI hT ht hCA hBank hk hr
  obtain ⟨hPan,hAIP⟩ := aiReadyAIP hs ha ht
  obtain ⟨Q,q,nq,lq,hQ,hCA'⟩ := aiRecordCA hP ha hAIP hr
  rw [← hI] at hCA'
  have heCA := aiCAUnique had (iaAJTermVarGood s ⟨"Issuer",.pub⟩ hs rfl) hS hQ hCA hCA'
  have hCAeq : iaPubV s "CA" = iaPubV a "CA" := iaPubValInject hs ha rfl rfl heCA
  have hNo := aiNoCompTransport hnc hI hT hCAeq hPan
  have htag := aiTaggedFromReady had hrec hP ha hNo hAIP hk hr
  obtain ⟨ρ,b,hρ,hb,hrow,hbtx,hbI⟩ := aiCardWitness hrec ha hAIP htag
  have he := ht.trans hbtx.2.2.symm
  have hPAN : iaFreshV s "PAN" = iaFreshV b "PAN" := aiFreshPairEq (iaAJFrShape s ⟨"PAN",.fresh⟩ hs rfl) (iaAJFrShape b ⟨"PAN",.fresh⟩ hb rfl) he
  rw [← hPAN] at hbI
  have heI := aiIssUnique hrec (iaAJFrShape s ⟨"PAN",.fresh⟩ hs rfl) hBank hbI
  obtain ⟨j,hj⟩ := atRecordedAction hrec hρ hrow (f := aiCardRun Term.var) (by decide +kernel)
  have hj' : iaAt tr ((j : Rat)+1) (aiCardRun b) := iaAtListToTrace htr hj
  have htag' := atPairTyped ⟨atPublicGood "Card",atPublicGood "Card",EqE.refl _⟩ (atPairTyped ⟨atPublicGood "Issuer",atPublicGood "Issuer",EqE.refl _⟩ ⟨aiIssuerGood s hs,hbtx.1,he⟩)
  exact ⟨_,iaAtCong (g := aiCardRun b) ⟨rfl,.cons (.of_eq hPAN) (.cons heI (.cons htag'.2.2 .nil))⟩ hj'⟩

theorem aiAgreement : ∀ {n : Nat} {tr : Trace n} {q : Rat} {B P r t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr q (atTriple "Commit" B P (atTag r "Issuer" t)) → (∀ (u : Dom thy.sig .msg) j, iaAt tr q (iaUnary "Honest" u.1) → ¬ iaAt tr j (iaUnary "Compromise" u.1)) → ∃ j, iaAt tr j (atTriple "Running" P B (atTag r "Issuer" t)) := by
  intro n tr q B P role t htr had hc hnc
  obtain ⟨S,pre,ns,hr,halign⟩ := (Theory.traces_iff_run _ _).mp htr
  obtain ⟨rs,hrec⟩ := iaRecordRun hr
  obtain ⟨F,fp,fn,ls,r,s,hpr,hrM,hs,⟨g,hg,hge⟩,hacts,hpre⟩ := iaAJActionLookup halign hrec hc
  have hname : g.symbol.name = "Commit" := (congrArg FactSymbol.name hge.1).symm
  rcases atCommitRuleOrigin r hrM g hg hname with ⟨hcase,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hg'⟩
  · have htag := iaFactArgEq hge (i := 2) rfl (show ((atTerminalCommit Term.var).subst s).args[2]? = some (atTag (exP "Card") "Terminal" (iaTerm s)) from rfl)
    exact (atDifferentCommitTag htag.symm).elim
  · have htag := iaFactArgEq hge (i := 2) rfl (show ((atBankCommit Term.var).subst s).args[2]? = some (atTag (exP "Issuer") "Terminal" (iaTerm s)) from rfl)
    exact (atDifferentCommitTag htag.symm).elim
  · have hp : ∃ u ∈ F, Fact.EqE thy.equations thy.sig (atIssuerCommitPrem s) u := hpre (atIssuerCommitPrem Term.var) (by decide +kernel)
    obtain ⟨Q,pq,nq,lq,ρ,a,hQ,hρ,ha,hrow,hI,hT,ht,hk,haPrem⟩ := aiIssuerReadyLink hpr hs hp
    rcases hg' with rfl | rfl
    · have hCA : iaBinaryE F "IssuingCA" (iaPubV s "Issuer") (iaPubV s "CA") := hpre ⟨⟨"IssuingCA",true,2⟩,[iaVar "Issuer" .pub,iaVar "CA" .pub]⟩ (by decide +kernel)
      obtain ⟨U,pu,nu,lu,b,m,hU,hb,hIb,_,hTb,hbp⟩ := aiProcessOrigin hpr hp
      have hBank := aiCheckedIssuer hrec hU hs hb hIb hTb hbp
      obtain ⟨j,hj⟩ := aiCardBranch had halign hrec hpr hQ hs ha (aiIssuerNoComp hs hacts hnc) hI hT ht hCA hBank hk haPrem
      exact ⟨j,aiActionTransport hge hj⟩
    · obtain ⟨j,hj⟩ := aiTerminalBranch halign hrec hρ hrow hs ha hT hI ht
      exact ⟨j,aiActionTransport hge hj⟩

noncomputable def aiEval (t : Term) : iaQ := iaQModel.eval (fun _ => iaQBase) t
noncomputable def aiProject (p : List Bool) (v : iaQ) : iaQ :=
  match p with
  | [] => v
  | b :: bs => aiProject bs (iaQFn ⟨if b then "snd" else "fst",1⟩ [v])
def aiPANPath : List Bool := [false]
def aiATCPath : List Bool := [true,true,true,true,false]
def aiTxnLoc (nm : String) : Option (Nat × List Bool) :=
  if nm = "Issuer_Checked_AC" || nm = "Issuer_Commits" then some (2,[])
  else if nm = "Commit" then some (2,[true,true]) else none
abbrev aiKey := iaQ × iaQ
abbrev aiPattern := (Term × List Bool) × (Term × List Bool)
noncomputable def aiPairKey (v : iaQ) (p : List Bool) : aiKey :=
  (aiProject (p ++ aiPANPath) v, aiProject (p ++ aiATCPath) v)
noncomputable def aiGuard (nm : String) (v : iaQ) : Prop :=
  nm ≠ "Commit" ∨ (aiProject [false] v = aiEval (exP "Card") ∧ aiProject [true,false] v = aiEval (exP "Issuer"))
noncomputable def aiValue (f : Fact) : Option aiKey := by
  classical
  exact (aiTxnLoc f.symbol.name).bind (fun (i,p) => (f.args[i]?).bind (fun t => if aiGuard f.symbol.name (aiEval t) then some (aiPairKey (aiEval t) p) else none))
def aiPatternOf (f : Fact) : Option aiPattern :=
  (aiTxnLoc f.symbol.name).bind (fun (i,p) => (f.args[i]?).bind (fun t =>
    if f.symbol.name ≠ "Commit" ∨ (atPath [false] t = some (exP "Card") ∧ atPath [true,false] t = some (exP "Issuer"))
    then some (auResidual (p ++ aiPANPath) t, auResidual (p ++ aiATCPath) t) else none))
def aiStaticGuard (r : Rule) : Prop := ∀ f ∈ r.concs + r.acts + r.prems,
  f.symbol.name = "Commit" → ∃ c d : String, atSelect f 2 [false] = some (exP c) ∧ atSelect f 2 [true,false] = some (exP d)
noncomputable def aiPatEval (s : Subst) (p : aiPattern) : aiKey :=
  (aiProject p.1.2 (aiEval (p.1.1.subst s)), aiProject p.2.2 (aiEval (p.2.1.subst s)))
def aiReceiving (r : Rule) : Prop := r = rule_Issuer_Receives_CopyIAD_AC ∨ r = rule_Issuer_Receives_NoCopyIAD_AC
instance (r : Rule) : Decidable (aiReceiving r) := by unfold aiReceiving; infer_instance
def aiPatIn : aiPattern := ((iaVar "PAN" .fresh, []),(iaVar "ATC", []))
def aiAllowance (r : Rule) : Multiset aiPattern := if aiReceiving r then {aiPatIn} else 0
def aiFlow (r : Rule) : Prop := Multiset.filterMap aiPatternOf (r.concs + r.acts) ≤ Multiset.filterMap aiPatternOf (lfacts r.prems) + aiAllowance r
instance (r : Rule) : Decidable (aiFlow r) := by unfold aiFlow; infer_instance
noncomputable def aiCount (v : aiKey) (s : Multiset Fact) : Nat := by
  classical
  exact s.countP (fun f => aiValue f = some v)
noncomputable def aiPatternCount (v : aiKey) (s : Subst) (m : Multiset aiPattern) : Nat := by
  classical
  exact m.countP (fun p => aiPatEval s p = v)
def aiOnceTerm (s : Subst) : Term := exB (iaFreshV s "PAN") (exB (iaMsgV s "ATC") (exP "Issuer"))
noncomputable def aiOnceVal (v : aiKey) : iaQ := iaQFn ⟨"pair",2⟩ [v.1,iaQFn ⟨"pair",2⟩ [v.2,aiEval (exP "Issuer")]]
def aiSource (v : aiKey) (a : List Fact) : Prop := ∃ (u : Dom thy.sig .msg), aiEval u.1 = aiOnceVal v ∧ ∃ g ∈ a, Fact.EqE thy.equations thy.sig (iaUnary "Once" u.1) g
noncomputable def aiCredit (v : aiKey) (a : List Fact) : Nat := by
  classical
  exact if aiSource v a then 1 else 0
noncomputable def aiCredits (v : aiKey) (l : List (List Fact)) : Nat := (l.map (aiCredit v)).sum
noncomputable def aiHist (v : aiKey) (l : List (List Fact)) : Nat := (l.map (fun a => aiCount v ↑a)).sum

theorem aiOrderedAgreement : ∀ {n : Nat} {tr : Trace n} {q : Rat} {B P r t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr q (atTriple "Commit" B P (atTag r "Issuer" t)) → (∀ (u : Dom thy.sig .msg) j, iaAt tr q (iaUnary "Honest" u.1) → ¬ iaAt tr j (iaUnary "Compromise" u.1)) → ∃ j, iaAt tr j (atTriple "Running" P B (atTag r "Issuer" t)) ∧ j < q := by
  intro n tr q B P r t ht had hc hn
  obtain ⟨S,l,ns,hr,ha⟩ := (Theory.traces_iff_run _ _).mp ht
  have hlen := congrArg List.length ha
  simp only [Vector.length_toList,List.length_map] at hlen
  subst n
  have hEq : tr = Trace.ofLists l := Vector.toList_inj.mp (ha.trans (Trace.ofLists_toList _).symm)
  subst tr
  obtain ⟨i,rfl,hi⟩ := iaAJTraceList ha hc
  have hle : i+1 ≤ l.length := by
    obtain ⟨a,h,_⟩ := hi
    have := (List.getElem?_eq_some_iff.mp h).1
    omega
  obtain ⟨Q,nq,hQ⟩ := auGetRunPrefix hr (i+1) hle
  obtain ⟨j,hj⟩ := aiAgreement (Theory.traces_of_run hQ) (auAdmissiblePrefix l (i+1) had) (auTakeContains hi) (fun u j hu hj => hn u j (auAtTake _ hu).1 (auAtTake _ hj).1)
  obtain ⟨hj',hle⟩ := auAtTake (i+1) hj
  have hle' : j ≤ (i : Rat)+1 := by simpa using hle
  refine ⟨j,hj',Rat.lt_of_le_of_ne hle' ?_⟩
  intro he
  rw [he] at hj'
  obtain ⟨k,hk,hg⟩ := iaAJTraceList (Trace.ofLists_toList _) hj'
  have hk' : (i : Rat) = (k : Rat) := Rat.add_right_cancel 1 hk
  have hk'' : i = k := Rat.natCast_inj.mp hk'
  subst k
  obtain ⟨rs,hrec⟩ := iaRecordRun hr
  exact auNoSameRow hrec hi hg rfl rfl

theorem aiValueCong : ∀ {f g}, Fact.EqE thy.equations thy.sig f g → aiValue f = aiValue g := by
  intro f g h
  unfold aiValue
  rw [h.1]
  cases hh : aiTxnLoc g.symbol.name with
  | none => rfl
  | some ip =>
    obtain ⟨i,p⟩ := ip
    simp only [Option.bind_some]
    have hlen := Forall2.length_eq h.2
    cases he : f.args[i]? with
    | none =>
      have h : g.args[i]? = none := List.getElem?_eq_none (by rw [← hlen]; exact List.getElem?_eq_none_iff.mp he)
      rw [h]
    | some t =>
      have hi := (List.getElem?_eq_some_iff.mp he).1
      have hg : i < g.args.length := by omega
      rw [List.getElem?_eq_getElem hg]
      have heq := iaFactArgEq h he (List.getElem?_eq_getElem hg)
      simp only [Option.bind_some]
      rw [show aiEval t = aiEval g.args[i] from Model.eval_sound iaQModelSound _ heq]

def aiNoCommitState (r : Rule) : Prop := ∀ f ∈ r.concs + r.prems, f.symbol.name ≠ "Commit"
instance (r : Rule) : Decidable (aiNoCommitState r) := by unfold aiNoCommitState; infer_instance

theorem aiProjectPair : ∀ (b : Bool) (p : List Bool) (x y : iaQ), aiProject (b::p) (iaQFn ⟨"pair",2⟩ [x,y]) = aiProject p (if b then y else x) := by
  intro b p x y
  have hl (e : Equation) (he : e ∈ thy.equations) (hw : e.lhs = .app ⟨if b then "snd" else "fst",1⟩ [.app ⟨"pair",2⟩ [.var ⟨"x.1",.msg⟩,.var ⟨"x.2",.msg⟩]] ∧ e.rhs = .var ⟨if b then "x.2" else "x.1",.msg⟩) : iaQFn ⟨if b then "snd" else "fst",1⟩ [iaQFn ⟨"pair",2⟩ [x,y]] = (if b then y else x) := by
    have h := iaQModelSound e he (fun v => if v.name = "x.1" then x else y)
    rw [hw.1,hw.2] at h
    cases b <;> exact h
  change aiProject p (iaQFn ⟨if b then "snd" else "fst",1⟩ [iaQFn ⟨"pair",2⟩ [x,y]]) = _
  congr 1
  cases b
  · exact hl ⟨_,_⟩ (by simp [thy]) ⟨rfl,rfl⟩
  · exact hl ⟨_,_⟩ (by simp [thy]) ⟨rfl,rfl⟩

theorem aiResidualEval : ∀ p t (s : Subst), aiProject p (aiEval (t.subst s)) = aiProject (auResidual p t).2 (aiEval ((auResidual p t).1.subst s)) := by
  intro p
  induction p with
  | nil => intro t s; rfl
  | cons b p ih =>
    intro t s
    simp only [auResidual]
    split
    next u hu =>
      have ht : ∃ a c, t = exB a c ∧ u = (if b then c else a) := by
        cases t with
        | const c => cases hu
        | var v => cases hu
        | app f xs =>
          rcases xs with _ | ⟨a,_ | ⟨c,_ | ⟨z,zs⟩⟩⟩ <;> try cases hu
          cases b <;> simp [atArgPair] at hu
          all_goals obtain ⟨rfl,rfl⟩ := hu; exact ⟨a,c,rfl,rfl⟩
      obtain ⟨a,c,rfl,rfl⟩ := ht
      change aiProject (b::p) (iaQFn ⟨"pair",2⟩ [aiEval (a.subst s),aiEval (c.subst s)]) = _
      rw [aiProjectPair]
      cases b <;> exact ih _ _
    next => rfl

theorem aiFlowProtocol : ∀ r ∈ thy.protocol, aiFlow r ∧ aiStaticGuard r := by
  intro r hr
  have haux : aiFlow r ∧ aiNoCommitState r := by
    rcases Theory.mem_allRules.mp hr with h | h | h | h | h | ⟨f,hf,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      repeat' rcases h with rfl | h
      all_goals first | decide +kernel | (subst r; decide +kernel)
    · subst r; decide +kernel
    · subst r; decide +kernel
    · subst r; decide +kernel
    · subst r; decide +kernel
    · constructor
      · unfold aiFlow
        rw [show (MD.fn f).concs + (MD.fn f).acts = (kFact (.app f (MD.args f.arity)) ::ₘ (0 : Multiset Fact)) from by simp [MD.fn], Multiset.filterMap_cons]
        change 0 ≤ _
        exact Multiset.zero_le _
      · intro a ha
        simp only [MD.fn,Multiset.mem_add,Multiset.mem_singleton,Multiset.mem_coe,List.mem_map] at ha
        rcases ha with h | ⟨g,_,h⟩ <;> subst a <;> simp [kFact]
  refine ⟨haux.1,?_⟩
  intro f hf hn
  rcases Multiset.mem_add.mp hf with h | h
  · rcases Multiset.mem_add.mp h with h | h
    · exact (haux.2 f (Multiset.mem_add.mpr (.inl h)) hn).elim
    · rcases atCommitRuleOrigin r (Or.inl hr) f h hn with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl | rfl⟩
      · exact ⟨"Card","Terminal",rfl,rfl⟩
      · exact ⟨"Issuer","Terminal",rfl,rfl⟩
      · exact ⟨"Card","Issuer",rfl,rfl⟩
      · exact ⟨"Terminal","Issuer",rfl,rfl⟩
  · exact (haux.2 f (Multiset.mem_add.mpr (.inr h)) hn).elim

theorem aiPublicEq : ∀ {a b : String}, aiEval (exP a) = aiEval (exP b) ↔ a = b := by
  intro a b
  constructor
  · intro he
    let x : Dom thy.sig .msg := ⟨exP a,atPublicGood a⟩
    let y : Dom thy.sig .msg := ⟨exP b,atPublicGood b⟩
    have h : iaQTerm x.1 = iaQTerm y.1 := he
    have h' := iaConstInject (iaQTermExact.mp h : EqE thy.equations thy.sig (exP a) (exP b))
    exact Const.pub.inj h'
  · rintro rfl; rfl

theorem aiPathEval : ∀ p t u (s : Subst), atPath p t = some u → aiProject p (aiEval (t.subst s)) = aiEval (u.subst s) := by
  intro p
  induction p with
  | nil => intro t u s h; cases h; rfl
  | cons b p ih =>
    intro t u s h
    have ht : ∃ a c, t = exB a c ∧ atPath p (if b then c else a) = some u := by
      cases t with
      | const c => cases h
      | var v => cases h
      | app f xs =>
        rcases xs with _ | ⟨a,_ | ⟨c,_ | ⟨z,zs⟩⟩⟩ <;> try cases h
        change (if f = ⟨"pair",2⟩ then some (if b then c else a) else none).bind (atPath p) = some u at h
        split at h
        next he => subst f; exact ⟨a,c,rfl,h⟩
        next => cases h
    obtain ⟨a,c,rfl,h⟩ := ht
    change aiProject (b::p) (iaQFn ⟨"pair",2⟩ [aiEval (a.subst s),aiEval (c.subst s)]) = _
    rw [aiProjectPair]
    cases b <;> exact ih _ _ _ h

theorem aiCreditsBound : ∀ {l : List (List Fact)} {v : aiKey}, thy.Admissible (Trace.ofLists l) → aiCredits v l ≤ 1 := by
  classical
  intro l v had
  have huniq : ∀ (i j : Nat) a b, l[i]? = some a → l[j]? = some b → aiSource v a → aiSource v b → i = j := by
    intro i j a b hi hj ha hb
    obtain ⟨u,hu,g,hg,hgu⟩ := ha
    obtain ⟨w,hw,k,hk,hkw⟩ := hb
    have he : EqE thy.equations thy.sig u.1 w.1 := iaQTermExact.mp (by
      rw [← iaQEvalGround _ u.2.1.2 u.2.1.1 u.2.2, ← iaQEvalGround _ w.2.1.2 w.2.1.1 w.2.2]
      exact hu.trans hw.symm)
    have hA : iaAtList l i (iaUnary "Once" u.1) := ⟨a,hi,g,hg,hgu⟩
    have hB : iaAtList l j (iaUnary "Once" u.1) := ⟨b,hj,k,hk,(show Fact.EqE thy.equations thy.sig (iaUnary "Once" u.1) (iaUnary "Once" w.1) from ⟨rfl,.cons he .nil⟩).trans hkw⟩
    have ht := aiOnceTime had u.2 (iaAtListToTrace (Trace.ofLists_toList _) hA) (iaAtListToTrace (Trace.ofLists_toList _) hB)
    exact Rat.natCast_inj.mp (Rat.add_right_cancel 1 ht)
  clear had
  induction l with
  | nil => simp [aiCredits]
  | cons a l ih =>
    have ht : ∀ (i j : Nat) b c, l[i]? = some b → l[j]? = some c → aiSource v b → aiSource v c → i = j := by
      intro i j b c hi hj hb hc
      have := huniq (i+1) (j+1) b c (by simpa using hi) (by simpa using hj) hb hc
      omega
    change aiCredit v a + aiCredits v l ≤ 1
    by_cases ha : aiSource v a
    · have hz : ∀ b ∈ l, aiCredit v b = 0 := by
        intro b hb
        obtain ⟨i,hi⟩ := List.getElem?_of_mem hb
        unfold aiCredit
        split
        next hs => have := huniq 0 (i+1) a b rfl (by simpa using hi) ha hs; omega
        next => rfl
      have hm : l.map (aiCredit v) = l.map (fun _ => 0) := List.map_congr_left hz
      simp [aiCredit,ha,aiCredits,hm]
    · simpa [aiCredit,ha] using ih ht

theorem aiCountCong : ∀ (v : aiKey) {s t : Multiset Fact}, FactMultiset.EqE thy.equations thy.sig s t → aiCount v s = aiCount v t := by
  classical
  intro v s
  induction s using Multiset.induction_on with
  | empty => intro t h; have he := Multiset.rel_zero_left.mp h; subst t; rfl
  | cons a s ih =>
    intro t h
    obtain ⟨b,u,hab,hu,rfl⟩ := Multiset.rel_cons_left.mp h
    have he := ih hu
    unfold aiCount at he ⊢
    rw [Multiset.countP_cons,Multiset.countP_cons,he,aiValueCong hab]

theorem aiHistoryPositive : ∀ (v : aiKey) (l : List (List Fact)) (i j : Nat) a b, l[i]? = some a → l[j]? = some b → 0 < aiCount v ↑a → 0 < aiCount v ↑b → i ≠ j → 2 ≤ aiHist v l := by
  intro v l
  have one (l : List (List Fact)) (a : List Fact) (h : a ∈ l) : aiCount v ↑a ≤ aiHist v l := by
    induction l with
    | nil => simp at h
    | cons b bs ih =>
      change aiCount v ↑a ≤ aiCount v ↑b + aiHist v bs
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro i j a b hi hj hA hB hn
    cases i <;> cases j <;> simp at hi hj hn
    · subst a
      have hb := one xs b (List.mem_of_getElem? hj)
      change 2 ≤ aiCount v ↑x + aiHist v xs
      omega
    · subst b
      have ha := one xs a (List.mem_of_getElem? hi)
      change 2 ≤ aiCount v ↑x + aiHist v xs
      omega
    · have h := ih _ _ _ _ hi hj hA hB hn
      change 2 ≤ aiCount v ↑x + aiHist v xs
      omega

theorem aiAllowanceBudget : ∀ {r : Rule} {s : Subst} {a : List Fact} (v : aiKey), s.valuation thy.sig → FactMultiset.EqE thy.equations thy.sig (↑a) (r.subst s).acts → aiPatternCount v s (aiAllowance r) ≤ aiCredit v a := by
  classical
  intro r s a v hs he
  by_cases hr : aiReceiving r
  · have hm : iaUnary "Once" (aiOnceTerm Term.var) ∈ r.acts := by
      rcases hr with rfl | rfl <;> decide +kernel
    have hw : iaGoodMsg (aiOnceTerm s) := by
      change iaGoodMsg ((aiOnceTerm Term.var).subst s)
      apply iaAJGoodSubst _ hs rfl
      simp [aiOnceTerm,iaFreshV,iaMsgV,exB,msPair,exP,thy,Term.wellSorted]
    rw [aiAllowance,if_pos hr]
    have hmk : aiPatEval s aiPatIn = (aiEval (iaFreshV s "PAN"),aiEval (iaMsgV s "ATC")) := rfl
    change Multiset.countP (fun p => aiPatEval s p = v) (aiPatIn ::ₘ 0) ≤ _
    rw [Multiset.countP_cons,Multiset.countP_zero]
    by_cases hv : aiPatEval s aiPatIn = v
    · obtain ⟨g,hg,hge⟩ := he.symm.mem (Multiset.mem_map_of_mem (Fact.subst s) hm)
      have hh : aiSource v a := ⟨⟨aiOnceTerm s,hw⟩, by rw [← hv,hmk]; rfl, g,Multiset.mem_coe.mp hg,hge⟩
      simp [hv,aiCredit,hh]
    · simp [hv]
  · simp [aiAllowance,hr,aiPatternCount]

theorem aiValueSubst : ∀ {r : Rule} {f : Fact} (s : Subst), aiStaticGuard r → f ∈ r.concs + r.acts + r.prems → aiValue (f.subst s) = (aiPatternOf f).map (aiPatEval s) := by
  classical
  intro r f s hr hm
  unfold aiValue aiPatternOf
  rw [Fact.subst_symbol, Fact.subst_args]
  cases h : aiTxnLoc f.symbol.name with
  | none => rfl
  | some ip =>
    obtain ⟨i,p⟩ := ip
    simp only [Option.bind_some, List.getElem?_map]
    cases ht : f.args[i]? with
    | none => rfl
    | some t =>
      simp only [Option.map_some, Option.bind_some]
      have hh : aiGuard f.symbol.name (aiEval (t.subst s)) ↔ f.symbol.name ≠ "Commit" ∨ (atPath [false] t = some (exP "Card") ∧ atPath [true,false] t = some (exP "Issuer")) := by
        by_cases hN : f.symbol.name = "Commit"
        · obtain ⟨c,d,hc,hd⟩ := hr f hm hN
          have hi : i = 2 := by simp [aiTxnLoc,hN] at h; exact h.1.symm
          subst i
          simp only [atSelect,ht,Option.bind_some] at hc hd
          have hp1 := aiPathEval _ _ _ s hc
          have hp2 := aiPathEval _ _ _ s hd
          change aiProject [false] (aiEval (t.subst s)) = aiEval (exP c) at hp1
          change aiProject [true,false] (aiEval (t.subst s)) = aiEval (exP d) at hp2
          rw [aiGuard,hp1,hp2,hc,hd,aiPublicEq,aiPublicEq]
          simp [exP]
        · simp [aiGuard,hN]
      by_cases hc : aiGuard f.symbol.name (aiEval (t.subst s))
      · rw [if_pos hc, if_pos (hh.mp hc)]
        simp only [Option.map_some, Option.some.injEq, aiPairKey,aiPatEval,Prod.mk.injEq]
        exact ⟨aiResidualEval _ _ _, aiResidualEval _ _ _⟩
      · rw [if_neg hc, if_neg (fun h => hc (hh.mpr h))]; rfl

theorem aiCommitRow : ∀ {S l ns rs i B P r t}, iaRecordedRun S l ns rs → iaAtList l i (atTriple "Commit" B P (atTag r "Issuer" t)) → ∃ a, l[i]? = some a ∧ 0 < aiCount (aiPairKey (aiEval t) []) (a : Multiset Fact) := by
  classical
  intro S l ns rs i B P role t hr h
  obtain ⟨a,ha,b,hb,he⟩ := h
  obtain ⟨Q,pre,ns',ls,ρ,r,s,post,_,_,_,hR,_,_,hacts,_⟩ := iaRecordedIndex hr i a ha
  obtain ⟨u,hu,hue⟩ := hacts.mem (Multiset.mem_coe.mpr hb)
  change u ∈ r.acts.map (Fact.subst s) at hu
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp hu
  have hge := he.trans hue
  have hn : g.symbol.name = "Commit" := (congrArg FactSymbol.name hge.1).symm
  refine ⟨a,ha,?_⟩
  have hc (z : Term) (hz : EqE thy.equations thy.sig (atTag role "Issuer" t) (atTag z "Issuer" (atIssuerCommitTxn s))) (hr' : r = rule_Issuer_Commits) : 0 < aiCount (aiPairKey (aiEval t) []) ↑a := by
    subst r
    have hmem : atIssuerCommitsCard Term.var ∈ rule_Issuer_Commits.acts := by decide +kernel
    obtain ⟨w,hw,hwe⟩ := hacts.symm.mem (Multiset.mem_map_of_mem (Fact.subst s) hmem)
    apply Multiset.countP_pos.mpr
    refine ⟨w,hw,?_⟩
    rw [← aiValueCong hwe]
    have hEval : aiEval (atTag role "Issuer" t) = aiEval (atTag z "Issuer" (atIssuerCommitTxn s)) := Model.eval_sound iaQModelSound _ hz
    have hProj := congrArg (aiProject [true,true]) hEval
    have heval (a b : Term) : aiEval (exB a b) = iaQFn ⟨"pair",2⟩ [aiEval a,aiEval b] := rfl
    simp only [atTag,heval,aiProjectPair,if_true] at hProj
    change aiEval t = aiEval (atIssuerCommitTxn s) at hProj
    change (if aiGuard "Commit" (aiEval (atTag (exP "Card") "Issuer" (atIssuerCommitTxn s))) then some (aiPairKey (aiEval (atTag (exP "Card") "Issuer" (atIssuerCommitTxn s))) [true,true]) else none) = _
    rw [if_pos (by right; simp only [atTag,heval,aiProjectPair,if_true,Bool.false_eq_true,if_false]; exact ⟨rfl,rfl⟩)]
    simp only [aiPairKey,atTag,List.cons_append,List.nil_append,heval,aiProjectPair,if_true,hProj]
  rcases atCommitRuleOrigin r hR g hg hn with ⟨hcase,rfl⟩ | ⟨rfl,rfl⟩ | ⟨hr',rfl | rfl⟩
  · exact (atDifferentCommitTag (iaFactArgEq hge (i := 2) rfl (show ((atTerminalCommit Term.var).subst s).args[2]? = some (atTag (exP "Card") "Terminal" (iaTerm s)) from rfl)).symm).elim
  · exact (atDifferentCommitTag (iaFactArgEq hge (i := 2) rfl (show ((atBankCommit Term.var).subst s).args[2]? = some (atTag (exP "Issuer") "Terminal" (iaTerm s)) from rfl)).symm).elim
  · exact hc (exP "Card") (iaFactArgEq hge (i := 2) rfl rfl) hr'
  · exact hc (exP "Terminal") (iaFactArgEq hge (i := 2) rfl rfl) hr'

theorem aiCountSpec : ∀ (v : aiKey) (s : Subst) {r : Rule} {m : Multiset Fact}, aiStaticGuard r → (∀ f ∈ m, f ∈ r.concs + r.acts + r.prems) → aiCount v (m.map (Fact.subst s)) = aiPatternCount v s (m.filterMap aiPatternOf) := by
  classical
  intro v s r m hr
  induction m using Multiset.induction_on with
  | empty => simp [aiCount,aiPatternCount]
  | cons f m ih =>
    intro hm
    have hi := ih (fun g hg => hm g (Multiset.mem_cons_of_mem hg))
    have hf := aiValueSubst s hr (hm f (Multiset.mem_cons_self _ _))
    rw [Multiset.map_cons,Multiset.filterMap_cons]
    unfold aiCount at hi ⊢
    rw [Multiset.countP_cons,hi,hf]
    cases he : aiPatternOf f with
    | none => simp [aiPatternCount]
    | some a =>
      simp only [Option.map_some,Option.getD_some,Option.some.injEq]
      rw [Multiset.singleton_add]
      unfold aiPatternCount
      rw [Multiset.countP_cons]

theorem aiStepBudget : ∀ {S U : List Fact} {ρ : Rule} {a : List Fact}, LStep thy.equations thy.sig thy.protocol S ρ U → ρ.acts = ↑a → ∀ v, aiCount v (U : Multiset Fact) + aiCount v ρ.acts ≤ aiCount v (S : Multiset Fact) + aiCredit v a := by
  classical
  intro S U ρ a hst ha v
  obtain ⟨_,⟨r,hr,σ,hs,rfl⟩,_,he,hfr,hu,hle,_⟩ := hst
  rcases hr with hR | hR
  · obtain ⟨hflow,hguard⟩ := aiFlowProtocol r hR
    have hb := Multiset.countP_le_of_le (fun p => aiPatEval σ p = v) hflow
    rw [Multiset.filterMap_add,Multiset.countP_add,Multiset.countP_add] at hb
    change aiPatternCount v σ (r.concs.filterMap aiPatternOf) + aiPatternCount v σ (r.acts.filterMap aiPatternOf) ≤ aiPatternCount v σ ((lfacts r.prems).filterMap aiPatternOf) + aiPatternCount v σ (aiAllowance r) at hb
    rw [← aiCountSpec v σ hguard (fun f hf => Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hf)))),
        ← aiCountSpec v σ hguard (fun f hf => Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr hf)))),
        ← aiCountSpec v σ (m := lfacts r.prems) hguard (fun f hf => Multiset.mem_add.mpr (.inr ((Multiset.mem_filter.mp hf).1)))] at hb
    rw [← lfacts_map_subst] at hb
    change aiCount v (r.subst σ).concs + aiCount v (r.subst σ).acts ≤ aiCount v (lfacts (r.subst σ).prems) + aiPatternCount v σ (aiAllowance r) at hb
    have hacts := he.2.2.1
    rw [ha] at hacts
    have hsrc := aiAllowanceBudget v hs hacts
    rw [← aiCountCong v he.2.2.2, ← aiCountCong v he.2.2.1, ← aiCountCong v (auLfactsEq he.2.1)] at hb
    rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hu
    rw [hu]
    have hadd : aiCount v ((↑S : Multiset Fact) - lfacts ρ.prems + ρ.concs) = aiCount v ((↑S : Multiset Fact) - lfacts ρ.prems) + aiCount v ρ.concs := Multiset.countP_add _ _ _
    have hsub : aiCount v ((↑S : Multiset Fact) - lfacts ρ.prems) = aiCount v (S : Multiset Fact) - aiCount v (lfacts ρ.prems) := Multiset.countP_sub hle _
    have hpre : aiCount v (lfacts ρ.prems) ≤ aiCount v (S : Multiset Fact) := Multiset.countP_le_of_le _ hle
    omega
  · have hr : r = freshRule := hR
    subst r
    have hρ := hfr ⟨freshRule,rfl,σ,hs,rfl⟩
    subst ρ
    rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hu
    rw [hu]
    have hzero : ∀ t, aiCount v ({frFact t} : Multiset Fact) = 0 := by
      intro t
      change Multiset.countP (fun f => aiValue f = some v) (frFact t ::ₘ 0) = 0
      rw [Multiset.countP_cons,Multiset.countP_zero]
      have h : aiValue (frFact t) = none := rfl
      simp [h]
    suffices hEq : aiCount v ((↑S : Multiset Fact) + {frFact (σ ⟨"x",.fresh⟩)}) + 0 ≤ aiCount v (S : Multiset Fact) + aiCredit v a by
      have hw : (freshRule.subst σ).concs = {frFact (σ ⟨"x",.fresh⟩)} := rfl
      have hp : lfacts (freshRule.subst σ).prems = 0 := rfl
      rw [hw,hp,Multiset.sub_zero]
      exact hEq
    have hadd : aiCount v ((↑S : Multiset Fact) + {frFact (σ ⟨"x",.fresh⟩)}) = aiCount v (↑S : Multiset Fact) + aiCount v {frFact (σ ⟨"x",.fresh⟩)} := Multiset.countP_add _ _ _
    rw [hadd,hzero]
    omega

theorem aiHistInvariant : ∀ {S l ns}, Run thy.equations thy.sig thy.protocol S l ns → ∀ v, aiCount v (S : Multiset Fact) + aiHist v l ≤ aiCredits v l := by
  have hsnoc (v : aiKey) (l : List (List Fact)) (a : List Fact) : aiHist v (l ++ [a]) = aiHist v l + aiCount v ↑a := by
    induction l with
    | nil => change aiCount v ↑a + 0 = 0 + aiCount v ↑a; omega
    | cons x l ih =>
      change aiCount v ↑x + aiHist v (l ++ [a]) = (aiCount v ↑x + aiHist v l) + aiCount v ↑a
      omega
  have hcred (v : aiKey) (l : List (List Fact)) (a : List Fact) : aiCredits v (l ++ [a]) = aiCredits v l + aiCredit v a := by
    simp [aiCredits,List.sum_append]
  intro S l ns hr
  induction hr with
  | nil => intro v; simp [aiHist,aiCredits,aiCount]
  | @step S l ns ρ U a hr hst ha hnf ih =>
    intro v
    have hh := aiStepBudget hst ha v
    rw [ha] at hh
    have hi := ih v
    rw [hsnoc,hcred]
    omega
  | @fresh S l ns ρ U a x hr hst ha hx hns ih =>
    intro v
    have hh := aiStepBudget hst ha v
    rw [ha] at hh
    have hi := ih v
    rw [hsnoc,hcred]
    omega

theorem aiCommitUnique : ∀ {n : Nat} {tr : Trace n} {i j : Rat} {B P U Q r t : Term}, thy.Traces tr → thy.Admissible tr → iaAt tr i (atTriple "Commit" B P (atTag r "Issuer" t)) → iaAt tr j (atTriple "Commit" U Q (atTag r "Issuer" t)) → i = j := by
  intro n tr i j B P U Q r t ht had hi hj
  obtain ⟨S,l,ns,hr,ha⟩ := (Theory.traces_iff_run _ _).mp ht
  have hlen := congrArg List.length ha
  simp only [Vector.length_toList,List.length_map] at hlen
  subst n
  have hEq : tr = Trace.ofLists l := Vector.toList_inj.mp (ha.trans (Trace.ofLists_toList _).symm)
  subst tr
  obtain ⟨rs,hrec⟩ := iaRecordRun hr
  obtain ⟨a,rfl,hA⟩ := iaAJTraceList ha hi
  obtain ⟨b,rfl,hB⟩ := iaAJTraceList ha hj
  let v := aiPairKey (aiEval t) []
  obtain ⟨a',ha',hpos⟩ := aiCommitRow hrec hA
  obtain ⟨b',hb',hpos'⟩ := aiCommitRow hrec hB
  have hab : a = b := by
    by_contra hne
    have htwo := aiHistoryPositive v l a b a' b' ha' hb' hpos hpos' hne
    have hle := aiHistInvariant hr v
    have hbound := aiCreditsBound (v := v) had
    omega
  rw [hab]

def mkEval (x t : Term) : Nat → Bool := (iaConstModel (fun c _ => decide (Term.const c = x))).eval (fun _ _ => false) t

def mkDeps : Term → List Var
  | .var v => [v]
  | .app f [a,b] => if f.name ∈ (["pair","xor","mult"] : List String) then mkDeps a ++ mkDeps b else if f.name ∈ (["senc","aenc","sdec","adec","exp"] : List String) then mkDeps a else []
  | .app f [a] => if f.name ∈ (["fst","snd","inv"] : List String) then mkDeps a else []
  | _ => []

def mkVisible : Term → List Var
  | .var v => [v]
  | .app f [a,b] => if f.name = "pair" then mkVisible a ++ mkVisible b else if f.name ∈ (["senc","aenc","sdec","adec","exp"] : List String) then mkVisible a else []
  | .app f [a] => if f.name = "inv" then mkVisible a else []
  | _ => []

def mkTracked (f : Fact) : Bool := f.symbol.name != "Fr" && f.symbol.name != "Shk"
def mkSafe (x : Term) (f : Fact) : Prop := mkTracked f → ∀ u ∈ f.args, mkEval x u = (fun _ => false)
def mkFrVar (r : Rule) (v : Var) : Prop := v.sort = .fresh ∧ frFact (.var v) ∈ r.prems ∧ (r.name = "Create_Card_C8" → v.name ≠ "MK")
def mkCovered (r : Rule) (v : Var) : Prop := v.sort = .pub ∨ mkFrVar r v ∨ ¬ (∀ f ∈ r.prems, mkTracked f → ∀ t ∈ f.args, v ∉ mkVisible t)

def mkRuleCert (r : Rule) : Prop := r = rule_Compromise_Issuer_Card_ShK ∨ ∀ f ∈ r.concs, mkTracked f → ∀ v ∈ f.args.flatMap mkDeps, mkCovered r v
instance (r : Rule) (v : Var) : Decidable (mkFrVar r v) := by unfold mkFrVar; infer_instance
instance (r : Rule) (v : Var) : Decidable (mkCovered r v) := by unfold mkCovered; infer_instance
instance (r : Rule) : Decidable (mkRuleCert r) := by unfold mkRuleCert; infer_instance

def mkRecordMark (s : Subst) : Fact := iaUnary "SecretMK" (iaFreshV s "MK")
def mkSourceCert (r : Rule) : Prop := ∀ f ∈ r.acts, f.symbol.name = "SecretMK" → r = rule_Create_Card_C8 ∧ f = mkRecordMark Term.var
instance (r : Rule) : Decidable (mkSourceCert r) := by unfold mkSourceCert; infer_instance

def mkShk (s : Subst) : Fact := ⟨⟨"Shk",true,2⟩,[iaFreshV s "PAN",iaFreshV s "MK"]⟩

theorem mkProtocolCert : ∀ r ∈ thy.rules, mkRuleCert r ∧ mkSourceCert r := by
  intro r hr
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel

theorem mkMarkOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, mkSourceCert r := by
  intro r hr
  rcases Set.mem_union _ _ _ |>.mp hr with hr | hr
  · rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · exact (mkProtocolCert _ h).2
    · decide
    · decide
    · decide
    · decide
    · simp [mkSourceCert,MD.fn]
  · rw [Set.mem_singleton_iff] at hr
    subst r
    decide

theorem mkFreshEval : ∀ {x t : Term}, t ≠ x → (∃ c : Const, t = .const c) → mkEval x t = (fun _ => false) := by
  rintro x t hn ⟨c,rfl⟩
  change (fun _ : Nat => decide (Term.const c = x)) = _
  simp [hn]

theorem mkRowLength : ∀ {S tr ns rs}, iaRecordedRun S tr ns rs → tr.length = rs.length := by
  intro S tr ns rs hr
  induction hr <;> simp [*]

theorem mkFactSafeCong : ∀ {x f g}, Fact.EqE thy.equations thy.sig f g → mkSafe x g → mkSafe x f := by
  intro x f g h hg ht t hm
  have hs : mkTracked g := by simpa only [mkTracked,← h.1] using ht
  have hl := List.Forall₂.imp (fun a b e => Model.eval_sound (iaConstSound (fun c _ => decide (Term.const c = x))) (fun _ _ => false) e) h.2
  have he : List.Forall₂ (fun a b => mkEval x a = mkEval x b) f.args g.args := hl
  have hmem : ∀ {as bs : List Term}, List.Forall₂ (fun a b => mkEval x a = mkEval x b) as bs → t ∈ as → ∃ u ∈ bs, mkEval x t = mkEval x u := by
    intro as bs hh
    induction hh with
    | nil => simp
    | @cons a b as bs he hh ih =>
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨b,by simp,he⟩
      · obtain ⟨u,hu,hu'⟩ := ih hm
        exact ⟨u,by simp [hu],hu'⟩
  obtain ⟨u,hu,heq⟩ := hmem he hm
  exact heq.trans (hg hs u hu)

theorem mkActualFreshFact : ∀ {S pre ns ρ U f x}, Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ρ U → f ∈ ρ.prems → x.isFreshName → Fact.EqE thy.equations thy.sig (frFact x) f → f = frFact x := by
  intro S pre ns ρ U f x hr hl hf hx he
  obtain ⟨n,rfl⟩ := iaRunFreshShape hr f (hl.mem_prem hf) (congrArg FactSymbol.name he.1.symm)
  obtain ⟨k,rfl⟩ := msFresh_shape x hx
  have h := iaConstInject (iaFactArgEq he (i:=0) rfl rfl : EqE thy.equations thy.sig (exF k) (exF n))
  cases h
  rfl

theorem mkEvalApp : ∀ (x : Term) (σ : Subst) f (ts : List Term), mkEval x ((Term.app f ts).subst σ) = exEvalModel.fn f (ts.map (fun t => mkEval x (t.subst σ))) := by
  intro x σ f ts
  rw [Term.subst_app']
  let M := iaConstModel (fun c _ => decide (Term.const c = x))
  let v : Var → M.V := fun _ _ => false
  change M.eval v (.app f (ts.map (Term.subst σ))) = M.fn f (ts.map (fun t => M.eval v (t.subst σ)))
  rw [Model.eval_app, List.map_map]
  rfl

def mkFn (f : FunctionSymbol) (xs : List (Nat → Bool)) : Nat → Bool := exEvalModel.fn f xs

def mkLicense {n : Nat} (tr : Trace n) (rs : List Rule) (x : Term) : Prop :=
  ∀ {S U pre ns ls} {ρ r : Rule} {s : Subst}, iaAJPrefix tr rs S pre ns ls → (ls ++ [ρ]) <+: rs → tr.toList[pre.length]? = some (TamarinLib.set ρ.acts) → LStep thy.equations thy.sig thy.protocol S ρ U → r ∈ thy.protocol ∪ {freshRule} → ρ.EqE thy.equations thy.sig (r.subst s) → s.valuation thy.sig → (∀ f ∈ r.prems, mkSafe x (f.subst s)) → ∀ f ∈ r.concs, mkSafe x (f.subst s)

theorem mkApp : ∀ (x : Term) (σ : Subst) f (ts : List Term), mkEval x ((Term.app f ts).subst σ) = mkFn f (ts.map (fun t => mkEval x (t.subst σ))) := by
  exact mkEvalApp

theorem mkRunSafe : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls x}, mkLicense tr rs x → iaAJPrefix tr rs S pre ns ls → ∀ f ∈ S, mkSafe x f := by
  intro n tr rs S pre ns ls x hcl hp
  obtain ⟨ht,hL,hr⟩ := hp
  induction hr with
  | nil => simp
  | @step S U pre ns ls ρ acts hr hst hacts hnf ih | @fresh S U pre ns ls ρ acts _ hr hst hacts _ _ ih =>
    have hp : tr.toList.take pre.length = pre.map actSet := iaPrefixRefine ht ⟨[acts],rfl⟩
    have hpre : ls <+: rs := (List.prefix_append ls [ρ]).trans hL
    have hsafe := ih hp hpre
    have hat : tr.toList[pre.length]? = some (TamarinLib.set ρ.acts) := by
      have hh := congrArg (fun (l : List (Set Fact)) => l[pre.length]?) ht
      rw [List.getElem?_take,if_pos (by simp),List.getElem?_map,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at hh
      simpa [actSet,hacts] using hh
    have h := hst
    obtain ⟨_,⟨r,hR,s,hs,rfl⟩,_,he,_⟩ := h
    intro f hf
    rcases hst.mem_succ hf with hm | hm
    · exact hsafe _ hm
    · obtain ⟨g,hg,hfg⟩ := he.2.2.2.mem hm
      simp only [Rule.subst_concs,Multiset.mem_map] at hg
      obtain ⟨g,hg,rfl⟩ := hg
      apply mkFactSafeCong hfg
      apply hcl ⟨hp,hpre,hr⟩ hL hat hst hR he hs _ g hg
      intro p hm
      obtain ⟨u,hu,hEq⟩ := iaAJPremiseOfStep hst he hm
      exact mkFactSafeCong hEq (hsafe u hu)

theorem mkDepsSound : ∀ (m : String) (s : Subst) (t : Term), msSupport t = [] → (∀ v ∈ mkDeps t, mkEval (exF m) (s v) = (fun _ => false)) → mkEval (exF m) (t.subst s) = (fun _ => false) := by
  intro m s t
  induction t using mkDeps.induct with
  | case1 v => intro _ h; exact h v (by simp [mkDeps])
  | case2 f a b hf ia ib =>
    simp only [msSupport,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_eq_nil_iff,mkDeps.eq_2,if_pos hf,List.mem_append,mkApp,List.map_cons,List.map_nil]
    intro h hv
    rw [ia h.1 (fun v h => hv v (.inl h)),ib h.2 (fun v h => hv v (.inr h))]
    rcases f with ⟨n,k⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with h|h|h <;> change n = _ at h <;> subst n <;> simp [mkFn,exEvalModel]
  | case3 f a b hn hf ih =>
    simp only [msSupport,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_eq_nil_iff,mkDeps.eq_2,if_neg hn,if_pos hf,mkApp,List.map_cons,List.map_nil]
    intro h hv
    rw [ih h.1 hv]
    rcases f with ⟨n,k⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with h|h|h|h|h <;> change n = _ at h <;> subst n <;> rfl
  | case4 f a b hn hf =>
    intro _ _
    rw [mkApp]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hn hf
    simp [mkFn,exEvalModel,hn.1,hn.2.1,hn.2.2,hf.1,hf.2.1,hf.2.2.1,hf.2.2.2.1,hf.2.2.2.2]
  | case5 f a hf ih =>
    simp only [msSupport,List.flatMap_cons,List.flatMap_nil,List.append_nil,mkDeps.eq_3,if_pos hf,mkApp,List.map_cons,List.map_nil]
    intro h hv
    rw [ih h hv]
    rcases f with ⟨n,k⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with h|h|h <;> change n = _ at h <;> subst n <;> rfl
  | case6 f a hf =>
    intro _ _
    rw [mkApp]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hf
    simp [mkFn,exEvalModel,hf.1,hf.2.1,hf.2.2]
  | case7 t h₁ h₂ h₃ =>
    intro hl _
    cases t with
    | var v => exact (h₁ v rfl).elim
    | const c =>
      cases c with
      | fresh a => simp [msSupport] at hl
      | pub a => exact mkFreshEval (by simp [exF]) ⟨_,rfl⟩
      | time q => exact mkFreshEval (by simp [exF]) ⟨_,rfl⟩
    | app f args =>
      rcases args with _|⟨a,_|⟨b,_|⟨c,cs⟩⟩⟩
      · rw [mkApp]; simp [mkFn,exEvalModel]
      · exact (h₃ f a rfl).elim
      · exact (h₂ f a b rfl).elim
      · rw [mkApp]; simp [mkFn,exEvalModel]

theorem mkCardFreshDistinct : ∀ {S pre ns U ρ} {s : Subst} {v}, Run thy.equations thy.sig thy.protocol S pre ns → LStep thy.equations thy.sig thy.protocol S ρ U → ρ.EqE thy.equations thy.sig (rule_Create_Card_C8.subst s) → s.valuation thy.sig → mkFrVar rule_Create_Card_C8 v → s v ≠ iaFreshV s "MK" := by
  intro S pre ns U ρ s v hr hl he hs ⟨hv,hm,hne⟩ heq
  have hh : frFact (.var v) = frFact (iaFreshV Term.var "PAN") ∨ frFact (.var v) = frFact (iaFreshV Term.var "expDate") ∨ frFact (.var v) = frFact (iaFreshV Term.var "MK") := by
    simpa [rule_Create_Card_C8,frFact,iaFreshV] using hm
  have hv' : v = ⟨"PAN",.fresh⟩ ∨ v = ⟨"expDate",.fresh⟩ := by
    simp only [frFact,iaFreshV,Fact.mk.injEq,List.cons.injEq,Term.var.injEq,true_and,and_true] at hh
    rcases hh with h|h|h
    · exact .inl h
    · exact .inr h
    · subst v; exact (hne rfl rfl).elim
  let x := iaFreshV s "MK"
  have hx : x.isFreshName := iaAJFrShape s ⟨"MK",.fresh⟩ hs rfl
  let tail : List Fact := [⟨⟨"LtkIssuer",true,2⟩,[iaPubV s "Issuer",iaFreshV s "privkIssuer"]⟩,⟨⟨"CertIssuer",true,2⟩,[iaPubV s "Issuer",iaMsgV s "certIssuer"]⟩,⟨⟨"IssuingCA",true,2⟩,[iaPubV s "Issuer",iaPubV s "CA"]⟩,exIn (exB (iaMsgV s "Data1") (iaMsgV s "Data2"))]
  let a := frFact (iaFreshV s "PAN")
  let b := frFact (iaFreshV s "expDate")
  let c := frFact x
  have hpre : (rule_Create_Card_C8.subst s).prems = a ::ₘ b ::ₘ c ::ₘ (tail : Multiset Fact) := rfl
  have hd : ∃ rest, (rule_Create_Card_C8.subst s).prems = c ::ₘ c ::ₘ rest := by
    rw [hpre]
    rcases hv' with rfl | rfl
    · refine ⟨b ::ₘ ↑tail,?_⟩
      rw [show a = c from congrArg frFact heq,Multiset.cons_swap b c]
    · refine ⟨a ::ₘ ↑tail,?_⟩
      rw [show b = c from congrArg frFact heq,Multiset.cons_swap a c,Multiset.cons_swap a c]
  obtain ⟨rest,hrest⟩ := hd
  have hp := he.2.1.symm
  rw [hrest] at hp
  obtain ⟨a',as',ha,hA,hρ⟩ := Multiset.rel_cons_left.mp hp
  obtain ⟨b',bs,hb,_,rfl⟩ := Multiset.rel_cons_left.mp hA
  have h1 := mkActualFreshFact hr hl (f:=a') (by simp [hρ]) hx ha
  have h2 := mkActualFreshFact hr hl (f:=b') (by simp [hρ]) hx hb
  obtain ⟨_,_,_,_,_,_,hsub,_⟩ := hl
  have hle := (Multiset.le_iff_count.mp hsub) (frFact x)
  have hbound := (iaFrUnique hr x).1
  rw [hρ,h1,h2] at hle
  have hfilter : lfacts (frFact x ::ₘ frFact x ::ₘ bs) = frFact x ::ₘ frFact x ::ₘ lfacts bs := by simp [lfacts,frFact]
  rw [hfilter] at hle
  simp only [Multiset.count_cons,if_pos rfl,if_true] at hle
  omega

theorem mkVisibleSound : ∀ (x : Term) (s : Subst) (t : Term), mkEval x (t.subst s) = (fun _ => false) → ∀ v ∈ mkVisible t, mkEval x (s v) = (fun _ => false) := by
  intro x s t
  induction t using mkVisible.induct with
  | case1 v => simp [mkVisible]
  | case2 f a b hf ia ib =>
    rw [mkVisible.eq_2,if_pos hf,mkApp]
    rcases f with ⟨n,k⟩
    change n = "pair" at hf
    subst n
    intro h v hv
    rcases List.mem_append.mp hv with hv | hv
    · apply ia _ v hv
      funext n
      have hh := congrFun h (2*n)
      simpa [mkFn,exEvalModel,show 2*n%2 = 0 by omega,show 2*n/2 = n by omega] using hh
    · apply ib _ v hv
      funext n
      have hh := congrFun h (2*n+1)
      simpa [mkFn,exEvalModel,show (2*n+1)%2 = 1 by omega, show (2*n+1)/2 = n by omega] using hh
  | case3 f a b hn hf ih =>
    rw [mkVisible.eq_2,if_neg hn,if_pos hf,mkApp]
    rcases f with ⟨n,k⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with h|h|h|h|h <;> change n = _ at h <;> subst n <;> exact ih
  | case4 f a b hn hf => simp [mkVisible.eq_2,hn,hf]
  | case5 f a hf ih =>
    rw [mkVisible.eq_3,if_pos hf,mkApp]
    rcases f with ⟨n,k⟩
    change n = "inv" at hf
    subst n
    exact ih
  | case6 f a hf => simp [mkVisible.eq_3,hf]
  | case7 t h₁ h₂ h₃ => simp [mkVisible.eq_4 t h₁ h₂ h₃]

theorem mkNormalStep : ∀ (m : String) (r : Rule) (s : Subst), msNoLit r → (∀ f ∈ r.concs, mkTracked f → ∀ v ∈ f.args.flatMap mkDeps, mkCovered r v) → s.valuation thy.sig → (∀ v, mkFrVar r v → s v ≠ exF m) → (∀ f ∈ r.prems, mkSafe (exF m) (f.subst s)) → ∀ f ∈ r.concs, mkSafe (exF m) (f.subst s) := by
  intro m r s hl hc hs hfr hin f hf hf' t ht
  simp only [Fact.subst_args,List.mem_map] at ht
  obtain ⟨t,ht,rfl⟩ := ht
  apply mkDepsSound
  · have hnil := hl f (by simp [hf])
    cases h : msSupport t with
    | nil => rfl
    | cons a as =>
      have hm : a ∈ f.args.flatMap msSupport := List.mem_flatMap.mpr ⟨t,ht,by simp [h]⟩
      simp [hnil] at hm
  · intro v hv
    rcases hc f hf hf' v (List.mem_flatMap.mpr ⟨t,ht,hv⟩) with hp | hp | hp
    · obtain ⟨p,hp⟩ := iaPubValShape s v hs hp
      exact mkFreshEval (by simp [hp,exF]) ⟨_,hp⟩
    · obtain ⟨p,hp'⟩ := iaFreshValShape s v hs hp.1
      exact mkFreshEval (hfr v hp) ⟨_,hp'⟩
    · classical
      push_neg at hp
      obtain ⟨p,hp,hk,u,hu,hv⟩ := hp
      have h := hin p hp hk (u.subst s) (by simpa only [Fact.subst_args] using List.mem_map_of_mem hu)
      exact mkVisibleSound _ s u h v hv

theorem mkCardRowFr : ∀ {S pre ns rs ρ} {s : Subst}, iaRecordedRun S pre ns rs → ρ ∈ rs → ρ.EqE thy.equations thy.sig (rule_Create_Card_C8.subst s) → s.valuation thy.sig → frFact (iaFreshV s "MK") ∈ ρ.prems := by
  intro S pre ns rs ρ s hr hm he hs
  apply iaAJRowFr hr hm he _ (iaAJFrShape s ⟨"MK",.fresh⟩ hs rfl)
  rw [Rule.subst_prems]
  exact Multiset.mem_map.mpr ⟨frFact (iaFreshV Term.var "MK"), (by decide : _ ∈ rule_Create_Card_C8.prems),rfl⟩

theorem mkSameCardFields : ∀ {s a : Subst}, (rule_Create_Card_C8.subst s).EqE thy.equations thy.sig (rule_Create_Card_C8.subst a) → EqE thy.equations thy.sig (iaFreshV s "PAN") (iaFreshV a "PAN") ∧ EqE thy.equations thy.sig (iaFreshV s "MK") (iaFreshV a "MK") := by
  intro s a he
  have hmem : mkShk s ∈ (rule_Create_Card_C8.subst s).concs := by
    rw [Rule.subst_concs]
    exact Multiset.mem_map.mpr ⟨mkShk Term.var,(by decide : mkShk Term.var ∈ rule_Create_Card_C8.concs),rfl⟩
  obtain ⟨f,hf,hE⟩ := he.2.2.2.mem hmem
  simp only [Rule.subst_concs,Multiset.mem_map] at hf
  obtain ⟨f,hf,rfl⟩ := hf
  have hm := iaShkProducer (Set.mem_union_left _ (Theory.mem_allRules_of_mem (show rule_Create_Card_C8 ∈ thy.rules by simp [thy]))) f hf (congrArg FactSymbol.name hE.1.symm)
  have hf' : f = mkShk Term.var := hm.2
  subst f
  exact ⟨iaFactArgEq hE (i:=0) rfl rfl,iaFactArgEq hE (i:=1) rfl rfl⟩

theorem mkShkLookup : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls} {s : Subst}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (mkShk s) u) → ∃ ρ ∈ rs, ∃ b : Subst, b.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (rule_Create_Card_C8.subst b) ∧ EqE thy.equations thy.sig (iaFreshV s "PAN") (iaFreshV b "PAN") ∧ EqE thy.equations thy.sig (iaFreshV s "MK") (iaFreshV b "MK") := by
  intro n tr rs S pre ns ls s hp hm
  obtain ⟨P,pp,nn,ll,acts,post,ρ,r,b,_,_,hρ,hR,hb,hE,⟨g,hg,hge⟩,_⟩ := iaAJLookup hp hm
  obtain ⟨rfl,hg'⟩ := iaShkProducer hR g hg (congrArg FactSymbol.name hge.1.symm)
  have heq : g = mkShk Term.var := hg'
  subst g
  exact ⟨ρ,hρ,b,hb,hE,iaFactArgEq hge (i:=0) rfl rfl,iaFactArgEq hge (i:=1) rfl rfl⟩

theorem mkNamedCard : ∀ r ∈ thy.rules, r.name = "Create_Card_C8" → r = rule_Create_Card_C8 := by
  intro r hr
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel

theorem mkMDfnSafe : ∀ x f (s : Subst), f ∈ thy.sig.symbols → (∀ p ∈ (MD.fn f).prems, mkSafe x (p.subst s)) → ∀ g ∈ (MD.fn f).concs, mkSafe x (g.subst s) := by
  intro x f s hf hin g hg _ t ht
  simp only [MD.fn,Multiset.mem_singleton] at hg
  subst g
  simp only [Fact.subst_args,List.mem_map,kFact] at ht
  obtain ⟨_,ht,rfl⟩ := ht
  simp only [List.mem_singleton] at ht
  subst ht
  rw [mkApp]
  have hz : ∀ t ∈ MD.args f.arity, mkEval x (t.subst s) = (fun _ => false) := by
    intro t ht
    have h := hin (kFact t) (Multiset.mem_coe.mpr (List.mem_map_of_mem ht))
    exact h rfl _ (by simp [kFact])
  have h := iaSigArityOK f hf
  clear hf hin
  rcases f with ⟨nm,k⟩
  change (k = 0 ∧ nm ∈ iaSigZero) ∨ (k = 1 ∧ nm ∈ iaSigOne) ∨ (k = 2 ∧ nm ∈ iaSigTwo) ∨ (k = 3 ∧ nm ∈ iaSigThree) at h
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · change mkFn _ [] = _
    simp [mkFn,exEvalModel]
  · change mkFn _ [mkEval x ((MD.x 0).subst s)] = _
    rw [hz (MD.x 0) (show MD.x 0 ∈ MD.args 1 by decide)]
    simp only [iaSigOne,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · change mkFn _ [mkEval x ((MD.x 0).subst s),mkEval x ((MD.x 1).subst s)] = _
    rw [hz (MD.x 0) (show MD.x 0 ∈ MD.args 2 by decide),hz (MD.x 1) (show MD.x 1 ∈ MD.args 2 by decide)]
    simp only [iaSigTwo,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [mkFn,exEvalModel]
  · change mkFn _ [_,_,_] = _
    simp [mkFn,exEvalModel]

theorem mkCreateLookup : ∀ {n : Nat} {tr : Trace n} {rs S pre ns q t}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → iaAt tr q (iaUnary "SecretMK" t) → ∃ ρ ∈ rs, ∃ a : Subst, a.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (rule_Create_Card_C8.subst a) ∧ EqE thy.equations thy.sig t (iaFreshV a "MK") ∧ iaAt tr q (iaUnary "Honest" (iaFreshV a "PAN")) := by
  intro n tr rs S pre ns q t htr hr hsec
  obtain ⟨i,hi,acts,ha,g,hg,hge⟩ := iaAJTraceList htr hsec
  obtain ⟨P,pp,nn,ls,ρ,r,s,post,hpp,hrs,hpre,hR,hs,he,hacts,hprem⟩ := iaRecordedIndex hr i acts ha
  have hh := hacts.mem (Multiset.mem_coe.mpr hg)
  obtain ⟨f,hf,hE⟩ := hh
  simp only [Rule.subst_acts,Multiset.mem_map] at hf
  obtain ⟨f,hf,rfl⟩ := hf
  have h := hge.trans hE
  obtain ⟨rfl,rfl⟩ := mkMarkOrigin r hR f hf (congrArg FactSymbol.name h.1.symm)
  refine ⟨ρ,by simp [hrs],s,hs,he,iaFactArgEq h (i:=0) rfl rfl,?_⟩
  let hh := iaUnary "Honest" (iaFreshV Term.var "PAN")
  have hm : hh ∈ rule_Create_Card_C8.acts := by decide
  have hg' : hh.subst s ∈ (rule_Create_Card_C8.subst s).acts := by rw [Rule.subst_acts]; exact Multiset.mem_map.mpr ⟨hh,hm,rfl⟩
  obtain ⟨z,hz,hze⟩ := hacts.symm.mem hg'
  rw [hi]
  exact iaAtListToTrace htr ⟨acts,ha,z,Multiset.mem_coe.mp hz,hze⟩

theorem mkActionKOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ f ∈ r.acts, f.symbol.name = "K" → r = MD.inn ∧ f = kFact (MD.x 0) := by
  intro r hr f hf hn
  rcases Set.mem_union _ _ _ |>.mp hr with hr | hr
  · rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
    · have hh : ∀ g ∈ r.acts, g.symbol.name ≠ "K" := by
        simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel
      exact (hh f hf hn).elim
    · simpa [MD.out] using hf
    · exact ⟨rfl,by simpa [MD.inn] using hf⟩
    · simpa [MD.fresh] using hf
    · simpa [MD.pub] using hf
    · simpa [MD.fn] using hf
  · rw [Set.mem_singleton_iff] at hr
    subst r
    simpa [freshRule] using hf

theorem mkProtFresh : ∀ {F tr ns rs S pp nn ls ρ₀ ρ r U} {a s : Subst}, iaRecordedRun F tr ns rs → iaRecordedRun S pp nn ls → ρ₀ ∈ rs → ρ ∈ rs → frFact (iaFreshV a "MK") ∈ ρ₀.prems → ρ₀.EqE thy.equations thy.sig (rule_Create_Card_C8.subst a) → a.valuation thy.sig → LStep thy.equations thy.sig thy.protocol S ρ U → ρ.EqE thy.equations thy.sig (r.subst s) → s.valuation thy.sig → (r.name = "Create_Card_C8" → r = rule_Create_Card_C8) → ∀ v, mkFrVar r v → s v ≠ iaFreshV a "MK" := by
  intro F tr ns rs S pp nn ls ρ₀ ρ r U a s hr hp h₀ hρ hmk hE₀ ha hst hE hs hc v hv heq
  have hf : frFact (s v) ∈ (r.subst s).prems := by
    rw [Rule.subst_prems]
    exact Multiset.mem_map.mpr ⟨frFact (.var v),hv.2.1,rfl⟩
  have hx := iaAJFrShape s v hs hv.1
  have hff := iaAJRowFr hr hρ hE hf hx
  rw [heq] at hff
  have he := iaAJSpentSame hr hρ h₀ hff hmk
  have hname : r.name = "Create_Card_C8" := hE.1.symm.trans ((congrArg Rule.name he).trans hE₀.1)
  have hrc := hc hname
  subst r ρ₀
  have hkm := (mkSameCardFields (hE.symm.trans hE₀)).2
  have hkm' := iaFreshValInject hs ha (v:=⟨"MK",.fresh⟩) (w:=⟨"MK",.fresh⟩) rfl rfl hkm
  exact mkCardFreshDistinct (iaRecordedErase hp) hst hE hs hv (heq.trans hkm'.symm)

theorem mkMDBase : ∀ x (s : Subst), ((∀ p ∈ MD.out.prems, mkSafe x (p.subst s)) → ∀ f ∈ MD.out.concs, mkSafe x (f.subst s)) ∧ ((∀ p ∈ MD.inn.prems, mkSafe x (p.subst s)) → ∀ f ∈ MD.inn.concs, mkSafe x (f.subst s)) ∧ (mkEval x (s ⟨"x.0",.fresh⟩) = (fun _ => false) → ∀ f ∈ MD.fresh.concs, mkSafe x (f.subst s)) ∧ (mkEval x (s ⟨"x.0",.pub⟩) = (fun _ => false) → ∀ f ∈ MD.pub.concs, mkSafe x (f.subst s)) ∧ (∀ f ∈ freshRule.concs, mkSafe x (f.subst s)) := by
  intro x s
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h f hf _ t ht
    rw [show f = kFact (MD.x 0) from Multiset.mem_singleton.mp hf] at ht
    let p : Fact := ⟨⟨"Out",false,1⟩,[MD.x 0]⟩
    exact h p (by decide) rfl t ht
  · intro h f hf _ t ht
    have hf' : f = exIn (MD.x 0) := Multiset.mem_singleton.mp hf
    subst f
    exact h (kFact (MD.x 0)) (by decide) rfl t ht
  · intro h f hf _ t ht
    have hf' : f = kFact (MD.x 0 .fresh) := Multiset.mem_singleton.mp hf
    subst f
    change t ∈ [s ⟨"x.0",.fresh⟩] at ht
    rw [List.mem_singleton.mp ht]
    exact h
  · intro h f hf _ t ht
    have hf' : f = kFact (MD.x 0 .pub) := Multiset.mem_singleton.mp hf
    subst f
    change t ∈ [s ⟨"x.0",.pub⟩] at ht
    rw [List.mem_singleton.mp ht]
    exact h
  · intro f hf ht
    have hf' : f = frFact (.var ⟨"x",.fresh⟩) := Multiset.mem_singleton.mp hf
    subst f
    cases ht

theorem mkKSafe : ∀ {n : Nat} {tr : Trace n} {rs S pre ns q x t}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → mkLicense tr rs x → iaAt tr q (kFact t) → mkEval x t = (fun _ => false) := by
  intro n tr rs S pre ns q x t ht hr hcl hk
  obtain ⟨P,pp,nn,ls,r,s,hp,hR,hs,⟨g,hg,hge⟩,_,hpr⟩ := iaAJActionLookup ht hr hk
  obtain ⟨rfl,rfl⟩ := mkActionKOrigin r hR g hg (congrArg FactSymbol.name hge.1.symm)
  obtain ⟨u,hu,he⟩ := hpr (kFact (MD.x 0)) (by decide)
  have hx := mkFactSafeCong (hge.trans he) (mkRunSafe hcl hp u hu)
  exact hx rfl t (by simp [kFact])

theorem mkCompSafe : ∀ {n : Nat} {tr : Trace n} {F pre ns rs S pp nn ls ρ₀ ρ U} {a s : Subst}, iaRecordedRun F pre ns rs → iaAJPrefix tr rs S pp nn ls → ρ₀ ∈ rs → frFact (iaFreshV a "MK") ∈ ρ₀.prems → ρ₀.EqE thy.equations thy.sig (rule_Create_Card_C8.subst a) → a.valuation thy.sig → iaNoCompTerm tr (iaFreshV a "PAN") → tr.toList[pp.length]? = some (TamarinLib.set ρ.acts) → LStep thy.equations thy.sig thy.protocol S ρ U → ρ.EqE thy.equations thy.sig (rule_Compromise_Issuer_Card_ShK.subst s) → s.valuation thy.sig → ∀ f ∈ rule_Compromise_Issuer_Card_ShK.concs, mkSafe (iaFreshV a "MK") (f.subst s) := by
  intro n tr F pre ns rs S pp nn ls ρ₀ ρ U a s hr hp hm hfr he₀ ha hnone hat hl he hs f hf _ t ht
  have hmk : iaFreshV s "MK" ≠ iaFreshV a "MK" := by
    intro hx
    obtain ⟨ρ',hm',b,hb,he',hpan,hkey⟩ := mkShkLookup hp (iaAJPremiseOfStep hl he (f := mkShk Term.var) (by decide))
    have hx' : iaFreshV s "MK" = iaFreshV b "MK" := iaFreshValInject (v:=⟨"MK",.fresh⟩) (w:=⟨"MK",.fresh⟩) hs hb rfl rfl hkey
    have hfr' := mkCardRowFr hr hm' he' hb
    rw [← hx',hx] at hfr'
    have heq := iaAJSpentSame hr hm' hm hfr' hfr
    subst ρ'
    have hp' := (mkSameCardFields (he'.symm.trans he₀)).1
    have hh : iaAt tr ((pp.length : Rat)+1) (iaUnary "Compromise" (iaFreshV s "PAN")) := iaAJWorldAt hat he (p := iaUnary "Compromise" (iaFreshV Term.var "PAN")) (by decide)
    have ht : Fact.EqE thy.equations thy.sig (iaUnary "Compromise" (iaFreshV a "PAN")) (iaUnary "Compromise" (iaFreshV s "PAN")) := ⟨rfl,.cons (hpan.trans hp').symm .nil⟩
    exact hnone _ (iaAtCong ht hh)
  simp only [rule_Compromise_Issuer_Card_ShK,Multiset.mem_coe,List.mem_singleton] at hf
  subst f
  have ht' : t = iaFreshV s "MK" := by simpa [Fact.subst,iaFreshV] using ht
  subst t
  obtain ⟨m,hm'⟩ := iaFreshValShape s ⟨"MK",.fresh⟩ hs rfl
  exact mkFreshEval hmk ⟨_,hm'⟩

theorem mkSelectedLicense : ∀ {n : Nat} {tr : Trace n} {F pre ns rs ρ₀} {a : Subst}, iaRecordedRun F pre ns rs → ρ₀ ∈ rs → ρ₀.EqE thy.equations thy.sig (rule_Create_Card_C8.subst a) → a.valuation thy.sig → iaNoCompTerm tr (iaFreshV a "PAN") → mkLicense tr rs (iaFreshV a "MK") := by
  intro n tr F pre ns rs ρ₀ a hr h₀ he₀ ha hnone S U pp nn ls ρ r s hp hL hat hst hR he hs hin
  have hρ : ρ ∈ rs := hL.subset (by simp)
  have hfr := mkCardRowFr hr h₀ he₀ ha
  obtain ⟨m,hm⟩ := iaFreshValShape a ⟨"MK",.fresh⟩ ha rfl
  change iaFreshV a "MK" = exF m at hm
  rcases Set.mem_union _ _ _ |>.mp hR with hR | hR
  · rcases Theory.mem_allRules.mp hR with hR | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · rcases (mkProtocolCert r hR).1 with h | h
      · subst r
        exact mkCompSafe hr hp h₀ hfr he₀ ha hnone hat hst he hs
      · have hne := mkProtFresh hr hp.2.2 h₀ hρ hfr he₀ ha hst he hs (mkNamedCard r hR)
        rw [hm] at hne hin ⊢
        exact mkNormalStep m r s (msCert_rule r hR).1 h hs hne hin
    · exact (mkMDBase _ s).1 hin
    · exact (mkMDBase _ s).2.1 hin
    · apply (mkMDBase _ s).2.2.1
      have hne := mkProtFresh hr hp.2.2 h₀ hρ hfr he₀ ha hst he hs (show MD.fresh.name = "Create_Card_C8" → MD.fresh = rule_Create_Card_C8 by decide)
      obtain ⟨v,hv⟩ := iaFreshValShape s ⟨"x.0",.fresh⟩ hs rfl
      exact mkFreshEval (hne _ (by decide : mkFrVar MD.fresh ⟨"x.0",.fresh⟩)) ⟨_,hv⟩
    · apply (mkMDBase _ s).2.2.2.1
      obtain ⟨v,hv⟩ := iaPubValShape s ⟨"x.0",.pub⟩ hs rfl
      exact mkFreshEval (by simp [hv,hm,exF]) ⟨_,hv⟩
    · exact mkMDfnSafe _ f s hf hin
  · rw [Set.mem_singleton_iff] at hR
    subst r
    exact (mkMDBase _ s).2.2.2.2

def pcHonestIDs : List Var := [⟨"CA", .pub⟩, ⟨"Issuer", .pub⟩, ⟨"PAN", .fresh⟩]
def pcWorld (s : Subst) : Subst := fun v => if v = ⟨"Terminal",.pub⟩ then s ⟨"CA",.pub⟩ else s v

theorem pcKnowledgeSafe : ∀ {n : Nat} {tr : Trace n} {rs S pre ns q c seed t}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → iaAJStepLicense tr rs c seed → iaAt tr q (kFact t) → iaAJGood seed (iaAugEv c t) := by
  intro n tr rs S pre ns q c seed t ht hr hcl hk
  obtain ⟨P,pp,nn,ls,r,s,hp,hR,hs,⟨g,hg,hge⟩,_,hpr⟩ := iaAJActionLookup ht hr hk
  obtain ⟨rfl,rfl⟩ := mkActionKOrigin r hR g hg (congrArg FactSymbol.name hge.1.symm)
  obtain ⟨u,hu,he⟩ := hpr (kFact (MD.x 0)) (by decide)
  exact iaAJKnowState (iaAJRunLicensed hcl hp) ⟨u,hu,hge.trans he⟩

theorem pcMarkOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ f ∈ r.acts, f.symbol.name = "SecretECCPrivkCard" → r = rule_Set_Records_C8 ∧ f = iaUnary "SecretECCPrivkCard" (iaFreshV Term.var "dC") := by
  intro r hr f hf hn
  rcases Set.mem_union _ _ _ |>.mp hr with hr | hr
  · rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨g,hg,rfl⟩
    · have hh : ∀ f ∈ r.acts, f.symbol.name = "SecretECCPrivkCard" → r = rule_Set_Records_C8 ∧ f = iaUnary "SecretECCPrivkCard" (iaFreshV Term.var "dC") := by
        simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> decide +kernel
      exact hh f hf hn
    · simpa [MD.out] using hf
    · simp [MD.inn] at hf
      subst f
      contradiction
    · simpa [MD.fresh] using hf
    · simpa [MD.pub] using hf
    · simpa [MD.fn] using hf
  · rw [Set.mem_singleton_iff] at hr
    subst r
    simpa [freshRule] using hf

theorem pcRecordLookup : ∀ {n : Nat} {tr : Trace n} {rs S pre ns q t}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → iaAt tr q (iaUnary "SecretECCPrivkCard" t) → ∃ a : Subst, a.valuation thy.sig ∧ iaAJRow rs rule_Set_Records_C8 a ∧ EqE thy.equations thy.sig t (iaFreshV a "dC") ∧ (∀ v ∈ pcHonestIDs, iaAt tr q (iaUnary "Honest" (a v))) := by
  intro n tr rs S pre ns q t htr hr hsec
  obtain ⟨i,hi,acts,ha,g,hg,hge⟩ := iaAJTraceList htr hsec
  obtain ⟨P,pp,nn,ls,ρ,r,s,post,hpp,hrs,hpre,hR,hs,he,hacts,hprem⟩ := iaRecordedIndex hr i acts ha
  obtain ⟨f,hf,hE⟩ := hacts.mem (Multiset.mem_coe.mpr hg)
  simp only [Rule.subst_acts,Multiset.mem_map] at hf
  obtain ⟨f,hf,rfl⟩ := hf
  have h := hge.trans hE
  obtain ⟨rfl,rfl⟩ := pcMarkOrigin r hR f hf (congrArg FactSymbol.name h.1.symm)
  refine ⟨s,hs,⟨ρ,by simp [hrs],he⟩,iaFactArgEq h (i:=0) rfl rfl,?_⟩
  intro v hv
  let hh := iaUnary "Honest" (.var v)
  have hm : hh ∈ rule_Set_Records_C8.acts := by
    simp only [pcHonestIDs,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl <;> decide
  have hg' : hh.subst s ∈ (rule_Set_Records_C8.subst s).acts := Multiset.mem_map.mpr ⟨hh,hm,rfl⟩
  obtain ⟨z,hz,hze⟩ := hacts.symm.mem hg'
  rw [hi]
  exact iaAtListToTrace htr ⟨acts,ha,z,Multiset.mem_coe.mp hz,hze⟩

theorem pcWorldNoComp : ∀ {n : Nat} {tr : Trace n} {a : Subst}, (∀ v ∈ pcHonestIDs, iaNoCompTerm tr (a v)) → iaAJNoComp tr (pcWorld a) := by
  intro n tr a h v hv
  simp only [iaIDs,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact h ⟨"CA",.pub⟩ (by decide)
  · exact h ⟨"Issuer",.pub⟩ (by decide)
  · exact h ⟨"CA",.pub⟩ (by decide)
  · exact h ⟨"PAN",.fresh⟩ (by decide)

def pnFst (t : Term) := exA "fst" [t]
def pnSnd (t : Term) := exA "snd" [t]
def pnGpo := exGPOResp exBlindC exDHC
def pnBlind := pnFst (pnSnd (pnSnd pnGpo))
def pnKey := exKC (exExp pnBlind (exF "dt"))
def pnCipher := pnFst (exRecords exDHC)
def pnPlain := exA "sdec" [pnCipher,pnKey]
def pnFinal := pnFst pnPlain
def pnMore : List ExCmd := [
  exR rule_Compromise_Terminal_ECC [exN "dT" "dt"], exRead (exF "dt"),
  exBuild "snd" [pnGpo], exBuild "snd" [pnSnd pnGpo],
  exBuild "fst" [pnSnd (pnSnd pnGpo)], exBuild "exp" [pnBlind,exF "dt"],
  exBuild "KDF_SKc" [exExp pnBlind (exF "dt")], exBuild "fst" [exRecords exDHC],
  exBuild "sdec" [pnCipher,pnKey], exBuild "fst" [pnPlain], exSend pnFinal]
def pnPlan := exPlan1 ++ pnMore
def pnTr := pnPlan.map exErase
def pnPlainExpected := exB exPAN (exB (exF "expiry") (exB exCertBody4 exSig4))

theorem pnProfiles : exProfile pnTr "Once" (exOnceData.take 3) ∧ exProfile pnTr "Role" exRoleData ∧ exProfile pnTr "Eq" exEqData ∧ exProfile pnTr "NEq" [] ∧ exProfile pnTr "ValidCVM" [] ∧ exProfile pnTr "CompatibleCVM" [] ∧ exProfile pnTr "SupportedCVM" [] ∧ exProfile pnTr "Compromise" [exAt 40 [exTerminal]] := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 0 in
    decide +kernel

theorem pnReady : exCheck 0 pnPlan := by
  apply exCheckAppend _ _ _ exReady1
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 0 in
    decide +kernel

theorem pnProjEq : ∀ (b : Bool) (x y : Term), exValCheck [exV "x.1" x, exV "x.2" y] = true → EqE thy.equations thy.sig ((if b then pnSnd else pnFst) (exB x y)) (if b then y else x) := by
  intro b x y hw
  let l := [exV "x.1" x, exV "x.2" y]
  have hs := (exValSound _ hw).2
  cases b
  · let e : Equation := ⟨pnFst (exB (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)), .var ⟨"x.1",.msg⟩⟩
    exact EqE.ax e (Subst.ofList l) (by simp [e,pnFst,exA,exB,msPair,thy]) (by simp [e,pnFst,exA,exB,msPair,Equation.wellSorted,Term.wellSorted,thy]) hs
  · let e : Equation := ⟨pnSnd (exB (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)), .var ⟨"x.2",.msg⟩⟩
    exact EqE.ax e (Subst.ofList l) (by simp [e,pnSnd,exA,exB,msPair,thy]) (by simp [e,pnSnd,exA,exB,msPair,Equation.wellSorted,Term.wellSorted,thy]) hs

theorem pnCipherEq : EqE thy.equations thy.sig pnCipher (msSenc pnPlainExpected (exKC exDHC)) := by
  exact pnProjEq false _ _ (by decide +kernel)

theorem pnBlindEq : EqE thy.equations thy.sig pnBlind exBlindC := by
  have h₁ : EqE thy.equations thy.sig (pnSnd pnGpo) (exB (exP "AFL") (exB exBlindC (msSenc (exB (exP "CMC") (exF "r")) (exKC exDHC)))) := pnProjEq true _ _ (by decide +kernel)
  have h₂ : EqE thy.equations thy.sig (pnSnd (pnSnd pnGpo)) (exB exBlindC (msSenc (exB (exP "CMC") (exF "r")) (exKC exDHC))) := (exCong ⟨"snd",1⟩ (by decide +kernel) (by decide +kernel) (.cons h₁ .nil)).trans (pnProjEq true _ _ (by decide +kernel))
  exact (exCong ⟨"fst",1⟩ (by decide +kernel) (by decide +kernel) (.cons h₂ .nil)).trans (pnProjEq false _ _ (by decide +kernel))

theorem pnDecryptEq : ∀ (x y : Term), exValCheck [exV "x.1" x, exV "x.2" y] = true → EqE thy.equations thy.sig (exA "sdec" [msSenc x y,y]) x := by
  intro x y h
  let a : Term := .var ⟨"x.1",.msg⟩
  let b : Term := .var ⟨"x.2",.msg⟩
  let e : Equation := ⟨exA "sdec" [msSenc a b,b],a⟩
  exact EqE.ax e (Subst.ofList [exV "x.1" x,exV "x.2" y]) (by simp [e,a,b,exA,msSenc,thy]) (by simp [e,a,b,exA,msSenc,thy,Equation.wellSorted,Term.wellSorted]) (exValSound _ h).2

theorem pnLegalsMore : ∀ c ∈ pnMore, exLegal c := by
  intro c hc
  simp only [pnMore,List.mem_cons,List.not_mem_nil,or_false] at hc
  repeat' rcases hc with hc | hc
  all_goals try subst c
  all_goals first
    | (apply exPassLegal <;> first | apply EqE.refl | decide +kernel)
    | (apply exRuleLegal _ _ _ (by decide +kernel); first
      | exact Theory.md_mem_allRules (MD.out_mem _)
      | exact Theory.md_mem_allRules (MD.fn_mem (by simp [thy]))
      | exact Theory.mem_allRules_of_mem (by simp [thy]))

theorem pnActualTrace : thy.Traces (exTrace pnTr) := by
  have hnil : exRunM 0 [] [] := ⟨[],[],rfl,rfl,Run.nil⟩
  have hl : ∀ c ∈ pnPlan, exLegal c := by
    intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact exLegals1 c h
    · exact pnLegalsMore c h
  have hn : (exFreshes pnPlan ++ []).Nodup := by decide +kernel
  exact exRunTrace (exPlay pnPlan hnil pnReady hl hn)

theorem pnAdmissible : thy.Admissible (exTrace pnTr) := by
  obtain ⟨po,pr,pe,pn,pv,pc,ps,px⟩ := pnProfiles
  intro ρ hρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hρ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro θ a b i h
    obtain ⟨n,x,y,hm,_,hx,hy⟩ := exAtom2 pe h
    obtain ⟨u,v,hu,he⟩ := exEqRows (n,[x,y]) hm
    obtain ⟨rfl,rfl⟩ : x = u ∧ y = v := by simpa using hu
    exact hx.trans (he.trans hy.symm)
  · intro θ a i h
    obtain ⟨n,x,y,hm,_,hx,hy⟩ := exAtom2 pn h
    simp at hm
  · intro θ a i j h
    obtain ⟨n,x,hn,ht,hx⟩ := exAtom1 po h.1
    obtain ⟨m,y,hm,ht',hy⟩ := exAtom1 po h.2
    have he : n = m := exDataChecks.1 (n,[x]) (List.mem_of_mem_take hn) (m,[y]) (List.mem_of_mem_take hm) (by simp [exCodeCong (hx.symm.trans hy)])
    subst m
    exact ht.trans ht'.symm
  · intro θ a r1 r2 i j h
    obtain ⟨n,x,y,hn,_,hx,hy⟩ := exAtom2 pr h.1
    obtain ⟨m,u,v,hm,_,hu,hv⟩ := exAtom2 pr h.2
    have he : [x,y] = [u,v] := exDataChecks.2.1 (n,[x,y]) hn (m,[u,v]) hm (exCodeCong (hx.symm.trans hu))
    obtain ⟨rfl,rfl⟩ : x = u ∧ y = v := by simpa using he
    exact hy.trans hv.symm
  · intro θ c i h
    obtain ⟨n,x,hn,_,hx⟩ := exAtom1 pv h
    simp at hn
  · intro θ p i j h
    obtain ⟨n,x,y,hn,_,hx,hy⟩ := exAtom2 ps h.1
    simp at hn
  · intro θ c d i h
    obtain ⟨n,x,y,hn,_,hx,hy⟩ := exAtom2 pc h
    simp at hn

theorem pnKeyEq : EqE thy.equations thy.sig pnKey (exKC exDHC) := by
    have h : EqE thy.equations thy.sig (exExp pnBlind (exF "dt")) (exExp exBlindC (exF "dt")) := by
      apply exCong ⟨"exp",2⟩ (by decide) (by decide)
      exact .cons pnBlindEq (.cons (.refl _) .nil)
    have h' : EqE thy.equations thy.sig (exExp exBlindC (exF "dt")) exDHT := by
      apply exCong ⟨"exp",2⟩ (by decide) (by decide)
      exact .cons exEquiv.1 (.cons (.refl _) .nil)
    unfold pnKey exKC exA
    apply exCong ⟨"KDF_SKc",1⟩ (by decide) (by decide)
    exact .cons (h.trans (h'.trans exEquiv.2.symm)) .nil

theorem pnHonestProfile : exProfile pnTr "Honest" [exAt 11 [exCA], exAt 11 [exIssuer], exAt 11 [exPAN], exAt 13 [exCA], exAt 13 [exIssuer], exAt 13 [exPAN]] := by
    decide

theorem pnFinalEq : EqE thy.equations thy.sig pnFinal exPAN := by
    have hp : EqE thy.equations thy.sig pnPlain (exA "sdec" [msSenc pnPlainExpected (exKC exDHC),exKC exDHC]) := by
      unfold pnPlain exA
      apply exCong ⟨"sdec",2⟩ (by decide) (by decide)
      exact .cons pnCipherEq (.cons pnKeyEq .nil)
    have hd : EqE thy.equations thy.sig pnPlain pnPlainExpected := hp.trans (pnDecryptEq _ _ (by decide))
    have hf : EqE thy.equations thy.sig pnFinal (pnFst pnPlainExpected) := by
      unfold pnFinal pnFst exA
      apply exCong ⟨"fst",1⟩ (by decide) (by decide)
      exact .cons hd .nil
    exact hf.trans (pnProjEq false exPAN (exB (exF "expiry") (exB exCertBody4 exSig4)) (by decide))

def rrCheck (s : Subst) : Fact := atTriple "CheckRelayResistance" (iaFreshV s "PAN") (iaMsgV s "UN") (iaMsgV s "DRRE")
def rrCheckCert (r : Rule) : Prop := ∀ f ∈ r.acts, f.symbol.name = "CheckRelayResistance" → (r = rule_Terminal_Commits_ARQC_C8 ∨ r = rule_Terminal_Commits_TC_C8) ∧ f = rrCheck Term.var
instance (r : Rule) : Decidable (rrCheckCert r) := by unfold rrCheckCert; infer_instance

def rrCarry (f g : Fact) : Prop := iaAcceptIdentityTransport f g ∧ iaArgRel f.args.getLast? g.args.getLast?
def rrReadTerm (s : Subst) : Fact := iaTermStageFact "Terminal_Sent_ReadRecord_C8" [iaPubV s "Terminal",iaMsgV s "AIP",iaMsgV s "blindedQC",iaMsgV s "dT",iaMsgV s "r",iaMsgV s "SKc",iaMsgV s "SKi",iaMsgV s "UN",iaMsgV s "DRRE"]
def rrReadyCard (s : Subst) : Fact := iaPhaseFact "Card_Ready_For_Cryptogram_C8" (iaFreshV s "PAN") (iaMsgV s "ATC") (iaMsgV s "SKc") (iaMsgV s "SKi") [iaMsgV s "TRRE",iaMsgV s "DRRE"]
def rrCardErrdOut (s : Subst) : Fact := iaPhaseFact "Card_Responded_To_ERRD_C8" (iaFreshV s "PAN") (iaMsgV s "ATC") (iaMsgV s "SKc") (iaMsgV s "SKi") [iaMsgV s "TRRE",iaFreshV s "DRRE"]

theorem rrOuterFields : ∀ {b a : Subst} {m : String}, iaTypedEq (iaCardOuter b m) (iaTerminalOuter a) → EqE thy.equations thy.sig (iaFreshV b "PAN") (iaFreshV a "PAN") ∧ EqE thy.equations thy.sig (iaMsgV b "TRRE") (iaMsgV a "UN") ∧ EqE thy.equations thy.sig (iaMsgV b "DRRE") (iaMsgV a "DRRE") := by
  intro b a m h
  have hh := (iaPeelPair (iaPeelPair (iaPeelMac h).2).2).2
  have hd := (iaPeelPair (iaPeelPair (iaPeelMac hh).2).2).2
  have hpan := (iaOuterTransfer h).2.2.2.1
  exact ⟨hpan,(iaPeelPair hd).1.2.2,(iaPeelPair (iaPeelPair hd).2).1.2.2⟩

theorem rrLastEq : ∀ {a b : List Term}, List.Forall₂ (EqE thy.equations thy.sig) a b → iaArgRel a.getLast? b.getLast? := by
  intro a b h
  induction h with
  | nil => trivial
  | @cons a b as bs h hl ih =>
    cases hl with
    | nil => exact h
    | cons h' hl' => exact ih

theorem rrCheckOrigin : ∀ r ∈ thy.protocol ∪ {freshRule}, rrCheckCert r := by
  intro r hr
  rcases (Set.mem_union _ _ _).mp hr with hr | hr
  · rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · decide
    · decide
    · decide
    · decide
    · simp [rrCheckCert,MD.fn]
  · rw [Set.mem_singleton_iff] at hr
    subst r
    decide

theorem rrPrefixRow : ∀ {S pre ns rs ρ}, iaRecordedRun S pre ns rs → ρ ∈ rs → ∃ (P : List Fact) (pp : List (List Fact)) (nn : List Term) (ls : List Rule) (U acts : List Fact) (tail : List (List Fact)), iaRecordedRun P pp nn ls ∧ LStep thy.equations thy.sig thy.protocol P ρ U ∧ ρ.acts = ↑acts ∧ pre = pp ++ acts :: tail ∧ (ls ++ [ρ]) <+: rs := by
  intro S pre ns rs ρ hrun
  induction hrun with
  | nil => simp
  | @step S U tr ns rs r acts hrun hst ha _ ih | @fresh S U tr ns rs r acts _ hrun hst ha _ _ ih =>
    intro hm
    rw [List.mem_append,List.mem_singleton] at hm
    rcases hm with hm | rfl
    · obtain ⟨P,pp,nn,ls,W,a,tail,hP,he,hA,ht,hL⟩ := ih hm
      exact ⟨P,pp,nn,ls,W,a,tail ++ [acts],hP,he,hA,by simp [ht,List.append_assoc],hL.trans (List.prefix_append _ _)⟩
    · exact ⟨S,tr,ns,rs,U,acts,[],hrun,hst,ha,rfl,List.prefix_rfl⟩

theorem rrProcessedCarry : ∀ {r : Rule} {g : Fact} (s : Subst), r ∈ [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8] → g ∈ r.concs → ∃ p ∈ r.prems, (p.subst s).symbol.name = "Terminal_Ready_For_CVM_C8" ∧ rrCarry (g.subst s) (p.subst s) := by
  intro r g s hr hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl <;> simp [rule_Terminal_Processes_CVM_NoCVM_C8,rule_Terminal_Processes_CVM_OnlinePIN_C8,rule_Terminal_Processes_CVM_ODCVM_C8] at hg <;> subst g <;> refine ⟨_,Multiset.mem_coe.mpr List.mem_cons_self,rfl,?_,?_⟩
  all_goals first | (intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl <;> exact EqE.refl _) | exact EqE.refl _

theorem rrCheckSent : ∀ {n : Nat} {tr : Trace n} {S pre ns rs q p u v}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → iaAt tr q (atTriple "CheckRelayResistance" p u v) → ∃ P pp nn ls s cid, iaAJPrefix tr rs P pp nn ls ∧ s.valuation thy.sig ∧ Fact.EqE thy.equations thy.sig (atTriple "CheckRelayResistance" p u v) (rrCheck s) ∧ iaAcceptSource tr q s ∧ ∃ f ∈ P, Fact.EqE thy.equations thy.sig (iaSentIssuerPrem s cid) f := by
  intro n tr S pre ns rs q p u v htr hrun h
  obtain ⟨P,pp,nn,ls,r,s,hP,hR,hs,⟨g,hg,he⟩,hrow,hprem⟩ := iaAJActionLookup htr hrun h
  obtain ⟨hc,rfl⟩ := rrCheckOrigin r hR _ hg (congrArg FactSymbol.name he.1).symm
  have hsrc : iaAcceptSource tr q s := ⟨r,hc,hrow⟩
  rcases hc with rfl | rfl
  · exact ⟨P,pp,nn,ls,s,exP "ARQC",hP,hs,he,hsrc,hprem (iaSentIssuerPrem Term.var (exP "ARQC")) (by decide +kernel)⟩
  · exact ⟨P,pp,nn,ls,s,exP "TC",hP,hs,he,hsrc,hprem (iaSentIssuerPrem Term.var (exP "TC")) (by decide +kernel)⟩

theorem rrShkPrior : ∀ {S tr ns rs} {m : String} {p k : Term}, iaRecordedRun S tr ns rs → (∀ ρ ∈ rs, frFact (exF m) ∉ ρ.prems) → iaBinaryE S "Shk" p k → mkEval (exF m) k = (fun _ => false) := by
  intro S tr ns rs m p k hr hnone hshk
  obtain ⟨u,hu,he⟩ := hshk
  obtain ⟨P,pre,nn,acts,post,ls,ts,ρ,r,s,ht,hls,hP,hR,hs,hρ,⟨g,hg,hgE⟩,ha,hpm,hfr,_⟩ := iaRecordedSource hr u hu
  have he' := he.trans hgE
  obtain ⟨rfl,rfl⟩ := iaShkProducer hR g hg (congrArg FactSymbol.name he'.1).symm
  have hk : EqE thy.equations thy.sig k (iaFreshV s "MK") := iaFactArgEq he' (i := 1) rfl rfl
  have hf := hfr (iaFreshV s "MK") (Multiset.mem_map_of_mem (Fact.subst s) (show frFact (iaVar "MK" .fresh) ∈ rule_Create_Card_C8.prems by decide)) (iaAJFrShape s _ hs rfl)
  have hne : iaFreshV s "MK" ≠ exF m := fun hh => hnone ρ (by rw [hls]; simp) (hh ▸ hf)
  exact (Model.eval_sound (iaConstSound (fun c _ => decide (Term.const c = exF m))) (fun _ _ => false) hk).trans (mkFreshEval hne (by obtain ⟨a,ha⟩ := iaFreshValShape s ⟨"MK",.fresh⟩ hs rfl; exact ⟨_,ha⟩))

def rrSpentAt {n : Nat} (tr : Trace n) (rs : List Rule) (i : Nat) (x : Term) (f : Fact) : Prop :=
  ∃ ls ρ, ls.length = i ∧ (ls ++ [ρ]) <+: rs ∧ frFact x ∈ ρ.prems ∧ iaAt tr ((i : Rat)+1) f

def rrInputAt {n : Nat} (tr : Trace n) (rs : List Rule) (i : Nat) (t : Term) (f : Fact) : Prop :=
  ∃ P pp nn ls, iaAJPrefix tr rs P pp nn ls ∧ ls.length = i ∧ iaInE P t ∧ iaAt tr ((i : Rat)+1) f

theorem rrSource : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls f}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig f u) → ∃ (P : List Fact) (pp : List (List Fact)) (nn : List Term) (ll : List Rule) (ρ r : Rule) (s : Subst), iaAJPrefix tr rs P pp nn ll ∧ (ll ++ [ρ]) <+: rs ∧ r ∈ thy.protocol ∪ {freshRule} ∧ s.valuation thy.sig ∧ (∃ g ∈ r.concs, Fact.EqE thy.equations thy.sig f (g.subst s)) ∧ (∀ a ∈ r.acts, iaAt tr ((ll.length : Rat)+1) (a.subst s)) ∧ (∀ p ∈ r.prems, ∃ u ∈ P, Fact.EqE thy.equations thy.sig (p.subst s) u) ∧ (∀ x, frFact x ∈ (r.subst s).prems → x.isFreshName → frFact x ∈ ρ.prems) := by
  intro n tr rs S pre ns ls f hp h
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨P,pp,nn,acts,post,ll,ts,ρ,r,s,ht,hls,hP,hr,hs,hρ,⟨g,hg,hgE⟩,hacts,hpm,hfr,_⟩ := iaRecordedSource hp.2.2 u hu
  have hL : (ll ++ [ρ]) <+: ls := ⟨ts,by simpa [List.append_assoc] using hls.symm⟩
  refine ⟨P,pp,nn,ll,ρ,r,s,⟨iaPrefixRefine hp.1 ⟨acts::post,ht⟩,(List.prefix_append ll [ρ]).trans (hL.trans hp.2.1),hP⟩,hL.trans hp.2.1,hr,hs,⟨g,hg,he.trans hgE⟩,?_,hpm,hfr⟩
  intro p hp'
  rw [← mkRowLength hP]
  apply (iaPrefixActionOnTrace hp.1 _).2
  rw [ht]
  exact iaActRowToListAt hacts hp'

theorem rrPrefixBefore : ∀ {S tr ns rs ls ls' ρ x}, iaRecordedRun S tr ns rs → ls <+: rs → (ls' ++ [ρ]) <+: rs → frFact x ∈ ρ.prems → (∃ τ ∈ ls, frFact x ∈ τ.prems) → ls'.length < ls.length := by
  intro S tr ns rs ls ls' ρ x hrun hL hL' hfr hsome
  by_contra hn
  have hn' : ls.length ≤ ls'.length := by omega
  have hpre : ls <+: ls' := by
    apply List.prefix_iff_eq_take.mpr
    have hsub : ls' <+: rs := (List.prefix_append ls' [ρ]).trans hL'
    calc
      ls = rs.take ls.length := List.prefix_iff_eq_take.mp hL
      _ = (rs.take ls'.length).take ls.length := by rw [List.take_take,Nat.min_eq_left hn']
      _ = ls'.take ls.length := congrArg (List.take ls.length) (List.prefix_iff_eq_take.mp hsub).symm
  obtain ⟨τ,hτ,hx⟩ := hsome
  have hτ' := hpre.subset hτ
  have hpos : 0 < (ls'.filter (fun r => decide (frFact x ∈ r.prems))).length := by
    have hm : τ ∈ ls'.filter (fun r => decide (frFact x ∈ r.prems)) := by simp [hτ',hx]
    exact List.length_pos_of_mem hm
  obtain ⟨tail,ht⟩ := hL'
  have hu := iaRecordedSpendUnique hrun x
  rw [← ht,List.filter_append,List.length_append,List.filter_append,List.length_append] at hu
  simp [hfr] at hu
  omega

theorem rrSafePrior : ∀ {S tr ns rs} {m : String}, iaRecordedRun S tr ns rs → (∀ ρ ∈ rs, frFact (exF m) ∉ ρ.prems) → ∀ f ∈ S, mkSafe (exF m) f := by
  intro S tr ns rs m hrun
  induction hrun with
  | nil => simp
  | @step S U tr ns rs ρ acts hrun hst ha _ ih | @fresh S U tr ns rs ρ acts _ hrun hst ha _ _ ih =>
    intro hnone f hf
    have hprev : ∀ r ∈ rs, frFact (exF m) ∉ r.prems := fun r hr => hnone r (by simp [hr])
    have hfresh : ∀ {r : Rule} {s : Subst} {v : Var}, ρ.EqE thy.equations thy.sig (r.subst s) → s.valuation thy.sig → v.sort = .fresh → frFact (.var v) ∈ r.prems → s v ≠ exF m := by
      intro r s v he hs hv hm hh
      apply hnone ρ (by simp)
      apply iaFrPremExact hst he _ (show (exF m).isFreshName by rfl) (iaRunFreshShape (iaRecordedErase hrun))
      exact hh ▸ Multiset.mem_map_of_mem (Fact.subst s) hm
    rcases hst.mem_succ hf with hm | hm
    · exact ih hprev f hm
    have h := hst
    obtain ⟨_,⟨r,hR,s,hs,rfl⟩,_,he,_⟩ := h
    obtain ⟨g,hg,heq⟩ := he.2.2.2.mem hm
    rw [Rule.subst_concs,Multiset.mem_map] at hg
    obtain ⟨g,hg,rfl⟩ := hg
    apply mkFactSafeCong heq
    have hin : ∀ p ∈ r.prems, mkSafe (exF m) (p.subst s) := by
      intro p hp
      obtain ⟨u,hu,huE⟩ := iaAJPremiseOfStep hst he hp
      exact mkFactSafeCong huE (ih hprev u hu)
    rcases (Set.mem_union _ _ _).mp hR with hR | hR
    · rcases Theory.mem_allRules.mp hR with hR | rfl | rfl | rfl | rfl | ⟨g',hf,rfl⟩
      · rcases (mkProtocolCert r hR).1 with rfl | hc
        · have hsh : iaBinaryE S "Shk" (iaFreshV s "PAN") (iaFreshV s "MK") := iaAJPremiseOfStep hst he (f := mkShk Term.var) (by decide)
          have hz := rrShkPrior hrun hprev hsh
          simp only [rule_Compromise_Issuer_Card_ShK,Multiset.mem_coe,List.mem_singleton] at hg
          subst g
          intro _ t ht
          change t ∈ [iaFreshV s "MK"] at ht
          simpa [List.mem_singleton.mp ht] using hz
        · exact mkNormalStep m r s (msCert_rule r hR).1 hc hs (fun v hv => hfresh he hs hv.1 hv.2.1) hin g hg
      · exact (mkMDBase _ s).1 hin g hg
      · exact (mkMDBase _ s).2.1 hin g hg
      · apply (mkMDBase _ s).2.2.1 _ g hg
        obtain ⟨b,hb⟩ := iaFreshValShape s ⟨"x.0",.fresh⟩ hs rfl
        exact mkFreshEval (hfresh he hs rfl (by decide : frFact (MD.x 0 .fresh) ∈ MD.fresh.prems)) ⟨_,hb⟩
      · apply (mkMDBase _ s).2.2.2.1 _ g hg
        obtain ⟨b,hb⟩ := iaPubValShape s ⟨"x.0",.pub⟩ hs rfl
        exact mkFreshEval (by simp [hb,exF]) ⟨_,hb⟩
      · exact mkMDfnSafe _ g' s hf hin g hg
    · rw [Set.mem_singleton_iff] at hR
      subst r
      exact (mkMDBase _ s).2.2.2.2 g hg

theorem rrCardBeforeRecord : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls b}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (rrReadyCard b) u) → ∃ P pp nn ll c, iaAJPrefix tr rs P pp nn ll ∧ EqE thy.equations thy.sig (iaFreshV b "PAN") (iaFreshV c "PAN") ∧ EqE thy.equations thy.sig (iaMsgV b "TRRE") (iaMsgV c "TRRE") ∧ EqE thy.equations thy.sig (iaMsgV b "DRRE") (iaMsgV c "DRRE") ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaAJCardBeforeRecord c) u := by
  intro n tr rs S pre ns ls b hP h
  obtain ⟨P,pp,nn,ll,ρ,r,c,hP,_,hR,hc,⟨g,hg,he⟩,_,hp,_⟩ := rrSource hP h
  have hr := iaCardPhaseProducer r hR g hg "Card_Ready_For_Cryptogram_C8" (by decide) (congrArg FactSymbol.name he.1).symm
  change r = rule_Card_Responds_To_ReadRecord_C8 at hr
  subst r
  simp only [rule_Card_Responds_To_ReadRecord_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · have hn := congrArg FactSymbol.name he.1
    change "Card_Ready_For_Cryptogram_C8" = "Out" at hn
    contradiction
  · exact ⟨P,pp,nn,ll,c,hP,iaFactArgEq he (i := 0) rfl rfl,iaFactArgEq he (i := 4) rfl rfl,iaFactArgEq he (i := 5) rfl rfl,hp (iaAJCardBeforeRecord Term.var) (by decide +kernel)⟩

theorem rrReadyAC : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls s cid}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaSentIssuerPrem s cid) u) → ∃ P pp nn ll a, iaAJPrefix tr rs P pp nn ll ∧ a.valuation thy.sig ∧ rrCarry (iaSentIssuerPrem s cid) (iaReadyNoCopyFact a) ∧ iaKnowE P (iaNoCopyACInput a) ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaACResponseInst a) u := by
  intro n tr rs S pre ns ls s cid hP hsent
  have rel : ∀ {f g : Fact}, Fact.EqE thy.equations thy.sig f g → rrCarry f g := fun h => ⟨iaFactTransport h _,rrLastEq h.2⟩
  have trans : ∀ {f g h : Fact}, rrCarry f g → rrCarry g h → rrCarry f h := by
    intro f g h e e'
    refine ⟨iaTransportTrans e.1 e'.1,?_⟩
    have ef := e.2
    have eg := e'.2
    generalize f.args.getLast? = x at ef ⊢
    generalize g.args.getLast? = y at ef eg
    generalize h.args.getLast? = z at eg ⊢
    cases x <;> cases y <;> cases z <;> simp_all [iaArgRel]
    exact ef.trans eg
  obtain ⟨Q,pQ,nQ,lQ,_,_,_,r,b,hQ,_,_,hR,hb,_,⟨g,hg,he⟩,_,hp,_⟩ := iaAJLookup hP hsent
  have hnm := (congrArg FactSymbol.name he.1).symm
  have hr := iaSentRuleOrigin r hR g hg hnm
  subst r
  simp only [rule_Terminal_Sends_Transaction_to_Issuer_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · have hcarry : rrCarry (iaSentIssuerPrem s cid) (atTermProcessed b) := by
      refine ⟨?_,(rel he).2⟩
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> exact (rel he).1 _ (by decide)
    obtain ⟨R,pR,nR,lR,_,_,_,r,c,hR,_,_,hR',hc,_,⟨g,hg,he⟩,_,hpp,_⟩ := iaAJLookup hQ (hp (atTermProcessed Term.var) (by decide +kernel))
    have hh := iaProcessedRuleOrigin r hR' g hg (congrArg FactSymbol.name he.1).symm
    obtain ⟨u,hu,hun,hcarr⟩ := rrProcessedCarry c hh hg
    obtain ⟨P,pp,nn,ll,_,_,_,r,a,hP,_,_,hR',ha,_,⟨g,hg,he'⟩,_,hpa,_⟩ := iaAJLookup hR (hpp u hu)
    have hr := iaReadyRuleOrigin r hR' g hg ((congrArg FactSymbol.name he'.1).symm.trans hun)
    have htotal := trans (trans hcarry (rel he)) (trans hcarr (rel he'))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · simp only [rule_Terminal_Receives_AC_CopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      have heq := htotal.1 8 (by decide)
      have hm := Model.eval_sound exModelSound (fun _ _ => false) (show EqE thy.equations thy.sig (iaTerm s) _ from heq)
      change exEvalModel.eval _ (exB _ (exB exAIP _)) = exEvalModel.eval _ (exB _ (exB (exB _ (exP "CopyIAD")) _)) at hm
      have hh := congrFun (iaModelPairArgs (iaModelPairArgs (iaModelPairArgs hm).2).1).2 11
      change false = true at hh
      contradiction
    · simp only [rule_Terminal_Receives_AC_NoCopyIAD_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      exact ⟨P,pp,nn,ll,a,hP,ha,htotal,iaInKnowledgeSource (iaRecordedErase hP.2.2) (hpa (exIn (iaNoCopyACInput Term.var)) (by decide +kernel)),hpa (iaACResponseInst Term.var) (by decide +kernel)⟩
  · change "Send" = "Terminal_Sent_Transaction_to_Issuer_C8" at hnm
    contradiction

theorem rrTermRRP : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls r}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaReadRecordTerm r) u) → ∃ i j a b, b.valuation thy.sig ∧ EqE thy.equations thy.sig (iaMsgV r "UN") (iaFreshV b "UN") ∧ EqE thy.equations thy.sig (iaMsgV r "DRRE") (iaMsgV a "DRRE") ∧ rrSpentAt tr rs i (iaFreshV b "UN") (iaUnary "FastPhaseStarts" (iaFreshV b "UN")) ∧ rrInputAt tr rs j (exB (iaMsgV a "DRRE") (exP "Timing_Data")) (iaUnary "FastPhaseEnds" (iaMsgV a "DRRE")) := by
  intro n tr rs S pre ns ls r hS hread
  obtain ⟨P,pp,nn,ll,ρ,R,a,hP,_,hR,ha,⟨g,hg,he⟩,hact,hprem,_⟩ := rrSource hS hread
  have hr := iaTermStageCertAll R hR g hg "Terminal_Sent_ReadRecord_C8" (by decide) (congrArg FactSymbol.name he.1).symm
  change R ∈ [rule_Terminal_Sends_ReadRecord_C8] at hr
  simp only [List.mem_singleton] at hr
  subst R
  simp only [rule_Terminal_Sends_ReadRecord_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · have hn := congrArg FactSymbol.name he.1
    change "Terminal_Sent_ReadRecord_C8" = "Out" at hn
    contradiction
  · have hEnd : rrInputAt tr rs ll.length (exB (iaMsgV a "DRRE") (exP "Timing_Data")) (iaUnary "FastPhaseEnds" (iaMsgV a "DRRE")) := ⟨P,pp,nn,ll,hP,rfl,hprem (exIn (exB (iaVar "DRRE") (exP "Timing_Data"))) (by decide),hact (iaUnary "FastPhaseEnds" (iaVar "DRRE")) (by decide)⟩
    obtain ⟨Q,qq,mm,L,τ,R,b,hQ,hL,hR,hb,⟨g,hg,hE⟩,hact,_,hfr⟩ := rrSource hP (hprem (iaTerminalErrd Term.var) (by decide +kernel))
    have hr := iaTermStageCertAll R hR g hg "Terminal_Sent_ERRD_C8" (by decide) (congrArg FactSymbol.name hE.1).symm
    change R ∈ [rule_Terminal_Sends_RRP_C8] at hr
    simp only [List.mem_singleton] at hr
    subst R
    simp only [rule_Terminal_Sends_RRP_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl
    · have hn := congrArg FactSymbol.name hE.1
      change "Terminal_Sent_ERRD_C8" = "Out" at hn
      contradiction
    · have hu : EqE thy.equations thy.sig (iaMsgV a "UN") (iaFreshV b "UN") := iaFactArgEq hE (i := 7) rfl rfl
      have hf := hfr (iaFreshV b "UN") (Multiset.mem_map_of_mem (Fact.subst b) (show frFact (iaVar "UN" .fresh) ∈ rule_Terminal_Sends_RRP_C8.prems by decide)) (iaAJFrShape b _ hb rfl)
      exact ⟨L.length,ll.length,a,b,hb,(iaFactArgEq he (i := 7) rfl rfl).trans hu,iaFactArgEq he (i := 8) rfl rfl,⟨L,τ,rfl,hL,hf,hact (iaUnary "FastPhaseStarts" (iaVar "UN" .fresh)) (by decide)⟩,hEnd⟩

theorem rrFromCardCryptogram : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ρ b m r}, tr.toList = pre.map actSet → iaRecordedRun S pre ns rs → (m = "CopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_CopyIAD_C8 ∨ m = "NoCopyIAD" ∧ r = rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8) → ρ ∈ rs → ρ.EqE thy.equations thy.sig (r.subst b) → ∃ P pp nn ll, iaAJPrefix tr rs P pp nn ll ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (rrReadyCard b) u := by
  intro n tr rs S pre ns ρ b m r htr hrun hm hρ he
  obtain ⟨P,pp,nn,ll,U,acts,tail,hP,hstep,ha,ht,hL⟩ := rrPrefixRow hrun hρ
  have hpr : iaAJPrefix tr rs P pp nn ll := ⟨iaPrefixRefine (by rw [htr,List.take_length]) ⟨acts::tail,ht⟩,(List.prefix_append ll [ρ]).trans hL,hP⟩
  refine ⟨P,pp,nn,ll,hpr,iaAJPremiseOfStep hstep he (f := rrReadyCard Term.var) ?_⟩
  rcases hm with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide +kernel

theorem rrCardRRP : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls c}, iaAJPrefix tr rs S pre ns ls → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaAJCardBeforeRecord c) u) → ∃ i b, b.valuation thy.sig ∧ EqE thy.equations thy.sig (iaFreshV c "PAN") (iaFreshV b "PAN") ∧ EqE thy.equations thy.sig (iaMsgV c "TRRE") (iaMsgV b "TRRE") ∧ EqE thy.equations thy.sig (iaMsgV c "DRRE") (iaFreshV b "DRRE") ∧ rrSpentAt tr rs i (iaFreshV b "DRRE") (iaUnary "FastPhaseAction" (iaFreshV b "PAN")) ∧ rrInputAt tr rs i (exB (exP "EXCHANGE_RELAY_RESISTANCE_DATA") (iaMsgV b "TRRE")) (iaUnary "FastPhaseAction" (iaFreshV b "PAN")) := by
  intro n tr rs S pre ns ls c hS h
  obtain ⟨P,pp,nn,ll,ρ,r,b,hP,hL,hR,hb,⟨g,hg,he⟩,hact,hp,hfr⟩ := rrSource hS h
  have hr := iaCardPhaseProducer r hR g hg "Card_Responded_To_ERRD_C8" (by decide) (congrArg FactSymbol.name he.1).symm
  change r = rule_Card_Responds_To_RRP_C8 at hr
  subst r
  simp only [rule_Card_Responds_To_RRP_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · have hat : iaAt tr ((ll.length : Rat)+1) (iaUnary "FastPhaseAction" (iaFreshV b "PAN")) := hact (iaUnary "FastPhaseAction" (iaVar "PAN" .fresh)) (by decide)
    have hf := hfr (iaFreshV b "DRRE") (Multiset.mem_map_of_mem (Fact.subst b) (show frFact (iaVar "DRRE" .fresh) ∈ rule_Card_Responds_To_RRP_C8.prems by decide)) (iaAJFrShape b _ hb rfl)
    exact ⟨ll.length,b,hb,iaFactArgEq he (i := 0) rfl rfl,iaFactArgEq he (i := 4) rfl rfl,iaFactArgEq he (i := 5) rfl rfl,⟨ll,ρ,rfl,hL,hf,hat⟩,⟨P,pp,nn,ll,hP,rfl,hp (exIn (exB (exP "EXCHANGE_RELAY_RESISTANCE_DATA") (iaVar "TRRE"))) (by decide),hat⟩⟩
  · have hn := congrArg FactSymbol.name he.1
    change "Card_Responded_To_ERRD_C8" = "Out" at hn
    contradiction

theorem rrTerminalXLink : ∀ {s a : Subst}, s.valuation thy.sig → a.valuation thy.sig → Fact.EqE thy.equations thy.sig (iaACResponseInst s) (iaSentACFact a) → EqE thy.equations thy.sig (iaMsgV s "UN") (iaMsgV a "UN") := by
  intro s a hs ha he
  have hws : atWSFact (iaACResponseInst s) := atRuleWS (r := rule_Terminal_Receives_AC_NoCopyIAD_C8) (f := iaACResponseInst Term.var) (by simp [thy]) hs (by decide +kernel)
  have hwa : atWSFact (iaSentACFact a) := atRuleWS (r := rule_Terminal_Sends_GenerateAC_C8) (f := iaSentACFact Term.var) (by simp [thy]) ha (by decide +kernel)
  exact atSelectEq (i := 4) (bs := auXPath) hws hwa he rfl rfl

theorem rrTimingOrder : ∀ {n : Nat} {tr : Trace n} {rs S pre ns i j x t tag f g}, iaRecordedRun S pre ns rs → x.isFreshName → EqE thy.equations thy.sig t x → rrSpentAt tr rs i x f → (rrInputAt tr rs j (exB t tag) g ∨ rrInputAt tr rs j (exB tag t) g) → i < j := by
  intro n tr rs S pre ns i j x t tag f g hrun hx he hSpend hIn
  obtain ⟨m, rfl⟩ := msFresh_shape x hx
  obtain ⟨ll,ρ,rfl,hL,hfr,_⟩ := hSpend
  have hw : mkEval (exF m) t 0 = true := by
    have h : mkEval (exF m) t = mkEval (exF m) (exF m) := Model.eval_sound (iaConstSound (fun c _ => decide (Term.const c = exF m))) (fun _ _ => false) he
    exact (congrFun h 0).trans (by change decide (exF m = exF m) = true; simp)
  rcases hIn with hIn | hIn <;> obtain ⟨P,pp,nn,L,rP,rfl,hIn,_⟩ := hIn <;> apply rrPrefixBefore hrun rP.2.1 hL hfr <;> by_contra hnone <;> push_neg at hnone <;> obtain ⟨u,hu,hEq⟩ := hIn <;> have hz := mkFactSafeCong hEq (rrSafePrior rP.2.2 hnone u hu) rfl _ List.mem_cons_self
  · have hv := congrFun hz 0
    change mkEval (exF m) t 0 = false at hv
    exact Bool.noConfusion (hw.symm.trans hv)
  · have hv := congrFun hz 1
    change mkEval (exF m) t 0 = false at hv
    exact Bool.noConfusion (hw.symm.trans hv)

theorem rrNatTime : ∀ {i j : Nat}, i < j → (i : Rat) + 1 < (j : Rat) + 1 := by
  intro i j h
  exact Rat.add_lt_add_right.mpr (Rat.natCast_lt_natCast.mpr h)

theorem rrRecordLinks : ∀ {n : Nat} {tr : Trace n} {rs S pre ns ls s}, iaAJPrefix tr rs S pre ns ls → s.valuation thy.sig → EqE thy.equations thy.sig (iaAIP s) exAIP → (∃ u ∈ S, Fact.EqE thy.equations thy.sig (iaACResponseInst s) u) → ∃ P pp nn ll r, iaAJPrefix tr rs P pp nn ll ∧ EqE thy.equations thy.sig (iaMsgV s "UN") (iaMsgV r "UN") ∧ EqE thy.equations thy.sig (iaMsgV s "DRRE") (iaMsgV r "DRRE") ∧ ∃ u ∈ P, Fact.EqE thy.equations thy.sig (iaReadRecordTerm r) u := by
  intro n tr rs S pre ns ls s hS hs hAIP hin
  have h0 : "Terminal_Sent_GenerateAC_C8" ∈ iaTermStages := by decide
  have h1 : "Terminal_Ready_For_Cryptogram_C8" ∈ iaTermStages := by decide
  obtain ⟨Q,preQ,nsQ,lsQ,acts,post,ρ,R,a,hQ,_,_,hR,ha,_,⟨g,hg,he⟩,_,hp,_⟩ := iaAJTermStageLookup hS (f := iaACResponseInst s) h0 hin
  change R ∈ [rule_Terminal_Sends_GenerateAC_C8] at hR
  simp only [List.mem_singleton] at hR
  subst R
  have hn := (congrArg FactSymbol.name he.1).symm
  simp only [rule_Terminal_Sends_GenerateAC_C8,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl
  · simp [iaACResponseInst,iaTermStageFact] at hn
  · have hEa : EqE thy.equations thy.sig (iaMsgV a "AIP") exAIP := (iaFactArgEq he (i := 5) rfl rfl).symm.trans hAIP
    obtain ⟨P,pp,nn,ll,_,_,_,R,r,hP,_,_,hR,hr,_,⟨g,hg,hEq⟩,_,hpm,_⟩ := iaAJTermStageLookup hQ (f := iaReadyCrypt a) h1 (hp (iaReadyCrypt Term.var) (by decide +kernel))
    change R ∈ [rule_Terminal_Receives_Records_LocalAuth_C8,rule_Terminal_Receives_Records_NoLocalAuth_C8] at hR
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hR
    rcases hR with rfl | rfl
    · simp only [rule_Terminal_Receives_Records_LocalAuth_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      exact ⟨P,pp,nn,ll,r,hP,(rrTerminalXLink hs ha he).trans (iaFactArgEq hEq (i := 6) rfl rfl),(iaFactArgEq he (i := 12) rfl rfl).trans (iaFactArgEq hEq (i := 10) rfl rfl),hpm (iaReadRecordTerm Term.var) (by decide +kernel)⟩
    · simp only [rule_Terminal_Receives_Records_NoLocalAuth_C8,Multiset.mem_coe,List.mem_singleton] at hg
      subst g
      have hh : EqE thy.equations thy.sig (iaMsgV a "AIP") (iaRecAIP r "NoLocalAuth") := iaFactArgEq hEq (i := 4) rfl rfl
      exact (iaPairDifferentHead (by decide : Const.pub "LocalAuth" ≠ .pub "NoLocalAuth") (hEa.symm.trans hh)).elim

theorem rrUNLink : ∀ {s a : Subst}, s.valuation thy.sig → a.valuation thy.sig → EqE thy.equations thy.sig (iaTerminalX s) (iaTerminalX a) → EqE thy.equations thy.sig (iaMsgV s "UN") (iaMsgV a "UN") := by
  intro s a hs ha he
  have hw : (iaTerminalX Term.var).wellSorted thy.sig := by simp [iaTerminalX,iaPubV,iaMsgV,exB,msPair,exP,Term.wellSorted,thy]
  exact atPathEq auXPath (msSorted_subst _ s _ hs.2 hw) (msSorted_subst _ a _ ha.2 hw) he rfl rfl

theorem rrOrderedAgreement : ∀ {n : Nat} {tr : Trace n} {q p u v}, thy.Traces tr → thy.Admissible tr → iaAt tr q (atTriple "CheckRelayResistance" p u v) → (∀ (a : Dom thy.sig .msg) j, iaAt tr q (iaUnary "Honest" a.1) → ¬ iaAt tr j (iaUnary "Compromise" a.1)) → ∃ s a e : Rat, iaAt tr s (iaUnary "FastPhaseStarts" u) ∧ iaAt tr a (iaUnary "FastPhaseAction" p) ∧ iaAt tr e (iaUnary "FastPhaseEnds" v) ∧ s < a ∧ a < e := by
  intro n tr q p u v htr had hcheck hnc
  obtain ⟨S,pre,ns,hS,halign⟩ := (Theory.traces_iff_run _ _).mp htr
  obtain ⟨rs,hrun⟩ := iaRecordRun hS
  obtain ⟨P,pp,nn,ll,s,cid,hP,hs,hche,hsrc,hsent⟩ := rrCheckSent halign hrun hcheck
  obtain ⟨Q,pQ,nQ,lQ,a,hQ,ha,hcarry,hknow,hac⟩ := rrReadyAC hP hsent
  obtain ⟨hT,hI,hCA,htxn⟩ := iaAcceptTransportFields hs ha hcarry.1
  obtain ⟨hPAN,hAIP,hX,_,_⟩ := iaTerminalNoCopyReadyFields hs ha htxn
  have hno : iaAJNoComp tr a := aiNoCompTransport (iaNoCompOnHonestID hs hsrc hnc) hI hT hCA hPAN
  obtain ⟨dh,hki,htag,hknown⟩ := aiTaggedFromReady had hrun hQ ha hno hAIP.symm hknow hac
  obtain ⟨b,m,r,hm,hb,⟨ρ,hρ,hrow⟩,he⟩ := iaAJMacSource hki htag hknown
  have hm' : m ∈ ["CopyIAD","NoCopyIAD"] := by rcases hm with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp
  have hw1 := iaAJOuterWS.2 b m hb hm'
  have hw2 := iaAJOuterWS.1 a ha
  obtain ⟨hbPAN,hbUN,hbDR⟩ := rrOuterFields (b := b) (a := a) (m := m) ⟨hw1,hw2,(iaAugFaithful _ ⟨_,hw1⟩ ⟨_,hw2⟩).mp he⟩
  obtain ⟨R,pR,nR,lR,hR,hready⟩ := rrFromCardCryptogram halign hrun hm hρ hrow
  obtain ⟨W,pW,nW,lW,c,hW,hcPAN,hcUN,hcDR,herrd⟩ := rrCardBeforeRecord hR hready
  obtain ⟨j,k,hk,hkPAN,hkUN,hkDR,hcardSpend,hcardInput⟩ := rrCardRRP hW herrd
  obtain ⟨D,pD,nD,lD,l,hD,hlUN,hlDR,hread⟩ := rrRecordLinks hQ ha hAIP.symm hac
  obtain ⟨i,e,z,w,hw,hwUN,hzDR,hstart,hend⟩ := rrTermRRP hD hread
  have hUN : EqE thy.equations thy.sig (iaMsgV k "TRRE") (iaFreshV w "UN") := (hcUN.trans hkUN).symm.trans (hbUN.trans (hlUN.trans hwUN))
  have hDR : EqE thy.equations thy.sig (iaMsgV z "DRRE") (iaFreshV k "DRRE") := (hlDR.trans hzDR).symm.trans (hbDR.symm.trans (hcDR.trans hkDR))
  have hij : i < j := rrTimingOrder hrun (iaAJFrShape w _ hw rfl) hUN hstart (.inr hcardInput)
  have hje : j < e := rrTimingOrder hrun (iaAJFrShape k _ hk rfl) hDR hcardSpend (.inl hend)
  have h1 : EqE thy.equations thy.sig u (iaFreshV w "UN") := (iaFactArgEq hche (i := 1) rfl rfl).trans ((rrUNLink hs ha hX).trans (hlUN.trans hwUN))
  have h2 : EqE thy.equations thy.sig p (iaFreshV k "PAN") := (iaFactArgEq hche (i := 0) rfl rfl).trans ((EqE.of_eq hPAN).trans (hbPAN.symm.trans (hcPAN.trans hkPAN)))
  have h3 : EqE thy.equations thy.sig v (iaMsgV z "DRRE") := (iaFactArgEq hche (i := 2) rfl rfl).trans ((show EqE thy.equations thy.sig (iaMsgV s "DRRE") (iaMsgV a "DRRE") from hcarry.2).trans (hlDR.trans hzDR))
  obtain ⟨_,_,_,_,_,hStart⟩ := hstart
  obtain ⟨_,_,_,_,_,hAct⟩ := hcardSpend
  obtain ⟨_,_,_,_,_,_,_,hEnd⟩ := hend
  refine ⟨_,_,_,?_,?_,?_,rrNatTime hij,rrNatTime hje⟩
  · exact iaAtCong (g := iaUnary "FastPhaseStarts" (iaFreshV w "UN")) ⟨rfl,.cons h1 .nil⟩ hStart
  · exact iaAtCong (g := iaUnary "FastPhaseAction" (iaFreshV k "PAN")) ⟨rfl,.cons h2 .nil⟩ hAct
  · exact iaAtCong (g := iaUnary "FastPhaseEnds" (iaMsgV z "DRRE")) ⟨rfl,.cons h3 .nil⟩ hEnd

theorem MSR_verified : thy.MSR := by
  have hc : ∀ r ∈ thy.protocol, msPubCert r := by
    intro r hr
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩
    · exact msCert_rule r h
    · exact msCert_md_base.1
    · exact msCert_md_base.2.1
    · exact msCert_md_base.2.2.1
    · exact msCert_md_base.2.2.2
    · exact msCert_md_fn f hf
  refine ⟨?_, ?_, msMSR3_pub hc⟩
  · intro r hr f hf t ht
    cases h : t.isFreshName with
    | false => rfl
    | true =>
      obtain ⟨a, rfl⟩ := msFresh_shape t h
      have hm := (msArg_support f.args a).mp ht
      rw [(hc r hr).1 f hf] at hm
      contradiction
  · intro r hr x hx
    exact (hc r hr).2.1 _ hx rfl

namespace executable_verified_aux
def exRunFact (peer role : Term) : Fact := ⟨⟨"Running",false,3⟩,[exPAN,peer,exB (exP "Card") (exB role exTxn)]⟩
def exCommitFact (peer role : Term) : Fact := ⟨⟨"Commit",false,3⟩,[peer,exPAN,exB (exP "Card") (exB role exTxn)]⟩
end executable_verified_aux

open executable_verified_aux in
theorem executable_verified : thy.ExistsTrace lemma_executable := by
  refine ⟨_,exTrace exTr,exActualTrace,exAdmissible,?_⟩
  intro θ
  refine ⟨exMessage exIssuer (by decide) (by decide) (by decide +kernel),?_⟩
  refine ⟨exMessage exPAN (by decide) (by decide) (by decide +kernel),?_⟩
  refine ⟨exMessage exTxn (by decide) (by decide) (by decide +kernel),?_⟩
  refine ⟨exTime 49,exTime 60,exTime 49,exTime 59,?_⟩
  obtain ⟨po,pr,pe,pn,pv,pc,ps,px,poc,pot⟩ := exProfiles
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · change (49 : Rat) < 60
    decide
  · refine exOccurs (n := 48) (acts := exErase (exPlan[48]'(by decide +kernel))) rfl ?_ ?_
    · change exRunFact (exP "Terminal") (exP "Terminal") ∈ _
      decide +kernel
    · change tp 49 = tp (((48 : Nat) : Rat) + 1)
      exact tp_inj.mpr (by decide +kernel)
  · refine exOccurs (n := 59) (acts := exErase (exPlan[59]'(by decide +kernel))) rfl ?_ ?_
    · change exCommitFact (exP "Terminal") (exP "Terminal") ∈ _
      decide +kernel
    · change tp 60 = tp (((59 : Nat) : Rat) + 1)
      exact tp_inj.mpr (by decide +kernel)
  · change (49 : Rat) < 59
    decide
  · refine exOccurs (n := 48) (acts := exErase (exPlan[48]'(by decide +kernel))) rfl ?_ ?_
    · change exRunFact exIssuer (exP "Issuer") ∈ _
      decide +kernel
    · change tp 49 = tp (((48 : Nat) : Rat) + 1)
      exact tp_inj.mpr (by decide +kernel)
  · refine exOccurs (n := 58) (acts := exErase (exPlan[58]'(by decide +kernel))) rfl ?_ ?_
    · change exCommitFact exIssuer (exP "Issuer") ∈ _
      decide +kernel
    · change tp 59 = tp (((58 : Nat) : Rat) + 1)
      exact tp_inj.mpr (by decide +kernel)
  · intro a b h
    exact exSingletonAction poc h.1 h.2
  · intro a b h
    exact exSingletonAction pot h.1 h.2
  · intro a b r i j h
    exact (exRoleImp _ _ _ _ _ _ _ h.1 h.2).2 rfl
  · rintro ⟨a,i,h⟩
    obtain ⟨n,x,hm,_,_⟩ := exAtom1 px h
    simp at hm

namespace offlineAuth_executable_verified_aux
def offRunFact : Fact := ⟨⟨"Running",false,3⟩,[exPAN,exP "Terminal",exB (exP "Card") (exB (exP "Terminal") exTxn)]⟩
def offCommitFact : Fact := ⟨⟨"Commit",false,3⟩,[exP "Terminal",exPAN,exB (exP "Card") (exB (exP "Terminal") exTxn)]⟩
end offlineAuth_executable_verified_aux

open offlineAuth_executable_verified_aux in
theorem offlineAuth_executable_verified : thy.ExistsTrace lemma_offlineAuth_executable := by
    refine ⟨_,exTrace exTr,exActualTrace,exAdmissible,?_⟩
    intro θ
    refine ⟨exMessage exPAN (by decide) (by decide) (by decide +kernel),?_⟩
    refine ⟨exMessage exTxn (by decide) (by decide) (by decide +kernel),?_⟩
    refine ⟨exTime 49,exTime 60,?_⟩
    obtain ⟨_,_,_,_,_,_,_,px,poc,pot⟩ := exProfiles
    refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
    · change (49 : Rat) < 60
      decide
    · refine exOccurs (n := 48) (acts := exErase (exPlan[48]'(by decide +kernel))) rfl ?_ ?_
      · change offRunFact ∈ _
        decide +kernel
      · change tp 49 = tp (((48 : Nat) : Rat) + 1)
        exact tp_inj.mpr (by decide +kernel)
    · refine exOccurs (n := 59) (acts := exErase (exPlan[59]'(by decide +kernel))) rfl ?_ ?_
      · change offCommitFact ∈ _
        decide +kernel
      · change tp 60 = tp (((59 : Nat) : Rat) + 1)
        exact tp_inj.mpr (by decide +kernel)
    · refine exOccurs (n := 59) (acts := exErase (exPlan[59]'(by decide +kernel))) rfl ?_ ?_
      · change (⟨⟨"OfflineAuth",false,0⟩,[]⟩ : Fact) ∈ _
        decide +kernel
      · change tp 60 = tp (((59 : Nat) : Rat) + 1)
        exact tp_inj.mpr (by decide +kernel)
    · intro a b h
      exact exSingletonAction poc h.1 h.2
    · intro a b h
      exact exSingletonAction pot h.1 h.2
    · intro a b r i j h
      exact (exRoleImp _ _ _ _ _ _ _ h.1 h.2).2 rfl
    · rintro ⟨a,i,h⟩
      obtain ⟨n,x,hm,_,_⟩ := exAtom1 px h
      simp at hm

theorem wellformedness_test_verified : thy.ExistsTrace lemma_wellformedness_test := by
    refine ⟨_, exTrace exTr, exActualTrace, exAdmissible, ?_⟩
    intro θ
    change ∃ u : Dom thy.sig .temp, (Formula.act ⟨⟨"Wellformedness",false,0⟩,[]⟩ "i").sat thy.equations thy.sig (exTrace exTr) (θ.upd ⟨"i",.temp⟩ u)
    refine ⟨exTime ((1 : Rat) + 1), ?_⟩
    apply exOccurs (n := 1) (acts := exErase (exR rule_Create_CA []))
    · rfl
    · change (⟨⟨"Wellformedness",false,0⟩,[]⟩ : Fact) ∈ exErase (exR rule_Create_CA [])
      decide
    · rfl

theorem issuer_accepts_minimal_verified : thy.AllTraces lemma_issuer_accepts_minimal := by
  apply iaAJTaggedSuffices
  unfold iaAJTaggedWitness
  intro n tr q t S pre ns rs had hacc hnc htr hrun
  obtain ⟨P,pP,nP,lP,s,a,cid,hP,hs,ht,hsrc,ha,hal,hk,hr⟩ := iaAJAcceptAC htr hrun hacc
  obtain ⟨htm,hi,hca,he⟩ := iaAcceptTransportFields hs ha hal
  obtain ⟨hpan,hAIP,_,_,_⟩ := iaTerminalNoCopyReadyFields hs ha he
  have hno : iaAJNoComp tr s := iaNoCompOnHonestID hs hsrc hnc
  have hworld : iaAJStepLicense tr rs (iaAJConst rs s) (iaAJWorldSeed (iaAJConst rs s) rs) := iaAJWorldLicense hrun hno
  obtain ⟨Q,pQ,nQ,lQ,r,hQ,hrv,hTm,hIss,hCA,hPan,hKey,hRead,hCert,hRec,hSig2,hSig4⟩ := iaAJRecordData hP had ha hAIP.symm hr
  let c := iaAJConst rs s
  have hrec : iaAJWorldKnown c rs (iaAJRecInput r) := iaAJKnowState (iaAJRunLicensed hworld hQ) hRec
  obtain ⟨b,hb,hqc,hbtag⟩ := iaAJCardFromCerts hrun hQ hrv (hca.trans hCA) (hi.trans hIss) (hpan.trans hPan) hCert hrec hSig2 hSig4
  obtain ⟨R,pR,nR,lR,g,d,hR,hg,hd,hT,hHigh,hK,hBlind,hD,hRr,hGpo⟩ := iaAJTerminalGpoTaggedSource hQ hrv hRead
  have hdtag : (iaAugEv c (iaFreshV d "dT")).1.2 = 2 := by
    have ht' : iaPubV s "Terminal" = iaPubV d "Terminal" := htm.trans (hTm.trans hT)
    have hH : iaAJHigh rs s (iaFreshV d "dT") := by
      change iaAJCredUse rs 3 (iaPubV d "Terminal") (iaFreshV d "dT") at hHigh
      change iaAJCredUse rs 3 (iaPubV s "Terminal") (iaFreshV d "dT")
      rwa [ht']
    exact iaAJHighTag (iaAJFrShape d ⟨"dT",.fresh⟩ hd rfl) hH
  have hrSafe : iaAJWorldKnown c rs (iaMsgV g "r") := iaAJGpoSafeR (iaAJKnowState (iaAJRunLicensed hworld hR) hGpo)
  have hrSafe' : iaTagSafe (iaAugEv c (iaMsgV r "r")).1 := (iaAJEvalEqTransfer hRr.symm hrSafe).1
  have hbtag' : (iaAugEv c (iaFreshV b "dC")).1.2 = 1 := hbtag
  have htag : (iaAugEv c (iaTerminalDH g)).1.1.2.2.2 = true :=
    iaAJTagCompute c hqc hBlind hD (by rw [hbtag']; rfl) (by rw [hbtag']; rfl) (by rw [hdtag]; rfl) (by rw [hdtag]; rfl) hrSafe'
  exact ⟨a,iaTerminalDH g,c,ha,ht.trans he,hAIP.symm,hKey.trans hK,htag,iaAJKnowState (iaAJRunLicensed hworld hP) hk⟩

theorem issuer_accepts_verified : thy.AllTraces lemma_issuer_accepts := by
    classical
    intro n tr htr had θ t i h
    let η := (θ.upd ⟨"t",.msg⟩ t).upd ⟨"i",.temp⟩ i
    have hi : iaAt tr (η.time "i") (iaUnary "TerminalAccepts" t.1) := h
    change (¬ ∃ u : Dom thy.sig .temp, iaAt tr ((η.upd ⟨"j",.temp⟩ u).time "j") (iaUnary "IssuerDeclines" t.1)) ∨
      ∃ a : Dom thy.sig .msg, ∃ k : Dom thy.sig .temp,
        let η' := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ k
        iaAt tr (η'.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr (η'.time "k") (iaUnary "Compromise" a.1)
    by_cases hn : ∃ u : Dom thy.sig .temp, iaAt tr ((η.upd ⟨"j",.temp⟩ u).time "j") (iaUnary "IssuerDeclines" t.1)
    · obtain ⟨u, hu⟩ := hn
      obtain ⟨a,q,hh,hc⟩ := iaAllSessionsAgreement htr had hi hu
      right
      refine ⟨a,exTime q, ?_⟩
      let η' := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ (exTime q)
      have ht : η'.time "i" = η.time "i" := η'.time_of_eq (η.temp_eq "i")
      have hk : η'.time "k" = q := η'.time_of_eq rfl
      change iaAt tr (η'.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr (η'.time "k") (iaUnary "Compromise" a.1)
      rw [ht,hk]
      exact ⟨hh,hc⟩
    · exact .inl hn

theorem auth_to_terminal_minimal_verified : thy.AllTraces lemma_auth_to_terminal_minimal := by
  classical
  intro n tr htr had θ T P r t i h
  let η := ((((θ.upd ⟨"T",.msg⟩ T).upd ⟨"P",.msg⟩ P).upd ⟨"r",.msg⟩ r).upd ⟨"t",.msg⟩ t).upd ⟨"i",.temp⟩ i
  have hc : iaAt tr (η.time "i") (atTriple "Commit" T.1 P.1 (atTag r.1 "Terminal" t.1)) := h.2
  change (∃ u : Dom thy.sig .temp, iaAt tr ((η.upd ⟨"j",.temp⟩ u).time "j") (atTriple "Running" P.1 T.1 (atTag r.1 "Terminal" t.1))) ∨
    (∃ a : Dom thy.sig .msg, ∃ k : Dom thy.sig .temp,
      let η' := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ k
      iaAt tr (η'.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr (η'.time "k") (iaUnary "Compromise" a.1))
  by_cases hh : ∃ (a : Dom thy.sig .msg) (k : Rat), iaAt tr (η.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr k (iaUnary "Compromise" a.1)
  · obtain ⟨a,k,hon,hcomp⟩ := hh
    right
    refine ⟨a,exTime k,?_⟩
    let η' := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ (exTime k)
    have hi : η'.time "i" = η.time "i" := η'.time_of_eq (η.temp_eq "i")
    have hk : η'.time "k" = k := η'.time_of_eq rfl
    change iaAt tr (η'.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr (η'.time "k") (iaUnary "Compromise" a.1)
    rw [hi,hk]
    exact ⟨hon,hcomp⟩
  · have hnc : ∀ (a : Dom thy.sig .msg) (k : Rat), iaAt tr (η.time "i") (iaUnary "Honest" a.1) → ¬ iaAt tr k (iaUnary "Compromise" a.1) := fun a k ha hk => hh ⟨a,k,ha,hk⟩
    obtain ⟨j,hj⟩ := atAgreement htr had hc hnc
    left
    refine ⟨exTime j,?_⟩
    have ht : (η.upd ⟨"j",.temp⟩ (exTime j)).time "j" = j := Valuation.time_of_eq rfl
    rw [ht]
    exact hj

theorem auth_to_terminal_verified : thy.AllTraces lemma_auth_to_terminal := by
  classical
  intro n tr htr had θ T P r t i h
  let η := ((((θ.upd ⟨"T",.msg⟩ T).upd ⟨"P",.msg⟩ P).upd ⟨"r",.msg⟩ r).upd ⟨"t",.msg⟩ t).upd ⟨"i",.temp⟩ i
  have hc : iaAt tr (η.time "i") (atTriple "Commit" T.1 P.1 (atTag r.1 "Terminal" t.1)) := h
  change ((∃ u : Dom thy.sig .temp,
      let ξ := η.upd ⟨"j",.temp⟩ u
      iaAt tr (ξ.time "j") (atTriple "Running" P.1 T.1 (atTag r.1 "Terminal" t.1)) ∧ ξ.time "j" < ξ.time "i") ∧
    ¬ (∃ U : Dom thy.sig .msg, ∃ Q : Dom thy.sig .msg, ∃ k : Dom thy.sig .temp,
      let ξ := ((η.upd ⟨"T2",.msg⟩ U).upd ⟨"P2",.msg⟩ Q).upd ⟨"i2",.temp⟩ k
      iaAt tr (ξ.time "i2") (atTriple "Commit" U.1 Q.1 (atTag r.1 "Terminal" t.1)) ∧ ξ.time "i2" ≠ ξ.time "i")) ∨
    (∃ a : Dom thy.sig .msg, ∃ k : Dom thy.sig .temp,
      let ξ := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ k
      iaAt tr (ξ.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr (ξ.time "k") (iaUnary "Compromise" a.1))
  by_cases hh : ∃ (a : Dom thy.sig .msg) (k : Rat), iaAt tr (η.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr k (iaUnary "Compromise" a.1)
  · obtain ⟨a,k,ha,hk⟩ := hh
    right
    refine ⟨a,exTime k,?_⟩
    let ξ := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ (exTime k)
    change iaAt tr (ξ.time "i") _ ∧ iaAt tr (ξ.time "k") _
    rw [show ξ.time "i" = η.time "i" from ξ.time_of_eq (η.temp_eq "i"), show ξ.time "k" = k from ξ.time_of_eq rfl]
    exact ⟨ha,hk⟩
  · have hnc : ∀ (a : Dom thy.sig .msg) (k : Rat), iaAt tr (η.time "i") (iaUnary "Honest" a.1) → ¬ iaAt tr k (iaUnary "Compromise" a.1) := fun a k ha hk => hh ⟨a,k,ha,hk⟩
    obtain ⟨j,hj,hlt⟩ := auOrderedAgreement htr had hc hnc
    left
    constructor
    · refine ⟨exTime j,?_⟩
      let ξ := η.upd ⟨"j",.temp⟩ (exTime j)
      change iaAt tr (ξ.time "j") _ ∧ ξ.time "j" < ξ.time "i"
      rw [show ξ.time "i" = η.time "i" from ξ.time_of_eq (η.temp_eq "i"), show ξ.time "j" = j from ξ.time_of_eq rfl]
      exact ⟨hj,hlt⟩
    · rintro ⟨U,Q,k,hk,hne⟩
      let ξ := ((η.upd ⟨"T2",.msg⟩ U).upd ⟨"P2",.msg⟩ Q).upd ⟨"i2",.temp⟩ k
      have hi : ξ.time "i" = η.time "i" := ξ.time_of_eq (η.temp_eq "i")
      exact hne ((auCommitUnique htr hc hk).symm.trans hi.symm)

theorem auth_to_issuer_minimal_verified : thy.AllTraces lemma_auth_to_issuer_minimal := by
  classical
  intro n tr htr had θ B P r t i h
  let η := ((((θ.upd ⟨"B",.msg⟩ B).upd ⟨"P",.msg⟩ P).upd ⟨"r",.msg⟩ r).upd ⟨"t",.msg⟩ t).upd ⟨"i",.temp⟩ i
  have hc : iaAt tr (η.time "i") (atTriple "Commit" B.1 P.1 (atTag r.1 "Issuer" t.1)) := h.2
  change (∃ u : Dom thy.sig .temp, iaAt tr ((η.upd ⟨"j",.temp⟩ u).time "j") (atTriple "Running" P.1 B.1 (atTag r.1 "Issuer" t.1))) ∨
    (∃ a : Dom thy.sig .msg, ∃ k : Dom thy.sig .temp,
      let η' := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ k
      iaAt tr (η'.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr (η'.time "k") (iaUnary "Compromise" a.1))
  by_cases hh : ∃ (a : Dom thy.sig .msg) (k : Rat), iaAt tr (η.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr k (iaUnary "Compromise" a.1)
  · obtain ⟨a,k,hon,hcomp⟩ := hh
    right
    refine ⟨a,exTime k,?_⟩
    let η' := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ (exTime k)
    have hi : η'.time "i" = η.time "i" := η'.time_of_eq (η.temp_eq "i")
    have hk : η'.time "k" = k := η'.time_of_eq rfl
    change iaAt tr (η'.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr (η'.time "k") (iaUnary "Compromise" a.1)
    rw [hi,hk]
    exact ⟨hon,hcomp⟩
  · have hnc : ∀ (a : Dom thy.sig .msg) (k : Rat), iaAt tr (η.time "i") (iaUnary "Honest" a.1) → ¬ iaAt tr k (iaUnary "Compromise" a.1) := fun a k ha hk => hh ⟨a,k,ha,hk⟩
    obtain ⟨j,hj⟩ := aiAgreement htr had hc hnc
    left
    refine ⟨exTime j,?_⟩
    have ht : (η.upd ⟨"j",.temp⟩ (exTime j)).time "j" = j := Valuation.time_of_eq rfl
    rw [ht]
    exact hj

theorem auth_to_issuer_verified : thy.AllTraces lemma_auth_to_issuer := by
  classical
  intro n tr htr had θ B P r t i h
  let η := ((((θ.upd ⟨"B",.msg⟩ B).upd ⟨"P",.msg⟩ P).upd ⟨"r",.msg⟩ r).upd ⟨"t",.msg⟩ t).upd ⟨"i",.temp⟩ i
  have hc : iaAt tr (η.time "i") (atTriple "Commit" B.1 P.1 (atTag r.1 "Issuer" t.1)) := h
  change ((∃ u : Dom thy.sig .temp,
      let ξ := η.upd ⟨"j",.temp⟩ u
      iaAt tr (ξ.time "j") (atTriple "Running" P.1 B.1 (atTag r.1 "Issuer" t.1)) ∧ ξ.time "j" < ξ.time "i") ∧
    ¬ (∃ U : Dom thy.sig .msg, ∃ Q : Dom thy.sig .msg, ∃ k : Dom thy.sig .temp,
      let ξ := ((η.upd ⟨"B2",.msg⟩ U).upd ⟨"P2",.msg⟩ Q).upd ⟨"i2",.temp⟩ k
      iaAt tr (ξ.time "i2") (atTriple "Commit" U.1 Q.1 (atTag r.1 "Issuer" t.1)) ∧ ξ.time "i2" ≠ ξ.time "i")) ∨
    (∃ a : Dom thy.sig .msg, ∃ k : Dom thy.sig .temp,
      let ξ := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ k
      iaAt tr (ξ.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr (ξ.time "k") (iaUnary "Compromise" a.1))
  by_cases hh : ∃ (a : Dom thy.sig .msg) (k : Rat), iaAt tr (η.time "i") (iaUnary "Honest" a.1) ∧ iaAt tr k (iaUnary "Compromise" a.1)
  · obtain ⟨a,k,ha,hk⟩ := hh
    right
    refine ⟨a,exTime k,?_⟩
    let ξ := (η.upd ⟨"A",.msg⟩ a).upd ⟨"k",.temp⟩ (exTime k)
    change iaAt tr (ξ.time "i") _ ∧ iaAt tr (ξ.time "k") _
    rw [show ξ.time "i" = η.time "i" from ξ.time_of_eq (η.temp_eq "i"), show ξ.time "k" = k from ξ.time_of_eq rfl]
    exact ⟨ha,hk⟩
  · have hnc : ∀ (a : Dom thy.sig .msg) (k : Rat), iaAt tr (η.time "i") (iaUnary "Honest" a.1) → ¬ iaAt tr k (iaUnary "Compromise" a.1) := fun a k ha hk => hh ⟨a,k,ha,hk⟩
    obtain ⟨j,hj,hlt⟩ := aiOrderedAgreement htr had hc hnc
    left
    constructor
    · refine ⟨exTime j,?_⟩
      let ξ := η.upd ⟨"j",.temp⟩ (exTime j)
      change iaAt tr (ξ.time "j") _ ∧ ξ.time "j" < ξ.time "i"
      rw [show ξ.time "i" = η.time "i" from ξ.time_of_eq (η.temp_eq "i"), show ξ.time "j" = j from ξ.time_of_eq rfl]
      exact ⟨hj,hlt⟩
    · rintro ⟨U,Q,k,hk,hne⟩
      let ξ := ((η.upd ⟨"B2",.msg⟩ U).upd ⟨"P2",.msg⟩ Q).upd ⟨"i2",.temp⟩ k
      have hi : ξ.time "i" = η.time "i" := ξ.time_of_eq (η.temp_eq "i")
      exact hne ((aiCommitUnique htr had hc hk).symm.trans hi.symm)

theorem secrecy_MK_verified : thy.AllTraces lemma_secrecy_MK := by
  intro n tr htr hAdm θ
  unfold lemma_secrecy_MK
  simp only [Formula.sat]
  intro m i hsec
  let β := (θ.upd ⟨"MK",.msg⟩ m).upd ⟨"i",.temp⟩ i
  have hh : iaAt tr (β.time "i") (iaUnary "SecretMK" m.1) := hsec
  obtain ⟨S,pre,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).1 htr
  obtain ⟨rs,hr⟩ := iaRecordRun hr
  obtain ⟨ρ,hρ,a,ha,he,hkey,hHon⟩ := mkCreateLookup ht hr hh
  by_cases hc : ∃ q, iaAt tr q (iaUnary "Compromise" (iaFreshV a "PAN"))
  · right
    obtain ⟨q,hq⟩ := hc
    let u : Dom thy.sig .msg := ⟨iaFreshV a "PAN",iaAJTermVarGood a ⟨"PAN",.fresh⟩ ha rfl⟩
    refine ⟨u,exTime q,?_⟩
    let γ := (β.upd ⟨"A",.msg⟩ u).upd ⟨"k",.temp⟩ (exTime q)
    change iaAt tr (γ.time "i") (iaUnary "Honest" u.1) ∧ iaAt tr (γ.time "k") (iaUnary "Compromise" u.1)
    have hi : γ.time "i" = β.time "i" := Valuation.time_of_eq (β.temp_eq "i")
    have hk : γ.time "k" = q := Valuation.time_of_eq (by rfl)
    rw [hi,hk]
    exact ⟨hHon,hq⟩
  · left
    rintro ⟨j,hj⟩
    have hk : iaAt tr ((β.upd ⟨"j",.temp⟩ j).time "j") (kFact m.1) := hj
    have hn : iaNoCompTerm tr (iaFreshV a "PAN") := fun q hq => hc ⟨q,hq⟩
    have hs := mkKSafe ht hr (mkSelectedLicense hr hρ he ha hn) hk
    have hE : mkEval (iaFreshV a "MK") m.1 = mkEval (iaFreshV a "MK") (iaFreshV a "MK") := Model.eval_sound (iaConstSound _) _ hkey
    obtain ⟨z,hz⟩ := iaFreshValShape a ⟨"MK",.fresh⟩ ha rfl
    change iaFreshV a "MK" = exF z at hz
    rw [hE,hz] at hs
    have hbad := congrFun hs 0
    change decide (exF z = exF z) = false at hbad
    simp at hbad

theorem secrecy_privkCard_verified : thy.AllTraces lemma_secrecy_privkCard := by
  intro n tr htr _ θ
  unfold lemma_secrecy_privkCard
  simp only [Formula.sat]
  intro m i hsec
  let β := (θ.upd ⟨"privkCard",.msg⟩ m).upd ⟨"i",.temp⟩ i
  have hh : iaAt tr (β.time "i") (iaUnary "SecretECCPrivkCard" m.1) := hsec
  obtain ⟨S,pre,ns,hr,ht⟩ := (Theory.traces_iff_run _ _).1 htr
  obtain ⟨rs,hr⟩ := iaRecordRun hr
  obtain ⟨a,ha,hrow,hkey,hHon⟩ := pcRecordLookup ht hr hh
  by_cases hc : ∃ v ∈ pcHonestIDs, ∃ q, iaAt tr q (iaUnary "Compromise" (a v))
  · right
    obtain ⟨v,hv,q,hq⟩ := hc
    have hsort : v.sort ≼ .msg := by
      simp only [pcHonestIDs,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> rfl
    let u : Dom thy.sig .msg := ⟨a v,iaAJTermVarGood a v ha hsort⟩
    refine ⟨u,exTime q,?_⟩
    let γ := (β.upd ⟨"A",.msg⟩ u).upd ⟨"k",.temp⟩ (exTime q)
    change iaAt tr (γ.time "i") (iaUnary "Honest" u.1) ∧ iaAt tr (γ.time "k") (iaUnary "Compromise" u.1)
    have hi : γ.time "i" = β.time "i" := Valuation.time_of_eq (β.temp_eq "i")
    have hk : γ.time "k" = q := Valuation.time_of_eq (by rfl)
    rw [hi,hk]
    exact ⟨hHon v hv,hq⟩
  · left
    rintro ⟨j,hj⟩
    have hk : iaAt tr ((β.upd ⟨"j",.temp⟩ j).time "j") (kFact m.1) := hj
    have hnc : iaAJNoComp tr (pcWorld a) := pcWorldNoComp (fun v hv q hq => hc ⟨v,hv,q,hq⟩)
    have hs := pcKnowledgeSafe ht hr (iaAJWorldLicense hr hnc) hk
    rw [iaAJTermEq _ hkey] at hs
    have hC := iaAJUseFromRow (k:=2) hr (by decide) ha hrow
    have hd := (iaAJCredTags (s:=pcWorld a) (k:=2) hr (by decide) (iaAJFrShape a ⟨"dC",.fresh⟩ ha rfl) hC).2 (by rfl)
    change (iaAugEv (iaAJConst rs (pcWorld a)) (iaFreshV a "dC")).1.2 = 1 at hd
    have hbit := hs.1.2.1
    change (iaAugEv (iaAJConst rs (pcWorld a)) (iaFreshV a "dC")).1.2.testBit 0 = false at hbit
    rw [hd] at hbit
    contradiction

theorem secrecy_PAN_falsified : ¬ thy.AllTraces lemma_secrecy_PAN := by
    intro h
    have hp := h _ (exTrace pnTr) pnActualTrace pnAdmissible
    let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
    let p : Dom thy.sig .msg := ⟨exPAN, ⟨rfl, rfl⟩, by simp [exPAN, exF]⟩
    have hh := hp θ p (exTime (((11 : Nat) : Rat) + 1))
    have hs : ∃ acts, pnTr[11]? = some acts ∧ iaUnary "SecretPAN" exPAN ∈ acts := by
      refine ⟨_, rfl, ?_⟩
      decide
    have hk : ∃ acts, pnTr[50]? = some acts ∧ kFact pnFinal ∈ acts := by
      refine ⟨_, rfl, ?_⟩
      decide
    rcases hs with ⟨a, ha, hsa⟩
    rcases hk with ⟨b, hb, hkb⟩
    specialize hh (by
      apply (exSat _ _ _ _).mpr
      exact ⟨11, rfl, a, ha, _, hsa, Fact.EqE.refl _ _ _⟩)
    rcases hh with hn | ⟨A,k,ho,hc⟩
    · apply hn
      refine ⟨exTime (((50 : Nat) : Rat) + 1), ?_⟩
      apply (exSat _ _ _ _).mpr
      exact ⟨50, rfl, b, hb, _, hkb, ⟨rfl, .cons pnFinalEq.symm .nil⟩⟩
    · obtain ⟨n,x,hn,_,hx⟩ := exAtom1 pnHonestProfile ho
      obtain ⟨m,y,hm,_,hy⟩ := exAtom1 pnProfiles.2.2.2.2.2.2.2 hc
      have he := hx.symm.trans hy
      simp [exAt] at hn hm
      obtain ⟨rfl,rfl⟩ := hm
      rcases hn with h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;>
        have hh := iaConstInject he <;> revert hh <;> decide

theorem relay_resistance_verified : thy.AllTraces lemma_relay_resistance := by
  classical
  intro n tr htr had θ p u d i h
  let η := (((θ.upd ⟨"PAN",.msg⟩ p).upd ⟨"TRRE",.msg⟩ u).upd ⟨"DRRE",.msg⟩ d).upd ⟨"i",.temp⟩ i
  change iaAt tr (η.time "i") (atTriple "CheckRelayResistance" p.1 u.1 d.1) at h
  by_cases hc : ∃ A : Dom thy.sig .msg, ∃ q : Rat, iaAt tr (η.time "i") (iaUnary "Honest" A.1) ∧ iaAt tr q (iaUnary "Compromise" A.1)
  · obtain ⟨A,q,hH,hC⟩ := hc
    right
    refine ⟨A,exTime q,?_⟩
    let ξ := (η.upd ⟨"A",.msg⟩ A).upd ⟨"k",.temp⟩ (exTime q)
    have hi : ξ.time "i" = η.time "i" := ξ.time_of_eq (η.temp_eq "i")
    have hk : ξ.time "k" = q := ξ.time_of_eq rfl
    change iaAt tr (ξ.time "i") (iaUnary "Honest" A.1) ∧ iaAt tr (ξ.time "k") (iaUnary "Compromise" A.1)
    rw [hi,hk]
    exact ⟨hH,hC⟩
  · have hnc : ∀ (A : Dom thy.sig .msg) (q : Rat), iaAt tr (η.time "i") (iaUnary "Honest" A.1) → ¬ iaAt tr q (iaUnary "Compromise" A.1) := fun A q hh hh' => hc ⟨A,q,hh,hh'⟩
    obtain ⟨s,a,e,hs,ha,he,hsa,hae⟩ := rrOrderedAgreement htr had h hnc
    left
    refine ⟨exTime s,exTime a,exTime e,?_⟩
    let ξ := ((η.upd ⟨"s",.temp⟩ (exTime s)).upd ⟨"a",.temp⟩ (exTime a)).upd ⟨"e",.temp⟩ (exTime e)
    have hts : ξ.time "s" = s := ξ.time_of_eq rfl
    have hta : ξ.time "a" = a := ξ.time_of_eq rfl
    have hte : ξ.time "e" = e := ξ.time_of_eq rfl
    change ((((iaAt tr (ξ.time "s") (iaUnary "FastPhaseStarts" u.1) ∧ iaAt tr (ξ.time "a") (iaUnary "FastPhaseAction" p.1)) ∧ iaAt tr (ξ.time "e") (iaUnary "FastPhaseEnds" d.1)) ∧ ξ.time "s" < ξ.time "a") ∧ ξ.time "a" < ξ.time "e")
    rw [hts,hta,hte]
    exact ⟨⟨⟨⟨hs,ha⟩,he⟩,hsa⟩,hae⟩

end LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low

#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.MSR_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.executable_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.offlineAuth_executable_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.wellformedness_test_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.issuer_accepts_minimal_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.issuer_accepts_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.auth_to_terminal_minimal_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.auth_to_terminal_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.auth_to_issuer_minimal_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.auth_to_issuer_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.secrecy_MK_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.secrecy_privkCard_verified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.secrecy_PAN_falsified
#print axioms LM_C8_LocalAuth_NoCopyIAD_NoCVM_Low.relay_resistance_verified
