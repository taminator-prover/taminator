import TamarinLib
open TamarinLib

namespace LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low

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
          AIP_Data1 = 'NoLocalAuth'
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
  prems := ([⟨⟨"Terminal_Sent_Transaction_to_Issuer_C8", false, 12⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .var ⟨"pubkIssuer", .msg⟩, .const (.pub "NoCVM"), .const (.pub "ARQC"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]], .var ⟨"channelID", .fresh⟩, .const (.pub "Low"), .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"Recv", false, 4⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"channelID", .fresh⟩, .const (.pub "2")], .app ⟨"pair", 2⟩ [.const (.pub "ARC"), .var ⟨"ARPC", .msg⟩]]⟩] : List Fact)
  acts := ([⟨⟨"TerminalAccepts", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]]]⟩,
     ⟨⟨"CheckRelayResistance", false, 3⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"UN", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"Commit", false, 3⟩, [.const (.pub "Terminal"), .var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]]]]]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]]]]]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"CA", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Issuer", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"Terminal", .pub⟩]⟩,
     ⟨⟨"Honest", false, 1⟩, [.var ⟨"PAN", .fresh⟩]⟩] : List Fact)
  concs := ([] : List Fact)

/-- Tamarin rule:
  rule Terminal_Commits_TC_C8:
    let CVM = 'NoCVM'
        value = 'Low'
        AIP_Data1 = 'NoLocalAuth'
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
  prems := ([⟨⟨"Terminal_Sent_Transaction_to_Issuer_C8", false, 12⟩, [.var ⟨"Terminal", .pub⟩, .var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .var ⟨"pubkIssuer", .msg⟩, .const (.pub "NoCVM"), .const (.pub "TC"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]], .var ⟨"channelID", .fresh⟩, .const (.pub "Low"), .var ⟨"DRRE", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"TerminalAccepts", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]]]⟩,
     ⟨⟨"CheckRelayResistance", false, 3⟩, [.var ⟨"PAN", .fresh⟩, .var ⟨"UN", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩,
     ⟨⟨"OfflineAuth", false, 0⟩, []⟩,
     ⟨⟨"Commit", false, 3⟩, [.const (.pub "Terminal"), .var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.const (.pub "NoCVM"), .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Switzerland"), .app ⟨"pair", 2⟩ [.const (.pub "TVR"), .app ⟨"pair", 2⟩ [.const (.pub "CHF"), .app ⟨"pair", 2⟩ [.const (.pub "YYMMDD"), .app ⟨"pair", 2⟩ [.const (.pub "Purchase"), .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .const (.pub "C8")]]]]]]]]]]⟩,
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
          AIP_Data1 = 'NoLocalAuth'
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
  prems := ([⟨⟨"Issuer_Commits", false, 5⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currency", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]], .var ⟨"channelID", .msg⟩, .var ⟨"ARPC", .msg⟩]⟩,
     ⟨⟨"Value", true, 2⟩, [.var ⟨"amount", .msg⟩, .const (.pub "Low")]⟩,
     ⟨⟨"AID", true, 2⟩, [.var ⟨"PAN", .fresh⟩, .const (.pub "C8")]⟩,
     ⟨⟨"IssuingCA", true, 2⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"CA", .pub⟩]⟩] : List Fact)
  acts := ([⟨⟨"Commit", false, 3⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.const (.pub "Card"), .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currency", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]]]]]⟩,
     ⟨⟨"Commit", false, 3⟩, [.var ⟨"Issuer", .pub⟩, .var ⟨"Terminal", .pub⟩, .app ⟨"pair", 2⟩ [.const (.pub "Terminal"), .app ⟨"pair", 2⟩ [.const (.pub "Issuer"), .app ⟨"pair", 2⟩ [.var ⟨"PAN", .fresh⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.const (.pub "NoLocalAuth"), .const (.pub "NoCopyIAD")], .app ⟨"pair", 2⟩ [.var ⟨"CVM", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"amount", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"country", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"TVR", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"currency", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"date", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"type", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"UN", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"CVMR", .msg⟩, .var ⟨"TRMD", .msg⟩]]]]]]]], .app ⟨"pair", 2⟩ [.var ⟨"ATC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"AC", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"IAD_terminal", .msg⟩, .var ⟨"AID", .msg⟩]]]]]]]]]]⟩,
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

/-- theory C8_NoLocalAuth_NoCopyIAD_NoCVM_Low -/
def thy : Theory where
  name := "C8_NoLocalAuth_NoCopyIAD_NoCVM_Low"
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
  lemmata := {.existsTrace "executable" lemma_executable, .existsTrace "offlineAuth_executable" lemma_offlineAuth_executable, .existsTrace "wellformedness_test" lemma_wellformedness_test, .forallTrace "issuer_accepts_minimal" lemma_issuer_accepts_minimal, .forallTrace "issuer_accepts" lemma_issuer_accepts, .forallTrace "auth_to_terminal_minimal" lemma_auth_to_terminal_minimal, .forallTrace "auth_to_issuer_minimal" lemma_auth_to_issuer_minimal, .forallTrace "secrecy_MK" lemma_secrecy_MK, .forallTrace "secrecy_privkCard" lemma_secrecy_privkCard, .forallTrace "secrecy_PAN" lemma_secrecy_PAN, .forallTrace "relay_resistance" lemma_relay_resistance}

/-! ## Lemma library -/

def msrRules : List Rule := [rule_Terminal_Issuer_Network, rule_Generate_Amount_Low, rule_Generate_Amount_High, rule_Generate_ATC, rule_Create_CA, rule_Create_Issuer, rule_Compromise_CA, rule_Compromise_Issuer, rule_Compromise_Issuer_Card_ShK, rule_Compromise_Card_ECC, rule_Compromise_Terminal_ECC, rule_Set_PIN, rule_Create_Card_C8, rule_Set_Records_C8, rule_Terminal_Sends_GPO_C8, rule_Card_Responds_To_GPO_C8, rule_Terminal_Receives_GPO_Respondse_C8, rule_Terminal_Sends_RRP_C8, rule_Card_Responds_To_RRP_C8, rule_Terminal_Sends_ReadRecord_C8, rule_Card_Responds_To_ReadRecord_C8, rule_Terminal_Receives_Records_LocalAuth_C8, rule_Terminal_Receives_Records_NoLocalAuth_C8, rule_Terminal_Sends_GenerateAC_C8, rule_Card_Responds_To_GenerateAC_CopyIAD_C8, rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8, rule_Terminal_Receives_AC_CopyIAD_C8, rule_Terminal_Receives_AC_NoCopyIAD_C8, rule_Terminal_Processes_CVM_NoCVM_C8, rule_Terminal_Processes_CVM_OnlinePIN_C8, rule_Terminal_Processes_CVM_ODCVM_C8, rule_Terminal_Sends_Transaction_to_Issuer_C8, rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8, rule_Issuer_Receives_CopyIAD_AC, rule_Issuer_Receives_NoCopyIAD_AC, rule_Issuer_Receives_AC_CopyIAD_Failed, rule_Issuer_Receives_AC_NoCopyIAD_Failed, rule_Issuer_Processes_CVM_NotOnlinePIN, rule_Issuer_Processes_CVM_OnlinePIN, rule_Issuer_Commits]
def msrVars (allowed : String → Bool) (t : Term) : List Var :=
  match t with
  | .var v => [v]
  | .const _ => []
  | .app f ts => if allowed f.name then ts.attach.flatMap (fun u => msrVars allowed u.1) else []
termination_by sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem u.2; simp_wf; omega
def msrFactVars (allowed : String → Bool) (f : Fact) := f.args.flatMap (msrVars allowed)

def msrConst (n : String) (c : Const) : Const := if c = .fresh n then .fresh (n ++ "a") else c
def msrMap (n : String) : Model := ⟨Term, fun c => .const (msrConst n c), Term.app⟩
abbrev msrErase (n : String) : Term → Term := (msrMap n).eval Term.var
abbrev msrE := EqE thy.equations thy.sig
def msrFixed (n : String) (t : Term) : Prop := msrE t (msrErase n t)
def msrNoName (n : String) (t : Term) : Prop := Term.const (.fresh n) ∉ t.subTerms
def msrV (a : String → Bool) : Nat → Term → List Var
| 0, _ => []
| _+1, .var v => [v]
| _+1, .const _ => []
| k+1, .app f ts => if a f.name then ts.flatMap (msrV a k) else []
def msrPairOnly (s : String) : Bool := s == "pair"
def msrPairsAndSenc (s : String) : Bool := (s == "pair") || (s == "senc")
def msrCoverage (allowed : String → Bool) (r : Rule) : Prop :=
  ∀ f ∈ r.concs, ∀ v ∈ f.args.flatMap (msrV (fun _ => true) 64), v.sort = .pub ∨ v.sort = .temp ∨ ∃ g, g ∈ r.prems ∧ v ∈ g.args.flatMap (msrV allowed 64)

theorem msr_erase_sort : ∀ (n : String) (t : Term), (msrErase n t).sort = t.sort := by
  intro n t; cases t with
  | var v => rfl
  | const c => by_cases h : c = .fresh n <;> simp [msrErase, msrMap, msrConst, h]
  | app f ts => simp [msrErase, msrMap]

theorem msr_arg_mem : ∀ {ts : List Term} {t : Term}, t ∈ Term.argSubTerms ts ↔ ∃ u ∈ ts, t ∈ u.subTerms := by
  intro ts t
  induction ts with
  | nil => simp [Term.argSubTerms]
  | cons u us ih => simp only [Term.argSubTerms, Set.mem_union, ih, List.mem_cons]; aesop

theorem msr_sort_trans : ∀ {a b c : TSort}, (a ≼ b) → (b ≼ c) → (a ≼ c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> decide

theorem msr_mem_rules : ∀ r : Rule, r ∈ thy.rules ↔ r ∈ msrRules := by
  intro r; simp [thy, msrRules]

theorem msr_erase_var : ∀ n v, msrErase n (.var v) = .var v := by
  intros; rfl

theorem msr_erase_app : ∀ n f ts, msrErase n (.app f ts) = .app f (ts.map (msrErase n)) := by
  intro n f ts; exact Model.eval_app (msrMap n) Term.var f ts

theorem msr_erase_const : ∀ n c, msrErase n (.const c) = .const (msrConst n c) := by
  intros; rfl

theorem msr_subst_ws : ∀ {sig : TermSignature} {σ : Subst} (hσ : σ.wellSorted sig) (t : Term), t.wellSorted sig → (t.subst σ).wellSorted sig ∧ (t.subst σ).sort ≼ t.sort := by
  intro sig σ hσ t h
  cases ht : t with
  | var v => exact hσ v
  | const c => simp
  | app f ts =>
    rw [ht, Term.wellSorted_app] at h
    simp only [Term.subst_app', Term.sort_app, TSort.subsort_refl, and_true, Term.wellSorted_app, List.length_map]
    refine ⟨h.1, h.2.1, ?_⟩
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hu
    have q := msr_subst_ws hσ v (h.2.2 v hv).2
    exact ⟨msr_sort_trans q.2 (h.2.2 v hv).1, q.1⟩
  termination_by _ _ _ t => sizeOf t
  decreasing_by subst_vars; have := List.sizeOf_lt_of_mem hv; simp_wf; omega

theorem msr_erase_ws : ∀ (n : String) (sig : TermSignature) (t : Term), t.wellSorted sig → (msrErase n t).wellSorted sig := by
  intro n sig t h
  cases ht : t with
  | var v => simp [msr_erase_var]
  | const c => simp [msr_erase_const]
  | app f ts =>
    rw [ht, Term.wellSorted_app] at h
    rw [msr_erase_app, Term.wellSorted_app]
    refine ⟨h.1, by simpa using h.2.1, ?_⟩
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact ⟨by simpa only [msr_erase_sort] using (h.2.2 v hv).1, msr_erase_ws n sig v (h.2.2 v hv).2⟩
  termination_by _ _ t => sizeOf t
  decreasing_by subst_vars; have := List.sizeOf_lt_of_mem hv; simp_wf; omega

def msrWT (t : Term) : Prop := t.wellSorted thy.sig ∧ t.sort ≼ .msg
def msrPair (a b : Term) := Term.app ⟨"pair",2⟩ [a,b]
def msrSenc (a b : Term) := Term.app ⟨"senc",2⟩ [a,b]
def msrFixedFact (n : String) (f : Fact) : Prop := ∀ t ∈ f.args, msrFixed n t
def msrCleanFact (n : String) (f : Fact) : Prop := ∀ t ∈ f.args, msrNoName n t
def msrFWT (f : Fact) := ∀ t ∈ f.args, msrWT t
def msrUnit (t : Term) : Fact := ⟨⟨"Virtual",false,1⟩,[t]⟩

theorem msr_erase_subst : ∀ n (σ : Subst) (t : Term), msrErase n (t.subst σ) = (msrErase n t).subst (fun v => msrErase n (σ v)) := by
  intro n σ t
  cases ht : t with
  | var v => rfl
  | const c => rfl
  | app f ts =>
    simp only [msr_erase_app, Term.subst_app', Term.subst_app, List.map_map, Term.app.injEq, true_and]
    exact List.map_congr_left (fun v hv => msr_erase_subst n σ v)
  termination_by _ _ t => sizeOf t
  decreasing_by subst_vars; have := List.sizeOf_lt_of_mem hv; simp_wf; omega

theorem msr_erase_absent : ∀ (n : String) (t : Term), msrNoName n (msrErase n t) ∧ (msrNoName n t → msrErase n t = t) := by
  intro n t
  cases ht : t with
  | var v => simp [msrNoName, msr_erase_var, Term.subTerms]
  | const c =>
    have hh : n ++ "a" ≠ n := by intro h; have e := congrArg String.length h; simp [String.length_append] at e
    by_cases h : c = .fresh n
    · subst c; simp [msrNoName, msr_erase_const, msrConst, Term.subTerms, hh, Ne.symm hh]
    · simp [msrNoName, msr_erase_const, msrConst, Term.subTerms, h, Ne.symm h]
  | app f ts =>
    have ih : ∀ v ∈ ts, msrNoName n (msrErase n v) ∧ (msrNoName n v → msrErase n v = v) := by
      intro v hv; exact msr_erase_absent n v
    rw [msr_erase_app]
    constructor
    · intro he
      rcases (show _ ∨ _ from he) with he | he
      · exact Term.noConfusion (Set.mem_singleton_iff.1 he)
      · obtain ⟨u,hu,hn⟩ := msr_arg_mem.1 he
        obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hu
        exact (ih v hv).1 hn
    · intro h
      congr 1
      conv_rhs => rw [← List.map_id ts]
      exact List.map_congr_left (fun v hv => (ih v hv).2 (fun hn => h (Or.inr (msr_arg_mem.2 ⟨v,hv,hn⟩))))
  termination_by _ t => sizeOf t
  decreasing_by subst_vars; have := List.sizeOf_lt_of_mem hv; simp_wf; omega

theorem msr_wt_sub : ∀ {σ : Subst}, σ.wellSorted thy.sig → ∀ {t : Term}, msrWT t → msrWT (t.subst σ) := by
  intro σ hσ t h
  have q := msr_subst_ws hσ t h.1
  exact ⟨q.1, msr_sort_trans q.2 h.2⟩

theorem msr_wt_args : ∀ {f : FunctionSymbol} {ts : List Term}, msrWT (.app f ts) → ∀ t ∈ ts, msrWT t := by
  intro f ts h t ht; exact ⟨((Term.wellSorted_app _ _ _).1 h.1).2.2 t ht |>.2, ((Term.wellSorted_app _ _ _).1 h.1).2.2 t ht |>.1⟩

theorem msr_eq_erase : ∀ (n : String) {t u : Term}, msrE t u → msrE (msrErase n t) (msrErase n u) := by
  intro n t u h
  refine EqE.rec (motive_1 := fun t u _ => msrE (msrErase n t) (msrErase n u)) (motive_2 := fun ts us _ => List.Forall₂ msrE (ts.map (msrErase n)) (us.map (msrErase n))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro t; exact .refl _
  · intro _ _ _ ih; exact ih.symm
  · intro _ _ _ _ _ ih ih'; exact ih.trans ih'
  · intro f ts us _ ht hu ih
    rw [msr_erase_app, msr_erase_app]
    exact .app f ih (msr_erase_app n f ts ▸ msr_erase_ws n _ _ ht) (msr_erase_app n f us ▸ msr_erase_ws n _ _ hu)
  · intro σ t u _ hσ ih
    rw [msr_erase_subst, msr_erase_subst]
    exact .subst ih (fun v => ⟨msr_erase_ws n _ _ (hσ v).1, by simpa only [msr_erase_sort] using (hσ v).2⟩)
  · intro e he hw
    have hh := EqE.eq e he hw
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst e <;> simpa only [msr_erase_app, msr_erase_var, List.map_cons, List.map_nil] using hh
  · exact .nil
  · intro _ _ _ _ _ _ ih ihs; exact .cons ih ihs

theorem msr_wt_erase : ∀ n {t : Term}, msrWT t → msrWT (msrErase n t) := by
  intro n t h; exact ⟨msr_erase_ws n _ _ h.1, by simpa only [msr_erase_sort] using h.2⟩

theorem msr_no_name_pubtemp : ∀ n {σ : Subst}, σ.valuation thy.sig → ∀ v : Var, v.sort = .pub ∨ v.sort = .temp → msrNoName n (σ v) := by
  intro n σ hσ v hv
  have hg := hσ.1 v
  have hs := (hσ.2 v).2
  rcases hv with hv|hv <;> rw [hv] at hs <;> cases he : σ v with
  | var w => simp [he] at hg
  | app f ts => simp [he, TSort.subsort] at hs
  | const c => cases c <;> simp_all [TSort.subsort, msrNoName, Term.subTerms]

def msrSymbols : List FunctionSymbol := [⟨"pair",2⟩, ⟨"fst",1⟩, ⟨"snd",1⟩, ⟨"sign",2⟩, ⟨"verify",3⟩, ⟨"pk",1⟩, ⟨"true",0⟩, ⟨"h",1⟩, ⟨"aenc",2⟩, ⟨"adec",2⟩, ⟨"xor",2⟩, ⟨"zero",0⟩, ⟨"senc",2⟩, ⟨"sdec",2⟩, ⟨"exp",2⟩, ⟨"mult",2⟩, ⟨"inv",1⟩, ⟨"one",0⟩, ⟨"DH_neutral",0⟩, ⟨"f",2⟩, ⟨"MAC",2⟩, ⟨"MAC_arpc",2⟩, ⟨"p8",1⟩, ⟨"g",0⟩, ⟨"KDF_SKc",1⟩, ⟨"KDF_SKi",1⟩]
def msrWF : Nat → Term → Bool
| 0, _ => false
| _+1, .const (.pub _) => true
| _+1, .const _ => false
| _+1, .var v => v.sort ≼ .msg
| k+1, .app f ts => decide (f ∈ msrSymbols) && (f.arity == ts.length) && ts.all (msrWF k)
def msrKeys : Nat → Term → List Term
| 0, _ => []
| k+1, .app f ts => if f.name == "pair" then ts.flatMap (msrKeys k) else if f.name == "senc" then (ts.drop 1).take 1 ++ ts.flatMap (msrKeys k) else []
| _+1, _ => []
def msrSeen (r : Rule) (v : Var) : Prop := v.sort = .pub ∨ v.sort = .temp ∨ ∃ g, g ∈ r.prems ∧ v ∈ g.args.flatMap (msrV msrPairOnly 64)
def msrCert (r : Rule) : Prop :=
  (∀ f ∈ r.prems + r.acts + r.concs, ∀ t ∈ f.args, msrWF 64 t = true) ∧
  (∀ f ∈ r.concs, f.symbol.name ≠ "Fr") ∧
  msrCoverage msrPairsAndSenc r ∧
  (∀ f ∈ r.prems, ∀ t ∈ f.args, ∀ key ∈ msrKeys 64 t, msrWF 64 key = true ∧ ∀ v ∈ msrV (fun _ => true) 64 key, msrSeen r v)

theorem msr_fixed_clean : ∀ n {t : Term}, msrNoName n t → msrFixed n t := by
  intro n t h; exact EqE.of_eq ((msr_erase_absent n t).2 h).symm

theorem msr_fixed_transport : ∀ n {t u : Term}, msrE t u → msrFixed n u → msrFixed n t := by
  intro n t u h hu; exact h.trans (hu.trans (msr_eq_erase n h.symm))

theorem msr_mem_sig : ∀ f : FunctionSymbol, f ∈ thy.sig.symbols ↔ f ∈ msrSymbols := by
  intro f; simp [thy, msrSymbols]

theorem msr_fixed_app : ∀ n {f : FunctionSymbol} {ts : List Term}, msrWT (.app f ts) → (∀ t ∈ ts, msrFixed n t) → msrFixed n (.app f ts) := by
  intro n f ts hw hf
  have hw' := (msr_wt_erase n hw).1
  rw [msr_erase_app] at hw'
  unfold msrFixed
  rw [msr_erase_app]
  apply EqE.app f _ hw.1 hw'
  exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 hf)

theorem msr_fixed_prems : ∀ n {r r' : Rule}, r.EqE thy.equations thy.sig r' → (∀ f ∈ r'.prems, msrCleanFact n f) → ∀ f ∈ r.prems, msrFixedFact n f := by
  intro n r r' he hc f hf
  obtain ⟨g,hg,h⟩ := he.2.1.mem hf
  have aux : ∀ {xs ys : List Term}, List.Forall₂ msrE xs ys → (∀ t ∈ ys, msrNoName n t) → ∀ t ∈ xs, msrFixed n t := by
    intro xs ys hh
    induction hh with
    | nil => simp
    | cons e es ih =>
      intro h' t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact msr_fixed_transport n e (msr_fixed_clean n (h' _ (by simp)))
      · exact ih (fun u hu => h' u (by simp [hu])) t ht
  exact aux h.2 (hc g hg)

def msrFst (t : Term) := Term.app ⟨"fst",1⟩ [t]
def msrSnd (t : Term) := Term.app ⟨"snd",1⟩ [t]
def msrSdec (t k : Term) := Term.app ⟨"sdec",2⟩ [t,k]
instance (r : Rule) (v : Var) : Decidable (msrSeen r v) := by
  unfold msrSeen
  letI : Decidable (∃ g, g ∈ r.prems ∧ v ∈ g.args.flatMap (msrV msrPairOnly 64)) := Multiset.decidableExistsMultiset
  infer_instance
instance (a : String → Bool) (r : Rule) : Decidable (msrCoverage a r) := by
  unfold msrCoverage
  letI (v : Var) : Decidable (∃ g, g ∈ r.prems ∧ v ∈ g.args.flatMap (msrV a 64)) := Multiset.decidableExistsMultiset
  letI (v : Var) : Decidable (v.sort = .pub ∨ v.sort = .temp ∨ ∃ g, g ∈ r.prems ∧ v ∈ g.args.flatMap (msrV a 64)) := inferInstance
  letI (f : Fact) : Decidable (∀ v ∈ f.args.flatMap (msrV (fun _ => true) 64), v.sort = .pub ∨ v.sort = .temp ∨ ∃ g, g ∈ r.prems ∧ v ∈ g.args.flatMap (msrV a 64)) := inferInstance
  exact Multiset.decidableForallMultiset
instance (r : Rule) : Decidable (msrCert r) := by
  unfold msrCert
  letI (f : Fact) : Decidable (∀ t ∈ f.args, msrWF 64 t = true) := inferInstance
  letI (f : Fact) : Decidable (f.symbol.name ≠ "Fr") := inferInstance
  letI (key : Term) : Decidable (msrWF 64 key = true ∧ ∀ v ∈ msrV (fun _ => true) 64 key, msrSeen r v) := inferInstance
  letI (t : Term) : Decidable (∀ key ∈ msrKeys 64 t, msrWF 64 key = true ∧ ∀ v ∈ msrV (fun _ => true) 64 key, msrSeen r v) := inferInstance
  letI (f : Fact) : Decidable (∀ t ∈ f.args, ∀ key ∈ msrKeys 64 t, msrWF 64 key = true ∧ ∀ v ∈ msrV (fun _ => true) 64 key, msrSeen r v) := inferInstance
  letI : Decidable (∀ f ∈ r.prems + r.acts + r.concs, ∀ t ∈ f.args, msrWF 64 t = true) := Multiset.decidableForallMultiset
  letI : Decidable (∀ f ∈ r.concs, f.symbol.name ≠ "Fr") := Multiset.decidableForallMultiset
  letI : Decidable (∀ f ∈ r.prems, ∀ t ∈ f.args, ∀ key ∈ msrKeys 64 t, msrWF 64 key = true ∧ ∀ v ∈ msrV (fun _ => true) 64 key, msrSeen r v) := Multiset.decidableForallMultiset
  infer_instance

theorem msr_wf_sound : ∀ k t, msrWF k t = true → msrWT t ∧ (∀ q ∈ t.subTerms, !q.isFreshName) := by
  intro k
  induction k with
  | zero => simp [msrWF]
  | succ k ih =>
    intro t h
    cases t with
    | var v => exact ⟨⟨Term.wellSorted_var _ _, h⟩, by simp [Term.subTerms, Term.isFreshName]⟩
    | const c => cases c <;> simp_all [msrWF, msrWT, Term.subTerms, Term.isFreshName, TSort.subsort]
    | app f ts =>
      simp only [msrWF, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
      refine ⟨⟨(Term.wellSorted_app _ _ _).2 ⟨(msr_mem_sig f).2 h.1.1, h.1.2, fun u hu => ⟨(ih u (h.2 u hu)).1.2,(ih u (h.2 u hu)).1.1⟩⟩, rfl⟩, ?_⟩
      intro q hq
      simp only [Term.subTerms, Set.mem_union, Set.mem_singleton_iff, msr_arg_mem] at hq
      rcases hq with rfl | ⟨u,hu,hq⟩
      · rfl
      · exact (ih u (h.2 u hu)).2 q hq

theorem msr_cert_all : ∀ r ∈ thy.rules, msrCert r := by
  have h : ∀ r ∈ msrRules, msrCert r := by decide
  intro r hr
  exact h r ((msr_mem_rules r).1 hr)

theorem msr_apply_free : ∀ {f ts}, f ∈ thy.sig.symbols → f.arity = ts.length → (∀ t ∈ ts, msrWT t) → msrWT (.app f ts) := by
  intro f ts hf hl ht
  exact ⟨(Term.wellSorted_app _ _ _).2 ⟨hf,hl,fun t h => ⟨(ht t h).2,(ht t h).1⟩⟩, rfl⟩

theorem msr_wf_inst_fixed : ∀ n {σ : Subst}, σ.wellSorted thy.sig → ∀ k t, msrWF k t = true → (∀ v ∈ msrV (fun _ => true) k t, msrFixed n (σ v)) → msrFixed n (t.subst σ) := by
  intro n σ hσ k
  induction k with
  | zero => simp [msrWF]
  | succ k ih =>
    intro t h hf
    cases t with
    | var v => exact hf v (by simp [msrV])
    | const c => cases c <;> simp [msrWF] at h
                 exact EqE.of_eq (by simp [msr_erase_const, msrConst])
    | app f ts =>
      have hh := msr_wt_sub hσ (msr_wf_sound _ _ h).1
      rw [Term.subst_app'] at hh ⊢
      apply msr_fixed_app n hh
      intro u hu
      obtain ⟨v,hv,rfl⟩ := List.mem_map.1 hu
      simp only [msrWF, Bool.and_eq_true, List.all_eq_true] at h
      apply ih _ (h.2 v hv)
      intro w hw
      exact hf _ (by simpa only [msrV, if_true] using (List.mem_flatMap.2 ⟨v,hv,hw⟩ : w ∈ ts.flatMap (msrV (fun _ => true) k)))

theorem msr_destruct_eqs : ∀ {a b}, msrWT a → msrWT b → msrE (msrFst (msrPair a b)) a ∧ msrE (msrSnd (msrPair a b)) b ∧ msrE (msrSdec (msrSenc a b) b) a := by
  intro a b ha hb
  let σ := Subst.ofList [(⟨"x.1",.msg⟩,a),(⟨"x.2",.msg⟩,b)]
  have hσ : σ.wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa [msrWT] using And.intro ha hb)
  refine ⟨?_, ?_, ?_⟩
  · let e : Equation := ⟨msrFst (msrPair (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)), .var ⟨"x.1",.msg⟩⟩
    have h := EqE.ax (E := thy.equations) e σ (by simp [thy,e,msrFst,msrPair]) (by simp [Equation.wellSorted, thy,e,msrFst,msrPair,Term.wellSorted,Term.sort]) hσ
    simpa [e,σ,msrFst,msrPair] using h
  · let e : Equation := ⟨msrSnd (msrPair (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)), .var ⟨"x.2",.msg⟩⟩
    have h := EqE.ax (E := thy.equations) e σ (by simp [thy,e,msrSnd,msrPair]) (by simp [Equation.wellSorted, thy,e,msrSnd,msrPair,Term.wellSorted,Term.sort]) hσ
    simpa [e,σ,msrSnd,msrPair] using h
  · let e : Equation := ⟨msrSdec (msrSenc (.var ⟨"x.1",.msg⟩) (.var ⟨"x.2",.msg⟩)) (.var ⟨"x.2",.msg⟩), .var ⟨"x.1",.msg⟩⟩
    have h := EqE.ax (E := thy.equations) e σ (by simp [thy,e,msrSdec,msrSenc]) (by simp [Equation.wellSorted, thy,e,msrSdec,msrSenc,Term.wellSorted,Term.sort]) hσ
    simpa [e,σ,msrSdec,msrSenc] using h

theorem msr_pair_extract : ∀ n {a b}, msrWT (msrPair a b) → msrFixed n (msrPair a b) → msrFixed n a ∧ msrFixed n b := by
  intro n a b hw hf
  have ha := msr_wt_args hw a (by simp)
  have hb := msr_wt_args hw b (by simp)
  have hw₁ : msrWT (msrFst (msrPair a b)) := msr_apply_free (by simp [thy]) rfl (by simpa only [List.mem_singleton] using fun t (ht : t = msrPair a b) => ht.symm ▸ hw)
  have hw₂ : msrWT (msrSnd (msrPair a b)) := msr_apply_free (by simp [thy]) rfl (by simpa only [List.mem_singleton] using fun t (ht : t = msrPair a b) => ht.symm ▸ hw)
  exact ⟨msr_fixed_transport n (msr_destruct_eqs ha hb).1.symm (msr_fixed_app n hw₁ (by simpa using hf)), msr_fixed_transport n (msr_destruct_eqs ha hb).2.1.symm (msr_fixed_app n hw₂ (by simpa using hf))⟩

theorem msr_sig_pair_senc : ∀ f ∈ thy.sig.symbols, f.name = "pair" ∨ f.name = "senc" → f = ⟨"pair",2⟩ ∨ f = ⟨"senc",2⟩ := by
  intro f hf hn
  rw [msr_mem_sig] at hf
  simp only [msrSymbols, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst f <;> first | solve | exact Or.inl rfl | exact Or.inr rfl | rcases hn with hn|hn <;> contradiction

theorem msr_concs_clean : ∀ n {r r' : Rule}, r.EqE thy.equations thy.sig r' → (∀ f ∈ r'.concs, msrFixedFact n f) → ∃ m, r.concs.EqE thy.equations thy.sig m ∧ ∀ f ∈ m, msrCleanFact n f := by
  intro n r r' he hf
  let eraseF : Fact → Fact := fun f => ⟨f.symbol, f.args.map (msrErase n)⟩
  refine ⟨r'.concs.map eraseF, he.2.2.2.trans ?_, ?_⟩
  · unfold FactMultiset.EqE
    have hh : Multiset.Rel (fun f g => Fact.EqE thy.equations thy.sig (id f) (eraseF g)) r'.concs r'.concs := by
      apply Multiset.rel_refl_of_refl_on
      intro f hm
      exact ⟨rfl, List.forall₂_map_right_iff.2 (List.forall₂_same.2 (hf f hm))⟩
    have h := Multiset.rel_map.2 hh
    simpa using h
  · intro f hm t ht
    obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 hm
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ht
    exact (msr_erase_absent n u).1

theorem msr_senc_extract : ∀ n {a b}, msrWT (msrSenc a b) → msrFixed n (msrSenc a b) → msrFixed n b → msrFixed n a := by
  intro n a b hw hf hk
  have ha := msr_wt_args hw a (by simp)
  have hb := msr_wt_args hw b (by simp)
  have hw' : msrWT (msrSdec (msrSenc a b) b) := msr_apply_free (by simp [thy]) rfl (by intro t h; simp at h; rcases h with rfl|rfl; exact hw; exact hb)
  exact msr_fixed_transport n (msr_destruct_eqs ha hb).2.2.symm (msr_fixed_app n hw' (by intro t h; simp at h; rcases h with rfl|rfl; exact hf; exact hk))

theorem msr_pair_only_obs : ∀ n {σ : Subst}, σ.wellSorted thy.sig → ∀ k t, msrWT t → msrFixed n (t.subst σ) → ∀ v ∈ msrV msrPairOnly k t, msrFixed n (σ v) := by
  intro n σ hσ k
  induction k with
  | zero => simp [msrV]
  | succ k ih =>
    intro t hw hf v hv
    cases t with
    | var w => simp [msrV] at hv; subst v; exact hf
    | const c => simp [msrV] at hv
    | app f ts =>
      simp only [msrV] at hv
      split at hv
      next hn =>
        have hws := (Term.wellSorted_app _ _ _).1 hw.1
        have hname : f.name = "pair" := by simpa [msrPairOnly] using hn
        rcases msr_sig_pair_senc f hws.1 (Or.inl hname) with h|h
        · subst f
          have ht : ts.length = 2 := hws.2.1.symm
          match ts with
          | [a,b] =>
            have hh := msr_pair_extract n (msr_wt_sub hσ hw) hf
            obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.1 hv
            exact ih u (msr_wt_args hw u hu) (by simp at hu; rcases hu with rfl|rfl; exact hh.1; exact hh.2) v hu'
          | [] | [_] | _ :: _ :: _ :: _ => simp at ht
        · subst f; contradiction
      next => simp at hv

theorem msr_seen_fixed : ∀ n {r : Rule} {σ : Subst}, σ.valuation thy.sig → (∀ f ∈ r.prems, msrFWT f) → (∀ f ∈ (r.subst σ).prems, msrFixedFact n f) → ∀ v, msrSeen r v → msrFixed n (σ v) := by
  intro n r σ hσ hw hf v hv
  rcases hv with hp|ht|⟨f,hfm,hv⟩
  · exact msr_fixed_clean n (msr_no_name_pubtemp n hσ v (Or.inl hp))
  · exact msr_fixed_clean n (msr_no_name_pubtemp n hσ v (Or.inr ht))
  · obtain ⟨t,ht,hv⟩ := List.mem_flatMap.1 hv
    apply msr_pair_only_obs n hσ.2 64 t (hw f hfm t ht) _ v hv
    apply hf (f.subst σ) (Multiset.mem_map_of_mem _ hfm) (t.subst σ)
    exact List.mem_map_of_mem ht

theorem msr_full_obs : ∀ n {σ : Subst}, σ.wellSorted thy.sig → ∀ k t, msrWT t → msrFixed n (t.subst σ) → (∀ key ∈ msrKeys k t, msrFixed n (key.subst σ)) → ∀ v ∈ msrV msrPairsAndSenc k t, msrFixed n (σ v) := by
  intro n σ hσ k
  induction k with
  | zero => simp [msrV]
  | succ k ih =>
    intro t hw hf hk v hv
    cases t with
    | var w => simp [msrV] at hv; subst v; exact hf
    | const c => simp [msrV] at hv
    | app f ts =>
      simp only [msrV] at hv
      split at hv
      next hn =>
        have hws := (Term.wellSorted_app _ _ _).1 hw.1
        have hname : f.name = "pair" ∨ f.name = "senc" := by simpa [msrPairsAndSenc] using hn
        rcases msr_sig_pair_senc f hws.1 hname with rfl|rfl
        · obtain ⟨a,b,rfl⟩ := List.length_eq_two.1 hws.2.1.symm
          have hh := msr_pair_extract n (msr_wt_sub hσ hw) hf
          obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.1 hv
          refine ih u (msr_wt_args hw u hu) ?_ (fun key hkey => hk key ?_) v hu'
          · simp at hu; rcases hu with rfl|rfl; exact hh.1; exact hh.2
          · simpa [msrKeys] using (List.mem_flatMap.2 ⟨u,hu,hkey⟩ : key ∈ [a,b].flatMap (msrKeys k))
        · obtain ⟨a,b,rfl⟩ := List.length_eq_two.1 hws.2.1.symm
          have hb := hk b (by simp [msrKeys])
          have ha := msr_senc_extract n (msr_wt_sub hσ hw) hf hb
          obtain ⟨u,hu,hu'⟩ := List.mem_flatMap.1 hv
          refine ih u (msr_wt_args hw u hu) ?_ (fun key hkey => hk key ?_) v hu'
          · simp at hu; rcases hu with rfl|rfl; exact ha; exact hb
          · have h := (List.mem_flatMap.2 ⟨u,hu,hkey⟩ : key ∈ [a,b].flatMap (msrKeys k))
            simpa [msrKeys] using (List.mem_cons_of_mem b h)
      next => simp at hv

theorem msr_fn_args_clean : ∀ (k : Nat) (t : Term), t ∈ Term.argSubTerms (MD.args k) → !t.isFreshName := by
  intro k t ht
  obtain ⟨u,hu,ht⟩ := msr_arg_mem.1 ht
  obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hu
  simp [MD.x,Term.subTerms] at ht
  subst t; rfl

theorem msr_fn_prems : ∀ (f : FunctionSymbol) (σ : Subst) (i : Nat), i < f.arity → kFact ((MD.x i).subst σ) ∈ ((MD.fn f).subst σ).prems := by
  intro f σ i hi
  rw [Rule.subst_prems]
  apply Multiset.mem_map.2
  refine ⟨kFact (MD.x i), ?_, rfl⟩
  apply Multiset.mem_coe.2
  exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.2 hi))

theorem msr_oneArg_fixed : ∀ n {sym : FactSymbol} {t : Term}, msrFixedFact n ⟨sym,[t]⟩ ↔ msrFixed n t := by
  intros; simp [msrFixedFact]

theorem msr_protocol_fixed : ∀ n {r : Rule} {σ : Subst}, msrCert r → σ.valuation thy.sig → (∀ f ∈ (r.subst σ).prems, msrFixedFact n f) → ∀ f ∈ (r.subst σ).concs, msrFixedFact n f := by
  intro n r σ hc hσ hf f hfm
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.1 (show f ∈ r.concs.map (Fact.subst σ) from hfm)
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ht
  have hwu := hc.1 g (Multiset.mem_add.2 (Or.inr hg)) u hu
  have hpre : ∀ p ∈ r.prems, msrFWT p := by
    intro p hp q hq
    exact (msr_wf_sound _ _ (hc.1 p (Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl hp)))) q hq)).1
  have hs := msr_seen_fixed n hσ hpre hf
  apply msr_wf_inst_fixed n hσ.2 64 u hwu
  intro v hv
  rcases hc.2.2.1 g hg v (List.mem_flatMap.2 ⟨u,hu,hv⟩) with h|h|⟨p,hp,hv⟩
  · exact hs v (Or.inl h)
  · exact hs v (Or.inr (Or.inl h))
  · obtain ⟨q,hq,hv⟩ := List.mem_flatMap.1 hv
    refine msr_full_obs n hσ.2 64 q (hpre p hp q hq) ?_ ?_ v hv
    · exact hf (p.subst σ) (Multiset.mem_map_of_mem _ hp) _ (List.mem_map_of_mem hq)
    · intro key hk
      have h := hc.2.2.2 p hp q hq key hk
      exact msr_wf_inst_fixed n hσ.2 64 key h.1 (fun w hw => hs w (h.2 w hw))

theorem msr_md_fn_fixed : ∀ n (sym : FunctionSymbol) {σ : Subst}, sym ∈ thy.sig.symbols → σ.valuation thy.sig → (∀ f ∈ ((MD.fn sym).subst σ).prems, msrFixedFact n f) → ∀ f ∈ ((MD.fn sym).subst σ).concs, msrFixedFact n f := by
  intro n sym σ hs hσ hf f hm
  simp [MD.fn] at hm
  subst f
  have hlen : sym.arity = ((MD.args sym.arity).map (Term.subst σ)).length := by simp [MD.args]
  have hmap : ∀ t ∈ (MD.args sym.arity).map (Term.subst σ), ∃ i, i < sym.arity ∧ t = (MD.x i).subst σ := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hu
    exact ⟨i,List.mem_range.1 hi,rfl⟩
  have hw : msrWT (.app sym ((MD.args sym.arity).map (Term.subst σ))) := by
    apply msr_apply_free hs hlen
    intro t ht
    obtain ⟨i,hi,rfl⟩ := hmap t ht
    exact hσ.2 _
  apply (msr_oneArg_fixed n).2
  rw [Term.subst_app']
  apply msr_fixed_app n hw
  intro t ht
  obtain ⟨i,hi,rfl⟩ := hmap t ht
  exact (msr_oneArg_fixed n).1 (hf _ (msr_fn_prems sym σ i hi))

theorem msr_first_two : MSR1 thy.protocol ∧ MSR2 thy.protocol := by
  constructor
  · intro r hr f hf t ht
    rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨sym,hs,rfl⟩
    · obtain ⟨u,hu,ht⟩ := msr_arg_mem.1 ht
      exact (msr_wf_sound _ _ ((msr_cert_all r hr).1 f hf u hu)).2 t ht
    · simp [MD.out, Multiset.mem_add] at hf
      rcases hf with rfl|rfl <;> simp [Fact.subTerms, frFact, kFact, MD.x, Term.argSubTerms, Term.subTerms] at ht <;> subst t <;> rfl
    · simp [MD.inn, Multiset.mem_add] at hf
      rcases hf with rfl|rfl <;> simp [Fact.subTerms, frFact, kFact, MD.x, Term.argSubTerms, Term.subTerms] at ht <;> subst t <;> rfl
    · simp [MD.fresh, Multiset.mem_add] at hf
      rcases hf with rfl|rfl <;> simp [Fact.subTerms, frFact, kFact, MD.x, Term.argSubTerms, Term.subTerms] at ht <;> subst t <;> rfl
    · simp [MD.pub] at hf
      subst f
      simp [Fact.subTerms, kFact, MD.x, Term.argSubTerms, Term.subTerms] at ht
      subst t; rfl
    · simp [MD.fn, Multiset.mem_add] at hf
      rcases hf with ⟨u, hu, rfl⟩ | rfl
      · exact msr_fn_args_clean sym.arity t (msr_arg_mem.2 ⟨u, hu, by simpa [Fact.subTerms, kFact, Term.argSubTerms] using ht⟩)
      · simp [Fact.subTerms, kFact, Term.argSubTerms, Term.subTerms] at ht
        rcases ht with rfl|ht
        · rfl
        · exact msr_fn_args_clean sym.arity t ht
  · intro r hr t ht
    rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨sym,hs,rfl⟩
    · exact (msr_cert_all r hr).2.1 _ ht rfl
    all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,kFact,frFact] at ht

theorem msr_md_basic_fixed : ∀ n {r : Rule} {σ : Subst}, (r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub) → σ.valuation thy.sig → (∀ f ∈ (r.subst σ).prems, msrFixedFact n f) → ∀ f ∈ (r.subst σ).concs, msrFixedFact n f := by
  intro n r σ hr hσ hf f hm
  rcases hr with rfl|rfl|rfl|rfl
  · simp [MD.out] at hm
    subst f
    have hp := hf ((⟨⟨"Out", false, 1⟩,[MD.x 0]⟩ : Fact).subst σ) (by simp [MD.out])
    simpa [msrFixedFact, kFact] using hp
  · simp [MD.inn] at hm
    subst f
    have hp := hf ((kFact (MD.x 0)).subst σ) (by simp [MD.inn])
    simpa [msrFixedFact, kFact] using hp
  · simp [MD.fresh] at hm
    subst f
    have hp := hf ((frFact (MD.x 0 .fresh)).subst σ) (by simp [MD.fresh])
    simpa [msrFixedFact, frFact,kFact] using hp
  · simp [MD.pub] at hm
    subst f
    apply (msr_oneArg_fixed n).2
    exact msr_fixed_clean n (msr_no_name_pubtemp n hσ ⟨"x.0",.pub⟩ (Or.inl rfl))

abbrev exRun := Run thy.equations thy.sig thy.protocol
abbrev exPub (s : String) : Term := .const (.pub s)
abbrev exFresh (s : String) : Term := .const (.fresh s)
abbrev exP := msrPair
abbrev exB (s : String) (a b : Term) : Term := .app ⟨s,2⟩ [a,b]
abbrev exU (s : String) (a : Term) : Term := .app ⟨s,1⟩ [a]
abbrev exN (s : String) : Term := .app ⟨s,0⟩ []
abbrev exF (s : String) (p : Bool) (ts : List Term) : Fact := ⟨⟨s,p,ts.length⟩,ts⟩
abbrev exIn (t : Term) := exF "In" false [t]
abbrev exOut (t : Term) := exF "Out" false [t]
abbrev exM (n : String) (t : Term) : Var × Term := (⟨n,.msg⟩,t)
abbrev exA (n : String) (t : String) : Var × Term := (⟨n,.pub⟩,exPub t)
abbrev exR (n : String) (t : String) : Var × Term := (⟨n,.fresh⟩,exFresh t)
def exLin (p : List Fact) : List Fact := p.filter (fun f => !f.symbol.persistent)
def exMapped (σ : Subst) (p : List Fact) : List Fact := p.map (Fact.subst σ)
def exRest (S p : List Fact) : List Fact := S.diff (exLin p)
def exNext (S p c : List Fact) : List Fact := exRest S p ++ c

theorem ex_step_mod : (r : Rule) → (vals : List (Var × Term)) → {S p a c : List Fact} → {tr : List (List Fact)} → {ns : List Term} → exRun S tr ns → r ∈ thy.protocol → (Subst.ofList vals).valuation thy.sig → (⟨r.name, ↑p, ↑a, ↑c⟩ : Rule).EqE thy.equations thy.sig (r.subst (Subst.ofList vals)) → (exLin p).Subperm S → (∀ f ∈ p, f.symbol.persistent = true → f ∈ S) → (∀ f ∈ c, f.symbol.name ≠ "Fr") → (⟨r.name, ↑p, ↑a, ↑c⟩ : Rule).isGround → exRun (exNext S p c) (tr ++ [a]) ns := by
  intro r vals S p a c tr ns h hr hv he hl hp hc hg
  refine Run.step_modE r (Subst.ofList vals) ⟨r.name, ↑p, ↑a, ↑c⟩ (exRest S p) h hr hv he ?_ ?_ rfl ?_ ?_ hg
  · change (↑S : Multiset Fact) = lfacts ↑p + ↑(exRest S p)
    have hh : lfacts (↑p : Multiset Fact) = ↑(exLin p) := by simp [lfacts, exLin, Multiset.filter_coe]
    rw [hh, exRest, ← Multiset.coe_sub, Multiset.add_comm, Multiset.sub_add_cancel (Multiset.coe_le.mpr hl)]
  · simpa using hp
  · rfl
  · simpa using hc

theorem ex_step : (r : Rule) → (vals : List (Var × Term)) → {S p a c : List Fact} → {tr : List (List Fact)} → {ns : List Term} → exRun S tr ns → r ∈ thy.protocol → (Subst.ofList vals).valuation thy.sig → r.prems = ↑p → r.acts = ↑a → r.concs = ↑c → (exLin (exMapped (Subst.ofList vals) p)).Subperm S → (∀ f ∈ exMapped (Subst.ofList vals) p, f.symbol.persistent = true → f ∈ S) → (∀ f ∈ c, f.symbol.name ≠ "Fr") → exRun (exNext S (exMapped (Subst.ofList vals) p) (exMapped (Subst.ofList vals) c)) (tr ++ [exMapped (Subst.ofList vals) a]) ns := by
  intro r vals S p a c tr ns h hr hv hp ha hc hl hper hn
  have e : (⟨r.name, ↑(exMapped (Subst.ofList vals) p), ↑(exMapped (Subst.ofList vals) a), ↑(exMapped (Subst.ofList vals) c)⟩ : Rule) = r.subst (Subst.ofList vals) := by simp [Rule.subst, hp, ha, hc, exMapped]
  refine ex_step_mod r vals h hr hv (by rw [e]; exact Rule.EqE.refl _ _ _) hl hper ?_ ?_
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact hn g hg
  · rw [e]; exact Rule.ground_subst hv.1 r

def exW : Nat → Term → Bool
| 0, _ => false
| _+1, .const _ => true
| _+1, .var _ => false
| k+1, .app f ts => decide (f ∈ msrSymbols) && (f.arity == ts.length) && ts.all (fun t => (t.sort ≼ .msg) && exW k t)
def exV (l : List (Var × Term)) : Bool := l.all (fun (v,t) => (t.sort ≼ v.sort) && exW 64 t)

theorem ex_w_sound : ∀ n t, exW n t = true → t.isGround = true ∧ t.wellSorted thy.sig := by
  intro n
  induction n with
  | zero => simp [exW]
  | succ n ih =>
    intro t h
    cases t with
    | const c => simp
    | var v => simp [exW] at h
    | app f ts =>
      simp only [exW, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨hf,hlen⟩,ha⟩ := h
      have hh : ∀ t ∈ ts, (t.sort ≼ .msg) = true ∧ exW n t = true := by
        intro t ht
        simpa using ha t ht
      rw [Term.wellSorted_app]
      exact ⟨by simpa using fun t ht => (ih t (hh t ht).2).1, (msr_mem_sig f).mpr hf, hlen, fun t ht => ⟨(hh t ht).1, (ih t (hh t ht).2).2⟩⟩

theorem ex_v_sound : ∀ l, exV l = true → (Subst.ofList l).valuation thy.sig := by
  intro l h
  apply Subst.valuation_ofList
  intro p hp
  have hh := List.all_eq_true.mp h p hp
  rcases p with ⟨v,t⟩
  change ((t.sort ≼ v.sort) && exW 64 t) = true at hh
  simp only [Bool.and_eq_true] at hh
  exact ⟨(ex_w_sound _ _ hh.2).1, (ex_w_sound _ _ hh.2).2, hh.1⟩

abbrev exCA := exPub "ca"
abbrev exIssuer := exPub "issuer"
abbrev exTerminal := exPub "terminal"
abbrev exPan := exFresh "pan"
abbrev exExp := exFresh "date"
abbrev exMk := exFresh "mk"
abbrev exDC := exFresh "dc"
abbrev exDT := exFresh "dt"
abbrev exRnd := exFresh "r"
abbrev exUn := exFresh "un"
abbrev exDr := exFresh "dr"
abbrev exAtc := exFresh "atc"
abbrev exChan := exFresh "chan"
abbrev exAmt := exPub "amount"
abbrev exCvm := exPub "NoCVM"
abbrev exAip := exP (exPub "NoLocalAuth") (exPub "NoCopyIAD")
abbrev exG := exN "g"
abbrev exPow := exB "exp"
abbrev exQt := exPow exG exDT
abbrev exQc := exPow exG exDC
abbrev exBlind := exPow (exPow exG exRnd) exDC
abbrev exDhCard := exPow (exPow exQt exRnd) exDC
abbrev exDhTerm := exPow exBlind exDT
abbrev exSkc := exU "KDF_SKc" exDhCard
abbrev exSki := exU "KDF_SKi" exDhCard
abbrev exSkcT := exU "KDF_SKc" exDhTerm
abbrev exSkiT := exU "KDF_SKi" exDhTerm
abbrev exGpo := exP (exPub "GET_PROCESSING_OPTIONS") exQt
abbrev exGpoResp (k : Term) := exP exAip (exP (exPub "AFL") (exP exBlind (exB "senc" (exP (exPub "CMC") exRnd) k)))
abbrev exRrp := exP (exPub "EXCHANGE_RELAY_RESISTANCE_DATA") exUn
abbrev exTiming := exP exDr (exPub "Timing_Data")
abbrev exRead := exP (exPub "READ_RECORD") (exPub "AFL")
abbrev exPkI := exU "pk" (exFresh "ski")
abbrev exCertIData := exP (exPub "02") (exP exIssuer (exP exPkI exCA))
abbrev exSigI := exB "sign" exCertIData (exFresh "skca")
abbrev exCertI := exP exCertIData exSigI
abbrev exHash := exU "h" (exP exPan (exP exExp exAip))
abbrev exCertCData := exP (exPub "14") (exP exHash exQc)
abbrev exSigC := exB "sign" exCertCData (exFresh "ski")
abbrev exRecords := exP (exB "senc" (exP exPan (exP exExp (exP exCertCData exSigC))) exSkc) (exP exCA exCertI)
abbrev exDat := exP exAmt (exP (exPub "Switzerland") (exP (exPub "TVR") (exP (exPub "CHF") (exP (exPub "YYMMDD") (exP (exPub "Purchase") (exP exUn (exP exCvm exCvm)))))))
abbrev exCID := exPub "ARQC"
abbrev exReqAC := exP (exPub "GENERATE_AC") (exP exCID exDat)
abbrev exIad := exPub "IAD"
abbrev exZeros := exPub "0000"
abbrev exAc := exB "MAC" (exB "f" exMk exAtc) (exP exDat (exP exAip (exP exAtc exZeros)))
abbrev exIadMac := exB "MAC" exSki (exP exZeros (exP exDat (exP exUn (exP exDr (exP exCID (exP exAtc (exP exCvm (exP exIad exHash))))))))
abbrev exRespAC := exP exCID (exP exAtc (exP exCvm (exP exAc (exP exIad (exB "MAC" exSki (exP exZeros (exP exAc exIadMac)))))))
abbrev exTxn := exP exPan (exP exAip (exP exCvm (exP exDat (exP exAtc (exP exAc (exP exIad (exPub "C8")))))))
abbrev exArpc := exB "MAC_arpc" (exB "f" exMk exAtc) (exB "xor" exAc (exU "p8" (exPub "ARC")))
abbrev exMsg1 := exP exTxn (exPub "Null")
abbrev exMsg2 := exP (exPub "ARC") exArpc

theorem ex_relay : ∀ {S tr ns t u}, exRun S tr ns → exOut t ∈ S → exV [exM "x.0" t] = true → u.isGround = true → msrE t u → exRun ((S.diff [exOut t]) ++ [kFact t, exIn u]) (tr ++ [[], [kFact t]]) ns := by
  intro S tr ns t u h hm hv hg he
  have h1 := ex_step MD.out [exM "x.0" t] (p := [exOut (MD.x 0)]) (a := []) (c := [kFact (MD.x 0)]) h (Theory.md_mem_allRules (MD.out_mem _)) (ex_v_sound _ hv) rfl rfl rfl (by
    change [exOut t].Subperm S
    rw [← Multiset.coe_le, Multiset.coe_singleton, Multiset.singleton_le]
    exact Multiset.mem_coe.mpr hm) (by simp [exMapped, exOut, exF]) (by simp [kFact])
  change exRun (S.diff [exOut t] ++ [kFact t]) (tr ++ [[]]) ns at h1
  have h2 := ex_step_mod MD.inn [exM "x.0" t] (p := [kFact t]) (a := [kFact t]) (c := [exIn u]) h1 (Theory.md_mem_allRules (MD.inn_mem _)) (ex_v_sound _ hv) (by
    refine ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, ?_⟩
    apply FactMultiset.EqE.of_forall2 (B := [exIn t])
    exact .cons ⟨rfl, .cons he.symm .nil⟩ .nil) (by simp [exLin, kFact]) (by simp) (by simp) (by
    have ht := (ex_v_sound _ hv).1 ⟨"x.0", .msg⟩
    change t.isGround = true at ht
    simp [Rule.isGround, FactMultiset.isGround, Fact.isGround, exIn, exF, kFact, ht, hg, Multiset.mem_add])
  change exRun ((S.diff [exOut t] ++ [kFact t]) ++ [exIn u]) ((tr ++ [[]]) ++ [[kFact t]]) ns at h2
  simpa only [List.append_assoc, List.singleton_append] using h2

theorem ex_init : ∃ S tr ns, exRun S tr ns ∧ S = [exF "Value" true [exAmt,exPub "Low"], exF "LtkCA" true [exCA,exFresh "skca"], exF "CertCA" true [exCA, exP (exP (exPub "01") (exP exCA (exP (exU "pk" (exFresh "skca")) exCA))) (exB "sign" (exP (exPub "01") (exP exCA (exP (exU "pk" (exFresh "skca")) exCA))) (exFresh "skca"))], exOut (exU "pk" (exFresh "skca")), exF "LtkIssuer" true [exIssuer,exFresh "ski"], exF "CertIssuer" true [exIssuer,exCertI], exF "IssuingCA" true [exIssuer,exCA], exOut exPkI] := by
  have h0 : exRun [] [] [] := .nil
  have h1 := ex_step rule_Generate_Amount_Low [exA "amount" "amount"] h0 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h2 := Run.freshValue "skca" h1 (by decide)
  have h3 := ex_step rule_Create_CA [exR "privkCA" "skca",exA "CA" "ca"] h2 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h4 := Run.freshValue "ski" h3 (by decide)
  have h5 := ex_step rule_Create_Issuer [exR "privkIssuer" "ski",exA "Issuer" "issuer",exR "privkCA" "skca",exA "CA" "ca"] h4 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  exact ⟨_,_,_,h5,rfl⟩

abbrev exE := msrE
abbrev exFE := Fact.EqE thy.equations thy.sig
abbrev exEE := FactMultiset.EqE thy.equations thy.sig
abbrev exGpoEqn : Equation := ⟨exPow (exPow (MD.x 1) (MD.x 2)) (MD.x 3), exPow (MD.x 1) (exB "mult" (MD.x 2) (MD.x 3))⟩
abbrev exMulEqn : Equation := ⟨exB "mult" (MD.x 1) (MD.x 2), exB "mult" (MD.x 2) (MD.x 1)⟩
abbrev exBaseCert := (let u := exP (exPub "01") (exP exCA (exP (exU "pk" (exFresh "skca")) exCA)); exP u (exB "sign" u (exFresh "skca")))
abbrev exBaseS : List Fact := [exF "Value" true [exAmt,exPub "Low"], exF "LtkCA" true [exCA,exFresh "skca"], exF "CertCA" true [exCA,exBaseCert], exOut (exU "pk" (exFresh "skca")), exF "LtkIssuer" true [exIssuer,exFresh "ski"], exF "CertIssuer" true [exIssuer,exCertI], exF "IssuingCA" true [exIssuer,exCA], exOut exPkI]
abbrev exOnce (x : Term) := exF "Once" false [x]
abbrev exRole (x : Term) (r : String) := exF "Role" false [x,exPub r]
def exBaseT : List (List Fact) := [[exOnce (exP exAmt (exPub "Amount"))],[],[exF "Wellformedness" false [],exOnce exCA,exRole exCA "CA"],[],[exOnce exIssuer,exRole exIssuer "Issuer"]]
abbrev exBaseN : List Term := [exFresh "ski", exFresh "skca"]

theorem ex_base : exRun exBaseS exBaseT exBaseN := by
  have h0 : exRun [] [] [] := .nil
  have h1 := ex_step rule_Generate_Amount_Low [exA "amount" "amount"] h0 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h2 := Run.freshValue "skca" h1 (by decide)
  have h3 := ex_step rule_Create_CA [exR "privkCA" "skca",exA "CA" "ca"] h2 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h4 := Run.freshValue "ski" h3 (by decide)
  exact ex_step rule_Create_Issuer [exR "privkIssuer" "ski",exA "Issuer" "issuer",exR "privkCA" "skca",exA "CA" "ca"] h4 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)

abbrev exZero : List Bool → Bool := fun _ => false
def exPairVal (x y : List Bool → Bool) : List Bool → Bool
| [] => false
| false :: p => x p
| true :: p => y p
def exFn (f : FunctionSymbol) (xs : List (List Bool → Bool)) : List Bool → Bool :=
  match f.name, xs with
  | "pair", [x,y] => exPairVal x y
  | "fst", [x] => fun p => x (false :: p)
  | "snd", [x] => fun p => x (true :: p)
  | "xor", [x,y] | "mult", [x,y] => fun p => Bool.xor (x p) (y p)
  | "inv", [x] => x
  | "aenc", [x,_] | "adec", [x,_] | "senc", [x,_] | "sdec", [x,_] | "exp", [x,_] => x
  | _, _ => exZero
def exModel (c : Const) : Model := ⟨List Bool → Bool, fun d _ => decide (d = c), exFn⟩
def exProbe (c : Const) (p : List Bool) (t : Term) : Bool := (exModel c).eval (fun _ => exZero) t p

theorem ex_pow_swap : ∀ {x a b}, msrWT x → msrWT a → msrWT b → exE (exPow (exPow x a) b) (exPow (exPow x b) a) := by
  intro x a b hx ha hb
  have hex (a b : Term) (ha : msrWT a) (hb : msrWT b) : exE (exPow (exPow x a) b) (exPow x (exB "mult" a b)) := by
    exact EqE.ax exGpoEqn (Subst.ofList [exM "x.1" x,exM "x.2" a,exM "x.3" b]) (by simp [thy, MD.x]; decide) (by simp [Equation.wellSorted, Term.wellSorted, thy, MD.x]) (Subst.wellSorted_ofList _ (by simpa using And.intro ⟨hx.1,hx.2⟩ (And.intro ⟨ha.1,ha.2⟩ ⟨hb.1,hb.2⟩)))
  have hm : exE (exB "mult" a b) (exB "mult" b a) := by
    exact EqE.ax exMulEqn (Subst.ofList [exM "x.1" a,exM "x.2" b]) (by simp [thy, MD.x]; decide) (by simp [Equation.wellSorted, Term.wellSorted, thy, MD.x]) (Subst.wellSorted_ofList _ (by simpa using And.intro ⟨ha.1,ha.2⟩ ⟨hb.1,hb.2⟩))
  have H {y z} (hy : msrWT y) (hz : msrWT z) : (exPow x (exB "mult" y z)).wellSorted thy.sig := by
    have hxs := hx.1; have hys := hy.1; have hzs := hz.1
    simp [Term.wellSorted, thy, hx.2, hy.2, hz.2] at hxs hys hzs ⊢
    exact ⟨hxs, hys, hzs⟩
  exact (hex a b ha hb).trans ((EqE.app ⟨"exp",2⟩ (.cons (.refl x) (.cons hm .nil)) (H ha hb) (H hb ha)).trans (hex b a hb ha).symm)

theorem ex_dh : exE exDhCard exDhTerm := by
  have h1 : exE (exPow (exPow exG exDT) exRnd) (exPow (exPow exG exRnd) exDT) := ex_pow_swap ⟨(ex_w_sound 64 _ rfl).2,rfl⟩ ⟨by simp,rfl⟩ ⟨by simp,rfl⟩
  refine (EqE.app ⟨"exp",2⟩ (.cons h1 (.cons (.refl exDC) .nil)) (ex_w_sound 64 _ rfl).2 (ex_w_sound 64 _ rfl).2).trans ?_
  exact ex_pow_swap ⟨(ex_w_sound 64 _ rfl).2,rfl⟩ ⟨by simp,rfl⟩ ⟨by simp,rfl⟩

theorem ex_send_pub_pair : ∀ {S tr ns} (a b : String), exRun S tr ns → exRun (S ++ [kFact (exPub a), kFact (exPub b), kFact (exP (exPub a) (exPub b)), exIn (exP (exPub a) (exPub b))]) (tr ++ [[],[],[],[kFact (exP (exPub a) (exPub b))]]) ns := by
  intro S tr ns a b h
  have h1 := ex_step MD.pub [exA "x.0" a] (p := []) (a := []) (c := [kFact (MD.x 0 .pub)]) h (Theory.md_mem_allRules (MD.pub_mem _)) (ex_v_sound _ rfl) rfl rfl rfl (by simp [exLin,exMapped]) (by simp [exMapped]) (by simp [kFact])
  change exRun (S ++ [kFact (exPub a)]) (tr ++ [[]]) ns at h1
  have h2 := ex_step MD.pub [exA "x.0" b] (p := []) (a := []) (c := [kFact (MD.x 0 .pub)]) h1 (Theory.md_mem_allRules (MD.pub_mem _)) (ex_v_sound _ rfl) rfl rfl rfl (by simp [exLin,exMapped]) (by simp [exMapped]) (by simp [kFact])
  change exRun ((S ++ [kFact (exPub a)]) ++ [kFact (exPub b)]) ((tr ++ [[]]) ++ [[]]) ns at h2
  have h3 := ex_step (MD.fn ⟨"pair",2⟩) [exM "x.0" (exPub a), exM "x.1" (exPub b)] (p := [kFact (MD.x 0), kFact (MD.x 1)]) (a := []) (c := [kFact (exP (MD.x 0) (MD.x 1))]) h2 (Theory.md_mem_allRules (MD.fn_mem (by simp [thy]))) (ex_v_sound _ rfl) rfl rfl rfl (by change [].Subperm _; simp) (by change ∀ f ∈ [kFact (exPub a),kFact (exPub b)], _; simp) (by simp [kFact])
  change exRun (((S ++ [kFact (exPub a)]) ++ [kFact (exPub b)]) ++ [kFact (exP (exPub a) (exPub b))]) (((tr ++ [[]]) ++ [[]]) ++ [[]]) ns at h3
  have h4 := ex_step MD.inn [exM "x.0" (exP (exPub a) (exPub b))] (p := [kFact (MD.x 0)]) (a := [kFact (MD.x 0)]) (c := [exIn (MD.x 0)]) h3 (Theory.md_mem_allRules (MD.inn_mem _)) (ex_v_sound _ rfl) rfl rfl rfl (by change [].Subperm _; simp) (by change ∀ f ∈ [kFact (exP (exPub a) (exPub b))], _; simp) (by simp)
  change exRun ((((S ++ [kFact (exPub a)]) ++ [kFact (exPub b)]) ++ [kFact (exP (exPub a) (exPub b))]) ++ [exIn (exP (exPub a) (exPub b))]) ((((tr ++ [[]]) ++ [[]]) ++ [[]]) ++ [[kFact (exP (exPub a) (exPub b))]]) ns at h4
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h4

abbrev exTS (s : String) (a : List Term) : Fact := exF s false (exTerminal :: a)
abbrev exCS (s : String) (a : List Term) : Fact := exF s false (exPan :: a)
abbrev exOneC := exF "OneCard" false []
abbrev exOneT := exF "OneTerminal" false []
abbrev exCTail : List Fact := [exF "AIP" true [exPan,exAip],exF "AID" true [exPan,exPub "C8"],exF "Shk" true [exPan,exMk],exF "IssuingIssuer" true [exPan,exIssuer],exF "Set_PIN" false [exPan,exPub "OnlinePIN",exCA,exIssuer],exOut exQc,exF "ECCPrivKeyCard" true [exPan,exDC],exF "Protected_Records" true [exPan,exP exPan (exP exExp (exP exCertCData exSigC))],exF "Unprotected_Records" true [exPan,exP exCA exCertI],exF "SDA_Hash" true [exPan,exHash],exF "ATC" true [exAtc],exOut exAtc]
def exPrepS : List Fact := exBaseS ++ [kFact (exPub "NoLocalAuth"),kFact (exPub "NoCopyIAD"),kFact exAip] ++ exCTail ++ [exTS "Terminal_Sent_GPO_C8" [exDT],exTS "Terminal_May_Compromise" [exDT],kFact exGpo,exIn exGpo,frFact exRnd]
def exPrepT : List (List Fact) := exBaseT ++ [[],[],[],[kFact exAip],[],[],[],[exRole exPan "Card",exF "SecretPAN" false [exPan],exF "SecretMK" false [exMk],exF "Honest" false [exCA],exF "Honest" false [exIssuer],exF "Honest" false [exPan]],[],[exF "SecretECCPrivkCard" false [exDC],exF "Honest" false [exCA],exF "Honest" false [exIssuer],exF "Honest" false [exPan]],[],[],[],[exOneT,exRole exTerminal "Terminal"],[],[kFact exGpo],[]]
abbrev exPrepN := [exRnd,exDT,exAtc,exDC,exMk,exExp,exPan] ++ exBaseN

theorem ex_model_sound : ∀ c, (exModel c).Satisfies thy.equations := by
  intro c e he ρ
  change Var → List Bool → Bool at ρ
  let a := ρ ⟨"x.1",.msg⟩
  let b := ρ ⟨"x.2",.msg⟩
  let d := ρ ⟨"x.3",.msg⟩
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> funext p <;> try rfl
  all_goals first | (change Bool.xor (a p) (b p) = _; exact Bool.xor_comm _ _) | (change Bool.xor (Bool.xor (a p) (b p)) (d p) = _; exact Bool.xor_assoc _ _ _) | (change Bool.xor (a p) false = a p; simp) | (change Bool.xor (a p) (a p) = false; simp)

theorem ex_prepare : exRun exPrepS exPrepT exPrepN := by
  have h1 := ex_send_pub_pair "NoLocalAuth" "NoCopyIAD" ex_base
  have h2 := Run.freshValue "pan" h1 (by decide)
  have h3 := Run.freshValue "date" h2 (by decide)
  have h4 := Run.freshValue "mk" h3 (by decide)
  have h5 := ex_step rule_Create_Card_C8 [exR "PAN" "pan",exR "expDate" "date",exR "MK" "mk",exA "Issuer" "issuer",exR "privkIssuer" "ski",exM "certIssuer" exCertI,exA "CA" "ca",exM "Data1" (exPub "NoLocalAuth"),exM "Data2" (exPub "NoCopyIAD")] h4 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h6 := Run.freshValue "dc" h5 (by decide)
  have h7 := ex_step rule_Set_Records_C8 [exR "PAN" "pan",exR "expDate" "date",exA "CA" "ca",exM "certIssuer" exCertI,exM "AIP" exAip,exA "Issuer" "issuer",exR "privkIssuer" "ski",exR "dC" "dc"] h6 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h8 := Run.freshValue "atc" h7 (by decide)
  have h9 := ex_step rule_Generate_ATC [exR "ATC" "atc"] h8 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h10 := Run.freshValue "dt" h9 (by decide)
  have h11 := ex_step rule_Terminal_Sends_GPO_C8 [exR "dT" "dt",exA "Terminal" "terminal"] h10 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h12 := ex_relay (t := exGpo) (u := exGpo) h11 (by decide) rfl rfl (.refl _)
  exact Run.freshValue "r" h12 (by decide)

abbrev exHon (t : Term) := exF "Honest" false [t]
abbrev exCOnce := exOnce (exP exPan (exP exAtc (exPub "Card")))
abbrev exIOnce := exOnce (exP exPan (exP exAtc (exPub "Issuer")))
abbrev exSess := [exAip, exBlind, exDT, exRnd, exSkc, exSki]
abbrev exCardSess := [exAtc,exSkc,exSki]
abbrev exPhaseS0 := exBaseS ++ [kFact (exPub "NoLocalAuth"),kFact (exPub "NoCopyIAD"),kFact exAip] ++ exCTail ++ [exTS "Terminal_May_Compromise" [exDT],kFact exGpo,kFact (exGpoResp exSkc)]
def exPhaseS : List Fact := exPhaseS0 ++ [kFact exRrp,kFact exTiming,kFact exRead,exCS "Card_Ready_For_Cryptogram_C8" (exCardSess ++ [exUn,exDr]),kFact exRecords,exTS "Terminal_Ready_For_Cryptogram_C8" [exPan,exIssuer,exCA,exAip,exPkI,exUn,exSkc,exSki,exExp,exDr]]
def exPhaseT : List (List Fact) := exPrepT ++ [[exOneC,exCOnce],[],[kFact (exGpoResp exSkc)],[],[],[exF "FastPhaseStarts" false [exUn]],[],[kFact exRrp],[],[exF "FastPhaseAction" false [exPan]],[],[kFact exTiming],[exF "FastPhaseEnds" false [exDr]],[],[kFact exRead],[],[],[kFact exRecords],[]]
abbrev exPhaseN := [exDr,exUn] ++ exPrepN

theorem ex_probe_eq : ∀ c p {t u : Term}, exE t u → exProbe c p t = exProbe c p u := by
  intro c p t u h
  exact congrFun (Model.eval_sound (ex_model_sound c) (fun _ => exZero) h) p

theorem ex_keyc : exE exSkc exSkcT := by
  exact EqE.app ⟨"KDF_SKc",1⟩ (.cons ex_dh .nil) (ex_w_sound 64 _ rfl).2 (ex_w_sound 64 _ rfl).2

theorem ex_keyi : exE exSki exSkiT := by
  exact EqE.app ⟨"KDF_SKi",1⟩ (.cons ex_dh .nil) (ex_w_sound 64 _ rfl).2 (ex_w_sound 64 _ rfl).2

theorem ex_gpo_resp_eq : exE (exGpoResp exSkc) (exGpoResp exSkcT) := by
  change exE (exP exAip (exP (exPub "AFL") (exP exBlind (exB "senc" (exP (exPub "CMC") exRnd) exSkc)))) _
  refine EqE.app ⟨"pair",2⟩ (.cons (.refl _) (.cons ?_ .nil)) (ex_w_sound 64 _ rfl).2 (ex_w_sound 64 _ rfl).2
  refine EqE.app ⟨"pair",2⟩ (.cons (.refl _) (.cons ?_ .nil)) (ex_w_sound 64 _ rfl).2 (ex_w_sound 64 _ rfl).2
  refine EqE.app ⟨"pair",2⟩ (.cons (.refl _) (.cons ?_ .nil)) (ex_w_sound 64 _ rfl).2 (ex_w_sound 64 _ rfl).2
  exact EqE.app ⟨"senc",2⟩ (.cons (.refl _) (.cons ex_keyc .nil)) (ex_w_sound 64 _ rfl).2 (ex_w_sound 64 _ rfl).2

def exGpoS := exPhaseS0 ++ [exCS "Card_Responded_To_GPO_C8" exCardSess,exTS "Terminal_Received_GPO_Resonondse_C8" exSess]
def exGpoT := exPrepT ++ [[exOneC,exCOnce],[],[kFact (exGpoResp exSkc)],[]]
def exTimedS := exPhaseS0 ++ [kFact exRrp,kFact exTiming,exCS "Card_Responded_To_ERRD_C8" (exCardSess ++ [exUn,exDr]),exOut exRead,exTS "Terminal_Sent_ReadRecord_C8" (exSess ++ [exUn,exDr])]
def exTimedT := exGpoT ++ [[],[exF "FastPhaseStarts" false [exUn]],[],[kFact exRrp],[],[exF "FastPhaseAction" false [exPan]],[],[kFact exTiming],[exF "FastPhaseEnds" false [exDr]]]
abbrev exTV := [exA "Terminal" "terminal",exM "AIP" exAip,exM "blindedQC" exBlind,exM "dT" exDT,exM "r" exRnd,exM "SKc" exSkc,exM "SKi" exSki]
abbrev exCV := [exR "PAN" "pan",exM "ATC" exAtc,exM "SKc" exSkc,exM "SKi" exSki,exM "TRRE" exUn]
abbrev exParties := [exA "Terminal" "terminal",exA "Issuer" "issuer",exA "CA" "ca",exR "PAN" "pan"]
abbrev exDetails := [exM "TVR" (exPub "TVR"),exM "country" (exPub "Switzerland"),exM "date" (exPub "YYMMDD"),exM "type" (exPub "Purchase"),exM "CVMR" exCvm,exM "TRMD" exCvm]
abbrev exAuthVars := [exM "AIP_Data1" (exPub "NoLocalAuth"),exM "AIP_Data2" (exPub "NoCopyIAD"),exM "AIP" exAip,exM "pubkIssuer" exPkI,exM "UN" exUn,exM "SKc" exSkc,exM "SKi" exSki,exM "expDate" exExp,exM "DRRE" exDr,exM "CVM" exCvm,exM "CVM2" exCvm,exM "CID" exCID,exM "acType" exCID,exA "amount" "amount",exM "value" (exPub "Low")]
abbrev exSel := exP exCID exCvm
abbrev exRunning (a b : Term) (r s : String) := exF "Running" false [a,b,exP (exPub r) (exP (exPub s) exTxn)]
abbrev exCommit (a b : Term) (r s : String) := exF "Commit" false [a,b,exP (exPub r) (exP (exPub s) exTxn)]
abbrev exRoleHon := [exHon exCA,exHon exIssuer,exHon exTerminal,exHon exPan]
abbrev exSupported := exF "SupportedCVM" false [exPan,exCvm]
abbrev exCompCvm := exF "CompatibleCVM" false [exCvm,exCvm]
abbrev exValid := exF "ValidCVM" false [exCvm]
abbrev exNeq (a b : Term) := exF "NEq" false [a,b]
def exACTr : List (List Fact) := [[],[],[],[kFact exSel],[exValid],[],[kFact exReqAC],[exSupported,exRunning exPan (exPub "Terminal") "Card" "Terminal",exRunning exPan exIssuer "Card" "Issuer"],[],[kFact exRespAC],[],[exCompCvm,exRunning exTerminal exIssuer "Terminal" "Issuer"],[],[],[],[exIOnce,exNeq (msrSnd exAip) (exPub "CopyIAD")],[exNeq exCvm (exPub "OnlinePIN"),exRunning exIssuer exTerminal "Issuer" "Terminal"],[exCommit exIssuer exPan "Card" "Issuer",exCommit exIssuer exTerminal "Terminal" "Issuer"] ++ exRoleHon,[],[exF "TerminalAccepts" false [exTxn],exF "CheckRelayResistance" false [exPan,exUn,exDr],exCommit (exPub "Terminal") exPan "Card" "Terminal",exCommit exTerminal exIssuer "Issuer" "Terminal"] ++ exRoleHon]
def exTrace := exPhaseT ++ exACTr

def exGpoS' := exPhaseS0.dropLast ++ [exCS "Card_Responded_To_GPO_C8" exCardSess,kFact (exGpoResp exSkc),exTS "Terminal_Received_GPO_Resonondse_C8" exSess]
def exTimedS' := exPhaseS0 ++ [kFact exRrp,exCS "Card_Responded_To_ERRD_C8" (exCardSess ++ [exUn,exDr]),kFact exTiming,exOut exRead,exTS "Terminal_Sent_ReadRecord_C8" (exSess ++ [exUn,exDr])]
def exAt (s : String) (tr : List (List Fact)) : List (Fact × Nat) := tr.zipIdx.flatMap (fun (a,i) => (a.filter (fun g => g.symbol.name == s)).map (fun g => (g,i)))
def exProbes : List (Const × List Bool) := [(.pub "amount",[false]),(.pub "ca",[]),(.pub "issuer",[]),(.fresh "pan",[false]),(.pub "Card",[true,true]),(.pub "CA",[]),(.pub "Issuer",[]),(.pub "Terminal",[]),(.pub "Card",[]),(.pub "NoCopyIAD",[]),(.pub "NoCVM",[])]
def exKey (t : Term) : List Bool := exProbes.map (fun (c,p) => exProbe c p t)

theorem ex_to_gpo : exRun exGpoS' exGpoT exPrepN := by
  have h1 := ex_step rule_Card_Responds_To_GPO_C8 [exM "QT" exQt,exR "PAN" "pan",exM "AIP" exAip,exM "ATC" exAtc,exR "r" "r",exM "dC" exDC] ex_prepare (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h2 := ex_relay (t := exGpoResp exSkc) (u := exGpoResp exSkcT) h1 (by decide) rfl rfl ex_gpo_resp_eq
  let rv := [exM "AIP" exAip,exM "blindedQC" exBlind,exM "r" exRnd,exM "dT" exDT,exA "Terminal" "terminal"]
  have h3 := ex_step_mod rule_Terminal_Receives_GPO_Respondse_C8 rv (p := [exIn (exGpoResp exSkcT),exTS "Terminal_Sent_GPO_C8" [exDT]]) (a := []) (c := [exTS "Terminal_Received_GPO_Resonondse_C8" exSess]) h2 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) (by
    refine ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, ?_⟩
    apply FactMultiset.EqE.of_forall2 (B := [exTS "Terminal_Received_GPO_Resonondse_C8" [exAip,exBlind,exDT,exRnd,exSkcT,exSkiT]])
    exact .cons ⟨rfl,.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons ex_keyc (.cons ex_keyi .nil))))))⟩ .nil) (by decide) (by decide) (by decide) (by decide)
  exact h3

theorem ex_key_eq : ∀ {t u}, exE t u → exKey t = exKey u := by
  intro t u h
  unfold exKey
  apply List.map_congr_left
  rintro ⟨c,p⟩ _
  exact ex_probe_eq c p h

theorem ex_at_mem : ∀ {tr : List (List Fact)} {i : Nat} {as : List Fact} {g : Fact}, tr[i]? = some as → g ∈ as → (g,i) ∈ exAt g.symbol.name tr := by
  intro tr i as g h hg
  obtain ⟨hi,rfl⟩ := (List.getElem?_eq_some_iff.mp h)
  apply List.mem_flatMap.mpr
  refine ⟨(tr[i],i), ?_, List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨hg,by simp⟩,rfl⟩⟩
  apply List.mem_iff_getElem.mpr
  refine ⟨i, by simpa using hi, ?_⟩
  simp

theorem ex_to_timing : exRun exTimedS' exTimedT exPhaseN := by
  have h4 := Run.freshValue "un" ex_to_gpo (by decide)
  have h5 := ex_step rule_Terminal_Sends_RRP_C8 (exTV ++ [exR "UN" "un"]) h4 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h6 := ex_relay (t := exRrp) (u := exRrp) h5 (by decide) rfl rfl (.refl _)
  have h7 := Run.freshValue "dr" h6 (by decide)
  have h8 := ex_step rule_Card_Responds_To_RRP_C8 (exCV ++ [exR "DRRE" "dr"]) h7 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h9 := ex_relay (t := exTiming) (u := exTiming) h8 (by decide) rfl rfl (.refl _)
  have h10 := ex_step rule_Terminal_Sends_ReadRecord_C8 (exTV ++ [exM "UN" exUn,exM "DRRE" exDr]) h9 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  exact h10

theorem ex_phase : exRun exPhaseS exPhaseT exPhaseN := by
  have h11 := ex_relay (t := exRead) (u := exRead) ex_to_timing (by decide) rfl rfl (.refl _)
  have h12 := ex_step rule_Card_Responds_To_ReadRecord_C8 (exCV ++ [exM "DRRE" exDr,exM "AIP" exAip,exM "protectedRecords" (exP exPan (exP exExp (exP exCertCData exSigC))),exM "unprotectedRecords" (exP exCA exCertI)]) h11 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h13 := ex_relay (t := exRecords) (u := exRecords) h12 (by decide) rfl rfl (.refl _)
  have h14 := ex_step rule_Terminal_Receives_Records_NoLocalAuth_C8 (exTV ++ [exM "UN" exUn,exM "DRRE" exDr,exM "AIP_Data2" (exPub "NoCopyIAD"),exR "PAN" "pan",exM "expDate" exExp,exM "SDA_Hash" exHash,exM "QC" exQc,exM "sign4" exSigC,exA "CA" "ca",exA "Issuer" "issuer",exM "pubkIssuer" exPkI,exM "sign2" exSigI,exM "pubkCA" (exU "pk" (exFresh "skca")),exM "sign1" (exB "sign" (exP (exPub "01") (exP exCA (exP (exU "pk" (exFresh "skca")) exCA))) (exFresh "skca"))]) h13 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  exact h14

abbrev exTGen := exTS "Terminal_Sent_GenerateAC_C8" [exPan,exIssuer,exCA,exDat,exAip,exPkI,exCID,exCvm,exSkc,exSki,exExp,exDr]
def exAfterCardS := exPhaseS0 ++ [kFact exRrp,kFact exTiming,kFact exRead,kFact exRecords,kFact exCID,kFact exCvm,kFact exSel,exTGen,kFact exReqAC,kFact exRespAC,exIn exRespAC]
def exAfterCardT := exPhaseT ++ exACTr.take 10
abbrev exPayVars := exParties ++ exAuthVars ++ [exM "ATC" exAtc,exM "AC" exAc,exM "IAD" exIad,exM "IAD_terminal" exIad,exM "AID" (exPub "C8"),exM "X" exDat,exM "transaction" exTxn,exR "channelID" "chan",exM "channelID" exChan,exM "encPIN" (exPub "Null"),exM "ARPC" exArpc]
abbrev exNetVars (s r ch m : Term) := [exM "S" s,exM "R" r,exM "channelID" ch,exM "msg" m]
abbrev exTxChan := exP exChan (exPub "1")
abbrev exRxChan := exP exChan (exPub "2")
abbrev exTSent := exTS "Terminal_Sent_Transaction_to_Issuer_C8" [exIssuer,exCA,exDat,exAip,exPkI,exCvm,exCID,exTxn,exChan,exPub "Low",exDr]
abbrev exIssuerChecked := exF "Issuer_Checked_AC" false [exIssuer,exTerminal,exTxn,exPub "Null",exChan,exArpc]
def exAfterSendS := exAfterCardS.filter (fun f => f.symbol.name != "Terminal_Sent_GenerateAC_C8" && f.symbol.name != "In") ++ [exTSent,exF "Recv" false [exTerminal,exIssuer,exTxChan,exMsg1]]
def exAfterSendT := exPhaseT ++ exACTr.take 15
abbrev exPayN := exChan :: exPhaseN

theorem ex_to_card : exRun exAfterCardS exAfterCardT exPhaseN := by
  have h1 := ex_send_pub_pair "ARQC" "NoCVM" ex_phase
  have h2 := ex_step rule_Terminal_Sends_GenerateAC_C8 (exParties ++ exAuthVars) h1 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h3 := ex_relay (t := exReqAC) (u := exReqAC) h2 (by decide) rfl rfl (.refl _)
  have h4 := ex_step rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8 (exCV ++ exParties ++ exAuthVars ++ exDetails ++ [exR "MK" "mk",exM "Cert" (exP exCertCData exSigC), exM "currecy" (exPub "CHF"),exM "amount" exAmt]) h3 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h5 := ex_relay (t := exRespAC) (u := exRespAC) h4 (by decide) rfl rfl (.refl _)
  exact h5

theorem ex_occ : ∀ {f i θ}, (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists exTrace) θ → ∃ (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp ((n : Rat)+1) ∧ (g,n) ∈ exAt f.symbol.name exTrace ∧ exFE (f.subst θ.1) g := by
  intro f i θ h
  obtain ⟨n,ht,as,ha,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).mp h
  refine ⟨n,g,ht,?_,he⟩
  have hs : f.symbol.name = g.symbol.name := congrArg FactSymbol.name he.1
  rw [hs]
  exact ex_at_mem ha hg

def exArg (g : Fact) (i : Nat) : Term := (g.args[i]?).getD (exPub "")
abbrev exSat (φ : Formula) (θ : Valuation thy.sig) := φ.sat thy.equations thy.sig (Trace.ofLists exTrace) θ
abbrev exHold (φ : Formula) := φ.holds thy.equations thy.sig (Trace.ofLists exTrace)
abbrev exAtom (s : String) (args : List Term) (i : String) := Formula.act (exF s false args) i
abbrev exMV (s : String) := Term.var ⟨s,.msg⟩

abbrev exSRemain := exAfterCardS.filter (fun f => f.symbol.name != "Terminal_Sent_GenerateAC_C8" && f.symbol.name != "In")
abbrev exTRC := [exIssuer,exCA,exDat,exAip,exPkI,exCvm,exCID,exTxn,exChan,exPub "Low",exDr]
def exReadyS := exSRemain ++ [exTS "Terminal_Ready_For_CVM_C8" exTRC]
def exReadyT := exPhaseT ++ exACTr.take 12
abbrev exPayVals := exPayVars ++ exDetails ++ [exM "currency" (exPub "CHF"),exM "amount" exAmt]
def exIReadyS := exSRemain ++ [exTSent,exF "Issuer_Commits" false [exIssuer,exTerminal,exTxn,exChan,exArpc]]
def exIReadyT := exPhaseT ++ exACTr.take 17

theorem ex_to_ready : exRun exReadyS exReadyT exPayN := by
  have h1 := Run.freshValue "chan" ex_to_card (by decide)
  have h2 := ex_step rule_Terminal_Receives_AC_NoCopyIAD_C8 exPayVals h1 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  exact h2

theorem ex_occ_two : ∀ {s t u i θ}, exSat (exAtom s [t,u] i) θ → ∃ (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp ((n : Rat)+1) ∧ (g,n) ∈ exAt s exTrace ∧ exE (t.subst θ.1) (exArg g 0) ∧ exE (u.subst θ.1) (exArg g 1) := by
  intro s t u i θ h
  obtain ⟨n,g,ht,hm,he⟩ := ex_occ h
  refine ⟨n,g,ht,hm,?_⟩
  rcases g with ⟨sy,_|⟨a,_|⟨b,bs⟩⟩⟩
  · exact False.elim ((Forall2.cons_nil_iff _).mp he.2)
  · exact False.elim ((Forall2.cons_nil_iff _).mp ((Forall2.cons_iff _).mp he.2).2)
  · exact ⟨((Forall2.cons_iff _).mp he.2).1,((Forall2.cons_iff _).mp ((Forall2.cons_iff _).mp he.2).2).1⟩

theorem ex_occ_one : ∀ {s t i θ}, exSat (exAtom s [t] i) θ → ∃ (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp ((n : Rat)+1) ∧ (g,n) ∈ exAt s exTrace ∧ exE (t.subst θ.1) (exArg g 0) := by
  intro s t i θ h
  obtain ⟨n,g,ht,hm,he⟩ := ex_occ h
  refine ⟨n,g,ht,hm,?_⟩
  rcases g with ⟨sy,_|⟨a,as⟩⟩
  · exact False.elim ((Forall2.cons_nil_iff _).mp he.2)
  · exact ((Forall2.cons_iff _).mp he.2).1

theorem ex_to_issuer : exRun exAfterSendS exAfterSendT exPayN := by
  have h3 := ex_step rule_Terminal_Processes_CVM_NoCVM_C8 exPayVals ex_to_ready (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h4 := ex_step rule_Terminal_Sends_Transaction_to_Issuer_C8 exPayVals h3 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h5 := ex_step rule_Terminal_Issuer_Network (exNetVars exTerminal exIssuer exTxChan exMsg1) h4 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  exact h5

theorem ex_once_ok : exHold restriction_once := by
  intro θ a i j h
  obtain ⟨n,g,ht,hm,he⟩ := ex_occ_one h.1
  obtain ⟨n',g',ht',hm',he'⟩ := ex_occ_one h.2
  have H : ∀ a ∈ exAt "Once" exTrace, ∀ b ∈ exAt "Once" exTrace, exKey (exArg a.1 0) = exKey (exArg b.1 0) → a.2 = b.2 := by decide
  have hn : n = n' := H (g,n) hm (g',n') hm' ((ex_key_eq he).symm.trans (ex_key_eq he'))
  subst n'
  exact (Valuation.time_of_eq ht).trans (Valuation.time_of_eq ht').symm

theorem ex_role_common : ∀ {θ : Valuation thy.sig} {s t u v : Term} {i j : String} (k : Nat), (k = 0 ∨ k = 1) → exSat (exAtom "Role" [s,t] i) θ → exSat (exAtom "Role" [u,v] j) θ → exE (([s,t][k]?.getD (exPub "")).subst θ.1) (([u,v][k]?.getD (exPub "")).subst θ.1) → exE (([s,t][1-k]?.getD (exPub "")).subst θ.1) (([u,v][1-k]?.getD (exPub "")).subst θ.1) := by
  intro θ s t u v i j k hk h1 h2 he
  obtain ⟨n,g,_,hm,hs,ht⟩ := ex_occ_two h1
  obtain ⟨n',g',_,hm',hu,hv⟩ := ex_occ_two h2
  have H : ∀ a ∈ exAt "Role" exTrace, ∀ b ∈ exAt "Role" exTrace, ∀ k ∈ ([0,1] : List Nat), exKey (exArg a.1 k) = exKey (exArg b.1 k) → exArg a.1 (1-k) = exArg b.1 (1-k) := by decide
  rcases hk with rfl | rfl
  · exact ht.trans ((EqE.of_eq (H (g,n) hm (g',n') hm' 0 (by decide) (ex_key_eq (hs.symm.trans (he.trans hu))))).trans hv.symm)
  · exact hs.trans ((EqE.of_eq (H (g,n) hm (g',n') hm' 1 (by decide) (ex_key_eq (ht.symm.trans (he.trans hv))))).trans hu.symm)

theorem ex_neq_ok : exHold restriction_not_equal := by
  intro θ a i h
  obtain ⟨n,g,_,hm,h0,h1⟩ := ex_occ_two h
  have H : ∀ a ∈ exAt "NEq" exTrace, exKey (exArg a.1 0) ≠ exKey (exArg a.1 1) := by decide
  exact H (g,n) hm (ex_key_eq (h0.symm.trans h1))

theorem ex_issuer_ready : exRun exIReadyS exIReadyT exPayN := by
  have h1 := ex_step rule_Issuer_Receives_NoCopyIAD_AC (exPayVals ++ [exR "MK" "mk"]) ex_to_issuer (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h2 := ex_step rule_Issuer_Processes_CVM_NotOnlinePIN exPayVals h1 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  exact h2

theorem ex_unique_ok : exHold restriction_unique_role := by
  intro θ a r1 r2 i j h
  apply ex_role_common 0 (.inl rfl) h.1 h.2
  exact .refl _

theorem ex_eq_ok : exHold restriction_equal := by
  intro θ a b i h
  obtain ⟨n,g,_,hm,_⟩ := ex_occ h
  have hnone : exAt "Eq" exTrace = [] := rfl
  rw [hnone] at hm
  exact False.elim (List.not_mem_nil hm)

theorem ex_valid_ok : exHold restriction_valid_CVM := by
  intro θ a i h
  obtain ⟨n,g,_,hm,he⟩ := ex_occ_one h
  have H : ∀ a ∈ exAt "ValidCVM" exTrace, exArg a.1 0 = exCvm := by decide
  exact .inl (.inl (he.trans (EqE.of_eq (H (g,n) hm))))

theorem ex_compatible_ok : exHold restriction_compatible_CVM := by
  intro θ a b i h
  obtain ⟨n,g,_,hm,he,_⟩ := ex_occ_two h
  have H : ∀ a ∈ exAt "CompatibleCVM" exTrace, exArg a.1 0 = exCvm := by decide
  exact .inl (he.trans (EqE.of_eq (H (g,n) hm)))

theorem ex_complete_run : ∃ S, exRun S exTrace exPayN := by
  have h1 := ex_step rule_Issuer_Commits exPayVals ex_issuer_ready (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h2 := ex_step rule_Terminal_Issuer_Network (exNetVars exIssuer exTerminal exRxChan exMsg2) h1 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h3 := ex_step rule_Terminal_Commits_ARQC_C8 exPayVals h2 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  exact ⟨_,h3⟩

theorem ex_supported_ok : exHold restriction_supported_CVM := by
  intro θ a i j h
  obtain ⟨n,g,_,hm,_,he⟩ := ex_occ_two h.1
  have H : ∀ a ∈ exAt "SupportedCVM" exTrace, exKey (exArg a.1 1) ≠ exKey (exPub "OnlinePIN") := by decide
  exact H (g,n) hm (ex_key_eq he.symm)

theorem ex_here : ∀ {θ f i} (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp ((n : Rat)+1) → g ∈ (exTrace[n]?).getD [] → f.subst θ.1 = g → exSat (.act f i) θ := by
  intro θ f i n g ht hm he
  apply (Formula.sat_act _ _ _ _ _ _).mpr
  cases ha : exTrace[n]? with
  | none => simp [ha] at hm
  | some a => exact ⟨n,ht,a,ha,g,by simpa [ha] using hm,Fact.EqE.of_eq he⟩

theorem ex_zero_unique : ∀ {θ i j s}, (∀ a ∈ exAt s exTrace, ∀ b ∈ exAt s exTrace, a.2 = b.2) → exSat (exAtom s [] i) θ → exSat (exAtom s [] j) θ → θ.time i = θ.time j := by
  intro θ i j s H h1 h2
  obtain ⟨n,g,ht,hm,_⟩ := ex_occ h1
  obtain ⟨n',g',ht',hm',_⟩ := ex_occ h2
  have he : n = n' := H (g,n) hm (g',n') hm'
  subst n'
  exact (Valuation.time_of_eq ht).trans (Valuation.time_of_eq ht').symm

theorem ex_no_compromise : ∀ {θ i t}, ¬ exSat (exAtom "Compromise" [t] i) θ := by
  intro θ i t h
  obtain ⟨n,g,_,hm,_⟩ := ex_occ h
  have hn : exAt "Compromise" exTrace = [] := rfl
  rw [hn] at hm
  exact List.not_mem_nil hm

def exMsgDom (t : Term) (h : exW 64 t = true) (hs : t.sort ≼ .msg) : Dom thy.sig .msg := ⟨t, ⟨hs,(ex_w_sound _ _ h).1⟩,(ex_w_sound _ _ h).2⟩
def exTimeDom (q : Rat) : Dom thy.sig .temp := ⟨tp q,⟨q,rfl⟩,by simp [tp]⟩

theorem ex_admissible : thy.Admissible (Trace.ofLists exTrace) := by
  intro φ hφ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ex_eq_ok
  · exact ex_neq_ok
  · exact ex_once_ok
  · exact ex_unique_ok
  · exact ex_valid_ok
  · exact ex_supported_ok
  · exact ex_compatible_ok

abbrev offCID := exPub "TC"
abbrev offOverride := [exM "CID" offCID, exM "acType" offCID]
abbrev offPayVals := offOverride ++ exPayVals
abbrev offSel := exP offCID exCvm
abbrev offReqAC := exP (exPub "GENERATE_AC") (exP offCID exDat)
abbrev offIadMac := exB "MAC" exSki (exP exZeros (exP exDat (exP exUn (exP exDr (exP offCID (exP exAtc (exP exCvm (exP exIad exHash))))))))
abbrev offRespAC := exP offCID (exP exAtc (exP exCvm (exP exAc (exP exIad (exB "MAC" exSki (exP exZeros (exP exAc offIadMac)))))))
def offTrace : List (List Fact) := exPhaseT ++ [[],[],[],[kFact offSel],[exValid],[],[kFact offReqAC],[exSupported,exRunning exPan (exPub "Terminal") "Card" "Terminal",exRunning exPan exIssuer "Card" "Issuer"],[],[kFact offRespAC],[],[exCompCvm,exRunning exTerminal exIssuer "Terminal" "Issuer"],[],[],[exF "TerminalAccepts" false [exTxn],exF "CheckRelayResistance" false [exPan,exUn,exDr],exF "OfflineAuth" false [],exCommit (exPub "Terminal") exPan "Card" "Terminal"] ++ exRoleHon]
abbrev offSat (φ : Formula) (θ : Valuation thy.sig) := φ.sat thy.equations thy.sig (Trace.ofLists offTrace) θ

theorem off_here : ∀ {θ f i} (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp ((n : Rat)+1) → g ∈ (offTrace[n]?).getD [] → f.subst θ.1 = g → offSat (.act f i) θ := by
  intro θ f i n g ht hm he
  apply (Formula.sat_act _ _ _ _ _ _).mpr
  cases ha : offTrace[n]? with
  | none => simp [ha] at hm
  | some a => exact ⟨n,ht,a,ha,g,by simpa [ha] using hm,Fact.EqE.of_eq he⟩

theorem off_complete_run : ∃ S, exRun S offTrace exPayN := by
  have h1 := ex_send_pub_pair "TC" "NoCVM" ex_phase
  have h2 := ex_step rule_Terminal_Sends_GenerateAC_C8 (offOverride ++ exParties ++ exAuthVars) h1 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h3 := ex_relay (t := offReqAC) (u := offReqAC) h2 (by decide) rfl rfl (.refl _)
  have h4 := ex_step rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8 (offOverride ++ exCV ++ exParties ++ exAuthVars ++ exDetails ++ [exR "MK" "mk",exM "Cert" (exP exCertCData exSigC), exM "currecy" (exPub "CHF"),exM "amount" exAmt]) h3 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h5 := ex_relay (t := offRespAC) (u := offRespAC) h4 (by decide) rfl rfl (.refl _)
  have h6 := Run.freshValue "chan" h5 (by decide)
  have h7 := ex_step rule_Terminal_Receives_AC_NoCopyIAD_C8 offPayVals h6 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h8 := ex_step rule_Terminal_Processes_CVM_NoCVM_C8 offPayVals h7 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h9 := ex_step rule_Terminal_Sends_Transaction_to_Issuer_C8 offPayVals h8 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h10 := ex_step rule_Terminal_Commits_TC_C8 offPayVals h9 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  exact ⟨_, h10⟩

theorem off_at_unpack : ∀ {s : String} {tr : List (List Fact)} {g : Fact} {n : Nat}, (g,n) ∈ exAt s tr → ∃ acts, tr[n]? = some acts ∧ g ∈ acts := by
  intro s tr g n h
  simp only [exAt, List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨acts,m⟩, hm, g', ⟨hg',_⟩, he⟩ := h
  cases he
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  rw [List.getElem_zipIdx] at he
  simp only [Nat.zero_add, Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨_, List.getElem?_eq_getElem (by simpa using hi), hg'⟩

theorem off_at_subset : ∀ s ∈ (["Eq", "NEq", "Once", "Role", "ValidCVM", "SupportedCVM", "CompatibleCVM", "OneCard", "OneTerminal", "Compromise"] : List String), ∀ p ∈ exAt s offTrace, p ∈ exAt s exTrace := by
  decide

theorem off_transfer : ∀ {f i θ}, f.symbol.name ∈ (["Eq", "NEq", "Once", "Role", "ValidCVM", "SupportedCVM", "CompatibleCVM", "OneCard", "OneTerminal", "Compromise"] : List String) → offSat (.act f i) θ → exSat (.act f i) θ := by
  intro f i θ hs h
  obtain ⟨n,ht,acts,ha,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).mp h
  have hname : f.symbol.name = g.symbol.name := congrArg FactSymbol.name he.1
  have hm : (g,n) ∈ exAt f.symbol.name offTrace := hname ▸ ex_at_mem ha hg
  obtain ⟨acts',ha',hg'⟩ := off_at_unpack (off_at_subset _ hs _ hm)
  exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨n,ht,acts',ha',g,hg',he⟩

theorem off_admissible : thy.Admissible (Trace.ofLists offTrace) := by
  intro φ hφ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · intro θ a b i h
    exact ex_eq_ok θ a b i (off_transfer (by decide) h)
  · intro θ a i h
    exact ex_neq_ok θ a i (off_transfer (by decide) h)
  · intro θ a i j h
    exact ex_once_ok θ a i j ⟨off_transfer (by decide) h.1, off_transfer (by decide) h.2⟩
  · intro θ a r1 r2 i j h
    exact ex_unique_ok θ a r1 r2 i j ⟨off_transfer (by decide) h.1, off_transfer (by decide) h.2⟩
  · intro θ a i h
    exact ex_valid_ok θ a i (off_transfer (by decide) h)
  · intro θ a i j h
    exact ex_supported_ok θ a i j ⟨off_transfer (by decide) h.1, off_transfer (by decide) h.2⟩
  · intro θ a b i h
    exact ex_compatible_ok θ a b i (off_transfer (by decide) h)

theorem tc_requires_only_terminal_state : ∀ p ∈ rule_Terminal_Commits_TC_C8.prems, p.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8" := by
  decide

theorem tc_records_terminal_acceptance : ∃ a ∈ rule_Terminal_Commits_TC_C8.acts, a.symbol.name = "TerminalAccepts" := by
  exact @of_decide_eq_true _ Multiset.decidableExistsMultiset rfl

theorem arqc_requires_issuer_network_response : ∃ p ∈ rule_Terminal_Commits_ARQC_C8.prems, p.symbol.name = "Recv" := by
  exact @of_decide_eq_true _ Multiset.decidableExistsMultiset rfl

theorem tc_instance_has_no_receive_premise : ∀ (σ : Subst) (p : Fact), p ∈ (rule_Terminal_Commits_TC_C8.subst σ).prems → p.symbol.name ≠ "Recv" := by
  intro σ p hp
  rw [Rule.subst_prems, Multiset.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [Fact.subst_symbol, tc_requires_only_terminal_state q hq]
  decide

theorem tc_modulo_equations_has_no_receive_premise : ∀ (σ : Subst) (ρ : Rule), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → ∀ p ∈ ρ.prems, p.symbol.name ≠ "Recv" := by
  intro σ ρ h p hp
  obtain ⟨q, hq, he⟩ := h.2.1.mem hp
  rw [he.1]
  exact tc_instance_has_no_receive_premise σ q hq

theorem tc_modulo_equations_records_acceptance : ∀ (σ : Subst) (ρ : Rule), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → ∃ a ∈ ρ.acts, a.symbol.name = "TerminalAccepts" := by
  intro σ ρ h
  obtain ⟨q, hq, hn⟩ := tc_records_terminal_acceptance
  have hm : q.subst σ ∈ (rule_Terminal_Commits_TC_C8.subst σ).acts := by
    rw [Rule.subst_acts]
    exact Multiset.mem_map.mpr ⟨q, hq, rfl⟩
  obtain ⟨a, ha, he⟩ := h.2.2.1.symm.mem hm
  refine ⟨a, ha, ?_⟩
  rw [← he.1, Fact.subst_symbol]
  exact hn

theorem tc_rule_structural_audit : ∀ (σ : Subst) (ρ : Rule), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → (∃ a ∈ ρ.acts, a.symbol.name = "TerminalAccepts") ∧ (∀ p ∈ ρ.prems, p.symbol.name ≠ "Recv") := by
  intro σ ρ h
  exact ⟨tc_modulo_equations_records_acceptance σ ρ h, tc_modulo_equations_has_no_receive_premise σ ρ h⟩

theorem arqc_modulo_equations_requires_receive : ∀ (σ : Subst) (ρ : Rule), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst σ) → ∃ p ∈ ρ.prems, p.symbol.name = "Recv" := by
  intro σ ρ h
  obtain ⟨q,hq,hn⟩ := arqc_requires_issuer_network_response
  have hm : q.subst σ ∈ (rule_Terminal_Commits_ARQC_C8.subst σ).prems := by
    rw [Rule.subst_prems]
    exact Multiset.mem_map.mpr ⟨q,hq,rfl⟩
  obtain ⟨p,hp,he⟩ := h.2.1.symm.mem hm
  refine ⟨p,hp,?_⟩
  rw [← he.1, Fact.subst_symbol]
  exact hn

theorem terminal_acceptance_requires_receive_if_arqc : ∀ (σ : Subst) (ρ : Rule), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst σ) → ¬ (∀ p ∈ ρ.prems, p.symbol.name ≠ "Recv") := by
  intro σ ρ he h
  obtain ⟨p,hp,hn⟩ := arqc_modulo_equations_requires_receive σ ρ he
  exact h p hp hn

theorem terminal_commit_rule_shapes_differ : ∀ (σ τ : Subst) (ρ : Rule), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → ¬ ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst τ) := by
  intro σ τ ρ htc harqc
  obtain ⟨p, hp, hn⟩ := arqc_modulo_equations_requires_receive τ ρ harqc
  exact tc_modulo_equations_has_no_receive_premise σ ρ htc p hp hn

theorem tc_modulo_equations_requires_only_terminal_state : ∀ (σ : Subst) (ρ : Rule), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → ∀ p ∈ ρ.prems, p.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8" := by
  intro σ ρ he p hp
  obtain ⟨q, hq, heq⟩ := he.2.1.mem hp
  rw [Rule.subst_prems, Multiset.mem_map] at hq
  obtain ⟨f, hf, rfl⟩ := hq
  rw [heq.1, Fact.subst_symbol]
  exact tc_requires_only_terminal_state f hf

theorem arqc_step_has_receive_in_state : ∀ (σ : Subst) (ρ : Rule) (S S' : List Fact), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst σ) → LStep thy.equations thy.sig thy.protocol S ρ S' → ∃ p ∈ S, p.symbol.name = "Recv" := by
  intro σ ρ S S' he hs
  obtain ⟨p,hp,hn⟩ := arqc_modulo_equations_requires_receive σ ρ he
  exact ⟨p, hs.mem_prem hp, hn⟩

theorem tc_step_uses_terminal_state_and_records_acceptance : ∀ (σ : Subst) (ρ : Rule) (S S' : List Fact), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → LStep thy.equations thy.sig thy.protocol S ρ S' → (∃ f ∈ S, f.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8") ∧ (∃ a ∈ ρ.acts, a.symbol.name = "TerminalAccepts") := by
  intro σ ρ S S' he hs
  have h0 : ∃ q ∈ rule_Terminal_Commits_TC_C8.prems, q.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8" := @of_decide_eq_true _ Multiset.decidableExistsMultiset rfl
  obtain ⟨q,hq,_⟩ := h0
  have hm : q.subst σ ∈ (rule_Terminal_Commits_TC_C8.subst σ).prems := Multiset.mem_map.mpr ⟨q,hq,rfl⟩
  obtain ⟨p,hp,_⟩ := he.2.1.symm.mem hm
  exact ⟨⟨p,hs.mem_prem hp,tc_modulo_equations_requires_only_terminal_state σ ρ he p hp⟩,tc_modulo_equations_records_acceptance σ ρ he⟩

abbrev waNeutral := exN "DH_neutral"
abbrev waKc := exU "KDF_SKc" waNeutral
abbrev waKi := exU "KDF_SKi" waNeutral
abbrev waGpo := exP (exPub "GET_PROCESSING_OPTIONS") waNeutral
abbrev waTermKey (s : String) := exU s (exPow waNeutral exDT)
abbrev waCardKey (s : String) := exU s (exPow (exPow waNeutral exRnd) exDC)
abbrev waResp (k : Term) := exP exAip (exP (exPub "AFL") (exP waNeutral (exB "senc" (exP (exPub "CMC") (exPub "dummy")) k)))
abbrev waSess := [exAip,waNeutral,exDT,exPub "dummy",waKc,waKi]
abbrev waTV := [exM "r" (exPub "dummy"),exM "blindedQC" waNeutral,exM "SKc" waKc,exM "SKi" waKi] ++ exTV
abbrev waCV := [exM "SKc" waKc,exM "SKi" waKi] ++ exCV
abbrev waProt := exP exPan (exP exExp (exP exCertCData exSigC))
abbrev waEnc := exB "senc" waProt waKc
abbrev waRecords := exP waEnc (exP exCA exCertI)
abbrev waBad := exPub "different"
abbrev waTail := exP exIad (exP waBad (exPub "C8"))
abbrev waTxn := exP exPan (exP exAip (exP exCvm (exP exDat (exP exAtc (exP waBad (exP exIad (exPub "C8")))))))
abbrev waIadMac := exB "MAC" waKi (exP exZeros (exP exDat (exP exUn (exP exDr (exP offCID (exP exAtc (exP exCvm (exP exIad exHash))))))))
abbrev waAnswer := exP offCID (exP exAtc (exP exCvm (exP waBad (exP exIad (exB "MAC" waKi (exP exZeros (exP waBad waIadMac)))))))
abbrev waPayVals := [exM "SKc" waKc, exM "SKi" waKi, exM "AC" waBad, exM "transaction" waTxn] ++ offPayVals
abbrev waK (S : List Fact) (t : Term) : Prop := kFact t ∈ S
abbrev waWs (s : String) (k : Nat) : Prop := (⟨s,k⟩ : FunctionSymbol) ∈ thy.sig.symbols

theorem wa_pub : ∀ {S tr ns} (a : String), exRun S tr ns → exRun (S ++ [kFact (exPub a)]) (tr ++ [[]]) ns := by
  intro S tr ns a h
  exact ex_step MD.pub [exA "x.0" a] (p := []) (a := []) (c := [kFact (MD.x 0 .pub)]) h (Theory.md_mem_allRules (MD.pub_mem _)) (ex_v_sound _ rfl) rfl rfl rfl (by change [].Subperm S; simp) (by simp [exMapped]) (by simp [kFact])

theorem wa_fn0 : ∀ {S tr ns} (s : String), waWs s 0 → exRun S tr ns → exRun (S ++ [kFact (exN s)]) (tr ++ [[]]) ns := by
  intro S tr ns s hs h
  exact ex_step (MD.fn ⟨s,0⟩) [] (p := []) (a := []) (c := [kFact (exN s)]) h (Theory.md_mem_allRules (MD.fn_mem hs)) (ex_v_sound _ rfl) rfl rfl rfl (by change [].Subperm S; simp) (by simp [exMapped]) (by simp [kFact])

theorem wa_fn2 : ∀ {S tr ns} (s : String) (t u : Term), waWs s 2 → waK S t → waK S u → exV [exM "x.0" t, exM "x.1" u] = true → exRun S tr ns → exRun (S ++ [kFact (exB s t u)]) (tr ++ [[]]) ns := by
  intro S tr ns s t u hs ht hu hv h
  exact ex_step (MD.fn ⟨s,2⟩) [exM "x.0" t,exM "x.1" u] (p := [kFact (MD.x 0),kFact (MD.x 1)]) (a := []) (c := [kFact (exB s (MD.x 0) (MD.x 1))]) h (Theory.md_mem_allRules (MD.fn_mem hs)) (ex_v_sound _ hv) rfl rfl rfl (by change [].Subperm S; simp) (by change ∀ f ∈ [kFact t,kFact u], _; simp [ht,hu]) (by simp [kFact])

theorem wa_arc_base : ∀ {S tr ns} t, exOut t ∈ S → exV [exM "x.0" t] = true → exRun S tr ns → exRun (S.diff [exOut t] ++ [kFact t]) (tr ++ [[]]) ns := by
  intro S tr ns t hm hv h
  exact ex_step MD.out [exM "x.0" t] (p := [exOut (MD.x 0)]) (a := []) (c := [kFact (MD.x 0)]) h (Theory.md_mem_allRules (MD.out_mem _)) (ex_v_sound _ hv) rfl rfl rfl (by
      change [exOut t].Subperm S
      rw [← Multiset.coe_le, Multiset.coe_singleton, Multiset.singleton_le]
      exact Multiset.mem_coe.mpr hm) (by simp [exMapped,exOut,exF]) (by simp [kFact])

theorem wa_pow_neutral : ∀ t, exV [exM "x.1" t] = true → exE (exPow waNeutral t) waNeutral := by
  intro t ht
  let e : Equation := ⟨exPow waNeutral (Term.var ⟨"x.1",.msg⟩),waNeutral⟩
  have h := EqE.ax e (Subst.ofList [exM "x.1" t]) (E := thy.equations) (sig := thy.sig) (by simp [thy, e]) (by simp [Equation.wellSorted, e, thy, Term.wellSorted]) (ex_v_sound _ ht).2
  exact h

abbrev waFm := exP (exPub "CMC") (exPub "dummy")
abbrev waFc := exB "senc" waFm waKc
abbrev waFb := exP waNeutral waFc
abbrev waFa := exP (exPub "AFL") waFb
abbrev waInit := [waNeutral, exPub "GET_PROCESSING_OPTIONS", waGpo, waKc, waKi, exPub "CMC", exPub "dummy", waFm, waFc, waFb, exPub "AFL", waFa, waResp waKc]
def waInitS : List Fact := exPrepS ++ waInit.map kFact ++ [exIn waGpo,exIn (waResp waKc)]
def waInitT : List (List Fact) := exPrepT ++ List.replicate 13 [] ++ [[kFact waGpo],[kFact (waResp waKc)]]
abbrev waCardSess := [exAtc,waKc,waKi]
abbrev waRealResp (k : Term) := exP exAip (exP (exPub "AFL") (exP exBlind (exB "senc" (exP (exPub "CMC") exRnd) k)))
abbrev waGpoS : List Fact := (waInitS.diff [exIn waGpo, frFact exRnd, exIn (waResp waKc), exTS "Terminal_Sent_GPO_C8" [exDT]]) ++ [exOut (waRealResp waKc), exCS "Card_Responded_To_GPO_C8" waCardSess, exTS "Terminal_Received_GPO_Resonondse_C8" waSess]
def waGpoT : List (List Fact) := waInitT ++ [[exOneC,exCOnce],[]]

theorem wa_e1 : ∀ s t u, exV [exM "x.0" (exU s t),exM "x.1" (exU s u)] = true → exE t u → exE (exU s t) (exU s u) := by
  intro s t u hv he
  have h := (ex_v_sound _ hv).2
  exact EqE.app _ (.cons he .nil) (h ⟨"x.0",.msg⟩).1 (h ⟨"x.1",.msg⟩).1

theorem wa_in : ∀ {S tr ns} (t : Term), waK S t → exV [exM "x.0" t] = true → exRun S tr ns → exRun (S ++ [exIn t]) (tr ++ [[kFact t]]) ns := by
  intro S tr ns t ht hv h
  exact ex_step MD.inn [exM "x.0" t] (p := [kFact (MD.x 0)]) (a := [kFact (MD.x 0)]) (c := [exIn (MD.x 0)]) h (Theory.md_mem_allRules (MD.inn_mem _)) (ex_v_sound _ hv) rfl rfl rfl (by change [].Subperm _; simp) (by change ∀ f ∈ [kFact t], _; simpa [kFact, waK] using ht) (by simp)

theorem wa_fn1 : ∀ {S tr ns} (s : String) (t : Term), waWs s 1 → waK S t → exV [exM "x.0" t] = true → exRun S tr ns → exRun (S ++ [kFact (exU s t)]) (tr ++ [[]]) ns := by
  intro S tr ns s t hs ht hv h
  exact ex_step (MD.fn ⟨s,1⟩) [exM "x.0" t] (p := [kFact (MD.x 0)]) (a := []) (c := [kFact (exU s (MD.x 0))]) h (Theory.md_mem_allRules (MD.fn_mem hs)) (ex_v_sound _ hv) rfl rfl rfl (by change [].Subperm S; simp) (by change ∀ f ∈ [kFact t], _; simpa [kFact, waK] using ht) (by simp [kFact])

theorem wa_e2 : ∀ s t u t' u', exV [exM "x.0" (exB s t u),exM "x.1" (exB s t' u')] = true → exE t t' → exE u u' → exE (exB s t u) (exB s t' u') := by
  intro s t u t' u' hv ht hu
  have h := (ex_v_sound _ hv).2
  exact EqE.app _ (.cons ht (.cons hu .nil)) (h ⟨"x.0",.msg⟩).1 (h ⟨"x.1",.msg⟩).1

abbrev waCRespVals := [exM "QT" waNeutral, exR "PAN" "pan", exM "AIP" exAip, exM "ATC" exAtc, exR "r" "r", exM "dC" exDC]
abbrev waTRecvVals := [exA "Terminal" "terminal",exM "AIP" exAip,exM "blindedQC" waNeutral,exM "dT" exDT,exM "r" (exPub "dummy")]
abbrev waCPrem := [exIn waGpo,exF "AIP" true [exPan,exAip],exF "AID" true [exPan,exPub "C8"],exF "ATC" true [exAtc],frFact exRnd,exF "ECCPrivKeyCard" true [exPan,exDC]]
abbrev waFOut (t : Term) := [exOut (waRealResp t)]
def waTimedT : List (List Fact) := waGpoT ++ [[],[exF "FastPhaseStarts" false [exUn]],[],[kFact exRrp],[],[exF "FastPhaseAction" false [exPan]],[],[kFact exTiming],[exF "FastPhaseEnds" false [exDr]],[],[kFact exRead],[],[],[kFact waRecords],[]]
abbrev waPhaseN := exPhaseN
abbrev waTReady := exTS "Terminal_Ready_For_Cryptogram_C8" [exPan,exIssuer,exCA,exAip,exPkI,exUn,waKc,waKi,exExp,exDr]

theorem wa_keys_eq : exE waKc (waCardKey "KDF_SKc") ∧ exE waKi (waCardKey "KDF_SKi") ∧ exE waKc (waTermKey "KDF_SKc") ∧ exE waKi (waTermKey "KDF_SKi") := by
  have h1 := wa_pow_neutral exRnd rfl
  have h2 := wa_pow_neutral exDC rfl
  have h3 := (wa_e2 "exp" _ _ _ _ rfl h1 (.refl exDC)).trans h2
  have h4 := wa_pow_neutral exDT rfl
  exact ⟨wa_e1 "KDF_SKc" _ _ rfl h3.symm, wa_e1 "KDF_SKi" _ _ rfl h3.symm, wa_e1 "KDF_SKc" _ _ rfl h4.symm, wa_e1 "KDF_SKi" _ _ rfl h4.symm⟩

theorem wa_init : exRun waInitS waInitT exPrepN := by
  have h1 := wa_fn0 "DH_neutral" (by simp [waWs, thy]) ex_prepare
  have h2 := wa_pub "GET_PROCESSING_OPTIONS" h1
  have h3 := wa_fn2 "pair" (exPub "GET_PROCESSING_OPTIONS") waNeutral (by simp [waWs,thy]) (by decide) (by decide) rfl h2
  have h4 := wa_fn1 "KDF_SKc" waNeutral (by simp [waWs,thy]) (by decide) rfl h3
  have h5 := wa_fn1 "KDF_SKi" waNeutral (by simp [waWs,thy]) (by decide) rfl h4
  have h6 := wa_pub "CMC" h5
  have h7 := wa_pub "dummy" h6
  have h8 := wa_fn2 "pair" (exPub "CMC") (exPub "dummy") (by simp [waWs,thy]) (by decide) (by decide) rfl h7
  have h9 := wa_fn2 "senc" waFm waKc (by simp [waWs,thy]) (by decide) (by decide) rfl h8
  have h10 := wa_fn2 "pair" waNeutral waFc (by simp [waWs,thy]) (by decide) (by decide) rfl h9
  have h11 := wa_pub "AFL" h10
  have h12 := wa_fn2 "pair" (exPub "AFL") waFb (by simp [waWs,thy]) (by decide) (by decide) rfl h11
  have h13 := wa_fn2 "pair" exAip waFa (by simp [waWs,thy]) (by decide) (by decide) rfl h12
  have h14 := wa_in waGpo (by decide) rfl h13
  have h15 := wa_in (waResp waKc) (by decide) rfl h14
  exact h15

def waPhaseS : List Fact := (waGpoS.diff [exCS "Card_Responded_To_GPO_C8" waCardSess,exTS "Terminal_Received_GPO_Resonondse_C8" waSess]) ++ [kFact exRrp,kFact exTiming,kFact exRead,exCS "Card_Ready_For_Cryptogram_C8" (waCardSess ++ [exUn,exDr]),kFact waRecords,waTReady]
abbrev waRRecordVals := [exM "AIP" exAip,exM "protectedRecords" waProt,exM "unprotectedRecords" (exP exCA exCertI),exM "DRRE" exDr] ++ waCV
abbrev waTRecordVals := [exM "blindedQC" waNeutral,exM "dT" exDT,exM "r" (exPub "dummy"),exM "SKc" waKc,exM "SKi" waKi,exM "SDA_Hash" exHash,exM "QC" exQc,exM "sign4" exSigC,exM "sign2" exSigI] ++ exParties ++ exAuthVars
abbrev waSnd (t : Term) := exU "snd" t
abbrev waFst (t : Term) := exU "fst" t
abbrev waDec (t k : Term) := exB "sdec" t k
abbrev waEccSuffix := exP exExp (exP exCertCData exSigC)

theorem wa_to_gpo : exRun waGpoS waGpoT exPrepN := by
  have h1 := ex_step_mod rule_Card_Responds_To_GPO_C8 waCRespVals (p := waCPrem) (a := [exOneC,exCOnce]) (c := waFOut waKc ++ [exCS "Card_Responded_To_GPO_C8" waCardSess]) wa_init (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) (by
    refine ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, ?_⟩
    apply FactMultiset.EqE.of_forall2 (B := waFOut (waCardKey "KDF_SKc") ++ [exCS "Card_Responded_To_GPO_C8" [exAtc,waCardKey "KDF_SKc",waCardKey "KDF_SKi"]])
    have e := wa_e2 "senc" _ _ _ _ rfl (.refl (exP (exPub "CMC") exRnd)) wa_keys_eq.1
    have ep := wa_e2 "pair" _ _ _ _ rfl (.refl exBlind) e
    have eq := wa_e2 "pair" _ _ _ _ rfl (.refl (exPub "AFL")) ep
    have er := wa_e2 "pair" _ _ _ _ rfl (.refl exAip) eq
    exact .cons ⟨rfl,.cons er .nil⟩ (.cons ⟨rfl,.cons (.refl _) (.cons (.refl _) (.cons wa_keys_eq.1 (.cons wa_keys_eq.2.1 .nil)))⟩ .nil)) (by decide) (by decide) (by decide) (by decide)
  have h2 := ex_step_mod rule_Terminal_Receives_GPO_Respondse_C8 waTRecvVals (p := [exIn (waResp waKc),exTS "Terminal_Sent_GPO_C8" [exDT]]) (a := []) (c := [exTS "Terminal_Received_GPO_Resonondse_C8" waSess]) h1 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) (by
    refine ⟨rfl, ?_, FactMultiset.EqE.refl _ _ _, ?_⟩
    · apply FactMultiset.EqE.of_forall2 (B := [exIn (waResp (waTermKey "KDF_SKc")),exTS "Terminal_Sent_GPO_C8" [exDT]])
      have e := wa_e2 "senc" _ _ _ _ rfl (.refl waFm) wa_keys_eq.2.2.1
      have ep := wa_e2 "pair" _ _ _ _ rfl (.refl waNeutral) e
      have eq := wa_e2 "pair" _ _ _ _ rfl (.refl (exPub "AFL")) ep
      have er := wa_e2 "pair" _ _ _ _ rfl (.refl exAip) eq
      exact .cons ⟨rfl,.cons er .nil⟩ (.cons (Fact.EqE.refl _ _ _) .nil)
    · apply FactMultiset.EqE.of_forall2 (B := [exTS "Terminal_Received_GPO_Resonondse_C8" [exAip,waNeutral,exDT,exPub "dummy",waTermKey "KDF_SKc",waTermKey "KDF_SKi"]])
      exact .cons ⟨rfl,.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons (.refl _) (.cons wa_keys_eq.2.2.1 (.cons wa_keys_eq.2.2.2 .nil))))))⟩ .nil) (by decide) (by decide) (by decide) (by decide)
  exact h2

theorem wa_fn1_mod : ∀ {S tr ns} (s : String) (t u : Term), waWs s 1 → waK S t → exV [exM "x.0" t,exM "x.1" u] = true → exE (exU s t) u → exRun S tr ns → exRun (S ++ [kFact u]) (tr ++ [[]]) ns := by
  intro S tr ns s t u hs ht hv he h
  exact ex_step_mod (MD.fn ⟨s,1⟩) [exM "x.0" t,exM "x.1" u] (p := [kFact t]) (a := []) (c := [kFact u]) h (Theory.md_mem_allRules (MD.fn_mem hs)) (ex_v_sound _ hv) (by
    refine ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, ?_⟩
    exact FactMultiset.EqE.of_forall2 (B := [kFact (exU s t)]) (.cons ⟨rfl,.cons he.symm .nil⟩ .nil)) (by simp [exLin,kFact]) (by simpa [kFact,waK] using ht) (by simp [kFact]) (by
    have h0 := (ex_v_sound _ hv).1 ⟨"x.0",.msg⟩
    have h1 := (ex_v_sound _ hv).1 ⟨"x.1",.msg⟩
    change t.isGround = true at h0
    change u.isGround = true at h1
    simp [Rule.isGround,FactMultiset.isGround,Fact.isGround,kFact, Multiset.mem_add,h0,h1])

theorem wa_wt : ∀ {t}, exV [exM "x.0" t] = true → msrWT t := by
  intro t h
  exact (ex_v_sound _ h).2 ⟨"x.0",.msg⟩

theorem wa_fn2_mod : ∀ {S tr ns} (s : String) (t u z : Term), waWs s 2 → waK S t → waK S u → exV [exM "x.0" t,exM "x.1" u,exM "x.2" z] = true → exE (exB s t u) z → exRun S tr ns → exRun (S ++ [kFact z]) (tr ++ [[]]) ns := by
  intro S tr ns s t u z hs ht hu hv he h
  exact ex_step_mod (MD.fn ⟨s,2⟩) [exM "x.0" t,exM "x.1" u,exM "x.2" z] (p := [kFact t,kFact u]) (a := []) (c := [kFact z]) h (Theory.md_mem_allRules (MD.fn_mem hs)) (ex_v_sound _ hv) (by
    refine ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, ?_⟩
    exact FactMultiset.EqE.of_forall2 (B := [kFact (exB s t u)]) (.cons ⟨rfl,.cons he.symm .nil⟩ .nil)) (by simp [exLin,kFact]) (by simp [ht,hu]) (by simp [kFact]) (by
    have h0 := (ex_v_sound _ hv).1 ⟨"x.0",.msg⟩
    have h1 := (ex_v_sound _ hv).1 ⟨"x.1",.msg⟩
    have h2 := (ex_v_sound _ hv).1 ⟨"x.2",.msg⟩
    change t.isGround = true at h0
    change u.isGround = true at h1
    change z.isGround = true at h2
    simp only [Rule.isGround,FactMultiset.isGround,Multiset.mem_add,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false]
    rintro f ((rfl | rfl) | rfl) <;> simp [Fact.isGround,kFact,h0,h1,h2])

abbrev waDeclare := exF "IssuerDeclines" false [waTxn]
abbrev waAccept := exF "TerminalAccepts" false [waTxn]
abbrev waDiff := exNeq exAc waBad
abbrev waAipNeq := exNeq (msrSnd exAip) (exPub "CopyIAD")
abbrev waTSent := exTS "Terminal_Sent_Transaction_to_Issuer_C8" [exIssuer,exCA,exDat,exAip,exPkI,exCvm,offCID,waTxn,exChan,exPub "Low",exDr]
abbrev waTGen := exTS "Terminal_Sent_GenerateAC_C8" [exPan,exIssuer,exCA,exDat,exAip,exPkI,offCID,exCvm,waKc,waKi,exExp,exDr]
abbrev waMsg := exP waTxn (exPub "Null")

theorem wa_phase : exRun waPhaseS waTimedT waPhaseN := by
  have h4 := Run.freshValue "un" wa_to_gpo (by decide)
  have h5 := ex_step rule_Terminal_Sends_RRP_C8 (waTV ++ [exR "UN" "un"]) h4 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h6 := ex_relay (t := exRrp) (u := exRrp) h5 (by decide) rfl rfl (.refl _)
  have h7 := Run.freshValue "dr" h6 (by decide)
  have h8 := ex_step rule_Card_Responds_To_RRP_C8 (waCV ++ [exR "DRRE" "dr"]) h7 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h9 := ex_relay (t := exTiming) (u := exTiming) h8 (by decide) rfl rfl (.refl _)
  have h10 := ex_step rule_Terminal_Sends_ReadRecord_C8 (waTV ++ [exM "UN" exUn,exM "DRRE" exDr]) h9 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h11 := ex_relay (t := exRead) (u := exRead) h10 (by decide) rfl rfl (.refl _)
  have h12 := ex_step rule_Card_Responds_To_ReadRecord_C8 waRRecordVals h11 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h13 := ex_relay (t := waRecords) (u := waRecords) h12 (by decide) rfl rfl (.refl _)
  let p := exU "pk" (exFresh "skca")
  let m := exP (exPub "01") (exP exCA (exP p exCA))
  let v := [exM "pubkCA" p,exM "sign1" (exB "sign" m (exFresh "skca"))] ++ waTRecordVals
  have h14 := ex_step rule_Terminal_Receives_Records_NoLocalAuth_C8 v h13 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  exact h14

def waGenS : List Fact := waPhaseS.diff [waTReady] ++ [kFact offCID,kFact exCvm,kFact offSel,waTGen,kFact offReqAC]
def waGenT : List (List Fact) := waTimedT ++ [[],[],[],[kFact offSel],[exValid],[]]
abbrev waHashPair := exP exHash exQc
abbrev waCertPair := exP exCertCData exSigC
abbrev waOperands := [waEnc,waProt,waEccSuffix,waCertPair,exCertCData,waHashPair,exHash,exP offCID exDat,exDat,exUn,exDr,exAtc,exIad,waBad,exZeros]
def waDataS : List Fact := waGenS.diff [exOut exAtc] ++ waOperands.map kFact
def waDataT : List (List Fact) := waGenT ++ List.replicate 15 []
abbrev waA1 := exP exIad exHash
abbrev waA2 := exP exCvm waA1
abbrev waA3 := exP exAtc waA2
abbrev waA4 := exP offCID waA3
abbrev waA5 := exP exDr waA4
abbrev waA6 := exP exUn waA5
abbrev waA7 := exP exDat waA6
abbrev waA8 := exP exZeros waA7
abbrev waB1 := exP waBad waIadMac
abbrev waB2 := exP exZeros waB1
abbrev waB3 := exB "MAC" waKi waB2
abbrev waB4 := exP exIad waB3
abbrev waB5 := exP waBad waB4
abbrev waB6 := exP exCvm waB5
abbrev waB7 := exP exAtc waB6
abbrev waAnsOps := [waA1,waA2,waA3,waA4,waA5,waA6,waA7,waA8,waIadMac,waB1,waB2,waB3,waB4,waB5,waB6,waB7,waAnswer]
def waAnsS : List Fact := waDataS ++ waAnsOps.map kFact ++ [exIn waAnswer]
def waAnsT : List (List Fact) := waDataT ++ List.replicate 17 [] ++ [[kFact waAnswer]]
def waAcceptActs : List Fact := [waAccept,exF "CheckRelayResistance" false [exPan,exUn,exDr],exF "OfflineAuth" false [],exF "Commit" false [exPub "Terminal",exPan,exP (exPub "Card") (exP (exPub "Terminal") waTxn)]] ++ exRoleHon
def waTrace : List (List Fact) := waAnsT ++ [[],[exCompCvm,exF "Running" false [exTerminal,exIssuer,exP (exPub "Terminal") (exP (exPub "Issuer") waTxn)]],[],[],[],[waDiff,waDeclare,waAipNeq],waAcceptActs]
abbrev waSat (p : Formula) (v : Valuation thy.sig) := p.sat thy.equations thy.sig (Trace.ofLists waTrace) v
abbrev waHold (p : Formula) := p.holds thy.equations thy.sig (Trace.ofLists waTrace)

theorem wa_occ : ∀ {f i θ}, waSat (.act f i) θ → ∃ (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp ((n : Rat)+1) ∧ (g,n) ∈ exAt f.symbol.name waTrace ∧ exFE (f.subst θ.1) g := by
  intro f i θ h
  obtain ⟨n,ht,acts,ha,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).mp h
  have hname : f.symbol.name = g.symbol.name := congrArg FactSymbol.name he.1
  exact ⟨n,g,ht,hname ▸ ex_at_mem ha hg,he⟩

theorem wa_here : ∀ {θ f i} (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp ((n : Rat)+1) → g ∈ (waTrace[n]?).getD [] → f.subst θ.1 = g → waSat (.act f i) θ := by
  intro θ f i n g ht hg he
  apply (Formula.sat_act _ _ _ _ _ _).mpr
  cases h : waTrace[n]? with
  | none => simp [h] at hg
  | some a => exact ⟨n,ht,a,h,g,by simpa only [h, Option.getD_some] using hg,Fact.EqE.of_eq he⟩

theorem wa_gen : exRun waGenS waGenT waPhaseN := by
  have h1 := ex_send_pub_pair "TC" "NoCVM" wa_phase
  have h2 := ex_step rule_Terminal_Sends_GenerateAC_C8 ([exM "SKc" waKc,exM "SKi" waKi] ++ offOverride ++ exParties ++ exAuthVars) h1 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
  have h3 := wa_arc_base offReqAC (by decide) rfl h2
  exact h3

theorem wa_neq_ok : waHold restriction_not_equal := by
  intro θ a i h
  obtain ⟨n,g,ht,hm,he⟩ := wa_occ h
  have H : exAt "NEq" waTrace = [(waDiff,waTrace.length-2),(waAipNeq,waTrace.length-2)] := by decide
  change (g,n) ∈ exAt "NEq" waTrace at hm
  rw [H] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · have h0 : exE a.1 exAc ∧ exE a.1 waBad := by
      have hh := he.2
      change List.Forall₂ exE [a.1,a.1] [exAc,waBad] at hh
      simpa using hh
    have hd := ex_probe_eq (.pub "different") [] (h0.1.symm.trans h0.2)
    exact (by decide : exProbe (.pub "different") [] exAc ≠ exProbe (.pub "different") [] waBad) hd
  · have h0 : exE a.1 (msrSnd exAip) ∧ exE a.1 (exPub "CopyIAD") := by
      have hh := he.2
      change List.Forall₂ exE [a.1,a.1] [msrSnd exAip,exPub "CopyIAD"] at hh
      simpa using hh
    exact (by decide : exKey (msrSnd exAip) ≠ exKey (exPub "CopyIAD")) (ex_key_eq (h0.1.symm.trans h0.2))

theorem wa_at_snd : ∀ {S tr ns} (a b : Term), waK S (exP a b) → exV [exM "x.0" (exP a b),exM "x.1" b] = true → msrWT a → msrWT b → exRun S tr ns → exRun (S ++ [kFact b]) (tr ++ [[]]) ns := by
  intro S tr ns a b hk hv ha hb h
  exact wa_fn1_mod "snd" (exP a b) b (by simp [waWs,thy]) hk hv (msr_destruct_eqs ha hb).2.1 h

theorem wa_at_fst : ∀ {S tr ns} (a b : Term), waK S (exP a b) → exV [exM "x.0" (exP a b),exM "x.1" a] = true → msrWT a → msrWT b → exRun S tr ns → exRun (S ++ [kFact a]) (tr ++ [[]]) ns := by
  intro S tr ns a b hk hv ha hb h
  exact wa_fn1_mod "fst" (exP a b) a (by simp [waWs,thy]) hk hv (msr_destruct_eqs ha hb).1 h

theorem wa_once_ok : waHold restriction_once := by
  intro θ a i j h
  obtain ⟨n,g,ht,hm,he⟩ := wa_occ h.1
  obtain ⟨m,f,hu,hf,hq⟩ := wa_occ h.2
  have hx : exE a.1 (exArg g 0) := by
    rcases g with ⟨sy,_|⟨t,ts⟩⟩
    · exact False.elim ((Forall2.cons_nil_iff _).mp he.2)
    · exact ((Forall2.cons_iff _).mp he.2).1
  have hy : exE a.1 (exArg f 0) := by
    rcases f with ⟨sy,_|⟨t,ts⟩⟩
    · exact False.elim ((Forall2.cons_nil_iff _).mp hq.2)
    · exact ((Forall2.cons_iff _).mp hq.2).1
  have H : ∀ x ∈ exAt "Once" waTrace, ∀ y ∈ exAt "Once" waTrace, exKey (exArg x.1 0) = exKey (exArg y.1 0) → x.2 = y.2 := by decide
  have hnm : n = m := H (g,n) hm (f,m) hf (ex_key_eq (hx.symm.trans hy))
  subst m
  exact (Valuation.time_of_eq ht).trans (Valuation.time_of_eq hu).symm

theorem wa_empty : ∀ {θ i f}, exAt f.symbol.name waTrace = [] → ¬ waSat (.act f i) θ := by
  intro θ i f h0 h
  obtain ⟨n,g,_,hm,_⟩ := wa_occ h
  simpa [h0] using hm

theorem wa_role_ok : waHold restriction_unique_role := by
  intro θ a r1 r2 i j h
  obtain ⟨n,g,ht,hm,he⟩ := wa_occ h.1
  obtain ⟨m,f,hu,hf,hq⟩ := wa_occ h.2
  have ex : ∀ (t u : Term) (g : Fact), List.Forall₂ exE [t,u] g.args → exE t (exArg g 0) ∧ exE u (exArg g 1) := by
    intro t u g hg
    rcases g with ⟨sy,_|⟨v,_|⟨w,ws⟩⟩⟩
    · exact False.elim ((Forall2.cons_nil_iff _).mp hg)
    · exact False.elim ((Forall2.cons_nil_iff _).mp ((Forall2.cons_iff _).mp hg).2)
    · exact ⟨((Forall2.cons_iff _).mp hg).1,((Forall2.cons_iff _).mp ((Forall2.cons_iff _).mp hg).2).1⟩
  have hg : exE a.1 (exArg g 0) ∧ exE r1.1 (exArg g 1) := ex _ _ _ he.2
  have hf' : exE a.1 (exArg f 0) ∧ exE r2.1 (exArg f 1) := ex _ _ _ hq.2
  have H : ∀ x ∈ exAt "Role" waTrace, ∀ y ∈ exAt "Role" waTrace, exKey (exArg x.1 0) = exKey (exArg y.1 0) → exArg x.1 1 = exArg y.1 1 := by decide
  have hres := H (g,n) hm (f,m) hf (ex_key_eq (hg.1.symm.trans hf'.1))
  exact hg.2.trans ((EqE.of_eq hres).trans hf'.2.symm)

theorem wa_data : exRun waDataS waDataT waPhaseN := by
  have h1 := wa_at_fst waEnc (exP exCA exCertI) (by decide) rfl (wa_wt rfl) (wa_wt rfl) wa_gen
  have h2 := wa_fn2_mod "sdec" waEnc waKc waProt (by simp [waWs,thy]) (by decide) (by decide) rfl (msr_destruct_eqs (wa_wt rfl) (wa_wt rfl)).2.2 h1
  have h3 := wa_at_snd exPan waEccSuffix (by decide) rfl (wa_wt rfl) (wa_wt rfl) h2
  have h4 := wa_at_snd exExp waCertPair (by decide) rfl (wa_wt rfl) (wa_wt rfl) h3
  have h5 := wa_at_fst exCertCData exSigC (by decide) rfl (wa_wt rfl) (wa_wt rfl) h4
  have h6 := wa_at_snd (exPub "14") waHashPair (by decide) rfl (wa_wt rfl) (wa_wt rfl) h5
  have h7 := wa_at_fst exHash exQc (by decide) rfl (wa_wt rfl) (wa_wt rfl) h6
  have h8 := wa_at_snd (exPub "GENERATE_AC") (exP offCID exDat) (by decide) rfl (wa_wt rfl) (wa_wt rfl) h7
  have h9 := wa_at_snd offCID exDat (by decide) rfl (wa_wt rfl) (wa_wt rfl) h8
  have h10 := wa_at_snd (exPub "EXCHANGE_RELAY_RESISTANCE_DATA") exUn (by decide) rfl (wa_wt rfl) (wa_wt rfl) h9
  have h11 := wa_at_fst exDr (exPub "Timing_Data") (by decide) rfl (wa_wt rfl) (wa_wt rfl) h10
  have h12 := wa_arc_base exAtc (by decide) rfl h11
  have h13 := wa_pub "IAD" h12
  have h14 := wa_pub "different" h13
  have h15 := wa_pub "0000" h14
  exact h15

theorem tc_acceptance_without_receive_shape : ∀ (σ : Subst) (ρ : Rule), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → (∃ a ∈ ρ.acts, a.symbol.name = "TerminalAccepts") ∧ ¬ (∃ p ∈ ρ.prems, p.symbol.name = "Recv") := by
  intro σ ρ h
  refine ⟨tc_modulo_equations_records_acceptance σ ρ h, ?_⟩
  rintro ⟨p, hp, hn⟩
  exact tc_modulo_equations_has_no_receive_premise σ ρ h p hp hn

theorem issuer_response_gate_rule_cases : ∀ (σ : Subst) (ρ : Rule) (S S' : List Fact), (ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) ∨ ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst σ)) → LStep thy.equations thy.sig thy.protocol S ρ S' → (∃ p ∈ S, p.symbol.name = "Recv") ∨ (∀ p ∈ ρ.prems, p.symbol.name ≠ "Recv") := by
  intro σ ρ S S' h hs
  rcases h with h | h
  · exact Or.inr (tc_modulo_equations_has_no_receive_premise σ ρ h)
  · exact Or.inl (arqc_step_has_receive_in_state σ ρ S S' h hs)

theorem arqc_not_tc_with_receive : ∀ (σ τ : Subst) (ρ : Rule), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst σ) → ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst τ) → False := by
  intro σ τ ρ ha ht
  obtain ⟨p, hp, hn⟩ := arqc_modulo_equations_requires_receive σ ρ ha
  exact tc_modulo_equations_has_no_receive_premise τ ρ ht p hp hn

theorem tc_acceptance_not_gated_by_recv_premise : ∀ (σ : Subst) (ρ : Rule) (S S' : List Fact), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → LStep thy.equations thy.sig thy.protocol S ρ S' → (∃ f ∈ S, f.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8") ∧ (∃ a ∈ ρ.acts, a.symbol.name = "TerminalAccepts") ∧ ¬ (∃ p ∈ ρ.prems, p.symbol.name = "Recv") := by
  intro σ ρ S S' h hs
  obtain ⟨hstate, hact⟩ := tc_step_uses_terminal_state_and_records_acceptance σ ρ S S' h hs
  exact ⟨hstate, hact, (tc_acceptance_without_receive_shape σ ρ h).2⟩

theorem terminal_commit_receive_or_offline_marker : ∀ (σ : Subst) (ρ : Rule), (ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) ∨ ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst σ)) → (∃ p ∈ ρ.prems, p.symbol.name = "Recv") ∨ (∃ a ∈ ρ.acts, a.symbol.name = "OfflineAuth") := by
  intro σ ρ h
  rcases h with h | h
  · right
    have hex : ∃ q ∈ rule_Terminal_Commits_TC_C8.acts, q.symbol.name = "OfflineAuth" := by
      exact @of_decide_eq_true _ Multiset.decidableExistsMultiset rfl
    obtain ⟨q,hq,hn⟩ := hex
    have hm : q.subst σ ∈ (rule_Terminal_Commits_TC_C8.subst σ).acts := by
      rw [Rule.subst_acts]
      exact Multiset.mem_map.mpr ⟨q,hq,rfl⟩
    obtain ⟨a,ha,he⟩ := h.2.2.1.symm.mem hm
    refine ⟨a,ha,?_⟩
    rw [← he.1, Fact.subst_symbol]
    exact hn
  · exact Or.inl (arqc_modulo_equations_requires_receive σ ρ h)

theorem terminal_commit_requires_response_iff_arqc_case : ∀ (σ : Subst) (ρ : Rule), (ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) ∨ ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst σ)) → ((∃ p ∈ ρ.prems, p.symbol.name = "Recv") ↔ ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst σ)) := by
  intro σ ρ h
  constructor
  · rintro ⟨p,hp,hn⟩
    exact h.elim (fun hc => (tc_modulo_equations_has_no_receive_premise σ ρ hc p hp hn).elim) id
  · exact arqc_modulo_equations_requires_receive σ ρ

theorem issuer_accepts_minimal_tc_audit : ∀ (σ : Subst) (ρ : Rule), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → (∃ a ∈ ρ.acts, a.symbol.name = "TerminalAccepts") ∧ (∃ a ∈ ρ.acts, a.symbol.name = "OfflineAuth") ∧ (∀ p ∈ ρ.prems, p.symbol.name ≠ "Recv") := by
  intro σ ρ h
  have ⟨ha, hp⟩ := tc_rule_structural_audit σ ρ h
  refine ⟨ha, ?_, hp⟩
  rcases terminal_commit_receive_or_offline_marker σ ρ (.inl h) with hr | ho
  · obtain ⟨p, hm, he⟩ := hr
    exact (hp p hm he).elim
  · exact ho

theorem tc_acceptance_and_offline_in_step_actions : ∀ (σ : Subst) (ρ : Rule) (acts : List Fact), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → ρ.acts = (acts : Multiset Fact) → (∃ a ∈ acts, a.symbol.name = "TerminalAccepts") ∧ (∃ a ∈ acts, a.symbol.name = "OfflineAuth") := by
  intro σ ρ acts he ha
  obtain ⟨⟨a, ham, han⟩, ⟨b, hbm, hbn⟩, _⟩ := issuer_accepts_minimal_tc_audit σ ρ he
  rw [ha] at ham hbm
  exact ⟨⟨a, Multiset.mem_coe.1 ham, han⟩, ⟨b, Multiset.mem_coe.1 hbm, hbn⟩⟩

theorem tc_step_offline_acceptance_audit : ∀ (σ : Subst) (ρ : Rule) (S S' acts : List Fact), ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) → LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = (acts : Multiset Fact) → (∃ f ∈ S, f.symbol.name = "Terminal_Sent_Transaction_to_Issuer_C8") ∧ (∃ a ∈ acts, a.symbol.name = "TerminalAccepts") ∧ (∃ a ∈ acts, a.symbol.name = "OfflineAuth") ∧ ¬ (∃ p ∈ ρ.prems, p.symbol.name = "Recv") := by
  intro σ ρ S S' acts he hs ha
  obtain ⟨hp, _, hn⟩ := tc_acceptance_not_gated_by_recv_premise σ ρ S S' he hs
  obtain ⟨ht, ho⟩ := tc_acceptance_and_offline_in_step_actions σ ρ acts he ha
  exact ⟨hp, ht, ho, hn⟩

theorem commit_step_response_or_offline_audit : ∀ (σ : Subst) (ρ : Rule) (S S' acts : List Fact), (ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) ∨ ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst σ)) → LStep thy.equations thy.sig thy.protocol S ρ S' → ρ.acts = (acts : Multiset Fact) → (∃ p ∈ S, p.symbol.name = "Recv") ∨ ((∃ a ∈ acts, a.symbol.name = "TerminalAccepts") ∧ (∃ a ∈ acts, a.symbol.name = "OfflineAuth")) := by
  intro σ ρ S S' acts hc hs ha
  rcases hc with ht | hr
  · exact .inr (tc_acceptance_and_offline_in_step_actions σ ρ acts ht ha)
  · exact .inl (arqc_step_has_receive_in_state σ ρ S S' hr hs)

theorem approval_premise_required_modulo_equations : ∀ {S S' : List Fact} {ri template : Rule} {approval : Fact}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig template → approval ∈ template.prems → ∃ f ∈ S, Fact.EqE thy.equations thy.sig f approval := by
  intro S S' ri template approval hstep hmatch hp
  obtain ⟨f, hf, he⟩ := hmatch.2.1.symm.mem hp
  exact ⟨f, hstep.mem_prem hf, he.symm⟩

theorem approval_premise_blocks_step_when_absent : ∀ {S S' : List Fact} {ri template : Rule} {approval : Fact}, ri.EqE thy.equations thy.sig template → approval ∈ template.prems → (∀ f ∈ S, ¬ Fact.EqE thy.equations thy.sig f approval) → ¬ LStep thy.equations thy.sig thy.protocol S ri S' := by
  intro S S' ri template approval hm hp ha hs
  obtain ⟨f, hf, he⟩ := approval_premise_required_modulo_equations hs hm hp
  exact ha f hf he

theorem tc_extra_validation_premise : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {approval : Fact}, ri.EqE thy.equations thy.sig { rule_Terminal_Commits_TC_C8.subst σ with prems := approval ::ₘ (rule_Terminal_Commits_TC_C8.subst σ).prems } → LStep thy.equations thy.sig thy.protocol S ri S' → approval.memE thy.equations thy.sig { f | f ∈ S } := by
  intro S S' ri σ approval hm hs
  obtain ⟨f, hf, he⟩ := approval_premise_required_modulo_equations (approval := approval) hs hm (by simp)
  exact ⟨f, hf, he.symm⟩

theorem validated_transaction_premise_preserves_payload : ∀ {S S' : List Fact} {ri template : Rule} {tx : Term}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig { template with prems := exF "ValidatedTransaction" false [tx] ::ₘ template.prems } → ∃ u, exF "ValidatedTransaction" false [u] ∈ S ∧ msrE tx u := by
  intro S S' ri template tx hs hm
  obtain ⟨f, hf, he⟩ := approval_premise_required_modulo_equations
    (approval := exF "ValidatedTransaction" false [tx]) hs hm (by simp)
  cases f with
  | mk s args =>
    obtain ⟨hSym, hArgs⟩ := he.symm
    change (⟨"ValidatedTransaction", false, 1⟩ : FactSymbol) = s at hSym
    change List.Forall₂ msrE [tx] args at hArgs
    subst s
    cases hArgs with
    | @cons _ u _ _ h hTail =>
      cases hTail
      exact ⟨u, hf, h⟩

theorem validated_transaction_invariant_at_commit : ∀ {S S' : List Fact} {ri template : Rule} {tx : Term} (P : Term → Prop), LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig { template with prems := exF "ValidatedTransaction" false [tx] ::ₘ template.prems } → (∀ a b, msrE a b → P b → P a) → (∀ u, exF "ValidatedTransaction" false [u] ∈ S → P u) → P tx := by
  intro S S' ri template tx P hs hm respect validated
  obtain ⟨u, hu, he⟩ := validated_transaction_premise_preserves_payload hs hm
  exact respect tx u he (validated u hu)

theorem validated_commit_excludes_decline_under_consistent_policy : ∀ {S S' : List Fact} {ri template : Rule} {tx : Term} (approval decline : Term → Prop), LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig { template with prems := exF "ValidatedTransaction" false [tx] ::ₘ template.prems } → (∀ a b, msrE a b → approval b → approval a) → (∀ u, exF "ValidatedTransaction" false [u] ∈ S → approval u) → (∀ u, approval u → ¬ decline u) → ¬ decline tx := by
  intro S S' ri template tx approval decline hs hm hclosed horigin hconsistent
  exact hconsistent tx (validated_transaction_invariant_at_commit approval hs hm hclosed horigin)

theorem tc_validation_guard_blocks_unapproved : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {tx : Term} (approved : Term → Prop), (∀ a b, msrE a b → approved b → approved a) → (∀ u, exF "ValidatedTransaction" false [u] ∈ S → approved u) → ¬ approved tx → ri.EqE thy.equations thy.sig { rule_Terminal_Commits_TC_C8.subst σ with prems := exF "ValidatedTransaction" false [tx] ::ₘ (rule_Terminal_Commits_TC_C8.subst σ).prems } → ¬ LStep thy.equations thy.sig thy.protocol S ri S' := by
  intro S S' ri σ tx approved hEqv hValid hNot hr hs
  exact hNot (validated_transaction_invariant_at_commit approved hs hr hEqv hValid)

theorem tc_validation_guard_excludes_declined : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {tx : Term} (approved declined : Term → Prop), (∀ a b, msrE a b → approved b → approved a) → (∀ u, exF "ValidatedTransaction" false [u] ∈ S → approved u) → (∀ u, declined u → ¬ approved u) → ri.EqE thy.equations thy.sig { rule_Terminal_Commits_TC_C8.subst σ with prems := exF "ValidatedTransaction" false [tx] ::ₘ (rule_Terminal_Commits_TC_C8.subst σ).prems } → LStep thy.equations thy.sig thy.protocol S ri S' → ¬ declined tx := by
  intro S S' ri σ tx approved declined he hv hc hr hs hd
  exact tc_validation_guard_blocks_unapproved approved he hv (hc tx hd) hr hs

theorem tc_guard_fact_has_transaction_equivalence : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {tx : Term}, (∀ u, exF "ValidatedTransaction" false [u] ∈ S → ¬ msrE tx u) → ri.EqE thy.equations thy.sig { rule_Terminal_Commits_TC_C8.subst σ with prems := exF "ValidatedTransaction" false [tx] ::ₘ (rule_Terminal_Commits_TC_C8.subst σ).prems } → ¬ LStep thy.equations thy.sig thy.protocol S ri S' := by
  intro S S' ri σ tx hn he hs
  obtain ⟨u, hu, heq⟩ := validated_transaction_premise_preserves_payload hs he
  exact hn u hu heq

theorem issuer_validation_symbol_preserved_by_equations : ∀ {f g : Fact}, exFE f g → (f.symbol.name = "ValidatedTransaction" ↔ g.symbol.name = "ValidatedTransaction") := by
  intro f g h
  rw [h.1]

theorem tc_guard_requires_matching_approval : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {tx : Term} (approved declined : Term → Prop), (∀ a b, msrE a b → approved b → approved a) → (∀ u, exF "ValidatedTransaction" false [u] ∈ S → approved u) → (∀ u, declined u → ¬ approved u) → ri.EqE thy.equations thy.sig { rule_Terminal_Commits_TC_C8.subst σ with prems := exF "ValidatedTransaction" false [tx] ::ₘ (rule_Terminal_Commits_TC_C8.subst σ).prems } → LStep thy.equations thy.sig thy.protocol S ri S' → (∃ u, exF "ValidatedTransaction" false [u] ∈ S ∧ msrE tx u) ∧ ¬ declined tx := by
  intro S S' ri σ tx approved declined stable trusted consistent guard step
  exact ⟨validated_transaction_premise_preserves_payload step guard, tc_validation_guard_excludes_declined approved declined stable trusted consistent guard step⟩

theorem tc_guard_excludes_equivalent_decline : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {tx u : Term} (approved declined : Term → Prop), (∀ v, exF "ValidatedTransaction" false [v] ∈ S → approved v) → (∀ a b, msrE a b → approved b → approved a) → (∀ a b, msrE a b → declined a → declined b) → (∀ v, approved v → ¬ declined v) → ri.EqE thy.equations thy.sig { rule_Terminal_Commits_TC_C8.subst σ with prems := exF "ValidatedTransaction" false [tx] ::ₘ (rule_Terminal_Commits_TC_C8.subst σ).prems } → LStep thy.equations thy.sig thy.protocol S ri S' → msrE u tx → ¬ declined u := by
  intro S S' ri σ tx u approved declined hstate happroved hdeclined hdisjoint he hs hu hd
  exact (tc_guard_requires_matching_approval approved declined happroved hstate (fun v hd' ha => hdisjoint v ha hd') he hs).2 (hdeclined u tx hu hd)

theorem tc_guard_requires_issuer_policy_for_equivalent_transaction : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {tx u : Term} (approved : Term → Prop), (∀ v, exF "ValidatedTransaction" false [v] ∈ S → approved v) → (∀ a b, msrE a b → approved b → approved a) → msrE u tx → ri.EqE thy.equations thy.sig { rule_Terminal_Commits_TC_C8.subst σ with prems := exF "ValidatedTransaction" false [tx] ::ₘ (rule_Terminal_Commits_TC_C8.subst σ).prems } → LStep thy.equations thy.sig thy.protocol S ri S' → approved u := by
  intro S S' ri σ tx u approved hstate hclosed hu he hs
  obtain ⟨v, hv, heq⟩ := validated_transaction_premise_preserves_payload hs he (tx := tx)
  exact hclosed u v (hu.trans heq) (hstate v hv)

theorem terminal_acceptance_template_origin : ∀ {r : Rule} {σ : Subst} {a : Fact}, r ∈ thy.protocol ∪ {freshRule} → a ∈ (r.subst σ).acts → a.symbol.name = "TerminalAccepts" → r = rule_Terminal_Commits_TC_C8 ∨ r = rule_Terminal_Commits_ARQC_C8 := by
  intro r σ a hr ha hname
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
  change b.symbol.name = "TerminalAccepts" at hname
  rcases hr with hr | hr
  · rcases Theory.mem_allRules.mp hr with hp | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩
    · have haudit : ∀ q ∈ msrRules, (∀ b ∈ q.acts, b.symbol.name ≠ "TerminalAccepts") ∨ q = rule_Terminal_Commits_TC_C8 ∨ q = rule_Terminal_Commits_ARQC_C8 := by
        intro q hq
        have hc : ∀ q ∈ msrRules, (q.name = "Terminal_Commits_TC_C8" ∧ q = rule_Terminal_Commits_TC_C8) ∨ (q.name = "Terminal_Commits_ARQC_C8" ∧ q = rule_Terminal_Commits_ARQC_C8) ∨ (∀ b ∈ q.acts, b.symbol.name ≠ "TerminalAccepts") := by
          simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false]
          intro q hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals first | (right; right; decide) | (left; exact ⟨rfl,rfl⟩) | (right; left; exact ⟨rfl,rfl⟩)
        rcases hc q hq with h | h | h
        · exact Or.inr (Or.inl h.2)
        · exact Or.inr (Or.inr h.2)
        · exact Or.inl h
      exact (haudit r ((msr_mem_rules r).mp hp)).resolve_left (fun h => h b hb hname)
    · simp [MD.out] at hb
    · have e : b = kFact (MD.x 0) := Multiset.mem_singleton.mp hb
      subst b
      contradiction
    · simp [MD.fresh] at hb
    · simp [MD.pub] at hb
    · simp [MD.fn] at hb
  · have e : r = freshRule := hr
    subst r
    simp [freshRule] at hb

theorem terminal_acceptance_step_origin : ∀ {S S' : List Fact} {ρ : Rule} {a : Fact}, LStep thy.equations thy.sig thy.protocol S ρ S' → a ∈ ρ.acts → a.symbol.name = "TerminalAccepts" → ∃ σ : Subst, σ.valuation thy.sig ∧ ((ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_TC_C8.subst σ) ∧ ¬ (∃ p ∈ ρ.prems, p.symbol.name = "Recv")) ∨ (ρ.EqE thy.equations thy.sig (rule_Terminal_Commits_ARQC_C8.subst σ) ∧ ∃ p ∈ S, p.symbol.name = "Recv")) := by
  intro S S' ρ a hs ha hn
  have hs' := hs
  obtain ⟨r, ⟨r₀, hr₀, σ, hσ, rfl⟩, _, he, _⟩ := hs'
  obtain ⟨b, hb, hab⟩ := he.2.2.1.mem ha
  have hbn : b.symbol.name = "TerminalAccepts" := (congrArg FactSymbol.name hab.1).symm.trans hn
  refine ⟨σ, hσ, ?_⟩
  rcases terminal_acceptance_template_origin hr₀ hb hbn with rfl | rfl
  · exact Or.inl ⟨he, fun ⟨p, hp, hpname⟩ => tc_modulo_equations_has_no_receive_premise σ ρ he p hp hpname⟩
  · exact Or.inr ⟨he, arqc_step_has_receive_in_state σ ρ S S' he hs⟩

theorem terminal_acceptance_run_origin : ∀ {S tr ns}, exRun S tr ns → ∀ {as : List Fact} {a : Fact}, as ∈ tr → a ∈ as → a.symbol.name = "TerminalAccepts" → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ ρ.acts = (as : Multiset Fact) ∧ (ρ.name = rule_Terminal_Commits_TC_C8.name ∨ ρ.name = rule_Terminal_Commits_ARQC_C8.name) := by
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts h hst hacts hnf ih =>
    intro as a has ha hn
    rw [List.mem_append, List.mem_singleton] at has
    rcases has with has | rfl
    · exact ih has ha hn
    · have ha' := Multiset.mem_coe.2 ha
      rw [← hacts] at ha'
      obtain ⟨σ, hσ, he | he⟩ := terminal_acceptance_step_origin hst ha' hn
      · exact ⟨_, _, _, hst, hacts, Or.inl he.1.1⟩
      · exact ⟨_, _, _, hst, hacts, Or.inr he.1.1⟩
  | fresh acts x h hst hacts hfx hns ih =>
    intro as a has ha hn
    rw [List.mem_append, List.mem_singleton] at has
    rcases has with has | rfl
    · exact ih has ha hn
    · have ha' := Multiset.mem_coe.2 ha
      rw [← hacts] at ha'
      obtain ⟨σ, hσ, he | he⟩ := terminal_acceptance_step_origin hst ha' hn
      · exact ⟨_, _, _, hst, hacts, Or.inl he.1.1⟩
      · exact ⟨_, _, _, hst, hacts, Or.inr he.1.1⟩

theorem terminal_acceptance_trace_origin : ∀ {n : Nat} {tr : Trace n} {A : Set Fact} {a : Fact}, thy.Traces tr → A ∈ tr.toList → a ∈ A → a.symbol.name = "TerminalAccepts" → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ set ρ.acts = A ∧ (ρ.name = rule_Terminal_Commits_TC_C8.name ∨ ρ.name = rule_Terminal_Commits_ARQC_C8.name) := by
  intro n tr A a ht hA ha hn
  obtain ⟨S, trl, ns, hr, hlist⟩ := (Theory.traces_iff_run thy tr).mp ht
  rw [hlist] at hA
  obtain ⟨as, has, rfl⟩ := List.mem_map.mp hA
  have ha' : a ∈ as := Multiset.mem_coe.mp ha
  obtain ⟨S₀, S₁, ρ, hst, hacts, hname⟩ := terminal_acceptance_run_origin hr has ha' hn
  exact ⟨S₀, S₁, ρ, hst, congrArg set hacts, hname⟩

theorem terminal_acceptance_trace_gate_audit : ∀ {n : Nat} {tr : Trace n} {A : Set Fact} {a : Fact}, thy.Traces tr → A ∈ tr.toList → a ∈ A → a.symbol.name = "TerminalAccepts" → (∃ f ∈ A, f.symbol.name = "OfflineAuth") ∨ (∃ S S' : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S ρ S' ∧ set ρ.acts = A ∧ ∃ p ∈ S, p.symbol.name = "Recv") := by
  intro n tr A a ht hA ha hn
  obtain ⟨S, S', ρ, hs, hacts, _⟩ := terminal_acceptance_trace_origin ht hA ha hn
  have ha' : a ∈ ρ.acts := by change a ∈ set ρ.acts; rwa [hacts]
  obtain ⟨σ, _, htc | harqc⟩ := terminal_acceptance_step_origin hs ha' hn
  · left
    have hm := terminal_commit_receive_or_offline_marker σ ρ (Or.inl htc.1)
    obtain ⟨f, hf, hn⟩ := hm.resolve_left htc.2
    refine ⟨f, ?_, hn⟩
    rw [← hacts]
    exact hf
  · exact Or.inr ⟨S, S', ρ, hs, hacts, harqc.2⟩

theorem terminal_acceptance_without_recv_is_offline : ∀ {S S' : List Fact} {ρ : Rule} {a : Fact}, LStep thy.equations thy.sig thy.protocol S ρ S' → a ∈ ρ.acts → a.symbol.name = "TerminalAccepts" → (∀ p ∈ S, p.symbol.name ≠ "Recv") → ∃ f ∈ ρ.acts, f.symbol.name = "OfflineAuth" := by
  intro S S' ρ a hs ha hn hnone
  obtain ⟨σ, _, htc | harqc⟩ := terminal_acceptance_step_origin hs ha hn
  · exact (issuer_accepts_minimal_tc_audit σ ρ htc.1).2.1
  · obtain ⟨p, hp, hn⟩ := harqc.2
    exact (hnone p hp hn).elim

theorem terminal_acceptance_step_exclusive_origin : ∀ {S S' : List Fact} {ρ : Rule} {a : Fact}, LStep thy.equations thy.sig thy.protocol S ρ S' → a ∈ ρ.acts → a.symbol.name = "TerminalAccepts" → ((∃ p ∈ ρ.prems, p.symbol.name = "Recv") ↔ ρ.name = rule_Terminal_Commits_ARQC_C8.name) := by
  intro S S' ρ a hs ha hn
  obtain ⟨σ, _, htc | harqc⟩ := terminal_acceptance_step_origin hs ha hn
  · have hname := htc.1.1
    change ρ.name = "Terminal_Commits_TC_C8" at hname
    rw [hname]
    exact iff_of_false htc.2 (by decide)
  · exact iff_of_true (arqc_modulo_equations_requires_receive σ ρ harqc.1) harqc.1.1

theorem terminal_acceptance_trace_without_offline_has_recv_premise : ∀ {n : Nat} {tr : Trace n} {A : Set Fact} {a : Fact}, thy.Traces tr → A ∈ tr.toList → a ∈ A → a.symbol.name = "TerminalAccepts" → (∀ f ∈ A, f.symbol.name ≠ "OfflineAuth") → ∃ S S' : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S ρ S' ∧ set ρ.acts = A ∧ ∃ p ∈ ρ.prems, p ∈ S ∧ p.symbol.name = "Recv" := by
  intro n tr A a ht hA ha hn hoff
  obtain ⟨S, S', ρ, hs, hacts, _⟩ := terminal_acceptance_trace_origin ht hA ha hn
  have ha' : a ∈ ρ.acts := by change a ∈ set ρ.acts; rwa [hacts]
  obtain ⟨σ, _, htc | harqc⟩ := terminal_acceptance_step_origin hs ha' hn
  · obtain ⟨f, hf, hfn⟩ := (issuer_accepts_minimal_tc_audit σ ρ htc.1).2.1
    exact (hoff f (hacts ▸ (show f ∈ set ρ.acts from hf)) hfn).elim
  · obtain ⟨p, hp, hpn⟩ := arqc_modulo_equations_requires_receive σ ρ harqc.1
    exact ⟨S, S', ρ, hs, hacts, p, hp, hs.mem_prem hp, hpn⟩

theorem terminal_acceptance_step_gate_audit : ∀ {S S' : List Fact} {ρ : Rule} {a : Fact}, LStep thy.equations thy.sig thy.protocol S ρ S' → a ∈ ρ.acts → a.symbol.name = "TerminalAccepts" → (∃ f ∈ ρ.acts, f.symbol.name = "OfflineAuth") ∨ (∃ p ∈ ρ.prems, p ∈ S ∧ p.symbol.name = "Recv") := by
  intro S S' ρ a hs ha hn
  obtain ⟨σ, _, htc | harqc⟩ := terminal_acceptance_step_origin hs ha hn
  · exact Or.inl (issuer_accepts_minimal_tc_audit σ ρ htc.1).2.1
  · obtain ⟨p, hp, hpn⟩ := arqc_modulo_equations_requires_receive σ ρ harqc.1
    exact Or.inr ⟨p, hp, hs.mem_prem hp, hpn⟩

theorem terminal_acceptance_trace_gate_exact : ∀ {n : Nat} {tr : Trace n} {A : Set Fact} {a : Fact}, thy.Traces tr → A ∈ tr.toList → a ∈ A → a.symbol.name = "TerminalAccepts" → (∃ f ∈ A, f.symbol.name = "OfflineAuth") ∨ (∃ S S' : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S ρ S' ∧ set ρ.acts = A ∧ ∃ p ∈ ρ.prems, p ∈ S ∧ p.symbol.name = "Recv") := by
  intro n tr A a ht hA ha hn
  obtain ⟨S, S', ρ, hs, hacts, _⟩ := terminal_acceptance_trace_origin ht hA ha hn
  have ha' : a ∈ ρ.acts := by change a ∈ set ρ.acts; rwa [hacts]
  rcases terminal_acceptance_step_gate_audit hs ha' hn with h | h
  · left
    rw [← hacts]
    exact h
  · exact Or.inr ⟨S, S', ρ, hs, hacts, h⟩

theorem issuer_accepts_trace_diagnostic : ¬ waHold lemma_issuer_accepts := by
    intro hh
    let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
    let θi := (θ.upd ⟨"t", .msg⟩ (exMsgDom waTxn (by decide) (by decide))).upd ⟨"i", .temp⟩ (exTimeDom 100)
    let θj := θi.upd ⟨"j", .temp⟩ (exTimeDom 99)
    have h := hh θ
    simp only [lemma_issuer_accepts, Formula.sat] at h
    specialize h (exMsgDom waTxn (by decide) (by decide)) (exTimeDom 100)
    have ha : waSat (exAtom "TerminalAccepts" [exMV "t"] "i") θi := by
      apply wa_here 99 waAccept
      · change tp 100 = tp ((99 : Nat) + 1)
        simp; grind
      · decide
      · rfl
    rcases h ha with hn | ⟨a, k, _, hk⟩
    · apply hn
      refine ⟨exTimeDom 99, ?_⟩
      change waSat (exAtom "IssuerDeclines" [exMV "t"] "j") θj
      apply wa_here 98 waDeclare
      · change tp 99 = tp ((98 : Nat) + 1)
        simp; grind
      · decide
      · rfl
    · exact wa_empty (f := exF "Compromise" false [exMV "A"]) (i := "k") (by decide) hk

theorem issuer_accepts_conditional_verdict : thy.Traces (Trace.ofLists waTrace) → thy.Admissible (Trace.ofLists waTrace) → ¬ thy.AllTraces lemma_issuer_accepts := by
    intro hTr hAdm hAll
    exact issuer_accepts_trace_diagnostic (hAll _ _ hTr hAdm)

theorem issuer_trace_eq_ok : waHold restriction_equal := by
    intro θ
    simp only [restriction_equal, Formula.sat]
    intro a b i h
    exact (wa_empty (f := exF "Eq" false [exMV "a", exMV "b"]) (i := "i") (by decide) h).elim

theorem issuer_trace_supported_ok : waHold restriction_supported_CVM := by
    intro θ
    simp only [restriction_supported_CVM, Formula.sat]
    intro pan i j h
    exact wa_empty (f := exF "SupportedCVM" false [exMV "PAN", exPub "OnlinePIN"]) (i := "i") (by decide) h.1

theorem issuer_trace_valid_ok : waHold restriction_valid_CVM := by
    intro θ a i h
    have h' : waSat (exAtom "ValidCVM" [exMV "CVM"] "i") ((θ.upd ⟨"CVM", .msg⟩ a).upd ⟨"i", .temp⟩ i) := h
    obtain ⟨n,g,_,hm,he⟩ := wa_occ h'
    have hh : ∀ p ∈ exAt "ValidCVM" waTrace, p.1 = exValid := by decide
    rw [show g = exValid from hh (g,n) hm] at he
    exact .inl (.inl ((Forall2.cons_iff _).mp he.2).1)

theorem issuer_trace_compatible_ok : waHold restriction_compatible_CVM := by
    intro θ a b i h
    have h' : waSat (exAtom "CompatibleCVM" [exMV "CVM1", exMV "CVM2"] "i") (((θ.upd ⟨"CVM1", .msg⟩ a).upd ⟨"CVM2", .msg⟩ b).upd ⟨"i", .temp⟩ i) := h
    obtain ⟨n,g,_,hm,he⟩ := wa_occ h'
    have hh : ∀ p ∈ exAt "CompatibleCVM" waTrace, p.1 = exCompCvm := by decide
    rw [show g = exCompCvm from hh (g,n) hm] at he
    exact .inl ((Forall2.cons_iff _).mp he.2).1

theorem issuer_accepts_supplied_trace : thy.Traces (Trace.ofLists waTrace) → ¬ thy.AllTraces lemma_issuer_accepts := by
    intro ht
    apply issuer_accepts_conditional_verdict ht
    intro φ hφ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact issuer_trace_eq_ok
    · exact wa_neq_ok
    · exact wa_once_ok
    · exact wa_role_ok
    · exact issuer_trace_valid_ok
    · exact issuer_trace_supported_ok
    · exact issuer_trace_compatible_ok

theorem issuer_accepts_excludes_supplied_trace : thy.AllTraces lemma_issuer_accepts → ¬ thy.Traces (Trace.ofLists waTrace) := by
    intro hall ht
    exact issuer_accepts_supplied_trace ht hall

theorem issuer_accepts_supplied_admissible : thy.Admissible (Trace.ofLists waTrace) := by
    intro φ hφ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact issuer_trace_eq_ok
    · exact wa_neq_ok
    · exact wa_once_ok
    · exact wa_role_ok
    · exact issuer_trace_valid_ok
    · exact issuer_trace_supported_ok
    · exact issuer_trace_compatible_ok

theorem issuer_offline_approval_policy_check : ∀ {S S' : List Fact} {ri template : Rule} {tx : Term} (approved declined : Term → Prop), LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig {template with prems := exF "ValidatedTransaction" false [tx] ::ₘ template.prems} → (∀ a b, msrE a b → approved b → approved a) → (∀ u, exF "ValidatedTransaction" false [u] ∈ S → approved u) → (∃ u, msrE tx u ∧ declined u) → (∀ u, approved u → ¬ declined u) → False := by
    intro S S' ri template tx approved declined hs he ha hv hd hc
    obtain ⟨u, hu, hdu⟩ := hd
    apply (validated_commit_excludes_decline_under_consistent_policy approved (fun t => ∃ u, msrE t u ∧ declined u) hs he ha hv ?_) ⟨u, hu, hdu⟩
    rintro t ht ⟨v, htv, hdv⟩
    exact hc v (ha v t htv.symm ht) hdv

theorem issuer_acceptance_defensive_gate : ∀ {n : Nat} {tr : Trace n}, thy.Traces tr → (∀ A ∈ tr.toList, ∀ f ∈ A, f.symbol.name ≠ "OfflineAuth") → ∀ A ∈ tr.toList, ∀ a ∈ A, a.symbol.name = "TerminalAccepts" → ∃ S S' : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S ρ S' ∧ set ρ.acts = A ∧ ∃ p ∈ ρ.prems, p ∈ S ∧ p.symbol.name = "Recv" := by
  intro n tr ht hno A hA a ha hname
  exact terminal_acceptance_trace_without_offline_has_recv_premise ht hA ha hname (hno A hA)

theorem issuer_guard_rules_out_matching_decline : ∀ {S S' : List Fact} {ri template : Rule} {tx u : Term} (approved declined : Term → Prop), LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig { template with prems := exF "ValidatedTransaction" false [tx] ::ₘ template.prems } → (∀ a b, msrE a b → approved b → approved a) → (∀ v, exF "ValidatedTransaction" false [v] ∈ S → approved v) → (∀ v, approved v → ¬ declined v) → msrE tx u → ¬ declined u := by
  intro S S' ri template tx u approved declined hs he hclosed hinv hpolicy htu hdu
  exact issuer_offline_approval_policy_check approved declined hs he hclosed hinv ⟨u, htu, hdu⟩ hpolicy

theorem issuer_approval_policy_separates_matching_actions : ∀ {tx ty : Term} (approved declined : Term → Prop), (∀ a b, msrE a b → approved a → approved b) → (∀ u, approved u → ¬ declined u) → approved tx → declined ty → ¬ msrE tx ty := by
  intro tx ty approved declined transport consistent ha hd he
  exact consistent ty (transport tx ty he ha) hd

theorem issuer_unary_action_payload : ∀ {n : Nat} {tr : Trace n} {s i : String} {θ : Valuation thy.sig} {t : Term}, (exAtom s [t] i).sat thy.equations thy.sig tr θ → ∃ u, exF s false [u] ∈ tr.at (θ.time i) ∧ msrE (t.subst θ.1) u := by
  intro n tr s i θ t h
  obtain ⟨_, ⟨g, hg, hs, hargs⟩⟩ := h
  cases g with
  | mk sym args =>
    change List.Forall₂ msrE [t.subst θ.1] args at hargs
    obtain ⟨u, tail, he, hnil, rfl⟩ := List.forall₂_cons_left_iff.mp hargs
    cases hnil
    change (⟨s,false,1⟩ : FactSymbol) = sym at hs
    subst sym
    exact ⟨u, hg, he⟩

theorem issuer_consistent_trace_policy_sufficient : ∀ {n : Nat} (tr : Trace n) (approved declined : Term → Prop), (∀ a b, msrE a b → approved a → approved b) → (∀ u, approved u → ¬ declined u) → (∀ q u, exF "TerminalAccepts" false [u] ∈ tr.at q → approved u) → (∀ q u, exF "IssuerDeclines" false [u] ∈ tr.at q → declined u) → lemma_issuer_accepts.holds thy.equations thy.sig tr := by
  intro n tr approved declined transport consistent accepts declines θ
  change ∀ t : Dom thy.sig .msg, ∀ i : Dom thy.sig .temp, _
  intro t i h
  left
  rintro ⟨j, hd⟩
  obtain ⟨a, ha, hea⟩ := issuer_unary_action_payload h
  obtain ⟨d, hd', hed⟩ := issuer_unary_action_payload hd
  apply issuer_approval_policy_separates_matching_actions approved declined transport consistent (accepts _ _ ha) (declines _ _ hd')
  have ea : msrE t.1 a := by
    simpa [Valuation.upd, Valuation.updSubst] using hea
  have ed : msrE t.1 d := by
    simpa [Valuation.upd, Valuation.updSubst] using hed
  exact ea.symm.trans ed

def issuer_require_validation : Formula :=
  .all ⟨"t",.msg⟩ (.all ⟨"i",.temp⟩ (.imp
    (exAtom "TerminalAccepts" [exMV "t"] "i")
    (.ex ⟨"k",.temp⟩ (.and (exAtom "ValidatedTransaction" [exMV "t"] "k") (.tplt "k" "i")))))
def issuer_validation_consistent : Formula :=
  .all ⟨"t",.msg⟩ (.all ⟨"i",.temp⟩ (.all ⟨"k",.temp⟩ (.all ⟨"j",.temp⟩ (.imp
    (exAtom "ValidatedTransaction" [exMV "t"] "k") (.not (exAtom "IssuerDeclines" [exMV "t"] "j"))))))
def issuer_validation_policy_theory : Theory :=
  { thy with restrictions := insert issuer_require_validation (insert issuer_validation_consistent thy.restrictions) }

theorem issuer_unary_action_valuation_congr : ∀ {n : Nat} (tr : Trace n) (s i x : String) (θ ψ : Valuation thy.sig), θ.1 ⟨x,.msg⟩ = ψ.1 ⟨x,.msg⟩ → θ.1 ⟨i,.temp⟩ = ψ.1 ⟨i,.temp⟩ → ((exAtom s [exMV x] i).sat thy.equations thy.sig tr θ ↔ (exAtom s [exMV x] i).sat thy.equations thy.sig tr ψ) := by
  intro n tr s i x θ ψ hx hi
  have ht : θ.time i = ψ.time i := Valuation.time_of_eq (hi.trans (ψ.temp_eq i))
  change (_ ∧ (exF s false [θ.1 ⟨x,.msg⟩]).memE thy.equations thy.sig (tr.at (θ.time i))) ↔ (_ ∧ (exF s false [ψ.1 ⟨x,.msg⟩]).memE thy.equations thy.sig (tr.at (ψ.time i)))
  rw [ht, hx]

theorem issuer_approval_policy_theory_verified : issuer_validation_policy_theory.AllTraces lemma_issuer_accepts := by
  intro n tr _ hadm θ
  have hreq := hadm issuer_require_validation (by simp [issuer_validation_policy_theory]) θ
  have hconsistent := hadm issuer_validation_consistent (by simp [issuer_validation_policy_theory]) θ
  change ∀ t : Dom thy.sig .msg, ∀ i : Dom thy.sig .temp, _
  intro t i haccept
  obtain ⟨k, hk, _⟩ := hreq t i haccept
  left
  rintro ⟨j, hdecline⟩
  apply hconsistent t i k j hk
  apply (issuer_unary_action_valuation_congr tr "IssuerDeclines" "j" "t" _ _ ?_ ?_).mp hdecline
  · rfl
  · rfl

theorem issuer_validation_policy_blocks_acceptance_without_validation : ∀ {n : Nat} (tr : Trace n), issuer_require_validation.holds thy.equations thy.sig tr → (∀ q u, exF "ValidatedTransaction" false [u] ∉ tr.at q) → ∀ (θ : Valuation thy.sig) (t : Dom thy.sig .msg) (i : Dom thy.sig .temp), ¬ (exAtom "TerminalAccepts" [exMV "t"] "i").sat thy.equations thy.sig tr ((θ.upd ⟨"t",.msg⟩ t).upd ⟨"i",.temp⟩ i) := by
  intro n tr hreq hnone θ t i ha
  have h := hreq θ
  obtain ⟨k, hk, _⟩ := h t i ha
  obtain ⟨u, hm, _⟩ := issuer_unary_action_payload hk
  exact hnone _ u hm

theorem issuer_validation_has_no_action_template : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ f ∈ r.acts, f.symbol.name ≠ "ValidatedTransaction" := by
  intro r hr
  change r ∈ thy.protocol ∨ r ∈ ({freshRule} : Set Rule) at hr
  rcases hr with h | h
  · rcases Theory.mem_allRules.mp h with h | rfl | rfl | rfl | rfl | ⟨g, _, rfl⟩
    · letI (r : Rule) : Decidable (∀ f ∈ r.acts, f.symbol.name ≠ "ValidatedTransaction") := Multiset.decidableForallMultiset
      have hAll : ∀ r ∈ msrRules, ∀ f ∈ r.acts, f.symbol.name ≠ "ValidatedTransaction" := by decide
      exact hAll r ((msr_mem_rules r).mp h)
    · simp [MD.out]
    · simp [MD.inn, kFact]
    · simp [MD.fresh]
    · simp [MD.pub]
    · simp [MD.fn]
  · obtain rfl := Set.mem_singleton_iff.mp h
    simp [freshRule]

theorem issuer_validation_has_no_step_action : ∀ {S S' : List Fact} {r : Rule}, LStep thy.equations thy.sig thy.protocol S r S' → ∀ a ∈ r.acts, a.symbol.name ≠ "ValidatedTransaction" := by
  intro S S' r h a ha
  obtain ⟨rr, ⟨tmpl, hm, σ, _, rfl⟩, _, he, _, _, _, _⟩ := h
  obtain ⟨f, hf, hef⟩ := he.2.2.1.mem ha
  rw [Rule.subst_acts, Multiset.mem_map] at hf
  obtain ⟨p, hp, rfl⟩ := hf
  have hsym := congrArg FactSymbol.name hef.1
  rw [hsym]
  exact issuer_validation_has_no_action_template tmpl hm p hp

theorem issuer_validation_has_no_run_action : ∀ {S tr ns}, exRun S tr ns → ∀ a ∈ tr, ∀ f ∈ a, f.symbol.name ≠ "ValidatedTransaction" := by
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts h hst hacts hnf ih =>
    intro a ha f hf
    rcases List.mem_append.mp ha with ha | ha
    · exact ih a ha f hf
    · obtain rfl := List.mem_singleton.mp ha
      exact issuer_validation_has_no_step_action hst f (hacts.symm ▸ Multiset.mem_coe.mpr hf)
  | fresh acts x h hst hacts hfx hns ih =>
    intro a ha f hf
    rcases List.mem_append.mp ha with ha | ha
    · exact ih a ha f hf
    · obtain rfl := List.mem_singleton.mp ha
      exact issuer_validation_has_no_step_action hst f (hacts.symm ▸ Multiset.mem_coe.mpr hf)

theorem issuer_validation_has_no_current_trace_action : ∀ {n : Nat} (tr : Trace n), thy.Traces tr → ∀ q u, exF "ValidatedTransaction" false [u] ∉ tr.at q := by
  intro n tr ht q u hm
  obtain ⟨i, hi, _, hf⟩ := hm
  have hi' : i < tr.toList.length := by simpa using hi
  have hav : tr[i] ∈ tr.toList := by
    rw [← Vector.getElem_toList hi']
    exact List.getElem_mem hi'
  obtain ⟨S, trl, ns, hrun, heq⟩ := (Theory.traces_iff_run thy tr).mp ht
  rw [heq] at hav
  obtain ⟨a, ha, haeq⟩ := List.mem_map.mp hav
  rw [← haeq] at hf
  have hp : exF "ValidatedTransaction" false [u] ∈ a := Multiset.mem_coe.mp hf
  exact issuer_validation_has_no_run_action hrun a ha _ hp rfl

theorem issuer_approval_policy_needs_validation_producer : ∀ {n : Nat} (tr : Trace n), issuer_validation_policy_theory.Traces tr → issuer_validation_policy_theory.Admissible tr → ∀ (θ : Valuation thy.sig) (t : Dom thy.sig .msg) (i : Dom thy.sig .temp), ¬ (exAtom "TerminalAccepts" [exMV "t"] "i").sat thy.equations thy.sig tr ((θ.upd ⟨"t",.msg⟩ t).upd ⟨"i",.temp⟩ i) := by
  intro n tr htr hadm
  have hreq := hadm issuer_require_validation (by simp [issuer_validation_policy_theory])
  exact issuer_validation_policy_blocks_acceptance_without_validation tr hreq (issuer_validation_has_no_current_trace_action tr htr)

theorem issuer_approval_policy_unexecutable_with_unchanged_rules : ¬ issuer_validation_policy_theory.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) := by
  rintro ⟨n, tr, htr, hadm, hh⟩
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  obtain ⟨t, i, h⟩ := hh θ
  exact issuer_approval_policy_needs_validation_producer tr htr hadm θ t i h

theorem issuer_original_has_successful_acceptance : thy.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) := by
  obtain ⟨S, hr⟩ := ex_complete_run
  refine ⟨_, _, Theory.traces_of_run hr, ex_admissible, ?_⟩
  intro θ
  change ∃ t : Dom thy.sig .msg, ∃ i : Dom thy.sig .temp, _
  refine ⟨exMsgDom exTxn (by decide) rfl, exTimeDom (((exTrace.length - 1 : Nat) : Rat) + 1), ?_⟩
  apply ex_here (exTrace.length - 1) (exF "TerminalAccepts" false [exTxn])
  · rfl
  · decide
  · rfl

theorem issuer_policy_restriction_alone_changes_acceptance_reachability : let p := Formula.ex ⟨"t",.msg⟩ (Formula.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i")); thy.ExistsTrace p ∧ ¬ issuer_validation_policy_theory.ExistsTrace p := by
  exact ⟨issuer_original_has_successful_acceptance, issuer_approval_policy_unexecutable_with_unchanged_rules⟩

theorem issuer_validation_safety_and_liveness_audit : let acceptance := Formula.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i")); issuer_validation_policy_theory.AllTraces lemma_issuer_accepts ∧ thy.ExistsTrace acceptance ∧ ¬ issuer_validation_policy_theory.ExistsTrace acceptance := by
  exact ⟨issuer_approval_policy_theory_verified, issuer_policy_restriction_alone_changes_acceptance_reachability⟩

theorem issuer_repair_acceptance_requires_validation_event : ∀ {n : Nat} (tr : Trace n), issuer_require_validation.holds thy.equations thy.sig tr → (Formula.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))).holds thy.equations thy.sig tr → ∃ q u, exF "ValidatedTransaction" false [u] ∈ tr.at q := by
  classical
  intro n tr hpolicy haccept
  by_contra hn
  have hno : ∀ q u, exF "ValidatedTransaction" false [u] ∉ tr.at q := fun q u hm => hn ⟨q,u,hm⟩
  let θ : Valuation thy.sig := ⟨Subst.ofList [], Subst.valuation_ofList [] (by simp)⟩
  obtain ⟨t,i,hi⟩ := haccept θ
  exact issuer_validation_policy_blocks_acceptance_without_validation tr hpolicy hno θ t i hi

theorem issuer_repair_accepting_trace_is_not_original : ∀ {n : Nat} (tr : Trace n), issuer_require_validation.holds thy.equations thy.sig tr → (Formula.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))).holds thy.equations thy.sig tr → ¬ thy.Traces tr := by
  intro n tr hp ha htr
  obtain ⟨q,u,hu⟩ := issuer_repair_acceptance_requires_validation_event tr hp ha
  exact issuer_validation_has_no_current_trace_action tr htr q u hu

theorem issuer_validation_repair_checklist : issuer_validation_policy_theory.AllTraces lemma_issuer_accepts ∧ ¬ issuer_validation_policy_theory.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) := by
  exact ⟨issuer_approval_policy_theory_verified, issuer_approval_policy_unexecutable_with_unchanged_rules⟩

theorem issuer_repair_preserves_acceptance_only_with_protocol_change : (∀ r : Rule, r ∈ issuer_validation_policy_theory.rules ↔ r ∈ thy.rules) ∧ thy.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) ∧ ¬ issuer_validation_policy_theory.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) := by
  exact ⟨fun _ => Iff.rfl, issuer_original_has_successful_acceptance, issuer_approval_policy_unexecutable_with_unchanged_rules⟩

theorem issuer_validation_repair_requires_rule_with_validation_action : ∀ {T : Theory}, T.equations = thy.equations → T.sig = thy.sig → T.protocol = thy.protocol → issuer_require_validation ∈ T.restrictions → ¬ T.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) := by
  intro T he hs hp hv hex
  obtain ⟨n, tr, ht, ha, haccept⟩ := hex
  have hvalid := ha _ hv
  have horig : thy.Traces tr := by simpa only [Theory.Traces, he, hs, hp] using ht
  exact issuer_repair_accepting_trace_is_not_original tr (by simpa only [he, hs] using hvalid) (by simpa only [he, hs] using haccept) horig

theorem issuer_policy_sufficient_on_all_admissible_traces : ∀ (T : Theory) (approved declined : Term → Prop), T.equations = thy.equations → T.sig = thy.sig → (∀ a b, msrE a b → approved a → approved b) → (∀ u, approved u → ¬ declined u) → (∀ n (tr : Trace n), T.Traces tr → T.Admissible tr → (∀ q u, exF "TerminalAccepts" false [u] ∈ tr.at q → approved u) ∧ (∀ q u, exF "IssuerDeclines" false [u] ∈ tr.at q → declined u)) → T.AllTraces lemma_issuer_accepts := by
  intro T approved declined he hs hmod hsep hpolicy n tr hr ha
  obtain ⟨hacc, hdec⟩ := hpolicy n tr hr ha
  exact he ▸ hs ▸ issuer_consistent_trace_policy_sufficient tr approved declined hmod hsep hacc hdec

theorem issuer_validation_restrictions_sufficient_for_any_repaired_protocol : ∀ (T : Theory), T.equations = thy.equations → T.sig = thy.sig → issuer_require_validation ∈ T.restrictions → issuer_validation_consistent ∈ T.restrictions → T.AllTraces lemma_issuer_accepts := by
  intro T he hs hreq hcon n tr _ hadm θ
  have hreq' : issuer_require_validation.holds thy.equations thy.sig tr := by simpa only [he, hs] using hadm _ hreq
  have hcon' : issuer_validation_consistent.holds thy.equations thy.sig tr := by simpa only [he, hs] using hadm _ hcon
  revert θ
  rw [he, hs]
  intro θ
  change ∀ t : Dom thy.sig .msg, ∀ i : Dom thy.sig .temp, _
  intro t i haccept
  obtain ⟨k, hk, _⟩ := hreq' θ t i haccept
  left
  rintro ⟨j, hdecline⟩
  apply hcon' θ t i k j hk
  exact (issuer_unary_action_valuation_congr tr "IssuerDeclines" "j" "t" _ _ rfl rfl).mp hdecline

theorem issuer_validation_nonvacuous_repair_changes_protocol : ∀ {T : Theory}, T.equations = thy.equations → T.sig = thy.sig → issuer_require_validation ∈ T.restrictions → T.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) → T.protocol ≠ thy.protocol := by
  intro T he hs hv hw hp
  exact issuer_validation_repair_requires_rule_with_validation_action he hs hp hv hw

theorem issuer_validation_verified_repair_preserving_acceptance_changes_protocol : ∀ (T : Theory), T.equations = thy.equations → T.sig = thy.sig → issuer_require_validation ∈ T.restrictions → issuer_validation_consistent ∈ T.restrictions → T.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) → T.AllTraces lemma_issuer_accepts ∧ T.protocol ≠ thy.protocol := by
  intro T he hs hreq hcon hacc
  exact ⟨issuer_validation_restrictions_sufficient_for_any_repaired_protocol T he hs hreq hcon, issuer_validation_nonvacuous_repair_changes_protocol he hs hreq hacc⟩

theorem issuer_answer_run : exRun waAnsS waAnsT waPhaseN := by
    have hp : waWs "pair" 2 := (msr_mem_sig _).2 (by decide)
    have hm : waWs "MAC" 2 := (msr_mem_sig _).2 (by decide)
    have h1 := wa_fn2 "pair" exIad exHash hp (by decide) (by decide) rfl wa_data
    have h2 := wa_fn2 "pair" exCvm waA1 hp (by decide) (by decide) rfl h1
    have h3 := wa_fn2 "pair" exAtc waA2 hp (by decide) (by decide) rfl h2
    have h4 := wa_fn2 "pair" offCID waA3 hp (by decide) (by decide) rfl h3
    have h5 := wa_fn2 "pair" exDr waA4 hp (by decide) (by decide) rfl h4
    have h6 := wa_fn2 "pair" exUn waA5 hp (by decide) (by decide) rfl h5
    have h7 := wa_fn2 "pair" exDat waA6 hp (by decide) (by decide) rfl h6
    have h8 := wa_fn2 "pair" exZeros waA7 hp (by decide) (by decide) rfl h7
    have h9 := wa_fn2 "MAC" waKi waA8 hm (by decide) (by decide) rfl h8
    have h10 := wa_fn2 "pair" waBad waIadMac hp (by decide) (by decide) rfl h9
    have h11 := wa_fn2 "pair" exZeros waB1 hp (by decide) (by decide) rfl h10
    have h12 := wa_fn2 "MAC" waKi waB2 hm (by decide) (by decide) rfl h11
    have h13 := wa_fn2 "pair" exIad waB3 hp (by decide) (by decide) rfl h12
    have h14 := wa_fn2 "pair" waBad waB4 hp (by decide) (by decide) rfl h13
    have h15 := wa_fn2 "pair" exCvm waB5 hp (by decide) (by decide) rfl h14
    have h16 := wa_fn2 "pair" exAtc waB6 hp (by decide) (by decide) rfl h15
    have h17 := wa_fn2 "pair" offCID waB7 hp (by decide) (by decide) rfl h16
    exact wa_in waAnswer (by decide) rfl h17

theorem terminal_existing_trace_one_card : ∀ {θ : Valuation thy.sig} {i j : String}, waSat (exAtom "OneCard" [] i) θ → waSat (exAtom "OneCard" [] j) θ → θ.time i = θ.time j := by
  intro θ i j hi hj
  obtain ⟨m,f,hm,hf,_⟩ := wa_occ hi
  obtain ⟨n,g,hn,hg,_⟩ := wa_occ hj
  have hc : exAt "OneCard" waTrace = [(exOneC,37)] := by decide
  change (f,m) ∈ exAt "OneCard" waTrace at hf
  change (g,n) ∈ exAt "OneCard" waTrace at hg
  rw [hc] at hf hg
  simp only [List.mem_singleton, Prod.mk.injEq] at hf hg
  rw [Valuation.time_of_eq hm, Valuation.time_of_eq hn, hf.2, hg.2]

theorem terminal_existing_trace_running_mismatch : ∀ {θ : Valuation thy.sig} {i : String} {t u v : Term}, t.subst θ.1 = exPan → ¬ waSat (exAtom "Running" [t,u,v] i) θ := by
  intro θ i t u v ht h
  obtain ⟨n,g,_,hg,he⟩ := wa_occ h
  have hc : exAt "Running" waTrace = [(exF "Running" false [exTerminal,exIssuer,exP (exPub "Terminal") (exP (exPub "Issuer") waTxn)],94)] := by decide
  change (g,n) ∈ exAt "Running" waTrace at hg
  rw [hc] at hg
  simp only [List.mem_singleton, Prod.mk.injEq] at hg
  rw [hg.1] at he
  have harg := he.2
  change List.Forall₂ exE [t.subst θ.1,u.subst θ.1,v.subst θ.1] [exTerminal,exIssuer,exP (exPub "Terminal") (exP (exPub "Issuer") waTxn)] at harg
  have ha := (TamarinLib.Forall2.cons_iff _).1 harg |>.1
  rw [ht] at ha
  have hprobe := ex_probe_eq (.fresh "pan") [] ha
  change true = false at hprobe
  contradiction

theorem terminal_existing_trace_diagnostic : ¬ waHold lemma_auth_to_terminal_minimal := by
  intro h
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  have h' := h θ
  simp only [lemma_auth_to_terminal_minimal, Formula.sat] at h'
  let dT := exMsgDom (exPub "Terminal") (by decide) (by decide)
  let dP := exMsgDom exPan (by decide) (by decide)
  let dr := exMsgDom (exPub "Card") (by decide) (by decide)
  let dt := exMsgDom waTxn (by decide) (by decide)
  let di := exTimeDom (((99 : Nat) : Rat) + 1)
  specialize h' dT dP dr dt di
  have hout := h' (by
    constructor
    · intro a b hab
      exact terminal_existing_trace_one_card hab.1 hab.2
    · apply wa_here 99 (exF "Commit" false [exPub "Terminal",exPan,exP (exPub "Card") (exP (exPub "Terminal") waTxn)])
      · rfl
      · decide
      · rfl)
  rcases hout with ⟨j,hj⟩ | ⟨A,k,_,hk⟩
  · exact terminal_existing_trace_running_mismatch (t := exMV "P") (u := exMV "T") (v := exP (exMV "r") (exP (exPub "Terminal") (exMV "t"))) (i := "j") (by rfl) hj
  · exact wa_empty (f := exF "Compromise" false [exMV "A"]) (i := "k") (by decide) hk

theorem issuer_nocopy_response_independent_of_iad : ∀ (σ τ : Subst), (∀ v : Var, v ≠ ⟨"IAD", .msg⟩ → σ v = τ v) → ∀ f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs, (f.subst σ).args[5]? = (f.subst τ).args[5]? := by
  intro σ τ h f hf
  simp only [rule_Issuer_Receives_NoCopyIAD_AC, Multiset.mem_coe, List.mem_singleton] at hf
  subst f
  simp only [Fact.subst_args, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Term.subst_app', Term.subst_var', Term.subst_const', h ⟨"MK", .fresh⟩ (by decide), h ⟨"ATC", .msg⟩ (by decide), h ⟨"X", .msg⟩ (by decide), h ⟨"AIP", .msg⟩ (by decide)]

theorem issuer_nocopy_record_equality_requires_iad_equality : ∀ (σ τ : Subst) (f : Fact), f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (f.subst σ).args[2]? = (f.subst τ).args[2]? → σ ⟨"IAD", .msg⟩ = τ ⟨"IAD", .msg⟩ := by
  intro σ τ f hf he
  simp only [rule_Issuer_Receives_NoCopyIAD_AC, Multiset.mem_coe, List.mem_singleton] at hf
  subst f
  simp only [Fact.subst_args, List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Term.subst_app', Term.subst_var', Term.subst_const', Option.some.injEq, Term.app.injEq, List.cons.injEq, and_self, and_true, true_and, eq_self] at he
  tauto

theorem issuer_agreement_pair_second : ∀ {a b c d : Term}, msrWT a → msrWT b → msrWT c → msrWT d → msrE (msrPair a b) (msrPair c d) → msrE b d := by
  intro a b c d ha hb hc hd h
  have w (x y : Term) (hx : msrWT x) (hy : msrWT y) : (msrSnd (msrPair x y)).wellSorted thy.sig := by
    have hp : (⟨"pair",2⟩ : FunctionSymbol) ∈ thy.sig.symbols := by simp [thy]
    have hs : (⟨"snd",1⟩ : FunctionSymbol) ∈ thy.sig.symbols := by simp [thy]
    simp [msrSnd, msrPair, Term.wellSorted, hp, hs, hx.1, hx.2, hy.1, hy.2]
  exact (msr_destruct_eqs ha hb).2.1.symm.trans ((EqE.app ⟨"snd", 1⟩ (.cons h .nil) (w a b ha hb) (w c d hc hd)).trans (msr_destruct_eqs hc hd).2.1)

theorem issuer_agreement_pair_first : ∀ {a b c d : Term}, msrWT a → msrWT b → msrWT c → msrWT d → msrE (msrPair a b) (msrPair c d) → msrE a c := by
  intro a b c d ha hb hc hd h
  have w (x y : Term) (hx : msrWT x) (hy : msrWT y) : (msrFst (msrPair x y)).wellSorted thy.sig := by
    have hp : (⟨"pair",2⟩ : FunctionSymbol) ∈ thy.sig.symbols := by simp [thy]
    have hs : (⟨"fst",1⟩ : FunctionSymbol) ∈ thy.sig.symbols := by simp [thy]
    simp [msrFst, msrPair, Term.wellSorted, hp, hs, hx.1, hx.2, hy.1, hy.2]
  exact (msr_destruct_eqs ha hb).1.symm.trans ((EqE.app ⟨"fst", 1⟩ (.cons h .nil) (w a b ha hb) (w c d hc hd)).trans (msr_destruct_eqs hc hd).1)

theorem issuer_agreement_pair_components : ∀ {a b c d : Term}, msrWT a → msrWT b → msrWT c → msrWT d → (msrE (msrPair a b) (msrPair c d) ↔ msrE a c ∧ msrE b d) := by
  intro a b c d ha hb hc hd
  constructor
  · intro h
    exact ⟨issuer_agreement_pair_first ha hb hc hd h, issuer_agreement_pair_second ha hb hc hd h⟩
  · rintro ⟨h₁,h₂⟩
    have hp : (⟨"pair",2⟩ : FunctionSymbol) ∈ thy.sig.symbols := by simp [thy]
    exact EqE.app ⟨"pair",2⟩ (.cons h₁ (.cons h₂ .nil)) (by simp [Term.wellSorted, hp, ha.1, ha.2, hb.1, hb.2]) (by simp [Term.wellSorted, hp, hc.1, hc.2, hd.1, hd.2])

theorem issuer_agreement_pair_components_of_wt : ∀ {a b c d : Term}, msrWT (msrPair a b) → msrWT (msrPair c d) → (msrE (msrPair a b) (msrPair c d) ↔ msrE a c ∧ msrE b d) := by
  intro a b c d h₁ h₂
  exact issuer_agreement_pair_components (msr_wt_args h₁ a (by simp)) (msr_wt_args h₁ b (by simp)) (msr_wt_args h₂ c (by simp)) (msr_wt_args h₂ d (by simp))

theorem issuer_agreement_pair_tail_wt : ∀ {a b c d : Term}, msrWT (msrPair a b) → msrWT (msrPair c d) → msrE (msrPair a b) (msrPair c d) → msrWT b ∧ msrWT d ∧ msrE b d := by
  intro a b c d ha hc he
  exact ⟨msr_wt_args ha b (by simp), msr_wt_args hc d (by simp), ((issuer_agreement_pair_components_of_wt ha hc).1 he).2⟩

theorem issuer_nocopy_record_agreement_requires_iad_agreement : ∀ (σ τ : Subst) (f : Fact), σ.wellSorted thy.sig → τ.wellSorted thy.sig → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → List.Forall₂ msrE (f.subst σ).args (f.subst τ).args → msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) := by
  intro σ τ f hσ hτ hf he
  have hmem : rule_Issuer_Receives_NoCopyIAD_AC ∈ thy.rules := (msr_mem_rules _).2 (by simp [msrRules])
  have cert := (msr_cert_all _ hmem).1 f (Multiset.mem_add.2 (Or.inr hf))
  have w (ρ : Subst) (hρ : ρ.wellSorted thy.sig) : ∀ u ∈ f.args, msrWT (u.subst ρ) := fun u hu => msr_wt_sub hρ (msr_wf_sound _ _ (cert u hu)).1
  have wσ := w σ hσ
  have wτ := w τ hτ
  simp only [rule_Issuer_Receives_NoCopyIAD_AC, Multiset.mem_coe, List.mem_singleton] at hf
  subst f
  simp only [Fact.subst_args, List.map_cons, List.map_nil, Forall2.cons_iff, Forall2.nil_iff] at he
  have h0 := he.2.2.1
  have wsσ : msrWT _ := wσ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have wsτ : msrWT _ := wτ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wsσ wsτ h0
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wa wb e
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wa wb e
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wa wb e
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wa wb e
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wa wb e
  exact ((issuer_agreement_pair_components_of_wt wa wb).1 e).1

theorem issuer_nocopy_fact_agreement_requires_iad_agreement : ∀ (σ τ : Subst) (f : Fact), σ.wellSorted thy.sig → τ.wellSorted thy.sig → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → exFE (f.subst σ) (f.subst τ) → msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) := by
  intro σ τ f hσ hτ hf he
  exact issuer_nocopy_record_agreement_requires_iad_agreement σ τ f hσ hτ hf he.2

theorem issuer_nocopy_response_scope_audit : ∀ (σ τ : Subst) (f : Fact), σ.wellSorted thy.sig → τ.wellSorted thy.sig → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (∀ v : Var, v ≠ ⟨"IAD", .msg⟩ → σ v = τ v) → ((f.subst σ).args[5]? = (f.subst τ).args[5]?) ∧ (exFE (f.subst σ) (f.subst τ) → msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩)) := by
  intro σ τ f hσ hτ hf h
  exact ⟨issuer_nocopy_response_independent_of_iad σ τ h f hf, issuer_nocopy_fact_agreement_requires_iad_agreement σ τ f hσ hτ hf⟩

theorem issuer_nocopy_response_scope_distinguishes_fact_agreement : ∀ (σ τ : Subst) (f : Fact), σ.wellSorted thy.sig → τ.wellSorted thy.sig → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (∀ v : Var, v ≠ ⟨"IAD", .msg⟩ → σ v = τ v) → ¬ msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) → (f.subst σ).args[5]? = (f.subst τ).args[5]? ∧ ¬ exFE (f.subst σ) (f.subst τ) := by
  intro σ τ f hσ hτ hf h he
  obtain ⟨hResponse, hIAD⟩ := issuer_nocopy_response_scope_audit σ τ f hσ hτ hf h
  exact ⟨hResponse, fun hFact => he (hIAD hFact)⟩

theorem issuer_full_record_binding : ∀ {domain tx₁ tx₂ : Term}, msrWT domain → msrWT tx₁ → msrWT tx₂ → msrE (msrPair domain tx₁) (msrPair domain tx₂) → msrE tx₁ tx₂ := by
  intro domain tx₁ tx₂ hd h₁ h₂ h
  exact issuer_agreement_pair_second hd h₁ hd h₂ h

theorem issuer_full_payload_binding_preserves_iad : ∀ (σ τ : Subst) (f : Fact) (domain : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT domain → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → msrE (msrPair domain (exArg (f.subst σ) 2)) (msrPair domain (exArg (f.subst τ) 2)) → msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) := by
  intro σ τ f domain hσ hτ hd hf he
  have hmem : rule_Issuer_Receives_NoCopyIAD_AC ∈ thy.rules := (msr_mem_rules _).2 (by simp [msrRules])
  have cert := (msr_cert_all _ hmem).1 f (Multiset.mem_add.2 (Or.inr hf))
  have w (ρ : Subst) (hρ : ρ.wellSorted thy.sig) : ∀ u ∈ f.args, msrWT (u.subst ρ) := fun u hu => msr_wt_sub hρ (msr_wf_sound _ _ (cert u hu)).1
  have wσ := w σ hσ
  have wτ := w τ hτ
  simp only [rule_Issuer_Receives_NoCopyIAD_AC, Multiset.mem_coe, List.mem_singleton] at hf
  subst f
  have wsσ := wσ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have wsτ := wτ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h0 := issuer_full_record_binding hd wsσ wsτ he
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wsσ wsτ h0
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wa wb e
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wa wb e
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wa wb e
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wa wb e
  obtain ⟨wa,wb,e⟩ := issuer_agreement_pair_tail_wt wa wb e
  exact ((issuer_agreement_pair_components_of_wt wa wb).1 e).1

theorem issuer_full_payload_guard_rejects_iad_disagreement : ∀ (σ τ : Subst) (f : Fact) (domain : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT domain → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → ¬ msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) → ¬ msrE (msrPair domain (exArg (f.subst σ) 2)) (msrPair domain (exArg (f.subst τ) 2)) := by
  intro σ τ f domain hσ hτ hd hf hdiff he
  exact hdiff (issuer_full_payload_binding_preserves_iad σ τ f domain hσ hτ hd hf he)

theorem issuer_tagged_payload_guard_preserves_domain : ∀ {d₁ d₂ tx₁ tx₂ : Term}, msrWT d₁ → msrWT tx₁ → msrWT d₂ → msrWT tx₂ → msrE (msrPair d₁ tx₁) (msrPair d₂ tx₂) → msrE d₁ d₂ ∧ msrE tx₁ tx₂ := by
  intro d₁ d₂ tx₁ tx₂ hd₁ ht₁ hd₂ ht₂ he
  exact (issuer_agreement_pair_components hd₁ ht₁ hd₂ ht₂).1 he

theorem issuer_full_payload_guard_characterization : ∀ {d x y : Term}, msrWT d → msrWT x → msrWT y → (msrE (msrPair d x) (msrPair d y) ↔ msrE x y) := by
  intro d x y hd hx hy
  rw [issuer_agreement_pair_components hd hx hd hy]
  exact ⟨And.right, fun h => ⟨EqE.refl d, h⟩⟩

theorem issuer_guard_transfers_running_agreement : ∀ {p p' b b' role domain recorded authenticated : Term}, msrWT role → msrWT domain → msrWT recorded → msrWT authenticated → msrE p p' → msrE b b' → msrE (msrPair domain recorded) (msrPair domain authenticated) → exFE (exF "Running" false [p,b,msrPair role (msrPair (exPub "Issuer") recorded)]) (exF "Running" false [p',b',msrPair role (msrPair (exPub "Issuer") authenticated)]) := by
  intro p p' b b' role domain recorded authenticated hrole hd hr ha hp hb hg
  have htx : msrE recorded authenticated := (issuer_full_payload_guard_characterization hd hr ha).1 hg
  have pairWT : ∀ {x y}, msrWT x → msrWT y → msrWT (msrPair x y) := by
    intro x y hx hy
    simp [msrWT, msrPair, Term.wellSorted, thy] at hx hy ⊢
    exact ⟨⟨hx.2,hx.1⟩,⟨hy.2,hy.1⟩⟩
  have hi : msrWT (exPub "Issuer") := ⟨by simp, rfl⟩
  have hh : msrE (msrPair (exPub "Issuer") recorded) (msrPair (exPub "Issuer") authenticated) :=
    EqE.app _ (.cons (EqE.refl _) (.cons htx .nil)) (pairWT hi hr).1 (pairWT hi ha).1
  have he : msrE (msrPair role (msrPair (exPub "Issuer") recorded)) (msrPair role (msrPair (exPub "Issuer") authenticated)) :=
    EqE.app _ (.cons (EqE.refl _) (.cons hh .nil)) (pairWT hrole (pairWT hi hr)).1 (pairWT hrole (pairWT hi ha)).1
  exact ⟨rfl, .cons hp (.cons hb (.cons he .nil))⟩

theorem issuer_nocopy_checked_record_payload_binding : ∀ (σ τ : Subst) (f : Fact) (domain : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT domain → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (∀ v, v ≠ ⟨"IAD", .msg⟩ → σ v = τ v) → (f.subst σ).args[5]? = (f.subst τ).args[5]? ∧ (msrE (msrPair domain (exArg (f.subst σ) 2)) (msrPair domain (exArg (f.subst τ) 2)) ↔ msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩)) := by
  intro σ τ f domain hσ hτ hd hf h
  refine ⟨issuer_nocopy_response_independent_of_iad σ τ h f hf, ⟨issuer_full_payload_binding_preserves_iad σ τ f domain hσ hτ hd hf, ?_⟩⟩
  intro hiad
  have hs : ∀ v, msrE (σ v) (τ v) := by
    intro v
    by_cases he : v = ⟨"IAD", .msg⟩
    · simpa only [he] using hiad
    · exact EqE.of_eq (h v he)
  have htWT : msrWT (exArg f 2) := by
    have hr : rule_Issuer_Receives_NoCopyIAD_AC ∈ thy.rules := (msr_mem_rules _).2 (by simp [msrRules])
    have hc := (msr_cert_all _ hr).1 f (by simp [hf])
    cases he : f.args[2]? with
    | none => simp [exArg, he, msrWT]
    | some u => simpa [exArg, he] using (msr_wf_sound 64 u (hc u (List.mem_of_getElem? he))).1
  have he : msrE ((exArg f 2).subst σ) ((exArg f 2).subst τ) := EqE.subst_cong σ τ hs _ (msr_wt_sub hσ htWT).1 (msr_wt_sub hτ htWT).1
  have hArg : ∀ ρ : Subst, (exArg f 2).subst ρ = exArg (f.subst ρ) 2 := by
    intro ρ
    cases he : f.args[2]? <;> simp [exArg, List.getElem?_map, he]
  rw [hArg σ, hArg τ] at he
  apply (issuer_full_payload_guard_characterization hd ?_ ?_).2 he
  · rw [← hArg]; exact msr_wt_sub hσ htWT
  · rw [← hArg]; exact msr_wt_sub hτ htWT

theorem issuer_guard_preserves_running_observation : ∀ {n : Nat} {tr : Trace n} {θ : Valuation thy.sig} {i : String} {f g : Fact} {p p' b b' role domain recorded authenticated : Term}, f.subst θ.1 = exF "Running" false [p,b,msrPair role (msrPair (exPub "Issuer") recorded)] → g.subst θ.1 = exF "Running" false [p',b',msrPair role (msrPair (exPub "Issuer") authenticated)] → msrWT role → msrWT domain → msrWT recorded → msrWT authenticated → msrE p p' → msrE b b' → msrE (msrPair domain recorded) (msrPair domain authenticated) → (Formula.act g i).sat thy.equations thy.sig tr θ → (Formula.act f i).sat thy.equations thy.sig tr θ := by
  intro n tr θ i f g p p' b b' role domain recorded authenticated hf hg hrole hd hr ha hp hb hguard hobs
  have hmatch : exFE (f.subst θ.1) (g.subst θ.1) := by
    rw [hf, hg]
    exact issuer_guard_transfers_running_agreement hrole hd hr ha hp hb hguard
  simp only [Formula.sat, Fact.memE] at hobs ⊢
  obtain ⟨ht, a, hmem, heq⟩ := hobs
  exact ⟨ht, a, hmem, hmatch.trans heq⟩

theorem issuer_running_full_record_agreement_exact : ∀ {p p' b b' role domain recorded authenticated : Term}, msrWT role → msrWT domain → msrWT recorded → msrWT authenticated → (exFE (exF "Running" false [p,b,msrPair role (msrPair (exPub "Issuer") recorded)]) (exF "Running" false [p',b',msrPair role (msrPair (exPub "Issuer") authenticated)]) ↔ msrE p p' ∧ msrE b b' ∧ msrE (msrPair domain recorded) (msrPair domain authenticated)) := by
  intro p p' b b' role domain recorded authenticated hrole hd hr ha
  constructor
  · intro he
    have hargs := he.2
    simp only [Forall2.cons_iff, Forall2.nil_iff, and_true] at hargs
    obtain ⟨hp, hb, hpair⟩ := hargs
    have pairWT : ∀ {x y}, msrWT x → msrWT y → msrWT (msrPair x y) := by
      intro x y hx hy
      simp [msrWT, msrPair, Term.wellSorted, thy] at hx hy ⊢
      exact ⟨⟨hx.2,hx.1⟩,⟨hy.2,hy.1⟩⟩
    have hi : msrWT (exPub "Issuer") := ⟨by simp, rfl⟩
    have hinner := issuer_agreement_pair_second hrole (pairWT hi hr) hrole (pairWT hi ha) hpair
    have htx := issuer_agreement_pair_second hi hr hi ha hinner
    exact ⟨hp, hb, (issuer_full_payload_guard_characterization hd hr ha).2 htx⟩
  · rintro ⟨hp,hb,hrecord⟩
    exact issuer_guard_transfers_running_agreement hrole hd hr ha hp hb hrecord

theorem issuer_commit_role_probe : ∀ {a b : Fact}, exFE a b → exProbe (.pub "Issuer") [true,false] (exArg a 2) = exProbe (.pub "Issuer") [true,false] (exArg b 2) := by
  intro a b h
  by_cases ha : 2 < a.args.length
  · have hb : 2 < b.args.length := Forall2.length_eq h.2 ▸ ha
    unfold exArg
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
    exact ex_probe_eq _ _ (h.2.get ha hb)
  · have hb : ¬ 2 < b.args.length := Forall2.length_eq h.2 ▸ ha
    simp [exArg, List.getElem?_eq_none (Nat.le_of_not_gt ha), List.getElem?_eq_none (Nat.le_of_not_gt hb)]

theorem issuer_commit_tc_label : ∀ (σ : Subst) (a : Fact), a ∈ rule_Terminal_Commits_TC_C8.acts → a.symbol.name = "Commit" → exProbe (.pub "Issuer") [true,false] (exArg (a.subst σ) 2) = false := by
  intro σ a ha hn
  simp only [rule_Terminal_Commits_TC_C8, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl

theorem issuer_commit_arqc_label : ∀ (σ : Subst) (a : Fact), a ∈ rule_Terminal_Commits_ARQC_C8.acts → a.symbol.name = "Commit" → exProbe (.pub "Issuer") [true,false] (exArg (a.subst σ) 2) = false := by
  intro σ a ha hn
  simp only [rule_Terminal_Commits_ARQC_C8, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | contradiction | rfl

theorem issuer_commit_template_origin : ∀ {r : Rule} {σ : Subst} {a : Fact}, r ∈ thy.protocol ∪ {freshRule} → a ∈ (r.subst σ).acts → a.symbol.name = "Commit" → exProbe (.pub "Issuer") [true,false] (exArg a 2) = true → r = rule_Issuer_Commits := by
  intro r σ a hr ha hn hp
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
  change b.symbol.name = "Commit" at hn
  rcases hr with hr | hr
  · rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨f, hf, rfl⟩
    · have cls : ∀ q ∈ msrRules, (∀ b ∈ q.acts, b.symbol.name ≠ "Commit") ∨ q = rule_Terminal_Commits_TC_C8 ∨ q = rule_Terminal_Commits_ARQC_C8 ∨ q = rule_Issuer_Commits := by
        simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false]
        intro q hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | (left; decide) | (right; left; rfl) | (right; right; left; rfl) | (right; right; right; rfl)
      rcases cls r ((msr_mem_rules r).mp hr) with h | rfl | rfl | rfl
      · exact (h b hb hn).elim
      · rw [issuer_commit_tc_label σ b hb hn] at hp
        contradiction
      · rw [issuer_commit_arqc_label σ b hb hn] at hp
        contradiction
      · rfl
    · simp [MD.out] at hb
    · have e : b = kFact (MD.x 0) := Multiset.mem_singleton.mp hb
      subst b
      contradiction
    · simp [MD.fresh] at hb
    · simp [MD.pub] at hb
    · simp [MD.fn] at hb
  · have e : r = freshRule := hr
    subst r
    simp [freshRule] at hb

theorem issuer_labeled_commit_step_origin : ∀ {S S' : List Fact} {ρ : Rule} {a : Fact}, LStep thy.equations thy.sig thy.protocol S ρ S' → a ∈ ρ.acts → a.symbol.name = "Commit" → exProbe (.pub "Issuer") [true,false] (exArg a 2) = true → ∃ σ : Subst, σ.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (rule_Issuer_Commits.subst σ) ∧ ∃ p ∈ ρ.prems, p ∈ S ∧ p.symbol.name = "Issuer_Commits" := by
  intro S S' ρ a hs ha hn hp
  have hs' := hs
  obtain ⟨r, ⟨r₀, hr₀, σ, hσ, rfl⟩, _, he, _⟩ := hs'
  obtain ⟨b, hb, hab⟩ := he.2.2.1.mem ha
  have hbn := (congrArg FactSymbol.name hab.1).symm.trans hn
  have hbp := (issuer_commit_role_probe hab).symm.trans hp
  have er := issuer_commit_template_origin hr₀ hb hbn hbp
  subst r₀
  have orig : ∃ f ∈ rule_Issuer_Commits.prems, f.symbol.name = "Issuer_Commits" := by
    exact ⟨_, Multiset.mem_coe.mpr List.mem_cons_self, rfl⟩
  obtain ⟨f,hf,hfn⟩ := orig
  have hfs : f.subst σ ∈ (rule_Issuer_Commits.subst σ).prems := Multiset.mem_map_of_mem _ hf
  obtain ⟨p,hp',hpe⟩ := he.2.1.symm.mem hfs
  exact ⟨σ,hσ,he,p,hp',hs.mem_prem hp',(congrArg FactSymbol.name hpe.1).symm.trans hfn⟩

theorem issuer_labeled_commit_run_origin : ∀ {S tr ns}, exRun S tr ns → ∀ {as : List Fact} {a : Fact}, as ∈ tr → a ∈ as → a.symbol.name = "Commit" → exProbe (.pub "Issuer") [true,false] (exArg a 2) = true → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, ∃ σ : Subst, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ ρ.acts = (as : Multiset Fact) ∧ σ.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (rule_Issuer_Commits.subst σ) ∧ ∃ p ∈ ρ.prems, p ∈ S₀ ∧ p.symbol.name = "Issuer_Commits" := by
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts h hst hacts hnf ih =>
    intro as a has ha hn hp
    rw [List.mem_append, List.mem_singleton] at has
    rcases has with has | rfl
    · exact ih has ha hn hp
    · have ha' := Multiset.mem_coe.2 ha
      rw [← hacts] at ha'
      obtain ⟨σ, hv, he, hpre⟩ := issuer_labeled_commit_step_origin hst ha' hn hp
      exact ⟨_, _, _, σ, hst, hacts, hv, he, hpre⟩
  | fresh acts x h hst hacts hfx hns ih =>
    intro as a has ha hn hp
    rw [List.mem_append, List.mem_singleton] at has
    rcases has with has | rfl
    · exact ih has ha hn hp
    · have ha' := Multiset.mem_coe.2 ha
      rw [← hacts] at ha'
      obtain ⟨σ, hv, he, hpre⟩ := issuer_labeled_commit_step_origin hst ha' hn hp
      exact ⟨_, _, _, σ, hst, hacts, hv, he, hpre⟩

theorem issuer_labeled_commit_atom_origin : ∀ {n : Nat} {tr : Trace n} {θ : Valuation thy.sig} {i : String} {b p r t : Term}, thy.Traces tr → (Formula.act (exF "Commit" false [b,p,exP r (exP (exPub "Issuer") t)]) i).sat thy.equations thy.sig tr θ → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, ∃ σ : Subst, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ σ.valuation thy.sig ∧ ρ.EqE thy.equations thy.sig (rule_Issuer_Commits.subst σ) ∧ ∃ pre ∈ ρ.prems, pre ∈ S₀ ∧ pre.symbol.name = "Issuer_Commits" := by
  intro n tr θ i b p r t htr hact
  let f := exF "Commit" false [b,p,exP r (exP (exPub "Issuer") t)]
  change (Formula.act f i).sat _ _ tr θ at hact
  obtain ⟨_,a,⟨k,hk,_,ha⟩,he⟩ := hact
  have hn : a.symbol.name = "Commit" := (congrArg FactSymbol.name he.1).symm
  have hp : exProbe (.pub "Issuer") [true,false] (exArg a 2) = true := (issuer_commit_role_probe he).symm.trans (by rfl)
  obtain ⟨S, trl, ns, hr, hlist⟩ := (Theory.traces_iff_run thy tr).mp htr
  have hA : tr[k] ∈ tr.toList := by
    have hk' : k < tr.toList.length := by simpa using hk
    simpa using (List.getElem_mem (l := tr.toList) hk')
  rw [hlist] at hA
  obtain ⟨as,has,hase⟩ := List.mem_map.mp hA
  rw [← hase] at ha
  obtain ⟨S₀,S₁,ρ,σ,hs,_,hv,heq,hpre⟩ := issuer_labeled_commit_run_origin hr has (Multiset.mem_coe.mp ha) hn hp
  exact ⟨S₀,S₁,ρ,σ,hs,hv,heq,hpre⟩

def issuerCommitPayloadEq (action pre : Fact) : Prop :=
  ∃ role actualTx recordedTx : Term,
    msrWT role ∧ msrWT actualTx ∧ msrWT recordedTx ∧
    msrE (exArg action 2) (msrPair role (msrPair (exPub "Issuer") actualTx)) ∧
    msrE (exArg pre 2) recordedTx ∧ msrE actualTx recordedTx

theorem issuer_fact_arg_equiv : ∀ {a b : Fact} (k : Nat), exFE a b → msrE (exArg a k) (exArg b k) := by
  intro a b k h
  by_cases ha : k < a.args.length
  · have hb : k < b.args.length := Forall2.length_eq h.2 ▸ ha
    unfold exArg
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
    exact h.2.get ha hb
  · have hb : ¬ k < b.args.length := Forall2.length_eq h.2 ▸ ha
    simp only [exArg, List.getElem?_eq_none (Nat.le_of_not_gt ha), List.getElem?_eq_none (Nat.le_of_not_gt hb), Option.getD_none]
    exact EqE.refl _

theorem issuer_commit_template_payload : ∀ (σ : Subst) (b : Fact), b ∈ rule_Issuer_Commits.acts → b.symbol.name = "Commit" → ∃ (p : Fact) (role tx : Term), p ∈ rule_Issuer_Commits.prems ∧ p.symbol.name = "Issuer_Commits" ∧ exArg (p.subst σ) 2 = tx ∧ exArg (b.subst σ) 2 = msrPair role (msrPair (exPub "Issuer") tx) := by
  intro σ b hb hn
  let q : Fact := exF "Issuer_Commits" false []
  have hp : ∃ p ∈ rule_Issuer_Commits.prems, p.symbol.name = "Issuer_Commits" ∧ p = p := by
    exact ⟨_, Multiset.mem_coe.mpr List.mem_cons_self, rfl, rfl⟩
  simp only [rule_Issuer_Commits, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
  · exact ⟨_, exPub "Card", _, Multiset.mem_coe.mpr List.mem_cons_self, rfl, rfl, rfl⟩
  · exact ⟨_, exPub "Terminal", _, Multiset.mem_coe.mpr List.mem_cons_self, rfl, rfl, rfl⟩

theorem issuer_commit_action_arg_wt : ∀ {σ : Subst} {b : Fact}, σ.wellSorted thy.sig → b ∈ rule_Issuer_Commits.acts → ∀ k, msrWT (exArg (b.subst σ) k) := by
  intro σ b hv hb k
  have hmr : rule_Issuer_Commits ∈ thy.rules := by simp [thy]
  have hb' : b ∈ rule_Issuer_Commits.prems + rule_Issuer_Commits.acts + rule_Issuer_Commits.concs :=
    Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr hb)))
  have hw : ∀ u ∈ (b.subst σ).args, msrWT u := by
    intro u hu
    obtain ⟨v,hm,rfl⟩ := List.mem_map.mp hu
    exact msr_wt_sub hv (msr_wf_sound _ _ ((msr_cert_all _ hmr).1 b hb' v hm)).1
  by_cases hk : k < (b.subst σ).args.length
  · unfold exArg
    rw [List.getElem?_eq_getElem hk]
    exact hw _ (List.getElem_mem hk)
  · unfold exArg
    rw [List.getElem?_eq_none (Nat.le_of_not_gt hk)]
    exact ⟨by simp, rfl⟩

theorem issuer_labeled_commit_payload_step : ∀ {S S' : List Fact} {ρ : Rule} {a : Fact}, LStep thy.equations thy.sig thy.protocol S ρ S' → a ∈ ρ.acts → a.symbol.name = "Commit" → exProbe (.pub "Issuer") [true,false] (exArg a 2) = true → ∃ p ∈ ρ.prems, p ∈ S ∧ p.symbol.name = "Issuer_Commits" ∧ issuerCommitPayloadEq a p := by
  intro S S' ρ a hs ha hn hp
  obtain ⟨σ,hσ,he,_⟩ := issuer_labeled_commit_step_origin hs ha hn hp
  obtain ⟨c,hc,hac⟩ := he.2.2.1.mem ha
  rw [Rule.subst_acts] at hc
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hc
  have hbn : b.symbol.name = "Commit" := (congrArg FactSymbol.name hac.1).symm.trans hn
  obtain ⟨p,role,tx,hp',hpn,hptx,hbtx⟩ := issuer_commit_template_payload σ b hb hbn
  have hps : p.subst σ ∈ (rule_Issuer_Commits.subst σ).prems := Multiset.mem_map_of_mem _ hp'
  obtain ⟨pre,hpre,hpe⟩ := he.2.1.symm.mem hps
  refine ⟨pre,hpre,hs.mem_prem hpre,(congrArg FactSymbol.name hpe.1).symm.trans hpn,?_⟩
  have hwt := issuer_commit_action_arg_wt hσ.2 hb 2
  rw [hbtx] at hwt
  have hwrole : msrWT role := msr_wt_args hwt role (by simp)
  have hwtail : msrWT (msrPair (exPub "Issuer") tx) := msr_wt_args hwt _ (by simp)
  have hwtx : msrWT tx := msr_wt_args hwtail tx (by simp)
  refine ⟨role,tx,tx,hwrole,hwtx,hwtx,?_,?_,EqE.refl _⟩
  · simpa only [hbtx] using issuer_fact_arg_equiv 2 hac
  · simpa only [hptx] using (issuer_fact_arg_equiv 2 hpe).symm

theorem issuer_labeled_commit_trace_payload : ∀ {n : Nat} {tr : Trace n} {θ : Valuation thy.sig} {i : String} {b p r t : Term}, let f := exF "Commit" false [b,p,exP r (exP (exPub "Issuer") t)]; thy.Traces tr → (Formula.act f i).sat thy.equations thy.sig tr θ → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ ∃ pre ∈ ρ.prems, pre ∈ S₀ ∧ pre.symbol.name = "Issuer_Commits" ∧ issuerCommitPayloadEq (f.subst θ.1) pre := by
  intro n tr θ i b p r t f htr hact
  obtain ⟨_,a,⟨k,hk,_,ha⟩,he⟩ := hact
  have hn : a.symbol.name = "Commit" := (congrArg FactSymbol.name he.1).symm
  have hp : exProbe (.pub "Issuer") [true,false] (exArg a 2) = true := (issuer_commit_role_probe he).symm.trans (by rfl)
  obtain ⟨S, trl, ns, hr, hlist⟩ := (Theory.traces_iff_run thy tr).mp htr
  have hA : tr[k] ∈ tr.toList := by
    have hk' : k < tr.toList.length := by simpa using hk
    simpa using (List.getElem_mem (l := tr.toList) hk')
  rw [hlist] at hA
  obtain ⟨as,has,hase⟩ := List.mem_map.mp hA
  rw [← hase] at ha
  obtain ⟨S₀,S₁,ρ,σ,hs,hacts,_,_,_⟩ := issuer_labeled_commit_run_origin hr has (Multiset.mem_coe.mp ha) hn hp
  have ha' : a ∈ ρ.acts := hacts.symm ▸ ha
  obtain ⟨pre,hpm,hps,hpn,role,tx,recorded,hw₁,hw₂,hw₃,htx,hrec,heq⟩ := issuer_labeled_commit_payload_step hs ha' hn hp
  exact ⟨S₀,S₁,ρ,hs,pre,hpm,hps,hpn,role,tx,recorded,hw₁,hw₂,hw₃,(issuer_fact_arg_equiv 2 he).trans htx,hrec,heq⟩

theorem issuer_commit_payload_matches_premise : ∀ {a pre : Fact} {role tx : Term}, issuerCommitPayloadEq a pre → msrWT role → msrWT tx → msrE (exArg a 2) (msrPair role (msrPair (exPub "Issuer") tx)) → msrE tx (exArg pre 2) := by
  intro a pre role tx hp hrole htx ha
  obtain ⟨role',tx',recorded,hrole',htx',_,ha',hpre,he⟩ := hp
  have hwPair (x y : Term) (hx : msrWT x) (hy : msrWT y) : msrWT (msrPair x y) := by
    refine ⟨(Term.wellSorted_app _ _ _).2 ⟨by simp [thy], rfl, ?_⟩, rfl⟩
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨hx.2,hx.1⟩
    · exact ⟨hy.2,hy.1⟩
  have htag : msrWT (exPub "Issuer") := ⟨by simp, rfl⟩
  have hleft := hwPair _ _ htag htx
  have hright := hwPair _ _ htag htx'
  have ht := issuer_agreement_pair_second hrole hleft hrole' hright (ha.symm.trans ha')
  have htxeq := issuer_agreement_pair_second htag htx htag htx' ht
  exact htxeq.trans (he.trans hpre.symm)

theorem issuer_labeled_commit_trace_record : ∀ {n : Nat} {tr : Trace n} {θ : Valuation thy.sig} {i : String} {b p r t : Term}, let f := exF "Commit" false [b,p,exP r (exP (exPub "Issuer") t)]; thy.Traces tr → msrWT (r.subst θ.1) → msrWT (t.subst θ.1) → (Formula.act f i).sat thy.equations thy.sig tr θ → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ ∃ pre ∈ ρ.prems, pre ∈ S₀ ∧ pre.symbol.name = "Issuer_Commits" ∧ msrE (t.subst θ.1) (exArg pre 2) := by
  intro n tr θ i b p r t f htr hwr hwt ha
  obtain ⟨S₀,S₁,ρ,hs,pre,hp,hps,hn,he⟩ := issuer_labeled_commit_trace_payload htr ha
  exact ⟨S₀,S₁,ρ,hs,pre,hp,hps,hn,issuer_commit_payload_matches_premise he hwr hwt (EqE.refl _)⟩

theorem issuer_labeled_commit_trace_record_vars : ∀ {n : Nat} {tr : Trace n} {θ : Valuation thy.sig} {i : String} {b p r t : Term}, let f := exF "Commit" false [b,p,exP r (exP (exPub "Issuer") t)]; thy.Traces tr → msrWT r → msrWT t → (Formula.act f i).sat thy.equations thy.sig tr θ → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ ∃ pre ∈ ρ.prems, pre ∈ S₀ ∧ pre.symbol.name = "Issuer_Commits" ∧ msrE (t.subst θ.1) (exArg pre 2) := by
  intro n tr θ i b p r t f hr hwr hwt hc
  exact issuer_labeled_commit_trace_record hr (msr_wt_sub θ.2.2 hwr) (msr_wt_sub θ.2.2 hwt) hc

theorem issuer_minimal_commit_local_record : ∀ {n : Nat} {tr : Trace n} {θ : Valuation thy.sig}, thy.Traces tr → (exAtom "Commit" [exMV "B",exMV "P",exP (exMV "r") (exP (exPub "Issuer") (exMV "t"))] "i").sat thy.equations thy.sig tr θ → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ ∃ pre ∈ ρ.prems, pre ∈ S₀ ∧ pre.symbol.name = "Issuer_Commits" ∧ msrE (θ.1 ⟨"t",.msg⟩) (exArg pre 2) := by
  intro n tr θ htr ha
  exact issuer_labeled_commit_trace_record_vars htr ⟨by simp, rfl⟩ ⟨by simp, rfl⟩ ha

theorem issuer_nocopy_local_binding_gap : ∃ (σ τ : Subst) (f : Fact), σ.valuation thy.sig ∧ τ.valuation thy.sig ∧ f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs ∧ ((f.subst σ).args[5]? = (f.subst τ).args[5]?) ∧ ¬ exFE (f.subst σ) (f.subst τ) := by
  obtain ⟨f, hf⟩ := Multiset.exists_mem_of_ne_zero (s := rule_Issuer_Receives_NoCopyIAD_AC.concs) (by decide)
  let σ := Subst.ofList [exM "IAD" (exPub "audit-left")]
  let τ := Subst.ofList [exM "IAD" (exPub "audit-right")]
  have hs : σ.valuation thy.sig := ex_v_sound _ (by decide)
  have ht : τ.valuation thy.sig := ex_v_sound _ (by decide)
  refine ⟨σ, τ, f, hs, ht, hf, ?_⟩
  apply issuer_nocopy_response_scope_distinguishes_fact_agreement σ τ f hs.2 ht.2 hf
  · intro v hv
    simp [σ, τ, hv]
  · intro h
    have hobs := ex_probe_eq (.pub "audit-left") [] h
    change true = false at hobs
    contradiction

theorem issuer_response_equality_not_sufficient_for_local_fact_agreement : ¬ (∀ (σ τ : Subst) (f : Fact), σ.valuation thy.sig → τ.valuation thy.sig → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (f.subst σ).args[5]? = (f.subst τ).args[5]? → exFE (f.subst σ) (f.subst τ)) := by
  intro h
  obtain ⟨σ, τ, f, hs, ht, hf, hr, hn⟩ := issuer_nocopy_local_binding_gap
  exact hn (h σ τ f hs ht hf hr)

theorem issuer_domain_bound_local_agreement : ∀ (σ τ : Subst) (f : Fact) (d : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT d → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → exFE (f.subst σ) (f.subst τ) → msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) := by
  intro σ τ f d hs ht hd hf h
  exact issuer_nocopy_fact_agreement_requires_iad_agreement σ τ f hs ht hf h

theorem issuer_response_only_cannot_characterize_record_agreement : ¬ ∃ checkRecord : Option Term → Option Term → Prop, ∀ (σ τ : Subst) (f : Fact), σ.valuation thy.sig → τ.valuation thy.sig → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (checkRecord (f.subst σ).args[5]? (f.subst τ).args[5]? ↔ exFE (f.subst σ) (f.subst τ)) := by
  rintro ⟨checkRecord, hcheck⟩
  obtain ⟨σ, τ, f, hσ, hτ, hf, hresp, hdiff⟩ := issuer_nocopy_local_binding_gap
  have hself := (hcheck σ σ f hσ hσ hf).2 (Fact.EqE.refl _ _ _)
  apply hdiff
  apply (hcheck σ τ f hσ hτ hf).1
  rwa [← hresp]

theorem issuer_reflexive_response_check_does_not_ensure_record_agreement : ∀ accept : Option Term → Option Term → Prop, (∀ v, accept v v) → ∃ (σ τ : Subst) (f : Fact), σ.valuation thy.sig ∧ τ.valuation thy.sig ∧ f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs ∧ accept (f.subst σ).args[5]? (f.subst τ).args[5]? ∧ ¬ exFE (f.subst σ) (f.subst τ) := by
  intro accept hrefl
  obtain ⟨σ, τ, f, hσ, hτ, hf, heq, hne⟩ := issuer_nocopy_local_binding_gap
  refine ⟨σ, τ, f, hσ, hτ, hf, ?_, hne⟩
  rw [← heq]
  exact hrefl _

theorem issuer_full_record_guard_rejects_despite_response_match : ∀ (σ τ : Subst) (f : Fact) (d : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT d → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (f.subst σ).args[5]? = (f.subst τ).args[5]? → ¬ msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) → ¬ ( (f.subst σ).args[5]? = (f.subst τ).args[5]? ∧ msrE (msrPair d (exArg (f.subst σ) 2)) (msrPair d (exArg (f.subst τ) 2))) := by
  intro σ τ f d hσ hτ hd hf _ hdiff hguard
  exact issuer_full_payload_guard_rejects_iad_disagreement σ τ f d hσ hτ hd hf hdiff hguard.2

theorem issuer_nocopy_running_record_integrity : ∀ (σ τ : Subst) (f : Fact) (p b role : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT role → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → exFE (exF "Running" false [p,b,msrPair role (msrPair (exPub "Issuer") (exArg (f.subst σ) 2))]) (exF "Running" false [p,b,msrPair role (msrPair (exPub "Issuer") (exArg (f.subst τ) 2))]) → msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) := by
  intro σ τ f p b role hs ht hr hf he
  have hp := issuer_fact_arg_equiv 2 he
  change msrE (msrPair role (msrPair (exPub "Issuer") (exArg (f.subst σ) 2))) (msrPair role (msrPair (exPub "Issuer") (exArg (f.subst τ) 2))) at hp
  have hw : ∀ (t : Subst), t.wellSorted thy.sig → msrWT (exArg (f.subst t) 2) := by
    intro t h
    have hh := (msr_cert_all _ (by simp [thy] : rule_Issuer_Receives_NoCopyIAD_AC ∈ thy.rules)).1 f (by simp [hf])
    cases hk : f.args[2]? with
    | none => simp [exArg, List.getElem?_map, hk, msrWT]
    | some q =>
      have hq := (msr_wf_sound 64 q (hh q (List.mem_of_getElem? hk))).1
      simpa only [exArg, Fact.subst_args, List.getElem?_map, hk, Option.map_some, Option.getD_some] using msr_wt_sub h hq
  have hd : msrWT (exPub "Issuer") := ⟨by simp, rfl⟩
  have pairWT (x y : Term) (hx : msrWT x) (hy : msrWT y) : msrWT (msrPair x y) := by
    refine ⟨(Term.wellSorted_app _ _ _).2 ⟨by simp [thy], rfl, ?_⟩, rfl⟩
    intro a ha
    have hh : a = x ∨ a = y := by simpa using ha
    rcases hh with rfl | rfl
    · exact ⟨hx.2,hx.1⟩
    · exact ⟨hy.2,hy.1⟩
  have he' := issuer_full_record_binding hr (pairWT _ _ hd (hw σ hs)) (pairWT _ _ hd (hw τ ht)) hp
  exact issuer_full_payload_binding_preserves_iad σ τ f (exPub "Issuer") hs ht hd hf he'

theorem issuer_nocopy_record_check_complete_for_iad : ∀ (σ τ : Subst) (f : Fact), σ.wellSorted thy.sig → τ.wellSorted thy.sig → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (∀ v, v ≠ ⟨"IAD", .msg⟩ → σ v = τ v) → (msrE (exArg (f.subst σ) 2) (exArg (f.subst τ) 2) ↔ msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩)) := by
  intro σ τ f hs ht hf ho
  have hcert := (msr_cert_all _ (by simp [thy] : rule_Issuer_Receives_NoCopyIAD_AC ∈ thy.rules)).1 f (by simp [hf])
  have hw (u : Subst) (hu : u.wellSorted thy.sig) : msrWT (exArg (f.subst u) 2) := by
    cases hk : f.args[2]? with
    | none => simp [exArg, List.getElem?_map, hk, msrWT]
    | some q =>
      have hq := (msr_wf_sound 64 q (hcert q (List.mem_of_getElem? hk))).1
      simpa only [exArg, Fact.subst_args, List.getElem?_map, hk, Option.map_some, Option.getD_some] using msr_wt_sub hu hq
  constructor
  · intro h
    have hd : msrWT (exPub "Issuer") := ⟨by simp, rfl⟩
    have hh := (issuer_full_payload_guard_characterization hd (hw σ hs) (hw τ ht)).2 h
    exact issuer_full_payload_binding_preserves_iad σ τ f (exPub "Issuer") hs ht hd hf hh
  · intro h
    have hp : ∀ v, msrE (σ v) (τ v) := by
      intro v
      by_cases hv : v = ⟨"IAD", .msg⟩
      · subst v; exact h
      · exact EqE.of_eq (ho v hv)
    cases hk : f.args[2]? with
    | none => simp [exArg, List.getElem?_map, hk]; exact EqE.refl _
    | some q =>
      have hq := (msr_wf_sound 64 q (hcert q (List.mem_of_getElem? hk))).1
      simpa only [exArg, Fact.subst_args, List.getElem?_map, hk, Option.map_some, Option.getD_some] using EqE.subst_cong σ τ hp q (msr_wt_sub hs hq).1 (msr_wt_sub ht hq).1

theorem issuer_nocopy_response_and_full_record_check_exact : ∀ (σ τ : Subst) (f : Fact), σ.wellSorted thy.sig → τ.wellSorted thy.sig → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (∀ v, v ≠ ⟨"IAD", .msg⟩ → σ v = τ v) → (((f.subst σ).args[5]? = (f.subst τ).args[5]?) ∧ msrE (exArg (f.subst σ) 2) (exArg (f.subst τ) 2) ↔ msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩)) := by
  intro σ τ f hs ht hf hother
  have hresp := issuer_nocopy_response_independent_of_iad σ τ hother f hf
  have hrec := issuer_nocopy_record_check_complete_for_iad σ τ f hs ht hf hother
  exact ⟨fun h => hrec.mp h.2, fun h => ⟨hresp, hrec.mpr h⟩⟩

theorem issuer_full_record_guard_sound_for_running : ∀ (σ τ : Subst) (f : Fact) (d p b role : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT d → msrWT role → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → msrE (msrPair d (exArg (f.subst σ) 2)) (msrPair d (exArg (f.subst τ) 2)) → exFE (exF "Running" false [p,b,msrPair role (msrPair (exPub "Issuer") (exArg (f.subst σ) 2))]) (exF "Running" false [p,b,msrPair role (msrPair (exPub "Issuer") (exArg (f.subst τ) 2))]) := by
  intro σ τ f d p b role hσ hτ hd hr hf hg
  have hc := msr_cert_all rule_Issuer_Receives_NoCopyIAD_AC ((msr_mem_rules _).2 (by simp [msrRules]))
  have wt : ∀ ξ : Subst, ξ.wellSorted thy.sig → msrWT (exArg (f.subst ξ) 2) := by
    intro ξ hξ
    have h := hc.1 f (by simp [hf])
    have ha : ∀ t ∈ f.args, msrWT (t.subst ξ) := fun t ht => msr_wt_sub hξ (msr_wf_sound _ _ (h t ht)).1
    unfold exArg
    simp only [Fact.subst_args, List.getElem?_map]
    cases he : f.args[2]? with
    | none => exact ⟨by simp, rfl⟩
    | some t => exact ha t (List.mem_of_getElem? he)
  exact issuer_guard_transfers_running_agreement hr hd (wt σ hσ) (wt τ hτ) (EqE.refl _) (EqE.refl _) hg

theorem issuer_full_record_guard_transfers_fact_membership : ∀ (σ τ : Subst) (f : Fact) (d p b role : Term) (A : Set Fact), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT d → msrWT role → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → msrE (msrPair d (exArg (f.subst σ) 2)) (msrPair d (exArg (f.subst τ) 2)) → (exF "Running" false [p,b,msrPair role (msrPair (exPub "Issuer") (exArg (f.subst τ) 2))]).memE thy.equations thy.sig A → (exF "Running" false [p,b,msrPair role (msrPair (exPub "Issuer") (exArg (f.subst σ) 2))]).memE thy.equations thy.sig A := by
  intro σ τ f d p b role A hσ hτ hd hr hf he hm
  obtain ⟨g, hg, hge⟩ := hm
  exact ⟨g, hg, (issuer_full_record_guard_sound_for_running σ τ f d p b role hσ hτ hd hr hf he).trans hge⟩

theorem issuer_full_record_guard_entails_iad_agreement : ∀ (σ τ : Subst) (f : Fact) (d : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT d → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → msrE (msrPair d (exArg (f.subst σ) 2)) (msrPair d (exArg (f.subst τ) 2)) → msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) := by
  intro σ τ f d hσ hτ hd hf h
  exact issuer_full_payload_binding_preserves_iad σ τ f d hσ hτ hd hf h

theorem issuer_domain_bound_observation_transfer : ∀ {n : Nat} {tr : Trace n} {θ : Valuation thy.sig} {i : String} {f g : Fact} {p p' b b' role d d' recorded authenticated : Term}, f.subst θ.1 = exF "Running" false [p,b,msrPair role (msrPair (exPub "Issuer") recorded)] → g.subst θ.1 = exF "Running" false [p',b',msrPair role (msrPair (exPub "Issuer") authenticated)] → msrWT role → msrWT d → msrWT d' → msrWT recorded → msrWT authenticated → msrE p p' → msrE b b' → msrE (msrPair d recorded) (msrPair d' authenticated) → (Formula.act g i).sat thy.equations thy.sig tr θ → msrE d d' ∧ (Formula.act f i).sat thy.equations thy.sig tr θ := by
  intro n tr θ i f g p p' b b' role d d' recorded authenticated hf hg hr hd hd' hrec ha hp hb hpair hobs
  obtain ⟨hdom, hpayload⟩ := issuer_tagged_payload_guard_preserves_domain hd hrec hd' ha hpair
  refine ⟨hdom, issuer_guard_preserves_running_observation hf hg hr hd hrec ha hp hb ?_ hobs⟩
  exact (issuer_full_payload_guard_characterization hd hrec ha).2 hpayload

theorem issuer_guard_rejects_locally_distinct_checked_facts : ∀ (σ τ : Subst) (f : Fact) (d : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT d → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (∀ v, v ≠ ⟨"IAD", .msg⟩ → σ v = τ v) → ¬ exFE (f.subst σ) (f.subst τ) → ¬ msrE (msrPair d (exArg (f.subst σ) 2)) (msrPair d (exArg (f.subst τ) 2)) := by
  intro σ τ f d hs ht hd hf he hn hguard
  have hi := issuer_full_record_guard_entails_iad_agreement σ τ f d hs ht hd hf hguard
  apply hn
  constructor
  · rfl
  · have hh : ∀ v, msrE (σ v) (τ v) := by
      intro v
      by_cases hv : v = ⟨"IAD", .msg⟩
      · simpa [hv] using hi
      · exact EqE.of_eq (he v hv)
    have hw := (msr_cert_all rule_Issuer_Receives_NoCopyIAD_AC (by simp [thy])).1
    have hf' : f ∈ rule_Issuer_Receives_NoCopyIAD_AC.prems + rule_Issuer_Receives_NoCopyIAD_AC.acts + rule_Issuer_Receives_NoCopyIAD_AC.concs := Multiset.mem_add.2 (.inr hf)
    have hwt (t : Term) (hm : t ∈ f.args) := (msr_wf_sound _ _ (hw f hf' t hm)).1
    simp only [Fact.subst_args]
    exact EqE.subst_congList σ τ hh f.args (fun t hm => (msr_wt_sub hs (hwt t hm)).1) (fun t hm => (msr_wt_sub ht (hwt t hm)).1)

theorem issuer_full_record_guard_exact_for_checked_facts : ∀ (σ τ : Subst) (f : Fact) (d : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT d → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → (∀ v, v ≠ ⟨"IAD", .msg⟩ → σ v = τ v) → (msrE (msrPair d (exArg (f.subst σ) 2)) (msrPair d (exArg (f.subst τ) 2)) ↔ exFE (f.subst σ) (f.subst τ)) := by
  intro σ τ f d hs ht hd hf he
  constructor
  · intro h
    by_contra hn
    exact issuer_guard_rejects_locally_distinct_checked_facts σ τ f d hs ht hd hf he hn h
  · intro h
    apply (issuer_full_payload_guard_characterization hd ?_ ?_).2 (issuer_fact_arg_equiv 2 h)
    all_goals
      first | skip
      have hw := (msr_cert_all rule_Issuer_Receives_NoCopyIAD_AC (by simp [thy])).1
      have hf' : f ∈ rule_Issuer_Receives_NoCopyIAD_AC.prems + rule_Issuer_Receives_NoCopyIAD_AC.acts + rule_Issuer_Receives_NoCopyIAD_AC.concs := Multiset.mem_add.2 (.inr hf)
      unfold exArg
      cases hx : ((f.subst _).args[2]?) with
      | none => simp [hx, msrWT, exPub]
      | some t =>
        simp only [hx, Option.getD_some]
        have hm := List.mem_of_getElem? hx
        simp only [Fact.subst_args, List.mem_map] at hm
        obtain ⟨u, hu, rfl⟩ := hm
        first | exact msr_wt_sub hs (msr_wf_sound _ _ (hw f hf' u hu)).1 | exact msr_wt_sub ht (msr_wf_sound _ _ (hw f hf' u hu)).1

theorem issuer_tagged_guard_preserves_opaque_record_and_iad : ∀ (σ τ : Subst) (f : Fact) (d d' : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT d → msrWT d' → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → msrWT (exArg (f.subst σ) 2) → msrWT (exArg (f.subst τ) 2) → msrE (msrPair d (exArg (f.subst σ) 2)) (msrPair d' (exArg (f.subst τ) 2)) → msrE d d' ∧ msrE (exArg (f.subst σ) 2) (exArg (f.subst τ) 2) ∧ msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) := by
  intro σ τ f d d' hσ hτ hd hd' hf hx hy he
  obtain ⟨htag, hrec⟩ := issuer_tagged_payload_guard_preserves_domain hd hx hd' hy he
  exact ⟨htag, hrec, issuer_full_payload_binding_preserves_iad σ τ f d hσ hτ hd hf ((issuer_full_payload_guard_characterization hd hx hy).2 hrec)⟩

theorem issuer_checked_record_is_well_sorted : ∀ (σ : Subst) (f : Fact), σ.wellSorted thy.sig → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → msrWT (exArg (f.subst σ) 2) := by
  intro σ f hs hf
  have hr : rule_Issuer_Receives_NoCopyIAD_AC ∈ thy.rules := (msr_mem_rules _).2 (by simp [msrRules])
  have hcert := (msr_cert_all _ hr).1 f (by exact Multiset.mem_add.2 (Or.inr hf))
  unfold exArg
  rw [Fact.subst_args, List.getElem?_map]
  cases h : f.args[2]? with
  | none => exact ⟨by simp, rfl⟩
  | some t =>
    have hm := List.mem_of_getElem? h
    exact msr_wt_sub hs (msr_wf_sound _ _ (hcert t hm)).1

theorem issuer_tagged_record_guard_preserves_iad : ∀ (σ τ : Subst) (f : Fact) (d d' : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT d → msrWT d' → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → msrE (msrPair d (exArg (f.subst σ) 2)) (msrPair d' (exArg (f.subst τ) 2)) → msrE d d' ∧ msrE (exArg (f.subst σ) 2) (exArg (f.subst τ) 2) ∧ msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) := by
  intro σ τ f d d' hσ hτ hd hd' hf he
  exact issuer_tagged_guard_preserves_opaque_record_and_iad σ τ f d d' hσ hτ hd hd' hf (issuer_checked_record_is_well_sorted σ f hσ hf) (issuer_checked_record_is_well_sorted τ f hτ hf) he

theorem issuer_tagged_record_guard_rejects_different_iad : ∀ (σ τ : Subst) (f : Fact) (d d' : Term), σ.wellSorted thy.sig → τ.wellSorted thy.sig → msrWT d → msrWT d' → f ∈ rule_Issuer_Receives_NoCopyIAD_AC.concs → ¬ msrE (σ ⟨"IAD", .msg⟩) (τ ⟨"IAD", .msg⟩) → ¬ msrE (msrPair d (exArg (f.subst σ) 2)) (msrPair d' (exArg (f.subst τ) 2)) := by
  intro σ τ f d d' hσ hτ hd hd' hf hn hg
  exact hn (issuer_tagged_record_guard_preserves_iad σ τ f d d' hσ hτ hd hd' hf hg).2.2

def mkSafe (n : String) (t : Term) : Prop := ∀ p, exProbe (.fresh n) p t = false

def mkFactSafe (n : String) (pan : Term) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "Fr", _ => True
  | "Shk", a :: b :: _ => mkSafe n a ∧ (mkSafe n b ∨ exE a pan)
  | _, ts => ∀ t ∈ ts, mkSafe n t

def mkSecret (n : String) := exF "SecretMK" false [exFresh n]
def mkComp (pan : Term) := exF "Compromise" false [pan]
def mkOccurs (f : Fact) (as : List Fact) := ∃ a ∈ as, exFE f a
def mkOrigin (n : String) (pan : Term) (tr : List (List Fact)) :=
  ∃ as ∈ tr, mkOccurs (mkSecret n) as ∧ mkOccurs (exHon pan) as

def mkCleanRunState (n : String) (pan : Term) (S : List Fact) := ∀ f ∈ S, mkFactSafe n pan f

def mkCleanActs (n : String) (tr : List (List Fact)) :=
  ∀ as ∈ tr, ∀ f ∈ as, f.symbol.name = "K" → ∀ t ∈ f.args, mkSafe n t

def mkReady (n : String) (S : List Fact) (ns : List Term) := exFresh n ∉ ns ∨ frFact (exFresh n) ∈ S

def mkLive (n : String) (pan : Term) (S : List Fact) (tr : List (List Fact)) (ns : List Term) := mkReady n S ns ∨ mkOrigin n pan tr

def mkFrCount (n : String) (S : List Fact) : Nat := (S : Multiset Fact).count (frFact (exFresh n))

def mkGoodOp (f : FunctionSymbol) (ts : List Term) : List Term :=
  match f.name, ts with
  | "pair", [a,b] | "xor", [a,b] | "mult", [a,b] => [a,b]
  | "aenc", [a,_] | "adec", [a,_] | "senc", [a,_] | "sdec", [a,_] | "exp", [a,_] => [a]
  | "fst", [a] | "snd", [a] | "inv", [a] => [a]
  | _, _ => []

theorem mk_safe_equiv : ∀ {n t u}, exE t u → (mkSafe n t ↔ mkSafe n u) := by
  intro n t u h
  unfold mkSafe
  simp only [ex_probe_eq (.fresh n) _ h]

theorem mk_safe_const : ∀ {n c}, mkSafe n (.const c) ↔ c ≠ .fresh n := by
  intro n c
  constructor
  · intro h e; subst c; have h' := h []; change decide (Const.fresh n = Const.fresh n) = false at h'; simp at h'
  · intro h p; change decide (c = Const.fresh n) = false; simp [h]

theorem mk_safe_pair : ∀ {n a b}, mkSafe n (exP a b) ↔ mkSafe n a ∧ mkSafe n b := by
  intro n a b
  constructor
  · intro h; exact ⟨fun p => h (false :: p), fun p => h (true :: p)⟩
  · rintro ⟨ha,hb⟩ p
    cases p with
    | nil => rfl
    | cons b p => cases b; exact ha p; exact hb p

theorem mk_safe_projection : ∀ {n a b}, (mkSafe n (exB "senc" a b) ↔ mkSafe n a) ∧ (mkSafe n (exB "aenc" a b) ↔ mkSafe n a) ∧ (mkSafe n (exB "exp" a b) ↔ mkSafe n a) := by
  intro n a b
  exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem mk_fresh_val : ∀ {σ : Subst}, σ.valuation thy.sig → ∀ v : Var, v.sort = .fresh → ∃ x, σ v = exFresh x := by
  intro σ h v hs
  have hg := h.1 v
  have hw := (h.2 v).2
  rw [hs] at hw
  cases he : σ v with
  | const c => cases c <;> simp_all [TSort.subsort]
  | var w => simp_all
  | app f ts => simp_all [TSort.subsort]

theorem mk_pub_val : ∀ {σ : Subst}, σ.valuation thy.sig → ∀ v : Var, v.sort = .pub → ∃ x, σ v = exPub x := by
  intro σ h v hs
  have hg := h.1 v
  have hw := (h.2 v).2
  rw [hs] at hw
  cases he : σ v with
  | const c => cases c <;> simp_all [TSort.subsort]
  | var w => simp_all
  | app f ts => simp_all [TSort.subsort]

theorem mk_eq_fresh : ∀ {i j : String}, exE (exFresh i) (exFresh j) → i = j := by
  intro i j h
  have he := ex_probe_eq (.fresh i) [] h
  change decide (Const.fresh i = Const.fresh i) = decide (Const.fresh j = Const.fresh i) at he
  simpa [eq_comm] using he

theorem mk_fr_unary : ∀ {f : Fact} {t : Term}, exFE f (frFact t) → ∃ u, f = frFact u ∧ exE u t := by
  intro ⟨sym,ls⟩ t ⟨hs,he⟩
  change sym = (frFact t).symbol at hs
  subst sym
  change List.Forall₂ exE ls [t] at he
  cases he with
  | cons h ht => cases ht; exact ⟨_,rfl,h⟩

theorem mk_safe_opaque : ∀ n a b, mkSafe n (exB "MAC" a b) ∧ mkSafe n (exB "MAC_arpc" a b) ∧ mkSafe n (exB "sign" a b) ∧ mkSafe n (exU "h" a) ∧ mkSafe n (exU "pk" a) ∧ mkSafe n (exU "KDF_SKc" a) ∧ mkSafe n (exU "KDF_SKi" a) ∧ mkSafe n (exN "g") := by
  intros; refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> (intro p; rfl)

theorem mk_fact_safe_equiv : ∀ {n p a b}, exFE a b → (mkFactSafe n p a ↔ mkFactSafe n p b) := by
  intro n p ⟨sa,as⟩ ⟨sb,bs⟩ ⟨hs,he⟩
  change sa = sb at hs
  subst sb
  by_cases hfr : sa.name = "Fr"
  · simp [mkFactSafe, hfr]
  by_cases hsh : sa.name = "Shk"
  · cases he with
    | nil => rfl
    | cons h₁ hs =>
      cases hs with
      | nil =>
        unfold mkFactSafe
        simp only [hsh]
        change (∀ t ∈ [_], mkSafe n t) ↔ (∀ t ∈ [_], mkSafe n t)
        simpa only [List.forall_mem_singleton] using mk_safe_equiv (n := n) h₁
      | cons h₂ hs =>
        simp only [mkFactSafe, hsh]
        rw [mk_safe_equiv h₁, mk_safe_equiv h₂]
        exact and_congr_right (fun _ => or_congr_right (Iff.intro (fun h => h₁.symm.trans h) h₁.trans))
  · have aux : ∀ {xs ys : List Term}, List.Forall₂ exE xs ys → ((∀ t ∈ xs, mkSafe n t) ↔ (∀ t ∈ ys, mkSafe n t)) := by
      intro xs ys h
      induction h with
      | nil => simp
      | cons e _ ih => simp only [List.forall_mem_cons]; rw [mk_safe_equiv e, ih]
    have red : ∀ xs : List Term, mkFactSafe n p ⟨sa,xs⟩ = (∀ t ∈ xs, mkSafe n t) := by
      intro xs; unfold mkFactSafe; split <;> simp_all
    rw [red,red]; exact aux he

theorem mk_safe_pub : ∀ n s, mkSafe n (exPub s) := by
  intros; exact mk_safe_const.mpr (by simp)

theorem mk_safe_constructors : ∀ n a b, (mkSafe n (.app ⟨"pair",2⟩ [a,b]) ↔ mkSafe n a ∧ mkSafe n b) ∧ (mkSafe n (.app ⟨"senc",2⟩ [a,b]) ↔ mkSafe n a) ∧ (mkSafe n (.app ⟨"aenc",2⟩ [a,b]) ↔ mkSafe n a) ∧ (mkSafe n (.app ⟨"exp",2⟩ [a,b]) ↔ mkSafe n a) := by
  intros; exact ⟨mk_safe_pair,(mk_safe_projection (n:=_) (a:=_) (b:=_))⟩

theorem mk_fact_normal : ∀ {n p f}, f.symbol.name ≠ "Fr" → f.symbol.name ≠ "Shk" → (mkFactSafe n p f ↔ ∀ t ∈ f.args, mkSafe n t) := by
  intro n p f h1 h2
  unfold mkFactSafe; split <;> simp_all

theorem mk_fact_sub : ∀ n p σ s b k ts, mkFactSafe n p (Fact.subst σ ⟨⟨s,b,k⟩,ts⟩) ↔ (if s = "Fr" then True else if s = "Shk" then match ts with | a :: b :: _ => mkSafe n (a.subst σ) ∧ (mkSafe n (b.subst σ) ∨ exE (a.subst σ) p) | _ => ∀ t ∈ ts, mkSafe n (t.subst σ) else ∀ t ∈ ts, mkSafe n (t.subst σ)) := by
  intro n p σ s b k ts
  by_cases hfr : s = "Fr"
  · subst s; simp [mkFactSafe]
  by_cases hsh : s = "Shk"
  · subst s; rcases ts with _ | ⟨a,_|⟨c,ts⟩⟩ <;> simp [mkFactSafe, Fact.subst]
  · rw [mk_fact_normal (by exact hfr) (by exact hsh), if_neg hfr, if_neg hsh]; simp [Fact.subst]

theorem mk_protocol_no_fr : ∀ r ∈ thy.protocol, ∀ f ∈ r.concs, f.symbol.name ≠ "Fr" := by
  intro r hr f hf
  rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨s,hs,rfl⟩
  · exact (msr_cert_all r h).2.1 f hf
  all_goals (simp only [MD.out, MD.inn, MD.fresh, MD.pub, MD.fn, Multiset.mem_singleton] at hf; subst f; simp [kFact])

theorem mk_fn_safe : ∀ {n f ts}, f ∈ thy.sig.symbols → f.arity = ts.length → (∀ t ∈ ts, mkSafe n t) → mkSafe n (.app f ts) := by
  intro n f ts hf hl hs p
  have hmap : (ts.map ((exModel (.fresh n)).eval (fun _ => exZero))) = List.replicate ts.length exZero := by
    clear hl
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have h : (exModel (.fresh n)).eval (fun _ => exZero) t = exZero := funext (hs _ (by simp))
      rw [List.map_cons, h, ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))]
      rfl
  have he := (Model.eval_app (exModel (.fresh n)) (fun _ => exZero) f ts).trans (congrArg ((exModel (.fresh n)).fn f) hmap)
  change (exModel (.fresh n)).eval (fun _ => exZero) (.app f ts) p = false
  refine (congrFun he p).trans ?_
  change exFn f (List.replicate ts.length exZero) p = false
  rw [← hl]
  have hf := (msr_mem_sig f).mp hf
  simp only [msrSymbols, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (cases p with | nil => rfl | cons b bs => cases b <;> rfl)

def mkFrShape (f : Fact) : Bool :=
  if f.symbol.name = "Fr" then
    match f.args with
    | [.var v] => (v.sort == .fresh) && (f.symbol == (frFact (.var v)).symbol)
    | _ => false
  else true

def mkMKVar : Var := ⟨"MK", .fresh⟩
def mkPANVar : Var := ⟨"PAN", .fresh⟩
def mkFrGuard (n : String) (r : Rule) (σ : Subst) : Prop :=
  ∀ f ∈ r.prems, f.symbol.name = "Fr" → (r.name = "Create_Card_C8" ∧ f = frFact (.var mkMKVar)) ∨ ∀ t ∈ f.args, mkSafe n (t.subst σ)
def mkKeyGuard (n : String) (p : Term) (r : Rule) (σ : Subst) : Prop :=
  r = rule_Create_Card_C8 → mkSafe n (σ mkMKVar) ∨ exE (σ mkPANVar) p

def mkCanon (S : List Fact) := ∀ f ∈ S, f.symbol.name = "Fr" → ∃ x : String, f = frFact (exFresh x)
def mkNoComp (p : Term) (tr : List (List Fact)) := ∀ as ∈ tr, ¬ mkOccurs (mkComp p) as

def mkInv (n : String) (p : Term) (S : List Fact) (tr : List (List Fact)) (ns : List Term) : Prop :=
  mkCanon S ∧ mkFrCount n S ≤ 1 ∧
  (frFact (exFresh n) ∈ S → exFresh n ∈ ns) ∧
  (mkOrigin n p tr → ¬ mkReady n S ns) ∧
  (mkNoComp p tr → mkLive n p S tr ns → mkCleanRunState n p S ∧ mkCleanActs n tr)

theorem mk_unary : ∀ {s b t f}, exFE (exF s b [t]) f → ∃ u, f = exF s b [u] ∧ exE t u := by
  intro s b t ⟨sym,ls⟩ ⟨hs,he⟩
  change (⟨s,b,1⟩ : FactSymbol) = sym at hs
  subst sym
  change List.Forall₂ exE [t] ls at he
  cases he with
  | cons h ht => cases ht; exact ⟨_,rfl,h⟩

theorem mk_rel_count : ∀ {M N : Multiset Fact} {x : Fact}, exEE M N → (∀ a ∈ M, ∀ b ∈ N, exFE a b → (a = x ↔ b = x)) → M.count x = N.count x := by
  intro M N x h
  induction h with
  | zero => simp
  | @cons a b M N e h ih =>
    intro hmatch
    have hm := hmatch a (by simp) b (by simp) e
    have he := ih (fun c hc d hd ed => hmatch c (Multiset.mem_cons_of_mem hc) d (Multiset.mem_cons_of_mem hd) ed)
    rw [Multiset.count_cons, Multiset.count_cons, he]
    by_cases h : a = x
    · simp [h, hm.mp h]
    · have hh : b ≠ x := fun e => h (hm.mpr e)
      simp [Ne.symm h, Ne.symm hh]

theorem mk_secret_template : ∀ {r} {σ : Subst} {n}, r ∈ thy.protocol → (∃ a ∈ (r.subst σ).acts, exFE (mkSecret n) a) → r = rule_Create_Card_C8 ∧ exE (exFresh n) (σ mkMKVar) := by
  intro r σ n hr ⟨a,ha,he⟩
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp ha
  have hn : g.symbol.name = "SecretMK" := (congrArg FactSymbol.name he.1).symm
  rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · have ht : ∀ q ∈ msrRules, q = rule_Create_Card_C8 ∨ (∀ g ∈ q.acts, g.symbol.name ≠ "SecretMK") := by
      intro q hq
      simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (left; rfl) | (right; decide)
    obtain rfl := (ht r ((msr_mem_rules r).mp hr)).resolve_right (fun h => h g hg hn)
    have hge : g = exF "SecretMK" false [.var mkMKVar] := (by decide : ∀ f ∈ rule_Create_Card_C8.acts, f.symbol.name = "SecretMK" → f = exF "SecretMK" false [.var mkMKVar]) g hg hn
    subst g
    exact ⟨rfl, (TamarinLib.Forall2.cons_iff _).mp he.2 |>.1⟩
  · simp [MD.out] at hg
  · have e := Multiset.mem_singleton.mp hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem mk_card_name : ∀ r ∈ thy.rules, r.name = "Create_Card_C8" → r = rule_Create_Card_C8 := by
  intro r hr e
  have hs := (msr_mem_rules r).mp hr
  simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (exfalso; exact (by decide : _ ≠ _) e)

theorem mk_fr_shape : ∀ r ∈ thy.protocol, ∀ f ∈ r.prems, f.symbol.name = "Fr" → ∃ v : Var, v.sort = .fresh ∧ f = frFact (.var v) := by
  intro r hr f hf hn
  have h : mkFrShape f = true := by
    rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨s,hs,rfl⟩
    · have ht : ∀ q ∈ msrRules, ∀ g ∈ q.prems, mkFrShape g = true := by
        intro q hq
        simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals exact of_decide_eq_true rfl
      exact ht r ((msr_mem_rules r).mp hr) f hf
    · obtain rfl := Multiset.mem_singleton.mp hf; rfl
    · obtain rfl := Multiset.mem_singleton.mp hf; rfl
    · obtain rfl := Multiset.mem_singleton.mp hf; rfl
    · simp [MD.pub] at hf
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hf)
      rfl
  rcases f with ⟨sym,ls⟩
  unfold mkFrShape at h
  rw [if_pos hn] at h
  split at h
  · rename_i v hls
    change ls = [.var v] at hls
    subst ls
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨v,h.1,congrArg (fun s => (⟨s,[.var v]⟩ : TamarinLib.Fact)) h.2⟩
  · contradiction

theorem mk_rule_clean : ∀ {n p r} {σ : Subst}, r ∈ thy.rules → σ.valuation thy.sig → (∀ f ∈ r.prems, mkFactSafe n p (f.subst σ)) → mkFrGuard n r σ → mkKeyGuard n p r σ → (¬ ∃ a ∈ (r.subst σ).acts, exFE (mkComp p) a) → ∀ f ∈ r.concs, mkFactSafe n p (f.subst σ) := by
  intro n p r σ hr hσ hp hfr hm hn
  have hpub (s : String) : mkSafe n (σ ⟨s,.pub⟩) := by
    obtain ⟨v,hv⟩ := mk_pub_val hσ ⟨s,.pub⟩ rfl
    rw [hv]; exact mk_safe_pub _ _
  have hm' : r.name = "Create_Card_C8" → mkSafe n (σ mkMKVar) ∨ exE (σ mkPANVar) p := fun h => hm (mk_card_name r hr h)
  unfold mkFrGuard at hfr
  have hr := (msr_mem_rules r).mp hr
  simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [rule_Terminal_Issuer_Network, rule_Generate_Amount_Low, rule_Generate_Amount_High, rule_Generate_ATC, rule_Create_CA, rule_Create_Issuer, rule_Compromise_CA, rule_Compromise_Issuer, rule_Compromise_Issuer_Card_ShK, rule_Compromise_Card_ECC, rule_Compromise_Terminal_ECC, rule_Set_PIN, rule_Create_Card_C8, rule_Set_Records_C8, rule_Terminal_Sends_GPO_C8, rule_Card_Responds_To_GPO_C8, rule_Terminal_Receives_GPO_Respondse_C8, rule_Terminal_Sends_RRP_C8, rule_Card_Responds_To_RRP_C8, rule_Terminal_Sends_ReadRecord_C8, rule_Card_Responds_To_ReadRecord_C8, rule_Terminal_Receives_Records_LocalAuth_C8, rule_Terminal_Receives_Records_NoLocalAuth_C8, rule_Terminal_Sends_GenerateAC_C8, rule_Card_Responds_To_GenerateAC_CopyIAD_C8, rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8, rule_Terminal_Receives_AC_CopyIAD_C8, rule_Terminal_Receives_AC_NoCopyIAD_C8, rule_Terminal_Processes_CVM_NoCVM_C8, rule_Terminal_Processes_CVM_OnlinePIN_C8, rule_Terminal_Processes_CVM_ODCVM_C8, rule_Terminal_Sends_Transaction_to_Issuer_C8, rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8, rule_Issuer_Receives_CopyIAD_AC, rule_Issuer_Receives_NoCopyIAD_AC, rule_Issuer_Receives_AC_CopyIAD_Failed, rule_Issuer_Receives_AC_NoCopyIAD_Failed, rule_Issuer_Processes_CVM_NotOnlinePIN, rule_Issuer_Processes_CVM_OnlinePIN, rule_Issuer_Commits, Multiset.mem_coe, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true, true_and, false_and, false_or, mk_fact_sub, if_pos, if_neg, List.map_cons, List.map_nil, Term.subst_var', Term.subst_const', Term.subst_app', mk_safe_constructors, mk_safe_opaque, mk_safe_pub, frFact, hpub, mkMKVar, mkPANVar] at hp hfr hm' ⊢
  all_goals try solve | tauto
  have hnp : ¬ exE (σ ⟨"PAN",.fresh⟩) p := by
    intro e
    apply hn
    let g : Fact := exF "Compromise" false [.var ⟨"PAN",.fresh⟩]
    have hmem : g ∈ rule_Compromise_Issuer_Card_ShK.acts := by decide
    exact ⟨g.subst σ, Multiset.mem_map.mpr ⟨g,hmem,rfl⟩, rfl, .cons e.symm .nil⟩
  tauto

theorem mk_new_info : ∀ {S S' ri} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → σ.valuation thy.sig → (freshRule.subst σ ∈ gri thy.sig (thy.protocol ∪ {freshRule})) → (freshRule.subst σ = ri) → ∃ s : String, ri.acts = 0 ∧ (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (exFresh s)} ∧ NewFresh (S : Multiset Fact) (S' : Multiset Fact) (exFresh s) := by
  intro S S' ri σ hst hσ _ e
  subst ri
  obtain ⟨s,hs⟩ := mk_fresh_val hσ ⟨"x",.fresh⟩ rfl
  obtain ⟨_,_,_,_,_,hst,_,_⟩ := hst
  have he : (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (exFresh s)} := by
    simpa [freshRule, Rule.subst, lfacts, frFact, Fact.subst, hs] using hst
  refine ⟨s, rfl, he, ?_⟩
  rw [newFresh_iff, he, Multiset.add_comm, Multiset.add_sub_cancel_right]

theorem mk_hon_pan : ∀ {σ : Subst} {m}, σ.valuation thy.sig → (∃ a ∈ (rule_Create_Card_C8.subst σ).acts, exFE (exHon (exFresh m)) a) → exE (σ mkPANVar) (exFresh m) := by
  intro σ m hσ ⟨a,ha,he⟩
  rw [Rule.subst_acts] at ha
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp ha
  have hn : g.symbol.name = "Honest" := (congrArg FactSymbol.name he.1).symm
  have hg' : g = exHon (.var ⟨"CA",.pub⟩) ∨ g = exHon (.var ⟨"Issuer",.pub⟩) ∨ g = exHon (.var mkPANVar) := (by decide : ∀ g ∈ rule_Create_Card_C8.acts, g.symbol.name = "Honest" → g = exHon (.var ⟨"CA",.pub⟩) ∨ g = exHon (.var ⟨"Issuer",.pub⟩) ∨ g = exHon (.var mkPANVar)) g hg hn
  rcases hg' with rfl | rfl | rfl
  · obtain ⟨s,hs⟩ := mk_pub_val hσ ⟨"CA",.pub⟩ rfl
    have h : exE (exFresh m) (σ ⟨"CA",.pub⟩) := (TamarinLib.Forall2.cons_iff _).mp he.2 |>.1
    rw [hs] at h
    exact False.elim ((mk_safe_const.mp ((mk_safe_equiv h).mpr (mk_safe_pub m s))) rfl)
  · obtain ⟨s,hs⟩ := mk_pub_val hσ ⟨"Issuer",.pub⟩ rfl
    have h : exE (exFresh m) (σ ⟨"Issuer",.pub⟩) := (TamarinLib.Forall2.cons_iff _).mp he.2 |>.1
    rw [hs] at h
    exact False.elim ((mk_safe_const.mp ((mk_safe_equiv h).mpr (mk_safe_pub m s))) rfl)
  · exact ((TamarinLib.Forall2.cons_iff _).mp he.2 |>.1).symm

theorem mk_occ_transfer : ∀ {M N : Multiset Fact} {f : Fact}, exEE M N → ((∃ a ∈ M, exFE f a) ↔ (∃ a ∈ N, exFE f a)) := by
  intro M N f h
  constructor
  · rintro ⟨a,ha,he⟩; obtain ⟨b,hb,eg⟩ := h.mem ha; exact ⟨b,hb,he.trans eg⟩
  · rintro ⟨a,ha,he⟩; obtain ⟨b,hb,eg⟩ := h.symm.mem ha; exact ⟨b,hb,he.trans eg⟩

theorem mk_two_count : ∀ {M : Multiset Fact} {f g t : Fact} {F : Fact → Fact}, f ∈ M → g ∈ M → f ≠ g → F f = t → F g = t → 2 ≤ (M.map F).count t := by
  intro M f g t F hf hg hne h1 h2
  have hg' : g ∈ M.erase f := Multiset.mem_erase_of_ne hne.symm |>.mpr hg
  have he := Multiset.cons_erase hf
  have he' := Multiset.cons_erase hg'
  rw [← he, ← he', Multiset.map_cons, Multiset.map_cons, h1, h2, Multiset.count_cons, Multiset.count_cons]
  simp

theorem mk_step_count : ∀ {n S S' ri r} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → mkCanon S → mkFrCount n S' = mkFrCount n S - ((r.subst σ).prems.count (frFact (exFresh n))) ∧ (r.subst σ).prems.count (frFact (exFresh n)) ≤ mkFrCount n S ∧ mkCanon S' := by
  intro n S S' ri r σ hst hr hσ he hc
  have nofr : ∀ c ∈ ri.concs, c.symbol.name ≠ "Fr" := by
    intro c hc hn
    obtain ⟨g,hg,eg⟩ := he.2.2.2.mem hc
    obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp hg
    exact mk_protocol_no_fr r hr f hf ((congrArg FactSymbol.name eg.1).symm.trans hn)
  have hcount := mk_rel_count (x := frFact (exFresh n)) he.2.1 (by
    intro a ha b hb e
    constructor
    · intro h; subst a
      obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp hb
      have hn : f.symbol.name = "Fr" := (congrArg FactSymbol.name e.1).symm
      obtain ⟨v,hv,rfl⟩ := mk_fr_shape r hr f hf hn
      obtain ⟨s,hs⟩ := mk_fresh_val hσ v hv
      change frFact (σ v) = frFact (exFresh n)
      have ee : exE (exFresh n) (σ v) := (TamarinLib.Forall2.cons_iff _).mp e.2 |>.1
      rw [hs] at ee
      rw [hs,mk_eq_fresh ee]
    · intro h; subst b
      have hn : a.symbol.name = "Fr" := congrArg FactSymbol.name e.1
      obtain ⟨s,rfl⟩ := hc a (hst.mem_prem ha) hn
      have hh : exE (exFresh s) (exFresh n) := (TamarinLib.Forall2.cons_iff _).mp e.2 |>.1
      rw [mk_eq_fresh hh])
  have hold := hst
  obtain ⟨_,_,_,_,_,hstate,hlin,_⟩ := hst
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at hstate
  have hz : ri.concs.count (frFact (exFresh n)) = 0 := Multiset.count_eq_zero.mpr (fun h => nofr _ h rfl)
  have hfilter : (lfacts ri.prems).count (frFact (exFresh n)) = ri.prems.count (frFact (exFresh n)) := by simp [lfacts,Multiset.count_filter,frFact]
  refine ⟨?_,?_,?_⟩
  · unfold mkFrCount; rw [hstate, Multiset.count_add, Multiset.count_sub, hz, Nat.add_zero, hfilter, hcount]
  · have hh := Multiset.count_le_of_le (frFact (exFresh n)) hlin
    rwa [hfilter,hcount] at hh
  · intro f hf hn
    rcases hold.mem_succ hf with h | h
    · exact hc f h hn
    · exact (nofr f h hn).elim

theorem mk_count_pos : ∀ {n S}, 0 < mkFrCount n S ↔ frFact (exFresh n) ∈ S := by
  intro n S
  exact Multiset.count_pos.trans Multiset.mem_coe

theorem mk_origin_new : ∀ {n m} {r ri : Rule} {as : List Fact} {σ : Subst}, r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = ↑as → mkOccurs (mkSecret n) as → r = rule_Create_Card_C8 ∧ σ mkMKVar = exFresh n ∧ (mkOccurs (exHon (exFresh m)) as → exE (σ mkPANVar) (exFresh m)) := by
  intro n m r ri as σ hr hσ he ha hs
  have ect : exEE (↑as : Multiset Fact) (r.subst σ).acts := ha ▸ he.2.2.1
  have trans (f : Fact) (h : mkOccurs f as) : ∃ a ∈ (r.subst σ).acts, exFE f a := by
    obtain ⟨a,ha,he⟩ := h
    exact (mk_occ_transfer ect).mp ⟨a,Multiset.mem_coe.mpr ha,he⟩
  obtain ⟨rfl,hm⟩ := mk_secret_template hr (trans _ hs)
  obtain ⟨k,hk⟩ := mk_fresh_val hσ mkMKVar rfl
  rw [hk] at hm
  exact ⟨rfl,hk.trans (congrArg exFresh (mk_eq_fresh hm).symm),fun hh => mk_hon_pan hσ (trans _ hh)⟩

theorem mk_rule_no_k : ∀ r ∈ thy.rules, ∀ a ∈ r.acts, a.symbol.name ≠ "K" := by
  intro r hr
  have h := (msr_mem_rules r).mp hr
  simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

theorem mk_count_prem : ∀ {n : String} {r : Rule} {σ : Subst} {f : Fact}, f ∈ r.prems → f.subst σ = frFact (exFresh n) → 0 < (r.subst σ).prems.count (frFact (exFresh n)) := by
  intro n r σ f hf he
  apply Multiset.count_pos.mpr
  rw [Rule.subst_prems]
  exact Multiset.mem_map.mpr ⟨f,hf,he⟩

theorem mk_mk_prem : frFact (.var mkMKVar) ∈ rule_Create_Card_C8.prems := by
  decide

theorem mk_step_no_new : ∀ {S S' ri r} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → r ∈ thy.protocol → ri.EqE thy.equations thy.sig (r.subst σ) → ∀ x, ¬ NewFresh (S : Multiset Fact) (S' : Multiset Fact) x := by
  intro S S' ri r σ hst hr he
  apply hst.not_newFresh
  intro c hm hn
  obtain ⟨g,hg,eg⟩ := he.2.2.2.mem hm
  obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.mp hg
  exact mk_protocol_no_fr r hr f hf ((congrArg FactSymbol.name eg.1).symm.trans hn)

theorem mk_new_state : ∀ {n m} {S S' : List TamarinLib.Fact} {tr ns} {s : String}, (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (exFresh s)} → exFresh s ∉ ns → mkInv n (exFresh m) S tr ns → mkInv n (exFresh m) S' (tr ++ [[]]) (exFresh s :: ns) := by
  intro n m S S' tr ns s hst hx ⟨hc,hc1,hseen,hor,hgood⟩
  have hmem (f : TamarinLib.Fact) : f ∈ S' ↔ f ∈ S ∨ f = frFact (exFresh s) := by
    rw [← Multiset.mem_coe, hst, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_singleton]
  have ho : mkOrigin n (exFresh m) (tr ++ [[]]) ↔ mkOrigin n (exFresh m) tr := by
    unfold mkOrigin
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨as,h,hs,hh⟩; rcases h with h | rfl
      · exact ⟨as,h,hs,hh⟩
      · simp [mkOccurs] at hs
    · rintro ⟨as,h,hs,hh⟩; exact ⟨as,Or.inl h,hs,hh⟩
  have hR : mkReady n S' (exFresh s :: ns) → mkReady n S ns := by
    rintro (hv | hv)
    · exact Or.inl (fun h => hv (List.mem_cons_of_mem _ h))
    · rcases (hmem _).mp hv with h | h
      · exact Or.inr h
      · have e : n = s := by simpa [frFact] using h
        subst s; exact Or.inl hx
  refine ⟨?_,?_,?_,fun h hh => hor (ho.mp h) (hR hh),?_⟩
  · intro f hf hn; rcases (hmem f).mp hf with h | rfl
    · exact hc f h hn
    · exact ⟨s,rfl⟩
  · unfold mkFrCount at *
    rw [hst, Multiset.count_add, Multiset.count_singleton]
    split
    · rename_i e
      have eg : n = s := by simpa [frFact] using e
      subst s
      have hz : (S : Multiset Fact).count (frFact (exFresh n)) = 0 := Multiset.count_eq_zero.mpr (fun h => hx (hseen (Multiset.mem_coe.mp h)))
      simp [hz]
    · omega
  · intro h; rcases (hmem _).mp h with h | h
    · exact List.mem_cons_of_mem _ (hseen h)
    · have e : n = s := by simpa [frFact] using h
      subst s; exact List.mem_cons_self
  · intro hn hl
    obtain ⟨hs,ht⟩ := hgood (fun a ha => hn a (List.mem_append_left _ ha)) (hl.elim (fun h => Or.inl (hR h)) (fun h => Or.inr (ho.mp h)))
    constructor
    · intro f hf; rcases (hmem _).mp hf with h | rfl
      · exact hs f h
      · trivial
    · intro as ha f hf he; rw [List.mem_append, List.mem_singleton] at ha
      rcases ha with h | rfl
      · exact ht as h f hf he
      · simp at hf

theorem mk_template_clean : ∀ {n p r} {σ : Subst}, r ∈ thy.protocol → σ.valuation thy.sig → (∀ f ∈ r.prems, mkFactSafe n p (f.subst σ)) → mkFrGuard n r σ → mkKeyGuard n p r σ → (¬ ∃ a ∈ (r.subst σ).acts, exFE (mkComp p) a) → (∀ f ∈ r.concs, mkFactSafe n p (f.subst σ)) ∧ (∀ f ∈ r.acts, f.symbol.name = "K" → mkFactSafe n p (f.subst σ)) := by
  intro n p r σ hr hv hp hf hm hn
  rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨s,hs,rfl⟩
  · exact ⟨mk_rule_clean h hv hp hf hm hn, fun f hmem he => (mk_rule_no_k _ h f hmem he).elim⟩
  · have hs : mkSafe n (σ ⟨"x.0",.msg⟩) := (hp _ (Multiset.mem_singleton_self _)) _ List.mem_cons_self
    constructor
    · intro f h; obtain rfl := Multiset.mem_singleton.mp h
      exact fun t ht => (List.mem_singleton.mp ht).symm ▸ hs
    · simp [MD.out]
  · have hs : mkSafe n (σ ⟨"x.0",.msg⟩) := (hp _ (Multiset.mem_singleton_self _)) _ List.mem_cons_self
    constructor
    · intro f h; obtain rfl := Multiset.mem_singleton.mp h
      exact fun t ht => (List.mem_singleton.mp ht).symm ▸ hs
    · intro f h _; obtain rfl := Multiset.mem_singleton.mp h; exact hp _ (Multiset.mem_singleton_self _)
  · have hs : ∀ t ∈ [MD.x 0 .fresh], mkSafe n (t.subst σ) := by
      rcases hf (frFact (MD.x 0 .fresh)) (Multiset.mem_singleton_self _) rfl with h | h
      · exact False.elim ((by decide : MD.fresh.name ≠ "Create_Card_C8") h.1)
      · exact h
    constructor
    · intro f h; obtain rfl := Multiset.mem_singleton.mp h
      change ∀ t ∈ [Term.subst σ (MD.x 0 .fresh)], mkSafe n t
      simpa only [List.forall_mem_singleton] using hs
    · simp [MD.fresh]
  · obtain ⟨s,hs⟩ := mk_pub_val hv ⟨"x.0",.pub⟩ rfl
    constructor
    · intro f h; obtain rfl := Multiset.mem_singleton.mp h
      change ∀ t ∈ [σ ⟨"x.0",.pub⟩], mkSafe n t
      simpa [hs] using mk_safe_pub n s
    · simp [MD.pub]
  · constructor
    · intro f h; obtain rfl := Multiset.mem_singleton.mp h
      change ∀ t ∈ [Term.subst σ (.app s (MD.args s.arity))], mkSafe n t
      rw [List.forall_mem_singleton, Term.subst_app']
      apply mk_fn_safe hs (by simp [MD.args])
      intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      have hg := hp (kFact u) (Multiset.mem_coe.mpr (List.mem_map_of_mem hu))
      change ∀ k ∈ [Term.subst σ u], mkSafe n k at hg
      exact hg _ (by simp)
    · simp [MD.fn]

theorem mk_fired_clean : ∀ {n p S S' r ri tr} {as : List TamarinLib.Fact} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = ↑as → mkFrGuard n r σ → mkKeyGuard n p r σ → mkNoComp p (tr ++ [as]) → mkCleanRunState n p S → mkCleanActs n tr → mkCleanRunState n p S' ∧ mkCleanActs n (tr ++ [as]) := by
  intro n p S S' r ri tr as σ hst hr hv he ha hf hm hnc hstate htrace
  have hpre : ∀ f ∈ r.prems, mkFactSafe n p (f.subst σ) := by
    intro f hf
    obtain ⟨g,hg,eg⟩ := he.2.1.symm.mem (Multiset.mem_map.mpr ⟨f,hf,rfl⟩)
    exact (mk_fact_safe_equiv eg).mpr (hstate g (hst.mem_prem hg))
  have hn : ¬ ∃ a ∈ (r.subst σ).acts, exFE (mkComp p) a := by
    intro h
    have eh : exEE (↑as : Multiset Fact) (r.subst σ).acts := ha ▸ he.2.2.1
    obtain ⟨a,haa,hea⟩ := (mk_occ_transfer eh).mpr h
    exact hnc as (by simp) ⟨a,Multiset.mem_coe.mp haa,hea⟩
  obtain ⟨hconc,hact⟩ := mk_template_clean hr hv hpre hf hm hn
  constructor
  · intro f hmem
    rcases hst.mem_succ hmem with h | h
    · exact hstate f h
    · obtain ⟨g,hg,eg⟩ := he.2.2.2.mem h
      obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hg
      exact (mk_fact_safe_equiv eg).mpr (hconc u hu)
  · intro a haa f hf heK
    rw [List.mem_append,List.mem_singleton] at haa
    rcases haa with h | rfl
    · exact htrace a h f hf heK
    · have hfa : f ∈ ri.acts := ha ▸ (Multiset.mem_coe.mpr hf)
      obtain ⟨g,hg,eg⟩ := he.2.2.1.mem hfa
      obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hg
      have hUs : u.symbol.name = "K" := (congrArg FactSymbol.name eg.1).symm.trans heK
      have hfs := (mk_fact_safe_equiv eg).mpr (hact u hu hUs)
      exact (mk_fact_normal (by simp [heK]) (by simp [heK])).mp hfs

theorem mk_step_lifecycle : ∀ {n m S S' tr ns ri r} {as : List TamarinLib.Fact} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = ↑as → mkCanon S → mkFrCount n S ≤ 1 → (frFact (exFresh n) ∈ S → exFresh n ∈ ns) → (mkOrigin n (exFresh m) tr → ¬ mkReady n S ns) → mkCanon S' ∧ mkFrCount n S' ≤ 1 ∧ (frFact (exFresh n) ∈ S' → exFresh n ∈ ns) ∧ (mkOrigin n (exFresh m) (tr ++ [as]) → ¬ mkReady n S' ns) ∧ (mkLive n (exFresh m) S' (tr ++ [as]) ns → mkLive n (exFresh m) S tr ns ∧ mkFrGuard n r σ ∧ mkKeyGuard n (exFresh m) r σ) := by
  intro n m S S' tr ns ri r as σ hst hr hv he ha hc h1 hseen ho
  obtain ⟨hd,hle,hc'⟩ := mk_step_count hst hr hv he hc (n:=n)
  let k := (r.subst σ).prems.count (frFact (exFresh n))
  change mkFrCount n S' = mkFrCount n S - k at hd
  change k ≤ mkFrCount n S at hle
  have hsle : mkFrCount n S' ≤ mkFrCount n S := by omega
  have oldReady : mkReady n S' ns → mkReady n S ns := by
    intro h; rcases h with h | h
    · exact Or.inl h
    · have hp := mk_count_pos.mpr h
      exact Or.inr (mk_count_pos.mp (by omega))
  have useReady : 0 < k → mkReady n S ns := fun hk => Or.inr (mk_count_pos.mp (by omega))
  have useSpent : 0 < k → ¬ mkReady n S' ns := by
    intro hk h; rcases h with h | h
    · exact h (hseen (mk_count_pos.mp (by omega)))
    · have hh := mk_count_pos.mpr h
      omega
  have hsNew : mkOccurs (mkSecret n) as → r = rule_Create_Card_C8 ∧ σ mkMKVar = exFresh n ∧ (mkOccurs (exHon (exFresh m)) as → exE (σ mkPANVar) (exFresh m)) := mk_origin_new hr hv he ha
  have hsplit : mkOrigin n (exFresh m) (tr ++ [as]) → mkOrigin n (exFresh m) tr ∨ (mkOccurs (mkSecret n) as ∧ mkOccurs (exHon (exFresh m)) as) := by
    rintro ⟨a,hm,hs,hh⟩; rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact Or.inl ⟨a,hm,hs,hh⟩
    · exact Or.inr ⟨hs,hh⟩
  have useMK : r = rule_Create_Card_C8 → σ mkMKVar = exFresh n → 0 < k := by
    intro er h; subst r
    exact mk_count_prem mk_mk_prem (congrArg frFact h)
  refine ⟨hc',by omega,fun hf => hseen (mk_count_pos.mp (by have := mk_count_pos.mpr hf; omega)),?_,?_⟩
  · intro hh
    rcases hsplit hh with h | ⟨h,_⟩
    · exact fun e => ho h (oldReady e)
    · obtain ⟨er,hm,_⟩ := hsNew h
      exact useSpent (useMK er hm)
  · intro hl
    have onlyNew : 0 < k → mkOccurs (mkSecret n) as ∧ mkOccurs (exHon (exFresh m)) as := by
      intro hk
      rcases hl with h | h
      · exact (useSpent hk h).elim
      · exact (hsplit h).resolve_left (fun g => ho g (useReady hk))
    refine ⟨?_,?_,?_⟩
    · rcases hl with h | h
      · exact Or.inl (oldReady h)
      · rcases hsplit h with h | ⟨h,_⟩
        · exact Or.inr h
        · obtain ⟨er,hm,_⟩ := hsNew h
          exact Or.inl (useReady (useMK er hm))
    · intro f hf hn
      obtain ⟨v,hv',rfl⟩ := mk_fr_shape r hr f hf hn
      obtain ⟨s,hs⟩ := mk_fresh_val hv v hv'
      by_cases e : s = n
      · subst s
        have hk : 0 < k := mk_count_prem hf (congrArg frFact hs)
        obtain ⟨er,hm,_⟩ := hsNew (onlyNew hk).1
        subst r
        left
        refine ⟨rfl,?_⟩
        by_contra hne
        have ht := mk_two_count (F := Fact.subst σ) hf mk_mk_prem hne (congrArg frFact hs) (congrArg frFact hm)
        change 2 ≤ k at ht
        omega
      · right
        change ∀ t ∈ [Term.var v], mkSafe n (t.subst σ)
        rw [List.forall_mem_singleton, Term.subst_var, hs]
        exact mk_safe_const.mpr (by simpa using e)
    · intro er
      obtain ⟨s,hs⟩ := mk_fresh_val hv mkMKVar rfl
      by_cases e : s = n
      · subst s
        obtain ⟨hsec,hhon⟩ := onlyNew (useMK er hs)
        exact Or.inr ((hsNew hsec).2.2 hhon)
      · left; rw [hs]; exact mk_safe_const.mpr (by simpa using e)

theorem mk_secret_source : ∀ {r} {σ : Subst} {x : Term}, r ∈ thy.protocol → (∃ a ∈ (r.subst σ).acts, exFE (exF "SecretMK" false [x]) a) → r = rule_Create_Card_C8 ∧ exE x (σ mkMKVar) := by
  intro r σ x hr ⟨a,ha,he⟩
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp ha
  have hn : g.symbol.name = "SecretMK" := (congrArg FactSymbol.name he.1).symm
  rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · have ht : ∀ q ∈ msrRules, q = rule_Create_Card_C8 ∨ (∀ g ∈ q.acts, g.symbol.name ≠ "SecretMK") := by
      intro q hq
      simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (left; rfl) | (right; decide)
    obtain rfl := (ht r ((msr_mem_rules r).mp hr)).resolve_right (fun h => h g hg hn)
    have hge : g = exF "SecretMK" false [.var mkMKVar] := (by decide : ∀ f ∈ rule_Create_Card_C8.acts, f.symbol.name = "SecretMK" → f = exF "SecretMK" false [.var mkMKVar]) g hg hn
    subst g
    exact ⟨rfl, (TamarinLib.Forall2.cons_iff _).mp he.2 |>.1⟩
  · simp [MD.out] at hg
  · have e := Multiset.mem_singleton.mp hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem mk_step_cases : ∀ {S S' ri}, LStep thy.equations thy.sig thy.protocol S ri S' → (∃ r ∈ thy.protocol, ∃ σ : Subst, σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ)) ∨ (∃ s : String, ri.acts = 0 ∧ (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (exFresh s)} ∧ NewFresh (S : Multiset Fact) (S' : Multiset Fact) (exFresh s)) := by
  intro S S' ri hst
  have hold := hst
  obtain ⟨inst,hi,_,he,hex,_,_,_⟩ := hst
  obtain ⟨r,hr,σ,hv,rfl⟩ := hi
  rcases hr with hr | hr
  · exact Or.inl ⟨r,hr,σ,hv,he⟩
  · have e : r = freshRule := hr
    subst r
    have hf : freshRule.subst σ ∈ gri thy.sig {freshRule} := ⟨_,by simp,σ,hv,rfl⟩
    exact Or.inr (mk_new_info hold hv ⟨_,Set.mem_union_right _ (by simp),σ,hv,rfl⟩ (hex hf).symm)

theorem mk_act_read : ∀ {tr : List (List TamarinLib.Fact)} {f : TamarinLib.Fact} {i : String} {θ : Valuation thy.sig}, (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists tr) θ ↔ ∃ (k : Nat) (as : List TamarinLib.Fact), θ.1 ⟨i,.temp⟩ = tp ((k : Rat) + 1) ∧ tr[k]? = some as ∧ mkOccurs (f.subst θ.1) as := by
  intro tr f i θ
  rw [Formula.sat_act]
  constructor
  · rintro ⟨k,hk,as,ha,ho⟩; exact ⟨k,as,hk,ha,ho⟩
  · rintro ⟨k,as,hk,ha,ho⟩; exact ⟨k,hk,as,ha,ho⟩

theorem mk_run_invariant : ∀ {S tr ns}, exRun S tr ns → ∀ n m : String, mkInv n (exFresh m) S tr ns := by
  intro S tr ns h n m
  induction h with
  | nil => simp [mkInv,mkCanon,mkFrCount,mkOrigin,mkCleanRunState,mkCleanActs]
  | step as h hst hacts hnf ih =>
    rcases mk_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨s,_,_,hnew⟩
    · obtain ⟨hcanon,hcount,hseen,ho,hgood⟩ := ih
      obtain ⟨hc,hc',hs,hor,hg⟩ := mk_step_lifecycle hst hr hv he hacts hcanon hcount hseen ho
      refine ⟨hc,hc',hs,hor,?_⟩
      intro hn hl
      obtain ⟨hprev,hfr,hm⟩ := hg hl
      obtain ⟨hp,ht⟩ := hgood (fun a ha => hn a (List.mem_append_left _ ha)) hprev
      exact mk_fired_clean hst hr hv he hacts hfr hm hn hp ht
    · exact (hnf _ hnew).elim
  | fresh as x h hst hacts hfx hns ih =>
    rcases mk_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨s,ha,hs,hnew⟩
    · exact (mk_step_no_new hst hr he _ hfx).elim
    · have has : as = [] := (Multiset.coe_eq_zero as).mp (hacts.symm.trans ha)
      subst as
      rw [newFresh_iff] at hfx hnew
      have hx : x = exFresh s := by
        have hh := Multiset.singleton_inj.mp (hfx.symm.trans hnew)
        simpa [frFact] using hh
      subst x
      exact mk_new_state hs hns ih

theorem mk_step_source : ∀ {S S' ri} {as : List TamarinLib.Fact} {x : Term}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑as → mkOccurs (exF "SecretMK" false [x]) as → ∃ n m : String, exE x (exFresh n) ∧ mkOccurs (mkSecret n) as ∧ mkOccurs (exHon (exFresh m)) as := by
  intro S S' ri as x hst ha ⟨a,hm,ea⟩
  rcases mk_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨s,hz,_,_⟩
  · have ect : exEE (↑as : Multiset Fact) (r.subst σ).acts := ha ▸ he.2.2.1
    obtain ⟨rfl,hmk⟩ := mk_secret_source hr ((mk_occ_transfer ect).mp ⟨a,Multiset.mem_coe.mpr hm,ea⟩)
    obtain ⟨n,hn⟩ := mk_fresh_val hv mkMKVar rfl
    obtain ⟨m,hm'⟩ := mk_fresh_val hv mkPANVar rfl
    rw [hn] at hmk
    refine ⟨n,m,hmk,⟨a,hm,?_⟩,?_⟩
    · exact (show exFE (mkSecret n) (exF "SecretMK" false [x]) from ⟨rfl,.cons hmk.symm .nil⟩).trans ea
    · let f := exHon (.var mkPANVar)
      have hmem : f ∈ rule_Create_Card_C8.acts := by decide
      have hfe : exFE (exHon (exFresh m)) (f.subst σ) := ⟨rfl,.cons (EqE.of_eq hm'.symm) .nil⟩
      have h : ∃ g ∈ (rule_Create_Card_C8.subst σ).acts, exFE (exHon (exFresh m)) g := ⟨_, Multiset.mem_map.mpr ⟨f,hmem,rfl⟩,hfe⟩
      obtain ⟨g,hg,heg⟩ := (mk_occ_transfer ect).mpr h
      exact ⟨g,Multiset.mem_coe.mp hg,heg⟩
  · have has : as = [] := (Multiset.coe_eq_zero as).mp (ha.symm.trans hz)
    subst as
    simp at hm

theorem mk_run_source : ∀ {S tr ns}, exRun S tr ns → ∀ {as : List TamarinLib.Fact} {x : Term}, as ∈ tr → mkOccurs (exF "SecretMK" false [x]) as → ∃ n m : String, exE x (exFresh n) ∧ mkOccurs (mkSecret n) as ∧ mkOccurs (exHon (exFresh m)) as := by
  intro S tr ns h
  induction h with
  | nil => simp
  | step as h hst hacts hnf ih =>
    intro a x hm ho
    rw [List.mem_append,List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact ih hm ho
    · exact mk_step_source hst hacts ho
  | fresh as x h hst hacts hfx hns ih =>
    intro a y hm ho
    rw [List.mem_append,List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact ih hm ho
    · exact mk_step_source hst hacts ho

def ckSafe (n : String) (p : Term) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "Fr", _ => True
  | "ECCPrivKeyCard", a :: b :: _ => mkSafe n a ∧ (mkSafe n b ∨ exE a p)
  | _, ts => ∀ t ∈ ts, mkSafe n t

def ckVar : Var := ⟨"dC", .fresh⟩
def ckSecret (t : Term) := exF "SecretECCPrivkCard" false [t]
def ckOrigin (n : String) (p : Term) (tr : List (List Fact)) :=
  ∃ as ∈ tr, mkOccurs (ckSecret (exFresh n)) as ∧ mkOccurs (exHon p) as

def ckLive (n : String) (p : Term) (S : List Fact) (tr : List (List Fact)) (ns : List Term) := mkReady n S ns ∨ ckOrigin n p tr

def ckGuard (n : String) (r : Rule) (σ : Subst) : Prop :=
  ∀ f ∈ r.prems, f.symbol.name = "Fr" → (r = rule_Set_Records_C8 ∧ f = frFact (.var ckVar)) ∨ ∀ t ∈ f.args, mkSafe n (t.subst σ)
def ckKey (n : String) (p : Term) (r : Rule) (σ : Subst) : Prop :=
  r = rule_Set_Records_C8 → mkSafe n (σ ckVar) ∨ exE (σ mkPANVar) p

def ckInv (n : String) (p : Term) (S : List Fact) (tr : List (List Fact)) (ns : List Term) : Prop :=
  mkCanon S ∧ mkFrCount n S ≤ 1 ∧
  (frFact (exFresh n) ∈ S → exFresh n ∈ ns) ∧
  (ckOrigin n p tr → ¬ mkReady n S ns) ∧
  (mkNoComp p tr → ckLive n p S tr ns → (∀ f ∈ S, ckSafe n p f) ∧ mkCleanActs n tr)

theorem ck_safe_sub : ∀ n p σ s b k ts, ckSafe n p (Fact.subst σ ⟨⟨s,b,k⟩,ts⟩) ↔ (if s = "Fr" then True else if s = "ECCPrivKeyCard" then match ts with | a :: b :: _ => mkSafe n (a.subst σ) ∧ (mkSafe n (b.subst σ) ∨ exE (a.subst σ) p) | _ => ∀ t ∈ ts, mkSafe n (t.subst σ) else ∀ t ∈ ts, mkSafe n (t.subst σ)) := by
    intro n p σ s b k ts
    by_cases hfr : s = "Fr"
    · subst s; simp [ckSafe]
    by_cases hsh : s = "ECCPrivKeyCard"
    · subst s; rcases ts with _ | ⟨a,_|⟨c,ts⟩⟩ <;> simp [ckSafe, Fact.subst]
    · simp only [if_neg hfr, if_neg hsh, Fact.subst]
      unfold ckSafe
      dsimp only
      split <;> simp_all

theorem ck_safe_equiv : ∀ {n p a b}, exFE a b → (ckSafe n p a ↔ ckSafe n p b) := by
    intro n p ⟨sa,as⟩ ⟨sb,bs⟩ ⟨hs,he⟩
    change sa = sb at hs
    subst sb
    by_cases hfr : sa.name = "Fr"
    · simp [ckSafe, hfr]
    by_cases hsh : sa.name = "ECCPrivKeyCard"
    · cases he with
      | nil => rfl
      | cons h₁ hs =>
        cases hs with
        | nil =>
          unfold ckSafe
          simp only [hsh]
          change (∀ t ∈ [_], mkSafe n t) ↔ (∀ t ∈ [_], mkSafe n t)
          simpa only [List.forall_mem_singleton] using mk_safe_equiv (n := n) h₁
        | cons h₂ hs =>
          simp only [ckSafe, hsh]
          rw [mk_safe_equiv h₁, mk_safe_equiv h₂]
          exact and_congr_right (fun _ => or_congr_right (Iff.intro (fun h => h₁.symm.trans h) h₁.trans))
    · have aux : ∀ {xs ys : List Term}, List.Forall₂ exE xs ys → ((∀ t ∈ xs, mkSafe n t) ↔ (∀ t ∈ ys, mkSafe n t)) := by
        intro xs ys h
        induction h with
        | nil => simp
        | cons e _ ih => simp only [List.forall_mem_cons]; rw [mk_safe_equiv e, ih]
      have red : ∀ xs : List Term, ckSafe n p ⟨sa,xs⟩ = (∀ t ∈ xs, mkSafe n t) := by
        intro xs; unfold ckSafe; split <;> simp_all
      rw [red,red]; exact aux he

theorem ck_template_source : ∀ {r} {σ : Subst} {x : Term}, r ∈ thy.protocol → (∃ a ∈ (r.subst σ).acts, exFE (ckSecret x) a) → r = rule_Set_Records_C8 ∧ exE x (σ ckVar) := by
    intro r σ x hr ⟨a,ha,he⟩
    obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp ha
    have hn : g.symbol.name = "SecretECCPrivkCard" := (congrArg FactSymbol.name he.1).symm
    rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
    · have ht : ∀ q ∈ msrRules, q = rule_Set_Records_C8 ∨ (∀ g ∈ q.acts, g.symbol.name ≠ "SecretECCPrivkCard") := by
        intro q hq
        simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | (left; rfl) | (right; decide)
      obtain rfl := (ht r ((msr_mem_rules r).mp hr)).resolve_right (fun h => h g hg hn)
      have hge : g = ckSecret (.var ckVar) := (by decide : ∀ f ∈ rule_Set_Records_C8.acts, f.symbol.name = "SecretECCPrivkCard" → f = ckSecret (.var ckVar)) g hg hn
      subst g
      exact ⟨rfl, (TamarinLib.Forall2.cons_iff _).mp he.2 |>.1⟩
    · simp [MD.out] at hg
    · have e := Multiset.mem_singleton.mp hg; subst g; contradiction
    · simp [MD.fresh] at hg
    · simp [MD.pub] at hg
    · simp [MD.fn] at hg

theorem ck_hon_pan : ∀ {σ : Subst} {m}, σ.valuation thy.sig → (∃ a ∈ (rule_Set_Records_C8.subst σ).acts, exFE (exHon (exFresh m)) a) → exE (σ mkPANVar) (exFresh m) := by
    intro σ m hσ ⟨a,ha,he⟩
    rw [Rule.subst_acts] at ha
    obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp ha
    have hn : g.symbol.name = "Honest" := (congrArg FactSymbol.name he.1).symm
    have hg' : g = exHon (.var ⟨"CA",.pub⟩) ∨ g = exHon (.var ⟨"Issuer",.pub⟩) ∨ g = exHon (.var mkPANVar) := (by decide : ∀ g ∈ rule_Set_Records_C8.acts, g.symbol.name = "Honest" → g = exHon (.var ⟨"CA",.pub⟩) ∨ g = exHon (.var ⟨"Issuer",.pub⟩) ∨ g = exHon (.var mkPANVar)) g hg hn
    rcases hg' with rfl | rfl | rfl
    · obtain ⟨s,hs⟩ := mk_pub_val hσ ⟨"CA",.pub⟩ rfl
      have h : exE (exFresh m) (σ ⟨"CA",.pub⟩) := (TamarinLib.Forall2.cons_iff _).mp he.2 |>.1
      rw [hs] at h
      exact False.elim ((mk_safe_const.mp ((mk_safe_equiv h).mpr (mk_safe_pub m s))) rfl)
    · obtain ⟨s,hs⟩ := mk_pub_val hσ ⟨"Issuer",.pub⟩ rfl
      have h : exE (exFresh m) (σ ⟨"Issuer",.pub⟩) := (TamarinLib.Forall2.cons_iff _).mp he.2 |>.1
      rw [hs] at h
      exact False.elim ((mk_safe_const.mp ((mk_safe_equiv h).mpr (mk_safe_pub m s))) rfl)
    · exact ((TamarinLib.Forall2.cons_iff _).mp he.2 |>.1).symm

theorem ck_origin_new : ∀ {n m} {r ri : Rule} {as : List Fact} {σ : Subst}, r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = ↑as → mkOccurs (ckSecret (exFresh n)) as → r = rule_Set_Records_C8 ∧ σ ckVar = exFresh n ∧ (mkOccurs (exHon (exFresh m)) as → exE (σ mkPANVar) (exFresh m)) := by
    intro n m r ri as σ hr hσ he ha hs
    have ect : exEE (↑as : Multiset Fact) (r.subst σ).acts := ha ▸ he.2.2.1
    have transfer (f : Fact) (h : mkOccurs f as) : ∃ a ∈ (r.subst σ).acts, exFE f a := by
      obtain ⟨a,ha,he⟩ := h
      exact (mk_occ_transfer ect).mp ⟨a,Multiset.mem_coe.mpr ha,he⟩
    obtain ⟨rfl,hm⟩ := ck_template_source hr (transfer _ hs)
    obtain ⟨k,hk⟩ := mk_fresh_val hσ ckVar rfl
    rw [hk] at hm
    exact ⟨rfl,hk.trans (congrArg exFresh (mk_eq_fresh hm).symm),fun hh => ck_hon_pan hσ (transfer _ hh)⟩

theorem ck_step_source : ∀ {S S' ri} {as : List Fact} {x : Term}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑as → mkOccurs (ckSecret x) as → ∃ n m : String, exE x (exFresh n) ∧ mkOccurs (ckSecret (exFresh n)) as ∧ mkOccurs (exHon (exFresh m)) as := by
    intro S S' ri as x hst ha ⟨a,hm,ea⟩
    rcases mk_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨s,hz,_,_⟩
    · have ect : exEE (↑as : Multiset Fact) (r.subst σ).acts := ha ▸ he.2.2.1
      obtain ⟨rfl,hmk⟩ := ck_template_source hr ((mk_occ_transfer ect).mp ⟨a,Multiset.mem_coe.mpr hm,ea⟩)
      obtain ⟨n,hn⟩ := mk_fresh_val hv ckVar rfl
      obtain ⟨m,hm'⟩ := mk_fresh_val hv mkPANVar rfl
      rw [hn] at hmk
      refine ⟨n,m,hmk,⟨a,hm,?_⟩,?_⟩
      · exact (show exFE (ckSecret (exFresh n)) (ckSecret x) from ⟨rfl,.cons hmk.symm .nil⟩).trans ea
      · let f := exHon (.var mkPANVar)
        have hmem : f ∈ rule_Set_Records_C8.acts := by decide
        have hfe : exFE (exHon (exFresh m)) (f.subst σ) := ⟨rfl,.cons (EqE.of_eq hm'.symm) .nil⟩
        have h : ∃ g ∈ (rule_Set_Records_C8.subst σ).acts, exFE (exHon (exFresh m)) g := ⟨_, Multiset.mem_map.mpr ⟨f,hmem,rfl⟩,hfe⟩
        obtain ⟨g,hg,heg⟩ := (mk_occ_transfer ect).mpr h
        exact ⟨g,Multiset.mem_coe.mp hg,heg⟩
    · have has : as = [] := (Multiset.coe_eq_zero as).mp (ha.symm.trans hz)
      subst as
      simp at hm

theorem ck_new_state : ∀ {n m} {S S' : List Fact} {tr ns} {s : String}, (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (exFresh s)} → exFresh s ∉ ns → ckInv n (exFresh m) S tr ns → ckInv n (exFresh m) S' (tr ++ [[]]) (exFresh s :: ns) := by
    intro n m S S' tr ns s hst hx ⟨hc,hc1,hseen,hor,hgood⟩
    have hmem (f : Fact) : f ∈ S' ↔ f ∈ S ∨ f = frFact (exFresh s) := by
      rw [← Multiset.mem_coe, hst, Multiset.mem_add, Multiset.mem_coe, Multiset.mem_singleton]
    have ho : ckOrigin n (exFresh m) (tr ++ [[]]) ↔ ckOrigin n (exFresh m) tr := by
      unfold ckOrigin
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨as,h,hs,hh⟩; rcases h with h | rfl
        · exact ⟨as,h,hs,hh⟩
        · simp [mkOccurs] at hs
      · rintro ⟨as,h,hs,hh⟩; exact ⟨as,Or.inl h,hs,hh⟩
    have hR : mkReady n S' (exFresh s :: ns) → mkReady n S ns := by
      rintro (hv | hv)
      · exact Or.inl (fun h => hv (List.mem_cons_of_mem _ h))
      · rcases (hmem _).mp hv with h | h
        · exact Or.inr h
        · have e : n = s := by simpa [frFact] using h
          subst s; exact Or.inl hx
    refine ⟨?_,?_,?_,fun h hh => hor (ho.mp h) (hR hh),?_⟩
    · intro f hf hn; rcases (hmem f).mp hf with h | rfl
      · exact hc f h hn
      · exact ⟨s,rfl⟩
    · unfold mkFrCount at *
      rw [hst, Multiset.count_add, Multiset.count_singleton]
      split
      · rename_i e
        have eg : n = s := by simpa [frFact] using e
        subst s
        have hz : (S : Multiset Fact).count (frFact (exFresh n)) = 0 := Multiset.count_eq_zero.mpr (fun h => hx (hseen (Multiset.mem_coe.mp h)))
        simp [hz]
      · omega
    · intro h; rcases (hmem _).mp h with h | h
      · exact List.mem_cons_of_mem _ (hseen h)
      · have e : n = s := by simpa [frFact] using h
        subst s; exact List.mem_cons_self
    · intro hn hl
      obtain ⟨hs,ht⟩ := hgood (fun a ha => hn a (List.mem_append_left _ ha)) (hl.elim (fun h => Or.inl (hR h)) (fun h => Or.inr (ho.mp h)))
      constructor
      · intro f hf; rcases (hmem _).mp hf with h | rfl
        · exact hs f h
        · trivial
      · intro as ha f hf he; rw [List.mem_append, List.mem_singleton] at ha
        rcases ha with h | rfl
        · exact ht as h f hf he
        · simp at hf

theorem ck_rule_clean : ∀ {n p r} {σ : Subst}, r ∈ thy.rules → σ.valuation thy.sig → (∀ f ∈ r.prems, ckSafe n p (f.subst σ)) → ckGuard n r σ → ckKey n p r σ → (¬ ∃ a ∈ (r.subst σ).acts, exFE (mkComp p) a) → ∀ f ∈ r.concs, ckSafe n p (f.subst σ) := by
    intro n p r σ hr hσ hp hfr hm hn
    have hpub (s : String) : mkSafe n (σ ⟨s,.pub⟩) := by
      obtain ⟨v,hv⟩ := mk_pub_val hσ ⟨s,.pub⟩ rfl
      rw [hv]; exact mk_safe_pub _ _
    have hm' : r.name = "Set_Records_C8" → mkSafe n (σ ckVar) ∨ exE (σ mkPANVar) p := by
      intro h
      apply hm
      have ht : ∀ q ∈ msrRules, q.name = "Set_Records_C8" → q = rule_Set_Records_C8 := by
        intro q hq
        simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | (intro _; rfl) | (intro hn; exact False.elim ((by decide : _ ≠ "Set_Records_C8") hn))
      exact ht r ((msr_mem_rules r).mp hr) h
    have hfr' : ∀ f ∈ r.prems, f.symbol.name = "Fr" → r.name = "Set_Records_C8" ∨ ∀ t ∈ f.args, mkSafe n (t.subst σ) := by
      intro f hf he
      exact (hfr f hf he).imp (fun h => congrArg Rule.name h.1) id
    clear hfr hm
    have hr := (msr_mem_rules r).mp hr
    simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp (config := {decide := true}) only [rule_Terminal_Issuer_Network, rule_Generate_Amount_Low, rule_Generate_Amount_High, rule_Generate_ATC, rule_Create_CA, rule_Create_Issuer, rule_Compromise_CA, rule_Compromise_Issuer, rule_Compromise_Issuer_Card_ShK, rule_Compromise_Card_ECC, rule_Compromise_Terminal_ECC, rule_Set_PIN, rule_Create_Card_C8, rule_Set_Records_C8, rule_Terminal_Sends_GPO_C8, rule_Card_Responds_To_GPO_C8, rule_Terminal_Receives_GPO_Respondse_C8, rule_Terminal_Sends_RRP_C8, rule_Card_Responds_To_RRP_C8, rule_Terminal_Sends_ReadRecord_C8, rule_Card_Responds_To_ReadRecord_C8, rule_Terminal_Receives_Records_LocalAuth_C8, rule_Terminal_Receives_Records_NoLocalAuth_C8, rule_Terminal_Sends_GenerateAC_C8, rule_Card_Responds_To_GenerateAC_CopyIAD_C8, rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8, rule_Terminal_Receives_AC_CopyIAD_C8, rule_Terminal_Receives_AC_NoCopyIAD_C8, rule_Terminal_Processes_CVM_NoCVM_C8, rule_Terminal_Processes_CVM_OnlinePIN_C8, rule_Terminal_Processes_CVM_ODCVM_C8, rule_Terminal_Sends_Transaction_to_Issuer_C8, rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8, rule_Issuer_Receives_CopyIAD_AC, rule_Issuer_Receives_NoCopyIAD_AC, rule_Issuer_Receives_AC_CopyIAD_Failed, rule_Issuer_Receives_AC_NoCopyIAD_Failed, rule_Issuer_Processes_CVM_NotOnlinePIN, rule_Issuer_Processes_CVM_OnlinePIN, rule_Issuer_Commits, Multiset.mem_coe, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true, true_and, false_and, false_or, or_true, true_or, ck_safe_sub, if_pos, if_neg, List.map_cons, List.map_nil, Term.subst_var', Term.subst_const', Term.subst_app', mk_safe_constructors, mk_safe_opaque, mk_safe_pub, frFact, hpub, ckVar, mkPANVar] at hp hfr' hm' ⊢
    all_goals try solve | tauto
    have hnp : ¬ exE (σ ⟨"PAN",.fresh⟩) p := by
      intro e
      apply hn
      let g : Fact := exF "Compromise" false [.var ⟨"PAN",.fresh⟩]
      have hmem : g ∈ rule_Compromise_Card_ECC.acts := by decide
      exact ⟨g.subst σ, Multiset.mem_map.mpr ⟨g,hmem,rfl⟩, rfl, .cons e.symm .nil⟩
    tauto

theorem ck_run_source : ∀ {S tr ns}, exRun S tr ns → ∀ {as : List Fact} {x : Term}, as ∈ tr → mkOccurs (ckSecret x) as → ∃ n m : String, exE x (exFresh n) ∧ mkOccurs (ckSecret (exFresh n)) as ∧ mkOccurs (exHon (exFresh m)) as := by
    intro S tr ns h
    induction h with
    | nil => simp
    | step as h hst hacts hnf ih =>
      intro a x hm ho
      rw [List.mem_append,List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact ih hm ho
      · exact ck_step_source hst hacts ho
    | fresh as x h hst hacts hfx hns ih =>
      intro a y hm ho
      rw [List.mem_append,List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact ih hm ho
      · exact ck_step_source hst hacts ho

theorem ck_step_lifecycle : ∀ {n m S S' tr ns ri r} {as : List Fact} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = ↑as → mkCanon S → mkFrCount n S ≤ 1 → (frFact (exFresh n) ∈ S → exFresh n ∈ ns) → (ckOrigin n (exFresh m) tr → ¬ mkReady n S ns) → mkCanon S' ∧ mkFrCount n S' ≤ 1 ∧ (frFact (exFresh n) ∈ S' → exFresh n ∈ ns) ∧ (ckOrigin n (exFresh m) (tr ++ [as]) → ¬ mkReady n S' ns) ∧ (ckLive n (exFresh m) S' (tr ++ [as]) ns → ckLive n (exFresh m) S tr ns ∧ ckGuard n r σ ∧ ckKey n (exFresh m) r σ) := by
    intro n m S S' tr ns ri r as σ hst hr hv he ha hc h1 hseen ho
    obtain ⟨hd,hle,hc'⟩ := mk_step_count hst hr hv he hc (n:=n)
    let k := (r.subst σ).prems.count (frFact (exFresh n))
    change mkFrCount n S' = mkFrCount n S - k at hd
    change k ≤ mkFrCount n S at hle
    have hsle : mkFrCount n S' ≤ mkFrCount n S := by omega
    have oldReady : mkReady n S' ns → mkReady n S ns := by
      intro h; rcases h with h | h
      · exact Or.inl h
      · have hp := mk_count_pos.mpr h
        exact Or.inr (mk_count_pos.mp (by omega))
    have useReady : 0 < k → mkReady n S ns := fun hk => Or.inr (mk_count_pos.mp (by omega))
    have useSpent : 0 < k → ¬ mkReady n S' ns := by
      intro hk h; rcases h with h | h
      · exact h (hseen (mk_count_pos.mp (by omega)))
      · have hh := mk_count_pos.mpr h
        omega
    have hsNew : mkOccurs (ckSecret (exFresh n)) as → r = rule_Set_Records_C8 ∧ σ ckVar = exFresh n ∧ (mkOccurs (exHon (exFresh m)) as → exE (σ mkPANVar) (exFresh m)) := ck_origin_new hr hv he ha
    have hsplit : ckOrigin n (exFresh m) (tr ++ [as]) → ckOrigin n (exFresh m) tr ∨ (mkOccurs (ckSecret (exFresh n)) as ∧ mkOccurs (exHon (exFresh m)) as) := by
      rintro ⟨a,hm,hs,hh⟩; rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact Or.inl ⟨a,hm,hs,hh⟩
      · exact Or.inr ⟨hs,hh⟩
    have prem : frFact (.var ckVar) ∈ rule_Set_Records_C8.prems := by decide
    have useKey : r = rule_Set_Records_C8 → σ ckVar = exFresh n → 0 < k := by
      intro er h; subst r
      exact mk_count_prem prem (congrArg frFact h)
    refine ⟨hc',by omega,fun hf => hseen (mk_count_pos.mp (by have := mk_count_pos.mpr hf; omega)),?_,?_⟩
    · intro hh
      rcases hsplit hh with h | ⟨h,_⟩
      · exact fun e => ho h (oldReady e)
      · obtain ⟨er,hm,_⟩ := hsNew h
        exact useSpent (useKey er hm)
    · intro hl
      have onlyNew : 0 < k → mkOccurs (ckSecret (exFresh n)) as ∧ mkOccurs (exHon (exFresh m)) as := by
        intro hk
        rcases hl with h | h
        · exact (useSpent hk h).elim
        · exact (hsplit h).resolve_left (fun g => ho g (useReady hk))
      refine ⟨?_,?_,?_⟩
      · rcases hl with h | h
        · exact Or.inl (oldReady h)
        · rcases hsplit h with h | ⟨h,_⟩
          · exact Or.inr h
          · obtain ⟨er,hm,_⟩ := hsNew h
            exact Or.inl (useReady (useKey er hm))
      · intro f hf hn
        obtain ⟨v,hv',rfl⟩ := mk_fr_shape r hr f hf hn
        obtain ⟨s,hs⟩ := mk_fresh_val hv v hv'
        by_cases e : s = n
        · subst s
          have hk : 0 < k := mk_count_prem hf (congrArg frFact hs)
          obtain ⟨er,hm,_⟩ := hsNew (onlyNew hk).1
          subst r
          left
          refine ⟨rfl,?_⟩
          by_contra hne
          have ht := mk_two_count (F := Fact.subst σ) hf prem hne (congrArg frFact hs) (congrArg frFact hm)
          change 2 ≤ k at ht
          omega
        · right
          change ∀ t ∈ [Term.var v], mkSafe n (t.subst σ)
          rw [List.forall_mem_singleton, Term.subst_var, hs]
          exact mk_safe_const.mpr (by simpa using e)
      · intro er
        obtain ⟨s,hs⟩ := mk_fresh_val hv ckVar rfl
        by_cases e : s = n
        · subst s
          obtain ⟨hsec,hhon⟩ := onlyNew (useKey er hs)
          exact Or.inr ((hsNew hsec).2.2 hhon)
        · left; rw [hs]; exact mk_safe_const.mpr (by simpa using e)

theorem ck_template_clean : ∀ {n p r} {σ : Subst}, r ∈ thy.protocol → σ.valuation thy.sig → (∀ f ∈ r.prems, ckSafe n p (f.subst σ)) → ckGuard n r σ → ckKey n p r σ → (¬ ∃ a ∈ (r.subst σ).acts, exFE (mkComp p) a) → (∀ f ∈ r.concs, ckSafe n p (f.subst σ)) ∧ (∀ f ∈ r.acts, f.symbol.name = "K" → ckSafe n p (f.subst σ)) := by
    intro n p r σ hr hv hp hf hm hn
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨s,hs,rfl⟩
    · exact ⟨ck_rule_clean h hv hp hf hm hn, fun f hmem he => (mk_rule_no_k _ h f hmem he).elim⟩
    · have hs : mkSafe n (σ ⟨"x.0",.msg⟩) := (hp _ (Multiset.mem_singleton_self _)) _ List.mem_cons_self
      constructor
      · intro f h; obtain rfl := Multiset.mem_singleton.mp h
        exact fun t ht => (List.mem_singleton.mp ht).symm ▸ hs
      · simp [MD.out]
    · have hs : mkSafe n (σ ⟨"x.0",.msg⟩) := (hp _ (Multiset.mem_singleton_self _)) _ List.mem_cons_self
      constructor
      · intro f h; obtain rfl := Multiset.mem_singleton.mp h
        exact fun t ht => (List.mem_singleton.mp ht).symm ▸ hs
      · intro f h _; obtain rfl := Multiset.mem_singleton.mp h; exact hp _ (Multiset.mem_singleton_self _)
    · have hs : ∀ t ∈ [MD.x 0 .fresh], mkSafe n (t.subst σ) := by
        rcases hf (frFact (MD.x 0 .fresh)) (Multiset.mem_singleton_self _) rfl with h | h
        · exact False.elim ((by decide : MD.fresh.name ≠ "Set_Records_C8") (congrArg Rule.name h.1))
        · exact h
      constructor
      · intro f h; obtain rfl := Multiset.mem_singleton.mp h
        change ∀ t ∈ [Term.subst σ (MD.x 0 .fresh)], mkSafe n t
        simpa only [List.forall_mem_singleton] using hs
      · simp [MD.fresh]
    · obtain ⟨s,hs⟩ := mk_pub_val hv ⟨"x.0",.pub⟩ rfl
      constructor
      · intro f h; obtain rfl := Multiset.mem_singleton.mp h
        change ∀ t ∈ [σ ⟨"x.0",.pub⟩], mkSafe n t
        simpa [hs] using mk_safe_pub n s
      · simp [MD.pub]
    · constructor
      · intro f h; obtain rfl := Multiset.mem_singleton.mp h
        change ∀ t ∈ [Term.subst σ (.app s (MD.args s.arity))], mkSafe n t
        rw [List.forall_mem_singleton, Term.subst_app']
        apply mk_fn_safe hs (by simp [MD.args])
        intro t ht; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        have hg := hp (kFact u) (Multiset.mem_coe.mpr (List.mem_map_of_mem hu))
        change ∀ k ∈ [Term.subst σ u], mkSafe n k at hg
        exact hg _ (by simp)
      · simp [MD.fn]

theorem ck_fired_clean : ∀ {n p S S' r ri tr} {as : List Fact} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → r ∈ thy.protocol → σ.valuation thy.sig → ri.EqE thy.equations thy.sig (r.subst σ) → ri.acts = ↑as → ckGuard n r σ → ckKey n p r σ → mkNoComp p (tr ++ [as]) → (∀ f ∈ S, ckSafe n p f) → mkCleanActs n tr → (∀ f ∈ S', ckSafe n p f) ∧ mkCleanActs n (tr ++ [as]) := by
    intro n p S S' r ri tr as σ hst hr hv he ha hf hm hnc hstate htrace
    have hpre : ∀ f ∈ r.prems, ckSafe n p (f.subst σ) := by
      intro f hf
      obtain ⟨g,hg,eg⟩ := he.2.1.symm.mem (Multiset.mem_map.mpr ⟨f,hf,rfl⟩)
      exact (ck_safe_equiv eg).mpr (hstate g (hst.mem_prem hg))
    have hn : ¬ ∃ a ∈ (r.subst σ).acts, exFE (mkComp p) a := by
      intro h
      have eh : exEE (↑as : Multiset Fact) (r.subst σ).acts := ha ▸ he.2.2.1
      obtain ⟨a,haa,hea⟩ := (mk_occ_transfer eh).mpr h
      exact hnc as (by simp) ⟨a,Multiset.mem_coe.mp haa,hea⟩
    obtain ⟨hconc,hact⟩ := ck_template_clean hr hv hpre hf hm hn
    constructor
    · intro f hmem
      rcases hst.mem_succ hmem with h | h
      · exact hstate f h
      · obtain ⟨g,hg,eg⟩ := he.2.2.2.mem h
        obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hg
        exact (ck_safe_equiv eg).mpr (hconc u hu)
    · intro a haa f hf heK
      rw [List.mem_append,List.mem_singleton] at haa
      rcases haa with h | rfl
      · exact htrace a h f hf heK
      · have hfa : f ∈ ri.acts := ha ▸ (Multiset.mem_coe.mpr hf)
        obtain ⟨g,hg,eg⟩ := he.2.2.1.mem hfa
        obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hg
        have hUs : u.symbol.name = "K" := (congrArg FactSymbol.name eg.1).symm.trans heK
        have hfs := (ck_safe_equiv eg).mpr (hact u hu hUs)
        obtain ⟨sym,ts⟩ := f
        change sym.name = "K" at heK
        simpa [ckSafe, heK] using hfs

theorem ck_run_invariant : ∀ {S tr ns}, exRun S tr ns → ∀ n m : String, ckInv n (exFresh m) S tr ns := by
    intro S tr ns h n m
    induction h with
    | nil => simp [ckInv,mkCanon,mkFrCount,ckOrigin,mkCleanActs]
    | step as h hst hacts hnf ih =>
      rcases mk_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨s,_,_,hnew⟩
      · obtain ⟨hcanon,hcount,hseen,ho,hgood⟩ := ih
        obtain ⟨hc,hc',hs,hor,hg⟩ := ck_step_lifecycle hst hr hv he hacts hcanon hcount hseen ho
        refine ⟨hc,hc',hs,hor,?_⟩
        intro hn hl
        obtain ⟨hprev,hfr,hm⟩ := hg hl
        obtain ⟨hp,ht⟩ := hgood (fun a ha => hn a (List.mem_append_left _ ha)) hprev
        exact ck_fired_clean hst hr hv he hacts hfr hm hn hp ht
      · exact (hnf _ hnew).elim
    | fresh as x h hst hacts hfx hns ih =>
      rcases mk_step_cases hst with ⟨r,hr,σ,hv,he⟩ | ⟨s,ha,hs,hnew⟩
      · exact (mk_step_no_new hst hr he _ hfx).elim
      · have has : as = [] := (Multiset.coe_eq_zero as).mp (hacts.symm.trans ha)
        subst as
        rw [newFresh_iff] at hfx hnew
        have hx : x = exFresh s := by
          have hh := Multiset.singleton_inj.mp (hfx.symm.trans hnew)
          simpa [frFact] using hh
        subst x
        exact ck_new_state hs hns ih

theorem peer_validation_respects_equations : ∀ (excluded : Set Term) {x y : Term}, exE x y → ((∀ k ∈ excluded, ¬ exE x k) ↔ (∀ k ∈ excluded, ¬ exE y k)) := by
  intro excluded x y h
  constructor
  · intro hx k hk hy
    exact hx k hk (EqE.trans h hy)
  · intro hy k hk hx
    exact hy k hk (EqE.trans (EqE.symm h) hx)

theorem peer_validation_unary_fact : ∀ (excluded : Set Term) (name : String) (persistent : Bool) (x y : Term), exFE (exF name persistent [x]) (exF name persistent [y]) → ((∀ k ∈ excluded, ¬ exE x k) ↔ (∀ k ∈ excluded, ¬ exE y k)) := by
  intro excluded name persistent x y h
  have hxy : exE x y := (TamarinLib.Forall2.cons_iff _).1 h.2 |>.1
  exact peer_validation_respects_equations excluded hxy

theorem peer_allowlist_respects_equations : ∀ (valid : Set Term) {x y : Term}, exE x y → ((∃ k ∈ valid, exE x k) ↔ (∃ k ∈ valid, exE y k)) := by
  intro valid x y h
  constructor
  · rintro ⟨k, hk, hxy⟩
    exact ⟨k, hk, EqE.trans (EqE.symm h) hxy⟩
  · rintro ⟨k, hk, hyk⟩
    exact ⟨k, hk, EqE.trans h hyk⟩

theorem peer_validation_policy_congr : ∀ (valid excluded : Set Term) {x y : Term}, exE x y → (((∃ k ∈ valid, exE x k) ∧ (∀ k ∈ excluded, ¬ exE x k)) ↔ ((∃ k ∈ valid, exE y k) ∧ (∀ k ∈ excluded, ¬ exE y k))) := by
  intro valid excluded x y h
  exact and_congr (peer_allowlist_respects_equations valid h) (peer_validation_respects_equations excluded h)

theorem pan_registration_action_source : ∀ {r} {σ : Subst} {x : Term}, r ∈ thy.protocol → (∃ a ∈ (r.subst σ).acts, exFE (exF "SecretPAN" false [x]) a) → r = rule_Create_Card_C8 ∧ exE x (σ mkPANVar) := by
  intro r σ x hr ⟨a,ha,he⟩
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp ha
  have hn : g.symbol.name = "SecretPAN" := (congrArg FactSymbol.name he.1).symm
  rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨f,hf,rfl⟩
  · have ht : ∀ q ∈ msrRules, q = rule_Create_Card_C8 ∨ (∀ g ∈ q.acts, g.symbol.name ≠ "SecretPAN") := by
      intro q hq
      simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (left; rfl) | (right; decide)
    obtain rfl := (ht r ((msr_mem_rules r).mp hr)).resolve_right (fun h => h g hg hn)
    have hge : g = exF "SecretPAN" false [.var mkPANVar] := (by decide : ∀ f ∈ rule_Create_Card_C8.acts, f.symbol.name = "SecretPAN" → f = exF "SecretPAN" false [.var mkPANVar]) g hg hn
    subst g
    exact ⟨rfl, (TamarinLib.Forall2.cons_iff _).mp he.2 |>.1⟩
  · simp [MD.out] at hg
  · have e := Multiset.mem_singleton.mp hg; subst g; contradiction
  · simp [MD.fresh] at hg
  · simp [MD.pub] at hg
  · simp [MD.fn] at hg

theorem pan_registration_fresh_source : ∀ {r} {σ : Subst} {x : Term}, r ∈ thy.protocol → σ.valuation thy.sig → (∃ a ∈ (r.subst σ).acts, exFE (exF "SecretPAN" false [x]) a) → ∃ n : String, r = rule_Create_Card_C8 ∧ σ mkPANVar = exFresh n ∧ exE x (exFresh n) := by
  intro r σ x hr hs ha
  obtain ⟨he, hx⟩ := pan_registration_action_source hr ha
  obtain ⟨n, hn⟩ := mk_fresh_val hs mkPANVar rfl
  exact ⟨n, he, hn, hn ▸ hx⟩

theorem pan_registration_step_source : ∀ {S S' ri x}, LStep thy.equations thy.sig thy.protocol S ri S' → (∃ a ∈ ri.acts, exFE (exF "SecretPAN" false [x]) a) → ∃ σ : Subst, σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (rule_Create_Card_C8.subst σ) ∧ ∃ n : String, σ mkPANVar = exFresh n ∧ exE x (exFresh n) := by
  intro S S' ri x hst ha
  rcases mk_step_cases hst with ⟨r, hr, σ, hσ, he⟩ | ⟨_, hacts, _, _⟩
  · have hsub := (mk_occ_transfer he.2.2.1).mp ha
    obtain ⟨n, rfl, hn, hx⟩ := pan_registration_fresh_source hr hσ hsub
    exact ⟨σ, hσ, he, n, hn, hx⟩
  · obtain ⟨a, ham, _⟩ := ha
    simp [hacts] at ham

theorem pan_registration_run_source : ∀ {S tr ns}, exRun S tr ns → ∀ {as : List Fact} {x : Term}, as ∈ tr → mkOccurs (exF "SecretPAN" false [x]) as → ∃ n : String, exE x (exFresh n) := by
  intro S tr ns h
  have hs : ∀ {S S' : List Fact} {ri : Rule} {as : List Fact} {x : Term}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑as → mkOccurs (exF "SecretPAN" false [x]) as → ∃ n : String, exE x (exFresh n) := by
    intro S S' ri as x hst ha ho
    obtain ⟨a, hm, he⟩ := ho
    obtain ⟨_, _, _, n, _, hn⟩ := pan_registration_step_source hst ⟨a, ha.symm ▸ Multiset.mem_coe.mpr hm, he⟩
    exact ⟨n, hn⟩
  induction h with
  | nil => simp
  | step as h hst hacts hnf ih =>
    intro a x hm ho
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact ih hm ho
    · exact hs hst hacts ho
  | fresh as x h hst hacts hfx hns ih =>
    intro a y hm ho
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact ih hm ho
    · exact hs hst hacts ho

theorem pan_registration_trace_source : ∀ {n} {tr : Trace n} {θ : Valuation thy.sig} {i : String}, thy.Traces tr → (exAtom "SecretPAN" [exMV "PAN"] i).sat thy.equations thy.sig tr θ → ∃ s : String, exE (θ.1 ⟨"PAN",.msg⟩) (exFresh s) := by
  intro n tr θ i ht ha
  obtain ⟨_, acts, _, hr, he⟩ := (Theory.traces_iff_run _ _).1 ht
  have hn : n = acts.length := by
    have h := congrArg List.length he
    simpa using h
  subst n
  have htr : tr = Trace.ofLists acts := by
    apply Vector.toList_inj.mp
    simpa [Trace.ofLists] using he
  subst tr
  obtain ⟨k, as, _, hget, ho⟩ := mk_act_read.mp ha
  exact pan_registration_run_source hr (List.mem_of_getElem? hget) ho

theorem pan_registration_unique_fresh_value : ∀ {n} {tr : Trace n} {θ : Valuation thy.sig} {i : String}, thy.Traces tr → (exAtom "SecretPAN" [exMV "PAN"] i).sat thy.equations thy.sig tr θ → ∃! s : String, exE (θ.1 ⟨"PAN",.msg⟩) (exFresh s) := by
  intro n tr θ i ht ha
  obtain ⟨s, hs⟩ := pan_registration_trace_source ht ha
  refine ⟨s, hs, ?_⟩
  intro t ht'
  exact mk_eq_fresh (EqE.trans (EqE.symm ht') hs)

theorem peer_validation_excludes_rejected_value : ∀ (valid excluded : Set Term) {x y : Term}, y ∈ excluded → exE x y → ¬ ((∃ k ∈ valid, exE x k) ∧ (∀ k ∈ excluded, ¬ exE x k)) := by
  intro valid excluded x y hy hxy hv
  exact hv.2 y hy hxy

theorem secret_pan_fresh_value_agreement : ∀ {n} {tr : Trace n} {θ : Valuation thy.sig} {i j : String} {s t : String}, thy.Traces tr → (exAtom "SecretPAN" [exMV "PAN"] i).sat thy.equations thy.sig tr θ → (exAtom "SecretPAN" [exMV "PAN"] j).sat thy.equations thy.sig tr θ → exE (θ.1 ⟨"PAN",.msg⟩) (exFresh s) → exE (θ.1 ⟨"PAN",.msg⟩) (exFresh t) → s = t := by
  intro n tr θ i j s t _ _ _ hs ht
  exact mk_eq_fresh (EqE.trans (EqE.symm hs) ht)

theorem peer_validation_excluded_class_closed : ∀ (excluded : Set Term) {x y : Term}, exE x y → ((∃ k ∈ excluded, exE x k) ↔ (∃ k ∈ excluded, exE y k)) := by
  intro excluded x y h
  exact peer_allowlist_respects_equations excluded h

def panWitnessTrace : List (List Fact) := (waDataT ++ [[]]) ++ [[kFact exPan]]
abbrev panWitnessSat (p : Formula) (v : Valuation thy.sig) := p.sat thy.equations thy.sig (Trace.ofLists panWitnessTrace) v
abbrev panWitnessSecret := exF "SecretPAN" false [exPan]

theorem pan_witness_restriction_subset : ∀ s ∈ (["Eq", "NEq", "Once", "Role", "ValidCVM", "SupportedCVM", "CompatibleCVM"] : List String), ∀ p ∈ exAt s panWitnessTrace, p ∈ exAt s waTrace := by
    decide

theorem pan_witness_run : exRun ((waDataS ++ [kFact exPan]) ++ [exIn exPan]) panWitnessTrace waPhaseN := by
    have hp := wa_at_fst exPan waEccSuffix (by decide) rfl (wa_wt rfl) (wa_wt rfl) wa_data
    exact wa_in exPan (by decide) rfl hp

theorem pan_witness_transfer : ∀ {f i θ}, f.symbol.name ∈ (["Eq", "NEq", "Once", "Role", "ValidCVM", "SupportedCVM", "CompatibleCVM"] : List String) → panWitnessSat (.act f i) θ → waSat (.act f i) θ := by
    intro f i θ hs h
    obtain ⟨n,ht,acts,ha,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).mp h
    have hname : f.symbol.name = g.symbol.name := congrArg FactSymbol.name he.1
    have hm : (g,n) ∈ exAt f.symbol.name panWitnessTrace := hname ▸ ex_at_mem ha hg
    obtain ⟨acts',ha',hg'⟩ := off_at_unpack (pan_witness_restriction_subset _ hs _ hm)
    exact (Formula.sat_act _ _ _ _ _ _).mpr ⟨n,ht,acts',ha',g,hg',he⟩

theorem pan_witness_occurs : ∀ {θ f i} (n : Nat) (g : Fact), θ.1 ⟨i,.temp⟩ = tp ((n : Rat)+1) → g ∈ (panWitnessTrace[n]?).getD [] → f.subst θ.1 = g → panWitnessSat (.act f i) θ := by
    intro θ f i n g ht hg he
    apply mk_act_read.mpr
    cases ha : panWitnessTrace[n]? with
    | none => simp [ha] at hg
    | some acts => exact ⟨n, acts, ht, ha, g, by simpa [ha] using hg, Fact.EqE.of_eq he⟩

theorem pan_witness_no_compromise : ∀ {θ i t}, ¬ panWitnessSat (exAtom "Compromise" [t] i) θ := by
    intro θ i t h
    obtain ⟨n, _, acts, ha, g, hg, he⟩ := (Formula.sat_act _ _ _ _ _ _).mp h
    have hname : "Compromise" = g.symbol.name := congrArg FactSymbol.name he.1
    have hm : (g,n) ∈ exAt "Compromise" panWitnessTrace := hname ▸ ex_at_mem ha hg
    have hz : exAt "Compromise" panWitnessTrace = [] := by decide
    simpa [hz] using hm

theorem pan_witness_admissible : thy.Admissible (Trace.ofLists panWitnessTrace) := by
    intro φ hφ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
    rcases hφ with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · intro θ a b i h
      exact issuer_trace_eq_ok θ a b i (pan_witness_transfer (by decide) h)
    · intro θ a i h
      exact wa_neq_ok θ a i (pan_witness_transfer (by decide) h)
    · intro θ a i j h
      exact wa_once_ok θ a i j ⟨pan_witness_transfer (by decide) h.1, pan_witness_transfer (by decide) h.2⟩
    · intro θ a r1 r2 i j h
      exact wa_role_ok θ a r1 r2 i j ⟨pan_witness_transfer (by decide) h.1, pan_witness_transfer (by decide) h.2⟩
    · intro θ a i h
      exact issuer_trace_valid_ok θ a i (pan_witness_transfer (by decide) h)
    · intro θ a i j h
      exact issuer_trace_supported_ok θ a i j ⟨pan_witness_transfer (by decide) h.1, pan_witness_transfer (by decide) h.2⟩
    · intro θ a b i h
      exact issuer_trace_compatible_ok θ a b i (pan_witness_transfer (by decide) h)

theorem relay_end_local_rule_audit : (∃ a ∈ rule_Terminal_Sends_ReadRecord_C8.acts, a.symbol.name = "FastPhaseEnds") ∧ (∀ p ∈ rule_Terminal_Sends_ReadRecord_C8.prems, p.symbol.name = "Terminal_Sent_ERRD_C8" ∨ p.symbol.name = "In") := by
  constructor
  · exact ⟨exF "FastPhaseEnds" false [.var ⟨"DRRE", .msg⟩], by decide, rfl⟩
  · change ∀ p ∈ ([_, _] : List Fact), p.symbol.name = "Terminal_Sent_ERRD_C8" ∨ p.symbol.name = "In"
    simp [rule_Terminal_Sends_ReadRecord_C8]

theorem relay_end_premise_does_not_inspect_card_state : ∀ p ∈ rule_Terminal_Sends_ReadRecord_C8.prems, p.symbol.name ≠ "Card_Responded_To_ERRD_C8" := by
  intro p hp
  rcases relay_end_local_rule_audit.2 p hp with h | h <;> rw [h] <;> decide

theorem relay_end_instance_premise_audit : ∀ (σ : Subst) (ri : Rule), ri.EqE thy.equations thy.sig (rule_Terminal_Sends_ReadRecord_C8.subst σ) → ∀ p ∈ ri.prems, p.symbol.name = "Terminal_Sent_ERRD_C8" ∨ p.symbol.name = "In" := by
  intro σ ri he p hp
  obtain ⟨q, hq, hpq⟩ := he.2.1.mem hp
  rw [Rule.subst_prems] at hq
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hq
  rw [hpq.1, Fact.subst_symbol]
  exact relay_end_local_rule_audit.2 g hg

theorem relay_end_protocol_template : ∀ r ∈ thy.protocol, ∀ f ∈ r.acts, f.symbol.name = "FastPhaseEnds" → r = rule_Terminal_Sends_ReadRecord_C8 := by
  intro r hr f hf hn
  rcases Theory.mem_allRules.mp hr with hr | rfl | rfl | rfl | rfl | ⟨op, hop, rfl⟩
  · rw [msr_mem_rules] at hr
    simp only [msrRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r
    all_goals first | rfl | (simp_all [rule_Terminal_Issuer_Network, rule_Generate_Amount_Low, rule_Generate_Amount_High, rule_Generate_ATC, rule_Create_CA, rule_Create_Issuer, rule_Compromise_CA, rule_Compromise_Issuer, rule_Compromise_Issuer_Card_ShK, rule_Compromise_Card_ECC, rule_Compromise_Terminal_ECC, rule_Set_PIN, rule_Create_Card_C8, rule_Set_Records_C8, rule_Terminal_Sends_GPO_C8, rule_Card_Responds_To_GPO_C8, rule_Terminal_Receives_GPO_Respondse_C8, rule_Terminal_Sends_RRP_C8, rule_Card_Responds_To_RRP_C8, rule_Card_Responds_To_ReadRecord_C8, rule_Terminal_Receives_Records_LocalAuth_C8, rule_Terminal_Receives_Records_NoLocalAuth_C8, rule_Terminal_Sends_GenerateAC_C8, rule_Card_Responds_To_GenerateAC_CopyIAD_C8, rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8, rule_Terminal_Receives_AC_CopyIAD_C8, rule_Terminal_Receives_AC_NoCopyIAD_C8, rule_Terminal_Processes_CVM_NoCVM_C8, rule_Terminal_Processes_CVM_OnlinePIN_C8, rule_Terminal_Processes_CVM_ODCVM_C8, rule_Terminal_Sends_Transaction_to_Issuer_C8, rule_Terminal_Commits_ARQC_C8, rule_Terminal_Commits_TC_C8, rule_Issuer_Receives_CopyIAD_AC, rule_Issuer_Receives_NoCopyIAD_AC, rule_Issuer_Receives_AC_CopyIAD_Failed, rule_Issuer_Receives_AC_NoCopyIAD_Failed, rule_Issuer_Processes_CVM_NotOnlinePIN, rule_Issuer_Processes_CVM_OnlinePIN, rule_Issuer_Commits, Multiset.mem_coe] <;> aesop)
  · simp [MD.out] at hf
  · simp [MD.inn] at hf
    subst f
    contradiction
  · simp [MD.fresh] at hf
  · simp [MD.pub] at hf
  · simp [MD.fn] at hf

theorem relay_end_step_premise_audit : ∀ {S S' ri}, LStep thy.equations thy.sig thy.protocol S ri S' → (∃ a ∈ ri.acts, a.symbol.name = "FastPhaseEnds") → ∀ p ∈ ri.prems, p.symbol.name = "Terminal_Sent_ERRD_C8" ∨ p.symbol.name = "In" := by
  intro S S' ri hs ha p hp
  rcases mk_step_cases hs with ⟨r, hr, σ, hv, he⟩ | ⟨s, hzero, _, _⟩
  · obtain ⟨a, ha, hn⟩ := ha
    obtain ⟨b, hb, hab⟩ := he.2.2.1.mem ha
    rw [Rule.subst_acts] at hb
    obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hb
    have hgname : g.symbol.name = "FastPhaseEnds" := by
      rw [← Fact.subst_symbol σ g, ← hab.1, hn]
    have hrt := relay_end_protocol_template r hr g hg hgname
    subst r
    exact relay_end_instance_premise_audit σ ri he p hp
  · obtain ⟨a, ha, _⟩ := ha
    simpa [hzero] using ha

theorem relay_end_step_no_direct_card_state : ∀ {S S' ri}, LStep thy.equations thy.sig thy.protocol S ri S' → (∃ a ∈ ri.acts, a.symbol.name = "FastPhaseEnds") → ∀ p ∈ ri.prems, p.symbol.name ≠ "Card_Responded_To_ERRD_C8" := by
  intro S S' ri hs ha p hp
  rcases relay_end_step_premise_audit hs ha p hp with h | h <;> rw [h] <;> decide

theorem relay_baseline_event_positions : exAt "FastPhaseStarts" exTrace = [(exF "FastPhaseStarts" false [exUn],27)] ∧ exAt "FastPhaseAction" exTrace = [(exF "FastPhaseAction" false [exPan],31)] ∧ exAt "FastPhaseEnds" exTrace = [(exF "FastPhaseEnds" false [exDr],34)] ∧ exAt "CheckRelayResistance" exTrace = [(exF "CheckRelayResistance" false [exPan,exUn,exDr],60)] := by
  decide

theorem relay_baseline_action_intro : ∀ {θ : Valuation thy.sig} {s i : String} {v : Term} {n : Nat}, θ.1 ⟨i,.temp⟩ = tp ((n : Rat) + 1) → (exF s false [v],n) ∈ exAt s exTrace → ∀ t : Term, exE (t.subst θ.1) v → exSat (exAtom s [t] i) θ := by
  intro θ s i v n ht hm t he
  obtain ⟨as, ha, hg⟩ := off_at_unpack hm
  apply (Formula.sat_act _ _ _ _ _ _).mpr
  exact ⟨n, ht, as, ha, _, hg, ⟨rfl, .cons he .nil⟩⟩

theorem relay_baseline_holds : exHold lemma_relay_resistance := by
  intro θ pan trre drre i h
  let φ := (((θ.upd ⟨"PAN",.msg⟩ pan).upd ⟨"TRRE",.msg⟩ trre).upd ⟨"DRRE",.msg⟩ drre).upd ⟨"i",.temp⟩ i
  change exSat (exAtom "CheckRelayResistance" [exMV "PAN", exMV "TRRE", exMV "DRRE"] "i") φ at h
  obtain ⟨n,g,ht,hm,he⟩ := ex_occ h
  rw [relay_baseline_event_positions.2.2.2] at hm
  simp only [List.mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩
  have he' : exE pan.1 exPan ∧ exE trre.1 exUn ∧ exE drre.1 exDr := by
    simpa [Fact.EqE, φ, exF, exMV] using he.2
  left
  refine ⟨exTimeDom 28, exTimeDom 32, exTimeDom 35, ?_⟩
  let ψ := ((φ.upd ⟨"s",.temp⟩ (exTimeDom 28)).upd ⟨"a",.temp⟩ (exTimeDom 32)).upd ⟨"e",.temp⟩ (exTimeDom 35)
  change (((exSat (exAtom "FastPhaseStarts" [exMV "TRRE"] "s") ψ ∧ exSat (exAtom "FastPhaseAction" [exMV "PAN"] "a") ψ) ∧ exSat (exAtom "FastPhaseEnds" [exMV "DRRE"] "e") ψ) ∧ ψ.time "s" < ψ.time "a") ∧ ψ.time "a" < ψ.time "e"
  have hs : ψ.1 ⟨"s",.temp⟩ = tp 28 := rfl
  have ha : ψ.1 ⟨"a",.temp⟩ = tp 32 := rfl
  have hz : ψ.1 ⟨"e",.temp⟩ = tp 35 := rfl
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · apply relay_baseline_action_intro (n := 27) (v := exUn) (hs.trans (by simp; grind))
    · rw [relay_baseline_event_positions.1]; simp
    · exact he'.2.1
  · apply relay_baseline_action_intro (n := 31) (v := exPan) (ha.trans (by simp; grind))
    · rw [relay_baseline_event_positions.2.1]; simp
    · exact he'.1
  · apply relay_baseline_action_intro (n := 34) (v := exDr) (hz.trans (by simp; grind))
    · rw [relay_baseline_event_positions.2.2.1]; simp
    · exact he'.2.2
  · rw [Valuation.time_of_eq hs, Valuation.time_of_eq ha]; decide
  · rw [Valuation.time_of_eq ha, Valuation.time_of_eq hz]; decide

theorem relay_baseline_exists : thy.ExistsTrace lemma_relay_resistance := by
  obtain ⟨S, hS⟩ := ex_complete_run
  exact ⟨_, Trace.ofLists exTrace, Theory.traces_of_run hS, ex_admissible, relay_baseline_holds⟩

theorem relay_recorded_step_origin : ∀ {S tr ns}, exRun S tr ns → ∀ {as : List Fact}, as ∈ tr → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ ρ.acts = (as : Multiset Fact) := by
  intro S tr ns h
  induction h with
  | nil => simp
  | step acts h hst hacts hnf ih =>
    intro as has
    rw [List.mem_append, List.mem_singleton] at has
    rcases has with has | rfl
    · exact ih has
    · exact ⟨_, _, _, hst, hacts⟩
  | fresh acts x h hst hacts hfx hns ih =>
    intro as has
    rw [List.mem_append, List.mem_singleton] at has
    rcases has with has | rfl
    · exact ih has
    · exact ⟨_, _, _, hst, hacts⟩

theorem relay_end_trace_card_state_audit : ∀ {n : Nat} {tr : Trace n} {q : Rat} {a : Fact}, thy.Traces tr → a ∈ tr.at q → a.symbol.name = "FastPhaseEnds" → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ a ∈ ρ.acts ∧ ∀ p ∈ ρ.prems, p.symbol.name ≠ "Card_Responded_To_ERRD_C8" := by
  intro n tr q a ht ha hn
  obtain ⟨k,hk,_,ham⟩ := ha
  obtain ⟨S, trl, ns, hr, hlist⟩ := (Theory.traces_iff_run thy tr).mp ht
  have hA : tr[k] ∈ tr.toList := by
    have hmem := List.getElem_mem (l := tr.toList) (n := k) (h := by simpa using hk)
    simpa using hmem
  rw [hlist] at hA
  obtain ⟨as, has, heq⟩ := List.mem_map.mp hA
  rw [← heq] at ham
  obtain ⟨S₀,S₁,ρ,hst,hacts⟩ := relay_recorded_step_origin hr has
  have hact : a ∈ ρ.acts := by
    rw [hacts]
    exact ham
  exact ⟨S₀,S₁,ρ,hst,hact,relay_end_step_no_direct_card_state hst ⟨a,hact,hn⟩⟩

theorem relay_end_atom_card_state_audit : ∀ {n : Nat} {tr : Trace n} {d : Term} {i : String} {θ : Valuation thy.sig}, thy.Traces tr → (exAtom "FastPhaseEnds" [d] i).sat thy.equations thy.sig tr θ → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ (∃ a ∈ ρ.acts, exFE ((exF "FastPhaseEnds" false [d]).subst θ.1) a) ∧ ∀ p ∈ ρ.prems, p.symbol.name ≠ "Card_Responded_To_ERRD_C8" := by
  intro n tr d i θ ht h
  change _ ∧ Fact.memE _ _ _ _ at h
  obtain ⟨a,ha,he⟩ := h.2
  have hn : a.symbol.name = "FastPhaseEnds" := by
    rw [← he.1]
    rfl
  obtain ⟨S₀,S₁,ρ,hst,hat,hp⟩ := relay_end_trace_card_state_audit ht ha hn
  exact ⟨S₀,S₁,ρ,hst,⟨a,hat,he⟩,hp⟩

theorem relay_end_atom_input_audit : ∀ {n : Nat} {tr : Trace n} {d : Term} {i : String} {θ : Valuation thy.sig}, thy.Traces tr → (exAtom "FastPhaseEnds" [d] i).sat thy.equations thy.sig tr θ → ∃ S₀ S₁ : List Fact, ∃ ρ : Rule, LStep thy.equations thy.sig thy.protocol S₀ ρ S₁ ∧ (∃ a ∈ ρ.acts, exFE ((exF "FastPhaseEnds" false [d]).subst θ.1) a) ∧ ∀ p ∈ ρ.prems, p.symbol.name = "Terminal_Sent_ERRD_C8" ∨ p.symbol.name = "In" := by
  intro n tr d i θ ht h
  obtain ⟨S₀,S₁,ρ,hst,⟨a,ha,he⟩,_⟩ := relay_end_atom_card_state_audit ht h
  have hn : a.symbol.name = "FastPhaseEnds" := by
    rw [← he.1]
    rfl
  exact ⟨S₀,S₁,ρ,hst,⟨a,ha,he⟩,relay_end_step_premise_audit hst ⟨a,ha,hn⟩⟩

theorem relay_end_payload_provenance : ∀ {S S' : List Fact} {ri : Rule} {d : Term}, LStep thy.equations thy.sig thy.protocol S ri S' → (∃ a ∈ ri.acts, exFE (exF "FastPhaseEnds" false [d]) a) → ∃ d₀ : Term, exE d d₀ ∧ ∃ p ∈ ri.prems, p ∈ S ∧ exFE (exIn (exP d₀ (exPub "Timing_Data"))) p := by
  intro S S' ri d hs he
  rcases he with ⟨a, ha, hae⟩
  rcases mk_step_cases hs with ⟨r, hr, σ, hσ, heq⟩ | ⟨s, hzero, _, _⟩
  · obtain ⟨b, hb, hab⟩ := heq.2.2.1.mem ha
    have hbe := hae.trans hab
    have hname : b.symbol.name = "FastPhaseEnds" := (congrArg FactSymbol.name hbe.1).symm
    have hsrc := relay_end_protocol_template r hr
    have hr' : r = rule_Terminal_Sends_ReadRecord_C8 := by
      simp only [Rule.subst_acts, Multiset.mem_map] at hb
      obtain ⟨f, hf, rfl⟩ := hb
      exact hsrc f hf hname
    subst r
    have hb' : b = exF "FastPhaseEnds" false [σ ⟨"DRRE", .msg⟩] := by
      simpa [rule_Terminal_Sends_ReadRecord_C8, Rule.subst, Fact.subst, exF] using hb
    rw [hb'] at hbe
    have hd : exE d (σ ⟨"DRRE", .msg⟩) := by
      simpa [Fact.EqE, exF] using hbe
    refine ⟨_, hd, ?_⟩
    have hin : exIn (exP (σ ⟨"DRRE", .msg⟩) (exPub "Timing_Data")) ∈ (rule_Terminal_Sends_ReadRecord_C8.subst σ).prems := by
      simp [rule_Terminal_Sends_ReadRecord_C8, Rule.subst, Fact.subst, msrPair, exF]
    obtain ⟨p, hp, hpEq⟩ := heq.2.1.symm.mem hin
    exact ⟨p, hp, hs.mem_prem hp, hpEq⟩
  · rw [hzero] at ha
    exact (Multiset.notMem_zero a ha).elim

theorem relay_terminal_acceptance_records_check : ∀ {S S' : List Fact} {ri : Rule} {a : Fact}, LStep thy.equations thy.sig thy.protocol S ri S' → a ∈ ri.acts → a.symbol.name = "TerminalAccepts" → ∃ c ∈ ri.acts, c.symbol = ⟨"CheckRelayResistance", false, 3⟩ := by
  intro S S' ri a hs ha hn
  obtain ⟨σ, _, ht | ht⟩ := terminal_acceptance_step_origin hs ha hn
  · let f : Fact := exF "CheckRelayResistance" false [exFresh "", exPub "", exPub ""]
    let g : Fact := exF "CheckRelayResistance" false [σ ⟨"PAN",.fresh⟩,σ ⟨"UN",.msg⟩,σ ⟨"DRRE",.msg⟩]
    have hg : g ∈ (rule_Terminal_Commits_TC_C8.subst σ).acts := by
      simp [g, exF, rule_Terminal_Commits_TC_C8, Rule.subst, Fact.subst]
    obtain ⟨c, hc, hEq⟩ := ht.1.2.2.1.symm.mem hg
    exact ⟨c, hc, hEq.1.symm⟩
  · let g : Fact := exF "CheckRelayResistance" false [σ ⟨"PAN",.fresh⟩,σ ⟨"UN",.msg⟩,σ ⟨"DRRE",.msg⟩]
    have hg : g ∈ (rule_Terminal_Commits_ARQC_C8.subst σ).acts := by
      simp [g, exF, rule_Terminal_Commits_ARQC_C8, Rule.subst, Fact.subst]
    obtain ⟨c, hc, hEq⟩ := ht.1.2.2.1.symm.mem hg
    exact ⟨c, hc, hEq.1.symm⟩

theorem relay_end_trace_payload_provenance : ∀ {n : Nat} {tr : Trace n} {d : Term} {i : String} {θ : Valuation thy.sig}, thy.Traces tr → (exAtom "FastPhaseEnds" [d] i).sat thy.equations thy.sig tr θ → ∃ S S' : List Fact, ∃ ri : Rule, LStep thy.equations thy.sig thy.protocol S ri S' ∧ (∃ a ∈ ri.acts, exFE ((exF "FastPhaseEnds" false [d]).subst θ.1) a) ∧ (∃ d₀, exE (d.subst θ.1) d₀ ∧ ∃ p ∈ ri.prems, p ∈ S ∧ exFE (exIn (exP d₀ (exPub "Timing_Data"))) p) ∧ ∀ p ∈ ri.prems, p.symbol.name ≠ "Card_Responded_To_ERRD_C8" := by
  intro n tr d i θ ht he
  obtain ⟨S, S', ri, hs, ha, hp⟩ := relay_end_atom_card_state_audit ht he
  refine ⟨S, S', ri, hs, ha, ?_, hp⟩
  apply relay_end_payload_provenance hs
  exact ha

theorem relay_authenticated_timing_gate_is_required : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {pan challenge response : Term}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig { (rule_Terminal_Sends_ReadRecord_C8.subst σ) with prems := (rule_Terminal_Sends_ReadRecord_C8.subst σ).prems + {exF "VerifiedTiming" false [pan, challenge, response]} } → ∃ p ∈ ri.prems, p ∈ S ∧ exFE (exF "VerifiedTiming" false [pan, challenge, response]) p := by
    intro S S' ri σ pan challenge response hs he
    have hm : exF "VerifiedTiming" false [pan, challenge, response] ∈ (rule_Terminal_Sends_ReadRecord_C8.subst σ).prems + {exF "VerifiedTiming" false [pan, challenge, response]} := by simp
    obtain ⟨p, hp, hpEq⟩ := he.2.1.symm.mem hm
    exact ⟨p, hp, LStep.mem_prem hs hp, hpEq⟩

theorem relay_verified_timing_no_current_conclusion : ∀ r ∈ thy.protocol, ∀ f ∈ r.concs, f.symbol.name ≠ "VerifiedTiming" := by
    intro r hr
    rcases Theory.mem_allRules.mp hr with h | rfl | rfl | rfl | rfl | ⟨op, _, rfl⟩
    · letI (r : Rule) : Decidable (∀ f ∈ r.concs, f.symbol.name ≠ "VerifiedTiming") := Multiset.decidableForallMultiset
      have hAll : ∀ r ∈ msrRules, ∀ f ∈ r.concs, f.symbol.name ≠ "VerifiedTiming" := by decide
      exact hAll r ((msr_mem_rules r).mp h)
    all_goals simp [MD.out, MD.inn, MD.fresh, MD.pub, MD.fn, kFact]

theorem relay_verified_timing_absent_from_current_runs : ∀ {S tr ns}, exRun S tr ns → ∀ f ∈ S, f.symbol.name ≠ "VerifiedTiming" := by
    intro S tr ns h
    induction h with
    | nil => simp
    | step acts h hst hacts hnf ih =>
      intro f hf
      rcases hst.mem_succ hf with hf | hf
      · exact ih f hf
      · rcases mk_step_cases hst with ⟨r, hr, σ, _, he⟩ | ⟨n, _, _, hn⟩
        · obtain ⟨g, hg, hfg⟩ := he.2.2.2.mem hf
          rw [Rule.subst_concs, Multiset.mem_map] at hg
          obtain ⟨g₀, hg₀, rfl⟩ := hg
          rw [hfg.1, Fact.subst_symbol]
          exact relay_verified_timing_no_current_conclusion r hr g₀ hg₀
        · exact False.elim (hnf _ hn)
    | fresh acts x h hst hacts hfx hns ih =>
      intro f hf
      rcases mk_step_cases hst with ⟨r, hr, σ, hσ, he⟩ | ⟨n, _, he, _⟩
      · exact False.elim (mk_step_no_new (σ := σ) hst hr (by assumption) x hfx)
      · have hm := Multiset.mem_coe.mpr hf
        rw [he, Multiset.mem_add, Multiset.mem_singleton] at hm
        rcases hm with hm | rfl
        · exact ih f (Multiset.mem_coe.mp hm)
        · change "Fr" ≠ "VerifiedTiming"
          decide

theorem relay_gate_requires_new_verification_producer : ∀ {S S' tr ns ri σ pan challenge response}, exRun S tr ns → LStep thy.equations thy.sig thy.protocol S ri S' → ¬ ri.EqE thy.equations thy.sig { (rule_Terminal_Sends_ReadRecord_C8.subst σ) with prems := (rule_Terminal_Sends_ReadRecord_C8.subst σ).prems + {exF "VerifiedTiming" false [pan, challenge, response]} } := by
    intro S S' tr ns ri σ pan challenge response hrun hstep heq
    obtain ⟨p, _, hp, hpe⟩ := relay_authenticated_timing_gate_is_required hstep heq
    exact relay_verified_timing_absent_from_current_runs hrun p hp (congrArg FactSymbol.name hpe.1).symm

theorem relay_gated_end_uses_verified_response : ∀ {S S' : List Fact} {ri : Rule} {σ : Subst} {pan challenge observed : Term}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig { (rule_Terminal_Sends_ReadRecord_C8.subst σ) with prems := (rule_Terminal_Sends_ReadRecord_C8.subst σ).prems + {exF "VerifiedTiming" false [pan, challenge, σ ⟨"DRRE", .msg⟩]} } → (∃ a ∈ ri.acts, exFE (exF "FastPhaseEnds" false [observed]) a) → ∃ p ∈ S, exFE (exF "VerifiedTiming" false [pan, challenge, observed]) p := by
    intro S S' ri σ pan challenge observed hs he ha
    obtain ⟨a, ham, hae⟩ := ha
    obtain ⟨b, hbm, hab⟩ := he.2.2.1.mem ham
    have hb : b = exF "FastPhaseEnds" false [σ ⟨"DRRE",.msg⟩] := by
      simpa [rule_Terminal_Sends_ReadRecord_C8, Multiset.mem_coe, exF, Fact.subst] using hbm
    have hArg : exE observed (σ ⟨"DRRE",.msg⟩) := by
      have h := hae.trans hab
      rw [hb] at h
      simpa [Fact.EqE, exF] using h
    obtain ⟨p, _, hp, hpe⟩ := relay_authenticated_timing_gate_is_required hs he
    refine ⟨p, hp, Fact.EqE.trans ?_ hpe⟩
    exact ⟨rfl, .cons (.refl _) (.cons (.refl _) (.cons hArg .nil))⟩

def relayRequireVerifiedTiming : Formula :=
  .all ⟨"PAN",.msg⟩ (.all ⟨"TRRE",.msg⟩ (.all ⟨"DRRE",.msg⟩ (.all ⟨"i",.temp⟩
    (.imp (exAtom "CheckRelayResistance" [exMV "PAN", exMV "TRRE", exMV "DRRE"] "i")
      (.ex ⟨"v",.temp⟩ (.and (exAtom "VerifiedTiming" [exMV "PAN", exMV "TRRE", exMV "DRRE"] "v") (.tplt "v" "i")))))))

def relayVerifiedTimingProvenance : Formula :=
  .all ⟨"PAN",.msg⟩ (.all ⟨"TRRE",.msg⟩ (.all ⟨"DRRE",.msg⟩ (.all ⟨"v",.temp⟩
    (.imp (exAtom "VerifiedTiming" [exMV "PAN", exMV "TRRE", exMV "DRRE"] "v")
      (.ex ⟨"s",.temp⟩ (.ex ⟨"a",.temp⟩ (.ex ⟨"e",.temp⟩
        (.and (.and (.and (.and (.and
          (exAtom "FastPhaseStarts" [exMV "TRRE"] "s")
          (exAtom "FastPhaseAction" [exMV "PAN"] "a"))
          (exAtom "FastPhaseEnds" [exMV "DRRE"] "e"))
          (.tplt "s" "a")) (.tplt "a" "e")) (.tplt "e" "v")))))))))

theorem relay_verified_timing_policy_sound : ∀ {T : Theory}, relayRequireVerifiedTiming ∈ T.restrictions → relayVerifiedTimingProvenance ∈ T.restrictions → T.AllTraces lemma_relay_resistance := by
    intro T hgate hprov n tr _ hadm θ pan challenge response i hcheck
    have hG := hadm _ hgate θ pan challenge response i hcheck
    obtain ⟨v, hv, hvi⟩ := hG
    have hP := hadm _ hprov θ pan challenge response v
    have hV := hP (by exact hv)
    obtain ⟨s, a, e, hordered, _⟩ := hV
    left
    exact ⟨s, a, e, hordered⟩

theorem relay_verified_timing_no_action_template : ∀ r ∈ thy.protocol ∪ {freshRule}, ∀ f ∈ r.acts, f.symbol.name ≠ "VerifiedTiming" := by
    intro r hr
    change r ∈ thy.protocol ∨ r ∈ ({freshRule} : Set Rule) at hr
    rcases hr with h | h
    · rcases Theory.mem_allRules.mp h with h | rfl | rfl | rfl | rfl | ⟨g, _, rfl⟩
      · letI (r : Rule) : Decidable (∀ f ∈ r.acts, f.symbol.name ≠ "VerifiedTiming") := Multiset.decidableForallMultiset
        have hAll : ∀ r ∈ msrRules, ∀ f ∈ r.acts, f.symbol.name ≠ "VerifiedTiming" := by decide
        exact hAll r ((msr_mem_rules r).mp h)
      · simp [MD.out]
      · simp [MD.inn, kFact]
      · simp [MD.fresh]
      · simp [MD.pub]
      · simp [MD.fn]
    · obtain rfl := Set.mem_singleton_iff.mp h
      simp [freshRule]

theorem relay_verified_timing_no_current_action : ∀ {n : Nat} (tr : Trace n), thy.Traces tr → ∀ q a, a ∈ tr.at q → a.symbol.name ≠ "VerifiedTiming" := by
    intro n tr ht q a ha
    obtain ⟨k,hk,_,ham⟩ := ha
    obtain ⟨S, trl, ns, hr, hlist⟩ := (Theory.traces_iff_run thy tr).mp ht
    have hA : tr[k] ∈ tr.toList := by
      have hmem := List.getElem_mem (l := tr.toList) (n := k) (h := by simpa using hk)
      simpa using hmem
    rw [hlist] at hA
    obtain ⟨as, has, heq⟩ := List.mem_map.mp hA
    rw [← heq] at ham
    obtain ⟨S₀,S₁,ρ,hst,hacts⟩ := relay_recorded_step_origin hr has
    have hact : a ∈ ρ.acts := by rw [hacts]; exact ham
    obtain ⟨rr, ⟨tmpl, hm, σ, _, rfl⟩, _, he, _, _, _, _⟩ := hst
    obtain ⟨f, hf, hef⟩ := he.2.2.1.mem hact
    rw [Rule.subst_acts, Multiset.mem_map] at hf
    obtain ⟨p, hp, rfl⟩ := hf
    rw [congrArg FactSymbol.name hef.1]
    exact relay_verified_timing_no_action_template tmpl hm p hp

theorem relay_verified_timing_gate_blocks_checks_without_producer : ∀ {n : Nat} {tr : Trace n}, thy.Traces tr → relayRequireVerifiedTiming.holds thy.equations thy.sig tr → ∀ (θ : Valuation thy.sig) (p c d : Dom thy.sig .msg) (i : Dom thy.sig .temp), ¬ (exAtom "CheckRelayResistance" [exMV "PAN", exMV "TRRE", exMV "DRRE"] "i").sat thy.equations thy.sig tr ((((θ.upd ⟨"PAN",.msg⟩ p).upd ⟨"TRRE",.msg⟩ c).upd ⟨"DRRE",.msg⟩ d).upd ⟨"i",.temp⟩ i) := by
    intro n tr htr hgate θ p c d i hcheck
    obtain ⟨v, hv, _⟩ := hgate θ p c d i hcheck
    obtain ⟨_, g, hg, he⟩ := hv
    have hname := congrArg FactSymbol.name he.1
    have hEq : "VerifiedTiming" = g.symbol.name := hname
    exact relay_verified_timing_no_current_action tr htr _ g hg hEq.symm

theorem relay_policy_strengthening_verified : ({ thy with restrictions := insert relayRequireVerifiedTiming (insert relayVerifiedTimingProvenance thy.restrictions) } : Theory).AllTraces lemma_relay_resistance := by
    apply relay_verified_timing_policy_sound
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)

theorem relay_baseline_needs_timing_producer_for_strengthened_policy : ¬ relayRequireVerifiedTiming.holds thy.equations thy.sig (Trace.ofLists exTrace) := by
    intro hg
    obtain ⟨S,hS⟩ := ex_complete_run
    let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
    let p := exMsgDom exPan (by decide) (by decide)
    let c := exMsgDom exUn (by decide) (by decide)
    let d := exMsgDom exDr (by decide) (by decide)
    let i := exTimeDom 61
    apply relay_verified_timing_gate_blocks_checks_without_producer (Theory.traces_of_run hS) hg θ p c d i
    apply ex_here 60 (exF "CheckRelayResistance" false [exPan,exUn,exDr])
    · change tp 61 = tp ((60 : Rat) + 1)
      simp; grind
    · decide
    · rfl

theorem relay_policy_excludes_admissible_baseline : thy.Admissible (Trace.ofLists exTrace) ∧ ¬ ({ thy with restrictions := insert relayRequireVerifiedTiming (insert relayVerifiedTimingProvenance thy.restrictions) } : Theory).Admissible (Trace.ofLists exTrace) := by
    refine ⟨ex_admissible, ?_⟩
    intro h
    exact relay_baseline_needs_timing_producer_for_strengthened_policy (h _ (Set.mem_insert _ _))

theorem relay_gate_cannot_preserve_checks_with_unchanged_protocol : ∀ (T : Theory), T.protocol = thy.protocol → T.equations = thy.equations → T.sig = thy.sig → relayRequireVerifiedTiming ∈ T.restrictions → ∀ (n : Nat) (tr : Trace n), T.Traces tr → T.Admissible tr → ∀ (θ : Valuation thy.sig) (p c d : Dom thy.sig .msg) (i : Dom thy.sig .temp), ¬ (exAtom "CheckRelayResistance" [exMV "PAN", exMV "TRRE", exMV "DRRE"] "i").sat thy.equations thy.sig tr ((((θ.upd ⟨"PAN",.msg⟩ p).upd ⟨"TRRE",.msg⟩ c).upd ⟨"DRRE",.msg⟩ d).upd ⟨"i",.temp⟩ i) := by
  intro T hr he hs hg n tr htr ha
  have ht : thy.Traces tr := by
    obtain ⟨run, hf, ht⟩ := htr
    exact ⟨run, by simpa only [hr, he, hs] using hf, ht⟩
  have hguard := ha _ hg
  rw [he, hs] at hguard
  exact relay_verified_timing_gate_blocks_checks_without_producer ht hguard

theorem relay_acceptance_check_instance : ∀ {S S' : List Fact} {ri : Rule} {a : Fact}, LStep thy.equations thy.sig thy.protocol S ri S' → a ∈ ri.acts → a.symbol.name = "TerminalAccepts" → ∃ σ : Subst, σ.valuation thy.sig ∧ ∃ c ∈ ri.acts, exFE (exF "CheckRelayResistance" false [σ ⟨"PAN",.fresh⟩, σ ⟨"UN",.msg⟩, σ ⟨"DRRE",.msg⟩]) c := by
  intro S S' ri a hs ha hn
  obtain ⟨σ, hσ, ht | ht⟩ := terminal_acceptance_step_origin hs ha hn
  all_goals
    refine ⟨σ, hσ, ?_⟩
    apply ht.1.2.2.1.symm.mem
    simp [exF, rule_Terminal_Commits_TC_C8, rule_Terminal_Commits_ARQC_C8, Rule.subst, Fact.subst]

theorem relay_acceptance_requires_timing_producer : ∀ {n : Nat} {tr : Trace n}, thy.Traces tr → relayRequireVerifiedTiming.holds thy.equations thy.sig tr → ∀ q a, a ∈ tr.at q → a.symbol.name ≠ "TerminalAccepts" := by
  intro n tr ht hg q a ha hn
  obtain ⟨k, hk, rfl, ham⟩ := ha
  have hA : tr[k] ∈ tr.toList := by
    have hmem := List.getElem_mem (l := tr.toList) (n := k) (h := by simpa using hk)
    simpa using hmem
  obtain ⟨S₀,S₁,ρ,hst,hacts,_⟩ := terminal_acceptance_trace_origin ht hA ham hn
  have ha : a ∈ ρ.acts := by
    rw [← hacts] at ham
    exact ham
  obtain ⟨σ,hσ,c,hc,he⟩ := relay_acceptance_check_instance hst ha hn
  let θ : Valuation thy.sig := ⟨σ,hσ⟩
  let p : Dom thy.sig .msg := ⟨σ ⟨"PAN",.fresh⟩, ⟨by
    obtain ⟨s,hs⟩ := mk_fresh_val hσ ⟨"PAN",.fresh⟩ rfl
    rw [hs]
    rfl, hσ.1 _⟩, (hσ.2 _).1⟩
  let u (v : String) : Dom thy.sig .msg := ⟨σ ⟨v,.msg⟩, ⟨(hσ.2 _).2,hσ.1 _⟩, (hσ.2 _).1⟩
  let i := exTimeDom ((k : Rat) + 1)
  apply relay_verified_timing_gate_blocks_checks_without_producer ht hg θ p (u "UN") (u "DRRE") i
  let η := (((θ.upd ⟨"PAN",.msg⟩ p).upd ⟨"TRRE",.msg⟩ (u "UN")).upd ⟨"DRRE",.msg⟩ (u "DRRE")).upd ⟨"i",.temp⟩ i
  have htime : η.time "i" = (k : Rat) + 1 := Valuation.time_of_eq (by rfl)
  change η.time "i" ∈ tr.idx.image Nat.cast ∧ _
  rw [htime]
  refine ⟨⟨k+1, ⟨by omega,hk⟩, by push_cast; rfl⟩, c, ⟨k,hk,?_,?_⟩, ?_⟩
  · exact htime
  · rw [← hacts]; exact hc
  · exact he

theorem relay_timing_policy_without_new_rules_has_no_acceptance : ∀ (T : Theory), T.protocol = thy.protocol → T.equations = thy.equations → T.sig = thy.sig → relayRequireVerifiedTiming ∈ T.restrictions → ∀ {n : Nat} {tr : Trace n}, T.Traces tr → T.Admissible tr → ∀ q a, a ∈ tr.at q → a.symbol.name ≠ "TerminalAccepts" := by
  intro T hr he hs hg n tr ht ha
  have htr : thy.Traces tr := by
    obtain ⟨run, hf, ht'⟩ := ht
    exact ⟨run, by simpa only [hr, he, hs] using hf, ht'⟩
  have hguard := ha _ hg
  rw [he, hs] at hguard
  exact relay_acceptance_requires_timing_producer htr hguard

theorem relay_added_policy_excludes_ordinary_accepting_trace : ∃ n, ∃ tr : Trace n, thy.Traces tr ∧ thy.Admissible tr ∧ (∃ q a, a ∈ tr.at q ∧ a.symbol.name = "TerminalAccepts") ∧ ¬ relayRequireVerifiedTiming.holds thy.equations thy.sig tr := by
  obtain ⟨n,tr,ht,ha,h⟩ := issuer_original_has_successful_acceptance
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  obtain ⟨u,i,_,a,hm,he⟩ := h θ
  have hn : a.symbol.name = "TerminalAccepts" := (congrArg FactSymbol.name he.1).symm
  refine ⟨n,tr,ht,ha,⟨_,a,hm,hn⟩,?_⟩
  intro hg
  exact relay_acceptance_requires_timing_producer ht hg _ a hm hn

theorem relay_restriction_only_repair_has_no_acceptance : let T : Theory := { thy with restrictions := insert relayRequireVerifiedTiming (insert relayVerifiedTimingProvenance thy.restrictions) }; T.AllTraces lemma_relay_resistance ∧ (∀ (n : Nat) (tr : Trace n), T.Traces tr → T.Admissible tr → ∀ q a, a ∈ tr.at q → a.symbol.name ≠ "TerminalAccepts") := by
  dsimp only
  refine ⟨relay_policy_strengthening_verified, ?_⟩
  intro n tr ht ha
  exact relay_acceptance_requires_timing_producer ht (ha _ (Set.mem_insert _ _))

theorem relay_restriction_only_safety_liveness_tradeoff : (∃ n, ∃ tr : Trace n, thy.Traces tr ∧ thy.Admissible tr ∧ (∃ q a, a ∈ tr.at q ∧ a.symbol.name = "TerminalAccepts")) ∧ (let T : Theory := { thy with restrictions := insert relayRequireVerifiedTiming (insert relayVerifiedTimingProvenance thy.restrictions) }; T.AllTraces lemma_relay_resistance ∧ (∀ (n : Nat) (tr : Trace n), T.Traces tr → T.Admissible tr → ∀ q a, a ∈ tr.at q → a.symbol.name ≠ "TerminalAccepts")) := by
  refine ⟨?_, relay_restriction_only_repair_has_no_acceptance⟩
  obtain ⟨n, tr, hr, ha, he, _⟩ := relay_added_policy_excludes_ordinary_accepting_trace
  exact ⟨n, tr, hr, ha, he⟩

theorem relay_policy_safety_with_acceptance_witness : ∀ {T : Theory}, relayRequireVerifiedTiming ∈ T.restrictions → relayVerifiedTimingProvenance ∈ T.restrictions → T.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) → T.AllTraces lemma_relay_resistance ∧ T.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) := by
  intro T hgate hprov hlive
  exact ⟨relay_verified_timing_policy_sound hgate hprov, hlive⟩

theorem relay_verified_timing_ordered_evidence : ∀ {T : Theory}, relayRequireVerifiedTiming ∈ T.restrictions → relayVerifiedTimingProvenance ∈ T.restrictions → ∀ {n : Nat} {tr : Trace n}, T.Admissible tr → ∀ (θ : Valuation T.sig) (p c d : Dom T.sig .msg) (i : Dom T.sig .temp), let η := (((θ.upd ⟨"PAN", .msg⟩ p).upd ⟨"TRRE", .msg⟩ c).upd ⟨"DRRE", .msg⟩ d).upd ⟨"i", .temp⟩ i; (exAtom "CheckRelayResistance" [exMV "PAN", exMV "TRRE", exMV "DRRE"] "i").sat T.equations T.sig tr η → ∃ s a e v : Rat, s < a ∧ a < e ∧ e < v ∧ v < η.time "i" ∧ (exF "FastPhaseStarts" false [c.1]).memE T.equations T.sig (tr.at s) ∧ (exF "FastPhaseAction" false [p.1]).memE T.equations T.sig (tr.at a) ∧ (exF "FastPhaseEnds" false [d.1]).memE T.equations T.sig (tr.at e) ∧ (exF "VerifiedTiming" false [p.1,c.1,d.1]).memE T.equations T.sig (tr.at v) := by
  intro T hgate hprov n tr hadm θ p c d i η hcheck
  obtain ⟨v, hv, hvi⟩ := hadm _ hgate θ p c d i hcheck
  obtain ⟨s, a, e, ⟨⟨⟨⟨⟨hs, ha⟩, he⟩, hsa⟩, hae⟩, hev⟩⟩ := hadm _ hprov θ p c d v (by exact hv)
  obtain ⟨sq, hsq⟩ := s.2.1
  obtain ⟨aq, haq⟩ := a.2.1
  obtain ⟨eq, heq⟩ := e.2.1
  obtain ⟨vq, hvq⟩ := v.2.1
  let ηv := η.upd ⟨"v", .temp⟩ v
  let ξ := ((((θ.upd ⟨"PAN", .msg⟩ p).upd ⟨"TRRE", .msg⟩ c).upd ⟨"DRRE", .msg⟩ d).upd ⟨"v", .temp⟩ v)
  let ξ' := ((ξ.upd ⟨"s", .temp⟩ s).upd ⟨"a", .temp⟩ a).upd ⟨"e", .temp⟩ e
  have ts : ξ'.time "s" = sq := Valuation.time_of_eq (by exact hsq)
  have ta : ξ'.time "a" = aq := Valuation.time_of_eq (by exact haq)
  have te : ξ'.time "e" = eq := Valuation.time_of_eq (by exact heq)
  have tv : ξ'.time "v" = vq := Valuation.time_of_eq (by exact hvq)
  have tv' : ηv.time "v" = vq := Valuation.time_of_eq (by exact hvq)
  have ti : ηv.time "i" = η.time "i" := Valuation.time_of_eq (by exact η.temp_eq "i")
  change ξ'.time "s" < ξ'.time "a" at hsa
  change ξ'.time "a" < ξ'.time "e" at hae
  change ξ'.time "e" < ξ'.time "v" at hev
  change ηv.time "v" < ηv.time "i" at hvi
  change _ ∧ (exF "FastPhaseStarts" false [c.1]).memE T.equations T.sig (tr.at (ξ'.time "s")) at hs
  change _ ∧ (exF "FastPhaseAction" false [p.1]).memE T.equations T.sig (tr.at (ξ'.time "a")) at ha
  change _ ∧ (exF "FastPhaseEnds" false [d.1]).memE T.equations T.sig (tr.at (ξ'.time "e")) at he
  change _ ∧ (exF "VerifiedTiming" false [p.1,c.1,d.1]).memE T.equations T.sig (tr.at (ηv.time "v")) at hv
  rw [ts, ta] at hsa
  rw [ta, te] at hae
  rw [te, tv] at hev
  rw [tv', ti] at hvi
  rw [ts] at hs
  rw [ta] at ha
  rw [te] at he
  rw [tv'] at hv
  exact ⟨sq, aq, eq, vq, hsa, hae, hev, hvi, hs.2, ha.2, he.2, hv.2⟩

theorem relay_gate_equiv_no_checks_in_current_trace : ∀ {n : Nat} {tr : Trace n}, thy.Traces tr → (relayRequireVerifiedTiming.holds thy.equations thy.sig tr ↔ ∀ q f, f ∈ tr.at q → f.symbol ≠ ⟨"CheckRelayResistance", false, 3⟩ ∨ f.args.length ≠ 3 ∨ ¬ ∃ p c d : Dom thy.sig .msg, exFE (exF "CheckRelayResistance" false [p.1,c.1,d.1]) f) := by
  intro n tr ht
  constructor
  · intro hg q f hf
    right; right
    rintro ⟨p,c,d,he⟩
    obtain ⟨k,hk,rfl,hf⟩ := hf
    let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
    let i := exTimeDom ((k : Rat) + 1)
    apply relay_verified_timing_gate_blocks_checks_without_producer ht hg θ p c d i
    let η := (((θ.upd ⟨"PAN",.msg⟩ p).upd ⟨"TRRE",.msg⟩ c).upd ⟨"DRRE",.msg⟩ d).upd ⟨"i",.temp⟩ i
    have htime : η.time "i" = (k : Rat) + 1 := Valuation.time_of_eq (by rfl)
    change η.time "i" ∈ tr.idx.image Nat.cast ∧ _
    rw [htime]
    exact ⟨⟨k+1, ⟨by omega,hk⟩, by push_cast; rfl⟩, f, ⟨k,hk,rfl,hf⟩, he⟩
  · intro h θ p c d i hcheck
    obtain ⟨_,f,hf,he⟩ := hcheck
    have he' : exFE (exF "CheckRelayResistance" false [p.1,c.1,d.1]) f := he
    have hlen := Forall2.length_eq he'.2
    rcases h _ f hf with hs | hl | ha
    · exact (hs he'.1.symm).elim
    · exact (hl hlen.symm).elim
    · exact (ha ⟨p,c,d,he'⟩).elim

theorem relay_current_gate_iff_no_satisfied_check : ∀ {n : Nat} {tr : Trace n}, thy.Traces tr → (relayRequireVerifiedTiming.holds thy.equations thy.sig tr ↔ ∀ (θ : Valuation thy.sig) (p c d : Dom thy.sig .msg) (i : Dom thy.sig .temp), ¬ (exAtom "CheckRelayResistance" [exMV "PAN",exMV "TRRE",exMV "DRRE"] "i").sat thy.equations thy.sig tr ((((θ.upd ⟨"PAN",.msg⟩ p).upd ⟨"TRRE",.msg⟩ c).upd ⟨"DRRE",.msg⟩ d).upd ⟨"i",.temp⟩ i)) := by
  intro n tr htr
  constructor
  · exact relay_verified_timing_gate_blocks_checks_without_producer htr
  · intro hn θ p c d i hc
    exact (hn θ p c d i hc).elim

theorem relay_unchanged_rules_gate_has_no_accepting_witness : ∀ (T : Theory), T.protocol = thy.protocol → T.equations = thy.equations → T.sig = thy.sig → relayRequireVerifiedTiming ∈ T.restrictions → ¬ T.ExistsTrace (.ex ⟨"t",.msg⟩ (.ex ⟨"i",.temp⟩ (exAtom "TerminalAccepts" [exMV "t"] "i"))) := by
  intro T hp he hs hg h
  obtain ⟨n,tr,ht,ha,hφ⟩ := h
  let θ : Valuation T.sig := Valuation.ofList [] (by simp)
  obtain ⟨t,i,_,a,hat,heq⟩ := hφ θ
  have hn : a.symbol.name = "TerminalAccepts" := (congrArg FactSymbol.name heq.1).symm
  exact relay_timing_policy_without_new_rules_has_no_acceptance T hp he hs hg ht ha _ a hat hn

theorem MSR_verified : thy.MSR := by
  change MSR1 thy.protocol ∧ MSR2 thy.protocol ∧ MSR3 thy.equations thy.sig thy.protocol
  refine ⟨msr_first_two.1, msr_first_two.2, ?_⟩
  intro ri hri r' he t ht
  obtain ⟨r,hr,σ,hσ,rfl⟩ := hri
  obtain ⟨_,_,_,hfresh⟩ := ht r'.concs (FactMultiset.EqE.refl _ _ _)
  have htshape : ∃ n, t = Term.const (.fresh n) := by
    cases t with
    | var v => simp [Term.isFreshName] at hfresh
    | app f ts => simp [Term.isFreshName] at hfresh
    | const c => cases c <;> first | exact ⟨_,rfl⟩ | simp [Term.isFreshName] at hfresh
  obtain ⟨n,rfl⟩ := htshape
  by_contra h
  have hpre : ∀ f ∈ r'.prems, msrCleanFact n f := by
    intro f hf u hu hnu
    exact h ⟨f,hf,msr_arg_mem.2 ⟨u,hu,hnu⟩,hfresh⟩
  have hfix := msr_fixed_prems n he hpre
  have hcon : ∀ f ∈ (r.subst σ).concs, msrFixedFact n f := by
    rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨sym,hs,rfl⟩
    · exact msr_protocol_fixed n (msr_cert_all _ hr) hσ hfix
    · exact msr_md_basic_fixed n (Or.inl rfl) hσ hfix
    · exact msr_md_basic_fixed n (Or.inr (Or.inl rfl)) hσ hfix
    · exact msr_md_basic_fixed n (Or.inr (Or.inr (Or.inl rfl))) hσ hfix
    · exact msr_md_basic_fixed n (Or.inr (Or.inr (Or.inr rfl))) hσ hfix
    · exact msr_md_fn_fixed n sym hs hσ hfix
  obtain ⟨m,hm,hmc⟩ := msr_concs_clean n he.symm hcon
  obtain ⟨f,hf,hsub,_⟩ := ht m hm
  obtain ⟨u,hu,hsub⟩ := msr_arg_mem.1 hsub
  exact hmc f hf u hu hsub

theorem executable_verified : thy.ExistsTrace lemma_executable := by
  obtain ⟨S,h⟩ := ex_complete_run
  refine ⟨_, Trace.ofLists exTrace, Theory.traces_of_run h, ex_admissible, ?_⟩
  intro θ
  refine ⟨exMsgDom exIssuer rfl rfl, exMsgDom exPan rfl rfl, exMsgDom exTxn rfl rfl, exTimeDom 49,exTimeDom 61,exTimeDom 49,exTimeDom 59,?_⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · change (49 : Rat) < 61
    decide
  · refine ex_here 48 (exRunning exPan (exPub "Terminal") "Card" "Terminal") ?_ (by decide) (by rfl)
    change tp 49 = tp ((48 : Rat) + 1)
    simp; grind
  · refine ex_here 60 (exCommit (exPub "Terminal") exPan "Card" "Terminal") ?_ (by decide) (by rfl)
    change tp 61 = tp ((60 : Rat) + 1)
    simp; grind
  · change (49 : Rat) < 59
    decide
  · refine ex_here 48 (exRunning exPan exIssuer "Card" "Issuer") ?_ (by decide) (by rfl)
    change tp 49 = tp ((48 : Rat) + 1)
    simp; grind
  · refine ex_here 58 (exCommit exIssuer exPan "Card" "Issuer") ?_ (by decide) (by rfl)
    change tp 59 = tp ((58 : Rat) + 1)
    simp; grind
  · intro a b h
    exact ex_zero_unique (by decide) h.1 h.2
  · intro a b h
    exact ex_zero_unique (by decide) h.1 h.2
  · intro A B r a b h
    apply ex_role_common 1 (.inr rfl) h.1 h.2
    exact .refl _
  · rintro ⟨A,a,h⟩
    exact ex_no_compromise h

theorem offlineAuth_executable_verified : thy.ExistsTrace lemma_offlineAuth_executable := by
  obtain ⟨S,h⟩ := off_complete_run
  refine ⟨_, Trace.ofLists offTrace, Theory.traces_of_run h, off_admissible, ?_⟩
  intro θ
  refine ⟨exMsgDom exPan rfl rfl, exMsgDom exTxn rfl rfl, exTimeDom 49,exTimeDom 56,?_⟩
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · change (49 : Rat) < 56
    decide
  · refine off_here 48 (exRunning exPan (exPub "Terminal") "Card" "Terminal") ?_ (by decide) rfl
    change tp 49 = tp ((48 : Rat) + 1)
    simp; grind
  · refine off_here 55 (exCommit (exPub "Terminal") exPan "Card" "Terminal") ?_ (by decide) rfl
    change tp 56 = tp ((55 : Rat) + 1)
    simp; grind
  · refine off_here 55 (exF "OfflineAuth" false []) ?_ (by decide) rfl
    change tp 56 = tp ((55 : Rat) + 1)
    simp; grind
  · intro a b h
    exact ex_zero_unique (by decide) (off_transfer (by decide) h.1) (off_transfer (by decide) h.2)
  · intro a b h
    exact ex_zero_unique (by decide) (off_transfer (by decide) h.1) (off_transfer (by decide) h.2)
  · intro A B r a b h
    apply ex_role_common 1 (.inr rfl) (off_transfer (by decide) h.1) (off_transfer (by decide) h.2)
    exact .refl _
  · rintro ⟨A,a,h⟩
    exact ex_no_compromise (off_transfer (by decide) h)

theorem wellformedness_test_verified : thy.ExistsTrace lemma_wellformedness_test := by
    obtain ⟨S, hr⟩ := ex_complete_run
    refine ⟨_, _, Theory.traces_of_run hr, ex_admissible, ?_⟩
    intro θ
    refine ⟨exTimeDom (((2 : Nat) : Rat) + 1), ?_⟩
    apply ex_here 2 (exF "Wellformedness" false [])
    · simp only [Valuation.upd_val, if_pos rfl, exTimeDom, if_true]
    · change exF "Wellformedness" false [] ∈ [exF "Wellformedness" false [], exOnce exCA, exRole exCA "CA"]
      exact List.mem_cons_self
    · rfl

namespace issuer_accepts_falsified_aux
set_option maxHeartbeats 2000000
end issuer_accepts_falsified_aux

open issuer_accepts_falsified_aux in
theorem issuer_accepts_falsified : ¬ thy.AllTraces lemma_issuer_accepts := by
    apply issuer_accepts_supplied_trace
    have h1 := Run.freshValue "chan" issuer_answer_run (by decide)
    have h2 := ex_step rule_Terminal_Receives_AC_NoCopyIAD_C8 waPayVals h1 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    have h3 := ex_step rule_Terminal_Processes_CVM_NoCVM_C8 waPayVals h2 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    have h4 := ex_step rule_Terminal_Sends_Transaction_to_Issuer_C8 waPayVals h3 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    have h5 := ex_step rule_Terminal_Issuer_Network (exNetVars exTerminal exIssuer exTxChan waMsg) h4 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    have h6 := ex_step rule_Issuer_Receives_AC_NoCopyIAD_Failed (waPayVals ++ exDetails ++ [exR "MK" "mk", exM "currency" (exPub "CHF"), exM "amount" exAmt]) h5 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    have h7 := ex_step rule_Terminal_Commits_TC_C8 waPayVals h6 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    exact Theory.traces_of_run h7

namespace auth_to_terminal_minimal_falsified_aux
set_option maxHeartbeats 2000000
end auth_to_terminal_minimal_falsified_aux

open auth_to_terminal_minimal_falsified_aux in
theorem auth_to_terminal_minimal_falsified : ¬ thy.AllTraces lemma_auth_to_terminal_minimal := by
  intro h
  have htrace : thy.Traces (Trace.ofLists waTrace) := by
    have h1 := Run.freshValue "chan" issuer_answer_run (by decide)
    have h2 := ex_step rule_Terminal_Receives_AC_NoCopyIAD_C8 waPayVals h1 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    have h3 := ex_step rule_Terminal_Processes_CVM_NoCVM_C8 waPayVals h2 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    have h4 := ex_step rule_Terminal_Sends_Transaction_to_Issuer_C8 waPayVals h3 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    have h5 := ex_step rule_Terminal_Issuer_Network (exNetVars exTerminal exIssuer exTxChan waMsg) h4 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    have h6 := ex_step rule_Issuer_Receives_AC_NoCopyIAD_Failed (waPayVals ++ exDetails ++ [exR "MK" "mk", exM "currency" (exPub "CHF"), exM "amount" exAmt]) h5 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    have h7 := ex_step rule_Terminal_Commits_TC_C8 waPayVals h6 (Theory.mem_allRules_of_mem (by simp [thy])) (ex_v_sound _ rfl) rfl rfl rfl (by decide) (by decide) (by decide)
    exact Theory.traces_of_run h7
  exact terminal_existing_trace_diagnostic (h _ (Trace.ofLists waTrace) htrace issuer_accepts_supplied_admissible)

theorem secrecy_MK_verified : thy.AllTraces lemma_secrecy_MK := by
  intro len tr ht _
  obtain ⟨S,trl,ns,hr,he⟩ := (Theory.traces_iff_run _ _).mp ht
  have hl : len = trl.length := by simpa using congrArg List.length he
  subst len
  have htr : tr = Trace.ofLists trl := Vector.toList_inj.mp (he.trans (Trace.ofLists_toList _).symm)
  subst tr
  intro θ mk i hsec
  let w : Valuation thy.sig := (θ.upd ⟨"MK",.msg⟩ mk).upd ⟨"i",.temp⟩ i
  change (Formula.act (exF "SecretMK" false [exMV "MK"]) "i").sat thy.equations thy.sig (Trace.ofLists trl) w at hsec
  change (¬ ∃ j : Dom thy.sig .temp, (Formula.act (kFact (exMV "MK")) "j").sat thy.equations thy.sig (Trace.ofLists trl) (w.upd ⟨"j",.temp⟩ j)) ∨ (∃ A : Dom thy.sig .msg, ∃ k : Dom thy.sig .temp, (Formula.act (exHon (exMV "A")) "i").sat thy.equations thy.sig (Trace.ofLists trl) ((w.upd ⟨"A",.msg⟩ A).upd ⟨"k",.temp⟩ k) ∧ (Formula.act (mkComp (exMV "A")) "k").sat thy.equations thy.sig (Trace.ofLists trl) ((w.upd ⟨"A",.msg⟩ A).upd ⟨"k",.temp⟩ k))
  obtain ⟨idx,as,hi,ha,hs⟩ := mk_act_read.mp hsec
  change mkOccurs (exF "SecretMK" false [mk.1]) as at hs
  have ham := List.mem_of_getElem? ha
  obtain ⟨n,m,hmk,hsecret,hhon⟩ := mk_run_source hr ham hs
  by_cases hnc : mkNoComp (exFresh m) trl
  · left
    have ho : mkOrigin n (exFresh m) trl := ⟨as,ham,hsecret,hhon⟩
    have hcl := ((mk_run_invariant hr n m).2.2.2.2 hnc (Or.inr ho)).2
    rintro ⟨j,hj⟩
    obtain ⟨l,acts,_,hl,hok⟩ := mk_act_read.mp hj
    change mkOccurs (kFact mk.1) acts at hok
    obtain ⟨g,hg,eg⟩ := hok
    obtain ⟨u,rfl,eu⟩ := mk_unary eg
    have hu := hcl acts (List.mem_of_getElem? hl) _ hg rfl u (by simp [exF])
    have hbad := (mk_safe_equiv (hmk.symm.trans eu)).mpr hu
    exact (mk_safe_const.mp hbad) rfl
  · right
    unfold mkNoComp at hnc
    push_neg at hnc
    obtain ⟨acts,hm,hc⟩ := hnc
    obtain ⟨k,hk,eqk⟩ := List.mem_iff_getElem.mp hm
    have hka : trl[k]? = some acts := (List.getElem?_eq_getElem hk).trans (congrArg some eqk)
    let A := exMsgDom (exFresh m) (by rfl) (by rfl)
    let tm := exTimeDom ((k : Rat) + 1)
    refine ⟨A,tm,mk_act_read.mpr ⟨idx,as,?_,ha,?_⟩,mk_act_read.mpr ⟨k,acts,?_,hka,?_⟩⟩
    · exact hi
    · exact hhon
    · rfl
    · exact hc

theorem secrecy_privkCard_verified : thy.AllTraces lemma_secrecy_privkCard := by
    intro len tr ht _
    obtain ⟨S,trl,ns,hr,he⟩ := (Theory.traces_iff_run _ _).mp ht
    have hl : len = trl.length := by simpa using congrArg List.length he
    subst len
    have htr : tr = Trace.ofLists trl := Vector.toList_inj.mp (he.trans (Trace.ofLists_toList _).symm)
    subst tr
    intro θ key i hsec
    let w : Valuation thy.sig := (θ.upd ⟨"privkCard",.msg⟩ key).upd ⟨"i",.temp⟩ i
    change (Formula.act (ckSecret (exMV "privkCard")) "i").sat thy.equations thy.sig (Trace.ofLists trl) w at hsec
    change (¬ ∃ j : Dom thy.sig .temp, (Formula.act (kFact (exMV "privkCard")) "j").sat thy.equations thy.sig (Trace.ofLists trl) (w.upd ⟨"j",.temp⟩ j)) ∨ (∃ A : Dom thy.sig .msg, ∃ k : Dom thy.sig .temp, (Formula.act (exHon (exMV "A")) "i").sat thy.equations thy.sig (Trace.ofLists trl) ((w.upd ⟨"A",.msg⟩ A).upd ⟨"k",.temp⟩ k) ∧ (Formula.act (mkComp (exMV "A")) "k").sat thy.equations thy.sig (Trace.ofLists trl) ((w.upd ⟨"A",.msg⟩ A).upd ⟨"k",.temp⟩ k))
    obtain ⟨idx,as,hi,ha,hs⟩ := mk_act_read.mp hsec
    change mkOccurs (ckSecret key.1) as at hs
    have ham := List.mem_of_getElem? ha
    obtain ⟨n,m,hmk,hsecret,hhon⟩ := ck_run_source hr ham hs
    by_cases hnc : mkNoComp (exFresh m) trl
    · left
      have ho : ckOrigin n (exFresh m) trl := ⟨as,ham,hsecret,hhon⟩
      have hcl := ((ck_run_invariant hr n m).2.2.2.2 hnc (Or.inr ho)).2
      rintro ⟨j,hj⟩
      obtain ⟨l,acts,_,hl,hok⟩ := mk_act_read.mp hj
      change mkOccurs (kFact key.1) acts at hok
      obtain ⟨g,hg,eg⟩ := hok
      obtain ⟨u,rfl,eu⟩ := mk_unary eg
      have hu := hcl acts (List.mem_of_getElem? hl) _ hg rfl u (by simp [exF])
      have hbad := (mk_safe_equiv (hmk.symm.trans eu)).mpr hu
      exact (mk_safe_const.mp hbad) rfl
    · right
      unfold mkNoComp at hnc
      push_neg at hnc
      obtain ⟨acts,hm,hc⟩ := hnc
      obtain ⟨k,hk,eqk⟩ := List.mem_iff_getElem.mp hm
      have hka : trl[k]? = some acts := (List.getElem?_eq_getElem hk).trans (congrArg some eqk)
      let A := exMsgDom (exFresh m) (by rfl) (by rfl)
      let tm := exTimeDom ((k : Rat) + 1)
      refine ⟨A,tm,mk_act_read.mpr ⟨idx,as,?_,ha,?_⟩,mk_act_read.mpr ⟨k,acts,?_,hka,?_⟩⟩
      · exact hi
      · exact hhon
      · rfl
      · exact hc

theorem secrecy_PAN_falsified : ¬ thy.AllTraces lemma_secrecy_PAN := by
    intro hall
    let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
    let p := exMsgDom exPan (by decide) (by decide)
    let θi := (θ.upd ⟨"PAN", .msg⟩ p).upd ⟨"i", .temp⟩ (exTimeDom 13)
    let θj := θi.upd ⟨"j", .temp⟩ (exTimeDom 77)
    have h := hall _ _ (Theory.traces_of_run pan_witness_run) pan_witness_admissible θ
    simp only [lemma_secrecy_PAN, Formula.sat] at h
    specialize h p (exTimeDom 13)
    have ha : panWitnessSat (exAtom "SecretPAN" [exMV "PAN"] "i") θi := by
      apply pan_witness_occurs 12 panWitnessSecret
      · change tp 13 = tp ((12 : Nat) + 1)
        simp; grind
      · decide
      · rfl
    rcases h ha with hn | ⟨a, k, _, hk⟩
    · apply hn
      refine ⟨exTimeDom 77, ?_⟩
      change panWitnessSat (.act (kFact (exMV "PAN")) "j") θj
      apply pan_witness_occurs 76 (kFact exPan)
      · change tp 77 = tp ((76 : Nat) + 1)
        simp; grind
      · decide
      · rfl
    · exact pan_witness_no_compromise hk

end LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low

#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.MSR_verified
#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.executable_verified
#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.offlineAuth_executable_verified
#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.wellformedness_test_verified
#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.issuer_accepts_falsified
#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.auth_to_terminal_minimal_falsified
#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.secrecy_MK_verified
#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.secrecy_privkCard_verified
#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.secrecy_PAN_falsified
