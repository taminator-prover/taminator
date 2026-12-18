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

theorem run_md_pub : ∀ {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run E sig R S tr ns → MD.pub ∈ R → ∀ c : String, Run E sig R (S ++ [kFact (.const (.pub c))]) (tr ++ [[]]) ns := by
    intro E sig R S tr ns h hr c
    apply Run.step_exact MD.pub (Subst.ofList [(⟨"x.0", .pub⟩, .const (.pub c))]) S h hr
    · apply Subst.valuation_ofList
      simp [Term.wellSorted]
    · simp [MD.pub, lfacts]
    · simp [MD.pub]
    · rfl
    · simp [MD.pub, Rule.subst, Fact.subst, kFact, MD.x,
        show (toString "x." ++ Nat.repr 0) = "x.0" by decide]
      symm
      rw [← Multiset.coe_add, Multiset.coe_singleton]

theorem coe_append_one : ∀ (S : List Fact) (f : Fact), ((S ++ [f] : List Fact) : Multiset Fact) = (S : Multiset Fact) + {f} := by
    intro S f
    rw [← Multiset.coe_add, Multiset.coe_singleton]

theorem run_md_fn0 : ∀ {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run E sig R S tr ns → MD.fn f ∈ R → f.arity = 0 → Run E sig R (S ++ [kFact (.app f [])]) (tr ++ [[]]) ns := by
    intro E sig R S tr ns h hr hf
    apply Run.step_exact (MD.fn f) (Subst.ofList []) S h hr (hc := by simp [MD.fn, kFact])
    · apply Subst.valuation_ofList
      simp
    · simp [MD.fn, MD.args, hf, lfacts]
    · simp [MD.fn, MD.args, hf]
    · rfl
    · simp [MD.fn, MD.args, hf, Rule.subst, Fact.subst, kFact]
      symm
      rw [← Multiset.coe_add, Multiset.coe_singleton]

theorem run_md_fn1 : ∀ {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run E sig R S tr ns → MD.fn f ∈ R → f.arity = 1 → ∀ t : Term, t.isGround = true → t.wellSorted sig → t.sort ≼ .msg → kFact t ∈ S → Run E sig R (S ++ [kFact (.app f [t])]) (tr ++ [[]]) ns := by
    classical
    intro E sig R S tr ns h hr hf t htg htw hts ht
    apply Run.step_exact (MD.fn f) (Subst.ofList [(⟨"x.0", .msg⟩, t)]) S h hr (hc := by simp [MD.fn, kFact])
    · apply Subst.valuation_ofList
      intro p hp
      simp only [List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl | hp
      · exact ⟨htg, htw, hts⟩
      · contradiction
    · simp [MD.fn, MD.args, hf, lfacts, kFact, Multiset.filter_singleton]
    · intro p hp hpp
      simp [MD.fn, MD.args, hf] at hp
      subst p
      simpa [Fact.subst, kFact, MD.x,
        show (toString "x." ++ Nat.repr 0) = "x.0" by decide] using ht
    · rfl
    · simp [MD.fn, MD.args, hf, Rule.subst, Fact.subst, kFact, MD.x,
        show (toString "x." ++ Nat.repr 0) = "x.0" by decide]
      symm
      rw [← Multiset.coe_add, Multiset.coe_singleton]

theorem run_md_inn : ∀ {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run E sig R S tr ns → MD.inn ∈ R → ∀ t : Term, t.isGround = true → t.wellSorted sig → t.sort ≼ .msg → kFact t ∈ S → Run E sig R (S ++ [⟨⟨"In", false, 1⟩, [t]⟩]) (tr ++ [[kFact t]]) ns := by
    classical
    intro E sig R S tr ns h hr t htg htw hts ht
    apply Run.step_exact MD.inn (Subst.ofList [(⟨"x.0", .msg⟩, t)]) S h hr
    · apply Subst.valuation_ofList
      intro p hp
      simp only [List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl | hp
      · exact ⟨htg, htw, hts⟩
      · contradiction
    · simp [MD.inn, lfacts, kFact, Multiset.filter_singleton]
    · intro p hp hpp
      simp [MD.inn] at hp
      subst p
      simpa [Fact.subst, kFact, MD.x,
        show (toString "x." ++ Nat.repr 0) = "x.0" by decide] using ht
    · simp [MD.inn, Rule.subst, Fact.subst, kFact, MD.x,
        show (toString "x." ++ Nat.repr 0) = "x.0" by decide]
    · simp [MD.inn, Rule.subst, Fact.subst, MD.x,
        show (toString "x." ++ Nat.repr 0) = "x.0" by decide]
      symm
      rw [← Multiset.coe_add, Multiset.coe_singleton]

def mdSubst1 (t : Term) : Subst := Subst.ofList [(⟨"x.0", .msg⟩, t)]
def mdSubst2 (a b : Term) : Subst := Subst.ofList [(⟨"x.0", .msg⟩, a), (⟨"x.1", .msg⟩, b)]
def mdInst1 (f : FunctionSymbol) (t u : Term) : Rule := ⟨"MD_" ++ f.name, {kFact t}, 0, {kFact u}⟩
def mdInst2 (f : FunctionSymbol) (a b u : Term) : Rule := ⟨"MD_" ++ f.name, {kFact a, kFact b}, 0, {kFact u}⟩
def outFact (t : Term) : Fact := ⟨⟨"Out", false, 1⟩, [t]⟩
def inFact (t : Term) : Fact := ⟨⟨"In", false, 1⟩, [t]⟩

theorem run_md_fn2 : ∀ {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run E sig R S tr ns → MD.fn f ∈ R → f.arity = 2 → ∀ a b : Term, a.isGround = true → b.isGround = true → a.wellSorted sig → b.wellSorted sig → a.sort ≼ .msg → b.sort ≼ .msg → kFact a ∈ S → kFact b ∈ S → Run E sig R (S ++ [kFact (.app f [a,b])]) (tr ++ [[]]) ns := by
    classical
    intro E sig R S tr ns h hr hf a b hag hbg haw hbw has hbs ha hb
    have hargs : MD.args 2 = [MD.x 0, MD.x 1] := by decide
    apply Run.step_exact (MD.fn f) (mdSubst2 a b) S h hr (hc := by simp [MD.fn, kFact])
    · apply Subst.valuation_ofList
      intro p hp
      simp only [mdSubst2, List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨hag, haw, has⟩
      · exact ⟨hbg, hbw, hbs⟩
      · contradiction
    · simp [MD.fn, hf, hargs, lfacts, kFact, Multiset.filter_singleton]
    · intro p hp hpp
      simp [MD.fn, hf, hargs] at hp
      rcases hp with rfl | rfl
      · simpa [Fact.subst, kFact, mdSubst2, MD.x,
          show (toString "x." ++ Nat.repr 0) = "x.0" by decide] using ha
      · simpa [Fact.subst, kFact, mdSubst2, MD.x,
          show (toString "x." ++ Nat.repr 0) = "x.0" by decide,
          show (toString "x." ++ Nat.repr 1) = "x.1" by decide] using hb
    · rfl
    · simp [MD.fn, hf, hargs, Rule.subst, Fact.subst, kFact, mdSubst2, MD.x,
        show (toString "x." ++ Nat.repr 0) = "x.0" by decide,
        show (toString "x." ++ Nat.repr 1) = "x.1" by decide]
      symm
      rw [← Multiset.coe_add, Multiset.coe_singleton]

theorem run_md_fn1_mod : ∀ {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run E sig R S tr ns → MD.fn f ∈ R → f.arity = 1 → ∀ t u : Term, t.isGround = true → u.isGround = true → t.wellSorted sig → u.wellSorted sig → t.sort ≼ .msg → u.sort ≼ .msg → kFact t ∈ S → EqE E sig (.app f [t]) u → Run E sig R (S ++ [kFact u]) (tr ++ [[]]) ns := by
    classical
    intro E sig R S tr ns h hr hf t u htg hug htw huw hts hus ht heq
    have hstd : (MD.fn f).subst (mdSubst1 t) = mdInst1 f t (.app f [t]) := by
      simp [MD.fn, MD.args, hf, Rule.subst, Fact.subst, kFact, mdInst1, mdSubst1, MD.x,
        show (toString "x." ++ Nat.repr 0) = "x.0" by decide]
    apply Run.step_modE (MD.fn f) (mdSubst1 t) (mdInst1 f t u) S h hr
      (hc := by simp [mdInst1, kFact])
      (hρ := by simp [Rule.isGround, FactMultiset.isGround, Fact.isGround, mdInst1, kFact, htg, hug])
    · apply Subst.valuation_ofList
      intro p hp
      simp only [mdSubst1, List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl | hp
      · exact ⟨htg, htw, hts⟩
      · contradiction
    · rw [hstd]
      refine ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, ?_⟩
      apply FactMultiset.EqE.of_forall2
      apply List.Forall₂.cons
      · refine ⟨rfl, List.Forall₂.cons heq.symm List.Forall₂.nil⟩
      · exact List.Forall₂.nil
    · simp [mdInst1, lfacts, kFact, Multiset.filter_singleton]
    · intro p hp hpp
      simp [mdInst1] at hp
      subst p
      exact ht
    · rfl
    · simp [mdInst1]
      symm
      rw [← Multiset.coe_add, Multiset.coe_singleton]

theorem erase_state : ∀ (S : List Fact) (f : Fact), f ∈ S → (S : Multiset Fact) = {f} + ↑(S.erase f) := by
    intro S f hf
    induction S with
    | nil => simp at hf
    | cons a S ih =>
      by_cases h : a = f
      · subst a
        simp
      · have hfS : f ∈ S := by
          simp only [List.mem_cons] at hf
          rcases hf with rfl | hf
          · contradiction
          · exact hf
        have hi := ih hfS
        have hab : (a == f) = false := by simpa using h
        simp only [List.erase, hab]
        change a ::ₘ (S : Multiset Fact) = {f} + (a ::ₘ ↑(S.erase f))
        rw [hi]
        simp only [← Multiset.singleton_add]
        rw [← Multiset.add_assoc, ← Multiset.add_assoc, Multiset.add_comm {a} {f}]

theorem run_md_fn2_mod : ∀ {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run E sig R S tr ns → MD.fn f ∈ R → f.arity = 2 → ∀ a b u : Term, a.isGround = true → b.isGround = true → u.isGround = true → a.wellSorted sig → b.wellSorted sig → u.wellSorted sig → a.sort ≼ .msg → b.sort ≼ .msg → u.sort ≼ .msg → kFact a ∈ S → kFact b ∈ S → EqE E sig (.app f [a,b]) u → Run E sig R (S ++ [kFact u]) (tr ++ [[]]) ns := by
    classical
    intro E sig R S tr ns h hr hf a b u hag hbg hug haw hbw huw has hbs hus ha hb heq
    have hargs : MD.args 2 = [MD.x 0, MD.x 1] := by decide
    have hstd : (MD.fn f).subst (mdSubst2 a b) = mdInst2 f a b (.app f [a,b]) := by
      simp [MD.fn, hf, hargs, Rule.subst, Fact.subst, kFact, mdInst2, mdSubst2, MD.x,
        show (toString "x." ++ Nat.repr 0) = "x.0" by decide,
        show (toString "x." ++ Nat.repr 1) = "x.1" by decide]
      change (kFact a ::ₘ kFact b ::ₘ 0) = kFact a ::ₘ {kFact b}
      rfl
    apply Run.step_modE (MD.fn f) (mdSubst2 a b) (mdInst2 f a b u) S h hr
      (hc := by simp [mdInst2, kFact])
      (hρ := by simp [Rule.isGround, FactMultiset.isGround, Fact.isGround, mdInst2, kFact, hag, hbg, hug])
    · apply Subst.valuation_ofList
      intro p hp
      simp only [mdSubst2, List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl | rfl | hp
      · exact ⟨hag, haw, has⟩
      · exact ⟨hbg, hbw, hbs⟩
      · contradiction
    · rw [hstd]
      refine ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, ?_⟩
      apply FactMultiset.EqE.of_forall2
      apply List.Forall₂.cons
      · refine ⟨rfl, List.Forall₂.cons heq.symm List.Forall₂.nil⟩
      · exact List.Forall₂.nil
    · simp [mdInst2, lfacts, kFact, Multiset.filter_singleton]
    · intro p hp hpp
      simp [mdInst2] at hp
      rcases hp with rfl | rfl
      · exact ha
      · exact hb
    · rfl
    · simp [mdInst2]
      symm
      rw [← Multiset.coe_add, Multiset.coe_singleton]

inductive Build where
  | known (t : Term)
  | pub (c : String)
  | fn0 (f : FunctionSymbol)
  | fn1 (f : FunctionSymbol) (a : Build)
  | fn2 (f : FunctionSymbol) (a b : Build)

def Build.eval : Build → Term
  | .known t => t
  | .pub c => .const (.pub c)
  | .fn0 f => .app f []
  | .fn1 f a => .app f [a.eval]
  | .fn2 f a b => .app f [a.eval, b.eval]

def Build.deriv : Build → List Fact
  | .known _ => []
  | .pub c => [kFact (.const (.pub c))]
  | .fn0 f => [kFact (.app f [])]
  | .fn1 f a => a.deriv ++ [kFact (.app f [a.eval])]
  | .fn2 f a b => a.deriv ++ b.deriv ++ [kFact (.app f [a.eval, b.eval])]

def Build.Good (sig : TermSignature) (S : List Fact) : Build → Prop
  | .known t => kFact t ∈ S ∧ t.isGround = true ∧ t.wellSorted sig ∧ t.sort ≼ .msg
  | .pub _ => True
  | .fn0 f => f ∈ sig.symbols ∧ f.arity = 0
  | .fn1 f a => a.Good sig S ∧ f ∈ sig.symbols ∧ f.arity = 1
  | .fn2 f a b => a.Good sig S ∧ b.Good sig S ∧ f ∈ sig.symbols ∧ f.arity = 2

theorem build_good_mono : ∀ {sig : TermSignature} {S T : List Fact} (d : Build), d.Good sig S → d.Good sig (S ++ T) := by
    intro sig S T d hg
    induction d with
    | known t =>
        simp only [Build.Good] at hg ⊢
        exact ⟨List.mem_append_left T hg.1, hg.2⟩
    | pub c => trivial
    | fn0 f => exact hg
    | fn1 f a ih =>
        simp only [Build.Good] at hg ⊢
        exact ⟨ih hg.1, hg.2⟩
    | fn2 f a b iha ihb =>
        simp only [Build.Good] at hg ⊢
        exact ⟨iha hg.1, ihb hg.2.1, hg.2.2⟩

theorem build_good_eval : ∀ {sig : TermSignature} {S : List Fact} (d : Build), d.Good sig S → d.eval.isGround = true ∧ d.eval.wellSorted sig ∧ d.eval.sort ≼ .msg := by
    intro sig S d hg
    induction d with
    | known t => exact hg.2
    | pub c => simp [Build.eval]
    | fn0 f =>
        simp only [Build.Good] at hg
        simp [Build.eval, Term.wellSorted, hg.1, hg.2]
    | fn1 f a ih =>
        simp only [Build.Good] at hg
        have ha := ih hg.1
        simp [Build.eval, Term.wellSorted, hg.2.1, hg.2.2, ha.1, ha.2.1, ha.2.2]
    | fn2 f a b iha ihb =>
        simp only [Build.Good] at hg
        have ha := iha hg.1
        have hb := ihb hg.2.1
        simp [Build.eval, Term.wellSorted, hg.2.2.1, hg.2.2.2, ha.1, ha.2.1, ha.2.2,
          hb.1, hb.2.1, hb.2.2]

theorem run_build : ∀ {E : Set Equation} {sig : TermSignature} {R : Set Rule} (d : Build) {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run E sig R S tr ns → MD.pub ∈ R → (∀ f ∈ sig.symbols, MD.fn f ∈ R) → d.Good sig S → Run E sig R (S ++ d.deriv) (tr ++ List.replicate d.deriv.length []) ns ∧ kFact d.eval ∈ S ++ d.deriv := by
    intro E sig R d
    induction d with
    | known t =>
        intro S tr ns h hp hf hg
        simpa [Build.deriv, Build.eval] using And.intro h hg.1
    | pub c =>
        intro S tr ns h hp hf hg
        have r := run_md_pub h hp c
        constructor
        · simpa [Build.deriv, Build.eval] using r
        · simp [Build.deriv, Build.eval]
    | fn0 f =>
        intro S tr ns h hp hf hg
        simp only [Build.Good] at hg
        have r := run_md_fn0 h (hf f hg.1) hg.2
        constructor
        · simpa [Build.deriv, Build.eval] using r
        · simp [Build.deriv, Build.eval]
    | fn1 f a ih =>
        intro S tr ns h hp hf hg
        simp only [Build.Good] at hg
        have ha := build_good_eval a hg.1
        have ra := ih h hp hf hg.1
        have r := run_md_fn1 ra.1 (hf f hg.2.1) hg.2.2 a.eval ha.1 ha.2.1 ha.2.2 ra.2
        constructor
        · simpa [Build.deriv, Build.eval, List.append_assoc, List.replicate_add] using r
        · simp [Build.deriv, Build.eval]
    | fn2 f a b iha ihb =>
        intro S tr ns h hp hf hg
        simp only [Build.Good] at hg
        have ha := build_good_eval a hg.1
        have hb := build_good_eval b hg.2.1
        have ra := iha h hp hf hg.1
        have rb := ihb ra.1 hp hf (build_good_mono b hg.2.1)
        have r := run_md_fn2 rb.1 (hf f hg.2.2.1) hg.2.2.2 a.eval b.eval
          ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2 (List.mem_append.2 (.inl ra.2)) rb.2
        constructor
        · simpa only [Build.deriv, Build.eval, List.append_assoc, List.replicate_add,
            List.length_append, List.length_cons, List.length_nil, List.replicate_one,
            List.replicate_zero, List.nil_append] using r
        · simp [Build.deriv, Build.eval]

theorem run_md_out : ∀ {E : Set Equation} {sig : TermSignature} {R : Set Rule} {S : List Fact} {tr : List (List Fact)} {ns : List Term}, Run E sig R S tr ns → MD.out ∈ R → ∀ t : Term, t.isGround = true → t.wellSorted sig → t.sort ≼ .msg → outFact t ∈ S → Run E sig R (S.erase (outFact t) ++ [kFact t]) (tr ++ [[]]) ns := by
    classical
    intro E sig R S tr ns h hr t htg htw hts ht
    apply Run.step_exact MD.out (mdSubst1 t) (S.erase (outFact t)) h hr
    · apply Subst.valuation_ofList
      intro p hp
      simp only [mdSubst1, List.mem_cons, List.mem_singleton] at hp
      rcases hp with rfl | hp
      · exact ⟨htg, htw, hts⟩
      · contradiction
    · have hs := erase_state S (outFact t) ht
      simpa [MD.out, lfacts, outFact, Fact.subst, mdSubst1, MD.x,
        Multiset.filter_singleton, show (toString "x." ++ Nat.repr 0) = "x.0" by decide] using hs
    · simp [MD.out]
    · rfl
    · simp [MD.out, Rule.subst, Fact.subst, kFact, mdSubst1, MD.x,
        show (toString "x." ++ Nat.repr 0) = "x.0" by decide]
      symm
      rw [← Multiset.coe_add, Multiset.coe_singleton]

def pubT (c : String) : Term := .const (.pub c)
def frT (c : String) : Term := .const (.fresh c)
def fn0T (f : FunctionSymbol) : Term := .app f []
def fn1T (f : FunctionSymbol) (a : Term) : Term := .app f [a]
def fn2T (f : FunctionSymbol) (a b : Term) : Term := .app f [a, b]
def pairT (a b : Term) : Term := fn2T ⟨"pair", 2⟩ a b
def expT (a b : Term) : Term := fn2T ⟨"exp", 2⟩ a b
def sencT (a b : Term) : Term := fn2T ⟨"senc", 2⟩ a b
def macT (a b : Term) : Term := fn2T ⟨"MAC", 2⟩ a b
def hT (a : Term) : Term := fn1T ⟨"h", 1⟩ a
def kdfcT (a : Term) : Term := fn1T ⟨"KDF_SKc", 1⟩ a
def kdfiT (a : Term) : Term := fn1T ⟨"KDF_SKi", 1⟩ a
def gT : Term := fn0T ⟨"g", 0⟩
def bp (a b : Build) : Build := Build.fn2 ⟨"pair", 2⟩ a b
def bexp (a b : Build) : Build := Build.fn2 ⟨"exp", 2⟩ a b
def bsenc (a b : Build) : Build := Build.fn2 ⟨"senc", 2⟩ a b
def bmac (a b : Build) : Build := Build.fn2 ⟨"MAC", 2⟩ a b
def bh (a : Build) : Build := Build.fn1 ⟨"h", 1⟩ a
def bkdfc (a : Build) : Build := Build.fn1 ⟨"KDF_SKc", 1⟩ a
def bkdfi (a : Build) : Build := Build.fn1 ⟨"KDF_SKi", 1⟩ a
def bg : Build := Build.fn0 ⟨"g", 0⟩
def eqSubst2 (a b : Term) : Subst := Subst.ofList [(⟨"x.1", .msg⟩, a), (⟨"x.2", .msg⟩, b)]

theorem eqSubst2_wellSorted : ∀ {sig : TermSignature} (a b : Term), a.wellSorted sig → b.wellSorted sig → a.sort ≼ .msg → b.sort ≼ .msg → (eqSubst2 a b).wellSorted sig := by
    intro sig a b haw hbw has hbs
    apply Subst.wellSorted_ofList
    intro p hp
    simp only [eqSubst2, List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl | hp
    · exact ⟨haw, has⟩
    · exact ⟨hbw, hbs⟩
    · contradiction

theorem thy_eqe_fst : ∀ (a b : Term), a.wellSorted thy.sig → b.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → EqE thy.equations thy.sig (fn1T ⟨"fst", 1⟩ (pairT a b)) a := by
    intro a b haw hbw has hbs
    have h := EqE.ax (E := thy.equations) (sig := thy.sig)
      ⟨fn1T ⟨"fst", 1⟩ (pairT (.var ⟨"x.1", .msg⟩) (.var ⟨"x.2", .msg⟩)), .var ⟨"x.1", .msg⟩⟩ (eqSubst2 a b)
      (by simp [thy, fn1T, fn2T, pairT]) (by simp [Equation.wellSorted, thy, Term.wellSorted, Term.sort, pairT, fn1T, fn2T])
      (eqSubst2_wellSorted a b haw hbw has hbs)
    simpa [eqSubst2, pairT, fn1T, fn2T] using h

theorem thy_eqe_snd : ∀ (a b : Term), a.wellSorted thy.sig → b.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → EqE thy.equations thy.sig (fn1T ⟨"snd", 1⟩ (pairT a b)) b := by
    intro a b haw hbw has hbs
    have h := EqE.ax (E := thy.equations) (sig := thy.sig)
      ⟨fn1T ⟨"snd", 1⟩ (pairT (.var ⟨"x.1", .msg⟩) (.var ⟨"x.2", .msg⟩)), .var ⟨"x.2", .msg⟩⟩ (eqSubst2 a b)
      (by simp [thy, fn1T, fn2T, pairT]) (by simp [Equation.wellSorted, thy, Term.wellSorted, Term.sort, pairT, fn1T, fn2T])
      (eqSubst2_wellSorted a b haw hbw has hbs)
    simpa [eqSubst2, pairT, fn1T, fn2T] using h

theorem thy_eqe_sdec : ∀ (a b : Term), a.wellSorted thy.sig → b.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → EqE thy.equations thy.sig (fn2T ⟨"sdec", 2⟩ (sencT a b) b) a := by
    intro a b haw hbw has hbs
    have h := EqE.ax (E := thy.equations) (sig := thy.sig)
      ⟨fn2T ⟨"sdec", 2⟩ (sencT (.var ⟨"x.1", .msg⟩) (.var ⟨"x.2", .msg⟩)) (.var ⟨"x.2", .msg⟩), .var ⟨"x.1", .msg⟩⟩ (eqSubst2 a b)
      (by simp [thy, fn2T, sencT]) (by simp [Equation.wellSorted, thy, Term.wellSorted, Term.sort, sencT, fn2T])
      (eqSubst2_wellSorted a b haw hbw has hbs)
    simpa [eqSubst2, sencT, fn2T] using h

def signT (a b : Term) : Term := fn2T ⟨"sign", 2⟩ a b
def pkT (a : Term) : Term := fn1T ⟨"pk", 1⟩ a
def fT (a b : Term) : Term := fn2T ⟨"f", 2⟩ a b
def caT : Term := pubT "CA"
def issuerT : Term := pubT "Issuer"
def terminalT : Term := pubT "Terminal"
def amountT : Term := pubT "amount"
def aipT : Term := pairT (pubT "NoLocalAuth") (pubT "NoCopyIAD")
def privCAT : Term := frT "privCA"
def privIssuerT : Term := frT "privIssuer"
def pubkCAT : Term := pkT privCAT
def pubkIssuerT : Term := pkT privIssuerT
def certCAData : Term := pairT (pubT "01") (pairT caT (pairT pubkCAT caT))
def certCAT : Term := pairT certCAData (signT certCAData privCAT)
def certIssuerData : Term := pairT (pubT "02") (pairT issuerT (pairT pubkIssuerT caT))
def certIssuerT : Term := pairT certIssuerData (signT certIssuerData privCAT)
def panT : Term := frT "PAN"
def expDateT : Term := frT "expDate"
def mkT : Term := frT "MK"
def dcT : Term := frT "dC"
def rcT : Term := frT "rC"
def atcFreshT : Term := frT "ATC"
def qcT : Term := expT (expT gT rcT) dcT
def skcC : Term := kdfcT qcT
def skiC : Term := kdfiT qcT
def hashT : Term := hT (pairT panT (pairT expDateT aipT))
def certCardData : Term := pairT (pubT "14") (pairT hashT qcT)
def certCardT : Term := pairT certCardData (signT certCardData privIssuerT)
def prT : Term := pairT panT (pairT expDateT certCardT)
def urT : Term := pairT caT certIssuerT
def cardGpoT : Term := pairT aipT (pairT (pubT "AFL") (pairT qcT (sencT (pairT (pubT "CMC") rcT) skcC)))
def drreCT : Term := frT "DRRE_C"
def cardRecordsT : Term := pairT (sencT prT skcC) urT
def dtT : Term := frT "dT"
def qtT : Term := expT gT dtT
def skcT : Term := kdfcT qtT
def skiT : Term := kdfiT qtT
def gpoT : Term := pairT (pubT "GET_PROCESSING_OPTIONS") qtT
def rtT : Term := pubT "rT"
def gpoRespT : Term := pairT aipT (pairT (pubT "AFL") (pairT gT (sencT (pairT (pubT "CMC") rtT) skcT)))
def unT : Term := frT "UN"
def drreT : Term := pubT "DRRE"
def recordsT : Term := pairT (sencT prT skcT) urT
def xT : Term := pairT amountT (pairT (pubT "Switzerland") (pairT (pubT "TVR") (pairT (pubT "CHF") (pairT (pubT "YYMMDD") (pairT (pubT "Purchase") (pairT unT (pairT (pubT "NoCVM") (pubT "NoCVM"))))))))
def generateACT : Term := pairT (pubT "GENERATE_AC") (pairT (pubT "TC") xT)
def badACT : Term := pubT "BadAC"
def atcT : Term := pubT "ATC_T"
def iadT : Term := pubT "IAD_T"
def acCoreT : Term := pairT xT (pairT unT (pairT drreT (pairT (pubT "TC") (pairT atcT (pairT (pubT "NoCVM") (pairT iadT hashT))))))
def innerMACT : Term := macT skiT (pairT (pubT "0000") acCoreT)
def outerMACT : Term := macT skiT (pairT (pubT "0000") (pairT badACT innerMACT))
def acMsgT : Term := pairT (pubT "TC") (pairT atcT (pairT (pubT "NoCVM") (pairT badACT (pairT iadT outerMACT))))
def transactionT : Term := pairT panT (pairT aipT (pairT (pubT "NoCVM") (pairT xT (pairT atcT (pairT badACT (pairT iadT (pubT "C8")))))))
def channelT : Term := frT "channel"
def correctMACT : Term := macT (fT mkT atcT) (pairT xT (pairT aipT (pairT atcT (pubT "0000"))))
def bAIP : Build := bp (Build.pub "NoLocalAuth") (Build.pub "NoCopyIAD")
def bCardGpoIn : Build := bp (Build.pub "GET_PROCESSING_OPTIONS") bg
def bCardRrpIn : Build := bp (Build.pub "EXCHANGE_RELAY_RESISTANCE_DATA") (Build.pub "TRRE")
def bReadRecordIn : Build := bp (Build.pub "READ_RECORD") (Build.pub "AFL")
def bSkcC : Build := bkdfc (Build.known qcT)
def bSkcT : Build := bkdfc (Build.known qtT)
def bSkiT : Build := bkdfi (Build.known qtT)
def bGpoResp : Build := bp bAIP (bp (Build.pub "AFL") (bp bg (bsenc (bp (Build.pub "CMC") (Build.pub "rT")) (Build.known skcT))))
def bDrreIn : Build := bp (Build.pub "DRRE") (Build.pub "Timing_Data")
def bRecords : Build := bp (bsenc (Build.known prT) (Build.known skcT)) (Build.known urT)
def bGenerateAcIn : Build := bp (Build.pub "TC") (Build.pub "NoCVM")
def bAcCore : Build := bp (Build.known xT) (bp (Build.known unT) (bp (Build.pub "DRRE") (bp (Build.pub "TC") (bp (Build.pub "ATC_T") (bp (Build.pub "NoCVM") (bp (Build.pub "IAD_T") (Build.known hashT)))))))
def bInnerMAC : Build := bmac (Build.known skiT) (bp (Build.pub "0000") bAcCore)
def bOuterMAC : Build := bmac (Build.known skiT) (bp (Build.pub "0000") (bp (Build.pub "BadAC") bInnerMAC))
def bAcMsg : Build := bp (Build.pub "TC") (bp (Build.pub "ATC_T") (bp (Build.pub "NoCVM") (bp (Build.pub "BadAC") (bp (Build.pub "IAD_T") bOuterMAC))))

def substCA : Subst := Subst.ofList [(⟨"CA", .pub⟩, caT), (⟨"privkCA", .fresh⟩, privCAT)]
def ltkCAFact : Fact := ⟨⟨"LtkCA", true, 2⟩, [caT, privCAT]⟩
def certCAFact : Fact := ⟨⟨"CertCA", true, 2⟩, [caT, certCAT]⟩
def sCA : List Fact := [ltkCAFact, certCAFact, outFact pubkCAT]

theorem run_stage_ca : ∃ tr : List (List Fact), Run thy.equations thy.sig thy.protocol sCA tr [privCAT] := by
    have r0 : Run thy.equations thy.sig thy.protocol [] [] [] := Run.nil
    have r1 := r0.freshValue "privCA" (by simp)
    have r2 : Run thy.equations thy.sig thy.protocol sCA
        ([[]] ++ [[⟨⟨"Wellformedness", false, 0⟩, []⟩, ⟨⟨"Once", false, 1⟩, [caT]⟩, ⟨⟨"Role", false, 2⟩, [caT, pubT "CA"]⟩]]) [privCAT] := by
      apply Run.step_exact rule_Create_CA substCA [] r1 (Theory.mem_allRules_of_mem (by simp [thy]))
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substCA, caT, privCAT, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

def substIssuer : Subst := Subst.ofList [(⟨"Issuer", .pub⟩, issuerT), (⟨"privkIssuer", .fresh⟩, privIssuerT), (⟨"CA", .pub⟩, caT), (⟨"privkCA", .fresh⟩, privCAT)]
def ltkIssuerFact : Fact := ⟨⟨"LtkIssuer", true, 2⟩, [issuerT, privIssuerT]⟩
def certIssuerFact : Fact := ⟨⟨"CertIssuer", true, 2⟩, [issuerT, certIssuerT]⟩
def issuingCAFact : Fact := ⟨⟨"IssuingCA", true, 2⟩, [issuerT, caT]⟩
def sIssuer : List Fact := sCA ++ [ltkIssuerFact, certIssuerFact, issuingCAFact, outFact pubkIssuerT]
def nsIssuer : List Term := [privIssuerT, privCAT]
def substCard : Subst := Subst.ofList [(⟨"PAN", .fresh⟩, panT), (⟨"expDate", .fresh⟩, expDateT), (⟨"MK", .fresh⟩, mkT), (⟨"Issuer", .pub⟩, issuerT), (⟨"privkIssuer", .fresh⟩, privIssuerT), (⟨"certIssuer", .msg⟩, certIssuerT), (⟨"CA", .pub⟩, caT), (⟨"Data1", .msg⟩, pubT "NoLocalAuth"), (⟨"Data2", .msg⟩, pubT "NoCopyIAD")]
def aipFact : Fact := ⟨⟨"AIP", true, 2⟩, [panT, aipT]⟩
def aidFact : Fact := ⟨⟨"AID", true, 2⟩, [panT, pubT "C8"]⟩
def shkFact : Fact := ⟨⟨"Shk", true, 2⟩, [panT, mkT]⟩
def issuingIssuerFact : Fact := ⟨⟨"IssuingIssuer", true, 2⟩, [panT, issuerT]⟩
def setRecordsFact : Fact := ⟨⟨"Set_Records_C8", false, 4⟩, [panT, expDateT, caT, certIssuerT]⟩
def setPINFact : Fact := ⟨⟨"Set_PIN", false, 4⟩, [panT, pubT "OnlinePIN", caT, issuerT]⟩
def sCard : List Fact := (sIssuer ++ bAIP.deriv) ++ [aipFact, aidFact, shkFact, issuingIssuerFact, setRecordsFact, setPINFact]
def nsCardCreate : List Term := [mkT, expDateT, panT] ++ nsIssuer
def substRecords : Subst := Subst.ofList [(⟨"PAN", .fresh⟩, panT), (⟨"expDate", .fresh⟩, expDateT), (⟨"CA", .pub⟩, caT), (⟨"certIssuer", .msg⟩, certIssuerT), (⟨"AIP", .msg⟩, aipT), (⟨"Issuer", .pub⟩, issuerT), (⟨"privkIssuer", .fresh⟩, privIssuerT), (⟨"dC", .fresh⟩, dcT)]
def eccCardFact : Fact := ⟨⟨"ECCPrivKeyCard", true, 2⟩, [panT, dcT]⟩
def protectedFact : Fact := ⟨⟨"Protected_Records", true, 2⟩, [panT, prT]⟩
def unprotectedFact : Fact := ⟨⟨"Unprotected_Records", true, 2⟩, [panT, urT]⟩
def sdaFact : Fact := ⟨⟨"SDA_Hash", true, 2⟩, [panT, hashT]⟩
def sRecords : List Fact := sCard.erase setRecordsFact ++ [outFact (expT gT dcT), eccCardFact, protectedFact, unprotectedFact, sdaFact]
def nsRecords : List Term := dcT :: nsCardCreate
def substATC : Subst := Subst.ofList [(⟨"ATC", .fresh⟩, atcFreshT)]
def atcFact : Fact := ⟨⟨"ATC", true, 1⟩, [atcFreshT]⟩
def sATC : List Fact := sRecords ++ [atcFact, outFact atcFreshT]
def nsATC : List Term := atcFreshT :: nsRecords
def substCardGPO : Subst := Subst.ofList [(⟨"QT", .msg⟩, gT), (⟨"PAN", .fresh⟩, panT), (⟨"AIP", .msg⟩, aipT), (⟨"ATC", .msg⟩, atcFreshT), (⟨"r", .fresh⟩, rcT), (⟨"dC", .msg⟩, dcT)]
def cardGpoStateFact : Fact := ⟨⟨"Card_Responded_To_GPO_C8", false, 4⟩, [panT, atcFreshT, skcC, skiC]⟩
def sCardGpo : List Fact := (sATC ++ bCardGpoIn.deriv) ++ [outFact cardGpoT, cardGpoStateFact]
def nsCardGpo : List Term := rcT :: nsATC
def substCardRRP : Subst := Subst.ofList [(⟨"PAN", .fresh⟩, panT), (⟨"ATC", .msg⟩, atcFreshT), (⟨"SKc", .msg⟩, skcC), (⟨"SKi", .msg⟩, skiC), (⟨"TRRE", .msg⟩, pubT "TRRE"), (⟨"DRRE", .fresh⟩, drreCT)]
def cardErrdStateFact : Fact := ⟨⟨"Card_Responded_To_ERRD_C8", false, 6⟩, [panT, atcFreshT, skcC, skiC, pubT "TRRE", drreCT]⟩
def sCardRrp : List Fact := (sCardGpo ++ bCardRrpIn.deriv).erase cardGpoStateFact ++ [cardErrdStateFact, outFact (pairT drreCT (pubT "Timing_Data"))]
def nsCardRrp : List Term := drreCT :: nsCardGpo
def substCardRead : Subst := Subst.ofList [(⟨"PAN", .fresh⟩, panT), (⟨"ATC", .msg⟩, atcFreshT), (⟨"SKc", .msg⟩, skcC), (⟨"SKi", .msg⟩, skiC), (⟨"TRRE", .msg⟩, pubT "TRRE"), (⟨"DRRE", .msg⟩, drreCT), (⟨"AIP", .msg⟩, aipT), (⟨"protectedRecords", .msg⟩, prT), (⟨"unprotectedRecords", .msg⟩, urT)]
def cardReadyFact : Fact := ⟨⟨"Card_Ready_For_Cryptogram_C8", false, 6⟩, [panT, atcFreshT, skcC, skiC, pubT "TRRE", drreCT]⟩
def sCardReady : List Fact := (sCardRrp ++ bReadRecordIn.deriv).erase cardErrdStateFact ++ [outFact cardRecordsT, cardReadyFact]

theorem run_stage_issuer : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCA tr [privCAT] → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sIssuer tr' nsIssuer := by
    intro tr h
    have r1 := h.freshValue "privIssuer" (by simp [privIssuerT, privCAT, frT])
    have r2 := by
      apply Run.step_exact rule_Create_Issuer substIssuer sCA r1 (Theory.mem_allRules_of_mem (by simp [thy]))
        (S' := sIssuer) (acts := [⟨⟨"Once", false, 1⟩, [issuerT]⟩, ⟨⟨"Role", false, 2⟩, [issuerT, pubT "Issuer"]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substIssuer, issuerT, privIssuerT, caT, privCAT, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

theorem run_stage_card_create : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sIssuer tr nsIssuer → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sCard tr' nsCardCreate := by
    intro tr h
    have hg : bAIP.Good thy.sig sIssuer := by simp [Build.Good, bAIP, bp, thy]
    have rb := run_build bAIP h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bAIP hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bAIP.eval he.1 he.2.1 he.2.2 rb.2
    have rp := ri.freshValue "PAN" (by simp [nsIssuer, panT, privIssuerT, privCAT, frT])
    have re := rp.freshValue "expDate" (by simp [nsIssuer, panT, expDateT, privIssuerT, privCAT, frT])
    have rm := re.freshValue "MK" (by simp [nsIssuer, panT, expDateT, mkT, privIssuerT, privCAT, frT])
    have r2 := by
      apply Run.step_exact rule_Create_Card_C8 substCard (sIssuer ++ bAIP.deriv) rm
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCard)
        (acts := [⟨⟨"Role", false, 2⟩, [panT, pubT "Card"]⟩, ⟨⟨"SecretPAN", false, 1⟩, [panT]⟩,
          ⟨⟨"SecretMK", false, 1⟩, [mkT]⟩, ⟨⟨"Honest", false, 1⟩, [caT]⟩,
          ⟨⟨"Honest", false, 1⟩, [issuerT]⟩, ⟨⟨"Honest", false, 1⟩, [panT]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substCard, panT, expDateT, mkT, issuerT, privIssuerT,
          certIssuerT, certIssuerData, pubkIssuerT, caT, privCAT, pubT, frT, pairT, fn2T, signT, pkT, fn1T]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

def certCardDataC : Term := pairT (pubT "14") (pairT hashT (expT gT dcT))
def certCardTC : Term := pairT certCardDataC (signT certCardDataC privIssuerT)
def prTC : Term := pairT panT (pairT expDateT certCardTC)
def cardRecordsTC : Term := pairT (sencT prTC skcC) urT
def recordsTC : Term := pairT (sencT prTC skcT) urT
def protectedFactC : Fact := ⟨⟨"Protected_Records", true, 2⟩, [panT, prTC]⟩
def sRecordsC : List Fact := sCard.erase setRecordsFact ++ [outFact (expT gT dcT), eccCardFact, protectedFactC, unprotectedFact, sdaFact]
def sATCC : List Fact := sRecordsC ++ [atcFact, outFact atcFreshT]
def sCardGpoC : List Fact := (sATCC ++ bCardGpoIn.deriv) ++ [outFact cardGpoT, cardGpoStateFact]
def sCardRrpC : List Fact := (sCardGpoC ++ bCardRrpIn.deriv).erase cardGpoStateFact ++ [cardErrdStateFact, outFact (pairT drreCT (pubT "Timing_Data"))]
def substCardReadC : Subst := Subst.ofList [(⟨"PAN", .fresh⟩, panT), (⟨"ATC", .msg⟩, atcFreshT), (⟨"SKc", .msg⟩, skcC), (⟨"SKi", .msg⟩, skiC), (⟨"TRRE", .msg⟩, pubT "TRRE"), (⟨"DRRE", .msg⟩, drreCT), (⟨"AIP", .msg⟩, aipT), (⟨"protectedRecords", .msg⟩, prTC), (⟨"unprotectedRecords", .msg⟩, urT)]
def sCardReadyC : List Fact := (sCardRrpC ++ bReadRecordIn.deriv).erase cardErrdStateFact ++ [outFact cardRecordsTC, cardReadyFact]
def bRecordsC : Build := bp (bsenc (Build.known prTC) (Build.known skcT)) (Build.known urT)

theorem run_stage_atc : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sRecordsC tr nsRecords → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sATCC tr' nsATC := by
    intro tr h
    have ra := h.freshValue "ATC" (by decide)
    have r2 := by
      apply Run.step_exact rule_Generate_ATC substATC sRecordsC ra
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sATCC) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substATC, atcFreshT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

theorem run_stage_records : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCard tr nsCardCreate → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sRecordsC tr' nsRecords := by
    intro tr h
    have rd := h.freshValue "dC" (by decide)
    have r2 := by
      apply Run.step_exact rule_Set_Records_C8 substRecords (sCard.erase setRecordsFact) rd
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sRecordsC)
        (acts := [⟨⟨"SecretECCPrivkCard", false, 1⟩, [dcT]⟩, ⟨⟨"Honest", false, 1⟩, [caT]⟩,
          ⟨⟨"Honest", false, 1⟩, [issuerT]⟩, ⟨⟨"Honest", false, 1⟩, [panT]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substRecords, panT, expDateT, caT, certIssuerT, certIssuerData,
          pubkIssuerT, privIssuerT, privCAT, aipT, issuerT, dcT, pubT, frT, pairT, fn2T, signT, pkT, fn1T]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

theorem run_stage_card_gpo : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sATCC tr nsATC → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sCardGpoC tr' nsCardGpo := by
    intro tr h
    have hg : bCardGpoIn.Good thy.sig sATCC := by simp [Build.Good, bCardGpoIn, bp, bg, thy]
    have rb := run_build bCardGpoIn h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bCardGpoIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bCardGpoIn.eval he.1 he.2.1 he.2.2 rb.2
    have rr := ri.freshValue "rC" (by decide)
    have r2 := by
      apply Run.step_exact rule_Card_Responds_To_GPO_C8 substCardGPO (sATCC ++ bCardGpoIn.deriv) rr
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardGpoC)
        (acts := [⟨⟨"OneCard", false, 0⟩, []⟩,
          ⟨⟨"Once", false, 1⟩, [pairT panT (pairT atcFreshT (pubT "Card"))]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substCardGPO, gT, panT, aipT, atcFreshT, rcT, dcT,
          pubT, frT, pairT, fn2T, fn0T]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

theorem run_stage_card_rrp : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardGpoC tr nsCardGpo → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sCardRrpC tr' nsCardRrp := by
    intro tr h
    have hg : bCardRrpIn.Good thy.sig sCardGpoC := by simp [Build.Good, bCardRrpIn, bp, thy]
    have rb := run_build bCardRrpIn h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bCardRrpIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bCardRrpIn.eval he.1 he.2.1 he.2.2 rb.2
    have rd := ri.freshValue "DRRE_C" (by decide)
    have r2 := by
      apply Run.step_exact rule_Card_Responds_To_RRP_C8 substCardRRP
        ((sCardGpoC ++ bCardRrpIn.deriv).erase cardGpoStateFact) rd
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardRrpC)
        (acts := [⟨⟨"FastPhaseAction", false, 1⟩, [panT]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substCardRRP, panT, atcFreshT, skcC, skiC, kdfcT, kdfiT,
          qcT, expT, gT, rcT, dcT, drreCT, pubT, frT, fn0T, fn1T, fn2T]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

theorem run_stage_card_read : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardRrpC tr nsCardRrp → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sCardReadyC tr' nsCardRrp := by
    intro tr h
    have hg : bReadRecordIn.Good thy.sig sCardRrpC := by simp [Build.Good, bReadRecordIn, bp, thy]
    have rb := run_build bReadRecordIn h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bReadRecordIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bReadRecordIn.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Card_Responds_To_ReadRecord_C8 substCardReadC
        ((sCardRrpC ++ bReadRecordIn.deriv).erase cardErrdStateFact) ri
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardReadyC) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substCardReadC, panT, atcFreshT, skcC, skiC, kdfcT, kdfiT,
          qcT, expT, gT, rcT, dcT, drreCT, aipT, prTC, certCardTC, certCardDataC, hashT,
          urT, certIssuerT, certIssuerData, pubkIssuerT, privIssuerT, caT, privCAT, expDateT, issuerT,
          pubT, frT, pairT, fn2T, fn1T, fn0T, hT, signT, pkT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

theorem run_fst_thy : ∀ {S : List Fact} {tr : List (List Fact)} {ns : List Term} (a b : Term), Run thy.equations thy.sig thy.protocol S tr ns → a.isGround = true → b.isGround = true → a.wellSorted thy.sig → b.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → kFact (pairT a b) ∈ S → Run thy.equations thy.sig thy.protocol (S ++ [kFact a]) (tr ++ [[]]) ns := by
    intro S tr ns a b h hag hbg haw hbw has hbs hk
    apply run_md_fn1_mod (f := ⟨"fst", 1⟩) h (Theory.md_mem_allRules (MD.fn_mem (by simp [thy]))) rfl (pairT a b) a
    · simp [pairT, fn2T, hag, hbg]
    · exact hag
    · simp [Term.wellSorted, thy, pairT, fn2T, has, hbs]
      exact ⟨haw, hbw⟩
    · exact haw
    · rfl
    · exact has
    · exact hk
    · exact thy_eqe_fst a b haw hbw has hbs

theorem run_sdec_thy : ∀ {S : List Fact} {tr : List (List Fact)} {ns : List Term} (a b : Term), Run thy.equations thy.sig thy.protocol S tr ns → a.isGround = true → b.isGround = true → a.wellSorted thy.sig → b.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → kFact (sencT a b) ∈ S → kFact b ∈ S → Run thy.equations thy.sig thy.protocol (S ++ [kFact a]) (tr ++ [[]]) ns := by
    intro S tr ns a b h hag hbg haw hbw has hbs hk hb
    apply run_md_fn2_mod (f := ⟨"sdec", 2⟩) h (Theory.md_mem_allRules (MD.fn_mem (by simp [thy]))) rfl (sencT a b) b a
    · simp [sencT, fn2T, hag, hbg]
    · exact hbg
    · exact hag
    · simp [Term.wellSorted, thy, sencT, fn2T, has, hbs]
      exact ⟨haw, hbw⟩
    · exact hbw
    · exact haw
    · rfl
    · exact hbs
    · exact has
    · exact hk
    · exact hb
    · exact thy_eqe_sdec a b haw hbw has hbs

theorem run_snd_thy : ∀ {S : List Fact} {tr : List (List Fact)} {ns : List Term} (a b : Term), Run thy.equations thy.sig thy.protocol S tr ns → a.isGround = true → b.isGround = true → a.wellSorted thy.sig → b.wellSorted thy.sig → a.sort ≼ .msg → b.sort ≼ .msg → kFact (pairT a b) ∈ S → Run thy.equations thy.sig thy.protocol (S ++ [kFact b]) (tr ++ [[]]) ns := by
    intro S tr ns a b h hag hbg haw hbw has hbs hk
    apply run_md_fn1_mod (f := ⟨"snd", 1⟩) h (Theory.md_mem_allRules (MD.fn_mem (by simp [thy]))) rfl (pairT a b) b
    · simp [pairT, fn2T, hag, hbg]
    · exact hbg
    · simp [Term.wellSorted, thy, pairT, fn2T, has, hbs]
      exact ⟨haw, hbw⟩
    · exact hbw
    · rfl
    · exact hbs
    · exact hk
    · exact thy_eqe_snd a b haw hbw has hbs

def cardCmcT : Term := sencT (pairT (pubT "CMC") rcT) skcC
def cardTail1T : Term := pairT (pubT "AFL") (pairT qcT cardCmcT)
def cardTail2T : Term := pairT qcT cardCmcT
def prTailT : Term := pairT expDateT certCardTC
def hashPairT : Term := pairT hashT (expT gT dcT)
def sD0 : List Fact := sCardReadyC.erase (outFact cardGpoT) ++ [kFact cardGpoT]
def sD1 : List Fact := sD0 ++ [kFact cardTail1T]
def sD2 : List Fact := sD1 ++ [kFact cardTail2T]
def sD3 : List Fact := sD2 ++ [kFact qcT]
def sD4 : List Fact := sD3 ++ bSkcC.deriv
def sD5 : List Fact := sD4.erase (outFact cardRecordsTC) ++ [kFact cardRecordsTC]
def sD6 : List Fact := sD5 ++ [kFact (sencT prTC skcC)]
def sD7 : List Fact := sD6 ++ [kFact urT]
def sD8 : List Fact := sD7 ++ [kFact prTC]
def sD9 : List Fact := sD8 ++ [kFact prTailT]
def sD10 : List Fact := sD9 ++ [kFact certCardTC]
def sD11 : List Fact := sD10 ++ [kFact certCardDataC]
def sD12 : List Fact := sD11 ++ [kFact hashPairT]
def sD13 : List Fact := sD12 ++ [kFact hashT]

theorem run_stage_card_key : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardReadyC tr nsCardRrp → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sD4 tr' nsCardRrp := by
    intro tr h
    have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) cardGpoT
      (by simp [cardGpoT, aipT, cardTail1T, cardTail2T, cardCmcT, qcT, skcC, kdfcT, expT, gT, rcT, dcT,
        pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by simp [Term.wellSorted, thy, cardGpoT, aipT, cardTail1T, cardTail2T, cardCmcT, qcT, skcC, kdfcT,
        expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT]) rfl (by decide)
    have r1 := run_snd_thy aipT cardTail1T r0
      (by simp [aipT, pairT, fn2T, pubT]) (by simp [cardTail1T, cardTail2T, cardCmcT, qcT, skcC, kdfcT,
        expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by simp [Term.wellSorted, thy, aipT, pairT, fn2T, pubT])
      (by simp [Term.wellSorted, thy, cardTail1T, cardTail2T, cardCmcT, qcT, skcC, kdfcT, expT, gT, rcT, dcT,
        pairT, fn2T, fn1T, fn0T, sencT, pubT, frT]) rfl rfl (by decide)
    have r2 := run_snd_thy (pubT "AFL") cardTail2T r1 (by simp [pubT])
      (by simp [cardTail2T, cardCmcT, qcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by simp [Term.wellSorted, thy, pubT])
      (by simp [Term.wellSorted, thy, cardTail2T, cardCmcT, qcT, skcC, kdfcT, expT, gT, rcT, dcT,
        pairT, fn2T, fn1T, fn0T, sencT, pubT, frT]) rfl rfl (by decide)
    have r3 := run_fst_thy qcT cardCmcT r2
      (by simp [qcT, expT, gT, rcT, dcT, fn2T, fn0T, frT])
      (by simp [cardCmcT, skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by simp [Term.wellSorted, thy, qcT, expT, gT, rcT, dcT, fn2T, fn0T, frT])
      (by simp [Term.wellSorted, thy, cardCmcT, skcC, kdfcT, qcT, expT, gT, rcT, dcT,
        pairT, fn2T, fn1T, fn0T, sencT, pubT, frT]) rfl rfl (by decide)
    have hg : bSkcC.Good thy.sig sD3 := by
      simp [Build.Good, bSkcC, bkdfc, sD3, Term.wellSorted, thy, qcT, expT, gT, rcT, dcT,
        fn2T, fn0T, frT]
    have r4 := run_build bSkcC r3 (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    exact ⟨_, r4.1⟩

theorem run_stage_card_records_open : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD4 tr nsCardRrp → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sD8 tr' nsCardRrp := by
    intro tr h
    have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) cardRecordsTC
      (by simp [cardRecordsTC, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, urT,
        certIssuerT, certIssuerData, pubkIssuerT, privIssuerT, caT, privCAT, panT, expDateT, aipT, issuerT,
        pairT, fn2T, fn1T, fn0T, sencT, hT, signT, pkT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [Term.wellSorted, thy, cardRecordsTC, prTC, certCardTC, certCardDataC, hashT, qcT, skcC,
        kdfcT, urT, certIssuerT, certIssuerData, pubkIssuerT, privIssuerT, caT, privCAT, panT, expDateT,
        aipT, issuerT, pairT, fn2T, fn1T, fn0T, sencT, hT, signT, pkT, expT, gT, rcT, dcT, pubT, frT]) rfl (by decide)
    have r1 := run_fst_thy (sencT prTC skcC) urT r0
      (by simp [sencT, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, panT, expDateT, aipT,
        pairT, fn2T, fn1T, fn0T, hT, signT, privIssuerT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [urT, certIssuerT, certIssuerData, pubkIssuerT, privIssuerT, caT, privCAT, issuerT,
        pairT, fn2T, fn1T, signT, pkT, pubT, frT])
      (by simp [Term.wellSorted, thy, sencT, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT,
        panT, expDateT, aipT, pairT, fn2T, fn1T, fn0T, hT, signT, privIssuerT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [Term.wellSorted, thy, urT, certIssuerT, certIssuerData, pubkIssuerT, privIssuerT, caT,
        privCAT, issuerT, pairT, fn2T, fn1T, signT, pkT, pubT, frT]) rfl rfl (by decide)
    have r2 := run_snd_thy (sencT prTC skcC) urT r1
      (by simp [sencT, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, panT, expDateT, aipT,
        pairT, fn2T, fn1T, fn0T, hT, signT, privIssuerT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [urT, certIssuerT, certIssuerData, pubkIssuerT, privIssuerT, caT, privCAT, issuerT,
        pairT, fn2T, fn1T, signT, pkT, pubT, frT])
      (by simp [Term.wellSorted, thy, sencT, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT,
        panT, expDateT, aipT, pairT, fn2T, fn1T, fn0T, hT, signT, privIssuerT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [Term.wellSorted, thy, urT, certIssuerT, certIssuerData, pubkIssuerT, privIssuerT, caT,
        privCAT, issuerT, pairT, fn2T, fn1T, signT, pkT, pubT, frT]) rfl rfl (by decide)
    have r3 := run_sdec_thy prTC skcC r2
      (by simp [prTC, certCardTC, certCardDataC, hashT, qcT, panT, expDateT, aipT,
        pairT, fn2T, fn1T, fn0T, hT, signT, privIssuerT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [skcC, kdfcT, qcT, expT, gT, rcT, dcT, fn2T, fn1T, fn0T, frT])
      (by simp [Term.wellSorted, thy, prTC, certCardTC, certCardDataC, hashT, qcT, panT, expDateT, aipT,
        pairT, fn2T, fn1T, fn0T, hT, signT, privIssuerT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [Term.wellSorted, thy, skcC, kdfcT, qcT, expT, gT, rcT, dcT, fn2T, fn1T, fn0T, frT])
      rfl rfl (by decide) (by decide)
    exact ⟨_, r3⟩

theorem run_stage_card_hash : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD8 tr nsCardRrp → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sD13 tr' nsCardRrp := by
    intro tr h
    have r0 := run_snd_thy panT prTailT h (by simp [panT, frT])
      (by simp [prTailT, certCardTC, certCardDataC, hashT, panT, expDateT, aipT, qcT, pairT, fn2T, fn1T,
        fn0T, hT, signT, privIssuerT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [Term.wellSorted, thy, panT, frT])
      (by simp [Term.wellSorted, thy, prTailT, certCardTC, certCardDataC, hashT, panT, expDateT, aipT, qcT,
        pairT, fn2T, fn1T, fn0T, hT, signT, privIssuerT, expT, gT, rcT, dcT, pubT, frT]) rfl rfl (by decide)
    have r1 := run_snd_thy expDateT certCardTC r0 (by simp [expDateT, frT])
      (by simp [certCardTC, certCardDataC, hashT, panT, expDateT, aipT, qcT, pairT, fn2T, fn1T,
        fn0T, hT, signT, privIssuerT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [Term.wellSorted, thy, expDateT, frT])
      (by simp [Term.wellSorted, thy, certCardTC, certCardDataC, hashT, panT, expDateT, aipT, qcT,
        pairT, fn2T, fn1T, fn0T, hT, signT, privIssuerT, expT, gT, rcT, dcT, pubT, frT]) rfl rfl (by decide)
    have r2 := run_fst_thy certCardDataC (signT certCardDataC privIssuerT) r1
      (by simp [certCardDataC, hashT, panT, expDateT, aipT, qcT, pairT, fn2T, fn1T, fn0T, hT,
        expT, gT, rcT, dcT, pubT, frT])
      (by simp [signT, certCardDataC, hashT, panT, expDateT, aipT, qcT, pairT, fn2T, fn1T, fn0T, hT,
        privIssuerT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [Term.wellSorted, thy, certCardDataC, hashT, panT, expDateT, aipT, qcT, pairT, fn2T, fn1T,
        fn0T, hT, expT, gT, rcT, dcT, pubT, frT])
      (by simp [Term.wellSorted, thy, signT, certCardDataC, hashT, panT, expDateT, aipT, qcT, pairT, fn2T,
        fn1T, fn0T, hT, privIssuerT, expT, gT, rcT, dcT, pubT, frT]) rfl rfl (by decide)
    have r3 := run_snd_thy (pubT "14") hashPairT r2 (by simp [pubT])
      (by simp [hashPairT, hashT, panT, expDateT, aipT, qcT, pairT, fn2T, fn1T, fn0T, hT,
        expT, gT, rcT, dcT, pubT, frT])
      (by simp [Term.wellSorted, thy, pubT])
      (by simp [Term.wellSorted, thy, hashPairT, hashT, panT, expDateT, aipT, qcT, pairT, fn2T, fn1T,
        fn0T, hT, expT, gT, rcT, dcT, pubT, frT]) rfl rfl (by decide)
    have r4 := run_fst_thy hashT (expT gT dcT) r3
      (by simp [hashT, panT, expDateT, aipT, pairT, fn2T, fn1T, hT, pubT, frT])
      (by simp [expT, gT, dcT, fn2T, fn0T, frT])
      (by simp [Term.wellSorted, thy, hashT, panT, expDateT, aipT, pairT, fn2T, fn1T, hT, pubT, frT])
      (by simp [Term.wellSorted, thy, expT, gT, dcT, fn2T, fn0T, frT]) rfl rfl (by decide)
    exact ⟨_, r4⟩

def substTerminalGPO : Subst := Subst.ofList [(⟨"dT", .fresh⟩, dtT), (⟨"Terminal", .pub⟩, terminalT)]
def terminalSentGpoFact : Fact := ⟨⟨"Terminal_Sent_GPO_C8", false, 2⟩, [terminalT, dtT]⟩
def terminalMayFact : Fact := ⟨⟨"Terminal_May_Compromise", false, 2⟩, [terminalT, dtT]⟩
def sT0 : List Fact := sD13 ++ [outFact gpoT, terminalSentGpoFact, terminalMayFact]
def nsT0 : List Term := dtT :: nsCardRrp
def sT1 : List Fact := sT0.erase (outFact gpoT) ++ [kFact gpoT]
def sT2 : List Fact := sT1 ++ [kFact qtT]
def sT3 : List Fact := sT2 ++ bSkcT.deriv
def sT4 : List Fact := sT3 ++ bSkiT.deriv
def substTerminalRecvGPO : Subst := Subst.ofList [(⟨"AIP", .msg⟩, aipT), (⟨"blindedQC", .msg⟩, gT), (⟨"r", .msg⟩, rtT), (⟨"dT", .msg⟩, dtT), (⟨"Terminal", .pub⟩, terminalT)]
def terminalReceivedGpoFact : Fact := ⟨⟨"Terminal_Received_GPO_Resonondse_C8", false, 7⟩, [terminalT, aipT, gT, dtT, rtT, skcT, skiT]⟩
def sT5 : List Fact := sT4 ++ bGpoResp.deriv
def sT6 : List Fact := sT5.erase terminalSentGpoFact ++ [terminalReceivedGpoFact]
def substTerminalRRP : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"AIP", .msg⟩, aipT), (⟨"blindedQC", .msg⟩, gT), (⟨"dT", .msg⟩, dtT), (⟨"r", .msg⟩, rtT), (⟨"SKc", .msg⟩, skcT), (⟨"SKi", .msg⟩, skiT), (⟨"UN", .fresh⟩, unT)]
def errdT : Term := pairT (pubT "EXCHANGE_RELAY_RESISTANCE_DATA") unT
def terminalSentErrdFact : Fact := ⟨⟨"Terminal_Sent_ERRD_C8", false, 8⟩, [terminalT, aipT, gT, dtT, rtT, skcT, skiT, unT]⟩
def sT7 : List Fact := sT6 ++ [outFact errdT, terminalSentErrdFact]
def nsT7 : List Term := unT :: nsT0
def sT8 : List Fact := sT7.erase (outFact errdT) ++ [kFact errdT]
def sT9 : List Fact := sT8 ++ [kFact unT]
def substTerminalRead : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"AIP", .msg⟩, aipT), (⟨"blindedQC", .msg⟩, gT), (⟨"dT", .msg⟩, dtT), (⟨"r", .msg⟩, rtT), (⟨"SKc", .msg⟩, skcT), (⟨"SKi", .msg⟩, skiT), (⟨"UN", .msg⟩, unT), (⟨"DRRE", .msg⟩, drreT)]
def readRecordT : Term := pairT (pubT "READ_RECORD") (pubT "AFL")
def terminalSentReadFact : Fact := ⟨⟨"Terminal_Sent_ReadRecord_C8", false, 9⟩, [terminalT, aipT, gT, dtT, rtT, skcT, skiT, unT, drreT]⟩
def sT10 : List Fact := (sT9 ++ bDrreIn.deriv).erase terminalSentErrdFact ++ [outFact readRecordT, terminalSentReadFact]

theorem run_stage_terminal_gpo_response : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT4 tr nsT0 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT6 tr' nsT0 := by
    intro tr h
    have hg : bGpoResp.Good thy.sig sT4 := by
      simp [Build.Good, bGpoResp, bAIP, bp, bg, bsenc, sT4, sT3, bSkcT, bkdfc, Build.deriv,
        Build.eval, Term.wellSorted, thy, skcT, kdfcT, qtT, expT, gT, dtT, fn2T, fn1T, fn0T, frT]
    have rb := run_build bGpoResp h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bGpoResp hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bGpoResp.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Terminal_Receives_GPO_Respondse_C8 substTerminalRecvGPO
        (sT5.erase terminalSentGpoFact) ri (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT6) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalRecvGPO, aipT, gT, rtT, dtT, terminalT,
          pairT, fn2T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

theorem run_stage_terminal_keys : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD13 tr nsCardRrp → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT4 tr' nsT0 := by
    intro tr h
    have rd := h.freshValue "dT" (by decide)
    have r0 := by
      apply Run.step_exact rule_Terminal_Sends_GPO_C8 substTerminalGPO sD13 rd
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT0)
        (acts := [⟨⟨"OneTerminal", false, 0⟩, []⟩, ⟨⟨"Role", false, 2⟩, [terminalT, pubT "Terminal"]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalGPO, dtT, terminalT, frT, pubT]
      · decide
      · decide
      · rfl
      · decide
    have r1 := run_md_out r0 (Theory.md_mem_allRules (MD.out_mem _)) gpoT
      (by simp [gpoT, qtT, expT, gT, dtT, pairT, fn2T, fn0T, pubT, frT])
      (by simp [Term.wellSorted, thy, gpoT, qtT, expT, gT, dtT, pairT, fn2T, fn0T, pubT, frT]) rfl (by decide)
    have r2 := run_snd_thy (pubT "GET_PROCESSING_OPTIONS") qtT r1 (by simp [pubT])
      (by simp [qtT, expT, gT, dtT, fn2T, fn0T, frT])
      (by simp [Term.wellSorted, thy, pubT])
      (by simp [Term.wellSorted, thy, qtT, expT, gT, dtT, fn2T, fn0T, frT]) rfl rfl (by decide)
    have hgc : bSkcT.Good thy.sig sT2 := by
      simp [Build.Good, bSkcT, bkdfc, sT2, Term.wellSorted, thy, qtT, expT, gT, dtT, fn2T, fn0T, frT]
    have r3 := run_build bSkcT r2 (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hgc
    have hgi : bSkiT.Good thy.sig sT3 := by
      simp [Build.Good, bSkiT, bkdfi, sT3, sT2, Term.wellSorted, thy, qtT, expT, gT, dtT, fn2T, fn0T, frT]
    have r4 := run_build bSkiT r3.1 (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hgi
    exact ⟨_, r4.1⟩

theorem run_stage_terminal_read : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT9 tr nsT7 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT10 tr' nsT7 := by
    intro tr h
    have hg : bDrreIn.Good thy.sig sT9 := by simp [Build.Good, bDrreIn, bp, thy]
    have rb := run_build bDrreIn h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bDrreIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bDrreIn.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Terminal_Sends_ReadRecord_C8 substTerminalRead
        ((sT9 ++ bDrreIn.deriv).erase terminalSentErrdFact) ri
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT10)
        (acts := [⟨⟨"FastPhaseEnds", false, 1⟩, [drreT]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalRead, terminalT, aipT, gT, dtT, rtT, skcT, skiT,
          kdfcT, kdfiT, qtT, expT, unT, drreT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

def sT7C : List Fact := sT6.erase terminalReceivedGpoFact ++ [outFact errdT, terminalSentErrdFact]
def sT8C : List Fact := sT7C.erase (outFact errdT) ++ [kFact errdT]
def sT9C : List Fact := sT8C ++ [kFact unT]
def sT10C : List Fact := (sT9C ++ bDrreIn.deriv).erase terminalSentErrdFact ++ [outFact readRecordT, terminalSentReadFact]

theorem run_stage_terminal_readC : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT9C tr nsT7 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT10C tr' nsT7 := by
    intro tr h
    have hg : bDrreIn.Good thy.sig sT9C := by simp [Build.Good, bDrreIn, bp, thy]
    have rb := run_build bDrreIn h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bDrreIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bDrreIn.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Terminal_Sends_ReadRecord_C8 substTerminalRead
        ((sT9C ++ bDrreIn.deriv).erase terminalSentErrdFact) ri
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT10C)
        (acts := [⟨⟨"FastPhaseEnds", false, 1⟩, [drreT]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalRead, terminalT, aipT, gT, dtT, rtT, skcT, skiT,
          kdfcT, kdfiT, qtT, expT, unT, drreT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

theorem run_stage_terminal_rrp : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT6 tr nsT0 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT9C tr' nsT7 := by
    intro tr h
    have ru := h.freshValue "UN" (by decide)
    have r0 := by
      apply Run.step_exact rule_Terminal_Sends_RRP_C8 substTerminalRRP (sT6.erase terminalReceivedGpoFact) ru
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT7C)
        (acts := [⟨⟨"FastPhaseStarts", false, 1⟩, [unT]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalRRP, terminalT, aipT, gT, dtT, rtT, skcT, skiT,
          kdfcT, kdfiT, qtT, expT, unT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    have r1 := run_md_out r0 (Theory.md_mem_allRules (MD.out_mem _)) errdT
      (by simp [errdT, unT, pairT, fn2T, pubT, frT])
      (by simp [Term.wellSorted, thy, errdT, unT, pairT, fn2T, pubT, frT]) rfl (by decide)
    have r2 := run_snd_thy (pubT "EXCHANGE_RELAY_RESISTANCE_DATA") unT r1 (by simp [pubT])
      (by simp [unT, frT]) (by simp [Term.wellSorted, thy, pubT])
      (by simp [Term.wellSorted, thy, unT, frT]) rfl rfl (by decide)
    exact ⟨_, r2⟩

def substTerminalRecords : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"PAN", .fresh⟩, panT), (⟨"AIP_Data2", .msg⟩, pubT "NoCopyIAD"), (⟨"blindedQC", .msg⟩, gT), (⟨"dT", .msg⟩, dtT), (⟨"r", .msg⟩, rtT), (⟨"SKc", .msg⟩, skcT), (⟨"SKi", .msg⟩, skiT), (⟨"UN", .msg⟩, unT), (⟨"DRRE", .msg⟩, drreT), (⟨"expDate", .msg⟩, expDateT), (⟨"SDA_Hash", .msg⟩, hashT), (⟨"QC", .msg⟩, expT gT dcT), (⟨"sign4", .msg⟩, signT certCardDataC privIssuerT), (⟨"CA", .pub⟩, caT), (⟨"Issuer", .pub⟩, issuerT), (⟨"pubkIssuer", .msg⟩, pubkIssuerT), (⟨"sign2", .msg⟩, signT certIssuerData privCAT), (⟨"pubkCA", .msg⟩, pubkCAT), (⟨"sign1", .msg⟩, signT certCAData privCAT)]
def terminalReadyCryptoFact : Fact := ⟨⟨"Terminal_Ready_For_Cryptogram_C8", false, 11⟩, [terminalT, panT, issuerT, caT, aipT, pubkIssuerT, unT, skcT, skiT, expDateT, drreT]⟩
def sT11C : List Fact := sT10C ++ bRecordsC.deriv
def sT12C : List Fact := sT11C.erase terminalSentReadFact ++ [terminalReadyCryptoFact]
def substAmount : Subst := Subst.ofList [(⟨"amount", .pub⟩, amountT)]
def valueFact : Fact := ⟨⟨"Value", true, 2⟩, [amountT, pubT "Low"]⟩
def sT13C : List Fact := sT12C ++ [valueFact]
def substTerminalGenerate : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"PAN", .fresh⟩, panT), (⟨"Issuer", .pub⟩, issuerT), (⟨"CA", .pub⟩, caT), (⟨"AIP", .msg⟩, aipT), (⟨"pubkIssuer", .msg⟩, pubkIssuerT), (⟨"UN", .msg⟩, unT), (⟨"SKc", .msg⟩, skcT), (⟨"SKi", .msg⟩, skiT), (⟨"expDate", .msg⟩, expDateT), (⟨"DRRE", .msg⟩, drreT), (⟨"amount", .pub⟩, amountT), (⟨"value", .msg⟩, pubT "Low"), (⟨"acType", .msg⟩, pubT "TC"), (⟨"CVM", .msg⟩, pubT "NoCVM")]
def terminalSentGenerateFact : Fact := ⟨⟨"Terminal_Sent_GenerateAC_C8", false, 13⟩, [terminalT, panT, issuerT, caT, xT, aipT, pubkIssuerT, pubT "TC", pubT "NoCVM", skcT, skiT, expDateT, drreT]⟩
def sT14C : List Fact := (sT13C ++ bGenerateAcIn.deriv).erase terminalReadyCryptoFact ++ [outFact generateACT, terminalSentGenerateFact]
def sT15C : List Fact := sT14C.erase (outFact generateACT) ++ [kFact generateACT]
def sT16C : List Fact := sT15C ++ [kFact (pairT (pubT "TC") xT)]
def sT17C : List Fact := sT16C ++ [kFact xT]

theorem run_stage_terminal_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT14C tr nsT7 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT17C tr' nsT7 := by
    intro tr h
    have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) generateACT
      (by simp [generateACT, xT, amountT, unT, pairT, fn2T, pubT, frT])
      (by simp [Term.wellSorted, thy, generateACT, xT, amountT, unT, pairT, fn2T, pubT, frT]) rfl (by decide)
    have r1 := run_snd_thy (pubT "GENERATE_AC") (pairT (pubT "TC") xT) r0 (by simp [pubT])
      (by simp [xT, amountT, unT, pairT, fn2T, pubT, frT])
      (by simp [Term.wellSorted, thy, pubT])
      (by simp [Term.wellSorted, thy, xT, amountT, unT, pairT, fn2T, pubT, frT]) rfl rfl (by decide)
    have r2 := run_snd_thy (pubT "TC") xT r1 (by simp [pubT])
      (by simp [xT, amountT, unT, pairT, fn2T, pubT, frT])
      (by simp [Term.wellSorted, thy, pubT])
      (by simp [Term.wellSorted, thy, xT, amountT, unT, pairT, fn2T, pubT, frT]) rfl rfl (by decide)
    exact ⟨_, r2⟩

theorem run_stage_terminal_generate : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT12C tr nsT7 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT14C tr' nsT7 := by
    intro tr h
    have r0 := by
      apply Run.step_exact rule_Generate_Amount_Low substAmount sT12C h
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT13C)
        (acts := [⟨⟨"Once", false, 1⟩, [pairT amountT (pubT "Amount")]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substAmount, amountT, pubT]
      · decide
      · decide
      · rfl
      · decide
    have hg : bGenerateAcIn.Good thy.sig sT13C := by simp [Build.Good, bGenerateAcIn, bp, thy]
    have rb := run_build bGenerateAcIn r0 (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bGenerateAcIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bGenerateAcIn.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Terminal_Sends_GenerateAC_C8 substTerminalGenerate
        ((sT13C ++ bGenerateAcIn.deriv).erase terminalReadyCryptoFact) ri
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT14C)
        (acts := [⟨⟨"ValidCVM", false, 1⟩, [pubT "NoCVM"]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalGenerate, terminalT, panT, issuerT, caT, aipT,
          pubkIssuerT, pkT, privIssuerT, unT, skcT, skiT, kdfcT, kdfiT, qtT, expT, gT, dtT,
          expDateT, drreT, amountT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

theorem run_stage_terminal_records : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT10C tr nsT7 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT12C tr' nsT7 := by
    intro tr h
    have hg : bRecordsC.Good thy.sig sT10C := by
      simp [Build.Good, bRecordsC, bp, bsenc, Term.wellSorted, thy, prTC, certCardTC, certCardDataC,
        hashT, panT, expDateT, aipT, qcT, skcT, kdfcT, qtT, expT, gT, rcT, dcT, dtT, urT,
        certIssuerT, certIssuerData, pubkIssuerT, privIssuerT, caT, privCAT, issuerT,
        pairT, fn2T, fn1T, fn0T, hT, signT, pkT, pubT, frT]
      decide
    have rb := run_build bRecordsC h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bRecordsC hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bRecordsC.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Terminal_Receives_Records_NoLocalAuth_C8 substTerminalRecords
        (sT11C.erase terminalSentReadFact) ri (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT12C) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalRecords, terminalT, panT, gT, dtT, rtT, skcT, skiT,
          kdfcT, kdfiT, qtT, unT, drreT, expDateT, hashT, dcT, certCardDataC, privIssuerT, caT,
          issuerT, pubkIssuerT, certIssuerData, privCAT, pubkCAT, certCAData, aipT, qcT, rcT,
          pairT, fn2T, fn1T, fn0T, expT, hT, signT, pkT, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

def substTerminalReceiveAC : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"PAN", .fresh⟩, panT), (⟨"Issuer", .pub⟩, issuerT), (⟨"CA", .pub⟩, caT), (⟨"amount", .pub⟩, amountT), (⟨"UN", .msg⟩, unT), (⟨"CVMR", .msg⟩, pubT "NoCVM"), (⟨"TRMD", .msg⟩, pubT "NoCVM"), (⟨"AIP_Data1", .msg⟩, pubT "NoLocalAuth"), (⟨"pubkIssuer", .msg⟩, pubkIssuerT), (⟨"acType", .msg⟩, pubT "TC"), (⟨"CVM2", .msg⟩, pubT "NoCVM"), (⟨"SKc", .msg⟩, skcT), (⟨"SKi", .msg⟩, skiT), (⟨"expDate", .msg⟩, expDateT), (⟨"DRRE", .msg⟩, drreT), (⟨"CID", .msg⟩, pubT "TC"), (⟨"ATC", .msg⟩, atcT), (⟨"CVM", .msg⟩, pubT "NoCVM"), (⟨"AC", .msg⟩, badACT), (⟨"IAD", .msg⟩, iadT), (⟨"channelID", .fresh⟩, channelT), (⟨"value", .msg⟩, pubT "Low")]
def terminalReadyCVMFact : Fact := ⟨⟨"Terminal_Ready_For_CVM_C8", false, 12⟩, [terminalT, issuerT, caT, xT, aipT, pubkIssuerT, pubT "NoCVM", pubT "TC", transactionT, channelT, pubT "Low", drreT]⟩
def sT18C : List Fact := sT17C ++ bAcMsg.deriv
def sT19C : List Fact := sT18C.erase terminalSentGenerateFact ++ [terminalReadyCVMFact]
def nsT19 : List Term := channelT :: nsT7
def substTerminalProcess : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"Issuer", .pub⟩, issuerT), (⟨"CA", .pub⟩, caT), (⟨"X", .msg⟩, xT), (⟨"AIP", .msg⟩, aipT), (⟨"pubkIssuer", .msg⟩, pubkIssuerT), (⟨"CID", .msg⟩, pubT "TC"), (⟨"transaction", .msg⟩, transactionT), (⟨"channelID", .fresh⟩, channelT), (⟨"DRRE", .msg⟩, drreT)]
def terminalProcessedFact : Fact := ⟨⟨"Terminal_Processed_CVM_C8", false, 13⟩, [terminalT, issuerT, caT, xT, aipT, pubkIssuerT, pubT "NoCVM", pubT "TC", transactionT, channelT, pubT "Low", pubT "Null", drreT]⟩
def sT20C : List Fact := sT19C.erase terminalReadyCVMFact ++ [terminalProcessedFact]
def substTerminalSend : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"Issuer", .pub⟩, issuerT), (⟨"CA", .pub⟩, caT), (⟨"X", .msg⟩, xT), (⟨"AIP", .msg⟩, aipT), (⟨"pubkIssuer", .msg⟩, pubkIssuerT), (⟨"CVM", .msg⟩, pubT "NoCVM"), (⟨"CID", .msg⟩, pubT "TC"), (⟨"transaction", .msg⟩, transactionT), (⟨"channelID", .fresh⟩, channelT), (⟨"value", .msg⟩, pubT "Low"), (⟨"encPIN", .msg⟩, pubT "Null"), (⟨"DRRE", .msg⟩, drreT)]
def terminalSentTransactionFact : Fact := ⟨⟨"Terminal_Sent_Transaction_to_Issuer_C8", false, 12⟩, [terminalT, issuerT, caT, xT, aipT, pubkIssuerT, pubT "NoCVM", pubT "TC", transactionT, channelT, pubT "Low", drreT]⟩
def sendTransactionFact : Fact := ⟨⟨"Send", false, 4⟩, [terminalT, issuerT, pairT channelT (pubT "1"), pairT transactionT (pubT "Null")]⟩
def sT21C : List Fact := sT20C.erase terminalProcessedFact ++ [terminalSentTransactionFact, sendTransactionFact]
def substTerminalCommit : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"PAN", .fresh⟩, panT), (⟨"Issuer", .pub⟩, issuerT), (⟨"CA", .pub⟩, caT), (⟨"amount", .pub⟩, amountT), (⟨"UN", .msg⟩, unT), (⟨"CVMR", .msg⟩, pubT "NoCVM"), (⟨"TRMD", .msg⟩, pubT "NoCVM"), (⟨"pubkIssuer", .msg⟩, pubkIssuerT), (⟨"ATC", .msg⟩, atcT), (⟨"AC", .msg⟩, badACT), (⟨"IAD_terminal", .msg⟩, iadT), (⟨"channelID", .fresh⟩, channelT), (⟨"DRRE", .msg⟩, drreT)]
def sT22C : List Fact := sT21C.erase terminalSentTransactionFact
def substNetwork : Subst := Subst.ofList [(⟨"S", .msg⟩, terminalT), (⟨"R", .msg⟩, issuerT), (⟨"channelID", .msg⟩, pairT channelT (pubT "1")), (⟨"msg", .msg⟩, pairT transactionT (pubT "Null"))]
def recvTransactionFact : Fact := ⟨⟨"Recv", false, 4⟩, [terminalT, issuerT, pairT channelT (pubT "1"), pairT transactionT (pubT "Null")]⟩
def sT23C : List Fact := sT22C.erase sendTransactionFact ++ [recvTransactionFact]
def substIssuerFailed : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"Issuer", .pub⟩, issuerT), (⟨"channelID", .msg⟩, channelT), (⟨"PAN", .fresh⟩, panT), (⟨"AIP", .msg⟩, aipT), (⟨"CVM", .msg⟩, pubT "NoCVM"), (⟨"X", .msg⟩, xT), (⟨"ATC", .msg⟩, atcT), (⟨"AC", .msg⟩, badACT), (⟨"IAD", .msg⟩, iadT), (⟨"AID", .msg⟩, pubT "C8"), (⟨"encPIN", .msg⟩, pubT "Null"), (⟨"MK", .fresh⟩, mkT)]
def sFinal : List Fact := sT23C.erase recvTransactionFact

theorem run_stage_terminal_receive_ac : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT17C tr nsT7 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT19C tr' nsT19 := by
    intro tr h
    have hg : bAcMsg.Good thy.sig sT17C := by
      simp [Build.Good, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, Term.wellSorted, thy,
        skiT, kdfiT, qtT, expT, gT, dtT, hashT, panT, expDateT, aipT, xT, amountT, unT,
        pairT, fn2T, fn1T, fn0T, hT, macT, pubT, frT]
      decide
    have rb := run_build bAcMsg h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bAcMsg hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bAcMsg.eval he.1 he.2.1 he.2.2 rb.2
    have rc := ri.freshValue "channel" (by decide)
    have r2 := by
      apply Run.step_exact rule_Terminal_Receives_AC_NoCopyIAD_C8 substTerminalReceiveAC
        (sT18C.erase terminalSentGenerateFact) rc (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT19C)
        (acts := [⟨⟨"CompatibleCVM", false, 2⟩, [pubT "NoCVM", pubT "NoCVM"]⟩,
          ⟨⟨"Running", false, 3⟩, [terminalT, issuerT, pairT (pubT "Terminal") (pairT (pubT "Issuer") transactionT)]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalReceiveAC, terminalT, panT, issuerT, caT, amountT,
          unT, pubkIssuerT, pkT, privIssuerT, skcT, skiT, kdfcT, kdfiT, qtT, expT, gT, dtT,
          expDateT, drreT, atcT, badACT, iadT, channelT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r2⟩

theorem run_stage_terminal_commit : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT21C tr nsT19 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT22C tr' nsT19 := by
    intro tr h
    have r0 := by
      apply Run.step_exact rule_Terminal_Commits_TC_C8 substTerminalCommit
        (sT21C.erase terminalSentTransactionFact) h (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT22C)
        (acts := [⟨⟨"TerminalAccepts", false, 1⟩, [transactionT]⟩,
          ⟨⟨"CheckRelayResistance", false, 3⟩, [panT, unT, drreT]⟩,
          ⟨⟨"OfflineAuth", false, 0⟩, []⟩,
          ⟨⟨"Commit", false, 3⟩, [pubT "Terminal", panT, pairT (pubT "Card") (pairT (pubT "Terminal") transactionT)]⟩,
          ⟨⟨"Honest", false, 1⟩, [caT]⟩, ⟨⟨"Honest", false, 1⟩, [issuerT]⟩,
          ⟨⟨"Honest", false, 1⟩, [terminalT]⟩, ⟨⟨"Honest", false, 1⟩, [panT]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalCommit, terminalT, panT, issuerT, caT, amountT,
          unT, pubkIssuerT, pkT, privIssuerT, atcT, badACT, iadT, channelT, drreT,
          pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r0⟩

theorem run_stage_terminal_process_send : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT19C tr nsT19 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sT21C tr' nsT19 := by
    intro tr h
    have r0 := by
      apply Run.step_exact rule_Terminal_Processes_CVM_NoCVM_C8 substTerminalProcess
        (sT19C.erase terminalReadyCVMFact) h (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT20C) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalProcess, terminalT, issuerT, caT, xT, amountT, unT,
          aipT, pubkIssuerT, pkT, privIssuerT, transactionT, panT, atcT, badACT, iadT, channelT,
          drreT, pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    have r1 := by
      apply Run.step_exact rule_Terminal_Sends_Transaction_to_Issuer_C8 substTerminalSend
        (sT20C.erase terminalProcessedFact) r0 (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT21C) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalSend, terminalT, issuerT, caT, xT, amountT, unT,
          aipT, pubkIssuerT, pkT, privIssuerT, transactionT, panT, atcT, badACT, iadT, channelT,
          drreT, pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r1⟩

theorem run_stage_issuer_decline : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT22C tr nsT19 → ∃ tr' : List (List Fact), Run thy.equations thy.sig thy.protocol sFinal tr' nsT19 := by
    intro tr h
    have r0 := by
      apply Run.step_exact rule_Terminal_Issuer_Network substNetwork (sT22C.erase sendTransactionFact) h
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT23C) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substNetwork, terminalT, issuerT, channelT, transactionT, panT,
          aipT, xT, amountT, unT, atcT, badACT, iadT, pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    have r1 := by
      apply Run.step_exact rule_Issuer_Receives_AC_NoCopyIAD_Failed substIssuerFailed
        (sT23C.erase recvTransactionFact) r0 (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sFinal)
        (acts := [⟨⟨"NEq", false, 2⟩, [correctMACT, badACT]⟩,
          ⟨⟨"IssuerDeclines", false, 1⟩, [transactionT]⟩,
          ⟨⟨"NEq", false, 2⟩, [fn1T ⟨"snd", 1⟩ aipT, pubT "CopyIAD"]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substIssuerFailed, terminalT, issuerT, channelT, panT, aipT,
          xT, amountT, unT, atcT, badACT, iadT, mkT, pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    exact ⟨_, r1⟩

def actsCA : List Fact := [⟨⟨"Wellformedness", false, 0⟩, []⟩, ⟨⟨"Once", false, 1⟩, [caT]⟩, ⟨⟨"Role", false, 2⟩, [caT, pubT "CA"]⟩]
def actsIssuer : List Fact := [⟨⟨"Once", false, 1⟩, [issuerT]⟩, ⟨⟨"Role", false, 2⟩, [issuerT, pubT "Issuer"]⟩]
def actsCard : List Fact := [⟨⟨"Role", false, 2⟩, [panT, pubT "Card"]⟩, ⟨⟨"SecretPAN", false, 1⟩, [panT]⟩, ⟨⟨"SecretMK", false, 1⟩, [mkT]⟩, ⟨⟨"Honest", false, 1⟩, [caT]⟩, ⟨⟨"Honest", false, 1⟩, [issuerT]⟩, ⟨⟨"Honest", false, 1⟩, [panT]⟩]
def actsRecords : List Fact := [⟨⟨"SecretECCPrivkCard", false, 1⟩, [dcT]⟩, ⟨⟨"Honest", false, 1⟩, [caT]⟩, ⟨⟨"Honest", false, 1⟩, [issuerT]⟩, ⟨⟨"Honest", false, 1⟩, [panT]⟩]
def actsCardGpo : List Fact := [⟨⟨"OneCard", false, 0⟩, []⟩, ⟨⟨"Once", false, 1⟩, [pairT panT (pairT atcFreshT (pubT "Card"))]⟩]
def actsTerminalGpo : List Fact := [⟨⟨"OneTerminal", false, 0⟩, []⟩, ⟨⟨"Role", false, 2⟩, [terminalT, pubT "Terminal"]⟩]
def actsTerminalRRP : List Fact := [⟨⟨"FastPhaseStarts", false, 1⟩, [unT]⟩]
def actsTerminalRead : List Fact := [⟨⟨"FastPhaseEnds", false, 1⟩, [drreT]⟩]
def actsAmount : List Fact := [⟨⟨"Once", false, 1⟩, [pairT amountT (pubT "Amount")]⟩]
def actsGenerate : List Fact := [⟨⟨"ValidCVM", false, 1⟩, [pubT "NoCVM"]⟩]
def actsReceiveAC : List Fact := [⟨⟨"CompatibleCVM", false, 2⟩, [pubT "NoCVM", pubT "NoCVM"]⟩, ⟨⟨"Running", false, 3⟩, [terminalT, issuerT, pairT (pubT "Terminal") (pairT (pubT "Issuer") transactionT)]⟩]
def actsCommit : List Fact := [⟨⟨"TerminalAccepts", false, 1⟩, [transactionT]⟩, ⟨⟨"CheckRelayResistance", false, 3⟩, [panT, unT, drreT]⟩, ⟨⟨"OfflineAuth", false, 0⟩, []⟩, ⟨⟨"Commit", false, 3⟩, [pubT "Terminal", panT, pairT (pubT "Card") (pairT (pubT "Terminal") transactionT)]⟩, ⟨⟨"Honest", false, 1⟩, [caT]⟩, ⟨⟨"Honest", false, 1⟩, [issuerT]⟩, ⟨⟨"Honest", false, 1⟩, [terminalT]⟩, ⟨⟨"Honest", false, 1⟩, [panT]⟩]
def actsDecline : List Fact := [⟨⟨"NEq", false, 2⟩, [correctMACT, badACT]⟩, ⟨⟨"IssuerDeclines", false, 1⟩, [transactionT]⟩, ⟨⟨"NEq", false, 2⟩, [fn1T ⟨"snd", 1⟩ aipT, pubT "CopyIAD"]⟩]
def trCA : List (List Fact) := [[]] ++ [actsCA]
def trIssuer : List (List Fact) := [[]] ++ [actsIssuer]
def trCardCreate : List (List Fact) := List.replicate bAIP.deriv.length [] ++ [[kFact bAIP.eval]] ++ [[]] ++ [[]] ++ [[]] ++ [actsCard]
def trRecords : List (List Fact) := [[]] ++ [actsRecords]
def trATC : List (List Fact) := [[]] ++ [[]]
def trCardGpo : List (List Fact) := List.replicate bCardGpoIn.deriv.length [] ++ [[kFact bCardGpoIn.eval]] ++ [[]] ++ [actsCardGpo]
def trCardRrp : List (List Fact) := List.replicate bCardRrpIn.deriv.length [] ++ [[kFact bCardRrpIn.eval]] ++ [[]] ++ [[⟨⟨"FastPhaseAction", false, 1⟩, [panT]⟩]]
def trCardRead : List (List Fact) := List.replicate bReadRecordIn.deriv.length [] ++ [[kFact bReadRecordIn.eval]] ++ [[]]
def trCardKey : List (List Fact) := [[]] ++ [[]] ++ [[]] ++ [[]] ++ List.replicate bSkcC.deriv.length []
def trCardOpen : List (List Fact) := [[]] ++ [[]] ++ [[]] ++ [[]]
def trCardHash : List (List Fact) := [[]] ++ [[]] ++ [[]] ++ [[]] ++ [[]]
def trTerminalKeys : List (List Fact) := [[]] ++ [actsTerminalGpo] ++ [[]] ++ [[]] ++ List.replicate bSkcT.deriv.length [] ++ List.replicate bSkiT.deriv.length []
def trTerminalGpoResp : List (List Fact) := List.replicate bGpoResp.deriv.length [] ++ [[kFact bGpoResp.eval]] ++ [[]]
def trTerminalRrp : List (List Fact) := [[]] ++ [actsTerminalRRP] ++ [[]] ++ [[]]
def trTerminalRead : List (List Fact) := List.replicate bDrreIn.deriv.length [] ++ [[kFact bDrreIn.eval]] ++ [actsTerminalRead]
def trTerminalRecords : List (List Fact) := List.replicate bRecordsC.deriv.length [] ++ [[kFact bRecordsC.eval]] ++ [[]]
def trTerminalGenerate : List (List Fact) := [actsAmount] ++ List.replicate bGenerateAcIn.deriv.length [] ++ [[kFact bGenerateAcIn.eval]] ++ [actsGenerate]
def trTerminalX : List (List Fact) := [[]] ++ [[]] ++ [[]]
def trReceiveAC : List (List Fact) := List.replicate bAcMsg.deriv.length [] ++ [[kFact bAcMsg.eval]] ++ [[]] ++ [actsReceiveAC]
def trProcessSend : List (List Fact) := [[]] ++ [[]]
def trCommit : List (List Fact) := [actsCommit]
def trDecline : List (List Fact) := [[]] ++ [actsDecline]
def cexTrace : List (List Fact) := trCA ++ trIssuer ++ trCardCreate ++ trRecords ++ trATC ++ trCardGpo ++ trCardRrp ++ trCardRead ++ trCardKey ++ trCardOpen ++ trCardHash ++ trTerminalKeys ++ trTerminalGpoResp ++ trTerminalRrp ++ trTerminalRead ++ trTerminalRecords ++ trTerminalGenerate ++ trTerminalX ++ trReceiveAC ++ trProcessSend ++ trCommit ++ trDecline

theorem run_exact_ca : Run thy.equations thy.sig thy.protocol sCA trCA [privCAT] := by
    have r0 : Run thy.equations thy.sig thy.protocol [] [] [] := Run.nil
    have r1 := r0.freshValue "privCA" (by simp)
    have r2 := by
      apply Run.step_exact rule_Create_CA substCA [] r1 (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCA) (acts := actsCA)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substCA, caT, privCAT, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trCA, privCAT, frT] using r2

theorem run_exact_issuer : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCA tr [privCAT] → Run thy.equations thy.sig thy.protocol sIssuer (tr ++ trIssuer) nsIssuer := by
    intro tr h
    have r1 := h.freshValue "privIssuer" (by decide)
    have r2 := by
      apply Run.step_exact rule_Create_Issuer substIssuer sCA r1 (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sIssuer) (acts := actsIssuer)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substIssuer, issuerT, privIssuerT, caT, privCAT, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trIssuer, nsIssuer, privIssuerT, frT] using r2

theorem run_exact_card_create : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sIssuer tr nsIssuer → Run thy.equations thy.sig thy.protocol sCard (tr ++ trCardCreate) nsCardCreate := by
    intro tr h
    have hg : bAIP.Good thy.sig sIssuer := by simp [Build.Good, bAIP, bp, thy]
    have rb := run_build bAIP h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bAIP hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bAIP.eval he.1 he.2.1 he.2.2 rb.2
    have rp := ri.freshValue "PAN" (by decide)
    have re := rp.freshValue "expDate" (by decide)
    have rm := re.freshValue "MK" (by decide)
    have r2 := by
      apply Run.step_exact rule_Create_Card_C8 substCard (sIssuer ++ bAIP.deriv) rm
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCard) (acts := actsCard)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substCard, panT, expDateT, mkT, issuerT, privIssuerT,
          certIssuerT, certIssuerData, pubkIssuerT, pkT, caT, privCAT, signT, aipT,
          pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trCardCreate, nsCardCreate, mkT, expDateT, panT, frT, List.append_assoc] using r2

theorem run_exact_records : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCard tr nsCardCreate → Run thy.equations thy.sig thy.protocol sRecordsC (tr ++ trRecords) nsRecords := by
    intro tr h
    have rd := h.freshValue "dC" (by decide)
    have r2 := by
      apply Run.step_exact rule_Set_Records_C8 substRecords (sCard.erase setRecordsFact) rd
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sRecordsC) (acts := actsRecords)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substRecords, panT, expDateT, caT, certIssuerT,
          certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, signT, aipT, issuerT, dcT,
          pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trRecords, nsRecords, dcT, frT] using r2

theorem run_exact_atc : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sRecordsC tr nsRecords → Run thy.equations thy.sig thy.protocol sATCC (tr ++ trATC) nsATC := by
    intro tr h
    have ra := h.freshValue "ATC" (by decide)
    have r2 := by
      apply Run.step_exact rule_Generate_ATC substATC sRecordsC ra (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sATCC) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substATC, atcFreshT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trATC, nsATC, atcFreshT, frT] using r2

theorem run_exact_card_gpo : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sATCC tr nsATC → Run thy.equations thy.sig thy.protocol sCardGpoC (tr ++ trCardGpo) nsCardGpo := by
    intro tr h
    have hg : bCardGpoIn.Good thy.sig sATCC := by simp [Build.Good, bCardGpoIn, bp, bg, thy]
    have rb := run_build bCardGpoIn h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bCardGpoIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bCardGpoIn.eval he.1 he.2.1 he.2.2 rb.2
    have rr := ri.freshValue "rC" (by decide)
    have r2 := by
      apply Run.step_exact rule_Card_Responds_To_GPO_C8 substCardGPO (sATCC ++ bCardGpoIn.deriv) rr
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardGpoC) (acts := actsCardGpo)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substCardGPO, gT, fn0T, panT, aipT, atcFreshT, rcT, dcT,
          pairT, fn2T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trCardGpo, nsCardGpo, rcT, frT, List.append_assoc] using r2

theorem run_exact_card_rrp : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardGpoC tr nsCardGpo → Run thy.equations thy.sig thy.protocol sCardRrpC (tr ++ trCardRrp) nsCardRrp := by
    intro tr h
    have hg : bCardRrpIn.Good thy.sig sCardGpoC := by simp [Build.Good, bCardRrpIn, bp, thy]
    have rb := run_build bCardRrpIn h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bCardRrpIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bCardRrpIn.eval he.1 he.2.1 he.2.2 rb.2
    have rd := ri.freshValue "DRRE_C" (by decide)
    have r2 := by
      apply Run.step_exact rule_Card_Responds_To_RRP_C8 substCardRRP
        ((sCardGpoC ++ bCardRrpIn.deriv).erase cardGpoStateFact) rd
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardRrpC)
        (acts := [⟨⟨"FastPhaseAction", false, 1⟩, [panT]⟩])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substCardRRP, panT, atcFreshT, skcC, skiC, kdfcT, kdfiT,
          qcT, expT, gT, rcT, dcT, drreCT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trCardRrp, nsCardRrp, drreCT, frT, List.append_assoc] using r2

theorem run_exact_card_read : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardRrpC tr nsCardRrp → Run thy.equations thy.sig thy.protocol sCardReadyC (tr ++ trCardRead) nsCardRrp := by
    intro tr h
    have hg : bReadRecordIn.Good thy.sig sCardRrpC := by simp [Build.Good, bReadRecordIn, bp, thy]
    have rb := run_build bReadRecordIn h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bReadRecordIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bReadRecordIn.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Card_Responds_To_ReadRecord_C8 substCardReadC
        ((sCardRrpC ++ bReadRecordIn.deriv).erase cardErrdStateFact) ri
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardReadyC) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substCardReadC, panT, expDateT, atcFreshT, skcC, skiC, kdfcT, kdfiT,
          qcT, expT, gT, rcT, dcT, drreCT, aipT, prTC, certCardTC, certCardDataC, hashT, hT,
          privIssuerT, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privCAT,
          issuerT, signT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trCardRead, List.append_assoc] using r2

theorem run_exact_card_key : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardReadyC tr nsCardRrp → Run thy.equations thy.sig thy.protocol sD4 (tr ++ trCardKey) nsCardRrp := by
    intro tr h
    have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) cardGpoT
      (by simp [cardGpoT, aipT, qcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by simp [Term.wellSorted, thy, cardGpoT, aipT, qcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by decide) (by decide)
    have r1 := run_snd_thy aipT cardTail1T r0
      (by simp [aipT, pairT, fn2T, pubT]) (by simp [cardTail1T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by simp [Term.wellSorted, thy, aipT, pairT, fn2T, pubT])
      (by simp [Term.wellSorted, thy, cardTail1T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by decide) (by decide) (by decide)
    have r2 := run_snd_thy (pubT "AFL") cardTail2T r1
      (by simp [pubT]) (by simp [cardTail2T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by simp [Term.wellSorted, pubT])
      (by simp [Term.wellSorted, thy, cardTail2T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by decide) (by decide) (by decide)
    have r3 := run_fst_thy qcT cardCmcT r2
      (by simp [qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
      (by simp [cardCmcT, skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by simp [Term.wellSorted, thy, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
      (by simp [Term.wellSorted, thy, cardCmcT, skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
      (by decide) (by decide) (by decide)
    have hg : bSkcC.Good thy.sig sD3 := by
      simp [Build.Good, bSkcC, bkdfc, Term.wellSorted, thy, qcT, expT, gT, rcT, dcT,
        pairT, fn2T, fn1T, fn0T, pubT, frT, sD3]
    have rb := run_build bSkcC r3 (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    simpa [trCardKey, sD4, sD3, sD2, sD1, sD0, List.append_assoc] using rb.1

theorem run_exact_card_hash : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD8 tr nsCardRrp → Run thy.equations thy.sig thy.protocol sD13 (tr ++ trCardHash) nsCardRrp := by
    intro tr h
    have r0 := run_snd_thy panT prTailT h
      (by simp [panT, frT]) (by simp [prTailT, certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by simp [Term.wellSorted, panT, frT]) (by simp [Term.wellSorted, thy, prTailT, certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by decide) (by decide) (by decide)
    have r1 := run_snd_thy expDateT certCardTC r0
      (by simp [expDateT, frT]) (by simp [certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by simp [Term.wellSorted, expDateT, frT]) (by simp [Term.wellSorted, thy, certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by decide) (by decide) (by decide)
    have r2 := run_fst_thy certCardDataC (signT certCardDataC privIssuerT) r1
      (by simp [certCardDataC, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by simp [certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by simp [Term.wellSorted, thy, certCardDataC, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by simp [Term.wellSorted, thy, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by decide) (by decide) (by decide)
    have r3 := run_snd_thy (pubT "14") hashPairT r2
      (by simp [pubT]) (by simp [hashPairT, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, hashPairT, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by decide) (by decide) (by decide)
    have r4 := run_fst_thy hashT (expT gT dcT) r3
      (by simp [hashT, expDateT, panT, aipT, pairT, fn2T, fn1T, hT, pubT, frT])
      (by simp [expT, gT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
      (by simp [Term.wellSorted, thy, hashT, expDateT, panT, aipT, pairT, fn2T, fn1T, hT, pubT, frT])
      (by simp [Term.wellSorted, thy, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
      (by decide) (by decide) (by decide)
    simpa [trCardHash, sD13, sD12, sD11, sD10, sD9, List.append_assoc] using r4

theorem run_exact_card_open : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD4 tr nsCardRrp → Run thy.equations thy.sig thy.protocol sD8 (tr ++ trCardOpen) nsCardRrp := by
    intro tr h
    have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) cardRecordsTC
      (by simp [cardRecordsTC, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, expDateT, panT, aipT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
      (by simp [Term.wellSorted, thy, cardRecordsTC, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, expDateT, panT, aipT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
      (by decide) (by decide)
    have r1 := run_fst_thy (sencT prTC skcC) urT r0
      (by simp [prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
      (by simp [urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
      (by simp [Term.wellSorted, thy, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
      (by simp [Term.wellSorted, thy, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
      (by decide) (by decide) (by decide)
    have r2 := run_snd_thy (sencT prTC skcC) urT r1
      (by simp [prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
      (by simp [urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
      (by simp [Term.wellSorted, thy, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
      (by simp [Term.wellSorted, thy, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
      (by decide) (by decide) (by decide)
    have r3 := run_sdec_thy prTC skcC r2
      (by simp [prTC, certCardTC, certCardDataC, hashT, qcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by simp [skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
      (by simp [Term.wellSorted, thy, prTC, certCardTC, certCardDataC, hashT, qcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
      (by simp [Term.wellSorted, thy, skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
      (by decide) (by decide) (by decide) (by decide)
    simpa [trCardOpen, sD8, sD7, sD6, sD5, List.append_assoc] using r3

theorem run_exact_terminal_gpo_response : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT4 tr nsT0 → Run thy.equations thy.sig thy.protocol sT6 (tr ++ trTerminalGpoResp) nsT0 := by
    intro tr h
    have hg : bGpoResp.Good thy.sig sT4 := by
      simp [Build.Good, bGpoResp, bAIP, bp, bg, bsenc, sT4, sT3, bSkcT, bkdfc,
        Build.deriv, Build.eval, Term.wellSorted, thy, skcT, kdfcT, qtT, expT, gT, dtT,
        pairT, fn2T, fn1T, fn0T, pubT, frT]
    have rb := run_build bGpoResp h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bGpoResp hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bGpoResp.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Terminal_Receives_GPO_Respondse_C8 substTerminalRecvGPO
        (sT5.erase terminalSentGpoFact) ri (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT6) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalRecvGPO, aipT, gT, rtT, dtT, terminalT,
          pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trTerminalGpoResp, sT5, List.append_assoc] using r2

theorem run_exact_terminal_rrp : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT6 tr nsT0 → Run thy.equations thy.sig thy.protocol sT9C (tr ++ trTerminalRrp) nsT7 := by
    intro tr h
    have ru := h.freshValue "UN" (by decide)
    have r0 := by
      apply Run.step_exact rule_Terminal_Sends_RRP_C8 substTerminalRRP (sT6.erase terminalReceivedGpoFact) ru
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT7C) (acts := actsTerminalRRP)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalRRP, terminalT, aipT, gT, dtT, rtT, skcT, skiT,
          kdfcT, kdfiT, qtT, expT, unT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    have r1 := run_md_out r0 (Theory.md_mem_allRules (MD.out_mem _)) errdT
      (by simp [errdT, unT, pairT, fn2T, pubT, frT])
      (by simp [Term.wellSorted, thy, errdT, unT, pairT, fn2T, pubT, frT])
      (by decide) (by decide)
    have r2 := run_snd_thy (pubT "EXCHANGE_RELAY_RESISTANCE_DATA") unT r1
      (by simp [pubT]) (by simp [unT, frT]) (by simp [Term.wellSorted, pubT])
      (by simp [Term.wellSorted, unT, frT]) (by decide) (by decide) (by decide)
    simpa [trTerminalRrp, nsT7, unT, frT, sT9C, sT8C, List.append_assoc] using r2

theorem run_exact_terminal_read : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT9C tr nsT7 → Run thy.equations thy.sig thy.protocol sT10C (tr ++ trTerminalRead) nsT7 := by
    intro tr h
    have hg : bDrreIn.Good thy.sig sT9C := by simp [Build.Good, bDrreIn, bp, thy]
    have rb := run_build bDrreIn h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bDrreIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bDrreIn.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Terminal_Sends_ReadRecord_C8 substTerminalRead
        ((sT9C ++ bDrreIn.deriv).erase terminalSentErrdFact) ri
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT10C) (acts := actsTerminalRead)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalRead, terminalT, aipT, gT, dtT, rtT, skcT, skiT,
          kdfcT, kdfiT, qtT, expT, unT, drreT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trTerminalRead, List.append_assoc] using r2

theorem run_exact_terminal_keys : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD13 tr nsCardRrp → Run thy.equations thy.sig thy.protocol sT4 (tr ++ trTerminalKeys) nsT0 := by
    intro tr h
    have rd := h.freshValue "dT" (by decide)
    have r0 := by
      apply Run.step_exact rule_Terminal_Sends_GPO_C8 substTerminalGPO sD13 rd
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT0) (acts := actsTerminalGpo)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalGPO, dtT, terminalT, frT, pubT]
      · decide
      · decide
      · rfl
      · decide
    have r1 := run_md_out r0 (Theory.md_mem_allRules (MD.out_mem _)) gpoT
      (by simp [gpoT, qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
      (by simp [Term.wellSorted, thy, gpoT, qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
      (by decide) (by decide)
    have r2 := run_snd_thy (pubT "GET_PROCESSING_OPTIONS") qtT r1
      (by simp [pubT]) (by simp [qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
      (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
      (by decide) (by decide) (by decide)
    have hg3 : bSkcT.Good thy.sig sT2 := by
      simp [Build.Good, bSkcT, bkdfc, Term.wellSorted, thy, qtT, expT, gT, dtT,
        pairT, fn2T, fn1T, fn0T, pubT, frT, sT2]
    have rb3 := run_build bSkcT r2 (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg3
    have hg4 : bSkiT.Good thy.sig sT3 := by
      simp [Build.Good, bSkiT, bkdfi, Term.wellSorted, thy, qtT, expT, gT, dtT,
        pairT, fn2T, fn1T, fn0T, pubT, frT, sT3, sT2]
    have rb4 := run_build bSkiT rb3.1 (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg4
    simpa [trTerminalKeys, nsT0, dtT, frT, sT4, sT3, sT2, sT1, List.append_assoc] using rb4.1

theorem run_exact_terminal_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT14C tr nsT7 → Run thy.equations thy.sig thy.protocol sT17C (tr ++ trTerminalX) nsT7 := by
    intro tr h
    have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) generateACT
      (by simp [generateACT, xT, amountT, unT, pairT, fn2T, pubT, frT])
      (by simp [Term.wellSorted, thy, generateACT, xT, amountT, unT, pairT, fn2T, pubT, frT])
      (by decide) (by decide)
    have r1 := run_snd_thy (pubT "GENERATE_AC") (pairT (pubT "TC") xT) r0
      (by simp [pubT]) (by simp [xT, amountT, unT, pairT, fn2T, pubT, frT])
      (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, xT, amountT, unT, pairT, fn2T, pubT, frT])
      (by decide) (by decide) (by decide)
    have r2 := run_snd_thy (pubT "TC") xT r1
      (by simp [pubT]) (by simp [xT, amountT, unT, pairT, fn2T, pubT, frT])
      (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, xT, amountT, unT, pairT, fn2T, pubT, frT])
      (by decide) (by decide) (by decide)
    simpa [trTerminalX, sT17C, sT16C, sT15C, List.append_assoc] using r2

theorem run_exact_terminal_records : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT10C tr nsT7 → Run thy.equations thy.sig thy.protocol sT12C (tr ++ trTerminalRecords) nsT7 := by
    intro tr h
    have hg : bRecordsC.Good thy.sig sT10C := by
      simp [Build.Good, bRecordsC, bp, bsenc, Term.wellSorted, thy, prTC, certCardTC,
        certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT,
        skcT, kdfcT, qtT, dtT, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT,
        privCAT, issuerT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT]
      decide
    have rb := run_build bRecordsC h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bRecordsC hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bRecordsC.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Terminal_Receives_Records_NoLocalAuth_C8 substTerminalRecords
        (sT11C.erase terminalSentReadFact) ri (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT12C) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalRecords, terminalT, panT, gT, dtT, rtT,
          skcT, skiT, kdfcT, kdfiT, qtT, expT, unT, drreT, expDateT, hashT, hT, aipT,
          dcT, certCardDataC, privIssuerT, caT, issuerT, pubkIssuerT, pkT, certIssuerData,
          privCAT, pubkCAT, certCAData, signT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trTerminalRecords, sT11C, List.append_assoc] using r2

theorem run_exact_terminal_generate : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT12C tr nsT7 → Run thy.equations thy.sig thy.protocol sT14C (tr ++ trTerminalGenerate) nsT7 := by
    intro tr h
    have r0 := by
      apply Run.step_exact rule_Generate_Amount_Low substAmount sT12C h
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT13C) (acts := actsAmount)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substAmount, amountT, pubT]
      · decide
      · decide
      · rfl
      · decide
    have hg : bGenerateAcIn.Good thy.sig sT13C := by simp [Build.Good, bGenerateAcIn, bp, thy]
    have rb := run_build bGenerateAcIn r0 (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bGenerateAcIn hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bGenerateAcIn.eval he.1 he.2.1 he.2.2 rb.2
    have r2 := by
      apply Run.step_exact rule_Terminal_Sends_GenerateAC_C8 substTerminalGenerate
        ((sT13C ++ bGenerateAcIn.deriv).erase terminalReadyCryptoFact) ri
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT14C) (acts := actsGenerate)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalGenerate, terminalT, panT, issuerT, caT,
          aipT, pubkIssuerT, pkT, privIssuerT, unT, skcT, skiT, kdfcT, kdfiT, qtT, expT,
          gT, dtT, expDateT, drreT, amountT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trTerminalGenerate, List.append_assoc] using r2

theorem run_exact_commit : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT21C tr nsT19 → Run thy.equations thy.sig thy.protocol sT22C (tr ++ trCommit) nsT19 := by
    intro tr h
    have r0 := by
      apply Run.step_exact rule_Terminal_Commits_TC_C8 substTerminalCommit
        (sT21C.erase terminalSentTransactionFact) h (Theory.mem_allRules_of_mem (by simp [thy]))
        (S' := sT22C) (acts := actsCommit)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalCommit, terminalT, panT, issuerT, caT, amountT,
          unT, pubkIssuerT, pkT, privIssuerT, atcT, badACT, iadT, channelT, drreT,
          pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trCommit] using r0

theorem run_exact_receive_ac : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT17C tr nsT7 → Run thy.equations thy.sig thy.protocol sT19C (tr ++ trReceiveAC) nsT19 := by
    intro tr h
    have hg : bAcMsg.Good thy.sig sT17C := by
      simp [Build.Good, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bmac, bp, Term.wellSorted,
        thy, skiT, kdfiT, qtT, expT, gT, dtT, hashT, hT, panT, expDateT, aipT, xT, amountT,
        unT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      decide
    have rb := run_build bAcMsg h (Theory.md_mem_allRules (MD.pub_mem _))
      (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
    have he := build_good_eval bAcMsg hg
    have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bAcMsg.eval he.1 he.2.1 he.2.2 rb.2
    have rc := ri.freshValue "channel" (by decide)
    have r2 := by
      apply Run.step_exact rule_Terminal_Receives_AC_NoCopyIAD_C8 substTerminalReceiveAC
        (sT18C.erase terminalSentGenerateFact) rc (Theory.mem_allRules_of_mem (by simp [thy]))
        (S' := sT19C) (acts := actsReceiveAC)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalReceiveAC, terminalT, panT, issuerT, caT,
          amountT, unT, pubkIssuerT, pkT, privIssuerT, skcT, skiT, kdfcT, kdfiT, qtT, expT,
          gT, dtT, expDateT, drreT, atcT, badACT, iadT, channelT, pairT, fn2T, fn1T, fn0T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trReceiveAC, nsT19, channelT, frT, sT18C, List.append_assoc] using r2

theorem run_exact_process_send : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT19C tr nsT19 → Run thy.equations thy.sig thy.protocol sT21C (tr ++ trProcessSend) nsT19 := by
    intro tr h
    have r0 := by
      apply Run.step_exact rule_Terminal_Processes_CVM_NoCVM_C8 substTerminalProcess
        (sT19C.erase terminalReadyCVMFact) h (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT20C) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalProcess, terminalT, issuerT, caT, xT, amountT, unT,
          aipT, pubkIssuerT, pkT, privIssuerT, transactionT, panT, atcT, badACT, iadT, channelT,
          drreT, pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    have r1 := by
      apply Run.step_exact rule_Terminal_Sends_Transaction_to_Issuer_C8 substTerminalSend
        (sT20C.erase terminalProcessedFact) r0 (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT21C) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substTerminalSend, terminalT, issuerT, caT, xT, amountT, unT,
          aipT, pubkIssuerT, pkT, privIssuerT, transactionT, panT, atcT, badACT, iadT, channelT,
          drreT, pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trProcessSend] using r1

theorem run_exact_decline : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT22C tr nsT19 → Run thy.equations thy.sig thy.protocol sFinal (tr ++ trDecline) nsT19 := by
    intro tr h
    have r0 := by
      apply Run.step_exact rule_Terminal_Issuer_Network substNetwork (sT22C.erase sendTransactionFact) h
        (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT23C) (acts := [])
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substNetwork, terminalT, issuerT, channelT, transactionT, panT,
          aipT, xT, amountT, unT, atcT, badACT, iadT, pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    have r1 := by
      apply Run.step_exact rule_Issuer_Receives_AC_NoCopyIAD_Failed substIssuerFailed
        (sT23C.erase recvTransactionFact) r0 (Theory.mem_allRules_of_mem (by simp [thy]))
        (S' := sFinal) (acts := actsDecline)
      · apply Subst.valuation_ofList
        simp [Term.wellSorted, thy, substIssuerFailed, terminalT, issuerT, channelT, panT, aipT,
          xT, amountT, unT, atcT, badACT, iadT, mkT, pairT, fn2T, fn1T, pubT, frT]
      · decide
      · decide
      · rfl
      · decide
    simpa [trDecline] using r1

theorem run_counterexample_exact : Run thy.equations thy.sig thy.protocol sFinal cexTrace nsT19 := by
    have r0 := run_exact_ca
    have r1 := run_exact_issuer r0
    have r2 := run_exact_card_create r1
    have r3 := run_exact_records r2
    have r4 := run_exact_atc r3
    have r5 := run_exact_card_gpo r4
    have r6 := run_exact_card_rrp r5
    have r7 := run_exact_card_read r6
    have r8 := run_exact_card_key r7
    have r9 := run_exact_card_open r8
    have r10 := run_exact_card_hash r9
    have r11 := run_exact_terminal_keys r10
    have r12 := run_exact_terminal_gpo_response r11
    have r13 := run_exact_terminal_rrp r12
    have r14 := run_exact_terminal_read r13
    have r15 := run_exact_terminal_records r14
    have r16 := run_exact_terminal_generate r15
    have r17 := run_exact_terminal_x r16
    have r18 := run_exact_receive_ac r17
    have r19 := run_exact_process_send r18
    have r20 := run_exact_commit r19
    have r21 := run_exact_decline r20
    simpa [cexTrace, List.append_assoc] using r21

def pubCode (c : String) : Nat :=
  if c = "CA" then 1 else if c = "Issuer" then 2 else if c = "Terminal" then 3 else
  if c = "Card" then 4 else if c = "NoCopyIAD" then 5 else if c = "CopyIAD" then 6 else
  if c = "NoCVM" then 7 else if c = "OnlinePIN" then 8 else if c = "ODCVM" then 9 else
  if c = "amount" then 10 else if c = "Amount" then 11 else if c = "BadAC" then 12 else
  if c = "NoLocalAuth" then 13 else if c = "Low" then 14 else if c = "C8" then 15 else 0
def vZero : Nat → Bool := fun _ => false
def vBit (n : Nat) : Nat → Bool := fun m => m == n
def vXor (x y : Nat → Bool) : Nat → Bool := fun n => xor (x n) (y n)
def vPair (x y : Nat → Bool) : Nat → Bool := fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)
def vFst (x : Nat → Bool) : Nat → Bool := fun n => x (2 * n)
def vSnd (x : Nat → Bool) : Nat → Bool := fun n => x (2 * n + 1)
def vArg0 (xs : List (Nat → Bool)) : Nat → Bool := xs.headD vZero
def vArg1 (xs : List (Nat → Bool)) : Nat → Bool := xs.tail.headD vZero
open Classical in
noncomputable def cFn (f : FunctionSymbol) (xs : List (Nat → Bool)) : Nat → Bool :=
  if f.name = "pair" then vPair (vArg0 xs) (vArg1 xs)
  else if f.name = "fst" then vFst (vArg0 xs)
  else if f.name = "snd" then vSnd (vArg0 xs)
  else if f.name = "verify" then vBit 999
  else if f.name = "sign" then vArg0 xs
  else if f.name = "aenc" then vArg0 xs
  else if f.name = "adec" then vArg0 xs
  else if f.name = "senc" then vArg0 xs
  else if f.name = "sdec" then vArg0 xs
  else if f.name = "xor" then vXor (vArg0 xs) (vArg1 xs)
  else if f.name = "mult" then vXor (vArg0 xs) (vArg1 xs)
  else if f.name = "inv" then vArg0 xs
  else if f.name = "exp" then if vArg0 xs = vZero then vZero else vArg0 xs
  else if f.name = "true" then vBit 999
  else vZero
noncomputable def cModel : Model where
  V := Nat → Bool
  const
    | .pub c => vBit (pubCode c)
    | .fresh c => vBit (100 + pubCode c)
    | .time _ => vZero
  fn := cFn

theorem cModel_const : ∀ c : Const, cModel.const c = (match c with | .pub s => vBit (pubCode s) | .fresh s => vBit (100 + pubCode s) | .time _ => vZero) := by
  intro c
  cases c <;> rfl

theorem vArg1_two : ∀ (x y : Nat → Bool) (xs : List (Nat → Bool)), vArg1 (x :: y :: xs) = y := by
  intro x y xs
  rfl

theorem vArg0_cons : ∀ (x : Nat → Bool) (xs : List (Nat → Bool)), vArg0 (x :: xs) = x := by
  intro x xs
  rfl

theorem cModel_fn : ∀ (f : FunctionSymbol) (xs : List (Nat → Bool)), cModel.fn f xs = cFn f xs := by
  intro f xs
  rfl

theorem cModel_sound : cModel.Satisfies thy.equations := by
  intro e he ρ
  change (Var → (Nat → Bool)) at ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [cModel, Model.eval, Model.evalList, cFn]
  all_goals try simp only [List.head?_cons, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  all_goals funext n
  all_goals simp [vPair, vFst, vSnd, vArg0_cons, vArg1_two, vXor, vZero, vBit, pubCode,
    Nat.mul_mod_right, Nat.mul_div_right, Nat.add_mod]
  all_goals try split_ifs <;> simp_all [vZero, vXor, vArg0_cons, vArg1_two]
  all_goals try split_ifs <;> simp_all [vZero, vXor, vArg0_cons, vArg1_two]
  all_goals try simp [Bool.xor_comm]
  all_goals try (congr 1; omega)

def onceCardT : Term := pairT panT (pairT atcFreshT (pubT "Card"))
def onceAmountT : Term := pairT amountT (pubT "Amount")

theorem pub_not_eqE : ∀ (a b : String), pubCode a ≠ pubCode b → ¬ EqE thy.equations thy.sig (pubT a) (pubT b) := by
  intro a b hab
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro he
  have hx := congrFun he (pubCode a)
  simp [cModel, Model.eval, pubT, vBit] at hx
  exact hab (by simpa using hx)

def odcvmT : Term := pubT "ODCVM"
def correctMACA : Term := macT (fT mkT atcFreshT) (pairT xT (pairT aipT (pairT atcFreshT (pubT "0000"))))
def iadA : Term := pairT aipT (pairT atcFreshT (pubT "0000"))
def transactionA : Term := pairT panT (pairT aipT (pairT odcvmT (pairT xT (pairT atcFreshT (pairT correctMACA (pairT iadA (pubT "C8")))))))
def transactionCardA : Term := pairT panT (pairT aipT (pairT (pubT "NoCVM") (pairT xT (pairT atcFreshT (pairT correctMACA (pairT iadA (pubT "C8")))))))
def substTerminalGenerateA : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"PAN", .fresh⟩, panT), (⟨"Issuer", .pub⟩, issuerT), (⟨"CA", .pub⟩, caT), (⟨"AIP", .msg⟩, aipT), (⟨"pubkIssuer", .msg⟩, pubkIssuerT), (⟨"UN", .msg⟩, unT), (⟨"SKc", .msg⟩, skcT), (⟨"SKi", .msg⟩, skiT), (⟨"expDate", .msg⟩, expDateT), (⟨"DRRE", .msg⟩, drreT), (⟨"amount", .pub⟩, amountT), (⟨"value", .msg⟩, pubT "Low"), (⟨"acType", .msg⟩, pubT "TC"), (⟨"CVM", .msg⟩, odcvmT)]
def terminalSentGenerateFactA : Fact := ⟨⟨"Terminal_Sent_GenerateAC_C8", false, 13⟩, [terminalT, panT, issuerT, caT, xT, aipT, pubkIssuerT, pubT "TC", odcvmT, skcT, skiT, expDateT, drreT]⟩
def sA14 : List Fact := (sT13C ++ bGenerateAcIn.deriv).erase terminalReadyCryptoFact ++ [outFact generateACT, terminalSentGenerateFactA]
def sA15 : List Fact := sA14.erase (outFact generateACT) ++ [kFact generateACT]
def sA16 : List Fact := sA15 ++ [kFact (pairT (pubT "TC") xT)]
def sA17 : List Fact := sA16 ++ [kFact xT]
def actsGenerateA : List Fact := [⟨⟨"ValidCVM", false, 1⟩, [odcvmT]⟩]
def trTerminalGenerateA : List (List Fact) := [actsAmount] ++ List.replicate bGenerateAcIn.deriv.length [] ++ [[kFact bGenerateAcIn.eval]] ++ [actsGenerateA]
def substCardGenerateA : Subst := Subst.ofList [(⟨"PAN", .fresh⟩, panT), (⟨"ATC", .msg⟩, atcFreshT), (⟨"SKc", .msg⟩, skcC), (⟨"SKi", .msg⟩, skiC), (⟨"TRRE", .msg⟩, unT), (⟨"DRRE", .msg⟩, drreCT), (⟨"AIP_Data1", .msg⟩, pubT "NoLocalAuth"), (⟨"MK", .fresh⟩, mkT), (⟨"Issuer", .pub⟩, issuerT), (⟨"expDate", .msg⟩, expDateT), (⟨"Cert", .msg⟩, certCardTC), (⟨"CID", .msg⟩, pubT "TC"), (⟨"amount", .msg⟩, amountT), (⟨"country", .msg⟩, pubT "Switzerland"), (⟨"TVR", .msg⟩, pubT "TVR"), (⟨"currecy", .msg⟩, pubT "CHF"), (⟨"date", .msg⟩, pubT "YYMMDD"), (⟨"type", .msg⟩, pubT "Purchase"), (⟨"CVMR", .msg⟩, pubT "NoCVM"), (⟨"TRMD", .msg⟩, pubT "NoCVM")]

noncomputable def cardOutFactA0 : Fact := Classical.choose (Multiset.card_eq_one.mp (by decide : rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8.concs.card = 1))
noncomputable def cardOutFactA : Fact := Fact.subst substCardGenerateA cardOutFactA0
noncomputable def cardAcOutA : Term := cardOutFactA.args.headD (pubT "")
def termTail : Term → Term
  | .app _ [_, b] => b
  | t => t
noncomputable def cardRest1A : Term := termTail cardAcOutA
noncomputable def cardRest2A : Term := termTail cardRest1A
noncomputable def cardRest3A : Term := termTail cardRest2A
noncomputable def cardRest4A : Term := termTail cardRest3A
noncomputable def sA18 : List Fact := (sA17 ++ [inFact generateACT]).erase cardReadyFact ++ [cardOutFactA]
noncomputable def sA19 : List Fact := sA18.erase cardOutFactA ++ [kFact cardAcOutA]
noncomputable def sA20 : List Fact := sA19 ++ [kFact cardRest1A]
noncomputable def sA21 : List Fact := sA20 ++ [kFact cardRest2A]
noncomputable def sA22 : List Fact := sA21 ++ [kFact cardRest3A]
noncomputable def sA23 : List Fact := sA22 ++ [kFact correctMACA]

theorem cardOutFactA0_spec : rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8.concs = {cardOutFactA0} := by
  exact Classical.choose_spec (Multiset.card_eq_one.mp (by decide : rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8.concs.card = 1))

theorem cardOutFactA_eq : cardOutFactA = outFact cardAcOutA := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardOutFactA, cardAcOutA, ← h, outFact, Fact.subst]

theorem cardAcOutA_eq : cardAcOutA = pairT (pubT "TC") cardRest1A := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardAcOutA, cardRest1A, cardOutFactA, ← h, termTail, pairT, fn2T, Fact.subst, substCardGenerateA]

theorem cardRest1A_eq : cardRest1A = pairT atcFreshT cardRest2A := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardAcOutA, cardRest1A, cardRest2A, cardOutFactA, ← h, termTail, pairT, fn2T, Fact.subst, substCardGenerateA, atcFreshT, frT]

theorem cardRest3A_eq : cardRest3A = pairT correctMACA cardRest4A := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardAcOutA, cardRest1A, cardRest2A, cardRest3A, cardRest4A, cardOutFactA, ← h, termTail, correctMACA, macT, fT, xT, aipT, pairT, fn2T, pubT, frT, mkT, atcFreshT, amountT, unT, Fact.subst, substCardGenerateA]

theorem cardRest2A_eq : cardRest2A = pairT (pubT "NoCVM") cardRest3A := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardAcOutA, cardRest1A, cardRest2A, cardRest3A, cardOutFactA, ← h, termTail, pairT, fn2T, Fact.subst, substCardGenerateA]

def prefixA : List (List Fact) := trCA ++ trIssuer ++ trCardCreate ++ trRecords ++ trATC ++ trCardGpo ++ trCardRrp ++ trCardRead ++ trCardKey ++ trCardOpen ++ trCardHash ++ trTerminalKeys ++ trTerminalGpoResp ++ trTerminalRrp ++ trTerminalRead ++ trTerminalRecords
def trCardGenerateA : List (List Fact) := [[kFact generateACT]] ++ [[⟨⟨"SupportedCVM", false, 2⟩, [panT, pubT "NoCVM"]⟩, ⟨⟨"Running", false, 3⟩, [panT, terminalT, pairT (pubT "Card") (pairT terminalT transactionCardA)]⟩, ⟨⟨"Running", false, 3⟩, [panT, issuerT, pairT (pubT "Card") (pairT issuerT transactionCardA)]⟩]]
def trCardOpenA : List (List Fact) := [[]] ++ [[]] ++ [[]] ++ [[]] ++ [[]]

theorem run_prefix_a : Run thy.equations thy.sig thy.protocol sT12C prefixA nsT7 := by
  have r0 := run_exact_ca
  have r1 := run_exact_issuer r0
  have r2 := run_exact_card_create r1
  have r3 := run_exact_records r2
  have r4 := run_exact_atc r3
  have r5 := run_exact_card_gpo r4
  have r6 := run_exact_card_rrp r5
  have r7 := run_exact_card_read r6
  have r8 := run_exact_card_key r7
  have r9 := run_exact_card_open r8
  have r10 := run_exact_card_hash r9
  have r11 := run_exact_terminal_keys r10
  have r12 := run_exact_terminal_gpo_response r11
  have r13 := run_exact_terminal_rrp r12
  have r14 := run_exact_terminal_read r13
  have r15 := run_exact_terminal_records r14
  simpa [prefixA, List.append_assoc] using r15

def bGenerateAcInA : Build := bp (Build.pub "TC") (Build.pub "ODCVM")
def sB14 : List Fact := (sT13C ++ bGenerateAcInA.deriv).erase terminalReadyCryptoFact ++ [outFact generateACT, terminalSentGenerateFactA]
def sB15 : List Fact := sB14.erase (outFact generateACT) ++ [kFact generateACT]
def sB16 : List Fact := sB15 ++ [kFact (pairT (pubT "TC") xT)]
def sB17 : List Fact := sB16 ++ [kFact xT]
def trTerminalGenerateB : List (List Fact) := [actsAmount] ++ List.replicate bGenerateAcInA.deriv.length [] ++ [[kFact bGenerateAcInA.eval]] ++ [actsGenerateA]
noncomputable def sB18 : List Fact := (sB17 ++ [inFact generateACT]).erase cardReadyFact ++ [cardOutFactA]
noncomputable def sB19 : List Fact := sB18.erase cardOutFactA ++ [kFact cardAcOutA]
noncomputable def sB20 : List Fact := sB19 ++ [kFact cardRest1A]
noncomputable def sB21 : List Fact := sB20 ++ [kFact cardRest2A]
noncomputable def sB22 : List Fact := sB21 ++ [kFact cardRest3A]
noncomputable def sB23 : List Fact := sB22 ++ [kFact correctMACA]

def xB : Term := pairT amountT (pairT (pubT "Switzerland") (pairT (pubT "TVR") (pairT (pubT "CHF") (pairT (pubT "YYMMDD") (pairT (pubT "Purchase") (pairT unT (pairT odcvmT odcvmT)))))))
def generateACB : Term := pairT (pubT "GENERATE_AC") (pairT (pubT "TC") xB)
def correctMACB : Term := macT (fT mkT atcFreshT) (pairT xB (pairT aipT (pairT atcFreshT (pubT "0000"))))
def transactionB : Term := pairT panT (pairT aipT (pairT (pubT "NoCVM") (pairT xB (pairT atcFreshT (pairT correctMACB (pairT iadA (pubT "C8")))))))
def transactionCardB : Term := pairT panT (pairT aipT (pairT odcvmT (pairT xB (pairT atcFreshT (pairT correctMACB (pairT iadA (pubT "C8")))))))
def terminalSentGenerateFactB : Fact := ⟨⟨"Terminal_Sent_GenerateAC_C8", false, 13⟩, [terminalT, panT, issuerT, caT, xB, aipT, pubkIssuerT, pubT "TC", odcvmT, skcT, skiT, expDateT, drreT]⟩
def sC14 : List Fact := (sT13C ++ bGenerateAcInA.deriv).erase terminalReadyCryptoFact ++ [outFact generateACB, terminalSentGenerateFactB]
def sC15 : List Fact := sC14.erase (outFact generateACB) ++ [kFact generateACB]
def sC16 : List Fact := sC15 ++ [kFact (pairT (pubT "TC") xB)]
def sC17 : List Fact := sC16 ++ [kFact xB]
def substCardGenerateB : Subst := Subst.ofList [(⟨"PAN", .fresh⟩, panT), (⟨"ATC", .msg⟩, atcFreshT), (⟨"SKc", .msg⟩, skcC), (⟨"SKi", .msg⟩, skiC), (⟨"TRRE", .msg⟩, unT), (⟨"DRRE", .msg⟩, drreCT), (⟨"AIP_Data1", .msg⟩, pubT "NoLocalAuth"), (⟨"MK", .fresh⟩, mkT), (⟨"Issuer", .pub⟩, issuerT), (⟨"expDate", .msg⟩, expDateT), (⟨"Cert", .msg⟩, certCardTC), (⟨"CID", .msg⟩, pubT "TC"), (⟨"amount", .msg⟩, amountT), (⟨"country", .msg⟩, pubT "Switzerland"), (⟨"TVR", .msg⟩, pubT "TVR"), (⟨"currecy", .msg⟩, pubT "CHF"), (⟨"date", .msg⟩, pubT "YYMMDD"), (⟨"type", .msg⟩, pubT "Purchase"), (⟨"CVMR", .msg⟩, odcvmT), (⟨"TRMD", .msg⟩, odcvmT)]
noncomputable def cardOutFactB : Fact := Fact.subst substCardGenerateB cardOutFactA0
noncomputable def cardAcOutB : Term := cardOutFactB.args.headD (pubT "")
noncomputable def cardRest1B : Term := termTail cardAcOutB
noncomputable def cardRest2B : Term := termTail cardRest1B
noncomputable def cardRest3B : Term := termTail cardRest2B
noncomputable def cardRest4B : Term := termTail cardRest3B
noncomputable def sC18 : List Fact := (sC17 ++ [inFact generateACB]).erase cardReadyFact ++ [cardOutFactB]
noncomputable def sC19 : List Fact := sC18.erase cardOutFactB ++ [kFact cardAcOutB]
noncomputable def sC20 : List Fact := sC19 ++ [kFact cardRest1B]
noncomputable def sC21 : List Fact := sC20 ++ [kFact cardRest2B]
noncomputable def sC22 : List Fact := sC21 ++ [kFact cardRest3B]
noncomputable def sC23 : List Fact := sC22 ++ [kFact correctMACB]
def trCardGenerateB : List (List Fact) := [[kFact generateACB]] ++ [[⟨⟨"SupportedCVM", false, 2⟩, [panT, odcvmT]⟩, ⟨⟨"Running", false, 3⟩, [panT, terminalT, pairT (pubT "Card") (pairT terminalT transactionCardB)]⟩, ⟨⟨"Running", false, 3⟩, [panT, issuerT, pairT (pubT "Card") (pairT issuerT transactionCardB)]⟩]]

theorem run_terminal_generate_c : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT12C tr nsT7 → Run thy.equations thy.sig thy.protocol sC17 (tr ++ trTerminalGenerateB ++ trTerminalX) nsT7 := by
  intro tr h
  have r0 := by
    apply Run.step_exact rule_Generate_Amount_Low substAmount sT12C h
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT13C) (acts := actsAmount)
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substAmount, amountT, pubT]
    · decide
    · decide
    · rfl
    · decide
  have hg : bGenerateAcInA.Good thy.sig sT13C := by simp [Build.Good, bGenerateAcInA, bp, thy]
  have rb := run_build bGenerateAcInA r0 (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bGenerateAcInA hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bGenerateAcInA.eval he.1 he.2.1 he.2.2 rb.2
  have r2 := by
    apply Run.step_exact rule_Terminal_Sends_GenerateAC_C8 substTerminalGenerateA
      ((sT13C ++ bGenerateAcInA.deriv).erase terminalReadyCryptoFact) ri
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sC14) (acts := actsGenerateA)
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substTerminalGenerateA, terminalT, panT, issuerT, caT,
        aipT, pubkIssuerT, pkT, privIssuerT, unT, skcT, skiT, kdfcT, kdfiT, qtT, expT,
        gT, dtT, expDateT, drreT, amountT, odcvmT, pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  have r3 := run_md_out r2 (Theory.md_mem_allRules (MD.out_mem _)) generateACB
    (by simp [generateACB, xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by simp [Term.wellSorted, thy, generateACB, xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by decide) (by decide)
  have r4 := run_snd_thy (pubT "GENERATE_AC") (pairT (pubT "TC") xB) r3
    (by simp [pubT]) (by simp [xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by decide) (by decide) (by decide)
  have r5 := run_snd_thy (pubT "TC") xB r4
    (by simp [pubT]) (by simp [xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by decide) (by decide) (by decide)
  simpa [trTerminalGenerateB, trTerminalX, sC17, sC16, sC15, List.append_assoc] using r5

theorem cardOutFactB_eq : cardOutFactB = outFact cardAcOutB := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardOutFactB, cardAcOutB, ← h, outFact, Fact.subst]

theorem cardRest1B_eq : cardRest1B = pairT atcFreshT cardRest2B := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardAcOutB, cardRest1B, cardRest2B, cardOutFactB, ← h, termTail, pairT, fn2T, Fact.subst, substCardGenerateB, atcFreshT, frT]

theorem cardAcOutB_eq : cardAcOutB = pairT (pubT "TC") cardRest1B := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardAcOutB, cardRest1B, cardOutFactB, ← h, termTail, pairT, fn2T, Fact.subst, substCardGenerateB]

theorem cardRest3B_eq : cardRest3B = pairT correctMACB cardRest4B := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardAcOutB, cardRest1B, cardRest2B, cardRest3B, cardRest4B, cardOutFactB, ← h, termTail, correctMACB, macT, fT, xB, aipT, pairT, fn2T, pubT, frT, mkT, atcFreshT, amountT, unT, odcvmT, Fact.subst, substCardGenerateB]

theorem cardRest2B_eq : cardRest2B = pairT odcvmT cardRest3B := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardAcOutB, cardRest1B, cardRest2B, cardRest3B, cardOutFactB, ← h, termTail, pairT, fn2T, Fact.subst, substCardGenerateB, odcvmT]

def actsCardGenerateB : List Fact := [⟨⟨"SupportedCVM", false, 2⟩, [panT, odcvmT]⟩, ⟨⟨"Running", false, 3⟩, [panT, terminalT, pairT (pubT "Card") (pairT terminalT transactionCardB)]⟩, ⟨⟨"Running", false, 3⟩, [panT, issuerT, pairT (pubT "Card") (pairT issuerT transactionCardB)]⟩]

def unKSubst : Subst := Subst.ofList [(⟨"x.0", .fresh⟩, unT)]
def bCardRrpInU : Build := bp (Build.pub "EXCHANGE_RELAY_RESISTANCE_DATA") (Build.known unT)
def cardErrdStateFactU : Fact := ⟨⟨"Card_Responded_To_ERRD_C8", false, 6⟩, [panT, atcFreshT, skcC, skiC, unT, drreCT]⟩
def cardReadyFactU : Fact := ⟨⟨"Card_Ready_For_Cryptogram_C8", false, 6⟩, [panT, atcFreshT, skcC, skiC, unT, drreCT]⟩
def sCardRrpU : List Fact := ((sCardGpoC ++ [kFact unT]) ++ [frFact drreCT] ++ bCardRrpInU.deriv).erase cardGpoStateFact ++ [cardErrdStateFactU, outFact (pairT drreCT (pubT "Timing_Data"))]
def sCardReadyU : List Fact := (sCardRrpU ++ bReadRecordIn.deriv).erase cardErrdStateFactU ++ [outFact cardRecordsTC, cardReadyFactU]
def nsCardRrpU : List Term := drreCT :: unT :: nsCardGpo
def sD0U : List Fact := sCardReadyU.erase (outFact cardGpoT) ++ [kFact cardGpoT]
def sD1U : List Fact := sD0U ++ [kFact cardTail1T]
def sD2U : List Fact := sD1U ++ [kFact cardTail2T]
def sD3U : List Fact := sD2U ++ [kFact qcT]
def sD4U : List Fact := sD3U ++ bSkcC.deriv
def sD5U : List Fact := sD4U.erase (outFact cardRecordsTC) ++ [kFact cardRecordsTC]
def sD6U : List Fact := sD5U ++ [kFact (sencT prTC skcC)]
def sD7U : List Fact := sD6U ++ [kFact urT]
def sD8U : List Fact := sD7U ++ [kFact prTC]
def sD9U : List Fact := sD8U ++ [kFact prTailT]
def sD10U : List Fact := sD9U ++ [kFact certCardTC]
def sD11U : List Fact := sD10U ++ [kFact certCardDataC]
def sD12U : List Fact := sD11U ++ [kFact hashPairT]
def sD13U : List Fact := sD12U ++ [kFact hashT]
def sT0U : List Fact := sD13U ++ [outFact gpoT, terminalSentGpoFact, terminalMayFact]
def nsT0U : List Term := dtT :: nsCardRrpU
def sT1U : List Fact := sT0U.erase (outFact gpoT) ++ [kFact gpoT]
def sT2U : List Fact := sT1U ++ [kFact qtT]
def sT3U : List Fact := sT2U ++ bSkcT.deriv
def sT4U : List Fact := sT3U ++ bSkiT.deriv
def sT5U : List Fact := sT4U ++ bGpoResp.deriv
def sT6U : List Fact := sT5U.erase terminalSentGpoFact ++ [terminalReceivedGpoFact]
def sT7U : List Fact := sT6U.erase terminalReceivedGpoFact ++ [outFact errdT, terminalSentErrdFact]
def sT8U : List Fact := sT7U.erase (outFact errdT) ++ [kFact errdT]
def sT9U : List Fact := sT8U ++ [kFact unT]
def sT10U : List Fact := (sT9U ++ bDrreIn.deriv).erase terminalSentErrdFact ++ [outFact readRecordT, terminalSentReadFact]
def sT11U : List Fact := sT10U ++ bRecordsC.deriv
def sT12U : List Fact := sT11U.erase terminalSentReadFact ++ [terminalReadyCryptoFact]
def sT13U : List Fact := sT12U ++ [valueFact]
def sC14U : List Fact := (sT13U ++ bGenerateAcInA.deriv).erase terminalReadyCryptoFact ++ [outFact generateACB, terminalSentGenerateFactB]
def sC15U : List Fact := sC14U.erase (outFact generateACB) ++ [kFact generateACB]
def sC16U : List Fact := sC15U ++ [kFact (pairT (pubT "TC") xB)]
def sC17U : List Fact := sC16U ++ [kFact xB]
noncomputable def sC18U : List Fact := (sC17U ++ [inFact generateACB]).erase cardReadyFactU ++ [cardOutFactB]
noncomputable def sC19U : List Fact := sC18U.erase cardOutFactB ++ [kFact cardAcOutB]
noncomputable def sC20U : List Fact := sC19U ++ [kFact cardRest1B]
noncomputable def sC21U : List Fact := sC20U ++ [kFact cardRest2B]
noncomputable def sC22U : List Fact := sC21U ++ [kFact cardRest3B]
noncomputable def sC23U : List Fact := sC22U ++ [kFact correctMACB]
def trCardRrpU : List (List Fact) := [[]] ++ [[]] ++ List.replicate bCardRrpInU.deriv.length [] ++ [[kFact bCardRrpInU.eval]] ++ [[]] ++ [[⟨⟨"FastPhaseAction", false, 1⟩, [panT]⟩]]
def trTerminalRrpU : List (List Fact) := [actsTerminalRRP] ++ [[]] ++ [[]]
def prefixU : List (List Fact) := trCA ++ trIssuer ++ trCardCreate ++ trRecords ++ trATC ++ trCardGpo ++ trCardRrpU ++ trCardRead ++ trCardKey ++ trCardOpen ++ trCardHash ++ trTerminalKeys ++ trTerminalGpoResp ++ trTerminalRrpU ++ trTerminalRead ++ trTerminalRecords

def substCardRRPU : Subst := Subst.ofList [(⟨"PAN", .fresh⟩, panT), (⟨"ATC", .msg⟩, atcFreshT), (⟨"SKc", .msg⟩, skcC), (⟨"SKi", .msg⟩, skiC), (⟨"TRRE", .msg⟩, unT), (⟨"DRRE", .fresh⟩, drreCT)]
def substCardReadU : Subst := Subst.ofList [(⟨"PAN", .fresh⟩, panT), (⟨"ATC", .msg⟩, atcFreshT), (⟨"SKc", .msg⟩, skcC), (⟨"SKi", .msg⟩, skiC), (⟨"TRRE", .msg⟩, unT), (⟨"DRRE", .msg⟩, drreCT), (⟨"AIP", .msg⟩, aipT), (⟨"protectedRecords", .msg⟩, prTC), (⟨"unprotectedRecords", .msg⟩, urT)]

theorem run_card_read_u : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardRrpU tr nsCardRrpU → Run thy.equations thy.sig thy.protocol sCardReadyU (tr ++ trCardRead) nsCardRrpU := by
  intro tr h
  have hg : bReadRecordIn.Good thy.sig sCardRrpU := by simp [Build.Good, bReadRecordIn, bp, thy]
  have rb := run_build bReadRecordIn h (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bReadRecordIn hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bReadRecordIn.eval he.1 he.2.1 he.2.2 rb.2
  have r0 := by
    apply Run.step_exact rule_Card_Responds_To_ReadRecord_C8 substCardReadU
      ((sCardRrpU ++ bReadRecordIn.deriv).erase cardErrdStateFactU) ri
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardReadyU) (acts := [])
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substCardReadU, panT, atcFreshT, skcC, skiC, kdfcT, kdfiT,
        qcT, expT, gT, rcT, dcT, unT, drreCT, aipT, prTC, certCardTC, certCardDataC,
        hashT, hT, expDateT, privIssuerT, signT, urT, caT, certIssuerT, certIssuerData,
        issuerT, pubkIssuerT, pkT, privCAT, pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  simpa [trCardRead, List.append_assoc] using r0

def sCardRrpV : List Fact := sCardRrpU.erase (frFact drreCT)
def sCardReadyV : List Fact := sCardReadyU.erase (frFact drreCT)
def sD0V : List Fact := sD0U.erase (frFact drreCT)
def sD1V : List Fact := sD1U.erase (frFact drreCT)
def sD2V : List Fact := sD2U.erase (frFact drreCT)
def sD3V : List Fact := sD3U.erase (frFact drreCT)
def sD4V : List Fact := sD4U.erase (frFact drreCT)
def sD5V : List Fact := sD5U.erase (frFact drreCT)
def sD6V : List Fact := sD6U.erase (frFact drreCT)
def sD7V : List Fact := sD7U.erase (frFact drreCT)
def sD8V : List Fact := sD8U.erase (frFact drreCT)
def sD9V : List Fact := sD9U.erase (frFact drreCT)
def sD10V : List Fact := sD10U.erase (frFact drreCT)
def sD11V : List Fact := sD11U.erase (frFact drreCT)
def sD12V : List Fact := sD12U.erase (frFact drreCT)
def sD13V : List Fact := sD13U.erase (frFact drreCT)
def sT0V : List Fact := sT0U.erase (frFact drreCT)
def sT1V : List Fact := sT1U.erase (frFact drreCT)
def sT2V : List Fact := sT2U.erase (frFact drreCT)
def sT3V : List Fact := sT3U.erase (frFact drreCT)
def sT4V : List Fact := sT4U.erase (frFact drreCT)
def sT5V : List Fact := sT5U.erase (frFact drreCT)
def sT6V : List Fact := sT6U.erase (frFact drreCT)
def sT7V : List Fact := sT7U.erase (frFact drreCT)
def sT8V : List Fact := sT8U.erase (frFact drreCT)
def sT9V : List Fact := sT9U.erase (frFact drreCT)
def sT10V : List Fact := sT10U.erase (frFact drreCT)
def sT11V : List Fact := sT11U.erase (frFact drreCT)
def sT12V : List Fact := sT12U.erase (frFact drreCT)
def sT13V : List Fact := sT13U.erase (frFact drreCT)
def sC14V : List Fact := sC14U.erase (frFact drreCT)
def sC15V : List Fact := sC15U.erase (frFact drreCT)
def sC16V : List Fact := sC16U.erase (frFact drreCT)
def sC17V : List Fact := sC17U.erase (frFact drreCT)
noncomputable def sC18V : List Fact := (sC17V ++ [inFact generateACB]).erase cardReadyFactU ++ [cardOutFactB]
noncomputable def sC19V : List Fact := sC18V.erase cardOutFactB ++ [kFact cardAcOutB]
noncomputable def sC20V : List Fact := sC19V ++ [kFact cardRest1B]
noncomputable def sC21V : List Fact := sC20V ++ [kFact cardRest2B]
noncomputable def sC22V : List Fact := sC21V ++ [kFact cardRest3B]
noncomputable def sC23V : List Fact := sC22V ++ [kFact correctMACB]

theorem run_card_read_v : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardRrpV tr nsCardRrpU → Run thy.equations thy.sig thy.protocol sCardReadyV (tr ++ trCardRead) nsCardRrpU := by
  intro tr h
  have hg : bReadRecordIn.Good thy.sig sCardRrpV := by simp [Build.Good, bReadRecordIn, bp, thy]
  have rb := run_build bReadRecordIn h (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bReadRecordIn hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bReadRecordIn.eval he.1 he.2.1 he.2.2 rb.2
  have r0 := by
    apply Run.step_exact rule_Card_Responds_To_ReadRecord_C8 substCardReadU
      ((sCardRrpV ++ bReadRecordIn.deriv).erase cardErrdStateFactU) ri
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardReadyV) (acts := [])
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substCardReadU, panT, atcFreshT, skcC, skiC, kdfcT, kdfiT,
        qcT, expT, gT, rcT, dcT, unT, drreCT, aipT, prTC, certCardTC, certCardDataC,
        hashT, hT, expDateT, privIssuerT, signT, urT, caT, certIssuerT, certIssuerData,
        issuerT, pubkIssuerT, pkT, privCAT, pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  simpa [trCardRead, sCardReadyV, sCardReadyU, sCardRrpV, sCardRrpU, List.append_assoc] using r0

theorem run_card_rrp_v : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardGpoC tr nsCardGpo → Run thy.equations thy.sig thy.protocol sCardRrpV (tr ++ trCardRrpU) nsCardRrpU := by
  intro tr h
  have ru := h.freshValue "UN" (by decide)
  have rk := by
    apply Run.step_exact MD.fresh unKSubst sCardGpoC ru
      (Theory.md_mem_allRules (MD.fresh_mem _)) (S' := sCardGpoC ++ [kFact unT]) (acts := [])
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, unKSubst, unT, frT]
    · decide
    · decide
    · rfl
    · decide
  have hg : bCardRrpInU.Good thy.sig (sCardGpoC ++ [kFact unT]) := by
    simp [Build.Good, bCardRrpInU, bp, thy, unT, frT]
  have rb := run_build bCardRrpInU rk (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bCardRrpInU hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bCardRrpInU.eval he.1 he.2.1 he.2.2 rb.2
  have rd := ri.freshValue "DRRE_C" (by decide)
  have r0 := by
    apply Run.step_exact rule_Card_Responds_To_RRP_C8 substCardRRPU
      (((sCardGpoC ++ [kFact unT]) ++ bCardRrpInU.deriv).erase cardGpoStateFact) rd
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardRrpV)
      (acts := [⟨⟨"FastPhaseAction", false, 1⟩, [panT]⟩])
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substCardRRPU, panT, atcFreshT, skcC, skiC, kdfcT, kdfiT,
        qcT, expT, gT, rcT, dcT, unT, drreCT, pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  simpa [trCardRrpU, nsCardRrpU, unT, drreCT, frT, sCardRrpV, sCardRrpU, List.append_assoc] using r0

def sCardRrpW : List Fact := ((sCardGpoC ++ [kFact unT]) ++ bCardRrpInU.deriv).erase cardGpoStateFact ++ [cardErrdStateFactU, outFact (pairT drreCT (pubT "Timing_Data"))]
def sCardReadyW : List Fact := (sCardRrpW ++ bReadRecordIn.deriv).erase cardErrdStateFactU ++ [outFact cardRecordsTC, cardReadyFactU]
def sD0W : List Fact := sCardReadyW.erase (outFact cardGpoT) ++ [kFact cardGpoT]
def sD1W : List Fact := sD0W ++ [kFact cardTail1T]
def sD2W : List Fact := sD1W ++ [kFact cardTail2T]
def sD3W : List Fact := sD2W ++ [kFact qcT]
def sD4W : List Fact := sD3W ++ bSkcC.deriv
def sD5W : List Fact := sD4W.erase (outFact cardRecordsTC) ++ [kFact cardRecordsTC]
def sD6W : List Fact := sD5W ++ [kFact (sencT prTC skcC)]
def sD7W : List Fact := sD6W ++ [kFact urT]
def sD8W : List Fact := sD7W ++ [kFact prTC]
def sD9W : List Fact := sD8W ++ [kFact prTailT]
def sD10W : List Fact := sD9W ++ [kFact certCardTC]
def sD11W : List Fact := sD10W ++ [kFact certCardDataC]
def sD12W : List Fact := sD11W ++ [kFact hashPairT]
def sD13W : List Fact := sD12W ++ [kFact hashT]
def sT0W : List Fact := sD13W ++ [outFact gpoT, terminalSentGpoFact, terminalMayFact]
def sT1W : List Fact := sT0W.erase (outFact gpoT) ++ [kFact gpoT]
def sT2W : List Fact := sT1W ++ [kFact qtT]
def sT3W : List Fact := sT2W ++ bSkcT.deriv
def sT4W : List Fact := sT3W ++ bSkiT.deriv
def sT5W : List Fact := sT4W ++ bGpoResp.deriv
def sT6W : List Fact := sT5W.erase terminalSentGpoFact ++ [terminalReceivedGpoFact]
def sT7W : List Fact := sT6W.erase terminalReceivedGpoFact ++ [outFact errdT, terminalSentErrdFact]
def sT8W : List Fact := sT7W.erase (outFact errdT) ++ [kFact errdT]
def sT9W : List Fact := sT8W ++ [kFact unT]
def sT10W : List Fact := (sT9W ++ bDrreIn.deriv).erase terminalSentErrdFact ++ [outFact readRecordT, terminalSentReadFact]
def sT11W : List Fact := sT10W ++ bRecordsC.deriv
def sT12W : List Fact := sT11W.erase terminalSentReadFact ++ [terminalReadyCryptoFact]
def sT13W : List Fact := sT12W ++ [valueFact]
def sC14W : List Fact := (sT13W ++ bGenerateAcInA.deriv).erase terminalReadyCryptoFact ++ [outFact generateACB, terminalSentGenerateFactB]
def sC15W : List Fact := sC14W.erase (outFact generateACB) ++ [kFact generateACB]
def sC16W : List Fact := sC15W ++ [kFact (pairT (pubT "TC") xB)]
def sC17W : List Fact := sC16W ++ [kFact xB]
noncomputable def sC18W : List Fact := (sC17W ++ [inFact generateACB]).erase cardReadyFactU ++ [cardOutFactB]
noncomputable def sC19W : List Fact := sC18W.erase cardOutFactB ++ [kFact cardAcOutB]
noncomputable def sC20W : List Fact := sC19W ++ [kFact cardRest1B]
noncomputable def sC21W : List Fact := sC20W ++ [kFact cardRest2B]
noncomputable def sC22W : List Fact := sC21W ++ [kFact cardRest3B]
noncomputable def sC23W : List Fact := sC22W ++ [kFact correctMACB]

theorem run_card_rrp_w : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardGpoC tr nsCardGpo → Run thy.equations thy.sig thy.protocol sCardRrpW (tr ++ trCardRrpU) nsCardRrpU := by
  intro tr h
  have hw : sCardRrpV = sCardRrpW := by decide
  rw [← hw]
  exact run_card_rrp_v h

theorem run_card_read_w : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardRrpW tr nsCardRrpU → Run thy.equations thy.sig thy.protocol sCardReadyW (tr ++ trCardRead) nsCardRrpU := by
  intro tr h
  have hw : sCardReadyV = sCardReadyW := by decide
  rw [← hw]
  apply run_card_read_v
  have hw' : sCardRrpV = sCardRrpW := by decide
  rw [hw']
  exact h

theorem run_card_key_w : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardReadyW tr nsCardRrpU → Run thy.equations thy.sig thy.protocol sD4W (tr ++ trCardKey) nsCardRrpU := by
  intro tr h
  have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) cardGpoT
    (by simp [cardGpoT, aipT, qcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by simp [Term.wellSorted, thy, cardGpoT, aipT, qcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by decide) (by decide)
  have r1 := run_snd_thy aipT cardTail1T r0
    (by simp [aipT, pairT, fn2T, pubT]) (by simp [cardTail1T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by simp [Term.wellSorted, thy, aipT, pairT, fn2T, pubT])
    (by simp [Term.wellSorted, thy, cardTail1T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r2 := run_snd_thy (pubT "AFL") cardTail2T r1
    (by simp [pubT]) (by simp [cardTail2T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by simp [Term.wellSorted, pubT])
    (by simp [Term.wellSorted, thy, cardTail2T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r3 := run_fst_thy qcT cardCmcT r2
    (by simp [qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [cardCmcT, skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by simp [Term.wellSorted, thy, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [Term.wellSorted, thy, cardCmcT, skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by decide) (by decide) (by decide)
  have hg : bSkcC.Good thy.sig sD3W := by
    simp [Build.Good, bSkcC, bkdfc, Term.wellSorted, thy, qcT, expT, gT, rcT, dcT,
      pairT, fn2T, fn1T, fn0T, pubT, frT, sD3W, sD2W, sD1W, sD0W]
  have rb := run_build bSkcC r3 (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  simpa [trCardKey, sD4W, sD3W, sD2W, sD1W, sD0W, List.append_assoc] using rb.1

theorem run_card_hash_w : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD8W tr nsCardRrpU → Run thy.equations thy.sig thy.protocol sD13W (tr ++ trCardHash) nsCardRrpU := by
  intro tr h
  have r0 := run_snd_thy panT prTailT h
    (by simp [panT, frT]) (by simp [prTailT, certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, panT, frT]) (by simp [Term.wellSorted, thy, prTailT, certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r1 := run_snd_thy expDateT certCardTC r0
    (by simp [expDateT, frT]) (by simp [certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, expDateT, frT]) (by simp [Term.wellSorted, thy, certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r2 := run_fst_thy certCardDataC (signT certCardDataC privIssuerT) r1
    (by simp [certCardDataC, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, certCardDataC, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r3 := run_snd_thy (pubT "14") hashPairT r2
    (by simp [pubT]) (by simp [hashPairT, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, hashPairT, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r4 := run_fst_thy hashT (expT gT dcT) r3
    (by simp [hashT, expDateT, panT, aipT, pairT, fn2T, fn1T, hT, pubT, frT])
    (by simp [expT, gT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [Term.wellSorted, thy, hashT, expDateT, panT, aipT, pairT, fn2T, fn1T, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by decide) (by decide) (by decide)
  simpa [trCardHash, sD13W, sD12W, sD11W, sD10W, sD9W, List.append_assoc] using r4

theorem run_card_open_w : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD4W tr nsCardRrpU → Run thy.equations thy.sig thy.protocol sD8W (tr ++ trCardOpen) nsCardRrpU := by
  intro tr h
  have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) cardRecordsTC
    (by simp [cardRecordsTC, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, expDateT, panT, aipT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, cardRecordsTC, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, expDateT, panT, aipT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by decide) (by decide)
  have r1 := run_fst_thy (sencT prTC skcC) urT r0
    (by simp [prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by simp [urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
    (by simp [Term.wellSorted, thy, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
    (by decide) (by decide) (by decide)
  have r2 := run_snd_thy (sencT prTC skcC) urT r1
    (by simp [prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by simp [urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
    (by simp [Term.wellSorted, thy, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
    (by decide) (by decide) (by decide)
  have r3 := run_sdec_thy prTC skcC r2
    (by simp [prTC, certCardTC, certCardDataC, hashT, qcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [Term.wellSorted, thy, prTC, certCardTC, certCardDataC, hashT, qcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by decide) (by decide) (by decide) (by decide)
  simpa [trCardOpen, sD8W, sD7W, sD6W, sD5W, List.append_assoc] using r3

theorem run_terminal_gpo_response_w : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT4W tr nsT0U → Run thy.equations thy.sig thy.protocol sT6W (tr ++ trTerminalGpoResp) nsT0U := by
  intro tr h
  have hg : bGpoResp.Good thy.sig sT4W := by
    simp [Build.Good, bGpoResp, bAIP, bp, bg, bsenc, sT4W, sT3W, bSkcT, bkdfc,
      Build.deriv, Build.eval, Term.wellSorted, thy, skcT, kdfcT, qtT, expT, gT, dtT,
      pairT, fn2T, fn1T, fn0T, pubT, frT]
  have rb := run_build bGpoResp h (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bGpoResp hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bGpoResp.eval he.1 he.2.1 he.2.2 rb.2
  have r2 := by
    apply Run.step_exact rule_Terminal_Receives_GPO_Respondse_C8 substTerminalRecvGPO
      (sT5W.erase terminalSentGpoFact) ri (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT6W) (acts := [])
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substTerminalRecvGPO, aipT, gT, rtT, dtT, terminalT,
        pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  simpa [trTerminalGpoResp, sT5W, List.append_assoc] using r2

theorem run_terminal_keys_w : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD13W tr nsCardRrpU → Run thy.equations thy.sig thy.protocol sT4W (tr ++ trTerminalKeys) nsT0U := by
  intro tr h
  have rd := h.freshValue "dT" (by decide)
  have r0 := by
    apply Run.step_exact rule_Terminal_Sends_GPO_C8 substTerminalGPO sD13W rd
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT0W) (acts := actsTerminalGpo)
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substTerminalGPO, dtT, terminalT, frT, pubT]
    · decide
    · decide
    · rfl
    · decide
  have r1 := run_md_out r0 (Theory.md_mem_allRules (MD.out_mem _)) gpoT
    (by simp [gpoT, qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [Term.wellSorted, thy, gpoT, qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by decide) (by decide)
  have r2 := run_snd_thy (pubT "GET_PROCESSING_OPTIONS") qtT r1
    (by simp [pubT]) (by simp [qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by decide) (by decide) (by decide)
  have hg3 : bSkcT.Good thy.sig sT2W := by
    simp [Build.Good, bSkcT, bkdfc, Term.wellSorted, thy, qtT, expT, gT, dtT,
      pairT, fn2T, fn1T, fn0T, pubT, frT, sT2W, sT1W]
  have rb3 := run_build bSkcT r2 (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg3
  have hg4 : bSkiT.Good thy.sig sT3W := by
    simp [Build.Good, bSkiT, bkdfi, Term.wellSorted, thy, qtT, expT, gT, dtT,
      pairT, fn2T, fn1T, fn0T, pubT, frT, sT3W, sT2W]
  have rb4 := run_build bSkiT rb3.1 (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg4
  simpa [trTerminalKeys, nsT0U, dtT, frT, sT4W, sT3W, sT2W, sT1W, List.append_assoc] using rb4.1

def sT0X : List Fact := sCardGpoC ++ [outFact gpoT, terminalSentGpoFact, terminalMayFact]
def nsT0X : List Term := dtT :: nsCardGpo
def sT1X : List Fact := sT0X.erase (outFact gpoT) ++ [kFact gpoT]
def sT2X : List Fact := sT1X ++ [kFact qtT]
def sT3X : List Fact := sT2X ++ bSkcT.deriv
def sT4X : List Fact := sT3X ++ bSkiT.deriv
def sT5X : List Fact := sT4X ++ bGpoResp.deriv
def sT6X : List Fact := sT5X.erase terminalSentGpoFact ++ [terminalReceivedGpoFact]
def sT7X : List Fact := sT6X.erase terminalReceivedGpoFact ++ [outFact errdT, terminalSentErrdFact]
def nsT7X : List Term := unT :: nsT0X
def sT8X : List Fact := sT7X.erase (outFact errdT) ++ [kFact errdT]
def sT9X : List Fact := sT8X ++ [kFact unT]
def sCardRrpX : List Fact := (sT9X ++ bCardRrpInU.deriv).erase cardGpoStateFact ++ [cardErrdStateFactU, outFact (pairT drreCT (pubT "Timing_Data"))]
def nsCardRrpX : List Term := drreCT :: nsT7X
def sCardReadyX : List Fact := (sCardRrpX ++ bReadRecordIn.deriv).erase cardErrdStateFactU ++ [outFact cardRecordsTC, cardReadyFactU]
def sD0X : List Fact := sCardReadyX.erase (outFact cardGpoT) ++ [kFact cardGpoT]
def sD1X : List Fact := sD0X ++ [kFact cardTail1T]
def sD2X : List Fact := sD1X ++ [kFact cardTail2T]
def sD3X : List Fact := sD2X ++ [kFact qcT]
def sD4X : List Fact := sD3X ++ bSkcC.deriv
def sD5X : List Fact := sD4X.erase (outFact cardRecordsTC) ++ [kFact cardRecordsTC]
def sD6X : List Fact := sD5X ++ [kFact (sencT prTC skcC)]
def sD7X : List Fact := sD6X ++ [kFact urT]
def sD8X : List Fact := sD7X ++ [kFact prTC]
def sD9X : List Fact := sD8X ++ [kFact prTailT]
def sD10X : List Fact := sD9X ++ [kFact certCardTC]
def sD11X : List Fact := sD10X ++ [kFact certCardDataC]
def sD12X : List Fact := sD11X ++ [kFact hashPairT]
def sD13X : List Fact := sD12X ++ [kFact hashT]
def sT10X : List Fact := (sD13X ++ bDrreIn.deriv).erase terminalSentErrdFact ++ [outFact readRecordT, terminalSentReadFact]
def sT11X : List Fact := sT10X ++ bRecordsC.deriv
def sT12X : List Fact := sT11X.erase terminalSentReadFact ++ [terminalReadyCryptoFact]
def sT13X : List Fact := sT12X ++ [valueFact]
def sC14X : List Fact := (sT13X ++ bGenerateAcInA.deriv).erase terminalReadyCryptoFact ++ [outFact generateACB, terminalSentGenerateFactB]
def sC15X : List Fact := sC14X.erase (outFact generateACB) ++ [kFact generateACB]
def sC16X : List Fact := sC15X ++ [kFact (pairT (pubT "TC") xB)]
def sC17X : List Fact := sC16X ++ [kFact xB]
noncomputable def sC18X : List Fact := (sC17X ++ [inFact generateACB]).erase cardReadyFactU ++ [cardOutFactB]
noncomputable def sC19X : List Fact := sC18X.erase cardOutFactB ++ [kFact cardAcOutB]
noncomputable def sC20X : List Fact := sC19X ++ [kFact cardRest1B]
noncomputable def sC21X : List Fact := sC20X ++ [kFact cardRest2B]
noncomputable def sC22X : List Fact := sC21X ++ [kFact cardRest3B]
noncomputable def sC23X : List Fact := sC22X ++ [kFact correctMACB]
def trCardRrpX : List (List Fact) := List.replicate bCardRrpInU.deriv.length [] ++ [[kFact bCardRrpInU.eval]] ++ [[]] ++ [[⟨⟨"FastPhaseAction", false, 1⟩, [panT]⟩]]
def prefixX : List (List Fact) := trCA ++ trIssuer ++ trCardCreate ++ trRecords ++ trATC ++ trCardGpo ++ trTerminalKeys ++ trTerminalGpoResp ++ trTerminalRrp ++ trCardRrpX ++ trCardRead ++ trCardKey ++ trCardOpen ++ trCardHash ++ trTerminalRead ++ trTerminalRecords

theorem run_terminal_gpo_response_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT4X tr nsT0X → Run thy.equations thy.sig thy.protocol sT6X (tr ++ trTerminalGpoResp) nsT0X := by
  intro tr h
  have hg : bGpoResp.Good thy.sig sT4X := by
    simp [Build.Good, bGpoResp, bAIP, bp, bg, bsenc, sT4X, sT3X, bSkcT, bkdfc,
      Build.deriv, Build.eval, Term.wellSorted, thy, skcT, kdfcT, qtT, expT, gT, dtT,
      pairT, fn2T, fn1T, fn0T, pubT, frT]
  have rb := run_build bGpoResp h (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bGpoResp hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bGpoResp.eval he.1 he.2.1 he.2.2 rb.2
  have r2 := by
    apply Run.step_exact rule_Terminal_Receives_GPO_Respondse_C8 substTerminalRecvGPO
      (sT5X.erase terminalSentGpoFact) ri (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT6X) (acts := [])
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substTerminalRecvGPO, aipT, gT, rtT, dtT, terminalT,
        pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  simpa [trTerminalGpoResp, sT5X, List.append_assoc] using r2

theorem run_terminal_rrp_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT6X tr nsT0X → Run thy.equations thy.sig thy.protocol sT9X (tr ++ trTerminalRrp) nsT7X := by
  intro tr h
  have ru := h.freshValue "UN" (by decide)
  have r0 := by
    apply Run.step_exact rule_Terminal_Sends_RRP_C8 substTerminalRRP (sT6X.erase terminalReceivedGpoFact) ru
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT7X) (acts := actsTerminalRRP)
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substTerminalRRP, terminalT, aipT, gT, dtT, rtT, skcT, skiT,
        kdfcT, kdfiT, qtT, expT, unT, pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  have r1 := run_md_out r0 (Theory.md_mem_allRules (MD.out_mem _)) errdT
    (by simp [errdT, unT, pairT, fn2T, pubT, frT])
    (by simp [Term.wellSorted, thy, errdT, unT, pairT, fn2T, pubT, frT])
    (by decide) (by decide)
  have r2 := run_snd_thy (pubT "EXCHANGE_RELAY_RESISTANCE_DATA") unT r1
    (by simp [pubT]) (by simp [unT, frT]) (by simp [Term.wellSorted, pubT])
    (by simp [Term.wellSorted, unT, frT]) (by decide) (by decide) (by decide)
  simpa [trTerminalRrp, nsT7X, unT, frT, sT9X, sT8X, List.append_assoc] using r2

theorem run_terminal_keys_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardGpoC tr nsCardGpo → Run thy.equations thy.sig thy.protocol sT4X (tr ++ trTerminalKeys) nsT0X := by
  intro tr h
  have rd := h.freshValue "dT" (by decide)
  have r0 := by
    apply Run.step_exact rule_Terminal_Sends_GPO_C8 substTerminalGPO sCardGpoC rd
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT0X) (acts := actsTerminalGpo)
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substTerminalGPO, dtT, terminalT, frT, pubT]
    · decide
    · decide
    · rfl
    · decide
  have r1 := run_md_out r0 (Theory.md_mem_allRules (MD.out_mem _)) gpoT
    (by simp [gpoT, qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [Term.wellSorted, thy, gpoT, qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by decide) (by decide)
  have r2 := run_snd_thy (pubT "GET_PROCESSING_OPTIONS") qtT r1
    (by simp [pubT]) (by simp [qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, qtT, expT, gT, dtT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by decide) (by decide) (by decide)
  have hg3 : bSkcT.Good thy.sig sT2X := by
    simp [Build.Good, bSkcT, bkdfc, Term.wellSorted, thy, qtT, expT, gT, dtT,
      pairT, fn2T, fn1T, fn0T, pubT, frT, sT2X, sT1X]
  have rb3 := run_build bSkcT r2 (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg3
  have hg4 : bSkiT.Good thy.sig sT3X := by
    simp [Build.Good, bSkiT, bkdfi, Term.wellSorted, thy, qtT, expT, gT, dtT,
      pairT, fn2T, fn1T, fn0T, pubT, frT, sT3X, sT2X]
  have rb4 := run_build bSkiT rb3.1 (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg4
  simpa [trTerminalKeys, nsT0X, dtT, frT, sT4X, sT3X, sT2X, sT1X, List.append_assoc] using rb4.1

theorem run_card_rrp_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT9X tr nsT7X → Run thy.equations thy.sig thy.protocol sCardRrpX (tr ++ trCardRrpX) nsCardRrpX := by
  intro tr h
  have hg : bCardRrpInU.Good thy.sig sT9X := by
    simp [Build.Good, bCardRrpInU, bp, thy, unT, frT, sT9X]
  have rb := run_build bCardRrpInU h (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bCardRrpInU hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bCardRrpInU.eval he.1 he.2.1 he.2.2 rb.2
  have rd := ri.freshValue "DRRE_C" (by decide)
  have r0 := by
    apply Run.step_exact rule_Card_Responds_To_RRP_C8 substCardRRPU
      ((sT9X ++ bCardRrpInU.deriv).erase cardGpoStateFact) rd
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardRrpX)
      (acts := [⟨⟨"FastPhaseAction", false, 1⟩, [panT]⟩])
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substCardRRPU, panT, atcFreshT, skcC, skiC, kdfcT, kdfiT,
        qcT, expT, gT, rcT, dcT, unT, drreCT, pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  simpa [trCardRrpX, nsCardRrpX, drreCT, frT, List.append_assoc] using r0

theorem run_card_read_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardRrpX tr nsCardRrpX → Run thy.equations thy.sig thy.protocol sCardReadyX (tr ++ trCardRead) nsCardRrpX := by
  intro tr h
  have hg : bReadRecordIn.Good thy.sig sCardRrpX := by simp [Build.Good, bReadRecordIn, bp, thy]
  have rb := run_build bReadRecordIn h (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bReadRecordIn hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bReadRecordIn.eval he.1 he.2.1 he.2.2 rb.2
  have r0 := by
    apply Run.step_exact rule_Card_Responds_To_ReadRecord_C8 substCardReadU
      ((sCardRrpX ++ bReadRecordIn.deriv).erase cardErrdStateFactU) ri
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sCardReadyX) (acts := [])
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substCardReadU, panT, atcFreshT, skcC, skiC, kdfcT, kdfiT,
        qcT, expT, gT, rcT, dcT, unT, drreCT, aipT, prTC, certCardTC, certCardDataC,
        hashT, hT, expDateT, privIssuerT, signT, urT, caT, certIssuerT, certIssuerData,
        issuerT, pubkIssuerT, pkT, privCAT, pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  simpa [trCardRead, List.append_assoc] using r0

theorem run_card_key_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sCardReadyX tr nsCardRrpX → Run thy.equations thy.sig thy.protocol sD4X (tr ++ trCardKey) nsCardRrpX := by
  intro tr h
  have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) cardGpoT
    (by simp [cardGpoT, aipT, qcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by simp [Term.wellSorted, thy, cardGpoT, aipT, qcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by decide) (by decide)
  have r1 := run_snd_thy aipT cardTail1T r0
    (by simp [aipT, pairT, fn2T, pubT]) (by simp [cardTail1T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by simp [Term.wellSorted, thy, aipT, pairT, fn2T, pubT])
    (by simp [Term.wellSorted, thy, cardTail1T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r2 := run_snd_thy (pubT "AFL") cardTail2T r1
    (by simp [pubT]) (by simp [cardTail2T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by simp [Term.wellSorted, pubT])
    (by simp [Term.wellSorted, thy, cardTail2T, qcT, cardCmcT, skcC, kdfcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r3 := run_fst_thy qcT cardCmcT r2
    (by simp [qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [cardCmcT, skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by simp [Term.wellSorted, thy, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [Term.wellSorted, thy, cardCmcT, skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, pubT, frT])
    (by decide) (by decide) (by decide)
  have hg : bSkcC.Good thy.sig sD3X := by
    simp [Build.Good, bSkcC, bkdfc, Term.wellSorted, thy, qcT, expT, gT, rcT, dcT,
      pairT, fn2T, fn1T, fn0T, pubT, frT, sD3X, sD2X, sD1X, sD0X]
  have rb := run_build bSkcC r3 (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  simpa [trCardKey, sD4X, sD3X, sD2X, sD1X, sD0X, List.append_assoc] using rb.1

theorem run_card_hash_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD8X tr nsCardRrpX → Run thy.equations thy.sig thy.protocol sD13X (tr ++ trCardHash) nsCardRrpX := by
  intro tr h
  have r0 := run_snd_thy panT prTailT h
    (by simp [panT, frT]) (by simp [prTailT, certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, panT, frT]) (by simp [Term.wellSorted, thy, prTailT, certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r1 := run_snd_thy expDateT certCardTC r0
    (by simp [expDateT, frT]) (by simp [certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, expDateT, frT]) (by simp [Term.wellSorted, thy, certCardTC, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r2 := run_fst_thy certCardDataC (signT certCardDataC privIssuerT) r1
    (by simp [certCardDataC, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, certCardDataC, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r3 := run_snd_thy (pubT "14") hashPairT r2
    (by simp [pubT]) (by simp [hashPairT, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, hashPairT, hashT, expDateT, panT, aipT, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by decide) (by decide) (by decide)
  have r4 := run_fst_thy hashT (expT gT dcT) r3
    (by simp [hashT, expDateT, panT, aipT, pairT, fn2T, fn1T, hT, pubT, frT])
    (by simp [expT, gT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [Term.wellSorted, thy, hashT, expDateT, panT, aipT, pairT, fn2T, fn1T, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, expT, gT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by decide) (by decide) (by decide)
  simpa [trCardHash, sD13X, sD12X, sD11X, sD10X, sD9X, List.append_assoc] using r4

theorem run_card_open_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD4X tr nsCardRrpX → Run thy.equations thy.sig thy.protocol sD8X (tr ++ trCardOpen) nsCardRrpX := by
  intro tr h
  have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) cardRecordsTC
    (by simp [cardRecordsTC, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, expDateT, panT, aipT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, cardRecordsTC, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, expDateT, panT, aipT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by decide) (by decide)
  have r1 := run_fst_thy (sencT prTC skcC) urT r0
    (by simp [prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by simp [urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
    (by simp [Term.wellSorted, thy, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
    (by decide) (by decide) (by decide)
  have r2 := run_snd_thy (sencT prTC skcC) urT r1
    (by simp [prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by simp [urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
    (by simp [Term.wellSorted, thy, prTC, certCardTC, certCardDataC, hashT, qcT, skcC, kdfcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, sencT, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT, privIssuerT, privCAT, issuerT, signT, pairT, fn2T, fn1T, pubT, frT])
    (by decide) (by decide) (by decide)
  have r3 := run_sdec_thy prTC skcC r2
    (by simp [prTC, certCardTC, certCardDataC, hashT, qcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by simp [Term.wellSorted, thy, prTC, certCardTC, certCardDataC, hashT, qcT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT])
    (by simp [Term.wellSorted, thy, skcC, kdfcT, qcT, expT, gT, rcT, dcT, pairT, fn2T, fn1T, fn0T, pubT, frT])
    (by decide) (by decide) (by decide) (by decide)
  simpa [trCardOpen, sD8X, sD7X, sD6X, sD5X, List.append_assoc] using r3

theorem run_terminal_read_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sD13X tr nsCardRrpX → Run thy.equations thy.sig thy.protocol sT10X (tr ++ trTerminalRead) nsCardRrpX := by
  intro tr h
  have hg : bDrreIn.Good thy.sig sD13X := by simp [Build.Good, bDrreIn, bp, thy]
  have rb := run_build bDrreIn h (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bDrreIn hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bDrreIn.eval he.1 he.2.1 he.2.2 rb.2
  have r2 := by
    apply Run.step_exact rule_Terminal_Sends_ReadRecord_C8 substTerminalRead
      ((sD13X ++ bDrreIn.deriv).erase terminalSentErrdFact) ri
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT10X) (acts := actsTerminalRead)
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substTerminalRead, terminalT, aipT, gT, dtT, rtT, skcT, skiT,
        kdfcT, kdfiT, qtT, expT, unT, drreT, pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  simpa [trTerminalRead, List.append_assoc] using r2

theorem run_terminal_records_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT10X tr nsCardRrpX → Run thy.equations thy.sig thy.protocol sT12X (tr ++ trTerminalRecords) nsCardRrpX := by
  intro tr h
  have hg : bRecordsC.Good thy.sig sT10X := by
    simp [Build.Good, bRecordsC, bp, bsenc, Term.wellSorted, thy, prTC, certCardTC,
      certCardDataC, hashT, expDateT, panT, aipT, privIssuerT, signT, expT, gT, dcT,
      skcT, kdfcT, qtT, dtT, urT, caT, certIssuerT, certIssuerData, pubkIssuerT, pkT,
      privCAT, issuerT, pairT, fn2T, fn1T, fn0T, hT, pubT, frT]
    decide
  have rb := run_build bRecordsC h (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bRecordsC hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bRecordsC.eval he.1 he.2.1 he.2.2 rb.2
  have r2 := by
    apply Run.step_exact rule_Terminal_Receives_Records_NoLocalAuth_C8 substTerminalRecords
      (sT11X.erase terminalSentReadFact) ri (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT12X) (acts := [])
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substTerminalRecords, terminalT, panT, gT, dtT, rtT,
        skcT, skiT, kdfcT, kdfiT, qtT, expT, unT, drreT, expDateT, hashT, hT, aipT,
        dcT, certCardDataC, privIssuerT, caT, issuerT, pubkIssuerT, pkT, certIssuerData,
        privCAT, pubkCAT, certCAData, signT, pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  simpa [trTerminalRecords, sT11X, List.append_assoc] using r2

theorem run_terminal_generate_x : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sT12X tr nsCardRrpX → Run thy.equations thy.sig thy.protocol sC17X (tr ++ trTerminalGenerateB ++ trTerminalX) nsCardRrpX := by
  intro tr h
  have r0 := by
    apply Run.step_exact rule_Generate_Amount_Low substAmount sT12X h
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sT13X) (acts := actsAmount)
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substAmount, amountT, pubT]
    · decide
    · decide
    · rfl
    · decide
  have hg : bGenerateAcInA.Good thy.sig sT13X := by simp [Build.Good, bGenerateAcInA, bp, thy]
  have rb := run_build bGenerateAcInA r0 (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bGenerateAcInA hg
  have ri := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) bGenerateAcInA.eval he.1 he.2.1 he.2.2 rb.2
  have r2 := by
    apply Run.step_exact rule_Terminal_Sends_GenerateAC_C8 substTerminalGenerateA
      ((sT13X ++ bGenerateAcInA.deriv).erase terminalReadyCryptoFact) ri
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sC14X) (acts := actsGenerateA)
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substTerminalGenerateA, terminalT, panT, issuerT, caT,
        aipT, pubkIssuerT, pkT, privIssuerT, unT, skcT, skiT, kdfcT, kdfiT, qtT, expT,
        gT, dtT, expDateT, drreT, amountT, odcvmT, pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · decide
  have r3 := run_md_out r2 (Theory.md_mem_allRules (MD.out_mem _)) generateACB
    (by simp [generateACB, xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by simp [Term.wellSorted, thy, generateACB, xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by decide) (by decide)
  have r4 := run_snd_thy (pubT "GENERATE_AC") (pairT (pubT "TC") xB) r3
    (by simp [pubT]) (by simp [xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by decide) (by decide) (by decide)
  have r5 := run_snd_thy (pubT "TC") xB r4
    (by simp [pubT]) (by simp [xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by simp [Term.wellSorted, pubT]) (by simp [Term.wellSorted, thy, xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by decide) (by decide) (by decide)
  simpa [trTerminalGenerateB, trTerminalX, sC17X, sC16X, sC15X, List.append_assoc] using r5

def transactionC : Term := pairT panT (pairT aipT (pairT (pubT "NoCVM") (pairT xB (pairT atcFreshT (pairT correctMACB (pairT (pubT "IAD") (pubT "C8")))))))
def transactionCardC : Term := pairT panT (pairT aipT (pairT odcvmT (pairT xB (pairT atcFreshT (pairT correctMACB (pairT (pubT "IAD") (pubT "C8")))))))
def actsCardGenerateC : List Fact := [⟨⟨"SupportedCVM", false, 2⟩, [panT, odcvmT]⟩, ⟨⟨"Running", false, 3⟩, [panT, terminalT, pairT (pubT "Card") (pairT terminalT transactionCardC)]⟩, ⟨⟨"Running", false, 3⟩, [panT, issuerT, pairT (pubT "Card") (pairT issuerT transactionCardC)]⟩]
def trCardGenerateC : List (List Fact) := [[kFact generateACB]] ++ [actsCardGenerateC]
noncomputable def sC18Y : List Fact := sC17X.erase cardReadyFactU ++ [cardOutFactB]
noncomputable def sC19Y : List Fact := sC18Y.erase cardOutFactB ++ [kFact cardAcOutB]
noncomputable def sC20Y : List Fact := sC19Y ++ [kFact cardRest1B]
noncomputable def sC21Y : List Fact := sC20Y ++ [kFact cardRest2B]
noncomputable def sC22Y : List Fact := sC21Y ++ [kFact cardRest3B]
noncomputable def sC23Y : List Fact := sC22Y ++ [kFact correctMACB]

theorem run_card_generate_y : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sC17X tr nsCardRrpX → Run thy.equations thy.sig thy.protocol sC18Y (tr ++ trCardGenerateC) nsCardRrpX := by
  intro tr h
  have ri := run_md_inn h (Theory.md_mem_allRules (MD.inn_mem _)) generateACB
    (by simp [generateACB, xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by simp [Term.wellSorted, thy, generateACB, xB, amountT, unT, odcvmT, pairT, fn2T, pubT, frT])
    (by decide) (by decide)
  have r0 := by
    apply Run.step_exact rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8 substCardGenerateB
      (sC17X.erase cardReadyFactU) ri
      (Theory.mem_allRules_of_mem (by simp [thy])) (S' := sC18Y) (acts := actsCardGenerateC)
    · apply Subst.valuation_ofList
      simp [Term.wellSorted, thy, substCardGenerateB, panT, atcFreshT, skcC, skiC, kdfcT, kdfiT,
        qcT, expT, gT, rcT, dcT, unT, drreCT, mkT, issuerT, expDateT, certCardTC,
        certCardDataC, hashT, hT, aipT, privIssuerT, signT, pkT, amountT, odcvmT,
        pairT, fn2T, fn1T, fn0T, pubT, frT]
    · decide
    · decide
    · rfl
    · rw [cardOutFactA0_spec, Multiset.map_singleton]
      exact coe_append_one _ _
  simpa [trCardGenerateC, List.append_assoc] using r0

theorem pair_right_ground : ∀ {a b : Term}, (pairT a b).isGround = true → b.isGround = true := by
  intro a b h
  simp [pairT, fn2T] at h
  exact h.2

theorem pair_right_ws : ∀ {sig : TermSignature} {a b : Term}, (pairT a b).wellSorted sig → b.wellSorted sig ∧ b.sort ≼ .msg := by
  intro sig a b h
  simp [pairT, fn2T, Term.wellSorted] at h
  exact ⟨h.2.2.2, h.2.2.1⟩

theorem cardAcOutB_ground : cardAcOutB.isGround = true := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardAcOutB, cardOutFactB, ← h, Fact.subst, substCardGenerateB, Term.isGround]
  all_goals simp [pubT, frT, mkT, atcFreshT, amountT, unT, drreCT, panT, expDateT, skiC, kdfiT, qcT, expT, gT, rcT, dcT, fn0T, fn1T, fn2T, odcvmT]

theorem cardAcOutB_ws : cardAcOutB.wellSorted thy.sig := by
  have h := cardOutFactA0_spec
  simp [rule_Card_Responds_To_GenerateAC_NoCopyIAD_C8] at h
  simp [cardAcOutB, cardOutFactB, ← h, Fact.subst, substCardGenerateB, Term.wellSorted, thy]
  all_goals simp [Term.wellSorted, thy, Term.sort, pubT, frT, mkT, atcFreshT, amountT, unT, drreCT, panT, expDateT, skiC, kdfiT, qcT, expT, gT, rcT, dcT, fn0T, fn1T, fn2T, odcvmT]

theorem cardRest1B_facts : cardRest1B.isGround = true ∧ cardRest1B.wellSorted thy.sig ∧ cardRest1B.sort ≼ .msg := by
  have hg := cardAcOutB_ground
  have hw := cardAcOutB_ws
  rw [cardAcOutB_eq] at hg hw
  exact ⟨pair_right_ground hg, (pair_right_ws hw).1, (pair_right_ws hw).2⟩

theorem cardRest2B_facts : cardRest2B.isGround = true ∧ cardRest2B.wellSorted thy.sig ∧ cardRest2B.sort ≼ .msg := by
  have hg := cardAcOutB_ground
  have hw := cardAcOutB_ws
  rw [cardAcOutB_eq] at hg hw
  have hg1 := pair_right_ground hg
  have hw1 := pair_right_ws hw
  rw [cardRest1B_eq] at hg1 hw1
  exact ⟨pair_right_ground hg1, (pair_right_ws hw1.1).1, (pair_right_ws hw1.1).2⟩

theorem cardRest3B_facts : cardRest3B.isGround = true ∧ cardRest3B.wellSorted thy.sig ∧ cardRest3B.sort ≼ .msg := by
  have hg := cardAcOutB_ground
  have hw := cardAcOutB_ws
  rw [cardAcOutB_eq] at hg hw
  have hg1 := pair_right_ground hg
  have hw1 := pair_right_ws hw
  rw [cardRest1B_eq] at hg1 hw1
  have hg2 := pair_right_ground hg1
  have hw2 := pair_right_ws hw1.1
  rw [cardRest2B_eq] at hg2 hw2
  exact ⟨pair_right_ground hg2, (pair_right_ws hw2.1).1, (pair_right_ws hw2.1).2⟩

theorem cardRest4B_facts : cardRest4B.isGround = true ∧ cardRest4B.wellSorted thy.sig ∧ cardRest4B.sort ≼ .msg := by
  have hg := cardAcOutB_ground
  have hw := cardAcOutB_ws
  rw [cardAcOutB_eq] at hg hw
  have hg1 := pair_right_ground hg
  have hw1 := pair_right_ws hw
  rw [cardRest1B_eq] at hg1 hw1
  have hg2 := pair_right_ground hg1
  have hw2 := pair_right_ws hw1.1
  rw [cardRest2B_eq] at hg2 hw2
  have hg3 := pair_right_ground hg2
  have hw3 := pair_right_ws hw2.1
  rw [cardRest3B_eq] at hg3 hw3
  exact ⟨pair_right_ground hg3, (pair_right_ws hw3.1).1, (pair_right_ws hw3.1).2⟩

theorem correctMACB_facts : correctMACB.isGround = true ∧ correctMACB.wellSorted thy.sig ∧ correctMACB.sort ≼ .msg := by
  simp [correctMACB, macT, fT, mkT, atcFreshT, xB, aipT, amountT, unT, odcvmT, pairT, fn2T, pubT, frT, Term.wellSorted, thy]

theorem run_card_open_y : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sC18Y tr nsCardRrpX → Run thy.equations thy.sig thy.protocol sC23Y (tr ++ trCardOpenA) nsCardRrpX := by
  intro tr h
  have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) cardAcOutB
    cardAcOutB_ground cardAcOutB_ws (by rw [cardAcOutB_eq]; rfl)
    (by rw [← cardOutFactB_eq]; simp [sC18Y])
  have r1 := run_snd_thy (pubT "TC") cardRest1B r0
    (by simp [pubT]) cardRest1B_facts.1
    (by simp [Term.wellSorted, pubT]) cardRest1B_facts.2.1 (by decide) cardRest1B_facts.2.2
    (by rw [← cardAcOutB_eq]; simp [sC19Y])
  have r2 := run_snd_thy atcFreshT cardRest2B r1
    (by simp [atcFreshT, frT]) cardRest2B_facts.1
    (by simp [Term.wellSorted, atcFreshT, frT]) cardRest2B_facts.2.1 (by decide) cardRest2B_facts.2.2
    (by rw [← cardRest1B_eq]; simp [sC20Y])
  have r3 := run_snd_thy odcvmT cardRest3B r2
    (by simp [odcvmT, pubT]) cardRest3B_facts.1
    (by simp [Term.wellSorted, odcvmT, pubT]) cardRest3B_facts.2.1 (by decide) cardRest3B_facts.2.2
    (by rw [← cardRest2B_eq]; simp [sC21Y])
  have r4 := run_fst_thy correctMACB cardRest4B r3
    correctMACB_facts.1 cardRest4B_facts.1
    correctMACB_facts.2.1 cardRest4B_facts.2.1 correctMACB_facts.2.2 cardRest4B_facts.2.2
    (by rw [← cardRest3B_eq]; simp [sC22Y])
  simpa [trCardOpenA, sC23Y, sC22Y, sC21Y, sC20Y, sC19Y, cardOutFactB_eq, List.append_assoc] using r4

def acCoreC : Term := pairT xB (pairT unT (pairT drreT (pairT (pubT "TC") (pairT atcFreshT (pairT (pubT "NoCVM") (pairT (pubT "IAD") hashT))))))
def innerMACC : Term := macT skiT (pairT (pubT "0000") acCoreC)
def outerMACC : Term := macT skiT (pairT (pubT "0000") (pairT correctMACB innerMACC))
def acMsgC : Term := pairT (pubT "TC") (pairT atcFreshT (pairT (pubT "NoCVM") (pairT correctMACB (pairT (pubT "IAD") outerMACC))))
def bAcCoreC : Build := bp (Build.known xB) (bp (Build.known unT) (bp (Build.pub "DRRE") (bp (Build.pub "TC") (bp (Build.known atcFreshT) (bp (Build.pub "NoCVM") (bp (Build.pub "IAD") (Build.known hashT)))))))
def bInnerMACC : Build := bmac (Build.known skiT) (bp (Build.pub "0000") bAcCoreC)
def bOuterMACC : Build := bmac (Build.known skiT) (bp (Build.pub "0000") (bp (Build.known correctMACB) bInnerMACC))
def bAcMsgC : Build := bp (Build.pub "TC") (bp (Build.known atcFreshT) (bp (Build.pub "NoCVM") (bp (Build.known correctMACB) (bp (Build.pub "IAD") bOuterMACC))))
noncomputable def sC24Y : List Fact := sC23Y.erase (outFact atcFreshT) ++ [kFact atcFreshT]
def terminalReadyCVMFactC : Fact := ⟨⟨"Terminal_Ready_For_CVM_C8", false, 12⟩, [terminalT, issuerT, caT, xB, aipT, pubkIssuerT, pubT "NoCVM", pubT "TC", transactionC, channelT, pubT "Low", drreT]⟩
noncomputable def sC25Y : List Fact := (sC24Y ++ bAcMsgC.deriv).erase terminalSentGenerateFactB ++ [terminalReadyCVMFactC]
def nsC19 : List Term := channelT :: nsCardRrpX
def actsReceiveC : List Fact := [⟨⟨"CompatibleCVM", false, 2⟩, [pubT "NoCVM", odcvmT]⟩, ⟨⟨"Running", false, 3⟩, [terminalT, issuerT, pairT terminalT (pairT issuerT transactionC)]⟩]
def trAtcC : List (List Fact) := [[]]
def trReceiveC : List (List Fact) := List.replicate bAcMsgC.deriv.length [] ++ [[kFact bAcMsgC.eval]] ++ [[]] ++ [actsReceiveC]
def substTerminalReceiveC : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"PAN", .fresh⟩, panT), (⟨"Issuer", .pub⟩, issuerT), (⟨"CA", .pub⟩, caT), (⟨"amount", .pub⟩, amountT), (⟨"UN", .msg⟩, unT), (⟨"CVMR", .msg⟩, odcvmT), (⟨"TRMD", .msg⟩, odcvmT), (⟨"AIP_Data1", .msg⟩, pubT "NoLocalAuth"), (⟨"pubkIssuer", .msg⟩, pubkIssuerT), (⟨"acType", .msg⟩, pubT "TC"), (⟨"CVM2", .msg⟩, odcvmT), (⟨"SKc", .msg⟩, skcT), (⟨"SKi", .msg⟩, skiT), (⟨"expDate", .msg⟩, expDateT), (⟨"DRRE", .msg⟩, drreT), (⟨"CID", .msg⟩, pubT "TC"), (⟨"ATC", .msg⟩, atcFreshT), (⟨"CVM", .msg⟩, pubT "NoCVM"), (⟨"AC", .msg⟩, correctMACB), (⟨"IAD", .msg⟩, pubT "IAD"), (⟨"channelID", .fresh⟩, channelT), (⟨"value", .msg⟩, pubT "Low")]

theorem correctMACB_mem : kFact correctMACB ∈ sC24Y := by
  simp only [sC24Y, List.mem_append]
  apply Or.inl
  rw [List.mem_erase_of_ne (by simp [kFact, outFact])]
  simp [sC23Y, sC22Y, sC21Y, sC20Y, sC19Y, sC18Y, cardOutFactB_eq]

theorem k_mem_sC24Y : ∀ (t : Term), kFact t ∈ sC17X → kFact t ∈ sC24Y := by
  intro t h
  have h1 : kFact t ∈ sC17X.erase cardReadyFactU := by
    rw [List.mem_erase_of_ne (by simp [kFact, cardReadyFactU])]
    exact h
  have h2 : kFact t ∈ sC17X.erase cardReadyFactU ++ [cardOutFactB] := List.mem_append_left _ h1
  have h3 : kFact t ∈ (sC17X.erase cardReadyFactU ++ [cardOutFactB]).erase cardOutFactB := by
    rw [List.mem_erase_of_ne (by rw [cardOutFactB_eq]; simp [kFact, outFact])]
    exact h2
  have h4 : kFact t ∈ sC19Y := by
    simp only [sC19Y, sC18Y, List.mem_append]
    exact Or.inl h3
  have h5 : kFact t ∈ sC23Y := by
    simp only [sC23Y, sC22Y, sC21Y, sC20Y, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl h4)))
  simp only [sC24Y, List.mem_append]
  apply Or.inl
  rw [List.mem_erase_of_ne (by simp [kFact, outFact])]
  exact h5

theorem atc_out_mem : outFact atcFreshT ∈ sC23Y := by
  have h : outFact atcFreshT ∈ sC17X := by decide
  have h1 : outFact atcFreshT ∈ sC17X.erase cardReadyFactU := by
    rw [List.mem_erase_of_ne (by simp [outFact, cardReadyFactU])]
    exact h
  have h2 : outFact atcFreshT ∈ sC17X.erase cardReadyFactU ++ [cardOutFactB] := List.mem_append_left _ h1
  have h3 : outFact atcFreshT ∈ (sC17X.erase cardReadyFactU ++ [cardOutFactB]).erase cardOutFactB := by
    rw [List.mem_erase_of_ne (by rw [cardOutFactB_eq, cardAcOutB_eq]; simp [outFact, atcFreshT, frT, pairT, fn2T, pubT])]
    exact h2
  have h4 : outFact atcFreshT ∈ sC19Y := by
    simp only [sC19Y, sC18Y, List.mem_append]
    exact Or.inl h3
  simp only [sC23Y, sC22Y, sC21Y, sC20Y, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl h4)))

theorem mem_sC24Y : ∀ (f : Fact), f ∈ sC17X → f ≠ cardReadyFactU → f ≠ cardOutFactB → f ≠ outFact atcFreshT → f ∈ sC24Y := by
  intro f h hne1 hne2 hne3
  have h1 : f ∈ sC17X.erase cardReadyFactU := (List.mem_erase_of_ne hne1).2 h
  have h2 : f ∈ sC17X.erase cardReadyFactU ++ [cardOutFactB] := List.mem_append_left _ h1
  have h3 : f ∈ (sC17X.erase cardReadyFactU ++ [cardOutFactB]).erase cardOutFactB := (List.mem_erase_of_ne hne2).2 h2
  have h4 : f ∈ sC19Y := by
    simp only [sC19Y, sC18Y, List.mem_append]
    exact Or.inl h3
  have h5 : f ∈ sC23Y := by
    simp only [sC23Y, sC22Y, sC21Y, sC20Y, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl h4)))
  simp only [sC24Y, List.mem_append]
  exact Or.inl ((List.mem_erase_of_ne hne3).2 h5)

theorem value_mem : valueFact ∈ sC24Y := by
  apply mem_sC24Y valueFact (by decide)
  · simp [valueFact, cardReadyFactU]
  · rw [cardOutFactB_eq]; simp [valueFact, outFact]
  · simp [valueFact, outFact]

theorem terminalGenerate_mem : terminalSentGenerateFactB ∈ sC24Y := by
  apply mem_sC24Y terminalSentGenerateFactB (by decide)
  · simp [terminalSentGenerateFactB, cardReadyFactU]
  · rw [cardOutFactB_eq]; simp [terminalSentGenerateFactB, outFact]
  · simp [terminalSentGenerateFactB, outFact]

theorem coe_erase_two : ∀ (S : List Fact) (f a b : Fact), f ∈ S → (↑(S ++ [a] ++ [b]) : Multiset Fact) = ↑[f, a, b] + ↑(S.erase f) := by
  intro S f a b hf
  have hp : (↑S : Multiset Fact) = {f} + ↑(S.erase f) :=
    Multiset.coe_eq_coe.2 (List.perm_cons_erase hf)
  rw [← Multiset.coe_add, ← Multiset.coe_add]
  rw [hp]
  simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add, Multiset.add_zero]
  simp [Multiset.add_assoc, Multiset.add_comm]
  apply Multiset.coe_eq_coe.2
  exact List.Perm.swap _ _ _

theorem run_receive_c : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sC23Y tr nsCardRrpX → Run thy.equations thy.sig thy.protocol sC25Y (tr ++ trAtcC ++ trReceiveC) nsC19 := by
  intro tr h
  have r0 := run_md_out h (Theory.md_mem_allRules (MD.out_mem _)) atcFreshT
    (by simp [atcFreshT, frT]) (by simp [Term.wellSorted, atcFreshT, frT]) (by decide) atc_out_mem
  have hs : kFact skiT ∈ sC24Y := k_mem_sC24Y skiT (by decide)
  have hx : kFact xB ∈ sC24Y := k_mem_sC24Y xB (by decide)
  have hu : kFact unT ∈ sC24Y := k_mem_sC24Y unT (by decide)
  have hh : kFact hashT ∈ sC24Y := k_mem_sC24Y hashT (by decide)
  have ha : kFact atcFreshT ∈ sC24Y := by simp [sC24Y]
  have hg : bAcMsgC.Good thy.sig sC24Y := by
    simp [Build.Good, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, hs, hx, hu, hh, ha, correctMACB_mem]
    all_goals simp [Term.wellSorted, thy, Term.sort, xB, unT, atcFreshT, hashT, correctMACB, skiT, qtT, dtT, kdfiT, expT, gT, amountT, odcvmT, aipT, panT, expDateT, mkT, fT, macT, hT, pairT, fn0T, fn1T, fn2T, pubT, frT]
  have rb := run_build bAcMsgC r0 (Theory.md_mem_allRules (MD.pub_mem _))
    (fun f hf => Theory.md_mem_allRules (MD.fn_mem hf)) hg
  have he := build_good_eval bAcMsgC hg
  have r2 := run_md_inn rb.1 (Theory.md_mem_allRules (MD.inn_mem _)) acMsgC
    he.1 he.2.1 he.2.2 rb.2
  have r3 := r2.freshValue "channel" (by decide)
  have hv : substTerminalReceiveC.valuation thy.sig := by
    apply Subst.valuation_ofList
    simp [thy, Term.wellSorted, Term.sort, substTerminalReceiveC, correctMACB, macT, fT, mkT, atcFreshT, xB, aipT, amountT, unT, odcvmT, pairT, fn0T, fn1T, fn2T, pubT, frT, terminalT, issuerT, caT, panT, pubkIssuerT, pkT, privIssuerT, skcT, skiT, kdfcT, kdfiT, qtT, expT, gT, dtT, expDateT, drreT, channelT]
  have r4 := by
    apply Run.step_exact rule_Terminal_Receives_AC_NoCopyIAD_C8 substTerminalReceiveC
      ((sC24Y ++ bAcMsgC.deriv).erase terminalSentGenerateFactB) r3
      (Theory.mem_allRules_of_mem (by simp [thy])) hv (acts := actsReceiveC)
    · have hp : ((lfacts rule_Terminal_Receives_AC_NoCopyIAD_C8.prems).map (Fact.subst substTerminalReceiveC)) = ([terminalSentGenerateFactB, inFact acMsgC, frFact channelT] : List Fact) := by decide
      change (↑((sC24Y ++ bAcMsgC.deriv) ++ [inFact acMsgC] ++ [frFact channelT]) : Multiset Fact) = _
      rw [hp]
      exact coe_erase_two _ _ _ _ (List.mem_append_left _ terminalGenerate_mem)
    · intro p hp hpp
      simp [rule_Terminal_Receives_AC_NoCopyIAD_C8] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp at hpp
      · simp at hpp
      · simp at hpp
      · change valueFact ∈ sC24Y ++ bAcMsgC.deriv ++ [inFact acMsgC] ++ [frFact channelT]
        simp only [List.mem_append]
        exact Or.inl (Or.inl (Or.inl value_mem))
    · rfl
    · have hc : (rule_Terminal_Receives_AC_NoCopyIAD_C8.concs.map (Fact.subst substTerminalReceiveC)) = {terminalReadyCVMFactC} := by decide
      rw [hc]
      exact (coe_append_one _ _).symm
  convert r4 using 1 <;>
    simp [trAtcC, trReceiveC, sC25Y, nsC19, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, Build.eval, acMsgC, outerMACC, innerMACC, acCoreC, pairT, macT, fn2T, pubT, frT, drreT, channelT, List.append_assoc]

def sessionKeyC : Term := fT mkT atcFreshT
def arpcC : Term := fn2T ⟨"MAC_arpc", 2⟩ sessionKeyC (fn2T ⟨"xor", 2⟩ correctMACB (fn1T ⟨"p8", 1⟩ (pubT "ARC")))
def terminalProcessedFactC : Fact := ⟨⟨"Terminal_Processed_CVM_C8", false, 13⟩, [terminalT, issuerT, caT, xB, aipT, pubkIssuerT, pubT "NoCVM", pubT "TC", transactionC, channelT, pubT "Low", pubT "Null", drreT]⟩
def terminalSentTransactionFactC : Fact := ⟨⟨"Terminal_Sent_Transaction_to_Issuer_C8", false, 12⟩, [terminalT, issuerT, caT, xB, aipT, pubkIssuerT, pubT "NoCVM", pubT "TC", transactionC, channelT, pubT "Low", drreT]⟩
def sendTransactionFactC : Fact := ⟨⟨"Send", false, 4⟩, [terminalT, issuerT, pairT channelT (pubT "1"), pairT transactionC (pubT "Null")]⟩
def recvTransactionFactC : Fact := ⟨⟨"Recv", false, 4⟩, [terminalT, issuerT, pairT channelT (pubT "1"), pairT transactionC (pubT "Null")]⟩
def issuerCheckedFactC : Fact := ⟨⟨"Issuer_Checked_AC", false, 6⟩, [issuerT, terminalT, transactionC, pubT "Null", channelT, arpcC]⟩
def issuerCommitsFactC : Fact := ⟨⟨"Issuer_Commits", false, 5⟩, [issuerT, terminalT, transactionC, channelT, arpcC]⟩
def sendResponseFactC : Fact := ⟨⟨"Send", false, 4⟩, [issuerT, terminalT, pairT channelT (pubT "2"), pairT (pubT "ARC") arpcC]⟩
noncomputable def baseC : List Fact := (sC24Y ++ bAcMsgC.deriv).erase terminalSentGenerateFactB
noncomputable def sC26Y : List Fact := baseC ++ [terminalProcessedFactC]
noncomputable def sC27Y : List Fact := (baseC ++ [terminalSentTransactionFactC]) ++ [sendTransactionFactC]
noncomputable def sC28Y : List Fact := (baseC ++ [terminalSentTransactionFactC]) ++ [recvTransactionFactC]
noncomputable def sC29Y : List Fact := (baseC ++ [terminalSentTransactionFactC]) ++ [issuerCheckedFactC]
noncomputable def sC30Y : List Fact := (baseC ++ [terminalSentTransactionFactC]) ++ [issuerCommitsFactC]
noncomputable def sC31Y : List Fact := (baseC ++ [terminalSentTransactionFactC]) ++ [sendResponseFactC]
def substTerminalProcessC : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"Issuer", .pub⟩, issuerT), (⟨"CA", .pub⟩, caT), (⟨"X", .msg⟩, xB), (⟨"AIP", .msg⟩, aipT), (⟨"pubkIssuer", .msg⟩, pubkIssuerT), (⟨"CID", .msg⟩, pubT "TC"), (⟨"transaction", .msg⟩, transactionC), (⟨"channelID", .fresh⟩, channelT), (⟨"DRRE", .msg⟩, drreT)]
def substTerminalSendC : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"Issuer", .pub⟩, issuerT), (⟨"CA", .pub⟩, caT), (⟨"X", .msg⟩, xB), (⟨"AIP", .msg⟩, aipT), (⟨"pubkIssuer", .msg⟩, pubkIssuerT), (⟨"CVM", .msg⟩, pubT "NoCVM"), (⟨"CID", .msg⟩, pubT "TC"), (⟨"transaction", .msg⟩, transactionC), (⟨"channelID", .fresh⟩, channelT), (⟨"value", .msg⟩, pubT "Low"), (⟨"encPIN", .msg⟩, pubT "Null"), (⟨"DRRE", .msg⟩, drreT)]
def substNetworkC : Subst := Subst.ofList [(⟨"S", .msg⟩, terminalT), (⟨"R", .msg⟩, issuerT), (⟨"channelID", .msg⟩, pairT channelT (pubT "1")), (⟨"msg", .msg⟩, pairT transactionC (pubT "Null"))]
def substIssuerReceiveC : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"Issuer", .pub⟩, issuerT), (⟨"channelID", .msg⟩, channelT), (⟨"PAN", .fresh⟩, panT), (⟨"AIP", .msg⟩, aipT), (⟨"CVM", .msg⟩, pubT "NoCVM"), (⟨"X", .msg⟩, xB), (⟨"ATC", .msg⟩, atcFreshT), (⟨"MK", .fresh⟩, mkT), (⟨"encPIN", .msg⟩, pubT "Null")]
def substIssuerProcessC : Subst := Subst.ofList [(⟨"Issuer", .pub⟩, issuerT), (⟨"Terminal", .pub⟩, terminalT), (⟨"PAN", .fresh⟩, panT), (⟨"AIP", .msg⟩, aipT), (⟨"CVM", .msg⟩, pubT "NoCVM"), (⟨"X", .msg⟩, xB), (⟨"ATC", .msg⟩, atcFreshT), (⟨"AC", .msg⟩, correctMACB), (⟨"IAD_terminal", .msg⟩, pubT "IAD"), (⟨"AID", .msg⟩, pubT "C8"), (⟨"channelID", .msg⟩, channelT), (⟨"ARPC", .msg⟩, arpcC)]
def substIssuerCommitC : Subst := Subst.ofList [(⟨"Issuer", .pub⟩, issuerT), (⟨"Terminal", .pub⟩, terminalT), (⟨"PAN", .fresh⟩, panT), (⟨"CVM", .msg⟩, pubT "NoCVM"), (⟨"amount", .msg⟩, amountT), (⟨"country", .msg⟩, pubT "Switzerland"), (⟨"TVR", .msg⟩, pubT "TVR"), (⟨"currency", .msg⟩, pubT "CHF"), (⟨"date", .msg⟩, pubT "YYMMDD"), (⟨"type", .msg⟩, pubT "Purchase"), (⟨"UN", .msg⟩, unT), (⟨"CVMR", .msg⟩, odcvmT), (⟨"TRMD", .msg⟩, odcvmT), (⟨"ATC", .msg⟩, atcFreshT), (⟨"AC", .msg⟩, correctMACB), (⟨"IAD_terminal", .msg⟩, pubT "IAD"), (⟨"AID", .msg⟩, pubT "C8"), (⟨"channelID", .msg⟩, channelT), (⟨"ARPC", .msg⟩, arpcC), (⟨"CA", .pub⟩, caT)]
def actsIssuerReceiveC : List Fact := [⟨⟨"Once", false, 1⟩, [pairT panT (pairT atcFreshT issuerT)]⟩, ⟨⟨"NEq", false, 2⟩, [fn1T ⟨"snd", 1⟩ aipT, pubT "CopyIAD"]⟩]
def actsIssuerProcessC : List Fact := [⟨⟨"NEq", false, 2⟩, [pubT "NoCVM", pubT "OnlinePIN"]⟩, ⟨⟨"Running", false, 3⟩, [issuerT, terminalT, pairT issuerT (pairT terminalT transactionC)]⟩]
def actsIssuerCommitC : List Fact := [⟨⟨"Commit", false, 3⟩, [issuerT, panT, pairT (pubT "Card") (pairT issuerT transactionC)]⟩, ⟨⟨"Commit", false, 3⟩, [issuerT, terminalT, pairT terminalT (pairT issuerT transactionC)]⟩, ⟨⟨"Honest", false, 1⟩, [caT]⟩, ⟨⟨"Honest", false, 1⟩, [issuerT]⟩, ⟨⟨"Honest", false, 1⟩, [terminalT]⟩, ⟨⟨"Honest", false, 1⟩, [panT]⟩]
def trNetworkC : List (List Fact) := [[]]
def trIssuerReceiveC : List (List Fact) := [actsIssuerReceiveC]
def trIssuerProcessC : List (List Fact) := [actsIssuerProcessC]
def trIssuerCommitC : List (List Fact) := [actsIssuerCommitC]

theorem run_process_send_c : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sC25Y tr nsC19 → Run thy.equations thy.sig thy.protocol sC28Y (tr ++ trProcessSend ++ trNetworkC) nsC19 := by
  intro tr h
  have r0 := by
    apply Run.step_exact rule_Terminal_Processes_CVM_NoCVM_C8 substTerminalProcessC baseC h
      (Theory.mem_allRules_of_mem (by simp [thy]))
      (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted, Term.sort, substTerminalProcessC, terminalT, issuerT, caT, xB, amountT, unT, odcvmT, aipT, pubkIssuerT, pkT, privIssuerT, transactionC, panT, atcFreshT, correctMACB, macT, fT, mkT, pairT, fn0T, fn1T, fn2T, pubT, frT, channelT, drreT]))
      (S' := sC26Y) (acts := [])
    · have hp : ((lfacts rule_Terminal_Processes_CVM_NoCVM_C8.prems).map (Fact.subst substTerminalProcessC)) = ([terminalReadyCVMFactC] : List Fact) := by decide
      change (↑(baseC ++ [terminalReadyCVMFactC]) : Multiset Fact) = _
      rw [hp, coe_append_one]
      simp [Multiset.add_comm]
    · intro p hp hpp
      simp [rule_Terminal_Processes_CVM_NoCVM_C8] at hp
      subst p
      simp at hpp
    · rfl
    · have hc : (rule_Terminal_Processes_CVM_NoCVM_C8.concs.map (Fact.subst substTerminalProcessC)) = {terminalProcessedFactC} := by decide
      rw [hc]
      exact (coe_append_one _ _).symm
  have r1 := by
    apply Run.step_exact rule_Terminal_Sends_Transaction_to_Issuer_C8 substTerminalSendC baseC r0
      (Theory.mem_allRules_of_mem (by simp [thy]))
      (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted, Term.sort, substTerminalSendC, terminalT, issuerT, caT, xB, amountT, unT, odcvmT, aipT, pubkIssuerT, pkT, privIssuerT, transactionC, panT, atcFreshT, correctMACB, macT, fT, mkT, pairT, fn0T, fn1T, fn2T, pubT, frT, channelT, drreT]))
      (S' := sC27Y) (acts := [])
    · have hp : ((lfacts rule_Terminal_Sends_Transaction_to_Issuer_C8.prems).map (Fact.subst substTerminalSendC)) = ([terminalProcessedFactC] : List Fact) := by decide
      change (↑(baseC ++ [terminalProcessedFactC]) : Multiset Fact) = _
      rw [hp, coe_append_one]
      simp [Multiset.add_comm]
    · intro p hp hpp
      simp [rule_Terminal_Sends_Transaction_to_Issuer_C8] at hp
      subst p
      simp at hpp
    · rfl
    · have hc : (rule_Terminal_Sends_Transaction_to_Issuer_C8.concs.map (Fact.subst substTerminalSendC)) = ([terminalSentTransactionFactC, sendTransactionFactC] : List Fact) := by decide
      rw [hc]
      change (↑baseC + ([terminalSentTransactionFactC, sendTransactionFactC] : Multiset Fact)) = ↑((baseC ++ [terminalSentTransactionFactC]) ++ [sendTransactionFactC])
      rw [coe_append_one, coe_append_one]
      simp only [← Multiset.cons_coe, Multiset.coe_nil, ← Multiset.singleton_add, Multiset.add_zero]
      simp [Multiset.add_assoc]
  have r2 := by
    apply Run.step_exact rule_Terminal_Issuer_Network substNetworkC (baseC ++ [terminalSentTransactionFactC]) r1
      (Theory.mem_allRules_of_mem (by simp [thy]))
      (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted, Term.sort, substNetworkC, terminalT, issuerT, channelT, transactionC, panT, aipT, xB, amountT, unT, odcvmT, atcFreshT, correctMACB, macT, fT, mkT, pairT, fn0T, fn1T, fn2T, pubT, frT]))
      (S' := sC28Y) (acts := [])
    · have hp : ((lfacts rule_Terminal_Issuer_Network.prems).map (Fact.subst substNetworkC)) = ([sendTransactionFactC] : List Fact) := by decide
      change (↑((baseC ++ [terminalSentTransactionFactC]) ++ [sendTransactionFactC]) : Multiset Fact) = _
      rw [hp, coe_append_one]
      simp [Multiset.add_comm]
    · intro p hp hpp
      simp [rule_Terminal_Issuer_Network] at hp
      subst p
      simp at hpp
    · rfl
    · have hc : (rule_Terminal_Issuer_Network.concs.map (Fact.subst substNetworkC)) = {recvTransactionFactC} := by decide
      rw [hc]
      exact (coe_append_one _ _).symm
  simpa [trProcessSend, trNetworkC, sC28Y, sC27Y, sC26Y, baseC, List.append_assoc] using r2

theorem issuingIssuer_mem : issuingIssuerFact ∈ sC24Y := by
  apply mem_sC24Y issuingIssuerFact (by decide) <;> simp [issuingIssuerFact, cardReadyFactU, outFact, cardOutFactB_eq]

theorem shk_mem : shkFact ∈ sC24Y := by
  apply mem_sC24Y shkFact (by decide) <;> simp [shkFact, cardReadyFactU, outFact, cardOutFactB_eq]

theorem aid_mem : aidFact ∈ sC24Y := by
  apply mem_sC24Y aidFact (by decide) <;> simp [aidFact, cardReadyFactU, outFact, cardOutFactB_eq]

theorem mem_baseC : ∀ (f : Fact), f ∈ sC24Y → f ≠ terminalSentGenerateFactB → f ∈ baseC := by
  intro f hf hne
  show f ∈ (sC24Y ++ bAcMsgC.deriv).erase terminalSentGenerateFactB
  apply (List.mem_erase_of_ne hne).2
  exact List.mem_append_left _ hf

theorem issuingCA_mem : issuingCAFact ∈ sC24Y := by
  apply mem_sC24Y issuingCAFact (by decide) <;> simp [issuingCAFact, cardReadyFactU, outFact, cardOutFactB_eq]

def substIssuerReceiveD : Subst := Subst.ofList [(⟨"Terminal", .pub⟩, terminalT), (⟨"Issuer", .pub⟩, issuerT), (⟨"channelID", .msg⟩, channelT), (⟨"PAN", .fresh⟩, panT), (⟨"AIP", .msg⟩, aipT), (⟨"CVM", .msg⟩, pubT "NoCVM"), (⟨"X", .msg⟩, xB), (⟨"ATC", .msg⟩, atcFreshT), (⟨"IAD", .msg⟩, pubT "IAD"), (⟨"AID", .msg⟩, pubT "C8"), (⟨"MK", .fresh⟩, mkT), (⟨"encPIN", .msg⟩, pubT "Null")]

theorem run_issuer_c : ∀ {tr : List (List Fact)}, Run thy.equations thy.sig thy.protocol sC28Y tr nsC19 → Run thy.equations thy.sig thy.protocol sC31Y (tr ++ trIssuerReceiveC ++ trIssuerProcessC ++ trIssuerCommitC) nsC19 := by
  intro tr h
  have hshk : shkFact ∈ baseC := mem_baseC shkFact shk_mem (by simp [shkFact, terminalSentGenerateFactB])
  have hii : issuingIssuerFact ∈ baseC := mem_baseC issuingIssuerFact issuingIssuer_mem (by simp [issuingIssuerFact, terminalSentGenerateFactB])
  have hval : valueFact ∈ baseC := mem_baseC valueFact value_mem (by simp [valueFact, terminalSentGenerateFactB])
  have haid : aidFact ∈ baseC := mem_baseC aidFact aid_mem (by simp [aidFact, terminalSentGenerateFactB])
  have hica : issuingCAFact ∈ baseC := mem_baseC issuingCAFact issuingCA_mem (by simp [issuingCAFact, terminalSentGenerateFactB])
  have r0 := by
    apply Run.step_exact rule_Issuer_Receives_NoCopyIAD_AC substIssuerReceiveD (baseC ++ [terminalSentTransactionFactC]) h
      (Theory.mem_allRules_of_mem (by simp [thy]))
      (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted, Term.sort, substIssuerReceiveD, terminalT, issuerT, channelT, panT, aipT, xB, amountT, unT, odcvmT, atcFreshT, mkT, pairT, fn0T, fn1T, fn2T, pubT, frT]))
      (S' := sC29Y) (acts := actsIssuerReceiveC)
    · have hp : ((lfacts rule_Issuer_Receives_NoCopyIAD_AC.prems).map (Fact.subst substIssuerReceiveD)) = ([recvTransactionFactC] : List Fact) := by decide
      change (↑((baseC ++ [terminalSentTransactionFactC]) ++ [recvTransactionFactC]) : Multiset Fact) = _
      rw [hp, coe_append_one]
      simp [Multiset.add_comm]
    · intro p hp hpp
      simp [rule_Issuer_Receives_NoCopyIAD_AC] at hp
      rcases hp with rfl | rfl | rfl
      · simp at hpp
      · change shkFact ∈ (baseC ++ [terminalSentTransactionFactC]) ++ [recvTransactionFactC]
        exact List.mem_append_left _ (List.mem_append_left _ hshk)
      · change issuingIssuerFact ∈ (baseC ++ [terminalSentTransactionFactC]) ++ [recvTransactionFactC]
        exact List.mem_append_left _ (List.mem_append_left _ hii)
    · rfl
    · have hc : (rule_Issuer_Receives_NoCopyIAD_AC.concs.map (Fact.subst substIssuerReceiveD)) = {issuerCheckedFactC} := by decide
      rw [hc]
      exact (coe_append_one _ _).symm
  have r1 := by
    apply Run.step_exact rule_Issuer_Processes_CVM_NotOnlinePIN substIssuerProcessC (baseC ++ [terminalSentTransactionFactC]) r0
      (Theory.mem_allRules_of_mem (by simp [thy]))
      (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted, Term.sort, substIssuerProcessC, issuerT, terminalT, panT, aipT, xB, amountT, unT, odcvmT, atcFreshT, correctMACB, macT, fT, mkT, channelT, arpcC, sessionKeyC, pairT, fn0T, fn1T, fn2T, pubT, frT]))
      (S' := sC30Y) (acts := actsIssuerProcessC)
    · have hp : ((lfacts rule_Issuer_Processes_CVM_NotOnlinePIN.prems).map (Fact.subst substIssuerProcessC)) = ([issuerCheckedFactC] : List Fact) := by decide
      change (↑((baseC ++ [terminalSentTransactionFactC]) ++ [issuerCheckedFactC]) : Multiset Fact) = _
      rw [hp, coe_append_one]
      simp [Multiset.add_comm]
    · intro p hp hpp
      simp [rule_Issuer_Processes_CVM_NotOnlinePIN] at hp
      subst p
      simp at hpp
    · rfl
    · have hc : (rule_Issuer_Processes_CVM_NotOnlinePIN.concs.map (Fact.subst substIssuerProcessC)) = {issuerCommitsFactC} := by decide
      rw [hc]
      exact (coe_append_one _ _).symm
  have r2 := by
    apply Run.step_exact rule_Issuer_Commits substIssuerCommitC (baseC ++ [terminalSentTransactionFactC]) r1
      (Theory.mem_allRules_of_mem (by simp [thy]))
      (Subst.valuation_ofList _ (by simp [thy, Term.wellSorted, Term.sort, substIssuerCommitC, issuerT, terminalT, panT, aipT, xB, amountT, unT, odcvmT, atcFreshT, correctMACB, macT, fT, mkT, channelT, arpcC, sessionKeyC, caT, pairT, fn0T, fn1T, fn2T, pubT, frT]))
      (S' := sC31Y) (acts := actsIssuerCommitC)
    · have hp : ((lfacts rule_Issuer_Commits.prems).map (Fact.subst substIssuerCommitC)) = ([issuerCommitsFactC] : List Fact) := by decide
      change (↑((baseC ++ [terminalSentTransactionFactC]) ++ [issuerCommitsFactC]) : Multiset Fact) = _
      rw [hp, coe_append_one]
      simp [Multiset.add_comm]
    · intro p hp hpp
      simp [rule_Issuer_Commits] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp at hpp
      · change valueFact ∈ (baseC ++ [terminalSentTransactionFactC]) ++ [issuerCommitsFactC]
        exact List.mem_append_left _ (List.mem_append_left _ hval)
      · change aidFact ∈ (baseC ++ [terminalSentTransactionFactC]) ++ [issuerCommitsFactC]
        exact List.mem_append_left _ (List.mem_append_left _ haid)
      · change issuingCAFact ∈ (baseC ++ [terminalSentTransactionFactC]) ++ [issuerCommitsFactC]
        exact List.mem_append_left _ (List.mem_append_left _ hica)
    · rfl
    · have hc : (rule_Issuer_Commits.concs.map (Fact.subst substIssuerCommitC)) = {sendResponseFactC} := by decide
      rw [hc]
      exact (coe_append_one _ _).symm
  simpa [trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, sC31Y, sC30Y, sC29Y, List.append_assoc] using r2

def fullTraceC : List (List Fact) := prefixX ++ trTerminalGenerateB ++ trTerminalX ++ trCardGenerateC ++ trCardOpenA ++ trAtcC ++ trReceiveC ++ trProcessSend ++ trNetworkC ++ trIssuerReceiveC ++ trIssuerProcessC ++ trIssuerCommitC

theorem run_full_c : Run thy.equations thy.sig thy.protocol sC31Y fullTraceC nsC19 := by
  have r0 := run_exact_ca
  have r1 := run_exact_issuer r0
  have r2 := run_exact_card_create r1
  have r3 := run_exact_records r2
  have r4 := run_exact_atc r3
  have r5 := run_exact_card_gpo r4
  have r6 := run_terminal_keys_x r5
  have r7 := run_terminal_gpo_response_x r6
  have r8 := run_terminal_rrp_x r7
  have r9 := run_card_rrp_x r8
  have r10 := run_card_read_x r9
  have r11 := run_card_key_x r10
  have r12 := run_card_open_x r11
  have r13 := run_card_hash_x r12
  have r14 := run_terminal_read_x r13
  have r15 := run_terminal_records_x r14
  have r16 := run_terminal_generate_x r15
  have r17 := run_card_generate_y r16
  have r18 := run_card_open_y r17
  have r19 := run_receive_c r18
  have r20 := run_process_send_c r19
  have r21 := run_issuer_c r20
  simpa [fullTraceC, prefixX, List.append_assoc] using r21

def ActionIn (g : Fact) : Prop := ∃ acts ∈ fullTraceC, g ∈ acts

def postCA : List (List Fact) := trIssuer ++ trCardCreate ++ trRecords ++ trATC ++ trCardGpo ++ trTerminalKeys ++ trTerminalGpoResp ++ trTerminalRrp ++ trCardRrpX ++ trCardRead ++ trCardKey ++ trCardOpen ++ trCardHash ++ trTerminalRead ++ trTerminalRecords ++ trTerminalGenerateB ++ trTerminalX ++ trCardGenerateC ++ trCardOpenA ++ trAtcC ++ trReceiveC ++ trProcessSend ++ trNetworkC ++ trIssuerReceiveC ++ trIssuerProcessC ++ trIssuerCommitC
def preIssuer : List (List Fact) := trCA ++ [[]]
def postIssuer : List (List Fact) := trCardCreate ++ trRecords ++ trATC ++ trCardGpo ++ trTerminalKeys ++ trTerminalGpoResp ++ trTerminalRrp ++ trCardRrpX ++ trCardRead ++ trCardKey ++ trCardOpen ++ trCardHash ++ trTerminalRead ++ trTerminalRecords ++ trTerminalGenerateB ++ trTerminalX ++ trCardGenerateC ++ trCardOpenA ++ trAtcC ++ trReceiveC ++ trProcessSend ++ trNetworkC ++ trIssuerReceiveC ++ trIssuerProcessC ++ trIssuerCommitC
def preCardGpo : List (List Fact) := trCA ++ trIssuer ++ trCardCreate ++ trRecords ++ trATC ++ (List.replicate bCardGpoIn.deriv.length [] ++ [[kFact bCardGpoIn.eval]] ++ [[]])
def postCardGpo : List (List Fact) := trTerminalKeys ++ trTerminalGpoResp ++ trTerminalRrp ++ trCardRrpX ++ trCardRead ++ trCardKey ++ trCardOpen ++ trCardHash ++ trTerminalRead ++ trTerminalRecords ++ trTerminalGenerateB ++ trTerminalX ++ trCardGenerateC ++ trCardOpenA ++ trAtcC ++ trReceiveC ++ trProcessSend ++ trNetworkC ++ trIssuerReceiveC ++ trIssuerProcessC ++ trIssuerCommitC
def preAmount : List (List Fact) := prefixX
def postAmount : List (List Fact) := (List.replicate bGenerateAcInA.deriv.length [] ++ [[kFact bGenerateAcInA.eval]] ++ [actsGenerateA]) ++ trTerminalX ++ trCardGenerateC ++ trCardOpenA ++ trAtcC ++ trReceiveC ++ trProcessSend ++ trNetworkC ++ trIssuerReceiveC ++ trIssuerProcessC ++ trIssuerCommitC
def preIssuerReceive : List (List Fact) := prefixX ++ trTerminalGenerateB ++ trTerminalX ++ trCardGenerateC ++ trCardOpenA ++ trAtcC ++ trReceiveC ++ trProcessSend ++ trNetworkC
def postIssuerReceive : List (List Fact) := trIssuerProcessC ++ trIssuerCommitC
def preCommit : List (List Fact) := prefixX ++ trTerminalGenerateB ++ trTerminalX ++ trCardGenerateC ++ trCardOpenA ++ trAtcC ++ trReceiveC ++ trProcessSend ++ trNetworkC ++ trIssuerReceiveC ++ trIssuerProcessC

theorem getElem_pre_post : ∀ {α : Type} {pre post : List α} {a : α} {n : Nat}, a ∉ pre → a ∉ post → (pre ++ [a] ++ post)[n]? = some a → n = pre.length := by
  intro α pre post a n hp hq h
  rw [List.append_assoc] at h
  by_cases hn : n < pre.length
  · rw [List.getElem?_append_left hn] at h
    exact (hp (List.mem_of_getElem? h)).elim
  · have hn' : pre.length ≤ n := Nat.le_of_not_gt hn
    rw [List.getElem?_append_right hn'] at h
    change (a :: post)[n - pre.length]? = some a at h
    by_cases heq : n = pre.length
    · exact heq
    · have hgt : pre.length < n := by omega
      have hidx : n - pre.length = (n - pre.length - 1) + 1 := by omega
      rw [hidx, List.getElem?_cons_succ] at h
      exact (hq (List.mem_of_getElem? h)).elim

def preCA : List (List Fact) := [[]]

theorem pos_issuer : ∀ {n : Nat}, fullTraceC[n]? = some actsIssuer → n = preIssuer.length := by
  intro n h
  rw [show fullTraceC = preIssuer ++ [actsIssuer] ++ postIssuer by decide] at h
  exact getElem_pre_post (by decide) (by decide) h

theorem pos_cardgpo : ∀ {n : Nat}, fullTraceC[n]? = some actsCardGpo → n = preCardGpo.length := by
  intro n h
  rw [show fullTraceC = preCardGpo ++ [actsCardGpo] ++ postCardGpo by decide] at h
  exact getElem_pre_post (by decide) (by decide) h

theorem pos_ca : ∀ {n : Nat}, fullTraceC[n]? = some actsCA → n = preCA.length := by
  intro n h
  rw [show fullTraceC = preCA ++ [actsCA] ++ postCA by decide] at h
  exact getElem_pre_post (by decide) (by decide) h

theorem pos_amount : ∀ {n : Nat}, fullTraceC[n]? = some actsAmount → n = preAmount.length := by
  intro n h
  rw [show fullTraceC = preAmount ++ [actsAmount] ++ postAmount by decide] at h
  exact getElem_pre_post (by decide) (by decide) h

theorem pos_commit : ∀ {n : Nat}, fullTraceC[n]? = some actsIssuerCommitC → n = preCommit.length := by
  intro n h
  rw [show fullTraceC = preCommit ++ [actsIssuerCommitC] ++ [] by decide] at h
  exact getElem_pre_post (by decide) (by decide) h

theorem pos_issuer_receive : ∀ {n : Nat}, fullTraceC[n]? = some actsIssuerReceiveC → n = preIssuerReceive.length := by
  intro n h
  rw [show fullTraceC = preIssuerReceive ++ [actsIssuerReceiveC] ++ postIssuerReceive by decide] at h
  exact getElem_pre_post (by decide) (by decide) h

theorem no_compromise : ∀ (A : Term), ¬ ActionIn ⟨⟨"Compromise", false, 1⟩, [A]⟩ := by
  intro A h
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)

theorem no_eq : ∀ (a b : Term), ¬ ActionIn ⟨⟨"Eq", false, 2⟩, [a, b]⟩ := by
  intro a b h
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)

theorem no_running_target : ¬ ActionIn ⟨⟨"Running", false, 3⟩, [panT, issuerT, pairT (pubT "Card") (pairT issuerT transactionC)]⟩ := by
  intro h
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals simp [transactionC, transactionCardC, odcvmT, pubT, pairT, fn2T, issuerT, terminalT, panT, frT] at hg

theorem no_neq_self : ∀ (a : Term), ¬ ActionIn ⟨⟨"NEq", false, 2⟩, [a, a]⟩ := by
  intro a h
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals obtain ⟨h1, h2⟩ := hg
  all_goals rw [h1] at h2
  all_goals simp [fn1T, pubT] at h2

theorem valid_cvm_cases : ∀ {g : Fact}, ActionIn g → g.symbol.name = "ValidCVM" → g = ⟨⟨"ValidCVM", false, 1⟩, [odcvmT]⟩ := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem role_cases : ∀ {g : Fact}, ActionIn g → g.symbol.name = "Role" → g = ⟨⟨"Role", false, 2⟩, [caT, pubT "CA"]⟩ ∨ g = ⟨⟨"Role", false, 2⟩, [issuerT, pubT "Issuer"]⟩ ∨ g = ⟨⟨"Role", false, 2⟩, [panT, pubT "Card"]⟩ ∨ g = ⟨⟨"Role", false, 2⟩, [terminalT, pubT "Terminal"]⟩ := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem once_cases : ∀ {g : Fact}, ActionIn g → g.symbol.name = "Once" → g = ⟨⟨"Once", false, 1⟩, [caT]⟩ ∨ g = ⟨⟨"Once", false, 1⟩, [issuerT]⟩ ∨ g = ⟨⟨"Once", false, 1⟩, [pairT amountT (pubT "Amount")]⟩ ∨ g = ⟨⟨"Once", false, 1⟩, [pairT panT (pairT atcFreshT (pubT "Card"))]⟩ ∨ g = ⟨⟨"Once", false, 1⟩, [pairT panT (pairT atcFreshT issuerT)]⟩ := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem compatible_cvm_cases : ∀ {g : Fact}, ActionIn g → g.symbol.name = "CompatibleCVM" → g = ⟨⟨"CompatibleCVM", false, 2⟩, [pubT "NoCVM", odcvmT]⟩ := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem onecard_cases : ∀ {g : Fact}, ActionIn g → g.symbol.name = "OneCard" → g = ⟨⟨"OneCard", false, 0⟩, []⟩ := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem supported_cvm_cases : ∀ {g : Fact}, ActionIn g → g.symbol.name = "SupportedCVM" → g = ⟨⟨"SupportedCVM", false, 2⟩, [panT, odcvmT]⟩ := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem no_compromise_symbol : ∀ {g : Fact}, ActionIn g → g.symbol.name = "Compromise" → False := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem no_eq_symbol : ∀ {g : Fact}, ActionIn g → g.symbol.name = "Eq" → False := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem no_neq_self_E : ∀ {a : Term} {g : Fact}, ActionIn g → Fact.EqE thy.equations thy.sig ⟨⟨"NEq", false, 2⟩, [a, a]⟩ g → False := by
  intro a g h he
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals try aesop
  all_goals simp [Fact.EqE] at he
  · obtain ⟨h1, h2⟩ := he
    have h12 : EqE thy.equations thy.sig (fn1T ⟨"snd", 1⟩ aipT) (pubT "CopyIAD") := EqE.trans (EqE.symm h1) h2
    have hsnd : EqE thy.equations thy.sig (fn1T ⟨"snd", 1⟩ aipT) (pubT "NoCopyIAD") := by
      simpa [aipT, pairT, fn2T, pubT] using thy_eqe_snd (pubT "NoLocalAuth") (pubT "NoCopyIAD") (by simp [pubT]) (by simp [pubT]) (by simp [pubT]) (by simp [pubT])
    exact pub_not_eqE "NoCopyIAD" "CopyIAD" (by decide) (EqE.trans (EqE.symm hsnd) h12)
  · obtain ⟨h1, h2⟩ := he
    exact pub_not_eqE "NoCVM" "OnlinePIN" (by decide) (EqE.trans (EqE.symm h1) h2)

theorem adm_equal : restriction_equal.holds thy.equations thy.sig (Trace.ofLists fullTraceC) := by
  intro θ
  simp only [restriction_equal, Formula.sat]
  intro a b i h
  have h' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"Eq", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "i" _).1 h
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h'
  apply (no_eq_symbol ⟨acts, acts_mem_of_getElem? hacts, hg⟩ ?_).elim
  have hs := he.1
  simp only [Fact.subst_symbol] at hs
  rw [← hs]

theorem adm_not_equal : restriction_not_equal.holds thy.equations thy.sig (Trace.ofLists fullTraceC) := by
  intro θ
  simp only [restriction_not_equal, Formula.sat]
  intro a i h
  have h' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"NEq", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"a", .msg⟩]⟩ "i" _).1 h
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h'
  exact no_neq_self_E ⟨acts, acts_mem_of_getElem? hacts, hg⟩ he

theorem adm_supported_cvm : restriction_supported_CVM.holds thy.equations thy.sig (Trace.ofLists fullTraceC) := by
  intro θ
  simp only [restriction_supported_CVM, Formula.sat]
  intro PAN i j h
  rcases h with ⟨h1, h2⟩
  have h1' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"SupportedCVM", false, 2⟩, [.var ⟨"PAN", .msg⟩, .const (.pub "OnlinePIN")]⟩ "i" _).1 h1
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h1'
  have ha : ActionIn g := ⟨acts, acts_mem_of_getElem? hacts, hg⟩
  have hs : g.symbol.name = "SupportedCVM" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hc := supported_cvm_cases ha hs
  subst g
  simp [Fact.EqE] at he
  exact pub_not_eqE "OnlinePIN" "ODCVM" (by decide) he.2

theorem adm_compatible_cvm : restriction_compatible_CVM.holds thy.equations thy.sig (Trace.ofLists fullTraceC) := by
  intro θ
  simp only [restriction_compatible_CVM, Formula.sat]
  intro CVM1 CVM2 i h
  have h' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"CompatibleCVM", false, 2⟩, [.var ⟨"CVM1", .msg⟩, .var ⟨"CVM2", .msg⟩]⟩ "i" _).1 h
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h'
  have ha : ActionIn g := ⟨acts, acts_mem_of_getElem? hacts, hg⟩
  have hs : g.symbol.name = "CompatibleCVM" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hc := compatible_cvm_cases ha hs
  subst g
  apply Or.inl
  simp [Fact.EqE] at he
  exact he.1

theorem adm_valid_cvm : restriction_valid_CVM.holds thy.equations thy.sig (Trace.ofLists fullTraceC) := by
  intro θ
  simp only [restriction_valid_CVM, Formula.sat]
  intro CVM i h
  have h' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"ValidCVM", false, 1⟩, [.var ⟨"CVM", .msg⟩]⟩ "i" _).1 h
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h'
  have ha : ActionIn g := ⟨acts, acts_mem_of_getElem? hacts, hg⟩
  have hs : g.symbol.name = "ValidCVM" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hc := valid_cvm_cases ha hs
  subst g
  apply Or.inr
  simpa [Fact.EqE, odcvmT, pubT] using he

theorem once_ne_ca_amount : ¬ EqE thy.equations thy.sig caT onceAmountT := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 1
  simp [cModel, cFn, caT, onceAmountT, pairT, fn2T, amountT, pubT, pubCode, vPair, vBit, vArg1] at hn

theorem once_ne_ca_issuer : ¬ EqE thy.equations thy.sig caT issuerT := by
  exact pub_not_eqE "CA" "Issuer" (by decide)

theorem once_ne_card_issuerCard : ¬ EqE thy.equations thy.sig onceCardT (pairT panT (pairT atcFreshT issuerT)) := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 11
  simp [cModel, cFn, onceCardT, pairT, fn2T, issuerT, panT, atcFreshT, pubT, frT, pubCode, vPair, vBit, vArg1] at hn

theorem once_ne_ca_issuerCard : ¬ EqE thy.equations thy.sig caT (pairT panT (pairT atcFreshT issuerT)) := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 1
  simp [cModel, cFn, caT, pairT, fn2T, issuerT, panT, atcFreshT, pubT, frT, pubCode, vPair, vBit, vArg0, vArg1] at hn

theorem once_ne_ca_card : ¬ EqE thy.equations thy.sig caT onceCardT := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 1
  simp [cModel, cFn, caT, onceCardT, pairT, fn2T, panT, atcFreshT, pubT, frT, pubCode, vPair, vBit, vArg0, vArg1] at hn

theorem once_ne_issuer_amount : ¬ EqE thy.equations thy.sig issuerT onceAmountT := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 2
  simp [cModel, cFn, issuerT, onceAmountT, pairT, fn2T, amountT, pubT, pubCode, vPair, vBit, vArg0, vArg1] at hn

theorem once_ne_issuer_card : ¬ EqE thy.equations thy.sig issuerT onceCardT := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 2
  simp [cModel, cFn, issuerT, onceCardT, pairT, fn2T, panT, atcFreshT, pubT, frT, pubCode, vPair, vBit, vArg0, vArg1] at hn

theorem once_ne_amount_card : ¬ EqE thy.equations thy.sig onceAmountT onceCardT := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 20
  simp [cModel, cFn, onceAmountT, onceCardT, pairT, fn2T, amountT, panT, atcFreshT, pubT, frT, pubCode, vPair, vBit, vArg0, vArg1] at hn

theorem once_ne_issuer_issuerCard : ¬ EqE thy.equations thy.sig issuerT (pairT panT (pairT atcFreshT issuerT)) := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 2
  simp [cModel, cFn, issuerT, pairT, fn2T, issuerT, panT, atcFreshT, pubT, frT, pubCode, vPair, vBit, vArg0, vArg1] at hn

theorem once_ne_amount_issuerCard : ¬ EqE thy.equations thy.sig onceAmountT (pairT panT (pairT atcFreshT issuerT)) := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 20
  simp [cModel, cFn, onceAmountT, pairT, fn2T, amountT, issuerT, panT, atcFreshT, pubT, frT, pubCode, vPair, vBit, vArg0, vArg1] at hn

theorem once_acts_cases : ∀ {acts : List Fact}, acts ∈ fullTraceC → (∃ g ∈ acts, g.symbol.name = "Once") → acts = actsCA ∨ acts = actsIssuer ∨ acts = actsAmount ∨ acts = actsCardGpo ∨ acts = actsIssuerReceiveC := by
  intro acts hacts hex
  rcases hex with ⟨g, hg, hs⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem once_position : ∀ {a : Term} {g : Fact} {n : Nat} {acts : List Fact}, ActionIn g → Fact.EqE thy.equations thy.sig ⟨⟨"Once", false, 1⟩, [a]⟩ g → fullTraceC[n]? = some acts → g ∈ acts → (n = preCA.length ∧ EqE thy.equations thy.sig a caT) ∨ (n = preIssuer.length ∧ EqE thy.equations thy.sig a issuerT) ∨ (n = preAmount.length ∧ EqE thy.equations thy.sig a onceAmountT) ∨ (n = preCardGpo.length ∧ EqE thy.equations thy.sig a onceCardT) ∨ (n = preIssuerReceive.length ∧ EqE thy.equations thy.sig a (pairT panT (pairT atcFreshT issuerT))) := by
  intro a g n acts ha he hacts hg
  have hs : g.symbol.name = "Once" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hac := once_acts_cases (acts_mem_of_getElem? hacts) ⟨g, hg, hs⟩
  rcases hac with rfl | rfl | rfl | rfl | rfl
  · simp [actsCA] at hg
    rcases hg with rfl | rfl | rfl <;> simp [Fact.EqE] at he
    exact Or.inl ⟨pos_ca hacts, by simpa [Fact.EqE] using he⟩
  · simp [actsIssuer] at hg
    rcases hg with rfl | rfl <;> simp [Fact.EqE] at he
    exact Or.inr (Or.inl ⟨pos_issuer hacts, by simpa [Fact.EqE] using he⟩)
  · simp [actsAmount] at hg
    subst g
    exact Or.inr (Or.inr (Or.inl ⟨pos_amount hacts, by simpa [Fact.EqE, onceAmountT] using he⟩))
  · simp [actsCardGpo] at hg
    rcases hg with rfl | rfl <;> simp [Fact.EqE] at he
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨pos_cardgpo hacts, by simpa [Fact.EqE, onceCardT] using he⟩)))
  · simp [actsIssuerReceiveC] at hg
    rcases hg with rfl | rfl <;> simp [Fact.EqE] at he
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨pos_issuer_receive hacts, by simpa [Fact.EqE] using he⟩)))

theorem adm_once : restriction_once.holds thy.equations thy.sig (Trace.ofLists fullTraceC) := by
  intro θ
  simp only [restriction_once, Formula.sat]
  intro a i j h
  rcases h with ⟨h1, h2⟩
  have h1' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"Once", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "i" _).1 h1
  have h2' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"Once", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "j" _).1 h2
  obtain ⟨n1, ht1, acts1, hacts1, g1, hg1, he1⟩ := h1'
  obtain ⟨n2, ht2, acts2, hacts2, g2, hg2, he2⟩ := h2'
  have hp1 := once_position ⟨acts1, acts_mem_of_getElem? hacts1, hg1⟩ he1 hacts1 hg1
  have hp2 := once_position ⟨acts2, acts_mem_of_getElem? hacts2, hg2⟩ he2 hacts2 hg2
  rcases hp1 with (⟨hn1, ha1⟩ | ⟨hn1, ha1⟩ | ⟨hn1, ha1⟩ | ⟨hn1, ha1⟩ | ⟨hn1, ha1⟩)
  <;> rcases hp2 with (⟨hn2, ha2⟩ | ⟨hn2, ha2⟩ | ⟨hn2, ha2⟩ | ⟨hn2, ha2⟩ | ⟨hn2, ha2⟩)
  all_goals first
    | (rw [Valuation.time_of_eq ht1, Valuation.time_of_eq ht2]; subst n1; subst n2; rfl)
    | (exact (once_ne_ca_issuer (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_ca_issuer (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_ca_amount (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_ca_amount (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_ca_card (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_ca_card (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_ca_issuerCard (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_ca_issuerCard (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_issuer_amount (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_issuer_amount (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_issuer_card (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_issuer_card (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_issuer_issuerCard (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_issuer_issuerCard (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_amount_card (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_amount_card (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_amount_issuerCard (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_amount_issuerCard (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_card_issuerCard (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_card_issuerCard (EqE.trans (EqE.symm ha2) ha1)).elim)

theorem role_ne_ca_terminal : ¬ EqE thy.equations thy.sig caT terminalT := by
  exact pub_not_eqE "CA" "Terminal" (by decide)

theorem role_ne_issuer_terminal : ¬ EqE thy.equations thy.sig issuerT terminalT := by
  exact pub_not_eqE "Issuer" "Terminal" (by decide)

theorem role_ne_ca_pan : ¬ EqE thy.equations thy.sig caT panT := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 100
  simp [cModel, cFn, caT, panT, pubT, frT, pubCode, vBit] at hn

theorem role_ne_terminal_pan : ¬ EqE thy.equations thy.sig terminalT panT := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 100
  simp [cModel, cFn, terminalT, panT, pubT, frT, pubCode, vBit] at hn

theorem role_ne_issuer_pan : ¬ EqE thy.equations thy.sig issuerT panT := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 100
  simp [cModel, cFn, issuerT, panT, pubT, frT, pubCode, vBit] at hn

theorem role_args : ∀ {A r : Term} {g : Fact}, ActionIn g → Fact.EqE thy.equations thy.sig ⟨⟨"Role", false, 2⟩, [A, r]⟩ g → (EqE thy.equations thy.sig A caT ∧ EqE thy.equations thy.sig r (pubT "CA")) ∨ (EqE thy.equations thy.sig A issuerT ∧ EqE thy.equations thy.sig r (pubT "Issuer")) ∨ (EqE thy.equations thy.sig A panT ∧ EqE thy.equations thy.sig r (pubT "Card")) ∨ (EqE thy.equations thy.sig A terminalT ∧ EqE thy.equations thy.sig r (pubT "Terminal")) := by
  intro A r g ha he
  have hs : g.symbol.name = "Role" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  rcases role_cases ha hs with rfl | rfl | rfl | rfl
  · left
    simpa [Fact.EqE] using he
  · right; left
    simpa [Fact.EqE] using he
  · right; right; left
    simpa [Fact.EqE] using he
  · right; right; right
    simpa [Fact.EqE] using he

theorem adm_unique_role : restriction_unique_role.holds thy.equations thy.sig (Trace.ofLists fullTraceC) := by
  intro θ
  simp only [restriction_unique_role, Formula.sat]
  intro A r1 r2 i j h
  rcases h with ⟨h1, h2⟩
  have h1' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"Role", false, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"r1", .msg⟩]⟩ "i" _).1 h1
  have h2' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"Role", false, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"r2", .msg⟩]⟩ "j" _).1 h2
  obtain ⟨n1, ht1, acts1, hacts1, g1, hg1, he1⟩ := h1'
  obtain ⟨n2, ht2, acts2, hacts2, g2, hg2, he2⟩ := h2'
  have hp1 := role_args ⟨acts1, acts_mem_of_getElem? hacts1, hg1⟩ he1
  have hp2 := role_args ⟨acts2, acts_mem_of_getElem? hacts2, hg2⟩ he2
  rcases hp1 with (⟨ha1, hr1⟩ | ⟨ha1, hr1⟩ | ⟨ha1, hr1⟩ | ⟨ha1, hr1⟩)
  <;> rcases hp2 with (⟨ha2, hr2⟩ | ⟨ha2, hr2⟩ | ⟨ha2, hr2⟩ | ⟨ha2, hr2⟩)
  all_goals first
    | (exact EqE.trans hr1 (EqE.symm hr2))
    | (exact (once_ne_ca_issuer (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_ca_issuer (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (role_ne_ca_terminal (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (role_ne_ca_terminal (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (role_ne_ca_pan (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (role_ne_ca_pan (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (role_ne_issuer_terminal (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (role_ne_issuer_terminal (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (role_ne_issuer_pan (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (role_ne_issuer_pan (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (role_ne_terminal_pan (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (role_ne_terminal_pan (EqE.trans (EqE.symm ha2) ha1)).elim)

theorem transactionC_facts : transactionC.isGround = true ∧ transactionC.wellSorted thy.sig ∧ transactionC.sort ≼ .msg := by
  simp [transactionC, correctMACB, sessionKeyC, xB, iadA, aipT, panT, atcFreshT, mkT, amountT, unT, odcvmT, pairT, macT, fT, fn2T, pubT, frT, Term.isGround, Term.wellSorted, thy, Term.sort]

theorem onecard_acts_cases : ∀ {acts : List Fact}, acts ∈ fullTraceC → (∃ g ∈ acts, g.symbol.name = "OneCard") → acts = actsCardGpo := by
  intro acts hacts hex
  rcases hex with ⟨g, hg, hs⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem onecard_position : ∀ {g : Fact} {n : Nat} {acts : List Fact}, ActionIn g → Fact.EqE thy.equations thy.sig ⟨⟨"OneCard", false, 0⟩, []⟩ g → fullTraceC[n]? = some acts → g ∈ acts → n = preCardGpo.length := by
  intro g n acts ha he hacts hg
  have hs : g.symbol.name = "OneCard" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hac := onecard_acts_cases (acts_mem_of_getElem? hacts) ⟨g, hg, hs⟩
  subst acts
  simp [actsCardGpo] at hg
  rcases hg with rfl | rfl <;> simp [Fact.EqE] at he
  exact pos_cardgpo hacts

theorem transactionC_ne_transactionCardC : ¬ EqE thy.equations thy.sig transactionC transactionCardC := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 59
  simp [cModel, cFn, transactionC, transactionCardC, pairT, fn2T, panT, aipT, odcvmT, pubT, frT, pubCode, vPair, vBit, vArg0, vArg1] at hn

theorem runningData_ne : ¬ EqE thy.equations thy.sig (pairT (pubT "Card") (pairT issuerT transactionC)) (pairT (pubT "Card") (pairT issuerT transactionCardC)) := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 239
  simp [cModel, cFn, transactionC, transactionCardC, pairT, fn2T, issuerT, panT, aipT, odcvmT, pubT, frT, pubCode, vPair, vBit, vArg0, vArg1] at hn

theorem no_running_target_E : ∀ {g : Fact}, ActionIn g → Fact.EqE thy.equations thy.sig ⟨⟨"Running", false, 3⟩, [panT, issuerT, pairT (pubT "Card") (pairT issuerT transactionC)]⟩ g → False := by
  intro g h he
  rcases h with ⟨acts, hacts, hg⟩
  simp [fullTraceC, prefixX, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trCardRrpX, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalRead, trTerminalRecords, trTerminalGenerateB, trTerminalX, trCardGenerateC, trCardOpenA, trAtcC, trReceiveC, trProcessSend, trNetworkC, trIssuerReceiveC, trIssuerProcessC, trIssuerCommitC, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerateA, actsCardGenerateC, actsReceiveC, actsIssuerReceiveC, actsIssuerProcessC, actsIssuerCommitC, bAIP, bCardGpoIn, bSkcT, bSkiT, bGpoResp, bCardRrpInU, bReadRecordIn, bSkcC, bDrreIn, bRecordsC, bGenerateAcInA, bAcMsgC, bOuterMACC, bInnerMACC, bAcCoreC, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals try aesop
  all_goals simp [Fact.EqE, transactionC, transactionCardC, odcvmT, pubT, pairT, fn2T] at he
  all_goals rcases he with ⟨h1, h2, h3⟩
  all_goals first
    | (exact (role_ne_issuer_terminal h2).elim)
    | (exact (role_ne_terminal_pan (EqE.symm h1)).elim)
    | (exact (role_ne_issuer_pan (EqE.symm h1)).elim)
    | (exact (runningData_ne h3).elim)

theorem admissible_full : thy.Admissible (Trace.ofLists fullTraceC) := by
  intro ρ hρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact adm_equal
  · exact adm_not_equal
  · exact adm_once
  · exact adm_unique_role
  · exact adm_valid_cvm
  · exact adm_supported_cvm
  · exact adm_compatible_cvm

theorem commit_get : fullTraceC[preCommit.length]? = some actsIssuerCommitC := by
  rw [show fullTraceC = preCommit ++ [actsIssuerCommitC] ++ [] by decide]
  rw [List.append_assoc]
  rw [List.getElem?_append_right (by simp)]
  simp

def CexActionIn (g : Fact) : Prop := ∃ acts ∈ cexTrace, g ∈ acts

def cexPreAmount : List (List Fact) := trCA ++ trIssuer ++ trCardCreate ++ trRecords ++ trATC ++ trCardGpo ++ trCardRrp ++ trCardRead ++ trCardKey ++ trCardOpen ++ trCardHash ++ trTerminalKeys ++ trTerminalGpoResp ++ trTerminalRrp ++ trTerminalRead ++ trTerminalRecords

def cexPreCommit : List (List Fact) := cexPreAmount ++ trTerminalGenerate ++ trTerminalX ++ trReceiveAC ++ trProcessSend

def cexPreDecline : List (List Fact) := cexPreCommit ++ trCommit ++ [[]]

theorem cex_no_eq_symbol : ∀ {g : Fact}, CexActionIn g → g.symbol.name = "Eq" → False := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem cex_no_supported_cvm_symbol : ∀ {g : Fact}, CexActionIn g → g.symbol.name = "SupportedCVM" → False := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem cex_no_compromise_symbol : ∀ {g : Fact}, CexActionIn g → g.symbol.name = "Compromise" → False := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem correctMACT_ne_badACT : ¬ EqE thy.equations thy.sig correctMACT badACT := by
  apply Model.not_eqE cModel_sound (fun _ => vZero)
  intro h
  have hn := congrFun h 12
  simp [cModel, cFn, correctMACT, macT, fn2T, badACT, pubT, pubCode, vBit, vZero] at hn

theorem cex_no_neq_self_E : ∀ {a : Term} {g : Fact}, CexActionIn g → Fact.EqE thy.equations thy.sig ⟨⟨"NEq", false, 2⟩, [a, a]⟩ g → False := by
  intro a g h he
  rcases h with ⟨acts, hacts, hg⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals try aesop
  all_goals simp [Fact.EqE] at he
  · obtain ⟨h1, h2⟩ := he
    exact correctMACT_ne_badACT (EqE.trans (EqE.symm h1) h2)
  · obtain ⟨h1, h2⟩ := he
    have h12 : EqE thy.equations thy.sig (fn1T ⟨"snd", 1⟩ aipT) (pubT "CopyIAD") := EqE.trans (EqE.symm h1) h2
    have hsnd : EqE thy.equations thy.sig (fn1T ⟨"snd", 1⟩ aipT) (pubT "NoCopyIAD") := by
      simpa [aipT, pairT, fn2T, pubT] using thy_eqe_snd (pubT "NoLocalAuth") (pubT "NoCopyIAD") (by simp [pubT]) (by simp [pubT]) (by simp [pubT]) (by simp [pubT])
    exact pub_not_eqE "NoCopyIAD" "CopyIAD" (by decide) (EqE.trans (EqE.symm hsnd) h12)

theorem cex_pos_issuer : ∀ {n : Nat}, cexTrace[n]? = some actsIssuer → n = preIssuer.length := by
  intro n h
  rw [show cexTrace = preIssuer ++ [actsIssuer] ++ cexTrace.drop (preIssuer.length + 1) by decide] at h
  exact getElem_pre_post (by decide) (by decide) h

theorem cex_pos_cardgpo : ∀ {n : Nat}, cexTrace[n]? = some actsCardGpo → n = preCardGpo.length := by
  intro n h
  rw [show cexTrace = preCardGpo ++ [actsCardGpo] ++ cexTrace.drop (preCardGpo.length + 1) by decide] at h
  exact getElem_pre_post (by decide) (by decide) h

theorem cex_pos_ca : ∀ {n : Nat}, cexTrace[n]? = some actsCA → n = preCA.length := by
  intro n h
  rw [show cexTrace = preCA ++ [actsCA] ++ cexTrace.drop (preCA.length + 1) by decide] at h
  exact getElem_pre_post (by decide) (by decide) h

theorem cex_pos_amount : ∀ {n : Nat}, cexTrace[n]? = some actsAmount → n = cexPreAmount.length := by
  intro n h
  rw [show cexTrace = cexPreAmount ++ [actsAmount] ++ cexTrace.drop (cexPreAmount.length + 1) by decide] at h
  exact getElem_pre_post (by decide) (by decide) h

theorem cex_commit_get : cexTrace[cexPreCommit.length]? = some actsCommit := by
  set_option maxRecDepth 10000 in
    rw [show cexTrace = cexPreCommit ++ [actsCommit] ++ trDecline by decide]
    simp

theorem cex_decline_get : cexTrace[cexPreDecline.length]? = some actsDecline := by
  set_option maxRecDepth 10000 in
    rw [show cexTrace = cexPreDecline ++ [actsDecline] ++ [] by decide]
    simp

theorem cex_pos_decline : ∀ {n : Nat}, cexTrace[n]? = some actsDecline → n = cexPreDecline.length := by
  intro n h
  set_option maxRecDepth 10000 in
    rw [show cexTrace = cexPreDecline ++ [actsDecline] ++ [] by decide] at h
    exact getElem_pre_post (by decide) (by decide) h

theorem cex_pos_commit : ∀ {n : Nat}, cexTrace[n]? = some actsCommit → n = cexPreCommit.length := by
  intro n h
  set_option maxRecDepth 10000 in
    rw [show cexTrace = cexPreCommit ++ [actsCommit] ++ trDecline by decide] at h
    exact getElem_pre_post (by decide) (by decide) h

theorem cex_valid_cvm_cases : ∀ {g : Fact}, CexActionIn g → g.symbol.name = "ValidCVM" → g = ⟨⟨"ValidCVM", false, 1⟩, [pubT "NoCVM"]⟩ := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem cex_role_args : ∀ {A r : Term} {g : Fact}, CexActionIn g → Fact.EqE thy.equations thy.sig ⟨⟨"Role", false, 2⟩, [A, r]⟩ g → (EqE thy.equations thy.sig A caT ∧ EqE thy.equations thy.sig r (pubT "CA")) ∨ (EqE thy.equations thy.sig A issuerT ∧ EqE thy.equations thy.sig r (pubT "Issuer")) ∨ (EqE thy.equations thy.sig A panT ∧ EqE thy.equations thy.sig r (pubT "Card")) ∨ (EqE thy.equations thy.sig A terminalT ∧ EqE thy.equations thy.sig r (pubT "Terminal")) := by
  intro A r g ha he
  have hs : g.symbol.name = "Role" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  rcases ha with ⟨acts, hacts, hg⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals try aesop
  · left
    simpa [Fact.EqE] using he
  · right; left
    simpa [Fact.EqE] using he
  · right; right; left
    simpa [Fact.EqE] using he
  · right; right; right
    simpa [Fact.EqE] using he

theorem cex_compatible_cvm_cases : ∀ {g : Fact}, CexActionIn g → g.symbol.name = "CompatibleCVM" → g = ⟨⟨"CompatibleCVM", false, 2⟩, [pubT "NoCVM", pubT "NoCVM"]⟩ := by
  intro g h hs
  rcases h with ⟨acts, hacts, hg⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem cex_onecard_acts_cases : ∀ {acts : List Fact}, acts ∈ cexTrace → (∃ g ∈ acts, g.symbol.name = "OneCard") → acts = actsCardGpo := by
  intro acts hacts hex
  rcases hex with ⟨g, hg, hs⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem cex_once_acts_cases : ∀ {acts : List Fact}, acts ∈ cexTrace → (∃ g ∈ acts, g.symbol.name = "Once") → acts = actsCA ∨ acts = actsIssuer ∨ acts = actsCardGpo ∨ acts = actsAmount := by
  intro acts hacts hex
  rcases hex with ⟨g, hg, hs⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem cex_onecard_position : ∀ {g : Fact} {n : Nat} {acts : List Fact}, CexActionIn g → Fact.EqE thy.equations thy.sig ⟨⟨"OneCard", false, 0⟩, []⟩ g → cexTrace[n]? = some acts → g ∈ acts → n = preCardGpo.length := by
  intro g n acts ha he hacts hg
  have hs : g.symbol.name = "OneCard" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hac := cex_onecard_acts_cases (acts_mem_of_getElem? hacts) ⟨g, hg, hs⟩
  subst acts
  simp [actsCardGpo] at hg
  rcases hg with rfl | rfl <;> simp [Fact.EqE] at he
  exact cex_pos_cardgpo hacts

theorem cex_once_position : ∀ {a : Term} {g : Fact} {n : Nat} {acts : List Fact}, CexActionIn g → Fact.EqE thy.equations thy.sig ⟨⟨"Once", false, 1⟩, [a]⟩ g → cexTrace[n]? = some acts → g ∈ acts → (n = preCA.length ∧ EqE thy.equations thy.sig a caT) ∨ (n = preIssuer.length ∧ EqE thy.equations thy.sig a issuerT) ∨ (n = cexPreAmount.length ∧ EqE thy.equations thy.sig a onceAmountT) ∨ (n = preCardGpo.length ∧ EqE thy.equations thy.sig a onceCardT) := by
  intro a g n acts ha he hacts hg
  have hs : g.symbol.name = "Once" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hac := cex_once_acts_cases (acts_mem_of_getElem? hacts) ⟨g, hg, hs⟩
  rcases hac with rfl | rfl | rfl | rfl
  · simp [actsCA] at hg
    rcases hg with rfl | rfl | rfl <;> simp [Fact.EqE] at he
    exact Or.inl ⟨cex_pos_ca hacts, by simpa [Fact.EqE] using he⟩
  · simp [actsIssuer] at hg
    rcases hg with rfl | rfl <;> simp [Fact.EqE] at he
    exact Or.inr (Or.inl ⟨cex_pos_issuer hacts, by simpa [Fact.EqE] using he⟩)
  · simp [actsCardGpo] at hg
    rcases hg with rfl | rfl <;> simp [Fact.EqE] at he
    exact Or.inr (Or.inr (Or.inr ⟨cex_pos_cardgpo hacts, by simpa [Fact.EqE, onceCardT] using he⟩))
  · simp [actsAmount] at hg
    subst g
    exact Or.inr (Or.inr (Or.inl ⟨cex_pos_amount hacts, by simpa [Fact.EqE, onceAmountT] using he⟩))

theorem cex_adm_equal : restriction_equal.holds thy.equations thy.sig (Trace.ofLists cexTrace) := by
  intro θ
  simp only [restriction_equal, Formula.sat]
  intro a b i h
  have h' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"Eq", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"b", .msg⟩]⟩ "i" _).1 h
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h'
  apply (cex_no_eq_symbol ⟨acts, acts_mem_of_getElem? hacts, hg⟩ ?_).elim
  have hs := he.1
  simp only [Fact.subst_symbol] at hs
  rw [← hs]

theorem cex_adm_not_equal : restriction_not_equal.holds thy.equations thy.sig (Trace.ofLists cexTrace) := by
  intro θ
  simp only [restriction_not_equal, Formula.sat]
  intro a i h
  have h' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"NEq", false, 2⟩, [.var ⟨"a", .msg⟩, .var ⟨"a", .msg⟩]⟩ "i" _).1 h
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h'
  exact cex_no_neq_self_E ⟨acts, acts_mem_of_getElem? hacts, hg⟩ he

theorem cex_adm_once : restriction_once.holds thy.equations thy.sig (Trace.ofLists cexTrace) := by
  intro θ
  simp only [restriction_once, Formula.sat]
  intro a i j h
  rcases h with ⟨h1, h2⟩
  have h1' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"Once", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "i" _).1 h1
  have h2' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"Once", false, 1⟩, [.var ⟨"a", .msg⟩]⟩ "j" _).1 h2
  obtain ⟨n1, ht1, acts1, hacts1, g1, hg1, he1⟩ := h1'
  obtain ⟨n2, ht2, acts2, hacts2, g2, hg2, he2⟩ := h2'
  have hp1 := cex_once_position ⟨acts1, acts_mem_of_getElem? hacts1, hg1⟩ he1 hacts1 hg1
  have hp2 := cex_once_position ⟨acts2, acts_mem_of_getElem? hacts2, hg2⟩ he2 hacts2 hg2
  rcases hp1 with (⟨hn1, ha1⟩ | ⟨hn1, ha1⟩ | ⟨hn1, ha1⟩ | ⟨hn1, ha1⟩)
  <;> rcases hp2 with (⟨hn2, ha2⟩ | ⟨hn2, ha2⟩ | ⟨hn2, ha2⟩ | ⟨hn2, ha2⟩)
  all_goals first
    | (rw [Valuation.time_of_eq ht1, Valuation.time_of_eq ht2]; subst n1; subst n2; rfl)
    | (exact (once_ne_ca_issuer (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_ca_issuer (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_ca_amount (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_ca_amount (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_ca_card (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_ca_card (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_issuer_amount (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_issuer_amount (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_issuer_card (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_issuer_card (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (once_ne_amount_card (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_amount_card (EqE.trans (EqE.symm ha2) ha1)).elim)

theorem cex_adm_supported_cvm : restriction_supported_CVM.holds thy.equations thy.sig (Trace.ofLists cexTrace) := by
  intro θ
  simp only [restriction_supported_CVM, Formula.sat]
  intro PAN i j h
  rcases h with ⟨h1, h2⟩
  have h1' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"SupportedCVM", false, 2⟩, [.var ⟨"PAN", .msg⟩, .const (.pub "OnlinePIN")]⟩ "i" _).1 h1
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h1'
  apply (cex_no_supported_cvm_symbol ⟨acts, acts_mem_of_getElem? hacts, hg⟩ ?_).elim
  have hs := he.1
  simp only [Fact.subst_symbol] at hs
  rw [← hs]

theorem cex_adm_valid_cvm : restriction_valid_CVM.holds thy.equations thy.sig (Trace.ofLists cexTrace) := by
  intro θ
  simp only [restriction_valid_CVM, Formula.sat]
  intro CVM i h
  have h' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"ValidCVM", false, 1⟩, [.var ⟨"CVM", .msg⟩]⟩ "i" _).1 h
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h'
  have ha : CexActionIn g := ⟨acts, acts_mem_of_getElem? hacts, hg⟩
  have hs : g.symbol.name = "ValidCVM" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hc := cex_valid_cvm_cases ha hs
  subst g
  apply Or.inl
  apply Or.inl
  simpa [Fact.EqE, pubT] using he

theorem cex_adm_unique_role : restriction_unique_role.holds thy.equations thy.sig (Trace.ofLists cexTrace) := by
  intro θ
  simp only [restriction_unique_role, Formula.sat]
  intro A r1 r2 i j h
  rcases h with ⟨h1, h2⟩
  have h1' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"Role", false, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"r1", .msg⟩]⟩ "i" _).1 h1
  have h2' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"Role", false, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"r2", .msg⟩]⟩ "j" _).1 h2
  obtain ⟨n1, ht1, acts1, hacts1, g1, hg1, he1⟩ := h1'
  obtain ⟨n2, ht2, acts2, hacts2, g2, hg2, he2⟩ := h2'
  have hp1 := cex_role_args ⟨acts1, acts_mem_of_getElem? hacts1, hg1⟩ he1
  have hp2 := cex_role_args ⟨acts2, acts_mem_of_getElem? hacts2, hg2⟩ he2
  rcases hp1 with (⟨ha1, hr1⟩ | ⟨ha1, hr1⟩ | ⟨ha1, hr1⟩ | ⟨ha1, hr1⟩)
  <;> rcases hp2 with (⟨ha2, hr2⟩ | ⟨ha2, hr2⟩ | ⟨ha2, hr2⟩ | ⟨ha2, hr2⟩)
  all_goals first
    | (exact EqE.trans hr1 (EqE.symm hr2))
    | (exact (once_ne_ca_issuer (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (once_ne_ca_issuer (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (role_ne_ca_terminal (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (role_ne_ca_terminal (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (role_ne_ca_pan (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (role_ne_ca_pan (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (role_ne_issuer_terminal (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (role_ne_issuer_terminal (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (role_ne_issuer_pan (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (role_ne_issuer_pan (EqE.trans (EqE.symm ha2) ha1)).elim)
    | (exact (role_ne_terminal_pan (EqE.trans (EqE.symm ha1) ha2)).elim)
    | (exact (role_ne_terminal_pan (EqE.trans (EqE.symm ha2) ha1)).elim)

theorem cex_adm_compatible_cvm : restriction_compatible_CVM.holds thy.equations thy.sig (Trace.ofLists cexTrace) := by
  intro θ
  simp only [restriction_compatible_CVM, Formula.sat]
  intro CVM1 CVM2 i h
  have h' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"CompatibleCVM", false, 2⟩, [.var ⟨"CVM1", .msg⟩, .var ⟨"CVM2", .msg⟩]⟩ "i" _).1 h
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h'
  have ha : CexActionIn g := ⟨acts, acts_mem_of_getElem? hacts, hg⟩
  have hs : g.symbol.name = "CompatibleCVM" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hc := cex_compatible_cvm_cases ha hs
  subst g
  apply Or.inl
  simp [Fact.EqE] at he
  exact he.1

theorem cex_admissible : thy.Admissible (Trace.ofLists cexTrace) := by
  intro ρ hρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cex_adm_equal
  · exact cex_adm_not_equal
  · exact cex_adm_once
  · exact cex_adm_unique_role
  · exact cex_adm_valid_cvm
  · exact cex_adm_supported_cvm
  · exact cex_adm_compatible_cvm

def cexTheta : Valuation thy.sig := Valuation.ofList
  [(⟨"t", .msg⟩, transactionT),
   (⟨"i", .temp⟩, tp ((cexPreCommit.length : Rat) + 1)),
   (⟨"j", .temp⟩, tp ((cexPreDecline.length : Rat) + 1))]
  (by simp [transactionT, xT, aipT, amountT, atcT, badACT, iadT, panT, unT, frT,
    pairT, fn2T, pubT, tp, Term.wellSorted, thy])

theorem cex_onecard_unique : ∀ θ : Valuation thy.sig, (Formula.all ⟨"a", .temp⟩ (Formula.all ⟨"b", .temp⟩ (Formula.imp (Formula.and (Formula.act ⟨⟨"OneCard", false, 0⟩, []⟩ "a") (Formula.act ⟨⟨"OneCard", false, 0⟩, []⟩ "b")) (Formula.tpeq "a" "b")))).sat thy.equations thy.sig (Trace.ofLists cexTrace) θ := by
  intro θ
  simp only [Formula.sat]
  intro a b h
  rcases h with ⟨h1, h2⟩
  have h1' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"OneCard", false, 0⟩, []⟩ "a" _).1 h1
  have h2' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"OneCard", false, 0⟩, []⟩ "b" _).1 h2
  obtain ⟨n1, ht1, acts1, hacts1, g1, hg1, he1⟩ := h1'
  obtain ⟨n2, ht2, acts2, hacts2, g2, hg2, he2⟩ := h2'
  have hp1 := cex_onecard_position ⟨acts1, acts_mem_of_getElem? hacts1, hg1⟩ he1 hacts1 hg1
  have hp2 := cex_onecard_position ⟨acts2, acts_mem_of_getElem? hacts2, hg2⟩ he2 hacts2 hg2
  rw [Valuation.time_of_eq ht1, Valuation.time_of_eq ht2, hp1, hp2]

theorem cex_accept_sat : (Formula.act ⟨⟨"TerminalAccepts", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i").sat thy.equations thy.sig (Trace.ofLists cexTrace) cexTheta := by
  apply (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"TerminalAccepts", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i" cexTheta).2
  refine ⟨cexPreCommit.length, ?_, actsCommit, cex_commit_get, ?_⟩
  · rfl
  · refine ⟨⟨⟨"TerminalAccepts", false, 1⟩, [transactionT]⟩, by simp [actsCommit], ?_⟩
    simp [cexTheta, Valuation.ofList, Fact.EqE]
    exact EqE.refl _

theorem cex_decline_sat : (Formula.act ⟨⟨"IssuerDeclines", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "j").sat thy.equations thy.sig (Trace.ofLists cexTrace) cexTheta := by
  apply (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"IssuerDeclines", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "j" cexTheta).2
  refine ⟨cexPreDecline.length, ?_, actsDecline, cex_decline_get, ?_⟩
  · rfl
  · refine ⟨⟨⟨"IssuerDeclines", false, 1⟩, [transactionT]⟩, by simp [actsDecline], ?_⟩
    simp [cexTheta, Valuation.ofList, Fact.EqE]
    exact EqE.refl _

theorem cex_compromise_absent : ∀ (θ : Valuation thy.sig) (A : String) (a : String), ¬ (Formula.act ⟨⟨"Compromise", false, 1⟩, [.var ⟨A, .msg⟩]⟩ a).sat thy.equations thy.sig (Trace.ofLists cexTrace) θ := by
  intro θ A a h
  have h' := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"Compromise", false, 1⟩, [.var ⟨A, .msg⟩]⟩ a θ).1 h
  obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := h'
  apply cex_no_compromise_symbol ⟨acts, acts_mem_of_getElem? hacts, hg⟩ ?_
  have hs := he.1
  simp only [Fact.subst_symbol] at hs
  rw [← hs]

def cexCardActionActs : List Fact := [⟨⟨"FastPhaseAction", false, 1⟩, [panT]⟩]
def cexPreFastAction : List (List Fact) := trCA ++ trIssuer ++ trCardCreate ++ trRecords ++ trATC ++ trCardGpo ++ (List.replicate bCardRrpIn.deriv.length [] ++ [[kFact bCardRrpIn.eval]] ++ [[]])
def cexPreFastStart : List (List Fact) := trCA ++ trIssuer ++ trCardCreate ++ trRecords ++ trATC ++ trCardGpo ++ trCardRrp ++ trCardRead ++ trCardKey ++ trCardOpen ++ trCardHash ++ trTerminalKeys ++ trTerminalGpoResp ++ [[]]

theorem cex_fast_action_acts_cases : ∀ {acts : List Fact}, acts ∈ cexTrace → (∃ g ∈ acts, g.symbol.name = "FastPhaseAction") → acts = cexCardActionActs := by
  intro acts hacts hex
  rcases hex with ⟨g, hg, hs⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, cexCardActionActs, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem cex_fast_start_acts_cases : ∀ {acts : List Fact}, acts ∈ cexTrace → (∃ g ∈ acts, g.symbol.name = "FastPhaseStarts") → acts = actsTerminalRRP := by
  intro acts hacts hex
  rcases hex with ⟨g, hg, hs⟩
  simp [cexTrace, trCA, trIssuer, trCardCreate, trRecords, trATC, trCardGpo, trCardRrp, trCardRead, trCardKey, trCardOpen, trCardHash, trTerminalKeys, trTerminalGpoResp, trTerminalRrp, trTerminalRead, trTerminalRecords, trTerminalGenerate, trTerminalX, trReceiveAC, trProcessSend, trCommit, trDecline, actsCA, actsIssuer, actsCard, actsRecords, actsCardGpo, actsTerminalGpo, actsTerminalRRP, actsTerminalRead, actsAmount, actsGenerate, actsReceiveAC, actsCommit, actsDecline, bAIP, bCardGpoIn, bCardRrpIn, bReadRecordIn, bSkcC, bSkcT, bSkiT, bGpoResp, bDrreIn, bRecordsC, bGenerateAcIn, bAcMsg, bOuterMAC, bInnerMAC, bAcCore, bp, bmac, bkdfc, bkdfi, Build.deriv] at hacts
  repeat' (rcases hacts with (rfl | hacts) <;> try simp [kFact] at hg)
  all_goals aesop

theorem cex_fast_action_position : ∀ {a : Term} {g : Fact} {n : Nat} {acts : List Fact}, Fact.EqE thy.equations thy.sig ⟨⟨"FastPhaseAction", false, 1⟩, [a]⟩ g → cexTrace[n]? = some acts → g ∈ acts → n = cexPreFastAction.length := by
  intro a g n acts he hacts hg
  have hs : g.symbol.name = "FastPhaseAction" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hac := cex_fast_action_acts_cases (acts_mem_of_getElem? hacts) ⟨g, hg, hs⟩
  subst acts
  set_option maxRecDepth 10000 in
    rw [show cexTrace = cexPreFastAction ++ [cexCardActionActs] ++ cexTrace.drop (cexPreFastAction.length + 1) by decide] at hacts
  exact getElem_pre_post (by decide) (by decide) hacts

theorem cex_fast_start_position : ∀ {a : Term} {g : Fact} {n : Nat} {acts : List Fact}, Fact.EqE thy.equations thy.sig ⟨⟨"FastPhaseStarts", false, 1⟩, [a]⟩ g → cexTrace[n]? = some acts → g ∈ acts → n = cexPreFastStart.length := by
  intro a g n acts he hacts hg
  have hs : g.symbol.name = "FastPhaseStarts" := by
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]
  have hac := cex_fast_start_acts_cases (acts_mem_of_getElem? hacts) ⟨g, hg, hs⟩
  subst acts
  set_option maxRecDepth 10000 in
    rw [show cexTrace = cexPreFastStart ++ [actsTerminalRRP] ++ cexTrace.drop (cexPreFastStart.length + 1) by decide] at hacts
  exact getElem_pre_post (by decide) (by decide) hacts

theorem issuer_accepts_minimal_falsified : ¬ thy.AllTraces lemma_issuer_accepts_minimal := by
  intro h
  have hf := h cexTrace.length (Trace.ofLists cexTrace) (Theory.traces_of_run run_counterexample_exact) cex_admissible
  have hf' := hf cexTheta
  simp only [lemma_issuer_accepts_minimal, Formula.sat] at hf'
  have hf'' := hf' ⟨transactionT, ⟨rfl, rfl⟩, by simp [transactionT, xT, aipT, amountT, atcT, badACT, iadT, panT, unT, frT, pairT, fn2T, pubT, Term.wellSorted, thy]⟩ ⟨tp ((cexPreCommit.length : Rat) + 1), ⟨_, rfl⟩, by simp [tp]⟩
  have hres := hf'' ⟨cex_onecard_unique _, by
    apply (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"TerminalAccepts", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "i" _).2
    refine ⟨cexPreCommit.length, ?_, actsCommit, cex_commit_get, ?_⟩
    · simp [Valuation.upd, Valuation.updSubst]
    · refine ⟨⟨⟨"TerminalAccepts", false, 1⟩, [transactionT]⟩, by simp [actsCommit], ?_⟩
      simp [Valuation.upd, Valuation.updSubst, Fact.EqE]
      exact EqE.refl _⟩
  rcases hres with hno | ⟨A, k, hh, hc⟩
  · apply hno
    refine ⟨⟨tp ((cexPreDecline.length : Rat) + 1), ⟨_, rfl⟩, by simp [tp]⟩, ?_⟩
    apply (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"IssuerDeclines", false, 1⟩, [.var ⟨"t", .msg⟩]⟩ "j" _).2
    refine ⟨cexPreDecline.length, ?_, actsDecline, cex_decline_get, ?_⟩
    · simp [Valuation.upd, Valuation.updSubst]
    · refine ⟨⟨⟨"IssuerDeclines", false, 1⟩, [transactionT]⟩, by simp [actsDecline], ?_⟩
      simp [Valuation.upd, Valuation.updSubst, Fact.EqE]
      exact EqE.refl _
  · exact (cex_compromise_absent _ "A" "k") hc

theorem auth_to_issuer_minimal_falsified : ¬ thy.AllTraces lemma_auth_to_issuer_minimal := by
  intro hall
  have htr : thy.Traces (Trace.ofLists fullTraceC) := Theory.traces_of_run run_full_c
  have hh := hall fullTraceC.length (Trace.ofLists fullTraceC) htr admissible_full
  let θ0 : Valuation thy.sig := Valuation.ofList [] (by simp)
  have hs := hh θ0
  simp only [lemma_auth_to_issuer_minimal, Formula.sat] at hs
  specialize hs ⟨issuerT, ⟨⟨rfl, rfl⟩, by simp [issuerT, pubT]⟩⟩ ⟨panT, ⟨⟨rfl, rfl⟩, by simp [panT, frT]⟩⟩ ⟨pubT "Card", ⟨⟨rfl, rfl⟩, by simp [pubT]⟩⟩ ⟨transactionC, ⟨⟨transactionC_facts.2.2, transactionC_facts.1⟩, transactionC_facts.2.1⟩⟩ ⟨tp ((preCommit.length : Rat) + 1), ⟨⟨_, rfl⟩, by simp [tp]⟩⟩
  have hcon := hs (by
    constructor
    · intro a b hab
      rcases hab with ⟨ha, hb⟩
      have ha' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"OneCard", false, 0⟩, []⟩ "a" _).1 ha
      have hb' := (Formula.sat_act thy.equations thy.sig fullTraceC ⟨⟨"OneCard", false, 0⟩, []⟩ "b" _).1 hb
      obtain ⟨na, hta, actsa, hactsa, ga, hga, hea⟩ := ha'
      obtain ⟨nb, htb, actsb, hactsb, gb, hgb, heb⟩ := hb'
      have haa : ActionIn ga := ⟨actsa, acts_mem_of_getElem? hactsa, hga⟩
      have hab : ActionIn gb := ⟨actsb, acts_mem_of_getElem? hactsb, hgb⟩
      have hna := onecard_position haa hea hactsa hga
      have hnb := onecard_position hab heb hactsb hgb
      rw [Valuation.time_of_eq hta, Valuation.time_of_eq htb, hna, hnb]
    · refine (Formula.sat_act thy.equations thy.sig fullTraceC _ "i" _).2 ⟨preCommit.length, ?_, actsIssuerCommitC, commit_get, ⟨⟨"Commit", false, 3⟩, [issuerT, panT, pairT (pubT "Card") (pairT issuerT transactionC)]⟩, ?_, ?_⟩
      · simp [Valuation.upd, Valuation.updSubst, Subst.ofList]
      · simp [actsIssuerCommitC]
      · simp [Valuation.upd, Valuation.updSubst, Subst.ofList] <;> exact Fact.EqE.refl _ _ _)
  rcases hcon with hrun | hcomp
  · obtain ⟨j, hj⟩ := hrun
    have hj' := (Formula.sat_act thy.equations thy.sig fullTraceC _ "j" _).1 hj
    obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := hj'
    exact no_running_target_E ⟨acts, acts_mem_of_getElem? hacts, hg⟩ he
  · obtain ⟨A, k, hHon, hComp⟩ := hcomp
    have hc' := (Formula.sat_act thy.equations thy.sig fullTraceC _ "k" _).1 hComp
    obtain ⟨n, ht, acts, hacts, g, hg, he⟩ := hc'
    apply no_compromise_symbol ⟨acts, acts_mem_of_getElem? hacts, hg⟩
    have hs := he.1
    simp only [Fact.subst_symbol] at hs
    rw [← hs]

theorem relay_resistance_falsified : ¬ thy.AllTraces lemma_relay_resistance := by
  intro h
  have hf := h cexTrace.length (Trace.ofLists cexTrace) (Theory.traces_of_run run_counterexample_exact) cex_admissible
  have hf' := hf cexTheta
  simp only [lemma_relay_resistance, Formula.sat] at hf'
  have hf'' := hf' ⟨panT, ⟨rfl, rfl⟩, by simp [panT, frT, Term.wellSorted, thy]⟩ ⟨unT, ⟨rfl, rfl⟩, by simp [unT, frT, Term.wellSorted, thy]⟩ ⟨drreT, ⟨rfl, rfl⟩, by simp [drreT, pubT, Term.wellSorted, thy]⟩ ⟨tp ((cexPreCommit.length : Rat) + 1), ⟨_, rfl⟩, by simp [tp]⟩
  have hres := hf'' (by
    apply (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"CheckRelayResistance", false, 3⟩, [.var ⟨"PAN", .msg⟩, .var ⟨"TRRE", .msg⟩, .var ⟨"DRRE", .msg⟩]⟩ "i" _).2
    refine ⟨cexPreCommit.length, ?_, actsCommit, cex_commit_get, ?_⟩
    · simp [Valuation.upd, Valuation.updSubst]
    · refine ⟨⟨⟨"CheckRelayResistance", false, 3⟩, [panT, unT, drreT]⟩, by simp [actsCommit], ?_⟩
      simp [Valuation.upd, Valuation.updSubst, Fact.EqE]
      exact ⟨EqE.refl _, EqE.refl _, EqE.refl _⟩)
  rcases hres with hfast | hcomp
  · rcases hfast with ⟨s, hfast⟩
    rcases hfast with ⟨a, hfast⟩
    rcases hfast with ⟨e, hbody⟩
    have hs := hbody.1.1.1.1
    have ha := hbody.1.1.1.2
    have he := hbody.1.1.2
    have hsa := hbody.1.2
    have hae := hbody.2
    obtain ⟨ns, hts, actsS, hactsS, gS, hgS, heS⟩ := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"FastPhaseStarts", false, 1⟩, [.var ⟨"TRRE", .msg⟩]⟩ "s" _).1 hs
    obtain ⟨na, hta, actsA, hactsA, gA, hgA, heA⟩ := (Formula.sat_act thy.equations thy.sig cexTrace ⟨⟨"FastPhaseAction", false, 1⟩, [.var ⟨"PAN", .msg⟩]⟩ "a" _).1 ha
    have hns := cex_fast_start_position heS hactsS hgS
    have hna := cex_fast_action_position heA hactsA hgA
    rw [Valuation.time_of_eq hts, Valuation.time_of_eq hta, hns, hna] at hsa
    have hlt : cexPreFastStart.length + 1 < cexPreFastAction.length + 1 := by exact_mod_cast hsa
    have hlen : cexPreFastAction.length ≤ cexPreFastStart.length := by decide
    omega
  · rcases hcomp with ⟨A, hcomp⟩
    rcases hcomp with ⟨k, hcomp⟩
    exact (cex_compromise_absent _ "A" "k") hcomp.2

end LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low

#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.issuer_accepts_minimal_falsified
#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.auth_to_issuer_minimal_falsified
#print axioms LM_C8_NoLocalAuth_NoCopyIAD_NoCVM_Low.relay_resistance_falsified
