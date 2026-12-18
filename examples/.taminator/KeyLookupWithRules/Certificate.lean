import TamarinLib
open TamarinLib

namespace LM_AggregateSignature_RestrictionBased_KeyLookupWithRules

/-- Tamarin rule:
  rule Register_pk:
    [ Fr(~ltkA) ]
  --[ RegisterHonestKey(pk(~ltkA))
    , Register($A, ~ltkA) ]->
    [ !Ltk($A, ~ltkA)
    , !Pk($A, pk(~ltkA))
    ,  Out(pk(~ltkA)) ]
-/

def rule_Register_pk : Rule where
  name := "Register_pk"
  prems := ([⟨⟨"Fr", false, 1⟩, [.var ⟨"ltkA", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"RegisterHonestKey", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ltkA", .fresh⟩]]⟩,
     ⟨⟨"Register", false, 2⟩, [.var ⟨"A", .pub⟩, .var ⟨"ltkA", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"A", .pub⟩, .var ⟨"ltkA", .fresh⟩]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"A", .pub⟩, .app ⟨"pk", 1⟩ [.var ⟨"ltkA", .fresh⟩]]⟩,
     ⟨⟨"Out", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ltkA", .fresh⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Reveal_ltk:
    [ !Ltk(A, ltk) ]
  --[ LtkReveal(A) ]->
    [ Out(ltk) ]
-/

def rule_Reveal_ltk : Rule where
  name := "Reveal_ltk"
  prems := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"A", .msg⟩, .var ⟨"ltk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"A", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.var ⟨"ltk", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Sensor_send:
    [ !Ltk($Sensor, ~sk), Fr(~measurement)]
  --[ Sign($Sensor, ~measurement, ~sk)
    , Running_weakAgreement($Sensor, $Valley)
    , Running_aliveness($Sensor)
    , Running_aliveness_message($Sensor, ~measurement)
    , Signed($Sensor, ~measurement) ]->
    [ Out(<~measurement, $Sensor, sign(~measurement, ~sk)>) ]
-/

def rule_Sensor_send : Rule where
  name := "Sensor_send"
  prems := ([⟨⟨"Ltk", true, 2⟩, [.var ⟨"Sensor", .pub⟩, .var ⟨"sk", .fresh⟩]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"measurement", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"Sign", false, 3⟩, [.var ⟨"Sensor", .pub⟩, .var ⟨"measurement", .fresh⟩, .var ⟨"sk", .fresh⟩]⟩,
     ⟨⟨"Running_weakAgreement", false, 2⟩, [.var ⟨"Sensor", .pub⟩, .var ⟨"Valley", .pub⟩]⟩,
     ⟨⟨"Running_aliveness", false, 1⟩, [.var ⟨"Sensor", .pub⟩]⟩,
     ⟨⟨"Running_aliveness_message", false, 2⟩, [.var ⟨"Sensor", .pub⟩, .var ⟨"measurement", .fresh⟩]⟩,
     ⟨⟨"Signed", false, 2⟩, [.var ⟨"Sensor", .pub⟩, .var ⟨"measurement", .fresh⟩]⟩] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"measurement", .fresh⟩, .app ⟨"pair", 2⟩ [.var ⟨"Sensor", .pub⟩, .app ⟨"sign", 2⟩ [.var ⟨"measurement", .fresh⟩, .var ⟨"sk", .fresh⟩]]]]⟩] : List Fact)

/-- Tamarin rule:
  rule Glacier_receives_first:
    [ In(<m1, $Sensor_1, s1>)
    , Fr(~index_1) ]
  --[ GlacierFirst()
    , GlacierReceives(s1)
    , GlacierRightMessage(s1, m1)
    , GlacierRightName(s1, $Sensor_1) ]->
    [ Glacier(<s1, ~index_1>, <m1, $Sensor_1, ~index_1> )
    , Out(~index_1) ]
-/

def rule_Glacier_receives_first : Rule where
  name := "Glacier_receives_first"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"m1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Sensor_1", .pub⟩, .var ⟨"s1", .msg⟩]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"index_1", .fresh⟩]⟩] : List Fact)
  acts := ([⟨⟨"GlacierFirst", false, 0⟩, []⟩,
     ⟨⟨"GlacierReceives", false, 1⟩, [.var ⟨"s1", .msg⟩]⟩,
     ⟨⟨"GlacierRightMessage", false, 2⟩, [.var ⟨"s1", .msg⟩, .var ⟨"m1", .msg⟩]⟩,
     ⟨⟨"GlacierRightName", false, 2⟩, [.var ⟨"s1", .msg⟩, .var ⟨"Sensor_1", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Glacier", false, 2⟩, [.app ⟨"pair", 2⟩ [.var ⟨"s1", .msg⟩, .var ⟨"index_1", .fresh⟩], .app ⟨"pair", 2⟩ [.var ⟨"m1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Sensor_1", .pub⟩, .var ⟨"index_1", .fresh⟩]]]⟩,
     ⟨⟨"Out", false, 1⟩, [.var ⟨"index_1", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Glacier_receives:
    [ In(<mi, $Sensor_i, si>)
    , Fr(~index_i)
    , Glacier(signatures, messagesAndNames) ]
  --[ GlacierReceives(si)
    , GlacierRightMessage(si, mi)
    , GlacierRightName(si, $Sensor_i) ]->
    [ Glacier(<si, ~index_i> + signatures, <mi, $Sensor_i, ~index_i>+messagesAndNames)
    , Out(~index_i) ]
-/

def rule_Glacier_receives : Rule where
  name := "Glacier_receives"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Sensor_i", .pub⟩, .var ⟨"si", .msg⟩]]]⟩,
     ⟨⟨"Fr", false, 1⟩, [.var ⟨"index_i", .fresh⟩]⟩,
     ⟨⟨"Glacier", false, 2⟩, [.var ⟨"signatures", .msg⟩, .var ⟨"messagesAndNames", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"GlacierReceives", false, 1⟩, [.var ⟨"si", .msg⟩]⟩,
     ⟨⟨"GlacierRightMessage", false, 2⟩, [.var ⟨"si", .msg⟩, .var ⟨"mi", .msg⟩]⟩,
     ⟨⟨"GlacierRightName", false, 2⟩, [.var ⟨"si", .msg⟩, .var ⟨"Sensor_i", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"Glacier", false, 2⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"index_i", .fresh⟩], .var ⟨"signatures", .msg⟩], .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Sensor_i", .pub⟩, .var ⟨"index_i", .fresh⟩]], .var ⟨"messagesAndNames", .msg⟩]]⟩,
     ⟨⟨"Out", false, 1⟩, [.var ⟨"index_i", .fresh⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Glacier_sends:
    [ Glacier(signatures, messagesAndNames) ]
  -->
    [ Out(<agg(signatures), messagesAndNames>) ]
-/

def rule_Glacier_sends : Rule where
  name := "Glacier_sends"
  prems := ([⟨⟨"Glacier", false, 2⟩, [.var ⟨"signatures", .msg⟩, .var ⟨"messagesAndNames", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"Out", false, 1⟩, [.app ⟨"pair", 2⟩ [.app ⟨"agg", 1⟩ [.var ⟨"signatures", .msg⟩], .var ⟨"messagesAndNames", .msg⟩]]⟩] : List Fact)

/-- Tamarin rule:
  rule Valley_Receives_aggregation:
    [ In(<aggregation, messagesAndNames>) ]
  -->
    [ ValleyReceivedAggregation(aggregation, messagesAndNames) ]
-/

def rule_Valley_Receives_aggregation : Rule where
  name := "Valley_Receives_aggregation"
  prems := ([⟨⟨"In", false, 1⟩, [.app ⟨"pair", 2⟩ [.var ⟨"aggregation", .msg⟩, .var ⟨"messagesAndNames", .msg⟩]]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"ValleyReceivedAggregation", false, 2⟩, [.var ⟨"aggregation", .msg⟩, .var ⟨"messagesAndNames", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Valley_LookupKey_first:
    [ ValleyReceivedAggregation(aggregation, <m1, $Sensor_1, index_1>+restMessagesAndNames)
    , !Pk($Sensor_1, pk1) ]
  -->
    [ ValleyLookupKey(<m1, pk1, index_1>, aggregation, restMessagesAndNames) ]
-/

def rule_Valley_LookupKey_first : Rule where
  name := "Valley_LookupKey_first"
  prems := ([⟨⟨"ValleyReceivedAggregation", false, 2⟩, [.var ⟨"aggregation", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"m1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Sensor_1", .pub⟩, .var ⟨"index_1", .msg⟩]], .var ⟨"restMessagesAndNames", .msg⟩]]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"Sensor_1", .pub⟩, .var ⟨"pk1", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"ValleyLookupKey", false, 3⟩, [.app ⟨"pair", 2⟩ [.var ⟨"m1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk1", .msg⟩, .var ⟨"index_1", .msg⟩]], .var ⟨"aggregation", .msg⟩, .var ⟨"restMessagesAndNames", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Valley_LookupKey_singel:
    [ ValleyReceivedAggregation(aggregation, <m1, $Sensor_1, index_1>)
    , !Pk($Sensor_1, pk1) ]
  -->
    [ ValleyKeysLookedUp(<m1, pk1, index_1>, aggregation) ]
-/

def rule_Valley_LookupKey_singel : Rule where
  name := "Valley_LookupKey_singel"
  prems := ([⟨⟨"ValleyReceivedAggregation", false, 2⟩, [.var ⟨"aggregation", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"m1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Sensor_1", .pub⟩, .var ⟨"index_1", .msg⟩]]]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"Sensor_1", .pub⟩, .var ⟨"pk1", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"ValleyKeysLookedUp", false, 2⟩, [.app ⟨"pair", 2⟩ [.var ⟨"m1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk1", .msg⟩, .var ⟨"index_1", .msg⟩]], .var ⟨"aggregation", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Valley_LookupKey_i:
    [ ValleyLookupKey(messagesAndKeys, aggregation
        , <mi, $Sensor_i, index_i>+restMessagesAndNames)
    , !Pk($Sensor_i, pki) ]
  --[ LimitMessagesAndKeys(messagesAndKeys) ]->
    [ ValleyLookupKey(<mi, pki, index_i>+messagesAndKeys, aggregation, restMessagesAndNames) ]
-/

def rule_Valley_LookupKey_i : Rule where
  name := "Valley_LookupKey_i"
  prems := ([⟨⟨"ValleyLookupKey", false, 3⟩, [.var ⟨"messagesAndKeys", .msg⟩, .var ⟨"aggregation", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Sensor_i", .pub⟩, .var ⟨"index_i", .msg⟩]], .var ⟨"restMessagesAndNames", .msg⟩]]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"Sensor_i", .pub⟩, .var ⟨"pki", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"LimitMessagesAndKeys", false, 1⟩, [.var ⟨"messagesAndKeys", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"ValleyLookupKey", false, 3⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pki", .msg⟩, .var ⟨"index_i", .msg⟩]], .var ⟨"messagesAndKeys", .msg⟩], .var ⟨"aggregation", .msg⟩, .var ⟨"restMessagesAndNames", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Valley_LookupKey_last:
    [ ValleyLookupKey(messagesAndKeys, aggregation, <m_n, $Sensor_n, index_n>)
    , !Pk($Sensor_n, pk_n) ]
  -->
    [ ValleyKeysLookedUp(<m_n, pk_n, index_n>+messagesAndKeys, aggregation) ]
-/

def rule_Valley_LookupKey_last : Rule where
  name := "Valley_LookupKey_last"
  prems := ([⟨⟨"ValleyLookupKey", false, 3⟩, [.var ⟨"messagesAndKeys", .msg⟩, .var ⟨"aggregation", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"m_n", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"Sensor_n", .pub⟩, .var ⟨"index_n", .msg⟩]]]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"Sensor_n", .pub⟩, .var ⟨"pk_n", .msg⟩]⟩] : List Fact)
  acts := ([] : List Fact)
  concs := ([⟨⟨"ValleyKeysLookedUp", false, 2⟩, [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"m_n", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk_n", .msg⟩, .var ⟨"index_n", .msg⟩]], .var ⟨"messagesAndKeys", .msg⟩], .var ⟨"aggregation", .msg⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Valley_verifies:
    [ ValleyKeysLookedUp(messagesAndKeys, aggregation) ]
  --[ VerifyAgg(aggregation, messagesAndKeys, true)
    , Done(aggregation, messagesAndKeys)
    , LimitAgg(aggregation)
    , LimitMessagesAndKeys(messagesAndKeys) ]->
    [ AggIsVerified(aggregation, messagesAndKeys, 'Hurrrah') ]
-/

def rule_Valley_verifies : Rule where
  name := "Valley_verifies"
  prems := ([⟨⟨"ValleyKeysLookedUp", false, 2⟩, [.var ⟨"messagesAndKeys", .msg⟩, .var ⟨"aggregation", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"VerifyAgg", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .var ⟨"messagesAndKeys", .msg⟩, .app ⟨"true", 0⟩ []]⟩,
     ⟨⟨"Done", false, 2⟩, [.var ⟨"aggregation", .msg⟩, .var ⟨"messagesAndKeys", .msg⟩]⟩,
     ⟨⟨"LimitAgg", false, 1⟩, [.var ⟨"aggregation", .msg⟩]⟩,
     ⟨⟨"LimitMessagesAndKeys", false, 1⟩, [.var ⟨"messagesAndKeys", .msg⟩]⟩] : List Fact)
  concs := ([⟨⟨"AggIsVerified", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .var ⟨"messagesAndKeys", .msg⟩, .const (.pub "Hurrrah")]⟩] : List Fact)

/-- Tamarin rule:
  rule Valley_looksAtMessage:
    [ AggIsVerified(aggregation, <m, pk, ind>+messagesAndKeys, 'Hurrrah')
    , !Pk($Sensor, pk) ]
  --[ Commit($Valley, $Sensor)
    , Commit_message($Valley, $Sensor, m)
    , ClaimSigned($Sensor, m)
    , ClaimHonest($Sensor)
    , ClaimHonest($Valley) ]->
    [ ValleyDidKeyLookup($Valley, $Sensor) ]
-/

def rule_Valley_looksAtMessage : Rule where
  name := "Valley_looksAtMessage"
  prems := ([⟨⟨"AggIsVerified", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"m", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk", .msg⟩, .var ⟨"ind", .msg⟩]], .var ⟨"messagesAndKeys", .msg⟩], .const (.pub "Hurrrah")]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"Sensor", .pub⟩, .var ⟨"pk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Commit", false, 2⟩, [.var ⟨"Valley", .pub⟩, .var ⟨"Sensor", .pub⟩]⟩,
     ⟨⟨"Commit_message", false, 3⟩, [.var ⟨"Valley", .pub⟩, .var ⟨"Sensor", .pub⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"ClaimSigned", false, 2⟩, [.var ⟨"Sensor", .pub⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"ClaimHonest", false, 1⟩, [.var ⟨"Sensor", .pub⟩]⟩,
     ⟨⟨"ClaimHonest", false, 1⟩, [.var ⟨"Valley", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"ValleyDidKeyLookup", false, 2⟩, [.var ⟨"Valley", .pub⟩, .var ⟨"Sensor", .pub⟩]⟩] : List Fact)

/-- Tamarin rule:
  rule Valley_looksAtMessage_oneSignature:
    [ AggIsVerified(aggregation, <m, pk, ind>, 'Hurrrah')
    , !Pk($Sensor, pk) ]
  --[ Commit($Valley, $Sensor)
    , Commit_message($Valley, $Sensor, m)
    , ClaimSigned($Sensor, m)
    , ClaimHonest($Sensor)
    , ClaimHonest($Valley) ]->
    [ ValleyDidKeyLookup($Valley, $Sensor) ]
-/

def rule_Valley_looksAtMessage_oneSignature : Rule where
  name := "Valley_looksAtMessage_oneSignature"
  prems := ([⟨⟨"AggIsVerified", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"m", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk", .msg⟩, .var ⟨"ind", .msg⟩]], .const (.pub "Hurrrah")]⟩,
     ⟨⟨"Pk", true, 2⟩, [.var ⟨"Sensor", .pub⟩, .var ⟨"pk", .msg⟩]⟩] : List Fact)
  acts := ([⟨⟨"Commit", false, 2⟩, [.var ⟨"Valley", .pub⟩, .var ⟨"Sensor", .pub⟩]⟩,
     ⟨⟨"Commit_message", false, 3⟩, [.var ⟨"Valley", .pub⟩, .var ⟨"Sensor", .pub⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"ClaimSigned", false, 2⟩, [.var ⟨"Sensor", .pub⟩, .var ⟨"m", .msg⟩]⟩,
     ⟨⟨"ClaimHonest", false, 1⟩, [.var ⟨"Sensor", .pub⟩]⟩,
     ⟨⟨"ClaimHonest", false, 1⟩, [.var ⟨"Valley", .pub⟩]⟩] : List Fact)
  concs := ([⟨⟨"ValleyDidKeyLookup", false, 2⟩, [.var ⟨"Valley", .pub⟩, .var ⟨"Sensor", .pub⟩]⟩] : List Fact)

/-- restriction Verification_Correctness_morePrecise: "All aggregation mAndPk #i. VerifyAgg(aggregation, mAndPk, false)@i
    ==> ((Ex si nr thetaAgg mi ski thetaMPk.
          VerifyAgg(agg(<si, nr>+thetaAgg), <mi, pk(ski), nr> + thetaMPk, false)@i
	  & (not(si = sign(mi, ski)) | not(Ex #j. RegisterHonestKey(pk(ski))@j) ))
        |(Ex si nr mi ski.
          VerifyAgg(agg(<si, nr>), <mi, pk(ski), nr>, false)@i
	& (not (si = sign(mi, ski)) | not(Ex #j. RegisterHonestKey(pk(ski))@j))))" -/
def restriction_Verification_Correctness_morePrecise : Formula :=
  .all ⟨"aggregation", .msg⟩ (
    .all ⟨"mAndPk", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"VerifyAgg", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .var ⟨"mAndPk", .msg⟩, .app ⟨"false", 0⟩ []]⟩ "i")
          (.or
            (.ex ⟨"si", .msg⟩ (
              .ex ⟨"nr", .msg⟩ (
                .ex ⟨"thetaAgg", .msg⟩ (
                  .ex ⟨"mi", .msg⟩ (
                    .ex ⟨"ski", .msg⟩ (
                      .ex ⟨"thetaMPk", .msg⟩ (
                        .and
                          (.act ⟨⟨"VerifyAgg", false, 3⟩, [.app ⟨"agg", 1⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"nr", .msg⟩], .var ⟨"thetaAgg", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩], .var ⟨"nr", .msg⟩]], .var ⟨"thetaMPk", .msg⟩], .app ⟨"false", 0⟩ []]⟩ "i")
                          (.or
                            (.not (.eq (.var ⟨"si", .msg⟩) (.app ⟨"sign", 2⟩ [.var ⟨"mi", .msg⟩, .var ⟨"ski", .msg⟩])))
                            (.not (.ex ⟨"j", .temp⟩ (
                                .act ⟨⟨"RegisterHonestKey", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩]]⟩ "j")))))))))))
            (.ex ⟨"si", .msg⟩ (
              .ex ⟨"nr", .msg⟩ (
                .ex ⟨"mi", .msg⟩ (
                  .ex ⟨"ski", .msg⟩ (
                    .and
                      (.act ⟨⟨"VerifyAgg", false, 3⟩, [.app ⟨"agg", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"nr", .msg⟩]], .app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩], .var ⟨"nr", .msg⟩]], .app ⟨"false", 0⟩ []]⟩ "i")
                      (.or
                        (.not (.eq (.var ⟨"si", .msg⟩) (.app ⟨"sign", 2⟩ [.var ⟨"mi", .msg⟩, .var ⟨"ski", .msg⟩])))
                        (.not (.ex ⟨"j", .temp⟩ (
                            .act ⟨⟨"RegisterHonestKey", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩]]⟩ "j")))))))))))))

/-- restriction Verification_Secure: "All si thetaAgg mi ski nr thetaMPk #i. 
    VerifyAgg(agg(<si, nr>+thetaAgg), 
         <mi, pk(ski), nr> + thetaMPk, true)@i 
    ==> (not (Ex #j. RegisterHonestKey(pk(ski))@j)
      | sign(mi, ski) = si)" -/
def restriction_Verification_Secure : Formula :=
  .all ⟨"si", .msg⟩ (
    .all ⟨"thetaAgg", .msg⟩ (
      .all ⟨"mi", .msg⟩ (
        .all ⟨"ski", .msg⟩ (
          .all ⟨"nr", .msg⟩ (
            .all ⟨"thetaMPk", .msg⟩ (
              .all ⟨"i", .temp⟩ (
                .imp
                  (.act ⟨⟨"VerifyAgg", false, 3⟩, [.app ⟨"agg", 1⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"nr", .msg⟩], .var ⟨"thetaAgg", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩], .var ⟨"nr", .msg⟩]], .var ⟨"thetaMPk", .msg⟩], .app ⟨"true", 0⟩ []]⟩ "i")
                  (.or
                    (.not (.ex ⟨"j", .temp⟩ (
                        .act ⟨⟨"RegisterHonestKey", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩]]⟩ "j")))
                    (.eq (.app ⟨"sign", 2⟩ [.var ⟨"mi", .msg⟩, .var ⟨"ski", .msg⟩]) (.var ⟨"si", .msg⟩))))))))))

/-- restriction Consistency: "All aggregation messagesAndKeys result1 result2 #t1 #t2.
    VerifyAgg(aggregation, messagesAndKeys, result1)@t1 & VerifyAgg(aggregation, messagesAndKeys, result2)@t2
  ==> result1 = result2" -/
def restriction_Consistency : Formula :=
  .all ⟨"aggregation", .msg⟩ (
    .all ⟨"messagesAndKeys", .msg⟩ (
      .all ⟨"result1", .msg⟩ (
        .all ⟨"result2", .msg⟩ (
          .all ⟨"t1", .temp⟩ (
            .all ⟨"t2", .temp⟩ (
              .imp
                (.and
                  (.act ⟨⟨"VerifyAgg", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .var ⟨"messagesAndKeys", .msg⟩, .var ⟨"result1", .msg⟩]⟩ "t1")
                  (.act ⟨⟨"VerifyAgg", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .var ⟨"messagesAndKeys", .msg⟩, .var ⟨"result2", .msg⟩]⟩ "t2"))
                (.eq (.var ⟨"result1", .msg⟩) (.var ⟨"result2", .msg⟩))))))))

/-- restriction OneSignaturePerMessageKeyPair: "All aggregation mi ski nr thetaMPk #i. VerifyAgg(aggregation, <mi, pk(ski), nr> + thetaMPk, true)@i
  ==> Ex si thetaAgg. VerifyAgg(agg(<si, nr>+thetaAgg), <mi, pk(ski), nr> + thetaMPk, true)@i" -/
def restriction_OneSignaturePerMessageKeyPair : Formula :=
  .all ⟨"aggregation", .msg⟩ (
    .all ⟨"mi", .msg⟩ (
      .all ⟨"ski", .msg⟩ (
        .all ⟨"nr", .msg⟩ (
          .all ⟨"thetaMPk", .msg⟩ (
            .all ⟨"i", .temp⟩ (
              .imp
                (.act ⟨⟨"VerifyAgg", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩], .var ⟨"nr", .msg⟩]], .var ⟨"thetaMPk", .msg⟩], .app ⟨"true", 0⟩ []]⟩ "i")
                (.ex ⟨"si", .msg⟩ (
                  .ex ⟨"thetaAgg", .msg⟩ (
                    .act ⟨⟨"VerifyAgg", false, 3⟩, [.app ⟨"agg", 1⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"nr", .msg⟩], .var ⟨"thetaAgg", .msg⟩]], .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩], .var ⟨"nr", .msg⟩]], .var ⟨"thetaMPk", .msg⟩], .app ⟨"true", 0⟩ []]⟩ "i")))))))))

/-- restriction OneMessageKeyPairPerSignature: "All si thetaAgg nr messagesKeys #i. VerifyAgg(agg(<si, nr>+thetaAgg), messagesKeys, true)@i
  ==> Ex mi ski thetaMPk. messagesKeys = <mi, pk(ski), nr> + thetaMPk" -/
def restriction_OneMessageKeyPairPerSignature : Formula :=
  .all ⟨"si", .msg⟩ (
    .all ⟨"thetaAgg", .msg⟩ (
      .all ⟨"nr", .msg⟩ (
        .all ⟨"messagesKeys", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.act ⟨⟨"VerifyAgg", false, 3⟩, [.app ⟨"agg", 1⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"nr", .msg⟩], .var ⟨"thetaAgg", .msg⟩]], .var ⟨"messagesKeys", .msg⟩, .app ⟨"true", 0⟩ []]⟩ "i")
              (.ex ⟨"mi", .msg⟩ (
                .ex ⟨"ski", .msg⟩ (
                  .ex ⟨"thetaMPk", .msg⟩ (
                    .eq (.var ⟨"messagesKeys", .msg⟩) (.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩], .var ⟨"nr", .msg⟩]], .var ⟨"thetaMPk", .msg⟩]))))))))))

/-- restriction Verification_Secure_OneSignature: "All si mi ski nr #i. 
    VerifyAgg(agg(<si, nr>), <mi, pk(ski), nr>, true)@i 
      ==> (not (Ex #j. RegisterHonestKey(pk(ski))@j)
        | sign(mi, ski) = si)" -/
def restriction_Verification_Secure_OneSignature : Formula :=
  .all ⟨"si", .msg⟩ (
    .all ⟨"mi", .msg⟩ (
      .all ⟨"ski", .msg⟩ (
        .all ⟨"nr", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.act ⟨⟨"VerifyAgg", false, 3⟩, [.app ⟨"agg", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"nr", .msg⟩]], .app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩], .var ⟨"nr", .msg⟩]], .app ⟨"true", 0⟩ []]⟩ "i")
              (.or
                (.not (.ex ⟨"j", .temp⟩ (
                    .act ⟨⟨"RegisterHonestKey", false, 1⟩, [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩]]⟩ "j")))
                (.eq (.app ⟨"sign", 2⟩ [.var ⟨"mi", .msg⟩, .var ⟨"ski", .msg⟩]) (.var ⟨"si", .msg⟩))))))))

/-- restriction OneSignaturePerMessageKeyPair_OneSignature: "All aggregation mi ski nr #i. VerifyAgg(aggregation, <mi, pk(ski), nr>, true)@i
  ==> Ex si. VerifyAgg(agg(<si, nr>), <mi, pk(ski), nr>, true)@i" -/
def restriction_OneSignaturePerMessageKeyPair_OneSignature : Formula :=
  .all ⟨"aggregation", .msg⟩ (
    .all ⟨"mi", .msg⟩ (
      .all ⟨"ski", .msg⟩ (
        .all ⟨"nr", .msg⟩ (
          .all ⟨"i", .temp⟩ (
            .imp
              (.act ⟨⟨"VerifyAgg", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩], .var ⟨"nr", .msg⟩]], .app ⟨"true", 0⟩ []]⟩ "i")
              (.ex ⟨"si", .msg⟩ (
                .act ⟨⟨"VerifyAgg", false, 3⟩, [.app ⟨"agg", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"nr", .msg⟩]], .app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩], .var ⟨"nr", .msg⟩]], .app ⟨"true", 0⟩ []]⟩ "i")))))))

/-- restriction OneMessageKeyPairPerSignature_OneSignature: "All si nr messagesKeys #i. VerifyAgg(agg(<si, nr>), messagesKeys, true)@i
  ==> Ex mi ski. messagesKeys = <mi, pk(ski), nr>" -/
def restriction_OneMessageKeyPairPerSignature_OneSignature : Formula :=
  .all ⟨"si", .msg⟩ (
    .all ⟨"nr", .msg⟩ (
      .all ⟨"messagesKeys", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"VerifyAgg", false, 3⟩, [.app ⟨"agg", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"nr", .msg⟩]], .var ⟨"messagesKeys", .msg⟩, .app ⟨"true", 0⟩ []]⟩ "i")
            (.ex ⟨"mi", .msg⟩ (
              .ex ⟨"ski", .msg⟩ (
                .eq (.var ⟨"messagesKeys", .msg⟩) (.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.app ⟨"pk", 1⟩ [.var ⟨"ski", .msg⟩], .var ⟨"nr", .msg⟩]]))))))))

/-- restriction NumbersSignatureUnique: "not(Ex si sj nr theta messagesAndKeys #i.
    VerifyAgg(agg(<si, nr>+<sj, nr>+theta), messagesAndKeys, true)@i)" -/
def restriction_NumbersSignatureUnique : Formula :=
  .not (.ex ⟨"si", .msg⟩ (
      .ex ⟨"sj", .msg⟩ (
        .ex ⟨"nr", .msg⟩ (
          .ex ⟨"theta", .msg⟩ (
            .ex ⟨"messagesAndKeys", .msg⟩ (
              .ex ⟨"i", .temp⟩ (
                .act ⟨⟨"VerifyAgg", false, 3⟩, [.app ⟨"agg", 1⟩ [.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"nr", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"sj", .msg⟩, .var ⟨"nr", .msg⟩]], .var ⟨"theta", .msg⟩]], .var ⟨"messagesAndKeys", .msg⟩, .app ⟨"true", 0⟩ []]⟩ "i")))))))

/-- restriction NumbersMessageUnique: "not(Ex aggregation mi pki nr mj pkj theta #i.
    VerifyAgg(aggregation, <mi, pki, nr>+<mj, pkj, nr>+theta, true)@i)" -/
def restriction_NumbersMessageUnique : Formula :=
  .not (.ex ⟨"aggregation", .msg⟩ (
      .ex ⟨"mi", .msg⟩ (
        .ex ⟨"pki", .msg⟩ (
          .ex ⟨"nr", .msg⟩ (
            .ex ⟨"mj", .msg⟩ (
              .ex ⟨"pkj", .msg⟩ (
                .ex ⟨"theta", .msg⟩ (
                  .ex ⟨"i", .temp⟩ (
                    .act ⟨⟨"VerifyAgg", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pki", .msg⟩, .var ⟨"nr", .msg⟩]], .app ⟨"pair", 2⟩ [.var ⟨"mj", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pkj", .msg⟩, .var ⟨"nr", .msg⟩]]], .var ⟨"theta", .msg⟩], .app ⟨"true", 0⟩ []]⟩ "i")))))))))

/-- restriction NumbersSignatureUnique_TwoSignatures: "not(Ex si sj nr messagesAndKeys #i.
    VerifyAgg(agg(<si, nr>+<sj, nr>), messagesAndKeys, true)@i)" -/
def restriction_NumbersSignatureUnique_TwoSignatures : Formula :=
  .not (.ex ⟨"si", .msg⟩ (
      .ex ⟨"sj", .msg⟩ (
        .ex ⟨"nr", .msg⟩ (
          .ex ⟨"messagesAndKeys", .msg⟩ (
            .ex ⟨"i", .temp⟩ (
              .act ⟨⟨"VerifyAgg", false, 3⟩, [.app ⟨"agg", 1⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"si", .msg⟩, .var ⟨"nr", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"sj", .msg⟩, .var ⟨"nr", .msg⟩]]], .var ⟨"messagesAndKeys", .msg⟩, .app ⟨"true", 0⟩ []]⟩ "i"))))))

/-- restriction NumbersMessageUnique_TwoSignatures: "not(Ex aggregation mi pki nr mj pkj #i.
    VerifyAgg(aggregation, <mi, pki, nr>+<mj, pkj, nr>, true)@i)" -/
def restriction_NumbersMessageUnique_TwoSignatures : Formula :=
  .not (.ex ⟨"aggregation", .msg⟩ (
      .ex ⟨"mi", .msg⟩ (
        .ex ⟨"pki", .msg⟩ (
          .ex ⟨"nr", .msg⟩ (
            .ex ⟨"mj", .msg⟩ (
              .ex ⟨"pkj", .msg⟩ (
                .ex ⟨"i", .temp⟩ (
                  .act ⟨⟨"VerifyAgg", false, 3⟩, [.var ⟨"aggregation", .msg⟩, .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"mi", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pki", .msg⟩, .var ⟨"nr", .msg⟩]], .app ⟨"pair", 2⟩ [.var ⟨"mj", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pkj", .msg⟩, .var ⟨"nr", .msg⟩]]], .app ⟨"true", 0⟩ []]⟩ "i"))))))))

/-- lemma executable_oneSignature: exists-trace
  "Ex s ind m pk #i.
      Done(agg(<s, ind>), <m, pk, ind>)@i
      & Ex #j. RegisterHonestKey(pk)@j" -/
def lemma_executable_oneSignature : Formula :=
  .ex ⟨"s", .msg⟩ (
    .ex ⟨"ind", .msg⟩ (
      .ex ⟨"m", .msg⟩ (
        .ex ⟨"pk", .msg⟩ (
          .ex ⟨"i", .temp⟩ (
            .and
              (.act ⟨⟨"Done", false, 2⟩, [.app ⟨"agg", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s", .msg⟩, .var ⟨"ind", .msg⟩]], .app ⟨"pair", 2⟩ [.var ⟨"m", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk", .msg⟩, .var ⟨"ind", .msg⟩]]]⟩ "i")
              (.ex ⟨"j", .temp⟩ (
                .act ⟨⟨"RegisterHonestKey", false, 1⟩, [.var ⟨"pk", .msg⟩]⟩ "j")))))))

/-- lemma executable_twoSignatures: exists-trace
  "Ex s1 s2 ind1 ind2 pk1 pk2 m1 m2 #i.
      Done(agg(<s1, ind1> + <s2, ind2>), <m1, pk1, ind1>+<m2, pk2, ind2>)@i
      & Ex #j1 #j2. RegisterHonestKey(pk1)@j1 & RegisterHonestKey(pk2)@j2" -/
def lemma_executable_twoSignatures : Formula :=
  .ex ⟨"s1", .msg⟩ (
    .ex ⟨"s2", .msg⟩ (
      .ex ⟨"ind1", .msg⟩ (
        .ex ⟨"ind2", .msg⟩ (
          .ex ⟨"pk1", .msg⟩ (
            .ex ⟨"pk2", .msg⟩ (
              .ex ⟨"m1", .msg⟩ (
                .ex ⟨"m2", .msg⟩ (
                  .ex ⟨"i", .temp⟩ (
                    .and
                      (.act ⟨⟨"Done", false, 2⟩, [.app ⟨"agg", 1⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s1", .msg⟩, .var ⟨"ind1", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"s2", .msg⟩, .var ⟨"ind2", .msg⟩]]], .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"m1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk1", .msg⟩, .var ⟨"ind1", .msg⟩]], .app ⟨"pair", 2⟩ [.var ⟨"m2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk2", .msg⟩, .var ⟨"ind2", .msg⟩]]]]⟩ "i")
                      (.ex ⟨"j1", .temp⟩ (
                        .ex ⟨"j2", .temp⟩ (
                          .and
                            (.act ⟨⟨"RegisterHonestKey", false, 1⟩, [.var ⟨"pk1", .msg⟩]⟩ "j1")
                            (.act ⟨⟨"RegisterHonestKey", false, 1⟩, [.var ⟨"pk2", .msg⟩]⟩ "j2")))))))))))))

/-- lemma executable_twoSignatures_nice: exists-trace
  "Ex s1 s2 ind1 ind2 pk1 pk2 m1 m2 #i.
      Done(agg(<s1, ind1> + <s2, ind2>), <m1, pk1, ind1>+<m2, pk2, ind2>)@i
      & Ex #j1 #j2. RegisterHonestKey(pk1)@j1 & RegisterHonestKey(pk2)@j2
      & Ex #k1 #k2. GlacierReceives(s1)@k1 & GlacierReceives(s2)@k2
      & not (Ex #k3 s3. GlacierReceives(s3)@k3 & not (#k3 = #k2 | #k3 = #k1))
      & not (s1 = s2)
      & All s m #o. GlacierRightMessage(s, m)@o ==> (Ex sk. s = sign(m, sk))
      & All s name #p. GlacierRightName(s, name)@p
        ==> (Ex ltk #q. Register(name, ltk)@q & Ex m. s = sign(m, ltk))" -/
def lemma_executable_twoSignatures_nice : Formula :=
  .ex ⟨"s1", .msg⟩ (
    .ex ⟨"s2", .msg⟩ (
      .ex ⟨"ind1", .msg⟩ (
        .ex ⟨"ind2", .msg⟩ (
          .ex ⟨"pk1", .msg⟩ (
            .ex ⟨"pk2", .msg⟩ (
              .ex ⟨"m1", .msg⟩ (
                .ex ⟨"m2", .msg⟩ (
                  .ex ⟨"i", .temp⟩ (
                    .and
                      (.act ⟨⟨"Done", false, 2⟩, [.app ⟨"agg", 1⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s1", .msg⟩, .var ⟨"ind1", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"s2", .msg⟩, .var ⟨"ind2", .msg⟩]]], .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"m1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk1", .msg⟩, .var ⟨"ind1", .msg⟩]], .app ⟨"pair", 2⟩ [.var ⟨"m2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk2", .msg⟩, .var ⟨"ind2", .msg⟩]]]]⟩ "i")
                      (.ex ⟨"j1", .temp⟩ (
                        .ex ⟨"j2", .temp⟩ (
                          .and
                            (.and
                              (.act ⟨⟨"RegisterHonestKey", false, 1⟩, [.var ⟨"pk1", .msg⟩]⟩ "j1")
                              (.act ⟨⟨"RegisterHonestKey", false, 1⟩, [.var ⟨"pk2", .msg⟩]⟩ "j2"))
                            (.ex ⟨"k1", .temp⟩ (
                              .ex ⟨"k2", .temp⟩ (
                                .and
                                  (.and
                                    (.and
                                      (.and
                                        (.act ⟨⟨"GlacierReceives", false, 1⟩, [.var ⟨"s1", .msg⟩]⟩ "k1")
                                        (.act ⟨⟨"GlacierReceives", false, 1⟩, [.var ⟨"s2", .msg⟩]⟩ "k2"))
                                      (.not (.ex ⟨"k3", .temp⟩ (
                                          .ex ⟨"s3", .msg⟩ (
                                            .and
                                              (.act ⟨⟨"GlacierReceives", false, 1⟩, [.var ⟨"s3", .msg⟩]⟩ "k3")
                                              (.not (.or
                                                  (.tpeq "k3" "k2")
                                                  (.tpeq "k3" "k1"))))))))
                                    (.not (.eq (.var ⟨"s1", .msg⟩) (.var ⟨"s2", .msg⟩))))
                                  (.all ⟨"s", .msg⟩ (
                                    .all ⟨"m", .msg⟩ (
                                      .all ⟨"o", .temp⟩ (
                                        .imp
                                          (.act ⟨⟨"GlacierRightMessage", false, 2⟩, [.var ⟨"s", .msg⟩, .var ⟨"m", .msg⟩]⟩ "o")
                                          (.and
                                            (.ex ⟨"sk", .msg⟩ (
                                              .eq (.var ⟨"s", .msg⟩) (.app ⟨"sign", 2⟩ [.var ⟨"m", .msg⟩, .var ⟨"sk", .msg⟩])))
                                            (.all ⟨"s", .msg⟩ (
                                              .all ⟨"name", .msg⟩ (
                                                .all ⟨"p", .temp⟩ (
                                                  .imp
                                                    (.act ⟨⟨"GlacierRightName", false, 2⟩, [.var ⟨"s", .msg⟩, .var ⟨"name", .msg⟩]⟩ "p")
                                                    (.ex ⟨"ltk", .msg⟩ (
                                                      .ex ⟨"q", .temp⟩ (
                                                        .and
                                                          (.act ⟨⟨"Register", false, 2⟩, [.var ⟨"name", .msg⟩, .var ⟨"ltk", .msg⟩]⟩ "q")
                                                          (.ex ⟨"m", .msg⟩ (
                                                            .eq (.var ⟨"s", .msg⟩) (.app ⟨"sign", 2⟩ [.var ⟨"m", .msg⟩, .var ⟨"ltk", .msg⟩]))))))))))))))))))))))))))))))

/-- lemma executable_twoSignatures_No_Glacier: exists-trace
  "Ex s1 s2 ind1 ind2 m1 m2 pk1 pk2 #i.
      Done(agg(<s1, ind1> + <s2, ind2>), <m1, pk1, ind1>+<m2, pk2, ind2>)@i
      & Ex #j #k. RegisterHonestKey(pk1)@j & RegisterHonestKey(pk2)@k
      & not (Ex #j. GlacierFirst()@j)" -/
def lemma_executable_twoSignatures_No_Glacier : Formula :=
  .ex ⟨"s1", .msg⟩ (
    .ex ⟨"s2", .msg⟩ (
      .ex ⟨"ind1", .msg⟩ (
        .ex ⟨"ind2", .msg⟩ (
          .ex ⟨"m1", .msg⟩ (
            .ex ⟨"m2", .msg⟩ (
              .ex ⟨"pk1", .msg⟩ (
                .ex ⟨"pk2", .msg⟩ (
                  .ex ⟨"i", .temp⟩ (
                    .and
                      (.act ⟨⟨"Done", false, 2⟩, [.app ⟨"agg", 1⟩ [.app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"s1", .msg⟩, .var ⟨"ind1", .msg⟩], .app ⟨"pair", 2⟩ [.var ⟨"s2", .msg⟩, .var ⟨"ind2", .msg⟩]]], .app ⟨"union", 2⟩ [.app ⟨"pair", 2⟩ [.var ⟨"m1", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk1", .msg⟩, .var ⟨"ind1", .msg⟩]], .app ⟨"pair", 2⟩ [.var ⟨"m2", .msg⟩, .app ⟨"pair", 2⟩ [.var ⟨"pk2", .msg⟩, .var ⟨"ind2", .msg⟩]]]]⟩ "i")
                      (.ex ⟨"j", .temp⟩ (
                        .ex ⟨"k", .temp⟩ (
                          .and
                            (.and
                              (.act ⟨⟨"RegisterHonestKey", false, 1⟩, [.var ⟨"pk1", .msg⟩]⟩ "j")
                              (.act ⟨⟨"RegisterHonestKey", false, 1⟩, [.var ⟨"pk2", .msg⟩]⟩ "k"))
                            (.not (.ex ⟨"j", .temp⟩ (
                                .act ⟨⟨"GlacierFirst", false, 0⟩, []⟩ "j")))))))))))))))

/-- lemma aliveness: all-traces
  "All valley sensor #i.Commit(valley, sensor)@i
    ==>  (Ex #j. Running_aliveness(sensor)@j)
      | (Ex C #r. LtkReveal(C)@r & ClaimHonest(C)@i)" -/
def lemma_aliveness : Formula :=
  .all ⟨"valley", .msg⟩ (
    .all ⟨"sensor", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Commit", false, 2⟩, [.var ⟨"valley", .msg⟩, .var ⟨"sensor", .msg⟩]⟩ "i")
          (.or
            (.ex ⟨"j", .temp⟩ (
              .act ⟨⟨"Running_aliveness", false, 1⟩, [.var ⟨"sensor", .msg⟩]⟩ "j"))
            (.ex ⟨"C", .msg⟩ (
              .ex ⟨"r", .temp⟩ (
                .and
                  (.act ⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                  (.act ⟨⟨"ClaimHonest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i"))))))))

/-- lemma aliveness_message: all-traces
  "All valley sensor message #i.Commit_message(valley, sensor, message)@i
    ==>  (Ex #j. Running_aliveness_message(sensor, message)@j)
      | (Ex C #r. LtkReveal(C)@r & ClaimHonest(C)@i)" -/
def lemma_aliveness_message : Formula :=
  .all ⟨"valley", .msg⟩ (
    .all ⟨"sensor", .msg⟩ (
      .all ⟨"message", .msg⟩ (
        .all ⟨"i", .temp⟩ (
          .imp
            (.act ⟨⟨"Commit_message", false, 3⟩, [.var ⟨"valley", .msg⟩, .var ⟨"sensor", .msg⟩, .var ⟨"message", .msg⟩]⟩ "i")
            (.or
              (.ex ⟨"j", .temp⟩ (
                .act ⟨⟨"Running_aliveness_message", false, 2⟩, [.var ⟨"sensor", .msg⟩, .var ⟨"message", .msg⟩]⟩ "j"))
              (.ex ⟨"C", .msg⟩ (
                .ex ⟨"r", .temp⟩ (
                  .and
                    (.act ⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                    (.act ⟨⟨"ClaimHonest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i")))))))))

/-- lemma weak_agreement_falsified: all-traces
  "All valley sensor #i. Commit(valley, sensor)@i
    ==> (Ex #j. Running_weakAgreement(sensor, valley) @j)
      | (Ex C #r. LtkReveal(C)@r & ClaimHonest(C)@i)" -/
def lemma_weak_agreement_falsified : Formula :=
  .all ⟨"valley", .msg⟩ (
    .all ⟨"sensor", .msg⟩ (
      .all ⟨"i", .temp⟩ (
        .imp
          (.act ⟨⟨"Commit", false, 2⟩, [.var ⟨"valley", .msg⟩, .var ⟨"sensor", .msg⟩]⟩ "i")
          (.or
            (.ex ⟨"j", .temp⟩ (
              .act ⟨⟨"Running_weakAgreement", false, 2⟩, [.var ⟨"sensor", .msg⟩, .var ⟨"valley", .msg⟩]⟩ "j"))
            (.ex ⟨"C", .msg⟩ (
              .ex ⟨"r", .temp⟩ (
                .and
                  (.act ⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "r")
                  (.act ⟨⟨"ClaimHonest", false, 1⟩, [.var ⟨"C", .msg⟩]⟩ "i"))))))))

/-- lemma no_ZerosplittingAttack: all-traces
  "not(Ex agg mAndKA mAndKB #i #j.
      VerifyAgg(agg, mAndKA, true)@i
      & VerifyAgg(agg, mAndKB, true)@j
      & not(mAndKA = mAndKB))" -/
def lemma_no_ZerosplittingAttack : Formula :=
  .not (.ex ⟨"agg", .msg⟩ (
      .ex ⟨"mAndKA", .msg⟩ (
        .ex ⟨"mAndKB", .msg⟩ (
          .ex ⟨"i", .temp⟩ (
            .ex ⟨"j", .temp⟩ (
              .and
                (.and
                  (.act ⟨⟨"VerifyAgg", false, 3⟩, [.var ⟨"agg", .msg⟩, .var ⟨"mAndKA", .msg⟩, .app ⟨"true", 0⟩ []]⟩ "i")
                  (.act ⟨⟨"VerifyAgg", false, 3⟩, [.var ⟨"agg", .msg⟩, .var ⟨"mAndKB", .msg⟩, .app ⟨"true", 0⟩ []]⟩ "j"))
                (.not (.eq (.var ⟨"mAndKA", .msg⟩) (.var ⟨"mAndKB", .msg⟩)))))))))

/-- lemma no_RogueKeyAttack: all-traces
  "not(Ex sensor m #i. (ClaimSigned(sensor, m)@i
      & not(Ex #j. Signed(sensor, m)@j)
      & not(Ex #k. LtkReveal(sensor)@k)))" -/
def lemma_no_RogueKeyAttack : Formula :=
  .not (.ex ⟨"sensor", .msg⟩ (
      .ex ⟨"m", .msg⟩ (
        .ex ⟨"i", .temp⟩ (
          .and
            (.and
              (.act ⟨⟨"ClaimSigned", false, 2⟩, [.var ⟨"sensor", .msg⟩, .var ⟨"m", .msg⟩]⟩ "i")
              (.not (.ex ⟨"j", .temp⟩ (
                  .act ⟨⟨"Signed", false, 2⟩, [.var ⟨"sensor", .msg⟩, .var ⟨"m", .msg⟩]⟩ "j"))))
            (.not (.ex ⟨"k", .temp⟩ (
                .act ⟨⟨"LtkReveal", false, 1⟩, [.var ⟨"sensor", .msg⟩]⟩ "k")))))))

/-- theory AggregateSignature_RestrictionBased_KeyLookupWithRules -/
def thy : Theory where
  name := "AggregateSignature_RestrictionBased_KeyLookupWithRules"
  sig := ⟨{⟨"pair", 2⟩, ⟨"fst", 1⟩, ⟨"snd", 1⟩, ⟨"sign", 2⟩, ⟨"verify", 3⟩, ⟨"pk", 1⟩, ⟨"true", 0⟩, ⟨"union", 2⟩, ⟨"agg", 1⟩, ⟨"false", 0⟩}⟩
  equations := {⟨.app ⟨"fst", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.1", .msg⟩⟩,
    ⟨.app ⟨"snd", 1⟩ [.app ⟨"pair", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩]], .var ⟨"x.2", .msg⟩⟩,
    ⟨.app ⟨"verify", 3⟩ [.app ⟨"sign", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.1", .msg⟩, .app ⟨"pk", 1⟩ [.var ⟨"x.2", .msg⟩]], .app ⟨"true", 0⟩ []⟩,
    ⟨.app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.1", .msg⟩]⟩,
    ⟨.app ⟨"union", 2⟩ [.app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .var ⟨"x.2", .msg⟩], .var ⟨"x.3", .msg⟩], .app ⟨"union", 2⟩ [.var ⟨"x.1", .msg⟩, .app ⟨"union", 2⟩ [.var ⟨"x.2", .msg⟩, .var ⟨"x.3", .msg⟩]]⟩}
  rules := {rule_Register_pk, rule_Reveal_ltk, rule_Sensor_send, rule_Glacier_receives_first, rule_Glacier_receives, rule_Glacier_sends, rule_Valley_Receives_aggregation, rule_Valley_LookupKey_first, rule_Valley_LookupKey_singel, rule_Valley_LookupKey_i, rule_Valley_LookupKey_last, rule_Valley_verifies, rule_Valley_looksAtMessage, rule_Valley_looksAtMessage_oneSignature}
  restrictions := {restriction_Verification_Correctness_morePrecise, restriction_Verification_Secure, restriction_Consistency, restriction_OneSignaturePerMessageKeyPair, restriction_OneMessageKeyPairPerSignature, restriction_Verification_Secure_OneSignature, restriction_OneSignaturePerMessageKeyPair_OneSignature, restriction_OneMessageKeyPairPerSignature_OneSignature, restriction_NumbersSignatureUnique, restriction_NumbersMessageUnique, restriction_NumbersSignatureUnique_TwoSignatures, restriction_NumbersMessageUnique_TwoSignatures}
  lemmata := {.existsTrace "executable_oneSignature" lemma_executable_oneSignature, .existsTrace "executable_twoSignatures" lemma_executable_twoSignatures, .existsTrace "executable_twoSignatures_nice" lemma_executable_twoSignatures_nice, .existsTrace "executable_twoSignatures_No_Glacier" lemma_executable_twoSignatures_No_Glacier, .forallTrace "aliveness" lemma_aliveness, .forallTrace "aliveness_message" lemma_aliveness_message, .forallTrace "weak_agreement_falsified" lemma_weak_agreement_falsified, .forallTrace "no_ZerosplittingAttack" lemma_no_ZerosplittingAttack, .forallTrace "no_RogueKeyAttack" lemma_no_RogueKeyAttack}

/-! ## Lemma library -/

abbrev MsMsg := {t : Term // t.wellSorted thy.sig ∧ t.sort ≼ .msg}

def msSetoid : Setoid MsMsg where
  r t u := EqE thy.equations thy.sig t.1 u.1
  iseqv := ⟨fun t => .refl t.1, fun h => .symm h, fun h k => .trans h k⟩

abbrev MsQ := Quotient msSetoid

def msClass (t : MsMsg) : MsQ := Quotient.mk _ t

def msBase : MsMsg := ⟨.const (.pub ""), by simp⟩

noncomputable def msApp (f : FunctionSymbol) (xs : List MsMsg) : MsMsg := by
  classical
  exact if h : f ∈ thy.sig.symbols ∧ f.arity = xs.length then
    ⟨.app f (xs.map Subtype.val), by
      refine ⟨(Term.wellSorted_app _ _ _).2 ⟨h.1, by simpa using h.2, ?_⟩, rfl⟩
      simp only [List.mem_map, forall_exists_index, and_imp]
      rintro _ x _ rfl
      exact ⟨x.2.2, x.2.1⟩⟩
    else msBase

noncomputable def msOp (f : FunctionSymbol) (xs : List MsQ) : MsQ :=
  msClass (msApp f (xs.map Quotient.out))

inductive MsTree where
  | leaf : MsQ → Bool → MsTree
  | pair : MsTree → MsTree → MsTree

noncomputable def MsTree.cls : MsTree → MsQ
  | .leaf q _ => q
  | .pair a b => msOp ⟨"pair", 2⟩ [a.cls, b.cls]

def MsTree.flag : MsTree → Bool
  | .leaf _ b => b
  | .pair a b => a.flag || b.flag

noncomputable def msTrue : MsQ := msOp ⟨"true", 0⟩ []

noncomputable def msApply (f : FunctionSymbol) (xs : List MsTree) : MsTree := by
  classical
  let q := msOp f (xs.map MsTree.cls)
  exact if f = ⟨"pair", 2⟩ then (match xs with | [a,b] => .pair a b | _ => .leaf q (xs.any MsTree.flag))
  else if f = ⟨"fst", 1⟩ then (match xs with | [.pair a _] => a | _ => .leaf q (xs.any MsTree.flag))
  else if f = ⟨"snd", 1⟩ then (match xs with | [.pair _ b] => b | _ => .leaf q (xs.any MsTree.flag))
  else if f = ⟨"verify", 3⟩ ∧ q = msTrue then .leaf q false
  else .leaf q (xs.any MsTree.flag)

noncomputable def msConst (c : Const) : MsQ := by
  classical
  exact msClass (if h : (Term.const c).sort ≼ .msg then ⟨.const c, ⟨by simp, h⟩⟩ else msBase)

noncomputable def msModel (n : String) : Model where
  V := MsTree
  const c := .leaf (msConst c) (c == .fresh n)
  fn := msApply

noncomputable def msZero : Var → MsTree := fun _ => .leaf (msClass msBase) false

noncomputable def msEval (n : String) (t : Term) : MsTree := (msModel n).eval msZero t

def msFree (n : String) (t : Term) : Prop := .const (.fresh n) ∉ t.subTerms

def msRep (n : String) (q : MsQ) : Prop := ∃ t : MsMsg, msClass t = q ∧ msFree n t.1

theorem msOp_lift : ∀ (f : FunctionSymbol) (xs : List MsMsg), msOp f (xs.map msClass) = msClass (msApp f xs) := by
  classical
  intro f xs
  have hout (x : MsMsg) : EqE thy.equations thy.sig ((msClass x).out).1 x.1 := Quotient.exact (Quotient.out_eq (msClass x))
  have hr : List.Forall₂ (EqE thy.equations thy.sig) ((xs.map (Quotient.out ∘ msClass)).map Subtype.val) (xs.map Subtype.val) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (hout x) ih
  unfold msOp
  rw [List.map_map]
  by_cases h : f ∈ thy.sig.symbols ∧ f.arity = xs.length
  · have h' : f ∈ thy.sig.symbols ∧ f.arity = (xs.map (Quotient.out ∘ msClass)).length := by simpa using h
    apply Quotient.sound
    change EqE thy.equations thy.sig (msApp f (xs.map (Quotient.out ∘ msClass))).1 (msApp f xs).1
    have wh := (msApp f xs).2.1
    have wh' := (msApp f (xs.map (Quotient.out ∘ msClass))).2.1
    simp only [msApp, dif_pos h, dif_pos h'] at wh wh' ⊢
    exact EqE.app f hr wh' wh
  · have h' : ¬(f ∈ thy.sig.symbols ∧ f.arity = (xs.map (Quotient.out ∘ msClass)).length) := by simpa using h
    simp only [msApp, dif_neg h, dif_neg h']

theorem msFree_app : ∀ (n : String) (f : FunctionSymbol) (xs : List Term), msFree n (.app f xs) ↔ ∀ t ∈ xs, msFree n t := by
  intro n f xs
  have h : ∀ xs : List Term, (Term.const (.fresh n) ∉ Term.argSubTerms xs) ↔ ∀ t ∈ xs, msFree n t := by
    intro xs
    induction xs with
    | nil => simp [Term.argSubTerms]
    | cons x xs ih => simp [Term.argSubTerms, ih, msFree]
  simpa [msFree,Term.subTerms] using h xs

theorem msOp_equations : (∀ a b : MsQ, msOp ⟨"fst",1⟩ [msOp ⟨"pair",2⟩ [a,b]] = a) ∧ (∀ a b : MsQ, msOp ⟨"snd",1⟩ [msOp ⟨"pair",2⟩ [a,b]] = b) ∧ (∀ a b : MsQ, msOp ⟨"verify",3⟩ [msOp ⟨"sign",2⟩ [a,b], a, msOp ⟨"pk",1⟩ [b]] = msTrue) ∧ (∀ a b : MsQ, msOp ⟨"union",2⟩ [a,b] = msOp ⟨"union",2⟩ [b,a]) ∧ (∀ a b c : MsQ, msOp ⟨"union",2⟩ [msOp ⟨"union",2⟩ [a,b],c] = msOp ⟨"union",2⟩ [a,msOp ⟨"union",2⟩ [b,c]]) := by
  classical
  have op0 (f : FunctionSymbol) : msOp f [] = msClass (msApp f []) := msOp_lift f []
  have op1 (f : FunctionSymbol) (a : MsMsg) : msOp f [msClass a] = msClass (msApp f [a]) := msOp_lift f [a]
  have op2 (f : FunctionSymbol) (a b : MsMsg) : msOp f [msClass a, msClass b] = msClass (msApp f [a,b]) := msOp_lift f [a,b]
  have op3 (f : FunctionSymbol) (a b c : MsMsg) : msOp f [msClass a, msClass b, msClass c] = msClass (msApp f [a,b,c]) := msOp_lift f [a,b,c]
  have out (a : MsQ) : ∃ t : MsMsg, a = msClass t := ⟨a.out, (Quotient.out_eq a).symm⟩
  let x : Term := .var ⟨"x.1",.msg⟩
  let y : Term := .var ⟨"x.2",.msg⟩
  let z : Term := .var ⟨"x.3",.msg⟩
  let p : Term → Term → Term := fun a b => .app ⟨"pair",2⟩ [a,b]
  let u : Term → Term → Term := fun a b => .app ⟨"union",2⟩ [a,b]
  have ax (a b c : MsMsg) (e : Equation) (he : e ∈ thy.equations) (hw : e.wellSorted thy.sig) :=
    EqE.ax e (Subst.ofList [(⟨"x.1",.msg⟩,a.1),(⟨"x.2",.msg⟩,b.1),(⟨"x.3",.msg⟩,c.1)]) he hw
      (Subst.wellSorted_ofList _ (by simp [a.2.1,a.2.2,b.2.1,b.2.2,c.2.1,c.2.2]))
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro a b <;> (try (intro c)) <;> obtain ⟨a,rfl⟩ := out a <;> obtain ⟨b,rfl⟩ := out b
  all_goals try (obtain ⟨c,rfl⟩ := out c)
  all_goals simp only [msTrue, op0, op1, op2, op3]
  all_goals apply Quotient.sound
  all_goals change EqE thy.equations thy.sig _ _
  all_goals simp [msApp, thy]
  · exact ax a b msBase ⟨.app ⟨"fst",1⟩ [p x y], x⟩ (by simp [x,y,p,thy]) (by simp [x,y,p,thy,Equation.wellSorted,Term.wellSorted])
  · exact ax a b msBase ⟨.app ⟨"snd",1⟩ [p x y], y⟩ (by simp [x,y,p,thy]) (by simp [x,y,p,thy,Equation.wellSorted,Term.wellSorted])
  · exact ax a b msBase ⟨.app ⟨"verify",3⟩ [.app ⟨"sign",2⟩ [x,y],x,.app ⟨"pk",1⟩ [y]], .app ⟨"true",0⟩ []⟩ (by simp [x,y,thy]) (by simp [x,y,thy,Equation.wellSorted,Term.wellSorted])
  · exact ax a b msBase ⟨u x y, u y x⟩ (by simp [x,y,u,thy]) (by simp [x,y,u,thy,Equation.wellSorted,Term.wellSorted])
  · exact ax a b c ⟨u (u x y) z, u x (u y z)⟩ (by simp [x,y,z,u,thy]) (by simp [x,y,z,u,thy,Equation.wellSorted,Term.wellSorted])

theorem msOp_rep : ∀ n f (qs : List MsQ), (∀ q ∈ qs, msRep n q) → msRep n (msOp f qs) := by
  classical
  intro n f qs h
  have listrep : ∃ xs : List MsMsg, xs.map msClass = qs ∧ ∀ t ∈ xs, msFree n t.1 := by
    induction qs with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons q qs ih =>
      obtain ⟨a,ha,hfa⟩ := h q (by simp)
      obtain ⟨xs,hxs,hfxs⟩ := ih (fun q hq => h q (by simp [hq]))
      refine ⟨a::xs, by simp [ha,hxs], ?_⟩
      intro t ht
      rcases List.mem_cons.1 ht with rfl|ht
      · exact hfa
      · exact hfxs _ ht
  obtain ⟨xs,rfl,hxs⟩ := listrep
  rw [msOp_lift]
  refine ⟨msApp f xs,rfl,?_⟩
  unfold msApp
  split
  · simp only [msFree_app,List.mem_map,forall_exists_index,and_imp]
    rintro _ t ht rfl
    exact hxs t ht
  · simp [msBase,msFree,Term.subTerms]

theorem msProtocol_ms1 : MSR1 thy.rules := by
  intro r hr f hf t ht
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [rule_Register_pk, rule_Reveal_ltk, rule_Sensor_send, rule_Glacier_receives_first, rule_Glacier_receives, rule_Glacier_sends, rule_Valley_Receives_aggregation, rule_Valley_LookupKey_first, rule_Valley_LookupKey_singel, rule_Valley_LookupKey_i, rule_Valley_LookupKey_last, rule_Valley_verifies, rule_Valley_looksAtMessage, rule_Valley_looksAtMessage_oneSignature, Multiset.mem_add, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
  all_goals repeat' (first | subst f | rcases hf with hf|hf)
  all_goals simp only [Fact.subTerms, Term.argSubTerms, Term.subTerms, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false] at ht
  all_goals repeat' (first | subst t | rcases ht with ht|ht)
  all_goals first | contradiction | rfl

theorem msApply_cls : ∀ f xs, (msApply f xs).cls = msOp f (xs.map MsTree.cls) := by
  intro f xs
  obtain ⟨hf,hs,_,_,_⟩ := msOp_equations
  simp only [msApply]
  split
  · subst f; split <;> rfl
  · split
    · subst f; split <;> simp [MsTree.cls,hf]
    · split
      · subst f; split <;> simp [MsTree.cls,hs]
      · split <;> rfl

theorem msApply_flag : ∀ (f : FunctionSymbol) (xs : List MsTree), xs.any MsTree.flag = false → (msApply f xs).flag = false := by
  intro f xs h
  simp only [msApply]
  split
  · split <;> simp_all [MsTree.flag]
  · split
    · split <;> simp_all [MsTree.flag]
    · split
      · split <;> simp_all [MsTree.flag]
      · split <;> simp_all [MsTree.flag]

def msGood (n : String) : MsTree → Prop
  | .leaf q b => b = false → msRep n q
  | .pair a b => msGood n a ∧ msGood n b

noncomputable def msVars : Term → List Var :=
  Term.rec (motive_1 := fun _ => List Var) (motive_2 := fun _ => List Var)
    (fun _ => []) (fun v => [v]) (fun _ _ vs => vs) [] (fun _ _ a b => a ++ b)

noncomputable def msVis : Term → List Var :=
  Term.rec (motive_1 := fun _ => List Var) (motive_2 := fun _ => List Var)
    (fun _ => []) (fun v => [v])
    (fun f ts vs => if (f = ⟨"pair",2⟩ ∨ f = ⟨"union",2⟩) ∧ ts.length = 2 then vs else [])
    [] (fun _ _ a b => a ++ b)

def msCovered (r : Rule) (v : Var) : Prop :=
  v.sort = .pub ∨ ¬ ∀ p ∈ r.prems, v ∉ p.args.flatMap msVis

def msCover (r : Rule) : Prop :=
  ∀ f ∈ r.concs, ∀ v ∈ f.args.flatMap msVars, msCovered r v

noncomputable instance (r : Rule) (v : Var) : Decidable (msCovered r v) := by unfold msCovered; infer_instance
noncomputable instance (r : Rule) : Decidable (msCover r) := by unfold msCover; infer_instance

def msConcSorted (r : Rule) : Prop := ∀ f ∈ r.concs, ∀ t ∈ f.args, t.wellSorted thy.sig

theorem msGood_rep : ∀ n (x : MsTree), msGood n x → x.flag = false → msRep n x.cls := by
  intro n x
  induction x with
  | leaf q b => exact id
  | pair a b iha ihb =>
    simp only [msGood, MsTree.flag, Bool.or_eq_false_iff,MsTree.cls]
    intro hg h
    exact msOp_rep _ _ _ (by intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl; exact iha hg.1 h.1; exact ihb hg.2 h.2)

theorem msProtocol_cover : ∀ r ∈ thy.rules, msCover r := by
  intro r hr
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem msVars_app : ∀ f ts, msVars (.app f ts) = ts.flatMap msVars := by
  intro f ts
  change Term.rec (motive_1 := fun _ => List Var) (motive_2 := fun _ => List Var) (fun _ => []) (fun v => [v]) (fun _ _ vs => vs) [] (fun _ _ a b => a ++ b) (.app f ts) = _
  induction ts with
  | nil => rfl
  | cons t ts ih => exact congrArg (msVars t ++ ·) ih

theorem msProtocol_sorted : ∀ r ∈ thy.rules, msConcSorted r := by
  intro r hr
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro f hf <;>
    simp only [rule_Register_pk, rule_Reveal_ltk, rule_Sensor_send, rule_Glacier_receives_first, rule_Glacier_receives, rule_Glacier_sends, rule_Valley_Receives_aggregation, rule_Valley_LookupKey_first, rule_Valley_LookupKey_singel, rule_Valley_LookupKey_i, rule_Valley_LookupKey_last, rule_Valley_verifies, rule_Valley_looksAtMessage, rule_Valley_looksAtMessage_oneSignature, Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hf
  all_goals repeat' (first | subst f | rcases hf with hf|hf)
  all_goals simp [Term.wellSorted,thy,TSort.subsort]

theorem msVis_app : ∀ f ts, msVis (.app f ts) = if (f = ⟨"pair",2⟩ ∨ f = ⟨"union",2⟩) ∧ ts.length = 2 then ts.flatMap msVis else [] := by
  intro f ts
  have h : ∀ ts : List Term, Term.rec_1 (motive_1 := fun _ => List Var) (motive_2 := fun _ => List Var) (fun _ => []) (fun v => [v]) (fun f ts vs => if (f = ⟨"pair",2⟩ ∨ f = ⟨"union",2⟩) ∧ ts.length = 2 then vs else []) [] (fun _ _ a b => a ++ b) ts = ts.flatMap msVis := by
    intro ts; induction ts with | nil => rfl | cons t ts ih => exact congrArg (msVis t ++ ·) ih
  change (if _ then _ else []) = _
  rw [h]

theorem msGood_apply : ∀ n f (xs : List MsTree), (∀ x ∈ xs, msGood n x) → msGood n (msApply f xs) := by
  intro n f xs h
  have op : xs.any MsTree.flag = false → msRep n (msOp f (xs.map MsTree.cls)) := by
    intro hf
    apply msOp_rep
    simp only [List.mem_map, forall_exists_index, and_imp]
    rintro _ x hx rfl
    exact msGood_rep n x (h x hx) (Bool.eq_false_iff.2 (List.any_eq_false.1 hf x hx))
  simp only [msApply]
  split
  · split
    · exact ⟨h _ (by simp),h _ (by simp)⟩
    · exact op
  · split
    · split
      · rename_i a b
        exact (h (.pair a b) (by simp)).1
      · exact op
    · split
      · split
        · rename_i a b
          exact (h (.pair a b) (by simp)).2
        · exact op
      · split
        · rename_i he
          intro _
          change msRep n (msOp f (List.map MsTree.cls xs))
          rw [he.2,msTrue]
          exact msOp_rep _ _ [] (by simp)
        · exact op

theorem msModel_sat : ∀ n, (msModel n).Satisfies thy.equations := by
  intro n e he ρ
  change Var → MsTree at ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  obtain ⟨_,_,hv,hc,ha⟩ := msOp_equations
  rcases he with rfl|rfl|rfl|rfl|rfl <;>
    simp [Model.eval, Model.evalList, msModel,msApply] <;> try rfl
  all_goals simp [List.map, List.any, MsTree.cls,MsTree.flag,hv,ha, Bool.or_left_comm,Bool.or_comm,Bool.or_assoc] <;> first | rfl | exact hc _ _

theorem msFree_subst : ∀ n (σ : Subst) t, msFree n t → (∀ v ∈ msVars t, msFree n (σ v)) → msFree n (t.subst σ) := by
  intro n σ t
  refine Term.rec (motive_1 := fun t => msFree n t → (∀ v ∈ msVars t, msFree n (σ v)) → msFree n (t.subst σ)) (motive_2 := fun ts => ∀ t ∈ ts, msFree n t → (∀ v ∈ msVars t, msFree n (σ v)) → msFree n (t.subst σ)) ?_ ?_ ?_ ?_ ?_ t
  · intro c h _; exact h
  · intro v _ h; exact h v (by change v ∈ [v]; simp)
  · intro f ts ih hf hv
    rw [msVars_app] at hv
    simp only [Term.subst_app',msFree_app] at hf ⊢
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ha
    exact ih u hu (hf u hu) (fun v hv' => hv v (List.mem_flatMap.2 ⟨u,hu,hv'⟩))
  · simp
  · intro a as ia ih b hb
    rcases List.mem_cons.1 hb with rfl|hb
    · exact ia
    · exact ih _ hb

theorem msPubFreshVal : ∀ (σ : Subst), σ.valuation thy.sig → (∀ v, v.sort = .pub → ∃ a, σ v = .const (.pub a)) ∧ (∀ v, v.sort = .fresh → ∃ a, σ v = .const (.fresh a)) := by
  intro σ hs
  constructor <;> intro v hv <;> have hg := hs.1 v <;> have hw := (hs.2 v).2 <;>
    cases hh : σ v with
    | const c => cases c <;> simp_all [Term.sort,TSort.subsort]
    | var w => simp_all
    | app f ts => simp_all [TSort.subsort]

theorem msEval_app : ∀ n f ts, msEval n (.app f ts) = msApply f (ts.map (msEval n)) := by
  intro n f ts
  exact Model.eval_app (msModel n) msZero f ts

theorem msFact_free : ∀ n f, (Term.const (.fresh n) ∉ Fact.subTerms f) ↔ ∀ t ∈ f.args, msFree n t := by
  intro n f
  simpa [msFree,Term.subTerms,Fact.subTerms] using msFree_app n ⟨"pair",2⟩ f.args

theorem msSorted_subst : ∀ (σ : Subst), σ.wellSorted thy.sig → ∀ (t : Term), t.wellSorted thy.sig → (t.subst σ).wellSorted thy.sig := by
  intro σ hs t
  have sub : ∀ (a : Term), a.sort ≼ .msg → (a.subst σ).sort ≼ .msg := by
    intro a h
    cases a with
    | const c => exact h
    | app f ts => rfl
    | var v =>
      have hv := (hs v).2
      cases ht : (σ v).sort <;> cases hv' : v.sort <;> simp_all [TSort.subsort]
  refine Term.rec (motive_1 := fun t => t.wellSorted thy.sig → (t.subst σ).wellSorted thy.sig) (motive_2 := fun ts => ∀ a ∈ ts, a.wellSorted thy.sig → (a.subst σ).wellSorted thy.sig) ?_ ?_ ?_ ?_ ?_ t
  · simp
  · intro v _; exact (hs v).1
  · intro f ts ih hw
    obtain ⟨hf,ha,hargs⟩ := (Term.wellSorted_app _ _ _).1 hw
    simp only [Term.subst_app',Term.wellSorted_app,List.length_map]
    refine ⟨hf,ha,?_⟩
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 ha
    exact ⟨sub _ (hargs _ hu).1,ih _ hu (hargs _ hu).2⟩
  · simp
  · intro a as ia ih b hb
    rcases List.mem_cons.1 hb with rfl|hb
    · exact ia
    · exact ih _ hb

theorem msProtocol_ms2 : MSR2 thy.rules := by
  intro r hr
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    intro t <;> simp [rule_Register_pk, rule_Reveal_ltk, rule_Sensor_send, rule_Glacier_receives_first, rule_Glacier_receives, rule_Glacier_sends, rule_Valley_Receives_aggregation, rule_Valley_LookupKey_first, rule_Valley_LookupKey_singel, rule_Valley_LookupKey_i, rule_Valley_LookupKey_last, rule_Valley_verifies, rule_Valley_looksAtMessage, rule_Valley_looksAtMessage_oneSignature, frFact]

theorem msEval_cls : ∀ n (t : Term) (h : t.isGround) (w : t.wellSorted thy.sig) (s : t.sort ≼ .msg), (msEval n t).cls = msClass ⟨t,w,s⟩ := by
  intro n t
  refine Term.rec (motive_1 := fun t => ∀ (h : t.isGround) (w : t.wellSorted thy.sig) (s : t.sort ≼ .msg), (msEval n t).cls = msClass ⟨t,w,s⟩)
    (motive_2 := fun ts => ∀ (xs : List MsMsg), xs.map Subtype.val = ts → (∀ t ∈ ts, t.isGround) → ts.map (fun t => (msEval n t).cls) = xs.map msClass) ?_ ?_ ?_ ?_ ?_ t
  · intro c h w s
    change msConst c = _
    simp only [msConst, dif_pos s]
  · intro v h; simp at h
  · intro f ts ih g w s
    have wf := (Term.wellSorted_app f ts thy.sig).1 w
    have hex : ∃ xs : List MsMsg, xs.map Subtype.val = ts := by
      refine ⟨ts.attach.map (fun u => ⟨u.1,(wf.2.2 _ u.2).2,(wf.2.2 _ u.2).1⟩),?_⟩
      simp [List.map_map,Function.comp_def]
    obtain ⟨xs,hxs⟩ := hex
    have harg : ∀ t ∈ ts, t.isGround := by simpa using g
    have hh : f ∈ thy.sig.symbols ∧ f.arity = xs.length := ⟨wf.1, by rw [← hxs,List.length_map] at wf; exact wf.2.1⟩
    rw [msEval_app,msApply_cls,List.map_map,show (MsTree.cls ∘ msEval n) = (fun t => (msEval n t).cls) from rfl, ih xs hxs harg, msOp_lift]
    apply congrArg msClass
    apply Subtype.ext
    simp only [msApp,dif_pos hh,hxs]
  · intro xs hx _
    cases xs <;> simp_all
  · intro a as iha ihas xs hx hg
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      simp only [List.map_cons,List.cons.injEq] at hx
      obtain ⟨rfl,he⟩ := hx
      rw [List.map_cons,List.map_cons,ihas xs he (fun t ht => hg t (List.mem_cons_of_mem _ ht))]
      congr 1
      exact iha (hg _ (by simp)) x.2.1 x.2.2

theorem msVis_flag : ∀ n (σ : Subst) t v, v ∈ msVis t → (msEval n (t.subst σ)).flag = false → (msEval n (σ v)).flag = false := by
  intro n σ t
  have p (f : FunctionSymbol) (a b : MsTree) (hf : f = ⟨"pair",2⟩ ∨ f = ⟨"union",2⟩) : (msApply f [a,b]).flag = (a.flag || b.flag) := by
    rcases hf with rfl|rfl <;> simp [msApply,MsTree.flag]
  refine Term.rec (motive_1 := fun t => ∀ v, v ∈ msVis t → (msEval n (t.subst σ)).flag = false → (msEval n (σ v)).flag = false) (motive_2 := fun ts => ∀ t ∈ ts, ∀ v, v ∈ msVis t → (msEval n (t.subst σ)).flag = false → (msEval n (σ v)).flag = false) ?_ ?_ ?_ ?_ ?_ t
  · intro c v h; change v ∈ [] at h; simp at h
  · intro u v h; change v ∈ [u] at h; simp at h; subst v; exact id
  · intro f ts ih v hv h
    rw [msVis_app] at hv
    split at hv
    · rename_i hf
      rcases ts with _|⟨a,_|⟨b,_|⟨c,ts⟩⟩⟩ <;> try simp at hf
      have happ : (msEval n (Term.app f [a,b] |>.subst σ)).flag = ((msEval n (a.subst σ)).flag || (msEval n (b.subst σ)).flag) := by
        rw [Term.subst_app',msEval_app]
        exact p f _ _ hf
      rw [happ,Bool.or_eq_false_iff] at h
      obtain ⟨t,ht,hv'⟩ := List.mem_flatMap.1 hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl
      · exact ih _ (by simp) _ hv' h.1
      · exact ih _ (by simp) _ hv' h.2
    · simp at hv
  · simp
  · intro a as ia ih b hb
    rcases List.mem_cons.1 hb with rfl|hb
    · exact ia
    · exact ih _ hb

theorem msMD_properties : ∀ r ∈ MD.MDRules thy.sig, msCover r ∧ msConcSorted r ∧ (∀ t, frFact t ∉ r.concs) ∧ (∀ f ∈ r.prems + r.acts + r.concs, ∀ t ∈ f.subTerms, !t.isFreshName) := by
  intro r hr
  have h : r = MD.out ∨ r = MD.inn ∨ r = MD.fresh ∨ r = MD.pub ∨ ∃ f ∈ thy.sig.symbols, MD.fn f = r := by
    simpa only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image,or_assoc] using hr
  rcases h with rfl|rfl|rfl|rfl|⟨f,hf,rfl⟩
  all_goals try (simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hf; rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  all_goals refine ⟨by decide,?_,?_,?_⟩
  all_goals try solve | (intro g hg; simp only [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,Multiset.mem_singleton] at hg; subst g; simp [kFact,MD.args,MD.x,Term.wellSorted,thy,List.range_succ,TSort.subsort]) | (intro t; simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,frFact,kFact])
  all_goals intro g hg t ht
  all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn,Multiset.mem_add,Multiset.mem_coe, kFact, frFact,MD.args,MD.x,List.range_succ] at hg
  all_goals repeat' (first | subst g | rcases hg with hg|hg)
  all_goals simp only [Fact.subTerms, Term.argSubTerms, Term.subTerms, Set.mem_union, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false] at ht
  all_goals repeat' (first | subst t | rcases ht with ht|ht)
  all_goals first | contradiction | rfl

theorem msEval_free : ∀ n t, msFree n t → (msEval n t).flag = false := by
  intro n t
  refine Term.rec (motive_1 := fun t => msFree n t → (msEval n t).flag = false) (motive_2 := fun ts => ∀ t ∈ ts, msFree n t → (msEval n t).flag = false) ?_ ?_ ?_ ?_ ?_ t
  · intro c h
    change (c == .fresh n) = false
    cases c <;> simp [msFree,Term.subTerms] at h ⊢
    exact Ne.symm h
  · intros; rfl
  · intro f ts ih h
    rw [msEval_app]
    apply msApply_flag
    rw [List.any_eq_false]
    rintro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 hx
    simp [ih u hu ((msFree_app n f ts).1 h u hu)]
  · simp
  · intro a as ih ihas u h
    rcases List.mem_cons.1 h with rfl|h
    · exact ih
    · exact ihas u h

theorem msEval_good : ∀ n t, msGood n (msEval n t) := by
  classical
  intro n t
  refine Term.rec (motive_1 := fun t => msGood n (msEval n t)) (motive_2 := fun ts => ∀ t ∈ ts, msGood n (msEval n t)) ?_ ?_ ?_ ?_ ?_ t
  · intro c
    change (c == .fresh n) = false → msRep n (msConst c)
    intro h
    have hb : msFree n (.const c) := by
      cases c <;> simp [msFree,Term.subTerms] at h ⊢
      exact Ne.symm h
    unfold msConst
    split
    · exact ⟨_,rfl,hb⟩
    · exact ⟨msBase,rfl,by simp [msBase,msFree,Term.subTerms]⟩
  · intro v
    exact fun _ => ⟨msBase,rfl,by simp [msBase,msFree,Term.subTerms]⟩
  · intro f ts ih
    rw [msEval_app]
    apply msGood_apply
    rintro _ h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 h
    exact ih u hu
  · simp
  · intro a as ia ih b hb
    rcases List.mem_cons.1 hb with rfl|hb
    · exact ia
    · exact ih _ hb

theorem msRelArgs : ∀ {as bs : List Term}, List.Forall₂ (EqE thy.equations thy.sig) as bs → ∀ a ∈ as, ∃ b ∈ bs, EqE thy.equations thy.sig a b := by
  intro as bs h
  induction h with
  | nil => simp
  | @cons x y xs ys h h' ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl|ha
    · exact ⟨y,by simp,h⟩
    · obtain ⟨b,hb,he⟩ := ih a ha
      exact ⟨b,List.mem_cons_of_mem _ hb,he⟩

theorem msCleanVal : ∀ n (σ : Subst), σ.valuation thy.sig → ∃ τ : Subst, τ.wellSorted thy.sig ∧ (∀ v, EqE thy.equations thy.sig (σ v) (τ v)) ∧ (∀ v, v.sort = .pub ∨ (msEval n (σ v)).flag = false → msFree n (τ v)) := by
  classical
  intro n σ hσ
  have point : ∀ v : Var, ∃ t : Term, (t.wellSorted thy.sig ∧ t.sort ≼ v.sort) ∧ EqE thy.equations thy.sig (σ v) t ∧ (v.sort = .pub ∨ (msEval n (σ v)).flag = false → msFree n t) := by
    intro v
    by_cases h : v.sort = .msg ∧ (msEval n (σ v)).flag = false
    · obtain ⟨vs,fl⟩ := h
      have w := (hσ.2 v).1
      have s : (σ v).sort ≼ .msg := vs ▸ (hσ.2 v).2
      obtain ⟨a,ha,hfa⟩ := msGood_rep n _ (msEval_good n _) fl
      have he : msClass (⟨σ v,w,s⟩ : MsMsg) = msClass a := (msEval_cls n _ (hσ.1 v) w s).symm.trans ha.symm
      exact ⟨a.1,⟨a.2.1,vs.symm ▸ a.2.2⟩,Quotient.exact he,fun _ => hfa⟩
    · refine ⟨σ v,hσ.2 v,.refl _,?_⟩
      rintro (hp|hf)
      · obtain ⟨a,ha⟩ := (msPubFreshVal σ hσ).1 v hp
        simp [ha,msFree,Term.subTerms]
      · have hv : v.sort ≠ .msg := fun he => h ⟨he,hf⟩
        have hg := hσ.1 v
        have hs := (hσ.2 v).2
        cases ht : σ v with
        | var u => simp [ht] at hg
        | app f xs =>
          cases hz : v.sort <;> simp [hz,ht,TSort.subsort] at hv hs
        | const c =>
          rw [ht] at hf
          change (c == .fresh n) = false at hf
          cases c <;> simp [msFree,Term.subTerms] at hf ⊢
          exact Ne.symm hf
  choose τ hτ hEq hfree using point
  exact ⟨τ,hτ,hEq,hfree⟩

theorem msPrem_flag : ∀ n (r ρ' : Rule) (σ : Subst), (r.subst σ).EqE thy.equations thy.sig ρ' → (∀ p ∈ ρ'.prems, Term.const (.fresh n) ∉ p.subTerms) → ∀ p ∈ r.prems, ∀ t ∈ p.args, (msEval n (t.subst σ)).flag = false := by
  intro n r ρ' σ he hfree p hp t ht
  have hin : p.subst σ ∈ (r.subst σ).prems := Multiset.mem_map.2 ⟨p,hp,rfl⟩
  obtain ⟨q,hq,hpq⟩ := he.2.1.mem hin
  obtain ⟨u,hu,htu⟩ := msRelArgs hpq.2 _ (List.mem_map_of_mem ht)
  have hev : msEval n (t.subst σ) = msEval n u := Model.eval_sound (msModel_sat n) msZero htu
  rw [hev]
  exact msEval_free n u ((msFact_free n q).1 (hfree q hq) u hu)

theorem msMapRel : ∀ (m : Multiset Fact) (f g : Fact → Fact), (∀ a ∈ m, Fact.EqE thy.equations thy.sig (f a) (g a)) → FactMultiset.EqE thy.equations thy.sig (m.map f) (m.map g) := by
  intro m f g
  induction m using Multiset.induction_on with
  | empty => intro _; exact FactMultiset.EqE.refl _ _ _
  | cons a m ih =>
    intro h
    simp only [Multiset.map_cons]
    exact Multiset.Rel.cons (h a (by simp)) (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))

theorem msFreeConcs : ∀ n (r : Rule) (τ : Subst), (∀ f ∈ r.prems + r.acts + r.concs, ∀ t ∈ f.subTerms, !t.isFreshName) → msCover r → (∀ v, msCovered r v → msFree n (τ v)) → ∀ g ∈ (r.subst τ).concs, Term.const (.fresh n) ∉ g.subTerms := by
  intro n r τ h1 hc hcover g hg
  obtain ⟨f,hf,rfl⟩ := Multiset.mem_map.1 hg
  apply (msFact_free n _).2
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.1 ht
  apply msFree_subst
  · apply (msFact_free n f).1 _ a ha
    intro hd
    have hh := h1 f (Multiset.mem_add.2 (Or.inr hf)) _ hd
    exact Bool.noConfusion hh
  · intro v hv
    exact hcover v (hc f hf v (List.mem_flatMap.2 ⟨a,ha,hv⟩))

theorem msConcs_congr : ∀ (r : Rule) (σ τ : Subst), msConcSorted r → σ.wellSorted thy.sig → τ.wellSorted thy.sig → (∀ v, EqE thy.equations thy.sig (σ v) (τ v)) → (r.subst σ).concs.EqE thy.equations thy.sig (r.subst τ).concs := by
  intro r σ τ hs hσ hτ he
  simp only [Rule.subst_concs]
  apply msMapRel
  intro f hf
  refine ⟨rfl,?_⟩
  exact EqE.subst_congList σ τ he f.args (fun a ha => msSorted_subst σ hσ a (hs f hf a ha)) (fun a ha => msSorted_subst τ hτ a (hs f hf a ha))

theorem msProtocol_properties : ∀ r ∈ thy.protocol, msCover r ∧ msConcSorted r ∧ (∀ t, frFact t ∉ r.concs) ∧ (∀ f ∈ r.prems + r.acts + r.concs, ∀ t ∈ f.subTerms, !t.isFreshName) := by
  intro r hr
  rcases (Set.mem_union _ _ _).1 hr with h|h
  · exact ⟨msProtocol_cover _ h,msProtocol_sorted _ h,msProtocol_ms2 _ h,msProtocol_ms1 _ h⟩
  · exact msMD_properties _ h

def onePair (a b : Term) : Term := .app ⟨"pair",2⟩ [a,b]
def onePk (a : Term) : Term := .app ⟨"pk",1⟩ [a]
def oneAgg (a : Term) : Term := .app ⟨"agg",1⟩ [a]
def oneSign (a b : Term) : Term := .app ⟨"sign",2⟩ [a,b]
def oneTrue : Term := .app ⟨"true",0⟩ []
def oneSk : Term := .const (.fresh "oneKey")
def oneM : Term := .const (.fresh "oneMeasurement")
def oneI : Term := .const (.fresh "oneIndex")
def oneA : Term := .const (.pub "oneSensor")
def oneS : Term := oneSign oneM oneSk
def oneSig : Term := oneAgg (onePair oneS oneI)
def oneNames : Term := onePair oneM (onePair oneA oneI)
def oneKeys : Term := onePair oneM (onePair (onePk oneSk) oneI)
def oneF (name : String) (xs : List Term) (p : Bool := false) : Fact := ⟨⟨name,p,xs.length⟩,xs⟩
def oneReg : List Fact := [oneF "RegisterHonestKey" [onePk oneSk], oneF "Register" [oneA,oneSk]]
def oneSensor : List Fact := [oneF "Sign" [oneA,oneM,oneSk], oneF "Running_weakAgreement" [oneA,.const (.pub "oneValley")], oneF "Running_aliveness" [oneA], oneF "Running_aliveness_message" [oneA,oneM], oneF "Signed" [oneA,oneM]]
def oneGlacier : List Fact := [oneF "GlacierFirst" [],oneF "GlacierReceives" [oneS],oneF "GlacierRightMessage" [oneS,oneM],oneF "GlacierRightName" [oneS,oneA]]
def oneVerify : List Fact := [oneF "VerifyAgg" [oneSig,oneKeys,oneTrue],oneF "Done" [oneSig,oneKeys],oneF "LimitAgg" [oneSig],oneF "LimitMessagesAndKeys" [oneKeys]]
def oneWire1 : Term := onePair oneM (onePair oneA oneS)
def oneWire2 : Term := onePair oneSig oneNames
def oneTrace : List (List Fact) := [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[],[],[kFact oneWire2],[],[],oneVerify]

inductive OneTree where
  | leaf : MsQ → Nat → OneTree
  | pair : OneTree → OneTree → OneTree
  | pk : OneTree → OneTree
  | agg : OneTree → OneTree

noncomputable def OneTree.cls : OneTree → MsQ
  | .leaf q _ => q
  | .pair a b => msOp ⟨"pair",2⟩ [a.cls,b.cls]
  | .pk a => msOp ⟨"pk",1⟩ [a.cls]
  | .agg a => msOp ⟨"agg",1⟩ [a.cls]

noncomputable def oneFn (f : FunctionSymbol) (xs : List OneTree) : OneTree :=
  let q := msOp f (xs.map OneTree.cls)
  match f.name, xs with
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] => a
  | "snd", [.pair _ b] => b
  | "pk", [a] => .pk a
  | "agg", [a] => .agg a
  | "union", _ => .leaf q 1
  | "true", _ => .leaf q 2
  | "false", _ => .leaf q 3
  | "verify", _ => .leaf q 2
  | _, _ => .leaf q 0

noncomputable def oneModel : Model := ⟨OneTree, fun c => .leaf (msConst c) 0, oneFn⟩
noncomputable def oneEval (t : Term) : OneTree := oneModel.eval (fun _ => .leaf (msClass msBase) 0) t

theorem oneRun : ∃ S ns, Run thy.equations thy.sig thy.protocol S oneTrace ns := by
  let ltk := oneF "Ltk" [oneA,oneSk] true
  let pk := oneF "Pk" [oneA,onePk oneSk] true
  let out := fun t => oneF "Out" [t]
  let inn := fun t => oneF "In" [t]
  let gl := oneF "Glacier" [onePair oneS oneI,oneNames]
  let vl := oneF "ValleyReceivedAggregation" [oneSig,oneNames]
  let kl := oneF "ValleyKeysLookedUp" [oneKeys,oneSig]
  let vd := oneF "AggIsVerified" [oneSig,oneKeys,.const (.pub "Hurrrah")]
  have r0 : Run thy.equations thy.sig thy.protocol [] [] [] := .nil
  have r1 : Run thy.equations thy.sig thy.protocol [frFact oneSk] [[]] [oneSk] :=
    Run.freshValue "oneKey" r0 (by simp)
  have r2 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk)] [[],oneReg] [oneSk] := by
    apply Run.step_exact rule_Register_pk (Subst.ofList [(⟨"ltkA",.fresh⟩,oneSk),(⟨"A",.pub⟩,oneA)]) [] r1
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,oneA]) | rfl | decide
  have r3 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),frFact oneM] [[],oneReg,[]] [oneM,oneSk] :=
    Run.freshValue "oneMeasurement" r2 (by decide)
  have r4 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),out oneWire1] [[],oneReg,[],oneSensor] [oneM,oneSk] := by
    apply Run.step_exact rule_Sensor_send (Subst.ofList [(⟨"Sensor",.pub⟩,oneA),(⟨"sk",.fresh⟩,oneSk),(⟨"measurement",.fresh⟩,oneM),(⟨"Valley",.pub⟩,.const (.pub "oneValley"))]) [ltk,pk,out (onePk oneSk)] r3
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,oneM,oneA]) | rfl | decide
  have r5 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),kFact oneWire1] [[],oneReg,[],oneSensor,[]] [oneM,oneSk] := by
    apply Run.step_exact MD.out (Subst.ofList [(⟨"x.0",.msg⟩,oneWire1)]) [ltk,pk,out (onePk oneSk)] r4
    all_goals first | exact Theory.md_mem_allRules (MD.out_mem _) | exact Subst.valuation_ofList _ (by simp [oneWire1,onePair,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
  have r6 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),kFact oneWire1,inn oneWire1] [[],oneReg,[],oneSensor,[],[kFact oneWire1]] [oneM,oneSk] := by
    apply Run.step_exact MD.inn (Subst.ofList [(⟨"x.0",.msg⟩,oneWire1)]) [ltk,pk,out (onePk oneSk),kFact oneWire1] r5
    all_goals first | exact Theory.md_mem_allRules (MD.inn_mem _) | exact Subst.valuation_ofList _ (by simp [oneWire1,onePair,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
  have r7 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),kFact oneWire1,inn oneWire1,frFact oneI] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[]] [oneI,oneM,oneSk] :=
    Run.freshValue "oneIndex" r6 (by decide)
  have r8 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),kFact oneWire1,gl,out oneI] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier] [oneI,oneM,oneSk] := by
    apply Run.step_exact rule_Glacier_receives_first (Subst.ofList [(⟨"m1",.msg⟩,oneM),(⟨"Sensor_1",.pub⟩,oneA),(⟨"s1",.msg⟩,oneS),(⟨"index_1",.fresh⟩,oneI)]) [ltk,pk,out (onePk oneSk),kFact oneWire1] r7
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
  have r9 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,out oneWire2] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[]] [oneI,oneM,oneSk] := by
    apply Run.step_exact rule_Glacier_sends (Subst.ofList [(⟨"signatures",.msg⟩,onePair oneS oneI),(⟨"messagesAndNames",.msg⟩,oneNames)]) [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI] r8
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneNames,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
  have rw2 : (Subst.ofList [(⟨"x.0",.msg⟩,oneWire2)]).valuation thy.sig :=
    Subst.valuation_ofList _ (by simp [oneWire2,oneSig,oneAgg,oneNames,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted])
  have r10 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact oneWire2] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[],[]] [oneI,oneM,oneSk] := by
    apply Run.step_exact MD.out _ [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI] r9 (Theory.md_mem_allRules (MD.out_mem _)) rw2
    all_goals first | rfl | decide
  have r11 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact oneWire2,inn oneWire2] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[],[],[kFact oneWire2]] [oneI,oneM,oneSk] := by
    apply Run.step_exact MD.inn _ [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact oneWire2] r10 (Theory.md_mem_allRules (MD.inn_mem _)) rw2
    all_goals first | rfl | decide
  have r12 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact oneWire2,vl] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[],[],[kFact oneWire2],[]] [oneI,oneM,oneSk] := by
    apply Run.step_exact rule_Valley_Receives_aggregation (Subst.ofList [(⟨"aggregation",.msg⟩,oneSig),(⟨"messagesAndNames",.msg⟩,oneNames)]) [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact oneWire2] r11
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSig,oneAgg,oneNames,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
  have r13 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact oneWire2,kl] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[],[],[kFact oneWire2],[],[]] [oneI,oneM,oneSk] := by
    apply Run.step_exact rule_Valley_LookupKey_singel (Subst.ofList [(⟨"aggregation",.msg⟩,oneSig),(⟨"Sensor_1",.pub⟩,oneA),(⟨"m1",.msg⟩,oneM),(⟨"index_1",.msg⟩,oneI),(⟨"pk1",.msg⟩,onePk oneSk)]) [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact oneWire2] r12
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSig,oneAgg,onePk,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
  have r14 : Run thy.equations thy.sig thy.protocol [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact oneWire2,vd] oneTrace [oneI,oneM,oneSk] := by
    apply Run.step_exact rule_Valley_verifies (Subst.ofList [(⟨"aggregation",.msg⟩,oneSig),(⟨"messagesAndKeys",.msg⟩,oneKeys)]) [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact oneWire2] r13
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSig,oneKeys,oneAgg,onePk,onePair,oneI,oneS,oneSign,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
  exact ⟨_,_,r14⟩

theorem oneFn_cls : ∀ (f : FunctionSymbol) (xs : List OneTree), f ∈ thy.sig.symbols → (oneFn f xs).cls = msOp f (xs.map OneTree.cls) := by
  intro f xs hf
  obtain ⟨hfst,hsnd,_,_,_⟩ := msOp_equations
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold oneFn <;> split <;> first | rfl | simp_all [OneTree.cls]

theorem oneModel_sat : oneModel.Satisfies thy.equations := by
  intro e he ρ
  change Var → OneTree at ρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  obtain ⟨_,_,hv,hc,ha⟩ := msOp_equations
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    simp [oneModel,Model.eval,Model.evalList,oneFn,OneTree.cls] <;> first | rfl | exact hv _ _ | exact hc _ _ | exact ha _ _ _

theorem oneEval_cls : ∀ (t : Term) (h : t.isGround) (w : t.wellSorted thy.sig) (s : t.sort ≼ .msg), (oneEval t).cls = msClass ⟨t,w,s⟩ := by
  intro t
  refine Term.rec (motive_1 := fun t => ∀ (h : t.isGround) (w : t.wellSorted thy.sig) (s : t.sort ≼ .msg), (oneEval t).cls = msClass ⟨t,w,s⟩) (motive_2 := fun ts => ∀ (xs : List MsMsg), xs.map Subtype.val = ts → (∀ t ∈ ts, t.isGround) → ts.map (fun t => (oneEval t).cls) = xs.map msClass) ?_ ?_ ?_ ?_ ?_ t
  · intro c h w s
    change msConst c = _
    simp only [msConst, dif_pos s]
  · intro v h; simp at h
  · intro f ts ih g w s
    have wf := (Term.wellSorted_app f ts thy.sig).1 w
    have hex : ∃ xs : List MsMsg, xs.map Subtype.val = ts := by
      refine ⟨ts.attach.map (fun u => ⟨u.1,(wf.2.2 _ u.2).2,(wf.2.2 _ u.2).1⟩),?_⟩
      simp [List.map_map,Function.comp_def]
    obtain ⟨xs,hxs⟩ := hex
    have harg : ∀ t ∈ ts, t.isGround := by simpa using g
    have hh : f ∈ thy.sig.symbols ∧ f.arity = xs.length := ⟨wf.1, by rw [← hxs,List.length_map] at wf; exact wf.2.1⟩
    have ev : oneEval (.app f ts) = oneFn f (ts.map oneEval) := Model.eval_app _ _ _ _
    rw [ev,oneFn_cls f _ wf.1,List.map_map,show (OneTree.cls ∘ oneEval) = (fun t => (oneEval t).cls) from rfl, ih xs hxs harg, msOp_lift]
    apply congrArg msClass
    apply Subtype.ext
    simp only [msApp,dif_pos hh,hxs]
  · intro xs hx _
    cases xs <;> simp_all
  · intro a as iha ihas xs hx hg
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      simp only [List.map_cons,List.cons.injEq] at hx
      obtain ⟨rfl,he⟩ := hx
      rw [List.map_cons,List.map_cons,ihas xs he (fun t ht => hg t (List.mem_cons_of_mem _ ht))]
      congr 1
      exact iha (hg _ (by simp)) x.2.1 x.2.2

theorem oneEq_eval : ∀ {t u : Term}, EqE thy.equations thy.sig t u → oneEval t = oneEval u := by
  intro t u h
  exact Model.eval_sound oneModel_sat _ h

theorem oneVerify_event : ∀ (a b c : Term) (i : String) (θ : Valuation thy.sig), (Formula.act (oneF "VerifyAgg" [a,b,c]) i).sat thy.equations thy.sig (Trace.ofLists oneTrace) θ ↔ θ.1 ⟨i,.temp⟩ = tp 14 ∧ EqE thy.equations thy.sig (a.subst θ.1) oneSig ∧ EqE thy.equations thy.sig (b.subst θ.1) oneKeys ∧ EqE thy.equations thy.sig (c.subst θ.1) oneTrue := by
  intro a b c i θ
  rw [Formula.sat_act]
  have ht14 : tp ((13 : Nat) + 1) = tp 14 := by simp; grind
  constructor
  · rintro ⟨k,ht,acts,hget,g,hg,he⟩
    have hk : k < 14 := (List.getElem?_eq_some_iff.1 hget).1
    have hkk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 := by omega
    rcases hkk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [oneTrace] at hget <;> subst acts <;>
      simp [oneReg,oneSensor,oneGlacier,oneVerify] at hg <;>
      rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp [Fact.EqE,oneF,kFact] at he
    exact ⟨ht.trans ht14,he⟩
  · rintro ⟨ht,ha,hb,hc⟩
    refine ⟨13,ht.trans ht14.symm,oneVerify,rfl,oneF "VerifyAgg" [oneSig,oneKeys,oneTrue],by simp [oneVerify],?_⟩
    simpa [Fact.EqE,oneF] using And.intro ha (And.intro hb hc)

theorem oneDone : Formula.holds thy.equations thy.sig (Trace.ofLists oneTrace) lemma_executable_oneSignature := by
  intro θ
  unfold lemma_executable_oneSignature
  refine ⟨⟨oneS, ⟨rfl,rfl⟩, by simp [oneS,oneSign,oneM,oneSk,thy,Term.wellSorted]⟩, ?_⟩
  refine ⟨⟨oneI, ⟨rfl,rfl⟩, by simp [oneI]⟩, ?_⟩
  refine ⟨⟨oneM, ⟨rfl,rfl⟩, by simp [oneM]⟩, ?_⟩
  refine ⟨⟨onePk oneSk, ⟨rfl,rfl⟩, by simp [onePk,oneSk,thy,Term.wellSorted]⟩, ?_⟩
  refine ⟨⟨tp 14, ⟨14,rfl⟩, by simp [tp]⟩, ?_, ?_⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨13,show tp 14 = tp ((13 : Nat) + 1) by simp; grind,oneVerify,rfl,oneF "Done" [oneSig,oneKeys],by simp [oneVerify], Fact.EqE.refl _ _ _⟩
  · refine ⟨⟨tp 2, ⟨2,rfl⟩, by simp [tp]⟩, ?_⟩
    apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨1,show tp 2 = tp ((1 : Nat) + 1) by simp; grind,oneReg,rfl,oneF "RegisterHonestKey" [onePk oneSk],by simp [oneReg], Fact.EqE.refl _ _ _⟩

theorem oneEq_of_eval : ∀ {t u : Term}, t.isGround → t.wellSorted thy.sig → t.sort ≼ .msg → u.isGround → u.wellSorted thy.sig → u.sort ≼ .msg → oneEval t = oneEval u → EqE thy.equations thy.sig t u := by
  intro t u tg tw ts ug uw us h
  have h' := congrArg OneTree.cls h
  rw [oneEval_cls t tg tw ts,oneEval_cls u ug uw us] at h'
  exact Quotient.exact h'

theorem oneEval_app : ∀ (f : FunctionSymbol) (ts : List Term), oneEval (.app f ts) = oneFn f (ts.map oneEval) := by
  intro f ts
  exact Model.eval_app _ _ _ _

theorem oneRestriction_consistency : restriction_Consistency.holds thy.equations thy.sig (Trace.ofLists oneTrace) := by
  intro θ a b c d i j h
  rcases h with ⟨h1,h2⟩
  exact ((oneVerify_event _ _ _ _ _).1 h1).2.2.2.trans (((oneVerify_event _ _ _ _ _).1 h2).2.2.2.symm)

def oneDS : Dom thy.sig .msg := ⟨oneS, ⟨rfl,rfl⟩, by simp [oneS,oneSign,oneM,oneSk,thy,Term.wellSorted]⟩
def oneDM : Dom thy.sig .msg := ⟨oneM, ⟨rfl,rfl⟩, by simp [oneM]⟩
def oneDI : Dom thy.sig .msg := ⟨oneI, ⟨rfl,rfl⟩, by simp [oneI]⟩
def oneDK : Dom thy.sig .msg := ⟨oneSk, ⟨rfl,rfl⟩, by simp [oneSk]⟩

theorem oneEq_dom : ∀ (a b : Dom thy.sig .msg), oneEval a.1 = oneEval b.1 → EqE thy.equations thy.sig a.1 b.1 := by
  intro a b h
  exact oneEq_of_eval a.2.1.2 a.2.2 a.2.1.1 b.2.1.2 b.2.2 b.2.1.1 h

theorem oneRestriction_vacuous : ∀ ρ, ρ = restriction_Verification_Correctness_morePrecise ∨ ρ = restriction_Verification_Secure ∨ ρ = restriction_OneSignaturePerMessageKeyPair ∨ ρ = restriction_OneMessageKeyPairPerSignature ∨ ρ = restriction_NumbersSignatureUnique ∨ ρ = restriction_NumbersMessageUnique ∨ ρ = restriction_NumbersSignatureUnique_TwoSignatures ∨ ρ = restriction_NumbersMessageUnique_TwoSignatures → ρ.holds thy.equations thy.sig (Trace.ofLists oneTrace) := by
  intro ρ hρ θ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro a b i h
    have e := oneEq_eval ((oneVerify_event _ _ _ _ _).1 h).2.2.2
    change OneTree.leaf _ 3 = OneTree.leaf _ 2 at e
    simp only [OneTree.leaf.injEq] at e
    exact False.elim ((by decide : (3 : Nat) ≠ 2) e.2)
  · intro si ta mi sk nr tm i h
    have e := oneEq_eval ((oneVerify_event _ _ _ _ _).1 h).2.1
    change OneTree.agg (.leaf _ 1) = OneTree.agg (.pair _ _) at e
    simp only [OneTree.agg.injEq, reduceCtorEq] at e
  · intro a mi sk nr tm i h
    have e := oneEq_eval ((oneVerify_event _ _ _ _ _).1 h).2.2.1
    change OneTree.leaf _ 1 = OneTree.pair _ _ at e
    cases e
  · intro si ta nr b i h
    have e := oneEq_eval ((oneVerify_event _ _ _ _ _).1 h).2.1
    change OneTree.agg (.leaf _ 1) = OneTree.agg (.pair _ _) at e
    simp only [OneTree.agg.injEq, reduceCtorEq] at e
  · rintro ⟨si,sj,nr,ta,b,i,h⟩
    have e := oneEq_eval ((oneVerify_event _ _ _ _ _).1 h).2.1
    change OneTree.agg (.leaf _ 1) = OneTree.agg (.pair _ _) at e
    simp only [OneTree.agg.injEq, reduceCtorEq] at e
  · rintro ⟨a,mi,pki,nr,mj,pkj,tm,i,h⟩
    have e := oneEq_eval ((oneVerify_event _ _ _ _ _).1 h).2.2.1
    change OneTree.leaf _ 1 = OneTree.pair _ _ at e
    cases e
  · rintro ⟨si,sj,nr,b,i,h⟩
    have e := oneEq_eval ((oneVerify_event _ _ _ _ _).1 h).2.1
    change OneTree.agg (.leaf _ 1) = OneTree.agg (.pair _ _) at e
    simp only [OneTree.agg.injEq, reduceCtorEq] at e
  · rintro ⟨a,mi,pki,nr,mj,pkj,i,h⟩
    have e := oneEq_eval ((oneVerify_event _ _ _ _ _).1 h).2.2.1
    change OneTree.leaf _ 1 = OneTree.pair _ _ at e
    cases e

def oneDPair (a b : Dom thy.sig .msg) : Dom thy.sig .msg := ⟨onePair a.1 b.1, ⟨rfl, by simp [onePair,a.2.1.2,b.2.1.2]⟩, by
  apply (Term.wellSorted_app _ _ _).2
  refine ⟨by simp [thy],rfl,?_⟩
  simp [a.2.1.1,b.2.1.1,a.2.2,b.2.2]⟩
def oneDPk (a : Dom thy.sig .msg) : Dom thy.sig .msg := ⟨onePk a.1, ⟨rfl, by simp [onePk,a.2.1.2]⟩, by
  apply (Term.wellSorted_app _ _ _).2
  refine ⟨by simp [thy],rfl,?_⟩
  simp [a.2.1.1,a.2.2]⟩
def oneDAgg (a : Dom thy.sig .msg) : Dom thy.sig .msg := ⟨oneAgg a.1, ⟨rfl, by simp [oneAgg,a.2.1.2]⟩, by
  apply (Term.wellSorted_app _ _ _).2
  refine ⟨by simp [thy],rfl,?_⟩
  simp [a.2.1.1,a.2.2]⟩
def oneDSign (a b : Dom thy.sig .msg) : Dom thy.sig .msg := ⟨oneSign a.1 b.1, ⟨rfl, by simp [oneSign,a.2.1.2,b.2.1.2]⟩, by
  apply (Term.wellSorted_app _ _ _).2
  refine ⟨by simp [thy],rfl,?_⟩
  simp [a.2.1.1,b.2.1.1,a.2.2,b.2.2]⟩

theorem oneRestriction_secure : restriction_Verification_Secure_OneSignature.holds thy.equations thy.sig (Trace.ofLists oneTrace) := by
  intro θ si mi sk nr i h
  obtain ⟨ht,ha,hb,hc⟩ := (oneVerify_event _ _ _ _ _).1 h
  have ea := oneEq_eval ha
  have eb := oneEq_eval hb
  change OneTree.agg (.pair (oneEval si.1) (oneEval nr.1)) = OneTree.agg (.pair (oneEval oneS) (oneEval oneI)) at ea
  change OneTree.pair (oneEval mi.1) (.pair (.pk (oneEval sk.1)) (oneEval nr.1)) = OneTree.pair (oneEval oneM) (.pair (.pk (oneEval oneSk)) (oneEval oneI)) at eb
  simp only [OneTree.agg.injEq, OneTree.pair.injEq, OneTree.pk.injEq] at ea eb
  right
  change EqE thy.equations thy.sig (oneSign mi.1 sk.1) si.1
  refine (oneEq_dom (oneDSign mi sk) oneDS ?_).trans (oneEq_dom si oneDS ea.1).symm
  change oneEval (oneSign mi.1 sk.1) = oneEval (oneSign oneM oneSk)
  simp only [oneSign, oneEval_app, List.map_cons, List.map_nil, eb.1, eb.2.1]

theorem oneRestriction_message : restriction_OneMessageKeyPairPerSignature_OneSignature.holds thy.equations thy.sig (Trace.ofLists oneTrace) := by
  intro θ si nr b i h
  obtain ⟨ht,ha,hb,hc⟩ := (oneVerify_event _ _ _ _ _).1 h
  have ea := oneEq_eval ha
  change OneTree.agg (.pair (oneEval si.1) (oneEval nr.1)) = OneTree.agg (.pair (oneEval oneS) (oneEval oneI)) at ea
  simp only [OneTree.agg.injEq, OneTree.pair.injEq] at ea
  refine ⟨oneDM, oneDK, ?_⟩
  change EqE thy.equations thy.sig b.1 (onePair oneM (onePair (onePk oneSk) nr.1))
  refine hb.trans (oneEq_dom (oneDPair oneDM (oneDPair (oneDPk oneDK) nr)) (oneDPair oneDM (oneDPair (oneDPk oneDK) oneDI)) ?_).symm
  change OneTree.pair (oneEval oneM) (.pair (.pk (oneEval oneSk)) (oneEval nr.1)) = OneTree.pair (oneEval oneM) (.pair (.pk (oneEval oneSk)) (oneEval oneI))
  rw [ea.2]

theorem oneRestriction_signature : restriction_OneSignaturePerMessageKeyPair_OneSignature.holds thy.equations thy.sig (Trace.ofLists oneTrace) := by
  intro θ a mi sk nr i h
  obtain ⟨ht,ha,hb,hc⟩ := (oneVerify_event _ _ _ _ _).1 h
  have eb := oneEq_eval hb
  change OneTree.pair (oneEval mi.1) (.pair (.pk (oneEval sk.1)) (oneEval nr.1)) = OneTree.pair (oneEval oneM) (.pair (.pk (oneEval oneSk)) (oneEval oneI)) at eb
  simp only [OneTree.pair.injEq, OneTree.pk.injEq] at eb
  refine ⟨oneDS, (oneVerify_event _ _ _ _ _).2 ⟨ht, ?_, hb, hc⟩⟩
  apply oneEq_dom (oneDAgg (oneDPair oneDS nr)) (oneDAgg (oneDPair oneDS oneDI))
  change OneTree.agg (.pair (oneEval oneS) (oneEval nr.1)) = OneTree.agg (.pair (oneEval oneS) (oneEval oneI))
  rw [eb.2.2]

def twoUnion (a b : Term) : Term := .app ⟨"union",2⟩ [a,b]
def twoI : Term := .const (.fresh "twoIndex")
def twoPart (i : Term) : Term := onePair oneS i
def twoName (i : Term) : Term := onePair oneM (onePair oneA i)
def twoKey (i : Term) : Term := onePair oneM (onePair (onePk oneSk) i)
def twoParts : Term := twoUnion (twoPart twoI) (twoPart oneI)
def twoNames : Term := twoUnion (twoName twoI) (twoName oneI)
def twoKeys : Term := twoUnion (twoKey twoI) (twoKey oneI)
def twoSig : Term := oneAgg twoParts
def twoWire : Term := onePair twoSig twoNames
def twoGlacier : List Fact := [oneF "GlacierReceives" [oneS],oneF "GlacierRightMessage" [oneS,oneM],oneF "GlacierRightName" [oneS,oneA]]
def twoVerify : List Fact := [oneF "VerifyAgg" [twoSig,twoKeys,oneTrue],oneF "Done" [twoSig,twoKeys],oneF "LimitAgg" [twoSig],oneF "LimitMessagesAndKeys" [twoKeys]]
def twoTrace : List (List Fact) := [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[kFact oneWire1],[],twoGlacier,[],[],[kFact twoWire],[],[],[],twoVerify]

inductive TwoTree where
  | atom : Const → TwoTree
  | leaf : MsQ → Nat → TwoTree
  | pair : TwoTree → TwoTree → TwoTree
  | pk : TwoTree → TwoTree
  | agg : TwoTree → TwoTree
  | bag : MsQ → TwoTree → TwoTree → List TwoTree → TwoTree

noncomputable def TwoTree.cls : TwoTree → MsQ
  | .atom c => msConst c
  | .leaf q _ => q
  | .pair a b => msOp ⟨"pair",2⟩ [a.cls,b.cls]
  | .pk a => msOp ⟨"pk",1⟩ [a.cls]
  | .agg a => msOp ⟨"agg",1⟩ [a.cls]
  | .bag q _ _ _ => q

def TwoTree.items : TwoTree → Multiset TwoTree
  | .bag _ a b xs => ↑(a :: b :: xs)
  | t => {t}

noncomputable def twoBag (q : MsQ) (m : Multiset TwoTree) : TwoTree :=
  match Quot.out m with
  | a :: b :: xs => .bag q a b xs
  | _ => .leaf q 0

noncomputable def twoFn (f : FunctionSymbol) (xs : List TwoTree) : TwoTree :=
  let q := msOp f (xs.map TwoTree.cls)
  match f.name, xs with
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] => a
  | "snd", [.pair _ b] => b
  | "pk", [a] => .pk a
  | "agg", [a] => .agg a
  | "union", [a,b] => twoBag q (a.items + b.items)
  | "true", _ => .leaf q 2
  | "false", _ => .leaf q 3
  | "verify", _ => .leaf q 2
  | _, _ => .leaf q 0

noncomputable def twoModel : Model := ⟨TwoTree, TwoTree.atom, twoFn⟩
noncomputable def twoEval (t : Term) : TwoTree := twoModel.eval (fun _ => .leaf (msClass msBase) 0) t

def twoDUnion (a b : Dom thy.sig .msg) : Dom thy.sig .msg := ⟨twoUnion a.1 b.1, ⟨rfl, by simp [twoUnion,a.2.1.2,b.2.1.2]⟩, by
  apply (Term.wellSorted_app _ _ _).2
  refine ⟨by simp [thy],rfl,?_⟩
  simp [a.2.1.1,b.2.1.1,a.2.2,b.2.2]⟩
def twoDI (b : Bool) : Dom thy.sig .msg := if b then ⟨twoI, ⟨rfl,rfl⟩, by simp [twoI]⟩ else oneDI
def twoDPart (b : Bool) := oneDPair oneDS (twoDI b)
def twoDKey (b : Bool) := oneDPair oneDM (oneDPair (oneDPk oneDK) (twoDI b))
def twoDSig := oneDAgg (twoDUnion (twoDPart true) (twoDPart false))
def twoDKeys := twoDUnion (twoDKey true) (twoDKey false)

theorem twoItems_pos : ∀ a : TwoTree, 0 < a.items.card := by
    intro a
    cases a <;> simp [TwoTree.items]

theorem twoFn_cls : ∀ (f : FunctionSymbol) (xs : List TwoTree), f ∈ thy.sig.symbols → (twoFn f xs).cls = msOp f (xs.map TwoTree.cls) := by
    intro f xs hf
    obtain ⟨hfst,hsnd,_,_,_⟩ := msOp_equations
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      unfold twoFn <;> split <;> first | rfl | (unfold twoBag; split <;> rfl) | simp_all [TwoTree.cls]

theorem twoBag_items : ∀ (q : MsQ) (m : Multiset TwoTree), 2 ≤ m.card → (twoBag q m).items = m := by
    intro q m hm
    have h : (↑(Quot.out m) : Multiset TwoTree) = m := Quot.out_eq m
    unfold twoBag
    split
    · rename_i a b xs he
      simpa only [TwoTree.items,he] using h
    · rename_i hn
      have hlen : 2 ≤ (Quot.out m).length := by rw [← h] at hm; exact hm
      cases he : Quot.out m with
      | nil => simp [he] at hlen
      | cons a l =>
        cases l with
        | nil => simp [he] at hlen
        | cons b xs => exact (hn a b xs he).elim

theorem twoEval_cls : ∀ (t : Term) (h : t.isGround) (w : t.wellSorted thy.sig) (s : t.sort ≼ .msg), (twoEval t).cls = msClass ⟨t,w,s⟩ := by
    intro t
    refine Term.rec (motive_1 := fun t => ∀ (h : t.isGround) (w : t.wellSorted thy.sig) (s : t.sort ≼ .msg), (twoEval t).cls = msClass ⟨t,w,s⟩) (motive_2 := fun ts => ∀ (xs : List MsMsg), xs.map Subtype.val = ts → (∀ t ∈ ts, t.isGround) → ts.map (fun t => (twoEval t).cls) = xs.map msClass) ?_ ?_ ?_ ?_ ?_ t
    · intro c h w s
      change msConst c = _
      simp only [msConst, dif_pos s]
    · intro v h; simp at h
    · intro f ts ih g w s
      have wf := (Term.wellSorted_app f ts thy.sig).1 w
      have hex : ∃ xs : List MsMsg, xs.map Subtype.val = ts := by
        refine ⟨ts.attach.map (fun u => ⟨u.1,(wf.2.2 _ u.2).2,(wf.2.2 _ u.2).1⟩),?_⟩
        simp [List.map_map,Function.comp_def]
      obtain ⟨xs,hxs⟩ := hex
      have harg : ∀ t ∈ ts, t.isGround := by simpa using g
      have hh : f ∈ thy.sig.symbols ∧ f.arity = xs.length := ⟨wf.1, by rw [← hxs,List.length_map] at wf; exact wf.2.1⟩
      have ev : twoEval (.app f ts) = twoFn f (ts.map twoEval) := Model.eval_app _ _ _ _
      rw [ev,twoFn_cls f _ wf.1,List.map_map,show (TwoTree.cls ∘ twoEval) = (fun t => (twoEval t).cls) from rfl, ih xs hxs harg, msOp_lift]
      apply congrArg msClass
      apply Subtype.ext
      simp only [msApp,dif_pos hh,hxs]
    · intro xs hx _
      cases xs <;> simp_all
    · intro a as iha ihas xs hx hg
      cases xs with
      | nil => simp at hx
      | cons x xs =>
        simp only [List.map_cons,List.cons.injEq] at hx
        obtain ⟨rfl,he⟩ := hx
        rw [List.map_cons,List.map_cons,ihas xs he (fun t ht => hg t (List.mem_cons_of_mem _ ht))]
        congr 1
        exact iha (hg _ (by simp)) x.2.1 x.2.2

theorem twoSwap : ∀ (a b : Dom thy.sig .msg), EqE thy.equations thy.sig (twoUnion a.1 b.1) (twoUnion b.1 a.1) := by
    intro a b
    let x := Var.mk "x.1" .msg
    let y := Var.mk "x.2" .msg
    let e : Equation := ⟨twoUnion (.var x) (.var y),twoUnion (.var y) (.var x)⟩
    have h := EqE.ax (E := thy.equations) (sig := thy.sig) e (Subst.ofList [(x,a.1),(y,b.1)]) (by simp [e,x,y,twoUnion,thy]) (by simp [e,x,y,twoUnion,thy,Equation.wellSorted,Term.wellSorted]) (Subst.wellSorted_ofList _ (by simp [x,y,a.2.1.1,a.2.2,b.2.1.1,b.2.2]))
    simpa [e,x,y,twoUnion] using h

theorem twoEq_dom : ∀ (a b : Dom thy.sig .msg), twoEval a.1 = twoEval b.1 → EqE thy.equations thy.sig a.1 b.1 := by
    intro a b h
    have h' := congrArg TwoTree.cls h
    rw [twoEval_cls _ a.2.1.2 a.2.2 a.2.1.1, twoEval_cls _ b.2.1.2 b.2.2 b.2.1.1] at h'
    exact Quotient.exact h'

theorem twoFn_items : ∀ a b : TwoTree, (twoFn ⟨"union",2⟩ [a,b]).items = a.items + b.items := by
    intro a b
    change (twoBag _ (a.items + b.items)).items = _
    apply twoBag_items
    rw [Multiset.card_add]
    have ha := twoItems_pos a
    have hb := twoItems_pos b
    omega

def twoDA : Dom thy.sig .msg := ⟨oneA, ⟨rfl,rfl⟩, by simp [oneA]⟩
def twoDName (b : Bool) := oneDPair oneDM (oneDPair twoDA (twoDI b))
def twoTime (q : Rat) : Dom thy.sig .temp := ⟨tp q, ⟨q,rfl⟩,by simp [tp]⟩

theorem twoVerify_event : ∀ (a b c : Term) (i : String) (θ : Valuation thy.sig), (Formula.act (oneF "VerifyAgg" [a,b,c]) i).sat thy.equations thy.sig (Trace.ofLists twoTrace) θ ↔ θ.1 ⟨i,.temp⟩ = tp 18 ∧ EqE thy.equations thy.sig (a.subst θ.1) twoSig ∧ EqE thy.equations thy.sig (b.subst θ.1) twoKeys ∧ EqE thy.equations thy.sig (c.subst θ.1) oneTrue := by
    intro a b c i θ
    rw [Formula.sat_act]
    have ht18 : tp ((17 : Nat) + 1) = tp 18 := by simp; grind
    constructor
    · rintro ⟨k,ht,acts,hget,g,hg,he⟩
      have hk : k < 18 := (List.getElem?_eq_some_iff.1 hget).1
      have hkk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
      rcases hkk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [twoTrace] at hget <;> subst acts <;>
        simp [oneReg,oneSensor,oneGlacier,twoGlacier,twoVerify] at hg <;>
        rcases hg with rfl | rfl | rfl | rfl | rfl <;>
        simp [Fact.EqE,oneF,kFact] at he
      exact ⟨ht.trans ht18,he⟩
    · rintro ⟨ht,ha,hb,hc⟩
      refine ⟨17,ht.trans ht18.symm,twoVerify,rfl,oneF "VerifyAgg" [twoSig,twoKeys,oneTrue],by simp [twoVerify],?_⟩
      simpa [Fact.EqE,oneF] using And.intro ha (And.intro hb hc)

theorem twoItems_singleton : ∀ (a b : TwoTree), a.items = {b} → a = b := by
    intro a b h
    cases a <;> simp [TwoTree.items] at h ⊢ <;> exact h

theorem twoSplitItems : ∀ (x r a b : TwoTree), ({x} : Multiset TwoTree) + r.items = {a} + {b} → (x = a ∧ r = b) ∨ (x = b ∧ r = a) := by
    intro x r a b h
    have hx : x ∈ ({a} : Multiset TwoTree) + {b} := by rw [← h]; simp
    simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact .inl ⟨rfl,twoItems_singleton _ _ (Multiset.add_right_inj.mp h)⟩
    · rw [Multiset.add_comm ({a} : Multiset TwoTree) {x}] at h
      exact .inr ⟨rfl,twoItems_singleton _ _ (Multiset.add_right_inj.mp h)⟩

theorem twoModel_sat : twoModel.Satisfies thy.equations := by
    intro e he ρ
    change Var → TwoTree at ρ
    simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
    obtain ⟨_,_,hv,hc,ha⟩ := msOp_equations
    rcases he with rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · simp [twoModel,Model.eval,Model.evalList,twoFn,TwoTree.cls]; exact hv _ _
    · let a := ρ ⟨"x.1",.msg⟩
      let b := ρ ⟨"x.2",.msg⟩
      change twoBag (msOp ⟨"union",2⟩ [a.cls,b.cls]) (a.items + b.items) = twoBag (msOp ⟨"union",2⟩ [b.cls,a.cls]) (b.items + a.items)
      rw [hc a.cls b.cls, Multiset.add_comm a.items b.items]
    · let a := ρ ⟨"x.1",.msg⟩
      let b := ρ ⟨"x.2",.msg⟩
      let c := ρ ⟨"x.3",.msg⟩
      let u := FunctionSymbol.mk "union" 2
      change twoBag (msOp u [(twoFn u [a,b]).cls,c.cls]) ((twoFn u [a,b]).items + c.items) = twoBag (msOp u [a.cls,(twoFn u [b,c]).cls]) (a.items + (twoFn u [b,c]).items)
      rw [twoFn_items,twoFn_items,twoFn_cls u _ (by simp [u,thy]),twoFn_cls u _ (by simp [u,thy])]
      simp only [List.map_cons,List.map_nil,u]
      rw [ha,Multiset.add_assoc]

theorem twoRun : ∃ S ns, Run thy.equations thy.sig thy.protocol S twoTrace ns := by
    let ltk := oneF "Ltk" [oneA,oneSk] true
    let pk := oneF "Pk" [oneA,onePk oneSk] true
    let out := fun t => oneF "Out" [t]
    let inn := fun t => oneF "In" [t]
    let gl := fun a b => oneF "Glacier" [a,b]
    let bg := [ltk,pk,out (onePk oneSk)]
    have r0 : Run thy.equations thy.sig thy.protocol [] [] [] := .nil
    have r1 : Run thy.equations thy.sig thy.protocol [frFact oneSk] [[]] [oneSk] := Run.freshValue "oneKey" r0 (by simp)
    have r2 : Run thy.equations thy.sig thy.protocol bg [[],oneReg] [oneSk] := by
      apply Run.step_exact rule_Register_pk (Subst.ofList [(⟨"ltkA",.fresh⟩,oneSk),(⟨"A",.pub⟩,oneA)]) [] r1
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,oneA]) | rfl | decide
    have r3 : Run thy.equations thy.sig thy.protocol (bg ++ [frFact oneM]) [[],oneReg,[]] [oneM,oneSk] := Run.freshValue "oneMeasurement" r2 (by decide)
    have r4 : Run thy.equations thy.sig thy.protocol (bg ++ [out oneWire1]) [[],oneReg,[],oneSensor] [oneM,oneSk] := by
      apply Run.step_exact rule_Sensor_send (Subst.ofList [(⟨"Sensor",.pub⟩,oneA),(⟨"sk",.fresh⟩,oneSk),(⟨"measurement",.fresh⟩,oneM),(⟨"Valley",.pub⟩,.const (.pub "oneValley"))]) bg r3
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,oneM,oneA]) | rfl | decide
    let σ1 := Subst.ofList [(⟨"x.0",.msg⟩,oneWire1)]
    have hσ1 : σ1.valuation thy.sig := Subst.valuation_ofList _ (by simp [oneWire1,onePair,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted])
    have r5 : Run thy.equations thy.sig thy.protocol (bg ++ [kFact oneWire1]) [[],oneReg,[],oneSensor,[]] [oneM,oneSk] := by
      apply Run.step_exact MD.out σ1 bg r4 (Theory.md_mem_allRules (MD.out_mem _)) hσ1
      all_goals first | rfl | decide
    let bg1 := bg ++ [kFact oneWire1]
    have r6 : Run thy.equations thy.sig thy.protocol (bg1 ++ [inn oneWire1]) [[],oneReg,[],oneSensor,[],[kFact oneWire1]] [oneM,oneSk] := by
      apply Run.step_exact MD.inn σ1 bg1 r5 (Theory.md_mem_allRules (MD.inn_mem _)) hσ1
      all_goals first | rfl | decide
    have r7 : Run thy.equations thy.sig thy.protocol (bg1 ++ [inn oneWire1,frFact oneI]) [[],oneReg,[],oneSensor,[],[kFact oneWire1],[]] [oneI,oneM,oneSk] := Run.freshValue "oneIndex" r6 (by decide)
    let t8 := [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier]
    let bg2 := bg1 ++ [gl (twoPart oneI) (twoName oneI),out oneI]
    have r8 : Run thy.equations thy.sig thy.protocol bg2 t8 [oneI,oneM,oneSk] := by
      apply Run.step_exact rule_Glacier_receives_first (Subst.ofList [(⟨"m1",.msg⟩,oneM),(⟨"Sensor_1",.pub⟩,oneA),(⟨"s1",.msg⟩,oneS),(⟨"index_1",.fresh⟩,oneI)]) bg1 r7
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
    have r9 : Run thy.equations thy.sig thy.protocol (bg2 ++ [inn oneWire1]) (t8 ++ [[kFact oneWire1]]) [oneI,oneM,oneSk] := by
      apply Run.step_exact MD.inn σ1 bg2 r8 (Theory.md_mem_allRules (MD.inn_mem _)) hσ1
      all_goals first | rfl | decide
    have r10 : Run thy.equations thy.sig thy.protocol (bg2 ++ [inn oneWire1,frFact twoI]) (t8 ++ [[kFact oneWire1],[]]) [twoI,oneI,oneM,oneSk] := Run.freshValue "twoIndex" r9 (by decide)
    let bg3 := bg1 ++ [out oneI]
    let t11 := t8 ++ [[kFact oneWire1],[],twoGlacier]
    have r11 : Run thy.equations thy.sig thy.protocol (bg3 ++ [gl twoParts twoNames,out twoI]) t11 [twoI,oneI,oneM,oneSk] := by
      apply Run.step_exact rule_Glacier_receives (Subst.ofList [(⟨"mi",.msg⟩,oneM),(⟨"Sensor_i",.pub⟩,oneA),(⟨"si",.msg⟩,oneS),(⟨"index_i",.fresh⟩,twoI),(⟨"signatures",.msg⟩,twoPart oneI),(⟨"messagesAndNames",.msg⟩,twoName oneI)]) bg3 r10
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [twoPart,twoName,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
    let bg4 := bg3 ++ [out twoI]
    have r12 : Run thy.equations thy.sig thy.protocol (bg4 ++ [out twoWire]) (t11 ++ [[]]) [twoI,oneI,oneM,oneSk] := by
      apply Run.step_exact rule_Glacier_sends (Subst.ofList [(⟨"signatures",.msg⟩,twoParts),(⟨"messagesAndNames",.msg⟩,twoNames)]) bg4 r11
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [twoParts,twoNames,twoUnion,twoPart,twoName,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
    let σ2 := Subst.ofList [(⟨"x.0",.msg⟩,twoWire)]
    have hσ2 : σ2.valuation thy.sig := Subst.valuation_ofList _ (by simp [twoWire,twoSig,oneAgg,twoParts,twoNames,twoUnion,twoPart,twoName,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted])
    let bg5 := bg4 ++ [kFact twoWire]
    have r13 : Run thy.equations thy.sig thy.protocol bg5 (t11 ++ [[],[]]) [twoI,oneI,oneM,oneSk] := by
      apply Run.step_exact MD.out σ2 bg4 r12 (Theory.md_mem_allRules (MD.out_mem _)) hσ2
      all_goals first | rfl | decide
    have r14 : Run thy.equations thy.sig thy.protocol (bg5 ++ [inn twoWire]) (t11 ++ [[],[],[kFact twoWire]]) [twoI,oneI,oneM,oneSk] := by
      apply Run.step_exact MD.inn σ2 bg5 r13 (Theory.md_mem_allRules (MD.inn_mem _)) hσ2
      all_goals first | rfl | decide
    let vr := oneF "ValleyReceivedAggregation" [twoSig,twoNames]
    let t15 := t11 ++ [[],[],[kFact twoWire],[]]
    have r15 : Run thy.equations thy.sig thy.protocol (bg5 ++ [vr]) t15 [twoI,oneI,oneM,oneSk] := by
      apply Run.step_exact rule_Valley_Receives_aggregation (Subst.ofList [(⟨"aggregation",.msg⟩,twoSig),(⟨"messagesAndNames",.msg⟩,twoNames)]) bg5 r14
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [twoSig,oneAgg,twoParts,twoNames,twoUnion,twoPart,twoName,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
    let σ3 := Subst.ofList [(⟨"aggregation",.msg⟩,twoSig),(⟨"Sensor_1",.pub⟩,oneA),(⟨"m1",.msg⟩,oneM),(⟨"index_1",.msg⟩,oneI),(⟨"pk1",.msg⟩,onePk oneSk),(⟨"restMessagesAndNames",.msg⟩,twoName twoI)]
    let ri := rule_Valley_LookupKey_first.subst σ3
    let ρ := { ri with prems := ([vr,pk] : List Fact) }
    have hrEq : ρ.EqE thy.equations thy.sig ri := by
      refine ⟨rfl,?_,FactMultiset.EqE.refl _ _ _,FactMultiset.EqE.refl _ _ _⟩
      let vr' := oneF "ValleyReceivedAggregation" [twoSig,twoUnion (twoName oneI) (twoName twoI)]
      change FactMultiset.EqE thy.equations thy.sig ([vr,pk] : List Fact) ([vr',pk] : List Fact)
      exact FactMultiset.EqE.of_forall2 (.cons ⟨rfl,.cons (.refl _) (.cons (twoSwap (twoDName true) (twoDName false)) .nil)⟩ (.cons (Fact.EqE.refl _ _ _) .nil))
    let lk := oneF "ValleyLookupKey" [twoKey oneI,twoSig,twoName twoI]
    have r16 : Run thy.equations thy.sig thy.protocol (bg5 ++ [lk]) (t15 ++ [[]]) [twoI,oneI,oneM,oneSk] := by
      apply Run.step_modE rule_Valley_LookupKey_first σ3 ρ bg5 r15 (Theory.mem_allRules_of_mem (by simp [thy])) _ hrEq
      all_goals first | exact Subst.valuation_ofList _ (by simp [twoSig,oneAgg,twoParts,twoUnion,twoPart,twoName,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,onePk,thy,Term.wellSorted]) | rfl | decide
    let kl := oneF "ValleyKeysLookedUp" [twoKeys,twoSig]
    have r17 : Run thy.equations thy.sig thy.protocol (bg5 ++ [kl]) (t15 ++ [[],[]]) [twoI,oneI,oneM,oneSk] := by
      apply Run.step_exact rule_Valley_LookupKey_last (Subst.ofList [(⟨"aggregation",.msg⟩,twoSig),(⟨"Sensor_n",.pub⟩,oneA),(⟨"m_n",.msg⟩,oneM),(⟨"index_n",.msg⟩,twoI),(⟨"pk_n",.msg⟩,onePk oneSk),(⟨"messagesAndKeys",.msg⟩,twoKey oneI)]) bg5 r16
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [twoSig,oneAgg,twoParts,twoUnion,twoPart,twoKey,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,onePk,thy,Term.wellSorted]) | rfl | decide
    let vd := oneF "AggIsVerified" [twoSig,twoKeys,.const (.pub "Hurrrah")]
    have r18 : Run thy.equations thy.sig thy.protocol (bg5 ++ [vd]) twoTrace [twoI,oneI,oneM,oneSk] := by
      apply Run.step_exact rule_Valley_verifies (Subst.ofList [(⟨"aggregation",.msg⟩,twoSig),(⟨"messagesAndKeys",.msg⟩,twoKeys)]) bg5 r17
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [twoSig,oneAgg,twoParts,twoKeys,twoUnion,twoPart,twoKey,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,onePk,thy,Term.wellSorted]) | rfl | decide
    exact ⟨_,_,r18⟩

theorem twoEq_eval : ∀ {a b : Term}, EqE thy.equations thy.sig a b → twoEval a = twoEval b := by
    intro a b h
    exact Model.eval_sound twoModel_sat _ h

theorem twoEval_union_items : ∀ (a b : Term), (twoEval (twoUnion a b)).items = (twoEval a).items + (twoEval b).items := by
    intro a b
    exact twoFn_items _ _

theorem twoEval_shapes : (∀ (a b : Term), twoEval (onePair a b) = .pair (twoEval a) (twoEval b)) ∧ (∀ a : Term, twoEval (onePk a) = .pk (twoEval a)) ∧ (∀ a : Term, twoEval (oneAgg a) = .agg (twoEval a)) ∧ (∀ (a b : Term), twoEval (twoUnion a b) = twoFn ⟨"union",2⟩ [twoEval a,twoEval b]) := by
    exact ⟨fun _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

theorem twoOrientParts : ∀ (b : Bool), twoEval (twoUnion (twoDPart b).1 (twoDPart (!b)).1) = twoEval twoParts := by
    intro b
    cases b
    · exact twoEq_eval (twoSwap (twoDPart false) (twoDPart true))
    · rfl

theorem twoCard : (∀ a b : Term, (twoEval (twoUnion a b)).items.card = (twoEval a).items.card + (twoEval b).items.card) ∧ (∀ a b : Term, (twoEval (onePair a b)).items.card = 1) ∧ (twoEval twoParts).items.card = 2 ∧ (twoEval twoKeys).items.card = 2 := by
    have hu : ∀ a b, (twoEval (twoUnion a b)).items.card = (twoEval a).items.card + (twoEval b).items.card := by
      intro a b; rw [twoEval_union_items,Multiset.card_add]
    have hp : ∀ a b, (twoEval (onePair a b)).items.card = 1 := by
      intro a b; exact Multiset.card_singleton _
    exact ⟨hu,hp,by simp [twoParts,twoPart,hu,hp],by simp [twoKeys,twoKey,hu,hp]⟩

theorem twoRestriction_consistency : restriction_Consistency.holds thy.equations thy.sig (Trace.ofLists twoTrace) := by
    intro θ a b c d i j h
    rcases h with ⟨h1,h2⟩
    exact ((twoVerify_event _ _ _ _ _).1 h1).2.2.2.trans (((twoVerify_event _ _ _ _ _).1 h2).2.2.2.symm)

theorem twoOrientKeys : ∀ (b : Bool), twoEval (twoUnion (twoDKey b).1 (twoDKey (!b)).1) = twoEval twoKeys := by
    intro b
    cases b
    · exact twoEq_eval (twoSwap (twoDKey false) (twoDKey true))
    · rfl

theorem twoSplitPair : ∀ (x y r a b c d : Term), twoEval (twoUnion (onePair x y) r) = twoEval (twoUnion (onePair a b) (onePair c d)) → (twoEval x = twoEval a ∧ twoEval y = twoEval b ∧ twoEval r = twoEval (onePair c d)) ∨ (twoEval x = twoEval c ∧ twoEval y = twoEval d ∧ twoEval r = twoEval (onePair a b)) := by
    intro x y r a b c d h
    have hi := congrArg TwoTree.items h
    simp only [twoEval_union_items] at hi
    change ({TwoTree.pair (twoEval x) (twoEval y)} : Multiset TwoTree) + (twoEval r).items = {TwoTree.pair (twoEval a) (twoEval b)} + {TwoTree.pair (twoEval c) (twoEval d)} at hi
    have hh := twoSplitItems _ _ _ _ hi
    rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact .inl ⟨(TwoTree.pair.inj h1).1,(TwoTree.pair.inj h1).2,h2⟩
    · exact .inr ⟨(TwoTree.pair.inj h1).1,(TwoTree.pair.inj h1).2,h2⟩

theorem twoRestriction_vacuous : ∀ ρ, ρ = restriction_Verification_Correctness_morePrecise ∨ ρ = restriction_Verification_Secure_OneSignature ∨ ρ = restriction_OneSignaturePerMessageKeyPair_OneSignature ∨ ρ = restriction_OneMessageKeyPairPerSignature_OneSignature ∨ ρ = restriction_NumbersSignatureUnique ∨ ρ = restriction_NumbersMessageUnique → ρ.holds thy.equations thy.sig (Trace.ofLists twoTrace) := by
    intro ρ hρ θ
    rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl
    · intro a b i h
      have e := twoEq_eval ((twoVerify_event _ _ _ _ _).1 h).2.2.2
      change TwoTree.leaf _ 3 = TwoTree.leaf _ 2 at e
      simp only [TwoTree.leaf.injEq] at e
      exact False.elim ((by decide : (3 : Nat) ≠ 2) e.2)
    · intro si mi sk nr i h
      have e := twoEq_eval ((twoVerify_event _ _ _ _ _).1 h).2.2.1
      change twoEval (onePair mi.1 (onePair (onePk sk.1) nr.1)) = twoEval twoKeys at e
      have ec := congrArg (fun t => t.items.card) e
      rw [twoCard.2.1,twoCard.2.2.2] at ec
      omega
    · intro a mi sk nr i h
      have e := twoEq_eval ((twoVerify_event _ _ _ _ _).1 h).2.2.1
      change twoEval (onePair mi.1 (onePair (onePk sk.1) nr.1)) = twoEval twoKeys at e
      have ec := congrArg (fun t => t.items.card) e
      change (twoEval (onePair mi.1 (onePair (onePk sk.1) nr.1))).items.card = (twoEval twoKeys).items.card at ec
      rw [twoCard.2.1,twoCard.2.2.2] at ec
      omega
    · intro si nr b i h
      have e := twoEq_eval ((twoVerify_event _ _ _ _ _).1 h).2.1
      change TwoTree.agg (twoEval (onePair si.1 nr.1)) = TwoTree.agg (twoEval twoParts) at e
      have ec := congrArg (fun t => t.items.card) (TwoTree.agg.inj e)
      change (twoEval (onePair si.1 nr.1)).items.card = (twoEval twoParts).items.card at ec
      rw [twoCard.2.1,twoCard.2.2.1] at ec
      omega
    · rintro ⟨si,sj,nr,ta,b,i,h⟩
      have e := twoEq_eval ((twoVerify_event _ _ _ _ _).1 h).2.1
      change TwoTree.agg (twoEval (twoUnion (twoUnion (onePair si.1 nr.1) (onePair sj.1 nr.1)) ta.1)) = TwoTree.agg (twoEval twoParts) at e
      have ec := congrArg (fun t => t.items.card) (TwoTree.agg.inj e)
      change (twoEval (twoUnion (twoUnion (onePair si.1 nr.1) (onePair sj.1 nr.1)) ta.1)).items.card = (twoEval twoParts).items.card at ec
      simp only [twoCard.1,twoCard.2.1,twoCard.2.2.1] at ec
      have ht := twoItems_pos (twoEval ta.1)
      omega
    · rintro ⟨a,mi,pki,nr,mj,pkj,tm,i,h⟩
      have e := twoEq_eval ((twoVerify_event _ _ _ _ _).1 h).2.2.1
      change twoEval (twoUnion (twoUnion (onePair mi.1 (onePair pki.1 nr.1)) (onePair mj.1 (onePair pkj.1 nr.1))) tm.1) = twoEval twoKeys at e
      have ec := congrArg (fun t => t.items.card) e
      change (twoEval (twoUnion (twoUnion (onePair mi.1 (onePair pki.1 nr.1)) (onePair mj.1 (onePair pkj.1 nr.1))) tm.1)).items.card = (twoEval twoKeys).items.card at ec
      simp only [twoCard.1,twoCard.2.1,twoCard.2.2.2] at ec
      have ht := twoItems_pos (twoEval tm.1)
      omega

theorem twoCasesParts : ∀ (s n r : Term), twoEval (twoUnion (onePair s n) r) = twoEval twoParts → ∃ b : Bool, twoEval s = twoEval oneS ∧ twoEval n = twoEval (twoDI b).1 ∧ twoEval r = twoEval (twoDPart (!b)).1 := by
    intro s n r h
    rcases twoSplitPair s n r oneS twoI oneS oneI h with h | h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩

theorem twoCasesKeys : ∀ (m k n r : Term), twoEval (twoUnion (onePair m (onePair k n)) r) = twoEval twoKeys → ∃ b : Bool, twoEval m = twoEval oneM ∧ twoEval k = twoEval (onePk oneSk) ∧ twoEval n = twoEval (twoDI b).1 ∧ twoEval r = twoEval (twoDKey (!b)).1 := by
    intro m k n r h
    rcases twoSplitPair m (onePair k n) r oneM (onePair (onePk oneSk) twoI) oneM (onePair (onePk oneSk) oneI) h with ⟨hm,hkn,hr⟩ | ⟨hm,hkn,hr⟩
    · have hkn' := TwoTree.pair.inj hkn
      exact ⟨true,hm,hkn'.1,hkn'.2,hr⟩
    · have hkn' := TwoTree.pair.inj hkn
      exact ⟨false,hm,hkn'.1,hkn'.2,hr⟩

theorem twoRestriction_message : restriction_OneMessageKeyPairPerSignature.holds thy.equations thy.sig (Trace.ofLists twoTrace) := by
    intro θ si ta nr keys i h
    obtain ⟨ht,ha,hb,hc⟩ := (twoVerify_event _ _ _ _ _).1 h
    have ea := twoEq_eval ha
    change TwoTree.agg (twoEval (twoUnion (onePair si.1 nr.1) ta.1)) = TwoTree.agg (twoEval twoParts) at ea
    obtain ⟨b,_,hn,_⟩ := twoCasesParts _ _ _ (TwoTree.agg.inj ea)
    refine ⟨oneDM,oneDK,twoDKey (!b),?_⟩
    change EqE thy.equations thy.sig keys.1 (twoUnion (onePair oneM (onePair (onePk oneSk) nr.1)) (twoDKey (!b)).1)
    let target := twoDUnion (oneDPair oneDM (oneDPair (oneDPk oneDK) nr)) (twoDKey (!b))
    have he : EqE thy.equations thy.sig target.1 twoDKeys.1 := by
      apply twoEq_dom
      change twoEval (twoUnion (onePair oneM (onePair (onePk oneSk) nr.1)) (twoDKey (!b)).1) = twoEval twoKeys
      rw [← twoOrientKeys b, twoEval_shapes.2.2.2, twoEval_shapes.2.2.2]
      change twoFn ⟨"union",2⟩ [TwoTree.pair (twoEval oneM) (.pair (twoEval (onePk oneSk)) (twoEval nr.1)),twoEval (twoDKey (!b)).1] = twoFn ⟨"union",2⟩ [TwoTree.pair (twoEval oneM) (.pair (twoEval (onePk oneSk)) (twoEval (twoDI b).1)),twoEval (twoDKey (!b)).1]
      rw [hn]
    exact hb.trans he.symm

theorem twoRestriction_indices : ∀ ρ, ρ = restriction_NumbersSignatureUnique_TwoSignatures ∨ ρ = restriction_NumbersMessageUnique_TwoSignatures → ρ.holds thy.equations thy.sig (Trace.ofLists twoTrace) := by
    intro ρ hρ θ
    rcases hρ with rfl | rfl
    · rintro ⟨si,sj,nr,b,i,h⟩
      have e := twoEq_eval ((twoVerify_event _ _ _ _ _).1 h).2.1
      change TwoTree.agg (twoEval (twoUnion (onePair si.1 nr.1) (onePair sj.1 nr.1))) = TwoTree.agg (twoEval twoParts) at e
      rcases twoSplitPair _ _ _ oneS twoI oneS oneI (TwoTree.agg.inj e) with ⟨_,hi,hj⟩ | ⟨_,hi,hj⟩ <;>
        have ht := hi.symm.trans ((TwoTree.pair.inj hj).2) <;>
        simp [twoEval,twoModel,oneI,twoI] at ht
    · rintro ⟨a,mi,pki,nr,mj,pkj,i,h⟩
      have e := twoEq_eval ((twoVerify_event _ _ _ _ _).1 h).2.2.1
      change twoEval (twoUnion (onePair mi.1 (onePair pki.1 nr.1)) (onePair mj.1 (onePair pkj.1 nr.1))) = twoEval twoKeys at e
      rcases twoSplitPair _ _ _ oneM (onePair (onePk oneSk) twoI) oneM (onePair (onePk oneSk) oneI) e with ⟨_,hi,hj⟩ | ⟨_,hi,hj⟩ <;>
        have ht := (TwoTree.pair.inj hi).2.symm.trans ((TwoTree.pair.inj (TwoTree.pair.inj hj).2).2) <;>
        simp [twoEval,twoModel,oneI,twoI] at ht

theorem twoRestriction_signature : restriction_OneSignaturePerMessageKeyPair.holds thy.equations thy.sig (Trace.ofLists twoTrace) := by
    intro θ a mi sk nr tm i h
    obtain ⟨ht,ha,hb,hc⟩ := (twoVerify_event _ _ _ _ _).1 h
    have eb := twoEq_eval hb
    change twoEval (twoUnion (onePair mi.1 (onePair (onePk sk.1) nr.1)) tm.1) = twoEval twoKeys at eb
    obtain ⟨b,_,_,hn,_⟩ := twoCasesKeys _ _ _ _ eb
    refine ⟨oneDS,twoDPart (!b),?_⟩
    apply (twoVerify_event _ _ _ _ _).2
    refine ⟨ht,?_,hb,hc⟩
    change EqE thy.equations thy.sig (oneAgg (twoUnion (onePair oneS nr.1) (twoDPart (!b)).1)) twoSig
    let target := oneDAgg (twoDUnion (oneDPair oneDS nr) (twoDPart (!b)))
    change EqE thy.equations thy.sig target.1 twoDSig.1
    apply twoEq_dom
    change TwoTree.agg (twoEval (twoUnion (onePair oneS nr.1) (twoDPart (!b)).1)) = TwoTree.agg (twoEval twoParts)
    rw [← twoOrientParts b, twoEval_shapes.2.2.2, twoEval_shapes.2.2.2]
    change TwoTree.agg (twoFn ⟨"union",2⟩ [TwoTree.pair (twoEval oneS) (twoEval nr.1),twoEval (twoDPart (!b)).1]) = TwoTree.agg (twoFn ⟨"union",2⟩ [TwoTree.pair (twoEval oneS) (twoEval (twoDI b).1),twoEval (twoDPart (!b)).1])
    rw [hn]

theorem twoRestriction_secure : restriction_Verification_Secure.holds thy.equations thy.sig (Trace.ofLists twoTrace) := by
    intro θ si ta mi sk nr tm i h
    obtain ⟨ht,ha,hb,hc⟩ := (twoVerify_event _ _ _ _ _).1 h
    have ea := twoEq_eval ha
    have eb := twoEq_eval hb
    change TwoTree.agg (twoEval (twoUnion (onePair si.1 nr.1) ta.1)) = TwoTree.agg (twoEval twoParts) at ea
    change twoEval (twoUnion (onePair mi.1 (onePair (onePk sk.1) nr.1)) tm.1) = twoEval twoKeys at eb
    obtain ⟨_,hs,_,_⟩ := twoCasesParts _ _ _ (TwoTree.agg.inj ea)
    obtain ⟨_,hm,hk,_,_⟩ := twoCasesKeys _ _ _ _ eb
    have hsk : twoEval sk.1 = twoEval oneSk := TwoTree.pk.inj hk
    right
    change EqE thy.equations thy.sig (oneSign mi.1 sk.1) si.1
    refine (twoEq_dom (oneDSign mi sk) oneDS ?_).trans (twoEq_dom si oneDS hs).symm
    change twoFn ⟨"sign",2⟩ [twoEval mi.1,twoEval sk.1] = twoFn ⟨"sign",2⟩ [twoEval oneM,twoEval oneSk]
    rw [hm,hsk]

def niceM : Term := .const (.fresh "niceMeasurement")
def niceDM : Dom thy.sig .msg := ⟨niceM, ⟨rfl,rfl⟩, by simp [niceM]⟩
def niceMsg (b : Bool) : Dom thy.sig .msg := if b then niceDM else oneDM
def niceDS (b : Bool) := oneDSign (niceMsg b) oneDK
def nicePart (b : Bool) := oneDPair (niceDS b) (twoDI b)
def niceName (b : Bool) := oneDPair (niceMsg b) (oneDPair twoDA (twoDI b))
def niceKey (b : Bool) := oneDPair (niceMsg b) (oneDPair (oneDPk oneDK) (twoDI b))
def niceParts := twoDUnion (nicePart true) (nicePart false)
def niceNames := twoDUnion (niceName true) (niceName false)
def niceKeys := twoDUnion (niceKey true) (niceKey false)
def niceSig := oneDAgg niceParts
def niceWire := (oneDPair niceSig niceNames).1
def niceWireIn := onePair niceM (onePair oneA (niceDS true).1)
def niceSensor : List Fact := [oneF "Sign" [oneA,niceM,oneSk], oneF "Running_weakAgreement" [oneA,.const (.pub "oneValley")], oneF "Running_aliveness" [oneA], oneF "Running_aliveness_message" [oneA,niceM], oneF "Signed" [oneA,niceM]]
def niceGlacier : List Fact := [oneF "GlacierReceives" [(niceDS true).1],oneF "GlacierRightMessage" [(niceDS true).1,niceM],oneF "GlacierRightName" [(niceDS true).1,oneA]]
def niceVerify : List Fact := [oneF "VerifyAgg" [niceSig.1,niceKeys.1,oneTrue],oneF "Done" [niceSig.1,niceKeys.1],oneF "LimitAgg" [niceSig.1],oneF "LimitMessagesAndKeys" [niceKeys.1]]
def nicePrefix : List (List Fact) := [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier]
def niceMiddle : List (List Fact) := nicePrefix ++ [[],niceSensor,[],[kFact niceWireIn],[],niceGlacier]
def niceTrace : List (List Fact) := niceMiddle ++ [[],[],[kFact niceWire],[],[],[],niceVerify]
inductive NiceVal where
  | atom : Bool → NiceVal
  | pair : NiceVal → NiceVal → NiceVal

def niceModel : Model := ⟨NiceVal, fun c => .atom (c == .fresh "niceMeasurement"), fun f xs =>
  match f.name,xs with
  | "pair",[a,b] => .pair a b
  | "fst",[.pair a _] => a
  | "snd",[.pair _ b] => b
  | "sign",[a,_] => a
  | _,_ => .atom false⟩

theorem niceModel_sat : niceModel.Satisfies thy.equations := by
  intro e he ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem niceRun_prefix : Run thy.equations thy.sig thy.protocol ([oneF "Ltk" [oneA,oneSk] true, oneF "Pk" [oneA,onePk oneSk] true, oneF "Out" [onePk oneSk], kFact oneWire1, oneF "Glacier" [(nicePart false).1,(niceName false).1], oneF "Out" [oneI]]) nicePrefix [oneI,oneM,oneSk] := by
  let ltk := oneF "Ltk" [oneA,oneSk] true
  let pk := oneF "Pk" [oneA,onePk oneSk] true
  let out := fun t => oneF "Out" [t]
  let inn := fun t => oneF "In" [t]
  let bg := [ltk,pk,out (onePk oneSk)]
  have r0 : Run thy.equations thy.sig thy.protocol [] [] [] := .nil
  have r1 : Run thy.equations thy.sig thy.protocol [frFact oneSk] [[]] [oneSk] := Run.freshValue "oneKey" r0 (by simp)
  have r2 : Run thy.equations thy.sig thy.protocol bg [[],oneReg] [oneSk] := by
    apply Run.step_exact rule_Register_pk (Subst.ofList [(⟨"ltkA",.fresh⟩,oneSk),(⟨"A",.pub⟩,oneA)]) [] r1
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,oneA]) | rfl | decide
  have r3 : Run thy.equations thy.sig thy.protocol (bg ++ [frFact oneM]) [[],oneReg,[]] [oneM,oneSk] := Run.freshValue "oneMeasurement" r2 (by decide)
  have r4 : Run thy.equations thy.sig thy.protocol (bg ++ [out oneWire1]) [[],oneReg,[],oneSensor] [oneM,oneSk] := by
    apply Run.step_exact rule_Sensor_send (Subst.ofList [(⟨"Sensor",.pub⟩,oneA),(⟨"sk",.fresh⟩,oneSk),(⟨"measurement",.fresh⟩,oneM),(⟨"Valley",.pub⟩,.const (.pub "oneValley"))]) bg r3
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,oneM,oneA]) | rfl | decide
  let σ1 := Subst.ofList [(⟨"x.0",.msg⟩,oneWire1)]
  have hσ1 : σ1.valuation thy.sig := Subst.valuation_ofList _ (by simp [oneWire1,onePair,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted])
  have r5 : Run thy.equations thy.sig thy.protocol (bg ++ [kFact oneWire1]) [[],oneReg,[],oneSensor,[]] [oneM,oneSk] := by
    apply Run.step_exact MD.out σ1 bg r4 (Theory.md_mem_allRules (MD.out_mem _)) hσ1
    all_goals first | rfl | decide
  let bg1 := bg ++ [kFact oneWire1]
  have r6 : Run thy.equations thy.sig thy.protocol (bg1 ++ [inn oneWire1]) [[],oneReg,[],oneSensor,[],[kFact oneWire1]] [oneM,oneSk] := by
    apply Run.step_exact MD.inn σ1 bg1 r5 (Theory.md_mem_allRules (MD.inn_mem _)) hσ1
    all_goals first | rfl | decide
  have r7 : Run thy.equations thy.sig thy.protocol (bg1 ++ [inn oneWire1,frFact oneI]) [[],oneReg,[],oneSensor,[],[kFact oneWire1],[]] [oneI,oneM,oneSk] := Run.freshValue "oneIndex" r6 (by decide)
  apply Run.step_exact rule_Glacier_receives_first (Subst.ofList [(⟨"m1",.msg⟩,oneM),(⟨"Sensor_1",.pub⟩,oneA),(⟨"s1",.msg⟩,oneS),(⟨"index_1",.fresh⟩,oneI)]) bg1 r7
  all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide

theorem niceCasesParts : ∀ (s n r : Term), twoEval (twoUnion (onePair s n) r) = twoEval niceParts.1 → ∃ b : Bool, twoEval s = twoEval (niceDS b).1 ∧ twoEval n = twoEval (twoDI b).1 ∧ twoEval r = twoEval (nicePart (!b)).1 := by
  intro s n r h
  rcases twoSplitPair s n r (niceDS true).1 twoI (niceDS false).1 oneI h with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

theorem niceCasesKeys : ∀ (m k n r : Term), twoEval (twoUnion (onePair m (onePair k n)) r) = twoEval niceKeys.1 → ∃ b : Bool, twoEval m = twoEval (niceMsg b).1 ∧ twoEval k = twoEval (onePk oneSk) ∧ twoEval n = twoEval (twoDI b).1 ∧ twoEval r = twoEval (niceKey (!b)).1 := by
  intro m k n r h
  rcases twoSplitPair m (onePair k n) r niceM (onePair (onePk oneSk) twoI) oneM (onePair (onePk oneSk) oneI) h with ⟨hm,hkn,hr⟩ | ⟨hm,hkn,hr⟩
  · have hkn' := TwoTree.pair.inj hkn
    exact ⟨true,hm,hkn'.1,hkn'.2,hr⟩
  · have hkn' := TwoTree.pair.inj hkn
    exact ⟨false,hm,hkn'.1,hkn'.2,hr⟩

theorem niceOrient : ∀ b : Bool, twoEval (twoUnion (nicePart b).1 (nicePart (!b)).1) = twoEval niceParts.1 ∧ twoEval (twoUnion (niceKey b).1 (niceKey (!b)).1) = twoEval niceKeys.1 := by
  intro b
  cases b
  · exact ⟨twoEq_eval (twoSwap (nicePart false) (nicePart true)), twoEq_eval (twoSwap (niceKey false) (niceKey true))⟩
  · exact ⟨rfl,rfl⟩

theorem niceDomProps : ∀ d : Dom thy.sig .msg, d.1.isGround = true ∧ d.1.wellSorted thy.sig ∧ d.1.sort ≼ .msg := by
  intro d
  exact ⟨d.2.1.2,d.2.2,d.2.1.1⟩

theorem niceSigns_distinct : ¬ EqE thy.equations thy.sig (niceDS true).1 (niceDS false).1 := by
  intro h
  have he := Model.eval_sound niceModel_sat (fun _ => NiceVal.atom false) h
  change NiceVal.atom true = NiceVal.atom false at he
  cases he

theorem niceRun_middle : Run thy.equations thy.sig thy.protocol ([oneF "Ltk" [oneA,oneSk] true, oneF "Pk" [oneA,onePk oneSk] true, oneF "Out" [onePk oneSk], kFact oneWire1, oneF "Out" [oneI], kFact niceWireIn, oneF "Glacier" [niceParts.1,niceNames.1], oneF "Out" [twoI]]) niceMiddle [twoI,niceM,oneI,oneM,oneSk] := by
  let ltk := oneF "Ltk" [oneA,oneSk] true
  let pk := oneF "Pk" [oneA,onePk oneSk] true
  let out := fun t => oneF "Out" [t]
  let inn := fun t => oneF "In" [t]
  let gl := fun a b => oneF "Glacier" [a,b]
  let bg := [ltk,pk,out (onePk oneSk),kFact oneWire1,gl (nicePart false).1 (niceName false).1,out oneI]
  have r8 : Run thy.equations thy.sig thy.protocol bg nicePrefix [oneI,oneM,oneSk] := niceRun_prefix
  have r9 : Run thy.equations thy.sig thy.protocol (bg ++ [frFact niceM]) (nicePrefix ++ [[]]) [niceM,oneI,oneM,oneSk] := Run.freshValue "niceMeasurement" r8 (by decide)
  have r10 : Run thy.equations thy.sig thy.protocol (bg ++ [out niceWireIn]) (nicePrefix ++ [[],niceSensor]) [niceM,oneI,oneM,oneSk] := by
    apply Run.step_exact rule_Sensor_send (Subst.ofList [(⟨"Sensor",.pub⟩,oneA),(⟨"sk",.fresh⟩,oneSk),(⟨"measurement",.fresh⟩,niceM),(⟨"Valley",.pub⟩,.const (.pub "oneValley"))]) bg r9
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,niceM,oneA]) | rfl | decide
  let σ := Subst.ofList [(⟨"x.0",.msg⟩,niceWireIn)]
  have hσ : σ.valuation thy.sig := Subst.valuation_ofList _ (by simp [niceWireIn,niceDS,niceMsg,niceDM,oneDK,oneDSign,onePair,oneSign,oneA,niceM,oneSk,thy,Term.wellSorted])
  let bg1 := bg ++ [kFact niceWireIn]
  have r11 : Run thy.equations thy.sig thy.protocol bg1 (nicePrefix ++ [[],niceSensor,[]]) [niceM,oneI,oneM,oneSk] := by
    apply Run.step_exact MD.out σ bg r10 (Theory.md_mem_allRules (MD.out_mem _)) hσ
    all_goals first | rfl | decide
  have r12 : Run thy.equations thy.sig thy.protocol (bg1 ++ [inn niceWireIn]) (nicePrefix ++ [[],niceSensor,[],[kFact niceWireIn]]) [niceM,oneI,oneM,oneSk] := by
    apply Run.step_exact MD.inn σ bg1 r11 (Theory.md_mem_allRules (MD.inn_mem _)) hσ
    all_goals first | rfl | decide
  have r13 : Run thy.equations thy.sig thy.protocol (bg1 ++ [inn niceWireIn,frFact twoI]) (nicePrefix ++ [[],niceSensor,[],[kFact niceWireIn],[]]) [twoI,niceM,oneI,oneM,oneSk] := Run.freshValue "twoIndex" r12 (by decide)
  let bg2 := [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact niceWireIn]
  apply Run.step_exact rule_Glacier_receives (Subst.ofList [(⟨"mi",.msg⟩,niceM),(⟨"Sensor_i",.pub⟩,oneA),(⟨"si",.msg⟩,(niceDS true).1),(⟨"index_i",.fresh⟩,twoI),(⟨"signatures",.msg⟩,(nicePart false).1),(⟨"messagesAndNames",.msg⟩,(niceName false).1)]) bg2 r13
  all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | rfl | decide | exact Subst.valuation_ofList _ (by simp [niceM,oneA,twoI]; exact ⟨niceDomProps (niceDS true), niceDomProps (nicePart false),niceDomProps (niceName false)⟩)

theorem niceCard : (twoEval niceParts.1).items.card = 2 ∧ (twoEval niceKeys.1).items.card = 2 := by
  constructor <;> change (twoEval (twoUnion (onePair _ _) (onePair _ _))).items.card = 2 <;> rw [twoCard.1, twoCard.2.1, twoCard.2.1]

theorem niceIndex_inj : ∀ b c : Bool, twoEval (twoDI b).1 = twoEval (twoDI c).1 → b = c := by
  intro b c h
  cases b <;> cases c <;> first | rfl | simp [twoEval,twoModel,twoDI,oneDI,oneI,twoI] at h

theorem niceEvent_locations : ∀ (k : Nat) (acts : List Fact) (g : Fact), niceTrace[k]? = some acts → g ∈ acts → (k = 1 ∧ g ∈ oneReg) ∨ (k = 3 ∧ g ∈ oneSensor) ∨ (k = 5 ∧ g = kFact oneWire1) ∨ (k = 7 ∧ g ∈ oneGlacier) ∨ (k = 9 ∧ g ∈ niceSensor) ∨ (k = 11 ∧ g = kFact niceWireIn) ∨ (k = 13 ∧ g ∈ niceGlacier) ∨ (k = 16 ∧ g = kFact niceWire) ∨ (k = 20 ∧ g ∈ niceVerify) := by
  intro k acts g hget hg
  have hk : k < 21 := (List.getElem?_eq_some_iff.1 hget).1
  have hkk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 := by omega
  rcases hkk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [niceTrace,niceMiddle,nicePrefix] at hget <;> subst acts <;> simp [*] at * <;> exact hg

theorem niceAct_at : ∀ (θ : Valuation thy.sig) (f g : Fact) (i : String) (k : Nat) (acts : List Fact), θ.1 ⟨i,.temp⟩ = tp (k + 1) → niceTrace[k]? = some acts → g ∈ acts → Fact.EqE thy.equations thy.sig (f.subst θ.1) g → (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists niceTrace) θ := by
  intro θ f g i k acts ht hget hg he
  exact (Formula.sat_act _ _ _ _ _ _).2 ⟨k,ht,acts,hget,g,hg,he⟩

theorem niceGlacier_locations : ∀ (k : Nat) (acts : List Fact) (g : Fact), niceTrace[k]? = some acts → g ∈ acts → (g.symbol.name = "GlacierReceives" ∨ g.symbol.name = "GlacierRightMessage" ∨ g.symbol.name = "GlacierRightName") → (k = 7 ∧ g ∈ oneGlacier) ∨ (k = 13 ∧ g ∈ niceGlacier) := by
  intro k acts g hget hg hn
  rcases niceEvent_locations _ _ _ hget hg with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hg⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hg⟩
  case inr.inr.inr.inl => exact Or.inl ⟨rfl,hg⟩
  case inr.inr.inr.inr.inr.inr.inl => exact Or.inr ⟨rfl,hg⟩
  all_goals first | (simp [kFact] at hn; done) | (simp [oneReg,oneSensor,niceSensor,niceVerify] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [oneF] at hn)

theorem niceVerify_event : ∀ (a b c : Term) (i : String) (θ : Valuation thy.sig), (Formula.act (oneF "VerifyAgg" [a,b,c]) i).sat thy.equations thy.sig (Trace.ofLists niceTrace) θ ↔ θ.1 ⟨i,.temp⟩ = tp 21 ∧ EqE thy.equations thy.sig (a.subst θ.1) niceSig.1 ∧ EqE thy.equations thy.sig (b.subst θ.1) niceKeys.1 ∧ EqE thy.equations thy.sig (c.subst θ.1) oneTrue := by
  intro a b c i θ
  rw [Formula.sat_act]
  have ht21 : tp ((20 : Nat) + 1) = tp 21 := by simp; grind
  constructor
  · rintro ⟨k,ht,acts,hget,g,hg,he⟩
    rcases niceEvent_locations _ _ _ hget hg with ⟨rfl, hg⟩ | ⟨rfl, hg⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hg⟩ | ⟨rfl,hg⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hg⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hg⟩ <;>
      try (simp [Fact.EqE,oneF,kFact] at he; done)
    all_goals simp [oneReg,oneSensor,oneGlacier,niceSensor,niceGlacier,niceVerify] at hg <;>
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [Fact.EqE,oneF,kFact] at he
    exact ⟨ht.trans ht21,he⟩
  · rintro ⟨ht,ha,hb,hc⟩
    refine ⟨20,ht.trans ht21.symm,niceVerify,rfl,oneF "VerifyAgg" [niceSig.1,niceKeys.1,oneTrue],by simp [niceVerify],?_⟩
    simpa [Fact.EqE,oneF] using And.intro ha (And.intro hb hc)

theorem niceRestr_secure : restriction_Verification_Secure.holds thy.equations thy.sig (Trace.ofLists niceTrace) := by
  intro θ si ta mi sk nr tm i h
  obtain ⟨ht,ha,hb,hc⟩ := (niceVerify_event _ _ _ _ _).1 h
  have ea := twoEq_eval ha
  have eb := twoEq_eval hb
  change TwoTree.agg (twoEval (twoUnion (onePair si.1 nr.1) ta.1)) = TwoTree.agg (twoEval niceParts.1) at ea
  change twoEval (twoUnion (onePair mi.1 (onePair (onePk sk.1) nr.1)) tm.1) = twoEval niceKeys.1 at eb
  obtain ⟨b,hs,hn,_⟩ := niceCasesParts _ _ _ (TwoTree.agg.inj ea)
  obtain ⟨c,hm,hk,hn',_⟩ := niceCasesKeys _ _ _ _ eb
  have hbc := niceIndex_inj b c (hn.symm.trans hn')
  subst c
  have hsk : twoEval sk.1 = twoEval oneSk := TwoTree.pk.inj hk
  right
  change EqE thy.equations thy.sig (oneSign mi.1 sk.1) si.1
  refine (twoEq_dom (oneDSign mi sk) (niceDS b) ?_).trans (twoEq_dom si (niceDS b) hs).symm
  change twoFn ⟨"sign",2⟩ [twoEval mi.1,twoEval sk.1] = twoFn ⟨"sign",2⟩ [twoEval (niceMsg b).1,twoEval oneSk]
  rw [hm,hsk]

theorem niceRestr_message : restriction_OneMessageKeyPairPerSignature.holds thy.equations thy.sig (Trace.ofLists niceTrace) := by
  intro θ si ta nr keys i h
  obtain ⟨ht,ha,hb,hc⟩ := (niceVerify_event _ _ _ _ _).1 h
  have ea := twoEq_eval ha
  change TwoTree.agg (twoEval (twoUnion (onePair si.1 nr.1) ta.1)) = TwoTree.agg (twoEval niceParts.1) at ea
  obtain ⟨b,_,hn,_⟩ := niceCasesParts _ _ _ (TwoTree.agg.inj ea)
  refine ⟨niceMsg b,oneDK,niceKey (!b),?_⟩
  change EqE thy.equations thy.sig keys.1 (twoUnion (onePair (niceMsg b).1 (onePair (onePk oneSk) nr.1)) (niceKey (!b)).1)
  let target := twoDUnion (oneDPair (niceMsg b) (oneDPair (oneDPk oneDK) nr)) (niceKey (!b))
  have he : EqE thy.equations thy.sig target.1 niceKeys.1 := by
    apply twoEq_dom
    change twoEval (twoUnion (onePair (niceMsg b).1 (onePair (onePk oneSk) nr.1)) (niceKey (!b)).1) = twoEval niceKeys.1
    rw [← (niceOrient b).2, twoEval_shapes.2.2.2, twoEval_shapes.2.2.2]
    change twoFn ⟨"union",2⟩ [TwoTree.pair (twoEval (niceMsg b).1) (.pair (twoEval (onePk oneSk)) (twoEval nr.1)),twoEval (niceKey (!b)).1] = twoFn ⟨"union",2⟩ [TwoTree.pair (twoEval (niceMsg b).1) (.pair (twoEval (onePk oneSk)) (twoEval (twoDI b).1)),twoEval (niceKey (!b)).1]
    rw [hn]
  exact hb.trans he.symm

theorem niceRun : ∃ S ns, Run thy.equations thy.sig thy.protocol S niceTrace ns := by
  let ltk := oneF "Ltk" [oneA,oneSk] true
  let pk := oneF "Pk" [oneA,onePk oneSk] true
  let out := fun t => oneF "Out" [t]
  let inn := fun t => oneF "In" [t]
  let gl := fun a b => oneF "Glacier" [a,b]
  let bg := [ltk,pk,out (onePk oneSk),kFact oneWire1,out oneI,kFact niceWireIn]
  let ns := [twoI,niceM,oneI,oneM,oneSk]
  have r14 : Run thy.equations thy.sig thy.protocol (bg ++ [gl niceParts.1 niceNames.1,out twoI]) niceMiddle ns := niceRun_middle
  let bg1 := bg ++ [out twoI]
  have r15 : Run thy.equations thy.sig thy.protocol (bg1 ++ [out niceWire]) (niceMiddle ++ [[]]) ns := by
    apply Run.step_exact rule_Glacier_sends (Subst.ofList [(⟨"signatures",.msg⟩,niceParts.1),(⟨"messagesAndNames",.msg⟩,niceNames.1)]) bg1 r14
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | rfl | decide | exact Subst.valuation_ofList _ (by simp; exact ⟨niceDomProps niceParts,niceDomProps niceNames⟩)
  let σ := Subst.ofList [(⟨"x.0",.msg⟩,niceWire)]
  have hσ : σ.valuation thy.sig := Subst.valuation_ofList _ (by simpa only [List.mem_singleton,forall_eq,niceWire] using niceDomProps (oneDPair niceSig niceNames))
  let bg2 := bg1 ++ [kFact niceWire]
  have r16 : Run thy.equations thy.sig thy.protocol bg2 (niceMiddle ++ [[],[]]) ns := by
    apply Run.step_exact MD.out σ bg1 r15 (Theory.md_mem_allRules (MD.out_mem _)) hσ
    all_goals first | rfl | decide
  have r17 : Run thy.equations thy.sig thy.protocol (bg2 ++ [inn niceWire]) (niceMiddle ++ [[],[],[kFact niceWire]]) ns := by
    apply Run.step_exact MD.inn σ bg2 r16 (Theory.md_mem_allRules (MD.inn_mem _)) hσ
    all_goals first | rfl | decide
  let vr := oneF "ValleyReceivedAggregation" [niceSig.1,niceNames.1]
  let t18 := niceMiddle ++ [[],[],[kFact niceWire],[]]
  have r18 : Run thy.equations thy.sig thy.protocol (bg2 ++ [vr]) t18 ns := by
    apply Run.step_exact rule_Valley_Receives_aggregation (Subst.ofList [(⟨"aggregation",.msg⟩,niceSig.1),(⟨"messagesAndNames",.msg⟩,niceNames.1)]) bg2 r17
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | rfl | decide | exact Subst.valuation_ofList _ (by simp; exact ⟨niceDomProps niceSig,niceDomProps niceNames⟩)
  let σ3 := Subst.ofList [(⟨"aggregation",.msg⟩,niceSig.1),(⟨"Sensor_1",.pub⟩,oneA),(⟨"m1",.msg⟩,oneM),(⟨"index_1",.msg⟩,oneI),(⟨"pk1",.msg⟩,onePk oneSk),(⟨"restMessagesAndNames",.msg⟩,(niceName true).1)]
  let ri := rule_Valley_LookupKey_first.subst σ3
  let ρ := { ri with prems := ([vr,pk] : List Fact) }
  have hrEq : ρ.EqE thy.equations thy.sig ri := by
    refine ⟨rfl,?_,FactMultiset.EqE.refl _ _ _,FactMultiset.EqE.refl _ _ _⟩
    let vr' := oneF "ValleyReceivedAggregation" [niceSig.1,twoUnion (niceName false).1 (niceName true).1]
    change FactMultiset.EqE thy.equations thy.sig ([vr,pk] : List Fact) ([vr',pk] : List Fact)
    exact FactMultiset.EqE.of_forall2 (.cons ⟨rfl,.cons (.refl _) (.cons (twoSwap (niceName true) (niceName false)) .nil)⟩ (.cons (Fact.EqE.refl _ _ _) .nil))
  let lk := oneF "ValleyLookupKey" [(niceKey false).1,niceSig.1,(niceName true).1]
  have r19 : Run thy.equations thy.sig thy.protocol (bg2 ++ [lk]) (t18 ++ [[]]) ns := by
    apply Run.step_modE rule_Valley_LookupKey_first σ3 ρ bg2 r18 (Theory.mem_allRules_of_mem (by simp [thy])) _ hrEq
    all_goals first | rfl | decide | exact Subst.valuation_ofList _ (by simp [oneA,oneI,oneM,onePk,oneSk,thy,Term.wellSorted]; exact ⟨niceDomProps niceSig,niceDomProps (niceName true)⟩)
  let kl := oneF "ValleyKeysLookedUp" [niceKeys.1,niceSig.1]
  have r20 : Run thy.equations thy.sig thy.protocol (bg2 ++ [kl]) (t18 ++ [[],[]]) ns := by
    apply Run.step_exact rule_Valley_LookupKey_last (Subst.ofList [(⟨"aggregation",.msg⟩,niceSig.1),(⟨"Sensor_n",.pub⟩,oneA),(⟨"m_n",.msg⟩,niceM),(⟨"index_n",.msg⟩,twoI),(⟨"pk_n",.msg⟩,onePk oneSk),(⟨"messagesAndKeys",.msg⟩,(niceKey false).1)]) bg2 r19
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | rfl | decide | exact Subst.valuation_ofList _ (by simp [oneA,niceM,twoI,onePk,oneSk,thy,Term.wellSorted]; exact ⟨niceDomProps niceSig,niceDomProps (niceKey false)⟩)
  let vd := oneF "AggIsVerified" [niceSig.1,niceKeys.1,.const (.pub "Hurrrah")]
  refine ⟨bg2 ++ [vd],ns,?_⟩
  apply Run.step_exact rule_Valley_verifies (Subst.ofList [(⟨"messagesAndKeys",.msg⟩,niceKeys.1),(⟨"aggregation",.msg⟩,niceSig.1)]) bg2 r20
  all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | rfl | decide | exact Subst.valuation_ofList _ (by simp; exact ⟨niceDomProps niceKeys,niceDomProps niceSig⟩)

theorem niceRestr_signature : restriction_OneSignaturePerMessageKeyPair.holds thy.equations thy.sig (Trace.ofLists niceTrace) := by
  intro θ a mi sk nr tm i h
  obtain ⟨ht,ha,hb,hc⟩ := (niceVerify_event _ _ _ _ _).1 h
  have eb := twoEq_eval hb
  change twoEval (twoUnion (onePair mi.1 (onePair (onePk sk.1) nr.1)) tm.1) = twoEval niceKeys.1 at eb
  obtain ⟨b,_,_,hn,_⟩ := niceCasesKeys _ _ _ _ eb
  refine ⟨niceDS b,nicePart (!b),?_⟩
  apply (niceVerify_event _ _ _ _ _).2
  refine ⟨ht,?_,hb,hc⟩
  let target := oneDAgg (twoDUnion (oneDPair (niceDS b) nr) (nicePart (!b)))
  change EqE thy.equations thy.sig target.1 niceSig.1
  apply twoEq_dom
  change TwoTree.agg (twoEval (twoUnion (onePair (niceDS b).1 nr.1) (nicePart (!b)).1)) = TwoTree.agg (twoEval niceParts.1)
  rw [← (niceOrient b).1, twoEval_shapes.2.2.2, twoEval_shapes.2.2.2]
  change TwoTree.agg (twoFn ⟨"union",2⟩ [TwoTree.pair (twoEval (niceDS b).1) (twoEval nr.1),twoEval (nicePart (!b)).1]) = TwoTree.agg (twoFn ⟨"union",2⟩ [TwoTree.pair (twoEval (niceDS b).1) (twoEval (twoDI b).1),twoEval (nicePart (!b)).1])
  rw [hn]

theorem niceRestr_indices : ∀ ρ, ρ = restriction_NumbersSignatureUnique_TwoSignatures ∨ ρ = restriction_NumbersMessageUnique_TwoSignatures → ρ.holds thy.equations thy.sig (Trace.ofLists niceTrace) := by
  intro ρ hρ θ
  rcases hρ with rfl | rfl
  · rintro ⟨si,sj,nr,b,i,h⟩
    have e := twoEq_eval ((niceVerify_event _ _ _ _ _).1 h).2.1
    change TwoTree.agg (twoEval (twoUnion (onePair si.1 nr.1) (onePair sj.1 nr.1))) = TwoTree.agg (twoEval niceParts.1) at e
    rcases twoSplitPair _ _ _ (niceDS true).1 twoI (niceDS false).1 oneI (TwoTree.agg.inj e) with ⟨_,hi,hj⟩ | ⟨_,hi,hj⟩ <;>
      have ht := hi.symm.trans ((TwoTree.pair.inj hj).2) <;>
      simp [twoEval,twoModel,oneI,twoI] at ht
  · rintro ⟨a,mi,pki,nr,mj,pkj,i,h⟩
    have e := twoEq_eval ((niceVerify_event _ _ _ _ _).1 h).2.2.1
    change twoEval (twoUnion (onePair mi.1 (onePair pki.1 nr.1)) (onePair mj.1 (onePair pkj.1 nr.1))) = twoEval niceKeys.1 at e
    rcases twoSplitPair _ _ _ niceM (onePair (onePk oneSk) twoI) oneM (onePair (onePk oneSk) oneI) e with ⟨_,hi,hj⟩ | ⟨_,hi,hj⟩ <;>
      have ht := (TwoTree.pair.inj hi).2.symm.trans ((TwoTree.pair.inj (TwoTree.pair.inj hj).2).2) <;>
      simp [twoEval,twoModel,oneI,twoI] at ht

theorem niceRestr_vacuous : ∀ ρ, ρ = restriction_Verification_Correctness_morePrecise ∨ ρ = restriction_Verification_Secure_OneSignature ∨ ρ = restriction_OneSignaturePerMessageKeyPair_OneSignature ∨ ρ = restriction_OneMessageKeyPairPerSignature_OneSignature ∨ ρ = restriction_NumbersSignatureUnique ∨ ρ = restriction_NumbersMessageUnique → ρ.holds thy.equations thy.sig (Trace.ofLists niceTrace) := by
  intro ρ hρ θ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl
  · intro a b i h
    have e := twoEq_eval ((niceVerify_event _ _ _ _ _).1 h).2.2.2
    change TwoTree.leaf _ 3 = TwoTree.leaf _ 2 at e
    simp only [TwoTree.leaf.injEq] at e
    exact False.elim ((by decide : (3 : Nat) ≠ 2) e.2)
  · intro si mi sk nr i h
    have e := twoEq_eval ((niceVerify_event _ _ _ _ _).1 h).2.2.1
    change twoEval (onePair mi.1 (onePair (onePk sk.1) nr.1)) = twoEval niceKeys.1 at e
    have ec := congrArg (fun t => t.items.card) e
    rw [twoCard.2.1,niceCard.2] at ec
    omega
  · intro a mi sk nr i h
    have e := twoEq_eval ((niceVerify_event _ _ _ _ _).1 h).2.2.1
    change twoEval (onePair mi.1 (onePair (onePk sk.1) nr.1)) = twoEval niceKeys.1 at e
    have ec := congrArg (fun t => t.items.card) e
    change (twoEval (onePair mi.1 (onePair (onePk sk.1) nr.1))).items.card = (twoEval niceKeys.1).items.card at ec
    rw [twoCard.2.1,niceCard.2] at ec
    omega
  · intro si nr b i h
    have e := twoEq_eval ((niceVerify_event _ _ _ _ _).1 h).2.1
    change TwoTree.agg (twoEval (onePair si.1 nr.1)) = TwoTree.agg (twoEval niceParts.1) at e
    have ec := congrArg (fun t => t.items.card) (TwoTree.agg.inj e)
    change (twoEval (onePair si.1 nr.1)).items.card = (twoEval niceParts.1).items.card at ec
    rw [twoCard.2.1,niceCard.1] at ec
    omega
  · rintro ⟨si,sj,nr,ta,b,i,h⟩
    have e := twoEq_eval ((niceVerify_event _ _ _ _ _).1 h).2.1
    change TwoTree.agg (twoEval (twoUnion (twoUnion (onePair si.1 nr.1) (onePair sj.1 nr.1)) ta.1)) = TwoTree.agg (twoEval niceParts.1) at e
    have ec := congrArg (fun t => t.items.card) (TwoTree.agg.inj e)
    change (twoEval (twoUnion (twoUnion (onePair si.1 nr.1) (onePair sj.1 nr.1)) ta.1)).items.card = (twoEval niceParts.1).items.card at ec
    simp only [twoCard.1,twoCard.2.1,niceCard.1] at ec
    have ht := twoItems_pos (twoEval ta.1)
    omega
  · rintro ⟨a,mi,pki,nr,mj,pkj,tm,i,h⟩
    have e := twoEq_eval ((niceVerify_event _ _ _ _ _).1 h).2.2.1
    change twoEval (twoUnion (twoUnion (onePair mi.1 (onePair pki.1 nr.1)) (onePair mj.1 (onePair pkj.1 nr.1))) tm.1) = twoEval niceKeys.1 at e
    have ec := congrArg (fun t => t.items.card) e
    change (twoEval (twoUnion (twoUnion (onePair mi.1 (onePair pki.1 nr.1)) (onePair mj.1 (onePair pkj.1 nr.1))) tm.1)).items.card = (twoEval niceKeys.1).items.card at ec
    simp only [twoCard.1,twoCard.2.1,niceCard.2] at ec
    have ht := twoItems_pos (twoEval tm.1)
    omega

theorem niceReceives_event : ∀ (s : Term) (i : String) (θ : Valuation thy.sig), (Formula.act (oneF "GlacierReceives" [s]) i).sat thy.equations thy.sig (Trace.ofLists niceTrace) θ → θ.time i = 8 ∨ θ.time i = 14 := by
  intro s i θ h
  obtain ⟨k,ht,acts,hget,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
  have hn := congrArg FactSymbol.name he.1
  change "GlacierReceives" = g.symbol.name at hn
  rcases niceGlacier_locations _ _ _ hget hg (Or.inl hn.symm) with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · left; rw [Valuation.time_of_eq ht]; grind
  · right; rw [Valuation.time_of_eq ht]; grind

theorem niceRightName_event : ∀ (s a : Term) (i : String) (θ : Valuation thy.sig), (Formula.act (oneF "GlacierRightName" [s,a]) i).sat thy.equations thy.sig (Trace.ofLists niceTrace) θ → ∃ b : Bool, EqE thy.equations thy.sig (s.subst θ.1) (niceDS b).1 ∧ EqE thy.equations thy.sig (a.subst θ.1) oneA := by
  intro s a i θ h
  obtain ⟨k,ht,acts,hget,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
  have hn := congrArg FactSymbol.name he.1
  change "GlacierRightName" = g.symbol.name at hn
  rcases niceGlacier_locations _ _ _ hget hg (Or.inr (Or.inr hn.symm)) with ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · simp [oneGlacier] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [Fact.EqE,oneF] at he
    exact ⟨false,he⟩
  · simp [niceGlacier] at hg
    rcases hg with rfl | rfl | rfl <;> simp [Fact.EqE,oneF] at he
    exact ⟨true,he⟩

theorem niceRightMessage_event : ∀ (s m : Term) (i : String) (θ : Valuation thy.sig), (Formula.act (oneF "GlacierRightMessage" [s,m]) i).sat thy.equations thy.sig (Trace.ofLists niceTrace) θ → ∃ b : Bool, EqE thy.equations thy.sig (s.subst θ.1) (niceDS b).1 ∧ EqE thy.equations thy.sig (m.subst θ.1) (niceMsg b).1 := by
  intro s m i θ h
  obtain ⟨k,ht,acts,hget,g,hg,he⟩ := (Formula.sat_act _ _ _ _ _ _).1 h
  have hn := congrArg FactSymbol.name he.1
  change "GlacierRightMessage" = g.symbol.name at hn
  rcases niceGlacier_locations _ _ _ hget hg (Or.inr (Or.inl hn.symm)) with ⟨rfl,hg⟩ | ⟨rfl,hg⟩
  · simp [oneGlacier] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp [Fact.EqE,oneF] at he
    exact ⟨false,he⟩
  · simp [niceGlacier] at hg
    rcases hg with rfl | rfl | rfl <;> simp [Fact.EqE,oneF] at he
    exact ⟨true,he⟩

theorem niceAdmissible : thy.Admissible (Trace.ofLists niceTrace) := by
  intro ρ hρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
  rcases hρ with h | rfl | rfl | rfl | rfl | h | h | h | h | h | h | h
  all_goals first
    | exact niceRestr_secure
    | exact niceRestr_signature
    | exact niceRestr_message
    | exact niceRestr_vacuous ρ (by tauto)
    | exact niceRestr_indices ρ (by tauto)
    | (intro θ a b c d i j h; rcases h with ⟨h1,h2⟩; exact ((niceVerify_event _ _ _ _ _).1 h1).2.2.2.trans (((niceVerify_event _ _ _ _ _).1 h2).2.2.2.symm))

def ngTrace : List (List Fact) := [[],oneReg,[],oneSensor] ++ List.replicate 19 [] ++ [[kFact twoWire],[],[],[],twoVerify]

def ngBg : List Fact := [oneF "Ltk" [oneA,oneSk] true, oneF "Pk" [oneA,onePk oneSk] true, oneF "Out" [onePk oneSk]]

def ngMid : Dom thy.sig .msg := oneDPair twoDA oneDS

def ngWire1 := oneDPair oneDM ngMid

def ngWire2 := oneDPair twoDSig (twoDUnion (twoDName true) (twoDName false))

def ngRename (e : Equiv.Perm Rat) (t : Term) : Term :=
  match t with
  | .const (.time q) => tp (e q)
  | _ => t

def ngFormula : Formula → Prop
  | .act f _ => f.symbol.name = "VerifyAgg" ∨ f.symbol.name = "RegisterHonestKey"
  | .eq .. => True
  | .and a b | .or a b | .imp a b => ngFormula a ∧ ngFormula b
  | .not a | .all _ a | .ex _ a => ngFormula a
  | _ => False

theorem ngPrefixRun : Run thy.equations thy.sig thy.protocol (ngBg ++ [kFact oneWire1]) [[],oneReg,[],oneSensor,[]] [oneM,oneSk] := by
  have r0 : Run thy.equations thy.sig thy.protocol [] [] [] := .nil
  have r1 : Run thy.equations thy.sig thy.protocol [frFact oneSk] [[]] [oneSk] := Run.freshValue "oneKey" r0 (by simp)
  have r2 : Run thy.equations thy.sig thy.protocol ngBg [[],oneReg] [oneSk] := by
    apply Run.step_exact rule_Register_pk (Subst.ofList [(⟨"ltkA",.fresh⟩,oneSk),(⟨"A",.pub⟩,oneA)]) [] r1
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,oneA]) | rfl | decide
  have r3 : Run thy.equations thy.sig thy.protocol (ngBg ++ [frFact oneM]) [[],oneReg,[]] [oneM,oneSk] := Run.freshValue "oneMeasurement" r2 (by decide)
  have r4 : Run thy.equations thy.sig thy.protocol (ngBg ++ [oneF "Out" [oneWire1]]) [[],oneReg,[],oneSensor] [oneM,oneSk] := by
    apply Run.step_exact rule_Sensor_send (Subst.ofList [(⟨"Sensor",.pub⟩,oneA),(⟨"sk",.fresh⟩,oneSk),(⟨"measurement",.fresh⟩,oneM),(⟨"Valley",.pub⟩,.const (.pub "oneValley"))]) ngBg r3
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,oneM,oneA]) | rfl | decide
  apply Run.step_exact MD.out (Subst.ofList [(⟨"x.0",.msg⟩,oneWire1)]) ngBg r4 (Theory.md_mem_allRules (MD.out_mem _))
  all_goals first | exact Subst.valuation_ofList _ (by simp [oneWire1,onePair,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide

noncomputable def ngTerm : Term → Bool :=
  Term.rec (motive_1 := fun _ => Bool) (motive_2 := fun _ => Bool)
    (fun _ => true) (fun v => v.sort != .temp) (fun _ _ ih => ih) true (fun _ _ a b => a && b)

def ngSafe : Formula → Prop
  | .act f _ => f.args.all ngTerm = true ∧ (f.symbol.name = "VerifyAgg" ∨ f.symbol.name = "RegisterHonestKey")
  | .eq t u => ngTerm t = true ∧ ngTerm u = true
  | .and a b | .or a b | .imp a b => ngSafe a ∧ ngSafe b
  | .not a | .all _ a | .ex _ a => ngSafe a
  | _ => True

theorem ngFnUnary : ∀ {S tr ns} (r : Run thy.equations thy.sig thy.protocol S tr ns) (name : String) (hf : ⟨name,1⟩ ∈ thy.sig.symbols) (a b : Dom thy.sig .msg), kFact a.1 ∈ S → EqE thy.equations thy.sig b.1 (.app ⟨name,1⟩ [a.1]) → Run thy.equations thy.sig thy.protocol (S ++ [kFact b.1]) (tr ++ [[]]) ns := by
  intro S tr ns r name hf a b ha he
  let σ := Subst.ofList [(⟨"x.0",.msg⟩,a.1)]
  have hσ : σ.valuation thy.sig := Subst.valuation_ofList _ (by simpa using (show a.1.isGround = true ∧ a.1.wellSorted thy.sig ∧ a.1.sort ≼ .msg from ⟨a.2.1.2,a.2.2,a.2.1.1⟩))
  let ρ : Rule := ⟨"MD_" ++ name, {kFact a.1}, 0, {kFact b.1}⟩
  have heq : ρ.EqE thy.equations thy.sig ((MD.fn ⟨name,1⟩).subst σ) := by
    refine ⟨rfl, FactMultiset.EqE.refl _ _ _, FactMultiset.EqE.refl _ _ _, ?_⟩
    exact FactMultiset.EqE.of_forall2 (A := [kFact b.1]) (B := [kFact (.app ⟨name,1⟩ [a.1])]) (.cons ⟨rfl,.cons he .nil⟩ .nil)
  refine Run.step_modE (MD.fn ⟨name,1⟩) σ ρ S r (Theory.md_mem_allRules (MD.fn_mem hf)) hσ heq ?_ ?_ rfl rfl ?_ ?_
  · change (S : Multiset Fact) = 0 + ↑S
    simp
  · intro p hp _
    change p ∈ ({kFact a.1} : Multiset Fact) at hp
    rw [Multiset.mem_singleton] at hp
    simpa [hp] using ha
  · intro c hc
    change c ∈ ({kFact b.1} : Multiset Fact) at hc
    rw [Multiset.mem_singleton] at hc
    subst c
    change "K" ≠ "Fr"
    decide
  · simp [ρ, Rule.isGround, FactMultiset.isGround, Fact.isGround, kFact, a.2.1.2, b.2.1.2]

theorem ngFnBinary : ∀ {S tr ns} (r : Run thy.equations thy.sig thy.protocol S tr ns) (name : String) (hf : ⟨name,2⟩ ∈ thy.sig.symbols) (a b : Dom thy.sig .msg), kFact a.1 ∈ S → kFact b.1 ∈ S → Run thy.equations thy.sig thy.protocol (S ++ [kFact (.app ⟨name,2⟩ [a.1,b.1])]) (tr ++ [[]]) ns := by
  intro S tr ns r name hf a b ha hb
  let σ := Subst.ofList [(⟨"x.0",.msg⟩,a.1),(⟨"x.1",.msg⟩,b.1)]
  have hσ : σ.valuation thy.sig := Subst.valuation_ofList _ (by simpa using And.intro ⟨a.2.1.2,a.2.2,a.2.1.1⟩ ⟨b.2.1.2,b.2.2,b.2.1.1⟩)
  refine Run.step_exact (MD.fn ⟨name,2⟩) σ S r (Theory.md_mem_allRules (MD.fn_mem hf)) hσ ?_ ?_ rfl rfl ?_
  · change (S : Multiset Fact) = 0 + ↑S
    simp
  · intro p hp _
    change p ∈ ([kFact (.var ⟨"x.0",.msg⟩),kFact (.var ⟨"x.1",.msg⟩)] : List Fact) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  · intro c hc
    change c ∈ ({kFact (.app ⟨name,2⟩ (MD.args 2))} : Multiset Fact) at hc
    rw [Multiset.mem_singleton] at hc
    subst c
    change "K" ≠ "Fr"
    decide

theorem ngProjection : ∀ (a b : Dom thy.sig .msg), EqE thy.equations thy.sig a.1 (.app ⟨"fst",1⟩ [onePair a.1 b.1]) ∧ EqE thy.equations thy.sig b.1 (.app ⟨"snd",1⟩ [onePair a.1 b.1]) := by
  intro a b
  let x : Term := .var ⟨"x.1",.msg⟩
  let y : Term := .var ⟨"x.2",.msg⟩
  let σ := Subst.ofList [(⟨"x.1",.msg⟩,a.1),(⟨"x.2",.msg⟩,b.1)]
  have hw : σ.wellSorted thy.sig := Subst.wellSorted_ofList _ (by simpa using And.intro ⟨a.2.2,a.2.1.1⟩ ⟨b.2.2,b.2.1.1⟩)
  constructor
  · exact (EqE.ax ⟨.app ⟨"fst",1⟩ [onePair x y], x⟩ σ (by simp [thy,x,y,onePair]) (by simp [Equation.wellSorted,thy,onePair,x,y,Term.wellSorted]) hw).symm
  · exact (EqE.ax ⟨.app ⟨"snd",1⟩ [onePair x y], y⟩ σ (by simp [thy,x,y,onePair]) (by simp [Equation.wellSorted,thy,onePair,x,y,Term.wellSorted]) hw).symm

def ngRelated (e : Equiv.Perm Rat) (θ θ' : Valuation thy.sig) : Prop :=
  (∀ v : Var, v.sort ≠ .temp → θ.1 v = θ'.1 v) ∧ ∀ i, θ'.time i = e (θ.time i)

def ngClock : Equiv.Perm Rat := Equiv.swap 28 18

theorem ngTransportTerm : ∀ (σ τ : Subst), (∀ v : Var, v.sort ≠ .temp → σ v = τ v) → ∀ t, ngTerm t = true → t.subst σ = t.subst τ := by
  intro σ τ h
  refine Term.rec (motive_1 := fun t => ngTerm t = true → t.subst σ = t.subst τ)
    (motive_2 := fun ts => ts.all ngTerm = true → ts.map (Term.subst σ) = ts.map (Term.subst τ)) ?_ ?_ ?_ ?_ ?_
  · intro c _; rfl
  · intro v hv
    change σ v = τ v
    apply h
    intro e
    change (v.sort != TSort.temp) = true at hv
    simp [e] at hv
  · intro f ts ih ht
    simp only [Term.subst_app']
    apply congrArg _
    apply ih
    have hh : ∀ xs : List Term, ngTerm (.app f xs) = xs.all ngTerm := by
      intro xs
      induction xs with
      | nil => rfl
      | cons t xs hxs =>
        change (ngTerm t && ngTerm (.app f xs)) = (ngTerm t && xs.all ngTerm)
        rw [hxs]
    rwa [← hh]
  · intro _; rfl
  · intro t ts iht ihs ht
    simp only [List.all_cons, Bool.and_eq_true] at ht
    simp only [List.map_cons, iht ht.1, ihs ht.2]

theorem ngExistsRelated : ∀ (e : Equiv.Perm Rat) (θ : Valuation thy.sig), ∃ θ', ngRelated e θ θ' := by
  intro e θ
  let σ : Subst := fun v => if v.sort = .temp then tp (e (θ.time v.name)) else θ.1 v
  have hσ : σ.valuation thy.sig := by
    constructor
    · intro v; by_cases hv : v.sort = .temp
      · simp [σ,hv,tp]
      · simpa [σ,hv] using θ.2.1 v
    · intro v; by_cases hv : v.sort = .temp
      · simp [σ,hv,tp]
      · simpa [σ,hv] using θ.2.2 v
  refine ⟨⟨σ,hσ⟩, ?_, ?_⟩
  · intro v hv; simp [σ,hv]
  · intro i; exact Valuation.time_of_eq (rfl : σ ⟨i,.temp⟩ = tp (e (θ.time i)))

theorem ngRelatedSymm : ∀ {e θ θ'}, ngRelated e θ θ' → ngRelated e.symm θ' θ := by
  intro e θ θ' h
  exact ⟨fun v hv => (h.1 v hv).symm, fun i => by rw [h.2 i]; simp⟩

theorem ngFreshKnown : ∀ {S tr ns} (r : Run thy.equations thy.sig thy.protocol S tr ns) (n : String), Term.const (.fresh n) ∉ ns → Run thy.equations thy.sig thy.protocol (S ++ [kFact (.const (.fresh n))]) (tr ++ [[],[]]) (.const (.fresh n) :: ns) := by
  intro S tr ns r n hn
  let a := Term.const (.fresh n)
  let σ := Subst.ofList [(⟨"x.0",.fresh⟩,a)]
  have hσ : σ.valuation thy.sig := Subst.valuation_ofList _ (by simp [a])
  have r' := Run.freshValue n r hn
  rw [show ([[],[]] : List (List Fact)) = [[]] ++ [[]] from rfl, ← List.append_assoc]
  refine Run.step_exact MD.fresh σ S r' (Theory.md_mem_allRules (MD.fresh_mem _)) hσ ?_ ?_ rfl rfl
  · change (↑(S ++ [frFact a]) : Multiset Fact) = {frFact a} + ↑S
    rw [← Multiset.coe_add, Multiset.coe_singleton, Multiset.add_comm]
  · intro p hp hpp
    change p ∈ ({frFact (MD.x 0 .fresh)} : Multiset Fact) at hp
    rw [Multiset.mem_singleton] at hp
    subst p
    contradiction

theorem ngRelatedUpdate : ∀ {e θ θ'}, ngRelated e θ θ' → ∀ (v : Var) (u : Dom thy.sig v.sort), ∃ u' : Dom thy.sig v.sort, ngRelated e (θ.upd v u) (θ'.upd v u') := by
  intro e θ θ' h v u
  obtain ⟨n,s⟩ := v
  by_cases hs : s = .temp
  · subst s
    obtain ⟨q,hq⟩ := u.2.1
    refine ⟨twoTime (e q), ?_, ?_⟩
    · intro v hv
      have hn : v ≠ ⟨n,.temp⟩ := fun he => hv (congrArg Var.sort he)
      simpa [Valuation.upd_val,hn] using h.1 v hv
    · intro i
      by_cases hi : i = n
      · subst i
        rw [Valuation.time_of_eq (show (θ.upd ⟨n,.temp⟩ u).1 ⟨n,.temp⟩ = tp q by simpa [tp] using hq)]
        exact Valuation.time_of_eq (by simp [twoTime])
      · have hn : (⟨i,.temp⟩ : Var) ≠ ⟨n,.temp⟩ := fun he => hi (congrArg Var.name he)
        have ht : (θ.upd ⟨n,.temp⟩ u).time i = θ.time i := Valuation.time_of_eq (by simpa [hn] using θ.temp_eq i)
        have ht' : (θ'.upd ⟨n,.temp⟩ (twoTime (e q))).time i = θ'.time i := Valuation.time_of_eq (by simpa [hn] using θ'.temp_eq i)
        rw [ht,ht',h.2]
  · refine ⟨u, ?_, ?_⟩
    · intro v hv
      by_cases hn : v = ⟨n,s⟩ <;> simp [hn, h.1 v hv]
    · intro i
      have hn : (⟨i,.temp⟩ : Var) ≠ ⟨n,s⟩ := fun he => hs (congrArg Var.sort he).symm
      have ht : (θ.upd ⟨n,s⟩ u).time i = θ.time i := Valuation.time_of_eq (by simpa [hn] using θ.temp_eq i)
      have ht' : (θ'.upd ⟨n,s⟩ u).time i = θ'.time i := Valuation.time_of_eq (by simpa [hn] using θ'.temp_eq i)
      rw [ht,ht',h.2]

theorem ngRelatedUpdateRev : ∀ {e θ θ'}, ngRelated e θ θ' → ∀ (v : Var) (u' : Dom thy.sig v.sort), ∃ u : Dom thy.sig v.sort, ngRelated e (θ.upd v u) (θ'.upd v u') := by
  intro e θ θ' h v u'
  obtain ⟨u,hu⟩ := ngRelatedUpdate (ngRelatedSymm h) v u'
  exact ⟨u, by simpa using ngRelatedSymm hu⟩

theorem ngLocations : ∀ (isNew : Bool) (k : Nat) (g : Fact), (g.symbol.name = "VerifyAgg" ∨ g.symbol.name = "RegisterHonestKey") → ((∃ acts, (if isNew then ngTrace else twoTrace)[k]? = some acts ∧ g ∈ acts) ↔ (k = 1 ∧ g ∈ oneReg) ∨ (k = (if isNew then 27 else 17) ∧ g ∈ twoVerify)) := by
  intro isNew k g hg
  cases isNew <;> simp only [Bool.false_eq_true, Bool.true_eq, if_true, if_false]
  all_goals constructor
  · rintro ⟨acts,hget,hmem⟩
    have hk : k < 18 := (List.getElem?_eq_some_iff.1 hget).1
    have hkk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 := by omega
    rcases hkk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [twoTrace] at hget <;> subst acts <;> simp_all [oneSensor,oneGlacier,twoGlacier,oneF,kFact] <;>
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp at hg
  · rintro (⟨rfl,hm⟩ | ⟨rfl,hm⟩)
    · exact ⟨oneReg,rfl,hm⟩
    · exact ⟨twoVerify,rfl,hm⟩
  · rintro ⟨acts,hget,hmem⟩
    have hk : k < 28 := (List.getElem?_eq_some_iff.1 hget).1
    have hkk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 ∨ k=27 := by omega
    rcases hkk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ngTrace] at hget <;> subst acts <;> simp_all [oneSensor,oneF,kFact] <;>
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp at hg
  · rintro (⟨rfl,hm⟩ | ⟨rfl,hm⟩)
    · exact ⟨oneReg,rfl,hm⟩
    · exact ⟨twoVerify,rfl,hm⟩

theorem ngTransportFact : ∀ {f : Fact} {θ θ' : Valuation thy.sig}, (∀ v : Var, v.sort ≠ .temp → θ.1 v = θ'.1 v) → f.args.all ngTerm = true → f.subst θ.1 = f.subst θ'.1 := by
  intro f θ θ' h hf
  cases f with
  | mk s xs =>
    unfold Fact.subst
    congr 1
    apply List.map_congr_left
    intro t ht
    exact ngTransportTerm _ _ h t (List.all_eq_true.1 hf t ht)

theorem ngPrepared : ∃ S, Run thy.equations thy.sig thy.protocol S ([[],oneReg,[],oneSensor] ++ List.replicate 19 []) [twoI,oneI,oneM,oneSk] ∧ kFact twoWire ∈ S ∧ oneF "Pk" [oneA,onePk oneSk] true ∈ S := by
  have r5 := ngPrefixRun
  have r6 := ngFnUnary r5 "fst" (by simp [thy]) ngWire1 oneDM (by decide) (ngProjection oneDM ngMid).1
  have r7 := ngFnUnary r6 "snd" (by simp [thy]) ngWire1 ngMid (by decide) (ngProjection oneDM ngMid).2
  have r8 := ngFnUnary r7 "snd" (by simp [thy]) ngMid oneDS (by decide) (ngProjection twoDA oneDS).2
  have r9 := ngFnUnary r8 "fst" (by simp [thy]) ngMid twoDA (by decide) (ngProjection twoDA oneDS).1
  have r11 := ngFreshKnown r9 "oneIndex" (by decide)
  have r13 := ngFreshKnown r11 "twoIndex" (by decide)
  have r14 := ngFnBinary r13 "pair" (by simp [thy]) twoDA (twoDI true) (by decide) (by decide)
  have r15 := ngFnBinary r14 "pair" (by simp [thy]) twoDA (twoDI false) (by decide) (by decide)
  have r16 := ngFnBinary r15 "pair" (by simp [thy]) oneDM (oneDPair twoDA (twoDI true)) (by decide) (by decide)
  have r17 := ngFnBinary r16 "pair" (by simp [thy]) oneDM (oneDPair twoDA (twoDI false)) (by decide) (by decide)
  have r18 := ngFnBinary r17 "pair" (by simp [thy]) oneDS (twoDI true) (by decide) (by decide)
  have r19 := ngFnBinary r18 "pair" (by simp [thy]) oneDS (twoDI false) (by decide) (by decide)
  have r20 := ngFnBinary r19 "union" (by simp [thy]) (twoDName true) (twoDName false) (by decide) (by decide)
  have r21 := ngFnBinary r20 "union" (by simp [thy]) (twoDPart true) (twoDPart false) (by decide) (by decide)
  have r22 := ngFnUnary r21 "agg" (by simp [thy]) (twoDUnion (twoDPart true) (twoDPart false)) twoDSig (by decide) (.refl _)
  have r23 := ngFnBinary r22 "pair" (by simp [thy]) twoDSig (twoDUnion (twoDName true) (twoDName false)) (by decide) (by decide)
  exact ⟨_,r23,by decide,by decide⟩

theorem ngActionView : ∀ (isNew : Bool) (f : Fact) (i : String) (θ : Valuation thy.sig), (f.symbol.name = "VerifyAgg" ∨ f.symbol.name = "RegisterHonestKey") → ((Formula.act f i).sat thy.equations thy.sig (Trace.ofLists (if isNew then ngTrace else twoTrace)) θ ↔ (θ.time i = 2 ∧ ∃ g ∈ oneReg, Fact.EqE thy.equations thy.sig (f.subst θ.1) g) ∨ (θ.time i = (if isNew then 28 else 18) ∧ ∃ g ∈ twoVerify, Fact.EqE thy.equations thy.sig (f.subst θ.1) g)) := by
  intro b f i θ hf
  rw [Formula.sat_act]
  have hconv : (↑(if b then 27 else 17 : Nat) : Rat) + 1 = (if b then 28 else 18) := by cases b <;> simp <;> grind
  have h2 : (↑(1 : Nat) : Rat) + 1 = 2 := by simp; grind
  constructor
  · rintro ⟨k,ht,acts,hget,g,hg,he⟩
    have ht' := Valuation.time_of_eq ht
    have hgn : g.symbol.name = f.symbol.name := congrArg FactSymbol.name he.1.symm
    rcases (ngLocations b k g (by rwa [hgn])).1 ⟨acts,hget,hg⟩ with ⟨rfl,hm⟩ | ⟨rfl,hm⟩
    · exact .inl ⟨ht'.trans h2,g,hm,he⟩
    · exact .inr ⟨ht'.trans hconv,g,hm,he⟩
  · rintro (⟨ht,g,hg,he⟩ | ⟨ht,g,hg,he⟩)
    · have hgn : g.symbol.name = f.symbol.name := congrArg FactSymbol.name he.1.symm
      obtain ⟨acts,hget,hm⟩ := (ngLocations b 1 g (by rwa [hgn])).2 (.inl ⟨rfl,hg⟩)
      exact ⟨1,by rw [Valuation.temp_eq,ht,h2],acts,hget,g,hm,he⟩
    · have hgn : g.symbol.name = f.symbol.name := congrArg FactSymbol.name he.1.symm
      obtain ⟨acts,hget,hm⟩ := (ngLocations b (if b then 27 else 17) g (by rwa [hgn])).2 (.inr ⟨rfl,hg⟩)
      exact ⟨_,by rw [Valuation.temp_eq,ht,hconv],acts,hget,g,hm,he⟩

theorem ngFormulaTransport : (∀ f i θ θ', ngRelated ngClock θ θ' → ngSafe (.act f i) → ((Formula.act f i).sat thy.equations thy.sig (Trace.ofLists ngTrace) θ ↔ (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists twoTrace) θ')) → ∀ (φ : Formula), ngSafe φ → ngFormula φ → ∀ θ θ', ngRelated ngClock θ θ' → (φ.sat thy.equations thy.sig (Trace.ofLists ngTrace) θ ↔ φ.sat thy.equations thy.sig (Trace.ofLists twoTrace) θ') := by
  intro hAtom φ
  induction φ with
  | act f i => exact fun hs _ θ θ' h => hAtom f i θ θ' h hs
  | top | bot | tplt | tpeq => intro _ hf; contradiction
  | eq t u =>
    intro hs _ θ θ' h
    change ngTerm t = true ∧ ngTerm u = true at hs
    simp only [Formula.sat, ngTransportTerm _ _ h.1 t hs.1, ngTransportTerm _ _ h.1 u hs.2]
  | not a ih => intro hs hf θ θ' h; exact not_congr (ih hs hf θ θ' h)
  | and a b ia ib => intro hs hf θ θ' h; exact and_congr (ia hs.1 hf.1 θ θ' h) (ib hs.2 hf.2 θ θ' h)
  | or a b ia ib => intro hs hf θ θ' h; exact or_congr (ia hs.1 hf.1 θ θ' h) (ib hs.2 hf.2 θ θ' h)
  | imp a b ia ib => intro hs hf θ θ' h; exact imp_congr (ia hs.1 hf.1 θ θ' h) (ib hs.2 hf.2 θ θ' h)
  | all v a ih =>
    intro hs hf θ θ' h
    constructor
    · intro hh u'
      obtain ⟨u,hu⟩ := ngRelatedUpdateRev h v u'
      exact (ih hs hf _ _ hu).1 (hh u)
    · intro hh u
      obtain ⟨u',hu⟩ := ngRelatedUpdate h v u
      exact (ih hs hf _ _ hu).2 (hh u')
  | ex v a ih =>
    intro hs hf θ θ' h
    constructor
    · rintro ⟨u,hh⟩
      obtain ⟨u',hu⟩ := ngRelatedUpdate h v u
      exact ⟨u',(ih hs hf _ _ hu).1 hh⟩
    · rintro ⟨u',hh⟩
      obtain ⟨u,hu⟩ := ngRelatedUpdateRev h v u'
      exact ⟨u,(ih hs hf _ _ hu).2 hh⟩

theorem ngDone : lemma_executable_twoSignatures_No_Glacier.holds thy.equations thy.sig (Trace.ofLists ngTrace) := by
  intro θ
  unfold lemma_executable_twoSignatures_No_Glacier
  refine ⟨oneDS,oneDS,twoDI true,twoDI false,oneDM,oneDM,oneDPk oneDK,oneDPk oneDK,twoTime 28,?_,twoTime 2,twoTime 2,⟨?_,?_⟩,?_⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨27,show tp 28 = tp ((27 : Nat) + 1) by simp; grind,twoVerify,rfl,oneF "Done" [twoSig,twoKeys],by simp [twoVerify], Fact.EqE.refl _ _ _⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨1,show tp 2 = tp ((1 : Nat) + 1) by simp; grind,oneReg,rfl,oneF "RegisterHonestKey" [onePk oneSk],by simp [oneReg], Fact.EqE.refl _ _ _⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨1,show tp 2 = tp ((1 : Nat) + 1) by simp; grind,oneReg,rfl,oneF "RegisterHonestKey" [onePk oneSk],by simp [oneReg], Fact.EqE.refl _ _ _⟩
  · rintro ⟨j,hj⟩
    obtain ⟨k,_,acts,hget,g,hmem,he⟩ := (Formula.sat_act _ _ _ _ _ _).1 hj
    have hacts := List.mem_of_getElem? hget
    have hm : acts ∈ ([[],oneReg,oneSensor,[kFact twoWire],twoVerify] : List (List Fact)) := by
      simp [ngTrace,List.mem_replicate] at hacts
      simp
      tauto
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      simp [oneReg,oneSensor,twoVerify] at hmem <;>
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;>
      simp [Fact.EqE,oneF,kFact] at he

theorem ngRestrictionsSafe : ∀ ρ ∈ thy.restrictions, ngSafe ρ ∧ ngFormula ρ := by
  intro ρ hρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
  rcases hρ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [restriction_Verification_Correctness_morePrecise,restriction_Verification_Secure,restriction_Consistency,restriction_OneSignaturePerMessageKeyPair,restriction_OneMessageKeyPairPerSignature,restriction_Verification_Secure_OneSignature,restriction_OneSignaturePerMessageKeyPair_OneSignature,restriction_OneMessageKeyPairPerSignature_OneSignature,restriction_NumbersSignatureUnique,restriction_NumbersMessageUnique,restriction_NumbersSignatureUnique_TwoSignatures,restriction_NumbersMessageUnique_TwoSignatures,ngSafe,ngFormula] <;> decide

theorem ngRun : ∃ S ns, Run thy.equations thy.sig thy.protocol S ngTrace ns := by
  obtain ⟨S,r,hk,hpk⟩ := ngPrepared
  let tr := [[],oneReg,[],oneSensor] ++ List.replicate 19 []
  let ns := [twoI,oneI,oneM,oneSk]
  let pk := oneF "Pk" [oneA,onePk oneSk] true
  let inn := oneF "In" [twoWire]
  let σ := Subst.ofList [(⟨"x.0",.msg⟩,twoWire)]
  have hσ : σ.valuation thy.sig := Subst.valuation_ofList _ (by simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq]; exact ⟨ngWire2.2.1.2,ngWire2.2.2,ngWire2.2.1.1⟩)
  have r24 : Run thy.equations thy.sig thy.protocol (S ++ [inn]) (tr ++ [[kFact twoWire]]) ns := by
    refine Run.step_exact MD.inn σ S r (Theory.md_mem_allRules (MD.inn_mem _)) hσ ?_ ?_ rfl rfl
    · change (S : Multiset Fact) = 0 + ↑S; simp
    · intro p hp _
      have hp' : p = kFact (MD.x 0) := Multiset.mem_singleton.1 hp
      subst p
      exact hk
  let vr := oneF "ValleyReceivedAggregation" [twoSig,twoNames]
  have r25 : Run thy.equations thy.sig thy.protocol (S ++ [vr]) (tr ++ [[kFact twoWire],[]]) ns := by
    apply Run.step_exact rule_Valley_Receives_aggregation (Subst.ofList [(⟨"aggregation",.msg⟩,twoSig),(⟨"messagesAndNames",.msg⟩,twoNames)]) S r24 (Theory.mem_allRules_of_mem (by simp [thy]))
    · exact Subst.valuation_ofList _ (by simp [twoSig,oneAgg,twoParts,twoNames,twoUnion,twoPart,twoName,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted])
    · change (↑(S ++ [inn]) : Multiset Fact) = {inn} + ↑S
      rw [← Multiset.coe_add,Multiset.coe_singleton,Multiset.add_comm]
    · intro p hp hper
      have hp' : p = oneF "In" [onePair (.var ⟨"aggregation",.msg⟩) (.var ⟨"messagesAndNames",.msg⟩)] := Multiset.mem_singleton.1 hp
      subst p
      contradiction
    · rfl
    · rfl
  let σ3 := Subst.ofList [(⟨"aggregation",.msg⟩,twoSig),(⟨"Sensor_1",.pub⟩,oneA),(⟨"m1",.msg⟩,oneM),(⟨"index_1",.msg⟩,oneI),(⟨"pk1",.msg⟩,onePk oneSk),(⟨"restMessagesAndNames",.msg⟩,twoName twoI)]
  let ri := rule_Valley_LookupKey_first.subst σ3
  let ρ := { ri with prems := ([vr,pk] : List Fact) }
  have hrEq : ρ.EqE thy.equations thy.sig ri := by
    refine ⟨rfl,?_,FactMultiset.EqE.refl _ _ _,FactMultiset.EqE.refl _ _ _⟩
    let vr' := oneF "ValleyReceivedAggregation" [twoSig,twoUnion (twoName oneI) (twoName twoI)]
    change FactMultiset.EqE thy.equations thy.sig ([vr,pk] : List Fact) ([vr',pk] : List Fact)
    exact FactMultiset.EqE.of_forall2 (.cons ⟨rfl,.cons (.refl _) (.cons (twoSwap (twoDName true) (twoDName false)) .nil)⟩ (.cons (Fact.EqE.refl _ _ _) .nil))
  have hσ3 : σ3.valuation thy.sig := Subst.valuation_ofList _ (by simp [twoSig,oneAgg,twoParts,twoUnion,twoPart,twoName,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,onePk,thy,Term.wellSorted])
  let lk := oneF "ValleyLookupKey" [twoKey oneI,twoSig,twoName twoI]
  have r26 : Run thy.equations thy.sig thy.protocol (S ++ [lk]) (tr ++ [[kFact twoWire],[],[]]) ns := by
    refine Run.step_modE rule_Valley_LookupKey_first σ3 ρ S r25 (Theory.mem_allRules_of_mem (by simp [thy])) hσ3 hrEq ?_ ?_ rfl rfl
    · change (↑(S ++ [vr]) : Multiset Fact) = {vr} + ↑S
      rw [← Multiset.coe_add,Multiset.coe_singleton,Multiset.add_comm]
    · intro p hp hper
      change p ∈ ([vr,pk] : List Fact) at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · contradiction
      · exact List.mem_append_left _ hpk
  let kl := oneF "ValleyKeysLookedUp" [twoKeys,twoSig]
  have r27 : Run thy.equations thy.sig thy.protocol (S ++ [kl]) (tr ++ [[kFact twoWire],[],[],[]]) ns := by
    apply Run.step_exact rule_Valley_LookupKey_last (Subst.ofList [(⟨"aggregation",.msg⟩,twoSig),(⟨"Sensor_n",.pub⟩,oneA),(⟨"m_n",.msg⟩,oneM),(⟨"index_n",.msg⟩,twoI),(⟨"pk_n",.msg⟩,onePk oneSk),(⟨"messagesAndKeys",.msg⟩,twoKey oneI)]) S r26 (Theory.mem_allRules_of_mem (by simp [thy]))
    · exact Subst.valuation_ofList _ (by simp [twoSig,oneAgg,twoParts,twoUnion,twoPart,twoKey,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,onePk,thy,Term.wellSorted])
    · change (↑(S ++ [lk]) : Multiset Fact) = {lk} + ↑S
      rw [← Multiset.coe_add,Multiset.coe_singleton,Multiset.add_comm]
    · intro p hp hper
      change p ∈ ([oneF "ValleyLookupKey" [.var ⟨"messagesAndKeys",.msg⟩,.var ⟨"aggregation",.msg⟩,onePair (.var ⟨"m_n",.msg⟩) (onePair (.var ⟨"Sensor_n",.pub⟩) (.var ⟨"index_n",.msg⟩))],oneF "Pk" [.var ⟨"Sensor_n",.pub⟩,.var ⟨"pk_n",.msg⟩] true] : List Fact) at hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · contradiction
      · exact List.mem_append_left _ hpk
    · rfl
    · rfl
  let vd := oneF "AggIsVerified" [twoSig,twoKeys,.const (.pub "Hurrrah")]
  refine ⟨S ++ [vd],ns,?_⟩
  apply Run.step_exact rule_Valley_verifies (Subst.ofList [(⟨"aggregation",.msg⟩,twoSig),(⟨"messagesAndKeys",.msg⟩,twoKeys)]) S r27 (Theory.mem_allRules_of_mem (by simp [thy]))
  · exact Subst.valuation_ofList _ (by simp [twoSig,oneAgg,twoParts,twoKeys,twoUnion,twoPart,twoKey,twoI,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,onePk,thy,Term.wellSorted])
  · change (↑(S ++ [kl]) : Multiset Fact) = {kl} + ↑S
    rw [← Multiset.coe_add,Multiset.coe_singleton,Multiset.add_comm]
  · intro p hp hper
    have hp' : p = oneF "ValleyKeysLookedUp" [.var ⟨"messagesAndKeys",.msg⟩,.var ⟨"aggregation",.msg⟩] := Multiset.mem_singleton.1 hp
    subst p
    contradiction
  · rfl
  · rfl

theorem ngOldAdmissible : thy.Admissible (Trace.ofLists twoTrace) := by
  intro ρ hρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
  rcases hρ with h | rfl | rfl | rfl | rfl | h | h | h | h | h | h | h
  all_goals first
    | exact twoRestriction_consistency
    | exact twoRestriction_secure
    | exact twoRestriction_signature
    | exact twoRestriction_message
    | exact twoRestriction_vacuous ρ (by tauto)
    | exact twoRestriction_indices ρ (by tauto)

def alPub (a : String) : Term := .const (.pub a)
def alFresh (k : String) : Term := .const (.fresh k)
def alAt (tr : List (List Fact)) (i : Nat) (f : Fact) : Prop :=
  ∃ acts, tr[i]? = some acts ∧ ∃ g ∈ acts, Fact.EqE thy.equations thy.sig f g
def alSeen (tr : List (List Fact)) (f : Fact) : Prop := ∃ i, alAt tr i f
def alReg (a k : String) : Fact := oneF "Register" [alPub a, alFresh k]
def alHon (k : String) : Fact := oneF "RegisterHonestKey" [onePk (alFresh k)]
def alRunning (a : String) : Fact := oneF "Running_aliveness" [alPub a]
def alReveal (a : String) : Fact := oneF "LtkReveal" [alPub a]
def alVerify (ag mk : Term) : Fact := oneF "VerifyAgg" [ag,mk,oneTrue]
def alDPub (a : String) : Dom thy.sig .msg := ⟨alPub a, ⟨rfl,rfl⟩, by simp [alPub]⟩
def alDFresh (k : String) : Dom thy.sig .msg := ⟨alFresh k, ⟨rfl,rfl⟩, by simp [alFresh]⟩
def alDVal (σ : Subst) (hσ : σ.valuation thy.sig) (v : Var) (hv : v.sort ≼ .msg) : Dom thy.sig .msg :=
  ⟨σ v, ⟨by
    have h := (hσ.2 v).2
    cases hs : (σ v).sort <;> cases hv' : v.sort <;> simp_all [TSort.subsort], hσ.1 v⟩, (hσ.2 v).1⟩
inductive AlTree where
  | atom : Bool → AlTree
  | pair : AlTree → AlTree → AlTree

def AlTree.flag : AlTree → Bool
  | .atom b => b
  | .pair a b => a.flag || b.flag

def alFn (f : FunctionSymbol) (xs : List AlTree) : AlTree :=
  match f.name,xs with
  | "pair", [a,b] => .pair a b
  | "fst", [.pair a _] => a
  | "snd", [.pair _ b] => b
  | "verify", _ | "pk", _ => .atom false
  | _, _ => .atom (xs.any AlTree.flag)

def alModel (k : String) : Model := ⟨AlTree, fun c => .atom (c == .fresh k), alFn⟩
def alEval (k : String) (t : Term) : AlTree := (alModel k).eval (fun _ => .atom false) t
def alSafe (k : String) (t : Term) : Prop := (alEval k t).flag = false

def alPermitted (tr : List (List Fact)) (a : String) : Prop := alSeen tr (alRunning a) ∨ alSeen tr (alReveal a)
def alEligible (S : List Fact) (tr : List (List Fact)) (ns : List Term) (a k : String) : Prop :=
  alFresh k ∉ ns ∨ frFact (alFresh k) ∈ S ∨ alSeen tr (alReg a k)

def alProtected (k : String) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "K", [t] | "In", [t] | "Out", [t] => alSafe k t
  | "Glacier", [s,t] | "ValleyReceivedAggregation", [s,t] => alSafe k s ∧ alSafe k t
  | "ValleyLookupKey", [_,ag,r] => alSafe k ag ∧ alSafe k r
  | "ValleyKeysLookedUp", [_,ag] | "AggIsVerified", [ag,_,_] => alSafe k ag
  | _, _ => True

def alOrigin (tr : List (List Fact)) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "Ltk", [a,k] => ∃ b n, EqE thy.equations thy.sig a (alPub b) ∧ EqE thy.equations thy.sig k (alFresh n) ∧ alSeen tr (alReg b n)
  | "Pk", [a,p] => ∃ b n, EqE thy.equations thy.sig a (alPub b) ∧ EqE thy.equations thy.sig p (onePk (alFresh n)) ∧ alSeen tr (alReg b n) ∧ alSeen tr (alHon n)
  | "AggIsVerified", [ag,mk,_] => alSeen tr (alVerify ag mk)
  | _, _ => True

def alRoster (S : List Fact) (tr : List (List Fact)) (ns : List Term) : Prop :=
  (∀ n, Multiset.count (frFact (alFresh n)) (S : Multiset Fact) ≤ 1) ∧
  (∀ n, frFact (alFresh n) ∈ S → alFresh n ∈ ns) ∧
  (∀ a n, alSeen tr (alReg a n) → alFresh n ∈ ns ∧ frFact (alFresh n) ∉ S ∧ ∀ b, alSeen tr (alReg b n) → b = a)

def alInv (S : List Fact) (tr : List (List Fact)) (ns : List Term) : Prop :=
  alRoster S tr ns ∧ (∀ f ∈ S, alOrigin tr f) ∧
  (∀ a k, alEligible S tr ns a k → ¬ alPermitted tr a → ∀ f ∈ S, alProtected k f)

theorem alSeen_congr : ∀ {tr f g}, Fact.EqE thy.equations thy.sig f g → alSeen tr g → alSeen tr f := by
  rintro tr f g h ⟨i, acts, hg, q, hq, he⟩
  exact ⟨i, acts,hg,q,hq,h.trans he⟩

theorem alConst_inj : ∀ {a b : Const}, EqE thy.equations thy.sig (.const a) (.const b) → a = b := by
  intro a b h
  exact TwoTree.atom.inj (twoEq_eval h)

theorem alPair_inj : ∀ {a b c d}, EqE thy.equations thy.sig (onePair a b) (onePair c d) → twoEval a = twoEval c ∧ twoEval b = twoEval d := by
  intro a b c d h
  exact TwoTree.pair.inj (twoEq_eval h)

theorem alAct_member_iff : ∀ {ri r : Rule} {σ : Subst} {acts : List Fact}, ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → ∀ f, (∃ g ∈ acts, Fact.EqE thy.equations thy.sig f g) ↔ ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ) := by
  intro ri r σ acts ha he f
  have h : FactMultiset.EqE thy.equations thy.sig (↑acts) ((r.subst σ).acts) := ha ▸ he.2.2.1
  constructor
  · rintro ⟨g,hg,e⟩
    obtain ⟨q,hq,eq⟩ := h.mem (Multiset.mem_coe.2 hg)
    obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.1 hq
    exact ⟨p,hp,e.trans eq⟩
  · rintro ⟨g,hg,e⟩
    obtain ⟨q,hq,eq⟩ := h.symm.mem (Multiset.mem_map.2 ⟨g,hg,rfl⟩)
    exact ⟨q,Multiset.mem_coe.1 hq,e.trans eq⟩

theorem alAt_snoc : ∀ {tr acts i f}, alAt (tr ++ [acts]) i f ↔ alAt tr i f ∨ i = tr.length ∧ ∃ g ∈ acts, Fact.EqE thy.equations thy.sig f g := by
  intro tr acts i f
  by_cases hi : i < tr.length
  · simp [alAt, List.getElem?_append_left hi, show i ≠ tr.length by omega]
  · have h : tr[i]? = none := List.getElem?_eq_none (by omega)
    rw [alAt, List.getElem?_append_right (by omega)]
    by_cases he : i = tr.length
    · subst i; simp [alAt,h]
    · have hd : 1 ≤ i - tr.length := by omega
      rw [List.getElem?_eq_none (by simpa using hd)]
      simp [alAt,h,he]

theorem alAt_formula : ∀ {tr f i θ}, (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists tr) θ ↔ ∃ j : Nat, θ.1 ⟨i,.temp⟩ = tp (j+1) ∧ alAt tr j (f.subst θ.1) := by
  intros; exact Formula.sat_act _ _ _ _ _ _

theorem alStep_prem : ∀ {S S' : List Fact} {ri r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (r.subst σ) → ∀ f ∈ r.prems, ∃ g ∈ S, Fact.EqE thy.equations thy.sig (f.subst σ) g := by
  intro S S' ri r σ h he f hf
  obtain ⟨g,hg,eg⟩ := he.2.1.symm.mem (Multiset.mem_map.2 ⟨f,hf,rfl⟩)
  exact ⟨g,h.mem_prem hg,eg⟩

theorem alStep_fr_no_concs : ∀ {ri r : Rule} {σ : Subst}, (∀ t, frFact t ∉ r.concs) → ri.EqE thy.equations thy.sig (r.subst σ) → ∀ t, frFact t ∉ ri.concs := by
  intro ri r σ hr he t ht
  obtain ⟨g,hg,eg⟩ := he.2.2.2.mem ht
  obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.1 hg
  obtain ⟨s,args⟩ := q
  have es : (frFact t).symbol = s := eg.1
  subst s
  cases args with
  | nil => exact nomatch eg.2
  | cons x xs =>
    cases xs with
    | nil => exact hr x hq
    | cons y ys => exact nomatch (Forall2.cons_iff _ |>.1 eg.2).2

theorem alSeen_snoc : ∀ {tr acts f}, alSeen (tr ++ [acts]) f ↔ alSeen tr f ∨ ∃ g ∈ acts, Fact.EqE thy.equations thy.sig f g := by
  intro tr acts f
  constructor
  · rintro ⟨i,hi⟩
    rcases alAt_snoc.1 hi with h|⟨_,h⟩
    · exact .inl ⟨i,h⟩
    · exact .inr h
  · rintro (⟨i,h⟩| h)
    · exact ⟨i,alAt_snoc.2 (.inl h)⟩
    · exact ⟨tr.length,alAt_snoc.2 (.inr ⟨rfl,h⟩)⟩

theorem alFr_congr : ∀ {f : Fact} {k : String}, Fact.EqE thy.equations thy.sig (frFact (alFresh k)) f → ∃ t, f = frFact t ∧ EqE thy.equations thy.sig (alFresh k) t := by
  rintro ⟨s,ts⟩ k ⟨hs,ht⟩
  change (frFact (alFresh k)).symbol = s at hs
  subst s
  cases ht with
  | cons h ht => cases ht; exact ⟨_,rfl,h⟩

theorem alStep_get : ∀ {S S' : List Fact} {ri : Rule}, LStep thy.equations thy.sig thy.protocol S ri S' → ∃ (r : Rule) (σ : Subst), (r ∈ thy.protocol ∨ r = freshRule) ∧ σ.valuation thy.sig ∧ ri.EqE thy.equations thy.sig (r.subst σ) ∧ (r = freshRule → ri = r.subst σ) := by
  rintro S S' ri ⟨_,⟨r,hr,σ,hσ,rfl⟩,_,he,hf,_,_,_⟩
  refine ⟨r,σ,?_,hσ,he,?_⟩
  · simpa only [Set.mem_union,Set.mem_singleton_iff] using hr
  · intro h; subst r; exact hf ⟨_,rfl,σ,hσ,rfl⟩

theorem alProtocol_noFr : ∀ {r : Rule}, r ∈ thy.protocol → ∀ t, frFact t ∉ r.concs := by
  intro r hr
  rcases hr with hr|hr
  · exact msProtocol_ms2 _ hr
  · exact (msMD_properties _ hr).2.2.1

theorem alOrigin_mono : ∀ {tr acts f}, alOrigin tr f → alOrigin (tr ++ [acts]) f := by
  rintro tr acts ⟨s,xs⟩ h
  unfold alOrigin at h ⊢
  split at h <;> simp_all only
  · obtain ⟨a,k,ha,hk,hr⟩ := h
    exact ⟨a,k,ha,hk,alSeen_snoc.2 (.inl hr)⟩
  · obtain ⟨a,k,ha,hk,hr,hh⟩ := h
    exact ⟨a,k,ha,hk,alSeen_snoc.2 (.inl hr),alSeen_snoc.2 (.inl hh)⟩
  · exact alSeen_snoc.2 (.inl h)

theorem alCount_step : ∀ {S S' : List Fact} {ri : Rule}, LStep thy.equations thy.sig thy.protocol S ri S' → ∀ f : Fact, Multiset.count f (S' : Multiset Fact) = Multiset.count f (S : Multiset Fact) - Multiset.count f (lfacts ri.prems) + Multiset.count f ri.concs := by
  rintro S S' ri ⟨_,_,_,_,_,he,_,_⟩ f
  rw [Multiset.sub_inst _ (inferInstance : DecidableEq Fact)] at he
  rw [he, Multiset.count_add, Multiset.count_sub]

theorem alEq_args : ∀ {xs ys : List Term}, List.Forall₂ (EqE thy.equations thy.sig) xs ys → ∀ (i : Nat) (x y : Term), xs[i]? = some x → ys[i]? = some y → EqE thy.equations thy.sig x y := by
  intro xs ys h
  induction h with
  | nil => intro i x y hx hy; simp at hx
  | cons h hs ih =>
    intro i x y hx hy
    cases i with
    | zero => simp at hx hy; subst_vars; exact h
    | succ i => exact ih i x y hx hy

theorem alAt_firing : ∀ {tr : List (List Fact)} {acts : List Fact} {i f} {ri r : Rule} {σ : Subst}, ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → (alAt (tr ++ [acts]) i f ↔ alAt tr i f ∨ i = tr.length ∧ ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ)) := by
  intro tr acts i f ri r σ ha he
  rw [alAt_snoc, alAct_member_iff ha he]

theorem alModel_sat : ∀ k, (alModel k).Satisfies thy.equations := by
  intro k e he ρ
  change Var → AlTree at ρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
  let x := (ρ ⟨"x.1",.msg⟩).flag
  let y := (ρ ⟨"x.2",.msg⟩).flag
  let z := (ρ ⟨"x.3",.msg⟩).flag
  rcases he with rfl|rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · rfl
  · change AlTree.atom (x || (y || false)) = AlTree.atom (y || (x || false))
    cases x <;> cases y <;> rfl
  · change AlTree.atom ((x || (y || false)) || (z || false)) = AlTree.atom (x || ((y || (z || false)) || false))
    cases x <;> cases y <;> cases z <;> rfl

theorem alSeen_firing : ∀ {tr : List (List Fact)} {acts : List Fact} {f} {ri r : Rule} {σ : Subst}, ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → (alSeen (tr ++ [acts]) f ↔ alSeen tr f ∨ ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ)) := by
  intro tr acts f ri r σ ha he
  rw [alSeen_snoc, alAct_member_iff ha he]

theorem alNoFresh_step : ∀ {S S' : List Fact} {ri : Rule}, LStep thy.equations thy.sig thy.protocol S ri S' → (∀ x, frFact x ∉ ri.concs) → ∀ x, ¬ NewFresh (↑S) (↑S') x := by
  intro S S' ri h hc x hx
  classical
  rw [newFresh_iff] at hx
  have hmem : frFact x ∈ (S' : Multiset Fact) - ↑S := by rw [hx]; simp
  rw [Multiset.mem_sub, alCount_step h, Multiset.count_eq_zero.2 (hc x)] at hmem
  omega

theorem alNewFresh_unique : ∀ {S S' : List Fact} {x y}, NewFresh (↑S) (↑S') x → NewFresh (↑S) (↑S') y → x = y := by
  intro S S' x y hx hy
  rw [newFresh_iff] at hx hy
  have hs := hx.symm.trans hy
  simpa [frFact] using hs

theorem alFr_consume : ∀ {S S' : List Fact} {ri r : Rule} {σ : Subst} {n : String}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.EqE thy.equations thy.sig (r.subst σ) → (∀ t, frFact t ∈ S → ∃ k, t = alFresh k) → (∀ t, frFact t ∉ ri.concs) → Multiset.count (frFact (alFresh n)) (S : Multiset Fact) ≤ 1 → (∃ p ∈ r.prems, p.subst σ = frFact (alFresh n)) → frFact (alFresh n) ∈ S ∧ frFact (alFresh n) ∉ S' := by
  rintro S S' ri r σ n h he hshape hn hc ⟨p,hp,ep⟩
  obtain ⟨q,hq,eq⟩ := he.2.1.symm.mem (Multiset.mem_map.2 ⟨p,hp,rfl⟩)
  rw [ep] at eq
  obtain ⟨t,rfl,et⟩ := alFr_congr eq
  have hmem := h.mem_prem hq
  obtain ⟨k,rfl⟩ := hshape _ hmem
  have e := alConst_inj et
  have hnk : n = k := by simpa using e
  subst k
  have hlin : frFact (alFresh n) ∈ lfacts ri.prems := Multiset.mem_filter.2 ⟨hq,rfl⟩
  refine ⟨hmem,?_⟩
  intro hm
  have hp := Multiset.count_pos.2 hlin
  have hs := Multiset.count_pos.2 (Multiset.mem_coe.2 hm)
  rw [alCount_step h, Multiset.count_eq_zero.2 (hn _)] at hs
  omega

theorem alSafe_shapes : ∀ k, (∀ a b, alSafe k (onePair a b) ↔ alSafe k a ∧ alSafe k b) ∧ (∀ a b, alSafe k (twoUnion a b) ↔ alSafe k a ∧ alSafe k b) ∧ (∀ a, alSafe k (oneAgg a) ↔ alSafe k a) ∧ (∀ a b, alSafe k (oneSign a b) ↔ alSafe k a ∧ alSafe k b) ∧ (∀ a, alSafe k (onePk a)) ∧ (∀ a, alSafe k (alPub a)) ∧ (∀ n, alSafe k (alFresh n) ↔ n ≠ k) := by
  intro k
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a b; change (_ || _) = false ↔ _; exact Bool.or_eq_false_iff
  · intro a b
    change ((alEval k a).flag || ((alEval k b).flag || false)) = false ↔ _
    simp [alSafe, Bool.or_eq_false_iff]
  · intro a
    change ((alEval k a).flag || false) = false ↔ _
    simp [alSafe]
  · intro a b
    change ((alEval k a).flag || ((alEval k b).flag || false)) = false ↔ _
    simp [alSafe, Bool.or_eq_false_iff]
  · intro a; rfl
  · intro a; rfl
  · intro n
    change ((Const.fresh n : Const) == .fresh k) = false ↔ n ≠ k
    simp

theorem alFresh_step : ∀ {S S' : List Fact} {acts : List Fact} {ri : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑acts → σ.valuation thy.sig → ri = freshRule.subst σ → ∃ n, acts = [] ∧ (S' : Multiset Fact) = ↑S + {frFact (alFresh n)} ∧ NewFresh (↑S) (↑S') (alFresh n) := by
  intro S S' acts ri σ h ha hv hi
  obtain ⟨n, hn⟩ := (msPubFreshVal σ hv).2 ⟨"x",.fresh⟩ rfl
  have hr : ri = ⟨"Fresh",0,0,{frFact (alFresh n)}⟩ := by
    rw [hi]; simp [freshRule,Rule.subst,Fact.subst,frFact,hn,alFresh]
  obtain ⟨_,_,_,_,_,eq,_,_⟩ := h
  rw [hr] at ha eq
  have hs : (S' : Multiset Fact) = ↑S + {frFact (alFresh n)} := by simpa [lfacts] using eq
  refine ⟨n, (Multiset.coe_eq_zero _).1 ha.symm, hs,?_⟩
  rw [newFresh_iff,hs,Multiset.add_comm,Multiset.add_sub_cancel_right]

theorem alVerify_congr : ∀ {ag ag' mk mk' : Term}, EqE thy.equations thy.sig ag ag' → EqE thy.equations thy.sig mk mk' → Fact.EqE thy.equations thy.sig (alVerify ag mk) (alVerify ag' mk') := by
  intro ag ag' mk mk' h1 h2
  exact ⟨rfl,.cons h1 (.cons h2 (.cons (.refl _) .nil))⟩

theorem alFrShape_run : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ t, frFact t ∈ S → ∃ k, t = alFresh k := by
  intro S tr ns hr
  induction hr with
  | nil => simp
  | @step S tr ns ri S' acts _ hs ha hn ih =>
    intro t ht
    obtain ⟨r,σ,hp,hσ,he,hx⟩ := alStep_get hs
    rcases hp with hp|rfl
    · rcases hs.mem_succ ht with ht|ht
      · exact ih t ht
      · exact False.elim (alStep_fr_no_concs (alProtocol_noFr hp) he _ ht)
    · obtain ⟨n,hn,e⟩ := (by
         have := hx rfl
         obtain ⟨n,e⟩ := (msPubFreshVal σ hσ).2 ⟨"x",.fresh⟩ rfl
         refine ⟨n,e,?_⟩
         simp [this,freshRule,Rule.subst,Fact.subst,frFact,e,alFresh] : ∃ n, σ ⟨"x",.fresh⟩ = alFresh n ∧ ri = ⟨"Fresh",0,0,{frFact (alFresh n)}⟩)
      rcases hs.mem_succ ht with ht|ht
      · exact ih t ht
      · exact ⟨n, by simpa [e,frFact] using ht⟩
  | @fresh S tr ns ri S' acts x _ hs ha hx hn ih =>
    intro t ht
    obtain ⟨r,σ,hp,hσ,he,hf⟩ := alStep_get hs
    rcases hp with hp|rfl
    · exact False.elim (alNoFresh_step hs (alStep_fr_no_concs (alProtocol_noFr hp) he) x hx)
    · rcases hs.mem_succ ht with ht|ht
      · exact ih t ht
      · obtain ⟨n,e⟩ := (msPubFreshVal σ hσ).2 ⟨"x",.fresh⟩ rfl
        refine ⟨n,?_⟩
        simpa [hf rfl, freshRule, Rule.subst, Fact.subst, frFact, e, alFresh] using ht

theorem alReg_firing : ∀ {r : Rule} {σ : Subst} {a k : String}, r ∈ thy.protocol → (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig (alReg a k) (g.subst σ)) → r = rule_Register_pk ∧ EqE thy.equations thy.sig (alPub a) (σ ⟨"A",.pub⟩) ∧ EqE thy.equations thy.sig (alFresh k) (σ ⟨"ltkA",.fresh⟩) := by
  intro r σ a k hr ⟨g,hg,he⟩
  rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
  · simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    all_goals repeat' (first | subst g | rcases hg with hg|hg)
    all_goals simp [Fact.EqE,alReg,oneF] at he
    exact ⟨rfl,he⟩
  all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hg
  subst g
  simp [Fact.EqE,alReg,oneF,kFact] at he

theorem alFact_congr3 : ∀ {n : String} {a b c x y z : Term}, EqE thy.equations thy.sig a x → EqE thy.equations thy.sig b y → EqE thy.equations thy.sig c z → Fact.EqE thy.equations thy.sig (oneF n [a,b,c]) (oneF n [x,y,z]) := by
  intro n a b c x y z ha hb hc
  exact ⟨rfl,.cons ha (.cons hb (.cons hc .nil))⟩

theorem alSafe_congr : ∀ {t u : Term} {k : String}, EqE thy.equations thy.sig t u → (alSafe k t ↔ alSafe k u) := by
  intro t u k h
  have he : alEval k t = alEval k u := Model.eval_sound (alModel_sat k) (fun _ => .atom false) h
  simp only [alSafe, he]

theorem alReg_new : ∀ {r : Rule} {σ : Subst} {a k : String}, r ∈ thy.protocol → σ.valuation thy.sig → (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig (alReg a k) (g.subst σ)) → r = rule_Register_pk ∧ σ ⟨"A",.pub⟩ = alPub a ∧ ∃ p ∈ r.prems, p.subst σ = frFact (alFresh k) := by
  intro r σ a k hr hv h
  obtain ⟨rfl,ea,ek⟩ := alReg_firing hr h
  obtain ⟨b,hb⟩ := (msPubFreshVal σ hv).1 ⟨"A",.pub⟩ rfl
  obtain ⟨n,hn⟩ := (msPubFreshVal σ hv).2 ⟨"ltkA",.fresh⟩ rfl
  rw [hb] at ea
  rw [hn] at ek
  have eab : a = b := by simpa using alConst_inj ea
  have ekn : k = n := by simpa using alConst_inj ek
  subst b; subst n
  refine ⟨rfl,hb,frFact (.var ⟨"ltkA",.fresh⟩),by simp [rule_Register_pk,frFact],?_⟩
  simp [Fact.subst,frFact,hn,alFresh]

theorem alOrigin_congr : ∀ {tr f g}, Fact.EqE thy.equations thy.sig f g → alOrigin tr g → alOrigin tr f := by
  rintro tr ⟨s,xs⟩ ⟨s',ys⟩ ⟨hs,hs'⟩
  change s = s' at hs
  subst s'
  rcases s with ⟨n,p,k⟩
  cases hs' with
  | nil => simp [alOrigin]
  | cons e1 h =>
    cases h with
    | nil => simp [alOrigin]
    | cons e2 h =>
      cases h with
      | nil =>
        by_cases hl : n = "Ltk"
        · subst n; rintro ⟨a,k,ha,hk,hr⟩; exact ⟨a,k,e1.trans ha,e2.trans hk,hr⟩
        by_cases hp : n = "Pk"
        · subst n; rintro ⟨a,k,ha,hk,hr,hh⟩; exact ⟨a,k,e1.trans ha,e2.trans hk,hr,hh⟩
        unfold alOrigin
        split <;> simp_all
      | cons e3 h =>
        cases h with
        | nil =>
          by_cases hg : n = "AggIsVerified"
          · subst n; exact alSeen_congr (alVerify_congr e1 e2)
          unfold alOrigin
          split <;> simp_all
        | cons e4 h => simp [alOrigin]

theorem alRoster_step : ∀ {S S' : List Fact} {tr : List (List Fact)} {ns} {acts : List Fact} {ri r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → r ∈ thy.protocol → σ.valuation thy.sig → (∀ t, frFact t ∈ S → ∃ k, t = alFresh k) → alRoster S tr ns → alRoster S' (tr ++ [acts]) ns := by
  intro S S' tr ns acts ri r σ hs ha he hr hv hshape ⟨hc,hm,hu⟩
  have hn := alStep_fr_no_concs (alProtocol_noFr hr) he
  have hsub : ∀ n, frFact (alFresh n) ∈ S' → frFact (alFresh n) ∈ S := fun n h => (hs.mem_succ h).resolve_right (hn _)
  have hnew : ∀ a n, (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig (alReg a n) (g.subst σ)) → σ ⟨"A",.pub⟩ = alPub a ∧ frFact (alFresh n) ∈ S ∧ frFact (alFresh n) ∉ S' := by
    intro a n h
    obtain ⟨_,ev,hp⟩ := alReg_new hr hv h
    exact ⟨ev,alFr_consume hs he hshape hn (hc n) hp⟩
  refine ⟨?_,fun n h => hm n (hsub n h),?_⟩
  · intro n
    rw [alCount_step hs,Multiset.count_eq_zero.2 (hn _),Nat.add_zero]
    exact (Nat.sub_le ..).trans (hc n)
  · intro a n hn'
    rw [alSeen_firing ha he] at hn'
    rcases hn' with h|h
    · obtain ⟨hns,hfr,huniq⟩ := hu a n h
      refine ⟨hns,fun x => hfr (hsub n x),?_⟩
      intro b hb
      rw [alSeen_firing ha he] at hb
      exact hb.elim (huniq b) (fun h => False.elim (hfr (hnew b n h).2.1))
    · obtain ⟨hva,hmem,hnmem⟩ := hnew a n h
      refine ⟨hm n hmem,hnmem,?_⟩
      intro b hb
      rw [alSeen_firing ha he] at hb
      rcases hb with hb|hb
      · exact False.elim ((hu b n hb).2.1 hmem)
      · have e := (hnew b n hb).1.symm.trans hva
        simpa [alPub] using e

theorem alRoster_fresh : ∀ {S S' : List Fact} {tr ns} {n : String}, alRoster S tr ns → alFresh n ∉ ns → (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (alFresh n)} → alRoster S' (tr ++ [[]]) (alFresh n :: ns) := by
  intro S S' tr ns n ⟨hc,hm,hr⟩ hn he
  have ha : ∀ f, alSeen (tr ++ [[]]) f ↔ alSeen tr f := by intro f; rw [alSeen_snoc]; simp
  have hmem : ∀ k, frFact (alFresh k) ∈ S' ↔ frFact (alFresh k) ∈ S ∨ k = n := by
    intro k; rw [← Multiset.mem_coe, he,Multiset.mem_add,Multiset.mem_singleton]; simp [frFact,alFresh]
  refine ⟨?_,?_,?_⟩
  · intro k
    rw [he,Multiset.count_add,Multiset.count_singleton]
    by_cases hk : k = n
    · subst k
      have hf : frFact (alFresh n) ∉ S := fun h => hn (hm _ h)
      rw [Multiset.count_eq_zero.2 (fun h => hf (Multiset.mem_coe.1 h))]
      simp
    · have hne : frFact (alFresh k) ≠ frFact (alFresh n) := by simpa [frFact,alFresh] using hk
      simpa [hne] using hc k
  · intro k hk
    rcases (hmem k).1 hk with h|rfl
    · exact List.mem_cons_of_mem _ (hm k h)
    · simp
  · intro a k h
    obtain ⟨hb,hf,hu⟩ := hr a k ((ha _).1 h)
    refine ⟨List.mem_cons_of_mem _ hb,?_ , fun b h => hu b ((ha _).1 h)⟩
    intro hh
    rcases (hmem k).1 hh with h|rfl
    · exact hf h
    · exact hn hb

theorem alFn_safe : ∀ (f : FunctionSymbol) (xs : List AlTree), (∀ a ∈ xs, a.flag = false) → (alFn f xs).flag = false := by
  intro f xs h
  unfold alFn
  split
  · rename_i a b he
    simp [AlTree.flag, h a (by simp), h b (by simp)]
  · rename_i a b he
    have hh := h (.pair a b) (by simp)
    exact (Bool.or_eq_false_iff.1 hh).1
  · rename_i a b he
    have hh := h (.pair a b) (by simp)
    exact (Bool.or_eq_false_iff.1 hh).2
  · rfl
  · rfl
  · exact List.any_eq_false.2 (fun a ha => by simp [h a ha])

theorem alEligible_fresh : ∀ {S S' : List Fact} {tr ns} {n a k : String}, alFresh n ∉ ns → (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (alFresh n)} → alEligible S' (tr ++ [[]]) (alFresh n :: ns) a k → alEligible S tr ns a k := by
  intro S S' tr ns n a k hn he h
  by_cases hk : k = n
  · subst k; exact .inl hn
  rcases h with h|h|h
  · exact .inl (fun e => h (List.mem_cons_of_mem _ e))
  · rw [← Multiset.mem_coe,he,Multiset.mem_add,Multiset.mem_singleton] at h
    exact .inr (.inl (Multiset.mem_coe.1 (h.resolve_right (by simpa [frFact,alFresh] using hk))))
  · exact .inr (.inr ((alSeen_snoc.1 h).resolve_right (by simp)))

theorem alEligible_step : ∀ {S S' : List Fact} {tr : List (List Fact)} {ns} {acts : List Fact} {ri r : Rule} {σ : Subst} {a n : String}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → r ∈ thy.protocol → σ.valuation thy.sig → (∀ t, frFact t ∈ S → ∃ k, t = alFresh k) → alRoster S tr ns → alEligible S' (tr ++ [acts]) ns a n → alEligible S tr ns a n ∧ ((∃ p ∈ r.prems, p.subst σ = frFact (alFresh n)) → r = rule_Register_pk) := by
  intro S S' tr ns acts ri r σ a n hs ha he hr hv hshape ⟨hc,hm,hu⟩ hel
  have hn := alStep_fr_no_concs (alProtocol_noFr hr) he
  have hconsume := alFr_consume hs he hshape hn (hc n)
  rcases hel with hh|hh|hh
  · exact ⟨.inl hh, fun h => False.elim (hh (hm n (hconsume h).1))⟩
  · exact ⟨.inr (.inl ((hs.mem_succ hh).resolve_right (hn _))), fun h => False.elim ((hconsume h).2 hh)⟩
  · rw [alSeen_firing ha he] at hh
    rcases hh with hh|hh
    · exact ⟨.inr (.inr hh),fun h => False.elim ((hu a n hh).2.1 (hconsume h).1)⟩
    · obtain ⟨er,_,hf⟩ := alReg_new hr hv hh
      exact ⟨.inr (.inl (hconsume hf).1),fun _ => er⟩

theorem alOwner : ∀ {S tr ns a b k}, alRoster S tr ns → alEligible S tr ns a k → alSeen tr (alReg b k) → b = a := by
  intro S tr ns a b k ⟨_,_,hr⟩ he hs
  obtain ⟨hn,hf,hu⟩ := hr b k hs
  rcases he with he|he|he
  · exact (he hn).elim
  · exact (hf he).elim
  · exact (hu a he).symm

theorem alOrigin_concs : ∀ {tr : List (List Fact)} {acts : List Fact} {ri r : Rule} {σ : Subst}, ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → r ∈ thy.protocol → σ.valuation thy.sig → ∀ c ∈ r.concs, alOrigin (tr ++ [acts]) (c.subst σ) := by
  intro tr acts ri r σ ha he hr hσ c hc
  have hev : ∀ f ∈ r.acts, alSeen (tr ++ [acts]) (f.subst σ) := fun f hf => (alSeen_firing ha he).2 (.inr ⟨f,hf,Fact.EqE.refl _ _ _⟩)
  rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hc
    all_goals repeat' (first | subst c | rcases hc with hc|hc)
    all_goals try (solve | trivial)
    · obtain ⟨a,ea⟩ := (msPubFreshVal σ hσ).1 ⟨"A",.pub⟩ rfl
      obtain ⟨k,ek⟩ := (msPubFreshVal σ hσ).2 ⟨"ltkA",.fresh⟩ rfl
      refine ⟨a,k,EqE.of_eq ea, EqE.of_eq ek,?_⟩
      have h := hev (alReg "" "" |> fun f => { f with args := [.var ⟨"A",.pub⟩,.var ⟨"ltkA",.fresh⟩]}) (by simp [rule_Register_pk,alReg,oneF])
      simpa [alReg,alPub,alFresh,oneF,Fact.subst,ea,ek] using h
    · obtain ⟨a,ea⟩ := (msPubFreshVal σ hσ).1 ⟨"A",.pub⟩ rfl
      obtain ⟨k,ek⟩ := (msPubFreshVal σ hσ).2 ⟨"ltkA",.fresh⟩ rfl
      refine ⟨a,k,EqE.of_eq ea, EqE.of_eq (congrArg onePk ek),?_,?_⟩
      · have h := hev (oneF "Register" [.var ⟨"A",.pub⟩,.var ⟨"ltkA",.fresh⟩]) (by simp [rule_Register_pk,oneF])
        simpa [alReg,alPub,alFresh,oneF,Fact.subst,ea,ek] using h
      · have h := hev (oneF "RegisterHonestKey" [onePk (.var ⟨"ltkA",.fresh⟩)]) (by simp [rule_Register_pk,oneF,onePk])
        simpa [alHon,alFresh,oneF,onePk,Fact.subst,ek] using h
    · exact hev (alVerify (.var ⟨"aggregation",.msg⟩) (.var ⟨"messagesAndKeys",.msg⟩)) (by simp [rule_Valley_verifies,alVerify,oneF,oneTrue])
  all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hc
  all_goals subst c; trivial

theorem alProtected_congr : ∀ {k f g}, Fact.EqE thy.equations thy.sig f g → alProtected k g → alProtected k f := by
  rintro k ⟨s,xs⟩ ⟨s',ys⟩ ⟨hs,ht⟩
  change s = s' at hs; subst s'
  change List.Forall₂ (EqE thy.equations thy.sig) xs ys at ht
  have h : xs.map (alEval k) = ys.map (alEval k) := by
    induction ht with
    | nil => rfl
    | cons h1 h2 ih =>
      have he := Model.eval_sound (alModel_sat k) (fun _ => .atom false) h1
      exact congrArg₂ List.cons he ih
  cases ht with
  | nil => simp [alProtected]
  | cons e1 h1 =>
    simp only [List.map_cons, List.cons.injEq] at h
    cases h1 with
    | nil =>
      unfold alProtected
      split <;> simp_all [alSafe]
      all_goals split <;> simp_all
    | cons e2 h2 =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases h2 with
      | nil =>
        unfold alProtected
        split <;> simp_all [alSafe]
        all_goals split <;> simp_all
      | cons e3 h3 =>
        simp only [List.map_cons, List.cons.injEq] at h
        cases h3 with
        | nil =>
          unfold alProtected
          split <;> simp_all [alSafe]
          all_goals split <;> simp_all
        | cons e4 h4 => simp [alProtected]

theorem alLtk_guard : ∀ {S tr ns a k owner sk}, alRoster S tr ns → alEligible S tr ns a k → alOrigin tr (oneF "Ltk" [owner,sk] true) → (EqE thy.equations thy.sig owner (alPub a) → False) → alSafe k sk := by
  intro S tr ns a k owner sk hb he ho hn
  obtain ⟨b,n,eb,en,hr⟩ := ho
  apply (alSafe_congr en).2
  apply ((alSafe_shapes k).2.2.2.2.2.2 n).2
  intro h; subst n
  have e := alOwner hb he hr
  subst b
  exact hn eb

theorem alFresh_safe : ∀ {r : Rule} {σ : Subst} {k : String} {v : Var}, r ≠ rule_Register_pk → ((∃ p ∈ r.prems, p.subst σ = frFact (alFresh k)) → r = rule_Register_pk) → σ.valuation thy.sig → v.sort = .fresh → frFact (.var v) ∈ r.prems → alSafe k (σ v) := by
  intro r σ k v hr hh hσ hv hp
  obtain ⟨n,hn⟩ := (msPubFreshVal σ hσ).2 v hv
  rw [hn]
  apply ((alSafe_shapes k).2.2.2.2.2.2 n).2
  intro h; subst n
  have e : (frFact (.var v)).subst σ = frFact (alFresh k) := by simp [frFact,Fact.subst,hn,alFresh]
  exact hr (hh ⟨_,hp,e⟩)

theorem alFact_congr1 : ∀ {n : String} {a b : Term}, EqE thy.equations thy.sig a b → Fact.EqE thy.equations thy.sig (oneF n [a]) (oneF n [b]) := by
  intro n a b h; exact ⟨rfl,.cons h .nil⟩

theorem alPair_congr : ∀ (a b c d : Dom thy.sig .msg), EqE thy.equations thy.sig a.1 c.1 → EqE thy.equations thy.sig b.1 d.1 → EqE thy.equations thy.sig (onePair a.1 b.1) (onePair c.1 d.1) := by
  intro a b c d ha hb
  exact EqE.app _ (.cons ha (.cons hb .nil)) (oneDPair a b).2.2 (oneDPair c d).2.2

theorem alUnion_congr : ∀ (a b c d : Dom thy.sig .msg), EqE thy.equations thy.sig a.1 c.1 → EqE thy.equations thy.sig b.1 d.1 → EqE thy.equations thy.sig (twoUnion a.1 b.1) (twoUnion c.1 d.1) := by
  intro a b c d ha hb
  exact EqE.app _ (.cons ha (.cons hb .nil)) (twoDUnion a b).2.2 (twoDUnion c d).2.2

theorem alProtected_sensor : ∀ {S tr ns tr' a k} {σ : Subst}, alRoster S tr ns → alEligible S tr ns a k → ¬ alPermitted tr' a → (∀ f ∈ rule_Sensor_send.acts, alSeen tr' (f.subst σ)) → (∀ f ∈ rule_Sensor_send.prems, alOrigin tr (f.subst σ)) → alSafe k (σ ⟨"sk",.fresh⟩) := by
  intro S tr ns tr' a k σ hb he hn hev ho
  apply alLtk_guard hb he (owner := σ ⟨"Sensor",.pub⟩)
  · exact ho (oneF "Ltk" [.var ⟨"Sensor",.pub⟩,.var ⟨"sk",.fresh⟩] true) (by simp [rule_Sensor_send,oneF])
  · intro h
    apply hn; left
    apply alSeen_congr (alFact_congr1 h.symm)
    exact hev (oneF "Running_aliveness" [.var ⟨"Sensor",.pub⟩]) (by simp [rule_Sensor_send,oneF])

theorem alProtected_reveal : ∀ {S tr ns tr' a k} {σ : Subst}, alRoster S tr ns → alEligible S tr ns a k → ¬ alPermitted tr' a → (∀ f ∈ rule_Reveal_ltk.acts, alSeen tr' (f.subst σ)) → (∀ f ∈ rule_Reveal_ltk.prems, alOrigin tr (f.subst σ)) → alSafe k (σ ⟨"ltk",.msg⟩) := by
  intro S tr ns tr' a k σ hb he hn hev ho
  apply alLtk_guard hb he (owner := σ ⟨"A",.msg⟩)
  · exact ho (oneF "Ltk" [.var ⟨"A",.msg⟩,.var ⟨"ltk",.msg⟩] true) (by simp [rule_Reveal_ltk,oneF])
  · intro h
    apply hn; right
    apply alSeen_congr (alFact_congr1 h.symm)
    exact hev (oneF "LtkReveal" [.var ⟨"A",.msg⟩]) (by simp [rule_Reveal_ltk,oneF])

theorem alFact_congr2 : ∀ {n : String} {a b x y : Term}, EqE thy.equations thy.sig a x → EqE thy.equations thy.sig b y → Fact.EqE thy.equations thy.sig (oneF n [a,b]) (oneF n [x,y]) := by
  intro n a b x y ha hb; exact ⟨rfl,.cons ha (.cons hb .nil)⟩

def alKeys (m : Dom thy.sig .msg) (k : String) (i : Dom thy.sig .msg) (r : Option (Dom thy.sig .msg)) : Dom thy.sig .msg :=
  let head := oneDPair m (oneDPair (oneDPk (alDFresh k)) i)
  match r with | none => head | some tail => twoDUnion head tail

def alClaimSpec (tr : List (List Fact)) (i : Nat) (s : Term) : Prop :=
  ∃ (a k : String) (m idx ag : Dom thy.sig .msg) (r : Option (Dom thy.sig .msg)),
    EqE thy.equations thy.sig s (alPub a) ∧ alAt tr i (oneF "ClaimHonest" [alPub a]) ∧
    alSeen tr (alReg a k) ∧ alSeen tr (alHon k) ∧ alSeen tr (alVerify ag.1 (alKeys m k idx r).1)

def alVerifySafe (k : String) (tr : List (List Fact)) : Prop := ∀ ag mk, alSeen tr (alVerify ag mk) → alSafe k ag

theorem alNotPermitted_mono : ∀ {tr acts a}, ¬ alPermitted (tr ++ [acts]) a → ¬ alPermitted tr a := by
  intro tr acts a h hh
  apply h
  exact hh.elim (fun e => .inl (alSeen_snoc.2 (.inl e))) (fun e => .inr (alSeen_snoc.2 (.inl e)))

theorem alClaim_mono : ∀ {tr acts i s}, alClaimSpec tr i s → alClaimSpec (tr ++ [acts]) i s := by
  rintro tr acts i s ⟨a,k,m,idx,ag,r,e,hc,hr,hh,hv⟩
  exact ⟨a,k,m,idx,ag,r,e,alAt_snoc.2 (.inl hc),alSeen_snoc.2 (.inl hr),alSeen_snoc.2 (.inl hh),alSeen_snoc.2 (.inl hv)⟩

theorem alSlice : ∀ {n} {tr : Trace n}, thy.Traces tr → ∃ (S : List Fact) (l : List (List Fact)) (ns : List Term) (h : l.length = n), Run thy.equations thy.sig thy.protocol S l ns ∧ h ▸ Trace.ofLists l = tr := by
  intro n tr ht
  obtain ⟨S,l,ns,hr,he⟩ := (Theory.traces_iff_run thy tr).1 ht
  have h : l.length = n := by simpa using (congrArg List.length he).symm
  subst n
  refine ⟨S,l,ns,rfl,hr,?_⟩
  apply Vector.toList_inj.1
  simpa [Trace.ofLists_toList] using he.symm

theorem alEval_app : ∀ k f xs, alEval k (.app f xs) = alFn f (xs.map (alEval k)) := by
  intro k f xs
  exact Model.eval_app (alModel k) (fun _ => .atom false) f xs

theorem alVerifySafe_step : ∀ {tr : List (List Fact)} {acts : List Fact} {ri r : Rule} {σ : Subst} {k : String}, ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → r ∈ thy.protocol → alVerifySafe k tr → (∀ p ∈ r.prems, alProtected k (p.subst σ)) → alVerifySafe k (tr ++ [acts]) := by
  intro tr acts ri r σ k ha he hr ht hp ag mk hv
  rw [alSeen_firing ha he] at hv
  rcases hv with hv|⟨g,hg,heq⟩
  · exact ht _ _ hv
  rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    all_goals repeat' (first | subst g | rcases hg with hg|hg)
    all_goals simp [alVerify,oneF,Fact.EqE] at heq
    exact (alSafe_congr heq.1).2 (hp (oneF "ValleyKeysLookedUp" [.var ⟨"messagesAndKeys",.msg⟩,.var ⟨"aggregation",.msg⟩]) (by simp [rule_Valley_verifies,oneF]))
  all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hg
  subst g
  simp [alVerify,oneF,Fact.EqE,kFact] at heq

theorem alClaim_fromPrem : ∀ {tr tr' : List (List Fact)} {i : Nat} {s : Term} (owner p ag m idx : Dom thy.sig .msg) (r : Option (Dom thy.sig .msg)), (∀ f, alSeen tr f → alSeen tr' f) → EqE thy.equations thy.sig s owner.1 → (∀ a : String, EqE thy.equations thy.sig owner.1 (alPub a) → alAt tr' i (oneF "ClaimHonest" [alPub a])) → alOrigin tr (oneF "Pk" [owner.1,p.1] true) → alOrigin tr (oneF "AggIsVerified" [ag.1,(match r with | none => oneDPair m (oneDPair p idx) | some tail => twoDUnion (oneDPair m (oneDPair p idx)) tail).1,alPub "Hurrrah"]) → alClaimSpec tr' i s := by
  intro tr tr' i s owner p ag m idx r hm hs hc ho hv
  obtain ⟨a,k,ha,ep,hr,hh⟩ := ho
  have e := alPair_congr m (oneDPair p idx) m (oneDPair (oneDPk (alDFresh k)) idx) (.refl _) (alPair_congr p idx (oneDPk (alDFresh k)) idx ep (.refl _))
  refine ⟨a,k,m,idx,ag,r,hs.trans ha,hc a ha,hm _ hr,hm _ hh,hm _ ?_⟩
  cases r with
  | none => exact alSeen_congr (alVerify_congr (.refl _) e.symm) hv
  | some tail =>
    apply alSeen_congr (alVerify_congr (.refl _) ?_) hv
    exact (alUnion_congr (oneDPair m (oneDPair p idx)) tail (oneDPair m (oneDPair (oneDPk (alDFresh k)) idx)) tail e (.refl _)).symm

theorem alSafe_signed : ∀ (k : String) (m s : Term), EqE thy.equations thy.sig (oneSign m (alFresh k)) s → ¬ alSafe k s := by
  intro k m s h hs
  have hh := (alSafe_congr h).2 hs
  have hn := ((alSafe_shapes k).2.2.2.1 m (alFresh k)).1 hh |>.2
  exact (((alSafe_shapes k).2.2.2.2.2.2 k).1 hn) rfl

theorem alProtected_fn : ∀ (f : FunctionSymbol) (σ : Subst) (k : String), (∀ p ∈ (MD.fn f).prems, alProtected k (p.subst σ)) → ∀ c ∈ (MD.fn f).concs, alProtected k (c.subst σ) := by
  intro f σ k hp c hc
  simp only [MD.fn,Multiset.mem_singleton] at hc
  subst c
  change alSafe k ((Term.app f (MD.args f.arity)).subst σ)
  simp only [alSafe, Term.subst_app', alEval_app]
  apply alFn_safe
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨t,⟨u,hu,rfl⟩,rfl⟩ := ha
  exact hp (kFact u) (Multiset.mem_coe.2 (List.mem_map_of_mem hu))

theorem alCommit_firing : ∀ {tr : List (List Fact)} {acts : List Fact} {ri r : Rule} {σ : Subst} {v s : Term}, ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → r ∈ thy.protocol → σ.valuation thy.sig → (∀ p ∈ r.prems, alOrigin tr (p.subst σ)) → (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig (oneF "Commit" [v,s]) (g.subst σ)) → alClaimSpec (tr ++ [acts]) tr.length s := by
  intro tr acts ri r σ v s ha he hr hσ hp ⟨g,hg,eg⟩
  have hev : ∀ f ∈ r.acts, alAt (tr ++ [acts]) tr.length (f.subst σ) := fun f hf => (alAt_firing ha he).2 (.inr ⟨rfl,f,hf,Fact.EqE.refl _ _ _⟩)
  rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
  · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
    all_goals repeat' (first | subst g | rcases hg with hg|hg)
    all_goals simp [oneF,Fact.EqE] at eg
    all_goals let own := alDVal σ hσ ⟨"Sensor",.pub⟩ rfl
    all_goals let d := fun n => alDVal σ hσ ⟨n,.msg⟩ rfl
    · refine alClaim_fromPrem own (d "pk") (d "aggregation") (d "m") (d "ind") (some (d "messagesAndKeys")) (fun _ h => alSeen_snoc.2 (.inl h)) eg.2 ?_ ?_ ?_
      · intro a ea
        obtain ⟨l,hl,f,hf,heq⟩ := hev (oneF "ClaimHonest" [.var ⟨"Sensor",.pub⟩]) (by simp [rule_Valley_looksAtMessage,oneF])
        exact ⟨l,hl,f,hf,(alFact_congr1 ea.symm).trans heq⟩
      · exact hp (oneF "Pk" [.var ⟨"Sensor",.pub⟩,.var ⟨"pk",.msg⟩] true) (by simp [rule_Valley_looksAtMessage,oneF])
      · exact hp (oneF "AggIsVerified" [.var ⟨"aggregation",.msg⟩,twoUnion (onePair (.var ⟨"m",.msg⟩) (onePair (.var ⟨"pk",.msg⟩) (.var ⟨"ind",.msg⟩))) (.var ⟨"messagesAndKeys",.msg⟩),alPub "Hurrrah"]) (by simp [rule_Valley_looksAtMessage,oneF,onePair,twoUnion,alPub])
    · refine alClaim_fromPrem own (d "pk") (d "aggregation") (d "m") (d "ind") none (fun _ h => alSeen_snoc.2 (.inl h)) eg.2 ?_ ?_ ?_
      · intro a ea
        obtain ⟨l,hl,f,hf,heq⟩ := hev (oneF "ClaimHonest" [.var ⟨"Sensor",.pub⟩]) (by simp [rule_Valley_looksAtMessage_oneSignature,oneF])
        exact ⟨l,hl,f,hf,(alFact_congr1 ea.symm).trans heq⟩
      · exact hp (oneF "Pk" [.var ⟨"Sensor",.pub⟩,.var ⟨"pk",.msg⟩] true) (by simp [rule_Valley_looksAtMessage_oneSignature,oneF])
      · exact hp (oneF "AggIsVerified" [.var ⟨"aggregation",.msg⟩,onePair (.var ⟨"m",.msg⟩) (onePair (.var ⟨"pk",.msg⟩) (.var ⟨"ind",.msg⟩)),alPub "Hurrrah"]) (by simp [rule_Valley_looksAtMessage_oneSignature,oneF,onePair,alPub])
  all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hg
  subst g
  simp [oneF,Fact.EqE,kFact] at eg

theorem alVerify_restr_single : ∀ {tr : List (List Fact)} (θ : Valuation thy.sig) (m idx ag : Dom thy.sig .msg) (k : String), thy.Admissible (Trace.ofLists tr) → alSeen tr (alHon k) → alSeen tr (alVerify ag.1 (alKeys m k idx none).1) → ¬ alVerifySafe k tr := by
  intro tr θ m idx ag k had hh hv hs
  obtain ⟨j,hj⟩ := hv
  have h1 := had restriction_OneSignaturePerMessageKeyPair_OneSignature (by simp [thy]) θ ag m (alDFresh k) idx (twoTime ((j : Rat)+1))
  have h1' := h1 (by
    apply alAt_formula.2
    refine ⟨j,?_,?_⟩
    · rfl
    · exact hj)
  obtain ⟨si,hi⟩ := h1'
  obtain ⟨l,hl,hl'⟩ := alAt_formula.1 hi
  have hx : alAt tr l (alVerify (oneAgg (onePair si.1 idx.1)) (alKeys m k idx none).1) := hl'
  have h2 := had restriction_Verification_Secure_OneSignature (by simp [thy]) θ si m (alDFresh k) idx (twoTime ((l : Rat)+1))
  have h2' := h2 (by exact alAt_formula.2 ⟨l,rfl,hx⟩)
  rcases h2' with hn|he
  · obtain ⟨q,hq⟩ := hh
    exact hn ⟨twoTime ((q : Rat)+1),alAt_formula.2 ⟨q,rfl,hq⟩⟩
  · have hp := hs _ _ ⟨l,hx⟩
    have h := ((alSafe_shapes k).2.2.1 _).1 hp
    exact alSafe_signed k m.1 si.1 he (((alSafe_shapes k).1 _ _).1 h).1

theorem alProtected_protocol : ∀ {S tr ns tr' a k} {r : Rule} {σ : Subst}, r ∈ thy.rules → σ.valuation thy.sig → alRoster S tr ns → alEligible S tr ns a k → ¬ alPermitted tr' a → ((∃ p ∈ r.prems, p.subst σ = frFact (alFresh k)) → r = rule_Register_pk) → (∀ f ∈ r.acts, alSeen tr' (f.subst σ)) → (∀ f ∈ r.prems, alOrigin tr (f.subst σ)) → (∀ f ∈ r.prems, alProtected k (f.subst σ)) → ∀ c ∈ r.concs, alProtected k (c.subst σ) := by
  intro S tr ns tr' a k r σ hr hv hb hel hn hfr hev ho hp c hc
  obtain ⟨hpair,hunion,hagg,hsign,hpk,hpub,_⟩ := alSafe_shapes k
  change ∀ a b, alSafe k (.app ⟨"pair",2⟩ [a,b]) ↔ alSafe k a ∧ alSafe k b at hpair
  change ∀ a b, alSafe k (.app ⟨"union",2⟩ [a,b]) ↔ alSafe k a ∧ alSafe k b at hunion
  change ∀ a, alSafe k (.app ⟨"agg",1⟩ [a]) ↔ alSafe k a at hagg
  change ∀ a b, alSafe k (.app ⟨"sign",2⟩ [a,b]) ↔ alSafe k a ∧ alSafe k b at hsign
  change ∀ a, alSafe k (.app ⟨"pk",1⟩ [a]) at hpk
  have hfs : ∀ v, v.sort = .fresh → frFact (.var v) ∈ r.prems → r.name ≠ "Register_pk" → alSafe k (σ v) := by
    intro v hv' hp' hneq
    exact alFresh_safe (fun e => hneq (congrArg Rule.name e)) hfr hv hv' hp'
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hc
  all_goals repeat' (first | subst c | rcases hc with hc|hc)
  all_goals try (solve | trivial)
  all_goals try (have hmeas := hfs ⟨"measurement",.fresh⟩ rfl (show frFact (.var ⟨"measurement",.fresh⟩) ∈ rule_Sensor_send.prems from by decide) (by decide))
  all_goals try (have hi1 := hfs ⟨"index_1",.fresh⟩ rfl (show frFact (.var ⟨"index_1",.fresh⟩) ∈ rule_Glacier_receives_first.prems from by decide) (by decide))
  all_goals try (have hii := hfs ⟨"index_i",.fresh⟩ rfl (show frFact (.var ⟨"index_i",.fresh⟩) ∈ rule_Glacier_receives.prems from by decide) (by decide))
  all_goals try have hsk := alProtected_sensor hb hel hn hev ho
  all_goals try have hltk := alProtected_reveal hb hel hn hev ho
  all_goals simp [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,Fact.subst,alProtected,hpair,hunion,hagg,hsign,hpk] at hp ⊢
  all_goals try (solve | tauto)
  all_goals obtain ⟨b,eb⟩ := (msPubFreshVal σ hv).1 ⟨"Sensor",.pub⟩ rfl
  all_goals have hsa : alSafe k (σ ⟨"Sensor",.pub⟩) := by rw [eb]; exact hpub b
  all_goals tauto

def alFullInv (S : List Fact) (tr : List (List Fact)) (ns : List Term) : Prop :=
  alInv S tr ns ∧
  (∀ a k, alEligible S tr ns a k → ¬ alPermitted tr a → alVerifySafe k tr) ∧
  (∀ i v s, alAt tr i (oneF "Commit" [v,s]) → alClaimSpec tr i s)

theorem alVerify_restr_many : ∀ {tr : List (List Fact)} (θ : Valuation thy.sig) (m idx ag tail : Dom thy.sig .msg) (k : String), thy.Admissible (Trace.ofLists tr) → alSeen tr (alHon k) → alSeen tr (alVerify ag.1 (alKeys m k idx (some tail)).1) → ¬ alVerifySafe k tr := by
  intro tr θ m idx ag tail k had hh hv hs
  obtain ⟨j,hj⟩ := hv
  have h1 := had restriction_OneSignaturePerMessageKeyPair (by simp [thy]) θ ag m (alDFresh k) idx tail (twoTime ((j : Rat)+1))
  have h1' := h1 (by exact alAt_formula.2 ⟨j,rfl,hj⟩)
  obtain ⟨si,rest,hi⟩ := h1'
  obtain ⟨l,hl,hl'⟩ := alAt_formula.1 hi
  have hx : alAt tr l (alVerify (oneAgg (twoUnion (onePair si.1 idx.1) rest.1)) (alKeys m k idx (some tail)).1) := hl'
  have h2 := had restriction_Verification_Secure (by simp [thy]) θ si rest m (alDFresh k) idx tail (twoTime ((l : Rat)+1))
  have h2' := h2 (by exact alAt_formula.2 ⟨l,rfl,hx⟩)
  rcases h2' with hn|he
  · obtain ⟨q,hq⟩ := hh
    exact hn ⟨twoTime ((q : Rat)+1),alAt_formula.2 ⟨q,rfl,hq⟩⟩
  · have hp := hs _ _ ⟨l,hx⟩
    have h := ((alSafe_shapes k).2.2.1 _).1 hp
    have h' := ((alSafe_shapes k).2.1 _ _).1 h |>.1
    exact alSafe_signed k m.1 si.1 he (((alSafe_shapes k).1 _ _).1 h').1

theorem alAt_congr : ∀ {tr i f g}, Fact.EqE thy.equations thy.sig f g → alAt tr i g → alAt tr i f := by
  rintro tr i f g he ⟨l,hl,q,hq,e⟩
  exact ⟨l,hl,q,hq,he.trans e⟩

theorem alPermitted_admissible : ∀ {S tr ns i s}, thy.Admissible (Trace.ofLists tr) → alFullInv S tr ns → alClaimSpec tr i s → ∃ a : String, EqE thy.equations thy.sig s (alPub a) ∧ alAt tr i (oneF "ClaimHonest" [alPub a]) ∧ alPermitted tr a := by
  intro S tr ns i s had hfull ⟨a,k,m,idx,ag,r,he,hc,hr,hh,hv⟩
  refine ⟨a,he,hc,?_⟩
  by_contra hn
  have hs := hfull.2.1 a k (.inr (.inr hr)) hn
  let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
  cases r with
  | none => exact alVerify_restr_single θ m idx ag k had hh hv hs
  | some tail => exact alVerify_restr_many θ m idx ag tail k had hh hv hs

theorem alFull_fresh : ∀ {S S' : List Fact} {tr ns} {n : String}, alFullInv S tr ns → alFresh n ∉ ns → (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (alFresh n)} → alFullInv S' (tr ++ [[]]) (alFresh n :: ns) := by
  intro S S' tr ns n ⟨⟨hb,ho,hp⟩,hv,hc⟩ hn he
  have hm : ∀ f ∈ S', f ∈ S ∨ f = frFact (alFresh n) := by
    intro f hf
    rw [← Multiset.mem_coe,he,Multiset.mem_add,Multiset.mem_singleton] at hf
    exact hf.imp Multiset.mem_coe.1 id
  refine ⟨⟨alRoster_fresh hb hn he,?_,?_⟩,?_,?_⟩
  · intro f hf; rcases hm f hf with hf|rfl
    · exact alOrigin_mono (ho f hf)
    · trivial
  · intro a k hel hno f hf
    rcases hm f hf with hf|rfl
    · exact hp a k (alEligible_fresh hn he hel) (alNotPermitted_mono hno) f hf
    · trivial
  · intro a k hel hno ag mk hh
    exact hv a k (alEligible_fresh hn he hel) (alNotPermitted_mono hno) ag mk ((alSeen_snoc.1 hh).resolve_right (by simp))
  · intro i v s h
    exact alClaim_mono (hc i v s ((alAt_snoc.1 h).resolve_right (by simp)))

theorem alProtected_md : ∀ {r : Rule} {σ : Subst} {k : String}, r ∈ MD.MDRules thy.sig → σ.valuation thy.sig → ((∃ p ∈ r.prems, p.subst σ = frFact (alFresh k)) → r = rule_Register_pk) → (∀ f ∈ r.prems, alProtected k (f.subst σ)) → ∀ c ∈ r.concs, alProtected k (c.subst σ) := by
  intro r σ k hr hv hfr hp c hc
  simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
  rcases hr with (rfl|rfl|rfl|rfl)|⟨f,_,rfl⟩
  · simp [MD.out] at hc
    subst c
    exact hp (oneF "Out" [MD.x 0]) (by simp [MD.out,oneF])
  · simp [MD.inn] at hc
    subst c
    exact hp (kFact (MD.x 0)) (by simp [MD.inn])
  · simp [MD.fresh] at hc
    subst c
    exact alFresh_safe (r := MD.fresh) (v := ⟨"x.0",.fresh⟩) (by intro e; have h := congrArg Rule.name e; contradiction) hfr hv rfl (by decide)
  · simp [MD.pub] at hc
    subst c
    obtain ⟨a,ea⟩ := (msPubFreshVal σ hv).1 ⟨"x.0",.pub⟩ rfl
    change alSafe k (σ ⟨"x.0",.pub⟩)
    rw [ea]
    exact (alSafe_shapes k).2.2.2.2.2.1 a
  · exact alProtected_fn f σ k hp c hc

theorem alFull_step : ∀ {S S' : List Fact} {tr : List (List Fact)} {ns} {acts : List Fact} {ri r : Rule} {σ : Subst}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → r ∈ thy.protocol → σ.valuation thy.sig → (∀ t, frFact t ∈ S → ∃ k, t = alFresh k) → alFullInv S tr ns → alFullInv S' (tr ++ [acts]) ns := by
  intro S S' tr ns acts ri r σ hs ha he hr hv hshape ⟨⟨hb,ho,hp⟩,hverify,hclaim⟩
  have hbp := alRoster_step hs ha he hr hv hshape hb
  have hpres : ∀ p ∈ r.prems, alOrigin tr (p.subst σ) := by
    intro p hp'
    obtain ⟨g,hg,eg⟩ := alStep_prem hs he p hp'
    exact alOrigin_congr eg (ho g hg)
  have hev : ∀ f ∈ r.acts, alSeen (tr ++ [acts]) (f.subst σ) := fun f hf => (alSeen_firing ha he).2 (.inr ⟨f,hf,Fact.EqE.refl _ _ _⟩)
  have hkeep : ∀ a k, alEligible S' (tr ++ [acts]) ns a k → ¬ alPermitted (tr ++ [acts]) a → (∀ f ∈ S, alProtected k f) ∧ (∀ f ∈ r.prems, alProtected k (f.subst σ)) ∧ (∀ f ∈ r.concs, alProtected k (f.subst σ)) ∧ alVerifySafe k tr := by
    intro a k hel hn
    obtain ⟨hel',hfr⟩ := alEligible_step hs ha he hr hv hshape hb hel
    have hsafe := hp a k hel' (alNotPermitted_mono hn)
    have hpre : ∀ p ∈ r.prems, alProtected k (p.subst σ) := by
      intro p hp'
      obtain ⟨g,hg,eg⟩ := alStep_prem hs he p hp'
      exact alProtected_congr eg (hsafe g hg)
    refine ⟨hsafe,hpre,?_,hverify a k hel' (alNotPermitted_mono hn)⟩
    rcases hr with hr|hr
    · exact alProtected_protocol hr hv hb hel' hn hfr hev hpres hpre
    · exact alProtected_md hr hv hfr hpre
  refine ⟨⟨hbp,?_,?_⟩,?_,?_⟩
  · intro f hf
    rcases hs.mem_succ hf with hf|hf
    · exact alOrigin_mono (ho f hf)
    · obtain ⟨g,hg,eg⟩ := he.2.2.2.mem hf
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.1 hg
      exact alOrigin_congr eg (alOrigin_concs ha he hr hv p hp)
  · intro a k hel hn f hf
    obtain ⟨ho',_,hc',_⟩ := hkeep a k hel hn
    rcases hs.mem_succ hf with hf|hf
    · exact ho' f hf
    · obtain ⟨g,hg,eg⟩ := he.2.2.2.mem hf
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.1 hg
      exact alProtected_congr eg (hc' p hp)
  · intro a k hel hn
    obtain ⟨_,hp',_,hv'⟩ := hkeep a k hel hn
    exact alVerifySafe_step ha he hr hv' hp'
  · intro i v s hh
    rcases (alAt_firing ha he).1 hh with h|⟨rfl,h⟩
    · exact alClaim_mono (hclaim i v s h)
    · exact alCommit_firing ha he hr hv hpres h

theorem alFull_run : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → alFullInv S tr ns := by
  intro S tr ns hr
  induction hr with
  | nil =>
    refine ⟨⟨⟨by simp,by simp,?_⟩,by simp,by simp⟩,?_,?_⟩
    · simp [alSeen,alAt]
    · simp [alVerifySafe,alSeen,alAt]
    · simp [alAt]
  | @step S tr ns ri S' acts hrun hs ha hn ih =>
    obtain ⟨r,σ,hp,hσ,he,hf⟩ := alStep_get hs
    rcases hp with hp|rfl
    · exact alFull_step hs ha he hp hσ (alFrShape_run hrun) ih
    · obtain ⟨n,_,_,he⟩ := alFresh_step hs ha hσ (hf rfl)
      exact (hn _ he).elim
  | @fresh S tr ns ri S' acts x hrun hs ha hx hn ih =>
    obtain ⟨r,σ,hp,hσ,he,hf⟩ := alStep_get hs
    rcases hp with hp|rfl
    · exact (alNoFresh_step hs (alStep_fr_no_concs (alProtocol_noFr hp) he) _ hx).elim
    · obtain ⟨n,rfl,heq,hnew⟩ := alFresh_step hs ha hσ (hf rfl)
      have eq : x = alFresh n := alNewFresh_unique hx hnew
      subst x
      exact alFull_fresh ih hn heq

noncomputable def amFn (m : MsQ) (f : FunctionSymbol) (xs : List MsTree) : MsTree := by
  classical
  let q := msOp f (xs.map MsTree.cls)
  exact if f = ⟨"pair",2⟩ then (match xs with | [a,b] => .pair a b | _ => .leaf q (xs.any MsTree.flag))
  else if f = ⟨"fst",1⟩ then (match xs with | [.pair a _] => a | _ => .leaf q (xs.any MsTree.flag))
  else if f = ⟨"snd",1⟩ then (match xs with | [.pair _ b] => b | _ => .leaf q (xs.any MsTree.flag))
  else if f = ⟨"sign",2⟩ then (match xs with | [a,b] => .leaf q (a.flag || (if a.cls = m then b.flag else false)) | _ => .leaf q (xs.any MsTree.flag))
  else if f = ⟨"verify",3⟩ ∨ f = ⟨"pk",1⟩ then .leaf q false
  else .leaf q (xs.any MsTree.flag)

noncomputable def amClass (m : Dom thy.sig .msg) : MsQ := msClass ⟨m.1,m.2.2,m.2.1.1⟩
noncomputable def amModel (m : Dom thy.sig .msg) (k : String) : Model := ⟨MsTree, fun c => .leaf (msConst c) (c == .fresh k), amFn (amClass m)⟩
noncomputable def amEval (m : Dom thy.sig .msg) (k : String) (t : Term) : MsTree := (amModel m k).eval msZero t
def amSafe (m : Dom thy.sig .msg) (k : String) (t : Term) : Prop := (amEval m k t).flag = false

def amPermitted (m : Dom thy.sig .msg) (tr : List (List Fact)) (a : String) : Prop := alSeen tr (oneF "Running_aliveness_message" [alPub a,m.1]) ∨ alSeen tr (alReveal a)

def amProtected (m : Dom thy.sig .msg) (k : String) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "K", [t] | "In", [t] | "Out", [t] => amSafe m k t
  | "Glacier", [s,t] | "ValleyReceivedAggregation", [s,t] => amSafe m k s ∧ amSafe m k t
  | "ValleyLookupKey", [_,ag,r] => amSafe m k ag ∧ amSafe m k r
  | "ValleyKeysLookedUp", [_,ag] | "AggIsVerified", [ag,_,_] => amSafe m k ag
  | _, _ => True

def amVerifySafe (m : Dom thy.sig .msg) (k : String) (tr : List (List Fact)) : Prop := ∀ ag mk, alSeen tr (alVerify ag mk) → amSafe m k ag

def amInv (m : Dom thy.sig .msg) (S : List Fact) (tr : List (List Fact)) (ns : List Term) : Prop :=
  ∀ a k, alEligible S tr ns a k → ¬ amPermitted m tr a → (∀ f ∈ S, amProtected m k f) ∧ amVerifySafe m k tr

def amClaim (tr : List (List Fact)) (i : Nat) (s x : Term) : Prop :=
  ∃ (a k : String) (m idx ag : Dom thy.sig .msg) (r : Option (Dom thy.sig .msg)),
    EqE thy.equations thy.sig s (alPub a) ∧ EqE thy.equations thy.sig x m.1 ∧ alAt tr i (oneF "ClaimHonest" [alPub a]) ∧
    alSeen tr (alReg a k) ∧ alSeen tr (alHon k) ∧ alSeen tr (alVerify ag.1 (alKeys m k idx r).1)

theorem amModel_sat : ∀ m k, (amModel m k).Satisfies thy.equations := by
    intro m k e he ρ
    change Var → MsTree at ρ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    obtain ⟨_,_,hv,hc,ha⟩ := msOp_equations
    rcases he with rfl|rfl|rfl|rfl|rfl <;>
      simp [Model.eval, Model.evalList, amModel,amFn, List.map, List.any, MsTree.cls,MsTree.flag,hv,ha, Bool.or_left_comm,Bool.or_comm,Bool.or_assoc] <;> first | rfl | exact hc _ _

theorem amFn_cls : ∀ m f xs, (amFn m f xs).cls = msOp f (xs.map MsTree.cls) := by
    intro m f xs
    obtain ⟨hf,hs,_,_,_⟩ := msOp_equations
    simp only [amFn]
    split
    · subst f; split <;> rfl
    · split
      · subst f; split <;> simp [MsTree.cls,hf]
      · split
        · subst f; split <;> simp [MsTree.cls,hs]
        · split
          · split <;> rfl
          · split <;> rfl

theorem amSafe_congr : ∀ {m k t u}, EqE thy.equations thy.sig t u → (amSafe m k t ↔ amSafe m k u) := by
    intro m k t u e
    have h : amEval m k t = amEval m k u := Model.eval_sound (amModel_sat m k) msZero e
    simp only [amSafe,h]

theorem amEval_app : ∀ m k f xs, amEval m k (.app f xs) = amFn (amClass m) f (xs.map (amEval m k)) := by
    intro m k f xs
    exact Model.eval_app (amModel m k) msZero f xs

theorem amFn_safe : ∀ m f xs, (∀ a ∈ xs, MsTree.flag a = false) → (amFn m f xs).flag = false := by
    intro m f xs h
    unfold amFn
    have hxs : xs.any MsTree.flag = false := List.any_eq_false.2 (fun a ha => by simp [h a ha])
    split
    · split <;> simpa [MsTree.flag] using hxs
    · split
      · split
        · simp [MsTree.flag,Bool.or_eq_false_iff] at hxs; exact hxs.1
        · exact hxs
      · split
        · split
          · simp [MsTree.flag,Bool.or_eq_false_iff] at hxs; exact hxs.2
          · exact hxs
        · split
          · split
            · simp [MsTree.flag,Bool.or_eq_false_iff] at hxs; simp [MsTree.flag,hxs.1,hxs.2]
            · exact hxs
          · split
            · rfl
            · exact hxs

theorem amSafe_shapes : ∀ m k, (∀ a b, amSafe m k (onePair a b) ↔ amSafe m k a ∧ amSafe m k b) ∧ (∀ a b, amSafe m k (twoUnion a b) ↔ amSafe m k a ∧ amSafe m k b) ∧ (∀ a, amSafe m k (oneAgg a) ↔ amSafe m k a) ∧ (∀ a b, amSafe m k (oneSign a b) ↔ amSafe m k a ∧ ((amEval m k a).cls = amClass m → amSafe m k b)) ∧ (∀ a, amSafe m k (onePk a)) ∧ (∀ a, amSafe m k (alPub a)) ∧ (∀ n, amSafe m k (alFresh n) ↔ n ≠ k) := by
    intro m k
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b; change (_ || _) = false ↔ _; exact Bool.or_eq_false_iff
    · intro a b; change ((amEval m k a).flag || ((amEval m k b).flag || false)) = false ↔ _; simp [amSafe, Bool.or_eq_false_iff]
    · intro a; change ((amEval m k a).flag || false) = false ↔ _; simp [amSafe]
    · intro a b
      classical
      change ((amEval m k a).flag || (if (amEval m k a).cls = amClass m then (amEval m k b).flag else false)) = false ↔ _
      by_cases h : (amEval m k a).cls = amClass m <;> simp [h,amSafe,Bool.or_eq_false_iff]
    · intro a; rfl
    · intro a; rfl
    · intro n; change ((Const.fresh n : Const) == .fresh k) = false ↔ n ≠ k; simp

theorem amClaim_fromPrem : ∀ {tr tr' : List (List Fact)} {i : Nat} {s x : Term} (owner p ag m idx : Dom thy.sig .msg) (r : Option (Dom thy.sig .msg)), (∀ f, alSeen tr f → alSeen tr' f) → EqE thy.equations thy.sig s owner.1 → EqE thy.equations thy.sig x m.1 → (∀ a : String, EqE thy.equations thy.sig owner.1 (alPub a) → alAt tr' i (oneF "ClaimHonest" [alPub a])) → alOrigin tr (oneF "Pk" [owner.1,p.1] true) → alOrigin tr (oneF "AggIsVerified" [ag.1,(match r with | none => oneDPair m (oneDPair p idx) | some tail => twoDUnion (oneDPair m (oneDPair p idx)) tail).1,alPub "Hurrrah"]) → amClaim tr' i s x := by
    intro tr tr' i s x owner p ag m idx r hm hs hx hc ho hv
    obtain ⟨a,k,ha,ep,hr,hh⟩ := ho
    have e := alPair_congr m (oneDPair p idx) m (oneDPair (oneDPk (alDFresh k)) idx) (.refl _) (alPair_congr p idx (oneDPk (alDFresh k)) idx ep (.refl _))
    refine ⟨a,k,m,idx,ag,r,hs.trans ha,hx,hc a ha,hm _ hr,hm _ hh,hm _ ?_⟩
    cases r with
    | none => exact alSeen_congr (alVerify_congr (.refl _) e.symm) hv
    | some tail =>
      apply alSeen_congr (alVerify_congr (.refl _) ?_) hv
      exact (alUnion_congr (oneDPair m (oneDPair p idx)) tail (oneDPair m (oneDPair (oneDPk (alDFresh k)) idx)) tail e (.refl _)).symm

theorem amFresh_safe : ∀ {m : Dom thy.sig .msg} {r : Rule} {σ : Subst} {k : String} {v : Var}, r ≠ rule_Register_pk → ((∃ p ∈ r.prems, p.subst σ = frFact (alFresh k)) → r = rule_Register_pk) → σ.valuation thy.sig → v.sort = .fresh → frFact (.var v) ∈ r.prems → amSafe m k (σ v) := by
    intro m r σ k v hr hh hσ hv hp
    obtain ⟨n,hn⟩ := (msPubFreshVal σ hσ).2 v hv
    rw [hn]
    apply ((amSafe_shapes m k).2.2.2.2.2.2 n).2
    intro h; subst n
    have e : (frFact (.var v)).subst σ = frFact (alFresh k) := by simp [frFact,Fact.subst,hn,alFresh]
    exact hr (hh ⟨_,hp,e⟩)

theorem amEval_cls : ∀ m k (t : Term), t.isGround → ∀ (w : t.wellSorted thy.sig) (s : t.sort ≼ .msg), (amEval m k t).cls = msClass ⟨t,w,s⟩ := by
    intro m k t
    refine Term.rec (motive_1 := fun t => ∀ (h : t.isGround) (w : t.wellSorted thy.sig) (s : t.sort ≼ .msg), (amEval m k t).cls = msClass ⟨t,w,s⟩)
      (motive_2 := fun ts => ∀ (xs : List MsMsg), xs.map Subtype.val = ts → (∀ t ∈ ts, t.isGround) → ts.map (fun t => (amEval m k t).cls) = xs.map msClass) ?_ ?_ ?_ ?_ ?_ t
    · intro c h w s
      change msConst c = _
      simp only [msConst, dif_pos s]
    · intro v h; simp at h
    · intro f ts ih g w s
      have wf := (Term.wellSorted_app f ts thy.sig).1 w
      have hex : ∃ xs : List MsMsg, xs.map Subtype.val = ts := by
        refine ⟨ts.attach.map (fun u => ⟨u.1,(wf.2.2 _ u.2).2,(wf.2.2 _ u.2).1⟩),?_⟩
        simp [List.map_map,Function.comp_def]
      obtain ⟨xs,hxs⟩ := hex
      have harg : ∀ t ∈ ts, t.isGround := by simpa using g
      have hh : f ∈ thy.sig.symbols ∧ f.arity = xs.length := ⟨wf.1, by rw [← hxs,List.length_map] at wf; exact wf.2.1⟩
      rw [amEval_app,amFn_cls,List.map_map,show (MsTree.cls ∘ amEval m k) = (fun t => (amEval m k t).cls) from rfl, ih xs hxs harg, msOp_lift]
      apply congrArg msClass
      apply Subtype.ext
      simp only [msApp,dif_pos hh,hxs]
    · intro xs hx _
      cases xs <;> simp_all
    · intro a as iha ihas xs hx hg
      cases xs with
      | nil => simp at hx
      | cons x xs =>
        simp only [List.map_cons,List.cons.injEq] at hx
        obtain ⟨rfl,he⟩ := hx
        rw [List.map_cons,List.map_cons,ihas xs he (fun t ht => hg t (by simp [ht])), iha (hg _ (by simp)) x.2.1 x.2.2]

theorem amProtected_congr : ∀ {m k f g}, Fact.EqE thy.equations thy.sig f g → amProtected m k g → amProtected m k f := by
    rintro m k ⟨s,xs⟩ ⟨s',ys⟩ ⟨hs,ht⟩
    change s = s' at hs; subst s'
    change List.Forall₂ (EqE thy.equations thy.sig) xs ys at ht
    have h : xs.map (amEval m k) = ys.map (amEval m k) := by
      induction ht with
      | nil => rfl
      | cons h1 h2 ih =>
        have he := Model.eval_sound (amModel_sat m k) msZero h1
        exact congrArg₂ List.cons he ih
    cases ht with
    | nil => simp [amProtected]
    | cons e1 h1 =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases h1 with
      | nil =>
        unfold amProtected
        split <;> simp_all [amSafe]
        all_goals split <;> simp_all
      | cons e2 h2 =>
        simp only [List.map_cons, List.cons.injEq] at h
        cases h2 with
        | nil =>
          unfold amProtected
          split <;> simp_all [amSafe]
          all_goals split <;> simp_all
        | cons e3 h3 =>
          simp only [List.map_cons, List.cons.injEq] at h
          cases h3 with
          | nil =>
            unfold amProtected
            split <;> simp_all [amSafe]
            all_goals split <;> simp_all
          | cons e4 h4 => simp [amProtected]

theorem amLtk_guard : ∀ {m S tr ns a k owner sk}, alRoster S tr ns → alEligible S tr ns a k → alOrigin tr (oneF "Ltk" [owner,sk] true) → (EqE thy.equations thy.sig owner (alPub a) → False) → amSafe m k sk := by
    intro m S tr ns a k owner sk hb he ho hn
    obtain ⟨b,n,eb,en,hr⟩ := ho
    apply (amSafe_congr en).2
    apply ((amSafe_shapes m k).2.2.2.2.2.2 n).2
    intro h; subst n
    have e := alOwner hb he hr
    subst b
    exact hn eb

theorem amClaim_firing : ∀ {tr : List (List Fact)} {acts : List Fact} {ri r : Rule} {σ : Subst} {v s x : Term}, ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → r ∈ thy.protocol → σ.valuation thy.sig → (∀ p ∈ r.prems, alOrigin tr (p.subst σ)) → (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig (oneF "Commit_message" [v,s,x]) (g.subst σ)) → amClaim (tr ++ [acts]) tr.length s x := by
    intro tr acts ri r σ v s x ha he hr hσ hp ⟨g,hg,eg⟩
    have hev : ∀ f ∈ r.acts, alAt (tr ++ [acts]) tr.length (f.subst σ) := fun f hf => (alAt_firing ha he).2 (.inr ⟨rfl,f,hf,Fact.EqE.refl _ _ _⟩)
    rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      all_goals repeat' (first | subst g | rcases hg with hg|hg)
      all_goals simp [oneF,Fact.EqE] at eg
      all_goals let own := alDVal σ hσ ⟨"Sensor",.pub⟩ rfl
      all_goals let d := fun n => alDVal σ hσ ⟨n,.msg⟩ rfl
      · refine amClaim_fromPrem own (d "pk") (d "aggregation") (d "m") (d "ind") (some (d "messagesAndKeys")) (fun _ h => alSeen_snoc.2 (.inl h)) eg.2.1 eg.2.2 ?_ ?_ ?_
        · intro a ea
          exact alAt_congr (alFact_congr1 ea.symm) (hev (oneF "ClaimHonest" [.var ⟨"Sensor",.pub⟩]) (by simp [rule_Valley_looksAtMessage,oneF]))
        · exact hp (oneF "Pk" [.var ⟨"Sensor",.pub⟩,.var ⟨"pk",.msg⟩] true) (by simp [rule_Valley_looksAtMessage,oneF])
        · exact hp (oneF "AggIsVerified" [.var ⟨"aggregation",.msg⟩,twoUnion (onePair (.var ⟨"m",.msg⟩) (onePair (.var ⟨"pk",.msg⟩) (.var ⟨"ind",.msg⟩))) (.var ⟨"messagesAndKeys",.msg⟩),alPub "Hurrrah"]) (by simp [rule_Valley_looksAtMessage,oneF,onePair,twoUnion,alPub])
      · refine amClaim_fromPrem own (d "pk") (d "aggregation") (d "m") (d "ind") none (fun _ h => alSeen_snoc.2 (.inl h)) eg.2.1 eg.2.2 ?_ ?_ ?_
        · intro a ea
          exact alAt_congr (alFact_congr1 ea.symm) (hev (oneF "ClaimHonest" [.var ⟨"Sensor",.pub⟩]) (by simp [rule_Valley_looksAtMessage_oneSignature,oneF]))
        · exact hp (oneF "Pk" [.var ⟨"Sensor",.pub⟩,.var ⟨"pk",.msg⟩] true) (by simp [rule_Valley_looksAtMessage_oneSignature,oneF])
        · exact hp (oneF "AggIsVerified" [.var ⟨"aggregation",.msg⟩,onePair (.var ⟨"m",.msg⟩) (onePair (.var ⟨"pk",.msg⟩) (.var ⟨"ind",.msg⟩)),alPub "Hurrrah"]) (by simp [rule_Valley_looksAtMessage_oneSignature,oneF,onePair,alPub])
    all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hg
    subst g
    simp [oneF,Fact.EqE,kFact] at eg

theorem amEval_iff : ∀ (m d : Dom thy.sig .msg) k, (amEval m k d.1).cls = amClass m ↔ EqE thy.equations thy.sig d.1 m.1 := by
    intro m d k
    rw [amEval_cls m k d.1 d.2.1.2 d.2.2 d.2.1.1]
    constructor
    · intro h
      exact Quotient.exact (s := msSetoid) h
    · intro h
      exact Quotient.sound (s := msSetoid) h

theorem amProtected_reveal : ∀ {m S tr ns tr' a k} {σ : Subst}, alRoster S tr ns → alEligible S tr ns a k → ¬ amPermitted m tr' a → (∀ f ∈ rule_Reveal_ltk.acts, alSeen tr' (f.subst σ)) → (∀ f ∈ rule_Reveal_ltk.prems, alOrigin tr (f.subst σ)) → amSafe m k (σ ⟨"ltk",.msg⟩) := by
    intro m S tr ns tr' a k σ hb he hn hev ho
    apply amLtk_guard hb he (owner := σ ⟨"A",.msg⟩)
    · exact ho (oneF "Ltk" [.var ⟨"A",.msg⟩,.var ⟨"ltk",.msg⟩] true) (by simp [rule_Reveal_ltk,oneF])
    · intro h
      apply hn; right
      apply alSeen_congr (alFact_congr1 h.symm)
      exact hev (oneF "LtkReveal" [.var ⟨"A",.msg⟩]) (by simp [rule_Reveal_ltk,oneF])

theorem amProtected_md : ∀ {m : Dom thy.sig .msg} {r : Rule} {σ : Subst} {k : String}, r ∈ MD.MDRules thy.sig → σ.valuation thy.sig → ((∃ p ∈ r.prems, p.subst σ = frFact (alFresh k)) → r = rule_Register_pk) → (∀ f ∈ r.prems, amProtected m k (f.subst σ)) → ∀ c ∈ r.concs, amProtected m k (c.subst σ) := by
    intro m r σ k hr hv hfr hp c hc
    simp only [MD.MDRules,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_image] at hr
    rcases hr with (rfl|rfl|rfl|rfl)|⟨f,_,rfl⟩
    · simp [MD.out] at hc
      subst c
      exact hp (oneF "Out" [MD.x 0]) (by simp [MD.out,oneF])
    · simp [MD.inn] at hc
      subst c
      exact hp (kFact (MD.x 0)) (by simp [MD.inn])
    · simp [MD.fresh] at hc
      subst c
      exact amFresh_safe (r := MD.fresh) (v := ⟨"x.0",.fresh⟩) (by intro e; have h := congrArg Rule.name e; contradiction) hfr hv rfl (by decide)
    · simp [MD.pub] at hc
      subst c
      obtain ⟨a,ea⟩ := (msPubFreshVal σ hv).1 ⟨"x.0",.pub⟩ rfl
      change amSafe m k (σ ⟨"x.0",.pub⟩)
      rw [ea]
      exact (amSafe_shapes m k).2.2.2.2.2.1 a
    · simp only [MD.fn,Multiset.mem_singleton] at hc
      subst c
      change amSafe m k ((Term.app f (MD.args f.arity)).subst σ)
      simp only [amSafe, Term.subst_app', amEval_app]
      apply amFn_safe
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨t,⟨u,hu,rfl⟩,rfl⟩ := ha
      exact hp (kFact u) (Multiset.mem_coe.2 (List.mem_map_of_mem hu))

theorem amClaim_mono : ∀ {tr acts i s x}, amClaim tr i s x → amClaim (tr ++ [acts]) i s x := by
    rintro tr acts i s x ⟨a,k,m,idx,ag,r,e,ex,hc,hr,hh,hv⟩
    exact ⟨a,k,m,idx,ag,r,e,ex,alAt_snoc.2 (.inl hc),alSeen_snoc.2 (.inl hr),alSeen_snoc.2 (.inl hh),alSeen_snoc.2 (.inl hv)⟩

theorem amVerifySafe_step : ∀ {tr : List (List Fact)} {acts : List Fact} {ri r : Rule} {σ : Subst} {m k}, ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → r ∈ thy.protocol → amVerifySafe m k tr → (∀ p ∈ r.prems, amProtected m k (p.subst σ)) → amVerifySafe m k (tr ++ [acts]) := by
    intro tr acts ri r σ m k ha he hr ht hp ag mk hv
    rw [alSeen_firing ha he] at hv
    rcases hv with hv|⟨g,hg,heq⟩
    · exact ht _ _ hv
    rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      all_goals repeat' (first | subst g | rcases hg with hg|hg)
      all_goals simp [alVerify,oneF,Fact.EqE] at heq
      exact (amSafe_congr heq.1).2 (hp (oneF "ValleyKeysLookedUp" [.var ⟨"messagesAndKeys",.msg⟩,.var ⟨"aggregation",.msg⟩]) (by simp [rule_Valley_verifies,oneF]))
    all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hg
    subst g
    simp [alVerify,oneF,Fact.EqE,kFact] at heq

theorem amSafe_signed : ∀ (m d : Dom thy.sig .msg) (k : String) (s : Term), EqE thy.equations thy.sig d.1 m.1 → EqE thy.equations thy.sig (oneSign d.1 (alFresh k)) s → ¬ amSafe m k s := by
    intro m d k s e h hs
    have hh := (amSafe_congr h).2 hs
    have hn := ((amSafe_shapes m k).2.2.2.1 d.1 (alFresh k)).1 hh |>.2
    exact (((amSafe_shapes m k).2.2.2.2.2.2 k).1 (hn ((amEval_iff m d k).2 e))) rfl

theorem amClaim_run : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i v s x, alAt tr i (oneF "Commit_message" [v,s,x]) → amClaim tr i s x := by
    intro S tr ns hr
    induction hr with
    | nil => simp [alAt]
    | @step S tr ns ri S' acts hrun hs ha hn ih =>
      obtain ⟨r,σ,hp,hσ,he,hf⟩ := alStep_get hs
      rcases hp with hp|rfl
      · intro i v s x hh
        rcases (alAt_firing ha he).1 hh with h|⟨rfl,h⟩
        · exact amClaim_mono (ih i v s x h)
        · apply amClaim_firing ha he hp hσ ?_ h
          intro p hp'
          obtain ⟨g,hg,eg⟩ := alStep_prem hs he p hp'
          exact alOrigin_congr eg ((alFull_run hrun).1.2.1 g hg)
      · obtain ⟨n,_,_,he⟩ := alFresh_step hs ha hσ (hf rfl)
        exact (hn _ he).elim
    | @fresh S tr ns ri S' acts x hrun hs ha hx hn ih =>
      obtain ⟨r,σ,hp,hσ,he,hf⟩ := alStep_get hs
      rcases hp with hp|rfl
      · exact (alNoFresh_step hs (alStep_fr_no_concs (alProtocol_noFr hp) he) _ hx).elim
      · obtain ⟨n,rfl,_,_⟩ := alFresh_step hs ha hσ (hf rfl)
        intro i v s x h
        exact amClaim_mono (ih i v s x ((alAt_snoc.1 h).resolve_right (by simp)))

theorem amProtected_sensor : ∀ {m S tr ns tr' a k} {σ : Subst}, σ.valuation thy.sig → alRoster S tr ns → alEligible S tr ns a k → ¬ amPermitted m tr' a → (∀ f ∈ rule_Sensor_send.acts, alSeen tr' (f.subst σ)) → (∀ f ∈ rule_Sensor_send.prems, alOrigin tr (f.subst σ)) → (amEval m k (σ ⟨"measurement",.fresh⟩)).cls = amClass m → amSafe m k (σ ⟨"sk",.fresh⟩) := by
    intro m S tr ns tr' a k σ hv hb he hn hev ho hm
    apply amLtk_guard hb he (owner := σ ⟨"Sensor",.pub⟩)
    · exact ho (oneF "Ltk" [.var ⟨"Sensor",.pub⟩,.var ⟨"sk",.fresh⟩] true) (by simp [rule_Sensor_send,oneF])
    · intro h
      apply hn; left
      have em := (amEval_iff m (alDVal σ hv ⟨"measurement",.fresh⟩ rfl) k).1 hm
      apply alSeen_congr (alFact_congr2 h.symm em.symm)
      exact hev (oneF "Running_aliveness_message" [.var ⟨"Sensor",.pub⟩,.var ⟨"measurement",.fresh⟩]) (by simp [rule_Sensor_send,oneF])

theorem amVerify_restr_single : ∀ {tr : List (List Fact)} (θ : Valuation thy.sig) (m d idx ag : Dom thy.sig .msg) (k : String), EqE thy.equations thy.sig d.1 m.1 → thy.Admissible (Trace.ofLists tr) → alSeen tr (alHon k) → alSeen tr (alVerify ag.1 (alKeys d k idx none).1) → ¬ amVerifySafe m k tr := by
    intro tr θ m d idx ag k ed had hh hv hs
    obtain ⟨j,hj⟩ := hv
    have h1 := had restriction_OneSignaturePerMessageKeyPair_OneSignature (by simp [thy]) θ ag d (alDFresh k) idx (twoTime ((j : Rat)+1))
    obtain ⟨si,hi⟩ := h1 (alAt_formula.2 ⟨j,rfl,hj⟩)
    obtain ⟨l,hl,hl'⟩ := alAt_formula.1 hi
    have hx : alAt tr l (alVerify (oneAgg (onePair si.1 idx.1)) (alKeys d k idx none).1) := hl'
    have h2 := had restriction_Verification_Secure_OneSignature (by simp [thy]) θ si d (alDFresh k) idx (twoTime ((l : Rat)+1))
    rcases h2 (alAt_formula.2 ⟨l,rfl,hx⟩) with hn|he
    · obtain ⟨q,hq⟩ := hh
      exact hn ⟨twoTime ((q : Rat)+1),alAt_formula.2 ⟨q,rfl,hq⟩⟩
    · have hp := hs _ _ ⟨l,hx⟩
      have h := ((amSafe_shapes m k).2.2.1 _).1 hp
      exact amSafe_signed m d k si.1 ed he (((amSafe_shapes m k).1 _ _).1 h).1

theorem amVerify_restr_many : ∀ {tr : List (List Fact)} (θ : Valuation thy.sig) (m d idx ag tail : Dom thy.sig .msg) (k : String), EqE thy.equations thy.sig d.1 m.1 → thy.Admissible (Trace.ofLists tr) → alSeen tr (alHon k) → alSeen tr (alVerify ag.1 (alKeys d k idx (some tail)).1) → ¬ amVerifySafe m k tr := by
    intro tr θ m d idx ag tail k ed had hh hv hs
    obtain ⟨j,hj⟩ := hv
    have h1 := had restriction_OneSignaturePerMessageKeyPair (by simp [thy]) θ ag d (alDFresh k) idx tail (twoTime ((j : Rat)+1))
    obtain ⟨si,rest,hi⟩ := h1 (alAt_formula.2 ⟨j,rfl,hj⟩)
    obtain ⟨l,hl,hl'⟩ := alAt_formula.1 hi
    have hx : alAt tr l (alVerify (oneAgg (twoUnion (onePair si.1 idx.1) rest.1)) (alKeys d k idx (some tail)).1) := hl'
    have h2 := had restriction_Verification_Secure (by simp [thy]) θ si rest d (alDFresh k) idx tail (twoTime ((l : Rat)+1))
    rcases h2 (alAt_formula.2 ⟨l,rfl,hx⟩) with hn|he
    · obtain ⟨q,hq⟩ := hh
      exact hn ⟨twoTime ((q : Rat)+1),alAt_formula.2 ⟨q,rfl,hq⟩⟩
    · have hp := hs _ _ ⟨l,hx⟩
      have h := ((amSafe_shapes m k).2.2.1 _).1 hp
      have h' := ((amSafe_shapes m k).2.1 _ _).1 h |>.1
      exact amSafe_signed m d k si.1 ed he (((amSafe_shapes m k).1 _ _).1 h').1

theorem amNotPermitted_mono : ∀ {m tr acts a}, ¬ amPermitted m (tr ++ [acts]) a → ¬ amPermitted m tr a := by
    intro m tr acts a h hp
    apply h
    exact hp.imp (fun e => alSeen_snoc.2 (.inl e)) (fun e => alSeen_snoc.2 (.inl e))

theorem amProtected_protocol : ∀ {S tr ns tr' a k m} {r : Rule} {σ : Subst}, r ∈ thy.rules → σ.valuation thy.sig → alRoster S tr ns → alEligible S tr ns a k → ¬ amPermitted m tr' a → ((∃ p ∈ r.prems, p.subst σ = frFact (alFresh k)) → r = rule_Register_pk) → (∀ f ∈ r.acts, alSeen tr' (f.subst σ)) → (∀ f ∈ r.prems, alOrigin tr (f.subst σ)) → (∀ f ∈ r.prems, amProtected m k (f.subst σ)) → ∀ c ∈ r.concs, amProtected m k (c.subst σ) := by
    intro S tr ns tr' a k m r σ hr hv hb hel hn hfr hev ho hp c hc
    obtain ⟨hpair,hunion,hagg,hsign,hpk,hpub,_⟩ := amSafe_shapes m k
    change ∀ a b, amSafe m k (.app ⟨"pair",2⟩ [a,b]) ↔ amSafe m k a ∧ amSafe m k b at hpair
    change ∀ a b, amSafe m k (.app ⟨"union",2⟩ [a,b]) ↔ amSafe m k a ∧ amSafe m k b at hunion
    change ∀ a, amSafe m k (.app ⟨"agg",1⟩ [a]) ↔ amSafe m k a at hagg
    change ∀ a b, amSafe m k (.app ⟨"sign",2⟩ [a,b]) ↔ amSafe m k a ∧ ((amEval m k a).cls = amClass m → amSafe m k b) at hsign
    change ∀ a, amSafe m k (.app ⟨"pk",1⟩ [a]) at hpk
    have hfs : ∀ v, v.sort = .fresh → frFact (.var v) ∈ r.prems → r.name ≠ "Register_pk" → amSafe m k (σ v) := by
      intro v hv' hp' hneq
      exact amFresh_safe (fun e => hneq (congrArg Rule.name e)) hfr hv hv' hp'
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hc
    all_goals repeat' (first | subst c | rcases hc with hc|hc)
    all_goals try (solve | trivial)
    all_goals try (have hmeas := hfs ⟨"measurement",.fresh⟩ rfl (show frFact (.var ⟨"measurement",.fresh⟩) ∈ rule_Sensor_send.prems from by decide) (by decide))
    all_goals try (have hi1 := hfs ⟨"index_1",.fresh⟩ rfl (show frFact (.var ⟨"index_1",.fresh⟩) ∈ rule_Glacier_receives_first.prems from by decide) (by decide))
    all_goals try (have hii := hfs ⟨"index_i",.fresh⟩ rfl (show frFact (.var ⟨"index_i",.fresh⟩) ∈ rule_Glacier_receives.prems from by decide) (by decide))
    all_goals try have hsk := amProtected_sensor hv hb hel hn hev ho
    all_goals try have hltk := amProtected_reveal hb hel hn hev ho
    all_goals simp [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,Fact.subst,amProtected,hpair,hunion,hagg,hsign,hpk] at hp ⊢
    all_goals try (solve | tauto)
    all_goals obtain ⟨b,eb⟩ := (msPubFreshVal σ hv).1 ⟨"Sensor",.pub⟩ rfl
    all_goals have hsa : amSafe m k (σ ⟨"Sensor",.pub⟩) := by rw [eb]; exact hpub b
    all_goals tauto

theorem amInv_fresh : ∀ {S S' : List Fact} {tr ns m} {n : String}, amInv m S tr ns → alFresh n ∉ ns → (S' : Multiset Fact) = (S : Multiset Fact) + {frFact (alFresh n)} → amInv m S' (tr ++ [[]]) (alFresh n :: ns) := by
    intro S S' tr ns m n ih hn he a k hel hno
    have hm : ∀ f ∈ S', f ∈ S ∨ f = frFact (alFresh n) := by
      intro f hf
      rw [← Multiset.mem_coe,he,Multiset.mem_add,Multiset.mem_singleton] at hf
      exact hf.imp Multiset.mem_coe.1 id
    obtain ⟨hp,hv⟩ := ih a k (alEligible_fresh hn he hel) (amNotPermitted_mono hno)
    refine ⟨?_,?_⟩
    · intro f hf; rcases hm f hf with hf|rfl
      · exact hp f hf
      · trivial
    · intro ag mk hh
      exact hv ag mk ((alSeen_snoc.1 hh).resolve_right (by simp))

theorem amInv_step : ∀ {S S' : List Fact} {tr : List (List Fact)} {ns} {acts : List Fact} {ri r : Rule} {σ : Subst} {m}, LStep thy.equations thy.sig thy.protocol S ri S' → ri.acts = ↑acts → ri.EqE thy.equations thy.sig (r.subst σ) → r ∈ thy.protocol → σ.valuation thy.sig → (∀ t, frFact t ∈ S → ∃ k, t = alFresh k) → alRoster S tr ns → (∀ f ∈ S, alOrigin tr f) → amInv m S tr ns → amInv m S' (tr ++ [acts]) ns := by
    intro S S' tr ns acts ri r σ m hs ha he hr hv hshape hb ho ih a k hel hn
    have hpres : ∀ p ∈ r.prems, alOrigin tr (p.subst σ) := by
      intro p hp'
      obtain ⟨g,hg,eg⟩ := alStep_prem hs he p hp'
      exact alOrigin_congr eg (ho g hg)
    have hev : ∀ f ∈ r.acts, alSeen (tr ++ [acts]) (f.subst σ) := fun f hf => (alSeen_firing ha he).2 (.inr ⟨f,hf,Fact.EqE.refl _ _ _⟩)
    obtain ⟨hel',hfr⟩ := alEligible_step hs ha he hr hv hshape hb hel
    obtain ⟨hsafe,hverify⟩ := ih a k hel' (amNotPermitted_mono hn)
    have hpre : ∀ p ∈ r.prems, amProtected m k (p.subst σ) := by
      intro p hp'
      obtain ⟨g,hg,eg⟩ := alStep_prem hs he p hp'
      exact amProtected_congr eg (hsafe g hg)
    have hcon : ∀ c ∈ r.concs, amProtected m k (c.subst σ) := by
      rcases hr with hr|hr
      · exact amProtected_protocol hr hv hb hel' hn hfr hev hpres hpre
      · exact amProtected_md hr hv hfr hpre
    refine ⟨?_,amVerifySafe_step ha he hr hverify hpre⟩
    intro f hf
    rcases hs.mem_succ hf with hf|hf
    · exact hsafe f hf
    · obtain ⟨g,hg,eg⟩ := he.2.2.2.mem hf
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.1 hg
      exact amProtected_congr eg (hcon p hp)

theorem amInv_run : ∀ {S tr ns} (m : Dom thy.sig .msg), Run thy.equations thy.sig thy.protocol S tr ns → amInv m S tr ns := by
    intro S tr ns m hr
    induction hr with
    | nil => intro a k he hn; exact ⟨by simp,by simp [amVerifySafe,alSeen,alAt]⟩
    | @step S tr ns ri S' acts hrun hs ha hn ih =>
      obtain ⟨r,σ,hp,hσ,he,hf⟩ := alStep_get hs
      rcases hp with hp|rfl
      · have h := (alFull_run hrun).1
        exact amInv_step hs ha he hp hσ (alFrShape_run hrun) h.1 h.2.1 ih
      · obtain ⟨n,_,_,he⟩ := alFresh_step hs ha hσ (hf rfl)
        exact (hn _ he).elim
    | @fresh S tr ns ri S' acts x hrun hs ha hx hn ih =>
      obtain ⟨r,σ,hp,hσ,he,hf⟩ := alStep_get hs
      rcases hp with hp|rfl
      · exact (alNoFresh_step hs (alStep_fr_no_concs (alProtocol_noFr hp) he) _ hx).elim
      · obtain ⟨n,rfl,heq,hnew⟩ := alFresh_step hs ha hσ (hf rfl)
        have eq : x = alFresh n := alNewFresh_unique hx hnew
        subst x
        exact amInv_fresh ih hn heq

def waValley : Term := alPub "otherValley"
def waCommit : List Fact := [oneF "Commit" [waValley,oneA], oneF "Commit_message" [waValley,oneA,oneM], oneF "ClaimSigned" [oneA,oneM], oneF "ClaimHonest" [oneA], oneF "ClaimHonest" [waValley]]
def waTrace : List (List Fact) := oneTrace ++ [waCommit]
def waLtk : Fact := oneF "Ltk" [oneA,oneSk] true
def waPk : Fact := oneF "Pk" [oneA,onePk oneSk] true
def waOut (t : Term) : Fact := oneF "Out" [t]
def waIn (t : Term) : Fact := oneF "In" [t]
def waGl : Fact := oneF "Glacier" [onePair oneS oneI,oneNames]
def waReceived : Fact := oneF "ValleyReceivedAggregation" [oneSig,oneNames]
def waLookedUp : Fact := oneF "ValleyKeysLookedUp" [oneKeys,oneSig]
def waVerified : Fact := oneF "AggIsVerified" [oneSig,oneKeys,.const (.pub "Hurrrah")]

theorem waFormula_snoc : ∀ (tr : List (List Fact)) (acts : List Fact), (∀ g ∈ acts, g.symbol.name ≠ "VerifyAgg" ∧ g.symbol.name ≠ "RegisterHonestKey") → ∀ φ : Formula, ngFormula φ → ∀ θ : Valuation thy.sig, (φ.sat thy.equations thy.sig (Trace.ofLists (tr ++ [acts])) θ ↔ φ.sat thy.equations thy.sig (Trace.ofLists tr) θ) := by
    intro tr acts hacts φ
    induction φ with
    | act f i =>
      intro hf θ
      change f.symbol.name = "VerifyAgg" ∨ f.symbol.name = "RegisterHonestKey" at hf
      simp only [alAt_formula, alAt_snoc]
      constructor
      · rintro ⟨j,hj,ht | ⟨_,g,hg,he⟩⟩
        · exact ⟨j,hj,ht⟩
        · have hn : f.symbol.name = g.symbol.name := congrArg FactSymbol.name he.1
          rw [hn] at hf
          exact (hf.elim (hacts g hg).1 (hacts g hg).2).elim
      · rintro ⟨j,hj,ht⟩
        exact ⟨j,hj,.inl ht⟩
    | top | bot | tplt | tpeq => intro hf; contradiction
    | eq t u => intros; rfl
    | not a ih => intro hf θ; exact not_congr (ih hf θ)
    | and a b ia ib => intro hf θ; exact and_congr (ia hf.1 θ) (ib hf.2 θ)
    | or a b ia ib => intro hf θ; exact or_congr (ia hf.1 θ) (ib hf.2 θ)
    | imp a b ia ib => intro hf θ; exact imp_congr (ia hf.1 θ) (ib hf.2 θ)
    | all v a ih =>
      intro hf θ
      simp only [Formula.sat]
      exact forall_congr' (fun u => ih hf (θ.upd v u))
    | ex v a ih =>
      intro hf θ
      simp only [Formula.sat]
      exact exists_congr (fun u => ih hf (θ.upd v u))

theorem waRestrictions_extend : ∀ (tr acts : List Fact) (_ : True), True := by
  intros; trivial

theorem waPrefix : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2,waVerified] oneTrace [oneI,oneM,oneSk] := by
    have r0 : Run thy.equations thy.sig thy.protocol [] [] [] := .nil
    have r1 : Run thy.equations thy.sig thy.protocol [frFact oneSk] [[]] [oneSk] :=
      Run.freshValue "oneKey" r0 (by simp)
    have r2 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk)] [[],oneReg] [oneSk] := by
      apply Run.step_exact rule_Register_pk (Subst.ofList [(⟨"ltkA",.fresh⟩,oneSk),(⟨"A",.pub⟩,oneA)]) [] r1
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,oneA]) | rfl | decide
    have r3 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),frFact oneM] [[],oneReg,[]] [oneM,oneSk] :=
      Run.freshValue "oneMeasurement" r2 (by decide)
    have r4 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),waOut oneWire1] [[],oneReg,[],oneSensor] [oneM,oneSk] := by
      apply Run.step_exact rule_Sensor_send (Subst.ofList [(⟨"Sensor",.pub⟩,oneA),(⟨"sk",.fresh⟩,oneSk),(⟨"measurement",.fresh⟩,oneM),(⟨"Valley",.pub⟩,.const (.pub "oneValley"))]) [waLtk,waPk,waOut (onePk oneSk)] r3
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSk,oneM,oneA]) | rfl | decide
    have r5 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1] [[],oneReg,[],oneSensor,[]] [oneM,oneSk] := by
      apply Run.step_exact MD.out (Subst.ofList [(⟨"x.0",.msg⟩,oneWire1)]) [waLtk,waPk,waOut (onePk oneSk)] r4
      all_goals first | exact Theory.md_mem_allRules (MD.out_mem _) | exact Subst.valuation_ofList _ (by simp [oneWire1,onePair,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
    have r6 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waIn oneWire1] [[],oneReg,[],oneSensor,[],[kFact oneWire1]] [oneM,oneSk] := by
      apply Run.step_exact MD.inn (Subst.ofList [(⟨"x.0",.msg⟩,oneWire1)]) [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1] r5
      all_goals first | exact Theory.md_mem_allRules (MD.inn_mem _) | exact Subst.valuation_ofList _ (by simp [oneWire1,onePair,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
    have r7 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waIn oneWire1,frFact oneI] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[]] [oneI,oneM,oneSk] :=
      Run.freshValue "oneIndex" r6 (by decide)
    have r8 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waGl,waOut oneI] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier] [oneI,oneM,oneSk] := by
      apply Run.step_exact rule_Glacier_receives_first (Subst.ofList [(⟨"m1",.msg⟩,oneM),(⟨"Sensor_1",.pub⟩,oneA),(⟨"s1",.msg⟩,oneS),(⟨"index_1",.fresh⟩,oneI)]) [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1] r7
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
    have r9 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,waOut oneWire2] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[]] [oneI,oneM,oneSk] := by
      apply Run.step_exact rule_Glacier_sends (Subst.ofList [(⟨"signatures",.msg⟩,onePair oneS oneI),(⟨"messagesAndNames",.msg⟩,oneNames)]) [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI] r8
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneNames,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
    have rw2 : (Subst.ofList [(⟨"x.0",.msg⟩,oneWire2)]).valuation thy.sig :=
      Subst.valuation_ofList _ (by simp [oneWire2,oneSig,oneAgg,oneNames,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted])
    have r10 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[],[]] [oneI,oneM,oneSk] := by
      apply Run.step_exact MD.out _ [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI] r9 (Theory.md_mem_allRules (MD.out_mem _)) rw2
      all_goals first | rfl | decide
    have r11 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2,waIn oneWire2] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[],[],[kFact oneWire2]] [oneI,oneM,oneSk] := by
      apply Run.step_exact MD.inn _ [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2] r10 (Theory.md_mem_allRules (MD.inn_mem _)) rw2
      all_goals first | rfl | decide
    have r12 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2,waReceived] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[],[],[kFact oneWire2],[]] [oneI,oneM,oneSk] := by
      apply Run.step_exact rule_Valley_Receives_aggregation (Subst.ofList [(⟨"aggregation",.msg⟩,oneSig),(⟨"messagesAndNames",.msg⟩,oneNames)]) [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2] r11
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSig,oneAgg,oneNames,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
    have r13 : Run thy.equations thy.sig thy.protocol [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2,waLookedUp] [[],oneReg,[],oneSensor,[],[kFact oneWire1],[],oneGlacier,[],[],[kFact oneWire2],[],[]] [oneI,oneM,oneSk] := by
      apply Run.step_exact rule_Valley_LookupKey_singel (Subst.ofList [(⟨"aggregation",.msg⟩,oneSig),(⟨"Sensor_1",.pub⟩,oneA),(⟨"m1",.msg⟩,oneM),(⟨"index_1",.msg⟩,oneI),(⟨"pk1",.msg⟩,onePk oneSk)]) [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2] r12
      all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSig,oneAgg,onePk,onePair,oneI,oneS,oneSign,oneA,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide
    apply Run.step_exact rule_Valley_verifies (Subst.ofList [(⟨"aggregation",.msg⟩,oneSig),(⟨"messagesAndKeys",.msg⟩,oneKeys)]) [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2] r13
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSig,oneKeys,oneAgg,onePk,onePair,oneI,oneS,oneSign,oneM,oneSk,thy,Term.wellSorted]) | rfl | decide

theorem waSeen_filter : ∀ {f : Fact}, alSeen waTrace f → ∃ g ∈ waTrace.flatten.filter (fun g => g.symbol.name == f.symbol.name), Fact.EqE thy.equations thy.sig f g := by
    rintro f ⟨j,acts,ht,g,hg,he⟩
    have hm : g ∈ waTrace.flatten := List.mem_flatten.mpr ⟨acts,List.mem_of_getElem? ht,hg⟩
    exact ⟨g,List.mem_filter.mpr ⟨hm, by simp [← congrArg FactSymbol.name he.1]⟩,he⟩

theorem waAdmissible : thy.Admissible (Trace.ofLists waTrace) := by
    have base : thy.Admissible (Trace.ofLists oneTrace) := by
      intro ρ hρ
      simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
      rcases hρ with h | h | rfl | h | h | rfl | rfl | rfl | h | h | h | h
      all_goals first
        | exact oneRestriction_consistency
        | exact oneRestriction_secure
        | exact oneRestriction_signature
        | exact oneRestriction_message
        | exact oneRestriction_vacuous ρ (by tauto)
    intro ρ hρ θ
    apply (waFormula_snoc oneTrace waCommit ?_ ρ (ngRestrictionsSafe ρ hρ).2 θ).2
    · exact base ρ hρ θ
    · intro g hg
      simp only [waCommit, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl <;> decide

theorem waRun : ∃ S ns, Run thy.equations thy.sig thy.protocol S waTrace ns := by
    refine ⟨[waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2,oneF "ValleyDidKeyLookup" [waValley,oneA]], [oneI,oneM,oneSk], ?_⟩
    apply Run.step_exact rule_Valley_looksAtMessage_oneSignature (Subst.ofList [(⟨"aggregation",.msg⟩,oneSig),(⟨"m",.msg⟩,oneM),(⟨"pk",.msg⟩,onePk oneSk),(⟨"ind",.msg⟩,oneI),(⟨"Sensor",.pub⟩,oneA),(⟨"Valley",.pub⟩,waValley)]) [waLtk,waPk,waOut (onePk oneSk),kFact oneWire1,waOut oneI,kFact oneWire2] waPrefix
    all_goals first | exact Theory.mem_allRules_of_mem (by simp [thy]) | exact Subst.valuation_ofList _ (by simp [oneSig,oneAgg,onePk,onePair,oneI,oneS,oneSign,oneM,oneSk,oneA,waValley,alPub,thy,Term.wellSorted]) | rfl | decide

theorem waNoReveal : ∀ c : Term, ¬ alSeen waTrace (oneF "LtkReveal" [c]) := by
    intro c h
    obtain ⟨g,hg,_⟩ := waSeen_filter h
    change g ∈ ([] : List Fact) at hg
    simpa using hg

theorem waCommit_at : alAt waTrace 14 (oneF "Commit" [waValley,oneA]) := by
    exact ⟨waCommit,rfl,oneF "Commit" [waValley,oneA],by simp [waCommit],Fact.EqE.refl _ _ _⟩

theorem waNoRunning : ¬ alSeen waTrace (oneF "Running_weakAgreement" [oneA,waValley]) := by
    intro h
    obtain ⟨g,hg,he⟩ := waSeen_filter h
    change g ∈ [oneF "Running_weakAgreement" [oneA,.const (.pub "oneValley")]] at hg
    have hg' : g = oneF "Running_weakAgreement" [oneA,.const (.pub "oneValley")] := by simpa using hg
    subst g
    have hargs : EqE thy.equations thy.sig oneA oneA ∧ EqE thy.equations thy.sig waValley (.const (.pub "oneValley")) := by
      simpa [oneF] using he.2
    have hc := alConst_inj (show EqE thy.equations thy.sig (.const (.pub "otherValley")) (.const (.pub "oneValley")) from hargs.2)
    exact (by decide : Const.pub "otherValley" ≠ Const.pub "oneValley") hc

inductive ZTree where
  | leaf : MsQ → ZTree
  | pair : ZTree → ZTree → ZTree
  | sign : ZTree → ZTree → ZTree

noncomputable def ZTree.cls : ZTree → MsQ
  | .leaf q => q
  | .pair a b => msOp ⟨"pair",2⟩ [a.cls,b.cls]
  | .sign a b => msOp ⟨"sign",2⟩ [a.cls,b.cls]

noncomputable def zFn (f : FunctionSymbol) (xs : List ZTree) : ZTree :=
  let q := msOp f (xs.map ZTree.cls)
  match f.name,xs with
  | "pair",[a,b] => .pair a b
  | "sign",[a,b] => .sign a b
  | "fst",[.pair a _] => a
  | "snd",[.pair _ b] => b
  | _,_ => .leaf q

noncomputable def zModel : Model := ⟨ZTree, fun c => .leaf (msConst c), zFn⟩
noncomputable def zEval (t : Term) : ZTree := zModel.eval (fun _ => .leaf (msClass msBase)) t

structure ZEntry where
  msg : Dom thy.sig .msg
  key : String
  idx : Dom thy.sig .msg

def ZEntry.encode (e : ZEntry) : Dom thy.sig .msg := alKeys e.msg e.key e.idx none

def zPack : List (Dom thy.sig .msg) → Dom thy.sig .msg
  | [] => alDPub ""
  | [a] => a
  | a :: b :: bs => twoDUnion a (zPack (b :: bs))

def zKeys (tr : List (List Fact)) (t : Term) : Prop :=
  ∃ es : List ZEntry, es ≠ [] ∧ (∀ e ∈ es, alSeen tr (alHon e.key)) ∧
    EqE thy.equations thy.sig t (zPack (es.map ZEntry.encode)).1

def zState (tr : List (List Fact)) (f : Fact) : Prop :=
  match f.symbol.name, f.args with
  | "ValleyLookupKey", [mk,_,_] | "ValleyKeysLookedUp", [mk,_] => zKeys tr mk
  | _,_ => True

def zVerifyInv (tr : List (List Fact)) : Prop :=
  ∀ ag mk, alSeen tr (alVerify ag mk) → zKeys tr mk

theorem zModel_sat : zModel.Satisfies thy.equations := by
  intro e he ρ
  change Var → ZTree at ρ
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at he
  obtain ⟨_,_,hv,hc,ha⟩ := msOp_equations
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    simp [zModel,Model.eval,Model.evalList,zFn,ZTree.cls] <;> first | rfl | exact hv _ _ | exact hc _ _ | exact ha _ _ _

theorem zKeys_mono : ∀ {tr acts t}, zKeys tr t → zKeys (tr ++ [acts]) t := by
  rintro tr acts t ⟨es,hn,hh,he⟩
  exact ⟨es,hn,fun e hm => alSeen_snoc.2 (.inl (hh e hm)),he⟩

theorem zFn_cls : ∀ (f : FunctionSymbol) (xs : List ZTree), f ∈ thy.sig.symbols → (zFn f xs).cls = msOp f (xs.map ZTree.cls) := by
  intro f xs hf
  obtain ⟨hfst,hsnd,_,_,_⟩ := msOp_equations
  simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold zFn <;> split <;> first | rfl | simp_all [ZTree.cls]

theorem zEval_cls : ∀ (t : Term) (h : t.isGround) (w : t.wellSorted thy.sig) (s : t.sort ≼ .msg), (zEval t).cls = msClass ⟨t,w,s⟩ := by
  intro t
  refine Term.rec (motive_1 := fun t => ∀ (h : t.isGround) (w : t.wellSorted thy.sig) (s : t.sort ≼ .msg), (zEval t).cls = msClass ⟨t,w,s⟩) (motive_2 := fun ts => ∀ (xs : List MsMsg), xs.map Subtype.val = ts → (∀ t ∈ ts, t.isGround) → ts.map (fun t => (zEval t).cls) = xs.map msClass) ?_ ?_ ?_ ?_ ?_ t
  · intro c h w s
    change msConst c = _
    simp only [msConst, dif_pos s]
  · intro v h; simp at h
  · intro f ts ih g w s
    have wf := (Term.wellSorted_app f ts thy.sig).1 w
    have hex : ∃ xs : List MsMsg, xs.map Subtype.val = ts := by
      refine ⟨ts.attach.map (fun u => ⟨u.1,(wf.2.2 _ u.2).2,(wf.2.2 _ u.2).1⟩),?_⟩
      simp [List.map_map,Function.comp_def]
    obtain ⟨xs,hxs⟩ := hex
    have harg : ∀ t ∈ ts, t.isGround := by simpa using g
    have hh : f ∈ thy.sig.symbols ∧ f.arity = xs.length := ⟨wf.1, by rw [← hxs,List.length_map] at wf; exact wf.2.1⟩
    have ev : zEval (.app f ts) = zFn f (ts.map zEval) := Model.eval_app _ _ _ _
    rw [ev,zFn_cls f _ wf.1,List.map_map,show (ZTree.cls ∘ zEval) = (fun t => (zEval t).cls) from rfl, ih xs hxs harg, msOp_lift]
    apply congrArg msClass
    apply Subtype.ext
    simp only [msApp,dif_pos hh,hxs]
  · intro xs hx _
    cases xs <;> simp_all
  · intro a as iha ihas xs hx hg
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      simp only [List.map_cons,List.cons.injEq] at hx
      obtain ⟨rfl,he⟩ := hx
      rw [List.map_cons,List.map_cons,ihas xs he (fun t ht => hg t (List.mem_cons_of_mem _ ht))]
      congr 1
      exact iha (hg _ (by simp)) x.2.1 x.2.2

theorem zState_mono : ∀ {tr acts f}, zState tr f → zState (tr ++ [acts]) f := by
  rintro tr acts ⟨s,xs⟩
  unfold zState
  split <;> first | exact zKeys_mono | trivial

theorem zState_congr : ∀ {tr f g}, Fact.EqE thy.equations thy.sig f g → zState tr g → zState tr f := by
  rintro tr ⟨sf,xs⟩ ⟨sg,ys⟩ ⟨h,he⟩
  change sf = sg at h
  subst sg
  have hk : ∀ {a b}, EqE thy.equations thy.sig a b → zKeys tr b → zKeys tr a := by
    rintro a b e ⟨es,hn,hh,hb⟩
    exact ⟨es,hn,hh,e.trans hb⟩
  unfold zState
  simp only
  cases he with
  | nil => simp
  | cons h1 he =>
    cases he with
    | nil => simp
    | cons h2 he =>
      cases he with
      | nil => by_cases h : sf.name = "ValleyKeysLookedUp" <;> simp [h]; exact hk h1
      | cons h3 he =>
        cases he with
        | nil => by_cases h : sf.name = "ValleyLookupKey" <;> simp [h]; exact hk h1
        | cons _ _ => simp

theorem zUnion_assoc : ∀ (a b c : Dom thy.sig .msg), EqE thy.equations thy.sig (twoUnion (twoUnion a.1 b.1) c.1) (twoUnion a.1 (twoUnion b.1 c.1)) := by
  intro a b c
  let v := fun i : String => Term.var ⟨i,.msg⟩
  let e : Equation := ⟨twoUnion (twoUnion (v "x.1") (v "x.2")) (v "x.3"),twoUnion (v "x.1") (twoUnion (v "x.2") (v "x.3"))⟩
  let l : List (Var × Term) := [(⟨"x.1",.msg⟩,a.1),(⟨"x.2",.msg⟩,b.1),(⟨"x.3",.msg⟩,c.1)]
  have h := EqE.ax (E := thy.equations) (sig := thy.sig) e (Subst.ofList l) (by simp [thy,e,v,twoUnion]) (by simp [e,v,twoUnion,Equation.wellSorted,thy,Term.wellSorted,Term.sort]) (Subst.wellSorted_ofList l (by simp [l,a.2.2,a.2.1.1,b.2.2,b.2.1.1,c.2.2,c.2.1.1]))
  exact h

theorem zSign_inj : ∀ (m n k l : Dom thy.sig .msg), EqE thy.equations thy.sig (oneSign m.1 k.1) (oneSign n.1 l.1) → EqE thy.equations thy.sig m.1 n.1 ∧ EqE thy.equations thy.sig k.1 l.1 := by
  intro m n k l h
  have e := Model.eval_sound zModel_sat (fun _ => ZTree.leaf (msClass msBase)) h
  change ZTree.sign (zEval m.1) (zEval k.1) = ZTree.sign (zEval n.1) (zEval l.1) at e
  have he (a b : Dom thy.sig .msg) (hh : zEval a.1 = zEval b.1) : EqE thy.equations thy.sig a.1 b.1 := by
    have hc := congrArg ZTree.cls hh
    rw [zEval_cls _ a.2.1.2 a.2.2 a.2.1.1,zEval_cls _ b.2.1.2 b.2.2 b.2.1.1] at hc
    exact Quotient.exact hc
  injection e with hm hk
  exact ⟨he m n hm,he k l hk⟩

theorem zKey_cons : ∀ {tr} (m i : Dom thy.sig .msg) (k : String) (p r : Dom thy.sig .msg), alSeen tr (alHon k) → EqE thy.equations thy.sig p.1 (onePk (alFresh k)) → zKeys tr r.1 → zKeys tr (twoUnion (onePair m.1 (onePair p.1 i.1)) r.1) := by
  rintro tr m i k p r hh hp ⟨es,hn,hh',hr⟩
  let e : ZEntry := ⟨m,k,i⟩
  refine ⟨e::es,by simp,?_,?_⟩
  · intro d hd; rcases List.mem_cons.1 hd with rfl|hd
    · exact hh
    · exact hh' _ hd
  · cases es with
    | nil => contradiction
    | cons a as =>
      exact alUnion_congr (oneDPair m (oneDPair p i)) r e.encode (zPack ((a::as).map ZEntry.encode)) (alPair_congr m _ m _ (.refl _) (alPair_congr p i (oneDPk (alDFresh k)) i hp (.refl _))) hr

theorem zKey_single : ∀ {tr} (m i : Dom thy.sig .msg) (k : String) (p : Dom thy.sig .msg), alSeen tr (alHon k) → EqE thy.equations thy.sig p.1 (onePk (alFresh k)) → zKeys tr (onePair m.1 (onePair p.1 i.1)) := by
  intro tr m i k p hh hp
  refine ⟨[⟨m,k,i⟩],by simp,?_,?_⟩
  · intro e he; simp at he; subst e; exact hh
  · exact alPair_congr m (oneDPair p i) m (oneDPair (oneDPk (alDFresh k)) i) (.refl _) (alPair_congr p i (oneDPk (alDFresh k)) i hp (.refl _))

theorem zPack_rel : ∀ {as bs : List (Dom thy.sig .msg)}, List.Forall₂ (fun a b => EqE thy.equations thy.sig a.1 b.1) as bs → EqE thy.equations thy.sig (zPack as).1 (zPack bs).1 := by
  intro as bs h
  induction h with
  | nil => exact .refl _
  | @cons a b as bs hab hs ih =>
    cases hs with
    | nil => exact hab
    | cons => exact alUnion_congr _ _ _ _ hab ih

theorem zRule_prem_first : ∀ {tr} {σ : Subst}, σ.valuation thy.sig → (∀ f ∈ rule_Valley_LookupKey_first.prems, alOrigin tr (f.subst σ)) → zKeys tr (onePair (σ ⟨"m1",.msg⟩) (onePair (σ ⟨"pk1",.msg⟩) (σ ⟨"index_1",.msg⟩))) := by
  intro tr σ hv hp
  have h := hp (oneF "Pk" [.var ⟨"Sensor_1",.pub⟩,.var ⟨"pk1",.msg⟩] true) (by simp [rule_Valley_LookupKey_first,oneF])
  obtain ⟨a,k,_,hk,_,hh⟩ := h
  let d := fun s : String => alDVal σ hv ⟨s,.msg⟩ rfl
  exact zKey_single (d "m1") (d "index_1") k (d "pk1") hh hk

theorem zRule_prem_single : ∀ {tr} {σ : Subst}, σ.valuation thy.sig → (∀ f ∈ rule_Valley_LookupKey_singel.prems, alOrigin tr (f.subst σ)) → zKeys tr (onePair (σ ⟨"m1",.msg⟩) (onePair (σ ⟨"pk1",.msg⟩) (σ ⟨"index_1",.msg⟩))) := by
  intro tr σ hv hp
  have h := hp (oneF "Pk" [.var ⟨"Sensor_1",.pub⟩,.var ⟨"pk1",.msg⟩] true) (by simp [rule_Valley_LookupKey_singel,oneF])
  obtain ⟨a,k,_,hk,_,hh⟩ := h
  let d := fun s : String => alDVal σ hv ⟨s,.msg⟩ rfl
  exact zKey_single (d "m1") (d "index_1") k (d "pk1") hh hk

theorem zVerify_firing : ∀ {tr acts : List (List Fact)} , True := by
  intros; trivial

theorem zRule_prem_i : ∀ {tr} {σ : Subst}, σ.valuation thy.sig → (∀ f ∈ rule_Valley_LookupKey_i.prems, zState tr (f.subst σ) ∧ alOrigin tr (f.subst σ)) → zKeys tr (twoUnion (onePair (σ ⟨"mi",.msg⟩) (onePair (σ ⟨"pki",.msg⟩) (σ ⟨"index_i",.msg⟩))) (σ ⟨"messagesAndKeys",.msg⟩)) := by
  intro tr σ hv hp
  have h := (hp (oneF "Pk" [.var ⟨"Sensor_i",.pub⟩,.var ⟨"pki",.msg⟩] true) (by simp [rule_Valley_LookupKey_i,oneF])).2
  obtain ⟨a,k,_,hk,_,hh⟩ := h
  have hs := (hp _ (by simp only [rule_Valley_LookupKey_i, Multiset.mem_coe, List.mem_cons]; exact Or.inl rfl)).1
  let d := fun s : String => alDVal σ hv ⟨s,.msg⟩ rfl
  exact zKey_cons (d "mi") (d "index_i") k (d "pki") (d "messagesAndKeys") hh hk hs

theorem zRule_prem_last : ∀ {tr} {σ : Subst}, σ.valuation thy.sig → (∀ f ∈ rule_Valley_LookupKey_last.prems, zState tr (f.subst σ) ∧ alOrigin tr (f.subst σ)) → zKeys tr (twoUnion (onePair (σ ⟨"m_n",.msg⟩) (onePair (σ ⟨"pk_n",.msg⟩) (σ ⟨"index_n",.msg⟩))) (σ ⟨"messagesAndKeys",.msg⟩)) := by
  intro tr σ hv hp
  have h := (hp (oneF "Pk" [.var ⟨"Sensor_n",.pub⟩,.var ⟨"pk_n",.msg⟩] true) (by simp [rule_Valley_LookupKey_last,oneF])).2
  obtain ⟨a,k,_,hk,_,hh⟩ := h
  have hs := (hp _ (by simp only [rule_Valley_LookupKey_last, Multiset.mem_coe, List.mem_cons]; exact Or.inl rfl)).1
  let d := fun s : String => alDVal σ hv ⟨s,.msg⟩ rfl
  exact zKey_cons (d "m_n") (d "index_n") k (d "pk_n") (d "messagesAndKeys") hh hk hs

theorem zVerify_action : ∀ {r : Rule} {g : Fact}, (r ∈ thy.protocol ∨ r = freshRule) → g ∈ r.acts → g.symbol.name = "VerifyAgg" → r = rule_Valley_verifies ∧ g = alVerify (.var ⟨"aggregation",.msg⟩) (.var ⟨"messagesAndKeys",.msg⟩) := by
  intro r g hr hg hs
  rcases hr with hr|rfl
  · rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      all_goals repeat' (first | subst g | rcases hg with hg|hg)
      all_goals first | exact ⟨rfl,rfl⟩ | simp at hs
    all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hg
    all_goals subst g; simp [kFact] at hs
  · simp [freshRule] at hg

theorem zRule_concs : ∀ {tr : List (List Fact)} {r : Rule} {σ : Subst}, (r ∈ thy.protocol ∨ r = freshRule) → σ.valuation thy.sig → (∀ f ∈ r.prems, zState tr (f.subst σ) ∧ alOrigin tr (f.subst σ)) → ∀ c ∈ r.concs, zState tr (c.subst σ) := by
  intro tr r σ hr hσ hp c hc
  rcases hr with hr|rfl
  · rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hc
      all_goals repeat' (first | subst c | rcases hc with hc|hc)
      all_goals first | exact zRule_prem_single hσ (fun f hf => (hp f hf).2) | exact zRule_prem_first hσ (fun f hf => (hp f hf).2) | exact zRule_prem_i hσ hp | exact zRule_prem_last hσ hp | trivial
    all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hc
    all_goals subst c; trivial
  · simp [freshRule] at hc
    subst c; trivial

theorem zPack_perm : ∀ {as bs : List (Dom thy.sig .msg)}, as.Perm bs → EqE thy.equations thy.sig (zPack as).1 (zPack bs).1 := by
  intro as bs h
  induction h with
  | nil => exact .refl _
  | @cons a as bs h ih =>
    cases as with
    | nil => have e := h.length_eq; cases bs <;> simp_all; exact .refl _
    | cons x xs =>
      cases bs with
      | nil => have e := h.length_eq; simp at e
      | cons y ys => exact alUnion_congr a _ a _ (.refl _) ih
  | swap a b l =>
    cases l with
    | nil => exact twoSwap _ _
    | cons c cs =>
      let d := zPack (c::cs)
      exact (zUnion_assoc b a d).symm.trans ((alUnion_congr (twoDUnion b a) d (twoDUnion a b) d (twoSwap b a) (.refl _)).trans (zUnion_assoc a b d))
  | trans _ _ h1 h2 => exact h1.trans h2

theorem zRunInv : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → (∀ f ∈ S, zState tr f) ∧ zVerifyInv tr := by
  intro S tr ns run
  have advance {S S' : List Fact} {tr : List (List Fact)} {ns : List Term} {acts : List Fact} {ri : Rule}
      (prev : Run thy.equations thy.sig thy.protocol S tr ns) (hst : LStep thy.equations thy.sig thy.protocol S ri S')
      (ha : ri.acts = ↑acts) (ih : (∀ f ∈ S, zState tr f) ∧ zVerifyInv tr) : (∀ f ∈ S', zState (tr ++ [acts]) f) ∧ zVerifyInv (tr ++ [acts]) := by
    obtain ⟨r,σ,hr,hσ,he,_⟩ := alStep_get hst
    have ho := (alFull_run prev).1.2.1
    have hp : ∀ f ∈ r.prems, zState tr (f.subst σ) ∧ alOrigin tr (f.subst σ) := by
      intro f hf
      obtain ⟨g,hg,eg⟩ := alStep_prem hst he f hf
      exact ⟨zState_congr eg (ih.1 g hg),alOrigin_congr eg (ho g hg)⟩
    constructor
    · intro f hf
      rcases hst.mem_succ hf with hf|hf
      · exact zState_mono (ih.1 f hf)
      · obtain ⟨d,hd,ed⟩ := he.2.2.2.mem hf
        obtain ⟨c,hc,rfl⟩ := Multiset.mem_map.1 hd
        exact zState_mono (zState_congr ed (zRule_concs hr hσ hp c hc))
    · intro ag mk hv
      rcases (alSeen_firing ha he).1 hv with hv|⟨g,hg,eg⟩
      · exact zKeys_mono (ih.2 _ _ hv)
      have hs : g.symbol.name = "VerifyAgg" := (congrArg FactSymbol.name eg.1).symm
      obtain ⟨rfl,rfl⟩ := zVerify_action hr hg hs
      have h := (hp (oneF "ValleyKeysLookedUp" [.var ⟨"messagesAndKeys",.msg⟩,.var ⟨"aggregation",.msg⟩]) (by simp [rule_Valley_verifies,oneF])).1
      change zKeys tr (σ ⟨"messagesAndKeys",.msg⟩) at h
      obtain ⟨es,hn,hh,hk⟩ := h
      have hmk : EqE thy.equations thy.sig mk (σ ⟨"messagesAndKeys",.msg⟩) := alEq_args eg.2 1 _ _ rfl rfl
      exact zKeys_mono ⟨es,hn,hh,hmk.trans hk⟩
  induction run with
  | nil =>
    refine ⟨by simp, ?_⟩
    rintro _ _ ⟨i,acts,h,_,_,_⟩
    simp at h
  | step acts prev hst ha hnf ih => exact advance prev hst ha ih
  | fresh acts x prev hst ha hfx hns ih => exact advance prev hst ha ih

theorem zPack_items : ∀ (as : List (Dom thy.sig .msg)), as ≠ [] → (∀ a ∈ as, (twoEval a.1).items = {twoEval a.1}) → (twoEval (zPack as).1).items = (↑(as.map fun a => twoEval a.1) : Multiset TwoTree) := by
  intro as
  induction as with
  | nil => simp
  | cons a as ih =>
    intro hn hs
    have ha := hs a (by simp)
    cases as with
    | nil => exact ha
    | cons b bs =>
      change (twoEval (twoUnion a.1 (zPack (b::bs)).1)).items = ↑(twoEval a.1 :: (b::bs).map (fun a => twoEval a.1))
      rw [twoEval_union_items, ha, ih (by simp) (fun c hc => hs c (by simp [hc]))]
      simp

theorem zAt_unique : ∀ {S tr ns}, Run thy.equations thy.sig thy.protocol S tr ns → ∀ i a b c d, alAt tr i (alVerify a b) → alAt tr i (alVerify c d) → Fact.EqE thy.equations thy.sig (alVerify a b) (alVerify c d) := by
  intro S tr ns run
  have advance {S S' : List Fact} {tr : List (List Fact)} {acts : List Fact} {ri : Rule}
      (hst : LStep thy.equations thy.sig thy.protocol S ri S') (ha : ri.acts = ↑acts)
      (ih : ∀ i a b c d, alAt tr i (alVerify a b) → alAt tr i (alVerify c d) → Fact.EqE thy.equations thy.sig (alVerify a b) (alVerify c d)) :
      ∀ i a b c d, alAt (tr ++ [acts]) i (alVerify a b) → alAt (tr ++ [acts]) i (alVerify c d) → Fact.EqE thy.equations thy.sig (alVerify a b) (alVerify c d) := by
    intro i a b c d h1 h2
    obtain ⟨r,σ,hr,hσ,he,_⟩ := alStep_get hst
    rcases (alAt_firing ha he).1 h1 with h1|⟨hi,g,hg,eg⟩ <;> rcases (alAt_firing ha he).1 h2 with h2|⟨hj,g',hg',eg'⟩
    · exact ih _ _ _ _ _ h1 h2
    · obtain ⟨acts',hh,_,_,_⟩ := h1
      have hlt := (List.getElem?_eq_some_iff.1 hh).1
      omega
    · obtain ⟨acts',hh,_,_,_⟩ := h2
      have hlt := (List.getElem?_eq_some_iff.1 hh).1
      omega
    · have hs : g.symbol.name = "VerifyAgg" := (congrArg FactSymbol.name eg.1).symm
      have hs' : g'.symbol.name = "VerifyAgg" := (congrArg FactSymbol.name eg'.1).symm
      obtain ⟨_,eg0⟩ := zVerify_action hr hg hs
      obtain ⟨_,eg1⟩ := zVerify_action hr hg' hs'
      rw [eg0] at eg; rw [eg1] at eg'
      exact eg.trans eg'.symm
  induction run with
  | nil => rintro i a b c d ⟨acts,h,_,_,_⟩ _; simp at h
  | step acts prev hst ha hnf ih => exact advance hst ha ih
  | fresh acts x prev hst ha hfx hns ih => exact advance hst ha ih

theorem zPk_congr : ∀ (a b : Dom thy.sig .msg), EqE thy.equations thy.sig a.1 b.1 → EqE thy.equations thy.sig (onePk a.1) (onePk b.1) := by
  intro a b h
  exact EqE.app ⟨"pk",1⟩ (.cons h .nil) (oneDPk a).2.2 (oneDPk b).2.2

theorem zPack_align : ∀ (as bs : List (Dom thy.sig .msg)), (as.map (fun a => twoEval a.1)).Perm (bs.map (fun a => twoEval a.1)) → EqE thy.equations thy.sig (zPack as).1 (zPack bs).1 := by
  intro as
  induction as with
  | nil =>
    intro bs h
    have e := h.length_eq
    cases bs <;> simp_all; exact .refl _
  | cons a as ih =>
    intro bs h
    have hm : twoEval a.1 ∈ bs.map (fun a => twoEval a.1) := h.mem_iff.1 (by simp)
    obtain ⟨b,hb,he⟩ := List.exists_of_mem_map hm
    obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.1 hb
    have p : (xs ++ b :: ys).Perm (b :: (xs ++ ys)) := List.perm_middle
    have h' := h.trans (p.map (fun a => twoEval a.1))
    simp only [List.map_cons,he] at h'
    have hl := h'.cons_inv.length_eq
    simp only [List.length_map] at hl
    have ht := ih _ h'.cons_inv
    have hx := twoEq_dom a b he.symm
    apply EqE.trans _ (zPack_perm p).symm
    cases as with
    | nil =>
      have e : xs ++ ys = [] := List.length_eq_zero_iff.1 hl.symm
      rw [e]
      exact hx
    | cons c cs =>
      cases ht' : xs ++ ys with
      | nil => simp [ht'] at hl
      | cons d ds =>
        rw [ht'] at ht
        exact alUnion_congr a _ b _ hx ht

theorem zSecure_single : ∀ {tr} (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (si : Dom thy.sig .msg) (e : ZEntry), alSeen tr (alHon e.key) → alSeen tr (alVerify (oneAgg (onePair si.1 e.idx.1)) e.encode.1) → EqE thy.equations thy.sig (oneSign e.msg.1 (alFresh e.key)) si.1 := by
  intro tr ha θ si e hh hv
  obtain ⟨l,hx⟩ := hv
  have h := ha restriction_Verification_Secure_OneSignature (by simp [thy]) θ si e.msg (alDFresh e.key) e.idx (twoTime ((l : Rat)+1))
  rcases h (alAt_formula.2 ⟨l,rfl,hx⟩) with hn|he
  · obtain ⟨q,hq⟩ := hh
    exact False.elim (hn ⟨twoTime ((q : Rat)+1),alAt_formula.2 ⟨q,rfl,hq⟩⟩)
  · exact he

theorem zBack_many : ∀ {tr} (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (si rest idx mk : Dom thy.sig .msg), alSeen tr (alVerify (oneAgg (twoUnion (onePair si.1 idx.1) rest.1)) mk.1) → ∃ m sk tail : Dom thy.sig .msg, EqE thy.equations thy.sig mk.1 (twoDUnion (oneDPair m (oneDPair (oneDPk sk) idx)) tail).1 := by
  intro tr ha θ si rest idx mk hv
  obtain ⟨l,hx⟩ := hv
  have h := ha restriction_OneMessageKeyPairPerSignature (by simp [thy]) θ si rest idx mk (twoTime ((l : Rat)+1))
  obtain ⟨m,sk,tail,he⟩ := h (alAt_formula.2 ⟨l,rfl,hx⟩)
  exact ⟨m,sk,tail,he⟩

theorem zSecure_many : ∀ {tr} (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (si rest m sk idx tail : Dom thy.sig .msg), alSeen tr (oneF "RegisterHonestKey" [(oneDPk sk).1]) → alSeen tr (alVerify (oneAgg (twoUnion (onePair si.1 idx.1) rest.1)) (twoDUnion (oneDPair m (oneDPair (oneDPk sk) idx)) tail).1) → EqE thy.equations thy.sig (oneSign m.1 sk.1) si.1 := by
  intro tr ha θ si rest m sk idx tail hh hv
  obtain ⟨l,hx⟩ := hv
  have h := ha restriction_Verification_Secure (by simp [thy]) θ si rest m sk idx tail (twoTime ((l : Rat)+1))
  rcases h (alAt_formula.2 ⟨l,rfl,hx⟩) with hn|he
  · obtain ⟨q,hq⟩ := hh
    exact False.elim (hn ⟨twoTime ((q : Rat)+1),alAt_formula.2 ⟨q,rfl,hq⟩⟩)
  · exact he

theorem zDuplicate_move : ∀ {α β : Type} (f : α → β) (l : List α), ¬ (l.map f).Nodup → ∃ a b rest, l.Perm (a::b::rest) ∧ f a = f b := by
  classical
  intro α β f l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro hn
    by_cases h : f a ∈ l.map f
    · obtain ⟨b,hb,he⟩ := List.exists_of_mem_map h
      obtain ⟨xs,ys,rfl⟩ := List.mem_iff_append.1 hb
      exact ⟨a,b,xs++ys,List.perm_middle.cons a,he.symm⟩
    · have h' : ¬ (l.map f).Nodup := by
        intro g; exact hn (by simpa using And.intro h g)
      obtain ⟨b,c,rs,hp,he⟩ := ih h'
      exact ⟨b,c,a::rs,(hp.cons a).trans ((List.Perm.swap b a (c::rs)).trans ((List.Perm.swap c a rs).cons b)),he⟩

theorem zEntry_items : ∀ es : List ZEntry, es ≠ [] → (twoEval (zPack (es.map ZEntry.encode)).1).items = (↑(es.map fun e => twoEval e.encode.1) : Multiset TwoTree) := by
  intro es hn
  have h := zPack_items (es.map ZEntry.encode) (by simpa using hn) (by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.exists_of_mem_map ha
    change (twoEval (onePair _ _)).items = _
    rw [twoEval_shapes.1]
    rfl)
  simpa [List.map_map,Function.comp_def] using h

theorem zEntry_shapes : ∀ (a b : ZEntry), twoEval a.encode.1 = twoEval b.encode.1 → EqE thy.equations thy.sig a.idx.1 b.idx.1 := by
  intro a b h
  change twoEval (onePair a.msg.1 (onePair (onePk (alFresh a.key)) a.idx.1)) = twoEval (onePair b.msg.1 (onePair (onePk (alFresh b.key)) b.idx.1)) at h
  simp only [twoEval_shapes.1,TwoTree.pair.injEq] at h
  exact twoEq_dom _ _ h.2.2

theorem zNoRepeat_head : ∀ {tr} (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (ag : Dom thy.sig .msg) (a b : ZEntry) (es : List ZEntry), EqE thy.equations thy.sig a.idx.1 b.idx.1 → ¬ alSeen tr (alVerify ag.1 (zPack ((a::b::es).map ZEntry.encode)).1) := by
  intro tr ha θ ag a b es hi hv
  let pa := oneDPk (alDFresh a.key)
  let pb := oneDPk (alDFresh b.key)
  let b' := oneDPair b.msg (oneDPair pb a.idx)
  have hb : EqE thy.equations thy.sig b'.1 b.encode.1 := alPair_congr b.msg (oneDPair pb a.idx) b.msg (oneDPair pb b.idx) (.refl _) (alPair_congr pb a.idx pb b.idx (.refl _) hi)
  cases es with
  | nil =>
    obtain ⟨j,hj⟩ := hv
    have e : EqE thy.equations thy.sig (twoDUnion a.encode b').1 (twoDUnion a.encode b.encode).1 := alUnion_congr a.encode b' a.encode b.encode (.refl _) hb
    have hx := alAt_congr (alVerify_congr (.refl ag.1) e) hj
    have hn := ha restriction_NumbersMessageUnique_TwoSignatures (by simp [thy]) θ
    exact hn ⟨ag,a.msg,pa,a.idx,b.msg,pb,twoTime ((j : Rat)+1),alAt_formula.2 ⟨j,rfl,hx⟩⟩
  | cons c es =>
    obtain ⟨j,hj⟩ := hv
    let tail := zPack ((c::es).map ZEntry.encode)
    have e : EqE thy.equations thy.sig (twoDUnion (twoDUnion a.encode b') tail).1 (twoDUnion a.encode (twoDUnion b.encode tail)).1 :=
      (zUnion_assoc a.encode b' tail).trans (alUnion_congr a.encode (twoDUnion b' tail) a.encode (twoDUnion b.encode tail) (.refl _) (alUnion_congr b' tail b.encode tail hb (.refl _)))
    have hx := alAt_congr (alVerify_congr (.refl ag.1) e) hj
    have hn := ha restriction_NumbersMessageUnique (by simp [thy]) θ
    exact hn ⟨ag,a.msg,pa,a.idx,b.msg,pb,tail,twoTime ((j : Rat)+1),alAt_formula.2 ⟨j,rfl,hx⟩⟩

theorem zTime_inj : ∀ {j l : Nat}, tp ((j : Rat)+1) = tp ((l : Rat)+1) → j = l := by
  intro j l h
  have h' := tp_inj.1 h
  have he : (j : Rat) = (l : Rat) := by grind
  have hn := congrArg Rat.num he
  simp at hn
  omega

theorem zNoRepeat : ∀ {tr} (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (ag : Dom thy.sig .msg) (es : List ZEntry), alSeen tr (alVerify ag.1 (zPack (es.map ZEntry.encode)).1) → (es.map fun e => twoEval e.encode.1).Nodup := by
  classical
  intro tr ha θ ag es hv
  by_contra h
  obtain ⟨a,b,rs,hp,he⟩ := zDuplicate_move (fun e : ZEntry => twoEval e.encode.1) es h
  have hk := zPack_perm (hp.map ZEntry.encode)
  exact zNoRepeat_head ha θ ag a b rs (zEntry_shapes a b he) (alSeen_congr (alVerify_congr (.refl _) hk.symm) hv)

theorem zExtract_entry : ∀ (es : List ZEntry) (m sk idx tail : Dom thy.sig .msg), es ≠ [] → EqE thy.equations thy.sig (zPack (es.map ZEntry.encode)).1 (twoDUnion (oneDPair m (oneDPair (oneDPk sk) idx)) tail).1 → ∃ d ∈ es, twoEval (onePair m.1 (onePair (onePk sk.1) idx.1)) = twoEval d.encode.1 ∧ EqE thy.equations thy.sig sk.1 (alFresh d.key) := by
  intro es m sk idx tail hn h
  let head := oneDPair m (oneDPair (oneDPk sk) idx)
  have hi := congrArg TwoTree.items (twoEq_eval h)
  change (twoEval (zPack (es.map ZEntry.encode)).1).items = (twoEval (twoUnion head.1 tail.1)).items at hi
  rw [zEntry_items es hn, twoEval_union_items] at hi
  have hs : (twoEval head.1).items = {twoEval head.1} := by change (twoEval (onePair _ _)).items = _; rw [twoEval_shapes.1]; rfl
  rw [hs] at hi
  have hm : twoEval head.1 ∈ (↑(es.map fun e => twoEval e.encode.1) : Multiset TwoTree) := by rw [hi]; simp
  obtain ⟨d,hd,he⟩ := List.exists_of_mem_map (Multiset.mem_coe.1 hm)
  refine ⟨d,hd,he.symm,?_⟩
  change twoEval (onePair d.msg.1 (onePair (onePk (alFresh d.key)) d.idx.1)) = twoEval (onePair m.1 (onePair (onePk sk.1) idx.1)) at he
  simp only [twoEval_shapes.1,twoEval_shapes.2.1,TwoTree.pair.injEq,TwoTree.pk.injEq] at he
  exact twoEq_dom sk (alDFresh d.key) he.2.1.symm

theorem zMixed_impossible : ∀ a b c d : Term, ¬ EqE thy.equations thy.sig (oneAgg (onePair a b)) (oneAgg (twoUnion (onePair c d) a)) := by
  intro a b c d h
  have he := twoEq_eval h
  simp only [twoEval_shapes.2.2.1,TwoTree.agg.injEq] at he
  have hc := congrArg (fun v : TwoTree => v.items.card) he
  rw [twoCard.2.1,twoCard.1,twoCard.2.1] at hc
  have hp := twoItems_pos (twoEval a)
  omega

theorem zSig_single : ∀ {tr S ns} (run : Run thy.equations thy.sig thy.protocol S tr ns) (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (ag : Dom thy.sig .msg) (e : ZEntry), alSeen tr (alVerify ag.1 e.encode.1) → ∃ si : Dom thy.sig .msg, EqE thy.equations thy.sig ag.1 (oneAgg (onePair si.1 e.idx.1)) := by
  intro tr S ns run ha θ ag e hv
  obtain ⟨j,hj⟩ := hv
  have h := ha restriction_OneSignaturePerMessageKeyPair_OneSignature (by simp [thy]) θ ag e.msg (alDFresh e.key) e.idx (twoTime ((j : Rat)+1))
  obtain ⟨si,hi⟩ := h (alAt_formula.2 ⟨j,rfl,hj⟩)
  obtain ⟨l,hl,hx⟩ := alAt_formula.1 hi
  have hx' : alAt tr l (alVerify (oneAgg (onePair si.1 e.idx.1)) e.encode.1) := hx
  have epos : j = l := zTime_inj hl
  subst l
  have he := zAt_unique run j _ _ _ _ hj hx'
  exact ⟨si,alEq_args he.2 0 _ _ rfl rfl⟩

theorem zSig_many : ∀ {tr S ns} (run : Run thy.equations thy.sig thy.protocol S tr ns) (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (ag : Dom thy.sig .msg) (e : ZEntry) (tail : Dom thy.sig .msg), alSeen tr (alVerify ag.1 (twoDUnion e.encode tail).1) → ∃ si rest : Dom thy.sig .msg, EqE thy.equations thy.sig ag.1 (oneAgg (twoUnion (onePair si.1 e.idx.1) rest.1)) := by
  intro tr S ns run ha θ ag e tail hv
  obtain ⟨j,hj⟩ := hv
  have h := ha restriction_OneSignaturePerMessageKeyPair (by simp [thy]) θ ag e.msg (alDFresh e.key) e.idx tail (twoTime ((j : Rat)+1))
  obtain ⟨si,rest,hi⟩ := h (alAt_formula.2 ⟨j,rfl,hj⟩)
  obtain ⟨l,hl,hx⟩ := alAt_formula.1 hi
  have hx' : alAt tr l (alVerify (oneAgg (twoUnion (onePair si.1 e.idx.1) rest.1)) (twoDUnion e.encode tail).1) := hx
  have epos : j = l := zTime_inj hl
  subst l
  have he := zAt_unique run j _ _ _ _ hj hx'
  exact ⟨si,rest,alEq_args he.2 0 _ _ rfl rfl⟩

theorem zMixed : ∀ a b c d r : Term, ¬ EqE thy.equations thy.sig (oneAgg (onePair a b)) (oneAgg (twoUnion (onePair c d) r)) := by
  intro a b c d r h
  have he := twoEq_eval h
  simp only [twoEval_shapes.2.2.1,TwoTree.agg.injEq] at he
  have hc : (twoEval (onePair a b)).items.card = (twoEval (twoUnion (onePair c d) r)).items.card := congrArg (fun v : TwoTree => v.items.card) he
  rw [twoCard.2.1,twoCard.1,twoCard.2.1] at hc
  have hp := twoItems_pos (twoEval r)
  omega

theorem zCompare_mixed : ∀ {tr S ns} (run : Run thy.equations thy.sig thy.protocol S tr ns) (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (ag : Dom thy.sig .msg) (a b : ZEntry) (tail : Dom thy.sig .msg), alSeen tr (alVerify ag.1 a.encode.1) → alSeen tr (alVerify ag.1 (twoDUnion b.encode tail).1) → False := by
  intro tr S ns run ha θ ag a b tail hva hvb
  obtain ⟨s,hs⟩ := zSig_single run ha θ ag a hva
  obtain ⟨t,r,ht⟩ := zSig_many run ha θ ag b tail hvb
  exact zMixed _ _ _ _ _ (hs.symm.trans ht)

theorem zCompare_singles : ∀ {tr S ns} (run : Run thy.equations thy.sig thy.protocol S tr ns) (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (ag : Dom thy.sig .msg) (a b : ZEntry), alSeen tr (alHon a.key) → alSeen tr (alHon b.key) → alSeen tr (alVerify ag.1 a.encode.1) → alSeen tr (alVerify ag.1 b.encode.1) → EqE thy.equations thy.sig a.encode.1 b.encode.1 := by
  intro tr S ns run ha θ ag a b hha hhb hva hvb
  obtain ⟨sa,ha'⟩ := zSig_single run ha θ ag a hva
  obtain ⟨sb,hb'⟩ := zSig_single run ha θ ag b hvb
  have sh := twoEq_eval (ha'.symm.trans hb')
  simp only [twoEval_shapes.2.2.1,twoEval_shapes.1,TwoTree.agg.injEq,TwoTree.pair.injEq] at sh
  have hsi := twoEq_dom sa sb sh.1
  have hi := twoEq_dom a.idx b.idx sh.2
  have hsa := zSecure_single ha θ sa a hha (alSeen_congr (alVerify_congr ha'.symm (.refl _)) hva)
  have hsb := zSecure_single ha θ sb b hhb (alSeen_congr (alVerify_congr hb'.symm (.refl _)) hvb)
  obtain ⟨hm,hk⟩ := zSign_inj a.msg b.msg (alDFresh a.key) (alDFresh b.key) (hsa.trans (hsi.trans hsb.symm))
  exact alPair_congr a.msg (oneDPair (oneDPk (alDFresh a.key)) a.idx) b.msg (oneDPair (oneDPk (alDFresh b.key)) b.idx) hm (alPair_congr (oneDPk (alDFresh a.key)) a.idx (oneDPk (alDFresh b.key)) b.idx (zPk_congr _ _ hk) hi)

theorem zCover_many : ∀ {tr S ns} (run : Run thy.equations thy.sig thy.protocol S tr ns) (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (ag : Dom thy.sig .msg) (as bs : List ZEntry), 2 ≤ as.length → bs ≠ [] → (∀ e ∈ as, alSeen tr (alHon e.key)) → (∀ e ∈ bs, alSeen tr (alHon e.key)) → alSeen tr (alVerify ag.1 (zPack (as.map ZEntry.encode)).1) → alSeen tr (alVerify ag.1 (zPack (bs.map ZEntry.encode)).1) → ∀ e ∈ as, ∃ d ∈ bs, twoEval e.encode.1 = twoEval d.encode.1 := by
  intro tr S ns run ha θ ag as bs hl hn hha hhb hva hvb e he
  obtain ⟨xs,ys,hdec⟩ := List.mem_iff_append.1 he
  have hp : as.Perm (e::(xs++ys)) := by rw [hdec]; exact List.perm_middle
  have hlen := hp.length_eq
  cases ht : xs ++ ys with
  | nil => simp [ht] at hlen; omega
  | cons c cs =>
    rw [ht] at hp
    let tail := zPack ((c::cs).map ZEntry.encode)
    have hva' : alSeen tr (alVerify ag.1 (twoDUnion e.encode tail).1) := alSeen_congr (alVerify_congr (.refl _) (zPack_perm (hp.map ZEntry.encode)).symm) hva
    obtain ⟨si,rest,hag⟩ := zSig_many run ha θ ag e tail hva'
    have hsig := zSecure_many ha θ si rest e.msg (alDFresh e.key) e.idx tail (hha e he) (alSeen_congr (alVerify_congr hag.symm (.refl _)) hva')
    let bk := zPack (bs.map ZEntry.encode)
    obtain ⟨m,sk,bt,hbk⟩ := zBack_many ha θ si rest e.idx bk (alSeen_congr (alVerify_congr hag.symm (.refl _)) hvb)
    obtain ⟨d,hd,hdv,hsk⟩ := zExtract_entry bs m sk e.idx bt hn hbk
    have hhon := alSeen_congr (alFact_congr1 (n := "RegisterHonestKey") (zPk_congr sk (alDFresh d.key) hsk)) (hhb d hd)
    have hs' := zSecure_many ha θ si rest m sk e.idx bt hhon (alSeen_congr (alVerify_congr hag.symm hbk.symm) hvb)
    obtain ⟨hm,hk⟩ := zSign_inj e.msg m (alDFresh e.key) sk (hsig.trans hs'.symm)
    have henc := alPair_congr e.msg (oneDPair (oneDPk (alDFresh e.key)) e.idx) m (oneDPair (oneDPk sk) e.idx) hm (alPair_congr (oneDPk (alDFresh e.key)) e.idx (oneDPk sk) e.idx (zPk_congr _ _ hk) (.refl _))
    exact ⟨d,hd,(twoEq_eval henc).trans hdv⟩

theorem zCompare_packed : ∀ {tr S ns} (run : Run thy.equations thy.sig thy.protocol S tr ns) (ha : thy.Admissible (Trace.ofLists tr)) (θ : Valuation thy.sig) (ag : Dom thy.sig .msg) (as bs : List ZEntry), as ≠ [] → bs ≠ [] → (∀ e ∈ as, alSeen tr (alHon e.key)) → (∀ e ∈ bs, alSeen tr (alHon e.key)) → alSeen tr (alVerify ag.1 (zPack (as.map ZEntry.encode)).1) → alSeen tr (alVerify ag.1 (zPack (bs.map ZEntry.encode)).1) → EqE thy.equations thy.sig (zPack (as.map ZEntry.encode)).1 (zPack (bs.map ZEntry.encode)).1 := by
  intro tr S ns run ha θ ag as bs hna hnb hha hhb hva hvb
  have many (hla : 2 ≤ as.length) (hlb : 2 ≤ bs.length) : EqE thy.equations thy.sig (zPack (as.map ZEntry.encode)).1 (zPack (bs.map ZEntry.encode)).1 := by
    have ca := zCover_many run ha θ ag as bs hla hnb hha hhb hva hvb
    have cb := zCover_many run ha θ ag bs as hlb hna hhb hha hvb hva
    let f := fun e : ZEntry => twoEval e.encode.1
    have p : (as.map f).Perm (bs.map f) := by
      apply Multiset.coe_eq_coe.1
      apply (Multiset.Nodup.ext (s := (↑(as.map f) : Multiset TwoTree)) (t := (↑(bs.map f) : Multiset TwoTree)) (zNoRepeat ha θ ag as hva) (zNoRepeat ha θ ag bs hvb)).2
      intro x
      simp only [Multiset.mem_coe,List.mem_map]
      exact ⟨fun ⟨a,ha,he⟩ => by obtain ⟨b,hb,h⟩ := ca a ha; exact ⟨b,hb,h.symm.trans he⟩,
        fun ⟨b,hb,he⟩ => by obtain ⟨a,ha,h⟩ := cb b hb; exact ⟨a,ha,h.symm.trans he⟩⟩
    apply zPack_align
    simpa only [List.map_map,Function.comp_def] using p
  cases as with
  | nil => contradiction
  | cons a as =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases as with
      | nil =>
        cases bs with
        | nil => exact zCompare_singles run ha θ ag a b (hha a (by simp)) (hhb b (by simp)) hva hvb
        | cons d ds => exact False.elim (zCompare_mixed run ha θ ag a b (zPack ((d::ds).map ZEntry.encode)) hva hvb)
      | cons c cs =>
        cases bs with
        | nil => exact False.elim (zCompare_mixed run ha θ ag b a (zPack ((c::cs).map ZEntry.encode)) hvb hva)
        | cons d ds => exact many (by simp) (by simp)

theorem rkSigned_rule : ∀ {r : Rule} {σ : Subst} {s m : Term}, r ∈ thy.protocol → (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig (oneF "Running_aliveness_message" [s,m]) (g.subst σ)) → ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig (oneF "Signed" [s,m]) (g.subst σ) := by
    intro r σ s m hr ⟨g,hg,he⟩
    rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      all_goals repeat' (first | subst g | rcases hg with hg|hg)
      all_goals simp [oneF,Fact.EqE] at he
      refine ⟨oneF "Signed" [.var ⟨"Sensor",.pub⟩,.var ⟨"measurement",.fresh⟩], by simp [rule_Sensor_send,oneF], ?_⟩
      simpa [oneF,Fact.EqE] using he
    all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hg
    subst g
    simp [oneF,Fact.EqE,kFact] at he

theorem rkAt_transfer : ∀ {α : Type} {S tr ns} {f : Fact} {F : α → Fact}, Run thy.equations thy.sig thy.protocol S tr ns → (∀ (r : Rule) (σ : Subst), r ∈ thy.protocol → (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig f (g.subst σ)) → ∃ a, ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig (F a) (g.subst σ)) → ∀ i, alAt tr i f → ∃ a, alAt tr i (F a) := by
    intro α S tr ns f F hr h
    induction hr with
    | nil => simp [alAt]
    | @step S tr ns ri S' acts hrun hs ha hn ih =>
      obtain ⟨r,σ,hp,hσ,he,hf⟩ := alStep_get hs
      rcases hp with hp|rfl
      · intro i hi
        rcases (alAt_firing ha he).1 hi with hold|⟨rfl,hnew⟩
        · obtain ⟨a,haa⟩ := ih i hold
          exact ⟨a,alAt_snoc.2 (.inl haa)⟩
        · obtain ⟨a,g,hg,hag⟩ := h r σ hp hnew
          exact ⟨a,(alAt_firing ha he).2 (.inr ⟨rfl,g,hg,hag⟩)⟩
      · obtain ⟨n,_,_,he⟩ := alFresh_step hs ha hσ (hf rfl)
        exact (hn _ he).elim
    | @fresh S tr ns ri S' acts x hrun hs ha hx hn ih =>
      obtain ⟨r,σ,hp,hσ,he,hf⟩ := alStep_get hs
      rcases hp with hp|rfl
      · exact (alNoFresh_step hs (alStep_fr_no_concs (alProtocol_noFr hp) he) _ hx).elim
      · obtain ⟨n,rfl,_,_⟩ := alFresh_step hs ha hσ (hf rfl)
        intro i hi
        obtain ⟨a,haa⟩ := ih i ((alAt_snoc.1 hi).resolve_right (by simp))
        exact ⟨a,alAt_snoc.2 (.inl haa)⟩

theorem rkClaim_rule : ∀ {r : Rule} {σ : Subst} {s m : Term}, r ∈ thy.protocol → (∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig (oneF "ClaimSigned" [s,m]) (g.subst σ)) → ∃ v : Term, ∃ g ∈ r.acts, Fact.EqE thy.equations thy.sig (oneF "Commit_message" [v,s,m]) (g.subst σ) := by
    intro r σ s m hr ⟨g,hg,he⟩
    rcases Theory.mem_allRules.1 hr with hr|rfl|rfl|rfl|rfl|⟨f,_,rfl⟩
    · simp only [thy,Set.mem_insert_iff,Set.mem_singleton_iff] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp only [rule_Register_pk,rule_Reveal_ltk,rule_Sensor_send,rule_Glacier_receives_first,rule_Glacier_receives,rule_Glacier_sends,rule_Valley_Receives_aggregation,rule_Valley_LookupKey_first,rule_Valley_LookupKey_singel,rule_Valley_LookupKey_i,rule_Valley_LookupKey_last,rule_Valley_verifies,rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,Multiset.mem_coe,List.mem_cons,List.not_mem_nil,or_false] at hg
      all_goals repeat' (first | subst g | rcases hg with hg|hg)
      all_goals simp [oneF,Fact.EqE] at he
      all_goals refine ⟨σ ⟨"Valley",.pub⟩, oneF "Commit_message" [.var ⟨"Valley",.pub⟩,.var ⟨"Sensor",.pub⟩,.var ⟨"m",.msg⟩], by simp [rule_Valley_looksAtMessage,rule_Valley_looksAtMessage_oneSignature,oneF], ?_⟩
      all_goals simpa [oneF,Fact.EqE] using And.intro (EqE.refl (E := thy.equations) (sig := thy.sig) (σ ⟨"Valley",.pub⟩)) he
    all_goals simp [MD.out,MD.inn,MD.fresh,MD.pub,MD.fn] at hg
    subst g
    simp [oneF,Fact.EqE,kFact] at he

theorem MSR_verified : thy.MSR := by
  classical
  unfold Theory.MSR Rule.MSR
  refine ⟨?_,?_,?_⟩
  · intro r hr; exact (msProtocol_properties r hr).2.2.2
  · intro r hr; exact (msProtocol_properties r hr).2.2.1
  · rintro ρ ⟨r,hr,σ,hσ,rfl⟩ ρ' he t ht
    by_contra habs
    have hfresh := (ht _ (FactMultiset.EqE.refl _ _ _))
    obtain ⟨f,_,_,hft⟩ := hfresh
    have hname : ∃ n, t = .const (.fresh n) := by
      cases t with
      | const c => cases c <;> simp_all [Term.isFreshName,Const.sort]
      | var v => simp [Term.isFreshName] at hft
      | app s ts => simp [Term.isFreshName] at hft
    obtain ⟨n,rfl⟩ := hname
    have hfree : ∀ p ∈ ρ'.prems, Term.const (.fresh n) ∉ p.subTerms := by
      intro p hp hmem
      exact habs ⟨p,hp,hmem,rfl⟩
    obtain ⟨hc,hs,_,h1⟩ := msProtocol_properties r hr
    obtain ⟨τ,hτ,heτ,hτfree⟩ := msCleanVal n σ hσ
    have hv : ∀ v, msCovered r v → msFree n (τ v) := by
      intro v hv
      apply hτfree
      rcases hv with hpub | hseen
      · exact Or.inl hpub
      · right
        simp only [Classical.not_forall, Classical.not_not] at hseen
        obtain ⟨p,hp,hv⟩ := hseen
        obtain ⟨a,ha,hva⟩ := List.mem_flatMap.1 hv
        exact msVis_flag n σ a v hva (msPrem_flag n r ρ' σ he hfree p hp a ha)
    have hnew := msFreeConcs n r τ h1 hc hv
    have heq := he.2.2.2.symm.trans (msConcs_congr r σ τ hs hσ.2 hτ heτ)
    obtain ⟨g,hg,htg,_⟩ := ht _ heq
    exact hnew g hg htg

theorem executable_oneSignature_verified : thy.ExistsTrace lemma_executable_oneSignature := by
  obtain ⟨S,ns,hr⟩ := oneRun
  refine ⟨_, _, Theory.traces_of_run hr, ?_, oneDone⟩
  intro ρ hρ
  simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
  rcases hρ with h | h | rfl | h | h | rfl | rfl | rfl | h | h | h | h
  all_goals first
    | exact oneRestriction_consistency
    | exact oneRestriction_secure
    | exact oneRestriction_signature
    | exact oneRestriction_message
    | exact oneRestriction_vacuous ρ (by tauto)

namespace executable_twoSignatures_verified_aux
theorem twoDone : Formula.holds thy.equations thy.sig (Trace.ofLists twoTrace) lemma_executable_twoSignatures := by
  intro θ
  unfold lemma_executable_twoSignatures
  refine ⟨oneDS,oneDS,twoDI true,twoDI false,oneDPk oneDK,oneDPk oneDK,oneDM,oneDM,twoTime 18,?_,twoTime 2,twoTime 2,?_,?_⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨17,show tp 18 = tp ((17 : Nat) + 1) by simp; grind,twoVerify,rfl,oneF "Done" [twoSig,twoKeys],by simp [twoVerify], Fact.EqE.refl _ _ _⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨1,show tp 2 = tp ((1 : Nat) + 1) by simp; grind,oneReg,rfl,oneF "RegisterHonestKey" [onePk oneSk],by simp [oneReg], Fact.EqE.refl _ _ _⟩
  · apply (Formula.sat_act _ _ _ _ _ _).2
    exact ⟨1,show tp 2 = tp ((1 : Nat) + 1) by simp; grind,oneReg,rfl,oneF "RegisterHonestKey" [onePk oneSk],by simp [oneReg], Fact.EqE.refl _ _ _⟩
end executable_twoSignatures_verified_aux

open executable_twoSignatures_verified_aux in
theorem executable_twoSignatures_verified : thy.ExistsTrace lemma_executable_twoSignatures := by
    obtain ⟨S,ns,hr⟩ := twoRun
    refine ⟨_, _, Theory.traces_of_run hr, ?_, twoDone⟩
    intro ρ hρ
    simp only [thy, Set.mem_insert_iff, Set.mem_singleton_iff] at hρ
    rcases hρ with h | rfl | rfl | rfl | rfl | h | h | h | h | h | h | h
    all_goals first
      | exact twoRestriction_consistency
      | exact twoRestriction_secure
      | exact twoRestriction_signature
      | exact twoRestriction_message
      | exact twoRestriction_vacuous ρ (by tauto)
      | exact twoRestriction_indices ρ (by tauto)

theorem executable_twoSignatures_nice_verified : thy.ExistsTrace lemma_executable_twoSignatures_nice := by
  obtain ⟨S,ns,hr⟩ := niceRun
  refine ⟨_, _, Theory.traces_of_run hr, niceAdmissible, ?_⟩
  intro θ
  unfold lemma_executable_twoSignatures_nice
  refine ⟨niceDS true,niceDS false,twoDI true,twoDI false,oneDPk oneDK,oneDPk oneDK,niceMsg true,niceMsg false,twoTime 21,?_,twoTime 2,twoTime 2,⟨?_,?_⟩,twoTime 14,twoTime 8,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · apply niceAct_at _ _ (oneF "Done" [niceSig.1,niceKeys.1]) _ 20 niceVerify
    · change tp 21 = _; simp; grind
    · rfl
    · simp [niceVerify]
    · exact Fact.EqE.refl _ _ _
  · apply niceAct_at _ _ (oneF "RegisterHonestKey" [onePk oneSk]) _ 1 oneReg
    · change tp 2 = _; simp; grind
    · rfl
    · simp [oneReg]
    · exact Fact.EqE.refl _ _ _
  · apply niceAct_at _ _ (oneF "RegisterHonestKey" [onePk oneSk]) _ 1 oneReg
    · change tp 2 = _; simp; grind
    · rfl
    · simp [oneReg]
    · exact Fact.EqE.refl _ _ _
  · apply niceAct_at _ _ (oneF "GlacierReceives" [(niceDS true).1]) _ 13 niceGlacier
    · change tp 14 = _; simp; grind
    · rfl
    · simp [niceGlacier]
    · exact Fact.EqE.refl _ _ _
  · apply niceAct_at _ _ (oneF "GlacierReceives" [oneS]) _ 7 oneGlacier
    · change tp 8 = _; simp; grind
    · rfl
    · simp [oneGlacier]
    · exact Fact.EqE.refl _ _ _
  · rintro ⟨k3,s3,h,hnot⟩
    apply hnot
    rcases niceReceives_event _ _ _ h with ht | ht
    · left
      exact ht.trans ((Valuation.time_of_eq (q := 8) (by rfl)).symm)
    · right
      exact ht.trans ((Valuation.time_of_eq (q := 14) (by rfl)).symm)
  · exact niceSigns_distinct
  · intro s m o h
    obtain ⟨b,hs,hm⟩ := niceRightMessage_event _ _ _ _ h
    constructor
    · refine ⟨oneDK,?_⟩
      change EqE thy.equations thy.sig s.1 (oneSign m.1 oneSk)
      have hh : EqE thy.equations thy.sig (oneSign m.1 oneSk) (niceDS b).1 :=
        EqE.app ⟨"sign",2⟩ (.cons hm (.cons (.refl _) .nil)) (oneDSign m oneDK).2.2 (niceDS b).2.2
      exact hs.trans hh.symm
    · intro s' name p h'
      obtain ⟨b',hs',hn⟩ := niceRightName_event _ _ _ _ h'
      refine ⟨oneDK,twoTime 2,?_,niceMsg b',?_⟩
      · apply niceAct_at _ _ (oneF "Register" [oneA,oneSk]) _ 1 oneReg
        · change tp 2 = _; simp; grind
        · rfl
        · simp [oneReg]
        · exact ⟨rfl,.cons hn (.cons (.refl _) .nil)⟩
      · exact hs'

namespace executable_twoSignatures_No_Glacier_verified_aux
theorem ngAtomTransport (f : Fact) (i : String) (θ θ' : Valuation thy.sig) (h : ngRelated ngClock θ θ') (hs : ngSafe (.act f i)) : ((Formula.act f i).sat thy.equations thy.sig (Trace.ofLists ngTrace) θ ↔ (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists twoTrace) θ') := by
  change f.args.all ngTerm = true ∧ (f.symbol.name = "VerifyAgg" ∨ f.symbol.name = "RegisterHonestKey") at hs
  have h2 : ngClock 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h28 : ngClock 28 = 18 := Equiv.swap_apply_left _ _
  have ht2 : θ'.time i = 2 ↔ θ.time i = 2 := by rw [h.2, ← h2]; exact ngClock.injective.eq_iff
  have ht28 : θ'.time i = 18 ↔ θ.time i = 28 := by rw [h.2, ← h28]; exact ngClock.injective.eq_iff
  have hNew := ngActionView true f i θ hs.2
  have hOld := ngActionView false f i θ' hs.2
  change (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists ngTrace) θ ↔ (θ.time i = 2 ∧ ∃ g ∈ oneReg, Fact.EqE thy.equations thy.sig (f.subst θ.1) g) ∨ (θ.time i = 28 ∧ ∃ g ∈ twoVerify, Fact.EqE thy.equations thy.sig (f.subst θ.1) g) at hNew
  change (Formula.act f i).sat thy.equations thy.sig (Trace.ofLists twoTrace) θ' ↔ (θ'.time i = 2 ∧ ∃ g ∈ oneReg, Fact.EqE thy.equations thy.sig (f.subst θ'.1) g) ∨ (θ'.time i = 18 ∧ ∃ g ∈ twoVerify, Fact.EqE thy.equations thy.sig (f.subst θ'.1) g) at hOld
  rw [hNew,hOld,ht2,ht28,ngTransportFact h.1 hs.1]
end executable_twoSignatures_No_Glacier_verified_aux

open executable_twoSignatures_No_Glacier_verified_aux in
theorem executable_twoSignatures_No_Glacier_verified : thy.ExistsTrace lemma_executable_twoSignatures_No_Glacier := by
  obtain ⟨S,ns,hr⟩ := ngRun
  refine ⟨_,_,Theory.traces_of_run hr,?_,ngDone⟩
  intro ρ hρ θ
  obtain ⟨hs,hf⟩ := ngRestrictionsSafe ρ hρ
  obtain ⟨θ',hθ⟩ := ngExistsRelated ngClock θ
  exact (ngFormulaTransport ngAtomTransport ρ hs hf θ θ' hθ).2 (ngOldAdmissible ρ hρ θ')

theorem aliveness_verified : thy.AllTraces lemma_aliveness := by
  intro n tr htr had θ
  obtain ⟨S,l,ns,he,hr,ht⟩ := alSlice htr
  subst n
  subst tr
  intro v s i hc
  obtain ⟨q,hq,hc'⟩ := alAt_formula.1 hc
  have hfull := alFull_run hr
  have hclaim := hfull.2.2 q v.1 s.1 hc'
  obtain ⟨a,es,ha,hpermit⟩ := alPermitted_admissible had hfull hclaim
  rcases hpermit with ⟨j,hj⟩|⟨r,hr⟩
  · left
    refine ⟨twoTime ((j : Rat)+1),alAt_formula.2 ⟨j,rfl,?_⟩⟩
    exact alAt_congr (alFact_congr1 es) hj
  · right
    exact ⟨alDPub a,twoTime ((r : Rat)+1),alAt_formula.2 ⟨r,rfl,hr⟩,alAt_formula.2 ⟨q,hq,ha⟩⟩

theorem aliveness_message_verified : thy.AllTraces lemma_aliveness_message := by
    intro n tr htr had θ
    obtain ⟨S,l,ns,he,hr,ht⟩ := alSlice htr
    subst n
    subst tr
    intro v s m i hc
    obtain ⟨q,hq,hc'⟩ := alAt_formula.1 hc
    obtain ⟨a,k,d,idx,ag,r,es,ed,ha,hr',hh,hv⟩ := amClaim_run hr q v.1 s.1 m.1 hc'
    have hpermit : amPermitted m l a := by
      by_contra hn
      have hs := (amInv_run m hr a k (.inr (.inr hr')) hn).2
      cases r with
      | none => exact amVerify_restr_single θ m d idx ag k ed.symm had hh hv hs
      | some tail => exact amVerify_restr_many θ m d idx ag tail k ed.symm had hh hv hs
    rcases hpermit with ⟨j,hj⟩|⟨p,hp⟩
    · left
      refine ⟨twoTime ((j : Rat)+1),alAt_formula.2 ⟨j,rfl,?_⟩⟩
      exact alAt_congr (alFact_congr2 es (.refl _)) hj
    · right
      exact ⟨alDPub a,twoTime ((p : Rat)+1),alAt_formula.2 ⟨p,rfl,hp⟩,alAt_formula.2 ⟨q,hq,ha⟩⟩

theorem weak_agreement_falsified_falsified : ¬ thy.AllTraces lemma_weak_agreement_falsified := by
    intro hall
    obtain ⟨S,ns,hr⟩ := waRun
    let θ : Valuation thy.sig := Valuation.ofList [] (by simp)
    have h := hall _ _ (Theory.traces_of_run hr) waAdmissible θ
    let tm := twoTime ((14 : Nat) + 1)
    let θ' := ((θ.upd ⟨"valley",.msg⟩ (alDPub "otherValley")).upd ⟨"sensor",.msg⟩ twoDA).upd ⟨"i",.temp⟩ tm
    have hc : (Formula.act (oneF "Commit" [.var ⟨"valley",.msg⟩,.var ⟨"sensor",.msg⟩]) "i").sat thy.equations thy.sig (Trace.ofLists waTrace) θ' := by
      exact alAt_formula.2 ⟨14,rfl,waCommit_at⟩
    have hresult := h (alDPub "otherValley") twoDA tm hc
    rcases hresult with ⟨j,hj⟩ | ⟨c,r,hrev,_⟩
    · obtain ⟨k,_,hk⟩ := alAt_formula.1 hj
      exact waNoRunning ⟨k,hk⟩
    · obtain ⟨k,_,hk⟩ := alAt_formula.1 hrev
      exact waNoReveal c.1 ⟨k,hk⟩

theorem no_ZerosplittingAttack_verified : thy.AllTraces lemma_no_ZerosplittingAttack := by
  intro n tr hr ha
  obtain ⟨S,l,ns,hl,run,rfl⟩ := alSlice hr
  subst n
  intro θ
  simp only [lemma_no_ZerosplittingAttack, Formula.sat]
  rintro ⟨ag,a,b,i,j,⟨h1,h2⟩,hn⟩
  let θ' := ((((θ.upd ⟨"agg",.msg⟩ ag).upd ⟨"mAndKA",.msg⟩ a).upd ⟨"mAndKB",.msg⟩ b).upd ⟨"i",.temp⟩ i).upd ⟨"j",.temp⟩ j
  change (Formula.act (alVerify (.var ⟨"agg",.msg⟩) (.var ⟨"mAndKA",.msg⟩)) "i").sat thy.equations thy.sig (Trace.ofLists l) θ' at h1
  change (Formula.act (alVerify (.var ⟨"agg",.msg⟩) (.var ⟨"mAndKB",.msg⟩)) "j").sat thy.equations thy.sig (Trace.ofLists l) θ' at h2
  obtain ⟨p,_,hp⟩ := alAt_formula.1 h1
  obtain ⟨q,_,hq⟩ := alAt_formula.1 h2
  have hva : alSeen l (alVerify ag.1 a.1) := ⟨p,hp⟩
  have hvb : alSeen l (alVerify ag.1 b.1) := ⟨q,hq⟩
  have inv := (zRunInv run).2
  obtain ⟨as,hna,hha,ea⟩ := inv _ _ hva
  obtain ⟨bs,hnb,hhb,eb⟩ := inv _ _ hvb
  have ha' := alSeen_congr (alVerify_congr (.refl ag.1) ea.symm) hva
  have hb' := alSeen_congr (alVerify_congr (.refl ag.1) eb.symm) hvb
  have h := zCompare_packed run ha θ ag as bs hna hnb hha hhb ha' hb'
  exact hn (ea.trans (h.trans eb.symm))

theorem no_RogueKeyAttack_verified : thy.AllTraces lemma_no_RogueKeyAttack := by
    intro n tr htr had θ
    obtain ⟨S,l,ns,he,hr,ht⟩ := alSlice htr
    subst n
    subst tr
    rintro ⟨s,m,i,⟨hc,hn⟩,hrev⟩
    obtain ⟨q,_,hc'⟩ := alAt_formula.1 hc
    have hs : alAt l q (oneF "ClaimSigned" [s.1,m.1]) := hc'
    obtain ⟨v,hcommit⟩ := rkAt_transfer (F := fun v => oneF "Commit_message" [v,s.1,m.1]) hr
      (fun _ _ hpr hact => rkClaim_rule hpr hact) q hs
    obtain ⟨a,k,d,idx,ag,r,es,ed,_,hreg,hh,hv⟩ := amClaim_run hr q v s.1 m.1 hcommit
    have hpermit : amPermitted m l a := by
      by_contra hnperm
      have hsafe := (amInv_run m hr a k (.inr (.inr hreg)) hnperm).2
      cases r with
      | none => exact amVerify_restr_single θ m d idx ag k ed.symm had hh hv hsafe
      | some tail => exact amVerify_restr_many θ m d idx ag tail k ed.symm had hh hv hsafe
    rcases hpermit with ⟨j,hj⟩|⟨p,hp⟩
    · obtain ⟨_,hsigned⟩ := rkAt_transfer (F := fun _ : Unit => oneF "Signed" [alPub a,m.1]) hr
        (fun _ _ hpr hact => ⟨(),rkSigned_rule hpr hact⟩) j hj
      apply hn
      exact ⟨twoTime ((j : Rat)+1),alAt_formula.2 ⟨j,rfl,alAt_congr (alFact_congr2 es (.refl _)) hsigned⟩⟩
    · apply hrev
      exact ⟨twoTime ((p : Rat)+1),alAt_formula.2 ⟨p,rfl,alAt_congr (alFact_congr1 es) hp⟩⟩

end LM_AggregateSignature_RestrictionBased_KeyLookupWithRules

#print axioms LM_AggregateSignature_RestrictionBased_KeyLookupWithRules.MSR_verified
#print axioms LM_AggregateSignature_RestrictionBased_KeyLookupWithRules.executable_oneSignature_verified
#print axioms LM_AggregateSignature_RestrictionBased_KeyLookupWithRules.executable_twoSignatures_verified
#print axioms LM_AggregateSignature_RestrictionBased_KeyLookupWithRules.executable_twoSignatures_nice_verified
#print axioms LM_AggregateSignature_RestrictionBased_KeyLookupWithRules.executable_twoSignatures_No_Glacier_verified
#print axioms LM_AggregateSignature_RestrictionBased_KeyLookupWithRules.aliveness_verified
#print axioms LM_AggregateSignature_RestrictionBased_KeyLookupWithRules.aliveness_message_verified
#print axioms LM_AggregateSignature_RestrictionBased_KeyLookupWithRules.weak_agreement_falsified_falsified
#print axioms LM_AggregateSignature_RestrictionBased_KeyLookupWithRules.no_ZerosplittingAttack_verified
#print axioms LM_AggregateSignature_RestrictionBased_KeyLookupWithRules.no_RogueKeyAttack_verified
