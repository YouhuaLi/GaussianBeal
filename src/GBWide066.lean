import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell066 : Entry := ⟨23,3,2,
  [ spread 9912 37 6 0x1a31429908,
    spread 9912 37 31 0x3b6046a4,
    spread 9912 61 11 0x9c20910006de0d4,
    spread 9912 61 50 0x3609000084030,
    spread 9912 73 27 0x10043433686659118a0,
    spread 9912 73 46 0x689c08742990208b7,
    spread 9912 97 22 0x92023758513a4086f0604803,
    spread 9912 97 75 0x83184ac267800185c7168114,
    spread 9912 109 33 0xea80b5504c0400200cc580b3e72,
    spread 9912 109 76 0x2a888486600802970209313c7c7,
    spread 9912 157 28 0x702d83d0d04b001870604b2107000882c39b781,
    spread 9912 157 129 0x80244885d80406680dc12401941a2be53c8da2,
    spread 9912 181 19 0x306112181008be0022009042a6b082c6e8d811085268a,
    spread 9912 373 104 0xd8fa8b44d9e26209986001980a24116001640b0d0408434b04342823024128880c31a44116935f241024321d0ea16,
    spread 9912 313 288 0x122a2404a25964429115de160258462b2920040084163b010c97c380b30180719b0002c4b18e284,
    spread 9912 313 25 0x8828200290ad0a38a04f02001e380a2340190010aba146047318789bce4008857a102551e76509 ], []⟩

private theorem cell066_rules : rulesOK 9912 cell066 := by decide +kernel
private theorem cell066_0 : piece 9912 cell066 0 619 := by decide +kernel
private theorem cell066_619 : piece 9912 cell066 619 620 := by decide +kernel
private theorem cell066_1239 : piece 9912 cell066 1239 619 := by decide +kernel
private theorem cell066_1858 : piece 9912 cell066 1858 620 := by decide +kernel
private theorem cell066_2478 : piece 9912 cell066 2478 619 := by decide +kernel
private theorem cell066_3097 : piece 9912 cell066 3097 620 := by decide +kernel
private theorem cell066_3717 : piece 9912 cell066 3717 619 := by decide +kernel
private theorem cell066_4336 : piece 9912 cell066 4336 620 := by decide +kernel
private theorem cell066_4956 : piece 9912 cell066 4956 619 := by decide +kernel
private theorem cell066_5575 : piece 9912 cell066 5575 620 := by decide +kernel
private theorem cell066_6195 : piece 9912 cell066 6195 619 := by decide +kernel
private theorem cell066_6814 : piece 9912 cell066 6814 620 := by decide +kernel
private theorem cell066_7434 : piece 9912 cell066 7434 619 := by decide +kernel
private theorem cell066_8053 : piece 9912 cell066 8053 620 := by decide +kernel
private theorem cell066_8673 : piece 9912 cell066 8673 619 := by decide +kernel
private theorem cell066_9292 : piece 9912 cell066 9292 620 := by decide +kernel
private theorem cell066_9912 : piece 9912 cell066 9912 619 := by decide +kernel
private theorem cell066_10531 : piece 9912 cell066 10531 620 := by decide +kernel
private theorem cell066_11151 : piece 9912 cell066 11151 619 := by decide +kernel
private theorem cell066_11770 : piece 9912 cell066 11770 620 := by decide +kernel
private theorem cell066_12390 : piece 9912 cell066 12390 619 := by decide +kernel
private theorem cell066_13009 : piece 9912 cell066 13009 620 := by decide +kernel
private theorem cell066_13629 : piece 9912 cell066 13629 619 := by decide +kernel
private theorem cell066_14248 : piece 9912 cell066 14248 620 := by decide +kernel
private theorem cell066_14868 : piece 9912 cell066 14868 619 := by decide +kernel
private theorem cell066_15487 : piece 9912 cell066 15487 620 := by decide +kernel
private theorem cell066_16107 : piece 9912 cell066 16107 619 := by decide +kernel
private theorem cell066_16726 : piece 9912 cell066 16726 620 := by decide +kernel
private theorem cell066_17346 : piece 9912 cell066 17346 619 := by decide +kernel
private theorem cell066_17965 : piece 9912 cell066 17965 620 := by decide +kernel
private theorem cell066_18585 : piece 9912 cell066 18585 620 := by decide +kernel
private theorem cell066_19205 : piece 9912 cell066 19205 620 := by decide +kernel

theorem cell066_ok : checked radius cell066 = true :=
  boxOK (R:=9912) (by decide +kernel) cell066_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell066_0 cell066_619) (joinPiece (m:=619) (n:=620) cell066_1239 cell066_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell066_2478 cell066_3097) (joinPiece (m:=619) (n:=620) cell066_3717 cell066_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell066_4956 cell066_5575) (joinPiece (m:=619) (n:=620) cell066_6195 cell066_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell066_7434 cell066_8053) (joinPiece (m:=619) (n:=620) cell066_8673 cell066_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell066_9912 cell066_10531) (joinPiece (m:=619) (n:=620) cell066_11151 cell066_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell066_12390 cell066_13009) (joinPiece (m:=619) (n:=620) cell066_13629 cell066_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell066_14868 cell066_15487) (joinPiece (m:=619) (n:=620) cell066_16107 cell066_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell066_17346 cell066_17965) (joinPiece (m:=620) (n:=620) cell066_18585 cell066_19205)))))

#print axioms cell066_ok

def cell067 : Entry := ⟨23,3,3,
  [ spread 5792 37 6 0xab6352800,
    spread 5792 37 31 0x42650a316,
    spread 5792 61 11 0xac1ed80022410e4,
    spread 5792 61 50 0x1816188a047a4a4,
    spread 5792 73 27 0x98450b881480872ec8,
    spread 5792 73 46 0x1c8a990c2611a90b20,
    spread 5792 97 22 0x1b080a182a884b101286c988d,
    spread 5792 97 75 0x182120dc5032170a352101781,
    spread 5792 109 33 0x901e16125027445a90528cc8144,
    spread 5792 109 76 0x20002bd0d542c2e5845030e9094,
    spread 5792 157 28 0x127b2c900cc51623202704008843a20c0659e046,
    spread 5792 157 129 0x20a40c210d40c1d172441407116a66c92881c94,
    spread 5792 181 19 0x30804c34400404900080c0800040800020808806a2008,
    spread 5792 181 162 0x1030200000488024001610204000840b10462004001842,
    spread 5792 277 60 0x501e14527e0ae0309c1a01ac69039210e1a440267d141182049330b1488e081300908,
    spread 5792 229 107 0x11c6258310038440030040c20f0ece5709f5e0114cc0c4918484080778 ], []⟩

private theorem cell067_rules : rulesOK 5792 cell067 := by decide +kernel
private theorem cell067_0 : piece 5792 cell067 0 724 := by decide +kernel
private theorem cell067_724 : piece 5792 cell067 724 724 := by decide +kernel
private theorem cell067_1448 : piece 5792 cell067 1448 724 := by decide +kernel
private theorem cell067_2172 : piece 5792 cell067 2172 724 := by decide +kernel
private theorem cell067_2896 : piece 5792 cell067 2896 724 := by decide +kernel
private theorem cell067_3620 : piece 5792 cell067 3620 724 := by decide +kernel
private theorem cell067_4344 : piece 5792 cell067 4344 724 := by decide +kernel
private theorem cell067_5068 : piece 5792 cell067 5068 724 := by decide +kernel
private theorem cell067_5792 : piece 5792 cell067 5792 724 := by decide +kernel
private theorem cell067_6516 : piece 5792 cell067 6516 724 := by decide +kernel
private theorem cell067_7240 : piece 5792 cell067 7240 724 := by decide +kernel
private theorem cell067_7964 : piece 5792 cell067 7964 724 := by decide +kernel
private theorem cell067_8688 : piece 5792 cell067 8688 724 := by decide +kernel
private theorem cell067_9412 : piece 5792 cell067 9412 724 := by decide +kernel
private theorem cell067_10136 : piece 5792 cell067 10136 724 := by decide +kernel
private theorem cell067_10860 : piece 5792 cell067 10860 725 := by decide +kernel

theorem cell067_ok : checked radius cell067 = true :=
  boxOK (R:=5792) (by decide +kernel) cell067_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell067_0 cell067_724) (joinPiece (m:=724) (n:=724) cell067_1448 cell067_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell067_2896 cell067_3620) (joinPiece (m:=724) (n:=724) cell067_4344 cell067_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell067_5792 cell067_6516) (joinPiece (m:=724) (n:=724) cell067_7240 cell067_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell067_8688 cell067_9412) (joinPiece (m:=724) (n:=725) cell067_10136 cell067_10860))))

#print axioms cell067_ok

def cell068 : Entry := ⟨23,4,0,
  [ spread 5792 37 6 0x10a907a430,
    spread 5792 37 31 0x10a907a430,
    spread 5792 61 11 0x52e107755d9eb12,
    spread 5792 61 50 0x52e107755d9eb12,
    spread 5792 73 27 0x102910511cc8158921e,
    spread 5792 73 46 0x102910511cc8158921e,
    spread 5792 97 22 0xaa12062080610d495e413ab0,
    spread 5792 97 75 0xaa12062080610d495e413ab0,
    spread 5792 109 33 0xe6d11e9d8048133016002a0a411,
    spread 5792 109 76 0xe6d11e9d8048133016002a0a411,
    spread 5792 157 28 0x180664e0070080120581b1c26644a25073972849,
    spread 5792 157 129 0x180664e0070080120581b1c26644a25073972849,
    spread 5792 421 29 0x1180042100043082681203a3044300a08ea404eb5844f8009054554140801012600a245603060642100c09c1880008131000412c9c,
    spread 5792 421 392 0x1180042100043082681203a3044300a08ea404eb5844f8009054554140801012600a245603060642100c09c1880008131000412c9c,
    spread 5792 349 136 0xaca023701221680740161d51c3840e542543008210e602a62d842044cc091bd51c023b045184490362b2088,
    spread 5792 373 104 0x441a0708c8ac08a25120205012bd0108c03bb00728c184ca4a4600199e5f200bc102741c650b8d03c56402044a3a,
    spread 5792 13 5 0xf8 ], [⟨6304,5792,128,0⟩]⟩

private theorem cell068_rules : rulesOK 5792 cell068 := by decide +kernel
private theorem cell068_0 : piece 5792 cell068 0 724 := by decide +kernel
private theorem cell068_724 : piece 5792 cell068 724 724 := by decide +kernel
private theorem cell068_1448 : piece 5792 cell068 1448 724 := by decide +kernel
private theorem cell068_2172 : piece 5792 cell068 2172 724 := by decide +kernel
private theorem cell068_2896 : piece 5792 cell068 2896 724 := by decide +kernel
private theorem cell068_3620 : piece 5792 cell068 3620 724 := by decide +kernel
private theorem cell068_4344 : piece 5792 cell068 4344 724 := by decide +kernel
private theorem cell068_5068 : piece 5792 cell068 5068 724 := by decide +kernel
private theorem cell068_5792 : piece 5792 cell068 5792 724 := by decide +kernel
private theorem cell068_6516 : piece 5792 cell068 6516 724 := by decide +kernel
private theorem cell068_7240 : piece 5792 cell068 7240 724 := by decide +kernel
private theorem cell068_7964 : piece 5792 cell068 7964 724 := by decide +kernel
private theorem cell068_8688 : piece 5792 cell068 8688 724 := by decide +kernel
private theorem cell068_9412 : piece 5792 cell068 9412 724 := by decide +kernel
private theorem cell068_10136 : piece 5792 cell068 10136 724 := by decide +kernel
private theorem cell068_10860 : piece 5792 cell068 10860 725 := by decide +kernel

theorem cell068_ok : checked radius cell068 = true :=
  boxOK (R:=5792) (by decide +kernel) cell068_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell068_0 cell068_724) (joinPiece (m:=724) (n:=724) cell068_1448 cell068_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell068_2896 cell068_3620) (joinPiece (m:=724) (n:=724) cell068_4344 cell068_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell068_5792 cell068_6516) (joinPiece (m:=724) (n:=724) cell068_7240 cell068_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell068_8688 cell068_9412) (joinPiece (m:=724) (n:=725) cell068_10136 cell068_10860))))

#print axioms cell068_ok

end GBCrowdBits.Wide
