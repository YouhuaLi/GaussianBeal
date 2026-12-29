import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell099 : Entry := ⟨61,1,1,
  [ spread 5792 37 6 0x95881b700,
    spread 5792 37 31 0x244b2d424,
    spread 5792 61 11 0x6ac956ff7961f86,
    spread 5792 61 50 0x163ff6974f98523a,
    spread 5792 73 27 0xa0764c40e4214902f0,
    spread 5792 73 46 0x1a88a420569c0900e64,
    spread 5792 97 22 0x10a01172063a6d2d3c0928040,
    spread 5792 97 75 0xc84a9513448c282e2069c084,
    spread 5792 109 33 0xc144244214166ea0cb08593069,
    spread 5792 109 76 0x1c44e16008028613724283e2487,
    spread 5792 157 28 0x648d4009008ca0c70851bd4d98013400a28846f,
    spread 5792 157 129 0x4150b020909142520367a4238e889bd63020025,
    spread 5792 181 19 0x11a44689cf080004725c18c2d20aaa010b41240e1089c4,
    spread 5792 457 109 0x16920014a0c02530a5785101d029f59a04034315463a163080519c2720c1e2853d404ec6423a81c90d28416300e2050d0123211900119001c09,
    spread 5792 349 213 0x58c89685806a480265c7808e0400508f2903a160218489310006251040eeae9c280450c940a633e56509848,
    spread 5792 13 8 0x51a,
    spread 5792 181 162 0x11c0096b22aa1405a4c1888c0464182103400bfbec0120 ], [⟨3059,5549,-1488,1245⟩,⟨5792,5728,-32,-32⟩,⟨5728,5792,-32,32⟩]⟩

private theorem cell099_rules : rulesOK 5792 cell099 := by decide +kernel
private theorem cell099_0 : piece 5792 cell099 0 724 := by decide +kernel
private theorem cell099_724 : piece 5792 cell099 724 724 := by decide +kernel
private theorem cell099_1448 : piece 5792 cell099 1448 724 := by decide +kernel
private theorem cell099_2172 : piece 5792 cell099 2172 724 := by decide +kernel
private theorem cell099_2896 : piece 5792 cell099 2896 724 := by decide +kernel
private theorem cell099_3620 : piece 5792 cell099 3620 724 := by decide +kernel
private theorem cell099_4344 : piece 5792 cell099 4344 724 := by decide +kernel
private theorem cell099_5068 : piece 5792 cell099 5068 724 := by decide +kernel
private theorem cell099_5792 : piece 5792 cell099 5792 724 := by decide +kernel
private theorem cell099_6516 : piece 5792 cell099 6516 724 := by decide +kernel
private theorem cell099_7240 : piece 5792 cell099 7240 724 := by decide +kernel
private theorem cell099_7964 : piece 5792 cell099 7964 724 := by decide +kernel
private theorem cell099_8688 : piece 5792 cell099 8688 724 := by decide +kernel
private theorem cell099_9412 : piece 5792 cell099 9412 724 := by decide +kernel
private theorem cell099_10136 : piece 5792 cell099 10136 724 := by decide +kernel
private theorem cell099_10860 : piece 5792 cell099 10860 725 := by decide +kernel

theorem cell099_ok : checked radius cell099 = true :=
  boxOK (R:=5792) (by decide +kernel) cell099_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell099_0 cell099_724) (joinPiece (m:=724) (n:=724) cell099_1448 cell099_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell099_2896 cell099_3620) (joinPiece (m:=724) (n:=724) cell099_4344 cell099_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell099_5792 cell099_6516) (joinPiece (m:=724) (n:=724) cell099_7240 cell099_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell099_8688 cell099_9412) (joinPiece (m:=724) (n:=725) cell099_10136 cell099_10860))))

#print axioms cell099_ok

def cell100 : Entry := ⟨67,1,1,
  [ spread 5792 37 6 0x52b1b54,
    spread 5792 37 31 0x1a31429908,
    spread 5792 61 11 0x425608601900222,
    spread 5792 61 50 0x480016410140b86,
    spread 5792 73 27 0xc211e4809112ce3230,
    spread 5792 73 46 0x826811103997ac440c,
    spread 5792 97 22 0xe0f01481340b28bc68101548,
    spread 5792 97 75 0x846d2e409b600488c919e20,
    spread 5792 109 33 0x18131100874861211011ec39fc1,
    spread 5792 109 76 0xa02ba02a9616830c018103b3189,
    spread 5792 157 28 0x1001210118f604c9c103989d26e05908809ecc01,
    spread 5792 157 129 0xb845268b003f88028840c22c50054b45bd40a1,
    spread 5792 313 25 0x717760111ba022e04a19993007a0014806098447f84042104c02701040551482cac5d3424d4e20,
    spread 5792 337 189 0x8509150d8000f0b70c0e43882e4b082d922681039c4d884288c0202663e9c029d0000b641858422c9508,
    spread 5792 433 179 0x1206b1414ece94e88d3ba980e284ca229c400584e5dc40ac13515624d14e8822401040100d2e291000012e49b404041003d20e08022d,
    spread 5792 13 8 0x51a ], []⟩

private theorem cell100_rules : rulesOK 5792 cell100 := by decide +kernel
private theorem cell100_0 : piece 5792 cell100 0 724 := by decide +kernel
private theorem cell100_724 : piece 5792 cell100 724 724 := by decide +kernel
private theorem cell100_1448 : piece 5792 cell100 1448 724 := by decide +kernel
private theorem cell100_2172 : piece 5792 cell100 2172 724 := by decide +kernel
private theorem cell100_2896 : piece 5792 cell100 2896 724 := by decide +kernel
private theorem cell100_3620 : piece 5792 cell100 3620 724 := by decide +kernel
private theorem cell100_4344 : piece 5792 cell100 4344 724 := by decide +kernel
private theorem cell100_5068 : piece 5792 cell100 5068 724 := by decide +kernel
private theorem cell100_5792 : piece 5792 cell100 5792 724 := by decide +kernel
private theorem cell100_6516 : piece 5792 cell100 6516 724 := by decide +kernel
private theorem cell100_7240 : piece 5792 cell100 7240 724 := by decide +kernel
private theorem cell100_7964 : piece 5792 cell100 7964 724 := by decide +kernel
private theorem cell100_8688 : piece 5792 cell100 8688 724 := by decide +kernel
private theorem cell100_9412 : piece 5792 cell100 9412 724 := by decide +kernel
private theorem cell100_10136 : piece 5792 cell100 10136 724 := by decide +kernel
private theorem cell100_10860 : piece 5792 cell100 10860 725 := by decide +kernel

theorem cell100_ok : checked radius cell100 = true :=
  boxOK (R:=5792) (by decide +kernel) cell100_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell100_0 cell100_724) (joinPiece (m:=724) (n:=724) cell100_1448 cell100_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell100_2896 cell100_3620) (joinPiece (m:=724) (n:=724) cell100_4344 cell100_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell100_5792 cell100_6516) (joinPiece (m:=724) (n:=724) cell100_7240 cell100_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell100_8688 cell100_9412) (joinPiece (m:=724) (n:=725) cell100_10136 cell100_10860))))

#print axioms cell100_ok

def cell101 : Entry := ⟨71,1,1,
  [ spread 5792 37 6 0xc078c8c60,
    spread 5792 37 31 0x166a89010c,
    spread 5792 61 11 0x3609000084030,
    spread 5792 61 50 0x88110144040084,
    spread 5792 73 27 0x1342562190c26544e0,
    spread 5792 73 46 0x98450b881480872ec8,
    spread 5792 97 22 0x86a59690d35111a24110c108,
    spread 5792 97 75 0x8644f0940c708bc0198644c0,
    spread 5792 109 33 0xa1182081aa801cc03586a68740b,
    spread 5792 109 76 0x1ce006c21a240c128c2c408da8b,
    spread 5792 157 28 0x34d00010c41284e26b8a490818a85b80c4608eb,
    spread 5792 157 129 0xeca1205c0d80990501228241000a0e6d232e9e1,
    spread 5792 313 25 0xd0402208909032e260b9c18220954ed040441788a2a870090aa18500c310acc1c15b8018bba12a,
    spread 5792 409 266 0x1261821c24591cd0003431631a1c856009880bc400e12980001641ba1090d594ada5d0214841bf640f8a01aa06064040600b650 ], [⟨4740,7234,195,1247⟩]⟩

private theorem cell101_rules : rulesOK 5792 cell101 := by decide +kernel
private theorem cell101_0 : piece 5792 cell101 0 724 := by decide +kernel
private theorem cell101_724 : piece 5792 cell101 724 724 := by decide +kernel
private theorem cell101_1448 : piece 5792 cell101 1448 724 := by decide +kernel
private theorem cell101_2172 : piece 5792 cell101 2172 724 := by decide +kernel
private theorem cell101_2896 : piece 5792 cell101 2896 724 := by decide +kernel
private theorem cell101_3620 : piece 5792 cell101 3620 724 := by decide +kernel
private theorem cell101_4344 : piece 5792 cell101 4344 724 := by decide +kernel
private theorem cell101_5068 : piece 5792 cell101 5068 724 := by decide +kernel
private theorem cell101_5792 : piece 5792 cell101 5792 724 := by decide +kernel
private theorem cell101_6516 : piece 5792 cell101 6516 724 := by decide +kernel
private theorem cell101_7240 : piece 5792 cell101 7240 724 := by decide +kernel
private theorem cell101_7964 : piece 5792 cell101 7964 724 := by decide +kernel
private theorem cell101_8688 : piece 5792 cell101 8688 724 := by decide +kernel
private theorem cell101_9412 : piece 5792 cell101 9412 724 := by decide +kernel
private theorem cell101_10136 : piece 5792 cell101 10136 724 := by decide +kernel
private theorem cell101_10860 : piece 5792 cell101 10860 725 := by decide +kernel

theorem cell101_ok : checked radius cell101 = true :=
  boxOK (R:=5792) (by decide +kernel) cell101_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell101_0 cell101_724) (joinPiece (m:=724) (n:=724) cell101_1448 cell101_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell101_2896 cell101_3620) (joinPiece (m:=724) (n:=724) cell101_4344 cell101_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell101_5792 cell101_6516) (joinPiece (m:=724) (n:=724) cell101_7240 cell101_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell101_8688 cell101_9412) (joinPiece (m:=724) (n:=725) cell101_10136 cell101_10860))))

#print axioms cell101_ok

end GBCrowdBits.Wide
