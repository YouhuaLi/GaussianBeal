import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell096 : Entry := ⟨47,2,0,
  [ spread 5792 37 6 0x1a31429908,
    spread 5792 37 31 0x1a31429908,
    spread 5792 61 11 0x2d708345800020,
    spread 5792 61 50 0x2d708345800020,
    spread 5792 73 27 0x1462269985b30b0802,
    spread 5792 73 46 0x1462269985b30b0802,
    spread 5792 97 22 0x1548b209210d380a9005a1968,
    spread 5792 97 75 0x1548b209210d380a9005a1968,
    spread 5792 109 33 0x46337020600c305a1a550175015,
    spread 5792 109 76 0x46337020600c305a1a550175015,
    spread 5792 157 28 0x10ea08ec82c1c328a1ed008d4400124031851d9,
    spread 5792 157 129 0x10ea08ec82c1c328a1ed008d4400124031851d9,
    spread 5792 181 19 0x31412002000200000048004436001105c9ac88000,
    spread 5792 313 25 0x1900007c2124aaed40490da1a5be533210221815a5006022d1c5983310c136e10118400025b8048,
    spread 5792 181 162 0x31412002000200000048004436001105c9ac88000 ], []⟩

private theorem cell096_rules : rulesOK 5792 cell096 := by decide +kernel
private theorem cell096_0 : piece 5792 cell096 0 724 := by decide +kernel
private theorem cell096_724 : piece 5792 cell096 724 724 := by decide +kernel
private theorem cell096_1448 : piece 5792 cell096 1448 724 := by decide +kernel
private theorem cell096_2172 : piece 5792 cell096 2172 724 := by decide +kernel
private theorem cell096_2896 : piece 5792 cell096 2896 724 := by decide +kernel
private theorem cell096_3620 : piece 5792 cell096 3620 724 := by decide +kernel
private theorem cell096_4344 : piece 5792 cell096 4344 724 := by decide +kernel
private theorem cell096_5068 : piece 5792 cell096 5068 724 := by decide +kernel
private theorem cell096_5792 : piece 5792 cell096 5792 724 := by decide +kernel
private theorem cell096_6516 : piece 5792 cell096 6516 724 := by decide +kernel
private theorem cell096_7240 : piece 5792 cell096 7240 724 := by decide +kernel
private theorem cell096_7964 : piece 5792 cell096 7964 724 := by decide +kernel
private theorem cell096_8688 : piece 5792 cell096 8688 724 := by decide +kernel
private theorem cell096_9412 : piece 5792 cell096 9412 724 := by decide +kernel
private theorem cell096_10136 : piece 5792 cell096 10136 724 := by decide +kernel
private theorem cell096_10860 : piece 5792 cell096 10860 725 := by decide +kernel

theorem cell096_ok : checked radius cell096 = true :=
  boxOK (R:=5792) (by decide +kernel) cell096_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell096_0 cell096_724) (joinPiece (m:=724) (n:=724) cell096_1448 cell096_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell096_2896 cell096_3620) (joinPiece (m:=724) (n:=724) cell096_4344 cell096_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell096_5792 cell096_6516) (joinPiece (m:=724) (n:=724) cell096_7240 cell096_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell096_8688 cell096_9412) (joinPiece (m:=724) (n:=725) cell096_10136 cell096_10860))))

#print axioms cell096_ok

def cell097 : Entry := ⟨53,1,1,
  [ spread 5792 37 6 0xc078c8c60,
    spread 5792 37 31 0xc2024559a,
    spread 5792 61 11 0x22c940347801000,
    spread 5792 61 50 0x101a12114c084018,
    spread 5792 73 27 0x4dd38404a047428864,
    spread 5792 73 46 0x1c8a990c2611a90b20,
    spread 5792 97 22 0x80bb140009259eb67460a200,
    spread 5792 97 75 0xb00a0451bc04520235aa8c26,
    spread 5792 109 33 0xa1182081aa801cc03586a68740b,
    spread 5792 109 76 0x1456c408d0c520c091610d801ce1,
    spread 5792 157 28 0x3b6a04c100a5cc2482212552521144916c92043,
    spread 5792 157 129 0x4853a738291489990e360681200403801c99807,
    spread 5792 181 19 0x453612008e61600d48000461464302090008bf0dd1234,
    spread 5792 193 112 0x65280e420306230510afa2a9695941544142041f034a4090,
    spread 5792 277 60 0x126090602133954510ceaa2120254824348091e05084024618e160253f88e814331d1,
    spread 5792 13 5 0xa52 ], []⟩

private theorem cell097_rules : rulesOK 5792 cell097 := by decide +kernel
private theorem cell097_0 : piece 5792 cell097 0 724 := by decide +kernel
private theorem cell097_724 : piece 5792 cell097 724 724 := by decide +kernel
private theorem cell097_1448 : piece 5792 cell097 1448 724 := by decide +kernel
private theorem cell097_2172 : piece 5792 cell097 2172 724 := by decide +kernel
private theorem cell097_2896 : piece 5792 cell097 2896 724 := by decide +kernel
private theorem cell097_3620 : piece 5792 cell097 3620 724 := by decide +kernel
private theorem cell097_4344 : piece 5792 cell097 4344 724 := by decide +kernel
private theorem cell097_5068 : piece 5792 cell097 5068 724 := by decide +kernel
private theorem cell097_5792 : piece 5792 cell097 5792 724 := by decide +kernel
private theorem cell097_6516 : piece 5792 cell097 6516 724 := by decide +kernel
private theorem cell097_7240 : piece 5792 cell097 7240 724 := by decide +kernel
private theorem cell097_7964 : piece 5792 cell097 7964 724 := by decide +kernel
private theorem cell097_8688 : piece 5792 cell097 8688 724 := by decide +kernel
private theorem cell097_9412 : piece 5792 cell097 9412 724 := by decide +kernel
private theorem cell097_10136 : piece 5792 cell097 10136 724 := by decide +kernel
private theorem cell097_10860 : piece 5792 cell097 10860 725 := by decide +kernel

theorem cell097_ok : checked radius cell097 = true :=
  boxOK (R:=5792) (by decide +kernel) cell097_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell097_0 cell097_724) (joinPiece (m:=724) (n:=724) cell097_1448 cell097_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell097_2896 cell097_3620) (joinPiece (m:=724) (n:=724) cell097_4344 cell097_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell097_5792 cell097_6516) (joinPiece (m:=724) (n:=724) cell097_7240 cell097_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell097_8688 cell097_9412) (joinPiece (m:=724) (n:=725) cell097_10136 cell097_10860))))

#print axioms cell097_ok

def cell098 : Entry := ⟨59,1,1,
  [ spread 5792 37 6 0x11148621a6,
    spread 5792 37 31 0x4d81019f0,
    spread 5792 61 11 0x9c20910006de0d4,
    spread 5792 61 50 0x94978814461a060,
    spread 5792 73 27 0x929879a9015003104e,
    spread 5792 73 46 0x8cb4c090011c6b4988,
    spread 5792 97 22 0x114a91488381810b08e0db098,
    spread 5792 97 75 0x919738c62a8001e048895508,
    spread 5792 109 33 0x72050222b600122274da509e241,
    spread 5792 109 76 0x142bae5e8128aa4240524201c21,
    spread 5792 157 28 0x1e044d2812498741a331291640013060880b5991,
    spread 5792 157 129 0x6904273360f2021794942082a082580425c02f1,
    spread 5792 193 81 0x177d929024088258465c08698002a336a090d1248a87680,
    spread 5792 421 392 0x3c014cc801e13450efc218cd8aa30461304c4135298240108f499684201931c504368812373114044480084400e4d24020086041a,
    spread 5792 229 122 0xc81628681022229312c1c889b0561247c3b11850a042d4242c0411097,
    spread 5792 229 107 0x120068c446032814e0820d6039255870069424d51581c114c0409b941d ], []⟩

private theorem cell098_rules : rulesOK 5792 cell098 := by decide +kernel
private theorem cell098_0 : piece 5792 cell098 0 724 := by decide +kernel
private theorem cell098_724 : piece 5792 cell098 724 724 := by decide +kernel
private theorem cell098_1448 : piece 5792 cell098 1448 724 := by decide +kernel
private theorem cell098_2172 : piece 5792 cell098 2172 724 := by decide +kernel
private theorem cell098_2896 : piece 5792 cell098 2896 724 := by decide +kernel
private theorem cell098_3620 : piece 5792 cell098 3620 724 := by decide +kernel
private theorem cell098_4344 : piece 5792 cell098 4344 724 := by decide +kernel
private theorem cell098_5068 : piece 5792 cell098 5068 724 := by decide +kernel
private theorem cell098_5792 : piece 5792 cell098 5792 724 := by decide +kernel
private theorem cell098_6516 : piece 5792 cell098 6516 724 := by decide +kernel
private theorem cell098_7240 : piece 5792 cell098 7240 724 := by decide +kernel
private theorem cell098_7964 : piece 5792 cell098 7964 724 := by decide +kernel
private theorem cell098_8688 : piece 5792 cell098 8688 724 := by decide +kernel
private theorem cell098_9412 : piece 5792 cell098 9412 724 := by decide +kernel
private theorem cell098_10136 : piece 5792 cell098 10136 724 := by decide +kernel
private theorem cell098_10860 : piece 5792 cell098 10860 725 := by decide +kernel

theorem cell098_ok : checked radius cell098 = true :=
  boxOK (R:=5792) (by decide +kernel) cell098_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell098_0 cell098_724) (joinPiece (m:=724) (n:=724) cell098_1448 cell098_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell098_2896 cell098_3620) (joinPiece (m:=724) (n:=724) cell098_4344 cell098_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell098_5792 cell098_6516) (joinPiece (m:=724) (n:=724) cell098_7240 cell098_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell098_8688 cell098_9412) (joinPiece (m:=724) (n:=725) cell098_10136 cell098_10860))))

#print axioms cell098_ok

end GBCrowdBits.Wide
