import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell030 : Entry := ⟨17,7,4,
  [ spread 9912 37 6 0x983a0013d,
    spread 9912 37 31 0x42650a316,
    spread 9912 61 11 0x1e589e655e301b4a,
    spread 9912 61 50 0xc64080601b00243,
    spread 9912 73 27 0x3131cd2224049e210c,
    spread 9912 73 46 0x4dd38404a047428864,
    spread 9912 97 22 0x406770a0523924642c416b0,
    spread 9912 97 75 0x5ba218b9488814492e814280,
    spread 9912 109 33 0x86c6100206834b8f422024c1aac,
    spread 9912 109 76 0xbc6000144242f78081a0aa54307,
    spread 9912 157 28 0x10211220950381344c169cd043844ac809f86190,
    spread 9912 157 129 0x12040591194a9c141845745c202dc030c4a52510,
    spread 9912 181 19 0x5418801202514000401a8000480181082000061000030,
    spread 9912 229 107 0x1c1b95a061df117c0801013a50d08050106901409042902042a817b7c2,
    spread 9912 397 334 0x9a41174568e21cb01648c00a1880626a0b03805036dc0088791080e8a32222bed92436306d0400c048201cd0808b2b8a24,
    spread 9912 13 5 0x4f,
    spread 9912 181 162 0x11c0096b22aa1405a4c1888c0464182103400bfbec0120 ], []⟩

private theorem cell030_rules : rulesOK 9912 cell030 := by decide +kernel
private theorem cell030_0 : piece 9912 cell030 0 619 := by decide +kernel
private theorem cell030_619 : piece 9912 cell030 619 620 := by decide +kernel
private theorem cell030_1239 : piece 9912 cell030 1239 619 := by decide +kernel
private theorem cell030_1858 : piece 9912 cell030 1858 620 := by decide +kernel
private theorem cell030_2478 : piece 9912 cell030 2478 619 := by decide +kernel
private theorem cell030_3097 : piece 9912 cell030 3097 620 := by decide +kernel
private theorem cell030_3717 : piece 9912 cell030 3717 619 := by decide +kernel
private theorem cell030_4336 : piece 9912 cell030 4336 620 := by decide +kernel
private theorem cell030_4956 : piece 9912 cell030 4956 619 := by decide +kernel
private theorem cell030_5575 : piece 9912 cell030 5575 620 := by decide +kernel
private theorem cell030_6195 : piece 9912 cell030 6195 619 := by decide +kernel
private theorem cell030_6814 : piece 9912 cell030 6814 620 := by decide +kernel
private theorem cell030_7434 : piece 9912 cell030 7434 619 := by decide +kernel
private theorem cell030_8053 : piece 9912 cell030 8053 620 := by decide +kernel
private theorem cell030_8673 : piece 9912 cell030 8673 619 := by decide +kernel
private theorem cell030_9292 : piece 9912 cell030 9292 620 := by decide +kernel
private theorem cell030_9912 : piece 9912 cell030 9912 619 := by decide +kernel
private theorem cell030_10531 : piece 9912 cell030 10531 620 := by decide +kernel
private theorem cell030_11151 : piece 9912 cell030 11151 619 := by decide +kernel
private theorem cell030_11770 : piece 9912 cell030 11770 620 := by decide +kernel
private theorem cell030_12390 : piece 9912 cell030 12390 619 := by decide +kernel
private theorem cell030_13009 : piece 9912 cell030 13009 620 := by decide +kernel
private theorem cell030_13629 : piece 9912 cell030 13629 619 := by decide +kernel
private theorem cell030_14248 : piece 9912 cell030 14248 620 := by decide +kernel
private theorem cell030_14868 : piece 9912 cell030 14868 619 := by decide +kernel
private theorem cell030_15487 : piece 9912 cell030 15487 620 := by decide +kernel
private theorem cell030_16107 : piece 9912 cell030 16107 619 := by decide +kernel
private theorem cell030_16726 : piece 9912 cell030 16726 620 := by decide +kernel
private theorem cell030_17346 : piece 9912 cell030 17346 619 := by decide +kernel
private theorem cell030_17965 : piece 9912 cell030 17965 620 := by decide +kernel
private theorem cell030_18585 : piece 9912 cell030 18585 620 := by decide +kernel
private theorem cell030_19205 : piece 9912 cell030 19205 620 := by decide +kernel

theorem cell030_ok : checked radius cell030 = true :=
  boxOK (R:=9912) (by decide +kernel) cell030_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell030_0 cell030_619) (joinPiece (m:=619) (n:=620) cell030_1239 cell030_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell030_2478 cell030_3097) (joinPiece (m:=619) (n:=620) cell030_3717 cell030_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell030_4956 cell030_5575) (joinPiece (m:=619) (n:=620) cell030_6195 cell030_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell030_7434 cell030_8053) (joinPiece (m:=619) (n:=620) cell030_8673 cell030_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell030_9912 cell030_10531) (joinPiece (m:=619) (n:=620) cell030_11151 cell030_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell030_12390 cell030_13009) (joinPiece (m:=619) (n:=620) cell030_13629 cell030_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell030_14868 cell030_15487) (joinPiece (m:=619) (n:=620) cell030_16107 cell030_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell030_17346 cell030_17965) (joinPiece (m:=620) (n:=620) cell030_18585 cell030_19205)))))

#print axioms cell030_ok

def cell031 : Entry := ⟨17,7,5,
  [ spread 5792 37 6 0x10ac804d43,
    spread 5792 37 31 0x53166149,
    spread 5792 61 11 0xc40080ca0320643,
    spread 5792 61 50 0x327e49203c9f030,
    spread 5792 73 27 0xbaa663a408c103182,
    spread 5792 73 46 0x10043433686659118a0,
    spread 5792 97 22 0x1b080a182a884b101286c988d,
    spread 5792 97 75 0x4a01a06671cd4a5822018a90,
    spread 5792 109 33 0x18f8f2324103a500401984844551,
    spread 5792 109 76 0xc5a41ea0dc89810a95809065200,
    spread 5792 157 28 0x2221bc52121105e1051b50a1dc03c02c22b3020,
    spread 5792 157 129 0x12574980c0a6900b10004c0528364091a8b81aea,
    spread 5792 421 29 0xe0d800082400440009004344b3acd081091181273aa000d2088a20a884211800420a88a71820020c911e88026db068c23b08c0165,
    spread 5792 241 64 0x1de164830060020350418062808c0b1a3244a9e544226404a42804201a2,
    spread 5792 13 8 0xb09,
    spread 5792 181 19 0x296ab1c21413bc04461a186b68f233074089cb1c9b32c ], []⟩

private theorem cell031_rules : rulesOK 5792 cell031 := by decide +kernel
private theorem cell031_0 : piece 5792 cell031 0 724 := by decide +kernel
private theorem cell031_724 : piece 5792 cell031 724 724 := by decide +kernel
private theorem cell031_1448 : piece 5792 cell031 1448 724 := by decide +kernel
private theorem cell031_2172 : piece 5792 cell031 2172 724 := by decide +kernel
private theorem cell031_2896 : piece 5792 cell031 2896 724 := by decide +kernel
private theorem cell031_3620 : piece 5792 cell031 3620 724 := by decide +kernel
private theorem cell031_4344 : piece 5792 cell031 4344 724 := by decide +kernel
private theorem cell031_5068 : piece 5792 cell031 5068 724 := by decide +kernel
private theorem cell031_5792 : piece 5792 cell031 5792 724 := by decide +kernel
private theorem cell031_6516 : piece 5792 cell031 6516 724 := by decide +kernel
private theorem cell031_7240 : piece 5792 cell031 7240 724 := by decide +kernel
private theorem cell031_7964 : piece 5792 cell031 7964 724 := by decide +kernel
private theorem cell031_8688 : piece 5792 cell031 8688 724 := by decide +kernel
private theorem cell031_9412 : piece 5792 cell031 9412 724 := by decide +kernel
private theorem cell031_10136 : piece 5792 cell031 10136 724 := by decide +kernel
private theorem cell031_10860 : piece 5792 cell031 10860 725 := by decide +kernel

theorem cell031_ok : checked radius cell031 = true :=
  boxOK (R:=5792) (by decide +kernel) cell031_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell031_0 cell031_724) (joinPiece (m:=724) (n:=724) cell031_1448 cell031_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell031_2896 cell031_3620) (joinPiece (m:=724) (n:=724) cell031_4344 cell031_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell031_5792 cell031_6516) (joinPiece (m:=724) (n:=724) cell031_7240 cell031_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell031_8688 cell031_9412) (joinPiece (m:=724) (n:=725) cell031_10136 cell031_10860))))

#print axioms cell031_ok

def cell032 : Entry := ⟨17,8,0,
  [ spread 5792 37 6 0x2804dc3a1,
    spread 5792 37 31 0x2804dc3a1,
    spread 5792 61 11 0xc42081400384253,
    spread 5792 61 50 0xc42081400384253,
    spread 5792 73 27 0x12508c40a1934282f03,
    spread 5792 73 46 0x12508c40a1934282f03,
    spread 5792 97 22 0x48c6a10ee20ec048a0c90d1,
    spread 5792 97 75 0x48c6a10ee20ec048a0c90d1,
    spread 5792 109 33 0x7a5a2891c0aa20ece0044920109,
    spread 5792 109 76 0x7a5a2891c0aa20ece0044920109,
    spread 5792 157 28 0xf0150a4b496b01044ac11021505493504ca104b,
    spread 5792 157 129 0xf0150a4b496b01044ac11021505493504ca104b,
    spread 5792 241 64 0x9204c600c4c02b108550100c2028160903400302114e0ca2e48588190409,
    spread 5792 181 162 0x54b03010024460a40004c0691003a208220845083c215,
    spread 5792 181 19 0x54b03010024460a40004c0691003a208220845083c215,
    spread 5792 13 8 0xb09 ], [⟨5792,5792,0,0⟩]⟩

private theorem cell032_rules : rulesOK 5792 cell032 := by decide +kernel
private theorem cell032_0 : piece 5792 cell032 0 724 := by decide +kernel
private theorem cell032_724 : piece 5792 cell032 724 724 := by decide +kernel
private theorem cell032_1448 : piece 5792 cell032 1448 724 := by decide +kernel
private theorem cell032_2172 : piece 5792 cell032 2172 724 := by decide +kernel
private theorem cell032_2896 : piece 5792 cell032 2896 724 := by decide +kernel
private theorem cell032_3620 : piece 5792 cell032 3620 724 := by decide +kernel
private theorem cell032_4344 : piece 5792 cell032 4344 724 := by decide +kernel
private theorem cell032_5068 : piece 5792 cell032 5068 724 := by decide +kernel
private theorem cell032_5792 : piece 5792 cell032 5792 724 := by decide +kernel
private theorem cell032_6516 : piece 5792 cell032 6516 724 := by decide +kernel
private theorem cell032_7240 : piece 5792 cell032 7240 724 := by decide +kernel
private theorem cell032_7964 : piece 5792 cell032 7964 724 := by decide +kernel
private theorem cell032_8688 : piece 5792 cell032 8688 724 := by decide +kernel
private theorem cell032_9412 : piece 5792 cell032 9412 724 := by decide +kernel
private theorem cell032_10136 : piece 5792 cell032 10136 724 := by decide +kernel
private theorem cell032_10860 : piece 5792 cell032 10860 725 := by decide +kernel

theorem cell032_ok : checked radius cell032 = true :=
  boxOK (R:=5792) (by decide +kernel) cell032_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell032_0 cell032_724) (joinPiece (m:=724) (n:=724) cell032_1448 cell032_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell032_2896 cell032_3620) (joinPiece (m:=724) (n:=724) cell032_4344 cell032_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell032_5792 cell032_6516) (joinPiece (m:=724) (n:=724) cell032_7240 cell032_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell032_8688 cell032_9412) (joinPiece (m:=724) (n:=725) cell032_10136 cell032_10860))))

#print axioms cell032_ok

end GBCrowdBits.Wide
