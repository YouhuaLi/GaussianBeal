import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell051 : Entry := ⟨19,5,1,
  [ spread 5792 37 6 0xa1c0a023b,
    spread 5792 37 31 0x1846483491,
    spread 5792 61 11 0x1235e6eabb821d28,
    spread 5792 61 50 0x88110144040084,
    spread 5792 73 27 0xcda809a50c8400e03c,
    spread 5792 73 46 0x689c08742990208b7,
    spread 5792 97 22 0x2c24c14480dc11dc2158c481,
    spread 5792 97 75 0x25afc13a00705880020485ea,
    spread 5792 109 33 0x583268434c15d9a0a108908a0c1,
    spread 5792 109 76 0x12982406a5420644ec15e0968c,
    spread 5792 157 28 0x1164a05a40efa48015828cc61201a906042382a4,
    spread 5792 157 129 0x1d88451400b20066caf628438c14c402400ac499,
    spread 5792 337 148 0x1234122572480380814c2a84b980c3d209ea54079e08010655540d4a9892491006248818201aa602bae00,
    spread 5792 457 348 0x1312801d630d05d54075b2c08a39638649660a0279001002f602449761c0860890e1aa4c0290105101011cb9253890851104a2002fc050d132,
    spread 5792 181 162 0x4218020909780308ab4310140f0c058ec1563040408d2,
    spread 5792 181 19 0x882893c20013b824555f29635e521b00020b9b1cd4b24 ], []⟩

private theorem cell051_rules : rulesOK 5792 cell051 := by decide +kernel
private theorem cell051_0 : piece 5792 cell051 0 724 := by decide +kernel
private theorem cell051_724 : piece 5792 cell051 724 724 := by decide +kernel
private theorem cell051_1448 : piece 5792 cell051 1448 724 := by decide +kernel
private theorem cell051_2172 : piece 5792 cell051 2172 724 := by decide +kernel
private theorem cell051_2896 : piece 5792 cell051 2896 724 := by decide +kernel
private theorem cell051_3620 : piece 5792 cell051 3620 724 := by decide +kernel
private theorem cell051_4344 : piece 5792 cell051 4344 724 := by decide +kernel
private theorem cell051_5068 : piece 5792 cell051 5068 724 := by decide +kernel
private theorem cell051_5792 : piece 5792 cell051 5792 724 := by decide +kernel
private theorem cell051_6516 : piece 5792 cell051 6516 724 := by decide +kernel
private theorem cell051_7240 : piece 5792 cell051 7240 724 := by decide +kernel
private theorem cell051_7964 : piece 5792 cell051 7964 724 := by decide +kernel
private theorem cell051_8688 : piece 5792 cell051 8688 724 := by decide +kernel
private theorem cell051_9412 : piece 5792 cell051 9412 724 := by decide +kernel
private theorem cell051_10136 : piece 5792 cell051 10136 724 := by decide +kernel
private theorem cell051_10860 : piece 5792 cell051 10860 725 := by decide +kernel

theorem cell051_ok : checked radius cell051 = true :=
  boxOK (R:=5792) (by decide +kernel) cell051_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell051_0 cell051_724) (joinPiece (m:=724) (n:=724) cell051_1448 cell051_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell051_2896 cell051_3620) (joinPiece (m:=724) (n:=724) cell051_4344 cell051_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell051_5792 cell051_6516) (joinPiece (m:=724) (n:=724) cell051_7240 cell051_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell051_8688 cell051_9412) (joinPiece (m:=724) (n:=725) cell051_10136 cell051_10860))))

#print axioms cell051_ok

def cell052 : Entry := ⟨19,5,2,
  [ spread 9912 37 6 0x3e60206c8,
    spread 9912 37 31 0x15922ad002,
    spread 9912 61 11 0x18d16be0182409ed,
    spread 9912 61 50 0x1712867cba5bff1a,
    spread 9912 73 27 0x1342562190c26544e0,
    spread 9912 73 46 0xe4392a60504f801025,
    spread 9912 97 22 0xa2545492221409a37a280a06,
    spread 9912 97 75 0x101d90d0c90560d1094c07214,
    spread 9912 109 33 0xc144244214166ea0cb08593069,
    spread 9912 109 76 0x12cd88b1428308000c09427bc0b8,
    spread 9912 157 28 0x40d8051b0208a2b804b4143d0b3284435a428c8,
    spread 9912 157 129 0xa4e04524d995a2380a0893a2e0c0ac210c09410,
    spread 9912 241 64 0x112ba40180482841010260640890940b301004021064603548a1c28c01000,
    spread 9912 421 29 0x1180042100043082681203a3044300a08ea404eb5844f8009054554140801012600a245603060642100c09c1880008131000412c9c,
    spread 9912 277 60 0x18980c2065204927839e64d1808e896406a8806c180e90a3490001ef90d08041912019,
    spread 9912 337 148 0x1b729e4a4520403a050498444749102c213900e41942b12280a024c24820288e004826850999cb2371691,
    spread 9912 373 104 0x4b00c03e233502bcc0d879905090411852a6302e464ba005c23260a40964a29a01b462100902cfa40e02108111007 ], []⟩

private theorem cell052_rules : rulesOK 9912 cell052 := by decide +kernel
private theorem cell052_0 : piece 9912 cell052 0 619 := by decide +kernel
private theorem cell052_619 : piece 9912 cell052 619 620 := by decide +kernel
private theorem cell052_1239 : piece 9912 cell052 1239 619 := by decide +kernel
private theorem cell052_1858 : piece 9912 cell052 1858 620 := by decide +kernel
private theorem cell052_2478 : piece 9912 cell052 2478 619 := by decide +kernel
private theorem cell052_3097 : piece 9912 cell052 3097 620 := by decide +kernel
private theorem cell052_3717 : piece 9912 cell052 3717 619 := by decide +kernel
private theorem cell052_4336 : piece 9912 cell052 4336 620 := by decide +kernel
private theorem cell052_4956 : piece 9912 cell052 4956 619 := by decide +kernel
private theorem cell052_5575 : piece 9912 cell052 5575 620 := by decide +kernel
private theorem cell052_6195 : piece 9912 cell052 6195 619 := by decide +kernel
private theorem cell052_6814 : piece 9912 cell052 6814 620 := by decide +kernel
private theorem cell052_7434 : piece 9912 cell052 7434 619 := by decide +kernel
private theorem cell052_8053 : piece 9912 cell052 8053 620 := by decide +kernel
private theorem cell052_8673 : piece 9912 cell052 8673 619 := by decide +kernel
private theorem cell052_9292 : piece 9912 cell052 9292 620 := by decide +kernel
private theorem cell052_9912 : piece 9912 cell052 9912 619 := by decide +kernel
private theorem cell052_10531 : piece 9912 cell052 10531 620 := by decide +kernel
private theorem cell052_11151 : piece 9912 cell052 11151 619 := by decide +kernel
private theorem cell052_11770 : piece 9912 cell052 11770 620 := by decide +kernel
private theorem cell052_12390 : piece 9912 cell052 12390 619 := by decide +kernel
private theorem cell052_13009 : piece 9912 cell052 13009 620 := by decide +kernel
private theorem cell052_13629 : piece 9912 cell052 13629 619 := by decide +kernel
private theorem cell052_14248 : piece 9912 cell052 14248 620 := by decide +kernel
private theorem cell052_14868 : piece 9912 cell052 14868 619 := by decide +kernel
private theorem cell052_15487 : piece 9912 cell052 15487 620 := by decide +kernel
private theorem cell052_16107 : piece 9912 cell052 16107 619 := by decide +kernel
private theorem cell052_16726 : piece 9912 cell052 16726 620 := by decide +kernel
private theorem cell052_17346 : piece 9912 cell052 17346 619 := by decide +kernel
private theorem cell052_17965 : piece 9912 cell052 17965 620 := by decide +kernel
private theorem cell052_18585 : piece 9912 cell052 18585 620 := by decide +kernel
private theorem cell052_19205 : piece 9912 cell052 19205 620 := by decide +kernel

theorem cell052_ok : checked radius cell052 = true :=
  boxOK (R:=9912) (by decide +kernel) cell052_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell052_0 cell052_619) (joinPiece (m:=619) (n:=620) cell052_1239 cell052_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell052_2478 cell052_3097) (joinPiece (m:=619) (n:=620) cell052_3717 cell052_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell052_4956 cell052_5575) (joinPiece (m:=619) (n:=620) cell052_6195 cell052_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell052_7434 cell052_8053) (joinPiece (m:=619) (n:=620) cell052_8673 cell052_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell052_9912 cell052_10531) (joinPiece (m:=619) (n:=620) cell052_11151 cell052_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell052_12390 cell052_13009) (joinPiece (m:=619) (n:=620) cell052_13629 cell052_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell052_14868 cell052_15487) (joinPiece (m:=619) (n:=620) cell052_16107 cell052_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell052_17346 cell052_17965) (joinPiece (m:=620) (n:=620) cell052_18585 cell052_19205)))))

#print axioms cell052_ok

def cell053 : Entry := ⟨19,5,3,
  [ spread 5792 37 6 0x170ec8051,
    spread 5792 37 31 0x1a31429908,
    spread 5792 61 11 0xc64080601b00243,
    spread 5792 61 50 0x1a5bfe914e285079,
    spread 5792 73 27 0x98450b881480872ec8,
    spread 5792 73 46 0x40a314408bc9894839,
    spread 5792 97 22 0x840e5811d050c48b22a5484c,
    spread 5792 97 75 0x4b620312fb816482a1054050,
    spread 5792 109 33 0x10119904e043c21cbf0d800350a,
    spread 5792 109 76 0x8a04cc52825688b902921a1e024,
    spread 5792 157 28 0x100304102081c31201ce8e45549105f0e251468e,
    spread 5792 157 129 0x108124da248a21292a92110490ce94020c815b71,
    spread 5792 181 162 0xb122ec3f440024103098a1880004ac01a19c40121b288,
    spread 5792 241 64 0x88c289441a1c00434ad8e9000a92c2a04001c00001b83a422800000063a5,
    spread 5792 373 104 0x851a42e6d115aa60be11306444894d1114e324a918018970540742800580191f8894124401ea82241864404a9409,
    spread 5792 349 213 0x282845a02a00136403020b341cb8101710126b553c80010480cd758a320f015099913220e406e419d68874 ], []⟩

private theorem cell053_rules : rulesOK 5792 cell053 := by decide +kernel
private theorem cell053_0 : piece 5792 cell053 0 724 := by decide +kernel
private theorem cell053_724 : piece 5792 cell053 724 724 := by decide +kernel
private theorem cell053_1448 : piece 5792 cell053 1448 724 := by decide +kernel
private theorem cell053_2172 : piece 5792 cell053 2172 724 := by decide +kernel
private theorem cell053_2896 : piece 5792 cell053 2896 724 := by decide +kernel
private theorem cell053_3620 : piece 5792 cell053 3620 724 := by decide +kernel
private theorem cell053_4344 : piece 5792 cell053 4344 724 := by decide +kernel
private theorem cell053_5068 : piece 5792 cell053 5068 724 := by decide +kernel
private theorem cell053_5792 : piece 5792 cell053 5792 724 := by decide +kernel
private theorem cell053_6516 : piece 5792 cell053 6516 724 := by decide +kernel
private theorem cell053_7240 : piece 5792 cell053 7240 724 := by decide +kernel
private theorem cell053_7964 : piece 5792 cell053 7964 724 := by decide +kernel
private theorem cell053_8688 : piece 5792 cell053 8688 724 := by decide +kernel
private theorem cell053_9412 : piece 5792 cell053 9412 724 := by decide +kernel
private theorem cell053_10136 : piece 5792 cell053 10136 724 := by decide +kernel
private theorem cell053_10860 : piece 5792 cell053 10860 725 := by decide +kernel

theorem cell053_ok : checked radius cell053 = true :=
  boxOK (R:=5792) (by decide +kernel) cell053_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell053_0 cell053_724) (joinPiece (m:=724) (n:=724) cell053_1448 cell053_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell053_2896 cell053_3620) (joinPiece (m:=724) (n:=724) cell053_4344 cell053_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell053_5792 cell053_6516) (joinPiece (m:=724) (n:=724) cell053_7240 cell053_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell053_8688 cell053_9412) (joinPiece (m:=724) (n:=725) cell053_10136 cell053_10860))))

#print axioms cell053_ok

end GBCrowdBits.Wide
