import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell036 : Entry := ⟨17,9,0,
  [ spread 9912 37 6 0x52b1b54,
    spread 9912 37 31 0x52b1b54,
    spread 9912 61 11 0x94a1879f46bed51,
    spread 9912 61 50 0x94a1879f46bed51,
    spread 9912 73 27 0x19e150804f100201b53,
    spread 9912 73 46 0x19e150804f100201b53,
    spread 9912 97 22 0x357209ea4ac2180411812154,
    spread 9912 97 75 0x357209ea4ac2180411812154,
    spread 9912 109 33 0x142b0006c3f4e10f081c82662020,
    spread 9912 109 76 0x142b0006c3f4e10f081c82662020,
    spread 9912 157 28 0x1081128f5100cd0f2c4030120731663a0440d268,
    spread 9912 157 129 0x1081128f5100cd0f2c4030120731663a0440d268,
    spread 9912 241 64 0x152012c0b00331cd04785164c940405101210220038200110c2189d25e404,
    spread 9912 241 177 0x152012c0b00331cd04785164c940405101210220038200110c2189d25e404,
    spread 9912 229 107 0x6a2b8210a3401010025adf05b1a28184bf48a02a511a052c0831810d0,
    spread 9912 229 122 0x6a2b8210a3401010025adf05b1a28184bf48a02a511a052c0831810d0,
    spread 9912 433 179 0xe99255044215219322494da810116a02ac909822d2ca22aaf8004810e0042c080c162a6e0c3100b9801866010278421a3c568b195402 ], [⟨2487,9912,-825,0⟩]⟩

private theorem cell036_rules : rulesOK 9912 cell036 := by decide +kernel
private theorem cell036_0 : piece 9912 cell036 0 619 := by decide +kernel
private theorem cell036_619 : piece 9912 cell036 619 620 := by decide +kernel
private theorem cell036_1239 : piece 9912 cell036 1239 619 := by decide +kernel
private theorem cell036_1858 : piece 9912 cell036 1858 620 := by decide +kernel
private theorem cell036_2478 : piece 9912 cell036 2478 619 := by decide +kernel
private theorem cell036_3097 : piece 9912 cell036 3097 620 := by decide +kernel
private theorem cell036_3717 : piece 9912 cell036 3717 619 := by decide +kernel
private theorem cell036_4336 : piece 9912 cell036 4336 620 := by decide +kernel
private theorem cell036_4956 : piece 9912 cell036 4956 619 := by decide +kernel
private theorem cell036_5575 : piece 9912 cell036 5575 620 := by decide +kernel
private theorem cell036_6195 : piece 9912 cell036 6195 619 := by decide +kernel
private theorem cell036_6814 : piece 9912 cell036 6814 620 := by decide +kernel
private theorem cell036_7434 : piece 9912 cell036 7434 619 := by decide +kernel
private theorem cell036_8053 : piece 9912 cell036 8053 620 := by decide +kernel
private theorem cell036_8673 : piece 9912 cell036 8673 619 := by decide +kernel
private theorem cell036_9292 : piece 9912 cell036 9292 620 := by decide +kernel
private theorem cell036_9912 : piece 9912 cell036 9912 619 := by decide +kernel
private theorem cell036_10531 : piece 9912 cell036 10531 620 := by decide +kernel
private theorem cell036_11151 : piece 9912 cell036 11151 619 := by decide +kernel
private theorem cell036_11770 : piece 9912 cell036 11770 620 := by decide +kernel
private theorem cell036_12390 : piece 9912 cell036 12390 619 := by decide +kernel
private theorem cell036_13009 : piece 9912 cell036 13009 620 := by decide +kernel
private theorem cell036_13629 : piece 9912 cell036 13629 619 := by decide +kernel
private theorem cell036_14248 : piece 9912 cell036 14248 620 := by decide +kernel
private theorem cell036_14868 : piece 9912 cell036 14868 619 := by decide +kernel
private theorem cell036_15487 : piece 9912 cell036 15487 620 := by decide +kernel
private theorem cell036_16107 : piece 9912 cell036 16107 619 := by decide +kernel
private theorem cell036_16726 : piece 9912 cell036 16726 620 := by decide +kernel
private theorem cell036_17346 : piece 9912 cell036 17346 619 := by decide +kernel
private theorem cell036_17965 : piece 9912 cell036 17965 620 := by decide +kernel
private theorem cell036_18585 : piece 9912 cell036 18585 620 := by decide +kernel
private theorem cell036_19205 : piece 9912 cell036 19205 620 := by decide +kernel

theorem cell036_ok : checked radius cell036 = true :=
  boxOK (R:=9912) (by decide +kernel) cell036_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell036_0 cell036_619) (joinPiece (m:=619) (n:=620) cell036_1239 cell036_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell036_2478 cell036_3097) (joinPiece (m:=619) (n:=620) cell036_3717 cell036_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell036_4956 cell036_5575) (joinPiece (m:=619) (n:=620) cell036_6195 cell036_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell036_7434 cell036_8053) (joinPiece (m:=619) (n:=620) cell036_8673 cell036_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell036_9912 cell036_10531) (joinPiece (m:=619) (n:=620) cell036_11151 cell036_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell036_12390 cell036_13009) (joinPiece (m:=619) (n:=620) cell036_13629 cell036_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell036_14868 cell036_15487) (joinPiece (m:=619) (n:=620) cell036_16107 cell036_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell036_17346 cell036_17965) (joinPiece (m:=620) (n:=620) cell036_18585 cell036_19205)))))

#print axioms cell036_ok

def cell037 : Entry := ⟨19,1,1,
  [ spread 5792 37 6 0x1002d5126a,
    spread 5792 37 31 0x1cc8660244,
    spread 5792 61 11 0x18520a1008284058,
    spread 5792 61 50 0x2d708345800020,
    spread 5792 73 27 0x10e220113643a25d090,
    spread 5792 73 46 0x10807a54f0944143058,
    spread 5792 97 22 0x4aa02058f45340b204a03c1c,
    spread 5792 97 75 0x11e624c44801b6409d2d8840,
    spread 5792 109 33 0xbc6000144242f78081a0aa54307,
    spread 5792 109 76 0x1b075042820e602b59c215180025,
    spread 5792 157 28 0x34d00010c41284e26b8a490818a85b80c4608eb,
    spread 5792 157 129 0xeca1205c0d80990501228241000a0e6d232e9e1,
    spread 5792 181 19 0xa0021c00002980004200a0e001870200021404008140,
    spread 5792 337 148 0x10bf04468e2080685020c5f00bbccb098063938252d03b9099000cc02d8180810512468c05d89098e40,
    spread 5792 13 5 0x1944 ], []⟩

private theorem cell037_rules : rulesOK 5792 cell037 := by decide +kernel
private theorem cell037_0 : piece 5792 cell037 0 724 := by decide +kernel
private theorem cell037_724 : piece 5792 cell037 724 724 := by decide +kernel
private theorem cell037_1448 : piece 5792 cell037 1448 724 := by decide +kernel
private theorem cell037_2172 : piece 5792 cell037 2172 724 := by decide +kernel
private theorem cell037_2896 : piece 5792 cell037 2896 724 := by decide +kernel
private theorem cell037_3620 : piece 5792 cell037 3620 724 := by decide +kernel
private theorem cell037_4344 : piece 5792 cell037 4344 724 := by decide +kernel
private theorem cell037_5068 : piece 5792 cell037 5068 724 := by decide +kernel
private theorem cell037_5792 : piece 5792 cell037 5792 724 := by decide +kernel
private theorem cell037_6516 : piece 5792 cell037 6516 724 := by decide +kernel
private theorem cell037_7240 : piece 5792 cell037 7240 724 := by decide +kernel
private theorem cell037_7964 : piece 5792 cell037 7964 724 := by decide +kernel
private theorem cell037_8688 : piece 5792 cell037 8688 724 := by decide +kernel
private theorem cell037_9412 : piece 5792 cell037 9412 724 := by decide +kernel
private theorem cell037_10136 : piece 5792 cell037 10136 724 := by decide +kernel
private theorem cell037_10860 : piece 5792 cell037 10860 725 := by decide +kernel

theorem cell037_ok : checked radius cell037 = true :=
  boxOK (R:=5792) (by decide +kernel) cell037_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell037_0 cell037_724) (joinPiece (m:=724) (n:=724) cell037_1448 cell037_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell037_2896 cell037_3620) (joinPiece (m:=724) (n:=724) cell037_4344 cell037_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell037_5792 cell037_6516) (joinPiece (m:=724) (n:=724) cell037_7240 cell037_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell037_8688 cell037_9412) (joinPiece (m:=724) (n:=725) cell037_10136 cell037_10860))))

#print axioms cell037_ok

def cell038 : Entry := ⟨19,2,0,
  [ spread 5792 37 6 0x1200a0ead8,
    spread 5792 37 31 0x1200a0ead8,
    spread 5792 61 11 0x600840ca2121602,
    spread 5792 61 50 0x600840ca2121602,
    spread 5792 73 27 0x102910511cc8158921e,
    spread 5792 73 46 0x102910511cc8158921e,
    spread 5792 97 22 0x48702407d861b2a043500a38,
    spread 5792 97 75 0x48702407d861b2a043500a38,
    spread 5792 109 33 0x176a80e00144004cc491308522bd,
    spread 5792 109 76 0x176a80e00144004cc491308522bd,
    spread 5792 157 28 0x18910222b8b75728822710116306c848179003,
    spread 5792 157 129 0x18910222b8b75728822710116306c848179003,
    spread 5792 229 107 0x156a0270c60d44a840202292420cc06923585800241a1b82446369099b,
    spread 5792 241 177 0x5bbaa902c300f63e90d2022248a062a21008510c8420c3fb8c8968586008,
    spread 5792 337 189 0xdee7401191a0061198c10c2211042861c2263173905488610e742204890202309f2835d8031442c05c12 ], []⟩

private theorem cell038_rules : rulesOK 5792 cell038 := by decide +kernel
private theorem cell038_0 : piece 5792 cell038 0 724 := by decide +kernel
private theorem cell038_724 : piece 5792 cell038 724 724 := by decide +kernel
private theorem cell038_1448 : piece 5792 cell038 1448 724 := by decide +kernel
private theorem cell038_2172 : piece 5792 cell038 2172 724 := by decide +kernel
private theorem cell038_2896 : piece 5792 cell038 2896 724 := by decide +kernel
private theorem cell038_3620 : piece 5792 cell038 3620 724 := by decide +kernel
private theorem cell038_4344 : piece 5792 cell038 4344 724 := by decide +kernel
private theorem cell038_5068 : piece 5792 cell038 5068 724 := by decide +kernel
private theorem cell038_5792 : piece 5792 cell038 5792 724 := by decide +kernel
private theorem cell038_6516 : piece 5792 cell038 6516 724 := by decide +kernel
private theorem cell038_7240 : piece 5792 cell038 7240 724 := by decide +kernel
private theorem cell038_7964 : piece 5792 cell038 7964 724 := by decide +kernel
private theorem cell038_8688 : piece 5792 cell038 8688 724 := by decide +kernel
private theorem cell038_9412 : piece 5792 cell038 9412 724 := by decide +kernel
private theorem cell038_10136 : piece 5792 cell038 10136 724 := by decide +kernel
private theorem cell038_10860 : piece 5792 cell038 10860 725 := by decide +kernel

theorem cell038_ok : checked radius cell038 = true :=
  boxOK (R:=5792) (by decide +kernel) cell038_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell038_0 cell038_724) (joinPiece (m:=724) (n:=724) cell038_1448 cell038_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell038_2896 cell038_3620) (joinPiece (m:=724) (n:=724) cell038_4344 cell038_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell038_5792 cell038_6516) (joinPiece (m:=724) (n:=724) cell038_7240 cell038_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell038_8688 cell038_9412) (joinPiece (m:=724) (n:=725) cell038_10136 cell038_10860))))

#print axioms cell038_ok

end GBCrowdBits.Wide
