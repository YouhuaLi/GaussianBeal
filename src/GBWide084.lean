import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell084 : Entry := ⟨31,3,0,
  [ spread 9912 37 6 0x15922ad002,
    spread 9912 37 31 0x15922ad002,
    spread 9912 61 11 0x970e154000921,
    spread 9912 61 50 0x970e154000921,
    spread 9912 73 27 0x704a464f4408a31409,
    spread 9912 73 46 0x704a464f4408a31409,
    spread 9912 97 22 0x12542810e41227113e04864c4,
    spread 9912 97 75 0x12542810e41227113e04864c4,
    spread 9912 109 33 0x190a24014a4274624024cf20ce30,
    spread 9912 109 76 0x190a24014a4274624024cf20ce30,
    spread 9912 157 28 0x4ba2b10b0a2782015600980c518aa38003760b0,
    spread 9912 157 129 0x4ba2b10b0a2782015600980c518aa38003760b0,
    spread 9912 313 25 0x1ebe31d0c4720f01128a00008a005180248823820d080513b954c6d4e082271c484803502756206,
    spread 9912 409 143 0x5c0842ea249c1832400c4a400087800b0002a0b2241811b430501558184406109948ab7a53b01838a10240e25ba7890b7b8a98,
    spread 9912 277 217 0x1d022601290d09d156488b0806987049296104090085cc59c4b1214134e01443890724,
    spread 9912 13 8 0x7c0,
    spread 9912 13 5 0x7c0 ], []⟩

private theorem cell084_rules : rulesOK 9912 cell084 := by decide +kernel
private theorem cell084_0 : piece 9912 cell084 0 619 := by decide +kernel
private theorem cell084_619 : piece 9912 cell084 619 620 := by decide +kernel
private theorem cell084_1239 : piece 9912 cell084 1239 619 := by decide +kernel
private theorem cell084_1858 : piece 9912 cell084 1858 620 := by decide +kernel
private theorem cell084_2478 : piece 9912 cell084 2478 619 := by decide +kernel
private theorem cell084_3097 : piece 9912 cell084 3097 620 := by decide +kernel
private theorem cell084_3717 : piece 9912 cell084 3717 619 := by decide +kernel
private theorem cell084_4336 : piece 9912 cell084 4336 620 := by decide +kernel
private theorem cell084_4956 : piece 9912 cell084 4956 619 := by decide +kernel
private theorem cell084_5575 : piece 9912 cell084 5575 620 := by decide +kernel
private theorem cell084_6195 : piece 9912 cell084 6195 619 := by decide +kernel
private theorem cell084_6814 : piece 9912 cell084 6814 620 := by decide +kernel
private theorem cell084_7434 : piece 9912 cell084 7434 619 := by decide +kernel
private theorem cell084_8053 : piece 9912 cell084 8053 620 := by decide +kernel
private theorem cell084_8673 : piece 9912 cell084 8673 619 := by decide +kernel
private theorem cell084_9292 : piece 9912 cell084 9292 620 := by decide +kernel
private theorem cell084_9912 : piece 9912 cell084 9912 619 := by decide +kernel
private theorem cell084_10531 : piece 9912 cell084 10531 620 := by decide +kernel
private theorem cell084_11151 : piece 9912 cell084 11151 619 := by decide +kernel
private theorem cell084_11770 : piece 9912 cell084 11770 620 := by decide +kernel
private theorem cell084_12390 : piece 9912 cell084 12390 619 := by decide +kernel
private theorem cell084_13009 : piece 9912 cell084 13009 620 := by decide +kernel
private theorem cell084_13629 : piece 9912 cell084 13629 619 := by decide +kernel
private theorem cell084_14248 : piece 9912 cell084 14248 620 := by decide +kernel
private theorem cell084_14868 : piece 9912 cell084 14868 619 := by decide +kernel
private theorem cell084_15487 : piece 9912 cell084 15487 620 := by decide +kernel
private theorem cell084_16107 : piece 9912 cell084 16107 619 := by decide +kernel
private theorem cell084_16726 : piece 9912 cell084 16726 620 := by decide +kernel
private theorem cell084_17346 : piece 9912 cell084 17346 619 := by decide +kernel
private theorem cell084_17965 : piece 9912 cell084 17965 620 := by decide +kernel
private theorem cell084_18585 : piece 9912 cell084 18585 620 := by decide +kernel
private theorem cell084_19205 : piece 9912 cell084 19205 620 := by decide +kernel

theorem cell084_ok : checked radius cell084 = true :=
  boxOK (R:=9912) (by decide +kernel) cell084_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell084_0 cell084_619) (joinPiece (m:=619) (n:=620) cell084_1239 cell084_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell084_2478 cell084_3097) (joinPiece (m:=619) (n:=620) cell084_3717 cell084_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell084_4956 cell084_5575) (joinPiece (m:=619) (n:=620) cell084_6195 cell084_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell084_7434 cell084_8053) (joinPiece (m:=619) (n:=620) cell084_8673 cell084_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell084_9912 cell084_10531) (joinPiece (m:=619) (n:=620) cell084_11151 cell084_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell084_12390 cell084_13009) (joinPiece (m:=619) (n:=620) cell084_13629 cell084_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell084_14868 cell084_15487) (joinPiece (m:=619) (n:=620) cell084_16107 cell084_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell084_17346 cell084_17965) (joinPiece (m:=620) (n:=620) cell084_18585 cell084_19205)))))

#print axioms cell084_ok

def cell085 : Entry := ⟨31,3,1,
  [ spread 5792 37 6 0x309782542,
    spread 5792 37 31 0x1002d5126a,
    spread 5792 61 11 0x303e4f01249f930,
    spread 5792 61 50 0x109003601804098d,
    spread 5792 73 27 0x13590a281201283a4a9,
    spread 5792 73 46 0x902007c8281952709d,
    spread 5792 97 22 0x1548b209210d380a9005a1968,
    spread 5792 97 75 0x12f31122901c0e84008818b27,
    spread 5792 109 33 0x13b5c1c230d44910022732480c20,
    spread 5792 109 76 0x139f34068cc0100080c82ab4055c,
    spread 5792 157 28 0x1441c8f1401b640029125074ad5628027906008a,
    spread 5792 157 129 0x95071081825601218cc506a00497dc0968149a2,
    spread 5792 241 64 0x401920a3c8203204902820101d14402010883120061042881c8014e80000,
    spread 5792 421 29 0x5408020186213002412a180244111208e449a0a711190121f5444d368348061210514201f0030a58908c25183008943050140402a,
    spread 5792 181 162 0x4218020909780308ab4310140f0c058ec1563040408d2,
    spread 5792 13 5 0x435 ], []⟩

private theorem cell085_rules : rulesOK 5792 cell085 := by decide +kernel
private theorem cell085_0 : piece 5792 cell085 0 724 := by decide +kernel
private theorem cell085_724 : piece 5792 cell085 724 724 := by decide +kernel
private theorem cell085_1448 : piece 5792 cell085 1448 724 := by decide +kernel
private theorem cell085_2172 : piece 5792 cell085 2172 724 := by decide +kernel
private theorem cell085_2896 : piece 5792 cell085 2896 724 := by decide +kernel
private theorem cell085_3620 : piece 5792 cell085 3620 724 := by decide +kernel
private theorem cell085_4344 : piece 5792 cell085 4344 724 := by decide +kernel
private theorem cell085_5068 : piece 5792 cell085 5068 724 := by decide +kernel
private theorem cell085_5792 : piece 5792 cell085 5792 724 := by decide +kernel
private theorem cell085_6516 : piece 5792 cell085 6516 724 := by decide +kernel
private theorem cell085_7240 : piece 5792 cell085 7240 724 := by decide +kernel
private theorem cell085_7964 : piece 5792 cell085 7964 724 := by decide +kernel
private theorem cell085_8688 : piece 5792 cell085 8688 724 := by decide +kernel
private theorem cell085_9412 : piece 5792 cell085 9412 724 := by decide +kernel
private theorem cell085_10136 : piece 5792 cell085 10136 724 := by decide +kernel
private theorem cell085_10860 : piece 5792 cell085 10860 725 := by decide +kernel

theorem cell085_ok : checked radius cell085 = true :=
  boxOK (R:=5792) (by decide +kernel) cell085_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell085_0 cell085_724) (joinPiece (m:=724) (n:=724) cell085_1448 cell085_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell085_2896 cell085_3620) (joinPiece (m:=724) (n:=724) cell085_4344 cell085_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell085_5792 cell085_6516) (joinPiece (m:=724) (n:=724) cell085_7240 cell085_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell085_8688 cell085_9412) (joinPiece (m:=724) (n:=725) cell085_10136 cell085_10860))))

#print axioms cell085_ok

def cell086 : Entry := ⟨37,1,1,
  [ spread 5792 37 6 0x1002d5126a,
    spread 5792 37 31 0x8901984ce,
    spread 5792 61 11 0x425608601900222,
    spread 5792 61 50 0x18740a0209a00048,
    spread 5792 73 27 0x10807a54f0944143058,
    spread 5792 73 46 0x10e220113643a25d090,
    spread 5792 97 22 0xc84a9513448c282e2069c084,
    spread 5792 97 75 0x805240f2d2d971813a20142,
    spread 5792 109 33 0xbc6000144242f78081a0aa54307,
    spread 5792 109 76 0x900062a10e6b5019c105082b837,
    spread 5792 157 28 0x148214c82b24a82a10220d4882035a4b4942a03d,
    spread 5792 157 129 0x90300186182da74619202242058620933671d21,
    spread 5792 229 107 0x183470440dc732581452324004b6900119743da0188680a88042a0c0d3,
    spread 5792 433 179 0x1924d513830d20d99081824d940c61021220542cc892a7f000202c0408c400a022af0120ba20074e10c1380b689a51e003993a2147813,
    spread 5792 337 189 0xc01c6132ac717f81411e0d44a0921e8024b834406022a50404d460ee023d8140021040d4c87044c83130 ], [⟨10900,178,-253,-5361⟩,⟨4319,7583,159,1632⟩]⟩

private theorem cell086_rules : rulesOK 5792 cell086 := by decide +kernel
private theorem cell086_0 : piece 5792 cell086 0 724 := by decide +kernel
private theorem cell086_724 : piece 5792 cell086 724 724 := by decide +kernel
private theorem cell086_1448 : piece 5792 cell086 1448 724 := by decide +kernel
private theorem cell086_2172 : piece 5792 cell086 2172 724 := by decide +kernel
private theorem cell086_2896 : piece 5792 cell086 2896 724 := by decide +kernel
private theorem cell086_3620 : piece 5792 cell086 3620 724 := by decide +kernel
private theorem cell086_4344 : piece 5792 cell086 4344 724 := by decide +kernel
private theorem cell086_5068 : piece 5792 cell086 5068 724 := by decide +kernel
private theorem cell086_5792 : piece 5792 cell086 5792 724 := by decide +kernel
private theorem cell086_6516 : piece 5792 cell086 6516 724 := by decide +kernel
private theorem cell086_7240 : piece 5792 cell086 7240 724 := by decide +kernel
private theorem cell086_7964 : piece 5792 cell086 7964 724 := by decide +kernel
private theorem cell086_8688 : piece 5792 cell086 8688 724 := by decide +kernel
private theorem cell086_9412 : piece 5792 cell086 9412 724 := by decide +kernel
private theorem cell086_10136 : piece 5792 cell086 10136 724 := by decide +kernel
private theorem cell086_10860 : piece 5792 cell086 10860 725 := by decide +kernel

theorem cell086_ok : checked radius cell086 = true :=
  boxOK (R:=5792) (by decide +kernel) cell086_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell086_0 cell086_724) (joinPiece (m:=724) (n:=724) cell086_1448 cell086_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell086_2896 cell086_3620) (joinPiece (m:=724) (n:=724) cell086_4344 cell086_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell086_5792 cell086_6516) (joinPiece (m:=724) (n:=724) cell086_7240 cell086_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell086_8688 cell086_9412) (joinPiece (m:=724) (n:=725) cell086_10136 cell086_10860))))

#print axioms cell086_ok

end GBCrowdBits.Wide
