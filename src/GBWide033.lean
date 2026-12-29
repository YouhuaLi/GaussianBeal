import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell033 : Entry := ⟨17,8,1,
  [ spread 9912 37 6 0x53166149,
    spread 9912 37 31 0x244b2d424,
    spread 9912 61 11 0xac1ed80022410e4,
    spread 9912 61 50 0xde4090601f5a2c7,
    spread 9912 73 27 0x69202852a17501608e,
    spread 9912 73 46 0x1e0582511122663c022,
    spread 9912 97 22 0x4040c841834f10e1cc528169,
    spread 9912 97 75 0x11418b9b5e6924000a37404,
    spread 9912 109 33 0x402080be5912309a2866a090d49,
    spread 9912 109 76 0x31cc13cc900918b9094a0091426,
    spread 9912 157 28 0xa9d2c04194ec90010d2432102d48b09ca214242,
    spread 9912 157 129 0x98484110a0020eb4d1400884e277298d62a4066,
    spread 9912 181 19 0x14112900a04c00064221c10611002021fc610011805095,
    spread 9912 337 148 0x10a84259020531a830c471b31d148c14009048061d2380e17c09475902b454c900c1dcd60d0080e081104,
    spread 9912 181 162 0x2e82560101620b00026428c38e871200229c846bc240,
    spread 9912 229 107 0x44b238d2cf09c20a0809a214c1838761149028214108101a9c84a388d,
    spread 9912 13 5 0x1123 ], []⟩

private theorem cell033_rules : rulesOK 9912 cell033 := by decide +kernel
private theorem cell033_0 : piece 9912 cell033 0 619 := by decide +kernel
private theorem cell033_619 : piece 9912 cell033 619 620 := by decide +kernel
private theorem cell033_1239 : piece 9912 cell033 1239 619 := by decide +kernel
private theorem cell033_1858 : piece 9912 cell033 1858 620 := by decide +kernel
private theorem cell033_2478 : piece 9912 cell033 2478 619 := by decide +kernel
private theorem cell033_3097 : piece 9912 cell033 3097 620 := by decide +kernel
private theorem cell033_3717 : piece 9912 cell033 3717 619 := by decide +kernel
private theorem cell033_4336 : piece 9912 cell033 4336 620 := by decide +kernel
private theorem cell033_4956 : piece 9912 cell033 4956 619 := by decide +kernel
private theorem cell033_5575 : piece 9912 cell033 5575 620 := by decide +kernel
private theorem cell033_6195 : piece 9912 cell033 6195 619 := by decide +kernel
private theorem cell033_6814 : piece 9912 cell033 6814 620 := by decide +kernel
private theorem cell033_7434 : piece 9912 cell033 7434 619 := by decide +kernel
private theorem cell033_8053 : piece 9912 cell033 8053 620 := by decide +kernel
private theorem cell033_8673 : piece 9912 cell033 8673 619 := by decide +kernel
private theorem cell033_9292 : piece 9912 cell033 9292 620 := by decide +kernel
private theorem cell033_9912 : piece 9912 cell033 9912 619 := by decide +kernel
private theorem cell033_10531 : piece 9912 cell033 10531 620 := by decide +kernel
private theorem cell033_11151 : piece 9912 cell033 11151 619 := by decide +kernel
private theorem cell033_11770 : piece 9912 cell033 11770 620 := by decide +kernel
private theorem cell033_12390 : piece 9912 cell033 12390 619 := by decide +kernel
private theorem cell033_13009 : piece 9912 cell033 13009 620 := by decide +kernel
private theorem cell033_13629 : piece 9912 cell033 13629 619 := by decide +kernel
private theorem cell033_14248 : piece 9912 cell033 14248 620 := by decide +kernel
private theorem cell033_14868 : piece 9912 cell033 14868 619 := by decide +kernel
private theorem cell033_15487 : piece 9912 cell033 15487 620 := by decide +kernel
private theorem cell033_16107 : piece 9912 cell033 16107 619 := by decide +kernel
private theorem cell033_16726 : piece 9912 cell033 16726 620 := by decide +kernel
private theorem cell033_17346 : piece 9912 cell033 17346 619 := by decide +kernel
private theorem cell033_17965 : piece 9912 cell033 17965 620 := by decide +kernel
private theorem cell033_18585 : piece 9912 cell033 18585 620 := by decide +kernel
private theorem cell033_19205 : piece 9912 cell033 19205 620 := by decide +kernel

theorem cell033_ok : checked radius cell033 = true :=
  boxOK (R:=9912) (by decide +kernel) cell033_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell033_0 cell033_619) (joinPiece (m:=619) (n:=620) cell033_1239 cell033_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell033_2478 cell033_3097) (joinPiece (m:=619) (n:=620) cell033_3717 cell033_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell033_4956 cell033_5575) (joinPiece (m:=619) (n:=620) cell033_6195 cell033_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell033_7434 cell033_8053) (joinPiece (m:=619) (n:=620) cell033_8673 cell033_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell033_9912 cell033_10531) (joinPiece (m:=619) (n:=620) cell033_11151 cell033_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell033_12390 cell033_13009) (joinPiece (m:=619) (n:=620) cell033_13629 cell033_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell033_14868 cell033_15487) (joinPiece (m:=619) (n:=620) cell033_16107 cell033_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell033_17346 cell033_17965) (joinPiece (m:=620) (n:=620) cell033_18585 cell033_19205)))))

#print axioms cell033_ok

def cell034 : Entry := ⟨17,8,2,
  [ spread 5792 37 6 0x42650a316,
    spread 5792 37 31 0x11148621a6,
    spread 5792 61 11 0x8400808a0220440,
    spread 5792 61 50 0x32df48be7c3b420,
    spread 5792 73 27 0x10500b87946024e8074,
    spread 5792 73 46 0x4884b2125e19c41089,
    spread 5792 97 22 0x182120dc5032170a352101781,
    spread 5792 97 75 0xa8900082f38c42308aae1452,
    spread 5792 109 33 0x740f790a40c00043050a3446cd2,
    spread 5792 109 76 0x1900407e1b41c37420354070009a,
    spread 5792 157 28 0x9001031af6445c710979b01290a242410342a09,
    spread 5792 157 129 0x95071081825601218cc506a00497dc0968149a2,
    spread 5792 421 29 0x915335f5c302049022ccc8290bc207e021863608c000723503100a123296ce4844481004c2982152611053101a480224a2520b088,
    spread 5792 13 8 0x1944,
    spread 5792 313 25 0xcda1b341c23080a81119c1982281e0980c0ca018803110a59f648082530ec489a4000f21c8c4d ], []⟩

private theorem cell034_rules : rulesOK 5792 cell034 := by decide +kernel
private theorem cell034_0 : piece 5792 cell034 0 724 := by decide +kernel
private theorem cell034_724 : piece 5792 cell034 724 724 := by decide +kernel
private theorem cell034_1448 : piece 5792 cell034 1448 724 := by decide +kernel
private theorem cell034_2172 : piece 5792 cell034 2172 724 := by decide +kernel
private theorem cell034_2896 : piece 5792 cell034 2896 724 := by decide +kernel
private theorem cell034_3620 : piece 5792 cell034 3620 724 := by decide +kernel
private theorem cell034_4344 : piece 5792 cell034 4344 724 := by decide +kernel
private theorem cell034_5068 : piece 5792 cell034 5068 724 := by decide +kernel
private theorem cell034_5792 : piece 5792 cell034 5792 724 := by decide +kernel
private theorem cell034_6516 : piece 5792 cell034 6516 724 := by decide +kernel
private theorem cell034_7240 : piece 5792 cell034 7240 724 := by decide +kernel
private theorem cell034_7964 : piece 5792 cell034 7964 724 := by decide +kernel
private theorem cell034_8688 : piece 5792 cell034 8688 724 := by decide +kernel
private theorem cell034_9412 : piece 5792 cell034 9412 724 := by decide +kernel
private theorem cell034_10136 : piece 5792 cell034 10136 724 := by decide +kernel
private theorem cell034_10860 : piece 5792 cell034 10860 725 := by decide +kernel

theorem cell034_ok : checked radius cell034 = true :=
  boxOK (R:=5792) (by decide +kernel) cell034_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell034_0 cell034_724) (joinPiece (m:=724) (n:=724) cell034_1448 cell034_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell034_2896 cell034_3620) (joinPiece (m:=724) (n:=724) cell034_4344 cell034_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell034_5792 cell034_6516) (joinPiece (m:=724) (n:=724) cell034_7240 cell034_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell034_8688 cell034_9412) (joinPiece (m:=724) (n:=725) cell034_10136 cell034_10860))))

#print axioms cell034_ok

def cell035 : Entry := ⟨17,8,3,
  [ spread 9912 37 6 0x150d318089,
    spread 9912 37 31 0xa1c0a023b,
    spread 9912 61 11 0x1134020209c1a009,
    spread 9912 61 50 0x30084000241b000,
    spread 9912 73 27 0xcda809a50c8400e03c,
    spread 9912 73 46 0x147811a48004962078b,
    spread 9912 97 22 0x15c893ea601044f900000e12a,
    spread 9912 97 75 0x6436c1c43420607044a254a2,
    spread 9912 109 33 0x1c44e16008028613724283e2487,
    spread 9912 109 76 0x4054083a07202c61920e62d5514,
    spread 9912 157 28 0x648d4009008ca0c70851bd4d98013400a28846f,
    spread 9912 157 129 0x7810630012110ac0112a0e925fd41da02125d8,
    spread 9912 241 64 0x12fa08a0b8208490908bea1004108082009568800430115094883d48e283,
    spread 9912 373 269 0x3883e064a4402e4110a268a84c40e8b48005a1ef220043096a1e85006819adc1435825c759ec0c450002455a0000,
    spread 9912 277 60 0xa884070018a0ffcc81fe6200295701920082472003a1468c92037803115d32040da00,
    spread 9912 181 19 0x18343142114800054120031e5a0ae0e574d04014a01444 ], []⟩

private theorem cell035_rules : rulesOK 9912 cell035 := by decide +kernel
private theorem cell035_0 : piece 9912 cell035 0 619 := by decide +kernel
private theorem cell035_619 : piece 9912 cell035 619 620 := by decide +kernel
private theorem cell035_1239 : piece 9912 cell035 1239 619 := by decide +kernel
private theorem cell035_1858 : piece 9912 cell035 1858 620 := by decide +kernel
private theorem cell035_2478 : piece 9912 cell035 2478 619 := by decide +kernel
private theorem cell035_3097 : piece 9912 cell035 3097 620 := by decide +kernel
private theorem cell035_3717 : piece 9912 cell035 3717 619 := by decide +kernel
private theorem cell035_4336 : piece 9912 cell035 4336 620 := by decide +kernel
private theorem cell035_4956 : piece 9912 cell035 4956 619 := by decide +kernel
private theorem cell035_5575 : piece 9912 cell035 5575 620 := by decide +kernel
private theorem cell035_6195 : piece 9912 cell035 6195 619 := by decide +kernel
private theorem cell035_6814 : piece 9912 cell035 6814 620 := by decide +kernel
private theorem cell035_7434 : piece 9912 cell035 7434 619 := by decide +kernel
private theorem cell035_8053 : piece 9912 cell035 8053 620 := by decide +kernel
private theorem cell035_8673 : piece 9912 cell035 8673 619 := by decide +kernel
private theorem cell035_9292 : piece 9912 cell035 9292 620 := by decide +kernel
private theorem cell035_9912 : piece 9912 cell035 9912 619 := by decide +kernel
private theorem cell035_10531 : piece 9912 cell035 10531 620 := by decide +kernel
private theorem cell035_11151 : piece 9912 cell035 11151 619 := by decide +kernel
private theorem cell035_11770 : piece 9912 cell035 11770 620 := by decide +kernel
private theorem cell035_12390 : piece 9912 cell035 12390 619 := by decide +kernel
private theorem cell035_13009 : piece 9912 cell035 13009 620 := by decide +kernel
private theorem cell035_13629 : piece 9912 cell035 13629 619 := by decide +kernel
private theorem cell035_14248 : piece 9912 cell035 14248 620 := by decide +kernel
private theorem cell035_14868 : piece 9912 cell035 14868 619 := by decide +kernel
private theorem cell035_15487 : piece 9912 cell035 15487 620 := by decide +kernel
private theorem cell035_16107 : piece 9912 cell035 16107 619 := by decide +kernel
private theorem cell035_16726 : piece 9912 cell035 16726 620 := by decide +kernel
private theorem cell035_17346 : piece 9912 cell035 17346 619 := by decide +kernel
private theorem cell035_17965 : piece 9912 cell035 17965 620 := by decide +kernel
private theorem cell035_18585 : piece 9912 cell035 18585 620 := by decide +kernel
private theorem cell035_19205 : piece 9912 cell035 19205 620 := by decide +kernel

theorem cell035_ok : checked radius cell035 = true :=
  boxOK (R:=9912) (by decide +kernel) cell035_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell035_0 cell035_619) (joinPiece (m:=619) (n:=620) cell035_1239 cell035_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell035_2478 cell035_3097) (joinPiece (m:=619) (n:=620) cell035_3717 cell035_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell035_4956 cell035_5575) (joinPiece (m:=619) (n:=620) cell035_6195 cell035_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell035_7434 cell035_8053) (joinPiece (m:=619) (n:=620) cell035_8673 cell035_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell035_9912 cell035_10531) (joinPiece (m:=619) (n:=620) cell035_11151 cell035_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell035_12390 cell035_13009) (joinPiece (m:=619) (n:=620) cell035_13629 cell035_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell035_14868 cell035_15487) (joinPiece (m:=619) (n:=620) cell035_16107 cell035_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell035_17346 cell035_17965) (joinPiece (m:=620) (n:=620) cell035_18585 cell035_19205)))))

#print axioms cell035_ok

end GBCrowdBits.Wide
