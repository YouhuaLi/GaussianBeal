import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell045 : Entry := ⟨19,4,0,
  [ spread 5792 37 6 0xab6352800,
    spread 5792 37 31 0xab6352800,
    spread 5792 61 11 0x187e1a7bfdaa4d58,
    spread 5792 61 50 0x187e1a7bfdaa4d58,
    spread 5792 73 27 0x1462269985b30b0802,
    spread 5792 73 46 0x1462269985b30b0802,
    spread 5792 97 22 0x30011220c72225ce8104db32,
    spread 5792 97 75 0x30011220c72225ce8104db32,
    spread 5792 109 33 0x18131100874861211011ec39fc1,
    spread 5792 109 76 0x18131100874861211011ec39fc1,
    spread 5792 157 28 0x12e39b324118681091012618b96d06186003025,
    spread 5792 157 129 0x12e39b324118681091012618b96d06186003025,
    spread 5792 277 60 0x42a18c041400680168e4324244dc2000b83063446c9a5488c075425a68782f7508101,
    spread 5792 313 288 0x14242108488d2a2008362886320e69a7cc241e190202aa01901e09b4ca0cf0465b80c85405ac0,
    spread 5792 349 136 0xa08600282ac00022c28180373500827adc320a0d8a92d2850b780bd088dcf0953810cc019c83a51c02400c,
    spread 5792 13 5 0x1628,
    spread 5792 313 25 0x14242108488d2a2008362886320e69a7cc241e190202aa01901e09b4ca0cf0465b80c85405ac0,
    spread 5792 13 8 0x1628 ], [⟨5664,5664,-32,-32⟩,⟨5664,5920,-32,32⟩]⟩

private theorem cell045_rules : rulesOK 5792 cell045 := by decide +kernel
private theorem cell045_0 : piece 5792 cell045 0 724 := by decide +kernel
private theorem cell045_724 : piece 5792 cell045 724 724 := by decide +kernel
private theorem cell045_1448 : piece 5792 cell045 1448 724 := by decide +kernel
private theorem cell045_2172 : piece 5792 cell045 2172 724 := by decide +kernel
private theorem cell045_2896 : piece 5792 cell045 2896 724 := by decide +kernel
private theorem cell045_3620 : piece 5792 cell045 3620 724 := by decide +kernel
private theorem cell045_4344 : piece 5792 cell045 4344 724 := by decide +kernel
private theorem cell045_5068 : piece 5792 cell045 5068 724 := by decide +kernel
private theorem cell045_5792 : piece 5792 cell045 5792 724 := by decide +kernel
private theorem cell045_6516 : piece 5792 cell045 6516 724 := by decide +kernel
private theorem cell045_7240 : piece 5792 cell045 7240 724 := by decide +kernel
private theorem cell045_7964 : piece 5792 cell045 7964 724 := by decide +kernel
private theorem cell045_8688 : piece 5792 cell045 8688 724 := by decide +kernel
private theorem cell045_9412 : piece 5792 cell045 9412 724 := by decide +kernel
private theorem cell045_10136 : piece 5792 cell045 10136 724 := by decide +kernel
private theorem cell045_10860 : piece 5792 cell045 10860 725 := by decide +kernel

theorem cell045_ok : checked radius cell045 = true :=
  boxOK (R:=5792) (by decide +kernel) cell045_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell045_0 cell045_724) (joinPiece (m:=724) (n:=724) cell045_1448 cell045_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell045_2896 cell045_3620) (joinPiece (m:=724) (n:=724) cell045_4344 cell045_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell045_5792 cell045_6516) (joinPiece (m:=724) (n:=724) cell045_7240 cell045_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell045_8688 cell045_9412) (joinPiece (m:=724) (n:=725) cell045_10136 cell045_10860))))

#print axioms cell045_ok

def cell046 : Entry := ⟨19,4,1,
  [ spread 9912 37 6 0x150d318089,
    spread 9912 37 31 0x6d5c14012,
    spread 9912 61 11 0x9c20910006de0d4,
    spread 9912 61 50 0x1e589e655e301b4a,
    spread 9912 73 27 0x464b58e200240cb4c4,
    spread 9912 73 46 0x1100f1991222290681e,
    spread 9912 97 22 0xc84a9513448c282e2069c084,
    spread 9912 97 75 0xa2c430a9a80849608c5d0261,
    spread 9912 109 33 0x16143235c3266200ab0381411182,
    spread 9912 109 76 0x1320232762891f0a900864e00a42,
    spread 9912 157 28 0x10c36a16a4f693c71801c0b40b6000807080c11,
    spread 9912 157 129 0xb598dd3890164dd88c2000047280e94038446,
    spread 9912 181 19 0x108600080118823408400081021a000900448000010302,
    spread 9912 421 29 0x248a103c00407410890200e402a1124300808527b82041158889129890cb50982f16929210210e0a9002483004b47862a000c2041,
    spread 9912 241 64 0x88241a0c7912242c2200090098069a008824120aa0402c11c84408c0014,
    spread 9912 337 148 0x1540b2887719824889c72be1f38098114a02a6420144684c23033c3cd41a2002401238f4450200814080c,
    spread 9912 193 112 0x488405e900b201808c920698980170aa541ce1820ba7e190 ], []⟩

private theorem cell046_rules : rulesOK 9912 cell046 := by decide +kernel
private theorem cell046_0 : piece 9912 cell046 0 619 := by decide +kernel
private theorem cell046_619 : piece 9912 cell046 619 620 := by decide +kernel
private theorem cell046_1239 : piece 9912 cell046 1239 619 := by decide +kernel
private theorem cell046_1858 : piece 9912 cell046 1858 620 := by decide +kernel
private theorem cell046_2478 : piece 9912 cell046 2478 619 := by decide +kernel
private theorem cell046_3097 : piece 9912 cell046 3097 620 := by decide +kernel
private theorem cell046_3717 : piece 9912 cell046 3717 619 := by decide +kernel
private theorem cell046_4336 : piece 9912 cell046 4336 620 := by decide +kernel
private theorem cell046_4956 : piece 9912 cell046 4956 619 := by decide +kernel
private theorem cell046_5575 : piece 9912 cell046 5575 620 := by decide +kernel
private theorem cell046_6195 : piece 9912 cell046 6195 619 := by decide +kernel
private theorem cell046_6814 : piece 9912 cell046 6814 620 := by decide +kernel
private theorem cell046_7434 : piece 9912 cell046 7434 619 := by decide +kernel
private theorem cell046_8053 : piece 9912 cell046 8053 620 := by decide +kernel
private theorem cell046_8673 : piece 9912 cell046 8673 619 := by decide +kernel
private theorem cell046_9292 : piece 9912 cell046 9292 620 := by decide +kernel
private theorem cell046_9912 : piece 9912 cell046 9912 619 := by decide +kernel
private theorem cell046_10531 : piece 9912 cell046 10531 620 := by decide +kernel
private theorem cell046_11151 : piece 9912 cell046 11151 619 := by decide +kernel
private theorem cell046_11770 : piece 9912 cell046 11770 620 := by decide +kernel
private theorem cell046_12390 : piece 9912 cell046 12390 619 := by decide +kernel
private theorem cell046_13009 : piece 9912 cell046 13009 620 := by decide +kernel
private theorem cell046_13629 : piece 9912 cell046 13629 619 := by decide +kernel
private theorem cell046_14248 : piece 9912 cell046 14248 620 := by decide +kernel
private theorem cell046_14868 : piece 9912 cell046 14868 619 := by decide +kernel
private theorem cell046_15487 : piece 9912 cell046 15487 620 := by decide +kernel
private theorem cell046_16107 : piece 9912 cell046 16107 619 := by decide +kernel
private theorem cell046_16726 : piece 9912 cell046 16726 620 := by decide +kernel
private theorem cell046_17346 : piece 9912 cell046 17346 619 := by decide +kernel
private theorem cell046_17965 : piece 9912 cell046 17965 620 := by decide +kernel
private theorem cell046_18585 : piece 9912 cell046 18585 620 := by decide +kernel
private theorem cell046_19205 : piece 9912 cell046 19205 620 := by decide +kernel

theorem cell046_ok : checked radius cell046 = true :=
  boxOK (R:=9912) (by decide +kernel) cell046_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell046_0 cell046_619) (joinPiece (m:=619) (n:=620) cell046_1239 cell046_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell046_2478 cell046_3097) (joinPiece (m:=619) (n:=620) cell046_3717 cell046_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell046_4956 cell046_5575) (joinPiece (m:=619) (n:=620) cell046_6195 cell046_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell046_7434 cell046_8053) (joinPiece (m:=619) (n:=620) cell046_8673 cell046_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell046_9912 cell046_10531) (joinPiece (m:=619) (n:=620) cell046_11151 cell046_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell046_12390 cell046_13009) (joinPiece (m:=619) (n:=620) cell046_13629 cell046_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell046_14868 cell046_15487) (joinPiece (m:=619) (n:=620) cell046_16107 cell046_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell046_17346 cell046_17965) (joinPiece (m:=620) (n:=620) cell046_18585 cell046_19205)))))

#print axioms cell046_ok

def cell047 : Entry := ⟨19,4,2,
  [ spread 5792 37 6 0xc078c8c60,
    spread 5792 37 31 0x4a19a3281,
    spread 5792 61 11 0x88116154040984,
    spread 5792 61 50 0x1816188a047a4a4,
    spread 5792 73 27 0xc088d7a67022205904,
    spread 5792 73 46 0x1e0582511122663c022,
    spread 5792 97 22 0x18140517b1640a11124a8a914,
    spread 5792 97 75 0x1049b0c150690480ca766a028,
    spread 5792 109 33 0x104b00a5c867a9225540209489c,
    spread 5792 109 76 0x1182c1400bad88834541a036094a,
    spread 5792 157 28 0xa9c220180619430cba2005b114e4d7078608140,
    spread 5792 157 129 0x48828583140a090427cfe3b8853020060d88a44,
    spread 5792 241 64 0x1160108050948099108a9e5489316340c4051806082b01001803049a1ee00,
    spread 5792 181 19 0x567000183340f902a200901621b9800ef01804e0102d1,
    spread 5792 421 392 0x114658881680285000d9689892387c5a22012122d2200399001d084040670a8b0a91406123d8039d00c8010628fdc1942242320388 ], []⟩

private theorem cell047_rules : rulesOK 5792 cell047 := by decide +kernel
private theorem cell047_0 : piece 5792 cell047 0 724 := by decide +kernel
private theorem cell047_724 : piece 5792 cell047 724 724 := by decide +kernel
private theorem cell047_1448 : piece 5792 cell047 1448 724 := by decide +kernel
private theorem cell047_2172 : piece 5792 cell047 2172 724 := by decide +kernel
private theorem cell047_2896 : piece 5792 cell047 2896 724 := by decide +kernel
private theorem cell047_3620 : piece 5792 cell047 3620 724 := by decide +kernel
private theorem cell047_4344 : piece 5792 cell047 4344 724 := by decide +kernel
private theorem cell047_5068 : piece 5792 cell047 5068 724 := by decide +kernel
private theorem cell047_5792 : piece 5792 cell047 5792 724 := by decide +kernel
private theorem cell047_6516 : piece 5792 cell047 6516 724 := by decide +kernel
private theorem cell047_7240 : piece 5792 cell047 7240 724 := by decide +kernel
private theorem cell047_7964 : piece 5792 cell047 7964 724 := by decide +kernel
private theorem cell047_8688 : piece 5792 cell047 8688 724 := by decide +kernel
private theorem cell047_9412 : piece 5792 cell047 9412 724 := by decide +kernel
private theorem cell047_10136 : piece 5792 cell047 10136 724 := by decide +kernel
private theorem cell047_10860 : piece 5792 cell047 10860 725 := by decide +kernel

theorem cell047_ok : checked radius cell047 = true :=
  boxOK (R:=5792) (by decide +kernel) cell047_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell047_0 cell047_724) (joinPiece (m:=724) (n:=724) cell047_1448 cell047_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell047_2896 cell047_3620) (joinPiece (m:=724) (n:=724) cell047_4344 cell047_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell047_5792 cell047_6516) (joinPiece (m:=724) (n:=724) cell047_7240 cell047_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell047_8688 cell047_9412) (joinPiece (m:=724) (n:=725) cell047_10136 cell047_10860))))

#print axioms cell047_ok

end GBCrowdBits.Wide
