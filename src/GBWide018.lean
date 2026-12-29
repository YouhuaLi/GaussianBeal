import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell018 : Entry := ⟨17,5,5,
  [ spread 5792 37 6 0x90ad34890,
    spread 5792 37 31 0x95881b700,
    spread 5792 61 11 0x109813014c04008d,
    spread 5792 61 50 0x360f010084931,
    spread 5792 73 27 0x22dec2a78c50482100,
    spread 5792 73 46 0xcda809a50c8400e03c,
    spread 5792 97 22 0x1ca242028579049835d030281,
    spread 5792 97 75 0x2c24c14480dc11dc2158c481,
    spread 5792 109 33 0x13b5c1c230d44910022732480c20,
    spread 5792 109 76 0x16400380ab010bb0e0b61f808026,
    spread 5792 157 28 0x1d2ba643180ca741c081c10101206eb5600a0320,
    spread 5792 157 129 0x13089c44a80812411f517088e11448211a43c684,
    spread 5792 433 179 0x1c5a212d1a020a03515f9a12b8641e300108069018366105a27c4c8910b023d02007009050a63802ea860891c40823ae0a04051872216,
    spread 5792 241 64 0x1a200140230588922003008800802d0228160890e8002001804069058532,
    spread 5792 349 136 0x112140ea58a1ab2230612561ed4e28c14c2110912013212404829004190eea2228c1000b5a82c8055ee4a0a ], []⟩

private theorem cell018_rules : rulesOK 5792 cell018 := by decide +kernel
private theorem cell018_0 : piece 5792 cell018 0 724 := by decide +kernel
private theorem cell018_724 : piece 5792 cell018 724 724 := by decide +kernel
private theorem cell018_1448 : piece 5792 cell018 1448 724 := by decide +kernel
private theorem cell018_2172 : piece 5792 cell018 2172 724 := by decide +kernel
private theorem cell018_2896 : piece 5792 cell018 2896 724 := by decide +kernel
private theorem cell018_3620 : piece 5792 cell018 3620 724 := by decide +kernel
private theorem cell018_4344 : piece 5792 cell018 4344 724 := by decide +kernel
private theorem cell018_5068 : piece 5792 cell018 5068 724 := by decide +kernel
private theorem cell018_5792 : piece 5792 cell018 5792 724 := by decide +kernel
private theorem cell018_6516 : piece 5792 cell018 6516 724 := by decide +kernel
private theorem cell018_7240 : piece 5792 cell018 7240 724 := by decide +kernel
private theorem cell018_7964 : piece 5792 cell018 7964 724 := by decide +kernel
private theorem cell018_8688 : piece 5792 cell018 8688 724 := by decide +kernel
private theorem cell018_9412 : piece 5792 cell018 9412 724 := by decide +kernel
private theorem cell018_10136 : piece 5792 cell018 10136 724 := by decide +kernel
private theorem cell018_10860 : piece 5792 cell018 10860 725 := by decide +kernel

theorem cell018_ok : checked radius cell018 = true :=
  boxOK (R:=5792) (by decide +kernel) cell018_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell018_0 cell018_724) (joinPiece (m:=724) (n:=724) cell018_1448 cell018_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell018_2896 cell018_3620) (joinPiece (m:=724) (n:=724) cell018_4344 cell018_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell018_5792 cell018_6516) (joinPiece (m:=724) (n:=724) cell018_7240 cell018_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell018_8688 cell018_9412) (joinPiece (m:=724) (n:=725) cell018_10136 cell018_10860))))

#print axioms cell018_ok

def cell019 : Entry := ⟨17,6,0,
  [ spread 5792 37 6 0xf20017065,
    spread 5792 37 31 0xf20017065,
    spread 5792 61 11 0x88116154040984,
    spread 5792 61 50 0x88116154040984,
    spread 5792 73 27 0x2104828c7950ded10,
    spread 5792 73 46 0x2104828c7950ded10,
    spread 5792 97 22 0x25460110694ace3998160148,
    spread 5792 97 75 0x25460110694ace3998160148,
    spread 5792 109 33 0x247610086c3848966017488a612,
    spread 5792 109 76 0x247610086c3848966017488a612,
    spread 5792 157 28 0x12c01f1cca01686c65e8434343904301601a80,
    spread 5792 157 129 0x12c01f1cca01686c65e8434343904301601a80,
    spread 5792 181 19 0xd0940010886400a91965e7001040c8282222a805a4811,
    spread 5792 337 148 0x1c1a38e204082284c07c004809544310005603f24a275800cecbe48b8599c1a0198aa48800c02a7211601,
    spread 5792 181 162 0xd0940010886400a91965e7001040c8282222a805a4811 ], []⟩

private theorem cell019_rules : rulesOK 5792 cell019 := by decide +kernel
private theorem cell019_0 : piece 5792 cell019 0 724 := by decide +kernel
private theorem cell019_724 : piece 5792 cell019 724 724 := by decide +kernel
private theorem cell019_1448 : piece 5792 cell019 1448 724 := by decide +kernel
private theorem cell019_2172 : piece 5792 cell019 2172 724 := by decide +kernel
private theorem cell019_2896 : piece 5792 cell019 2896 724 := by decide +kernel
private theorem cell019_3620 : piece 5792 cell019 3620 724 := by decide +kernel
private theorem cell019_4344 : piece 5792 cell019 4344 724 := by decide +kernel
private theorem cell019_5068 : piece 5792 cell019 5068 724 := by decide +kernel
private theorem cell019_5792 : piece 5792 cell019 5792 724 := by decide +kernel
private theorem cell019_6516 : piece 5792 cell019 6516 724 := by decide +kernel
private theorem cell019_7240 : piece 5792 cell019 7240 724 := by decide +kernel
private theorem cell019_7964 : piece 5792 cell019 7964 724 := by decide +kernel
private theorem cell019_8688 : piece 5792 cell019 8688 724 := by decide +kernel
private theorem cell019_9412 : piece 5792 cell019 9412 724 := by decide +kernel
private theorem cell019_10136 : piece 5792 cell019 10136 724 := by decide +kernel
private theorem cell019_10860 : piece 5792 cell019 10860 725 := by decide +kernel

theorem cell019_ok : checked radius cell019 = true :=
  boxOK (R:=5792) (by decide +kernel) cell019_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell019_0 cell019_724) (joinPiece (m:=724) (n:=724) cell019_1448 cell019_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell019_2896 cell019_3620) (joinPiece (m:=724) (n:=724) cell019_4344 cell019_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell019_5792 cell019_6516) (joinPiece (m:=724) (n:=724) cell019_7240 cell019_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell019_8688 cell019_9412) (joinPiece (m:=724) (n:=725) cell019_10136 cell019_10860))))

#print axioms cell019_ok

def cell020 : Entry := ⟨17,6,1,
  [ spread 9912 37 6 0x95881b700,
    spread 9912 37 31 0x10ac804d43,
    spread 9912 61 11 0x600840ca2121602,
    spread 9912 61 50 0x403609400184232,
    spread 9912 73 27 0x8cb4c090011c6b4988,
    spread 9912 73 46 0x84c0e596056644b01,
    spread 9912 97 22 0x10b3a80a26394804c21cb1009,
    spread 9912 97 75 0x50a05d248a0444a74611768,
    spread 9912 109 33 0x380ce61914aa261029e93060a00,
    spread 9912 109 76 0x18131100874861211011ec39fc1,
    spread 9912 157 28 0xf2039fc90284288248c2911a0e4e700e0405030,
    spread 9912 157 129 0x858f09621048a21c443a2be20920405488e4432,
    spread 9912 181 19 0x950f1210871041019002a5508f018b412800150941401,
    spread 9912 397 63 0x10a451210443201a00009a64dc6c82c8201c0972204daa82b0bf4b34a7124c234c0119653b0002038aa6200d0c4930017882,
    spread 9912 457 109 0x1a90e089b0b131105eb20904c822282000e6d5168c7a190aaa2a6915b14358a0543a5400a8990d6022070cc0005840079048040962522a1204a,
    spread 9912 181 162 0x2405ea0fc208460121d90408864524c089d6dc15cac8a ], []⟩

private theorem cell020_rules : rulesOK 9912 cell020 := by decide +kernel
private theorem cell020_0 : piece 9912 cell020 0 619 := by decide +kernel
private theorem cell020_619 : piece 9912 cell020 619 620 := by decide +kernel
private theorem cell020_1239 : piece 9912 cell020 1239 619 := by decide +kernel
private theorem cell020_1858 : piece 9912 cell020 1858 620 := by decide +kernel
private theorem cell020_2478 : piece 9912 cell020 2478 619 := by decide +kernel
private theorem cell020_3097 : piece 9912 cell020 3097 620 := by decide +kernel
private theorem cell020_3717 : piece 9912 cell020 3717 619 := by decide +kernel
private theorem cell020_4336 : piece 9912 cell020 4336 620 := by decide +kernel
private theorem cell020_4956 : piece 9912 cell020 4956 619 := by decide +kernel
private theorem cell020_5575 : piece 9912 cell020 5575 620 := by decide +kernel
private theorem cell020_6195 : piece 9912 cell020 6195 619 := by decide +kernel
private theorem cell020_6814 : piece 9912 cell020 6814 620 := by decide +kernel
private theorem cell020_7434 : piece 9912 cell020 7434 619 := by decide +kernel
private theorem cell020_8053 : piece 9912 cell020 8053 620 := by decide +kernel
private theorem cell020_8673 : piece 9912 cell020 8673 619 := by decide +kernel
private theorem cell020_9292 : piece 9912 cell020 9292 620 := by decide +kernel
private theorem cell020_9912 : piece 9912 cell020 9912 619 := by decide +kernel
private theorem cell020_10531 : piece 9912 cell020 10531 620 := by decide +kernel
private theorem cell020_11151 : piece 9912 cell020 11151 619 := by decide +kernel
private theorem cell020_11770 : piece 9912 cell020 11770 620 := by decide +kernel
private theorem cell020_12390 : piece 9912 cell020 12390 619 := by decide +kernel
private theorem cell020_13009 : piece 9912 cell020 13009 620 := by decide +kernel
private theorem cell020_13629 : piece 9912 cell020 13629 619 := by decide +kernel
private theorem cell020_14248 : piece 9912 cell020 14248 620 := by decide +kernel
private theorem cell020_14868 : piece 9912 cell020 14868 619 := by decide +kernel
private theorem cell020_15487 : piece 9912 cell020 15487 620 := by decide +kernel
private theorem cell020_16107 : piece 9912 cell020 16107 619 := by decide +kernel
private theorem cell020_16726 : piece 9912 cell020 16726 620 := by decide +kernel
private theorem cell020_17346 : piece 9912 cell020 17346 619 := by decide +kernel
private theorem cell020_17965 : piece 9912 cell020 17965 620 := by decide +kernel
private theorem cell020_18585 : piece 9912 cell020 18585 620 := by decide +kernel
private theorem cell020_19205 : piece 9912 cell020 19205 620 := by decide +kernel

theorem cell020_ok : checked radius cell020 = true :=
  boxOK (R:=9912) (by decide +kernel) cell020_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell020_0 cell020_619) (joinPiece (m:=619) (n:=620) cell020_1239 cell020_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell020_2478 cell020_3097) (joinPiece (m:=619) (n:=620) cell020_3717 cell020_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell020_4956 cell020_5575) (joinPiece (m:=619) (n:=620) cell020_6195 cell020_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell020_7434 cell020_8053) (joinPiece (m:=619) (n:=620) cell020_8673 cell020_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell020_9912 cell020_10531) (joinPiece (m:=619) (n:=620) cell020_11151 cell020_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell020_12390 cell020_13009) (joinPiece (m:=619) (n:=620) cell020_13629 cell020_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell020_14868 cell020_15487) (joinPiece (m:=619) (n:=620) cell020_16107 cell020_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell020_17346 cell020_17965) (joinPiece (m:=620) (n:=620) cell020_18585 cell020_19205)))))

#print axioms cell020_ok

end GBCrowdBits.Wide
