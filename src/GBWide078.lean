import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell078 : Entry := ⟨29,3,1,
  [ spread 5792 37 6 0x1002d5126a,
    spread 5792 37 31 0x11148621a6,
    spread 5792 61 11 0x10b70f9f44bed30,
    spread 5792 61 50 0x11b5638209c5a0ad,
    spread 5792 73 27 0x4a6678850145f00023,
    spread 5792 73 46 0x704a464f4408a31409,
    spread 5792 97 22 0x12542810e41227113e04864c4,
    spread 5792 97 75 0x7a0212b143a13028ec12107,
    spread 5792 109 33 0x250613314379b200460903d3a00,
    spread 5792 109 76 0x4208810b40869280dd12dee0a28,
    spread 5792 157 28 0x100402288a0a129f8c6a025c4118a087ca9a1216,
    spread 5792 157 129 0x1081128f5100cd0f2c4030120731663a0440d268,
    spread 5792 241 64 0x960100a1011000546600c0141004200424891250c1095809f160ca200a44,
    spread 5792 373 104 0x138040d06021a9026c115100102f93e310851210a000a48be32e800511364895423400819a88b802af945605a2455e,
    spread 5792 457 109 0x10e558e2b065402040990351c861592201795e4038e92289e4d0d0249406ac46e0020a228c61c6185110222c2c42005588d20304c44118008da,
    spread 5792 373 269 0x2099d19d0ec1e08a05200c0604230c4996545a9c2a11c190c4701d83019e9502464aca88202ca898005082b098014 ], [⟨8495,9893,1221,960⟩]⟩

private theorem cell078_rules : rulesOK 5792 cell078 := by decide +kernel
private theorem cell078_0 : piece 5792 cell078 0 724 := by decide +kernel
private theorem cell078_724 : piece 5792 cell078 724 724 := by decide +kernel
private theorem cell078_1448 : piece 5792 cell078 1448 724 := by decide +kernel
private theorem cell078_2172 : piece 5792 cell078 2172 724 := by decide +kernel
private theorem cell078_2896 : piece 5792 cell078 2896 724 := by decide +kernel
private theorem cell078_3620 : piece 5792 cell078 3620 724 := by decide +kernel
private theorem cell078_4344 : piece 5792 cell078 4344 724 := by decide +kernel
private theorem cell078_5068 : piece 5792 cell078 5068 724 := by decide +kernel
private theorem cell078_5792 : piece 5792 cell078 5792 724 := by decide +kernel
private theorem cell078_6516 : piece 5792 cell078 6516 724 := by decide +kernel
private theorem cell078_7240 : piece 5792 cell078 7240 724 := by decide +kernel
private theorem cell078_7964 : piece 5792 cell078 7964 724 := by decide +kernel
private theorem cell078_8688 : piece 5792 cell078 8688 724 := by decide +kernel
private theorem cell078_9412 : piece 5792 cell078 9412 724 := by decide +kernel
private theorem cell078_10136 : piece 5792 cell078 10136 724 := by decide +kernel
private theorem cell078_10860 : piece 5792 cell078 10860 725 := by decide +kernel

theorem cell078_ok : checked radius cell078 = true :=
  boxOK (R:=5792) (by decide +kernel) cell078_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell078_0 cell078_724) (joinPiece (m:=724) (n:=724) cell078_1448 cell078_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell078_2896 cell078_3620) (joinPiece (m:=724) (n:=724) cell078_4344 cell078_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell078_5792 cell078_6516) (joinPiece (m:=724) (n:=724) cell078_7240 cell078_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell078_8688 cell078_9412) (joinPiece (m:=724) (n:=725) cell078_10136 cell078_10860))))

#print axioms cell078_ok

def cell079 : Entry := ⟨29,3,2,
  [ spread 9912 37 6 0x244b2d424,
    spread 9912 37 31 0x15922ad002,
    spread 9912 61 11 0x1235e6eabb821d28,
    spread 9912 61 50 0x22c940347801000,
    spread 9912 73 27 0x1a55a0715008bce400,
    spread 9912 73 46 0x1815450088c5e609039,
    spread 9912 97 22 0x10034743009e1a61500ce084d,
    spread 9912 97 75 0x840e5811d050c48b22a5484c,
    spread 9912 109 33 0x1900407e1b41c37420354070009a,
    spread 9912 109 76 0x2a888486600802970209313c7c7,
    spread 9912 157 28 0x20c043804001b40b40e00638f25bc95a15b0c21,
    spread 9912 157 129 0x24200caee046807c37a714609e0c88898204208,
    spread 9912 181 162 0x1c03c042880d0b8513143258208100918841a000310a91,
    spread 9912 409 266 0x56a01cc1b43054c031245419a60d45027e46a8319265820dd478220083e407028960fc1208004303880340c132814600ac6a10,
    spread 9912 193 81 0x1c85a6d2c704184000aa130097d19a10e518021b01e161008,
    spread 9912 337 148 0x19062002c01848413b42a287dabf31182254a010290232004210018306642a8a03752dd8008e50d86a07a,
    spread 9912 13 5 0x1123 ], []⟩

private theorem cell079_rules : rulesOK 9912 cell079 := by decide +kernel
private theorem cell079_0 : piece 9912 cell079 0 619 := by decide +kernel
private theorem cell079_619 : piece 9912 cell079 619 620 := by decide +kernel
private theorem cell079_1239 : piece 9912 cell079 1239 619 := by decide +kernel
private theorem cell079_1858 : piece 9912 cell079 1858 620 := by decide +kernel
private theorem cell079_2478 : piece 9912 cell079 2478 619 := by decide +kernel
private theorem cell079_3097 : piece 9912 cell079 3097 620 := by decide +kernel
private theorem cell079_3717 : piece 9912 cell079 3717 619 := by decide +kernel
private theorem cell079_4336 : piece 9912 cell079 4336 620 := by decide +kernel
private theorem cell079_4956 : piece 9912 cell079 4956 619 := by decide +kernel
private theorem cell079_5575 : piece 9912 cell079 5575 620 := by decide +kernel
private theorem cell079_6195 : piece 9912 cell079 6195 619 := by decide +kernel
private theorem cell079_6814 : piece 9912 cell079 6814 620 := by decide +kernel
private theorem cell079_7434 : piece 9912 cell079 7434 619 := by decide +kernel
private theorem cell079_8053 : piece 9912 cell079 8053 620 := by decide +kernel
private theorem cell079_8673 : piece 9912 cell079 8673 619 := by decide +kernel
private theorem cell079_9292 : piece 9912 cell079 9292 620 := by decide +kernel
private theorem cell079_9912 : piece 9912 cell079 9912 619 := by decide +kernel
private theorem cell079_10531 : piece 9912 cell079 10531 620 := by decide +kernel
private theorem cell079_11151 : piece 9912 cell079 11151 619 := by decide +kernel
private theorem cell079_11770 : piece 9912 cell079 11770 620 := by decide +kernel
private theorem cell079_12390 : piece 9912 cell079 12390 619 := by decide +kernel
private theorem cell079_13009 : piece 9912 cell079 13009 620 := by decide +kernel
private theorem cell079_13629 : piece 9912 cell079 13629 619 := by decide +kernel
private theorem cell079_14248 : piece 9912 cell079 14248 620 := by decide +kernel
private theorem cell079_14868 : piece 9912 cell079 14868 619 := by decide +kernel
private theorem cell079_15487 : piece 9912 cell079 15487 620 := by decide +kernel
private theorem cell079_16107 : piece 9912 cell079 16107 619 := by decide +kernel
private theorem cell079_16726 : piece 9912 cell079 16726 620 := by decide +kernel
private theorem cell079_17346 : piece 9912 cell079 17346 619 := by decide +kernel
private theorem cell079_17965 : piece 9912 cell079 17965 620 := by decide +kernel
private theorem cell079_18585 : piece 9912 cell079 18585 620 := by decide +kernel
private theorem cell079_19205 : piece 9912 cell079 19205 620 := by decide +kernel

theorem cell079_ok : checked radius cell079 = true :=
  boxOK (R:=9912) (by decide +kernel) cell079_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell079_0 cell079_619) (joinPiece (m:=619) (n:=620) cell079_1239 cell079_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell079_2478 cell079_3097) (joinPiece (m:=619) (n:=620) cell079_3717 cell079_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell079_4956 cell079_5575) (joinPiece (m:=619) (n:=620) cell079_6195 cell079_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell079_7434 cell079_8053) (joinPiece (m:=619) (n:=620) cell079_8673 cell079_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell079_9912 cell079_10531) (joinPiece (m:=619) (n:=620) cell079_11151 cell079_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell079_12390 cell079_13009) (joinPiece (m:=619) (n:=620) cell079_13629 cell079_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell079_14868 cell079_15487) (joinPiece (m:=619) (n:=620) cell079_16107 cell079_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell079_17346 cell079_17965) (joinPiece (m:=620) (n:=620) cell079_18585 cell079_19205)))))

#print axioms cell079_ok

def cell080 : Entry := ⟨31,1,1,
  [ spread 5792 37 6 0x52b1b54,
    spread 5792 37 31 0x1a31429908,
    spread 5792 61 11 0x6ac956ff7961f86,
    spread 5792 61 50 0x1712867cba5bff1a,
    spread 5792 73 27 0x3131cd2224049e210c,
    spread 5792 73 46 0xc088d7a67022205904,
    spread 5792 97 22 0x83184ac267800185c7168114,
    spread 5792 97 75 0x25afc13a00705880020485ea,
    spread 5792 109 33 0x18131100874861211011ec39fc1,
    spread 5792 109 76 0xa02ba02a9616830c018103b3189,
    spread 5792 157 28 0x702d83d0d04b001870604b2107000882c39b781,
    spread 5792 157 129 0x15802c538a2651ca22082e8a21d2ac0a85a0101,
    spread 5792 349 136 0x112220100172a38192387ad173104d860f0b24e80903c804d78308209e041886319c300843630c0c4051548,
    spread 5792 181 19 0x16c1469c4c2c3444146801c084041301e4481ce058a138,
    spread 5792 313 288 0x16c7034205e22142a282d646043580cad3014148934e23c023055040e40316b038204e2025211a,
    spread 5792 349 213 0xa80063002244500040e0e0300925d31585e848519943625504a1e44014620cc70760362688d468238540b72,
    spread 5792 181 162 0x11c00ca966388436284bc8a101701c0b0366014b044102 ], [⟨5792,5784,-4,-4⟩,⟨5800,5792,4,-4⟩]⟩

private theorem cell080_rules : rulesOK 5792 cell080 := by decide +kernel
private theorem cell080_0 : piece 5792 cell080 0 724 := by decide +kernel
private theorem cell080_724 : piece 5792 cell080 724 724 := by decide +kernel
private theorem cell080_1448 : piece 5792 cell080 1448 724 := by decide +kernel
private theorem cell080_2172 : piece 5792 cell080 2172 724 := by decide +kernel
private theorem cell080_2896 : piece 5792 cell080 2896 724 := by decide +kernel
private theorem cell080_3620 : piece 5792 cell080 3620 724 := by decide +kernel
private theorem cell080_4344 : piece 5792 cell080 4344 724 := by decide +kernel
private theorem cell080_5068 : piece 5792 cell080 5068 724 := by decide +kernel
private theorem cell080_5792 : piece 5792 cell080 5792 724 := by decide +kernel
private theorem cell080_6516 : piece 5792 cell080 6516 724 := by decide +kernel
private theorem cell080_7240 : piece 5792 cell080 7240 724 := by decide +kernel
private theorem cell080_7964 : piece 5792 cell080 7964 724 := by decide +kernel
private theorem cell080_8688 : piece 5792 cell080 8688 724 := by decide +kernel
private theorem cell080_9412 : piece 5792 cell080 9412 724 := by decide +kernel
private theorem cell080_10136 : piece 5792 cell080 10136 724 := by decide +kernel
private theorem cell080_10860 : piece 5792 cell080 10860 725 := by decide +kernel

theorem cell080_ok : checked radius cell080 = true :=
  boxOK (R:=5792) (by decide +kernel) cell080_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell080_0 cell080_724) (joinPiece (m:=724) (n:=724) cell080_1448 cell080_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell080_2896 cell080_3620) (joinPiece (m:=724) (n:=724) cell080_4344 cell080_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell080_5792 cell080_6516) (joinPiece (m:=724) (n:=724) cell080_7240 cell080_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell080_8688 cell080_9412) (joinPiece (m:=724) (n:=725) cell080_10136 cell080_10860))))

#print axioms cell080_ok

end GBCrowdBits.Wide
