import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell003 : Entry := ⟨17,2,2,
  [ spread 5792 37 6 0x53166149,
    spread 5792 37 31 0xa1c0a023b,
    spread 5792 61 11 0xc64080601b00243,
    spread 5792 61 50 0x1134020209c1a009,
    spread 5792 73 27 0x13590a281201283a4a9,
    spread 5792 73 46 0x34899a81a69c0c841,
    spread 5792 97 22 0x12f31122901c0e84008818b27,
    spread 5792 97 75 0x3138fe4006aa883e21440011,
    spread 5792 109 33 0x4ac2415985164312269f4041009,
    spread 5792 109 76 0x111813a400195649731513084609,
    spread 5792 157 28 0x15000682deb0d04081c570b6040a8e0926a080a5,
    spread 5792 157 129 0x10027a0484d831a2023910453abb475110224601,
    spread 5792 241 64 0x88c289441a1c00434ad8e9000a92c2a04001c00001b83a422800000063a5,
    spread 5792 241 177 0x14039601b0c82dc08100ee668d01504121001000104149114021c20611601,
    spread 5792 337 148 0xc09025510389656a0344e020a911148984167c809480bd12280002eff080188a811d69ac22c48428024d ], [⟨5792,5792,0,0⟩]⟩

private theorem cell003_rules : rulesOK 5792 cell003 := by decide +kernel
private theorem cell003_0 : piece 5792 cell003 0 724 := by decide +kernel
private theorem cell003_724 : piece 5792 cell003 724 724 := by decide +kernel
private theorem cell003_1448 : piece 5792 cell003 1448 724 := by decide +kernel
private theorem cell003_2172 : piece 5792 cell003 2172 724 := by decide +kernel
private theorem cell003_2896 : piece 5792 cell003 2896 724 := by decide +kernel
private theorem cell003_3620 : piece 5792 cell003 3620 724 := by decide +kernel
private theorem cell003_4344 : piece 5792 cell003 4344 724 := by decide +kernel
private theorem cell003_5068 : piece 5792 cell003 5068 724 := by decide +kernel
private theorem cell003_5792 : piece 5792 cell003 5792 724 := by decide +kernel
private theorem cell003_6516 : piece 5792 cell003 6516 724 := by decide +kernel
private theorem cell003_7240 : piece 5792 cell003 7240 724 := by decide +kernel
private theorem cell003_7964 : piece 5792 cell003 7964 724 := by decide +kernel
private theorem cell003_8688 : piece 5792 cell003 8688 724 := by decide +kernel
private theorem cell003_9412 : piece 5792 cell003 9412 724 := by decide +kernel
private theorem cell003_10136 : piece 5792 cell003 10136 724 := by decide +kernel
private theorem cell003_10860 : piece 5792 cell003 10860 725 := by decide +kernel

theorem cell003_ok : checked radius cell003 = true :=
  boxOK (R:=5792) (by decide +kernel) cell003_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell003_0 cell003_724) (joinPiece (m:=724) (n:=724) cell003_1448 cell003_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell003_2896 cell003_3620) (joinPiece (m:=724) (n:=724) cell003_4344 cell003_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell003_5792 cell003_6516) (joinPiece (m:=724) (n:=724) cell003_7240 cell003_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell003_8688 cell003_9412) (joinPiece (m:=724) (n:=725) cell003_10136 cell003_10860))))

#print axioms cell003_ok

def cell004 : Entry := ⟨17,3,0,
  [ spread 9912 37 6 0x10a907a430,
    spread 9912 37 31 0x10a907a430,
    spread 9912 61 11 0x18d16be0182409ed,
    spread 9912 61 50 0x18d16be0182409ed,
    spread 9912 73 27 0x902007c8281952709d,
    spread 9912 73 46 0x902007c8281952709d,
    spread 9912 97 22 0xd8030c6b1a20428e56e842,
    spread 9912 97 75 0xd8030c6b1a20428e56e842,
    spread 9912 109 33 0x1003984a220205d08e599e078c04,
    spread 9912 109 76 0x1003984a220205d08e599e078c04,
    spread 9912 157 28 0x1d2842425e818192324006010964900d5abcc818,
    spread 9912 157 129 0x1d2842425e818192324006010964900d5abcc818,
    spread 9912 421 29 0xa7100143815a3013b34b440044190054c10063254c0ac020822332032a0c16064438e04cd211a4500130148150081288028018090,
    spread 9912 421 392 0xa7100143815a3013b34b440044190054c10063254c0ac020822332032a0c16064438e04cd211a4500130148150081288028018090,
    spread 9912 337 148 0x10ec0161004306021b371305490c15ce0b1c06b8a44502028502002278c531c0a21451a250495ea44b182,
    spread 9912 229 122 0xc681c000f902131386720832a2899292d22290b68801284120b0f6144,
    spread 9912 193 112 0x828844810822d0510916125381384d6940c327c639482485,
    spread 9912 13 8 0x51a ], [⟨9939,9912,9,0⟩]⟩

private theorem cell004_rules : rulesOK 9912 cell004 := by decide +kernel
private theorem cell004_0 : piece 9912 cell004 0 619 := by decide +kernel
private theorem cell004_619 : piece 9912 cell004 619 620 := by decide +kernel
private theorem cell004_1239 : piece 9912 cell004 1239 619 := by decide +kernel
private theorem cell004_1858 : piece 9912 cell004 1858 620 := by decide +kernel
private theorem cell004_2478 : piece 9912 cell004 2478 619 := by decide +kernel
private theorem cell004_3097 : piece 9912 cell004 3097 620 := by decide +kernel
private theorem cell004_3717 : piece 9912 cell004 3717 619 := by decide +kernel
private theorem cell004_4336 : piece 9912 cell004 4336 620 := by decide +kernel
private theorem cell004_4956 : piece 9912 cell004 4956 619 := by decide +kernel
private theorem cell004_5575 : piece 9912 cell004 5575 620 := by decide +kernel
private theorem cell004_6195 : piece 9912 cell004 6195 619 := by decide +kernel
private theorem cell004_6814 : piece 9912 cell004 6814 620 := by decide +kernel
private theorem cell004_7434 : piece 9912 cell004 7434 619 := by decide +kernel
private theorem cell004_8053 : piece 9912 cell004 8053 620 := by decide +kernel
private theorem cell004_8673 : piece 9912 cell004 8673 619 := by decide +kernel
private theorem cell004_9292 : piece 9912 cell004 9292 620 := by decide +kernel
private theorem cell004_9912 : piece 9912 cell004 9912 619 := by decide +kernel
private theorem cell004_10531 : piece 9912 cell004 10531 620 := by decide +kernel
private theorem cell004_11151 : piece 9912 cell004 11151 619 := by decide +kernel
private theorem cell004_11770 : piece 9912 cell004 11770 620 := by decide +kernel
private theorem cell004_12390 : piece 9912 cell004 12390 619 := by decide +kernel
private theorem cell004_13009 : piece 9912 cell004 13009 620 := by decide +kernel
private theorem cell004_13629 : piece 9912 cell004 13629 619 := by decide +kernel
private theorem cell004_14248 : piece 9912 cell004 14248 620 := by decide +kernel
private theorem cell004_14868 : piece 9912 cell004 14868 619 := by decide +kernel
private theorem cell004_15487 : piece 9912 cell004 15487 620 := by decide +kernel
private theorem cell004_16107 : piece 9912 cell004 16107 619 := by decide +kernel
private theorem cell004_16726 : piece 9912 cell004 16726 620 := by decide +kernel
private theorem cell004_17346 : piece 9912 cell004 17346 619 := by decide +kernel
private theorem cell004_17965 : piece 9912 cell004 17965 620 := by decide +kernel
private theorem cell004_18585 : piece 9912 cell004 18585 620 := by decide +kernel
private theorem cell004_19205 : piece 9912 cell004 19205 620 := by decide +kernel

theorem cell004_ok : checked radius cell004 = true :=
  boxOK (R:=9912) (by decide +kernel) cell004_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell004_0 cell004_619) (joinPiece (m:=619) (n:=620) cell004_1239 cell004_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell004_2478 cell004_3097) (joinPiece (m:=619) (n:=620) cell004_3717 cell004_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell004_4956 cell004_5575) (joinPiece (m:=619) (n:=620) cell004_6195 cell004_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell004_7434 cell004_8053) (joinPiece (m:=619) (n:=620) cell004_8673 cell004_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell004_9912 cell004_10531) (joinPiece (m:=619) (n:=620) cell004_11151 cell004_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell004_12390 cell004_13009) (joinPiece (m:=619) (n:=620) cell004_13629 cell004_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell004_14868 cell004_15487) (joinPiece (m:=619) (n:=620) cell004_16107 cell004_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell004_17346 cell004_17965) (joinPiece (m:=620) (n:=620) cell004_18585 cell004_19205)))))

#print axioms cell004_ok

def cell005 : Entry := ⟨17,3,1,
  [ spread 5792 37 6 0x52b1b54,
    spread 5792 37 31 0x309782542,
    spread 5792 61 11 0x10b70f9f44bed30,
    spread 5792 61 50 0x129087000a04108d,
    spread 5792 73 27 0x110003e8a0284799949,
    spread 5792 73 46 0x704a464f4408a31409,
    spread 5792 97 22 0xcd43618a62a503002248013e,
    spread 5792 97 75 0x186ecc01c109600ca9300380b,
    spread 5792 109 33 0x49948900acfb28c2032b28100c8,
    spread 5792 109 76 0xd560c90110bc74b058100218d84,
    spread 5792 157 28 0x131188c459102e58094b0c018308015c70045d3c,
    spread 5792 157 129 0x100304102081c31201ce8e45549105f0e251468e,
    spread 5792 181 19 0x1a22002010080244013413104060c0c16458e104052a49,
    spread 5792 313 25 0x208cad103828d0442471cca20c2084a012d72852083a9182969c149c40489105179002e590e282,
    spread 5792 373 104 0x47805820482a3ccb0c8062e1204ebd281b0248d04918a2104004010940a13d05201113584e9e2a942f0df991a020,
    spread 5792 181 162 0x76510158124a460021418004a0e990c8a8d38c4482cda ], []⟩

private theorem cell005_rules : rulesOK 5792 cell005 := by decide +kernel
private theorem cell005_0 : piece 5792 cell005 0 724 := by decide +kernel
private theorem cell005_724 : piece 5792 cell005 724 724 := by decide +kernel
private theorem cell005_1448 : piece 5792 cell005 1448 724 := by decide +kernel
private theorem cell005_2172 : piece 5792 cell005 2172 724 := by decide +kernel
private theorem cell005_2896 : piece 5792 cell005 2896 724 := by decide +kernel
private theorem cell005_3620 : piece 5792 cell005 3620 724 := by decide +kernel
private theorem cell005_4344 : piece 5792 cell005 4344 724 := by decide +kernel
private theorem cell005_5068 : piece 5792 cell005 5068 724 := by decide +kernel
private theorem cell005_5792 : piece 5792 cell005 5792 724 := by decide +kernel
private theorem cell005_6516 : piece 5792 cell005 6516 724 := by decide +kernel
private theorem cell005_7240 : piece 5792 cell005 7240 724 := by decide +kernel
private theorem cell005_7964 : piece 5792 cell005 7964 724 := by decide +kernel
private theorem cell005_8688 : piece 5792 cell005 8688 724 := by decide +kernel
private theorem cell005_9412 : piece 5792 cell005 9412 724 := by decide +kernel
private theorem cell005_10136 : piece 5792 cell005 10136 724 := by decide +kernel
private theorem cell005_10860 : piece 5792 cell005 10860 725 := by decide +kernel

theorem cell005_ok : checked radius cell005 = true :=
  boxOK (R:=5792) (by decide +kernel) cell005_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell005_0 cell005_724) (joinPiece (m:=724) (n:=724) cell005_1448 cell005_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell005_2896 cell005_3620) (joinPiece (m:=724) (n:=724) cell005_4344 cell005_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell005_5792 cell005_6516) (joinPiece (m:=724) (n:=724) cell005_7240 cell005_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell005_8688 cell005_9412) (joinPiece (m:=724) (n:=725) cell005_10136 cell005_10860))))

#print axioms cell005_ok

end GBCrowdBits.Wide
