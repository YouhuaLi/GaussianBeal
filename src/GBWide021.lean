import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell021 : Entry := ⟨17,6,2,
  [ spread 5792 37 6 0x6d5c14012,
    spread 5792 37 31 0x983a0013d,
    spread 5792 61 11 0xd4168e41071ab63,
    spread 5792 61 50 0x187e1a7bfdaa4d58,
    spread 5792 73 27 0x242e91709b220111c2,
    spread 5792 73 46 0x1d24201614dc340a64,
    spread 5792 97 22 0x10034743009e1a61500ce084d,
    spread 5792 97 75 0x83184ac267800185c7168114,
    spread 5792 109 33 0x11a018a2825a5a502188e882b0a4,
    spread 5792 109 76 0x12982406a5420644ec15e0968c,
    spread 5792 157 28 0x12270e89228451904a4d82e3d24c040118069824,
    spread 5792 157 129 0x1d3011d0048a0c595a0887225a904c910e118188,
    spread 5792 241 177 0x188c21d0053006a0a01801c68c080a48082204100912888c1201240036480,
    spread 5792 181 162 0x80614c255821203859c52180f0a40c400b0e220214e20,
    spread 5792 409 266 0x148804995610da8081211c0052c8c0f9c121888da1ed106b8a80a820f88224d86d220828e844602460450004945a368128b3d0,
    spread 5792 277 217 0x10180084a1899240d1e4c4c845ae4b618040185930b28f20071aa419902701c0435904,
    spread 5792 181 19 0x8e4421c0920b420155412d0c60e938800043ce4588962 ], []⟩

private theorem cell021_rules : rulesOK 5792 cell021 := by decide +kernel
private theorem cell021_0 : piece 5792 cell021 0 724 := by decide +kernel
private theorem cell021_724 : piece 5792 cell021 724 724 := by decide +kernel
private theorem cell021_1448 : piece 5792 cell021 1448 724 := by decide +kernel
private theorem cell021_2172 : piece 5792 cell021 2172 724 := by decide +kernel
private theorem cell021_2896 : piece 5792 cell021 2896 724 := by decide +kernel
private theorem cell021_3620 : piece 5792 cell021 3620 724 := by decide +kernel
private theorem cell021_4344 : piece 5792 cell021 4344 724 := by decide +kernel
private theorem cell021_5068 : piece 5792 cell021 5068 724 := by decide +kernel
private theorem cell021_5792 : piece 5792 cell021 5792 724 := by decide +kernel
private theorem cell021_6516 : piece 5792 cell021 6516 724 := by decide +kernel
private theorem cell021_7240 : piece 5792 cell021 7240 724 := by decide +kernel
private theorem cell021_7964 : piece 5792 cell021 7964 724 := by decide +kernel
private theorem cell021_8688 : piece 5792 cell021 8688 724 := by decide +kernel
private theorem cell021_9412 : piece 5792 cell021 9412 724 := by decide +kernel
private theorem cell021_10136 : piece 5792 cell021 10136 724 := by decide +kernel
private theorem cell021_10860 : piece 5792 cell021 10860 725 := by decide +kernel

theorem cell021_ok : checked radius cell021 = true :=
  boxOK (R:=5792) (by decide +kernel) cell021_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell021_0 cell021_724) (joinPiece (m:=724) (n:=724) cell021_1448 cell021_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell021_2896 cell021_3620) (joinPiece (m:=724) (n:=724) cell021_4344 cell021_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell021_5792 cell021_6516) (joinPiece (m:=724) (n:=724) cell021_7240 cell021_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell021_8688 cell021_9412) (joinPiece (m:=724) (n:=725) cell021_10136 cell021_10860))))

#print axioms cell021_ok

def cell022 : Entry := ⟨17,6,3,
  [ spread 9912 37 6 0x3e60206c8,
    spread 9912 37 31 0x3b6046a4,
    spread 9912 61 11 0x680850402141286,
    spread 9912 61 50 0x124000aa1c3a401,
    spread 9912 73 27 0x6830a08a43ca978042,
    spread 9912 73 46 0x1a55a0715008bce400,
    spread 9912 97 22 0x1f200491003029519461b0acc,
    spread 9912 97 75 0x25afc13a00705880020485ea,
    spread 9912 109 33 0x91e4296cb9112001b511028139,
    spread 9912 109 76 0x1830a954160407bd0908a00018f5,
    spread 9912 157 28 0x12e39b324118681091012618b96d06186003025,
    spread 9912 157 129 0x702d83d0d04b001870604b2107000882c39b781,
    spread 9912 373 269 0x100b848ec10aa622b140850c20b740626c74170243875080e2881446244682a0404974e04820ac070ba12c8306a0b,
    spread 9912 313 25 0x805a00223166a46ac84237d5c005d2ae252004ed5445a1700612828a063a00c901395d0024802,
    spread 9912 349 213 0x1308025ca28140092224d4aa5c0f82982511210203016a059a00283c0d1c226d81529668c8816804b94e1861,
    spread 9912 193 112 0x12828098586cd82940139539b122ab00d580100414460817a,
    spread 9912 181 162 0x169176885cce99e6d4ca40e2bd01664f90fe462010f53f ], []⟩

private theorem cell022_rules : rulesOK 9912 cell022 := by decide +kernel
private theorem cell022_0 : piece 9912 cell022 0 619 := by decide +kernel
private theorem cell022_619 : piece 9912 cell022 619 620 := by decide +kernel
private theorem cell022_1239 : piece 9912 cell022 1239 619 := by decide +kernel
private theorem cell022_1858 : piece 9912 cell022 1858 620 := by decide +kernel
private theorem cell022_2478 : piece 9912 cell022 2478 619 := by decide +kernel
private theorem cell022_3097 : piece 9912 cell022 3097 620 := by decide +kernel
private theorem cell022_3717 : piece 9912 cell022 3717 619 := by decide +kernel
private theorem cell022_4336 : piece 9912 cell022 4336 620 := by decide +kernel
private theorem cell022_4956 : piece 9912 cell022 4956 619 := by decide +kernel
private theorem cell022_5575 : piece 9912 cell022 5575 620 := by decide +kernel
private theorem cell022_6195 : piece 9912 cell022 6195 619 := by decide +kernel
private theorem cell022_6814 : piece 9912 cell022 6814 620 := by decide +kernel
private theorem cell022_7434 : piece 9912 cell022 7434 619 := by decide +kernel
private theorem cell022_8053 : piece 9912 cell022 8053 620 := by decide +kernel
private theorem cell022_8673 : piece 9912 cell022 8673 619 := by decide +kernel
private theorem cell022_9292 : piece 9912 cell022 9292 620 := by decide +kernel
private theorem cell022_9912 : piece 9912 cell022 9912 619 := by decide +kernel
private theorem cell022_10531 : piece 9912 cell022 10531 620 := by decide +kernel
private theorem cell022_11151 : piece 9912 cell022 11151 619 := by decide +kernel
private theorem cell022_11770 : piece 9912 cell022 11770 620 := by decide +kernel
private theorem cell022_12390 : piece 9912 cell022 12390 619 := by decide +kernel
private theorem cell022_13009 : piece 9912 cell022 13009 620 := by decide +kernel
private theorem cell022_13629 : piece 9912 cell022 13629 619 := by decide +kernel
private theorem cell022_14248 : piece 9912 cell022 14248 620 := by decide +kernel
private theorem cell022_14868 : piece 9912 cell022 14868 619 := by decide +kernel
private theorem cell022_15487 : piece 9912 cell022 15487 620 := by decide +kernel
private theorem cell022_16107 : piece 9912 cell022 16107 619 := by decide +kernel
private theorem cell022_16726 : piece 9912 cell022 16726 620 := by decide +kernel
private theorem cell022_17346 : piece 9912 cell022 17346 619 := by decide +kernel
private theorem cell022_17965 : piece 9912 cell022 17965 620 := by decide +kernel
private theorem cell022_18585 : piece 9912 cell022 18585 620 := by decide +kernel
private theorem cell022_19205 : piece 9912 cell022 19205 620 := by decide +kernel

theorem cell022_ok : checked radius cell022 = true :=
  boxOK (R:=9912) (by decide +kernel) cell022_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell022_0 cell022_619) (joinPiece (m:=619) (n:=620) cell022_1239 cell022_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell022_2478 cell022_3097) (joinPiece (m:=619) (n:=620) cell022_3717 cell022_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell022_4956 cell022_5575) (joinPiece (m:=619) (n:=620) cell022_6195 cell022_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell022_7434 cell022_8053) (joinPiece (m:=619) (n:=620) cell022_8673 cell022_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell022_9912 cell022_10531) (joinPiece (m:=619) (n:=620) cell022_11151 cell022_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell022_12390 cell022_13009) (joinPiece (m:=619) (n:=620) cell022_13629 cell022_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell022_14868 cell022_15487) (joinPiece (m:=619) (n:=620) cell022_16107 cell022_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell022_17346 cell022_17965) (joinPiece (m:=620) (n:=620) cell022_18585 cell022_19205)))))

#print axioms cell022_ok

def cell023 : Entry := ⟨17,6,4,
  [ spread 5792 37 6 0x18c4c780c,
    spread 5792 37 31 0x1200a0ead8,
    spread 5792 61 11 0x324840203c1b001,
    spread 5792 61 50 0x782851ca25ff697,
    spread 5792 73 27 0x5d5914001caa845302,
    spread 5792 73 46 0x99c0240e5a81094456,
    spread 5792 97 22 0x1085da9c508116358c3006c00,
    spread 5792 97 75 0x919738c62a8001e048895508,
    spread 5792 109 33 0x4c01f54806291d0981301b90618,
    spread 5792 109 76 0x900062a10e6b5019c105082b837,
    spread 5792 157 28 0x181309486a308022519462b049391516814801d5,
    spread 5792 157 129 0x4ba2b10b0a2782015600980c518aa38003760b0,
    spread 5792 421 392 0x184008c368619c12104075620082d01180d553400820120a82422e90b10a12260005224ac04204103481aa989e000b589149402004,
    spread 5792 397 63 0x4508005781049e0811de53409c28ca241905400303cc5268015423c8252119cc16461bc43067700126015834d28180c1846,
    spread 5792 241 177 0x809e92e4610c2200107001102120228080a4c9a287882ce3300340d2012a,
    spread 5792 181 162 0xc69c1141825e42a511676765180f5fa80367054924856 ], []⟩

private theorem cell023_rules : rulesOK 5792 cell023 := by decide +kernel
private theorem cell023_0 : piece 5792 cell023 0 724 := by decide +kernel
private theorem cell023_724 : piece 5792 cell023 724 724 := by decide +kernel
private theorem cell023_1448 : piece 5792 cell023 1448 724 := by decide +kernel
private theorem cell023_2172 : piece 5792 cell023 2172 724 := by decide +kernel
private theorem cell023_2896 : piece 5792 cell023 2896 724 := by decide +kernel
private theorem cell023_3620 : piece 5792 cell023 3620 724 := by decide +kernel
private theorem cell023_4344 : piece 5792 cell023 4344 724 := by decide +kernel
private theorem cell023_5068 : piece 5792 cell023 5068 724 := by decide +kernel
private theorem cell023_5792 : piece 5792 cell023 5792 724 := by decide +kernel
private theorem cell023_6516 : piece 5792 cell023 6516 724 := by decide +kernel
private theorem cell023_7240 : piece 5792 cell023 7240 724 := by decide +kernel
private theorem cell023_7964 : piece 5792 cell023 7964 724 := by decide +kernel
private theorem cell023_8688 : piece 5792 cell023 8688 724 := by decide +kernel
private theorem cell023_9412 : piece 5792 cell023 9412 724 := by decide +kernel
private theorem cell023_10136 : piece 5792 cell023 10136 724 := by decide +kernel
private theorem cell023_10860 : piece 5792 cell023 10860 725 := by decide +kernel

theorem cell023_ok : checked radius cell023 = true :=
  boxOK (R:=5792) (by decide +kernel) cell023_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell023_0 cell023_724) (joinPiece (m:=724) (n:=724) cell023_1448 cell023_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell023_2896 cell023_3620) (joinPiece (m:=724) (n:=724) cell023_4344 cell023_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell023_5792 cell023_6516) (joinPiece (m:=724) (n:=724) cell023_7240 cell023_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell023_8688 cell023_9412) (joinPiece (m:=724) (n:=725) cell023_10136 cell023_10860))))

#print axioms cell023_ok

end GBCrowdBits.Wide
