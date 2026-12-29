import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell105 : Entry := ⟨89,1,1,
  [ spread 5792 37 6 0xc078c8c60,
    spread 5792 37 31 0xc2024559a,
    spread 5792 61 11 0x9c20910006de0d4,
    spread 5792 61 50 0x1816188a047a4a4,
    spread 5792 73 27 0x98450b881480872ec8,
    spread 5792 73 46 0x1342562190c26544e0,
    spread 5792 97 22 0x50159b94c0482582a0c36482,
    spread 5792 97 75 0x15c893ea601044f900000e12a,
    spread 5792 109 33 0xa1182081aa801cc03586a68740b,
    spread 5792 109 76 0x1456c408d0c520c091610d801ce1,
    spread 5792 157 28 0x148214c82b24a82a10220d4882035a4b4942a03d,
    spread 5792 157 129 0x90300186182da74619202242058620933671d21,
    spread 5792 277 60 0x394000c0d8a21481c8a0d6150826cce8402048982062922b801126a93823e3230fc11,
    spread 5792 193 112 0x30611d00118563418f4209074b2a21ac0824d618aa205284,
    spread 5792 229 122 0xa4720627003918a009c6790390f00a462a202a42088d87051840e4781,
    spread 5792 241 177 0x726020b21040d51c0422cab54169984b19cb16210242d13cd009a8901298 ], []⟩

private theorem cell105_rules : rulesOK 5792 cell105 := by decide +kernel
private theorem cell105_0 : piece 5792 cell105 0 724 := by decide +kernel
private theorem cell105_724 : piece 5792 cell105 724 724 := by decide +kernel
private theorem cell105_1448 : piece 5792 cell105 1448 724 := by decide +kernel
private theorem cell105_2172 : piece 5792 cell105 2172 724 := by decide +kernel
private theorem cell105_2896 : piece 5792 cell105 2896 724 := by decide +kernel
private theorem cell105_3620 : piece 5792 cell105 3620 724 := by decide +kernel
private theorem cell105_4344 : piece 5792 cell105 4344 724 := by decide +kernel
private theorem cell105_5068 : piece 5792 cell105 5068 724 := by decide +kernel
private theorem cell105_5792 : piece 5792 cell105 5792 724 := by decide +kernel
private theorem cell105_6516 : piece 5792 cell105 6516 724 := by decide +kernel
private theorem cell105_7240 : piece 5792 cell105 7240 724 := by decide +kernel
private theorem cell105_7964 : piece 5792 cell105 7964 724 := by decide +kernel
private theorem cell105_8688 : piece 5792 cell105 8688 724 := by decide +kernel
private theorem cell105_9412 : piece 5792 cell105 9412 724 := by decide +kernel
private theorem cell105_10136 : piece 5792 cell105 10136 724 := by decide +kernel
private theorem cell105_10860 : piece 5792 cell105 10860 725 := by decide +kernel

theorem cell105_ok : checked radius cell105 = true :=
  boxOK (R:=5792) (by decide +kernel) cell105_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell105_0 cell105_724) (joinPiece (m:=724) (n:=724) cell105_1448 cell105_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell105_2896 cell105_3620) (joinPiece (m:=724) (n:=724) cell105_4344 cell105_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell105_5792 cell105_6516) (joinPiece (m:=724) (n:=724) cell105_7240 cell105_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell105_8688 cell105_9412) (joinPiece (m:=724) (n:=725) cell105_10136 cell105_10860))))

#print axioms cell105_ok

def cell106 : Entry := ⟨97,1,1,
  [ spread 5792 37 6 0x95881b700,
    spread 5792 37 31 0x244b2d424,
    spread 5792 61 11 0x425608601900222,
    spread 5792 61 50 0x18740a0209a00048,
    spread 5792 73 27 0x3d024a109c08c9b814,
    spread 5792 73 46 0x99c0240e5a81094456,
    spread 5792 97 22 0xa1380ca422c1a824c2c26e02,
    spread 5792 97 75 0x171813ac0080a1007112b48ba,
    spread 5792 109 33 0xc144244214166ea0cb08593069,
    spread 5792 109 76 0x1c44e16008028613724283e2487,
    spread 5792 157 28 0x15c4188c07685460424947591c85208c20002cb1,
    spread 5792 157 129 0xeca1205c0d80990501228241000a0e6d232e9e1,
    spread 5792 397 63 0x125424acd226332010a87e05e286520b84e9b240814d2da40036c8d410846216304a5e0608e0c020240088884600a06c0715,
    spread 5792 13 8 0x51a,
    spread 5792 277 60 0x60122608042c27de00024b1425c060d80455809a45c4062c99e7079248129810c0647 ], [⟨6855,1831,-1449,-2512⟩]⟩

private theorem cell106_rules : rulesOK 5792 cell106 := by decide +kernel
private theorem cell106_0 : piece 5792 cell106 0 724 := by decide +kernel
private theorem cell106_724 : piece 5792 cell106 724 724 := by decide +kernel
private theorem cell106_1448 : piece 5792 cell106 1448 724 := by decide +kernel
private theorem cell106_2172 : piece 5792 cell106 2172 724 := by decide +kernel
private theorem cell106_2896 : piece 5792 cell106 2896 724 := by decide +kernel
private theorem cell106_3620 : piece 5792 cell106 3620 724 := by decide +kernel
private theorem cell106_4344 : piece 5792 cell106 4344 724 := by decide +kernel
private theorem cell106_5068 : piece 5792 cell106 5068 724 := by decide +kernel
private theorem cell106_5792 : piece 5792 cell106 5792 724 := by decide +kernel
private theorem cell106_6516 : piece 5792 cell106 6516 724 := by decide +kernel
private theorem cell106_7240 : piece 5792 cell106 7240 724 := by decide +kernel
private theorem cell106_7964 : piece 5792 cell106 7964 724 := by decide +kernel
private theorem cell106_8688 : piece 5792 cell106 8688 724 := by decide +kernel
private theorem cell106_9412 : piece 5792 cell106 9412 724 := by decide +kernel
private theorem cell106_10136 : piece 5792 cell106 10136 724 := by decide +kernel
private theorem cell106_10860 : piece 5792 cell106 10860 725 := by decide +kernel

theorem cell106_ok : checked radius cell106 = true :=
  boxOK (R:=5792) (by decide +kernel) cell106_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell106_0 cell106_724) (joinPiece (m:=724) (n:=724) cell106_1448 cell106_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell106_2896 cell106_3620) (joinPiece (m:=724) (n:=724) cell106_4344 cell106_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell106_5792 cell106_6516) (joinPiece (m:=724) (n:=724) cell106_7240 cell106_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell106_8688 cell106_9412) (joinPiece (m:=724) (n:=725) cell106_10136 cell106_10860))))

#print axioms cell106_ok

def cell107 : Entry := ⟨101,1,1,
  [ spread 5792 37 6 0x309782542,
    spread 5792 37 31 0x6d5c14012,
    spread 5792 61 11 0x3609000084030,
    spread 5792 61 50 0x8400808a0220440,
    spread 5792 73 27 0x4c443d50842378416,
    spread 5792 73 46 0x10500b87946024e8074,
    spread 5792 97 22 0x11418b9b5e6924000a37404,
    spread 5792 97 75 0x190c556b1012880f628814034,
    spread 5792 109 33 0xe6d11e9d8048133016002a0a411,
    spread 5792 109 76 0x176a80e00144004cc491308522bd,
    spread 5792 157 28 0xc1c43000066e031ac491c24092724231165540d,
    spread 5792 157 129 0xae004a05a2a272483518a629100431584a43207,
    spread 5792 241 64 0x726020b21040d51c0422cab54169984b19cb16210242d13cd009a8901298,
    spread 5792 193 112 0x12a3cb28091f172084140c40702bd0103544e2101710078a0,
    spread 5792 229 107 0x154020f0c0c092f48da80960baa01d154a116d10500e26a0405200633 ], []⟩

private theorem cell107_rules : rulesOK 5792 cell107 := by decide +kernel
private theorem cell107_0 : piece 5792 cell107 0 724 := by decide +kernel
private theorem cell107_724 : piece 5792 cell107 724 724 := by decide +kernel
private theorem cell107_1448 : piece 5792 cell107 1448 724 := by decide +kernel
private theorem cell107_2172 : piece 5792 cell107 2172 724 := by decide +kernel
private theorem cell107_2896 : piece 5792 cell107 2896 724 := by decide +kernel
private theorem cell107_3620 : piece 5792 cell107 3620 724 := by decide +kernel
private theorem cell107_4344 : piece 5792 cell107 4344 724 := by decide +kernel
private theorem cell107_5068 : piece 5792 cell107 5068 724 := by decide +kernel
private theorem cell107_5792 : piece 5792 cell107 5792 724 := by decide +kernel
private theorem cell107_6516 : piece 5792 cell107 6516 724 := by decide +kernel
private theorem cell107_7240 : piece 5792 cell107 7240 724 := by decide +kernel
private theorem cell107_7964 : piece 5792 cell107 7964 724 := by decide +kernel
private theorem cell107_8688 : piece 5792 cell107 8688 724 := by decide +kernel
private theorem cell107_9412 : piece 5792 cell107 9412 724 := by decide +kernel
private theorem cell107_10136 : piece 5792 cell107 10136 724 := by decide +kernel
private theorem cell107_10860 : piece 5792 cell107 10860 725 := by decide +kernel

theorem cell107_ok : checked radius cell107 = true :=
  boxOK (R:=5792) (by decide +kernel) cell107_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell107_0 cell107_724) (joinPiece (m:=724) (n:=724) cell107_1448 cell107_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell107_2896 cell107_3620) (joinPiece (m:=724) (n:=724) cell107_4344 cell107_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell107_5792 cell107_6516) (joinPiece (m:=724) (n:=724) cell107_7240 cell107_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell107_8688 cell107_9412) (joinPiece (m:=724) (n:=725) cell107_10136 cell107_10860))))

#print axioms cell107_ok

end GBCrowdBits.Wide
