import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell102 : Entry := ⟨73,1,1,
  [ spread 5792 37 6 0x1002d5126a,
    spread 5792 37 31 0x8901984ce,
    spread 5792 61 11 0x403609400184232,
    spread 5792 61 50 0x864080aa1a20440,
    spread 5792 73 27 0x6830a08a43ca978042,
    spread 5792 73 46 0x242e91709b220111c2,
    spread 5792 97 22 0x171813ac0080a1007112b48ba,
    spread 5792 97 75 0x101d90d0c90560d1094c07214,
    spread 5792 109 33 0xbc6000144242f78081a0aa54307,
    spread 5792 109 76 0x900062a10e6b5019c105082b837,
    spread 5792 157 28 0x20c043804001b40b40e00638f25bc95a15b0c21,
    spread 5792 157 129 0x3a9000c8913209338c30db328105844818232c5,
    spread 5792 337 148 0xaa694252c1a420dd6048450a387e3044108844913c9b052650d0054010802c848290806c671760403946,
    spread 5792 313 25 0x806c0250422376102a247e9b528404409a215ac805b00890e2f1034a69ac80030818a2c0111678,
    spread 5792 349 213 0x2e01009d91850cb30a218921014925a59229608c483985628b360038000280219d0140a28a36c57711938a0 ], [⟨1144,7580,-1430,3218⟩,⟨3345,10933,1347,3794⟩]⟩

private theorem cell102_rules : rulesOK 5792 cell102 := by decide +kernel
private theorem cell102_0 : piece 5792 cell102 0 724 := by decide +kernel
private theorem cell102_724 : piece 5792 cell102 724 724 := by decide +kernel
private theorem cell102_1448 : piece 5792 cell102 1448 724 := by decide +kernel
private theorem cell102_2172 : piece 5792 cell102 2172 724 := by decide +kernel
private theorem cell102_2896 : piece 5792 cell102 2896 724 := by decide +kernel
private theorem cell102_3620 : piece 5792 cell102 3620 724 := by decide +kernel
private theorem cell102_4344 : piece 5792 cell102 4344 724 := by decide +kernel
private theorem cell102_5068 : piece 5792 cell102 5068 724 := by decide +kernel
private theorem cell102_5792 : piece 5792 cell102 5792 724 := by decide +kernel
private theorem cell102_6516 : piece 5792 cell102 6516 724 := by decide +kernel
private theorem cell102_7240 : piece 5792 cell102 7240 724 := by decide +kernel
private theorem cell102_7964 : piece 5792 cell102 7964 724 := by decide +kernel
private theorem cell102_8688 : piece 5792 cell102 8688 724 := by decide +kernel
private theorem cell102_9412 : piece 5792 cell102 9412 724 := by decide +kernel
private theorem cell102_10136 : piece 5792 cell102 10136 724 := by decide +kernel
private theorem cell102_10860 : piece 5792 cell102 10860 725 := by decide +kernel

theorem cell102_ok : checked radius cell102 = true :=
  boxOK (R:=5792) (by decide +kernel) cell102_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell102_0 cell102_724) (joinPiece (m:=724) (n:=724) cell102_1448 cell102_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell102_2896 cell102_3620) (joinPiece (m:=724) (n:=724) cell102_4344 cell102_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell102_5792 cell102_6516) (joinPiece (m:=724) (n:=724) cell102_7240 cell102_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell102_8688 cell102_9412) (joinPiece (m:=724) (n:=725) cell102_10136 cell102_10860))))

#print axioms cell102_ok

def cell103 : Entry := ⟨79,1,1,
  [ spread 5792 37 6 0x95881b700,
    spread 5792 37 31 0x90ad34890,
    spread 5792 61 11 0x18520a1008284058,
    spread 5792 61 50 0x2d708345800020,
    spread 5792 73 27 0x99c0240e5a81094456,
    spread 5792 73 46 0x3d024a109c08c9b814,
    spread 5792 97 22 0xa205a38e860007990d486304,
    spread 5792 97 75 0x15e84810004683801720fd690,
    spread 5792 109 33 0xc144244214166ea0cb08593069,
    spread 5792 109 76 0x18491f05093b218500401a1c88e1,
    spread 5792 157 28 0x108124da248a21292a92110490ce94020c815b71,
    spread 5792 157 129 0x4853a738291489990e360681200403801c99807,
    spread 5792 181 19 0x30804c34400404900080c0800040800020808806a2008,
    spread 5792 409 143 0x1001c24000a04154c7a32a4b064e68125630a54600024b1220880c0ab6983988024b5231113194004dd125084270015ca9eacd4,
    spread 5792 13 5 0x1944 ], []⟩

private theorem cell103_rules : rulesOK 5792 cell103 := by decide +kernel
private theorem cell103_0 : piece 5792 cell103 0 724 := by decide +kernel
private theorem cell103_724 : piece 5792 cell103 724 724 := by decide +kernel
private theorem cell103_1448 : piece 5792 cell103 1448 724 := by decide +kernel
private theorem cell103_2172 : piece 5792 cell103 2172 724 := by decide +kernel
private theorem cell103_2896 : piece 5792 cell103 2896 724 := by decide +kernel
private theorem cell103_3620 : piece 5792 cell103 3620 724 := by decide +kernel
private theorem cell103_4344 : piece 5792 cell103 4344 724 := by decide +kernel
private theorem cell103_5068 : piece 5792 cell103 5068 724 := by decide +kernel
private theorem cell103_5792 : piece 5792 cell103 5792 724 := by decide +kernel
private theorem cell103_6516 : piece 5792 cell103 6516 724 := by decide +kernel
private theorem cell103_7240 : piece 5792 cell103 7240 724 := by decide +kernel
private theorem cell103_7964 : piece 5792 cell103 7964 724 := by decide +kernel
private theorem cell103_8688 : piece 5792 cell103 8688 724 := by decide +kernel
private theorem cell103_9412 : piece 5792 cell103 9412 724 := by decide +kernel
private theorem cell103_10136 : piece 5792 cell103 10136 724 := by decide +kernel
private theorem cell103_10860 : piece 5792 cell103 10860 725 := by decide +kernel

theorem cell103_ok : checked radius cell103 = true :=
  boxOK (R:=5792) (by decide +kernel) cell103_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell103_0 cell103_724) (joinPiece (m:=724) (n:=724) cell103_1448 cell103_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell103_2896 cell103_3620) (joinPiece (m:=724) (n:=724) cell103_4344 cell103_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell103_5792 cell103_6516) (joinPiece (m:=724) (n:=724) cell103_7240 cell103_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell103_8688 cell103_9412) (joinPiece (m:=724) (n:=725) cell103_10136 cell103_10860))))

#print axioms cell103_ok

def cell104 : Entry := ⟨83,1,1,
  [ spread 5792 37 6 0x309782542,
    spread 5792 37 31 0x1200a0ead8,
    spread 5792 61 11 0x22c940347801000,
    spread 5792 61 50 0x600840ca2121602,
    spread 5792 73 27 0x10500b87946024e8074,
    spread 5792 73 46 0x4c443d50842378416,
    spread 5792 97 22 0x919738c62a8001e048895508,
    spread 5792 97 75 0x6436c1c43420607044a254a2,
    spread 5792 109 33 0xe6d11e9d8048133016002a0a411,
    spread 5792 109 76 0xf5128432248cc8008a001c055bb,
    spread 5792 157 28 0x702d83d0d04b001870604b2107000882c39b781,
    spread 5792 157 129 0x15802c538a2651ca22082e8a21d2ac0a85a0101,
    spread 5792 409 143 0x1c62264180c919335869930080412a51cd73a0a0008600300222d0087e80c0d7a28544c189452b10860191671d0c274808608a8,
    spread 5792 409 266 0x35c73e8c00390bd5844384a084065890fa0e4d0111a49d4012140313aa1046002703470b392048488a858004900285f032222c,
    spread 5792 193 81 0x16011663a4130d31c3a116012a0a28894ed106011081206c6,
    spread 5792 13 5 0x1294 ], []⟩

private theorem cell104_rules : rulesOK 5792 cell104 := by decide +kernel
private theorem cell104_0 : piece 5792 cell104 0 724 := by decide +kernel
private theorem cell104_724 : piece 5792 cell104 724 724 := by decide +kernel
private theorem cell104_1448 : piece 5792 cell104 1448 724 := by decide +kernel
private theorem cell104_2172 : piece 5792 cell104 2172 724 := by decide +kernel
private theorem cell104_2896 : piece 5792 cell104 2896 724 := by decide +kernel
private theorem cell104_3620 : piece 5792 cell104 3620 724 := by decide +kernel
private theorem cell104_4344 : piece 5792 cell104 4344 724 := by decide +kernel
private theorem cell104_5068 : piece 5792 cell104 5068 724 := by decide +kernel
private theorem cell104_5792 : piece 5792 cell104 5792 724 := by decide +kernel
private theorem cell104_6516 : piece 5792 cell104 6516 724 := by decide +kernel
private theorem cell104_7240 : piece 5792 cell104 7240 724 := by decide +kernel
private theorem cell104_7964 : piece 5792 cell104 7964 724 := by decide +kernel
private theorem cell104_8688 : piece 5792 cell104 8688 724 := by decide +kernel
private theorem cell104_9412 : piece 5792 cell104 9412 724 := by decide +kernel
private theorem cell104_10136 : piece 5792 cell104 10136 724 := by decide +kernel
private theorem cell104_10860 : piece 5792 cell104 10860 725 := by decide +kernel

theorem cell104_ok : checked radius cell104 = true :=
  boxOK (R:=5792) (by decide +kernel) cell104_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell104_0 cell104_724) (joinPiece (m:=724) (n:=724) cell104_1448 cell104_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell104_2896 cell104_3620) (joinPiece (m:=724) (n:=724) cell104_4344 cell104_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell104_5792 cell104_6516) (joinPiece (m:=724) (n:=724) cell104_7240 cell104_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell104_8688 cell104_9412) (joinPiece (m:=724) (n:=725) cell104_10136 cell104_10860))))

#print axioms cell104_ok

end GBCrowdBits.Wide
