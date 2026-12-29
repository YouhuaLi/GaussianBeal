import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell063 : Entry := ⟨23,2,2,
  [ spread 5792 37 6 0x4a19a3281,
    spread 5792 37 31 0xa1c0a023b,
    spread 5792 61 11 0xd4168e41071ab63,
    spread 5792 61 50 0x18d16be0182409ed,
    spread 5792 73 27 0x34899a81a69c0c841,
    spread 5792 73 46 0x13590a281201283a4a9,
    spread 5792 97 22 0x4040c841834f10e1cc528169,
    spread 5792 97 75 0x186ecc01c109600ca9300380b,
    spread 5792 109 33 0x402080be5912309a2866a090d49,
    spread 5792 109 76 0x111813a400195649731513084609,
    spread 5792 157 28 0x425a5a33c8045c0941a412c201104524a6021dd,
    spread 5792 157 129 0x43acc1546a308030550a34d0585498840841943,
    spread 5792 241 64 0x28c2011053306a4b6a00082946c3a4c060006511c00080c5004054011485,
    spread 5792 241 177 0x931c0610a00000359d00d00622030000420d1a8f15085c0ce48088481203,
    spread 5792 409 143 0x1c2691649124304b049622451a2e12824244210cc19af5820020905748841141114c0c15cd0a2e5e4a8d1862202003388906191,
    spread 5792 409 266 0x1448b219824400e18ca2ec048536ae80008bf644313ccf0d08a0248e0b18c98004208418800d204030c28898860a80ac4cab365 ], [⟨9628,1956,0,-1918⟩,⟨5792,5664,-32,-32⟩,⟨5792,5792,0,0⟩,⟨5920,5792,32,-32⟩]⟩

private theorem cell063_rules : rulesOK 5792 cell063 := by decide +kernel
private theorem cell063_0 : piece 5792 cell063 0 724 := by decide +kernel
private theorem cell063_724 : piece 5792 cell063 724 724 := by decide +kernel
private theorem cell063_1448 : piece 5792 cell063 1448 724 := by decide +kernel
private theorem cell063_2172 : piece 5792 cell063 2172 724 := by decide +kernel
private theorem cell063_2896 : piece 5792 cell063 2896 724 := by decide +kernel
private theorem cell063_3620 : piece 5792 cell063 3620 724 := by decide +kernel
private theorem cell063_4344 : piece 5792 cell063 4344 724 := by decide +kernel
private theorem cell063_5068 : piece 5792 cell063 5068 724 := by decide +kernel
private theorem cell063_5792 : piece 5792 cell063 5792 724 := by decide +kernel
private theorem cell063_6516 : piece 5792 cell063 6516 724 := by decide +kernel
private theorem cell063_7240 : piece 5792 cell063 7240 724 := by decide +kernel
private theorem cell063_7964 : piece 5792 cell063 7964 724 := by decide +kernel
private theorem cell063_8688 : piece 5792 cell063 8688 724 := by decide +kernel
private theorem cell063_9412 : piece 5792 cell063 9412 724 := by decide +kernel
private theorem cell063_10136 : piece 5792 cell063 10136 724 := by decide +kernel
private theorem cell063_10860 : piece 5792 cell063 10860 725 := by decide +kernel

theorem cell063_ok : checked radius cell063 = true :=
  boxOK (R:=5792) (by decide +kernel) cell063_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell063_0 cell063_724) (joinPiece (m:=724) (n:=724) cell063_1448 cell063_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell063_2896 cell063_3620) (joinPiece (m:=724) (n:=724) cell063_4344 cell063_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell063_5792 cell063_6516) (joinPiece (m:=724) (n:=724) cell063_7240 cell063_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell063_8688 cell063_9412) (joinPiece (m:=724) (n:=725) cell063_10136 cell063_10860))))

#print axioms cell063_ok

def cell064 : Entry := ⟨23,3,0,
  [ spread 9912 37 6 0x18c4c780c,
    spread 9912 37 31 0x18c4c780c,
    spread 9912 61 11 0x1134020209c1a009,
    spread 9912 61 50 0x1134020209c1a009,
    spread 9912 73 27 0xe4392a60504f801025,
    spread 9912 73 46 0xe4392a60504f801025,
    spread 9912 97 22 0x18140517b1640a11124a8a914,
    spread 9912 97 75 0x18140517b1640a11124a8a914,
    spread 9912 109 33 0x10c0493391002248ac310e0eb72,
    spread 9912 109 76 0x10c0493391002248ac310e0eb72,
    spread 9912 157 28 0x146d1024013021b5092cc1a425c28051540a0b74,
    spread 9912 157 129 0x146d1024013021b5092cc1a425c28051540a0b74,
    spread 9912 241 64 0x401920a3c8203204902820101d14402010883120061042881c8014e80000,
    spread 9912 241 177 0x401920a3c8203204902820101d14402010883120061042881c8014e80000,
    spread 9912 349 136 0x148b216091c7188804c250b8401468698c070262a101cc42a025c01faa19139061303506150acc903898604,
    spread 9912 457 109 0xcb0143801a33b07b35562188814c03a26ae44c0880d09a20296e02010490364b811880b308148c21c0885c4ea6070619593490a8004020da12 ], []⟩

private theorem cell064_rules : rulesOK 9912 cell064 := by decide +kernel
private theorem cell064_0 : piece 9912 cell064 0 619 := by decide +kernel
private theorem cell064_619 : piece 9912 cell064 619 620 := by decide +kernel
private theorem cell064_1239 : piece 9912 cell064 1239 619 := by decide +kernel
private theorem cell064_1858 : piece 9912 cell064 1858 620 := by decide +kernel
private theorem cell064_2478 : piece 9912 cell064 2478 619 := by decide +kernel
private theorem cell064_3097 : piece 9912 cell064 3097 620 := by decide +kernel
private theorem cell064_3717 : piece 9912 cell064 3717 619 := by decide +kernel
private theorem cell064_4336 : piece 9912 cell064 4336 620 := by decide +kernel
private theorem cell064_4956 : piece 9912 cell064 4956 619 := by decide +kernel
private theorem cell064_5575 : piece 9912 cell064 5575 620 := by decide +kernel
private theorem cell064_6195 : piece 9912 cell064 6195 619 := by decide +kernel
private theorem cell064_6814 : piece 9912 cell064 6814 620 := by decide +kernel
private theorem cell064_7434 : piece 9912 cell064 7434 619 := by decide +kernel
private theorem cell064_8053 : piece 9912 cell064 8053 620 := by decide +kernel
private theorem cell064_8673 : piece 9912 cell064 8673 619 := by decide +kernel
private theorem cell064_9292 : piece 9912 cell064 9292 620 := by decide +kernel
private theorem cell064_9912 : piece 9912 cell064 9912 619 := by decide +kernel
private theorem cell064_10531 : piece 9912 cell064 10531 620 := by decide +kernel
private theorem cell064_11151 : piece 9912 cell064 11151 619 := by decide +kernel
private theorem cell064_11770 : piece 9912 cell064 11770 620 := by decide +kernel
private theorem cell064_12390 : piece 9912 cell064 12390 619 := by decide +kernel
private theorem cell064_13009 : piece 9912 cell064 13009 620 := by decide +kernel
private theorem cell064_13629 : piece 9912 cell064 13629 619 := by decide +kernel
private theorem cell064_14248 : piece 9912 cell064 14248 620 := by decide +kernel
private theorem cell064_14868 : piece 9912 cell064 14868 619 := by decide +kernel
private theorem cell064_15487 : piece 9912 cell064 15487 620 := by decide +kernel
private theorem cell064_16107 : piece 9912 cell064 16107 619 := by decide +kernel
private theorem cell064_16726 : piece 9912 cell064 16726 620 := by decide +kernel
private theorem cell064_17346 : piece 9912 cell064 17346 619 := by decide +kernel
private theorem cell064_17965 : piece 9912 cell064 17965 620 := by decide +kernel
private theorem cell064_18585 : piece 9912 cell064 18585 620 := by decide +kernel
private theorem cell064_19205 : piece 9912 cell064 19205 620 := by decide +kernel

theorem cell064_ok : checked radius cell064 = true :=
  boxOK (R:=9912) (by decide +kernel) cell064_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell064_0 cell064_619) (joinPiece (m:=619) (n:=620) cell064_1239 cell064_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell064_2478 cell064_3097) (joinPiece (m:=619) (n:=620) cell064_3717 cell064_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell064_4956 cell064_5575) (joinPiece (m:=619) (n:=620) cell064_6195 cell064_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell064_7434 cell064_8053) (joinPiece (m:=619) (n:=620) cell064_8673 cell064_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell064_9912 cell064_10531) (joinPiece (m:=619) (n:=620) cell064_11151 cell064_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell064_12390 cell064_13009) (joinPiece (m:=619) (n:=620) cell064_13629 cell064_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell064_14868 cell064_15487) (joinPiece (m:=619) (n:=620) cell064_16107 cell064_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell064_17346 cell064_17965) (joinPiece (m:=620) (n:=620) cell064_18585 cell064_19205)))))

#print axioms cell064_ok

def cell065 : Entry := ⟨23,3,1,
  [ spread 5792 37 6 0x95881b700,
    spread 5792 37 31 0xc078c8c60,
    spread 5792 61 11 0x10b70f9f44bed30,
    spread 5792 61 50 0x1a5bfe914e285079,
    spread 5792 73 27 0x4c8100711530039f25,
    spread 5792 73 46 0x40a314408bc9894839,
    spread 5792 97 22 0xb81022741853a04b82288a0e,
    spread 5792 97 75 0x20008a11f045558009fc7231,
    spread 5792 109 33 0x31cc13cc900918b9094a0091426,
    spread 5792 109 76 0x82282da0243380c956750284740,
    spread 5792 157 28 0x165841b0ca0414a46040130106921972ad4b8904,
    spread 5792 157 129 0x341bb0007154628c06401aa0107914342351748,
    spread 5792 181 162 0x18440800a128040403018210020a108108410041000080,
    spread 5792 193 81 0x4d118531448281e89160b190837f68811948d85010800324,
    spread 5792 457 348 0x24f0900e601e01ab8054c12c0830400781c022da0470031298528c409cb032c84fa028b0d1c44116d862e3820814a08b0418128333269a4522,
    spread 5792 277 60 0x1b4a4689820a4c682270015bf0091b0302021a3c0143128c25ef212a01b04024b0a210 ], []⟩

private theorem cell065_rules : rulesOK 5792 cell065 := by decide +kernel
private theorem cell065_0 : piece 5792 cell065 0 724 := by decide +kernel
private theorem cell065_724 : piece 5792 cell065 724 724 := by decide +kernel
private theorem cell065_1448 : piece 5792 cell065 1448 724 := by decide +kernel
private theorem cell065_2172 : piece 5792 cell065 2172 724 := by decide +kernel
private theorem cell065_2896 : piece 5792 cell065 2896 724 := by decide +kernel
private theorem cell065_3620 : piece 5792 cell065 3620 724 := by decide +kernel
private theorem cell065_4344 : piece 5792 cell065 4344 724 := by decide +kernel
private theorem cell065_5068 : piece 5792 cell065 5068 724 := by decide +kernel
private theorem cell065_5792 : piece 5792 cell065 5792 724 := by decide +kernel
private theorem cell065_6516 : piece 5792 cell065 6516 724 := by decide +kernel
private theorem cell065_7240 : piece 5792 cell065 7240 724 := by decide +kernel
private theorem cell065_7964 : piece 5792 cell065 7964 724 := by decide +kernel
private theorem cell065_8688 : piece 5792 cell065 8688 724 := by decide +kernel
private theorem cell065_9412 : piece 5792 cell065 9412 724 := by decide +kernel
private theorem cell065_10136 : piece 5792 cell065 10136 724 := by decide +kernel
private theorem cell065_10860 : piece 5792 cell065 10860 725 := by decide +kernel

theorem cell065_ok : checked radius cell065 = true :=
  boxOK (R:=5792) (by decide +kernel) cell065_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell065_0 cell065_724) (joinPiece (m:=724) (n:=724) cell065_1448 cell065_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell065_2896 cell065_3620) (joinPiece (m:=724) (n:=724) cell065_4344 cell065_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell065_5792 cell065_6516) (joinPiece (m:=724) (n:=724) cell065_7240 cell065_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell065_8688 cell065_9412) (joinPiece (m:=724) (n:=725) cell065_10136 cell065_10860))))

#print axioms cell065_ok

end GBCrowdBits.Wide
