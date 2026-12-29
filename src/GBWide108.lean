import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell108 : Entry := ⟨103,1,1,
  [ spread 5792 37 6 0x52b1b54,
    spread 5792 37 31 0x1a31429908,
    spread 5792 61 11 0x403609400184232,
    spread 5792 61 50 0x88116154040984,
    spread 5792 73 27 0x3131cd2224049e210c,
    spread 5792 73 46 0xc088d7a67022205904,
    spread 5792 97 22 0x15e84810004683801720fd690,
    spread 5792 97 75 0x83184ac267800185c7168114,
    spread 5792 109 33 0x18131100874861211011ec39fc1,
    spread 5792 109 76 0xa02ba02a9616830c018103b3189,
    spread 5792 157 28 0x18910222b8b75728822710116306c848179003,
    spread 5792 157 129 0x9404159241c54081b43a8e04082c35ed058002b,
    spread 5792 193 81 0x8c238c1418921329008b58228064d200544abb26e32042e,
    spread 5792 313 288 0x14cb30080cc1948c94d4c220e34660a3c3408190048c4994200284398473104507d01d381147060,
    spread 5792 349 213 0x8021473a20d8288c6248304e0065330c048a0aa7381c3c60ac0e48da44180f02023a30b444008109aa43986,
    spread 5792 13 8 0x51a ], []⟩

private theorem cell108_rules : rulesOK 5792 cell108 := by decide +kernel
private theorem cell108_0 : piece 5792 cell108 0 724 := by decide +kernel
private theorem cell108_724 : piece 5792 cell108 724 724 := by decide +kernel
private theorem cell108_1448 : piece 5792 cell108 1448 724 := by decide +kernel
private theorem cell108_2172 : piece 5792 cell108 2172 724 := by decide +kernel
private theorem cell108_2896 : piece 5792 cell108 2896 724 := by decide +kernel
private theorem cell108_3620 : piece 5792 cell108 3620 724 := by decide +kernel
private theorem cell108_4344 : piece 5792 cell108 4344 724 := by decide +kernel
private theorem cell108_5068 : piece 5792 cell108 5068 724 := by decide +kernel
private theorem cell108_5792 : piece 5792 cell108 5792 724 := by decide +kernel
private theorem cell108_6516 : piece 5792 cell108 6516 724 := by decide +kernel
private theorem cell108_7240 : piece 5792 cell108 7240 724 := by decide +kernel
private theorem cell108_7964 : piece 5792 cell108 7964 724 := by decide +kernel
private theorem cell108_8688 : piece 5792 cell108 8688 724 := by decide +kernel
private theorem cell108_9412 : piece 5792 cell108 9412 724 := by decide +kernel
private theorem cell108_10136 : piece 5792 cell108 10136 724 := by decide +kernel
private theorem cell108_10860 : piece 5792 cell108 10860 725 := by decide +kernel

theorem cell108_ok : checked radius cell108 = true :=
  boxOK (R:=5792) (by decide +kernel) cell108_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell108_0 cell108_724) (joinPiece (m:=724) (n:=724) cell108_1448 cell108_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell108_2896 cell108_3620) (joinPiece (m:=724) (n:=724) cell108_4344 cell108_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell108_5792 cell108_6516) (joinPiece (m:=724) (n:=724) cell108_7240 cell108_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell108_8688 cell108_9412) (joinPiece (m:=724) (n:=725) cell108_10136 cell108_10860))))

#print axioms cell108_ok

end GBCrowdBits.Wide
