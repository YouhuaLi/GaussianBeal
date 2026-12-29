import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell048 : Entry := ⟨19,4,3,
  [ spread 9912 37 6 0xc2024559a,
    spread 9912 37 31 0x170ec8051,
    spread 9912 61 11 0x129087000a04108d,
    spread 9912 61 50 0xcc8190de43606c6,
    spread 9912 73 27 0x22dec2a78c50482100,
    spread 9912 73 46 0x10043433686659118a0,
    spread 9912 97 22 0x48c6a10ee20ec048a0c90d1,
    spread 9912 97 75 0xa8900082f38c42308aae1452,
    spread 9912 109 33 0x5141ded22ec0525840b42044108,
    spread 9912 109 76 0x6d4b82c1186e82824901120c1e,
    spread 9912 157 28 0x408da00020fd8248f0080a6acda224049e938a,
    spread 9912 157 129 0x29c44e2a29001541a9188d90a427138115b0c0,
    spread 9912 421 392 0xc893d850800281342cc060b80022086001a02658a034402c101082220103e388468f111706e460210b15580002840241c60082ce0,
    spread 9912 313 288 0x1243800253c68238c4906411010508a53044c40a10d5a930c924d310c02a52b2c209a0bb9498211,
    spread 9912 337 189 0x14008e691205601f1c8181808026f945c9f130240863148800e240fb96c80084c65001c391d030c60a051,
    spread 9912 181 19 0xc894e9cec1469981b7d97d1a0110380ec013401128990,
    spread 9912 241 64 0x185788c10102184a411f31ec285098b070b1a306d3f6a491e203835c4f890 ], []⟩

private theorem cell048_rules : rulesOK 9912 cell048 := by decide +kernel
private theorem cell048_0 : piece 9912 cell048 0 619 := by decide +kernel
private theorem cell048_619 : piece 9912 cell048 619 620 := by decide +kernel
private theorem cell048_1239 : piece 9912 cell048 1239 619 := by decide +kernel
private theorem cell048_1858 : piece 9912 cell048 1858 620 := by decide +kernel
private theorem cell048_2478 : piece 9912 cell048 2478 619 := by decide +kernel
private theorem cell048_3097 : piece 9912 cell048 3097 620 := by decide +kernel
private theorem cell048_3717 : piece 9912 cell048 3717 619 := by decide +kernel
private theorem cell048_4336 : piece 9912 cell048 4336 620 := by decide +kernel
private theorem cell048_4956 : piece 9912 cell048 4956 619 := by decide +kernel
private theorem cell048_5575 : piece 9912 cell048 5575 620 := by decide +kernel
private theorem cell048_6195 : piece 9912 cell048 6195 619 := by decide +kernel
private theorem cell048_6814 : piece 9912 cell048 6814 620 := by decide +kernel
private theorem cell048_7434 : piece 9912 cell048 7434 619 := by decide +kernel
private theorem cell048_8053 : piece 9912 cell048 8053 620 := by decide +kernel
private theorem cell048_8673 : piece 9912 cell048 8673 619 := by decide +kernel
private theorem cell048_9292 : piece 9912 cell048 9292 620 := by decide +kernel
private theorem cell048_9912 : piece 9912 cell048 9912 619 := by decide +kernel
private theorem cell048_10531 : piece 9912 cell048 10531 620 := by decide +kernel
private theorem cell048_11151 : piece 9912 cell048 11151 619 := by decide +kernel
private theorem cell048_11770 : piece 9912 cell048 11770 620 := by decide +kernel
private theorem cell048_12390 : piece 9912 cell048 12390 619 := by decide +kernel
private theorem cell048_13009 : piece 9912 cell048 13009 620 := by decide +kernel
private theorem cell048_13629 : piece 9912 cell048 13629 619 := by decide +kernel
private theorem cell048_14248 : piece 9912 cell048 14248 620 := by decide +kernel
private theorem cell048_14868 : piece 9912 cell048 14868 619 := by decide +kernel
private theorem cell048_15487 : piece 9912 cell048 15487 620 := by decide +kernel
private theorem cell048_16107 : piece 9912 cell048 16107 619 := by decide +kernel
private theorem cell048_16726 : piece 9912 cell048 16726 620 := by decide +kernel
private theorem cell048_17346 : piece 9912 cell048 17346 619 := by decide +kernel
private theorem cell048_17965 : piece 9912 cell048 17965 620 := by decide +kernel
private theorem cell048_18585 : piece 9912 cell048 18585 620 := by decide +kernel
private theorem cell048_19205 : piece 9912 cell048 19205 620 := by decide +kernel

theorem cell048_ok : checked radius cell048 = true :=
  boxOK (R:=9912) (by decide +kernel) cell048_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell048_0 cell048_619) (joinPiece (m:=619) (n:=620) cell048_1239 cell048_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell048_2478 cell048_3097) (joinPiece (m:=619) (n:=620) cell048_3717 cell048_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell048_4956 cell048_5575) (joinPiece (m:=619) (n:=620) cell048_6195 cell048_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell048_7434 cell048_8053) (joinPiece (m:=619) (n:=620) cell048_8673 cell048_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell048_9912 cell048_10531) (joinPiece (m:=619) (n:=620) cell048_11151 cell048_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell048_12390 cell048_13009) (joinPiece (m:=619) (n:=620) cell048_13629 cell048_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell048_14868 cell048_15487) (joinPiece (m:=619) (n:=620) cell048_16107 cell048_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell048_17346 cell048_17965) (joinPiece (m:=620) (n:=620) cell048_18585 cell048_19205)))))

#print axioms cell048_ok

def cell049 : Entry := ⟨19,4,4,
  [ spread 5792 37 6 0x1961184a22,
    spread 5792 37 31 0x3e60206c8,
    spread 5792 61 11 0x10b70f9f44bed30,
    spread 5792 61 50 0x1ada9f114e2c50dc,
    spread 5792 73 27 0x929879a9015003104e,
    spread 5792 73 46 0x8cb4c090011c6b4988,
    spread 5792 97 22 0xc8986600f4438c0a43c8984,
    spread 5792 97 75 0x86a59690d35111a24110c108,
    spread 5792 109 33 0x91e4296cb9112001b511028139,
    spread 5792 109 76 0x10e0109280909545205e9d750a1,
    spread 5792 157 28 0x10a608408464a8682cb142a830043158aa0cd709,
    spread 5792 157 129 0x425a5a33c8045c0941a412c201104524a6021dd,
    spread 5792 181 19 0x1eb464822982c0a9c102b961230464a0170104c404,
    spread 5792 373 269 0xa3909032820440028aa80209b56121080834001c12390d020ac52203b91405c3031b610c86a3ddc57ce8486e03124,
    spread 5792 241 177 0x24bb8405a8498900b15a318910541fce2a46ccd07c90004204e0206d0c12,
    spread 5792 13 8 0xf8,
    spread 5792 193 112 0x1028556662835001a0eedd4a101b808c394801200aa60920c ], [⟨5280,5280,-128,0⟩,⟨6304,5280,0,-128⟩,⟨6304,6304,128,0⟩]⟩

private theorem cell049_rules : rulesOK 5792 cell049 := by decide +kernel
private theorem cell049_0 : piece 5792 cell049 0 724 := by decide +kernel
private theorem cell049_724 : piece 5792 cell049 724 724 := by decide +kernel
private theorem cell049_1448 : piece 5792 cell049 1448 724 := by decide +kernel
private theorem cell049_2172 : piece 5792 cell049 2172 724 := by decide +kernel
private theorem cell049_2896 : piece 5792 cell049 2896 724 := by decide +kernel
private theorem cell049_3620 : piece 5792 cell049 3620 724 := by decide +kernel
private theorem cell049_4344 : piece 5792 cell049 4344 724 := by decide +kernel
private theorem cell049_5068 : piece 5792 cell049 5068 724 := by decide +kernel
private theorem cell049_5792 : piece 5792 cell049 5792 724 := by decide +kernel
private theorem cell049_6516 : piece 5792 cell049 6516 724 := by decide +kernel
private theorem cell049_7240 : piece 5792 cell049 7240 724 := by decide +kernel
private theorem cell049_7964 : piece 5792 cell049 7964 724 := by decide +kernel
private theorem cell049_8688 : piece 5792 cell049 8688 724 := by decide +kernel
private theorem cell049_9412 : piece 5792 cell049 9412 724 := by decide +kernel
private theorem cell049_10136 : piece 5792 cell049 10136 724 := by decide +kernel
private theorem cell049_10860 : piece 5792 cell049 10860 725 := by decide +kernel

theorem cell049_ok : checked radius cell049 = true :=
  boxOK (R:=5792) (by decide +kernel) cell049_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell049_0 cell049_724) (joinPiece (m:=724) (n:=724) cell049_1448 cell049_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell049_2896 cell049_3620) (joinPiece (m:=724) (n:=724) cell049_4344 cell049_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell049_5792 cell049_6516) (joinPiece (m:=724) (n:=724) cell049_7240 cell049_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell049_8688 cell049_9412) (joinPiece (m:=724) (n:=725) cell049_10136 cell049_10860))))

#print axioms cell049_ok

def cell050 : Entry := ⟨19,5,0,
  [ spread 9912 37 6 0x8901984ce,
    spread 9912 37 31 0x8901984ce,
    spread 9912 61 11 0x30084000241b000,
    spread 9912 61 50 0x30084000241b000,
    spread 9912 73 27 0x1a88a420569c0900e64,
    spread 9912 73 46 0x1a88a420569c0900e64,
    spread 9912 97 22 0x8644f0940c708bc0198644c0,
    spread 9912 97 75 0x8644f0940c708bc0198644c0,
    spread 9912 109 33 0x142b0006c3f4e10f081c82662020,
    spread 9912 109 76 0x142b0006c3f4e10f081c82662020,
    spread 9912 157 28 0x12270e89228451904a4d82e3d24c040118069824,
    spread 9912 157 129 0x12270e89228451904a4d82e3d24c040118069824,
    spread 9912 421 29 0x991cc57c1255cb0ca14079348800781023440c37c0d40c0015011848d1840140c0c909841a400426595201830023e20046b84af08,
    spread 9912 193 112 0x1750031323d620c93008c0a209321a94803406a186f0093a0,
    spread 9912 337 148 0x14c07880c840a440d3402f9449452801ec2319a274b386984234485a63083fca920106486002020880c41 ], []⟩

private theorem cell050_rules : rulesOK 9912 cell050 := by decide +kernel
private theorem cell050_0 : piece 9912 cell050 0 619 := by decide +kernel
private theorem cell050_619 : piece 9912 cell050 619 620 := by decide +kernel
private theorem cell050_1239 : piece 9912 cell050 1239 619 := by decide +kernel
private theorem cell050_1858 : piece 9912 cell050 1858 620 := by decide +kernel
private theorem cell050_2478 : piece 9912 cell050 2478 619 := by decide +kernel
private theorem cell050_3097 : piece 9912 cell050 3097 620 := by decide +kernel
private theorem cell050_3717 : piece 9912 cell050 3717 619 := by decide +kernel
private theorem cell050_4336 : piece 9912 cell050 4336 620 := by decide +kernel
private theorem cell050_4956 : piece 9912 cell050 4956 619 := by decide +kernel
private theorem cell050_5575 : piece 9912 cell050 5575 620 := by decide +kernel
private theorem cell050_6195 : piece 9912 cell050 6195 619 := by decide +kernel
private theorem cell050_6814 : piece 9912 cell050 6814 620 := by decide +kernel
private theorem cell050_7434 : piece 9912 cell050 7434 619 := by decide +kernel
private theorem cell050_8053 : piece 9912 cell050 8053 620 := by decide +kernel
private theorem cell050_8673 : piece 9912 cell050 8673 619 := by decide +kernel
private theorem cell050_9292 : piece 9912 cell050 9292 620 := by decide +kernel
private theorem cell050_9912 : piece 9912 cell050 9912 619 := by decide +kernel
private theorem cell050_10531 : piece 9912 cell050 10531 620 := by decide +kernel
private theorem cell050_11151 : piece 9912 cell050 11151 619 := by decide +kernel
private theorem cell050_11770 : piece 9912 cell050 11770 620 := by decide +kernel
private theorem cell050_12390 : piece 9912 cell050 12390 619 := by decide +kernel
private theorem cell050_13009 : piece 9912 cell050 13009 620 := by decide +kernel
private theorem cell050_13629 : piece 9912 cell050 13629 619 := by decide +kernel
private theorem cell050_14248 : piece 9912 cell050 14248 620 := by decide +kernel
private theorem cell050_14868 : piece 9912 cell050 14868 619 := by decide +kernel
private theorem cell050_15487 : piece 9912 cell050 15487 620 := by decide +kernel
private theorem cell050_16107 : piece 9912 cell050 16107 619 := by decide +kernel
private theorem cell050_16726 : piece 9912 cell050 16726 620 := by decide +kernel
private theorem cell050_17346 : piece 9912 cell050 17346 619 := by decide +kernel
private theorem cell050_17965 : piece 9912 cell050 17965 620 := by decide +kernel
private theorem cell050_18585 : piece 9912 cell050 18585 620 := by decide +kernel
private theorem cell050_19205 : piece 9912 cell050 19205 620 := by decide +kernel

theorem cell050_ok : checked radius cell050 = true :=
  boxOK (R:=9912) (by decide +kernel) cell050_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell050_0 cell050_619) (joinPiece (m:=619) (n:=620) cell050_1239 cell050_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell050_2478 cell050_3097) (joinPiece (m:=619) (n:=620) cell050_3717 cell050_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell050_4956 cell050_5575) (joinPiece (m:=619) (n:=620) cell050_6195 cell050_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell050_7434 cell050_8053) (joinPiece (m:=619) (n:=620) cell050_8673 cell050_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell050_9912 cell050_10531) (joinPiece (m:=619) (n:=620) cell050_11151 cell050_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell050_12390 cell050_13009) (joinPiece (m:=619) (n:=620) cell050_13629 cell050_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell050_14868 cell050_15487) (joinPiece (m:=619) (n:=620) cell050_16107 cell050_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell050_17346 cell050_17965) (joinPiece (m:=620) (n:=620) cell050_18585 cell050_19205)))))

#print axioms cell050_ok

end GBCrowdBits.Wide
