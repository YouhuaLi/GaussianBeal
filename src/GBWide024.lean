import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell024 : Entry := ⟨17,6,5,
  [ spread 9912 37 6 0x1846483491,
    spread 9912 37 31 0x4d81019f0,
    spread 9912 61 11 0x1434026619900b0b,
    spread 9912 61 50 0x1235e6eabb821d28,
    spread 9912 73 27 0x4c443d50842378416,
    spread 9912 73 46 0x5497052012051426b3,
    spread 9912 97 22 0x1407003254c01a420e00cdd87,
    spread 9912 97 75 0x846d2e409b600488c919e20,
    spread 9912 109 33 0x4208810b40869280dd12dee0a28,
    spread 9912 109 76 0xb88502b9aa4c07309016d05104,
    spread 9912 157 28 0x187088b9864a0516900261a34c40476809445444,
    spread 9912 157 129 0x34d00010c41284e26b8a490818a85b80c4608eb,
    spread 9912 241 64 0x8064c21c959a8040e27609002901e23220008033c38c0e072ec460881085,
    spread 9912 229 107 0x19a018602948462c7a6b119d224248004208609d9468c0070bd8609500,
    spread 9912 313 25 0x1345049a002050c19584100816c200170d3e56460625e1590400283090dbb7c1500d1327b811900,
    spread 9912 457 348 0x8c82508c026d04f01c32201530614586044982828164cc21a4111a120a1c411c492249a8070238e326e1c1c8a0a34ee04102b2639085905d00,
    spread 9912 457 109 0x8007564e901898b93922c906037a000a1902c001112a05121a1504f4c012138c02426097d9a464121c5cd9c0246074910ca00f640da810e08 ], []⟩

private theorem cell024_rules : rulesOK 9912 cell024 := by decide +kernel
private theorem cell024_0 : piece 9912 cell024 0 619 := by decide +kernel
private theorem cell024_619 : piece 9912 cell024 619 620 := by decide +kernel
private theorem cell024_1239 : piece 9912 cell024 1239 619 := by decide +kernel
private theorem cell024_1858 : piece 9912 cell024 1858 620 := by decide +kernel
private theorem cell024_2478 : piece 9912 cell024 2478 619 := by decide +kernel
private theorem cell024_3097 : piece 9912 cell024 3097 620 := by decide +kernel
private theorem cell024_3717 : piece 9912 cell024 3717 619 := by decide +kernel
private theorem cell024_4336 : piece 9912 cell024 4336 620 := by decide +kernel
private theorem cell024_4956 : piece 9912 cell024 4956 619 := by decide +kernel
private theorem cell024_5575 : piece 9912 cell024 5575 620 := by decide +kernel
private theorem cell024_6195 : piece 9912 cell024 6195 619 := by decide +kernel
private theorem cell024_6814 : piece 9912 cell024 6814 620 := by decide +kernel
private theorem cell024_7434 : piece 9912 cell024 7434 619 := by decide +kernel
private theorem cell024_8053 : piece 9912 cell024 8053 620 := by decide +kernel
private theorem cell024_8673 : piece 9912 cell024 8673 619 := by decide +kernel
private theorem cell024_9292 : piece 9912 cell024 9292 620 := by decide +kernel
private theorem cell024_9912 : piece 9912 cell024 9912 619 := by decide +kernel
private theorem cell024_10531 : piece 9912 cell024 10531 620 := by decide +kernel
private theorem cell024_11151 : piece 9912 cell024 11151 619 := by decide +kernel
private theorem cell024_11770 : piece 9912 cell024 11770 620 := by decide +kernel
private theorem cell024_12390 : piece 9912 cell024 12390 619 := by decide +kernel
private theorem cell024_13009 : piece 9912 cell024 13009 620 := by decide +kernel
private theorem cell024_13629 : piece 9912 cell024 13629 619 := by decide +kernel
private theorem cell024_14248 : piece 9912 cell024 14248 620 := by decide +kernel
private theorem cell024_14868 : piece 9912 cell024 14868 619 := by decide +kernel
private theorem cell024_15487 : piece 9912 cell024 15487 620 := by decide +kernel
private theorem cell024_16107 : piece 9912 cell024 16107 619 := by decide +kernel
private theorem cell024_16726 : piece 9912 cell024 16726 620 := by decide +kernel
private theorem cell024_17346 : piece 9912 cell024 17346 619 := by decide +kernel
private theorem cell024_17965 : piece 9912 cell024 17965 620 := by decide +kernel
private theorem cell024_18585 : piece 9912 cell024 18585 620 := by decide +kernel
private theorem cell024_19205 : piece 9912 cell024 19205 620 := by decide +kernel

theorem cell024_ok : checked radius cell024 = true :=
  boxOK (R:=9912) (by decide +kernel) cell024_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell024_0 cell024_619) (joinPiece (m:=619) (n:=620) cell024_1239 cell024_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell024_2478 cell024_3097) (joinPiece (m:=619) (n:=620) cell024_3717 cell024_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell024_4956 cell024_5575) (joinPiece (m:=619) (n:=620) cell024_6195 cell024_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell024_7434 cell024_8053) (joinPiece (m:=619) (n:=620) cell024_8673 cell024_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell024_9912 cell024_10531) (joinPiece (m:=619) (n:=620) cell024_11151 cell024_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell024_12390 cell024_13009) (joinPiece (m:=619) (n:=620) cell024_13629 cell024_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell024_14868 cell024_15487) (joinPiece (m:=619) (n:=620) cell024_16107 cell024_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell024_17346 cell024_17965) (joinPiece (m:=620) (n:=620) cell024_18585 cell024_19205)))))

#print axioms cell024_ok

def cell025 : Entry := ⟨17,6,6,
  [ spread 5792 37 6 0x166a89010c,
    spread 5792 37 31 0xc078c8c60,
    spread 5792 61 11 0x360f010084931,
    spread 5792 61 50 0xc40080ca0320643,
    spread 5792 73 27 0x702419e8c44028aa07,
    spread 5792 73 46 0x1b44102650b840e4581,
    spread 5792 97 22 0x1744b5223802140400d72063a,
    spread 5792 97 75 0xa1380ca422c1a824c2c26e02,
    spread 5792 109 33 0xa425c3028869d0d0aac2f500010,
    spread 5792 109 76 0x8a04cc52825688b902921a1e024,
    spread 5792 157 28 0xa4e04524d995a2380a0893a2e0c0ac210c09410,
    spread 5792 157 129 0x1881e6980c11708440083901311a28cc024d3792,
    spread 5792 421 29 0x1205c042420983c42000103002ba0d092da040902085808109020000195891861e90b84280921100255408ce78900010062a020304,
    spread 5792 457 109 0x2441a06a8780689ac7060c47aa305389901e81d030508204a20cbe60442e2365e399481e82010049000f81119054025268a10a30223a3502a0,
    spread 5792 409 266 0x203603b20065f1c80a0a380898f6a29012a14130c101308a40588092b830e1c089982904f08056063888c266245b00181e17aa,
    spread 5792 13 5 0x1628 ], []⟩

private theorem cell025_rules : rulesOK 5792 cell025 := by decide +kernel
private theorem cell025_0 : piece 5792 cell025 0 724 := by decide +kernel
private theorem cell025_724 : piece 5792 cell025 724 724 := by decide +kernel
private theorem cell025_1448 : piece 5792 cell025 1448 724 := by decide +kernel
private theorem cell025_2172 : piece 5792 cell025 2172 724 := by decide +kernel
private theorem cell025_2896 : piece 5792 cell025 2896 724 := by decide +kernel
private theorem cell025_3620 : piece 5792 cell025 3620 724 := by decide +kernel
private theorem cell025_4344 : piece 5792 cell025 4344 724 := by decide +kernel
private theorem cell025_5068 : piece 5792 cell025 5068 724 := by decide +kernel
private theorem cell025_5792 : piece 5792 cell025 5792 724 := by decide +kernel
private theorem cell025_6516 : piece 5792 cell025 6516 724 := by decide +kernel
private theorem cell025_7240 : piece 5792 cell025 7240 724 := by decide +kernel
private theorem cell025_7964 : piece 5792 cell025 7964 724 := by decide +kernel
private theorem cell025_8688 : piece 5792 cell025 8688 724 := by decide +kernel
private theorem cell025_9412 : piece 5792 cell025 9412 724 := by decide +kernel
private theorem cell025_10136 : piece 5792 cell025 10136 724 := by decide +kernel
private theorem cell025_10860 : piece 5792 cell025 10860 725 := by decide +kernel

theorem cell025_ok : checked radius cell025 = true :=
  boxOK (R:=5792) (by decide +kernel) cell025_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell025_0 cell025_724) (joinPiece (m:=724) (n:=724) cell025_1448 cell025_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell025_2896 cell025_3620) (joinPiece (m:=724) (n:=724) cell025_4344 cell025_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell025_5792 cell025_6516) (joinPiece (m:=724) (n:=724) cell025_7240 cell025_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell025_8688 cell025_9412) (joinPiece (m:=724) (n:=725) cell025_10136 cell025_10860))))

#print axioms cell025_ok

def cell026 : Entry := ⟨17,7,0,
  [ spread 9912 37 6 0xc078c8c60,
    spread 9912 37 31 0xc078c8c60,
    spread 9912 61 11 0x163ff6974f98523a,
    spread 9912 61 50 0x163ff6974f98523a,
    spread 9912 73 27 0x4c8100711530039f25,
    spread 9912 73 46 0x4c8100711530039f25,
    spread 9912 97 22 0x11e624c44801b6409d2d8840,
    spread 9912 97 75 0x11e624c44801b6409d2d8840,
    spread 9912 109 33 0x18601f08d1c0922a24014f4a6180,
    spread 9912 109 76 0x18601f08d1c0922a24014f4a6180,
    spread 9912 157 28 0xc0aa9a231093924090e248d6301d98000308e0d,
    spread 9912 157 129 0xc0aa9a231093924090e248d6301d98000308e0d,
    spread 9912 313 25 0xc5388162904b8d10120600138023038601e93000b43b8fb08407024053b0cf2387a970043c05,
    spread 9912 193 112 0x2423008c482430668a42c2082874a1bb1405a85ac511bc40,
    spread 9912 277 60 0xc6894880428293410e0837650901de10e006310700093173986b0484b141bce10250,
    spread 9912 229 122 0x1123942514e02d54d116c922000ca0242208cd011884832abd9301b140,
    spread 9912 457 109 0x9261214440cd940988715b49102c0af14d0208041284c25cd363847b660b0d3038078e1b4004a018409806058463624280d014130130147a24,
    spread 9912 181 19 0x1d2114a1c40c99a607084a106d61888d8ae501240444f3 ], []⟩

private theorem cell026_rules : rulesOK 9912 cell026 := by decide +kernel
private theorem cell026_0 : piece 9912 cell026 0 619 := by decide +kernel
private theorem cell026_619 : piece 9912 cell026 619 620 := by decide +kernel
private theorem cell026_1239 : piece 9912 cell026 1239 619 := by decide +kernel
private theorem cell026_1858 : piece 9912 cell026 1858 620 := by decide +kernel
private theorem cell026_2478 : piece 9912 cell026 2478 619 := by decide +kernel
private theorem cell026_3097 : piece 9912 cell026 3097 620 := by decide +kernel
private theorem cell026_3717 : piece 9912 cell026 3717 619 := by decide +kernel
private theorem cell026_4336 : piece 9912 cell026 4336 620 := by decide +kernel
private theorem cell026_4956 : piece 9912 cell026 4956 619 := by decide +kernel
private theorem cell026_5575 : piece 9912 cell026 5575 620 := by decide +kernel
private theorem cell026_6195 : piece 9912 cell026 6195 619 := by decide +kernel
private theorem cell026_6814 : piece 9912 cell026 6814 620 := by decide +kernel
private theorem cell026_7434 : piece 9912 cell026 7434 619 := by decide +kernel
private theorem cell026_8053 : piece 9912 cell026 8053 620 := by decide +kernel
private theorem cell026_8673 : piece 9912 cell026 8673 619 := by decide +kernel
private theorem cell026_9292 : piece 9912 cell026 9292 620 := by decide +kernel
private theorem cell026_9912 : piece 9912 cell026 9912 619 := by decide +kernel
private theorem cell026_10531 : piece 9912 cell026 10531 620 := by decide +kernel
private theorem cell026_11151 : piece 9912 cell026 11151 619 := by decide +kernel
private theorem cell026_11770 : piece 9912 cell026 11770 620 := by decide +kernel
private theorem cell026_12390 : piece 9912 cell026 12390 619 := by decide +kernel
private theorem cell026_13009 : piece 9912 cell026 13009 620 := by decide +kernel
private theorem cell026_13629 : piece 9912 cell026 13629 619 := by decide +kernel
private theorem cell026_14248 : piece 9912 cell026 14248 620 := by decide +kernel
private theorem cell026_14868 : piece 9912 cell026 14868 619 := by decide +kernel
private theorem cell026_15487 : piece 9912 cell026 15487 620 := by decide +kernel
private theorem cell026_16107 : piece 9912 cell026 16107 619 := by decide +kernel
private theorem cell026_16726 : piece 9912 cell026 16726 620 := by decide +kernel
private theorem cell026_17346 : piece 9912 cell026 17346 619 := by decide +kernel
private theorem cell026_17965 : piece 9912 cell026 17965 620 := by decide +kernel
private theorem cell026_18585 : piece 9912 cell026 18585 620 := by decide +kernel
private theorem cell026_19205 : piece 9912 cell026 19205 620 := by decide +kernel

theorem cell026_ok : checked radius cell026 = true :=
  boxOK (R:=9912) (by decide +kernel) cell026_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell026_0 cell026_619) (joinPiece (m:=619) (n:=620) cell026_1239 cell026_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell026_2478 cell026_3097) (joinPiece (m:=619) (n:=620) cell026_3717 cell026_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell026_4956 cell026_5575) (joinPiece (m:=619) (n:=620) cell026_6195 cell026_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell026_7434 cell026_8053) (joinPiece (m:=619) (n:=620) cell026_8673 cell026_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell026_9912 cell026_10531) (joinPiece (m:=619) (n:=620) cell026_11151 cell026_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell026_12390 cell026_13009) (joinPiece (m:=619) (n:=620) cell026_13629 cell026_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell026_14868 cell026_15487) (joinPiece (m:=619) (n:=620) cell026_16107 cell026_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell026_17346 cell026_17965) (joinPiece (m:=620) (n:=620) cell026_18585 cell026_19205)))))

#print axioms cell026_ok

end GBCrowdBits.Wide
