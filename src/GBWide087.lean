import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell087 : Entry := ⟨37,2,0,
  [ spread 5792 37 6 0x6d5c14012,
    spread 5792 37 31 0x6d5c14012,
    spread 5792 61 11 0x1816188a047a4a4,
    spread 5792 61 50 0x1816188a047a4a4,
    spread 5792 73 27 0x102910511cc8158921e,
    spread 5792 73 46 0x102910511cc8158921e,
    spread 5792 97 22 0x8c98481f22391209c2050a92,
    spread 5792 97 75 0x8c98481f22391209c2050a92,
    spread 5792 109 33 0xf5128432248cc8008a001c055bb,
    spread 5792 109 76 0xf5128432248cc8008a001c055bb,
    spread 5792 157 28 0x648d4009008ca0c70851bd4d98013400a28846f,
    spread 5792 157 129 0x648d4009008ca0c70851bd4d98013400a28846f,
    spread 5792 373 104 0x8e584e809cb812919238846120a8a30d8d1d210d85e01c22224a1210c1d40a060681470963458a4006c41719a00,
    spread 5792 409 266 0xe480d88e28df1c8ca2b351b2ba89800043009905081001049b12a202a90bad20106d40d10af111ab5824a48496620408608100,
    spread 5792 181 162 0xe2919002014c078490386375814a4ae808e0895ca245e,
    spread 5792 373 269 0x8e584e809cb812919238846120a8a30d8d1d210d85e01c22224a1210c1d40a060681470963458a4006c41719a00 ], []⟩

private theorem cell087_rules : rulesOK 5792 cell087 := by decide +kernel
private theorem cell087_0 : piece 5792 cell087 0 724 := by decide +kernel
private theorem cell087_724 : piece 5792 cell087 724 724 := by decide +kernel
private theorem cell087_1448 : piece 5792 cell087 1448 724 := by decide +kernel
private theorem cell087_2172 : piece 5792 cell087 2172 724 := by decide +kernel
private theorem cell087_2896 : piece 5792 cell087 2896 724 := by decide +kernel
private theorem cell087_3620 : piece 5792 cell087 3620 724 := by decide +kernel
private theorem cell087_4344 : piece 5792 cell087 4344 724 := by decide +kernel
private theorem cell087_5068 : piece 5792 cell087 5068 724 := by decide +kernel
private theorem cell087_5792 : piece 5792 cell087 5792 724 := by decide +kernel
private theorem cell087_6516 : piece 5792 cell087 6516 724 := by decide +kernel
private theorem cell087_7240 : piece 5792 cell087 7240 724 := by decide +kernel
private theorem cell087_7964 : piece 5792 cell087 7964 724 := by decide +kernel
private theorem cell087_8688 : piece 5792 cell087 8688 724 := by decide +kernel
private theorem cell087_9412 : piece 5792 cell087 9412 724 := by decide +kernel
private theorem cell087_10136 : piece 5792 cell087 10136 724 := by decide +kernel
private theorem cell087_10860 : piece 5792 cell087 10860 725 := by decide +kernel

theorem cell087_ok : checked radius cell087 = true :=
  boxOK (R:=5792) (by decide +kernel) cell087_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell087_0 cell087_724) (joinPiece (m:=724) (n:=724) cell087_1448 cell087_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell087_2896 cell087_3620) (joinPiece (m:=724) (n:=724) cell087_4344 cell087_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell087_5792 cell087_6516) (joinPiece (m:=724) (n:=724) cell087_7240 cell087_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell087_8688 cell087_9412) (joinPiece (m:=724) (n:=725) cell087_10136 cell087_10860))))

#print axioms cell087_ok

def cell088 : Entry := ⟨37,2,1,
  [ spread 9912 37 6 0x4a19a3281,
    spread 9912 37 31 0x52b1b54,
    spread 9912 61 11 0x32df48be7c3b420,
    spread 9912 61 50 0x2adf58be78614a5,
    spread 9912 73 27 0xb805c9018a78740282,
    spread 9912 73 46 0x1c41a02ba1528501258,
    spread 9912 97 22 0xaa12062080610d495e413ab0,
    spread 9912 97 75 0x5a0528ce1c23cb06084c0809,
    spread 9912 109 33 0x2a62200527899c800c785549504,
    spread 9912 109 76 0x18601f08d1c0922a24014f4a6180,
    spread 9912 157 28 0xf43000ba5a30b4406c05858a80610d185154304,
    spread 9912 157 129 0x127b2c900cc51623202704008843a20c0659e046,
    spread 9912 181 19 0x108600080118823408400081021a000900448000010302,
    spread 9912 421 392 0x1158021bc65c930e08b0398252041840030634465e022120887a11001349c00250230040a101d440322090204a5f0d9471042cb059,
    spread 9912 193 112 0x11002a751ca1cc1c4090d5f20e8a5820c2008990811082a1e,
    spread 9912 397 63 0xd430018821f0cc010034817e302fa8104219c8b942e946c15a060a4988816504213a9515aae0590092002902c189e012811,
    spread 9912 181 162 0x11ca10111c34008c0943c06128e687012106a90ca1804 ], []⟩

private theorem cell088_rules : rulesOK 9912 cell088 := by decide +kernel
private theorem cell088_0 : piece 9912 cell088 0 619 := by decide +kernel
private theorem cell088_619 : piece 9912 cell088 619 620 := by decide +kernel
private theorem cell088_1239 : piece 9912 cell088 1239 619 := by decide +kernel
private theorem cell088_1858 : piece 9912 cell088 1858 620 := by decide +kernel
private theorem cell088_2478 : piece 9912 cell088 2478 619 := by decide +kernel
private theorem cell088_3097 : piece 9912 cell088 3097 620 := by decide +kernel
private theorem cell088_3717 : piece 9912 cell088 3717 619 := by decide +kernel
private theorem cell088_4336 : piece 9912 cell088 4336 620 := by decide +kernel
private theorem cell088_4956 : piece 9912 cell088 4956 619 := by decide +kernel
private theorem cell088_5575 : piece 9912 cell088 5575 620 := by decide +kernel
private theorem cell088_6195 : piece 9912 cell088 6195 619 := by decide +kernel
private theorem cell088_6814 : piece 9912 cell088 6814 620 := by decide +kernel
private theorem cell088_7434 : piece 9912 cell088 7434 619 := by decide +kernel
private theorem cell088_8053 : piece 9912 cell088 8053 620 := by decide +kernel
private theorem cell088_8673 : piece 9912 cell088 8673 619 := by decide +kernel
private theorem cell088_9292 : piece 9912 cell088 9292 620 := by decide +kernel
private theorem cell088_9912 : piece 9912 cell088 9912 619 := by decide +kernel
private theorem cell088_10531 : piece 9912 cell088 10531 620 := by decide +kernel
private theorem cell088_11151 : piece 9912 cell088 11151 619 := by decide +kernel
private theorem cell088_11770 : piece 9912 cell088 11770 620 := by decide +kernel
private theorem cell088_12390 : piece 9912 cell088 12390 619 := by decide +kernel
private theorem cell088_13009 : piece 9912 cell088 13009 620 := by decide +kernel
private theorem cell088_13629 : piece 9912 cell088 13629 619 := by decide +kernel
private theorem cell088_14248 : piece 9912 cell088 14248 620 := by decide +kernel
private theorem cell088_14868 : piece 9912 cell088 14868 619 := by decide +kernel
private theorem cell088_15487 : piece 9912 cell088 15487 620 := by decide +kernel
private theorem cell088_16107 : piece 9912 cell088 16107 619 := by decide +kernel
private theorem cell088_16726 : piece 9912 cell088 16726 620 := by decide +kernel
private theorem cell088_17346 : piece 9912 cell088 17346 619 := by decide +kernel
private theorem cell088_17965 : piece 9912 cell088 17965 620 := by decide +kernel
private theorem cell088_18585 : piece 9912 cell088 18585 620 := by decide +kernel
private theorem cell088_19205 : piece 9912 cell088 19205 620 := by decide +kernel

theorem cell088_ok : checked radius cell088 = true :=
  boxOK (R:=9912) (by decide +kernel) cell088_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell088_0 cell088_619) (joinPiece (m:=619) (n:=620) cell088_1239 cell088_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell088_2478 cell088_3097) (joinPiece (m:=619) (n:=620) cell088_3717 cell088_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell088_4956 cell088_5575) (joinPiece (m:=619) (n:=620) cell088_6195 cell088_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell088_7434 cell088_8053) (joinPiece (m:=619) (n:=620) cell088_8673 cell088_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell088_9912 cell088_10531) (joinPiece (m:=619) (n:=620) cell088_11151 cell088_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell088_12390 cell088_13009) (joinPiece (m:=619) (n:=620) cell088_13629 cell088_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell088_14868 cell088_15487) (joinPiece (m:=619) (n:=620) cell088_16107 cell088_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell088_17346 cell088_17965) (joinPiece (m:=620) (n:=620) cell088_18585 cell088_19205)))))

#print axioms cell088_ok

def cell089 : Entry := ⟨41,1,1,
  [ spread 5792 37 6 0x11148621a6,
    spread 5792 37 31 0x3e60206c8,
    spread 5792 61 11 0x3609000084030,
    spread 5792 61 50 0x8400808a0220440,
    spread 5792 73 27 0x464b58e200240cb4c4,
    spread 5792 73 46 0x1c823002a0256786524,
    spread 5792 97 22 0x1049b0c150690480ca766a028,
    spread 5792 97 75 0x1521c000027c8820195f244ea,
    spread 5792 109 33 0x72050222b600122274da509e241,
    spread 5792 109 76 0x10e0109280909545205e9d750a1,
    spread 5792 157 28 0xcde40442681d92e467020e4c81bc620212003,
    spread 5792 157 129 0xb845268b003f88028840c22c50054b45bd40a1,
    spread 5792 373 104 0x1d40c0938e2780428000034448bc9a34181a030f5f0558249a4465ac50458813c3a08ad811b000f984840801804462,
    spread 5792 13 8 0x7c0,
    spread 5792 181 162 0x10106ef66e58a0357809804b907023091144150b349006 ], []⟩

private theorem cell089_rules : rulesOK 5792 cell089 := by decide +kernel
private theorem cell089_0 : piece 5792 cell089 0 724 := by decide +kernel
private theorem cell089_724 : piece 5792 cell089 724 724 := by decide +kernel
private theorem cell089_1448 : piece 5792 cell089 1448 724 := by decide +kernel
private theorem cell089_2172 : piece 5792 cell089 2172 724 := by decide +kernel
private theorem cell089_2896 : piece 5792 cell089 2896 724 := by decide +kernel
private theorem cell089_3620 : piece 5792 cell089 3620 724 := by decide +kernel
private theorem cell089_4344 : piece 5792 cell089 4344 724 := by decide +kernel
private theorem cell089_5068 : piece 5792 cell089 5068 724 := by decide +kernel
private theorem cell089_5792 : piece 5792 cell089 5792 724 := by decide +kernel
private theorem cell089_6516 : piece 5792 cell089 6516 724 := by decide +kernel
private theorem cell089_7240 : piece 5792 cell089 7240 724 := by decide +kernel
private theorem cell089_7964 : piece 5792 cell089 7964 724 := by decide +kernel
private theorem cell089_8688 : piece 5792 cell089 8688 724 := by decide +kernel
private theorem cell089_9412 : piece 5792 cell089 9412 724 := by decide +kernel
private theorem cell089_10136 : piece 5792 cell089 10136 724 := by decide +kernel
private theorem cell089_10860 : piece 5792 cell089 10860 725 := by decide +kernel

theorem cell089_ok : checked radius cell089 = true :=
  boxOK (R:=5792) (by decide +kernel) cell089_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell089_0 cell089_724) (joinPiece (m:=724) (n:=724) cell089_1448 cell089_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell089_2896 cell089_3620) (joinPiece (m:=724) (n:=724) cell089_4344 cell089_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell089_5792 cell089_6516) (joinPiece (m:=724) (n:=724) cell089_7240 cell089_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell089_8688 cell089_9412) (joinPiece (m:=724) (n:=725) cell089_10136 cell089_10860))))

#print axioms cell089_ok

end GBCrowdBits.Wide
