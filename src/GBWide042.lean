import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell042 : Entry := ⟨19,3,1,
  [ spread 5792 37 6 0x11148621a6,
    spread 5792 37 31 0x95881b700,
    spread 5792 61 11 0x303e4f01249f930,
    spread 5792 61 50 0xd4168e41071ab63,
    spread 5792 73 27 0x5497052012051426b3,
    spread 5792 73 46 0x902007c8281952709d,
    spread 5792 97 22 0xd8030c6b1a20428e56e842,
    spread 5792 97 75 0x10b3a80a26394804c21cb1009,
    spread 5792 109 33 0x4c01f54806291d0981301b90618,
    spread 5792 109 76 0x1131ad0f0004a082c6a6884562c0,
    spread 5792 157 28 0x187088b9864a0516900261a34c40476809445444,
    spread 5792 157 129 0x7810630012110ac0112a0e925fd41da02125d8,
    spread 5792 421 392 0x14460006d080008a021520146810960810600882510c00608688a21a05280082010100c011a0a42dfa0442002cc3b5f83004944120,
    spread 5792 433 254 0x4064cd0eb1116558e416a0891a28a60c91e0a0838629840a300d3165c52e3274030114065b5038010528410020a982860821bc415504,
    spread 5792 349 213 0x612003462db5a1054c000853322205e90c00c7804b8693642e61ad086c4622c2225ac290400888585b22201,
    spread 5792 313 288 0xc6d6842408200a002ec0208c14d321201889044025d2e498188abc0aa387a9ac9b294024186948 ], []⟩

private theorem cell042_rules : rulesOK 5792 cell042 := by decide +kernel
private theorem cell042_0 : piece 5792 cell042 0 724 := by decide +kernel
private theorem cell042_724 : piece 5792 cell042 724 724 := by decide +kernel
private theorem cell042_1448 : piece 5792 cell042 1448 724 := by decide +kernel
private theorem cell042_2172 : piece 5792 cell042 2172 724 := by decide +kernel
private theorem cell042_2896 : piece 5792 cell042 2896 724 := by decide +kernel
private theorem cell042_3620 : piece 5792 cell042 3620 724 := by decide +kernel
private theorem cell042_4344 : piece 5792 cell042 4344 724 := by decide +kernel
private theorem cell042_5068 : piece 5792 cell042 5068 724 := by decide +kernel
private theorem cell042_5792 : piece 5792 cell042 5792 724 := by decide +kernel
private theorem cell042_6516 : piece 5792 cell042 6516 724 := by decide +kernel
private theorem cell042_7240 : piece 5792 cell042 7240 724 := by decide +kernel
private theorem cell042_7964 : piece 5792 cell042 7964 724 := by decide +kernel
private theorem cell042_8688 : piece 5792 cell042 8688 724 := by decide +kernel
private theorem cell042_9412 : piece 5792 cell042 9412 724 := by decide +kernel
private theorem cell042_10136 : piece 5792 cell042 10136 724 := by decide +kernel
private theorem cell042_10860 : piece 5792 cell042 10860 725 := by decide +kernel

theorem cell042_ok : checked radius cell042 = true :=
  boxOK (R:=5792) (by decide +kernel) cell042_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell042_0 cell042_724) (joinPiece (m:=724) (n:=724) cell042_1448 cell042_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell042_2896 cell042_3620) (joinPiece (m:=724) (n:=724) cell042_4344 cell042_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell042_5792 cell042_6516) (joinPiece (m:=724) (n:=724) cell042_7240 cell042_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell042_8688 cell042_9412) (joinPiece (m:=724) (n:=725) cell042_10136 cell042_10860))))

#print axioms cell042_ok

def cell043 : Entry := ⟨19,3,2,
  [ spread 9912 37 6 0x166a89010c,
    spread 9912 37 31 0x1961184a22,
    spread 9912 61 11 0x425608601900222,
    spread 9912 61 50 0x403609400184232,
    spread 9912 73 27 0x5d5914001caa845302,
    spread 9912 73 46 0x1b44102650b840e4581,
    spread 9912 97 22 0x10048183d840972286bb10125,
    spread 9912 97 75 0x114a91488381810b08e0db098,
    spread 9912 109 33 0xd20e0887064d04422382aa7862,
    spread 9912 109 76 0x41884322a33a49aa60009720623,
    spread 9912 157 28 0x10ea08ec82c1c328a1ed008d4400124031851d9,
    spread 9912 157 129 0x1a89222b20a184281e54479334a8804e8007040a,
    spread 9912 181 19 0x44d64e822001b0880048000001000100120a300000,
    spread 9912 373 104 0x8508e94654449520250b0055a207084423732b18821094814a0fe031a24eb6300b0480080da3a74a440e1a0015092,
    spread 9912 349 136 0x10c97a80c45e00aac8894a5c5902c1c1a37205000805c2c2e060a2024003832644e93451203dce06c5200220,
    spread 9912 13 5 0x1123 ], []⟩

private theorem cell043_rules : rulesOK 9912 cell043 := by decide +kernel
private theorem cell043_0 : piece 9912 cell043 0 619 := by decide +kernel
private theorem cell043_619 : piece 9912 cell043 619 620 := by decide +kernel
private theorem cell043_1239 : piece 9912 cell043 1239 619 := by decide +kernel
private theorem cell043_1858 : piece 9912 cell043 1858 620 := by decide +kernel
private theorem cell043_2478 : piece 9912 cell043 2478 619 := by decide +kernel
private theorem cell043_3097 : piece 9912 cell043 3097 620 := by decide +kernel
private theorem cell043_3717 : piece 9912 cell043 3717 619 := by decide +kernel
private theorem cell043_4336 : piece 9912 cell043 4336 620 := by decide +kernel
private theorem cell043_4956 : piece 9912 cell043 4956 619 := by decide +kernel
private theorem cell043_5575 : piece 9912 cell043 5575 620 := by decide +kernel
private theorem cell043_6195 : piece 9912 cell043 6195 619 := by decide +kernel
private theorem cell043_6814 : piece 9912 cell043 6814 620 := by decide +kernel
private theorem cell043_7434 : piece 9912 cell043 7434 619 := by decide +kernel
private theorem cell043_8053 : piece 9912 cell043 8053 620 := by decide +kernel
private theorem cell043_8673 : piece 9912 cell043 8673 619 := by decide +kernel
private theorem cell043_9292 : piece 9912 cell043 9292 620 := by decide +kernel
private theorem cell043_9912 : piece 9912 cell043 9912 619 := by decide +kernel
private theorem cell043_10531 : piece 9912 cell043 10531 620 := by decide +kernel
private theorem cell043_11151 : piece 9912 cell043 11151 619 := by decide +kernel
private theorem cell043_11770 : piece 9912 cell043 11770 620 := by decide +kernel
private theorem cell043_12390 : piece 9912 cell043 12390 619 := by decide +kernel
private theorem cell043_13009 : piece 9912 cell043 13009 620 := by decide +kernel
private theorem cell043_13629 : piece 9912 cell043 13629 619 := by decide +kernel
private theorem cell043_14248 : piece 9912 cell043 14248 620 := by decide +kernel
private theorem cell043_14868 : piece 9912 cell043 14868 619 := by decide +kernel
private theorem cell043_15487 : piece 9912 cell043 15487 620 := by decide +kernel
private theorem cell043_16107 : piece 9912 cell043 16107 619 := by decide +kernel
private theorem cell043_16726 : piece 9912 cell043 16726 620 := by decide +kernel
private theorem cell043_17346 : piece 9912 cell043 17346 619 := by decide +kernel
private theorem cell043_17965 : piece 9912 cell043 17965 620 := by decide +kernel
private theorem cell043_18585 : piece 9912 cell043 18585 620 := by decide +kernel
private theorem cell043_19205 : piece 9912 cell043 19205 620 := by decide +kernel

theorem cell043_ok : checked radius cell043 = true :=
  boxOK (R:=9912) (by decide +kernel) cell043_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell043_0 cell043_619) (joinPiece (m:=619) (n:=620) cell043_1239 cell043_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell043_2478 cell043_3097) (joinPiece (m:=619) (n:=620) cell043_3717 cell043_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell043_4956 cell043_5575) (joinPiece (m:=619) (n:=620) cell043_6195 cell043_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell043_7434 cell043_8053) (joinPiece (m:=619) (n:=620) cell043_8673 cell043_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell043_9912 cell043_10531) (joinPiece (m:=619) (n:=620) cell043_11151 cell043_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell043_12390 cell043_13009) (joinPiece (m:=619) (n:=620) cell043_13629 cell043_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell043_14868 cell043_15487) (joinPiece (m:=619) (n:=620) cell043_16107 cell043_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell043_17346 cell043_17965) (joinPiece (m:=620) (n:=620) cell043_18585 cell043_19205)))))

#print axioms cell043_ok

def cell044 : Entry := ⟨19,3,3,
  [ spread 5792 37 6 0x18c4c780c,
    spread 5792 37 31 0xc2024559a,
    spread 5792 61 11 0x111002601841a908,
    spread 5792 61 50 0x18740a0209a00048,
    spread 5792 73 27 0xa0764c40e4214902f0,
    spread 5792 73 46 0x99c0240e5a81094456,
    spread 5792 97 22 0x5a0528ce1c23cb06084c0809,
    spread 5792 97 75 0x1407003254c01a420e00cdd87,
    spread 5792 109 33 0x250613314379b200460903d3a00,
    spread 5792 109 76 0x9435045c4610296969051460162,
    spread 5792 157 28 0x116c4f29f5160a600920ec05980806e844890040,
    spread 5792 157 129 0x40804616ce705144042412aa9a4174c307e844,
    spread 5792 421 29 0x17d03131a8e0a4908b90468110210a112008e82f050084218ac08c183040c01c049200ac00022d8914011041c98085a4b310a280,
    spread 5792 277 217 0x60068802b0218430b05b02509881228453a63432800378790d584a21c8d509044d692,
    spread 5792 193 112 0x7b2248c10664358823062b68018a0fb37155130004028408,
    spread 5792 181 19 0x479acc266e74409e09db40a5080b0109100224f221854 ], []⟩

private theorem cell044_rules : rulesOK 5792 cell044 := by decide +kernel
private theorem cell044_0 : piece 5792 cell044 0 724 := by decide +kernel
private theorem cell044_724 : piece 5792 cell044 724 724 := by decide +kernel
private theorem cell044_1448 : piece 5792 cell044 1448 724 := by decide +kernel
private theorem cell044_2172 : piece 5792 cell044 2172 724 := by decide +kernel
private theorem cell044_2896 : piece 5792 cell044 2896 724 := by decide +kernel
private theorem cell044_3620 : piece 5792 cell044 3620 724 := by decide +kernel
private theorem cell044_4344 : piece 5792 cell044 4344 724 := by decide +kernel
private theorem cell044_5068 : piece 5792 cell044 5068 724 := by decide +kernel
private theorem cell044_5792 : piece 5792 cell044 5792 724 := by decide +kernel
private theorem cell044_6516 : piece 5792 cell044 6516 724 := by decide +kernel
private theorem cell044_7240 : piece 5792 cell044 7240 724 := by decide +kernel
private theorem cell044_7964 : piece 5792 cell044 7964 724 := by decide +kernel
private theorem cell044_8688 : piece 5792 cell044 8688 724 := by decide +kernel
private theorem cell044_9412 : piece 5792 cell044 9412 724 := by decide +kernel
private theorem cell044_10136 : piece 5792 cell044 10136 724 := by decide +kernel
private theorem cell044_10860 : piece 5792 cell044 10860 725 := by decide +kernel

theorem cell044_ok : checked radius cell044 = true :=
  boxOK (R:=5792) (by decide +kernel) cell044_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell044_0 cell044_724) (joinPiece (m:=724) (n:=724) cell044_1448 cell044_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell044_2896 cell044_3620) (joinPiece (m:=724) (n:=724) cell044_4344 cell044_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell044_5792 cell044_6516) (joinPiece (m:=724) (n:=724) cell044_7240 cell044_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell044_8688 cell044_9412) (joinPiece (m:=724) (n:=725) cell044_10136 cell044_10860))))

#print axioms cell044_ok

end GBCrowdBits.Wide
