import GBWideRoot

namespace GBCrowdBits.Wide
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 96000
set_option exponentiation.threshold 60000
set_option Elab.async false


def cell054 : Entry := ⟨19,5,4,
  [ spread 9912 37 6 0x4a19a3281,
    spread 9912 37 31 0x90ad34890,
    spread 9912 61 11 0x680850402141286,
    spread 9912 61 50 0x22c940347801000,
    spread 9912 73 27 0xc211e4809112ce3230,
    spread 9912 73 46 0x13590a281201283a4a9,
    spread 9912 97 22 0x1336c8205ce91138c11220030,
    spread 9912 97 75 0x83184ac267800185c7168114,
    spread 9912 109 33 0xc5a41ea0dc89810a95809065200,
    spread 9912 109 76 0x1900407e1b41c37420354070009a,
    spread 9912 157 28 0x165841b0ca0414a46040130106921972ad4b8904,
    spread 9912 157 129 0x13089c44a80812411f517088e11448211a43c684,
    spread 9912 181 162 0x8820002834008a0b635208084061265022e8a4a8801,
    spread 9912 421 392 0x150080a02830a440306290c4246943003e010a282121804b05b2c88abe120262239416489c412220890061520900321186010040a8,
    spread 9912 349 136 0x20c14b0c9258034f3e98218104c043c948210106481c8a10d41b22a0083167481085148412720a2f1295b4a,
    spread 9912 229 107 0x64ac4138300e80193042009e4b74446460100a390920c5aaa03d0b630 ], []⟩

private theorem cell054_rules : rulesOK 9912 cell054 := by decide +kernel
private theorem cell054_0 : piece 9912 cell054 0 619 := by decide +kernel
private theorem cell054_619 : piece 9912 cell054 619 620 := by decide +kernel
private theorem cell054_1239 : piece 9912 cell054 1239 619 := by decide +kernel
private theorem cell054_1858 : piece 9912 cell054 1858 620 := by decide +kernel
private theorem cell054_2478 : piece 9912 cell054 2478 619 := by decide +kernel
private theorem cell054_3097 : piece 9912 cell054 3097 620 := by decide +kernel
private theorem cell054_3717 : piece 9912 cell054 3717 619 := by decide +kernel
private theorem cell054_4336 : piece 9912 cell054 4336 620 := by decide +kernel
private theorem cell054_4956 : piece 9912 cell054 4956 619 := by decide +kernel
private theorem cell054_5575 : piece 9912 cell054 5575 620 := by decide +kernel
private theorem cell054_6195 : piece 9912 cell054 6195 619 := by decide +kernel
private theorem cell054_6814 : piece 9912 cell054 6814 620 := by decide +kernel
private theorem cell054_7434 : piece 9912 cell054 7434 619 := by decide +kernel
private theorem cell054_8053 : piece 9912 cell054 8053 620 := by decide +kernel
private theorem cell054_8673 : piece 9912 cell054 8673 619 := by decide +kernel
private theorem cell054_9292 : piece 9912 cell054 9292 620 := by decide +kernel
private theorem cell054_9912 : piece 9912 cell054 9912 619 := by decide +kernel
private theorem cell054_10531 : piece 9912 cell054 10531 620 := by decide +kernel
private theorem cell054_11151 : piece 9912 cell054 11151 619 := by decide +kernel
private theorem cell054_11770 : piece 9912 cell054 11770 620 := by decide +kernel
private theorem cell054_12390 : piece 9912 cell054 12390 619 := by decide +kernel
private theorem cell054_13009 : piece 9912 cell054 13009 620 := by decide +kernel
private theorem cell054_13629 : piece 9912 cell054 13629 619 := by decide +kernel
private theorem cell054_14248 : piece 9912 cell054 14248 620 := by decide +kernel
private theorem cell054_14868 : piece 9912 cell054 14868 619 := by decide +kernel
private theorem cell054_15487 : piece 9912 cell054 15487 620 := by decide +kernel
private theorem cell054_16107 : piece 9912 cell054 16107 619 := by decide +kernel
private theorem cell054_16726 : piece 9912 cell054 16726 620 := by decide +kernel
private theorem cell054_17346 : piece 9912 cell054 17346 619 := by decide +kernel
private theorem cell054_17965 : piece 9912 cell054 17965 620 := by decide +kernel
private theorem cell054_18585 : piece 9912 cell054 18585 620 := by decide +kernel
private theorem cell054_19205 : piece 9912 cell054 19205 620 := by decide +kernel

theorem cell054_ok : checked radius cell054 = true :=
  boxOK (R:=9912) (by decide +kernel) cell054_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell054_0 cell054_619) (joinPiece (m:=619) (n:=620) cell054_1239 cell054_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell054_2478 cell054_3097) (joinPiece (m:=619) (n:=620) cell054_3717 cell054_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell054_4956 cell054_5575) (joinPiece (m:=619) (n:=620) cell054_6195 cell054_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell054_7434 cell054_8053) (joinPiece (m:=619) (n:=620) cell054_8673 cell054_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell054_9912 cell054_10531) (joinPiece (m:=619) (n:=620) cell054_11151 cell054_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell054_12390 cell054_13009) (joinPiece (m:=619) (n:=620) cell054_13629 cell054_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell054_14868 cell054_15487) (joinPiece (m:=619) (n:=620) cell054_16107 cell054_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell054_17346 cell054_17965) (joinPiece (m:=620) (n:=620) cell054_18585 cell054_19205)))))

#print axioms cell054_ok

def cell055 : Entry := ⟨19,6,0,
  [ spread 5792 37 6 0x983a0013d,
    spread 5792 37 31 0x983a0013d,
    spread 5792 61 11 0x8400808a0220440,
    spread 5792 61 50 0x8400808a0220440,
    spread 5792 73 27 0x59864ab08331213a,
    spread 5792 73 46 0x59864ab08331213a,
    spread 5792 97 22 0x50a05d248a0444a74611768,
    spread 5792 97 75 0x50a05d248a0444a74611768,
    spread 5792 109 33 0x4208810b40869280dd12dee0a28,
    spread 5792 109 76 0x4208810b40869280dd12dee0a28,
    spread 5792 157 28 0x2006081e8c332cc886a21b058259e0060146964,
    spread 5792 157 129 0x2006081e8c332cc886a21b058259e0060146964,
    spread 5792 337 148 0x184041aa831e62404595403108640702b0a1d920080e011490357584a1e82012b209014125254c4937837,
    spread 5792 373 104 0x8a1348ecc0828403cab05011002181256151b032680aae04241ecd9924cc99c00322962027040ec1133870a660040,
    spread 5792 181 19 0x9962d896540922005498a94060a08a812048031811323 ], []⟩

private theorem cell055_rules : rulesOK 5792 cell055 := by decide +kernel
private theorem cell055_0 : piece 5792 cell055 0 724 := by decide +kernel
private theorem cell055_724 : piece 5792 cell055 724 724 := by decide +kernel
private theorem cell055_1448 : piece 5792 cell055 1448 724 := by decide +kernel
private theorem cell055_2172 : piece 5792 cell055 2172 724 := by decide +kernel
private theorem cell055_2896 : piece 5792 cell055 2896 724 := by decide +kernel
private theorem cell055_3620 : piece 5792 cell055 3620 724 := by decide +kernel
private theorem cell055_4344 : piece 5792 cell055 4344 724 := by decide +kernel
private theorem cell055_5068 : piece 5792 cell055 5068 724 := by decide +kernel
private theorem cell055_5792 : piece 5792 cell055 5792 724 := by decide +kernel
private theorem cell055_6516 : piece 5792 cell055 6516 724 := by decide +kernel
private theorem cell055_7240 : piece 5792 cell055 7240 724 := by decide +kernel
private theorem cell055_7964 : piece 5792 cell055 7964 724 := by decide +kernel
private theorem cell055_8688 : piece 5792 cell055 8688 724 := by decide +kernel
private theorem cell055_9412 : piece 5792 cell055 9412 724 := by decide +kernel
private theorem cell055_10136 : piece 5792 cell055 10136 724 := by decide +kernel
private theorem cell055_10860 : piece 5792 cell055 10860 725 := by decide +kernel

theorem cell055_ok : checked radius cell055 = true :=
  boxOK (R:=5792) (by decide +kernel) cell055_rules
    (joinPiece (m:=5792) (n:=5793) (joinPiece (m:=2896) (n:=2896) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell055_0 cell055_724) (joinPiece (m:=724) (n:=724) cell055_1448 cell055_2172)) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell055_2896 cell055_3620) (joinPiece (m:=724) (n:=724) cell055_4344 cell055_5068))) (joinPiece (m:=2896) (n:=2897) (joinPiece (m:=1448) (n:=1448) (joinPiece (m:=724) (n:=724) cell055_5792 cell055_6516) (joinPiece (m:=724) (n:=724) cell055_7240 cell055_7964)) (joinPiece (m:=1448) (n:=1449) (joinPiece (m:=724) (n:=724) cell055_8688 cell055_9412) (joinPiece (m:=724) (n:=725) cell055_10136 cell055_10860))))

#print axioms cell055_ok

def cell056 : Entry := ⟨19,6,1,
  [ spread 9912 37 6 0x309782542,
    spread 9912 37 31 0x10ac804d43,
    spread 9912 61 11 0x163ff6974f98523a,
    spread 9912 61 50 0x3609000084030,
    spread 9912 73 27 0x3131cd2224049e210c,
    spread 9912 73 46 0x4c8100711530039f25,
    spread 9912 97 22 0x4040c841834f10e1cc528169,
    spread 9912 97 75 0x25460110694ace3998160148,
    spread 9912 109 33 0xe44a4100aa91257984e94034820,
    spread 9912 109 76 0x72050222b600122274da509e241,
    spread 9912 157 28 0x80411d0102123424620423558664bee0384a334,
    spread 9912 157 129 0x1d3011d0048a0c595a0887225a904c910e118188,
    spread 9912 181 19 0xa4044b44c20a4625108425211643188002c19c05c600f,
    spread 9912 397 63 0x2090b8a30641900219911a24c0881c90f4e400048dbb5c41834c41ab871318519102c2c0281b434a5a09c1010b2c9080c90,
    spread 9912 277 60 0x15122212cda445d20f4311c69007c4404214420b09316ad021a200a4241901b4c09505,
    spread 9912 397 334 0x10401814b409b2024c662a007b4541302cec1d4c4333428545960424e71e10b20019da084083860d38002084202079c0d318,
    spread 9912 241 177 0x140a270060589d888000305e8c8206da29c32c000a8858261091763178458 ], []⟩

private theorem cell056_rules : rulesOK 9912 cell056 := by decide +kernel
private theorem cell056_0 : piece 9912 cell056 0 619 := by decide +kernel
private theorem cell056_619 : piece 9912 cell056 619 620 := by decide +kernel
private theorem cell056_1239 : piece 9912 cell056 1239 619 := by decide +kernel
private theorem cell056_1858 : piece 9912 cell056 1858 620 := by decide +kernel
private theorem cell056_2478 : piece 9912 cell056 2478 619 := by decide +kernel
private theorem cell056_3097 : piece 9912 cell056 3097 620 := by decide +kernel
private theorem cell056_3717 : piece 9912 cell056 3717 619 := by decide +kernel
private theorem cell056_4336 : piece 9912 cell056 4336 620 := by decide +kernel
private theorem cell056_4956 : piece 9912 cell056 4956 619 := by decide +kernel
private theorem cell056_5575 : piece 9912 cell056 5575 620 := by decide +kernel
private theorem cell056_6195 : piece 9912 cell056 6195 619 := by decide +kernel
private theorem cell056_6814 : piece 9912 cell056 6814 620 := by decide +kernel
private theorem cell056_7434 : piece 9912 cell056 7434 619 := by decide +kernel
private theorem cell056_8053 : piece 9912 cell056 8053 620 := by decide +kernel
private theorem cell056_8673 : piece 9912 cell056 8673 619 := by decide +kernel
private theorem cell056_9292 : piece 9912 cell056 9292 620 := by decide +kernel
private theorem cell056_9912 : piece 9912 cell056 9912 619 := by decide +kernel
private theorem cell056_10531 : piece 9912 cell056 10531 620 := by decide +kernel
private theorem cell056_11151 : piece 9912 cell056 11151 619 := by decide +kernel
private theorem cell056_11770 : piece 9912 cell056 11770 620 := by decide +kernel
private theorem cell056_12390 : piece 9912 cell056 12390 619 := by decide +kernel
private theorem cell056_13009 : piece 9912 cell056 13009 620 := by decide +kernel
private theorem cell056_13629 : piece 9912 cell056 13629 619 := by decide +kernel
private theorem cell056_14248 : piece 9912 cell056 14248 620 := by decide +kernel
private theorem cell056_14868 : piece 9912 cell056 14868 619 := by decide +kernel
private theorem cell056_15487 : piece 9912 cell056 15487 620 := by decide +kernel
private theorem cell056_16107 : piece 9912 cell056 16107 619 := by decide +kernel
private theorem cell056_16726 : piece 9912 cell056 16726 620 := by decide +kernel
private theorem cell056_17346 : piece 9912 cell056 17346 619 := by decide +kernel
private theorem cell056_17965 : piece 9912 cell056 17965 620 := by decide +kernel
private theorem cell056_18585 : piece 9912 cell056 18585 620 := by decide +kernel
private theorem cell056_19205 : piece 9912 cell056 19205 620 := by decide +kernel

theorem cell056_ok : checked radius cell056 = true :=
  boxOK (R:=9912) (by decide +kernel) cell056_rules
    (joinPiece (m:=9912) (n:=9913) (joinPiece (m:=4956) (n:=4956) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell056_0 cell056_619) (joinPiece (m:=619) (n:=620) cell056_1239 cell056_1858)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell056_2478 cell056_3097) (joinPiece (m:=619) (n:=620) cell056_3717 cell056_4336))) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell056_4956 cell056_5575) (joinPiece (m:=619) (n:=620) cell056_6195 cell056_6814)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell056_7434 cell056_8053) (joinPiece (m:=619) (n:=620) cell056_8673 cell056_9292)))) (joinPiece (m:=4956) (n:=4957) (joinPiece (m:=2478) (n:=2478) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell056_9912 cell056_10531) (joinPiece (m:=619) (n:=620) cell056_11151 cell056_11770)) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell056_12390 cell056_13009) (joinPiece (m:=619) (n:=620) cell056_13629 cell056_14248))) (joinPiece (m:=2478) (n:=2479) (joinPiece (m:=1239) (n:=1239) (joinPiece (m:=619) (n:=620) cell056_14868 cell056_15487) (joinPiece (m:=619) (n:=620) cell056_16107 cell056_16726)) (joinPiece (m:=1239) (n:=1240) (joinPiece (m:=619) (n:=620) cell056_17346 cell056_17965) (joinPiece (m:=620) (n:=620) cell056_18585 cell056_19205)))))

#print axioms cell056_ok

end GBCrowdBits.Wide
