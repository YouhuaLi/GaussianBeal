import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t093 : Box := ⟨13,5,5792,
  [ test 5792 397 334 0x212c44af91f895dc98008a202e112022088508708821c19c324b222a290826010c01c626147c440165223a00b2801055ecd,
    test 5792 421 392 0xa4c9148b360542090886769f7d13bfa0094511022c30a54354000858cf5218d212d5f3f600020950501ac11029eff068d910d4044,
    test 5792 409 143 0x74056f72390477b4440934d28902455821cc021802420040c4abaa805819a30503f283002110eae936883093c801206040c900,
    test 5792 241 177 0x112828008201200d04255044080280291051448800043006283110b10804e,
    test 5792 157 129 0x1301401ab5d81202020e040e0b94c063099752e,
    test 5792 157 28 0x110802e2711212a2820126900a85296213215be3,
    test 5792 109 76 0x140b859586b00ce0055604106215,
    test 5792 109 33 0x1418325e50219154a2619cc070,
    test 5792 97 75 0x10220e869809ce406585c1103,
    test 5792 97 22 0x846d2e409b600488c919e20,
    test 5792 73 46 0x902007c8281952709d,
    test 5792 73 27 0x103288554e000a26ae8,
    test 5792 61 50 0x187e1a7bfdaa4d58,
    test 5792 61 11 0x1816188a047a4a4,
    test 5792 37 31 0x6d5c14012,
    test 5792 37 6 0xf20017065 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_0 : check t093 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_724 : check t093 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_1448 : check t093 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_2172 : check t093 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_2896 : check t093 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_3620 : check t093 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_4344 : check t093 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_5068 : check t093 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_5792 : check t093 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_6516 : check t093 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_7240 : check t093 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_7964 : check t093 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_8688 : check t093 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_9412 : check t093 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_10136 : check t093 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t093_10860 : check t093 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t093_ok : covered t093 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t093_0 t093_724) (join (m:=724) (n:=724) t093_1448 t093_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t093_2896 t093_3620) (join (m:=724) (n:=724) t093_4344 t093_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t093_5792 t093_6516) (join (m:=724) (n:=724) t093_7240 t093_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t093_8688 t093_9412) (join (m:=724) (n:=725) t093_10136 t093_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t094 : Box := ⟨13,6,9912,
  [ test 9912 13 5 0x1628,
    test 9912 337 148 0x140795803477f00c16e67882000c1a98006208928e4009378a6c58902400426ca020170b5901308392c42,
    test 9912 409 143 0x38a040526508dc28c1408f201e0b0a0ae02f0077c00a691452c298a0a1446819980743009a2810010a841c45c042a5e29c4d60,
    test 9912 397 334 0x1ba00005b80648d0421843018a921201350853009e39420056ce0b800440032382134aa4cb6582d1144a1c10a33378018bd5,
    test 9912 241 177 0x14039601b0c82dc08100ee668d01504121001000104149114021c20611601,
    test 9912 157 129 0x10913a42842e1300c10445188400d6849576181f,
    test 9912 157 28 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 9912 109 76 0x1270080f116016441e623710004f,
    test 9912 109 33 0x49948900acfb28c2032b28100c8,
    test 9912 97 75 0x511968d582065c0542956001,
    test 9912 97 22 0x1085da9c508116358c3006c00,
    test 9912 73 46 0x704a464f4408a31409,
    test 9912 73 27 0x1342562190c26544e0,
    test 9912 61 50 0x1a5bfe914e285079,
    test 9912 61 11 0x101a12114c084018,
    test 9912 37 31 0x170ec8051,
    test 9912 37 6 0xc078c8c60 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_0 : check t094 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_619 : check t094 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_1239 : check t094 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_1858 : check t094 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_2478 : check t094 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_3097 : check t094 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_3717 : check t094 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_4336 : check t094 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_4956 : check t094 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_5575 : check t094 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_6195 : check t094 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_6814 : check t094 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_7434 : check t094 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_8053 : check t094 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_8673 : check t094 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_9292 : check t094 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_9912 : check t094 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_10531 : check t094 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_11151 : check t094 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_11770 : check t094 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_12390 : check t094 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_13009 : check t094 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_13629 : check t094 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_14248 : check t094 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_14868 : check t094 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_15487 : check t094 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_16107 : check t094 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_16726 : check t094 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_17346 : check t094 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_17965 : check t094 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_18585 : check t094 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t094_19205 : check t094 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t094_ok : covered t094 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t094_0 t094_619) (join (m:=619) (n:=620) t094_1239 t094_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t094_2478 t094_3097) (join (m:=619) (n:=620) t094_3717 t094_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t094_4956 t094_5575) (join (m:=619) (n:=620) t094_6195 t094_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t094_7434 t094_8053) (join (m:=619) (n:=620) t094_8673 t094_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t094_9912 t094_10531) (join (m:=619) (n:=620) t094_11151 t094_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t094_12390 t094_13009) (join (m:=619) (n:=620) t094_13629 t094_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t094_14868 t094_15487) (join (m:=619) (n:=620) t094_16107 t094_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t094_17346 t094_17965) (join (m:=620) (n:=620) t094_18585 t094_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t095 : Box := ⟨13,7,5792,
  [ test 5792 193 112 0x6e1a22b520676d40b0804695f622000260600622819a8288,
    test 5792 421 392 0x111243f131d6d0609c63d1e601acc0109285d1488c30128d20f3ff0c12226a46080003428c49005d04008c208f208819cb9250b20f,
    test 5792 241 177 0x885845001f8008023528f88c0190ac002a030230d71c18016044c0c10691,
    test 5792 421 29 0x121490940220074802cc8014867b2d0a1002001426810031098088888854d3c320043c682cf2d18003603094299802340605028101,
    test 5792 157 129 0x13089c44a80812411f517088e11448211a43c684,
    test 5792 157 28 0x1301401ab5d81202020e040e0b94c063099752e,
    test 5792 109 76 0x1a203444389580c06a47088b0117,
    test 5792 109 33 0x190a24014a4274624024cf20ce30,
    test 5792 97 75 0xcd43618a62a503002248013e,
    test 5792 97 22 0xa2c430a9a80849608c5d0261,
    test 5792 73 46 0x34899a81a69c0c841,
    test 5792 73 27 0x93e70032a2380204c9,
    test 5792 61 50 0x40160e410100b23,
    test 5792 61 11 0xcc8190de43606c6,
    test 5792 37 31 0x4a19a3281,
    test 5792 37 6 0x8901984ce ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_0 : check t095 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_724 : check t095 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_1448 : check t095 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_2172 : check t095 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_2896 : check t095 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_3620 : check t095 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_4344 : check t095 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_5068 : check t095 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_5792 : check t095 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_6516 : check t095 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_7240 : check t095 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_7964 : check t095 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_8688 : check t095 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_9412 : check t095 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_10136 : check t095 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t095_10860 : check t095 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t095_ok : covered t095 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t095_0 t095_724) (join (m:=724) (n:=724) t095_1448 t095_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t095_2896 t095_3620) (join (m:=724) (n:=724) t095_4344 t095_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t095_5792 t095_6516) (join (m:=724) (n:=724) t095_7240 t095_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t095_8688 t095_9412) (join (m:=724) (n:=725) t095_10136 t095_10860))))

end GBStrip
