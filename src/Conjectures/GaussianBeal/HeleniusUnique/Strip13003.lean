import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t003 : Box := ⟨2,2,5792,
  [ test 5792 181 19 0x1e15b594d74d29c6231c72142b8b41f599f9701a807c99,
    test 5792 193 112 0x1980b81c0050505282d305065a144a207051a805aab1461a1,
    test 5792 13 5 0x1c81,
    test 5792 433 254 0x1533220005a40482cf40a216881f4d984521b2870560f80321400196a5104003060a09f82c40802644402490879e18d0740d2a684d0e1,
    test 5792 457 109 0x740230c05811a202800d0118783ca2181c8995011629088868583820d1004c1430c509c32a41360542086844cc163c7c40fd8e10ada2205433,
    test 5792 157 129 0x10913a42842e1300c10445188400d6849576181f,
    test 5792 157 28 0x11f6a13211a52854025920105152122391d00423,
    test 5792 109 76 0x18f8f2324103a500401984844551,
    test 5792 109 33 0x7a5a2891c0aa20ece0044920109,
    test 5792 97 75 0x12e0b2975f100481248240461,
    test 5792 97 22 0x40234e10c804a71914057343,
    test 5792 73 46 0x4a6678850145f00023,
    test 5792 73 27 0x93e70032a2380204c9,
    test 5792 61 50 0x18d16be0182409ed,
    test 5792 61 11 0x11b5638209c5a0ad,
    test 5792 37 31 0x440632c2b,
    test 5792 37 6 0x170ec8051 ], [⟨5792,5776,-4,-4⟩,⟨5776,5792,-4,4⟩,⟨5792,5792,0,0⟩]⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_0 : check t003 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_724 : check t003 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_1448 : check t003 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_2172 : check t003 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_2896 : check t003 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_3620 : check t003 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_4344 : check t003 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_5068 : check t003 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_5792 : check t003 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_6516 : check t003 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_7240 : check t003 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_7964 : check t003 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_8688 : check t003 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_9412 : check t003 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_10136 : check t003 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t003_10860 : check t003 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t003_ok : covered t003 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t003_0 t003_724) (join (m:=724) (n:=724) t003_1448 t003_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t003_2896 t003_3620) (join (m:=724) (n:=724) t003_4344 t003_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t003_5792 t003_6516) (join (m:=724) (n:=724) t003_7240 t003_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t003_8688 t003_9412) (join (m:=724) (n:=725) t003_10136 t003_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t004 : Box := ⟨3,0,9912,
  [ test 9912 13 5 0x7c0,
    test 9912 229 122 0x18d10e044b14ac4e6609c4d1246005b12548080c15400ad168a0864128,
    test 9912 373 104 0x198129f72e0072516a0a75cc21a9001f304c81104200c4c9201cd200000a01fb3c196a542224d430121b194004830,
    test 9912 313 25 0x8020661ba0916c9c2001a51a201f621011411488254b4d0c5633c8038f01d962c010b96034410,
    test 9912 349 136 0x11631622002c05436212d050de8b4d06a2c80b6060c12c0b485d01da6821422653d580a61248450261800080,
    test 9912 157 129 0x140625bc180c6b02635230d40010999c50a7208,
    test 9912 157 28 0x140625bc180c6b02635230d40010999c50a7208,
    test 9912 109 76 0x12cd88b1428308000c09427bc0b8,
    test 9912 109 33 0x12cd88b1428308000c09427bc0b8,
    test 9912 97 75 0xb81022741853a04b82288a0e,
    test 9912 97 22 0xb81022741853a04b82288a0e,
    test 9912 73 46 0x40a314408bc9894839,
    test 9912 73 27 0x40a314408bc9894839,
    test 9912 61 50 0x1134020209c1a009,
    test 9912 61 11 0x1134020209c1a009,
    test 9912 37 31 0x15922ad002,
    test 9912 37 6 0x15922ad002 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_0 : check t004 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_619 : check t004 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_1239 : check t004 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_1858 : check t004 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_2478 : check t004 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_3097 : check t004 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_3717 : check t004 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_4336 : check t004 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_4956 : check t004 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_5575 : check t004 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_6195 : check t004 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_6814 : check t004 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_7434 : check t004 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_8053 : check t004 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_8673 : check t004 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_9292 : check t004 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_9912 : check t004 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_10531 : check t004 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_11151 : check t004 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_11770 : check t004 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_12390 : check t004 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_13009 : check t004 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_13629 : check t004 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_14248 : check t004 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_14868 : check t004 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_15487 : check t004 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_16107 : check t004 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_16726 : check t004 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_17346 : check t004 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_17965 : check t004 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_18585 : check t004 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t004_19205 : check t004 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t004_ok : covered t004 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t004_0 t004_619) (join (m:=619) (n:=620) t004_1239 t004_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t004_2478 t004_3097) (join (m:=619) (n:=620) t004_3717 t004_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t004_4956 t004_5575) (join (m:=619) (n:=620) t004_6195 t004_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t004_7434 t004_8053) (join (m:=619) (n:=620) t004_8673 t004_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t004_9912 t004_10531) (join (m:=619) (n:=620) t004_11151 t004_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t004_12390 t004_13009) (join (m:=619) (n:=620) t004_13629 t004_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t004_14868 t004_15487) (join (m:=619) (n:=620) t004_16107 t004_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t004_17346 t004_17965) (join (m:=620) (n:=620) t004_18585 t004_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t005 : Box := ⟨3,1,5792,
  [ test 5792 373 269 0x1eb42742296a022fe0a89466c22608a000210650200a300084138280a009778c22e948cc028e803e8b64e02a684842,
    test 5792 181 19 0x25423000160846240204106930a3228742c045080f00f,
    test 5792 337 148 0xbe0010b12200822189f0c27c6203cf0a04901e64891689090a4d018701a9088ac2cc406812204b852b22,
    test 5792 421 29 0x408882d1726b32a4602008454151200c019c202130a01cb82008850b2e820960074421004116a5b98081510202c50211d1040092,
    test 5792 157 129 0x1301401ab5d81202020e040e0b94c063099752e,
    test 5792 157 28 0x1d2ba643180ca741c081c10101206eb5600a0320,
    test 5792 109 76 0xa425c3028869d0d0aac2f500010,
    test 5792 109 33 0x82a4aa878c004e6479280111950,
    test 5792 97 75 0x182120dc5032170a352101781,
    test 5792 97 22 0xa2545492221409a37a280a06,
    test 5792 73 46 0xe4392a60504f801025,
    test 5792 73 27 0x84c0e596056644b01,
    test 5792 61 50 0x782851ca25ff697,
    test 5792 61 11 0x303e4f01249f930,
    test 5792 37 31 0x1002d5126a,
    test 5792 37 6 0x309782542 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_0 : check t005 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_724 : check t005 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_1448 : check t005 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_2172 : check t005 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_2896 : check t005 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_3620 : check t005 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_4344 : check t005 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_5068 : check t005 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_5792 : check t005 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_6516 : check t005 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_7240 : check t005 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_7964 : check t005 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_8688 : check t005 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_9412 : check t005 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_10136 : check t005 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t005_10860 : check t005 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t005_ok : covered t005 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t005_0 t005_724) (join (m:=724) (n:=724) t005_1448 t005_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t005_2896 t005_3620) (join (m:=724) (n:=724) t005_4344 t005_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t005_5792 t005_6516) (join (m:=724) (n:=724) t005_7240 t005_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t005_8688 t005_9412) (join (m:=724) (n:=725) t005_10136 t005_10860))))

end GBStrip
