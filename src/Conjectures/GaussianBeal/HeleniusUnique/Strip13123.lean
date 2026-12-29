import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t123 : Box := ⟨16,4,5792,
  [ test 5792 337 148 0xe8182b8c01d6215039c40209f012861150e0c12001cc0608ada9a0a02201a430807644515257e0068b49,
    test 5792 13 5 0xf8,
    test 5792 241 177 0xa1581400f00026a091011a030060804082340d8c150809b0248b015a808b,
    test 5792 313 288 0x1345049a002050c19584100816c200170d3e56460625e1590400283090dbb7c1500d1327b811900,
    test 5792 157 129 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 5792 157 28 0x1e061baa485ac00846288820c0321d0850972243,
    test 5792 109 76 0x49948900acfb28c2032b28100c8,
    test 5792 109 33 0x16400380ab010bb0e0b61f808026,
    test 5792 97 75 0xa2545492221409a37a280a06,
    test 5792 97 22 0x8644f0940c708bc0198644c0,
    test 5792 73 46 0x59864ab08331213a,
    test 5792 73 27 0x702419e8c44028aa07,
    test 5792 61 50 0xc64080601b00243,
    test 5792 61 11 0x109813014c04008d,
    test 5792 37 31 0x53166149,
    test 5792 37 6 0x15922ad002 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_0 : check t123 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_724 : check t123 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_1448 : check t123 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_2172 : check t123 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_2896 : check t123 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_3620 : check t123 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_4344 : check t123 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_5068 : check t123 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_5792 : check t123 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_6516 : check t123 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_7240 : check t123 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_7964 : check t123 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_8688 : check t123 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_9412 : check t123 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_10136 : check t123 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t123_10860 : check t123 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t123_ok : covered t123 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t123_0 t123_724) (join (m:=724) (n:=724) t123_1448 t123_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t123_2896 t123_3620) (join (m:=724) (n:=724) t123_4344 t123_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t123_5792 t123_6516) (join (m:=724) (n:=724) t123_7240 t123_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t123_8688 t123_9412) (join (m:=724) (n:=725) t123_10136 t123_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t124 : Box := ⟨16,5,9912,
  [ test 9912 193 112 0x1ab0097e19064a1513082080110422c981126542b1836c39,
    test 9912 373 269 0x364346a33a6c00114a0b8009d788a2c6865806d50069a188a98cc0000104e0e700560099000f1029801b09096bba,
    test 9912 193 81 0x41081b9160585d4cafc430882ea8200095e3280404014ce1,
    test 9912 409 266 0x1db208f8a2f62801c2110e80812080840194305d80b002c8ac149d552018a550b423c0097098c434600b841810e3224985200dd,
    test 9912 157 129 0x1d2ba643180ca741c081c10101206eb5600a0320,
    test 9912 157 28 0x11f6a13211a52854025920105152122391d00423,
    test 9912 109 76 0x1418325e50219154a2619cc070,
    test 9912 109 33 0xea80b5504c0400200cc580b3e72,
    test 9912 97 75 0xb81022741853a04b82288a0e,
    test 9912 97 22 0x190c556b1012880f628814034,
    test 9912 73 46 0x4884b2125e19c41089,
    test 9912 73 27 0x10807a54f0944143058,
    test 9912 61 50 0x3609000084030,
    test 9912 61 11 0x88116154040984,
    test 9912 37 31 0x2804dc3a1,
    test 9912 37 6 0x309782542 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_0 : check t124 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_619 : check t124 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_1239 : check t124 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_1858 : check t124 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_2478 : check t124 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_3097 : check t124 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_3717 : check t124 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_4336 : check t124 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_4956 : check t124 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_5575 : check t124 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_6195 : check t124 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_6814 : check t124 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_7434 : check t124 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_8053 : check t124 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_8673 : check t124 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_9292 : check t124 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_9912 : check t124 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_10531 : check t124 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_11151 : check t124 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_11770 : check t124 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_12390 : check t124 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_13009 : check t124 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_13629 : check t124 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_14248 : check t124 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_14868 : check t124 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_15487 : check t124 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_16107 : check t124 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_16726 : check t124 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_17346 : check t124 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_17965 : check t124 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_18585 : check t124 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t124_19205 : check t124 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t124_ok : covered t124 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t124_0 t124_619) (join (m:=619) (n:=620) t124_1239 t124_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t124_2478 t124_3097) (join (m:=619) (n:=620) t124_3717 t124_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t124_4956 t124_5575) (join (m:=619) (n:=620) t124_6195 t124_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t124_7434 t124_8053) (join (m:=619) (n:=620) t124_8673 t124_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t124_9912 t124_10531) (join (m:=619) (n:=620) t124_11151 t124_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t124_12390 t124_13009) (join (m:=619) (n:=620) t124_13629 t124_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t124_14868 t124_15487) (join (m:=619) (n:=620) t124_16107 t124_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t124_17346 t124_17965) (join (m:=620) (n:=620) t124_18585 t124_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t125 : Box := ⟨16,7,9912,
  [ test 9912 193 112 0x38109068e4a478045421228209cee41c4088d004f56826c0,
    test 9912 397 63 0x8218908020b10ee284d8090439591a1a120c27860853808270306a30c12087e03c4042a991830f0ea900fc5c2400a64a043,
    test 9912 373 104 0x1a341811201110c24678b6009954d1c4c0534860b7c00466c3140890057101c804584496290c447e100b001cf49e,
    test 9912 277 217 0x1d02059f51ea0c2121228383522c204a058008c103e87a007c5002c0468907057d08c0,
    test 9912 421 29 0x111f401486c0a44002151880423808088202302654031191011a0400905440830c209068813043880070b1048ad306b027227e82c9,
    test 9912 157 129 0x10913a42842e1300c10445188400d6849576181f,
    test 9912 157 28 0x13089c44a80812411f517088e11448211a43c684,
    test 9912 109 76 0x12cd88b1428308000c09427bc0b8,
    test 9912 109 33 0xc5a41ea0dc89810a95809065200,
    test 9912 97 75 0x11418b9b5e6924000a37404,
    test 9912 97 22 0x357209ea4ac2180411812154,
    test 9912 73 46 0x44208e61e921348449,
    test 9912 73 27 0x464b58e200240cb4c4,
    test 9912 61 50 0x1434026619900b0b,
    test 9912 61 11 0x18d81b09ec2604cc,
    test 9912 37 31 0xa1c0a023b,
    test 9912 37 6 0x1961184a22 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_0 : check t125 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_619 : check t125 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_1239 : check t125 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_1858 : check t125 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_2478 : check t125 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_3097 : check t125 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_3717 : check t125 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_4336 : check t125 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_4956 : check t125 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_5575 : check t125 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_6195 : check t125 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_6814 : check t125 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_7434 : check t125 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_8053 : check t125 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_8673 : check t125 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_9292 : check t125 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_9912 : check t125 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_10531 : check t125 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_11151 : check t125 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_11770 : check t125 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_12390 : check t125 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_13009 : check t125 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_13629 : check t125 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_14248 : check t125 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_14868 : check t125 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_15487 : check t125 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_16107 : check t125 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_16726 : check t125 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_17346 : check t125 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_17965 : check t125 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_18585 : check t125 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t125_19205 : check t125 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t125_ok : covered t125 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t125_0 t125_619) (join (m:=619) (n:=620) t125_1239 t125_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t125_2478 t125_3097) (join (m:=619) (n:=620) t125_3717 t125_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t125_4956 t125_5575) (join (m:=619) (n:=620) t125_6195 t125_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t125_7434 t125_8053) (join (m:=619) (n:=620) t125_8673 t125_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t125_9912 t125_10531) (join (m:=619) (n:=620) t125_11151 t125_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t125_12390 t125_13009) (join (m:=619) (n:=620) t125_13629 t125_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t125_14868 t125_15487) (join (m:=619) (n:=620) t125_16107 t125_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t125_17346 t125_17965) (join (m:=620) (n:=620) t125_18585 t125_19205)))))

end GBStrip
