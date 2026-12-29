import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t057 : Box := ⟨10,4,5792,
  [ test 5792 277 60 0x5145c8828000443015020682624aeb2da448052a66844138629168e6121c708883469,
    test 5792 241 64 0x105dac0e094b40061da50cc52860282844081604c0404304214b414480ba5,
    test 5792 181 19 0x11322063004812054414180a5464a8011240a9a46d1a65,
    test 5792 181 162 0x1030200000488024001610204000840b10462004001842,
    test 5792 157 129 0x13089c44a80812411f517088e11448211a43c684,
    test 5792 157 28 0x140625bc180c6b02635230d40010999c50a7208,
    test 5792 109 76 0x1e0c12202490505d8620d074ad80,
    test 5792 109 33 0x1270080f116016441e623710004f,
    test 5792 97 75 0x7a0212b143a13028ec12107,
    test 5792 97 22 0xf431422a201c260292224d23,
    test 5792 73 46 0xe2882a56e2882c8210,
    test 5792 73 27 0xc088d7a67022205904,
    test 5792 61 50 0x2adf58be78614a5,
    test 5792 61 11 0x94978814461a060,
    test 5792 37 31 0x2804dc3a1,
    test 5792 37 6 0x1002d5126a ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_0 : check t057 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_724 : check t057 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_1448 : check t057 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_2172 : check t057 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_2896 : check t057 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_3620 : check t057 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_4344 : check t057 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_5068 : check t057 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_5792 : check t057 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_6516 : check t057 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_7240 : check t057 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_7964 : check t057 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_8688 : check t057 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_9412 : check t057 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_10136 : check t057 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t057_10860 : check t057 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t057_ok : covered t057 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t057_0 t057_724) (join (m:=724) (n:=724) t057_1448 t057_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t057_2896 t057_3620) (join (m:=724) (n:=724) t057_4344 t057_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t057_5792 t057_6516) (join (m:=724) (n:=724) t057_7240 t057_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t057_8688 t057_9412) (join (m:=724) (n:=725) t057_10136 t057_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t058 : Box := ⟨10,5,9912,
  [ test 9912 193 112 0x23a5218d0e8370001e04e4116492aa0c0c8042b04784c017,
    test 9912 313 25 0x81a0482c08465208b09224037070d383acb58050084658858581b858150914800c06643aacc263,
    test 9912 373 104 0x14158304d2174380d410481cba48081505889188a0451c042b870903a0b8d9180bb410c2840a351195420dc4874021,
    test 9912 397 334 0x8e38b20224e70480b7429500a9a0a789c480406813a43608948551040444c2a296b16086464001969f12148644809818b4,
    test 9912 421 392 0x69b553024e0a000100b5850844124128000393985821380000744c2500069102c248f00928802388818c510a220000189237887e0,
    test 9912 157 129 0x11f6a13211a52854025920105152122391d00423,
    test 9912 157 28 0x10913a42842e1300c10445188400d6849576181f,
    test 9912 109 76 0x111813a400195649731513084609,
    test 9912 109 33 0x140b859586b00ce0055604106215,
    test 9912 97 75 0x1c144510748172860b9102074,
    test 9912 97 22 0x805240f2d2d971813a20142,
    test 9912 73 46 0x4a6678850145f00023,
    test 9912 73 27 0x12302011c2306d29711,
    test 9912 61 50 0x9c20910006de0d4,
    test 9912 61 11 0x111002601841a908,
    test 9912 37 31 0x1200a0ead8,
    test 9912 37 6 0x15922ad002 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_0 : check t058 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_619 : check t058 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_1239 : check t058 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_1858 : check t058 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_2478 : check t058 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_3097 : check t058 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_3717 : check t058 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_4336 : check t058 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_4956 : check t058 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_5575 : check t058 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_6195 : check t058 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_6814 : check t058 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_7434 : check t058 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_8053 : check t058 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_8673 : check t058 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_9292 : check t058 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_9912 : check t058 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_10531 : check t058 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_11151 : check t058 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_11770 : check t058 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_12390 : check t058 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_13009 : check t058 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_13629 : check t058 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_14248 : check t058 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_14868 : check t058 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_15487 : check t058 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_16107 : check t058 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_16726 : check t058 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_17346 : check t058 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_17965 : check t058 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_18585 : check t058 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t058_19205 : check t058 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t058_ok : covered t058 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t058_0 t058_619) (join (m:=619) (n:=620) t058_1239 t058_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t058_2478 t058_3097) (join (m:=619) (n:=620) t058_3717 t058_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t058_4956 t058_5575) (join (m:=619) (n:=620) t058_6195 t058_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t058_7434 t058_8053) (join (m:=619) (n:=620) t058_8673 t058_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t058_9912 t058_10531) (join (m:=619) (n:=620) t058_11151 t058_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t058_12390 t058_13009) (join (m:=619) (n:=620) t058_13629 t058_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t058_14868 t058_15487) (join (m:=619) (n:=620) t058_16107 t058_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t058_17346 t058_17965) (join (m:=620) (n:=620) t058_18585 t058_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t059 : Box := ⟨10,6,5792,
  [ test 5792 193 81 0x28e08433310908036a84134d2133183d0e40a54105350642,
    test 5792 229 122 0xa980813a800d02e00d443994080570d97005a9839e002ba478e0c202,
    test 5792 409 266 0x43b004835423804030cd190090c84922890c52e088766a18986b052125c0059d86a02810100412bbb00c31b94c58492e44cc1,
    test 5792 241 177 0x104a2d04004c48181087304c083021a8ecc72406002052042013623828970,
    test 5792 157 129 0x11f6a13211a52854025920105152122391d00423,
    test 5792 157 28 0x1d3011d0048a0c595a0887225a904c910e118188,
    test 5792 109 76 0x20002bd0d542c2e5845030e9094,
    test 5792 109 33 0x409504d5f0a594082a005912ac4,
    test 5792 97 75 0x18140517b1640a11124a8a914,
    test 5792 97 22 0x5a0528ce1c23cb06084c0809,
    test 5792 73 46 0x69202852a17501608e,
    test 5792 73 27 0x3131cd2224049e210c,
    test 5792 61 50 0x52e107755d9eb12,
    test 5792 61 11 0x22c940347801000,
    test 5792 37 31 0xa1c0a023b,
    test 5792 37 6 0x309782542 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_0 : check t059 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_724 : check t059 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_1448 : check t059 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_2172 : check t059 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_2896 : check t059 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_3620 : check t059 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_4344 : check t059 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_5068 : check t059 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_5792 : check t059 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_6516 : check t059 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_7240 : check t059 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_7964 : check t059 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_8688 : check t059 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_9412 : check t059 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_10136 : check t059 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t059_10860 : check t059 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t059_ok : covered t059 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t059_0 t059_724) (join (m:=724) (n:=724) t059_1448 t059_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t059_2896 t059_3620) (join (m:=724) (n:=724) t059_4344 t059_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t059_5792 t059_6516) (join (m:=724) (n:=724) t059_7240 t059_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t059_8688 t059_9412) (join (m:=724) (n:=725) t059_10136 t059_10860))))

end GBStrip
