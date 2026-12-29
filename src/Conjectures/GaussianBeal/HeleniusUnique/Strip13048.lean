import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t048 : Box := ⟨9,5,5792,
  [ test 5792 181 19 0x268915610a3e469c082242e5880f57e009e5254a2244e,
    test 5792 13 5 0xb09,
    test 5792 313 288 0x14b491a429a44246a728aac014805663c443908043432272006e028b208442348c000bb23d03060,
    test 5792 193 81 0x38109068e4a478045421228209cee41c4088d004f56826c0,
    test 5792 157 129 0x858f09621048a21c443a2be20920405488e4432,
    test 5792 157 28 0x10913a42842e1300c10445188400d6849576181f,
    test 5792 109 76 0xd1a8845958d04148003c2d6322,
    test 5792 109 33 0x92a288e841f8524384288d08608,
    test 5792 97 75 0xd1480709049888010d2ebdc,
    test 5792 97 22 0x1aa50a80e98106ac5a6229,
    test 5792 73 46 0x4dd38404a047428864,
    test 5792 73 27 0x5d5914001caa845302,
    test 5792 61 50 0x22c940347801000,
    test 5792 61 11 0x1134020209c1a009,
    test 5792 37 31 0x11148621a6,
    test 5792 37 6 0xc2024559a ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_0 : check t048 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_724 : check t048 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_1448 : check t048 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_2172 : check t048 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_2896 : check t048 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_3620 : check t048 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_4344 : check t048 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_5068 : check t048 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_5792 : check t048 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_6516 : check t048 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_7240 : check t048 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_7964 : check t048 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_8688 : check t048 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_9412 : check t048 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_10136 : check t048 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t048_10860 : check t048 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t048_ok : covered t048 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t048_0 t048_724) (join (m:=724) (n:=724) t048_1448 t048_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t048_2896 t048_3620) (join (m:=724) (n:=724) t048_4344 t048_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t048_5792 t048_6516) (join (m:=724) (n:=724) t048_7240 t048_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t048_8688 t048_9412) (join (m:=724) (n:=725) t048_10136 t048_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t049 : Box := ⟨9,6,9912,
  [ test 9912 13 5 0x1123,
    test 9912 433 179 0x8e0411640087530355c7486ccd4dc28e52c65580a0481023010c82640dae1b86a08a8888112084c4033604c4498002bb080216c0c80d,
    test 9912 409 143 0x203603b20065f1c80a0a380898f6a29012a14130c101308a40588092b830e1c089982904f08056063888c266245b00181e17aa,
    test 9912 337 148 0x103061958d8a8286bce413202ac61409c00208b521092000420a324c0532a0c525484b28451942f0bd070,
    test 9912 241 177 0x152012c0b00331cd04785164c940405101210220038200110c2189d25e404,
    test 9912 157 129 0x1e061baa485ac00846288820c0321d0850972243,
    test 9912 157 28 0x460621c224c825691384416a68c144802e2032e,
    test 9912 109 76 0xc5a41ea0dc89810a95809065200,
    test 9912 109 33 0x14a41b0160a8b0446d7400a0d062,
    test 9912 97 75 0x11e624c44801b6409d2d8840,
    test 9912 97 22 0x1f200491003029519461b0acc,
    test 9912 73 46 0x13590a281201283a4a9,
    test 9912 73 27 0x2104d0451da950451c,
    test 9912 61 50 0x111002601841a908,
    test 9912 61 11 0x303e4f01249f930,
    test 9912 37 31 0x150d318089,
    test 9912 37 6 0x4a19a3281 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_0 : check t049 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_619 : check t049 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_1239 : check t049 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_1858 : check t049 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_2478 : check t049 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_3097 : check t049 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_3717 : check t049 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_4336 : check t049 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_4956 : check t049 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_5575 : check t049 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_6195 : check t049 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_6814 : check t049 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_7434 : check t049 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_8053 : check t049 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_8673 : check t049 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_9292 : check t049 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_9912 : check t049 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_10531 : check t049 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_11151 : check t049 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_11770 : check t049 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_12390 : check t049 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_13009 : check t049 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_13629 : check t049 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_14248 : check t049 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_14868 : check t049 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_15487 : check t049 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_16107 : check t049 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_16726 : check t049 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_17346 : check t049 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_17965 : check t049 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_18585 : check t049 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t049_19205 : check t049 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t049_ok : covered t049 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t049_0 t049_619) (join (m:=619) (n:=620) t049_1239 t049_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t049_2478 t049_3097) (join (m:=619) (n:=620) t049_3717 t049_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t049_4956 t049_5575) (join (m:=619) (n:=620) t049_6195 t049_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t049_7434 t049_8053) (join (m:=619) (n:=620) t049_8673 t049_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t049_9912 t049_10531) (join (m:=619) (n:=620) t049_11151 t049_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t049_12390 t049_13009) (join (m:=619) (n:=620) t049_13629 t049_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t049_14868 t049_15487) (join (m:=619) (n:=620) t049_16107 t049_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t049_17346 t049_17965) (join (m:=620) (n:=620) t049_18585 t049_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t050 : Box := ⟨9,7,5792,
  [ test 5792 13 8 0x1123,
    test 5792 181 162 0x11c0096b22aa1405a4c1888c0464182103400bfbec0120,
    test 5792 181 19 0x808c8203a0149883121a75020e540d06510498b5e0000,
    test 5792 397 63 0x1a8047154034222642a173e32161a80566040811e4300031534891322005a0ca264428961994b186589470030e8140b49803,
    test 5792 157 129 0x1d2ba643180ca741c081c10101206eb5600a0320,
    test 5792 157 28 0x140625bc180c6b02635230d40010999c50a7208,
    test 5792 109 76 0x583268434c15d9a0a108908a0c1,
    test 5792 109 33 0x6182760320642e251804abe00c8,
    test 5792 97 75 0xd8030c6b1a20428e56e842,
    test 5792 97 22 0x48702407d861b2a043500a38,
    test 5792 73 46 0x4c443d50842378416,
    test 5792 73 27 0x110003e8a0284799949,
    test 5792 61 50 0x94978814461a060,
    test 5792 61 11 0x18520a1008284058,
    test 5792 37 31 0x3b6046a4,
    test 5792 37 6 0x170ec8051 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_0 : check t050 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_724 : check t050 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_1448 : check t050 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_2172 : check t050 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_2896 : check t050 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_3620 : check t050 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_4344 : check t050 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_5068 : check t050 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_5792 : check t050 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_6516 : check t050 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_7240 : check t050 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_7964 : check t050 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_8688 : check t050 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_9412 : check t050 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_10136 : check t050 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t050_10860 : check t050 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t050_ok : covered t050 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t050_0 t050_724) (join (m:=724) (n:=724) t050_1448 t050_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t050_2896 t050_3620) (join (m:=724) (n:=724) t050_4344 t050_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t050_5792 t050_6516) (join (m:=724) (n:=724) t050_7240 t050_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t050_8688 t050_9412) (join (m:=724) (n:=725) t050_10136 t050_10860))))

end GBStrip
