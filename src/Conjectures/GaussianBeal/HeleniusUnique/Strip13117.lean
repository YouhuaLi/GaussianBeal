import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t117 : Box := ⟨15,7,5792,
  [ test 5792 229 107 0x2da40c8880175a100087084914321034c6c00938026c2c6b49f2ad880,
    test 5792 457 348 0x2284e000710818503d5a0a1980443911081245c81b00040004520415389a29e592138d0816c13157e16bd70e0a84312010a50c027511889c97,
    test 5792 421 392 0x7808c00b0431b501410c1c04028c111a205951370b13209095026020832815042921a001d0010150180c00a97028c08874844043a,
    test 5792 157 129 0x460621c224c825691384416a68c144802e2032e,
    test 5792 157 28 0x1e061baa485ac00846288820c0321d0850972243,
    test 5792 109 76 0x1ce006c21a240c128c2c408da8b,
    test 5792 109 33 0x250613314379b200460903d3a00,
    test 5792 97 75 0x12e0b2975f100481248240461,
    test 5792 97 22 0x18140517b1640a11124a8a914,
    test 5792 73 46 0xc088d7a67022205904,
    test 5792 73 27 0x99c0240e5a81094456,
    test 5792 61 50 0x109813014c04008d,
    test 5792 61 11 0x2d708345800020,
    test 5792 37 31 0x150d318089,
    test 5792 37 6 0x6d5c14012 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_0 : check t117 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_724 : check t117 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_1448 : check t117 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_2172 : check t117 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_2896 : check t117 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_3620 : check t117 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_4344 : check t117 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_5068 : check t117 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_5792 : check t117 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_6516 : check t117 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_7240 : check t117 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_7964 : check t117 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_8688 : check t117 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_9412 : check t117 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_10136 : check t117 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t117_10860 : check t117 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t117_ok : covered t117 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t117_0 t117_724) (join (m:=724) (n:=724) t117_1448 t117_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t117_2896 t117_3620) (join (m:=724) (n:=724) t117_4344 t117_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t117_5792 t117_6516) (join (m:=724) (n:=724) t117_7240 t117_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t117_8688 t117_9412) (join (m:=724) (n:=725) t117_10136 t117_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t118 : Box := ⟨15,8,9912,
  [ test 9912 193 81 0x3240905c9f20b315e62a36d08c122080a8d401881014d180,
    test 9912 337 189 0x120e80d08a3006eb053e4310102448110b9c21844a8273a31910e1850822110c20c6621801626200b9dec,
    test 9912 349 213 0x22123200a2a880789a5c00c8d50587388320221b602071e5d244d8117c2204a1f92541098123008c03a3018,
    test 9912 349 136 0x11125cb58c820e791d50a200b282115c090880d00385128c02b005c6298ef9812d30004a01192e880c902258,
    test 9912 241 64 0x4009c000820000005f830040d1842258320226012720202482294826800,
    test 9912 157 129 0x1d2ba643180ca741c081c10101206eb5600a0320,
    test 9912 157 28 0x11f6a13211a52854025920105152122391d00423,
    test 9912 109 76 0x1003984a220205d08e599e078c04,
    test 9912 109 33 0x1bf142940c20710035924c51c800,
    test 9912 97 75 0x92023758513a4086f0604803,
    test 9912 97 22 0x1c144510748172860b9102074,
    test 9912 73 46 0x1e1246a04ce22822502,
    test 9912 73 27 0x9940b0eca1a01092e0,
    test 9912 61 50 0x131086000a41b008,
    test 9912 61 11 0x6ac956ff7961f86,
    test 9912 37 31 0x3b6046a4,
    test 9912 37 6 0x1710140e15 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_0 : check t118 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_619 : check t118 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_1239 : check t118 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_1858 : check t118 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_2478 : check t118 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_3097 : check t118 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_3717 : check t118 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_4336 : check t118 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_4956 : check t118 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_5575 : check t118 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_6195 : check t118 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_6814 : check t118 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_7434 : check t118 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_8053 : check t118 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_8673 : check t118 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_9292 : check t118 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_9912 : check t118 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_10531 : check t118 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_11151 : check t118 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_11770 : check t118 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_12390 : check t118 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_13009 : check t118 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_13629 : check t118 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_14248 : check t118 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_14868 : check t118 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_15487 : check t118 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_16107 : check t118 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_16726 : check t118 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_17346 : check t118 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_17965 : check t118 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_18585 : check t118 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t118_19205 : check t118 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t118_ok : covered t118 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t118_0 t118_619) (join (m:=619) (n:=620) t118_1239 t118_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t118_2478 t118_3097) (join (m:=619) (n:=620) t118_3717 t118_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t118_4956 t118_5575) (join (m:=619) (n:=620) t118_6195 t118_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t118_7434 t118_8053) (join (m:=619) (n:=620) t118_8673 t118_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t118_9912 t118_10531) (join (m:=619) (n:=620) t118_11151 t118_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t118_12390 t118_13009) (join (m:=619) (n:=620) t118_13629 t118_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t118_14868 t118_15487) (join (m:=619) (n:=620) t118_16107 t118_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t118_17346 t118_17965) (join (m:=620) (n:=620) t118_18585 t118_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t119 : Box := ⟨16,0,5792,
  [ test 5792 181 162 0x392ea292a4102423055f8c081e00a101328a50b15fb08,
    test 5792 409 266 0x210f862e017186b800830cec5080c440854282f00622042104a64040ad47029600ec0823a03644a054266358f6421eba06448c,
    test 5792 373 104 0x448d21e0214848c495b7011c1126ca0310e002c08f225c00b89153e009275e9200c2b9180175c5418c0a20c80a020,
    test 5792 337 148 0x6845710214c08cd000382105281700053b8010e80cb0056681d8a7670f492948015b9b02dd011400db0,
    test 5792 157 129 0x110802e2711212a2820126900a85296213215be3,
    test 5792 157 28 0x110802e2711212a2820126900a85296213215be3,
    test 5792 109 76 0x91e4296cb9112001b511028139,
    test 5792 109 33 0x91e4296cb9112001b511028139,
    test 5792 97 75 0x25460110694ace3998160148,
    test 5792 97 22 0x25460110694ace3998160148,
    test 5792 73 46 0x1063020c40971995740,
    test 5792 73 27 0x1063020c40971995740,
    test 5792 61 50 0x9c20910006de0d4,
    test 5792 61 11 0x9c20910006de0d4,
    test 5792 37 31 0x11148621a6,
    test 5792 37 6 0x11148621a6 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_0 : check t119 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_724 : check t119 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_1448 : check t119 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_2172 : check t119 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_2896 : check t119 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_3620 : check t119 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_4344 : check t119 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_5068 : check t119 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_5792 : check t119 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_6516 : check t119 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_7240 : check t119 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_7964 : check t119 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_8688 : check t119 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_9412 : check t119 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_10136 : check t119 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t119_10860 : check t119 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t119_ok : covered t119 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t119_0 t119_724) (join (m:=724) (n:=724) t119_1448 t119_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t119_2896 t119_3620) (join (m:=724) (n:=724) t119_4344 t119_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t119_5792 t119_6516) (join (m:=724) (n:=724) t119_7240 t119_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t119_8688 t119_9412) (join (m:=724) (n:=725) t119_10136 t119_10860))))

end GBStrip
