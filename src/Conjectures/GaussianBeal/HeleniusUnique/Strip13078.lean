import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t078 : Box := ⟨12,2,5792,
  [ test 5792 13 5 0x51a,
    test 5792 13 8 0xa52,
    test 5792 409 143 0x43824696612868847200816b80670c1400148e1fe00961d5080b12c5458d318c0d00b54313168309b80f85105c224484200041,
    test 5792 241 177 0x1051c4af044a42a203080045aa40104042080215f44242484107414417d21,
    test 5792 157 129 0x4139428e6642000ac312b190358c060f69180a0,
    test 5792 157 28 0x140625bc180c6b02635230d40010999c50a7208,
    test 5792 109 76 0x900062a10e6b5019c105082b837,
    test 5792 109 33 0x1003984a220205d08e599e078c04,
    test 5792 97 75 0x406770a0523924642c416b0,
    test 5792 97 22 0x11418b9b5e6924000a37404,
    test 5792 73 46 0xb805c9018a78740282,
    test 5792 73 27 0x13590a281201283a4a9,
    test 5792 61 50 0x864080aa1a20440,
    test 5792 61 11 0x94a1879f46bed51,
    test 5792 37 31 0x10ac804d43,
    test 5792 37 6 0x244b2d424 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_0 : check t078 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_724 : check t078 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_1448 : check t078 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_2172 : check t078 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_2896 : check t078 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_3620 : check t078 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_4344 : check t078 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_5068 : check t078 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_5792 : check t078 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_6516 : check t078 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_7240 : check t078 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_7964 : check t078 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_8688 : check t078 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_9412 : check t078 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_10136 : check t078 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t078_10860 : check t078 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t078_ok : covered t078 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t078_0 t078_724) (join (m:=724) (n:=724) t078_1448 t078_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t078_2896 t078_3620) (join (m:=724) (n:=724) t078_4344 t078_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t078_5792 t078_6516) (join (m:=724) (n:=724) t078_7240 t078_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t078_8688 t078_9412) (join (m:=724) (n:=725) t078_10136 t078_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t079 : Box := ⟨12,3,9912,
  [ test 9912 181 19 0x80405e2c7000981633e133e326b24a26d03211aa40884,
    test 9912 241 177 0x12c180db0231104c37b81d6d18ae369646a970cd1fc20133518794154fa1f,
    test 9912 277 60 0x3228240ad403020c241f98e188407602152cc4b1ea4158c513384a9a08500880aaa4,
    test 9912 193 112 0x305500b0cbc09d08084081b1468020f70006a6a5480f239a,
    test 9912 181 162 0x90f5884e510012385c70c50990003411a0201a905d00,
    test 9912 193 81 0x1111a91c646007c5a10d43c00511014aa49268a410959a0c0,
    test 9912 157 129 0x13089c44a80812411f517088e11448211a43c684,
    test 9912 157 28 0x460621c224c825691384416a68c144802e2032e,
    test 9912 109 76 0x6182760320642e251804abe00c8,
    test 9912 109 33 0x1ce006c21a240c128c2c408da8b,
    test 9912 97 75 0x119c05242f2690014130432b4,
    test 9912 97 22 0x182120dc5032170a352101781,
    test 9912 73 46 0x9cf4402a3816a960,
    test 9912 73 27 0x4dd38404a047428864,
    test 9912 61 50 0x1ada9f114e2c50dc,
    test 9912 61 11 0xac1ed80022410e4,
    test 9912 37 31 0x983a0013d,
    test 9912 37 6 0xab6352800 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_0 : check t079 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_619 : check t079 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_1239 : check t079 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_1858 : check t079 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_2478 : check t079 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_3097 : check t079 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_3717 : check t079 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_4336 : check t079 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_4956 : check t079 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_5575 : check t079 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_6195 : check t079 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_6814 : check t079 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_7434 : check t079 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_8053 : check t079 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_8673 : check t079 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_9292 : check t079 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_9912 : check t079 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_10531 : check t079 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_11151 : check t079 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_11770 : check t079 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_12390 : check t079 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_13009 : check t079 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_13629 : check t079 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_14248 : check t079 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_14868 : check t079 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_15487 : check t079 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_16107 : check t079 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_16726 : check t079 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_17346 : check t079 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_17965 : check t079 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_18585 : check t079 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t079_19205 : check t079 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t079_ok : covered t079 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t079_0 t079_619) (join (m:=619) (n:=620) t079_1239 t079_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t079_2478 t079_3097) (join (m:=619) (n:=620) t079_3717 t079_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t079_4956 t079_5575) (join (m:=619) (n:=620) t079_6195 t079_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t079_7434 t079_8053) (join (m:=619) (n:=620) t079_8673 t079_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t079_9912 t079_10531) (join (m:=619) (n:=620) t079_11151 t079_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t079_12390 t079_13009) (join (m:=619) (n:=620) t079_13629 t079_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t079_14868 t079_15487) (join (m:=619) (n:=620) t079_16107 t079_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t079_17346 t079_17965) (join (m:=620) (n:=620) t079_18585 t079_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t080 : Box := ⟨12,4,5792,
  [ test 5792 397 63 0x1a4409120010111720582a02121911a234be04858132c940002b9189801b40e9560487810542bc1104c887aa09966d3e6a08,
    test 5792 457 348 0x12337043022c5f2526413b4804e423800228d44d2e4228700c2224cc21c16ce10950268b081606400a981404a5021340a0ba2280028971da826,
    test 5792 313 25 0x1345049a002050c19584100816c200170d3e56460625e1590400283090dbb7c1500d1327b811900,
    test 5792 421 29 0xd01c11085d181c0828610684417013310713458c600a2a00e1910822824830329104040009c05002a0900a52200900014c01a400,
    test 5792 157 129 0x1d2ba643180ca741c081c10101206eb5600a0320,
    test 5792 157 28 0x1301401ab5d81202020e040e0b94c063099752e,
    test 5792 109 76 0x14a41b0160a8b0446d7400a0d062,
    test 5792 109 33 0xda0d400453e015762284008063e,
    test 5792 97 75 0xc84a9513448c282e2069c084,
    test 5792 97 22 0xb81022741853a04b82288a0e,
    test 5792 73 46 0x22dec2a78c50482100,
    test 5792 73 27 0xc211e4809112ce3230,
    test 5792 61 50 0xcc8190de43606c6,
    test 5792 61 11 0x1235e6eabb821d28,
    test 5792 37 31 0x18c4c780c,
    test 5792 37 6 0x1846483491 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_0 : check t080 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_724 : check t080 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_1448 : check t080 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_2172 : check t080 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_2896 : check t080 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_3620 : check t080 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_4344 : check t080 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_5068 : check t080 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_5792 : check t080 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_6516 : check t080 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_7240 : check t080 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_7964 : check t080 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_8688 : check t080 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_9412 : check t080 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_10136 : check t080 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t080_10860 : check t080 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t080_ok : covered t080 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t080_0 t080_724) (join (m:=724) (n:=724) t080_1448 t080_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t080_2896 t080_3620) (join (m:=724) (n:=724) t080_4344 t080_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t080_5792 t080_6516) (join (m:=724) (n:=724) t080_7240 t080_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t080_8688 t080_9412) (join (m:=724) (n:=725) t080_10136 t080_10860))))

end GBStrip
