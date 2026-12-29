import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t021 : Box := ⟨6,2,5792,
  [ test 5792 193 81 0x4505660511801819000111bea58804340adb9812b51161d8,
    test 5792 229 107 0x88070898574b741c080c227c17a0a0912615b10621810a2164342826,
    test 5792 349 213 0x303c30102004b4b03d22045020e0dae60806c51007580b80630c0eb02800f0160576d0890f806c4a3063136,
    test 5792 241 177 0x4100a15040230420200890190cd82929ca113042424288184000a00090,
    test 5792 157 129 0x13089c44a80812411f517088e11448211a43c684,
    test 5792 157 28 0x858f09621048a21c443a2be20920405488e4432,
    test 5792 109 76 0x80f10339009c400073e22cb1246,
    test 5792 109 33 0xea80b5504c0400200cc580b3e72,
    test 5792 97 75 0x42aa44481e0005518c73a624,
    test 5792 97 22 0xc841cc02a1961e4030b8b003,
    test 5792 73 46 0x2104d0451da950451c,
    test 5792 73 27 0x929879a9015003104e,
    test 5792 61 50 0xac1ed80022410e4,
    test 5792 61 11 0x109003601804098d,
    test 5792 37 31 0x983a0013d,
    test 5792 37 6 0x8901984ce ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_0 : check t021 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_724 : check t021 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_1448 : check t021 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_2172 : check t021 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_2896 : check t021 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_3620 : check t021 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_4344 : check t021 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_5068 : check t021 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_5792 : check t021 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_6516 : check t021 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_7240 : check t021 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_7964 : check t021 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_8688 : check t021 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_9412 : check t021 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_10136 : check t021 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t021_10860 : check t021 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t021_ok : covered t021 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t021_0 t021_724) (join (m:=724) (n:=724) t021_1448 t021_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t021_2896 t021_3620) (join (m:=724) (n:=724) t021_4344 t021_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t021_5792 t021_6516) (join (m:=724) (n:=724) t021_7240 t021_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t021_8688 t021_9412) (join (m:=724) (n:=725) t021_10136 t021_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t022 : Box := ⟨6,3,9912,
  [ test 9912 193 81 0x18263cc1d2020288855862523c06441c0d8c5c009c804492a,
    test 9912 277 217 0x2c97bc9011c84254c06b0100d4474d00426d26e01980a0b08ca16080622a00009b4ae,
    test 9912 373 104 0x1b268a201449c80345001548621d23038c08806186d895784eae007889ea0abc04b26840494e614800b020101290b,
    test 9912 433 254 0x10c78005048e10e82dbc05c1209586400658115111015a4f8279f2a17883880acc05433022cc0241129bc0ca0082399081ea40a0c8008,
    test 9912 241 64 0xb2e300e5900c809480030991104488c2089ad40001886848b480292881b1,
    test 9912 157 129 0x1e061baa485ac00846288820c0321d0850972243,
    test 9912 157 28 0x11f6a13211a52854025920105152122391d00423,
    test 9912 109 76 0x91e4296cb9112001b511028139,
    test 9912 109 33 0x583268434c15d9a0a108908a0c1,
    test 9912 97 75 0x114a91488381810b08e0db098,
    test 9912 97 22 0x18140517b1640a11124a8a914,
    test 9912 73 46 0x5d5914001caa845302,
    test 9912 73 27 0x8cb4c090011c6b4988,
    test 9912 61 50 0x94a1879f46bed51,
    test 9912 61 11 0x30084000241b000,
    test 9912 37 31 0x18c4c780c,
    test 9912 37 6 0x244b2d424 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_0 : check t022 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_619 : check t022 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_1239 : check t022 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_1858 : check t022 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_2478 : check t022 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_3097 : check t022 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_3717 : check t022 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_4336 : check t022 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_4956 : check t022 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_5575 : check t022 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_6195 : check t022 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_6814 : check t022 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_7434 : check t022 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_8053 : check t022 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_8673 : check t022 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_9292 : check t022 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_9912 : check t022 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_10531 : check t022 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_11151 : check t022 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_11770 : check t022 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_12390 : check t022 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_13009 : check t022 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_13629 : check t022 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_14248 : check t022 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_14868 : check t022 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_15487 : check t022 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_16107 : check t022 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_16726 : check t022 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_17346 : check t022 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_17965 : check t022 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_18585 : check t022 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t022_19205 : check t022 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t022_ok : covered t022 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t022_0 t022_619) (join (m:=619) (n:=620) t022_1239 t022_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t022_2478 t022_3097) (join (m:=619) (n:=620) t022_3717 t022_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t022_4956 t022_5575) (join (m:=619) (n:=620) t022_6195 t022_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t022_7434 t022_8053) (join (m:=619) (n:=620) t022_8673 t022_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t022_9912 t022_10531) (join (m:=619) (n:=620) t022_11151 t022_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t022_12390 t022_13009) (join (m:=619) (n:=620) t022_13629 t022_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t022_14868 t022_15487) (join (m:=619) (n:=620) t022_16107 t022_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t022_17346 t022_17965) (join (m:=620) (n:=620) t022_18585 t022_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t023 : Box := ⟨6,4,5792,
  [ test 5792 13 5 0x1123,
    test 5792 313 25 0x2620779322c02a0fb76c24305000826a1e918189a9f2c3a0010da0402086a60c28100164828b2,
    test 5792 193 112 0xc006ac9a04c15901043258463f184858141c0319c0c1301d,
    test 5792 313 288 0xed01aec58d0bc2126a92f00048c3005b92343043b05d88c3ab0420020390048d018010d0ca3040,
    test 5792 157 129 0x1d2ba643180ca741c081c10101206eb5600a0320,
    test 5792 157 28 0x11f6a13211a52854025920105152122391d00423,
    test 5792 109 76 0x10e0109280909545205e9d750a1,
    test 5792 109 33 0xc5a41ea0dc89810a95809065200,
    test 5792 97 75 0x15e84810004683801720fd690,
    test 5792 97 22 0x1c144510748172860b9102074,
    test 5792 73 46 0x1c8a990c2611a90b20,
    test 5792 73 27 0x10043433686659118a0,
    test 5792 61 50 0x129087000a04108d,
    test 5792 61 11 0x324840203c1b001,
    test 5792 37 31 0x1cc8660244,
    test 5792 37 6 0xab6352800 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_0 : check t023 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_724 : check t023 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_1448 : check t023 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_2172 : check t023 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_2896 : check t023 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_3620 : check t023 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_4344 : check t023 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_5068 : check t023 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_5792 : check t023 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_6516 : check t023 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_7240 : check t023 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_7964 : check t023 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_8688 : check t023 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_9412 : check t023 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_10136 : check t023 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t023_10860 : check t023 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t023_ok : covered t023 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t023_0 t023_724) (join (m:=724) (n:=724) t023_1448 t023_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t023_2896 t023_3620) (join (m:=724) (n:=724) t023_4344 t023_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t023_5792 t023_6516) (join (m:=724) (n:=724) t023_7240 t023_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t023_8688 t023_9412) (join (m:=724) (n:=725) t023_10136 t023_10860))))

end GBStrip
