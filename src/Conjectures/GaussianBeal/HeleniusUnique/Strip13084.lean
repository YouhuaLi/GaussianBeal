import Conjectures.GaussianBeal.HeleniusUnique.StripCore

namespace GBStrip

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t084 : Box := ⟨12,8,5792,
  [ test 5792 337 148 0x198e0312c27004bc8c20e0ec3306a004a8202141c5a40008d56bc01a19100491d940ac419285148df0300,
    test 5792 229 107 0x236093bd4005e4c1e0a2202c80420d59d88208a15ec20d14206406c20,
    test 5792 337 189 0x71e00681a80859828b500c0e520108845461e2ca84801884f98e8810047b4d46443a46a480c4d441c14,
    test 5792 157 129 0x858f09621048a21c443a2be20920405488e4432,
    test 5792 157 28 0x1e061baa485ac00846288820c0321d0850972243,
    test 5792 109 76 0xfe70de202212184b8402232061,
    test 5792 109 33 0xd20e0887064d04422382aa7862,
    test 5792 97 75 0x1b080a182a884b101286c988d,
    test 5792 97 22 0x50a05d248a0444a74611768,
    test 5792 73 46 0x1a88a420569c0900e64,
    test 5792 73 27 0x103d050b261408c4293,
    test 5792 61 50 0x20078b00a4d10,
    test 5792 61 11 0x30084000241b000,
    test 5792 37 31 0x24b049887,
    test 5792 37 6 0x2804dc3a1 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_0 : check t084 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_724 : check t084 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_1448 : check t084 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_2172 : check t084 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_2896 : check t084 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_3620 : check t084 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_4344 : check t084 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_5068 : check t084 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_5792 : check t084 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_6516 : check t084 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_7240 : check t084 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_7964 : check t084 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_8688 : check t084 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_9412 : check t084 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_10136 : check t084 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t084_10860 : check t084 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t084_ok : covered t084 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t084_0 t084_724) (join (m:=724) (n:=724) t084_1448 t084_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t084_2896 t084_3620) (join (m:=724) (n:=724) t084_4344 t084_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t084_5792 t084_6516) (join (m:=724) (n:=724) t084_7240 t084_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t084_8688 t084_9412) (join (m:=724) (n:=725) t084_10136 t084_10860))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t085 : Box := ⟨12,9,9912,
  [ test 9912 241 64 0x442020066158fb4c420201284808742f114c99c080c2c289082060010c07,
    test 9912 229 107 0x4a480c0080499d8966014444410b5a314128108832af1f85a8a52203c,
    test 9912 349 213 0x10860792e211c800fa680830e8047882431312c144f0a020050c208020010d10074075d820940f5c1ff536a4,
    test 9912 277 60 0x482d914f00180e401c0008aa0083b4d4100488098b490543b753f050a16ac120d9889,
    test 9912 181 162 0x25423000160846240204106930a3228742c045080f00f,
    test 9912 157 129 0x13089c44a80812411f517088e11448211a43c684,
    test 9912 157 28 0x13089c44a80812411f517088e11448211a43c684,
    test 9912 109 76 0xe44a4100aa91257984e94034820,
    test 9912 109 33 0x16143235c3266200ab0381411182,
    test 9912 97 75 0x1ca242028579049835d030281,
    test 9912 97 22 0x25460110694ace3998160148,
    test 9912 73 46 0x1d24201614dc340a64,
    test 9912 73 27 0xf01c0084c2964056cc,
    test 9912 61 50 0x1712867cba5bff1a,
    test 9912 61 11 0x324840203c1b001,
    test 9912 37 31 0x42650a316,
    test 9912 37 6 0x53166149 ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_0 : check t085 0 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_619 : check t085 619 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_1239 : check t085 1239 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_1858 : check t085 1858 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_2478 : check t085 2478 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_3097 : check t085 3097 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_3717 : check t085 3717 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_4336 : check t085 4336 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_4956 : check t085 4956 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_5575 : check t085 5575 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_6195 : check t085 6195 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_6814 : check t085 6814 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_7434 : check t085 7434 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_8053 : check t085 8053 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_8673 : check t085 8673 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_9292 : check t085 9292 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_9912 : check t085 9912 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_10531 : check t085 10531 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_11151 : check t085 11151 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_11770 : check t085 11770 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_12390 : check t085 12390 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_13009 : check t085 13009 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_13629 : check t085 13629 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_14248 : check t085 14248 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_14868 : check t085 14868 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_15487 : check t085 15487 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_16107 : check t085 16107 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_16726 : check t085 16726 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_17346 : check t085 17346 619 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_17965 : check t085 17965 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_18585 : check t085 18585 620 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t085_19205 : check t085 19205 620 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t085_ok : covered t085 = true :=
  (join (m:=9912) (n:=9913) (join (m:=4956) (n:=4956) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t085_0 t085_619) (join (m:=619) (n:=620) t085_1239 t085_1858)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t085_2478 t085_3097) (join (m:=619) (n:=620) t085_3717 t085_4336))) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t085_4956 t085_5575) (join (m:=619) (n:=620) t085_6195 t085_6814)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t085_7434 t085_8053) (join (m:=619) (n:=620) t085_8673 t085_9292)))) (join (m:=4956) (n:=4957) (join (m:=2478) (n:=2478) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t085_9912 t085_10531) (join (m:=619) (n:=620) t085_11151 t085_11770)) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t085_12390 t085_13009) (join (m:=619) (n:=620) t085_13629 t085_14248))) (join (m:=2478) (n:=2479) (join (m:=1239) (n:=1239) (join (m:=619) (n:=620) t085_14868 t085_15487) (join (m:=619) (n:=620) t085_16107 t085_16726)) (join (m:=1239) (n:=1240) (join (m:=619) (n:=620) t085_17346 t085_17965) (join (m:=620) (n:=620) t085_18585 t085_19205)))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def t086 : Box := ⟨12,10,5792,
  [ test 5792 397 334 0x408d2a8a7aa929811a43f0a80390706e432466830c261d90062281904004207a42878ec0886405e3451096822104097810,
    test 5792 277 217 0x8048084f50be8112e00419c21e1b670102a0424cc24c844908970a05b9f06600a4484,
    test 5792 241 64 0x1a5ccf001681041719d0da8022828b004a0b10023c24551a800c08446290,
    test 5792 421 29 0xa80440c1f48502482048d003f4108602114321100c809863440000520e101703b900c844c20200540018003431488220192a14600,
    test 5792 157 129 0x110802e2711212a2820126900a85296213215be3,
    test 5792 157 28 0x460621c224c825691384416a68c144802e2032e,
    test 5792 109 76 0x8a04cc52825688b902921a1e024,
    test 5792 109 33 0x2718064ced02c55330200a20b88,
    test 5792 97 75 0x101d90d0c90560d1094c07214,
    test 5792 97 22 0x919738c62a8001e048895508,
    test 5792 73 46 0x1a087b10842af088c80,
    test 5792 73 27 0x689c08742990208b7,
    test 5792 61 50 0x11b5638209c5a0ad,
    test 5792 61 11 0x1434026619900b0b,
    test 5792 37 31 0x1710140e15,
    test 5792 37 6 0x166a89010c ], []⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_0 : check t086 0 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_724 : check t086 724 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_1448 : check t086 1448 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_2172 : check t086 2172 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_2896 : check t086 2896 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_3620 : check t086 3620 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_4344 : check t086 4344 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_5068 : check t086 5068 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_5792 : check t086 5792 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_6516 : check t086 6516 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_7240 : check t086 7240 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_7964 : check t086 7964 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_8688 : check t086 8688 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_9412 : check t086 9412 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_10136 : check t086 10136 724 = true := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem t086_10860 : check t086 10860 725 = true := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem t086_ok : covered t086 = true :=
  (join (m:=5792) (n:=5793) (join (m:=2896) (n:=2896) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t086_0 t086_724) (join (m:=724) (n:=724) t086_1448 t086_2172)) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t086_2896 t086_3620) (join (m:=724) (n:=724) t086_4344 t086_5068))) (join (m:=2896) (n:=2897) (join (m:=1448) (n:=1448) (join (m:=724) (n:=724) t086_5792 t086_6516) (join (m:=724) (n:=724) t086_7240 t086_7964)) (join (m:=1448) (n:=1449) (join (m:=724) (n:=724) t086_8688 t086_9412) (join (m:=724) (n:=725) t086_10136 t086_10860))))

end GBStrip
